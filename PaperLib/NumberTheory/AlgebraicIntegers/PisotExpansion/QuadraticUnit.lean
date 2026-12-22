module

public import PaperLib.NumberTheory.AlgebraicIntegers.PisotExpansion.Basic
public import PaperLib.NumberTheory.AlgebraicIntegers.PisotSalem

/-!
# Greedy Expansions for Quadratic Pisot Units `ε^2 = m * ε - 1`

This module specializes the greedy base-`β` expansion framework from
`PaperLib.NumberTheory.AlgebraicIntegers.PisotExpansion.Basic` to quadratic Pisot units
`ε > 1` satisfying `ε ^ 2 = m * ε - 1` (`m : ℤ`, `3 ≤ m`), establishing:

1. **Unit bounds and Pisot property**: `(m - 1 : ℝ) < ε < m`, `⌈ε⌉ = m`, `⌊ε⌋ = m - 1`,
   irrationality, and `TauCeti.IsPisot ε` (`PisotExpansion.isPisot_of_sq_eq_mul_sub_one`).
2. **Finite expansions and Galois-conjugate stabilization**: membership of finite base-`ε`
   expansions in `Algebra.adjoin ℤ ({ε} : Set ℝ)`, uniqueness from conjugate bounds
   (`eq_zero_of_abs_lt_one_of_conj_abs_lt`), and the remainder-stabilization dichotomy and theorem
   for `ℤ[ε]`-congruent positive reals.
3. **Lattice eventual periodicity and period integrality**: eventual periodicity and positivity of
   `minimalBasePeriod ε α` for lattice elements `((a : ℝ) + b * ε) / p`, together with
   `ε ^ P * α - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ)` for any tail period `P`.
4. **Concrete witnesses and sharpness**: `ε = 2 + Real.sqrt 3` (`m = 4`), the leading digits
   `0, 0, 1, 3` of `1 / 7`, failure of `1 < ε` at `m = 2`, and sharpness of the non-`ℤ[ε]`
   hypothesis.

## Main declarations

* `PisotExpansion.add_inv_eq_trace`, `PisotExpansion.lt_trace`,
  `PisotExpansion.trace_sub_one_lt`, `PisotExpansion.ceil_eq_trace`,
  `PisotExpansion.floor_eq_trace_sub_one`, `PisotExpansion.isPisot_of_sq_eq_mul_sub_one`: bounds,
  rounding, and Pisot property.
* `PisotExpansion.mem_adjoin_int_of_finite_base_expansion`,
  `PisotExpansion.eq_zero_of_abs_lt_one_of_conj_abs_lt`,
  `PisotExpansion.greedyRemAt_eventually_eq_or_zero_tail_of_sub_mem_adjoin`,
  `PisotExpansion.greedyRemAt_eventually_eq_of_sub_mem_adjoin`: `ℤ[ε]` membership and Galois
  conjugate stabilization.
* `PisotExpansion.eventuallyPeriodic_greedyDigits_of_lattice`,
  `PisotExpansion.pow_mul_sub_mem_adjoin_of_tail_period`: eventual periodicity on `(1 / p) ℤ[ε]`
  and `ε ^ P * α - α ∈ ℤ[ε]`.
* `PisotExpansion.ceil_twoAddSqrtThree`, `PisotExpansion.floor_twoAddSqrtThree`,
  `PisotExpansion.greedyDigits_twoAddSqrtThree_one_div_seven`,
  `PisotExpansion.not_one_lt_of_sq_eq_two_mul_sub_one`: concrete witnesses and sharpness.

## References

* Elizabeth Athaide, Emma Cardwell, Christina Thompson, *Class Number Formulas for Certain
  Biquadratic Fields*, arXiv:2309.04066 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Polynomial

namespace PisotExpansion

section QuadraticPisotUnit

/-- If `1 < ε` and `ε ^ 2 = (m : ℝ) * ε - 1` with `m : ℤ`, then `3 ≤ m`. -/
theorem three_le_of_one_lt_of_sq_eq {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) : 3 ≤ m := by
  have hpos : (0 : ℝ) < (ε - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr h1)
  have hmul : (0 : ℝ) < ((m : ℝ) - 2) * ε := by nlinarith
  have hm2 : (2 : ℝ) < m := by
    by_contra! hle
    have hle0 : ((m : ℝ) - 2) * ε ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (by linarith)
    linarith
  exact_mod_cast (by exact_mod_cast hm2 : (2 : ℤ) < m)

/-- For `ε ≠ 0` satisfying `ε ^ 2 = (m : ℝ) * ε - 1`, `ε + ε⁻¹ = (m : ℝ)`. -/
theorem add_inv_eq_trace {m : ℤ} {ε : ℝ} (hε : ε ≠ 0) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    ε + ε⁻¹ = (m : ℝ) := by
  apply mul_right_cancel₀ hε; rw [add_mul, inv_mul_cancel₀ hε, ← sq, hsq]; ring

/-- For `ε ≠ 0` satisfying `ε ^ 2 = (m : ℝ) * ε - 1`, `ε⁻¹ = (m : ℝ) - ε`. -/
theorem inv_eq_trace_sub {m : ℤ} {ε : ℝ} (hε : ε ≠ 0) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    ε⁻¹ = (m : ℝ) - ε := eq_sub_of_add_eq' (add_inv_eq_trace hε hsq)

/-- If `1 < ε` and `ε ^ 2 = (m : ℝ) * ε - 1`, then `ε < (m : ℝ)`. -/
theorem lt_trace {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) : ε < (m : ℝ) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  linarith [add_inv_eq_trace hεpos.ne' hsq, inv_pos.mpr hεpos]

/-- If `1 < ε` and `ε ^ 2 = (m : ℝ) * ε - 1`, then `(m : ℝ) - 1 < ε`. -/
theorem trace_sub_one_lt {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    (m : ℝ) - 1 < ε := by
  linarith [add_inv_eq_trace (zero_lt_one.trans h1).ne' hsq, inv_lt_one_of_one_lt₀ h1]

/-- If `1 < ε` and `ε ^ 2 = (m : ℝ) * ε - 1`, then `⌈ε⌉ = m`. -/
theorem ceil_eq_trace {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    ⌈ε⌉ = m := Int.ceil_eq_iff.mpr ⟨by simpa using trace_sub_one_lt h1 hsq, (lt_trace h1 hsq).le⟩

/-- If `1 < ε` and `ε ^ 2 = (m : ℝ) * ε - 1`, then `⌊ε⌋ = m - 1`. -/
theorem floor_eq_trace_sub_one {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    ⌊ε⌋ = m - 1 :=
  Int.floor_eq_iff.mpr ⟨by simpa using (trace_sub_one_lt h1 hsq).le,
    by simpa using lt_trace h1 hsq⟩

/-- Any quadratic unit `ε > 1` with `ε ^ 2 = (m : ℝ) * ε - 1` (`m : ℤ`) is irrational. -/
theorem irrational_of_sq_eq {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    Irrational ε := by
  intro ⟨q, hq⟩
  have hint_real : IsIntegral ℤ ε := ⟨X ^ 2 - C m * X + 1, by monicity!, by
    rw [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, eval₂_one, eq_intCast]
    linarith⟩
  have hint_rat : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (B := ℝ)]; simpa [hq] using hint_real
  obtain ⟨k, hk⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint_rat
  have hεk : ε = (k : ℝ) := by rw [← hq, ← hk]; simp
  have hk1 : m - 1 < k := by exact_mod_cast hεk ▸ trace_sub_one_lt h1 hsq
  have hk2 : k < m := by exact_mod_cast hεk ▸ lt_trace h1 hsq
  omega

/-- Every quadratic unit `ε > 1` satisfying `ε ^ 2 = (m : ℝ) * ε - 1` (`m : ℤ`) is a Pisot
number (`TauCeti.IsPisot ε`). -/
theorem isPisot_of_sq_eq_mul_sub_one {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) : TauCeti.IsPisot ε := by
  have hεne : ε ≠ 0 := (zero_lt_one.trans h1).ne'
  let P : ℤ[X] := X ^ 2 - C m * X + 1
  have hP : P.Monic := by dsimp [P]; monicity!
  have haeval : aeval ε P = 0 := by
    dsimp [P]; rw [map_add, map_sub, map_mul, map_pow, aeval_X, aeval_C, map_one, eq_intCast]
    linarith
  have hmap : P.map (algebraMap ℤ ℂ) = (X - C (ε : ℂ)) * (X - C ((ε⁻¹ : ℝ) : ℂ)) := by
    have hsum : (ε : ℂ) + ((ε⁻¹ : ℝ) : ℂ) = (m : ℂ) := by exact_mod_cast add_inv_eq_trace hεne hsq
    have hprod : (ε : ℂ) * ((ε⁻¹ : ℝ) : ℂ) = 1 := by exact_mod_cast mul_inv_cancel₀ hεne
    dsimp [P]
    rw [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, Polynomial.map_one, eq_intCast, ← map_one C,
      ← hsum, ← hprod]
    simp only [map_add, map_mul]; ring
  refine TauCeti.IsPisot.of_monic hP haeval h1 fun z hz hne ↦ ?_
  rw [mem_aroots] at hz
  have heval : eval z (P.map (algebraMap ℤ ℂ)) = 0 := by rw [eval_map_algebraMap]; exact hz.2
  rw [hmap, eval_mul, eval_sub, eval_X, eval_C, eval_sub, eval_X, eval_C, mul_eq_zero,
    sub_eq_zero, sub_eq_zero] at heval
  rcases heval with rfl | rfl
  · exact (hne rfl).elim
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (zero_lt_one.trans h1))]
    exact inv_lt_one_of_one_lt₀ h1

/-- Every quadratic unit `ε > 1` satisfying `ε ^ 2 = (m : ℝ) * ε - 1` (`m : ℤ`) is a Perron
number (`Real.IsPerron ε`). -/
theorem isPerron_of_sq_eq_mul_sub_one {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) : ε.IsPerron :=
  (isPisot_of_sq_eq_mul_sub_one h1 hsq).isPerron

/-- No quadratic unit `ε > 1` satisfying `ε ^ 2 = (m : ℝ) * ε - 1` (`m : ℤ`) is a Salem
number. -/
theorem not_isSalem_of_sq_eq_mul_sub_one {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) : ¬ ε.IsSalem :=
  (isPisot_of_sq_eq_mul_sub_one h1 hsq).not_isSalem

/-- Any finite `ℤ`-linear combination `∑ k ∈ s, c k * ε ^ k` (`s : Finset ℤ`) lies in
`Algebra.adjoin ℤ ({ε} : Set ℝ)`. -/
theorem mem_adjoin_int_of_finite_base_expansion {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) (s : Finset ℤ) (c : ℤ → ℤ) :
    (∑ k ∈ s, (c k : ℝ) * ε ^ k) ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
  have hε_mem : ε ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := Algebra.subset_adjoin (Set.mem_singleton ε)
  have hinv_mem : ε⁻¹ ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
    rw [inv_eq_trace_sub (zero_lt_one.trans h1).ne' hsq]; exact sub_mem (algebraMap_mem _ m) hε_mem
  refine sum_mem fun k _ ↦ mul_mem (algebraMap_mem _ (c k)) ?_
  rcases le_or_gt 0 k with hk | hk
  · lift k to ℕ using hk; rw [zpow_natCast]; exact pow_mem hε_mem k
  · have hneg : 0 ≤ -k := by omega
    lift -k to ℕ using hneg with n hn
    rw [show k = -(n : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]; exact pow_mem hinv_mem n

/-- Elements of `Algebra.adjoin ℤ ({ε} : Set ℝ)` are precisely `u + v * ε` (`u, v : ℤ`). -/
theorem mem_adjoin_int_iff {m : ℤ} {ε : ℝ} (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {x : ℝ} :
    x ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) ↔ ∃ u v : ℤ, x = (u : ℝ) + (v : ℝ) * ε := by
  refine ⟨fun hx ↦ ?_, fun ⟨u, v, hx⟩ ↦ ?_⟩
  · refine Algebra.adjoin_induction (fun y hy ↦ ⟨0, 1, by rw [Set.mem_singleton_iff.mp hy]; simp⟩)
      (fun r ↦ ⟨r, 0, by simp⟩) (fun _ _ _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
        ⟨u₁ + u₂, v₁ + v₂, by push_cast; linarith⟩) (fun _ _ _ _ ⟨u₁, v₁, h₁⟩ ⟨u₂, v₂, h₂⟩ ↦
        ⟨u₁ * u₂ - v₁ * v₂, u₁ * v₂ + v₁ * u₂ + m * v₁ * v₂, by
          rw [h₁, h₂]; push_cast; linear_combination (v₁ : ℝ) * (v₂ : ℝ) * hsq⟩) hx
  · rw [hx]; exact add_mem (algebraMap_mem _ u)
      (mul_mem (algebraMap_mem _ v) (Algebra.subset_adjoin (Set.mem_singleton ε)))

/-- Uniqueness of the `ℤ[ε]` coordinates `(u, v)` of `(u : ℝ) + (v : ℝ) * ε`. -/
theorem eq_of_int_add_mul_eq {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1)
    {u₁ v₁ u₂ v₂ : ℤ} (h : (u₁ : ℝ) + (v₁ : ℝ) * ε = (u₂ : ℝ) + (v₂ : ℝ) * ε) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  by_cases hv : v₁ = v₂
  · subst hv; exact ⟨Int.cast_injective (by linarith : (u₁ : ℝ) = u₂), rfl⟩
  · exfalso; have hvne : (v₁ : ℝ) - (v₂ : ℝ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr hv
    exact irrational_of_sq_eq h1 hsq ⟨(u₂ - u₁ : ℤ) / (v₁ - v₂ : ℤ), by
      push_cast; field_simp [hvne]; linarith⟩

private lemma two_mul_sub_inv_gt_self {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) : ε < 2 * (ε - ε⁻¹) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2lt : (2 : ℝ) < ε := by linarith [trace_sub_one_lt h1 hsq]
  have hinv_lt : 2 * ε⁻¹ < ε := by nlinarith [mul_inv_cancel₀ hεpos.ne']
  linarith

/-- If `u, v : ℤ` satisfy `|(u : ℝ) + (v : ℝ) * ε| < 1` and
`|(u : ℝ) + (v : ℝ) * ε⁻¹| < ε - 1`, then `u = 0 ∧ v = 0`. -/
theorem eq_zero_of_abs_lt_one_of_conj_abs_lt {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {u v : ℤ}
    (hx : |(u : ℝ) + (v : ℝ) * ε| < 1) (hy : |(u : ℝ) + (v : ℝ) * ε⁻¹| < ε - 1) :
    u = 0 ∧ v = 0 := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hgap : 0 < ε - ε⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ h1).trans h1)
  have hdiff : |(v : ℝ)| * (ε - ε⁻¹) < ε := by
    rw [show |(v : ℝ)| * (ε - ε⁻¹) = |((u : ℝ) + (v : ℝ) * ε) - ((u : ℝ) + (v : ℝ) * ε⁻¹)| by
      rw [show ((u : ℝ) + (v : ℝ) * ε) - ((u : ℝ) + (v : ℝ) * ε⁻¹) = (v : ℝ) * (ε - ε⁻¹) by ring,
        abs_mul, abs_of_pos hgap]]
    exact (abs_sub _ _).trans_lt (by linarith)
  have hv_lt : |(v : ℝ)| < 2 := by
    by_contra! hv2; have := mul_le_mul_of_nonneg_right hv2 hgap.le
    linarith [two_mul_sub_inv_gt_self h1 hm hsq]
  have hv_int : |v| < 2 := by exact_mod_cast hv_lt
  rw [abs_lt] at hv_int
  have h_one_case : ∀ u' : ℤ, |(u' : ℝ) + ε| < 1 → |(u' : ℝ) + ε⁻¹| < ε - 1 → False := by
    intro u' hu1 hu2
    have h1i : 1 - m < u' := by
      exact_mod_cast (by linarith [(abs_lt.mp hu2).1, add_inv_eq_trace hεpos.ne' hsq] :
        1 - (m : ℝ) < (u' : ℝ))
    have h2i : u' < 2 - m := by
      exact_mod_cast (by linarith [(abs_lt.mp hu1).2, trace_sub_one_lt h1 hsq] :
        (u' : ℝ) < 2 - (m : ℝ))
    omega
  rcases show v = -1 ∨ v = 0 ∨ v = 1 by omega with rfl | rfl | rfl
  · exfalso; refine h_one_case (-u) ?_ ?_
    · rw [Int.cast_neg, show -(u : ℝ) + ε = -((u : ℝ) + (-1 : ℤ) * ε) by push_cast; ring,
        abs_neg]; exact hx
    · rw [Int.cast_neg, show -(u : ℝ) + ε⁻¹ = -((u : ℝ) + (-1 : ℤ) * ε⁻¹) by push_cast; ring,
        abs_neg]; exact hy
  · refine ⟨?_, rfl⟩
    rw [Int.cast_zero, zero_mul, add_zero] at hx
    have hlt1 : |u| < 1 := by exact_mod_cast hx
    rw [abs_lt] at hlt1; omega
  · exact (h_one_case u (by simpa using hx) (by simpa using hy)).elim

/-- The geometric digit-bound series `∑' n : ℕ, (m - 1 : ℝ) * ε ^ (-(n + 1 : ℤ))` evaluates to
`(m - 1 : ℝ) / (ε - 1)`. -/
theorem hasSum_trace_sub_one_mul_zpow {m : ℤ} {ε : ℝ} (h1 : 1 < ε) :
    HasSum (fun n : ℕ ↦ (m - 1 : ℝ) * ε ^ (-(n + 1 : ℤ))) ((m - 1 : ℝ) / (ε - 1)) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hgeom := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hεpos.le)
    (inv_lt_one_of_one_lt₀ h1)).mul_left ((m - 1 : ℝ) * ε⁻¹)
  have hlim : (m - 1 : ℝ) * ε⁻¹ * (1 - ε⁻¹)⁻¹ = (m - 1 : ℝ) / (ε - 1) := by
    field_simp [hεpos.ne', (sub_pos.mpr h1).ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)).ne']
  rw [hlim] at hgeom
  refine hgeom.congr_fun fun n ↦ ?_
  rw [show (-(n + 1 : ℤ)) = (-1 : ℤ) + (-(n : ℤ)) by omega, zpow_add₀ hεpos.ne',
    zpow_neg_one, zpow_neg, zpow_natCast, ← inv_pow, mul_assoc]

/-- Exact value and strict upper bound `< ε - 1` for the geometric sum of maximal digits `m - 1`. -/
theorem tsum_trace_sub_one_mul_zpow_lt {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    ∑' n : ℕ, (m - 1 : ℝ) * ε ^ (-(n + 1 : ℤ)) = (m - 1 : ℝ) / (ε - 1) ∧
      (m - 1 : ℝ) / (ε - 1) < ε - 1 := by
  refine ⟨(hasSum_trace_sub_one_mul_zpow h1).tsum_eq, ?_⟩
  rw [div_lt_iff₀ (sub_pos.mpr h1), show (ε - 1) * (ε - 1) = ((m : ℝ) - 2) * ε by nlinarith]
  have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have h2lt : (2 : ℝ) < ε := by linarith [trace_sub_one_lt h1 hsq]
  have hm1_lt : (m : ℝ) - 1 < ε := trace_sub_one_lt h1 hsq
  nlinarith

private lemma zpow_pair_conj {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hsq : ε ^ 2 = (m : ℝ) * ε - 1)
    (k : ℤ) : ∃ p q : ℤ, ε ^ k = (p : ℝ) + (q : ℝ) * ε ∧ ε ^ (-k) = (p : ℝ) + (q : ℝ) * ε⁻¹ := by
  have hεne : ε ≠ 0 := (zero_lt_one.trans h1).ne'
  have hinv_sq : (ε⁻¹) ^ 2 = (m : ℝ) * ε⁻¹ - 1 := by
    have := congrArg (· * ε⁻¹) (add_inv_eq_trace hεne hsq)
    rw [add_mul, mul_inv_cancel₀ hεne, ← sq] at this; linarith
  have hnat : ∀ n : ℕ, ∃ p q : ℤ,
      ε ^ n = (p : ℝ) + (q : ℝ) * ε ∧ (ε⁻¹) ^ n = (p : ℝ) + (q : ℝ) * ε⁻¹ := fun n ↦ by
    induction n with
    | zero => exact ⟨1, 0, by simp, by simp⟩
    | succ n ih =>
      obtain ⟨p, q, h₁, h₂⟩ := ih
      refine ⟨-q, p + m * q, ?_, ?_⟩
      · rw [pow_succ, h₁]; push_cast; linear_combination (q : ℝ) * hsq
      · rw [pow_succ, h₂]; push_cast; linear_combination (q : ℝ) * hinv_sq
  rcases le_or_gt 0 k with hk | hk
  · obtain ⟨p, q, h₁, h₂⟩ := hnat k.toNat
    refine ⟨p, q, ?_, ?_⟩
    · rwa [← zpow_natCast, show (k.toNat : ℤ) = k by omega] at h₁
    · rwa [show -k = -(k.toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow]
  · obtain ⟨p, q, h₁, h₂⟩ := hnat (-k).toNat
    have hinv_sub := inv_eq_trace_sub hεne hsq
    refine ⟨p + m * q, -q, ?_, ?_⟩
    · rw [show k = -((-k).toNat : ℤ) by omega, zpow_neg, zpow_natCast, ← inv_pow, h₂, hinv_sub]
      push_cast; ring
    · rw [show -k = ((-k).toNat : ℤ) by omega, zpow_natCast, h₁, hinv_sub]; push_cast; linarith

private lemma conj_eq_of_eq_zpow_mul_sub_sum {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {ι : Type*} (s : Finset ι) (d : ι → ℤ) (e : ι → ℤ)
    {r a b u v : ℤ}
    (heq : (u : ℝ) + (v : ℝ) * ε = ε ^ r * ((a : ℝ) + (b : ℝ) * ε) -
      ∑ j ∈ s, (d j : ℝ) * ε ^ (e j)) :
    (u : ℝ) + (v : ℝ) * ε⁻¹ = ε ^ (-r) * ((a : ℝ) + (b : ℝ) * ε⁻¹) -
      ∑ j ∈ s, (d j : ℝ) * ε ^ (-(e j)) := by
  have hεne : ε ≠ 0 := (zero_lt_one.trans h1).ne'
  choose p q hp hq using zpow_pair_conj h1 hsq
  have hL : (u : ℝ) + (v : ℝ) * ε =
      ((a * p r + b * p (r + 1) - ∑ j ∈ s, d j * p (e j) : ℤ) : ℝ) +
      ((a * q r + b * q (r + 1) - ∑ j ∈ s, d j * q (e j) : ℤ) : ℝ) * ε := by
    rw [heq, mul_add, mul_left_comm (ε ^ r) (b : ℝ) ε, ← zpow_add_one₀ hεne, hp r, hp (r + 1)]
    simp_rw [hp, mul_add, ← mul_assoc, ← Int.cast_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
    push_cast; ring
  obtain ⟨hu, hv⟩ := eq_of_int_add_mul_eq h1 hsq hL
  rw [hu, hv, mul_add, mul_left_comm (ε ^ (-r)) (b : ℝ) ε⁻¹,
    show ε ^ (-r) * ε⁻¹ = ε ^ (-(r + 1)) by rw [← zpow_neg_one, ← zpow_add₀ hεne]; congr 1; omega,
    hq r, hq (r + 1)]
  simp_rw [hq, mul_add, ← mul_assoc, ← Int.cast_mul, Finset.sum_add_distrib, ← Finset.sum_mul]
  push_cast; ring

private lemma sum_zpow_neg_bound {ε : ℝ} (h1 : 1 < ε) (N : ℕ) :
    ∑ i ∈ Finset.range N, ε ^ (-(i : ℤ)) ≤ ε / (ε - 1) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hsum : Summable (fun i : ℕ ↦ ε ^ (-(i : ℤ))) :=
    (hasSum_geometric_of_lt_one (inv_nonneg.mpr hεpos.le)
      (inv_lt_one_of_one_lt₀ h1)).summable.congr fun i ↦ by rw [zpow_neg, zpow_natCast, inv_pow]
  have htsum : ∑' i : ℕ, ε ^ (-(i : ℤ)) = ε / (ε - 1) := by
    have hg := hasSum_geometric_of_lt_one (inv_nonneg.mpr hεpos.le) (inv_lt_one_of_one_lt₀ h1)
    rw [show (∑' i : ℕ, ε ^ (-(i : ℤ))) = (1 - ε⁻¹)⁻¹ by
      rw [← hg.tsum_eq]; congr 1; ext i; rw [zpow_neg, zpow_natCast, inv_pow]]
    field_simp [hεpos.ne', (sub_pos.mpr h1).ne', (sub_pos.mpr (inv_lt_one_of_one_lt₀ h1)).ne']
  exact (hsum.sum_le_tsum (Finset.range N) fun i _ ↦ zpow_nonneg hεpos.le _).trans_eq htsum

private lemma two_mul_sub_inv_gt_bound {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    1 + ((m : ℝ) - 1) * (ε / (ε - 1)) < 2 * (ε - ε⁻¹) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hε1 : 0 < ε - 1 := sub_pos.mpr h1
  rw [show 1 + ((m : ℝ) - 1) * (ε / (ε - 1)) = ε ^ 2 / (ε - 1) by field_simp [hε1.ne']; linarith,
    div_lt_iff₀ hε1, ← mul_lt_mul_iff_left₀ hεpos]
  have hε3 : ε ^ 3 = ((m : ℝ) ^ 2 - 1) * ε - m := by linear_combination (ε + m) * hsq
  have hmain : 0 < ((m : ℝ) - 3) * ((m : ℝ) + 1) * ε + (4 - (m : ℝ)) := by
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    rcases eq_or_lt_of_le hm3 with hm_eq | hm_gt
    · rw [← hm_eq]; norm_num
    · have hm4 : (4 : ℤ) ≤ m := by exact_mod_cast (show (3 : ℤ) < m by exact_mod_cast hm_gt)
      have hm4r : (4 : ℝ) ≤ m := by exact_mod_cast hm4
      have hε_gt : (3 : ℝ) < ε := by linarith [trace_sub_one_lt h1 hsq]
      nlinarith
  nlinarith [mul_inv_cancel₀ hεpos.ne']

private lemma greedyRemAt_eq_adjoin_formula {ε α : ℝ} (h1 : 1 < ε) (hα : 0 < α)
    {K_start k : ℤ} (hK : greedyStartExp ε α + 1 ≤ K_start) :
    α = (∑ j ∈ Finset.Ico k K_start, (greedyDigitAt ε α j : ℝ) * ε ^ j) +
      ε ^ k * greedyRemAt ε α k := by
  nth_rw 1 [greedyExpansion_partial_eq h1 hα k]
  congr 1
  refine Finset.sum_subset (Finset.Ico_subset_Ico_right hK) fun j hj₁ hj₂ ↦ ?_
  rw [Finset.mem_Ico] at hj₁ hj₂
  rw [greedyDigitAt_eq_zero_of_greedyStartExp_lt h1 hα (by omega), Int.cast_zero, zero_mul]

private lemma sum_Ico_digits_conj_bound {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    {K_start k : ℤ} (d : ℤ → ℤ) (hd : ∀ j, |((d j : ℤ) : ℝ)| ≤ (m : ℝ) - 1) :
    |∑ j ∈ Finset.Ico k K_start, (d j : ℝ) * ε ^ (-(j - k))| ≤
      ((m : ℝ) - 1) * (ε / (ε - 1)) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hsum_abs : |∑ j ∈ Finset.Ico k K_start, (d j : ℝ) * ε ^ (-(j - k))| ≤
      ((m : ℝ) - 1) * ∑ j ∈ Finset.Ico k K_start, ε ^ (-(j - k)) := by
    calc |∑ j ∈ Finset.Ico k K_start, _|
        ≤ ∑ j ∈ Finset.Ico k K_start, |(d j : ℝ) * ε ^ (-(j - k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Ico k K_start, ((m : ℝ) - 1) * ε ^ (-(j - k)) :=
          Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, abs_of_pos (zpow_pos hεpos _)]
            exact mul_le_mul_of_nonneg_right (hd j) (zpow_nonneg hεpos.le _)
      _ = ((m : ℝ) - 1) * ∑ j ∈ Finset.Ico k K_start, ε ^ (-(j - k)) := (Finset.mul_sum _ _ _).symm
  have hIco_sum : ∑ j ∈ Finset.Ico k K_start, ε ^ (-(j - k)) ≤
      ∑ i ∈ Finset.range (K_start - k).toNat, ε ^ (-(i : ℤ)) :=
    le_of_eq (Finset.sum_bij (fun j _ ↦ (j - k).toNat)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_range]; omega)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Ico] at hj₁ hj₂; omega)
      (fun i hi ↦ by rw [Finset.mem_range] at hi; exact ⟨k + i, Finset.mem_Ico.mpr ⟨by omega,
        by omega⟩, by omega⟩)
      (fun j hj ↦ by rw [Finset.mem_Ico] at hj; congr 1; omega))
  have hm1_nn : 0 ≤ (m : ℝ) - 1 := by linarith [show (3 : ℝ) ≤ m by exact_mod_cast hm]
  exact hsum_abs.trans (mul_le_mul_of_nonneg_left
    (hIco_sum.trans (sum_zpow_neg_bound h1 _)) hm1_nn)

private lemma greedyRemAt_const_diff_imp_zero {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {K₀ : ℤ} (hK₀_eq : greedyRemAt ε γ K₀ - greedyRemAt ε α K₀ = ε - (m - 1 : ℝ))
    (hK₀_two : ∀ k ≤ K₀, greedyRemAt ε γ k - greedyRemAt ε α k ∈
      ({ε - (m - 1 : ℝ), -(ε - (m - 1 : ℝ))} : Set ℝ)) :
    ∀ k ≤ K₀, greedyRemAt ε α k = 0 ∧ greedyRemAt ε γ k = ε - (m - 1 : ℝ) ∧
      greedyDigitAt ε α (k - 1) = 0 ∧ greedyDigitAt ε γ (k - 1) = m - 2 := by
  have hirr := irrational_of_sq_eq h1 hsq
  have htwo_eps : ∀ z : ℤ, 2 * ε - 2 * (m - 1 : ℝ) ≠ z := fun z hz ↦
    hirr ⟨(z + 2 * (m - 1) : ℤ) / 2, by push_cast; linarith⟩
  have hstep_n : ∀ n : ℕ,
      greedyRemAt ε γ (K₀ - n) - greedyRemAt ε α (K₀ - n) = ε - (m - 1 : ℝ) := fun n ↦ by
    induction n with
    | zero => simpa using hK₀_eq
    | succ n ih =>
      rw [Nat.cast_succ, show K₀ - (n + 1 : ℤ) = (K₀ - n) - 1 by omega]
      have ha := greedyDigitAt_add_greedyRemAt h1 hα (K₀ - n)
      have hg := greedyDigitAt_add_greedyRemAt h1 hγ (K₀ - n)
      have hmul_ε : ε * (greedyRemAt ε γ (K₀ - n) - greedyRemAt ε α (K₀ - n)) =
          ((m : ℝ) - 2) + (ε - (m - 1 : ℝ)) := by rw [ih]; linear_combination hsq
      rcases hK₀_two (K₀ - n - 1) (by omega) with hpos | hneg
      · exact hpos
      · exfalso
        have hneg' : greedyRemAt ε γ (K₀ - ↑n - 1) - greedyRemAt ε α (K₀ - ↑n - 1) =
            -(ε - (↑m - 1)) := hneg
        refine htwo_eps
          (greedyDigitAt ε γ (K₀ - n - 1) - greedyDigitAt ε α (K₀ - n - 1) - (m - 2)) ?_
        push_cast; linarith
  have hconst : ∀ k ≤ K₀, greedyRemAt ε γ k - greedyRemAt ε α k = ε - (m - 1 : ℝ) := fun k hk ↦ by
    have h := hstep_n (K₀ - k).toNat; rwa [show K₀ - ((K₀ - k).toNat : ℤ) = k by omega] at h
  have hα_zero_step : ∀ k ≤ K₀, greedyDigitAt ε α (k - 1) = 0 ∧
      greedyRemAt ε α (k - 1) = ε * greedyRemAt ε α k := fun k hk ↦ by
    have hεpos : 0 < ε := zero_lt_one.trans h1
    have hlt_inv : greedyRemAt ε α k < ε⁻¹ := by
      linarith [(greedyRemAt_mem_Ico h1 hγ k).2, hconst k hk, inv_eq_trace_sub hεpos.ne' hsq]
    have hlt1 : ε * greedyRemAt ε α k < 1 := by
      have := mul_lt_mul_of_pos_left hlt_inv hεpos; rwa [mul_inv_cancel₀ hεpos.ne'] at this
    have hd : greedyDigitAt ε α (k - 1) = 0 := by
      rw [greedyDigitAt_sub_one, Int.floor_eq_zero_iff]
      exact ⟨mul_nonneg hεpos.le (greedyRemAt_mem_Ico h1 hα k).1, hlt1⟩
    have hr := greedyDigitAt_add_greedyRemAt h1 hα k
    rw [hd, Int.cast_zero, zero_add] at hr; exact ⟨hd, hr⟩
  have hα_pow : ∀ n : ℕ, greedyRemAt ε α (K₀ - n) = ε ^ n * greedyRemAt ε α K₀ := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, show K₀ - (n + 1 : ℤ) = (K₀ - n) - 1 by omega,
        (hα_zero_step (K₀ - n) (by omega)).2, ih, pow_succ', mul_assoc]
  have hα_K₀ : greedyRemAt ε α K₀ = 0 := by
    by_contra hne
    have hpos := lt_of_le_of_ne (greedyRemAt_mem_Ico h1 hα K₀).1 (Ne.symm hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (greedyRemAt ε α K₀)⁻¹ h1
    have hlt1 := (greedyRemAt_mem_Ico h1 hα (K₀ - n)).2; rw [hα_pow n] at hlt1
    have hmul := mul_lt_mul_of_pos_right hn hpos; rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith
  have hα_all : ∀ k ≤ K₀, greedyRemAt ε α k = 0 := fun k hk ↦ by
    have h := hα_pow (K₀ - k).toNat
    rwa [show K₀ - ((K₀ - k).toNat : ℤ) = k by omega, hα_K₀, mul_zero] at h
  intro k hk
  refine ⟨hα_all k hk, by linarith [hconst k hk, hα_all k hk], (hα_zero_step k hk).1, ?_⟩
  have hg := greedyDigitAt_add_greedyRemAt h1 hγ k
  have hγk : greedyRemAt ε γ k = ε - (m - 1 : ℝ) := by linarith [hconst k hk, hα_all k hk]
  have hγk1 : greedyRemAt ε γ (k - 1) = ε - (m - 1 : ℝ) := by
    linarith [hconst (k - 1) (by omega), hα_all (k - 1) (by omega)]
  rw [hγk, hγk1, mul_sub, ← sq, hsq] at hg
  exact Int.cast_injective (by push_cast; linarith :
    (greedyDigitAt ε γ (k - 1) : ℝ) = (m - 2 : ℤ))

/-- Dichotomy for two positive numbers `α, γ` with `γ - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ)`:
either their greedy remainders and digits coincide eventually, or one has an eventually-`0` tail
while the other has an eventually-`(ε - (m - 1))` remainder tail (so both lie in `ℤ[ε]`). -/
theorem greedyRemAt_eventually_eq_or_zero_tail_of_sub_mem_adjoin {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hm : 3 ≤ m) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    (hsub : γ - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ)) :
    (∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε γ k = greedyRemAt ε α k ∧
      greedyDigitAt ε γ k = greedyDigitAt ε α k) ∨
    ((∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε α k = 0 ∧ greedyRemAt ε γ k = ε - (m - 1 : ℝ) ∧
        greedyDigitAt ε α (k - 1) = 0 ∧ greedyDigitAt ε γ (k - 1) = m - 2) ∨
     (∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε γ k = 0 ∧ greedyRemAt ε α k = ε - (m - 1 : ℝ) ∧
        greedyDigitAt ε γ (k - 1) = 0 ∧ greedyDigitAt ε α (k - 1) = m - 2)) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hεne : ε ≠ 0 := hεpos.ne'
  obtain ⟨u₀, v₀, hsub_eq⟩ := (mem_adjoin_int_iff hsq).mp hsub
  set K_start := max (greedyStartExp ε α) (greedyStartExp ε γ) + 1
  have hdiff_eq : ∀ k ≤ K_start, greedyRemAt ε γ k - greedyRemAt ε α k =
      ε ^ (-k) * ((u₀ : ℝ) + (v₀ : ℝ) * ε) - ∑ j ∈ Finset.Ico k K_start,
        ((greedyDigitAt ε γ j - greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (j - k) := fun k _ ↦ by
    have hα_eq' := greedyRemAt_eq_adjoin_formula h1 hα (k := k)
      (by omega : greedyStartExp ε α + 1 ≤ K_start)
    have hγ_eq' := greedyRemAt_eq_adjoin_formula h1 hγ (k := k)
      (by omega : greedyStartExp ε γ + 1 ≤ K_start)
    have hsub_sum : (∑ j ∈ Finset.Ico k K_start, (greedyDigitAt ε γ j : ℝ) * ε ^ j) -
          (∑ j ∈ Finset.Ico k K_start, (greedyDigitAt ε α j : ℝ) * ε ^ j) =
        ∑ j ∈ Finset.Ico k K_start,
          ((greedyDigitAt ε γ j - greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ j := by
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ ↦ by push_cast; ring
    have hmul : ε ^ k * (greedyRemAt ε γ k - greedyRemAt ε α k) = ((u₀ : ℝ) + (v₀ : ℝ) * ε) -
        ∑ j ∈ Finset.Ico k K_start,
          ((greedyDigitAt ε γ j - greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ j := by
      linarith [hsub_eq, hα_eq', hγ_eq', hsub_sum]
    have hmul2 := congrArg (ε ^ (-k) * ·) hmul
    rw [← mul_assoc, ← zpow_add₀ hεne, neg_add_cancel, zpow_zero, one_mul, mul_sub,
      Finset.mul_sum] at hmul2
    rw [hmul2]; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← zpow_add₀ hεne, show -k + j = j - k by omega]
  let B := |(u₀ : ℝ) + (v₀ : ℝ) * ε⁻¹|
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℤ, K₀ ≤ K_start ∧
      ∀ k ≤ K₀, ε ^ k * B < 2 * (ε - ε⁻¹) - (1 + ((m : ℝ) - 1) * (ε / (ε - 1))) := by
    have htend := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hεpos.le)
      (inv_lt_one_of_one_lt₀ h1)).mul_const B
    rw [zero_mul, Metric.tendsto_atTop] at htend
    obtain ⟨N, hN⟩ := htend _ (sub_pos.mpr (two_mul_sub_inv_gt_bound h1 hm hsq))
    refine ⟨min K_start (-(N : ℤ)), min_le_left _ _, fun k hk ↦ ?_⟩
    have hdist := hN (-k).toNat (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg (inv_nonneg.mpr hεpos.le) _)
      (abs_nonneg _)), inv_pow, ← zpow_natCast, ← zpow_neg,
      show -((-k).toNat : ℤ) = k by omega] at hdist
    exact hdist
  have hfive : ∀ k ≤ K₀, greedyRemAt ε γ k - greedyRemAt ε α k ∈
      ({0, ε⁻¹, -ε⁻¹, ε - (m - 1 : ℝ), -(ε - (m - 1 : ℝ))} : Set ℝ) := by
    intro k hk
    have hΔ_mem : greedyRemAt ε γ k - greedyRemAt ε α k ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
      rw [hdiff_eq k (hk.trans hK₀.1)]
      have hpow_m := mem_adjoin_int_of_finite_base_expansion h1 hsq {-k} (fun _ ↦ 1)
      simp only [Finset.sum_singleton, Int.cast_one, one_mul] at hpow_m
      refine sub_mem (mul_mem hpow_m ((mem_adjoin_int_iff hsq).mpr ⟨u₀, v₀, rfl⟩))
        (sum_mem fun j _ ↦ ?_)
      have hj_m := mem_adjoin_int_of_finite_base_expansion h1 hsq {j - k}
        (fun _ ↦ greedyDigitAt ε γ j - greedyDigitAt ε α j)
      simpa using hj_m
    obtain ⟨u, v, huv⟩ := (mem_adjoin_int_iff hsq).mp hΔ_mem
    have habs_lt : |(u : ℝ) + (v : ℝ) * ε| < 1 := by
      rw [← huv, abs_lt]
      exact ⟨by linarith [(greedyRemAt_mem_Ico h1 hα k).2, (greedyRemAt_mem_Ico h1 hγ k).1],
        by linarith [(greedyRemAt_mem_Ico h1 hγ k).2, (greedyRemAt_mem_Ico h1 hα k).1]⟩
    have hconj := conj_eq_of_eq_zpow_mul_sub_sum h1 hsq (Finset.Ico k K_start)
      (fun j ↦ greedyDigitAt ε γ j - greedyDigitAt ε α j) (fun j ↦ j - k)
      (huv.symm.trans (hdiff_eq k (hk.trans hK₀.1)))
    have hw_bound : |(u : ℝ) + (v : ℝ) * ε⁻¹| ≤ ε ^ k * B + ((m : ℝ) - 1) * (ε / (ε - 1)) := by
      rw [hconj, neg_neg]
      have htri : |ε ^ k * ((u₀ : ℝ) + (v₀ : ℝ) * ε⁻¹) -
            ∑ j ∈ Finset.Ico k K_start,
              ((greedyDigitAt ε γ j - greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (-(j - k))| ≤
          ε ^ k * B + |∑ j ∈ Finset.Ico k K_start,
              ((greedyDigitAt ε γ j - greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (-(j - k))| :=
        (abs_sub _ _).trans (by rw [abs_mul, abs_of_pos (zpow_pos hεpos k)])
      have hdig := sum_Ico_digits_conj_bound h1 hm (K_start := K_start) (k := k)
        (fun j ↦ greedyDigitAt ε γ j - greedyDigitAt ε α j) fun j ↦ by
        have hfloor_m : ⌊ε⌋ = m - 1 := floor_eq_trace_sub_one h1 hsq
        have ha0 : (0 : ℝ) ≤ greedyDigitAt ε α j := by exact_mod_cast greedyDigitAt_nonneg h1 hα j
        have ha1 : (greedyDigitAt ε α j : ℝ) ≤ m - 1 := by
          exact_mod_cast hfloor_m ▸ greedyDigitAt_le_floor h1 hα j
        have hg0 : (0 : ℝ) ≤ greedyDigitAt ε γ j := by exact_mod_cast greedyDigitAt_nonneg h1 hγ j
        have hg1 : (greedyDigitAt ε γ j : ℝ) ≤ m - 1 := by
          exact_mod_cast hfloor_m ▸ greedyDigitAt_le_floor h1 hγ j
        rw [abs_le]; push_cast; exact ⟨by linarith, by linarith⟩
      linarith
    have hgap : 0 < ε - ε⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ h1).trans h1)
    have hv_bound : |(v : ℝ)| * (ε - ε⁻¹) < 2 * (ε - ε⁻¹) := by
      rw [show |(v : ℝ)| * (ε - ε⁻¹) =
          |((u : ℝ) + (v : ℝ) * ε) - ((u : ℝ) + (v : ℝ) * ε⁻¹)| by
        rw [show ((u : ℝ) + (v : ℝ) * ε) - ((u : ℝ) + (v : ℝ) * ε⁻¹) = (v : ℝ) * (ε - ε⁻¹) by ring,
          abs_mul, abs_of_pos hgap]]
      have := (abs_sub _ _).trans_lt (add_lt_add_of_lt_of_le habs_lt hw_bound)
      linarith [hK₀.2 k hk]
    have hv_int : |v| < 2 := by exact_mod_cast lt_of_mul_lt_mul_right hv_bound hgap.le
    rw [abs_lt] at hv_int
    have h_v1 : ∀ u' : ℤ, |(u' : ℝ) + ε| < 1 →
        (u' : ℝ) + ε ∈ ({-ε⁻¹, ε - (m - 1 : ℝ)} : Set ℝ) := fun u' hu' ↦ by
      have hu_gt : -m - 1 < u' := by
        exact_mod_cast (by linarith [(abs_lt.mp hu').1, lt_trace h1 hsq] : (-m - 1 : ℝ) < u')
      have hu_lt : u' < 2 - m := by
        exact_mod_cast (by linarith [(abs_lt.mp hu').2, trace_sub_one_lt h1 hsq] : (u' : ℝ) < 2 - m)
      rcases show u' = -m ∨ u' = -(m - 1) by omega with rfl | rfl
      · left; push_cast; linarith [inv_eq_trace_sub hεne hsq]
      · right; simp only [Set.mem_singleton_iff]; push_cast; ring
    rcases show v = -1 ∨ v = 0 ∨ v = 1 by omega with rfl | rfl | rfl
    · rw [huv]; rcases h_v1 (-u) (by
        rw [Int.cast_neg, show -(u : ℝ) + ε = -((u : ℝ) + (-1 : ℤ) * ε) by push_cast; ring,
          abs_neg]; exact habs_lt) with hneg | hneg
      · right; left; push_cast at hneg ⊢; linarith
      · right; right; right; right; simp only [Set.mem_singleton_iff] at hneg ⊢
        push_cast at hneg ⊢; linarith
    · rw [Int.cast_zero, zero_mul, add_zero] at habs_lt
      have hu_int : |u| < 1 := by exact_mod_cast habs_lt
      rw [abs_lt] at hu_int; left; rw [huv, show u = 0 by omega]; simp
    · rw [huv]; rcases h_v1 u (by simpa using habs_lt) with hpos | hpos
      · right; right; left; push_cast at hpos ⊢; linarith
      · right; right; right; left; simp only [Set.mem_singleton_iff] at hpos ⊢
        push_cast at hpos ⊢; linarith
  by_cases hhit : ∃ K ≤ K₀, greedyRemAt ε γ K = greedyRemAt ε α K
  · left; obtain ⟨K, _, hK⟩ := hhit
    have hrem : ∀ n : ℕ, greedyRemAt ε γ (K - n) = greedyRemAt ε α (K - n) := fun n ↦ by
      induction n with | zero => simpa using hK | succ n ih =>
        rw [Nat.cast_succ, show K - (n + 1 : ℤ) = (K - n) - 1 by omega,
          greedyRemAt_sub_one h1 hγ, greedyRemAt_sub_one h1 hα, ih]
    refine ⟨K - 1, fun k hk ↦ ?_⟩
    have h0 := hrem (K - k).toNat; have h1' := hrem (K - (k + 1)).toNat
    rw [show K - ((K - k).toNat : ℤ) = k by omega] at h0
    rw [show K - ((K - (k + 1)).toNat : ℤ) = k + 1 by omega] at h1'
    exact ⟨h0, by rw [greedyDigitAt_def, greedyDigitAt_def, h1']⟩
  · right
    have hirr := irrational_of_sq_eq h1 hsq
    have hnot_int : ∀ x ∈ ({ε⁻¹, -ε⁻¹, ε - (m - 1 : ℝ), -(ε - (m - 1 : ℝ))} : Set ℝ),
        ∀ z : ℤ, x ≠ z := fun x hx z hz ↦ by
      rcases hx with rfl | rfl | rfl | rfl
      · exact hirr ⟨(m - z : ℤ), by push_cast; linarith [inv_eq_trace_sub hεne hsq]⟩
      · exact hirr ⟨(m + z : ℤ), by push_cast; linarith [inv_eq_trace_sub hεne hsq]⟩
      · exact hirr ⟨(m - 1 + z : ℤ), by push_cast; linarith⟩
      · exact hirr ⟨(m - 1 - z : ℤ), by push_cast; linarith⟩
    have hstep_not_pm_inv : ∀ k ≤ K₀, ∀ s : ℝ, s = 1 ∨ s = -1 →
        greedyRemAt ε γ k - greedyRemAt ε α k ≠ s * ε⁻¹ := fun k hk s hs hΔ_eq ↦ by
      have hstep := congrArg₂ (· - ·) (greedyDigitAt_add_greedyRemAt h1 hγ k)
        (greedyDigitAt_add_greedyRemAt h1 hα k)
      have hεmul : ε * greedyRemAt ε γ k - ε * greedyRemAt ε α k = s := by
        rw [← mul_sub, hΔ_eq, mul_left_comm, mul_inv_cancel₀ hεne, mul_one]
      have hΔ : greedyRemAt ε γ (k - 1) - greedyRemAt ε α (k - 1) =
          (((if s = 1 then 1 else -1) -
            (greedyDigitAt ε γ (k - 1) - greedyDigitAt ε α (k - 1)) : ℤ) : ℝ) := by
        rcases hs with rfl | rfl
        · simp only [↓reduceIte]; push_cast; linarith [hstep, hεmul]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp only [hne, ↓reduceIte]; push_cast; linarith [hstep, hεmul]
      rcases hfive (k - 1) (by omega) with h0 | h1' | h2' | h3' | h4'
      · exact hhit ⟨k - 1, by omega, sub_eq_zero.mp h0⟩
      · exact hnot_int _ (Or.inl rfl) _ (h1'.symm.trans hΔ)
      · exact hnot_int _ (Or.inr (Or.inl rfl)) _ (h2'.symm.trans hΔ)
      · exact hnot_int _ (Or.inr (Or.inr (Or.inl rfl))) _ (h3'.symm.trans hΔ)
      · exact hnot_int _ (Or.inr (Or.inr (Or.inr rfl))) _ (h4'.symm.trans hΔ)
    have htwo : ∀ k ≤ K₀, greedyRemAt ε γ k - greedyRemAt ε α k ∈
        ({ε - (m - 1 : ℝ), -(ε - (m - 1 : ℝ))} : Set ℝ) := fun k hk ↦ by
      rcases hfive k hk with h0 | hinv | hninv | htail | hntail
      · exact (hhit ⟨k, hk, sub_eq_zero.mp h0⟩).elim
      · exact (hstep_not_pm_inv k hk 1 (Or.inl rfl) (by simpa using hinv)).elim
      · exact (hstep_not_pm_inv k hk (-1) (Or.inr rfl) (by simpa using hninv)).elim
      · exact Or.inl htail
      · exact Or.inr hntail
    rcases htwo K₀ le_rfl with hpos | hneg
    · left; exact ⟨K₀, greedyRemAt_const_diff_imp_zero h1 hsq hα hγ hpos htwo⟩
    · right; rw [Set.mem_singleton_iff] at hneg
      refine ⟨K₀, greedyRemAt_const_diff_imp_zero h1 hsq hγ hα (by linarith) fun k hk ↦ ?_⟩
      rcases htwo k hk with h | h
      · right; rw [Set.mem_singleton_iff]; linarith
      · left; rw [Set.mem_singleton_iff] at h; linarith

/-- If `α, γ > 0` satisfy `γ - α = (u₀ : ℝ) + (v₀ : ℝ) * ε` and neither has eventually-zero
greedy remainders, then their greedy remainders and digits coincide for all `k ≤ K`. -/
theorem greedyRemAt_eventually_eq_of_sub_mem_adjoin_of_ne_zero {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hm : 3 ≤ m) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {u₀ v₀ : ℤ} (hsub : γ - α = (u₀ : ℝ) + (v₀ : ℝ) * ε)
    (hα_ne : ¬ ∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε α k = 0)
    (hγ_ne : ¬ ∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε γ k = 0) :
    ∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε γ k = greedyRemAt ε α k ∧
      greedyDigitAt ε γ k = greedyDigitAt ε α k := by
  have hmem := (mem_adjoin_int_iff hsq).mpr ⟨u₀, v₀, hsub⟩
  rcases greedyRemAt_eventually_eq_or_zero_tail_of_sub_mem_adjoin h1 hm hsq hα hγ hmem with
    h | ⟨⟨K, hK⟩ | ⟨K, hK⟩⟩
  · exact h
  · exact (hα_ne ⟨K, fun k hk ↦ (hK k hk).1⟩).elim
  · exact (hγ_ne ⟨K, fun k hk ↦ (hK k hk).1⟩).elim

/-- If `α, γ > 0` satisfy `γ - α = (u₀ : ℝ) + (v₀ : ℝ) * ε` and `α ∉ Algebra.adjoin ℤ {ε}`,
then there exists `K : ℤ` such that `greedyRemAt ε γ k = greedyRemAt ε α k` and
`greedyDigitAt ε γ k = greedyDigitAt ε α k` for all `k ≤ K`. -/
theorem greedyRemAt_eventually_eq_of_sub_mem_adjoin {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hm : 3 ≤ m) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {α γ : ℝ} (hα : 0 < α) (hγ : 0 < γ)
    {u₀ v₀ : ℤ} (hsub : γ - α = (u₀ : ℝ) + (v₀ : ℝ) * ε)
    (hα_not : α ∉ Algebra.adjoin ℤ ({ε} : Set ℝ)) :
    ∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε γ k = greedyRemAt ε α k ∧
      greedyDigitAt ε γ k = greedyDigitAt ε α k := by
  have hmem := (mem_adjoin_int_iff hsq).mpr ⟨u₀, v₀, hsub⟩
  have hγ_not : γ ∉ Algebra.adjoin ℤ ({ε} : Set ℝ) := fun hγm ↦
    hα_not (by simpa using sub_mem hγm hmem)
  have hfin : ∀ x : ℝ, 0 < x → (∃ K : ℤ, ∀ k ≤ K, greedyRemAt ε x k = 0) →
      x ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := fun x hx ⟨K, hK⟩ ↦ by
    have heq := greedyExpansion_partial_eq h1 hx K
    rw [hK K le_rfl, mul_zero, add_zero] at heq
    rw [heq]; exact mem_adjoin_int_of_finite_base_expansion h1 hsq _ (greedyDigitAt ε x)
  exact greedyRemAt_eventually_eq_of_sub_mem_adjoin_of_ne_zero h1 hm hsq hα hγ hsub
    (fun h ↦ hα_not (hfin α hα h)) (fun h ↦ hγ_not (hfin γ hγ h))

/-- For any lattice element `α = ((a : ℝ) + (b : ℝ) * ε) / p` (`p : ℕ`, `0 < p`, `0 < α`), the
negative-index greedy base-`ε` digit stream `n ↦ greedyDigitAt ε α (-n : ℤ)` is eventually
periodic. -/
theorem eventuallyPeriodic_greedyDigits_of_lattice {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {p : ℕ} (hp : 0 < p) (a b : ℤ)
    {α : ℝ} (hα : 0 < α) (hαeq : α = ((a : ℝ) + (b : ℝ) * ε) / p) :
    IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt ε α (-n : ℤ)) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hεne : ε ≠ 0 := hεpos.ne'
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp
  set K_start := greedyStartExp ε α + 1
  set C : ℝ := |(a : ℝ) + (b : ℝ) * ε⁻¹| + (p : ℝ) * ((m : ℝ) - 1) * (ε / (ε - 1))
  have hcoord : ∀ n : ℕ, ∃ u v : ℤ,
      (p : ℝ) * greedyRemAt ε α (-n : ℤ) = (u : ℝ) + (v : ℝ) * ε ∧
      |(u : ℝ) + (v : ℝ) * ε| < p ∧ |(u : ℝ) + (v : ℝ) * ε⁻¹| ≤ C := by
    intro n
    have hα_eq' := greedyRemAt_eq_adjoin_formula h1 hα (k := (-n : ℤ)) le_rfl
    have hmul : ε ^ (-n : ℤ) * greedyRemAt ε α (-n : ℤ) =
        α - ∑ j ∈ Finset.Ico (-n : ℤ) K_start, (greedyDigitAt ε α j : ℝ) * ε ^ j := by linarith
    have hmul2 := congrArg (fun x ↦ (p : ℝ) * (ε ^ (n : ℤ) * x)) hmul
    have hLHS : (p : ℝ) * (ε ^ (n : ℤ) * (ε ^ (-n : ℤ) * greedyRemAt ε α (-n : ℤ))) =
        (p : ℝ) * greedyRemAt ε α (-n : ℤ) := by
      rw [← mul_assoc (ε ^ (n : ℤ)), ← zpow_add₀ hεne, add_neg_cancel, zpow_zero, one_mul]
    have hpa : (p : ℝ) * α = (a : ℝ) + (b : ℝ) * ε := by rw [hαeq, mul_div_cancel₀ _ hp_pos.ne']
    have hRHS : (p : ℝ) * (ε ^ (n : ℤ) * (α - ∑ j ∈ Finset.Ico (-n : ℤ) K_start,
          (greedyDigitAt ε α j : ℝ) * ε ^ j)) =
        ε ^ (n : ℤ) * ((a : ℝ) + (b : ℝ) * ε) - ∑ j ∈ Finset.Ico (-n : ℤ) K_start,
          ((p * greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (j + n) := by
      simp only [mul_sub]
      rw [mul_left_comm (p : ℝ) (ε ^ (n : ℤ)) α, hpa, Finset.mul_sum, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; rw [mul_left_comm (ε ^ (n : ℤ)), ← zpow_add₀ hεne, add_comm j n]; ring
    have hpr_eq := hLHS.symm.trans (hmul2.trans hRHS)
    have hpr_mem : (p : ℝ) * greedyRemAt ε α (-n : ℤ) ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
      rw [hpr_eq]
      have hpow_m := mem_adjoin_int_of_finite_base_expansion h1 hsq {(n : ℤ)} (fun _ ↦ 1)
      simp only [Finset.sum_singleton, Int.cast_one, one_mul] at hpow_m
      refine sub_mem (mul_mem hpow_m ((mem_adjoin_int_iff hsq).mpr ⟨a, b, rfl⟩))
        (sum_mem fun j _ ↦ ?_)
      have hj_m := mem_adjoin_int_of_finite_base_expansion h1 hsq {j + n}
        (fun _ ↦ (p : ℤ) * greedyDigitAt ε α j)
      simpa using hj_m
    obtain ⟨u, v, huv⟩ := (mem_adjoin_int_iff hsq).mp hpr_mem
    refine ⟨u, v, huv, ?_, ?_⟩
    · have hm' := greedyRemAt_mem_Ico h1 hα (-n : ℤ)
      rw [← huv, abs_of_nonneg (mul_nonneg hp_pos.le hm'.1)]
      exact (mul_lt_iff_lt_one_right hp_pos).mpr hm'.2
    · have hconj := conj_eq_of_eq_zpow_mul_sub_sum h1 hsq (Finset.Ico (-n : ℤ) K_start)
        (fun j ↦ (p : ℤ) * greedyDigitAt ε α j) (fun j ↦ j + n) (huv.symm.trans hpr_eq)
      rw [hconj]
      have hpow_le : ε ^ (-(n : ℤ)) ≤ 1 := by
        rw [zpow_neg, zpow_natCast]; exact inv_le_one_of_one_le₀ (one_le_pow₀ h1.le)
      have hfst : |ε ^ (-(n : ℤ)) * ((a : ℝ) + (b : ℝ) * ε⁻¹)| ≤ |(a : ℝ) + (b : ℝ) * ε⁻¹| := by
        rw [abs_mul, abs_of_pos (zpow_pos hεpos _)]
        exact mul_le_of_le_one_left (abs_nonneg _) hpow_le
      have hsum_eq : ∑ j ∈ Finset.Ico (-n : ℤ) K_start,
            ((p * greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (-(j + n)) =
          (p : ℝ) * ∑ j ∈ Finset.Ico (-n : ℤ) K_start,
            (greedyDigitAt ε α j : ℝ) * ε ^ (-(j - (-n : ℤ))) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        push_cast; rw [show -(j - (-n : ℤ)) = -(j + n) by omega]; ring
      have hsnd : |∑ j ∈ Finset.Ico (-n : ℤ) K_start,
            ((p * greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (-(j + n))| ≤
          (p : ℝ) * ((m : ℝ) - 1) * (ε / (ε - 1)) := by
        rw [hsum_eq, abs_mul, abs_of_pos hp_pos, mul_assoc]
        refine mul_le_mul_of_nonneg_left (sum_Ico_digits_conj_bound h1 hm _ fun j ↦ ?_) hp_pos.le
        have hm3r : (3 : ℝ) ≤ m := by exact_mod_cast hm
        have ha0 : (0 : ℝ) ≤ greedyDigitAt ε α j := by exact_mod_cast greedyDigitAt_nonneg h1 hα j
        have ha1 : (greedyDigitAt ε α j : ℝ) ≤ m - 1 := by
          exact_mod_cast (floor_eq_trace_sub_one h1 hsq) ▸ greedyDigitAt_le_floor h1 hα j
        rw [abs_le]; exact ⟨by linarith, ha1⟩
      linarith [abs_sub (ε ^ (-(n : ℤ)) * ((a : ℝ) + (b : ℝ) * ε⁻¹))
        (∑ j ∈ Finset.Ico (-n : ℤ) K_start, ((p * greedyDigitAt ε α j : ℤ) : ℝ) * ε ^ (-(j + n)))]
  choose u v huv huv1 huv2 using hcoord
  have hgap : 0 < ε - ε⁻¹ := sub_pos.mpr ((inv_lt_one_of_one_lt₀ h1).trans h1)
  let M_v : ℤ := ⌈((p : ℝ) + C) / (ε - ε⁻¹)⌉
  let M_u : ℤ := ⌈(p : ℝ) + (M_v : ℝ) * ε⌉; let M : ℤ := max M_u M_v
  have hbox : ∀ n : ℕ, u n ∈ Finset.Icc (-M) M ∧ v n ∈ Finset.Icc (-M) M := fun n ↦ by
    have hv_le : |(v n : ℝ)| ≤ (M_v : ℝ) := by
      have hmul : |(v n : ℝ)| * (ε - ε⁻¹) ≤ (p : ℝ) + C := by
        rw [show |(v n : ℝ)| * (ε - ε⁻¹) =
            |((u n : ℝ) + (v n : ℝ) * ε) - ((u n : ℝ) + (v n : ℝ) * ε⁻¹)| by
          rw [show ((u n : ℝ) + (v n : ℝ) * ε) - ((u n : ℝ) + (v n : ℝ) * ε⁻¹) =
              (v n : ℝ) * (ε - ε⁻¹) by ring, abs_mul, abs_of_pos hgap]]
        exact (abs_sub _ _).trans (add_le_add (huv1 n).le (huv2 n))
      exact ((le_div_iff₀ hgap).mpr hmul).trans (Int.le_ceil _)
    have hu_le : |(u n : ℝ)| ≤ (M_u : ℝ) := by
      calc |(u n : ℝ)| = |((u n : ℝ) + (v n : ℝ) * ε) - (v n : ℝ) * ε| := by ring_nf
        _ ≤ |(u n : ℝ) + (v n : ℝ) * ε| + |(v n : ℝ) * ε| := abs_sub _ _
        _ ≤ (p : ℝ) + (M_v : ℝ) * ε := by
            rw [abs_mul, abs_of_pos hεpos]
            exact add_le_add (huv1 n).le (mul_le_mul_of_nonneg_right hv_le hεpos.le)
        _ ≤ (M_u : ℝ) := Int.le_ceil _
    exact ⟨Finset.mem_Icc.mpr (abs_le.mp ((by exact_mod_cast hu_le : |u n| ≤ M_u).trans
        (le_max_left _ _))),
      Finset.mem_Icc.mpr (abs_le.mp ((by exact_mod_cast hv_le : |v n| ≤ M_v).trans
        (le_max_right _ _)))⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ ↦ (⟨(u n, v n), Finset.mem_product.mpr (hbox n)⟩ :
      ↥(Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M)))
  have hrem_eq : ∀ x y : ℕ, x < y → u x = u y → v x = v y →
      IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt ε α (-n : ℤ)) := fun x y hxy hux huy ↦ by
    have hrxy : greedyRemAt ε α (-x : ℤ) = greedyRemAt ε α (-y : ℤ) := by
      apply mul_left_cancel₀ hp_pos.ne'; rw [huv x, huv y, hux, huy]
    have hrem_t : ∀ t : ℕ, greedyRemAt ε α (-(x + t : ℤ)) = greedyRemAt ε α (-(y + t : ℤ)) := by
      intro t; induction t with
      | zero => simpa using hrxy
      | succ t ih =>
        rw [Nat.cast_succ, show -((x : ℤ) + ((t : ℤ) + 1)) = -((x : ℤ) + t) - 1 by omega,
          show -((y : ℤ) + ((t : ℤ) + 1)) = -((y : ℤ) + t) - 1 by omega,
          greedyRemAt_sub_one h1 hα, greedyRemAt_sub_one h1 hα, ih]
    refine ⟨x + 1, y - x, by omega, fun n hn ↦ ?_⟩
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' hn; dsimp only
    rw [show -((t + (x + 1) + (y - x) : ℕ) : ℤ) = -((y : ℤ) + t) - 1 by omega,
      show -((t + (x + 1) : ℕ) : ℤ) = -((x : ℤ) + t) - 1 by omega,
      greedyDigitAt_sub_one, greedyDigitAt_sub_one, hrem_t t]
  have hpairs : u i = u j ∧ v i = v j := Prod.ext_iff.mp (Subtype.ext_iff.mp heq)
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact hrem_eq i j hlt hpairs.1 hpairs.2
  · exact hrem_eq j i hgt hpairs.1.symm hpairs.2.symm

/-- For any lattice element `α = ((a : ℝ) + (b : ℝ) * ε) / p` (`p : ℕ`, `0 < p`, `0 < α`),
`0 < minimalBasePeriod ε α`. -/
theorem minimalBasePeriod_pos_of_lattice {m : ℤ} {ε : ℝ} (h1 : 1 < ε) (hm : 3 ≤ m)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {p : ℕ} (hp : 0 < p) (a b : ℤ)
    {α : ℝ} (hα : 0 < α) (hαeq : α = ((a : ℝ) + (b : ℝ) * ε) / p) :
    0 < minimalBasePeriod ε α :=
  minimalBasePeriod_pos (eventuallyPeriodic_greedyDigits_of_lattice h1 hm hsq hp a b hα hαeq)

/-- If `P : ℕ` is a period of the eventual tail of `n ↦ greedyDigitAt ε α (-n : ℤ)`, then
`ε ^ P * α - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ)`. -/
theorem pow_mul_sub_mem_adjoin_of_tail_period {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {α : ℝ} (hα : 0 < α) {N P : ℕ}
    (hper : ∀ n ≥ N, greedyDigitAt ε α (-(n + P : ℤ)) = greedyDigitAt ε α (-n : ℤ)) :
    ε ^ P * α - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) := by
  have hεne : ε ≠ 0 := (zero_lt_one.trans h1).ne'; set K : ℤ := 1 - N
  have hrem := hasSum_greedyRemAt h1 hα K
  have hrem_mul : HasSum (fun t : ℕ ↦ (greedyDigitAt ε α (K - 1 - t) : ℝ) *
      ε ^ ((P : ℤ) - (t + 1 : ℤ))) (ε ^ P * greedyRemAt ε α K) :=
    (hrem.mul_left (ε ^ P)).congr_fun fun t ↦ by
      rw [mul_left_comm, ← zpow_natCast ε P, ← zpow_add₀ hεne,
        show (P : ℤ) + -(t + 1 : ℤ) = (P : ℤ) - (t + 1 : ℤ) by omega]
  have hshift := (hasSum_nat_add_iff' P).mpr hrem_mul
  have hshift_eq : (fun t : ℕ ↦ (greedyDigitAt ε α (K - 1 - ((t + P : ℕ) : ℤ)) : ℝ) *
        ε ^ ((P : ℤ) - (((t + P : ℕ) : ℤ) + 1))) =
      fun t : ℕ ↦ (greedyDigitAt ε α (K - 1 - t) : ℝ) * ε ^ (-(t + 1 : ℤ)) := by
    ext t
    rw [show K - 1 - ((t + P : ℕ) : ℤ) = -(((N + t) : ℕ) + (P : ℕ) : ℤ) by dsimp [K]; omega,
      show -(((N + t) : ℕ) + (P : ℕ) : ℤ) = -(((N + t : ℕ) : ℤ) + P) by omega,
      hper (N + t) (by omega), show (-((N + t : ℕ) : ℤ)) = K - 1 - t by dsimp [K]; omega,
      show (P : ℤ) - (((t + P : ℕ) : ℤ) + 1) = -(t + 1 : ℤ) by omega]
  rw [hshift_eq] at hshift
  have huniq := hshift.unique hrem
  have htail_diff : ε ^ P * greedyRemAt ε α K - greedyRemAt ε α K =
      ∑ t ∈ Finset.range P, (greedyDigitAt ε α (K - 1 - t) : ℝ) * ε ^ ((P : ℤ) - (t + 1 : ℤ)) := by
    linarith
  rw [greedyExpansion_partial_eq h1 hα K]
  set S := ∑ j ∈ Finset.Ico K (greedyStartExp ε α + 1), (greedyDigitAt ε α j : ℝ) * ε ^ j
  have hS : ε ^ P * S = ∑ j ∈ Finset.Ico K (greedyStartExp ε α + 1),
      (greedyDigitAt ε α j : ℝ) * ε ^ (j + P) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm, ← zpow_natCast ε P, ← zpow_add₀ hεne, add_comm (P : ℤ) j]
  have hR : ε ^ P * (ε ^ K * greedyRemAt ε α K) - ε ^ K * greedyRemAt ε α K =
      ∑ t ∈ Finset.range P, (greedyDigitAt ε α (K - 1 - t) : ℝ) *
        ε ^ (K + ((P : ℤ) - (t + 1 : ℤ))) := by
    rw [show ε ^ P * (ε ^ K * greedyRemAt ε α K) - ε ^ K * greedyRemAt ε α K =
        ε ^ K * (ε ^ P * greedyRemAt ε α K - greedyRemAt ε α K) by ring,
      htail_diff, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_; rw [mul_left_comm, ← zpow_add₀ hεne]
  rw [show ε ^ P * (S + ε ^ K * greedyRemAt ε α K) - (S + ε ^ K * greedyRemAt ε α K) =
      (ε ^ P * S - S) + (ε ^ P * (ε ^ K * greedyRemAt ε α K) - ε ^ K * greedyRemAt ε α K) by
    ring, hS, hR]
  refine add_mem (sub_mem (sum_mem fun j _ ↦ ?_)
    (mem_adjoin_int_of_finite_base_expansion h1 hsq _ _)) (sum_mem fun t _ ↦ ?_)
  · simpa using mem_adjoin_int_of_finite_base_expansion h1 hsq {j + P} (fun _ ↦ greedyDigitAt ε α j)
  · simpa using mem_adjoin_int_of_finite_base_expansion h1 hsq {K + ((P : ℤ) - (t + 1 : ℤ))}
      (fun _ ↦ greedyDigitAt ε α (K - 1 - t))

/-- Corollary for `minimalBasePeriod`: if the greedy digits of `α > 0` in base `ε` are eventually
periodic, then `ε ^ minimalBasePeriod ε α * α - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ)`. -/
theorem pow_minimalBasePeriod_mul_sub_mem_adjoin {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hsq : ε ^ 2 = (m : ℝ) * ε - 1) {α : ℝ} (hα : 0 < α)
    (hper : IsEventuallyPeriodic (fun n : ℕ ↦ greedyDigitAt ε α (-n : ℤ))) :
    ε ^ minimalBasePeriod ε α * α - α ∈ Algebra.adjoin ℤ ({ε} : Set ℝ) :=
  let ⟨_, _, hN⟩ := hasTailPeriod_minimalBasePeriod hper
  pow_mul_sub_mem_adjoin_of_tail_period h1 hsq hα hN

end QuadraticPisotUnit

section ConcreteWitnesses

/-- The quadratic unit `ε = 2 + Real.sqrt 3` satisfies `ε ^ 2 = 4 * ε - 1`. -/
theorem twoAddSqrtThree_sq :
    (2 + Real.sqrt 3) ^ 2 = ((4 : ℤ) : ℝ) * (2 + Real.sqrt 3) - 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num); push_cast; linear_combination hsq

private lemma one_lt_twoAddSqrtThree : (1 : ℝ) < 2 + Real.sqrt 3 := by linarith [Real.sqrt_nonneg 3]

/-- `Int.ceil (2 + Real.sqrt 3) = 4`. -/
theorem ceil_twoAddSqrtThree : Int.ceil (2 + Real.sqrt 3) = 4 :=
  ceil_eq_trace one_lt_twoAddSqrtThree twoAddSqrtThree_sq

/-- `Int.floor (2 + Real.sqrt 3) = 3`. -/
theorem floor_twoAddSqrtThree : Int.floor (2 + Real.sqrt 3) = 3 :=
  floor_eq_trace_sub_one one_lt_twoAddSqrtThree twoAddSqrtThree_sq

/-- `2 + Real.sqrt 3` is a quadratic Pisot unit (`TauCeti.IsPisot (2 + Real.sqrt 3)`). -/
theorem isPisot_twoAddSqrtThree : TauCeti.IsPisot (2 + Real.sqrt 3) :=
  isPisot_of_sq_eq_mul_sub_one one_lt_twoAddSqrtThree twoAddSqrtThree_sq

/-- For `ε = 2 + Real.sqrt 3` and `α = 1 / 7`, `greedyStartExp ε (1 / 7) = -2`. -/
theorem greedyStartExp_twoAddSqrtThree_one_div_seven :
    greedyStartExp (2 + Real.sqrt 3) (1 / 7) = -2 := by
  set ε : ℝ := 2 + Real.sqrt 3; have h1 := one_lt_twoAddSqrtThree
  have hsqrt_lt : Real.sqrt 3 < 13 / 7 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hsqrt_gt : 12 / 7 < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hinv_eq : ε⁻¹ = 2 - Real.sqrt 3 := by
    have := inv_eq_trace_sub (zero_lt_one.trans h1).ne' twoAddSqrtThree_sq
    dsimp [ε] at this ⊢; push_cast at this; linarith
  have hlow : ε ^ (-2 : ℤ) ≤ 1 / 7 := by
    rw [show (-2 : ℤ) = -(2 : ℕ) by omega, zpow_neg, zpow_natCast, ← inv_pow, hinv_eq]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have : (2 - Real.sqrt 3) ^ 2 = 7 - 4 * Real.sqrt 3 := by linear_combination hsq3
    linarith
  have hhigh : (1 : ℝ) / 7 < ε ^ (-2 + 1 : ℤ) := by
    rw [show (-2 + 1 : ℤ) = -1 by omega, zpow_neg_one, hinv_eq]; linarith
  exact greedyStartExp_eq_of_zpow_le_lt h1 hlow hhigh

/-- The first greedy base-`(2 + Real.sqrt 3)` digits of `1 / 7` at exponents `0, -1, -2, -3` are
`0, 0, 1, 3`. -/
theorem greedyDigits_twoAddSqrtThree_one_div_seven :
    greedyDigitAt (2 + Real.sqrt 3) (1 / 7) 0 = 0 ∧
      greedyDigitAt (2 + Real.sqrt 3) (1 / 7) (-1) = 0 ∧
      greedyDigitAt (2 + Real.sqrt 3) (1 / 7) (-2) = 1 ∧
      greedyDigitAt (2 + Real.sqrt 3) (1 / 7) (-3) = 3 := by
  set ε : ℝ := 2 + Real.sqrt 3; have h1 := one_lt_twoAddSqrtThree
  have hα : (0 : ℝ) < 1 / 7 := by norm_num
  have hstart := greedyStartExp_twoAddSqrtThree_one_div_seven
  have hd0 : greedyDigitAt ε (1 / 7) 0 = 0 :=
    greedyDigitAt_eq_zero_of_greedyStartExp_lt h1 hα (by rw [hstart]; omega)
  have hd1 : greedyDigitAt ε (1 / 7) (-1) = 0 :=
    greedyDigitAt_eq_zero_of_greedyStartExp_lt h1 hα (by rw [hstart]; omega)
  have hr1 : greedyRemAt ε (1 / 7) (-1) = ε / 7 := by
    rw [greedyRemAt_of_greedyStartExp_lt (by rw [hstart]; omega), zpow_neg_one]; field_simp
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hmul1 : ε * greedyRemAt ε (1 / 7) (-1) = 1 + 4 * Real.sqrt 3 / 7 := by
    rw [hr1]; dsimp [ε]; linear_combination hsq3 / 7
  have hd2 : greedyDigitAt ε (1 / 7) (-2) = 1 := by
    rw [show (-2 : ℤ) = (-1) - 1 by omega, greedyDigitAt_sub_one, hmul1, Int.floor_eq_iff]
    have h4lt : Real.sqrt 3 < 7 / 4 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    push_cast; exact ⟨by linarith [Real.sqrt_nonneg 3], by linarith⟩
  have hr2 : greedyRemAt ε (1 / 7) (-2) = 4 * Real.sqrt 3 / 7 := by
    have hstep := greedyDigitAt_add_greedyRemAt h1 hα (-1)
    rw [show (-1 - 1 : ℤ) = -2 by omega, hd2, hmul1] at hstep; push_cast at hstep; linarith
  have hmul2 : ε * greedyRemAt ε (1 / 7) (-2) = (12 + 8 * Real.sqrt 3) / 7 := by
    rw [hr2]; dsimp [ε]; linear_combination 4 * hsq3 / 7
  have hd3 : greedyDigitAt ε (1 / 7) (-3) = 3 := by
    rw [show (-3 : ℤ) = (-2) - 1 by omega, greedyDigitAt_sub_one, hmul2, Int.floor_eq_iff]
    have h9le : 9 / 8 ≤ Real.sqrt 3 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    have hlt16 : Real.sqrt 3 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    push_cast; exact ⟨by linarith, by linarith⟩
  exact ⟨hd0, hd1, hd2, hd3⟩

/-- Sharpness witness for `m = 2`: any real root of `ε ^ 2 = 2 * ε - 1` satisfies `ε = 1`,
hence fails `1 < ε`. -/
theorem not_one_lt_of_sq_eq_two_mul_sub_one {ε : ℝ} (hsq : ε ^ 2 = ((2 : ℤ) : ℝ) * ε - 1) :
    ¬ (1 < ε) := by
  have h0 : (ε - 1) ^ 2 = 0 := by push_cast at hsq; linear_combination hsq
  linarith [sub_eq_zero.mp (sq_eq_zero_iff.mp h0)]

/-- Sharpness witness for `greedyRemAt_eventually_eq_of_sub_mem_adjoin`: when `α ∈ ℤ[ε]` is
allowed (`α = ε - (m - 1)` and `γ = 1`), we have `0 < α`, `0 < γ`, and `γ - α = m - ε ∈ ℤ[ε]`,
yet `greedyRemAt ε γ k ≠ greedyRemAt ε α k` for all `k ≤ 0` and
`greedyDigitAt ε γ k ≠ greedyDigitAt ε α k` for all `k ≤ -1`. -/
theorem exists_pos_sub_mem_adjoin_not_greedyRemAt_eventually_eq {m : ℤ} {ε : ℝ} (h1 : 1 < ε)
    (hm : 3 ≤ m) (hsq : ε ^ 2 = (m : ℝ) * ε - 1) :
    let α : ℝ := ε - (m - 1 : ℝ); let γ : ℝ := 1
    0 < α ∧ 0 < γ ∧ γ - α = (m : ℝ) + (-1 : ℤ) * ε ∧
      (∀ k ≤ 0, greedyRemAt ε γ k ≠ greedyRemAt ε α k) ∧
      (∀ k ≤ -1, greedyDigitAt ε γ k ≠ greedyDigitAt ε α k) := by
  have hεpos : 0 < ε := zero_lt_one.trans h1
  have hα : 0 < ε - (m - 1 : ℝ) := sub_pos.mpr (trace_sub_one_lt h1 hsq)
  have hα_lt1 : ε - (m - 1 : ℝ) < 1 := by linarith [lt_trace h1 hsq]
  have hinv_lt : ε⁻¹ < ε - (m - 1 : ℝ) := by
    rw [inv_eq_trace_sub hεpos.ne' hsq]
    have hm3 : (3 : ℝ) ≤ m := by exact_mod_cast hm
    have h2lt : (2 : ℝ) < ε := by linarith [trace_sub_one_lt h1 hsq]
    nlinarith [mul_inv_cancel₀ hεpos.ne']
  have hstart_α : greedyStartExp ε (ε - (m - 1 : ℝ)) = -1 :=
    greedyStartExp_eq_of_zpow_le_lt h1 (by rw [zpow_neg_one]; exact hinv_lt.le)
      (by simpa using hα_lt1)
  have hstart_γ : greedyStartExp ε 1 = 0 :=
    greedyStartExp_eq_of_zpow_le_lt h1 (by simp) (by simpa using h1)
  have hr_γ : ∀ k ≤ 0, greedyRemAt ε 1 k = 0 := fun k hk ↦ by
    have h0 : greedyRemAt ε 1 0 = 0 := by
      rw [show (0 : ℤ) = 1 - 1 by omega, greedyRemAt_sub_one h1 one_pos,
        greedyRemAt_of_greedyStartExp_lt (by rw [hstart_γ]; omega), zpow_one,
        mul_div_cancel₀ _ hεpos.ne', Int.fract_one]
    have hrec : ∀ n : ℕ, greedyRemAt ε 1 (-n : ℤ) = 0 := fun n ↦ by
      induction n with | zero => simpa using h0 | succ n ih =>
        rw [Nat.cast_succ, show -(n + 1 : ℤ) = (-n : ℤ) - 1 by omega,
          greedyRemAt_sub_one h1 one_pos, ih, mul_zero, Int.fract_zero]
    have h := hrec (-k).toNat; rwa [show -((-k).toNat : ℤ) = k by omega] at h
  have hr_α : ∀ k ≤ 0, greedyRemAt ε (ε - (m - 1 : ℝ)) k = ε - (m - 1 : ℝ) := fun k hk ↦ by
    have h0 : greedyRemAt ε (ε - (m - 1 : ℝ)) 0 = ε - (m - 1 : ℝ) := by
      rw [greedyRemAt_of_greedyStartExp_lt (by rw [hstart_α]; omega), zpow_zero, div_one]
    have hrec : ∀ n : ℕ, greedyRemAt ε (ε - (m - 1 : ℝ)) (-n : ℤ) = ε - (m - 1 : ℝ) := fun n ↦ by
      induction n with | zero => simpa using h0 | succ n ih =>
        rw [Nat.cast_succ, show -(n + 1 : ℤ) = (-n : ℤ) - 1 by omega,
          greedyRemAt_sub_one h1 hα, ih, show ε * (ε - (m - 1 : ℝ)) =
            (ε - (m - 1 : ℝ)) + ((m - 2 : ℤ) : ℝ) by push_cast; linear_combination hsq,
          Int.fract_add_intCast, Int.fract_eq_self]; exact ⟨hα.le, hα_lt1⟩
    have h := hrec (-k).toNat; rwa [show -((-k).toNat : ℤ) = k by omega] at h
  refine ⟨hα, one_pos, by push_cast; ring, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [hr_γ k hk, hr_α k hk]; exact hα.ne
  · rw [show k = (k + 1) - 1 by omega, greedyDigitAt_sub_one, greedyDigitAt_sub_one,
      hr_γ (k + 1) (by omega), hr_α (k + 1) (by omega), mul_zero, Int.floor_zero,
      show ε * (ε - (m - 1 : ℝ)) = (ε - (m - 1 : ℝ)) + ((m - 2 : ℤ) : ℝ) by
        push_cast; linear_combination hsq,
      Int.floor_add_intCast, Int.floor_eq_zero_iff.mpr ⟨hα.le, hα_lt1⟩, zero_add]
    exact_mod_cast (by omega : (0 : ℤ) ≠ m - 2)

end ConcreteWitnesses

end PisotExpansion
