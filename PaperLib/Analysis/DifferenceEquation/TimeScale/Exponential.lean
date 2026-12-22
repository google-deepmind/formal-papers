module

public import PaperLib.Analysis.DifferenceEquation.TimeScale.Integral
public import PaperLib.Analysis.DifferenceEquation.TimeScale.Regressive

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# The Time-Scale Exponential Function and Variation of Parameters

This module constructs Stefan Hilger's real time-scale exponential function `e_p(t, s)` on an
arbitrary time scale `𝕋`, establishes its semigroup, jump, regularity, differential, uniqueness,
and circle-group homomorphism laws, specializes it to `ℝ`, `hℤ`, and `ℤ` (including the sharpness
witness `p ≡ -1` on `ℤ`), and proves the forward and backward variation-of-parameters formulas
together with compact-interval Duhamel kernel bounds.

## Main definitions and results

* `PaperLib.Analysis.TimeScale.exp`: the real time-scale exponential function `e_p(t, s) = (-1) ^
  n_p(t, s) * exp(∫_s^t ξ^re_μ(p)(τ) Δτ)`, together with `exp_self`, `exp_zero`, `exp_ne_zero`,
  `abs_exp`, `exp_pos_of_pos_on_ico`, `IsPosRegressive.exp_pos`, `exp_congr`, `exp_subinterval_eq`,
  and `exp_kappaTimeScale_eq`.
* `PaperLib.Analysis.TimeScale.IsRegressive.exp_mul_exp`,
  `PaperLib.Analysis.TimeScale.IsRegressive.exp_swap`,
  `PaperLib.Analysis.TimeScale.IsRegressive.exp_sigma_left`: Chasles semigroup law `e_p(t, r) e_p(r,
  s) = e_p(t, s)`, argument-inversion law `e_p(s, t) = e_p(t, s)⁻¹`, and forward-jump relation
  `e_p(σ(t), s) = (1 + μ(t) p(t)) e_p(t, s)`.
* `PaperLib.Analysis.TimeScale.IsRegressive.continuousOn_exp_left`,
  `PaperLib.Analysis.TimeScale.IsRegressive.hasDeltaDerivAt_exp_left`,
  `PaperLib.Analysis.TimeScale.IsRegressive.deltaDeriv_exp_left`,
  `PaperLib.Analysis.TimeScale.IsRegressive.isCrdDelta_exp_left`,
  `PaperLib.Analysis.TimeScale.isCrdDelta2_exp_const_left`,
  `PaperLib.Analysis.TimeScale.deltaDeriv2_exp_const_left`,
  `PaperLib.Analysis.TimeScale.IsRegressive.eq_mul_exp_of_deltaDeriv_eq`: continuity, first and
  constant-coefficient second delta derivatives, and global uniqueness for the homogeneous linear
  initial value problem `y^Δ(t) = p(t) y(t)`.
* `PaperLib.Analysis.TimeScale.IsRegressive.exp_circleAdd`,
  `PaperLib.Analysis.TimeScale.IsRegressive.exp_circleNeg`,
  `PaperLib.Analysis.TimeScale.IsRegressive.exp_circleNeg_eq_inv`,
  `PaperLib.Analysis.TimeScale.IsRegressive.exp_circleSub`,
  `PaperLib.Analysis.TimeScale.IsRegressive.continuousOn_exp_right`,
  `PaperLib.Analysis.TimeScale.IsRegressive.hasDeltaDerivAt_exp_right`,
  `PaperLib.Analysis.TimeScale.IsRegressive.deltaDeriv_exp_right`,
  `PaperLib.Analysis.TimeScale.IsRegressive.isCrdDelta_exp_right`: Hilger circle-group homomorphism
  identities and right-argument delta derivative `(e_p(t₀, ·))^Δ(t) = -p(t) e_p(t₀, σ(t))`.
* `PaperLib.Analysis.TimeScale.exp_real`, `PaperLib.Analysis.TimeScale.exp_real_const`,
  `PaperLib.Analysis.TimeScale.exp_step_const`,
  `PaperLib.Analysis.TimeScale.deltaDeriv_int_eq_neg_iff`,
  `PaperLib.Analysis.TimeScale.not_exists_deltaDeriv_int_eq_neg_self`: canonical evaluations on `ℝ`
  and `hℤ` and nonexistence of global solutions to `y^Δ = -y`, `y(0) = 1` on `ℤ`.
* `PaperLib.Analysis.TimeScale.vopForward`, `PaperLib.Analysis.TimeScale.vopBackward`,
  `PaperLib.Analysis.TimeScale.IsRegressive.isCrdDelta_vopForward`,
  `PaperLib.Analysis.TimeScale.IsRegressive.deltaDeriv_vopForward`,
  `PaperLib.Analysis.TimeScale.IsRegressive.eq_vopForward_of_deltaDeriv_sub_eq`,
  `PaperLib.Analysis.TimeScale.IsRegressive.isCrdDelta_vopBackward`,
  `PaperLib.Analysis.TimeScale.IsRegressive.deltaDeriv_vopBackward`,
  `PaperLib.Analysis.TimeScale.IsRegressive.eq_vopBackward_of_deltaDeriv_sub_eq`,
  `PaperLib.Analysis.TimeScale.deltaIntegral_exp_const_sigma_of_pos`,
  `PaperLib.Analysis.TimeScale.IsRegressive.isRdContinuous_abs_exp_sigma`,
  `PaperLib.Analysis.TimeScale.IsRegressive.bddAbove_duhamel`: forward and backward variation of
  parameters, positive-constant Duhamel integral identity and `1 / c` bound, and compact-interval
  boundedness of the Duhamel factor.

## References

* S. Hilger, *Analysis on measure chains — a unified approach to continuous and discrete calculus*,
  Results Math. **18** (1990), 18–56, `doi:10.1007/BF03323153`.
* M. Bohner and A. Peterson, *Dynamic Equations on Time Scales: An Introduction with Applications*,
  Birkhäuser, Boston, 2001, `doi:10.1007/978-1-4612-0201-1`.
* R. P. Agarwal, M. Bohner, D. O'Regan, and A. Peterson, *Dynamic equations on time scales: a
  survey*, J. Comput. Appl. Math. **141** (2002), 1–26, `doi:10.1016/S0377-0427(01)00432-0`.
* Douglas R. Anderson, *Hyers-Ulam stability of second-order linear dynamic equations on time
  scales*, arXiv:1008.3726 (2010) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace PaperLib.Analysis.TimeScale

/-! ### 1. Definition, normalization, positivity, congruence, and domain invariance -/

/-- Hilger's real time-scale exponential function
`e_p(t, s) = (-1) ^ n_p(t, s) * exp(∫_s^t ξ^re_μ(p)(τ) Δτ)`. -/
@[expose] noncomputable def exp (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : ℝ :=
  (-1 : ℝ) ^ T.negJumpCount p t s * Real.exp (T.deltaIntegral (T.cylRe p) s t)

/-- Explicit unfolding of `TimeScale.exp`. -/
theorem exp_def (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    T.exp p t s =
      (-1 : ℝ) ^ T.negJumpCount p t s * Real.exp (T.deltaIntegral (T.cylRe p) s t) := rfl

@[simp] theorem exp_self (T : TimeScale) (p : ℝ → ℝ) (t : ℝ) : T.exp p t t = 1 := by
  simp [exp_def]

@[simp] theorem exp_zero (T : TimeScale) (t s : ℝ) : T.exp (fun _ ↦ 0) t s = 1 := by
  have hpos : T.IsPosRegressive (fun _ ↦ 0) := isPosRegressive_zero T
  have hcyl : T.cylRe (fun _ ↦ 0) = fun _ ↦ 0 := cylRe_zero T
  rw [exp_def, negJumpCount_eq_zero_of_isPosRegressive hpos, hcyl, deltaIntegral_zero]
  norm_num

/-- The time-scale exponential `T.exp p t s` is unconditionally nonvanishing. -/
theorem exp_ne_zero (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) : T.exp p t s ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (Real.exp_ne_zero _)

/-- The absolute value of `T.exp p t s` equals `Real.exp (T.deltaIntegral (T.cylRe p) s t)`. -/
theorem abs_exp (T : TimeScale) (p : ℝ → ℝ) (t s : ℝ) :
    |T.exp p t s| = Real.exp (T.deltaIntegral (T.cylRe p) s t) := by
  rw [exp_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_pos (Real.exp_pos _)]

/-- Positivity of `T.exp p t s` whenever `1 + T.mu τ * p τ > 0` along
`T.ico (min s t) (max s t)`. -/
theorem exp_pos_of_pos_on_ico {T : TimeScale} {p : ℝ → ℝ} {t s : ℝ}
    (hpos : ∀ τ ∈ T.ico (min s t) (max s t), 0 < 1 + T.mu τ * p τ) :
    0 < T.exp p t s := by
  have hempty : T.negJumpSet p t s = ∅ :=
    eq_empty_of_forall_notMem fun τ hτ ↦ (hpos τ hτ.1).not_gt hτ.2
  rw [exp_def, negJumpCount_def, hempty, Set.ncard_empty, pow_zero, one_mul]
  exact Real.exp_pos _

/-- For any positively regressive function `p ∈ ℛ⁺(𝕋, ℝ)`, `0 < T.exp p t s` for all `t, s`. -/
theorem IsPosRegressive.exp_pos {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsPosRegressive p) (t s : ℝ) : 0 < T.exp p t s :=
  exp_pos_of_pos_on_ico fun _ hτ ↦ hp.one_add_mu_mul_pos (mem_ico_iff.mp hτ).1

/-- For `c ≥ 0` and `t ≤ b` in `T`, `T.exp (fun _ ↦ c) t b ≤ 1`. -/
theorem exp_const_le_one_of_nonneg {T : TimeScale} {c t b : ℝ}
    (hc : 0 ≤ c) (ht : t ∈ T) (hb : b ∈ T) (htb : t ≤ b) :
    T.exp (fun _ ↦ c) t b ≤ 1 := by
  have hp : T.IsPosRegressive (fun _ ↦ c) := isPosRegressive_const_of_nonneg hc
  have hcyl_nn : ∀ τ ∈ T.ico t b, 0 ≤ T.cylRe (fun _ ↦ c) τ := by
    intro τ _
    by_cases hμ : T.mu τ = 0
    · rw [cylRe_of_mu_eq_zero hμ]; exact hc
    · have hμ_pos : 0 < T.mu τ := lt_of_le_of_ne (T.mu_nonneg τ) (Ne.symm hμ)
      have h1 : 1 ≤ |1 + T.mu τ * c| :=
        le_trans (le_add_of_nonneg_right (mul_nonneg hμ_pos.le hc)) (le_abs_self _)
      rw [cylRe_of_mu_pos hμ_pos]
      exact div_nonneg (Real.log_nonneg h1) hμ_pos.le
  have hint_nn : 0 ≤ T.deltaIntegral (T.cylRe (fun _ ↦ c)) t b :=
    deltaIntegral_nonneg ht hb htb hp.isRegressive.isRdContinuous_cylRe hcyl_nn
  rw [exp_def, negJumpCount_eq_zero_of_isPosRegressive hp, pow_zero, one_mul,
    deltaIntegral_swap T _ t b]
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma deltaIntegral_congr_ico_unordered {T : TimeScale} {s t : ℝ}
    (hs : s ∈ T) (ht : t ∈ T) {f g : ℝ → ℝ}
    (hfg : Set.EqOn f g (T.ico (min s t) (max s t))) :
    T.deltaIntegral f s t = T.deltaIntegral g s t := by
  rcases le_total s t with hst | hts
  · rw [min_eq_left hst, max_eq_right hst] at hfg
    exact deltaIntegral_congr_ico hs hst hfg
  · rw [min_eq_right hts, max_eq_left hts] at hfg
    rw [deltaIntegral_swap T f t s, deltaIntegral_swap T g t s,
      deltaIntegral_congr_ico ht hts hfg]

/-- Interval congruence of `T.exp`: for `t, s ∈ T`, `T.exp p t s` depends only on the values of `p`
along `T.ico (min s t) (max s t)`. -/
theorem exp_congr_ico {T : TimeScale} {p q : ℝ → ℝ} {t s : ℝ}
    (ht : t ∈ T) (hs : s ∈ T)
    (hpq : Set.EqOn p q (T.ico (min s t) (max s t))) :
    T.exp p t s = T.exp q t s := by
  have hnjs : T.negJumpSet p t s = T.negJumpSet q t s := by
    ext τ
    simp only [mem_negJumpSet_iff]
    exact and_congr_right fun hτ ↦ by rw [hpq hτ]
  rw [exp_def, exp_def, negJumpCount_def, negJumpCount_def, hnjs,
    deltaIntegral_congr_ico_unordered (g := T.cylRe q) hs ht fun τ hτ ↦ by
      rw [cylRe_def, cylRe_def, hpq hτ]]

/-- Congruence of `T.exp` along `T`: if `p` and `q` agree on `T` and `t, s ∈ T`, then
`T.exp p t s = T.exp q t s`. -/
theorem exp_congr {T : TimeScale} {p q : ℝ → ℝ} (hpq : Set.EqOn p q (T : Set ℝ))
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp p t s = T.exp q t s :=
  exp_congr_ico ht hs (hpq.mono fun _ hτ ↦ (mem_ico_iff.mp hτ).1)

/-- Subinterval invariance of `TimeScale.exp`: for `t, s ∈ T.icc a b` (`a ≤ b` in `T`), the
exponential along `T.subinterval a b ha hb hab` coincides with `T.exp`. -/
theorem exp_subinterval_eq {T : TimeScale} {a b t s : ℝ}
    (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b)
    (ht : t ∈ T.icc a b) (hs : s ∈ T.icc a b) (p : ℝ → ℝ) :
    (T.subinterval a b ha hb hab).exp p t s = T.exp p t s := by
  let S := T.subinterval a b ha hb hab
  obtain ⟨htT, hat, htb⟩ := mem_icc_iff.mp ht
  obtain ⟨hsT, has, hsb⟩ := mem_icc_iff.mp hs
  have hcyl : Set.EqOn (S.cylRe p) (T.cylRe p) (T.ico (min s t) (max s t)) := by
    intro τ hτ
    obtain ⟨hτT, hlow, hhi⟩ := mem_ico_iff.mp hτ
    have hμ : S.mu τ = T.mu τ := mu_subinterval_of_lt ha hb hab
      (mem_ico_iff.mpr ⟨hτT, (le_min has hat).trans hlow, hhi.trans_le (max_le hsb htb)⟩)
    rw [cylRe_def, cylRe_def, hμ]
  rw [exp_def, exp_def, negJumpCount_subinterval_eq ha hb hab p ⟨hat, htb⟩ ⟨has, hsb⟩,
    deltaIntegral_subinterval_eq ha hb hab hs ht,
    deltaIntegral_congr_ico_unordered hsT htT hcyl]

private lemma deltaIntegral_kappaTimeScale_eq_aux {T : TimeScale} (h : T.kappa.Nonempty)
    {u v : ℝ} (hu : u ∈ T.kappa) (hv : v ∈ T.kappa) (f : ℝ → ℝ) :
    (T.kappaTimeScale h).deltaIntegral f u v = T.deltaIntegral f u v := by
  let K := T.kappaTimeScale h
  have hle_case : ∀ {a b : ℝ}, a ∈ T.kappa → b ∈ T.kappa → a ≤ b →
      ∫ x in Set.Ico a b, K.stepExt f x = ∫ x in Set.Ico a b, T.stepExt f x := by
    intro a b ha hb _
    refine setIntegral_congr_fun measurableSet_Ico fun x hx ↦ ?_
    rw [stepExt_def, stepExt_def]
    congr 1
    have haK : a ∈ K := mem_kappaTimeScale_iff.mpr ha
    have hTx_lt : T.floorProj x < b :=
      (T.floorProj_le_of_le (T.kappa_subset ha) hx.1).trans_lt hx.2
    have hTx_K : T.floorProj x ∈ K :=
      mem_kappaTimeScale_iff.mpr (T.mem_kappa_of_le (T.floorProj_mem x) hb hTx_lt.le)
    exact le_antisymm
      (T.le_floorProj_of_mem (T.kappa_subset (K.floorProj_mem x)) (K.floorProj_le_of_le haK hx.1))
      (K.le_floorProj_of_mem hTx_K (T.floorProj_le_of_le (T.kappa_subset ha) hx.1))
  rcases le_or_gt u v with huv | hvu
  · rw [deltaIntegral_of_le huv, deltaIntegral_of_le huv]
    exact hle_case hu hv huv
  · rw [deltaIntegral_of_gt hvu, deltaIntegral_of_gt hvu, neg_inj]
    exact hle_case hv hu hvu.le

/-- Derived-domain invariance of `TimeScale.exp`: for all `t, s ∈ T.kappa` and any `p : ℝ → ℝ`,
`(T.kappaTimeScale h).exp p t s = T.exp p t s`. -/
theorem exp_kappaTimeScale_eq {T : TimeScale} (h : T.kappa.Nonempty)
    {t s : ℝ} (ht : t ∈ T.kappa) (hs : s ∈ T.kappa) (p : ℝ → ℝ) :
    (T.kappaTimeScale h).exp p t s = T.exp p t s := by
  let K := T.kappaTimeScale h
  have hmax : max s t ∈ T.kappa :=
    (max_choice s t).elim (fun e ↦ e.symm ▸ hs) (fun e ↦ e.symm ▸ ht)
  have hico : K.ico (min s t) (max s t) = T.ico (min s t) (max s t) := by
    ext τ
    simp only [K, mem_ico_iff, mem_kappaTimeScale_iff]
    exact ⟨fun ⟨hτκ, h1, h2⟩ ↦ ⟨T.kappa_subset hτκ, h1, h2⟩,
      fun ⟨hτT, h1, h2⟩ ↦ ⟨T.mem_kappa_of_le hτT hmax h2.le, h1, h2⟩⟩
  have hmu : ∀ τ ∈ T.ico (min s t) (max s t), K.mu τ = T.mu τ := fun τ hτ ↦
    mu_kappaTimeScale_of_mem_kappa h (mem_ico_iff.mp hτ).1
      (T.sigma_mem_kappa_of_lt (mem_ico_iff.mp hτ).1 hmax (mem_ico_iff.mp hτ).2.2)
  have hnjs : K.negJumpSet p t s = T.negJumpSet p t s := by
    ext τ
    simp only [mem_negJumpSet_iff, hico]
    exact and_congr_right fun hτ ↦ by rw [hmu τ hτ]
  have hcyl : Set.EqOn (K.cylRe p) (T.cylRe p) (T.ico (min s t) (max s t)) :=
    fun τ hτ ↦ by rw [cylRe_def, cylRe_def, hmu τ hτ]
  rw [exp_def, exp_def, negJumpCount_def, negJumpCount_def, hnjs,
    deltaIntegral_kappaTimeScale_eq_aux h hs ht,
    deltaIntegral_congr_ico_unordered (T.kappa_subset hs) (T.kappa_subset ht) hcyl]

/-! ### 2. Semigroup law, jump relation, delta derivatives, and IVP uniqueness -/

/-- Semigroup law for `TimeScale.exp`: for `p ∈ ℛ(𝕋, ℝ)` and any `t, r, s ∈ T`,
`e_p(t, r) * e_p(r, s) = e_p(t, s)`. -/
theorem IsRegressive.exp_mul_exp {T : TimeScale} {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t r s : ℝ} (ht : t ∈ T) (hr : r ∈ T) (hs : s ∈ T) :
    T.exp p t r * T.exp p r s = T.exp p t s := by
  rw [exp_def, exp_def, exp_def, mul_mul_mul_comm,
    hp.neg_one_pow_negJumpCount_mul ht hr hs, ← Real.exp_add,
    add_comm (T.deltaIntegral (T.cylRe p) r t),
    deltaIntegral_add_adjacent hs hr ht hp.isRdContinuous_cylRe]

/-- Argument-inversion law for `TimeScale.exp`: for `p ∈ ℛ(𝕋, ℝ)` and `t, s ∈ T`,
`e_p(s, t) = (e_p(t, s))⁻¹`. -/
theorem IsRegressive.exp_swap {T : TimeScale} {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp p s t = (T.exp p t s)⁻¹ :=
  eq_inv_of_mul_eq_one_left ((hp.exp_mul_exp hs ht hs).trans (exp_self T p s))

/-- Single-jump exponential formula at `t ∈ T` when `1 + μ(t) p(t) ≠ 0`:
`e_p(σ(t), t) = 1 + μ(t) p(t)`. -/
theorem exp_sigma_self_of_ne_zero {T : TimeScale} {p : ℝ → ℝ} {t : ℝ}
    (ht : t ∈ T) (hp : 1 + T.mu t * p t ≠ 0) :
    T.exp p (T.sigma t) t = 1 + T.mu t * p t := by
  rw [exp_def, deltaIntegral_sigma ht, exp_mu_mul_cylRe hp,
    neg_one_pow_negJumpCount_sigma ht hp]

/-- Forward-jump relation for `TimeScale.exp` in the first argument: for `p ∈ ℛ(𝕋, ℝ)` and
`t, s ∈ T`, `e_p(σ(t), s) = (1 + μ(t) p(t)) * e_p(t, s)`. -/
theorem IsRegressive.exp_sigma_left {T : TimeScale} {p : ℝ → ℝ} (hp : T.IsRegressive p)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp p (T.sigma t) s = (1 + T.mu t * p t) * T.exp p t s := by
  rw [← hp.exp_mul_exp (T.sigma_mem ht) ht hs,
    exp_sigma_self_of_ne_zero ht (hp.one_add_mu_mul_ne_zero ht)]

private lemma exists_ball_negJumpCount_eq_zero {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t : ℝ} (ht : t ∈ T) :
    ∃ δ > 0, ∀ τ ∈ T, |τ - t| < δ → T.negJumpCount p τ t = 0 := by
  by_cases hμ : T.mu t = 0
  · rcases hp.exists_ball_one_add_mu_mul_pos_of_mu_eq_zero ht hμ with ⟨δ, hδ, hb⟩
    refine ⟨δ, hδ, fun τ _ hd ↦ ?_⟩
    have hempty : T.negJumpSet p τ t = ∅ := eq_empty_of_forall_notMem fun u hu ↦ by
      obtain ⟨huT, hlow, hhi⟩ := mem_ico_iff.mp hu.1
      have hdu : |u - t| < δ := abs_lt.mpr
        ⟨by rcases min_le_iff.mp hlow with h1 | h1 <;> linarith [(abs_lt.mp hd).1],
         by rcases lt_max_iff.mp hhi with h2 | h2 <;> linarith [(abs_lt.mp hd).2]⟩
      exact (hb u huT hdu).not_gt hu.2
    rw [negJumpCount_def, hempty, Set.ncard_empty]
  · have hμ_pos : 0 < T.mu t := lt_of_le_of_ne (T.mu_nonneg t) (Ne.symm hμ)
    by_cases hld : T.IsLeftDense t
    · rcases hp.exists_left_one_add_mu_mul_pos hld with ⟨δ₁, hδ₁, hb⟩
      refine ⟨min (T.mu t) δ₁, lt_min hμ_pos hδ₁, fun τ hτ hd ↦ ?_⟩
      have hd_mu : |τ - t| < T.mu t := hd.trans_le (min_le_left _ _)
      have hd₁ : |τ - t| < δ₁ := hd.trans_le (min_le_right _ _)
      have hτ_le : τ ≤ t := not_lt.mp fun htτ ↦
        notMem_Ioo_sigma hτ ⟨htτ, by rw [← add_mu_eq_sigma]; linarith [(abs_lt.mp hd_mu).2]⟩
      have hempty : T.negJumpSet p τ t = ∅ := eq_empty_of_forall_notMem fun u hu ↦ by
        rw [negJumpSet_swap, negJumpSet_of_le hτ_le] at hu
        obtain ⟨⟨huT, hτu, hut⟩, hneg⟩ := hu
        exact (hb u huT (by linarith [(abs_lt.mp hd₁).1]) hut).not_gt hneg
      rw [negJumpCount_def, hempty, Set.ncard_empty]
    · by_cases hlow : ((T : Set ℝ) ∩ Set.Iio t).Nonempty
      · have hrho : T.rho t < t := lt_of_le_of_ne (T.rho_le t) fun heq ↦
          hld (isLeftDense_iff.mpr ⟨ht, hlow, heq⟩)
        refine ⟨min (T.mu t) (t - T.rho t), lt_min hμ_pos (sub_pos.mpr hrho), fun τ hτ hd ↦ ?_⟩
        have hd_mu : |τ - t| < T.mu t := hd.trans_le (min_le_left _ _)
        have hd_rho : |τ - t| < t - T.rho t := hd.trans_le (min_le_right _ _)
        have hτ_le : τ ≤ t := not_lt.mp fun htτ ↦
          notMem_Ioo_sigma hτ ⟨htτ, by rw [← add_mu_eq_sigma]; linarith [(abs_lt.mp hd_mu).2]⟩
        have ht_le : t ≤ τ := not_lt.mp fun hτt ↦
          notMem_Ioo_rho hτ ⟨by linarith [(abs_lt.mp hd_rho).1], hτt⟩
        obtain rfl : τ = t := le_antisymm hτ_le ht_le
        exact negJumpCount_self T p τ
      · refine ⟨T.mu t, hμ_pos, fun τ hτ hd ↦ ?_⟩
        have hτ_le : τ ≤ t := not_lt.mp fun htτ ↦
          notMem_Ioo_sigma hτ ⟨htτ, by rw [← add_mu_eq_sigma]; linarith [(abs_lt.mp hd).2]⟩
        obtain rfl : τ = t := le_antisymm hτ_le (not_lt.mp fun hτt ↦ hlow ⟨τ, hτ, hτt⟩)
        exact negJumpCount_self T p τ

private lemma eventuallyEq_exp_left {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    (fun τ ↦ T.exp p τ s) =ᶠ[nhdsWithin t (T : Set ℝ)]
      fun τ ↦ T.exp p t s * Real.exp (T.deltaIntegral (T.cylRe p) t τ) := by
  rcases exists_ball_negJumpCount_eq_zero hp ht with ⟨δ, hδ, hb⟩
  refine Filter.eventually_of_mem (Metric.mem_nhdsWithin_iff.mpr ⟨δ, hδ, Subset.rfl⟩) ?_
  intro τ ⟨hd, hτT⟩
  rw [Metric.mem_ball, Real.dist_eq] at hd
  dsimp only
  rw [← hp.exp_mul_exp hτT ht hs, exp_def T p τ t, hb τ hτT hd, pow_zero, one_mul, mul_comm]

/-- Continuity of `t ↦ T.exp p t s` on `T` for `p ∈ ℛ(𝕋, ℝ)` and `s ∈ T`. -/
theorem IsRegressive.continuousOn_exp_left {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {s : ℝ} (hs : s ∈ T) :
    ContinuousOn (fun t ↦ T.exp p t s) (T : Set ℝ) := by
  intro t ht
  have hc_int : ContinuousWithinAt (fun τ ↦ T.deltaIntegral (T.cylRe p) t τ) (T : Set ℝ) t :=
    continuousOn_deltaIntegral_right ht hp.isRdContinuous_cylRe t ht
  have hc_rhs : ContinuousWithinAt
      (fun τ ↦ T.exp p t s * Real.exp (T.deltaIntegral (T.cylRe p) t τ)) (T : Set ℝ) t :=
    continuousWithinAt_const.mul (Real.continuous_exp.continuousAt.comp_continuousWithinAt hc_int)
  refine hc_rhs.congr_of_eventuallyEq (eventuallyEq_exp_left hp ht hs) ?_
  simp

/-- Delta derivative of `τ ↦ T.exp p τ s` at `t ∈ T.kappa` for `p ∈ ℛ(𝕋, ℝ)` and `s ∈ T`:
`(e_p(·, s))^Δ(t) = p(t) * e_p(t, s)`. -/
theorem IsRegressive.hasDeltaDerivAt_exp_left {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t s : ℝ} (ht : t ∈ T.kappa) (hs : s ∈ T) :
    T.HasDeltaDerivAt (fun τ ↦ T.exp p τ s) (p t * T.exp p t s) t := by
  have htT : t ∈ T := T.kappa_subset ht
  rcases lt_or_eq_of_le (T.le_sigma t) with hrs | heq
  · have hμ : T.mu t ≠ 0 := (mu_pos_iff.mpr hrs).ne'
    have hd := hasDeltaDerivAt_of_isRightScattered hrs (hp.continuousOn_exp_left hs t htT)
    have hval : (T.exp p (T.sigma t) s - T.exp p t s) / T.mu t = p t * T.exp p t s := by
      rw [hp.exp_sigma_left htT hs]
      field_simp
      ring
    rwa [hval] at hd
  · have hsig : T.sigma t = t := heq.symm
    have hμ0 : T.mu t = 0 := mu_eq_zero_iff.mpr hsig
    have hd_int : HasDerivWithinAt (fun τ ↦ T.deltaIntegral (T.cylRe p) t τ) (p t)
        (T : Set ℝ) t := by
      have h := (hasDeltaDerivAt_iff_hasDerivWithinAt hsig).mp
        (hasDeltaDerivAt_deltaIntegral_right htT hp.isRdContinuous_cylRe ht)
      rwa [cylRe_of_mu_eq_zero hμ0] at h
    have hd_exp : HasDerivWithinAt
        (fun τ ↦ Real.exp (T.deltaIntegral (T.cylRe p) t τ)) (1 * p t) (T : Set ℝ) t := by
      have hexp0 : HasDerivAt Real.exp 1 (T.deltaIntegral (T.cylRe p) t t) := by
        simpa using Real.hasDerivAt_exp 0
      exact HasDerivAt.comp_hasDerivWithinAt t hexp0 hd_int
    have hd_rhs : T.HasDeltaDerivAt
        (fun τ ↦ T.exp p t s * Real.exp (T.deltaIntegral (T.cylRe p) t τ))
        (p t * T.exp p t s) t := by
      rw [hasDeltaDerivAt_iff_hasDerivWithinAt hsig]
      have hmul := hd_exp.const_mul (T.exp p t s)
      rwa [one_mul, mul_comm (T.exp p t s) (p t)] at hmul
    refine hd_rhs.congr_of_eventuallyEq (eventuallyEq_exp_left hp htT hs).symm ?_
    simp [hsig]

/-- Pointwise evaluation `T.deltaDeriv (fun τ ↦ T.exp p τ s) t = p t * T.exp p t s` for
`p ∈ ℛ(𝕋, ℝ)`, `t ∈ T.kappa`, and `s ∈ T`. -/
theorem IsRegressive.deltaDeriv_exp_left {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t s : ℝ} (ht : t ∈ T.kappa) (hs : s ∈ T) :
    T.deltaDeriv (fun τ ↦ T.exp p τ s) t = p t * T.exp p t s :=
  (hp.hasDeltaDerivAt_exp_left ht hs).deltaDeriv_eq ht

private lemma isCrdDelta_of_hasDeltaDerivAt {T : TimeScale} {f g : ℝ → ℝ}
    (hg : T.IsRdContinuous g) (hf : ∀ t ∈ T.kappa, T.HasDeltaDerivAt f (g t) t) :
    T.IsCrdDelta f := by
  have heq : Set.EqOn (T.deltaDeriv f) g T.kappa := fun t ht ↦ (hf t ht).deltaDeriv_eq ht
  refine isCrdDelta_iff.mpr ⟨fun t ht ↦ (hf t ht).deltaDifferentiableAt,
    fun t ht hσ ↦ ((hg.continuousWithinAt_of_sigma_eq (T.kappa_subset ht) hσ).mono
      T.kappa_subset).congr heq (heq ht),
    fun t _ hld ↦ ?_⟩
  rcases hg.exists_tendsto_left hld with ⟨L, hL⟩
  exact ⟨L, (hL.mono_left (nhdsWithin_mono t (inter_subset_inter_left _ T.kappa_subset))).congr'
    (eventually_nhdsWithin_of_forall fun _ hs ↦ (heq hs.1).symm)⟩

/-- For `p ∈ ℛ(𝕋, ℝ)` and `s ∈ T`, `τ ↦ T.exp p τ s` belongs to `C_rd^Δ(𝕋)`. -/
theorem IsRegressive.isCrdDelta_exp_left {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {s : ℝ} (hs : s ∈ T) :
    T.IsCrdDelta (fun τ ↦ T.exp p τ s) :=
  isCrdDelta_of_hasDeltaDerivAt
    (hp.isRdContinuous.mul (isRdContinuous_of_continuousOn (hp.continuousOn_exp_left hs)))
    fun _ ht ↦ hp.hasDeltaDerivAt_exp_left ht hs

private lemma isRegressive_kappaTimeScale_const {T : TimeScale} (h : T.kappa.Nonempty) {c : ℝ}
    (hc : T.IsRegressive (fun _ ↦ c)) :
    (T.kappaTimeScale h).IsRegressive (fun _ ↦ c) := by
  let K := T.kappaTimeScale h
  refine isRegressive_iff.mpr ⟨isRdContinuous_const K c, fun τ hτ ↦ ?_⟩
  rw [mem_kappaTimeScale_iff] at hτ
  by_cases hhi : (T.kappa ∩ Set.Ioi τ).Nonempty
  · rcases hhi with ⟨u, hu, hτu⟩
    rw [mu_kappaTimeScale_of_mem_kappa h (T.kappa_subset hτ)
      (T.sigma_mem_kappa_of_lt (T.kappa_subset hτ) hu hτu)]
    exact hc.one_add_mu_mul_ne_zero (T.kappa_subset hτ)
  · have hμ0 : (T.kappaTimeScale h).mu τ = 0 :=
      mu_eq_zero_iff.mpr ((T.kappaTimeScale h).sigma_eq_self hhi)
    rw [hμ0, zero_mul, add_zero]
    exact one_ne_zero

/-- For any regressive constant `c` on `T` and any `s ∈ T`, `τ ↦ T.exp (fun _ ↦ c) τ s` belongs to
`C_rd^{Δ²}(𝕋)`. -/
theorem isCrdDelta2_exp_const_left {T : TimeScale} {c : ℝ}
    (hc : T.IsRegressive (fun _ ↦ c)) {s : ℝ} (hs : s ∈ T) :
    T.IsCrdDelta2 (fun τ ↦ T.exp (fun _ ↦ c) τ s) := by
  refine isCrdDelta2_iff.mpr ⟨hc.isCrdDelta_exp_left hs, fun h ↦ ?_⟩
  rcases h with ⟨a₀, ha₀⟩
  let K := T.kappaTimeScale ⟨a₀, ha₀⟩
  have hcK : K.IsRegressive (fun _ ↦ c) := isRegressive_kappaTimeScale_const ⟨a₀, ha₀⟩ hc
  have ha₀K : a₀ ∈ K := mem_kappaTimeScale_iff.mpr ha₀
  refine ((hcK.isCrdDelta_exp_left ha₀K).const_mul
      (c * T.exp (fun _ ↦ c) a₀ s)).congr fun τ hτK ↦ ?_
  have hτ : τ ∈ T.kappa := mem_kappaTimeScale_iff.mp hτK
  rw [hc.deltaDeriv_exp_left hτ hs,
    ← hc.exp_mul_exp (T.kappa_subset hτ) (T.kappa_subset ha₀) hs,
    ← exp_kappaTimeScale_eq ⟨a₀, ha₀⟩ hτ ha₀ (fun _ ↦ c)]
  ring

/-- Second delta derivative of a regressive constant-coefficient exponential: for
`hc : T.IsRegressive (fun _ ↦ c)`, `t ∈ T.kappa2`, and `s ∈ T`,
`T.deltaDeriv2 (fun τ ↦ T.exp (fun _ ↦ c) τ s) t = c ^ 2 * T.exp (fun _ ↦ c) t s`. -/
theorem deltaDeriv2_exp_const_left {T : TimeScale} {c : ℝ}
    (hc : T.IsRegressive (fun _ ↦ c)) {t s : ℝ} (ht : t ∈ T.kappa2) (hs : s ∈ T) :
    T.deltaDeriv2 (fun τ ↦ T.exp (fun _ ↦ c) τ s) t = c ^ 2 * T.exp (fun _ ↦ c) t s := by
  have htκ : t ∈ T.kappa := T.kappa2_subset_kappa ht
  have hne : T.kappa.Nonempty := ⟨t, htκ⟩
  let K := T.kappaTimeScale hne
  have hcK : K.IsRegressive (fun _ ↦ c) := isRegressive_kappaTimeScale_const hne hc
  have htK_mem : t ∈ K := mem_kappaTimeScale_iff.mpr htκ
  have htK_k : t ∈ K.kappa := by rwa [kappa_kappaTimeScale]
  have heq : Set.EqOn (T.deltaDeriv (fun τ ↦ T.exp (fun _ ↦ c) τ s))
      (fun τ ↦ (c * T.exp (fun _ ↦ c) t s) * K.exp (fun _ ↦ c) τ t) (K : Set ℝ) := by
    intro τ hτK
    have hτ : τ ∈ T.kappa := mem_kappaTimeScale_iff.mp hτK
    rw [hc.deltaDeriv_exp_left hτ hs,
      ← hc.exp_mul_exp (T.kappa_subset hτ) (T.kappa_subset htκ) hs,
      ← exp_kappaTimeScale_eq hne hτ htκ (fun _ ↦ c)]
    ring
  rw [deltaDeriv2_eq_of_nonempty hne, deltaDeriv_congr_of_eqOn heq,
    deltaDeriv_const_mul, hcK.deltaDeriv_exp_left htK_k htK_mem, exp_self]
  ring

/-- Global uniqueness for the homogeneous linear dynamic initial value problem: if `p ∈ ℛ(𝕋, ℝ)`,
`y` is continuous on `T` and delta-differentiable on `T.kappa` with `y^Δ(t) = p(t) y(t)` on
`T.kappa`, and `s, t ∈ T`, then `y t = y s * T.exp p t s`. -/
theorem IsRegressive.eq_mul_exp_of_deltaDeriv_eq {T : TimeScale} {p y : ℝ → ℝ}
    (hp : T.IsRegressive p) {s : ℝ} (hs : s ∈ T)
    (hy_cont : ContinuousOn y (T : Set ℝ))
    (hy_diff : ∀ t ∈ T.kappa, T.DeltaDifferentiableAt y t)
    (hy_eq : ∀ t ∈ T.kappa, T.deltaDeriv y t = p t * y t)
    {t : ℝ} (ht : t ∈ T) :
    y t = y s * T.exp p t s := by
  let H : ℝ → ℝ := fun τ ↦ y τ / T.exp p τ s
  have hH_cont : ContinuousOn H (T : Set ℝ) :=
    hy_cont.div (hp.continuousOn_exp_left hs) fun τ _ ↦ exp_ne_zero T p τ s
  have hH_zero : ∀ τ ∈ T.kappa, T.HasDeltaDerivAt H 0 τ := by
    intro τ hτ
    have hd := ((hy_diff τ hτ).hasDeltaDerivAt hτ).div
      (hp.hasDeltaDerivAt_exp_left hτ hs) (exp_ne_zero T p τ s) (exp_ne_zero T p (T.sigma τ) s)
    have hval : (T.deltaDeriv y τ * T.exp p τ s - y τ * (p τ * T.exp p τ s)) /
        (T.exp p τ s * T.exp p (T.sigma τ) s) = 0 := by
      rw [hy_eq τ hτ]
      ring
    rwa [hval] at hd
  have hH_ico : ∀ {u v : ℝ}, v ∈ T → ∀ τ ∈ T.ico u v,
      T.DeltaDifferentiableAt H τ ∧ T.deltaDeriv H τ = 0 := by
    intro u v hv τ hτ
    have hκ := mem_kappa_of_lt (mem_ico_iff.mp hτ).1 hv (mem_ico_iff.mp hτ).2.2
    exact ⟨(hH_zero τ hκ).deltaDifferentiableAt, (hH_zero τ hκ).deltaDeriv_eq hκ⟩
  have hH_eq : H t = H s := by
    rcases le_total s t with hst | hts
    · exact eqOn_icc_of_deltaDeriv_eq_zero hs ht hst (hH_cont.mono (T.icc_subset s t))
        (fun τ hτ ↦ (hH_ico ht τ hτ).1) (fun τ hτ ↦ (hH_ico ht τ hτ).2)
        t (mem_icc_iff.mpr ⟨ht, hst, le_rfl⟩)
    · exact (eqOn_icc_of_deltaDeriv_eq_zero ht hs hts (hH_cont.mono (T.icc_subset t s))
        (fun τ hτ ↦ (hH_ico hs τ hτ).1) (fun τ hτ ↦ (hH_ico hs τ hτ).2)
        s (mem_icc_iff.mpr ⟨hs, hts, le_rfl⟩)).symm
  have hHs : H s = y s := by simp [H]
  exact (div_eq_iff (exp_ne_zero T p t s)).mp (hH_eq.trans hHs)

/-! ### 3. Circle-group homomorphism and right-argument delta derivative -/

/-- Circle-addition homomorphism: for `p, q ∈ ℛ(𝕋, ℝ)` and `t, s ∈ T`,
`e_{p ⊕ q}(t, s) = e_p(t, s) * e_q(t, s)`. -/
theorem IsRegressive.exp_circleAdd {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (hq : T.IsRegressive q)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp (T.circleAdd p q) t s = T.exp p t s * T.exp q t s := by
  have hcyl : Set.EqOn (T.cylRe (T.circleAdd p q))
      (fun τ ↦ T.cylRe p τ + T.cylRe q τ) (T.icc (min s t) (max s t)) :=
    fun τ hτ ↦ cylRe_circleAdd_of_ne_zero
      (hp.one_add_mu_mul_ne_zero (mem_icc_iff.mp hτ).1)
      (hq.one_add_mu_mul_ne_zero (mem_icc_iff.mp hτ).1)
  rw [exp_def, exp_def, exp_def, hp.neg_one_pow_negJumpCount_circleAdd hq ht hs,
    deltaIntegral_congr_icc hs ht hcyl,
    deltaIntegral_add hs ht hp.isRdContinuous_cylRe hq.isRdContinuous_cylRe,
    Real.exp_add, mul_mul_mul_comm]

/-- Circle-minus inversion formula `e_{⊖p}(t, s) = (e_p(t, s))⁻¹` for `p ∈ ℛ(𝕋, ℝ)` and
`t, s ∈ T`. -/
theorem IsRegressive.exp_circleNeg_eq_inv {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp (T.circleNeg p) t s = (T.exp p t s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← hp.exp_circleAdd hp.circleNeg ht hs,
    exp_congr (fun τ hτ ↦ circleAdd_circleNeg_of_ne_zero (hp.one_add_mu_mul_ne_zero hτ)) ht hs,
    exp_zero]

/-- Circle-minus argument swap `e_{⊖p}(t, s) = e_p(s, t)` for `p ∈ ℛ(𝕋, ℝ)` and `t, s ∈ T`. -/
theorem IsRegressive.exp_circleNeg {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp (T.circleNeg p) t s = T.exp p s t :=
  (hp.exp_circleNeg_eq_inv ht hs).trans (hp.exp_swap ht hs).symm

/-- Circle-subtraction quotient law `e_{p ⊖ q}(t, s) = e_p(t, s) / e_q(t, s)` for
`p, q ∈ ℛ(𝕋, ℝ)` and `t, s ∈ T`. -/
theorem IsRegressive.exp_circleSub {T : TimeScale} {p q : ℝ → ℝ}
    (hp : T.IsRegressive p) (hq : T.IsRegressive q)
    {t s : ℝ} (ht : t ∈ T) (hs : s ∈ T) :
    T.exp (T.circleSub p q) t s = T.exp p t s / T.exp q t s := by
  rw [circleSub_def, hp.exp_circleAdd hq.circleNeg ht hs, hq.exp_circleNeg_eq_inv ht hs,
    div_eq_mul_inv]

/-- Forward-jump relation in the second argument: for `p ∈ ℛ(𝕋, ℝ)` and `t₀, t ∈ T`,
`e_p(t₀, σ(t)) = e_p(t₀, t) / (1 + μ(t) p(t))`. -/
theorem IsRegressive.exp_sigma_right {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T) :
    T.exp p t₀ (T.sigma t) = T.exp p t₀ t / (1 + T.mu t * p t) := by
  refine (eq_div_iff (hp.one_add_mu_mul_ne_zero ht)).mpr ?_
  rw [← exp_sigma_self_of_ne_zero ht (hp.one_add_mu_mul_ne_zero ht),
    hp.exp_mul_exp ht₀ (T.sigma_mem ht) ht]

/-- Continuity of `u ↦ T.exp p t₀ u` on `T` for `p ∈ ℛ(𝕋, ℝ)` and `t₀ ∈ T`. -/
theorem IsRegressive.continuousOn_exp_right {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    ContinuousOn (fun u ↦ T.exp p t₀ u) (T : Set ℝ) :=
  (hp.circleNeg.continuousOn_exp_left ht₀).congr fun _ hu ↦ (hp.exp_circleNeg hu ht₀).symm

/-- Delta derivative of `u ↦ T.exp p t₀ u` at `t ∈ T.kappa` for `p ∈ ℛ(𝕋, ℝ)` and `t₀ ∈ T`:
`(e_p(t₀, ·))^Δ(t) = -p(t) * e_p(t₀, σ(t))`. -/
theorem IsRegressive.hasDeltaDerivAt_exp_right {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (fun u ↦ T.exp p t₀ u) (-p t * T.exp p t₀ (T.sigma t)) t := by
  have htT : t ∈ T := T.kappa_subset ht
  have hd := (hp.circleNeg.hasDeltaDerivAt_exp_left ht ht₀).congr_of_eqOn
    (fun u hu ↦ hp.exp_circleNeg hu ht₀) htT
  have hval : T.circleNeg p t * T.exp (T.circleNeg p) t t₀ =
      -p t * T.exp p t₀ (T.sigma t) := by
    rw [circleNeg_apply, hp.exp_circleNeg htT ht₀, hp.exp_sigma_right ht₀ htT]
    field_simp
  rwa [hval] at hd

/-- Pointwise evaluation `T.deltaDeriv (fun u ↦ T.exp p t₀ u) t = -p t * T.exp p t₀ (T.sigma t)`
for `p ∈ ℛ(𝕋, ℝ)`, `t₀ ∈ T`, and `t ∈ T.kappa`. -/
theorem IsRegressive.deltaDeriv_exp_right {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t₀ t : ℝ} (ht₀ : t₀ ∈ T) (ht : t ∈ T.kappa) :
    T.deltaDeriv (fun u ↦ T.exp p t₀ u) t = -p t * T.exp p t₀ (T.sigma t) :=
  (hp.hasDeltaDerivAt_exp_right ht₀ ht).deltaDeriv_eq ht

/-- For `p ∈ ℛ(𝕋, ℝ)` and `t₀ ∈ T`, `u ↦ T.exp p t₀ u` belongs to `C_rd^Δ(𝕋)`. -/
theorem IsRegressive.isCrdDelta_exp_right {T : TimeScale} {p : ℝ → ℝ}
    (hp : T.IsRegressive p) {t₀ : ℝ} (ht₀ : t₀ ∈ T) :
    T.IsCrdDelta (fun u ↦ T.exp p t₀ u) :=
  (hp.circleNeg.isCrdDelta_exp_left ht₀).congr fun _ hu ↦ hp.exp_circleNeg hu ht₀

/-! ### 4. Canonical specializations and sharpness of regressivity -/

/-- On `TimeScale.real`, `real.exp p t s = Real.exp (real.deltaIntegral p s t)` for any
`p : ℝ → ℝ`. -/
theorem exp_real (p : ℝ → ℝ) (t s : ℝ) :
    real.exp p t s = Real.exp (real.deltaIntegral p s t) := by
  have hempty : real.negJumpSet p t s = ∅ :=
    eq_empty_of_forall_notMem fun τ hτ ↦ by
      have hneg := hτ.2
      rw [mu_real, zero_mul, add_zero] at hneg
      linarith
  rw [exp_def, negJumpCount_def, hempty, Set.ncard_empty, pow_zero, one_mul, cylRe_real]

/-- On `TimeScale.real`, `real.exp (fun _ ↦ c) t s = Real.exp (c * (t - s))` for every constant
`c : ℝ`. -/
theorem exp_real_const (c t s : ℝ) :
    real.exp (fun _ ↦ c) t s = Real.exp (c * (t - s)) := by
  rw [exp_real, deltaIntegral_const]

/-- On the uniform grid `step h hh` (`h > 0`), for any constant `c` satisfying `1 + h * c ≠ 0` and
any `m, n : ℤ`, `(step h hh).exp (fun _ ↦ c) (m * h) (n * h) = (1 + h * c) ^ (m - n)`. -/
theorem exp_step_const {h c : ℝ} (hh : 0 < h) (hc : 1 + h * c ≠ 0) (m n : ℤ) :
    (step h hh).exp (fun _ ↦ c) ((m : ℝ) * h) ((n : ℝ) * h) = (1 + h * c) ^ (m - n) := by
  let S := step h hh
  have hp : S.IsRegressive (fun _ ↦ c) := (isRegressive_step_const_iff hh).mpr hc
  have hnat : ∀ (a : ℤ) (k : ℕ),
      S.exp (fun _ ↦ c) (((a + k : ℤ) : ℝ) * h) ((a : ℝ) * h) = (1 + h * c) ^ k := by
    intro a k
    induction k with
    | zero => simp
    | succ k ih =>
      have hsig : S.sigma (((a + k : ℤ) : ℝ) * h) = ((a + (k + 1 : ℕ) : ℤ) : ℝ) * h := by
        rw [sigma_step_mul h hh (a + k)]
        push_cast
        ring
      rw [← hsig, hp.exp_sigma_left (mul_mem_step h hh (a + k)) (mul_mem_step h hh a),
        mu_step_mul h hh (a + k), ih, pow_succ']
  rcases le_or_gt n m with hnm | hmn
  · lift m - n to ℕ using sub_nonneg.mpr hnm with k hk
    have hm : m = n + k := by omega
    rw [hm, zpow_natCast, hnat n k]
  · lift n - m to ℕ using sub_nonneg.mpr hmn.le with k hk
    have hn : n = m + k := by omega
    have hsub : m - n = -(k : ℤ) := by omega
    rw [hsub, zpow_neg, zpow_natCast, hp.exp_swap (mul_mem_step h hh n) (mul_mem_step h hh m),
      hn, hnat m k]

/-- On `TimeScale.int`, the non-regressive equation `int.deltaDeriv y t = -y t` at `t ∈ int` is
equivalent to `y (t + 1) = 0`. -/
theorem deltaDeriv_int_eq_neg_iff {y : ℝ → ℝ} {t : ℝ} (ht : t ∈ int) :
    int.deltaDeriv y t = -y t ↔ y (t + 1) = 0 := by
  rw [deltaDeriv_int y ht]
  constructor <;> intro h <;> linarith

/-- Sharpness of regressivity on `TimeScale.int`: for the non-regressive constant `p = -1`
(`1 + μ(t) p(t) = 0`), no global function `y : ℝ → ℝ` satisfies `int.deltaDeriv y t = -y t` on
`int.kappa` together with `y 0 = 1`. -/
theorem not_exists_deltaDeriv_int_eq_neg_self :
    ¬ ∃ y : ℝ → ℝ, (∀ t ∈ int.kappa, int.deltaDeriv y t = -y t) ∧ y 0 = 1 := by
  rintro ⟨y, hy, hy0⟩
  have hm1 : (-1 : ℝ) ∈ int := by simpa using intCast_mem_int (-1)
  have hm1_k : (-1 : ℝ) ∈ int.kappa := kappa_int ▸ hm1
  have h0 : y ((-1 : ℝ) + 1) = 0 := (deltaDeriv_int_eq_neg_iff hm1).mp (hy (-1) hm1_k)
  norm_num at h0
  linarith

/-! ### 5. Forward and backward variation of parameters and Duhamel kernel bound -/

/-- Forward variation-of-parameters solution formula
`x(t) = e_d(t, a) * xₐ + ∫_a^t e_d(t, σ(s)) * f(s) Δs` for the inhomogeneous linear dynamic
initial value problem `x^Δ(t) - d(t) x(t) = f(t)`, `x(a) = xₐ`. -/
@[expose] noncomputable def vopForward (T : TimeScale) (d f : ℝ → ℝ) (a xₐ t : ℝ) : ℝ :=
  T.exp d t a * xₐ + T.deltaIntegral (fun s ↦ T.exp d t (T.sigma s) * f s) a t

/-- Explicit unfolding of `TimeScale.vopForward`. -/
theorem vopForward_def (T : TimeScale) (d f : ℝ → ℝ) (a xₐ t : ℝ) :
    T.vopForward d f a xₐ t =
      T.exp d t a * xₐ + T.deltaIntegral (fun s ↦ T.exp d t (T.sigma s) * f s) a t := rfl

@[simp] theorem vopForward_self (T : TimeScale) (d f : ℝ → ℝ) (a xₐ : ℝ) :
    T.vopForward d f a xₐ a = xₐ := by
  simp [vopForward_def]

/-- Factored form of `TimeScale.vopForward`: for `d ∈ ℛ(𝕋, ℝ)` and `a, t ∈ T`,
`T.vopForward d f a xₐ t = e_d(t, a) * (xₐ + ∫_a^t e_d(a, σ(s)) * f(s) Δs)`. -/
theorem vopForward_eq_mul {T : TimeScale} {d f : ℝ → ℝ} (hd : T.IsRegressive d)
    {a xₐ t : ℝ} (ha : a ∈ T) (ht : t ∈ T) :
    T.vopForward d f a xₐ t =
      T.exp d t a * (xₐ + T.deltaIntegral (fun s ↦ T.exp d a (T.sigma s) * f s) a t) := by
  have hcongr : T.deltaIntegral (fun s ↦ T.exp d t (T.sigma s) * f s) a t =
      T.deltaIntegral (fun s ↦ T.exp d t a * (T.exp d a (T.sigma s) * f s)) a t := by
    refine deltaIntegral_congr_icc ha ht fun s hs ↦ ?_
    rw [← hd.exp_mul_exp ht ha (T.sigma_mem (mem_icc_iff.mp hs).1), mul_assoc]
  rw [vopForward_def, hcongr, deltaIntegral_const_mul, mul_add]

/-- Forward variation of parameters (`C_rd^Δ` regularity): for `d ∈ ℛ(𝕋, ℝ)`, `f ∈ C_rd(𝕋)`,
`a ∈ T`, and `xₐ : ℝ`, `T.vopForward d f a xₐ` belongs to `C_rd^Δ(𝕋)`. -/
theorem IsRegressive.isCrdDelta_vopForward {T : TimeScale} {d f : ℝ → ℝ}
    (hd : T.IsRegressive d) (hf : T.IsRdContinuous f) {a : ℝ} (ha : a ∈ T) (xₐ : ℝ) :
    T.IsCrdDelta (T.vopForward d f a xₐ) := by
  have hg : T.IsRdContinuous (fun s ↦ T.exp d a (T.sigma s) * f s) :=
    (isRdContinuous_comp_sigma_of_continuousOn (hd.continuousOn_exp_right ha)).mul hf
  have hI : T.IsCrdDelta (fun t ↦ xₐ + T.deltaIntegral (fun s ↦ T.exp d a (T.sigma s) * f s) a t) :=
    (isCrdDelta_const T xₐ).add (isCrdDelta_deltaIntegral_right ha hg)
  exact ((hd.isCrdDelta_exp_left ha).mul hI).congr fun t ht ↦ (vopForward_eq_mul hd ha ht).symm

/-- Forward variation of parameters (`HasDeltaDerivAt`): for `d ∈ ℛ(𝕋, ℝ)`, `f ∈ C_rd(𝕋)`,
`a ∈ T`, and `t ∈ T.kappa`, `T.vopForward d f a xₐ` has delta derivative
`d t * T.vopForward d f a xₐ t + f t` at `t`. -/
theorem IsRegressive.hasDeltaDerivAt_vopForward {T : TimeScale} {d f : ℝ → ℝ}
    (hd : T.IsRegressive d) (hf : T.IsRdContinuous f) {a xₐ t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (T.vopForward d f a xₐ) (d t * T.vopForward d f a xₐ t + f t) t := by
  have htT : t ∈ T := T.kappa_subset ht
  let g : ℝ → ℝ := fun s ↦ T.exp d a (T.sigma s) * f s
  have hg : T.IsRdContinuous g :=
    (isRdContinuous_comp_sigma_of_continuousOn (hd.continuousOn_exp_right ha)).mul hf
  let I : ℝ → ℝ := fun τ ↦ xₐ + T.deltaIntegral g a τ
  have hdI : T.HasDeltaDerivAt I (g t) t := by
    simpa only [zero_add] using
      (hasDeltaDerivAt_const T xₐ t).add (hasDeltaDerivAt_deltaIntegral_right ha hg ht)
  have hd_prod := ((hd.hasDeltaDerivAt_exp_left ht ha).mul hdI).congr_of_eqOn
    (fun τ hτ ↦ (vopForward_eq_mul hd ha hτ).symm) htT
  have hval : (d t * T.exp d t a) * I t + T.exp d (T.sigma t) a * g t =
      d t * T.vopForward d f a xₐ t + f t := by
    have hcanc : T.exp d (T.sigma t) a * g t = f t := by
      dsimp [g]
      rw [← mul_assoc, hd.exp_mul_exp (T.sigma_mem htT) ha (T.sigma_mem htT), exp_self, one_mul]
    rw [hcanc, vopForward_eq_mul hd ha htT]
    ring
  rwa [hval] at hd_prod

/-- Forward variation of parameters (`deltaDeriv`): for `d ∈ ℛ(𝕋, ℝ)`, `f ∈ C_rd(𝕋)`, `a ∈ T`,
and `t ∈ T.kappa`,
`T.deltaDeriv (T.vopForward d f a xₐ) t = d t * T.vopForward d f a xₐ t + f t`. -/
theorem IsRegressive.deltaDeriv_vopForward {T : TimeScale} {d f : ℝ → ℝ}
    (hd : T.IsRegressive d) (hf : T.IsRdContinuous f) {a xₐ t : ℝ}
    (ha : a ∈ T) (ht : t ∈ T.kappa) :
    T.deltaDeriv (T.vopForward d f a xₐ) t = d t * T.vopForward d f a xₐ t + f t :=
  (hd.hasDeltaDerivAt_vopForward hf ha ht).deltaDeriv_eq ht

private lemma mem_kappa_of_mem_ico_unordered {T : TimeScale} {s t τ : ℝ}
    (hs : s ∈ T) (ht : t ∈ T) (hτ : τ ∈ T.ico (min s t) (max s t)) : τ ∈ T.kappa :=
  mem_kappa_of_lt (mem_ico_iff.mp hτ).1
    ((max_choice s t).elim (fun e ↦ e.symm ▸ hs) (fun e ↦ e.symm ▸ ht))
    (mem_ico_iff.mp hτ).2.2

/-- Uniqueness for forward variation of parameters: if `d ∈ ℛ(𝕋, ℝ)`, `a ∈ T`, `x ∈ C_rd^Δ(𝕋)`,
and `x^Δ(t) - d(t) x(t) = f(t)` for all `t ∈ T.kappa`, then `x t = T.vopForward d f a (x a) t`
for every `t ∈ T`. -/
theorem IsRegressive.eq_vopForward_of_deltaDeriv_sub_eq {T : TimeScale} {d f x : ℝ → ℝ}
    (hd : T.IsRegressive d) {a : ℝ} (ha : a ∈ T) (hx : T.IsCrdDelta x)
    (h_eq : ∀ t ∈ T.kappa, T.deltaDeriv x t - d t * x t = f t) {t : ℝ} (ht : t ∈ T) :
    x t = T.vopForward d f a (x a) t := by
  let F : ℝ → ℝ := fun u ↦ T.exp d a u * x u
  have hF : T.IsCrdDelta F := (hd.isCrdDelta_exp_right ha).mul hx
  have hF_deriv : ∀ s ∈ T.kappa, T.deltaDeriv F s = T.exp d a (T.sigma s) * f s := by
    intro s hs
    rw [deltaDeriv_mul hs ((hd.isCrdDelta_exp_right ha).deltaDifferentiableAt hs)
      (hx.deltaDifferentiableAt hs), hd.deltaDeriv_exp_right ha hs, ← h_eq s hs]
    ring
  have hint : T.deltaIntegral (fun s ↦ T.exp d a (T.sigma s) * f s) a t =
      T.exp d a t * x t - x a := by
    rw [deltaIntegral_congr_ico_unordered ha ht fun s hs ↦
      (hF_deriv s (mem_kappa_of_mem_ico_unordered ha ht hs)).symm,
      deltaIntegral_deltaDeriv hF ha ht]
    simp [F]
  rw [vopForward_eq_mul hd ha ht, hint]
  have hinv : T.exp d t a * T.exp d a t = 1 :=
    (hd.exp_mul_exp ht ha ht).trans (exp_self T d t)
  calc
    x t = 1 * x t := (one_mul _).symm
    _ = (T.exp d t a * T.exp d a t) * x t := by rw [hinv]
    _ = T.exp d t a * (x a + (T.exp d a t * x t - x a)) := by ring

/-- Backward variation-of-parameters solution formula
`x(t) = e_d(t, b) * x_b - ∫_t^b e_d(t, σ(s)) * f(s) Δs` for the inhomogeneous linear dynamic
terminal value problem `x^Δ(t) - d(t) x(t) = f(t)`, `x(b) = x_b`. -/
@[expose] noncomputable def vopBackward (T : TimeScale) (d f : ℝ → ℝ) (b x_b t : ℝ) : ℝ :=
  T.exp d t b * x_b - T.deltaIntegral (fun s ↦ T.exp d t (T.sigma s) * f s) t b

/-- Explicit unfolding of `TimeScale.vopBackward`. -/
theorem vopBackward_def (T : TimeScale) (d f : ℝ → ℝ) (b x_b t : ℝ) :
    T.vopBackward d f b x_b t =
      T.exp d t b * x_b - T.deltaIntegral (fun s ↦ T.exp d t (T.sigma s) * f s) t b := rfl

@[simp] theorem vopBackward_self (T : TimeScale) (d f : ℝ → ℝ) (b x_b : ℝ) :
    T.vopBackward d f b x_b b = x_b := by
  simp [vopBackward_def]

/-- Orientation bridge identifying `T.vopBackward d f b x_b` with `T.vopForward d f b x_b`. -/
theorem vopBackward_eq_vopForward (T : TimeScale) (d f : ℝ → ℝ) (b x_b : ℝ) :
    T.vopBackward d f b x_b = T.vopForward d f b x_b := by
  ext t
  rw [vopBackward_def, vopForward_def, deltaIntegral_swap T _ b t, sub_neg_eq_add]

/-- Factored form of `TimeScale.vopBackward`: for `d ∈ ℛ(𝕋, ℝ)` and `b, t ∈ T`,
`T.vopBackward d f b x_b t = e_d(t, b) * (x_b - ∫_t^b e_d(b, σ(s)) * f(s) Δs)`. -/
theorem vopBackward_eq_mul {T : TimeScale} {d f : ℝ → ℝ} (hd : T.IsRegressive d)
    {b x_b t : ℝ} (hb : b ∈ T) (ht : t ∈ T) :
    T.vopBackward d f b x_b t =
      T.exp d t b * (x_b - T.deltaIntegral (fun s ↦ T.exp d b (T.sigma s) * f s) t b) := by
  rw [congrFun (vopBackward_eq_vopForward T d f b x_b) t, vopForward_eq_mul hd hb ht,
    deltaIntegral_swap T _ b t, sub_neg_eq_add]

/-- Backward variation of parameters (`C_rd^Δ` regularity): for `d ∈ ℛ(𝕋, ℝ)`, `f ∈ C_rd(𝕋)`,
`b ∈ T`, and `x_b : ℝ`, `T.vopBackward d f b x_b` belongs to `C_rd^Δ(𝕋)`. -/
theorem IsRegressive.isCrdDelta_vopBackward {T : TimeScale} {d f : ℝ → ℝ}
    (hd : T.IsRegressive d) (hf : T.IsRdContinuous f) {b : ℝ} (hb : b ∈ T) (x_b : ℝ) :
    T.IsCrdDelta (T.vopBackward d f b x_b) :=
  vopBackward_eq_vopForward T d f b x_b ▸ hd.isCrdDelta_vopForward hf hb x_b

/-- Backward variation of parameters (`HasDeltaDerivAt`): for `d ∈ ℛ(𝕋, ℝ)`, `f ∈ C_rd(𝕋)`,
`b ∈ T`, and `t ∈ T.kappa`, `T.vopBackward d f b x_b` has delta derivative
`d t * T.vopBackward d f b x_b t + f t` at `t`. -/
theorem IsRegressive.hasDeltaDerivAt_vopBackward {T : TimeScale} {d f : ℝ → ℝ}
    (hd : T.IsRegressive d) (hf : T.IsRdContinuous f) {b x_b t : ℝ}
    (hb : b ∈ T) (ht : t ∈ T.kappa) :
    T.HasDeltaDerivAt (T.vopBackward d f b x_b) (d t * T.vopBackward d f b x_b t + f t) t := by
  rw [vopBackward_eq_vopForward]
  exact hd.hasDeltaDerivAt_vopForward hf hb ht

/-- Backward variation of parameters (`deltaDeriv`): for `d ∈ ℛ(𝕋, ℝ)`, `f ∈ C_rd(𝕋)`, `b ∈ T`,
and `t ∈ T.kappa`,
`T.deltaDeriv (T.vopBackward d f b x_b) t = d t * T.vopBackward d f b x_b t + f t`. -/
theorem IsRegressive.deltaDeriv_vopBackward {T : TimeScale} {d f : ℝ → ℝ}
    (hd : T.IsRegressive d) (hf : T.IsRdContinuous f) {b x_b t : ℝ}
    (hb : b ∈ T) (ht : t ∈ T.kappa) :
    T.deltaDeriv (T.vopBackward d f b x_b) t = d t * T.vopBackward d f b x_b t + f t :=
  (hd.hasDeltaDerivAt_vopBackward hf hb ht).deltaDeriv_eq ht

/-- Uniqueness for backward variation of parameters: if `d ∈ ℛ(𝕋, ℝ)`, `b ∈ T`, `x ∈ C_rd^Δ(𝕋)`,
and `x^Δ(t) - d(t) x(t) = f(t)` for all `t ∈ T.kappa`, then `x t = T.vopBackward d f b (x b) t`
for every `t ∈ T`. -/
theorem IsRegressive.eq_vopBackward_of_deltaDeriv_sub_eq {T : TimeScale} {d f x : ℝ → ℝ}
    (hd : T.IsRegressive d) {b : ℝ} (hb : b ∈ T) (hx : T.IsCrdDelta x)
    (h_eq : ∀ t ∈ T.kappa, T.deltaDeriv x t - d t * x t = f t) {t : ℝ} (ht : t ∈ T) :
    x t = T.vopBackward d f b (x b) t := by
  rw [congrFun (vopBackward_eq_vopForward T d f b (x b)) t]
  exact hd.eq_vopForward_of_deltaDeriv_sub_eq hb hx h_eq ht

/-- Exact integration identity for a nonzero regressive constant `c`: for `t, b ∈ T`,
`∫_t^b e_c(t, σ(s)) Δs = (1 - e_c(t, b)) / c`. -/
theorem deltaIntegral_exp_const_sigma_of_isRegressive {T : TimeScale} {c t b : ℝ}
    (hc : T.IsRegressive (fun _ ↦ c)) (hc0 : c ≠ 0) (ht : t ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun s ↦ T.exp (fun _ ↦ c) t (T.sigma s)) t b =
      (1 - T.exp (fun _ ↦ c) t b) / c := by
  have hftc := deltaIntegral_deltaDeriv (hc.isCrdDelta_exp_right ht) ht hb
  rw [deltaIntegral_congr_ico_unordered ht hb fun s hs ↦
      hc.deltaDeriv_exp_right ht (mem_kappa_of_mem_ico_unordered ht hb hs),
    deltaIntegral_const_mul, exp_self] at hftc
  exact (eq_div_iff hc0).mpr (by linarith)

/-- Positive-constant Duhamel integration identity: for `c > 0` and `t, b ∈ T`,
`∫_t^b e_c(t, σ(s)) Δs = (1 - e_c(t, b)) / c`. -/
theorem deltaIntegral_exp_const_sigma_of_pos {T : TimeScale} {c t b : ℝ}
    (hc : 0 < c) (ht : t ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun s ↦ T.exp (fun _ ↦ c) t (T.sigma s)) t b =
      (1 - T.exp (fun _ ↦ c) t b) / c :=
  deltaIntegral_exp_const_sigma_of_isRegressive (isRegressive_const_of_nonneg hc.le) hc.ne' ht hb

/-- Nonnegativity of `∫_t^b e_c(t, σ(s)) Δs` for `c ≥ 0` and `t ≤ b` in `T`. -/
theorem deltaIntegral_exp_const_sigma_nonneg {T : TimeScale} {c t b : ℝ}
    (hc : 0 ≤ c) (ht : t ∈ T) (hb : b ∈ T) (htb : t ≤ b) :
    0 ≤ T.deltaIntegral (fun s ↦ T.exp (fun _ ↦ c) t (T.sigma s)) t b := by
  have hp : T.IsPosRegressive (fun _ ↦ c) := isPosRegressive_const_of_nonneg hc
  exact deltaIntegral_nonneg ht hb htb
    (isRdContinuous_comp_sigma_of_continuousOn (hp.isRegressive.continuousOn_exp_right ht))
    fun s _ ↦ (hp.exp_pos t (T.sigma s)).le

/-- Uniform `1 / c` upper bound on the backward positive-constant Duhamel integral: for `c > 0`
and `t, b ∈ T`, `∫_t^b e_c(t, σ(s)) Δs ≤ 1 / c`. -/
theorem deltaIntegral_exp_const_sigma_le_one_div {T : TimeScale} {c t b : ℝ}
    (hc : 0 < c) (ht : t ∈ T) (hb : b ∈ T) :
    T.deltaIntegral (fun s ↦ T.exp (fun _ ↦ c) t (T.sigma s)) t b ≤ 1 / c := by
  rw [deltaIntegral_exp_const_sigma_of_pos hc ht hb]
  have hpos : 0 < T.exp (fun _ ↦ c) t b := (isPosRegressive_const_of_nonneg hc.le).exp_pos t b
  exact div_le_div_of_nonneg_right (by linarith) hc.le

/-- Right-dense continuity of the Duhamel integrand `s ↦ |T.exp d a (T.sigma s)|` for
`d ∈ ℛ(𝕋, ℝ)` and `a ∈ T`. -/
theorem IsRegressive.isRdContinuous_abs_exp_sigma {T : TimeScale} {d : ℝ → ℝ}
    (hd : T.IsRegressive d) {a : ℝ} (ha : a ∈ T) :
    T.IsRdContinuous (fun s ↦ |T.exp d a (T.sigma s)|) :=
  (isRdContinuous_comp_sigma_of_continuousOn (hd.continuousOn_exp_right ha)).abs

private lemma deltaIntegral_abs_exp_sigma_bounds {T : TimeScale} {d : ℝ → ℝ}
    (hd : T.IsRegressive d) {a b t : ℝ} (ha : a ∈ T) (hb : b ∈ T) (ht : t ∈ T.icc a b) :
    0 ≤ T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a t ∧
      T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a t ≤
        T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a b := by
  obtain ⟨htT, hat, htb⟩ := mem_icc_iff.mp ht
  have hg := hd.isRdContinuous_abs_exp_sigma ha
  have h1 := deltaIntegral_nonneg ha htT hat hg fun _ _ ↦ abs_nonneg _
  have h2 := deltaIntegral_nonneg htT hb htb hg fun _ _ ↦ abs_nonneg _
  exact ⟨h1, by linarith [deltaIntegral_add_adjacent ha htT hb hg]⟩

/-- Pointwise nonnegativity of the Duhamel factor `|e_d(t, a)| * ∫_a^t |e_d(a, σ(s))| Δs` for
`d ∈ ℛ(𝕋, ℝ)` and `a ≤ t` in `T`. -/
theorem IsRegressive.duhamel_nonneg {T : TimeScale} {d : ℝ → ℝ}
    (hd : T.IsRegressive d) {a t : ℝ} (ha : a ∈ T) (ht : t ∈ T) (hat : a ≤ t) :
    0 ≤ |T.exp d t a| * T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a t :=
  mul_nonneg (abs_nonneg _)
    (deltaIntegral_nonneg ha ht hat (hd.isRdContinuous_abs_exp_sigma ha) fun _ _ ↦ abs_nonneg _)

/-- Compact-interval boundedness of the Duhamel factor: for `d ∈ ℛ(𝕋, ℝ)` and `a ≤ b` in `T`,
`t ↦ |e_d(t, a)| * ∫_a^t |e_d(a, σ(s))| Δs` is bounded above on `T.icc a b`. -/
theorem IsRegressive.bddAbove_duhamel {T : TimeScale} {d : ℝ → ℝ}
    (hd : T.IsRegressive d) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    BddAbove ((fun t ↦ |T.exp d t a| *
      T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a t) '' T.icc a b) := by
  rcases (isRdContinuous_of_continuousOn (hd.continuousOn_exp_left ha)).exists_abs_le_icc
      ha hb hab with
    ⟨M₁, hM₁0, hM₁⟩
  refine ⟨M₁ * T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a b, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hint_nn, hint_le⟩ := deltaIntegral_abs_exp_sigma_bounds hd ha hb ht
  exact mul_le_mul (hM₁ t ht) hint_le hint_nn hM₁0

/-- Explicit compact-interval Duhamel bound: for `d ∈ ℛ(𝕋, ℝ)` and `a ≤ b` in `T`, the supremum
of `|e_d(t, a)| * ∫_a^t |e_d(a, σ(s))| Δs` over `T.icc a b` is nonnegative and bounded above by
`(sSup ((fun t ↦ |e_d(t, a)|) '' T.icc a b)) * ∫_a^b |e_d(a, σ(s))| Δs`. -/
theorem IsRegressive.csSup_duhamel_le {T : TimeScale} {d : ℝ → ℝ}
    (hd : T.IsRegressive d) {a b : ℝ} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≤ b) :
    0 ≤ sSup ((fun t ↦ |T.exp d t a| *
        T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a t) '' T.icc a b) ∧
      sSup ((fun t ↦ |T.exp d t a| *
        T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a t) '' T.icc a b) ≤
      sSup ((fun t ↦ |T.exp d t a|) '' T.icc a b) *
        T.deltaIntegral (fun s ↦ |T.exp d a (T.sigma s)|) a b := by
  have ha_icc : a ∈ T.icc a b := mem_icc_iff.mpr ⟨ha, le_rfl, hab⟩
  rcases (isRdContinuous_of_continuousOn (hd.continuousOn_exp_left ha)).exists_abs_le_icc
      ha hb hab with
    ⟨M₁, -, hM₁⟩
  have hbdd_exp : BddAbove ((fun t ↦ |T.exp d t a|) '' T.icc a b) := by
    refine ⟨M₁, ?_⟩; rintro _ ⟨t, ht, rfl⟩; exact hM₁ t ht
  have hsup_nn : 0 ≤ sSup ((fun t ↦ |T.exp d t a|) '' T.icc a b) :=
    (abs_nonneg (T.exp d a a)).trans (le_csSup hbdd_exp (mem_image_of_mem _ ha_icc))
  refine ⟨(hd.duhamel_nonneg ha ha le_rfl).trans
      (le_csSup (hd.bddAbove_duhamel ha hb hab) (mem_image_of_mem _ ha_icc)),
    csSup_le ⟨_, mem_image_of_mem _ ha_icc⟩ ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨hint_nn, hint_le⟩ := deltaIntegral_abs_exp_sigma_bounds hd ha hb ht
  exact mul_le_mul (le_csSup hbdd_exp (mem_image_of_mem _ ht)) hint_le hint_nn hsup_nn

end PaperLib.Analysis.TimeScale
