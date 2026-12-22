module

public import PaperLib.NumericalAnalysis.Approximation.UnitaryRational.Compactness

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Phase Equioscillation, de la Vallée–Poussin Bounds, and Uniqueness

This module develops the alternating phase-error characterization for imaginary-axis unitary
rational approximants to `x ↦ exp (i ω x)` on `[-1, 1]`, including:

* `RatFunc.maxPhaseError`: uniform supremum of `|phaseFun r x - ω * x|` on `[-1, 1]`.
* `RatFunc.IsAlternatingPhasePoints`: alternating sign of the phase error along `2n + 2` ordered
  nodes in `[-1, 1]`.
* `RatFunc.IsUnitaryPhaseEquioscillating`: equioscillation of the phase error at `2n + 2` ordered
  nodes with sign pattern `(-1)^j * maxPhaseError ω r` (the forced leading sign for `0 < ω`).
* de la Vallée–Poussin lower bounds in both phase error and approximation error
  (`RatFunc.le_maxPhaseError_of_alternating_phase`,
  `RatFunc.le_unitaryBestError_of_alternating_phase`).
* Forced endpoint/parity/non-degeneracy theorem
  (`RatFunc.isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError`) and double-root
  multiplicity counting uniqueness
  (`RatFunc.IsUnitaryPhaseEquioscillating.eq_of_imagUniformError_le`).

## References

* Tobias Jawecki, *Computing the unitary best approximant to the exponential function*,
  arXiv:2504.10062 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial Real

namespace RatFunc

/-! ### Maximal Phase Error and Sine Bridge -/

/-- Uniform phase error `max_{x ∈ [-1, 1]} |phaseFun r x - ω * x|`. -/
noncomputable def maxPhaseError (ω : ℝ) (r : RatFunc ℂ) : ℝ :=
  sSup ((fun x : ℝ ↦ |phaseFun r x - ω * x|) '' Set.Icc (-1 : ℝ) 1)

/-- Definitional unfolding of `RatFunc.maxPhaseError`. -/
theorem maxPhaseError_def (ω : ℝ) (r : RatFunc ℂ) :
    maxPhaseError ω r =
      sSup ((fun x : ℝ ↦ |phaseFun r x - ω * x|) '' Set.Icc (-1 : ℝ) 1) := by rfl

/-- `RatFunc.maxPhaseError` is always nonnegative. -/
theorem maxPhaseError_nonneg (ω : ℝ) (r : RatFunc ℂ) : 0 ≤ maxPhaseError ω r := by
  rw [maxPhaseError_def]
  exact Real.sSup_nonneg (by rintro _ ⟨x, _, rfl⟩; exact abs_nonneg _)

/-- At `ω = 0` and `r = 1`, `RatFunc.maxPhaseError 0 1 = 0`. -/
@[simp]
theorem maxPhaseError_zero_one : maxPhaseError 0 (1 : RatFunc ℂ) = 0 := by
  have hderiv : ∀ t : ℝ, phaseDeriv (1 : RatFunc ℂ) t = 0 := fun t ↦ by
    rw [phaseDeriv_def]
    simp
  have hphase : ∀ x : ℝ, phaseFun (1 : RatFunc ℂ) x = 0 := fun x ↦ by
    rw [phaseFun_def]
    simp [hderiv]
  rw [maxPhaseError_def]
  refine le_antisymm (Real.sSup_le ?_ le_rfl) (Real.sSup_nonneg ?_)
  · rintro _ ⟨x, _, rfl⟩
    simp [hphase x]
  · rintro _ ⟨x, _, rfl⟩
    exact abs_nonneg _

private lemma continuous_absPhaseError (ω : ℝ) {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    Continuous (fun x : ℝ ↦ |phaseFun r x - ω * x|) :=
  (hr.continuous_phaseFun.sub (continuous_const.mul continuous_id)).abs

private lemma bddAbove_absPhaseError (ω : ℝ) {r : RatFunc ℂ} (hr : r.IsImagUnitary) :
    BddAbove ((fun x : ℝ ↦ |phaseFun r x - ω * x|) '' Set.Icc (-1 : ℝ) 1) :=
  (isCompact_Icc.image (continuous_absPhaseError ω hr)).bddAbove

/-- Pointwise bound on `Set.Icc (-1 : ℝ) 1` by `RatFunc.maxPhaseError`. -/
theorem IsImagUnitary.abs_phaseFun_sub_le_maxPhaseError {ω : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |phaseFun r x - ω * x| ≤ maxPhaseError ω r :=
  le_csSup (bddAbove_absPhaseError ω hr) ⟨x, hx, rfl⟩

/-- Attainment of `RatFunc.maxPhaseError` on `Set.Icc (-1 : ℝ) 1`. -/
theorem IsImagUnitary.exists_abs_phaseFun_sub_eq_maxPhaseError (ω : ℝ) {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) :
    ∃ x ∈ Set.Icc (-1 : ℝ) 1, |phaseFun r x - ω * x| = maxPhaseError ω r := by
  have hne : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨x, hx, hmax⟩ := isCompact_Icc.exists_isMaxOn hne
    (continuous_absPhaseError ω hr).continuousOn
  refine ⟨x, hx, le_antisymm (hr.abs_phaseFun_sub_le_maxPhaseError hx) ?_⟩
  rw [maxPhaseError_def]
  exact csSup_le (hne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hmax hy)

/-- When `imagUniformError ω r < 2`, `maxPhaseError ω r < π`. -/
theorem IsImagUnitary.maxPhaseError_lt_pi {ω : ℝ} {r : RatFunc ℂ} (hr : r.IsImagUnitary)
    (hlt : imagUniformError ω r < 2) : maxPhaseError ω r < Real.pi := by
  obtain ⟨x, hx, hEq⟩ := hr.exists_abs_phaseFun_sub_eq_maxPhaseError ω
  rw [← hEq]
  exact hr.abs_phaseFun_sub_lt_pi hlt hx

/-- For `imagUniformError ω r < 2`, `imagUniformError ω r = 2 * sin (maxPhaseError ω r / 2)`. -/
theorem IsImagUnitary.imagUniformError_eq_two_mul_sin_maxPhaseError {ω : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) (hlt : imagUniformError ω r < 2) :
    imagUniformError ω r = 2 * Real.sin (maxPhaseError ω r / 2) := by
  have hlt_pi := hr.maxPhaseError_lt_pi hlt
  have hle : imagUniformError ω r ≤ 2 * Real.sin (maxPhaseError ω r / 2) := by
    rw [hr.imagUniformError_le_iff]
    intro x hx
    rw [hr.norm_sub_exp_eq_two_mul_sin_abs_phase hlt hx]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    refine Real.strictMonoOn_sin.monotoneOn ?_ ?_ ?_
    · have := abs_nonneg (phaseFun r x - ω * x)
      have := (hr.abs_phaseFun_sub_lt_pi hlt hx).le
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · have := maxPhaseError_nonneg ω r
      exact ⟨by linarith [Real.pi_pos], by linarith⟩
    · exact div_le_div_of_nonneg_right (hr.abs_phaseFun_sub_le_maxPhaseError hx) (by norm_num)
  have hge : 2 * Real.sin (maxPhaseError ω r / 2) ≤ imagUniformError ω r := by
    obtain ⟨x, hx, hEq⟩ := hr.exists_abs_phaseFun_sub_eq_maxPhaseError ω
    rw [← hEq, ← hr.norm_sub_exp_eq_two_mul_sin_abs_phase hlt hx]
    exact hr.norm_sub_exp_le_imagUniformError hx
  exact le_antisymm hle hge

/-- Strict positivity of `maxPhaseError` when `ω ≠ 0`. -/
theorem IsImagUnitary.maxPhaseError_pos {ω : ℝ} (hω : ω ≠ 0) {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) : 0 < maxPhaseError ω r := by
  by_contra! hle
  have h0 : maxPhaseError ω r = 0 := le_antisymm hle (maxPhaseError_nonneg ω r)
  refine not_ratFunc_eval_imag_eq_exp hω r fun x hx ↦ ?_
  have hle_x : |phaseFun r x - ω * x| ≤ 0 := h0 ▸ hr.abs_phaseFun_sub_le_maxPhaseError hx
  have hgx : phaseFun r x = ω * x := sub_eq_zero.mp (abs_nonpos_iff.mp hle_x)
  rw [← hr.exp_I_mul_phaseFun x, hgx]
  congr 1
  push_cast
  ring

/-- Comparison of uniform errors via maximal phase errors for sub-maximal unitary approximants. -/
theorem IsImagUnitary.maxPhaseError_le_iff {ω : ℝ} {r₁ r₂ : RatFunc ℂ} (h₁ : r₁.IsImagUnitary)
    (h₂ : r₂.IsImagUnitary) (hlt₁ : imagUniformError ω r₁ < 2) (hlt₂ : imagUniformError ω r₂ < 2) :
    maxPhaseError ω r₁ ≤ maxPhaseError ω r₂ ↔
      imagUniformError ω r₁ ≤ imagUniformError ω r₂ := by
  rw [h₁.imagUniformError_eq_two_mul_sin_maxPhaseError hlt₁,
    h₂.imagUniformError_eq_two_mul_sin_maxPhaseError hlt₂]
  have hm₁ : maxPhaseError ω r₁ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [maxPhaseError_nonneg ω r₁, Real.pi_pos],
      by linarith [h₁.maxPhaseError_lt_pi hlt₁]⟩
  have hm₂ : maxPhaseError ω r₂ / 2 ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [maxPhaseError_nonneg ω r₂, Real.pi_pos],
      by linarith [h₂.maxPhaseError_lt_pi hlt₂]⟩
  constructor
  · intro h
    exact mul_le_mul_of_nonneg_left
      (Real.strictMonoOn_sin.monotoneOn hm₁ hm₂ (by linarith)) (by norm_num)
  · intro h
    have hsin : Real.sin (maxPhaseError ω r₁ / 2) ≤ Real.sin (maxPhaseError ω r₂ / 2) := by linarith
    have hdiv : maxPhaseError ω r₁ / 2 ≤ maxPhaseError ω r₂ / 2 :=
      Real.strictMonoOn_sin.le_iff_le hm₁ hm₂ |>.mp hsin
    linarith

/-! ### Alternating Points and Phase Equioscillation -/

/-- `τ : Fin (2 * n + 2) → ℝ` is an alternating-phase chain for `r` at frequency `ω` if `τ` is
strictly increasing in `[-1, 1]` and `phaseFun r (τ j) - ω * τ j` alternates in sign. -/
def IsAlternatingPhasePoints (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (τ : Fin (2 * n + 2) → ℝ) : Prop :=
  StrictMono τ ∧
  (∀ j, τ j ∈ Set.Icc (-1 : ℝ) 1) ∧
  ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
    ∀ j : Fin (2 * n + 2),
      phaseFun r (τ j) - ω * τ j = s * (-1 : ℝ) ^ (j : ℕ) * |phaseFun r (τ j) - ω * τ j|

/-- Definitional characterization of `RatFunc.IsAlternatingPhasePoints`. -/
theorem isAlternatingPhasePoints_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (τ : Fin (2 * n + 2) → ℝ) :
    IsAlternatingPhasePoints n ω r τ ↔
      StrictMono τ ∧
      (∀ j, τ j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        ∀ j : Fin (2 * n + 2),
          phaseFun r (τ j) - ω * τ j = s * (-1 : ℝ) ^ (j : ℕ) * |phaseFun r (τ j) - ω * τ j| := by
  rfl

/-- `r` has equioscillating phase error at `η : Fin (2 * n + 2) → ℝ` if `η` is strictly increasing
in `[-1, 1]` and `phaseFun r (η j) - ω * η j = (-1)^j * maxPhaseError ω r`.

This predicate fixes the leading sign `s = 1`, which is the forced sign pattern for `0 < ω`
(see `isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError`). For `ω < 0` the forced
leading sign reverses to `s = -1`, while at `ω = 0` the constant approximant `r = 1` satisfies
the condition degenerately with `maxPhaseError 0 1 = 0`. -/
def IsUnitaryPhaseEquioscillating (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) : Prop :=
  StrictMono η ∧
  (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧
  ∀ j : Fin (2 * n + 2),
    phaseFun r (η j) - ω * η j = (-1 : ℝ) ^ (j : ℕ) * maxPhaseError ω r

/-- Definitional characterization of `RatFunc.IsUnitaryPhaseEquioscillating`. -/
theorem isUnitaryPhaseEquioscillating_def (n : ℕ) (ω : ℝ) (r : RatFunc ℂ)
    (η : Fin (2 * n + 2) → ℝ) :
    IsUnitaryPhaseEquioscillating n ω r η ↔
      StrictMono η ∧
      (∀ j, η j ∈ Set.Icc (-1 : ℝ) 1) ∧
      ∀ j : Fin (2 * n + 2),
        phaseFun r (η j) - ω * η j = (-1 : ℝ) ^ (j : ℕ) * maxPhaseError ω r := by
  rfl

/-- Every equioscillating point set is an alternating-phase point set. -/
theorem IsUnitaryPhaseEquioscillating.isAlternatingPhasePoints {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    {η : Fin (2 * n + 2) → ℝ} (h : IsUnitaryPhaseEquioscillating n ω r η) :
    IsAlternatingPhasePoints n ω r η := by
  rcases h with ⟨hmono, hmem, hEq⟩
  refine ⟨hmono, hmem, 1, Or.inl rfl, fun j ↦ ?_⟩
  rw [one_mul, hEq j, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (maxPhaseError_nonneg ω r)]

/-- At every equioscillating node, the approximation error equals `imagUniformError ω r`. -/
theorem IsUnitaryPhaseEquioscillating.norm_sub_exp_at_eq {n : ℕ} {ω : ℝ} {r : RatFunc ℂ}
    (hr : r.IsImagUnitary) (hlt : imagUniformError ω r < 2) {η : Fin (2 * n + 2) → ℝ}
    (h : IsUnitaryPhaseEquioscillating n ω r η) (j : Fin (2 * n + 2)) :
    ‖r.eval (RingHom.id ℂ) (Complex.I * η j) - Complex.exp (Complex.I * ω * η j)‖ =
      imagUniformError ω r := by
  rcases h with ⟨_, hmem, hEq⟩
  rw [hr.norm_sub_exp_eq_two_mul_sin_abs_phase hlt (hmem j),
    hr.imagUniformError_eq_two_mul_sin_maxPhaseError hlt, hEq j,
    abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (maxPhaseError_nonneg ω r)]

/-! ### de la Vallée–Poussin Lower Bounds -/

/-- Phase-error comparison (de la Vallée–Poussin): if `r₁, r₂ ∈ unitaryRatSet n` and `r₁` has
alternating phase errors at `τ`, then `r₂` cannot achieve strictly smaller phase error at every
`τ j`. -/
theorem le_max_abs_phaseError_of_alternating_phase {n : ℕ} {ω : ℝ} {r₁ r₂ : RatFunc ℂ}
    (hr₁ : r₁ ∈ unitaryRatSet n) (hr₂ : r₂ ∈ unitaryRatSet n)
    {τ : Fin (2 * n + 2) → ℝ} (halt : IsAlternatingPhasePoints n ω r₁ τ) :
    ∃ j : Fin (2 * n + 2),
      |phaseFun r₁ (τ j) - ω * τ j| ≤ |phaseFun r₂ (τ j) - ω * τ j| := by
  rcases halt with ⟨hmono, hmem, s, hs, halt_eq⟩
  have hu₁ := (mem_unitaryRatSet_iff.mp hr₁).2.2
  have hu₂ := (mem_unitaryRatSet_iff.mp hr₂).2.2
  by_contra! hlt_all
  let Δ : ℝ → ℝ := fun x ↦ phaseFun r₁ x - phaseFun r₂ x
  have hΔ_cont : Continuous Δ := hu₁.continuous_phaseFun.sub hu₂.continuous_phaseFun
  have hsign : ∀ j : Fin (2 * n + 2),
      0 < s * (-1 : ℝ) ^ (j : ℕ) * Δ (τ j) := fun j ↦ by
    have he1 := halt_eq j
    have he2 := hlt_all j
    have hs_sq : (s * (-1 : ℝ) ^ (j : ℕ)) * (s * (-1 : ℝ) ^ (j : ℕ)) = 1 := by
      rcases hs with rfl | rfl <;>
        simp [← pow_add, ← two_mul, pow_mul]
    calc 0 < |phaseFun r₁ (τ j) - ω * τ j| - |phaseFun r₂ (τ j) - ω * τ j| := sub_pos.mpr he2
      _ ≤ |phaseFun r₁ (τ j) - ω * τ j| -
            (s * (-1 : ℝ) ^ (j : ℕ)) * (phaseFun r₂ (τ j) - ω * τ j) := by
          have habs : (s * (-1 : ℝ) ^ (j : ℕ)) * (phaseFun r₂ (τ j) - ω * τ j) ≤
              |phaseFun r₂ (τ j) - ω * τ j| := by
            rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ (j : ℕ) with hj | hj <;>
              rw [hj] <;> simp only [one_mul, neg_one_mul, neg_neg, mul_one]
            · exact le_abs_self _
            · exact neg_le_abs _
            · exact neg_le_abs _
            · exact le_abs_self _
          linarith
      _ = (s * (-1 : ℝ) ^ (j : ℕ)) * (s * (-1 : ℝ) ^ (j : ℕ)) *
            |phaseFun r₁ (τ j) - ω * τ j| -
            (s * (-1 : ℝ) ^ (j : ℕ)) * (phaseFun r₂ (τ j) - ω * τ j) := by
          rw [hs_sq, one_mul]
      _ = s * (-1 : ℝ) ^ (j : ℕ) * Δ (τ j) := by
          dsimp [Δ]
          rw [mul_assoc, ← he1]
          ring
  have hzero : ∀ k : Fin (2 * n + 1),
      ∃ t ∈ Set.Ioo (τ k.castSucc) (τ k.succ), Δ t = 0 := fun k ↦ by
    have hk_lt : τ k.castSucc < τ k.succ := hmono Fin.castSucc_lt_succ
    have h_opp : (0 < Δ (τ k.castSucc) ∧ Δ (τ k.succ) < 0) ∨
        (Δ (τ k.castSucc) < 0 ∧ 0 < Δ (τ k.succ)) := by
      have ha := hsign k.castSucc
      have hb := hsign k.succ
      simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg, mul_one] at ha hb
      rcases hs with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ (k : ℕ) with hk | hk
      all_goals
        rw [hk] at ha hb
        norm_num at ha hb
        tauto
    rcases h_opp with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (Δ (τ k.succ)) (Δ (τ k.castSucc)) := ⟨hb.le, ha.le⟩
      obtain ⟨t, ht, hΔt⟩ := intermediate_value_Icc' hk_lt.le hΔ_cont.continuousOn h0_mem
      have hne_l : t ≠ τ k.castSucc := fun h ↦ by linarith [h ▸ hΔt]
      have hne_r : t ≠ τ k.succ := fun h ↦ by linarith [h ▸ hΔt]
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 hne_l.symm, lt_of_le_of_ne ht.2 hne_r⟩, hΔt⟩
    · have h0_mem : (0 : ℝ) ∈ Set.Icc (Δ (τ k.castSucc)) (Δ (τ k.succ)) := ⟨ha.le, hb.le⟩
      obtain ⟨t, ht, hΔt⟩ := intermediate_value_Icc hk_lt.le hΔ_cont.continuousOn h0_mem
      have hne_l : t ≠ τ k.castSucc := fun h ↦ by linarith [h ▸ hΔt]
      have hne_r : t ≠ τ k.succ := fun h ↦ by linarith [h ▸ hΔt]
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 hne_l.symm, lt_of_le_of_ne ht.2 hne_r⟩, hΔt⟩
  choose t ht_mem ht_zero using hzero
  have ht_mono : StrictMono t := fun i j hij ↦ by
    have hij_le : i.succ ≤ j.castSucc := hij
    exact (ht_mem i).2.trans_le ((hmono.monotone hij_le).trans (ht_mem j).1.le)
  have heq_r : r₁ = r₂ := by
    refine eq_of_eval_imag_eq (mem_unitaryRatSet_iff.mp hr₁).1 (mem_unitaryRatSet_iff.mp hr₁).2.1
      (mem_unitaryRatSet_iff.mp hr₂).1 (mem_unitaryRatSet_iff.mp hr₂).2.1 ht_mono.injective
      (fun j ↦ hu₁.denom_eval_imag_ne_zero _) (fun j ↦ hu₂.denom_eval_imag_ne_zero _) fun j ↦ ?_
    rw [← hu₁.exp_I_mul_phaseFun (t j), ← hu₂.exp_I_mul_phaseFun (t j)]
    have hphase_eq : phaseFun r₁ (t j) = phaseFun r₂ (t j) := sub_eq_zero.mp (ht_zero j)
    rw [hphase_eq]
  subst heq_r
  exact absurd (hlt_all 0) (lt_irrefl _)

/-- de la Vallée–Poussin lower bound on the maximal phase error: if `r, rBest ∈ unitaryRatSet n`
and `r` has alternating phase errors at `τ`, then the minimum of `|phaseFun r (τ j) - ω * τ j|`
bounds `maxPhaseError ω rBest`. -/
theorem le_maxPhaseError_of_alternating_phase {n : ℕ} {ω : ℝ} {r rBest : RatFunc ℂ}
    (hr : r ∈ unitaryRatSet n) (hrBest : rBest ∈ unitaryRatSet n)
    {τ : Fin (2 * n + 2) → ℝ} (halt : IsAlternatingPhasePoints n ω r τ) :
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ |phaseFun r (τ j) - ω * τ j|) ≤
      maxPhaseError ω rBest := by
  obtain ⟨j, hj⟩ := le_max_abs_phaseError_of_alternating_phase hr hrBest halt
  have huBest := (mem_unitaryRatSet_iff.mp hrBest).2.2
  have hmem := halt.2.1 j
  exact (Finset.inf'_le _ (Finset.mem_univ j)).trans
    (hj.trans (huBest.abs_phaseFun_sub_le_maxPhaseError hmem))

/-- de la Vallée–Poussin lower bound on the unitary best approximation error: for `0 ≤ ω < (n+1)π`,
if `r ∈ unitaryRatSet n` has `imagUniformError ω r < 2` and alternating phase errors at `τ`, then
`min_j ‖r(i τ_j) - exp(i ω τ_j)‖ ≤ unitaryBestError n ω`. -/
theorem le_unitaryBestError_of_alternating_phase {n : ℕ} {ω : ℝ}
    (hω0 : 0 ≤ ω) (hω_lt : ω < (n + 1 : ℝ) * Real.pi)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n) (hlt : imagUniformError ω r < 2)
    {τ : Fin (2 * n + 2) → ℝ} (halt : IsAlternatingPhasePoints n ω r τ) :
    Finset.univ.inf' Finset.univ_nonempty
        (fun j ↦ ‖r.eval (RingHom.id ℂ) (Complex.I * τ j) - Complex.exp (Complex.I * ω * τ j)‖) ≤
      unitaryBestError n ω := by
  obtain ⟨rBest, hrBest, hErr⟩ := exists_unitaryBestApproximant n ω
  have hltBest : imagUniformError ω rBest < 2 := hErr ▸ unitaryBestError_lt_two hω0 hω_lt
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  have huBest := (mem_unitaryRatSet_iff.mp hrBest).2.2
  have hphase := le_maxPhaseError_of_alternating_phase hr hrBest halt
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun j : Fin (2 * n + 2) ↦ |phaseFun r (τ j) - ω * τ j|)
  have hk_le : |phaseFun r (τ k) - ω * τ k| ≤ maxPhaseError ω rBest := hk ▸ hphase
  have hsin_le :
      2 * Real.sin (|phaseFun r (τ k) - ω * τ k| / 2) ≤
        2 * Real.sin (maxPhaseError ω rBest / 2) := by
    refine mul_le_mul_of_nonneg_left (Real.strictMonoOn_sin.monotoneOn ?_ ?_ (by linarith))
      (by norm_num)
    · exact ⟨by linarith [Real.pi_pos, abs_nonneg (phaseFun r (τ k) - ω * τ k)],
        by linarith [hu.abs_phaseFun_sub_lt_pi hlt (halt.2.1 k)]⟩
    · exact ⟨by linarith [Real.pi_pos, maxPhaseError_nonneg ω rBest],
        by linarith [huBest.maxPhaseError_lt_pi hltBest]⟩
  rw [← hu.norm_sub_exp_eq_two_mul_sin_abs_phase hlt (halt.2.1 k),
    ← huBest.imagUniformError_eq_two_mul_sin_maxPhaseError hltBest, hErr] at hsin_le
  exact (Finset.inf'_le _ (Finset.mem_univ k)).trans hsin_le

/-! ### Forced Endpoints, Parity, and Non-Degeneracy of Equioscillation -/

private lemma poly_eval_lt_zero_of_even_natDegree_leadingCoeff_neg {P : ℝ[X]}
    (heven : Even P.natDegree) (hlc : P.leadingCoeff < 0) :
    ∃ R : ℝ, ∀ x : ℝ, R < |x| → P.eval x < 0 := by
  by_cases h0 : P.natDegree = 0
  · refine ⟨0, fun x _ ↦ ?_⟩
    rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.eval_C]
    have hlc_eq : P.leadingCoeff = P.coeff 0 := by
      rw [Polynomial.leadingCoeff, h0]
    rwa [← hlc_eq]
  · set k : ℕ := P.natDegree
    have hk_pos : 0 < k := Nat.pos_of_ne_zero h0
    set M : ℝ := ∑ i ∈ Finset.range k, |P.coeff i|
    have hM_nonneg : 0 ≤ M := Finset.sum_nonneg fun i _ ↦ abs_nonneg _
    set a : ℝ := -P.leadingCoeff
    have ha_pos : 0 < a := neg_pos.mpr hlc
    refine ⟨max 1 (2 * M / a), fun x hx ↦ ?_⟩
    have hx1 : 1 < |x| := lt_of_le_of_lt (le_max_left _ _) hx
    have hxM : 2 * M / a < |x| := lt_of_le_of_lt (le_max_right _ _) hx
    have hsum : P.eval x = P.leadingCoeff * x ^ k + ∑ i ∈ Finset.range k, P.coeff i * x ^ i := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      rfl
    have hpow_even : x ^ k = |x| ^ k := by
      obtain ⟨m, hm⟩ := heven
      rw [hm, ← two_mul, pow_mul, pow_mul, sq_abs]
    have htail : ∑ i ∈ Finset.range k, P.coeff i * x ^ i ≤ M * |x| ^ (k - 1) := by
      calc ∑ i ∈ Finset.range k, P.coeff i * x ^ i
          ≤ |∑ i ∈ Finset.range k, P.coeff i * x ^ i| := le_abs_self _
        _ ≤ ∑ i ∈ Finset.range k, |P.coeff i * x ^ i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i ∈ Finset.range k, |P.coeff i| * |x| ^ i := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_pow]
        _ ≤ ∑ i ∈ Finset.range k, |P.coeff i| * |x| ^ (k - 1) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rw [Finset.mem_range] at hi
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ hx1.le (Nat.le_pred_of_lt hi)) (abs_nonneg _)
        _ = M * |x| ^ (k - 1) := by rw [← Finset.sum_mul]
    have hpow_split : |x| ^ k = |x| * |x| ^ (k - 1) := by
      have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk_pos).symm
      conv_lhs => rw [hk1, pow_succ']
    have hneg_lead : M * |x| ^ (k - 1) < (a / 2) * |x| ^ k := by
      have hMx : M < (a / 2) * |x| := by
        have h1 : 2 * M < |x| * a := (div_lt_iff₀ ha_pos).mp hxM
        linarith
      have hxp : 0 < |x| ^ (k - 1) := pow_pos (by linarith) _
      calc M * |x| ^ (k - 1) < ((a / 2) * |x|) * |x| ^ (k - 1) :=
            mul_lt_mul_of_pos_right hMx hxp
        _ = (a / 2) * (|x| * |x| ^ (k - 1)) := by ring
        _ = (a / 2) * |x| ^ k := by rw [← hpow_split]
    have hxkp : 0 < |x| ^ k := pow_pos (by linarith) k
    have hhalf : 0 < (a / 2) * |x| ^ k := mul_pos (half_pos ha_pos) hxkp
    rw [hsum, hpow_even]
    have hlead_eq : P.leadingCoeff * |x| ^ k = -2 * ((a / 2) * |x| ^ k) := by
      dsimp [a]; ring
    linarith [htail, hneg_lead, hhalf, hlead_eq]

private lemma poly_phaseDeriv_spec {n : ℕ} {ω : ℝ} (hω : 0 < ω) {r : RatFunc ℂ}
    (hr : r ∈ unitaryRatSet n) :
    ∃ (A B P : ℝ[X]),
      A.natDegree ≤ r.num.natDegree ∧
      B.natDegree ≤ r.num.natDegree ∧
      (A.natDegree = r.num.natDegree ∨ B.natDegree = r.num.natDegree) ∧
      (∀ x : ℝ, 0 < A.eval x ^ 2 + B.eval x ^ 2) ∧
      P.natDegree = 2 * r.num.natDegree ∧
      P ≠ 0 ∧
      P.leadingCoeff < 0 ∧
      (∀ x : ℝ, deriv (fun t ↦ phaseFun r t - ω * t) x =
        P.eval x / (A.eval x ^ 2 + B.eval x ^ 2)) := by
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  obtain ⟨θ, A, B, hA_deg, hB_deg, hAB_deg, _, hpos, hrep⟩ := hu.exists_realPoly_pair
  set d : ℕ := r.num.natDegree
  set D : ℝ[X] := A ^ 2 + B ^ 2
  set N : ℝ[X] := 2 * (A * B.derivative - A.derivative * B)
  set P : ℝ[X] := N - Polynomial.C ω * D
  have hD_deg_le : D.natDegree ≤ 2 * d := by
    have h1 : (A ^ 2).natDegree ≤ 2 * d :=
      (Polynomial.natDegree_pow_le).trans (by omega)
    have h2 : (B ^ 2).natDegree ≤ 2 * d :=
      (Polynomial.natDegree_pow_le).trans (by omega)
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 h2)
  have hsq_coeff : ∀ (f : ℝ[X]), f.natDegree ≤ d → (f ^ 2).coeff (2 * d) = (f.coeff d) ^ 2 := by
    intro f hf
    rw [sq, Polynomial.coeff_mul]
    have hsing : ∀ ab ∈ Finset.antidiagonal (2 * d), ab ≠ (d, d) →
        f.coeff ab.1 * f.coeff ab.2 = 0 := fun ab hab hne ↦ by
      rw [Finset.mem_antidiagonal] at hab
      have hgt : d < ab.1 ∨ d < ab.2 := by
        by_contra! hle
        exact hne (Prod.ext (by omega) (by omega))
      rcases hgt with h | h
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt h), zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hf.trans_lt h), mul_zero]
    rw [Finset.sum_eq_single (d, d) (fun ab hab hne ↦ hsing ab hab hne)
      (fun hnot ↦ absurd (Finset.mem_antidiagonal.mpr (by omega)) hnot)]
    ring
  have hD_coeff_pos : 0 < D.coeff (2 * d) := by
    dsimp only [D]
    rw [Polynomial.coeff_add, hsq_coeff A hA_deg, hsq_coeff B hB_deg]
    by_cases hd0 : d = 0
    · rw [hd0]
      have hA0 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hA_deg)
      have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hB_deg)
      have h0 := hpos 0
      rw [Polynomial.eq_C_of_natDegree_eq_zero hA0, Polynomial.eq_C_of_natDegree_eq_zero hB0,
        Polynomial.eval_C, Polynomial.eval_C] at h0
      simpa [hd0] using h0
    · rcases hAB_deg with hAd | hBd
      · have hne : A ≠ 0 := fun h0 ↦ hd0 (by rw [← hAd, h0, Polynomial.natDegree_zero])
        have hlc : A.coeff d ≠ 0 := by rw [← hAd]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
        linarith [sq_pos_of_ne_zero hlc, sq_nonneg (B.coeff d)]
      · have hne : B ≠ 0 := fun h0 ↦ hd0 (by rw [← hBd, h0, Polynomial.natDegree_zero])
        have hlc : B.coeff d ≠ 0 := by rw [← hBd]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
        linarith [sq_pos_of_ne_zero hlc, sq_nonneg (A.coeff d)]
  have hD_deg : D.natDegree = 2 * d :=
    le_antisymm hD_deg_le (Polynomial.le_natDegree_of_ne_zero hD_coeff_pos.ne')
  have hP_deg : P.natDegree = 2 * d := by
    by_cases hd0 : d = 0
    · rw [hd0, mul_zero] at hD_deg ⊢
      have hA0 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hA_deg)
      have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hB_deg)
      have hN0 : N = 0 := by
        dsimp [N]
        rw [Polynomial.derivative_of_natDegree_zero hA0,
          Polynomial.derivative_of_natDegree_zero hB0]
        simp
      dsimp [P]
      rw [hN0, zero_sub, Polynomial.natDegree_neg,
        Polynomial.natDegree_C_mul (hω.ne'), hD_deg]
    · have hN_lt : N.natDegree < (Polynomial.C ω * D).natDegree := by
        rw [Polynomial.natDegree_C_mul hω.ne', hD_deg]
        have hAd_lt : A.derivative.natDegree ≤ d - 1 := by
          by_cases hAz : A.natDegree = 0
          · rw [Polynomial.derivative_of_natDegree_zero hAz, Polynomial.natDegree_zero]; omega
          · exact Nat.le_sub_one_of_lt ((Polynomial.natDegree_derivative_lt hAz).trans_le hA_deg)
        have hBd_lt : B.derivative.natDegree ≤ d - 1 := by
          by_cases hBz : B.natDegree = 0
          · rw [Polynomial.derivative_of_natDegree_zero hBz, Polynomial.natDegree_zero]; omega
          · exact Nat.le_sub_one_of_lt ((Polynomial.natDegree_derivative_lt hBz).trans_le hB_deg)
        have h1 : (A * B.derivative).natDegree ≤ 2 * d - 1 :=
          (Polynomial.natDegree_mul_le).trans (by omega)
        have h2 : (A.derivative * B).natDegree ≤ 2 * d - 1 :=
          (Polynomial.natDegree_mul_le).trans (by omega)
        have h3 : (A * B.derivative - A.derivative * B).natDegree ≤ 2 * d - 1 :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
        have h4 : N.natDegree ≤ 2 * d - 1 := by
          dsimp [N]
          exact (Polynomial.natDegree_mul_le).trans (by simp [h3])
        omega
      dsimp [P]
      rw [Polynomial.natDegree_sub_eq_right_of_natDegree_lt hN_lt,
        Polynomial.natDegree_C_mul hω.ne', hD_deg]
  have hP_coeff : P.coeff (2 * d) = -ω * D.coeff (2 * d) := by
    have hN_coeff : N.coeff (2 * d) = 0 := by
      by_cases hd0 : d = 0
      · have hA0 : A.natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hA_deg)
        have hB0 : B.natDegree = 0 := Nat.eq_zero_of_le_zero (hd0 ▸ hB_deg)
        dsimp [N]
        rw [Polynomial.derivative_of_natDegree_zero hA0,
          Polynomial.derivative_of_natDegree_zero hB0]
        simp
      · have hAd_lt : A.derivative.natDegree ≤ d - 1 := by
          by_cases hAz : A.natDegree = 0
          · rw [Polynomial.derivative_of_natDegree_zero hAz, Polynomial.natDegree_zero]; omega
          · exact Nat.le_sub_one_of_lt ((Polynomial.natDegree_derivative_lt hAz).trans_le hA_deg)
        have hBd_lt : B.derivative.natDegree ≤ d - 1 := by
          by_cases hBz : B.natDegree = 0
          · rw [Polynomial.derivative_of_natDegree_zero hBz, Polynomial.natDegree_zero]; omega
          · exact Nat.le_sub_one_of_lt ((Polynomial.natDegree_derivative_lt hBz).trans_le hB_deg)
        have hN_le : N.natDegree ≤ 2 * d - 1 := by
          dsimp [N]
          refine (Polynomial.natDegree_mul_le).trans ?_
          rw [show (2 : ℝ[X]) = Polynomial.C 2 from rfl, Polynomial.natDegree_C, zero_add]
          exact (Polynomial.natDegree_sub_le _ _).trans
            (max_le ((Polynomial.natDegree_mul_le).trans (by omega))
              ((Polynomial.natDegree_mul_le).trans (by omega)))
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    dsimp only [P]
    rw [Polynomial.coeff_sub, hN_coeff, zero_sub, Polynomial.coeff_C_mul]
    ring
  have hP_lc : P.leadingCoeff < 0 := by
    rw [Polynomial.leadingCoeff, hP_deg, hP_coeff]
    nlinarith
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    rw [h0, Polynomial.leadingCoeff_zero] at hP_lc
    exact lt_irrefl 0 hP_lc
  refine ⟨A, B, P, hA_deg, hB_deg, hAB_deg, hpos, hP_deg, hP_ne, hP_lc, fun x ↦ ?_⟩
  have hsub : HasDerivAt (fun t ↦ phaseFun r t - ω * t)
      (deriv (phaseFun r) x - ω) x := by
    have hg := hu.hasDerivAt_phaseFun x
    rw [← hg.deriv] at hg
    exact hg.fun_sub (by simpa using (hasDerivAt_id x).const_mul ω)
  rw [hsub.deriv, hu.deriv_phaseFun_eq_of_realPoly_pair hpos hrep x]
  have hDx : A.eval x ^ 2 + B.eval x ^ 2 ≠ 0 := (hpos x).ne'
  dsimp [P, N, D]
  simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_C,
    Polynomial.eval_add, Polynomial.eval_pow]
  field_simp [hDx]

/-- **Forced Equioscillation Theorem**: if `r ∈ unitaryRatSet n` for `0 < ω` and attains
`maxPhaseError ω r` with alternating signs at `2n + 2` ordered points `η` in `[-1, 1]`, then
the sign pattern starts positive (`s = 1`, so `IsUnitaryPhaseEquioscillating n ω r η`),
`r` is non-degenerate in degree `n`, `η 0 = -1`, `η (Fin.last (2 * n + 1)) = 1`, and `Set.range η`
exhausts all extremal points in `[-1, 1]`. -/
theorem isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError {n : ℕ} {ω : ℝ}
    (hω : 0 < ω) {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    {η : Fin (2 * n + 2) → ℝ}
    (hmono : StrictMono η) (hmem : ∀ j, η j ∈ Set.Icc (-1 : ℝ) 1)
    (hs : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ j : Fin (2 * n + 2),
        phaseFun r (η j) - ω * η j = s * (-1 : ℝ) ^ (j : ℕ) * maxPhaseError ω r) :
    IsUnitaryPhaseEquioscillating n ω r η ∧
    ¬ IsDegenerateOfDeg n r ∧
    η 0 = -1 ∧
    η (Fin.last (2 * n + 1)) = 1 ∧
    ∀ x ∈ Set.Icc (-1 : ℝ) 1, |phaseFun r x - ω * x| = maxPhaseError ω r ↔ x ∈ Set.range η := by
  obtain ⟨s, hs_pm, hη_eq⟩ := hs
  have hu := (mem_unitaryRatSet_iff.mp hr).2.2
  have hE_pos : 0 < maxPhaseError ω r := hu.maxPhaseError_pos hω.ne'
  set e : ℝ → ℝ := fun t ↦ phaseFun r t - ω * t
  have he_diff : Differentiable ℝ e :=
    hu.differentiable_phaseFun.sub (differentiable_const ω |>.mul differentiable_id)
  have he_cont : Continuous e := he_diff.continuous
  obtain ⟨A, B, P, _, _, _, hAB_pos, hP_deg, hP_ne, hP_lc, he_deriv⟩ :=
    poly_phaseDeriv_spec hω hr
  let S : Finset (Fin (2 * n + 2)) :=
    Finset.univ.filter (fun k : Fin (2 * n + 2) ↦ 0 < k.val ∧ k.val < 2 * n + 1)
  have hS_eq : S = (Finset.Ioo 0 (2 * n + 1)).attachFin (fun m hm ↦ by
      rw [Finset.mem_Ioo] at hm; omega) := by
    ext k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_attachFin,
      Finset.mem_Ioo]
  have hS_card : S.card = 2 * n := by
    rw [hS_eq, Finset.card_attachFin, Nat.card_Ioo]
    omega
  have hS_root : ∀ k ∈ S, P.eval (η k) = 0 := fun k hk ↦ by
    rw [Finset.mem_filter] at hk
    have hk_pos : (0 : Fin (2 * n + 2)) < k := Fin.lt_def.mpr hk.2.1
    have hk_lt : k < Fin.last (2 * n + 1) := Fin.lt_def.mpr (by simpa using hk.2.2)
    have hη_in : η k ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨(hmem 0).1.trans_lt (hmono hk_pos), (hmono hk_lt).trans_le (hmem (Fin.last _)).2⟩
    have hderiv0 : deriv e (η k) = 0 := by
      have hnb : Set.Icc (-1 : ℝ) 1 ∈ nhds (η k) :=
        Filter.mem_of_superset (isOpen_Ioo.mem_nhds hη_in) Set.Ioo_subset_Icc_self
      have he_k := hη_eq k
      rcases hs_pm with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ (k : ℕ) with hk_pow | hk_pow
      · rw [hk_pow] at he_k
        refine IsLocalMax.deriv_eq_zero ?_
        filter_upwards [hnb] with y hy
        have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).2
        linarith
      · rw [hk_pow] at he_k
        refine IsLocalMin.deriv_eq_zero ?_
        filter_upwards [hnb] with y hy
        have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).1
        linarith
      · rw [hk_pow] at he_k
        refine IsLocalMin.deriv_eq_zero ?_
        filter_upwards [hnb] with y hy
        have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).1
        linarith
      · rw [hk_pow] at he_k
        refine IsLocalMax.deriv_eq_zero ?_
        filter_upwards [hnb] with y hy
        have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).2
        linarith
    rw [he_deriv (η k), div_eq_zero_iff] at hderiv0
    exact hderiv0.resolve_right (hAB_pos (η k)).ne'
  have himg_card : (S.image η).card = 2 * n := by
    rw [Finset.card_image_of_injective S hmono.injective, hS_card]
  have himg_sub : S.image η ⊆ P.roots.toFinset := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    exact hS_root k hk
  have hdeg_ge : 2 * n ≤ P.natDegree := by
    calc 2 * n = (S.image η).card := himg_card.symm
      _ ≤ P.roots.toFinset.card := Finset.card_le_card himg_sub
      _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
      _ ≤ P.natDegree := Polynomial.card_roots' P
  have hnum_deg : r.num.natDegree = n := by
    have hle := (mem_unitaryRatSet_iff.mp hr).1
    omega
  have hnondeg : ¬ IsDegenerateOfDeg n r := by
    rw [IsImagUnitary.not_isDegenerateOfDeg_iff hr]
    exact ⟨hnum_deg, (hu.natDegree_num_eq_denom.symm.trans hnum_deg)⟩
  have hP_deg_eq : P.natDegree = 2 * n := by rw [hP_deg, hnum_deg]
  have hroots_only : ∀ x : ℝ, P.eval x = 0 → x ∈ S.image η := fun x hx ↦ by
    by_contra hx_not
    have hins_sub : insert x (S.image η) ⊆ P.roots.toFinset := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · rwa [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
      · exact himg_sub hy'
    have hcard_lt : 2 * n + 1 ≤ P.natDegree := by
      calc 2 * n + 1 = (S.image η).card + 1 := by rw [himg_card]
        _ = (insert x (S.image η)).card := (Finset.card_insert_of_notMem hx_not).symm
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hins_sub
        _ ≤ P.roots.card := Multiset.toFinset_card_le P.roots
        _ ≤ P.natDegree := Polynomial.card_roots' P
    omega
  obtain ⟨R, hR_neg⟩ := poly_eval_lt_zero_of_even_natDegree_leadingCoeff_neg
    (⟨n, by omega⟩ : Even P.natDegree) hP_lc
  set R₀ : ℝ := max R 0
  have hR₀_nonneg : 0 ≤ R₀ := le_max_right R 0
  have hR₀_neg : ∀ x : ℝ, R₀ < |x| → P.eval x < 0 := fun x hx ↦
    hR_neg x ((le_max_left R 0).trans_lt hx)
  have hP_neg_away : (∀ x : ℝ, (∀ y ∈ S.image η, x < y) → P.eval x < 0) ∧
      (∀ x : ℝ, (∀ y ∈ S.image η, y < x) → P.eval x < 0) := by
    constructor
    · intro x hx_lt
      have hne_seg : ∀ z ∈ Set.Icc (min (-R₀ - 1) x) x, P.eval z ≠ 0 := fun z hz hz0 ↦ by
        have hmem_z := hroots_only z hz0
        linarith [hx_lt z hmem_z, hz.2]
      have hy_neg : P.eval (min (-R₀ - 1) x) < 0 := hR₀_neg _ (by
        have hle : min (-R₀ - 1) x ≤ -R₀ - 1 := min_le_left _ _
        rw [abs_of_neg (by linarith)]
        linarith)
      by_contra! hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval (min (-R₀ - 1) x)) (P.eval x) := ⟨hy_neg.le, hge⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc (min_le_right (-R₀ - 1) x)
        P.continuous.continuousOn h0_mem
      exact hne_seg z hz hz0
    · intro x hx_gt
      have hne_seg : ∀ z ∈ Set.Icc x (max (R₀ + 1) x), P.eval z ≠ 0 := fun z hz hz0 ↦ by
        have hmem_z := hroots_only z hz0
        linarith [hx_gt z hmem_z, hz.1]
      have hy_neg : P.eval (max (R₀ + 1) x) < 0 := hR₀_neg _ (by
        have hle : R₀ + 1 ≤ max (R₀ + 1) x := le_max_left _ _
        rw [abs_of_pos (by linarith)]
        linarith)
      by_contra! hge
      have h0_mem : (0 : ℝ) ∈ Set.Icc (P.eval (max (R₀ + 1) x)) (P.eval x) := ⟨hy_neg.le, hge⟩
      obtain ⟨z, hz, hz0⟩ := intermediate_value_Icc' (le_max_right (R₀ + 1) x)
        P.continuous.continuousOn h0_mem
      exact hne_seg z hz hz0
  have hanti_left : StrictAntiOn e (Set.Iic (η ⟨1, by omega⟩)) := by
    refine strictAntiOn_of_deriv_neg (convex_Iic _) he_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Iic, Set.mem_Iio] at hx
    rw [he_deriv x]
    refine div_neg_of_neg_of_pos (hP_neg_away.1 x fun y hy ↦ ?_) (hAB_pos x)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hk
    have h1k : (⟨1, by omega⟩ : Fin (2 * n + 2)) ≤ k := hk.2.1
    exact hx.trans_le (hmono.monotone h1k)
  have hanti_right : StrictAntiOn e (Set.Ici (η ⟨2 * n, by omega⟩)) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) he_cont.continuousOn fun x hx ↦ ?_
    rw [interior_Ici, Set.mem_Ioi] at hx
    rw [he_deriv x]
    refine div_neg_of_neg_of_pos (hP_neg_away.2 x fun y hy ↦ ?_) (hAB_pos x)
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_filter] at hk
    have hk_le : k ≤ ⟨2 * n, by omega⟩ := by
      rw [Fin.le_def]; exact Nat.le_of_lt_succ hk.2.2
    exact (hmono.monotone hk_le).trans_lt hx
  have hs_one : s = 1 := by
    have h0_lt : e (η ⟨1, by omega⟩) < e (η 0) :=
      hanti_left (hmono (show (0 : Fin (2 * n + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one)).le
        le_rfl (hmono (show (0 : Fin (2 * n + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one))
    have he0 := hη_eq 0
    have he1 := hη_eq ⟨1, by omega⟩
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, mul_one,
      pow_one, mul_neg] at he0 he1
    rcases hs_pm with rfl | rfl
    · rfl
    · exfalso
      change e (η ⟨1, by omega⟩) < e (η 0) at h0_lt
      linarith
  subst hs_one
  have hequiosc : IsUnitaryPhaseEquioscillating n ω r η :=
    ⟨hmono, hmem, fun j ↦ by simpa using hη_eq j⟩
  have hfirst : η 0 = -1 := by
    by_contra hne
    have hlt1 : -1 < η 0 := lt_of_le_of_ne (hmem 0).1 (Ne.symm hne)
    have h1_le : (-1 : ℝ) ≤ η ⟨1, by omega⟩ :=
      (hmem 0).1.trans
        (hmono (show (0 : Fin (2 * n + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one)).le
    have h0_le : η 0 ≤ η ⟨1, by omega⟩ :=
      (hmono (show (0 : Fin (2 * n + 2)) < ⟨1, by omega⟩ from Nat.zero_lt_one)).le
    have hgt : e (η 0) < e (-1) := hanti_left h1_le h0_le hlt1
    have he0 := hη_eq 0
    simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, one_mul] at he0
    have hbd :=
      (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) (x := -1) (by norm_num))).2
    change e (-1) ≤ maxPhaseError ω r at hbd
    change e (η 0) = maxPhaseError ω r at he0
    linarith
  have hlast : η (Fin.last (2 * n + 1)) = 1 := by
    by_contra hne
    have hlt1 : η (Fin.last (2 * n + 1)) < 1 := lt_of_le_of_ne (hmem (Fin.last _)).2 hne
    have h_le1 : η ⟨2 * n, by omega⟩ ≤ (1 : ℝ) :=
      (hmono (show ⟨2 * n, by omega⟩ < Fin.last (2 * n + 1) from by simp [Fin.lt_def])).le.trans
        (hmem (Fin.last _)).2
    have h_lel : η ⟨2 * n, by omega⟩ ≤ η (Fin.last (2 * n + 1)) :=
      (hmono (show ⟨2 * n, by omega⟩ < Fin.last (2 * n + 1) from by simp [Fin.lt_def])).le
    have hgt : e 1 < e (η (Fin.last (2 * n + 1))) := hanti_right h_lel h_le1 hlt1
    have hel := hη_eq (Fin.last (2 * n + 1))
    rw [Fin.val_last] at hel
    have hpow' : (-1 : ℝ) ^ (2 * n + 1) = -1 := by simp [pow_add, pow_mul]
    rw [one_mul, hpow'] at hel
    have hbd :=
      (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) (x := 1) (by norm_num))).1
    change -maxPhaseError ω r ≤ e 1 at hbd
    change e (η (Fin.last (2 * n + 1))) = -1 * maxPhaseError ω r at hel
    linarith
  refine ⟨hequiosc, hnondeg, hfirst, hlast, fun x hx ↦ ⟨?_, ?_⟩⟩
  · intro hx_eq
    rcases eq_or_lt_of_le hx.1 with rfl | hx_lo
    · exact ⟨0, hfirst⟩
    · rcases eq_or_lt_of_le hx.2 with rfl | hx_hi
      · exact ⟨Fin.last (2 * n + 1), hlast⟩
      · have hx_in : x ∈ Set.Ioo (-1 : ℝ) 1 := ⟨hx_lo, hx_hi⟩
        have hnb : Set.Icc (-1 : ℝ) 1 ∈ nhds x :=
          Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx_in) Set.Ioo_subset_Icc_self
        have hderiv0 : deriv e x = 0 := by
          rcases le_total 0 (e x) with h0 | h0
          · have he_x : e x = maxPhaseError ω r := by rwa [abs_of_nonneg h0] at hx_eq
            refine IsLocalMax.deriv_eq_zero ?_
            filter_upwards [hnb] with y hy
            have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).2
            linarith
          · have he_x : e x = -maxPhaseError ω r := by
              rw [abs_of_nonpos h0] at hx_eq; linarith
            refine IsLocalMin.deriv_eq_zero ?_
            filter_upwards [hnb] with y hy
            have := (abs_le.mp (hu.abs_phaseFun_sub_le_maxPhaseError (ω := ω) hy)).1
            linarith
        rw [he_deriv x, div_eq_zero_iff] at hderiv0
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp
          (hroots_only x (hderiv0.resolve_right (hAB_pos x).ne'))
        exact ⟨k, rfl⟩
  · rintro ⟨j, rfl⟩
    rw [hη_eq j, one_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (maxPhaseError_nonneg ω r)]

/-- An equioscillating approximant in `unitaryRatSet n` for `0 < ω` is non-degenerate of degree
`n`. -/
theorem IsUnitaryPhaseEquioscillating.not_isDegenerateOfDeg {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    {η : Fin (2 * n + 2) → ℝ} (heq : IsUnitaryPhaseEquioscillating n ω r η) :
    ¬ IsDegenerateOfDeg n r :=
  (isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError hω hr heq.1 heq.2.1
    ⟨1, Or.inl rfl, fun j ↦ by simpa using heq.2.2 j⟩).2.1

/-- For `0 < ω`, an equioscillating point set in `[-1, 1]` starts at `η 0 = -1`. -/
theorem IsUnitaryPhaseEquioscillating.first_eq_neg_one {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    {η : Fin (2 * n + 2) → ℝ} (heq : IsUnitaryPhaseEquioscillating n ω r η) :
    η 0 = -1 :=
  (isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError hω hr heq.1 heq.2.1
    ⟨1, Or.inl rfl, fun j ↦ by simpa using heq.2.2 j⟩).2.2.1

/-- For `0 < ω`, an equioscillating point set in `[-1, 1]` ends at
`η (Fin.last (2 * n + 1)) = 1`. -/
theorem IsUnitaryPhaseEquioscillating.last_eq_one {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    {η : Fin (2 * n + 2) → ℝ} (heq : IsUnitaryPhaseEquioscillating n ω r η) :
    η (Fin.last (2 * n + 1)) = 1 :=
  (isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError hω hr heq.1 heq.2.1
    ⟨1, Or.inl rfl, fun j ↦ by simpa using heq.2.2 j⟩).2.2.2.1

/-- The extremal points of `|phaseFun r x - ω * x|` on `[-1, 1]` are precisely `Set.range η`. -/
theorem IsUnitaryPhaseEquioscillating.abs_phaseError_eq_iff_mem_range {n : ℕ} {ω : ℝ}
    (hω : 0 < ω) {r : RatFunc ℂ} (hr : r ∈ unitaryRatSet n)
    {η : Fin (2 * n + 2) → ℝ} (heq : IsUnitaryPhaseEquioscillating n ω r η)
    {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    |phaseFun r x - ω * x| = maxPhaseError ω r ↔ x ∈ Set.range η :=
  (isUnitaryPhaseEquioscillating_of_alternating_maxPhaseError hω hr heq.1 heq.2.1
    ⟨1, Or.inl rfl, fun j ↦ by simpa using heq.2.2 j⟩).2.2.2.2 x hx

/-- Existence of `2 * n + 1` strictly interlaced exponential interpolation nodes
`x j ∈ (η_j, η_{j+1})` for an equioscillating unitary rational approximant when `0 < ω`. -/
theorem IsUnitaryPhaseEquioscillating.exists_interp_nodes {n : ℕ} {ω : ℝ} (hω : 0 < ω)
    {r : RatFunc ℂ} (hr : r.IsImagUnitary) {η : Fin (2 * n + 2) → ℝ}
    (heq : IsUnitaryPhaseEquioscillating n ω r η) :
    ∃ x : Fin (2 * n + 1) → ℝ,
      (∀ j : Fin (2 * n + 1), η j.castSucc < x j ∧ x j < η j.succ) ∧
      (∀ j : Fin (2 * n + 1),
        r.eval (RingHom.id ℂ) (Complex.I * x j) = Complex.exp (Complex.I * ω * x j)) := by
  have hE_pos : 0 < maxPhaseError ω r := hr.maxPhaseError_pos hω.ne'
  set e : ℝ → ℝ := fun t ↦ phaseFun r t - ω * t
  have he_cont : Continuous e :=
    hr.continuous_phaseFun.sub (continuous_const.mul continuous_id)
  have hstep : ∀ j : Fin (2 * n + 1),
      ∃ t ∈ Set.Ioo (η j.castSucc) (η j.succ), e t = 0 := fun j ↦ by
    have hj_lt : η j.castSucc < η j.succ := heq.1 Fin.castSucc_lt_succ
    have ha := heq.2.2 j.castSucc
    have hb := heq.2.2 j.succ
    simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg] at ha hb
    rcases neg_one_pow_eq_or ℝ (j : ℕ) with hj_pow | hj_pow
    · rw [hj_pow] at ha hb
      have ha' : e (η j.castSucc) = maxPhaseError ω r := by simpa [e] using ha
      have hb' : e (η j.succ) = -maxPhaseError ω r := by simpa [e] using hb
      have h0 : (0 : ℝ) ∈ Set.Icc (e (η j.succ)) (e (η j.castSucc)) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨t, ht, het⟩ := intermediate_value_Icc' hj_lt.le he_cont.continuousOn h0
      have hl : t ≠ η j.castSucc := fun h ↦ by linarith [h ▸ het, ha']
      have hr' : t ≠ η j.succ := fun h ↦ by linarith [h ▸ het, hb']
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 hl.symm, lt_of_le_of_ne ht.2 hr'⟩, het⟩
    · rw [hj_pow] at ha hb
      have ha' : e (η j.castSucc) = -maxPhaseError ω r := by simpa [e] using ha
      have hb' : e (η j.succ) = maxPhaseError ω r := by simpa [e] using hb
      have h0 : (0 : ℝ) ∈ Set.Icc (e (η j.castSucc)) (e (η j.succ)) :=
        ⟨by linarith, by linarith⟩
      obtain ⟨t, ht, het⟩ := intermediate_value_Icc hj_lt.le he_cont.continuousOn h0
      have hl : t ≠ η j.castSucc := fun h ↦ by linarith [h ▸ het, ha']
      have hr' : t ≠ η j.succ := fun h ↦ by linarith [h ▸ het, hb']
      exact ⟨t, ⟨lt_of_le_of_ne ht.1 hl.symm, lt_of_le_of_ne ht.2 hr'⟩, het⟩
  choose x hx_mem hx_zero using hstep
  refine ⟨x, hx_mem, fun j ↦ ?_⟩
  have hgx : phaseFun r (x j) = ω * x j := sub_eq_zero.mp (hx_zero j)
  rw [← hr.exp_I_mul_phaseFun (x j), hgx]
  congr 1
  push_cast
  ring

private lemma sum_multiset_count_le_card {α : Type*} [DecidableEq α]
    (s : Finset α) (m : Multiset α) :
    ∑ a ∈ s, m.count a ≤ m.card := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons a m ih =>
      simp only [Multiset.count_cons, Multiset.card_cons, Finset.sum_add_distrib]
      have hite : (∑ b ∈ s, if a = b then 1 else 0) ≤ 1 := by
        by_cases ha : a ∈ s
        · rw [Finset.sum_eq_single a (fun b _ hba ↦ by simp [Ne.symm hba]) (fun h ↦ absurd ha h)]
          simp
        · rw [Finset.sum_eq_zero (fun b hb ↦ by
            have hab : a ≠ b := fun h ↦ ha (h ▸ hb)
            simp [hab])]
          exact zero_le_one
      have hcomm : (∑ x ∈ s, if x = a then 1 else 0) = ∑ b ∈ s, if a = b then 1 else 0 :=
        Finset.sum_congr rfl fun b _ ↦ by simp only [eq_comm]
      rw [hcomm]
      omega

/-- **Uniqueness via double-root multiplicity counting**: if `r₁ ∈ unitaryRatSet n` has
`imagUniformError ω r₁ < 2` and satisfies `IsUnitaryPhaseEquioscillating n ω r₁ η`, and
`r₂ ∈ unitaryRatSet n` satisfies `imagUniformError ω r₂ ≤ imagUniformError ω r₁`, then
`r₂ = r₁`. -/
theorem IsUnitaryPhaseEquioscillating.eq_of_imagUniformError_le {n : ℕ} {ω : ℝ}
    {r₁ r₂ : RatFunc ℂ} (hr₁ : r₁ ∈ unitaryRatSet n) (hr₂ : r₂ ∈ unitaryRatSet n)
    (hlt₁ : imagUniformError ω r₁ < 2) {η : Fin (2 * n + 2) → ℝ}
    (heq : IsUnitaryPhaseEquioscillating n ω r₁ η)
    (hle : imagUniformError ω r₂ ≤ imagUniformError ω r₁) :
    r₂ = r₁ := by
  classical
  have hlt₂ : imagUniformError ω r₂ < 2 := hle.trans_lt hlt₁
  have hu₁ := (mem_unitaryRatSet_iff.mp hr₁).2.2
  have hu₂ := (mem_unitaryRatSet_iff.mp hr₂).2.2
  have hM_le : maxPhaseError ω r₂ ≤ maxPhaseError ω r₁ :=
    (hu₂.maxPhaseError_le_iff hu₁ hlt₂ hlt₁).mpr hle
  by_contra hne
  let D : ℂ[X] := r₁.num * r₂.denom - r₂.num * r₁.denom
  have hD_ne : D ≠ 0 := fun h0 ↦ hne (by
    have hcross : r₁.num * r₂.denom = r₂.num * r₁.denom := sub_eq_zero.mp h0
    rw [← RatFunc.num_div_denom r₂, ← RatFunc.num_div_denom r₁,
      div_eq_div_iff (RatFunc.algebraMap_ne_zero r₂.denom_ne_zero)
        (RatFunc.algebraMap_ne_zero r₁.denom_ne_zero),
      ← map_mul, ← map_mul, hcross.symm])
  have hD_deg : D.natDegree ≤ 2 * n := by
    have h1 : (r₁.num * r₂.denom).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add (mem_unitaryRatSet_iff.mp hr₁).1
          (mem_unitaryRatSet_iff.mp hr₂).2.1).trans_eq (two_mul n).symm)
    have h2 : (r₂.num * r₁.denom).natDegree ≤ 2 * n :=
      (Polynomial.natDegree_mul_le).trans
        ((Nat.add_le_add (mem_unitaryRatSet_iff.mp hr₂).1
          (mem_unitaryRatSet_iff.mp hr₁).2.1).trans_eq (two_mul n).symm)
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le h1 h2)
  let Δ : ℝ → ℝ := fun x ↦ phaseFun r₁ x - phaseFun r₂ x
  have hΔ_cont : Continuous Δ := hu₁.continuous_phaseFun.sub hu₂.continuous_phaseFun
  have hroot_of_zero : ∀ t : ℝ, Δ t = 0 → 1 ≤ D.rootMultiplicity (Complex.I * t) := fun t ht ↦ by
    rw [Nat.succ_le_iff, Polynomial.rootMultiplicity_pos hD_ne, Polynomial.IsRoot.def]
    have hg : phaseFun r₁ t = phaseFun r₂ t := sub_eq_zero.mp ht
    have hev : r₁.eval (RingHom.id ℂ) (Complex.I * t) =
        r₂.eval (RingHom.id ℂ) (Complex.I * t) := by
      rw [← hu₁.exp_I_mul_phaseFun t, ← hu₂.exp_I_mul_phaseFun t, hg]
    rw [r₁.eval_imag_eq t, r₂.eval_imag_eq t] at hev
    have hcross := (div_eq_div_iff (hu₁.denom_eval_imag_ne_zero t)
      (hu₂.denom_eval_imag_ne_zero t)).mp hev
    simp only [D, Polynomial.eval_sub, Polynomial.eval_mul]
    exact sub_eq_zero.mpr hcross
  have hdouble_of_int : ∀ k : Fin (2 * n + 2), 0 < k.val → k.val < 2 * n + 1 →
      Δ (η k) = 0 → 2 ≤ D.rootMultiplicity (Complex.I * η k) := fun k hk0 hkl hΔk ↦ by
    have hk_pos : (0 : Fin (2 * n + 2)) < k := Fin.lt_def.mpr hk0
    have hk_lt : k < Fin.last (2 * n + 1) := Fin.lt_def.mpr (by simpa using hkl)
    have hη_in : η k ∈ Set.Ioo (-1 : ℝ) 1 :=
      ⟨(heq.2.1 0).1.trans_lt (heq.1 hk_pos),
        (heq.1 hk_lt).trans_le (heq.2.1 (Fin.last _)).2⟩
    have hnb : Set.Icc (-1 : ℝ) 1 ∈ nhds (η k) :=
      Filter.mem_of_superset (isOpen_Ioo.mem_nhds hη_in) Set.Ioo_subset_Icc_self
    have hg_eq : phaseFun r₁ (η k) = phaseFun r₂ (η k) := sub_eq_zero.mp hΔk
    have he_deriv_eq : ∀ (r : RatFunc ℂ), r.IsImagUnitary →
        (∀ y ∈ Set.Icc (-1 : ℝ) 1, |phaseFun r y - ω * y| ≤ maxPhaseError ω r₁) →
        phaseFun r (η k) - ω * η k = (-1 : ℝ) ^ (k : ℕ) * maxPhaseError ω r₁ →
        deriv (phaseFun r) (η k) = ω := by
      intro r hu hbd he_val
      have hsub : HasDerivAt (fun y ↦ phaseFun r y - ω * y)
          (deriv (phaseFun r) (η k) - ω) (η k) := by
        have hg := hu.hasDerivAt_phaseFun (η k)
        rw [← hg.deriv] at hg
        exact hg.fun_sub (by simpa using (hasDerivAt_id (η k)).const_mul ω)
      have h0 : deriv (fun y ↦ phaseFun r y - ω * y) (η k) = 0 := by
        rcases neg_one_pow_eq_or ℝ (k : ℕ) with hpow | hpow
        · rw [hpow, one_mul] at he_val
          refine IsLocalMax.deriv_eq_zero ?_
          filter_upwards [hnb] with y hy
          linarith [(abs_le.mp (hbd y hy)).2]
        · rw [hpow, neg_one_mul] at he_val
          refine IsLocalMin.deriv_eq_zero ?_
          filter_upwards [hnb] with y hy
          linarith [(abs_le.mp (hbd y hy)).1]
      linarith [hsub.deriv]
    have hd1 : deriv (phaseFun r₁) (η k) = ω :=
      he_deriv_eq r₁ hu₁ (fun y hy ↦ hu₁.abs_phaseFun_sub_le_maxPhaseError hy) (heq.2.2 k)
    have hd2 : deriv (phaseFun r₂) (η k) = ω :=
      he_deriv_eq r₂ hu₂ (fun y hy ↦ (hu₂.abs_phaseFun_sub_le_maxPhaseError hy).trans hM_le)
        (by rw [← hg_eq]; exact heq.2.2 k)
    have hr_deriv : ∀ (r : RatFunc ℂ) (hu : r.IsImagUnitary),
        deriv (phaseFun r) (η k) = ω →
        HasDerivAt (fun t : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * t))
          (Complex.exp (Complex.I * phaseFun r (η k)) * (Complex.I * ω)) (η k) := by
      intro r hu hdr
      have heq_fn : (fun t : ℝ ↦ r.eval (RingHom.id ℂ) (Complex.I * t)) =
          fun t : ℝ ↦ Complex.exp (Complex.I * phaseFun r t) :=
        (funext hu.exp_I_mul_phaseFun).symm
      rw [heq_fn]
      have hg := hu.hasDerivAt_phaseFun (η k)
      rw [← hg.deriv, hdr] at hg
      exact ((hg.ofReal_comp.const_mul Complex.I).cexp).congr_deriv (by ring)
    have hdiff_d : HasDerivAt (fun t : ℝ ↦
        r₁.eval (RingHom.id ℂ) (Complex.I * t) - r₂.eval (RingHom.id ℂ) (Complex.I * t))
        0 (η k) := by
      have h1 := hr_deriv r₁ hu₁ hd1
      have h2 := hr_deriv r₂ hu₂ hd2
      rw [hg_eq] at h1
      simpa using h1.fun_sub h2
    have hdiff_val : r₁.eval (RingHom.id ℂ) (Complex.I * η k) -
        r₂.eval (RingHom.id ℂ) (Complex.I * η k) = 0 := by
      rw [← hu₁.exp_I_mul_phaseFun (η k), ← hu₂.exp_I_mul_phaseFun (η k), hg_eq, sub_self]
    have hden_d : ∃ dQ : ℂ, HasDerivAt
        (fun t : ℝ ↦ r₁.denom.eval (Complex.I * t) * r₂.denom.eval (Complex.I * t)) dQ (η k) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I (η k) := by
        simpa using ((hasDerivAt_id (η k)).ofReal_comp).const_mul Complex.I
      have h1 := ((r₁.denom.hasDerivAt (Complex.I * η k)).scomp (η k) hlin)
      have h2 := ((r₂.denom.hasDerivAt (Complex.I * η k)).scomp (η k) hlin)
      exact ⟨_, (h1.mul h2)⟩
    obtain ⟨dQ, hdQ⟩ := hden_d
    have hD_fun : (fun t : ℝ ↦ D.eval (Complex.I * t)) =
        fun t : ℝ ↦ (r₁.eval (RingHom.id ℂ) (Complex.I * t) -
          r₂.eval (RingHom.id ℂ) (Complex.I * t)) *
            (r₁.denom.eval (Complex.I * t) * r₂.denom.eval (Complex.I * t)) := by
      ext t
      rw [r₁.eval_imag_eq t, r₂.eval_imag_eq t]
      have hd1_ne := hu₁.denom_eval_imag_ne_zero t
      have hd2_ne := hu₂.denom_eval_imag_ne_zero t
      dsimp [D]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul]
      field_simp [hd1_ne, hd2_ne]
    have hD_d1 : HasDerivAt (fun t : ℝ ↦ D.eval (Complex.I * t))
        (D.derivative.eval (Complex.I * η k) * Complex.I) (η k) := by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I (η k) := by
        simpa using ((hasDerivAt_id (η k)).ofReal_comp).const_mul Complex.I
      have hc := (D.hasDerivAt (Complex.I * η k)).scomp (η k) hlin
      rwa [smul_eq_mul, mul_comm] at hc
    have hD_d2 : HasDerivAt (fun t : ℝ ↦ D.eval (Complex.I * t)) 0 (η k) := by
      rw [hD_fun]
      have hmul := hdiff_d.mul hdQ
      rw [hdiff_val, zero_mul, zero_mul, add_zero] at hmul
      exact hmul
    have hD'_zero : D.derivative.IsRoot (Complex.I * η k) := by
      have heq_d := hD_d1.unique hD_d2
      rw [← zero_mul Complex.I] at heq_d
      exact mul_right_cancel₀ Complex.I_ne_zero heq_d
    have hD_root : D.IsRoot (Complex.I * η k) := by
      rw [← Polynomial.rootMultiplicity_pos hD_ne]
      exact hroot_of_zero (η k) hΔk
    exact (Polynomial.one_lt_rootMultiplicity_iff_isRoot hD_ne).mpr ⟨hD_root, hD'_zero⟩
  have hsign : ∀ j : Fin (2 * n + 2), 0 ≤ (-1 : ℝ) ^ (j : ℕ) * Δ (η j) := fun j ↦ by
    have hbd : (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₂ (η j) - ω * η j) ≤ maxPhaseError ω r₁ := by
      have h1 := (hu₂.abs_phaseFun_sub_le_maxPhaseError (heq.2.1 j)).trans hM_le
      rcases neg_one_pow_eq_or ℝ (j : ℕ) with hj | hj
      · rw [hj, one_mul]; exact (abs_le.mp h1).2
      · rw [hj, neg_one_mul]; linarith [(abs_le.mp h1).1]
    have hej := heq.2.2 j
    have hsq : ((-1 : ℝ) ^ (j : ℕ)) * ((-1 : ℝ) ^ (j : ℕ)) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h_eq : maxPhaseError ω r₁ - (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₂ (η j) - ω * η j) =
        (-1 : ℝ) ^ (j : ℕ) * Δ (η j) := by
      dsimp [Δ]
      calc maxPhaseError ω r₁ - (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₂ (η j) - ω * η j)
          = 1 * maxPhaseError ω r₁ -
              (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₂ (η j) - ω * η j) := by ring
        _ = (-1 : ℝ) ^ (j : ℕ) * ((-1 : ℝ) ^ (j : ℕ) * maxPhaseError ω r₁) -
              (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₂ (η j) - ω * η j) := by
            rw [← mul_assoc, hsq]
        _ = (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₁ (η j) - ω * η j) -
              (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₂ (η j) - ω * η j) := by
            rw [hej]
        _ = (-1 : ℝ) ^ (j : ℕ) * (phaseFun r₁ (η j) - phaseFun r₂ (η j)) := by ring
    linarith [sub_nonneg.mpr hbd, h_eq]
  have hpick : ∀ j : Fin (2 * n + 1), ∃ t : ℝ,
      η j.castSucc ≤ t ∧ t ≤ η j.succ ∧ Δ t = 0 ∧
      (t ∉ Set.range η → t ∈ Set.Ioo (η j.castSucc) (η j.succ)) := fun j ↦ by
    by_cases hl : Δ (η j.castSucc) = 0
    · exact ⟨η j.castSucc, le_rfl, (heq.1 Fin.castSucc_lt_succ).le, hl,
        fun hnot ↦ absurd ⟨j.castSucc, rfl⟩ hnot⟩
    · by_cases hr' : Δ (η j.succ) = 0
      · exact ⟨η j.succ, (heq.1 Fin.castSucc_lt_succ).le, le_rfl, hr',
          fun hnot ↦ absurd ⟨j.succ, rfl⟩ hnot⟩
      · have hj_lt : η j.castSucc < η j.succ := heq.1 Fin.castSucc_lt_succ
        have ha := hsign j.castSucc
        have hb := hsign j.succ
        simp only [Fin.val_castSucc, Fin.val_succ, pow_succ, mul_neg] at ha hb
        have h_opp : (0 < Δ (η j.castSucc) ∧ Δ (η j.succ) < 0) ∨
            (Δ (η j.castSucc) < 0 ∧ 0 < Δ (η j.succ)) := by
          rcases neg_one_pow_eq_or ℝ (j : ℕ) with hj | hj
          · rw [hj] at ha hb
            exact Or.inl ⟨lt_of_le_of_ne (by linarith) (Ne.symm hl),
              lt_of_le_of_ne (by linarith) hr'⟩
          · rw [hj] at ha hb
            exact Or.inr ⟨lt_of_le_of_ne (by linarith) hl,
              lt_of_le_of_ne (by linarith) (Ne.symm hr')⟩
        rcases h_opp with ⟨ha_pos, hb_neg⟩ | ⟨ha_neg, hb_pos⟩
        · obtain ⟨t, ht, hΔt⟩ := intermediate_value_Icc' hj_lt.le hΔ_cont.continuousOn
            (⟨hb_neg.le, ha_pos.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
          have hne_l : t ≠ η j.castSucc := fun h ↦ hl (h ▸ hΔt)
          have hne_r : t ≠ η j.succ := fun h ↦ hr' (h ▸ hΔt)
          exact ⟨t, ht.1, ht.2, hΔt,
            fun _ ↦ ⟨lt_of_le_of_ne ht.1 hne_l.symm, lt_of_le_of_ne ht.2 hne_r⟩⟩
        · obtain ⟨t, ht, hΔt⟩ := intermediate_value_Icc hj_lt.le hΔ_cont.continuousOn
            (⟨ha_neg.le, hb_pos.le⟩ : (0 : ℝ) ∈ Set.Icc _ _)
          have hne_l : t ≠ η j.castSucc := fun h ↦ hl (h ▸ hΔt)
          have hne_r : t ≠ η j.succ := fun h ↦ hr' (h ▸ hΔt)
          exact ⟨t, ht.1, ht.2, hΔt,
            fun _ ↦ ⟨lt_of_le_of_ne ht.1 hne_l.symm, lt_of_le_of_ne ht.2 hne_r⟩⟩
  choose z hz_lo hz_hi hz_zero hz_open using hpick
  have hfib_le : ∀ t ∈ Finset.univ.image z,
      (Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = t)).card ≤
        D.rootMultiplicity (Complex.I * t) := by
    intro t ht_img
    obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp ht_img
    by_cases hrange : z j₀ ∈ Set.range η
    · obtain ⟨k, hk⟩ := hrange
      have hΔk : Δ (η k) = 0 := hk.symm ▸ hz_zero j₀
      rcases eq_or_ne k 0 with rfl | hk0
      · have hsub : Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = z j₀) ⊆ {0} := by
          intro j hj
          rw [Finset.mem_filter] at hj
          have hle0 : η j.castSucc ≤ η 0 := by rw [hk]; exact hj.2 ▸ hz_lo j
          have hj0 : j = 0 := by
            by_contra hne0
            have h0lt : (0 : Fin (2 * n + 2)) < j.castSucc :=
              Fin.lt_def.mpr (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hne0))
            linarith [heq.1 h0lt]
          simp [hj0]
        exact (Finset.card_le_card hsub).trans (by
          simpa using hroot_of_zero (z j₀) (hz_zero j₀))
      · rcases eq_or_ne k (Fin.last (2 * n + 1)) with rfl | hkl
        · have hsub : Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = z j₀) ⊆
              {Fin.last (2 * n)} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            have hge1 : η (Fin.last (2 * n + 1)) ≤ η j.succ := by
              rw [hk]; exact hj.2 ▸ hz_hi j
            have hjl : j = Fin.last (2 * n) := by
              by_contra hnel
              have hjlt : j.succ < Fin.last (2 * n + 1) := by
                rw [Fin.lt_def, Fin.val_succ, Fin.val_last]
                have := j.isLt
                have hne_val : j.val ≠ 2 * n := fun h ↦ hnel (Fin.ext h)
                omega
              linarith [heq.1 hjlt]
            simp [hjl]
          exact (Finset.card_le_card hsub).trans (by
            simpa using hroot_of_zero (z j₀) (hz_zero j₀))
        · have hk_pos : 0 < k.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk0)
          have hk_lt : k.val < 2 * n + 1 := by
            have := k.isLt
            have hne_val : k.val ≠ 2 * n + 1 := fun h ↦ hkl (Fin.ext h)
            omega
          have hsub : Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = z j₀) ⊆
              {⟨k.val - 1, by omega⟩, ⟨k.val, by omega⟩} := by
            intro j hj
            rw [Finset.mem_filter] at hj
            have h1 : η j.castSucc ≤ η k := by rw [hk]; exact hj.2 ▸ hz_lo j
            have h2 : η k ≤ η j.succ := by rw [hk]; exact hj.2 ▸ hz_hi j
            have h1' : j.castSucc ≤ k := (heq.1.le_iff_le).mp h1
            have h2' : k ≤ j.succ := (heq.1.le_iff_le).mp h2
            rw [Fin.le_def] at h1' h2'
            rw [Finset.mem_insert, Finset.mem_singleton]
            have hj_eq : j.val = k.val - 1 ∨ j.val = k.val := by
              rw [Fin.val_castSucc] at h1'
              rw [Fin.val_succ] at h2'
              omega
            rcases hj_eq with h | h
            · left; exact Fin.ext h
            · right; exact Fin.ext h
          have hcard2 : (Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = z j₀)).card ≤ 2 :=
            (Finset.card_le_card hsub).trans (Finset.card_le_two)
          have hmult2 : 2 ≤ D.rootMultiplicity (Complex.I * z j₀) := by
            rw [← hk]
            exact hdouble_of_int k hk_pos hk_lt hΔk
          exact hcard2.trans hmult2
    · have hsub : Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = z j₀) ⊆ {j₀} := by
        intro j hj
        rw [Finset.mem_filter] at hj
        have ho_j : z j₀ ∈ Set.Ioo (η j.castSucc) (η j.succ) := by
          rw [← hj.2]
          exact hz_open j (hj.2.symm ▸ hrange)
        have ho_j0 := hz_open j₀ hrange
        have hj_eq : j = j₀ := by
          rcases lt_trichotomy j j₀ with hlt | heq' | hgt
          · have h1 : j.succ ≤ j₀.castSucc := hlt
            linarith [ho_j.2, ho_j0.1, heq.1.monotone h1]
          · exact heq'
          · have h1 : j₀.succ ≤ j.castSucc := hgt
            linarith [ho_j0.2, ho_j.1, heq.1.monotone h1]
        simp [hj_eq]
      exact (Finset.card_le_card hsub).trans (by
        simpa using hroot_of_zero (z j₀) (hz_zero j₀))
  have hinj_I : Function.Injective (fun t : ℝ ↦ Complex.I * (t : ℂ)) := fun _ _ hxy ↦
    Complex.ofReal_inj.mp (mul_left_cancel₀ Complex.I_ne_zero hxy)
  have hcount : 2 * n + 1 ≤ D.natDegree := by
    calc 2 * n + 1
        = (Finset.univ : Finset (Fin (2 * n + 1))).card := (Finset.card_fin _).symm
      _ = ∑ t ∈ Finset.univ.image z,
            (Finset.univ.filter (fun j : Fin (2 * n + 1) ↦ z j = t)).card :=
          Finset.card_eq_sum_card_fiberwise
            (fun j _ ↦ Finset.mem_image_of_mem z (Finset.mem_univ j))
      _ ≤ ∑ t ∈ Finset.univ.image z, D.rootMultiplicity (Complex.I * t) :=
          Finset.sum_le_sum hfib_le
      _ = ∑ t ∈ Finset.univ.image z, D.roots.count (Complex.I * t) := by
          refine Finset.sum_congr rfl fun t _ ↦ (Polynomial.count_roots D).symm
      _ = ∑ c ∈ (Finset.univ.image z).image (fun t : ℝ ↦ Complex.I * (t : ℂ)), D.roots.count c :=
          (Finset.sum_image (f := fun c ↦ D.roots.count c) fun x _ y _ hxy ↦ hinj_I hxy).symm
      _ ≤ D.roots.card := sum_multiset_count_le_card _ D.roots
      _ ≤ D.natDegree := Polynomial.card_roots' D
  omega

end RatFunc

