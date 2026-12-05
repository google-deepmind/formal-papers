module

public import PaperLib.Probability.Concentration.BoundedLil
public import Mathlib.Probability.IdentDistrib

import PaperLib.Probability.Concentration.Bennett
import PaperLib.Probability.Independence.KolmogorovMaximal.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Laplace.Basic
import TauCeti.Probability.Moments.Basic
import TauCeti.Probability.Moments.Chebyshev
import TauCeti.Probability.Moments.SampleMean

/-!
# Hartman–Wintner Upper Law of the Iterated Logarithm (under standard Lean axioms)

This module proves the sharp Hartman–Wintner upper law of the iterated logarithm (LIL) for
i.i.d. centered square-integrable real random variables under standard Lean axioms, combining the
bounded upper LIL (`PaperLib.Probability.Concentration.BoundedLil`), truncation at a fixed
cutoff `M` and growing level `τ k = δ * √(k / log (log k))`, dyadic blocking with Ottaviani's
maximal inequality (`PaperLib.Probability.Independence.KolmogorovMaximal.Basic`), Bennett's
exponential tail bound (`PaperLib.Probability.Concentration.Bennett`), Tonelli's theorem,
Kronecker's lemma, and Borel–Cantelli.

## Main declarations

- `ProbabilityTheory.iIndepFun.ae_eventually_abs_sum_range_le_of_memLp_two`: sharp
  `(1 + ε) * √2 * σ * √(n * log (log n))` upper LIL for i.i.d. centered `L²` random variables.
- `ProbabilityTheory.iIndepFun.exists_ae_eventually_abs_sum_range_le_of_memLp_two`: existential
  deterministic-constant upper LIL.
- `ProbabilityTheory.iIndepFun.ae_eventually_max_abs_sum_Icc_le_of_memLp_two`,
  `ProbabilityTheory.iIndepFun.exists_ae_eventually_max_abs_sum_le_of_memLp_two`: maximal partial
  sum versions over `k ≤ n`.
- `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_mul_sqrt_log_log_zero`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_max_abs_sum_div_zero`,
  `ProbabilityTheory.iIndepFun.ae_tendsto_sum_range_div_atTop_of_memLp_two`: general vanishing
  ratio corollaries and the centered `L²` strong law of large numbers.
- `ProbabilityTheory.exists_nontrivial_hartman_wintner_lil_witness`,
  `ProbabilityTheory.exists_nontrivial_hartman_wintner_lil_sharpness_witness`,
  `ProbabilityTheory.exists_nontrivial_hartman_wintner_lil_not_memLp_two_witness`: unbounded
  Laplace product witness, non-independent Laplace copy sharpness witness, and `L¹ \ L²` i.i.d.
  moment sharpness witness.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal

namespace ProbabilityTheory

/-! ### 1. Deterministic calculus, summation, and Kronecker lemmas -/

section DeterministicHelpers

private lemma one_lt_log_log_of_ge_sixteen {x : ℝ} (hx : 16 ≤ x) :
    1 < Real.log (Real.log x) :=
  lt_of_lt_of_le (by simpa using (one_lt_log_log_of_sixteen_le le_rfl :
      (1 : ℝ) < Real.log (Real.log ((16 : ℕ) : ℝ))))
    (Real.log_le_log (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx))

private lemma log_log_pos_of_ge_sixteen {x : ℝ} (hx : 16 ≤ x) : 0 < Real.log (Real.log x) :=
  lt_trans zero_lt_one (one_lt_log_log_of_ge_sixteen hx)

private lemma log_log_sixteen_lt_two : Real.log (Real.log (16 : ℝ)) < 2 := by
  have he : (27 : ℝ) / 10 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h16 : (16 : ℝ) < Real.exp 3 := by
    have h := pow_lt_pow_left₀ he (by norm_num) (by norm_num : 3 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  have h3 : (3 : ℝ) < Real.exp 2 := by
    have h := pow_lt_pow_left₀ he (by norm_num) (by norm_num : 2 ≠ 0)
    rw [← Real.exp_nat_mul] at h; norm_num at h; linarith
  exact (Real.log_lt_log (Real.log_pos (by norm_num))
    ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h16)).trans
    ((Real.log_lt_iff_lt_exp (by norm_num)).mpr h3)

private lemma div_log_log_monotoneOn :
    MonotoneOn (fun x : ℝ ↦ x / Real.log (Real.log x)) (Ici 16) := by
  let f' : ℝ → ℝ := fun x ↦ (Real.log (Real.log x) - (Real.log x)⁻¹) / Real.log (Real.log x) ^ 2
  have hdiff : ∀ x ∈ Ici (16 : ℝ),
      HasDerivAt (fun t : ℝ ↦ t / Real.log (Real.log t)) (f' x) x := fun x hx ↦ by
    have hx_pos : 0 < x := by linarith [show (16 : ℝ) ≤ x from hx]
    have hlog_pos : 0 < Real.log x := Real.log_pos (by linarith [show (16 : ℝ) ≤ x from hx])
    refine ((hasDerivAt_id x).div
      ((Real.hasDerivAt_log hlog_pos.ne').comp x (Real.hasDerivAt_log hx_pos.ne'))
      (log_log_pos_of_ge_sixteen hx).ne').congr_deriv ?_
    simp only [f', id_eq, one_mul, Function.comp_apply]
    rw [mul_comm (Real.log x)⁻¹, ← mul_assoc, mul_inv_cancel₀ hx_pos.ne', one_mul]
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 16) (f' := f')
    (fun x hx ↦ (hdiff x hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hdiff x (interior_subset hx)).hasDerivWithinAt) fun x hx ↦ ?_
  have hx16 : (16 : ℝ) ≤ x := interior_subset hx
  have hlog : 1 < Real.log x := ((Real.lt_log_iff_exp_lt (by norm_num)).mpr
    (lt_trans Real.exp_one_lt_d9 (by norm_num))).trans_le (Real.log_le_log (by norm_num) hx16)
  have hinv : (Real.log x)⁻¹ ≤ 1 := (inv_le_one₀ (by linarith)).mpr hlog.le
  exact div_nonneg (by linarith [one_lt_log_log_of_ge_sixteen hx16]) (sq_nonneg _)

private lemma div_log_log_le_of_le {k N : ℕ} (hk : 16 ≤ k) (hkN : k ≤ N) :
    (k : ℝ) / Real.log (Real.log (k : ℝ)) ≤ (N : ℝ) / Real.log (Real.log (N : ℝ)) :=
  div_log_log_monotoneOn (mem_Ici.mpr (by exact_mod_cast hk))
    (mem_Ici.mpr (by exact_mod_cast hk.trans hkN)) (by exact_mod_cast hkN)

private lemma mul_log_log_monotoneOn :
    MonotoneOn (fun x : ℝ ↦ x * Real.log (Real.log x)) (Ici 16) := fun x hx _ _ hxy ↦
  mul_le_mul hxy (Real.log_le_log (Real.log_pos (by linarith [show (16 : ℝ) ≤ x from hx]))
    (Real.log_le_log (by linarith [show (16 : ℝ) ≤ x from hx]) hxy))
    (log_log_pos_of_ge_sixteen hx).le (by linarith [show (16 : ℝ) ≤ x from hx])

private lemma sqrt_mul_log_log_le_of_le {k N : ℕ} (hk : 16 ≤ k) (hkN : k ≤ N) :
    Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) ≤
      Real.sqrt ((N : ℝ) * Real.log (Real.log (N : ℝ))) :=
  Real.sqrt_le_sqrt (mul_log_log_monotoneOn (mem_Ici.mpr (by exact_mod_cast hk))
    (mem_Ici.mpr (by exact_mod_cast hk.trans hkN)) (by exact_mod_cast hkN))

private lemma sqrt_four : Real.sqrt 4 = 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma sqrt_mul_log_log_le_two_mul {m n : ℕ} (hm16 : 16 ≤ m) (hn16 : 16 ≤ n)
    (hle2 : m ≤ 2 * n) (hsq : m ≤ n ^ 2) :
    Real.sqrt ((m : ℝ) * Real.log (Real.log (m : ℝ))) ≤
      2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have hlog_le : Real.log (m : ℝ) ≤ 2 * Real.log (n : ℝ) :=
    (Real.log_le_log (Nat.cast_pos.mpr (by omega))
      (by exact_mod_cast hsq : (m : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq
      (by rw [Real.log_pow]; push_cast; rfl)
  have hlog_n : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hll_le : Real.log (Real.log (m : ℝ)) ≤ 2 * Real.log (Real.log (n : ℝ)) :=
    ((Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < m by omega))) hlog_le).trans_eq
      (Real.log_mul (by norm_num) hlog_n.ne')).trans
      (by linarith [one_lt_log_log_of_sixteen_le hn16,
        Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)])
  have h_prod : (m : ℝ) * Real.log (Real.log (m : ℝ)) ≤
      4 * ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    nlinarith [(one_lt_log_log_of_sixteen_le hm16).le,
      (show (m : ℝ) ≤ 2 * (n : ℝ) by exact_mod_cast hle2)]
  exact (Real.sqrt_le_sqrt h_prod).trans_eq (by rw [Real.sqrt_mul (by norm_num), sqrt_four])

/-- Pointwise truncation level `τ k = δ * √(k / log (log k))` for `k ≥ 16`, `0` for `k < 16`. -/
private noncomputable def truncLvl (δ : ℝ) (k : ℕ) : ℝ :=
  if 16 ≤ k then δ * Real.sqrt ((k : ℝ) / Real.log (Real.log (k : ℝ))) else 0

private lemma truncLvl_nonneg {δ : ℝ} (hδ : 0 ≤ δ) (k : ℕ) : 0 ≤ truncLvl δ k := by
  unfold truncLvl; split_ifs <;> positivity

private lemma truncLvl_pos {δ : ℝ} (hδ : 0 < δ) {k : ℕ} (hk : 16 ≤ k) : 0 < truncLvl δ k := by
  simp only [truncLvl, hk, ↓reduceIte]
  exact mul_pos hδ (Real.sqrt_pos.mpr (div_pos (Nat.cast_pos.mpr (by omega))
    (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hk))))

private lemma truncLvl_le_of_le {δ : ℝ} (hδ : 0 ≤ δ) {k N : ℕ} (hkN : k ≤ N) (hN : 16 ≤ N) :
    truncLvl δ k ≤ truncLvl δ N := by
  by_cases hk : 16 ≤ k
  · simp only [truncLvl, hk, hN, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (div_log_log_le_of_le hk hkN)) hδ
  · simp only [truncLvl, hk, ↓reduceIte]; exact truncLvl_nonneg hδ N

private lemma truncLvl_tendsto_atTop {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (truncLvl δ) atTop atTop := by
  have h_inv : Tendsto (fun k : ℕ ↦ Real.log (Real.log (k : ℝ)) / (k : ℝ)) atTop (𝓝 0) := by
    simpa using tendsto_rpow_log_log_div_rpow_atTop 1 zero_lt_one
  have h_pos : ∀ᶠ k : ℕ in atTop, 0 < Real.log (Real.log (k : ℝ)) / (k : ℝ) :=
    (eventually_ge_atTop 16).mono fun k hk ↦ div_pos
      (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hk)) (Nat.cast_pos.mpr (by omega))
  have h_ratio : Tendsto (fun k : ℕ ↦ (k : ℝ) / Real.log (Real.log (k : ℝ))) atTop atTop :=
    (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h_inv, h_pos⟩)).congr
      fun k ↦ by simp [inv_div]
  refine (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp h_ratio).const_mul_atTop
    hδ).congr' ?_
  filter_upwards [eventually_ge_atTop 16] with k hk
  simp only [truncLvl, hk, ↓reduceIte, Function.comp_apply, Real.sqrt_eq_rpow]

private lemma sum_inv_sqrt_le (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (k : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsub : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsub, Finset.sum_insert (by simp)]
    have hN1_pos : (0 : ℝ) < Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N))
    have h_mono : Real.sqrt (N : ℝ) ≤ Real.sqrt ((N + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ N)
    have hsq : (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) *
        (Real.sqrt ((N + 1 : ℕ) : ℝ) + Real.sqrt (N : ℝ)) = 1 :=
      (by ring : _ = (Real.sqrt ((N + 1 : ℕ) : ℝ)) ^ 2 - (Real.sqrt (N : ℝ)) ^ 2).trans (by
        rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring)
    have h_div : 1 / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) :=
      (div_le_iff₀ hN1_pos).mpr (by nlinarith)
    linarith

/-- Upper bound for `k` satisfying `16 ≤ k` and `k / log (log k) < M` with `16 ≤ M`. -/
private lemma lt_four_mul_log_log_of_div_log_log_lt {M : ℝ} (hM : 16 ≤ M) {k : ℕ}
    (hk : 16 ≤ k) (hdiv : (k : ℝ) / Real.log (Real.log (k : ℝ)) < M) :
    (k : ℝ) < 4 * M * Real.log (Real.log M) := by
  let N₀ : ℝ := 4 * M * Real.log (Real.log M)
  have hlogM_pos : 0 < Real.log M := Real.log_pos (by linarith)
  have hllM_gt : 1 < Real.log (Real.log M) := one_lt_log_log_of_ge_sixteen hM
  have hN₀_ge : 16 ≤ N₀ := by dsimp only [N₀]; nlinarith
  have hll_le : Real.log (Real.log M) ≤ M :=
    ((Real.log_le_sub_one_of_pos hlogM_pos).trans (by linarith)).trans
      ((Real.log_le_sub_one_of_pos (by linarith : 0 < M)).trans (by linarith))
  have hN₀_le_cube : N₀ ≤ M ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left hll_le (by linarith : 0 ≤ 4 * M),
      show M ^ 3 = M * M * M by ring]
  have hlog_N₀ : Real.log N₀ ≤ 3 * Real.log M :=
    (Real.log_le_log (by linarith) hN₀_le_cube).trans_eq (by rw [Real.log_pow]; push_cast; rfl)
  have hll_N₀_le : Real.log (Real.log N₀) ≤ 4 * Real.log (Real.log M) :=
    ((Real.log_le_log (Real.log_pos (by linarith)) hlog_N₀).trans_eq
      (Real.log_mul (by norm_num) hlogM_pos.ne')).trans
      (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)])
  have hM_le_div : M ≤ N₀ / Real.log (Real.log N₀) := by
    rw [le_div_iff₀ (log_log_pos_of_ge_sixteen hN₀_ge)]
    exact (mul_le_mul_of_nonneg_left hll_N₀_le (by linarith)).trans_eq (by dsimp only [N₀]; ring)
  by_contra hk_ge; push Not at hk_ge
  linarith [div_log_log_monotoneOn (mem_Ici.mpr hN₀_ge)
    (mem_Ici.mpr (by exact_mod_cast hk)) hk_ge]

/-- Deterministic bound for `∑_{k ∈ S, 16 ≤ k ∧ τ k < x} 1 / √(k * log (log k))`. -/
private lemma sum_inv_sqrt_mul_log_log_trunc_le {δ : ℝ} (hδ : 0 < δ) {x : ℝ} (hx : 0 ≤ x) :
    ∀ S : Finset ℕ,
      (∑ k ∈ S, (if 16 ≤ k ∧ truncLvl δ k < x then
        1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) else 0)) ≤ (10 / δ) * x := by
  intro S
  let R : ℝ := (x / δ) ^ 2
  have h_sq_lt : ∀ {k : ℕ}, 16 ≤ k → truncLvl δ k < x →
      (k : ℝ) / Real.log (Real.log (k : ℝ)) < R := fun {k} hk16 hτ ↦ by
    simp only [truncLvl, hk16, ↓reduceIte] at hτ
    have hsq := pow_lt_pow_left₀ ((lt_div_iff₀' hδ).mpr hτ) (Real.sqrt_nonneg _) two_ne_zero
    rwa [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg k)
      (log_log_pos_of_ge_sixteen (by exact_mod_cast hk16)).le)] at hsq
  by_cases hR8 : R ≤ 8
  · refine (Finset.sum_eq_zero fun k _ ↦ ?_).trans_le (by positivity)
    rw [ite_eq_right_iff]; rintro ⟨hk16, hτ⟩; exfalso
    have h16_gt : 8 < (16 : ℝ) / Real.log (Real.log (16 : ℝ)) := by
      rw [lt_div_iff₀ (log_log_pos_of_ge_sixteen le_rfl)]; linarith [log_log_sixteen_lt_two]
    linarith [h16_gt.trans_le (div_log_log_le_of_le le_rfl hk16), h_sq_lt hk16 hτ]
  have hR8_gt : 8 < R := lt_of_not_ge hR8
  let M : ℝ := max R 16
  have hM16 : 16 ≤ M := le_max_right R 16
  let N₀ : ℝ := 4 * M * Real.log (Real.log M)
  have hN₀_nn : 0 ≤ N₀ := by have := log_log_pos_of_ge_sixteen hM16; dsimp only [N₀]; positivity
  refine (show (∑ k ∈ S, (if 16 ≤ k ∧ truncLvl δ k < x then
      1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) else 0)) ≤
      ∑ k ∈ Finset.Icc 16 (Nat.floor N₀),
        1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) by
    rw [← Finset.sum_filter]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hkT ↦ ?_) (fun _ _ _ ↦ by positivity)
    obtain ⟨hk16, hτ⟩ := (Finset.mem_filter.mp hkT).2
    exact Finset.mem_Icc.mpr ⟨hk16, Nat.le_floor
      (lt_four_mul_log_log_of_div_log_log_lt hM16 hk16
        ((h_sq_lt hk16 hτ).trans_le (le_max_left R 16))).le⟩).trans ?_
  let S₁ := (Finset.Icc 16 (Nat.floor N₀)).filter (fun k ↦ k ≤ Nat.floor R)
  let S₂ := (Finset.Icc 16 (Nat.floor N₀)).filter (fun k ↦ ¬ k ≤ Nat.floor R)
  have h_S₁ : ∑ k ∈ S₁, 1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ 2 * (x / δ) := by
    calc ∑ k ∈ S₁, 1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ)))
        ≤ ∑ k ∈ S₁, 1 / Real.sqrt (k : ℝ) := Finset.sum_le_sum fun k hk ↦ by
          have hk16 : 16 ≤ k := (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
          have hll_ge := (one_lt_log_log_of_sixteen_le hk16).le
          rw [one_div_le_one_div
            (Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega)) (by linarith)))
            (Real.sqrt_pos.mpr (Nat.cast_pos.mpr (by omega)))]
          exact Real.sqrt_le_sqrt (le_mul_of_one_le_right (Nat.cast_nonneg k) hll_ge)
      _ ≤ ∑ k ∈ Finset.Icc 1 (Nat.floor R), 1 / Real.sqrt (k : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
            have hk' := Finset.mem_filter.mp hk
            exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hk'.1).1; omega, hk'.2⟩)
            (fun _ _ _ ↦ by positivity)
      _ ≤ 2 * Real.sqrt R := (sum_inv_sqrt_le _).trans <|
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le (by positivity))) zero_le_two
      _ = 2 * (x / δ) := by dsimp only [R]; rw [Real.sqrt_sq (div_nonneg hx hδ.le)]
  have h_S₂ : ∑ k ∈ S₂, 1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))) ≤ 8 * (x / δ) := by
    have hllM_pos := log_log_pos_of_ge_sixteen hM16
    calc ∑ k ∈ S₂, 1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ)))
        ≤ ∑ k ∈ S₂, (1 / Real.sqrt (Real.log (Real.log M))) * (1 / Real.sqrt (k : ℝ)) :=
          Finset.sum_le_sum fun k hk ↦ by
            have hk' := Finset.mem_filter.mp hk
            have hk16 : 16 ≤ k := (Finset.mem_Icc.mp hk'.1).1
            have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
            have hMk : M ≤ (k : ℝ) :=
              max_le (Nat.lt_of_floor_lt (not_le.mp hk'.2)).le (by exact_mod_cast hk16)
            have hll_le : Real.log (Real.log M) ≤ Real.log (Real.log (k : ℝ)) :=
              Real.log_le_log (Real.log_pos (by linarith)) (Real.log_le_log (by linarith) hMk)
            rw [Real.sqrt_mul hk_pos.le, ← one_div_mul_one_div, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (one_div_le_one_div_of_le (Real.sqrt_pos.mpr hllM_pos) (Real.sqrt_le_sqrt hll_le))
              (by positivity)
      _ = (1 / Real.sqrt (Real.log (Real.log M))) * ∑ k ∈ S₂, 1 / Real.sqrt (k : ℝ) :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ (1 / Real.sqrt (Real.log (Real.log M))) * (2 * Real.sqrt N₀) :=
          mul_le_mul_of_nonneg_left
            (((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ by
              have hk1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
              exact Finset.mem_Icc.mpr ⟨by omega, hk1.2⟩) (fun _ _ _ ↦ by positivity)).trans
              (sum_inv_sqrt_le _)).trans
              (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (Nat.floor_le hN₀_nn)) zero_le_two))
            (by positivity)
      _ = 4 * Real.sqrt M := by
          dsimp only [N₀]
          rw [mul_assoc 4 M, Real.sqrt_mul (by norm_num), Real.sqrt_mul (by linarith), sqrt_four]
          field_simp [(Real.sqrt_pos.mpr hllM_pos).ne']; ring
      _ ≤ 4 * Real.sqrt (4 * R) := mul_le_mul_of_nonneg_left
          (Real.sqrt_le_sqrt (max_le (by linarith) (by linarith))) (by norm_num)
      _ = 8 * (x / δ) := by
          dsimp only [R]
          rw [Real.sqrt_mul (by norm_num), sqrt_four, Real.sqrt_sq (div_nonneg hx hδ.le)]; ring
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Icc 16 (Nat.floor N₀))
    (fun k ↦ k ≤ Nat.floor R) (fun k ↦ 1 / Real.sqrt ((k : ℝ) * Real.log (Real.log (k : ℝ))))]
  exact (add_le_add h_S₁ h_S₂).trans_eq (by ring)

/-- Nonnegative Kronecker lemma: if `0 ≤ a k`, `0 < b k`, `b` is monotone and tends to `∞`,
and `Summable (fun k ↦ a k / b k)`, then `(∑ k ∈ Finset.range n, a k) / b n → 0`. -/
private lemma tendsto_sum_div_atTop_of_summable_nonneg {a b : ℕ → ℝ}
    (ha : ∀ k, 0 ≤ a k) (hb_pos : ∀ k, 0 < b k) (hb_mono : Monotone b)
    (hb_top : Tendsto b atTop atTop) (hs : Summable (fun k ↦ a k / b k)) :
    Tendsto (fun n ↦ (∑ k ∈ Finset.range n, a k) / b n) atTop (𝓝 0) := by
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (tendsto_sum_nat_add (fun k ↦ a k / b k))
    (ε / 2) (by positivity)
  have hN_bound : ∑' k : ℕ, a (k + N) / b (k + N) < ε / 2 := by
    simpa only [Real.dist_eq, sub_zero,
      abs_of_nonneg (tsum_nonneg fun k ↦ div_nonneg (ha _) (hb_pos _).le)] using hN N le_rfl
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop N).and
    (((tendsto_const_nhds (x := ∑ k ∈ Finset.range N, a k)).div_atTop hb_top).eventually
      (Iio_mem_nhds (by positivity : 0 < ε / 2)))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have h_tail : (∑ k ∈ Finset.Ico N n, a k) / b n ≤ ∑' k : ℕ, a (k + N) / b (k + N) :=
    ((Finset.sum_div _ _ _).trans_le (Finset.sum_le_sum fun k hk ↦
      div_le_div_of_nonneg_left (ha k) (hb_pos k) (hb_mono (Finset.mem_Ico.mp hk).2.le))).trans
      (((by rw [Finset.sum_Ico_eq_sum_range]
            exact Finset.sum_congr rfl fun k _ ↦ by rw [add_comm N k]) :
        ∑ k ∈ Finset.Ico N n, a k / b k = ∑ k ∈ Finset.range (n - N), a (k + N) / b (k + N)) ▸
        ((summable_nat_add_iff N).mpr hs).sum_le_tsum (Finset.range (n - N))
          fun k _ ↦ div_nonneg (ha _) (hb_pos _).le)
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun k _ ↦ ha k) (hb_pos n).le),
    ← Finset.sum_range_add_sum_Ico a (hN₁ n hn).1, add_div]
  linarith [(hN₁ n hn).2]

private noncomputable def lilScale (n : ℕ) : ℝ :=
  Real.sqrt (((max n 16 : ℕ) : ℝ) * Real.log (Real.log ((max n 16 : ℕ) : ℝ)))

private lemma lilScale_pos (n : ℕ) : 0 < lilScale n :=
  Real.sqrt_pos.mpr (mul_pos (Nat.cast_pos.mpr (by omega))
    (lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le (le_max_right n 16))))

private lemma lilScale_mono : Monotone lilScale := fun m _ hmn ↦
  sqrt_mul_log_log_le_of_le (le_max_right m 16) (max_le_max hmn le_rfl)

private lemma lilScale_eq {n : ℕ} (hn : 16 ≤ n) :
    lilScale n = Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  simp only [lilScale, max_eq_left hn]

private lemma lilScale_tendsto_atTop : Tendsto lilScale atTop atTop :=
  tendsto_atTop_mono' atTop ((eventually_ge_atTop 16).mono fun n hn ↦ by
    rw [lilScale_eq hn]
    exact Real.sqrt_le_sqrt
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_lt_log_log_of_sixteen_le hn).le))
    (((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).congr fun n ↦ (Real.sqrt_eq_rpow (n : ℝ)).symm)

end DeterministicHelpers

/-! ### 2. Truncated tail, bias, and dyadic-block upper LIL lemmas -/

section TruncationAndDyadic

private noncomputable def truncCore (M : ℝ) (x : ℝ) : ℝ := if |x| ≤ M then x else 0

private lemma measurable_truncCore (M : ℝ) : Measurable (truncCore M) :=
  Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
    measurable_id measurable_const

private lemma abs_truncCore_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) : |truncCore M x| ≤ M := by
  dsimp only [truncCore]; split_ifs with h <;> [exact h; simp [hM]]

private noncomputable def truncSlice (M δ : ℝ) (K₀ k : ℕ) (x : ℝ) : ℝ :=
  if K₀ ≤ k ∧ M < |x| ∧ |x| ≤ truncLvl δ k then x else 0

private lemma measurable_truncSlice (M δ : ℝ) (K₀ k : ℕ) : Measurable (truncSlice M δ K₀ k) := by
  refine Measurable.ite ?_ measurable_id measurable_const
  by_cases hk : K₀ ≤ k
  · simp only [hk, true_and]
    exact (measurableSet_lt measurable_const continuous_abs.measurable).inter
      (measurableSet_le continuous_abs.measurable measurable_const)
  · simp only [hk, false_and, Set.ofPred_false, MeasurableSet.empty]

private lemma abs_truncSlice_le {δ : ℝ} (hδ : 0 ≤ δ) (M : ℝ) (K₀ k : ℕ) (x : ℝ) :
    |truncSlice M δ K₀ k x| ≤ truncLvl δ k := by
  dsimp only [truncSlice]; split_ifs with h; exacts [h.2.2, by simpa using truncLvl_nonneg hδ k]

private lemma measurableSet_tail_lt (δ : ℝ) (K₀ k : ℕ) :
    MeasurableSet {x : ℝ | K₀ ≤ k ∧ truncLvl δ k < |x|} := by
  by_cases hk : K₀ ≤ k
  · simpa only [hk, true_and] using measurableSet_lt measurable_const continuous_abs.measurable
  · simp only [hk, false_and, Set.ofPred_false, MeasurableSet.empty]

private noncomputable def truncTail (δ : ℝ) (K₀ k : ℕ) (x : ℝ) : ℝ :=
  if K₀ ≤ k ∧ truncLvl δ k < |x| then x else 0

private lemma measurable_truncTail (δ : ℝ) (K₀ k : ℕ) : Measurable (truncTail δ K₀ k) :=
  Measurable.ite (measurableSet_tail_lt δ K₀ k) measurable_id measurable_const

private lemma ae_eventually_tail_sum_div_lilScale_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ) (hL2 : MemLp (X 0) 2 μ)
    {δ : ℝ} (hδ : 0 < δ) (K₀ : ℕ) (hK₀ : 16 ≤ K₀) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
        (if K₀ ≤ k ∧ truncLvl δ k < |X k ω| then |X k ω| else 0)) /
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
  let φ : ℕ → ℝ → ℝ := fun k x ↦ if K₀ ≤ k ∧ truncLvl δ k < |x| then |x| / lilScale k else 0
  have hφ_nn : ∀ k x, 0 ≤ φ k x := fun k x ↦ by
    dsimp only [φ]; split_ifs; exacts [div_nonneg (abs_nonneg x) (lilScale_pos k).le, le_rfl]
  have hφ_meas : ∀ k, Measurable (φ k) := fun k ↦
    Measurable.ite (measurableSet_tail_lt δ K₀ k)
      (continuous_abs.measurable.div_const _) measurable_const
  have hφ_aem : ∀ k, AEMeasurable (fun ω ↦ ENNReal.ofReal (φ k (X k ω))) μ := fun k ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hφ_meas k).comp_aemeasurable (hident k).aemeasurable_fst)
  have h_pt_bound : ∀ x : ℝ,
      (∑' k : ℕ, ENNReal.ofReal (φ k x)) ≤ ENNReal.ofReal ((10 / δ) * x ^ 2) := fun x ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((truncLvl_tendsto_atTop hδ).eventually_ge_atTop |x|)
    rw [tsum_eq_sum (fun k hk ↦ by
      have : ¬ (K₀ ≤ k ∧ truncLvl δ k < |x|) :=
        fun h ↦ (not_lt.mpr (hN k (not_lt.mp (Finset.mem_range.not.mp hk)))) h.2
      simp [φ, this]), ← ENNReal.ofReal_sum_of_nonneg fun k _ ↦ hφ_nn k x]
    refine ENNReal.ofReal_le_ofReal ((((Finset.sum_le_sum fun k _ ↦ ?_).trans_eq
      (Finset.mul_sum _ _ _).symm).trans (mul_le_mul_of_nonneg_left
      (sum_inv_sqrt_mul_log_log_trunc_le hδ (abs_nonneg x) _) (abs_nonneg x))).trans_eq
      (by rw [← sq_abs x]; ring))
    dsimp only [φ]; split_ifs with hk₁ hk₂ hk₂
    · rw [lilScale_eq (hK₀.trans hk₁.1), div_eq_mul_one_div]
    · exact absurd ⟨hK₀.trans hk₁.1, hk₁.2⟩ hk₂
    all_goals positivity
  have h_tsum_ne_top : ∫⁻ ω, (∑' k : ℕ, ENNReal.ofReal (φ k (X k ω))) ∂μ ≠ ∞ := by
    rw [lintegral_tsum hφ_aem,
      tsum_congr fun k ↦ (show ∫⁻ a, ENNReal.ofReal (φ k (X k a)) ∂μ =
          ∫⁻ a, ENNReal.ofReal (φ k (X 0 a)) ∂μ from
        ((hident k).comp (ENNReal.measurable_ofReal.comp (hφ_meas k))).lintegral_eq),
      ← lintegral_tsum fun k ↦ (show AEMeasurable (fun a ↦ ENNReal.ofReal (φ k (X 0 a))) μ from
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((hφ_meas k).comp_aemeasurable hL2.aestronglyMeasurable.aemeasurable))]
    have h_fin : ∫⁻ ω, ENNReal.ofReal ((10 / δ) * X 0 ω ^ 2) ∂μ < ∞ := by
      rw [← ofReal_integral_eq_lintegral_ofReal (hL2.integrable_sq.const_mul (10 / δ))
        (ae_of_all _ fun ω ↦ mul_nonneg (by positivity) (sq_nonneg _))]
      exact ENNReal.ofReal_lt_top
    exact ((lintegral_mono fun ω ↦ h_pt_bound (X 0 ω)).trans_lt h_fin).ne
  filter_upwards [ae_lt_top' (AEMeasurable.tsum hφ_aem) h_tsum_ne_top] with ω hω
  have h_summ : Summable (fun k : ℕ ↦
      (if K₀ ≤ k ∧ truncLvl δ k < |X k ω| then |X k ω| else 0) / lilScale k) :=
    ((ENNReal.summable_toReal hω.ne).congr fun k ↦
      ENNReal.toReal_ofReal (hφ_nn k (X k ω))).congr fun k ↦ by dsimp only [φ]; split_ifs <;> simp
  refine (tendsto_sum_div_atTop_of_summable_nonneg
    (fun k ↦ by split_ifs <;> positivity) lilScale_pos lilScale_mono lilScale_tendsto_atTop
    h_summ).congr' ((eventually_ge_atTop 16).mono fun n hn ↦ ?_)
  rw [lilScale_eq hn]

private lemma integrable_if_lt_abs_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ : Ω → ℝ} (hL2 : MemLp X₀ 2 μ) (c : ℝ) :
    Integrable (fun ω ↦ if c < |X₀ ω| then X₀ ω ^ 2 else 0) μ :=
  hL2.integrable_sq.mono
    ((Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
      (measurable_id.pow_const 2) measurable_const).comp_aemeasurable
      hL2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs]; split_ifs <;> simp [sq_nonneg])

private lemma tendsto_integral_if_lt_abs_sq_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X₀ : Ω → ℝ} (hL2 : MemLp X₀ 2 μ) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    Tendsto (fun k : ℕ ↦ ∫ ω, (if u k < |X₀ ω| then X₀ ω ^ 2 else 0) ∂μ) atTop (𝓝 0) := by
  simpa only [integral_zero] using
    tendsto_integral_of_dominated_convergence
      (F := fun k ω ↦ if u k < |X₀ ω| then X₀ ω ^ 2 else 0)
      (f := fun _ ↦ (0 : ℝ)) (fun ω ↦ X₀ ω ^ 2)
      (fun k ↦ (integrable_if_lt_abs_sq hL2 (u k)).aestronglyMeasurable) hL2.integrable_sq
      (fun _ ↦ ae_of_all _ fun ω ↦ by
        simp only [Real.norm_eq_abs]; split_ifs <;> simp [sq_nonneg])
      (ae_of_all _ fun ω ↦ tendsto_const_nhds.congr' <|
        (hu.eventually_ge_atTop |X₀ ω|).mono fun k hk ↦ by simp [not_lt.mpr hk])

private lemma tendsto_bias_sum_div_zero {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {X₀ : Ω → ℝ} (hL2 : MemLp X₀ 2 μ)
    {δ : ℝ} (hδ : 0 < δ) (K₀ : ℕ) (hK₀ : 16 ≤ K₀) :
    Tendsto (fun n : ℕ ↦
      (∑ k ∈ Finset.range n,
        |if K₀ ≤ k then ∫ ω, (if truncLvl δ k < |X₀ ω| then X₀ ω else 0) ∂μ else 0|) /
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) := by
  let c : ℕ → ℝ := fun k ↦ ∫ ω, (if truncLvl δ k < |X₀ ω| then X₀ ω ^ 2 else 0) ∂μ
  have h_bias_le : ∀ k ≥ K₀,
      |∫ ω, (if truncLvl δ k < |X₀ ω| then X₀ ω else 0) ∂μ| ≤ c k / truncLvl δ k := fun k hk ↦ by
    have hτ_pos : 0 < truncLvl δ k := truncLvl_pos hδ (hK₀.trans hk)
    have hint1 : Integrable (fun ω ↦ |if truncLvl δ k < |X₀ ω| then X₀ ω else 0|) μ :=
      (hL2.integrable one_le_two).abs.mono
        ((((Measurable.ite (measurableSet_lt measurable_const continuous_abs.measurable)
          measurable_id measurable_const).comp_aemeasurable
          hL2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable).norm)
        (ae_of_all _ fun ω ↦ by simp only [Real.norm_eq_abs, abs_abs]; split_ifs <;> simp)
    refine ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      ((integral_mono hint1 ((integrable_if_lt_abs_sq hL2 (truncLvl δ k)).div_const _)
        fun ω ↦ ?_).trans_eq (integral_div _ _))
    split_ifs with h
    · rw [le_div_iff₀ hτ_pos, ← sq_abs (X₀ ω), sq]
      exact mul_le_mul_of_nonneg_left h.le (abs_nonneg _)
    · simp
  refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
  obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp
    (((tendsto_integral_if_lt_abs_sq_zero hL2 (truncLvl_tendsto_atTop hδ)).eventually
      (Iic_mem_nhds (by positivity : 0 < ε * δ / 4))).and (eventually_ge_atTop K₀))
  let bias : ℕ → ℝ := fun k ↦
    if K₀ ≤ k then ∫ ω, (if truncLvl δ k < |X₀ ω| then X₀ ω else 0) ∂μ else 0
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    ((eventually_ge_atTop (max K₁ 16)).and
      (((tendsto_const_nhds (x := ∑ k ∈ Finset.range K₁, |bias k|)).div_atTop
        lilScale_tendsto_atTop).eventually (Iio_mem_nhds (by positivity : 0 < ε / 2))))
  refine ⟨N₁, fun n hn ↦ ?_⟩
  have hn_ge_K₁ : K₁ ≤ n := (le_max_left K₁ 16).trans (hN₁ n hn).1
  have hn_ge_16 : 16 ≤ n := (le_max_right K₁ 16).trans (hN₁ n hn).1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h_scale_eq : Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) = lilScale n :=
    (lilScale_eq hn_ge_16).symm
  have h_tail_sum : (∑ k ∈ Finset.Ico K₁ n, |bias k|) ≤ (ε / 2) * lilScale n := by
    refine (((Finset.sum_le_sum (g := fun k : ℕ ↦
      ((ε / 4) * Real.sqrt (Real.log (Real.log (n : ℝ)))) * (1 / Real.sqrt (k : ℝ)))
      fun k hk ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm).trans
      (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
        (fun _ _ _ ↦ by positivity)).trans (sum_inv_sqrt_le n)) (by positivity))).trans_eq
      (by rw [← h_scale_eq, Real.sqrt_mul hn_pos.le]; ring)
    · have hk_ge_K₁ := (Finset.mem_Ico.mp hk).1
      have hk_ge_K₀ := (hK₁ k hk_ge_K₁).2
      have hk16 := hK₀.trans hk_ge_K₀
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
      have hll_k_pos := log_log_pos_of_ge_sixteen (by exact_mod_cast hk16 : (16 : ℝ) ≤ k)
      have hll_le : Real.log (Real.log (k : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
        Real.log_le_log (Real.log_pos (by exact_mod_cast (show 1 < k by omega)))
          (Real.log_le_log hk_pos (by exact_mod_cast (Finset.mem_Ico.mp hk).2.le))
      calc |bias k|
          ≤ c k / truncLvl δ k := by simpa [bias, hk_ge_K₀, c] using h_bias_le k hk_ge_K₀
        _ ≤ (ε * δ / 4) / truncLvl δ k :=
            div_le_div_of_nonneg_right (hK₁ k hk_ge_K₁).1 (truncLvl_pos hδ hk16).le
        _ = ((ε / 4) * Real.sqrt (Real.log (Real.log (k : ℝ)))) * (1 / Real.sqrt (k : ℝ)) := by
            simp only [truncLvl, hk16, ↓reduceIte, Real.sqrt_div hk_pos.le]
            field_simp [hδ.ne', (Real.sqrt_pos.mpr hk_pos).ne', (Real.sqrt_pos.mpr hll_k_pos).ne']
        _ ≤ ((ε / 4) * Real.sqrt (Real.log (Real.log (n : ℝ)))) * (1 / Real.sqrt (k : ℝ)) := by
            gcongr
    · have hkK₀ := (hK₁ k (Finset.mem_Ico.mp hk).1).2
      exact Finset.mem_Icc.mpr ⟨by omega, (Finset.mem_Ico.mp hk).2.le⟩
  rw [Real.dist_eq, sub_zero, h_scale_eq,
    abs_of_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (lilScale_pos n).le),
    ← Finset.sum_range_add_sum_Ico (fun k ↦ |bias k|) hn_ge_K₁, add_div]
  linarith [(hN₁ n hn).2, (div_le_iff₀ (lilScale_pos n)).mpr h_tail_sum]

private lemma measureReal_abs_sum_Ico_ge_le_quarter_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hind : iIndepFun Y μ) (hL2 : ∀ i, MemLp (Y i) 2 μ)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) {η : ℝ} (hvar : ∀ i, ∫ ω, Y i ω ^ 2 ∂μ ≤ η ^ 2)
    (hη : 0 < η) {j N : ℕ} (hN : 1 ≤ N) :
    μ.real {ω | 2 * η * Real.sqrt (N : ℝ) ≤ ‖∑ i ∈ Finset.Ico j N, Y i ω‖} ≤ 1 / 4 := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let s : Finset ℕ := Finset.Ico j N
  let Z : Ω → ℝ := fun ω ↦ ∑ i ∈ s, Y i ω
  have hZ_sq : Integrable (fun ω ↦ ‖Z ω‖ ^ 2) μ := by
    simpa only [Real.norm_eq_abs, sq_abs] using (memLp_finsetSum s fun i _ ↦ hL2 i).integrable_sq
  have h_sum_le : ∫ ω, ‖Z ω‖ ^ 2 ∂μ ≤ (N : ℝ) * η ^ 2 :=
    calc ∫ ω, ‖Z ω‖ ^ 2 ∂μ
        = ∑ i ∈ s, ∫ ω, ‖Y i ω‖ ^ 2 ∂μ :=
          TauCeti.integral_norm_sum_sq_of_pairwise_indepFun (s := s) (fun i _ ↦ hL2 i)
            (fun i _ ↦ hmean i) (fun i _ k _ hik ↦ hind.indepFun hik)
      _ ≤ ∑ _i ∈ s, η ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs, sq_abs] using hvar i
      _ = (s.card : ℝ) * η ^ 2 := by simp
      _ ≤ (N : ℝ) * η ^ 2 := by gcongr; exact_mod_cast (show s.card ≤ N by simp [s])
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := 2 * η * Real.sqrt (N : ℝ)
  have hα : 0 < α := by positivity
  have h_real : μ.real {ω | α ≤ ‖Z ω‖} ≤ (∫ ω, ‖Z ω‖ ^ 2 ∂μ) / α ^ 2 := by
    simpa only [measureReal_def, ENNReal.toReal_ofReal (div_nonneg (integral_nonneg fun _ ↦
      sq_nonneg _) (sq_pos_of_pos hα).le)] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top
        (TauCeti.meas_ge_le_integral_norm_sq_div_sq hZ_sq hα)
  exact h_real.trans ((div_le_div_of_nonneg_right h_sum_le (sq_nonneg α)).trans_eq (by
    dsimp only [α]; rw [mul_pow, mul_pow, Real.sq_sqrt hN_pos.le]
    field_simp [hN_pos.ne', hη.ne']; norm_num))

private lemma measureReal_abs_sum_range_ge_le_bernstein_finset {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ℕ → Ω → ℝ} (hY : ∀ i, AEMeasurable (Y i) μ) (hind : iIndepFun Y μ)
    (hmean : ∀ i, ∫ ω, Y i ω ∂μ = 0) {N : ℕ} {b η β : ℝ}
    (hb : ∀ i ∈ Finset.range N, ∀ᵐ ω ∂μ, |Y i ω| ≤ b) (hb_pos : 0 < b)
    (hvar : ∀ i ∈ Finset.range N, ∫ ω, Y i ω ^ 2 ∂μ ≤ η ^ 2) (hβ : 0 < β) :
    μ.real {ω | β ≤ |∑ i ∈ Finset.range N, Y i ω|} ≤
      2 * Real.exp (-β ^ 2 / (2 * ((N : ℝ) * η ^ 2 + b * β / 3))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let s : Finset ℕ := Finset.range N
  let v : ℝ := ∑ i ∈ s, ∫ ω, Y i ω ^ 2 ∂μ
  rcases (Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _ : 0 ≤ v).eq_or_lt with
    hv0 | hv_pos
  · have hzero := TauCeti.ae_sum_eq_zero_of_sum_integral_sq_eq_zero
      (fun i hi ↦ MemLp.of_bound (hY i).aestronglyMeasurable b
        (by simpa [Real.norm_eq_abs] using hb i hi)) hv0.symm
    have h_null : μ {ω | β ≤ |∑ i ∈ Finset.range N, Y i ω|} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hzero)
      intro ω hω h_eq; dsimp only [s] at h_eq
      simp only [Set.mem_ofPred_eq, h_eq, abs_zero] at hω; linarith
    rw [measureReal_def, h_null, ENNReal.toReal_zero]; positivity
  · have hv_le : v ≤ (N : ℝ) * η ^ 2 := (Finset.sum_le_sum hvar).trans_eq (by simp)
    refine ((hind.measureReal_abs_sum_ge_le_two_mul_exp_bennettRate (s := s)
      (fun i _ ↦ hY i) (fun i _ ↦ hmean i) hb hb_pos hv_pos hβ.le).trans
      (mul_le_mul_of_nonneg_left
        (exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv_pos hβ.le) (by norm_num))).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by norm_num))
    rw [neg_div, neg_div, neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg β) (by positivity) (by linarith)

private lemma ae_eventually_dyadic_V_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {V : ℕ → Ω → ℝ} (hind : iIndepFun V μ) (hV : ∀ i, AEMeasurable (V i) μ)
    (hmean : ∀ i, ∫ ω, V i ω ∂μ = 0) {c η δ : ℝ} (hc : 0 < c)
    (hη_pos : 0 < η) (hδ_pos : 0 < δ) (hη_le : η = c / 4) (hδ_le : δ = c / 4)
    (hvar : ∀ i, ∫ ω, V i ω ^ 2 ∂μ ≤ η ^ 2) (hb : ∀ i, ∀ ω, |V i ω| ≤ 2 * truncLvl δ i) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, V i ω| ≤
        3 * c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  have hL2 : ∀ i, MemLp (V i) 2 μ := fun i ↦ MemLp.of_bound (hV i).aestronglyMeasurable
    (2 * truncLvl δ i) (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hb i ω)
  let N : ℕ → ℕ := fun j ↦ 2 ^ j
  have hN_mono : Monotone N := fun _ _ h ↦ Nat.pow_le_pow_right (by norm_num) h
  have hN_top : Tendsto N atTop atTop := tendsto_natCast_atTop_iff.mp
    ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).congr fun j ↦ by simp [N])
  let α : ℕ → ℝ := fun j ↦ 2 * η * Real.sqrt (N j : ℝ)
  let β : ℕ → ℝ := fun j ↦ c * Real.sqrt ((N j : ℝ) * Real.log (Real.log (N j : ℝ)))
  let E : ℕ → Set Ω := fun j ↦ {ω : Ω | ∃ m ≤ N j, α j + β j ≤ |∑ i ∈ Finset.range m, V i ω|}
  have h_E_le : ∀ j ≥ 4,
      μ.real (E j) ≤ (8 / 3 : ℝ) * (Real.log 2) ^ (-2 : ℝ) * (j : ℝ) ^ (-2 : ℝ) := fun j hj4 ↦ by
    have hNj16 : 16 ≤ N j := by simpa [N] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hj4
    have hNj_pos : (0 : ℝ) < (N j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hll_pos : 0 < Real.log (Real.log (N j : ℝ)) :=
      lt_trans zero_lt_one (one_lt_log_log_of_sixteen_le hNj16)
    let b_j : ℝ := 2 * truncLvl δ (N j)
    have hb_j_pos : 0 < b_j := mul_pos zero_lt_two (truncLvl_pos hδ_pos hNj16)
    have hβ_pos : 0 < β j := by dsimp only [β]; positivity
    have h_ott : μ.real (E j) ≤
        (4 / 3 : ℝ) * μ.real {ω | β j ≤ |∑ i ∈ Finset.range (N j), V i ω|} := by
      have h1 : (1 - (1 / 4 : ℝ)) * μ.real (E j) ≤
          μ.real {ω | β j ≤ |∑ i ∈ Finset.range (N j), V i ω|} := by
        simpa only [E, Real.norm_eq_abs] using
          measureReal_exists_add_le_norm_sum_range_le_of_tail_le hV hind (N j) (α := α j)
            (β := β j) (c := 1 / 4) fun _ _ ↦ measureReal_abs_sum_Ico_ge_le_quarter_of_memLp
              hind hL2 hmean hvar hη_pos (by omega : 1 ≤ N j)
      linarith
    have hb_range : ∀ i ∈ Finset.range (N j), ∀ᵐ ω ∂μ, |V i ω| ≤ b_j := fun i hi ↦
      ae_of_all _ fun ω ↦ (hb i ω).trans (mul_le_mul_of_nonneg_left
        (truncLvl_le_of_le hδ_pos.le (Finset.mem_range.mp hi).le hNj16) zero_le_two)
    have h_bern := measureReal_abs_sum_range_ge_le_bernstein_finset hV hind hmean hb_range
      hb_j_pos (fun i _ ↦ hvar i) hβ_pos
    have h_prod : b_j * β j = 2 * δ * c * (N j : ℝ) := by
      dsimp only [b_j, β, truncLvl]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hNj16 h), Real.sqrt_div hNj_pos.le,
        Real.sqrt_mul hNj_pos.le]
      field_simp [(Real.sqrt_pos.mpr hll_pos).ne']; exact Real.sq_sqrt hNj_pos.le
    have h_den_le :
        2 * ((N j : ℝ) * η ^ 2 + b_j * β j / 3) ≤ (1 / 2 : ℝ) * c ^ 2 * (N j : ℝ) := by
      rw [h_prod, hη_le, hδ_le]
      nlinarith [sq_nonneg c, show 2 * ((N j : ℝ) * (c / 4) ^ 2 +
        2 * (c / 4) * c * (N j : ℝ) / 3) = (11 / 24 : ℝ) * c ^ 2 * (N j : ℝ) by ring]
    have h_exp_arg : 2 * Real.log (Real.log (N j : ℝ)) ≤
        β j ^ 2 / (2 * ((N j : ℝ) * η ^ 2 + b_j * β j / 3)) :=
      (show 2 * Real.log (Real.log (N j : ℝ)) = β j ^ 2 / ((1 / 2 : ℝ) * c ^ 2 * (N j : ℝ)) by
        dsimp only [β]; rw [mul_pow, Real.sq_sqrt (mul_nonneg hNj_pos.le hll_pos.le)]
        field_simp [hc.ne', hNj_pos.ne']).trans_le
        (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) h_den_le)
    have h_exp_le : Real.exp (-β j ^ 2 / (2 * ((N j : ℝ) * η ^ 2 + b_j * β j / 3))) ≤
        (Real.log 2) ^ (-2 : ℝ) * (j : ℝ) ^ (-2 : ℝ) := by
      have h_log_Nj : Real.log (N j : ℝ) = (j : ℝ) * Real.log 2 := by
        rw [show (N j : ℝ) = (2 : ℝ) ^ j by simp [N], Real.log_pow]
      have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have h_log_pos : 0 < Real.log (N j : ℝ) := by rw [h_log_Nj]; exact mul_pos hj_pos hlog2_pos
      exact (Real.exp_le_exp.mpr
        (by rw [neg_div, neg_mul, neg_le_neg_iff]; exact h_exp_arg)).trans_eq
        ((by rw [Real.rpow_def_of_pos h_log_pos, mul_comm] :
          Real.exp (-2 * Real.log (Real.log (N j : ℝ))) = (Real.log (N j : ℝ)) ^ (-2 : ℝ)).trans
          (by rw [h_log_Nj, Real.mul_rpow hj_pos.le hlog2_pos.le, mul_comm]))
    exact (h_ott.trans (mul_le_mul_of_nonneg_left h_bern (by norm_num))).trans
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_exp_le (by norm_num))
        (by norm_num)).trans_eq (by ring))
  have h_sum_E : Summable (fun j ↦ μ.real (E j)) :=
    (summable_nat_add_iff 4).mp (Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg)
      (fun j ↦ h_E_le (j + 4) (Nat.le_add_left 4 j))
      (by simpa only [Function.comp_apply] using
        ((Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)).comp_injective
          (add_left_injective 4)).mul_left ((8 / 3 : ℝ) * (Real.log 2) ^ (-2 : ℝ))))
  filter_upwards [ae_eventually_notMem (by
    simpa only [show (fun j ↦ ENNReal.ofReal (μ.real (E j))) = fun j ↦ μ (E j) from
      funext fun j ↦ ofReal_measureReal] using h_sum_E.tsum_ofReal_ne_top)] with ω hω
  obtain ⟨J₁, hJ₁⟩ := eventually_atTop.mp hω
  refine eventually_atTop.mpr ⟨N (max 5 J₁) + 1, fun n hn ↦ ?_⟩
  have hex : ∃ j : ℕ, n ≤ N j := by
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hN_top.eventually_ge_atTop n); exact ⟨j, hj j le_rfl⟩
  classical
  let j : ℕ := Nat.find hex
  have hj_spec : n ≤ N j := Nat.find_spec hex
  have hj_gt : max 5 J₁ < j := by
    by_contra hle; exact absurd (hj_spec.trans (hN_mono (not_lt.mp hle))) (by omega)
  have hj5 : 5 ≤ j := (le_max_left 5 J₁).trans hj_gt.le
  have hj_pred_lt : N (j - 1) < n := lt_of_not_ge (Nat.find_min hex (show j - 1 < j by omega))
  have h_not_in := hJ₁ j ((le_max_right 5 J₁).trans hj_gt.le)
  simp only [E, Set.mem_ofPred_eq, not_exists, not_and, not_le] at h_not_in
  have hN_prev16 : 16 ≤ N (j - 1) := by
    simpa [N] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 4 ≤ j - 1)
  have hNj16 : 16 ≤ N j := hN_prev16.trans (hN_mono (by omega))
  have h_α_le : α j ≤ (1 / 2 : ℝ) * β j := by
    dsimp only [α, β]; rw [hη_le, Real.sqrt_mul (Nat.cast_nonneg _)]
    nlinarith [Real.one_le_sqrt.mpr (one_lt_log_log_of_sixteen_le hNj16).le,
      mul_nonneg hc.le (Real.sqrt_nonneg (N j : ℝ))]
  have hNj_eq : N j = 2 * N (j - 1) := by
    simp only [N]; rw [← pow_succ', Nat.sub_add_cancel (by omega)]
  have h_sqrt_le := sqrt_mul_log_log_le_two_mul hNj16 (hN_prev16.trans hj_pred_lt.le) (by omega)
    ((show N j ≤ N (j - 1) ^ 2 by
      simp only [N, ← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) (by omega)).trans
      (Nat.pow_le_pow_left hj_pred_lt.le 2))
  have hβ_le : β j ≤ 2 * c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    (mul_le_mul_of_nonneg_left h_sqrt_le hc.le).trans_eq (by ring)
  linarith [(h_not_in n hj_spec).le, h_α_le, hβ_le]

private lemma ae_eventually_max_from_ae_eventually_range {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {S : ℕ → Ω → ℝ} {A : ℝ} (hA : 0 < A)
    (h_range : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |S n ω| ≤ A * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n,
      |S k ω| ≤ A * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  filter_upwards [h_range] with ω hω
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (hω.and (eventually_ge_atTop 16))
  have h16 : 16 ≤ N₀ := (hN₀ N₀ le_rfl).2
  let M₀ : ℝ := (Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr (by omega)⟩ (fun k ↦ |S k ω|)
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp <| (eventually_ge_atTop N₀).and
    ((lilScale_tendsto_atTop.const_mul_atTop hA).eventually_ge_atTop M₀)
  refine (eventually_atTop.mpr ⟨N₁, fun n hn k hkn ↦ ?_⟩)
  rw [← lilScale_eq (h16.trans (hN₁ n hn).1)]
  by_cases hk : k < N₀
  · exact (Finset.le_sup' (fun j ↦ |S j ω|) (Finset.mem_range.mpr hk)).trans (hN₁ n hn).2
  · have hk_ge := not_lt.mp hk
    exact (by simpa only [lilScale_eq (h16.trans hk_ge)] using (hN₀ k hk_ge).1 :
      |S k ω| ≤ A * lilScale k).trans (mul_le_mul_of_nonneg_left (lilScale_mono hkn) hA.le)

end TruncationAndDyadic

/-! ### 3. Hartman–Wintner upper law of the iterated logarithm -/

namespace iIndepFun

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

private lemma ae_eq_zero_of_integral_sq_eq_zero {X : ℕ → Ω → ℝ}
    (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hσ0 : Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) = 0) :
    ∀ᵐ ω ∂μ, ∀ k, X k ω = 0 :=
  ae_all_iff.mpr fun k ↦ (hident k).symm.ae_snd (p := fun x : ℝ ↦ x = 0) measurableSet_eq
    (((integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _) hL2.integrable_sq).1
      (le_antisymm (Real.sqrt_eq_zero'.mp hσ0) (integral_nonneg fun _ ↦ sq_nonneg _))).mono
      fun _ h ↦ sq_eq_zero_iff.mp h)

private lemma integral_sub_sq_le_integral_sq [IsProbabilityMeasure μ] {f : Ω → ℝ}
    (hf : Integrable f μ) (hf2 : Integrable (fun ω ↦ f ω ^ 2) μ) :
    ∫ ω, (f ω - ∫ ω', f ω' ∂μ) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ := by
  let m : ℝ := ∫ ω', f ω' ∂μ
  have h_sub : Integrable (fun ω ↦ f ω ^ 2 - 2 * m * f ω) μ := hf2.sub (hf.const_mul (2 * m))
  have h_int : ∫ ω, (f ω ^ 2 - 2 * m * f ω + m ^ 2) ∂μ =
      (∫ ω, f ω ^ 2 ∂μ) - 2 * m * m + m ^ 2 := by
    rw [integral_add h_sub (integrable_const _), integral_sub hf2 (hf.const_mul (2 * m)),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  change ∫ ω, (f ω - m) ^ 2 ∂μ ≤ ∫ ω, f ω ^ 2 ∂μ
  rw [(by ext ω; ring : (fun ω ↦ (f ω - m) ^ 2) = fun ω ↦ f ω ^ 2 - 2 * m * f ω + m ^ 2), h_int]
  linarith [sq_nonneg m]

private lemma memLp_truncCore_top [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) {M : ℝ} (hM : 0 ≤ M) :
    MemLp (fun ω ↦ truncCore M (Y ω)) ⊤ μ :=
  MemLp.of_bound ((measurable_truncCore M).comp_aemeasurable hY).aestronglyMeasurable M
    (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using abs_truncCore_le hM (Y ω))

private lemma memLp_truncSlice_top [IsProbabilityMeasure μ] {Y : Ω → ℝ}
    (hY : AEMeasurable Y μ) (M : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (K₀ k : ℕ) :
    MemLp (fun ω ↦ truncSlice M δ K₀ k (Y ω)) ⊤ μ :=
  MemLp.of_bound
    ((measurable_truncSlice M δ K₀ k).comp_aemeasurable hY).aestronglyMeasurable (truncLvl δ k)
    (ae_of_all _ fun ω ↦ by
      simpa only [Real.norm_eq_abs] using abs_truncSlice_le hδ M K₀ k (Y ω))

private lemma ae_eventually_U_bound {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) {σ ε : ℝ} (hσ_nn : 0 ≤ σ)
    (hσ_sq : ∫ ω', X 0 ω' ^ 2 ∂μ = σ ^ 2) (hε : 0 < ε) (M : ℕ) (hM_pos : 0 < (M : ℝ)) :
    let mU : ℝ := ∫ ω, truncCore (M : ℝ) (X 0 ω) ∂μ
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, (truncCore (M : ℝ) (X i ω) - mU)| ≤
        Real.sqrt 2 * σ * (1 + ε / 3) * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let mU : ℝ := ∫ ω, truncCore (M : ℝ) (X 0 ω) ∂μ
  let U : ℕ → Ω → ℝ := fun k ω ↦ truncCore (M : ℝ) (X k ω) - mU
  have hU_int_g : ∀ k, Integrable (fun ω ↦ truncCore (M : ℝ) (X k ω)) μ := fun k ↦
    (memLp_truncCore_top (hident k).aemeasurable_fst hM_pos.le).integrable le_top
  have hmU_bd : |mU| ≤ (M : ℝ) :=
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      ((integral_mono (hU_int_g 0).abs (integrable_const _)
        fun _ ↦ abs_truncCore_le hM_pos.le _).trans_eq (by simp))
  have hU_mean : ∀ k, ∫ ω, U k ω ∂μ = 0 := fun k ↦ by
    rw [integral_sub (hU_int_g k) (integrable_const mU),
      show ∫ ω, truncCore (M : ℝ) (X k ω) ∂μ = mU from
        ((hident k).comp (measurable_truncCore _)).integral_eq,
      integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
  have hU_var : ∀ k, ∫ ω, U k ω ^ 2 ∂μ ≤ σ ^ 2 := fun k ↦ by
    rw [(by simpa only [U, Function.comp_apply] using
      (((hident k).comp ((measurable_truncCore _).sub_const mU)).pow (n := 2)).integral_eq :
      ∫ ω, U k ω ^ 2 ∂μ = ∫ ω, (truncCore (M : ℝ) (X 0 ω) - mU) ^ 2 ∂μ)]
    have hg0_sq_int := ((memLp_truncCore_top hL2.aestronglyMeasurable.aemeasurable
      hM_pos.le).mono_exponent le_top).integrable_sq
    exact (integral_sub_sq_le_integral_sq (hU_int_g 0) hg0_sq_int).trans
      ((integral_mono hg0_sq_int hL2.integrable_sq fun ω ↦ by
        dsimp only [truncCore]; split_ifs <;> simp [sq_nonneg]).trans hσ_sq.le)
  have hU_bd : ∀ k, ∀ᵐ ω ∂μ, |U k ω| ≤ 2 * (M : ℝ) := fun k ↦ ae_of_all _ fun ω ↦
    (abs_sub _ _).trans (by linarith [abs_truncCore_le hM_pos.le (X k ω), hmU_bd])
  simpa only [Function.comp_apply] using
    (hind.comp (fun _ x ↦ truncCore (M : ℝ) x - mU)
      fun _ ↦ (measurable_truncCore _).sub_const mU)
      |>.ae_eventually_abs_sum_range_le_of_abs_le
        (fun k ↦ ((measurable_truncCore _).sub_const mU).comp_aemeasurable
          (hident k).aemeasurable_fst)
        hU_mean hU_bd hU_var hσ_nn (by positivity : 0 < ε / 3)

private lemma ae_eventually_V_bound {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) {c η δ : ℝ} (hc : 0 < c) (hη_pos : 0 < η) (hδ_pos : 0 < δ)
    (hη_le : η = c / 4) (hδ_le : δ = c / 4) (M K₀ : ℕ)
    (hM_tail : ∫ ω, (if (M : ℝ) < |X 0 ω| then X 0 ω ^ 2 else 0) ∂μ ≤ η ^ 2) :
    let mV : ℕ → ℝ := fun k ↦ ∫ ω, truncSlice (M : ℝ) δ K₀ k (X 0 ω) ∂μ
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, (if K₀ ≤ i then truncSlice (M : ℝ) δ K₀ i (X i ω) - mV i else 0)| ≤
        3 * c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let mV : ℕ → ℝ := fun k ↦ ∫ ω, truncSlice (M : ℝ) δ K₀ k (X 0 ω) ∂μ
  let g : ℕ → ℝ → ℝ := fun k x ↦ if K₀ ≤ k then truncSlice (M : ℝ) δ K₀ k x - mV k else 0
  let V : ℕ → Ω → ℝ := fun k ω ↦ g k (X k ω)
  have hm_g : ∀ k, Measurable (g k) := fun k ↦ by
    by_cases hk : K₀ ≤ k
    · simpa only [g, hk, ↓reduceIte] using (measurable_truncSlice _ _ _ k).sub_const (mV k)
    · simpa only [g, hk, ↓reduceIte] using measurable_const
  have hV_int_g : ∀ k, Integrable (fun ω ↦ truncSlice (M : ℝ) δ K₀ k (X k ω)) μ := fun k ↦
    (memLp_truncSlice_top (hident k).aemeasurable_fst (M : ℝ) hδ_pos.le K₀ k).integrable le_top
  have hV0_int : ∀ k, Integrable (fun ω ↦ truncSlice (M : ℝ) δ K₀ k (X 0 ω)) μ := fun k ↦
    (memLp_truncSlice_top (hident 0).aemeasurable_fst (M : ℝ) hδ_pos.le K₀ k).integrable le_top
  have hmV_bd : ∀ k, |mV k| ≤ truncLvl δ k := fun k ↦
    ((Real.norm_eq_abs _).symm.trans_le (norm_integral_le_integral_norm _)).trans
      ((integral_mono (hV0_int k).abs (integrable_const _)
        fun _ ↦ abs_truncSlice_le hδ_pos.le _ _ k _).trans_eq (by simp))
  have hV_var : ∀ k, ∫ ω, V k ω ^ 2 ∂μ ≤ η ^ 2 := fun k ↦ by
    by_cases hk : K₀ ≤ k
    · rw [(by simpa only [V, g, hk, ↓reduceIte, Function.comp_apply] using
        (((hident k).comp
          ((measurable_truncSlice _ _ _ k).sub_const (mV k))).pow (n := 2)).integral_eq :
        ∫ ω, V k ω ^ 2 ∂μ = ∫ ω, (truncSlice (M : ℝ) δ K₀ k (X 0 ω) - mV k) ^ 2 ∂μ)]
      have hgk_sq_int := ((memLp_truncSlice_top hL2.aestronglyMeasurable.aemeasurable
        (M : ℝ) hδ_pos.le K₀ k).mono_exponent le_top).integrable_sq
      exact (integral_sub_sq_le_integral_sq (hV0_int k) hgk_sq_int).trans
        ((integral_mono hgk_sq_int (integrable_if_lt_abs_sq hL2 (M : ℝ)) fun ω ↦ by
          dsimp only [truncSlice]; split_ifs with h₁ h₂
          exacts [le_rfl, absurd h₁.2.1 h₂, (zero_pow two_ne_zero).trans_le (sq_nonneg _),
            (zero_pow two_ne_zero).le]).trans hM_tail)
    · simp [V, g, hk, sq_nonneg]
  simpa only [V, g, Function.comp_apply] using ae_eventually_dyadic_V_bound
    (hind.comp g hm_g) (fun k ↦ (hm_g k).comp_aemeasurable (hident k).aemeasurable_fst)
    (fun k ↦ by
      by_cases hk : K₀ ≤ k
      · simp only [g, hk, ↓reduceIte, Function.comp_apply]
        rw [integral_sub (hV_int_g k) (integrable_const (mV k)),
          show ∫ ω, truncSlice (M : ℝ) δ K₀ k (X k ω) ∂μ = mV k from
            ((hident k).comp (measurable_truncSlice _ _ _ k)).integral_eq,
          integral_const, probReal_univ, smul_eq_mul, one_mul, sub_self]
      · simp [g, hk])
    hc hη_pos hδ_pos hη_le hδ_le hV_var fun k ω ↦ by
      by_cases hk : K₀ ≤ k
      · simp only [g, hk, ↓reduceIte, Function.comp_apply]
        exact (abs_sub _ _).trans ((add_le_add (abs_truncSlice_le hδ_pos.le _ _ k (X k ω))
          (hmV_bd k)).trans_eq (two_mul _).symm)
      · simp [g, hk, mul_nonneg zero_le_two (truncLvl_nonneg hδ_pos.le k)]

/-- **Hartman–Wintner upper law of the iterated logarithm**: if `(X k)` are mutually independent,
identically distributed, centered real random variables with `X 0 ∈ L²(μ)`, then for every
`ε > 0`, almost surely eventually
`|∑ i ∈ Finset.range n, X i ω| ≤ (1 + ε) * √2 * √(∫ ω', X 0 ω' ^ 2 ∂μ) * √(n * log (log n))`. -/
private theorem ae_eventually_abs_sum_range_le_of_memLp_two {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤
        (1 + ε) * Real.sqrt 2 * Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  have : IsProbabilityMeasure μ := hind.isProbabilityMeasure
  let σ : ℝ := Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ)
  have hσ_nn : 0 ≤ σ := Real.sqrt_nonneg _
  by_cases hσ0 : σ = 0
  · filter_upwards [ae_eq_zero_of_integral_sq_eq_zero hident hL2 hσ0] with ω hω
    exact Eventually.of_forall fun n ↦ by
      simp [Finset.sum_eq_zero fun i _ ↦ hω i, show Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) = 0 from hσ0]
  have hσ_pos : 0 < σ := lt_of_le_of_ne hσ_nn (Ne.symm hσ0)
  have hσ_sq : ∫ ω', X 0 ω' ^ 2 ∂μ = σ ^ 2 :=
    (Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)).symm
  let c : ℝ := ((ε / 3) * Real.sqrt 2 * σ) / 4
  have hc_pos : 0 < c := by positivity
  let δ : ℝ := c / 4
  have hδ_pos : 0 < δ := by positivity
  obtain ⟨M, hM⟩ := eventually_atTop.mp
    (((tendsto_integral_if_lt_abs_sq_zero hL2 tendsto_natCast_atTop_atTop).eventually
      (Iic_mem_nhds (by positivity : 0 < δ ^ 2))).and (eventually_ge_atTop 1))
  obtain ⟨hM_tail, hM_ge1⟩ := hM M le_rfl
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp
    (((truncLvl_tendsto_atTop hδ_pos).eventually_ge_atTop (M : ℝ)).and (eventually_ge_atTop 16))
  have hK₀_16 : 16 ≤ K₀ := (hK₀ K₀ le_rfl).2
  let mU : ℝ := ∫ ω, truncCore (M : ℝ) (X 0 ω) ∂μ
  let U : ℕ → Ω → ℝ := fun k ω ↦ truncCore (M : ℝ) (X k ω) - mU
  let mV : ℕ → ℝ := fun k ↦ ∫ ω, truncSlice (M : ℝ) δ K₀ k (X 0 ω) ∂μ
  let V : ℕ → Ω → ℝ := fun k ω ↦ if K₀ ≤ k then truncSlice (M : ℝ) δ K₀ k (X k ω) - mV k else 0
  let T : ℕ → Ω → ℝ := fun k ω ↦ truncTail δ K₀ k (X k ω)
  let bias : ℕ → ℝ := fun k ↦
    if K₀ ≤ k then ∫ ω, (if truncLvl δ k < |X 0 ω| then X 0 ω else 0) ∂μ else 0
  have h_pt_split : ∀ k ≥ K₀, ∀ x : ℝ,
      truncCore (M : ℝ) x + truncSlice (M : ℝ) δ K₀ k x + truncTail δ K₀ k x = x :=
    fun k hk x ↦ by
      dsimp only [truncCore, truncSlice, truncTail]
      by_cases hM_le : |x| ≤ (M : ℝ)
      · have h1 : ¬ ((M : ℝ) < |x| ∧ |x| ≤ truncLvl δ k) := fun h ↦ by linarith [h.1]
        have h2 : ¬ (K₀ ≤ k ∧ truncLvl δ k < |x|) := fun h ↦ by linarith [h.2, (hK₀ k hk).1]
        simp [hM_le, h1, h2]
      · have hM_lt : (M : ℝ) < |x| := lt_of_not_ge hM_le
        by_cases hτ_le : |x| ≤ truncLvl δ k
        · simp [hM_le, hk, hM_lt, hτ_le]
        · simp [hM_le, hk, hM_lt, hτ_le, lt_of_not_ge hτ_le]
  have h_decomp : ∀ i ω,
      X i ω = U i ω + V i ω + T i ω - bias i + (if i < K₀ then X i ω - U i ω else 0) := by
    intro i ω; by_cases hi : K₀ ≤ i
    · have hint_gU :=
        (memLp_truncCore_top hL2.aestronglyMeasurable.aemeasurable hM_pos.le).integrable le_top
      have hint_gV0 := (memLp_truncSlice_top hL2.aestronglyMeasurable.aemeasurable
        (M : ℝ) hδ_pos.le K₀ i).integrable le_top
      have hint_gT : Integrable (fun ω' ↦ truncTail δ K₀ i (X 0 ω')) μ :=
        (hL2.integrable one_le_two).mono
          ((measurable_truncTail _ _ i).comp_aemeasurable
            hL2.aestronglyMeasurable.aemeasurable).aestronglyMeasurable
          (ae_of_all _ fun ω' ↦ by simp only [Real.norm_eq_abs, truncTail]; split_ifs <;> simp)
      have h_int_sum : mU + mV i + bias i = 0 := by
        have h1 := integral_add hint_gU hint_gV0
        have h2 := integral_add (hint_gU.add hint_gV0) hint_gT
        simp only [Pi.add_apply] at h1 h2
        rw [(by simp only [bias, truncTail, hi, ↓reduceIte, true_and] :
          bias i = ∫ ω', truncTail δ K₀ i (X 0 ω') ∂μ), ← h1, ← h2]
        exact (by congr 1; ext ω'; exact h_pt_split i hi (X 0 ω') :
          ∫ ω', (truncCore (M : ℝ) (X 0 ω') + truncSlice (M : ℝ) δ K₀ i (X 0 ω') +
            truncTail δ K₀ i (X 0 ω')) ∂μ = ∫ ω', X 0 ω' ∂μ).trans hmean
      dsimp only [U, V, T]; simp only [hi, ↓reduceIte, not_lt.mpr hi]
      linarith [h_pt_split i hi (X i ω), h_int_sum]
    · simp only [V, T, bias, truncTail, hi, ↓reduceIte, false_and, lt_of_not_ge hi]; ring
  filter_upwards [ae_eventually_U_bound hind hident hL2 hσ_nn hσ_sq hε M hM_pos,
    ae_eventually_V_bound hind hident hL2 hc_pos hδ_pos hδ_pos rfl rfl M K₀ hM_tail,
    ae_eventually_tail_sum_div_lilScale_zero hident hL2 hδ_pos K₀ hK₀_16] with ω hUω hVω hTω
  have h_ev_of_div : ∀ {f : ℕ → ℝ},
      Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, |f i|) /
        Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) →
      ∀ᶠ n : ℕ in atTop, |∑ i ∈ Finset.range n, f i| ≤
        (ε / 24) * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
    fun hlim ↦ by
      filter_upwards [eventually_ge_atTop 16, hlim.eventually
        (Iio_mem_nhds (by positivity : 0 < (ε / 24) * Real.sqrt 2 * σ))] with n hn16 hlt
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((div_lt_iff₀ (by rw [← lilScale_eq hn16]; exact lilScale_pos n)).mp hlt).le
  have hT_lim : Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, |T i ω|) /
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ)))) atTop (𝓝 0) :=
    hTω.congr fun n ↦ by
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp only [T, truncTail]; split_ifs <;> simp
  let P₀ : ℝ := |∑ i ∈ Finset.range K₀, (X i ω - U i ω)|
  have hP₀_ev : ∀ᶠ n : ℕ in atTop,
      |∑ i ∈ Finset.range n, (if i < K₀ then X i ω - U i ω else 0)| ≤
        (ε / 12) * Real.sqrt 2 * σ * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    have hlim_P : Tendsto (fun n : ℕ ↦ ((ε / 12) * Real.sqrt 2 * σ) * lilScale n) atTop atTop :=
      lilScale_tendsto_atTop.const_mul_atTop (by positivity)
    filter_upwards [eventually_ge_atTop (max K₀ 16), hlim_P.eventually_ge_atTop P₀] with n hn hge
    have h_sum_eq : ∑ i ∈ Finset.range n, (if i < K₀ then X i ω - U i ω else 0) =
        ∑ i ∈ Finset.range K₀, (X i ω - U i ω) := by
      rw [← Finset.sum_filter]; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_range]; have := (le_max_left K₀ 16).trans hn; omega
    rw [h_sum_eq]; rwa [lilScale_eq ((le_max_right K₀ 16).trans hn)] at hge
  filter_upwards [hUω, hVω, h_ev_of_div hT_lim,
    h_ev_of_div (tendsto_bias_sum_div_zero hL2 hδ_pos K₀ hK₀_16), hP₀_ev] with
    n hU_n hV_n hT_n hbias_n hP_n
  rw [Finset.sum_congr rfl fun i _ ↦ h_decomp i ω]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [show 3 * c = (ε / 4) * Real.sqrt 2 * σ by dsimp only [c]; ring] at hV_n
  have h_tri : |(∑ i ∈ Finset.range n, U i ω) + (∑ i ∈ Finset.range n, V i ω) +
      (∑ i ∈ Finset.range n, T i ω) - (∑ i ∈ Finset.range n, bias i) +
      ∑ i ∈ Finset.range n, (if i < K₀ then X i ω - U i ω else 0)| ≤
      |∑ i ∈ Finset.range n, U i ω| + |∑ i ∈ Finset.range n, V i ω| +
      |∑ i ∈ Finset.range n, T i ω| + |∑ i ∈ Finset.range n, bias i| +
      |∑ i ∈ Finset.range n, (if i < K₀ then X i ω - U i ω else 0)| := by
    linarith [abs_add_le ((∑ i ∈ Finset.range n, U i ω) + (∑ i ∈ Finset.range n, V i ω) +
      (∑ i ∈ Finset.range n, T i ω) - (∑ i ∈ Finset.range n, bias i))
      (∑ i ∈ Finset.range n, (if i < K₀ then X i ω - U i ω else 0)),
      abs_sub ((∑ i ∈ Finset.range n, U i ω) + (∑ i ∈ Finset.range n, V i ω) +
        (∑ i ∈ Finset.range n, T i ω)) (∑ i ∈ Finset.range n, bias i),
      abs_add_le ((∑ i ∈ Finset.range n, U i ω) + (∑ i ∈ Finset.range n, V i ω))
        (∑ i ∈ Finset.range n, T i ω),
      abs_add_le (∑ i ∈ Finset.range n, U i ω) (∑ i ∈ Finset.range n, V i ω)]
  have h_coeff : Real.sqrt 2 * σ * (1 + ε / 3) + (ε / 4) * Real.sqrt 2 * σ +
      (ε / 24) * Real.sqrt 2 * σ + (ε / 24) * Real.sqrt 2 * σ +
      (ε / 12) * Real.sqrt 2 * σ ≤ (1 + ε) * Real.sqrt 2 * σ :=
    (by ring : _ = (1 + 3 * ε / 4) * Real.sqrt 2 * σ).trans_le
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)) hσ_nn)
  nlinarith [Real.sqrt_nonneg ((n : ℝ) * Real.log (Real.log (n : ℝ)))]

/-- Existential form of the Hartman–Wintner upper LIL: there exists a deterministic constant
`C > 0` such that almost surely eventually
`|∑ i ∈ Finset.range n, X i ω| ≤ C * √(n * log (log n))`. -/
private theorem exists_ae_eventually_abs_sum_range_le_of_memLp_two {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  ⟨2 * Real.sqrt 2 * (Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) + 1), by positivity,
    (hind.ae_eventually_abs_sum_range_le_of_memLp_two hident hL2 hmean zero_lt_one).mono
      fun _ hω ↦ hω.mono fun _ hn ↦ hn.trans
        (mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) (Real.sqrt_nonneg _))⟩

/-- **Maximal partial-sum Hartman–Wintner upper LIL**: for every `ε > 0`, almost surely eventually
for all `k ≤ n`, `|∑ i ∈ Finset.range k, X i ω| ≤ (1 + ε) * √2 * σ * √(n * log (log n))`. -/
theorem ae_eventually_max_abs_sum_Icc_le_of_memLp_two {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n,
      |∑ i ∈ Finset.range k, X i ω| ≤
        (1 + ε) * Real.sqrt 2 * Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) *
          Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let σ : ℝ := Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ)
  by_cases hσ0 : σ = 0
  · filter_upwards [ae_eq_zero_of_integral_sq_eq_zero hident hL2 hσ0] with ω hω
    exact Eventually.of_forall fun n k _ ↦ by
      simp [Finset.sum_eq_zero fun i _ ↦ hω i, show Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) = 0 from hσ0]
  exact ae_eventually_max_from_ae_eventually_range
    (mul_pos (mul_pos (by linarith) (Real.sqrt_pos.mpr zero_lt_two))
      (lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hσ0)))
    (hind.ae_eventually_abs_sum_range_le_of_memLp_two hident hL2 hmean hε)

/-- Existential deterministic-constant maximal partial-sum Hartman–Wintner upper LIL. -/
theorem exists_ae_eventually_max_abs_sum_le_of_memLp_two {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∃ C > 0, ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ∀ k ≤ n,
      |∑ i ∈ Finset.range k, X i ω| ≤ C * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) :=
  ⟨2 * Real.sqrt 2 * (Real.sqrt (∫ ω', X 0 ω' ^ 2 ∂μ) + 1), by positivity,
    (hind.ae_eventually_max_abs_sum_Icc_le_of_memLp_two hident hL2 hmean zero_lt_one).mono
      fun _ hω ↦ hω.mono fun _ hn _ hkn ↦ (hn _ hkn).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg 2]) (Real.sqrt_nonneg _))⟩

/-- General vanishing-ratio corollary of the Hartman–Wintner upper LIL: if `(a n)` is eventually
positive and `√(n * log (log n)) / a n → 0`, then `(∑ i ∈ Finset.range n, X i ω) / a n → 0`
almost surely. -/
theorem ae_tendsto_sum_range_div_mul_sqrt_log_log_zero {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) {a : ℕ → ℝ}
    (ha_pos : ∀ᶠ n in atTop, 0 < a n)
    (ha_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / a n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / a n) atTop (𝓝 0) := by
  obtain ⟨C, _, hae⟩ := hind.exists_ae_eventually_abs_sum_range_le_of_memLp_two hident hL2 hmean
  filter_upwards [hae] with ω hω
  have hC_lim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / a n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha_lim.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC_lim)
  filter_upwards [hω, ha_pos] with n hn hpos
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right hn hpos.le).trans_eq (mul_div_assoc _ _ _)

/-- Maximal partial-sum vanishing-ratio corollary of the Hartman–Wintner upper LIL: if `(a n)`
is eventually positive and `√(n * log (log n)) / a n → 0`, then
`max_{k ≤ n} |∑ i ∈ Finset.range k, X i ω| / a n → 0` almost surely. -/
theorem ae_tendsto_max_abs_sum_div_zero {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) {a : ℕ → ℝ}
    (ha_pos : ∀ᶠ n in atTop, 0 < a n)
    (ha_lim : Tendsto (fun n : ℕ ↦
      Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / a n) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦
      ((Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
        (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)) / a n) atTop (𝓝 0) := by
  obtain ⟨C, _, hae⟩ := hind.exists_ae_eventually_max_abs_sum_le_of_memLp_two hident hL2 hmean
  filter_upwards [hae] with ω hω
  have hC_lim : Tendsto (fun n : ℕ ↦
      C * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / a n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using ha_lim.const_mul C
  refine tendsto_zero_iff_norm_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC_lim)
  filter_upwards [hω, ha_pos] with n hn hpos
  have hsup_nn : 0 ≤ (Finset.range (n + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos n)⟩
      (fun k ↦ |∑ i ∈ Finset.range k, X i ω|) :=
    (abs_nonneg _).trans <| Finset.le_sup' (fun k ↦ |∑ i ∈ Finset.range k, X i ω|)
      (Finset.mem_range.mpr (Nat.succ_pos n))
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hsup_nn, abs_of_pos hpos]
  exact (div_le_div_of_nonneg_right ((Finset.sup'_le_iff _ _).mpr fun k hk ↦
    hn k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) hpos.le).trans_eq (mul_div_assoc _ _ _)

/-- Centered `L²` strong law of large numbers deduced from the Hartman–Wintner upper LIL:
`(∑ i ∈ Finset.range n, X i ω) / (n : ℝ) → 0` almost surely. -/
theorem ae_tendsto_sum_range_div_atTop_of_memLp_two {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X μ) (hident : ∀ k, IdentDistrib (X k) (X 0) μ μ)
    (hL2 : MemLp (X 0) 2 μ) (hmean : ∫ ω, X 0 ω ∂μ = 0) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ (∑ i ∈ Finset.range n, X i ω) / (n : ℝ)) atTop (𝓝 0) :=
  hind.ae_tendsto_sum_range_div_mul_sqrt_log_log_zero hident hL2 hmean
    ((eventually_ge_atTop 1).mono fun _ hn ↦ Nat.cast_pos.mpr hn)
    tendsto_sqrt_mul_log_log_div_atTop

end iIndepFun

/-! ### 4. Nontrivial unbounded Laplace witness and sharpness counterexamples -/

section Witnesses

private lemma laplace_product_eval_memLp_two_and_moments :
    let ν : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
    let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
    let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    IsProbabilityMeasure P ∧ iIndepFun X P ∧ (∀ k, Measurable (X k)) ∧
      (∀ k, IdentDistrib (X k) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
      (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, X 0 ω ^ 2 ∂P = 2) ∧
      ∀ {x : ℝ}, 0 ≤ x → P.real {ω : ℕ → ℝ | x < ω 0} = Real.exp (-x) / 2 := by
  let ν : Measure ℝ := TauCeti.Probability.laplaceMeasure 0 1
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
  have : IsProbabilityMeasure ν :=
    TauCeti.Probability.isProbabilityMeasure_laplaceMeasure zero_lt_one 0
  have hev : ∀ k, MeasurePreserving (X k) P ν := fun k ↦ measurePreserving_eval_infinitePi _ k
  have hmX : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hmX k).aemeasurable, (hmX 0).aemeasurable, by rw [(hev k).map_eq, (hev 0).map_eq]⟩
  have hL2 : MemLp (X 0) 2 P := by
    refine (memLp_two_iff_integrable_sq (hmX 0).aestronglyMeasurable).mpr ?_
    change Integrable ((fun y : ℝ ↦ y ^ 2) ∘ X 0) P
    exact (hev 0).integrable_comp_of_integrable <| by
      simpa only [sub_zero, sq_abs] using
        TauCeti.Probability.integrable_pow_abs_sub_laplaceMeasure (b := 1) 0 2
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [← integral_map (f := fun x : ℝ ↦ x) (hmX 0).aemeasurable
        continuous_id.aestronglyMeasurable, (hev 0).map_eq]
    exact TauCeti.Probability.integral_id_laplaceMeasure zero_lt_one 0
  have hvar : ∫ ω, X 0 ω ^ 2 ∂P = 2 := by
    have hν_var :=
      TauCeti.Probability.integral_pow_abs_sub_laplaceMeasure (b := 1) zero_lt_one 0 2
    simp only [sub_zero, sq_abs, Nat.factorial_two, Nat.cast_ofNat, one_pow, mul_one] at hν_var
    rw [← integral_map (f := fun y : ℝ ↦ y ^ 2) (hmX 0).aemeasurable
        (continuous_pow 2).aestronglyMeasurable, (hev 0).map_eq, hν_var]
  refine ⟨inferInstance, hindX, hmX, hident, hL2, hmean, hvar, fun {x} hx ↦ ?_⟩
  change P.real ((X 0) ⁻¹' Ioi x) = Real.exp (-x) / 2
  rw [← map_measureReal_apply (hmX 0) measurableSet_Ioi, (hev 0).map_eq]
  simpa [ν, sub_zero, div_one] using
    TauCeti.Probability.measureReal_Ioi_laplaceMeasure (μ := 0) (b := 1) zero_lt_one hx

/-- **Positive `[Nontrivial]` unbounded `L²` LIL witness**: on the infinite product of the
standard symmetric Laplace law `laplaceMeasure 0 1` over `ℕ`, the coordinate sequence
`X i ω = ω i` is i.i.d., centered, in `L²` with `∫ (X 0)^2 = 2`, genuinely unbounded a.e., and
satisfies the sharp `(1 + ε) * 2 * √(n * log (log n))` upper LIL. -/
private theorem exists_nontrivial_hartman_wintner_lil_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ k, Measurable (X k)) ∧
        (∀ k, IdentDistrib (X k) (X 0) P P) ∧ MemLp (X 0) 2 P ∧
        (∫ ω, X 0 ω ∂P = 0) ∧ (∫ ω, X 0 ω ^ 2 ∂P = 2) ∧
        (∀ b : ℝ, ¬ ∀ᵐ ω ∂P, |X 0 ω| ≤ b) ∧
        ∀ ε > 0, ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            (1 + ε) * 2 * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  obtain ⟨hP, hindX, hmX, hident, hL2, hmean, hvar, htail⟩ :=
    laplace_product_eval_memLp_two_and_moments
  refine ⟨_, _, inferInstance, inferInstance, hP, hindX, hmX, hident, hL2, hmean, hvar,
    fun b hbd ↦ ?_, fun ε hε ↦ ?_⟩
  · have h_pos := htail (le_max_right b 0)
    have h_null : (Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1)
        {ω : ℕ → ℝ | max b 0 < ω 0} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hbd)
      exact fun ω hω hle ↦
        not_lt_of_ge hle ((le_max_left b 0).trans_lt (hω.trans_le (le_abs_self _)))
    rw [measureReal_def, h_null, ENNReal.toReal_zero] at h_pos
    linarith [show 0 < Real.exp (-max b 0) / 2 by positivity]
  · filter_upwards [hindX.ae_eventually_abs_sum_range_le_of_memLp_two hident hL2 hmean hε]
      with ω hω
    refine hω.mono fun n hn ↦ hn.trans_eq ?_
    rw [hvar, mul_assoc (1 + ε) (Real.sqrt 2) (Real.sqrt 2), Real.mul_self_sqrt zero_le_two]

/-- **Independence sharpness witness**: for the constant-copy Laplace sequence `X n ω = ω 0` on
`(ℕ → ℝ, (laplaceMeasure 0 1)^ℕ)`, every `X n` is measurable, unbounded, centered, in `L²`, and
identically distributed, yet `X` is not mutually independent and fails the LIL bound for every
`c : ℝ`. -/
theorem exists_nontrivial_hartman_wintner_lil_sharpness_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
        (∀ k, Measurable (X k)) ∧ (∀ k, IdentDistrib (X k) (X 0) P P) ∧
        MemLp (X 0) 2 P ∧ (∫ ω, X 0 ω ∂P = 0) ∧ ¬ iIndepFun X P ∧
        ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.laplaceMeasure 0 1
  let X : ℕ → (ℕ → ℝ) → ℝ := fun _ ω ↦ ω 0
  obtain ⟨hP, _, hm0, _, hL2, hmean, _, htail⟩ := laplace_product_eval_memLp_two_and_moments
  have hmX : ∀ k, Measurable (X k) := fun _ ↦ hm0 0
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun _ ↦
    IdentDistrib.refl (hmX 0).aemeasurable
  have h_not_bound : ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
      |∑ i ∈ Finset.range n, X i ω| ≤ c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
    intro c hc
    have h_pos_set : P.real {ω : ℕ → ℝ | 1 < ω 0} = Real.exp (-1) / 2 := htail zero_le_one
    have h_ev : ∀ᶠ n : ℕ in atTop,
        c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) < (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1, (by simpa only [mul_zero] using
        tendsto_sqrt_mul_log_log_div_atTop.const_mul c :
        Tendsto (fun n : ℕ ↦ c * (Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) / (n : ℝ)))
          atTop (𝓝 0)).eventually (Iio_mem_nhds zero_lt_one)] with n hn1 hlt
      rwa [← mul_div_assoc, div_lt_iff₀ (Nat.cast_pos.mpr hn1), one_mul] at hlt
    have h_null : P {ω : ℕ → ℝ | 1 < ω 0} = 0 := by
      refine measure_mono_null ?_ (ae_iff.1 hc)
      intro ω hω hω_ev
      obtain ⟨n, hn_lt, hn_le⟩ := (h_ev.and hω_ev).exists
      have h_gt : (n : ℝ) ≤ |∑ _i ∈ Finset.range n, X 0 ω| :=
        (le_mul_of_one_le_right (Nat.cast_nonneg n)
          (le_trans (le_of_lt hω) (le_abs_self _))).trans_eq (by simp [X, abs_mul])
      simp only [X] at hn_le; linarith
    rw [measureReal_def, h_null, ENNReal.toReal_zero] at h_pos_set
    linarith [show 0 < Real.exp (-1) / 2 by positivity]
  exact ⟨P, X, inferInstance, inferInstance, hP, hmX, hident, hL2, hmean,
    fun hind ↦ h_not_bound ((1 + 1) * Real.sqrt 2 * Real.sqrt (∫ ω, X 0 ω ^ 2 ∂P))
      (hind.ae_eventually_abs_sum_range_le_of_memLp_two hident hL2 hmean zero_lt_one),
    h_not_bound⟩

/-- **Moment sharpness witness (`L²` necessity)**: there exists an i.i.d. centered `L¹` sequence
`(X k)` not in `L²(P)` such that for every `c : ℝ`, the LIL bound
`|∑ i ∈ Finset.range n, X i ω| ≤ c * √(n * log (log n))` fails almost surely. -/
theorem exists_nontrivial_hartman_wintner_lil_not_memLp_two_witness :
    ∃ (P : Measure (ℕ → ℝ)) (X : ℕ → (ℕ → ℝ) → ℝ),
      Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧ IsProbabilityMeasure P ∧
        iIndepFun X P ∧ (∀ k, Measurable (X k)) ∧
        (∀ k, IdentDistrib (X k) (X 0) P P) ∧ Integrable (X 0) P ∧
        (∫ ω, X 0 ω ∂P = 0) ∧ ¬ MemLp (X 0) 2 P ∧
        ∀ c : ℝ, ¬ ∀ᵐ ω ∂P, ∀ᶠ n in atTop,
          |∑ i ∈ Finset.range n, X i ω| ≤
            c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) := by
  let a : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ))
  have ha_pos : ∀ n, 0 < a n := fun n ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) _
  have ha_sum : Summable a :=
    (Real.summable_nat_rpow.mpr (by norm_num : -(5 / 2 : ℝ) < -1)).comp_injective
      (add_left_injective 1)
  let S : ℝ := ∑' n : ℕ, a n
  have hS_pos : 0 < S := (ha_pos 0).trans_le (ha_sum.le_tsum 0 fun _ _ ↦ (ha_pos _).le)
  let w : ℕ → ℝ := fun n ↦ a n / (2 * S)
  have hw_nn : ∀ n, 0 ≤ w n := fun n ↦ div_nonneg (ha_pos n).le (by positivity)
  have hw_sum : HasSum (fun n : ℕ ↦ 2 * w n) 1 := by
    rw [show (fun n : ℕ ↦ 2 * w n) = fun n ↦ a n / S from
      funext fun n ↦ by dsimp only [w]; field_simp]
    simpa [S, tsum_div_const, div_self hS_pos.ne'] using (ha_sum.div_const S).hasSum
  let μ_term : ℕ → Measure ℝ := fun n ↦
    ENNReal.ofReal (w n) • (Measure.dirac ((n + 1 : ℕ) : ℝ) + Measure.dirac (-((n + 1 : ℕ) : ℝ)))
  let ν : Measure ℝ := Measure.sum μ_term
  have hν_prob : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.sum_apply _ MeasurableSet.univ, μ_term, smul_apply, add_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, smul_eq_mul]
    rw [(by funext n; rw [show (1 + 1 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (hw_nn n), mul_comm] :
      (fun n ↦ ENNReal.ofReal (w n) * (1 + 1)) = fun n ↦ ENNReal.ofReal (2 * w n)),
      ← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ by linarith [hw_nn n]) hw_sum.summable,
      hw_sum.tsum_eq, ENNReal.ofReal_one]⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ν
  let X : ℕ → (ℕ → ℝ) → ℝ := fun k ω ↦ ω k
  have hmX : ∀ k, Measurable (X k) := fun k ↦ measurable_pi_apply k
  have hindX : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hev : ∀ k, MeasurePreserving (X k) P ν := fun k ↦ measurePreserving_eval_infinitePi _ k
  have hident : ∀ k, IdentDistrib (X k) (X 0) P P := fun k ↦
    ⟨(hmX k).aemeasurable, (hmX 0).aemeasurable, by rw [(hev k).map_eq, (hev 0).map_eq]⟩
  have h_dirac (n : ℕ) (f : ℝ → ℝ) :
      ∫ x : ℝ, f x ∂μ_term n = w n * (f ((n + 1 : ℕ) : ℝ) + f (-((n + 1 : ℕ) : ℝ))) := by
    simp only [μ_term, integral_smul_measure, ENNReal.toReal_ofReal (hw_nn n), smul_eq_mul]
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
  have hν_L1 : Integrable (fun x : ℝ ↦ x) ν := by
    refine integrable_sum_measure (fun n ↦ ((integrable_dirac (by simp)).add_measure
      (integrable_dirac (by simp))).smul_measure ENNReal.ofReal_ne_top) ?_
    rw [show (fun n : ℕ ↦ ∫ x : ℝ, ‖x‖ ∂μ_term n) =
        fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) / S from funext fun n ↦ by
      have hy_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      simp only [Real.norm_eq_abs, h_dirac n (fun x ↦ |x|), abs_neg, abs_of_nonneg hy_pos.le]
      exact (by dsimp only [w]; field_simp; ring :
        w n * (((n + 1 : ℕ) : ℝ) + ((n + 1 : ℕ) : ℝ)) = (a n * ((n + 1 : ℕ) : ℝ)) / S).trans
        (by congr 1; dsimp only [a]; rw [← Real.rpow_add_one hy_pos.ne']; norm_num)]
    exact ((Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).comp_injective
      (add_left_injective 1)).div_const S
  have hL1 : Integrable (X 0) P := (hev 0).integrable_comp_of_integrable hν_L1
  have hmean : ∫ ω, X 0 ω ∂P = 0 := by
    rw [← integral_map (f := fun x : ℝ ↦ x) (hmX 0).aemeasurable
        continuous_id.aestronglyMeasurable, (hev 0).map_eq, integral_sum_measure hν_L1]
    simp only [h_dirac _ (fun x ↦ x), add_neg_cancel, mul_zero, tsum_zero]
  have h_not_L2 : ¬ MemLp (X 0) 2 P := fun hmem ↦ by
    have h_summ : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / S) := by
      simpa only [show (fun n : ℕ ↦ ∫ x : ℝ, ‖x ^ 2‖ ∂μ_term n) =
          fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) / S from funext fun n ↦ by
        have hy_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
        simp only [Real.norm_eq_abs, abs_sq, h_dirac n (fun x ↦ x ^ 2), neg_sq]
        exact (by dsimp only [w]; field_simp; ring :
          w n * (((n + 1 : ℕ) : ℝ) ^ 2 + ((n + 1 : ℕ) : ℝ) ^ 2) =
            (a n * ((n + 1 : ℕ) : ℝ) ^ (2 : ℕ)) / S).trans (by
          congr 1; dsimp only [a]
          rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) 2, ← Real.rpow_add hy_pos]; norm_num)] using
        (((hev 0).integrable_comp
          (continuous_pow 2).aestronglyMeasurable).mp hmem.integrable_sq).summable_integral
    have h_summ' : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) :=
      (h_summ.mul_left S).congr fun n ↦ mul_div_cancel₀ _ hS_pos.ne'
    exact Real.not_summable_one_div_natCast <| (summable_nat_add_iff 1).mp <|
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ by
        rw [one_div, ← Real.rpow_neg_one ((n + 1 : ℕ) : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) (by norm_num)) h_summ'
  refine ⟨P, X, inferInstance, inferInstance, inferInstance, hindX, hmX, hident, hL1, hmean,
    h_not_L2, fun c hc ↦ ?_⟩
  let c' : ℝ := max c 0 + 1
  have hc'_pos : 0 < c' := by positivity
  have hc'1 : 1 ≤ c' := by dsimp only [c']; linarith [le_max_right c 0]
  have h_lt_meas (r : ℝ) : MeasurableSet {x : ℝ | r < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  let s : ℕ → Set (ℕ → ℝ) := fun n ↦ {ω : ℕ → ℝ | 3 * c' * lilScale n < |ω n|}
  have hs_meas : ∀ n, MeasurableSet (s n) := fun n ↦
    measurableSet_lt measurable_const (continuous_abs.measurable.comp (hmX n))
  have hs_ind : iIndepSet s P := (iIndepSet_iff_meas_biInter hs_meas).mpr fun T ↦
    hindX.measure_inter_preimage_eq_mul T fun _ _ ↦ h_lt_meas _
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp
    (((tendsto_rpow_log_log_div_rpow_atTop 3 zero_lt_one).eventually
      (Iic_mem_nhds zero_lt_one)).and (eventually_ge_atTop 16))
  let C₀ : ℝ := (2 ^ (-(7 / 2 : ℝ)) / S) * (4 * c') ^ (-(3 / 2 : ℝ))
  have hC₀_pos : 0 < C₀ := by positivity
  have h_tail_ge : ∀ n ≥ N₀, ENNReal.ofReal (C₀ / (n : ℝ)) ≤ P (s n) := fun n hn ↦ by
    obtain ⟨hll_div, hn16⟩ := hN₀ n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [(by rw [← (hev n).map_eq, Measure.map_apply (hmX n) (h_lt_meas _)]; rfl :
      P (s n) = ν {x : ℝ | 3 * c' * lilScale n < |x|})]
    let t : ℝ := 3 * c' * lilScale n
    let k : ℕ := Nat.floor t
    have ht_nn : 0 ≤ t := by positivity [lilScale_pos n]
    have h_ge_sum :
        (∑ m ∈ Finset.Icc k (2 * k), ENNReal.ofReal (w m)) ≤ ν {x : ℝ | t < |x|} := by
      simp only [ν, Measure.sum_apply _ (h_lt_meas t)]
      rw [Finset.sum_congr rfl fun m hm ↦ ((ite_eq_left_iff (y := 0)).mpr (absurd hm)).symm]
      refine (sum_le_tsum (Finset.Icc k (2 * k))).trans (tsum_le_tsum fun m ↦ ?_)
      split_ifs with hm
      · have hmem : ((m + 1 : ℕ) : ℝ) ∈ {x : ℝ | t < |x|} := by
          rw [Set.mem_ofPred_eq, abs_of_nonneg (Nat.cast_nonneg _)]
          exact (Nat.lt_floor_add_one t).trans_le
            (by exact_mod_cast Nat.succ_le_succ (Finset.mem_Icc.mp hm).1)
        simp only [μ_term, smul_apply, add_apply, Measure.dirac_apply' _ (h_lt_meas t),
          Set.indicator_apply, hmem, ↓reduceIte, Pi.one_apply, smul_eq_mul]
        exact le_mul_of_one_le_right bot_le (le_add_of_nonneg_right bot_le)
      · exact bot_le
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have h_term_ge : ∀ m ∈ Finset.Icc k (2 * k),
        (2 ^ (-(5 / 2 : ℝ)) / (2 * S)) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) ≤ w m := fun m hm ↦ by
      have hm2k : ((m + 1 : ℕ) : ℝ) ≤ 2 * ((k + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by have := (Finset.mem_Icc.mp hm).2; omega : m + 1 ≤ 2 * (k + 1))
      refine (by rw [Real.mul_rpow (by norm_num) hk1_pos.le]; ring :
        (2 ^ (-(5 / 2 : ℝ)) / (2 * S)) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) =
          (2 * ((k + 1 : ℕ) : ℝ)) ^ (-(5 / 2 : ℝ)) / (2 * S)).trans_le
        (div_le_div_of_nonneg_right ?_ (by positivity))
      dsimp only [a]; rw [Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.succ_pos m)) _)
        (Real.rpow_le_rpow (Nat.cast_nonneg _) hm2k (by norm_num))
    have h_prod_ge : (2 ^ (-(7 / 2 : ℝ)) / S) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ∑ m ∈ Finset.Icc k (2 * k), w m := by
      refine (show (2 ^ (-(7 / 2 : ℝ)) / S) * ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
          ∑ _m ∈ Finset.Icc k (2 * k),
            (2 ^ (-(5 / 2 : ℝ)) / (2 * S)) * ((k + 1 : ℕ) : ℝ) ^ (-(5 / 2 : ℝ)) by
        simp only [Finset.sum_const, show (Finset.Icc k (2 * k)).card = k + 1 by simp; omega,
          nsmul_eq_mul]
        rw [show (-(7 / 2 : ℝ)) = -(5 / 2 : ℝ) + (-1 : ℝ) by norm_num,
          Real.rpow_add zero_lt_two, Real.rpow_neg_one, ← div_eq_mul_inv,
          show (-(3 / 2 : ℝ)) = 1 + (-(5 / 2 : ℝ)) by norm_num,
          Real.rpow_add hk1_pos, Real.rpow_one]; ring).trans_le (Finset.sum_le_sum h_term_ge)
    have h_lil_ge1 : 1 ≤ lilScale n := (lilScale_eq hn16).symm ▸ Real.one_le_sqrt.mpr
      (by nlinarith [show (16 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn16,
        (one_lt_log_log_of_sixteen_le hn16).le])
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ 4 * c' * lilScale n := by
      have := Nat.floor_le ht_nn; push_cast; nlinarith
    have h_lil_rpow_le : (lilScale n) ^ (3 / 2 : ℝ) ≤ (n : ℝ) := by
      have hll3 : Real.log (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) := by
        simpa using (div_le_one hn_pos).mp (by simpa using hll_div)
      have h_nn : 0 ≤ (n : ℝ) * Real.log (Real.log (n : ℝ)) :=
        mul_nonneg hn_pos.le (log_log_pos_of_ge_sixteen (by exact_mod_cast hn16)).le
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (Nat.cast_nonneg n) ?_
      calc ((lilScale n) ^ (3 / 2 : ℝ)) ^ 4
          = (n : ℝ) ^ 3 * Real.log (Real.log (n : ℝ)) ^ 3 := by
              rw [lilScale_eq hn16, Real.sqrt_eq_rpow, ← Real.rpow_natCast _ 4,
                ← Real.rpow_mul h_nn, ← Real.rpow_mul h_nn,
                show (1 / 2 : ℝ) * (3 / 2 : ℝ) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                Real.rpow_natCast, mul_pow]
        _ ≤ (n : ℝ) ^ 3 * (n : ℝ) := mul_le_mul_of_nonneg_left hll3 (by positivity)
        _ = (n : ℝ) ^ 4 := by ring
    have h_inv_rpow :
        (4 * c') ^ (-(3 / 2 : ℝ)) / (n : ℝ) ≤ ((k + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [Real.rpow_neg (by positivity), Real.rpow_neg hk1_pos.le,
        show ((4 * c') ^ (3 / 2 : ℝ))⁻¹ / (n : ℝ) = ((4 * c') ^ (3 / 2 : ℝ) * (n : ℝ))⁻¹ by ring]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk1_pos _)
        ((Real.rpow_le_rpow hk1_pos.le hk1_le (by norm_num)).trans
          ((Real.mul_rpow (by positivity) (lilScale_pos n).le).le.trans
            (mul_le_mul_of_nonneg_left h_lil_rpow_le (by positivity))))
    refine (ENNReal.ofReal_le_ofReal
      ((show C₀ / (n : ℝ) = (2 ^ (-(7 / 2 : ℝ)) / S) * ((4 * c') ^ (-(3 / 2 : ℝ)) / (n : ℝ))
        by dsimp only [C₀]; ring).trans_le
        ((mul_le_mul_of_nonneg_left h_inv_rpow (by positivity)).trans h_prod_ge))).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hw_nn m]; exact h_ge_sum
  have hs_div : (∑' n : ℕ, P (s n)) = ∞ := by
    by_contra h_ne
    refine Real.not_summable_one_div_natCast ((summable_nat_add_iff N₀).mp
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        (((ENNReal.summable_toReal h_ne).comp_injective (add_left_injective N₀)).div_const C₀)))
    dsimp only [Function.comp_apply]
    have h_toReal := ENNReal.toReal_mono (measure_ne_top P _) (h_tail_ge (n + N₀) (by omega))
    rw [ENNReal.toReal_ofReal (by positivity)] at h_toReal
    exact (le_div_iff₀ hC₀_pos).mpr
      (by linarith [show C₀ / ((n + N₀ : ℕ) : ℝ) = (1 / ((n + N₀ : ℕ) : ℝ)) * C₀ by ring])
  have h_ae_freq : ∀ᵐ ω ∂P, ∃ᶠ n in atTop, 3 * c' * lilScale n < |ω n| := by
    rw [ae_iff, show {ω : ℕ → ℝ | ¬ ∃ᶠ n in atTop, 3 * c' * lilScale n < |ω n|} =
        (limsup s atTop)ᶜ by ext ω; simp [s, mem_limsup_iff_frequently_mem],
      measure_compl (MeasurableSet.measurableSet_limsup hs_meas) (measure_ne_top P _),
      measure_limsup_eq_one hs_meas hs_ind hs_div, measure_univ, tsub_self]
  have h_ae_false : ∀ᵐ _ω ∂P, False := by
    filter_upwards [hc, h_ae_freq] with ω hω_bd hω_freq
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω_bd.and (eventually_ge_atTop 16))
    obtain ⟨n, h_gt, hnN⟩ := (hω_freq.and_eventually (eventually_ge_atTop N)).exists
    have hn16 : 16 ≤ n := (hN N le_rfl).2.trans hnN
    have h_tri : |ω n| ≤ |∑ i ∈ Finset.range (n + 1), X i ω| + |∑ i ∈ Finset.range n, X i ω| :=
      (by rw [Finset.sum_range_succ, add_sub_cancel_left] :
        ω n = (∑ i ∈ Finset.range (n + 1), X i ω) - ∑ i ∈ Finset.range n, X i ω) ▸ abs_sub _ _
    have h_scale_cmp := sqrt_mul_log_log_le_two_mul (by omega : 16 ≤ n + 1) hn16
      (by omega) (by rw [sq]; nlinarith)
    rw [← lilScale_eq hn16, ← lilScale_eq (by omega : 16 ≤ n + 1)] at h_scale_cmp
    have hc_le : c ≤ c' := le_trans (le_max_left c 0) (by linarith)
    have h1 : c * Real.sqrt ((n : ℝ) * Real.log (Real.log (n : ℝ))) ≤ c' * lilScale n :=
      (lilScale_eq hn16) ▸ mul_le_mul_of_nonneg_right hc_le (lilScale_pos n).le
    have h2 : c * Real.sqrt (((n + 1 : ℕ) : ℝ) * Real.log (Real.log ((n + 1 : ℕ) : ℝ))) ≤
        2 * c' * lilScale n :=
      (lilScale_eq (by omega : 16 ≤ n + 1)) ▸
        ((mul_le_mul_of_nonneg_right hc_le (lilScale_pos (n + 1)).le).trans
          ((mul_le_mul_of_nonneg_left h_scale_cmp hc'_pos.le).trans_eq (by ring)))
    linarith [(hN n hnN).1, (hN (n + 1) (by omega)).1]
  exact absurd (by simpa using ae_iff.mp h_ae_false : P univ = 0) (by simp)

end Witnesses

end ProbabilityTheory
