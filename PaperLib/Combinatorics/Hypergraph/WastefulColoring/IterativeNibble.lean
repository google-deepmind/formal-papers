module

public import PaperLib.Combinatorics.Hypergraph.WastefulColoring.StepConcentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Integrating-Factor Wasteful Coloring Iteration and the Molloy–Reed Bound (`k ≥ 2`)

Executes the multi-step Molloy–Reed semi-random (wasteful coloring) iteration on linear `k`-uniform
hypergraphs (`k ≥ 2`) by combining `exists_wastefulColoring_step` (`StepConcentration`) with Reed's
local-lemma finishing theorem `exists_isListEdgeColoring_of_colorDegree_le` (`ReedLocalFinish`) and
greedy bounded-degree coloring (`EdgeColoring`):

1. **Exact integrating-factor identity and threshold parameters**:
   `integrating_factor_identity`, `stepErrCoeff`, `nibbleLogMin`, `nibbleDeltaMin`, and
   `molloyReedConst`, establishing exact cancellation of the first-order ratio drift so
   `(ℓ - D) / A ^ (k - 1)` only loses the concentration error at each step.
2. **Large-degree iterative wasteful coloring (`Δ ≥ nibbleDeltaMin k`)**:
   `isEdgeListColorable_of_nibbleDeltaMin_le`, proving by descent on the remaining step budget
   `T_max - t` (`T_max = ⌈16 * k * (log Δ) ^ 2⌉₊ + 1`) that every linear `k`-uniform hypergraph of
   maximum degree `Δ ≥ nibbleDeltaMin k` is `(Δ + ⌈8 * Δ ^ (1 - k⁻¹) * (log Δ) ^ 4⌉₊)`-edge-list
   colorable.
3. **Uniform `k ≥ 2` Molloy–Reed list-chromatic-index bound**:
   `listChromaticIndex_le_of_two_le`, combining the large-`Δ` iterative nibble with greedy list
   edge coloring for `2 ≤ Δ < nibbleDeltaMin k`.

## Main declarations

- `TauCeti.UniformHypergraph.integrating_factor_identity`,
  `TauCeti.UniformHypergraph.stepErrCoeff`,
  `TauCeti.UniformHypergraph.stepErrCoeff_def`,
  `TauCeti.UniformHypergraph.nibbleLogMin`,
  `TauCeti.UniformHypergraph.nibbleDeltaMin`,
  `TauCeti.UniformHypergraph.molloyReedConst`.
- `TauCeti.UniformHypergraph.isEdgeListColorable_of_nibbleDeltaMin_le`,
  `TauCeti.UniformHypergraph.listChromaticIndex_le_of_two_le`,
  `TauCeti.UniformHypergraph.molloyReedConst_nonneg`.

## References

* Anish Gupta, *A rate for the average vacancy of uniformly random matchings in linear
  hypergraphs*, arXiv:2609.26133 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### 1. Exact Integrating-Factor Identity and Explicit `k`-Dependent Thresholds -/

section ParametersAndAlgebra

/-- **Exact Integrating-Factor Identity**: because `(ℓ : ℝ) * nibbleForbidProb k ℓ D θ =
(D : ℝ) * nibbleColoredProb k ℓ D θ`, the expected surviving list-minus-degree gap scales by exact
factor `(1 - nibbleForbidProb k ℓ D θ) ^ (k - 1)` whenever `1 ≤ k`. -/
theorem integrating_factor_identity {k ℓ D : ℕ} (hk : 1 ≤ k) (θ : ℝ) :
    (ℓ : ℝ) * (1 - nibbleForbidProb k ℓ D θ) ^ k -
        (D : ℝ) * (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) =
      ((ℓ : ℝ) - (D : ℝ)) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) := by
  have hk_split : k - 1 + 1 = k := by omega
  have hpow : (1 - nibbleForbidProb k ℓ D θ) ^ k =
      (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) * (1 - nibbleForbidProb k ℓ D θ) := by
    rw [← pow_succ, hk_split]
  have hrel : (ℓ : ℝ) * nibbleForbidProb k ℓ D θ = (D : ℝ) * nibbleColoredProb k ℓ D θ := by
    rw [nibbleForbidProb_def, nibbleColoredProb_def]
    ring
  rw [hpow]
  calc (ℓ : ℝ) * ((1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) * (1 - nibbleForbidProb k ℓ D θ)) -
        (D : ℝ) * (1 - nibbleColoredProb k ℓ D θ) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1)
      = ((ℓ : ℝ) - (D : ℝ) -
          ((ℓ : ℝ) * nibbleForbidProb k ℓ D θ - (D : ℝ) * nibbleColoredProb k ℓ D θ)) *
          (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) := by ring
    _ = ((ℓ : ℝ) - (D : ℝ)) * (1 - nibbleForbidProb k ℓ D θ) ^ (k - 1) := by
        rw [hrel, sub_self, sub_zero]

/-- Per-step normalized error coefficient for uniformity `k`. -/
noncomputable def stepErrCoeff (k : ℕ) : ℝ :=
  4 * (2 ^ k : ℝ) * Real.sqrt (160 * nibbleConcConst k) + 2 * nibbleExpError k + 2

/-- Minimum `Real.log Δ` threshold ensuring small step intensity, polynomial domination of
`(log Δ) ^ 4` by `Δ ^ (1 / k)`, and sub-budget total concentration drift. -/
noncomputable def nibbleLogMin (k : ℕ) : ℝ :=
  max (31250 * ((k : ℝ) ^ 5))
    (max (4 * ((k + 1 : ℝ) ^ 4)) (17 * (k : ℝ) * stepErrCoeff k))

/-- Explicit degree threshold `Δ₀(k)` above which the iterative wasteful coloring process applies.
-/
noncomputable def nibbleDeltaMin (k : ℕ) : ℕ :=
  max 4 (max (Nat.ceil (Real.exp (nibbleLogMin k)))
    (Nat.ceil (192 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5))))

/-- Explicit Molloy–Reed constant `c(k) ≥ 9` covering both `Δ ≥ nibbleDeltaMin k` (with leading
coefficient `8 + 1 = 9`) and `2 ≤ Δ < nibbleDeltaMin k` (via greedy list edge coloring). -/
noncomputable def molloyReedConst (k : ℕ) : ℝ :=
  max 9 ((2 * (k : ℝ) * (nibbleDeltaMin k : ℝ)) / (Real.log 2) ^ 4)

/-- `molloyReedConst k` is nonnegative (in fact `≥ 9`) for every `k : ℕ`. -/
theorem molloyReedConst_nonneg (k : ℕ) : 0 ≤ molloyReedConst k :=
  (by norm_num : (0 : ℝ) ≤ 9).trans (le_max_left _ _)

private lemma one_sub_mul_pow_ge {x : ℝ} (hx1 : x ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * x ≤ (1 - x) ^ n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1x : 0 ≤ 1 - x := by linarith
    calc 1 - ((m : ℝ) + 1) * x
        ≤ 1 - ((m : ℝ) + 1) * x + (m : ℝ) * x ^ 2 :=
          le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg m) (sq_nonneg x))
      _ = (1 - (m : ℝ) * x) * (1 - x) := by ring
      _ ≤ (1 - x) ^ m * (1 - x) := mul_le_mul_of_nonneg_right ih h1x

private lemma rpow_inv_pow_eq {k Δ : ℕ} (hk : 2 ≤ k) (hΔ_pos : (0 : ℝ) < (Δ : ℝ)) :
    let r : ℝ := (Δ : ℝ) ^ ((k : ℝ)⁻¹)
    1 ≤ (Δ : ℝ) →
      1 ≤ r ∧ r ^ k = (Δ : ℝ) ∧ r ^ (k - 1) = (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) := by
  intro r hΔ1
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hr1 : 1 ≤ r := Real.one_le_rpow hΔ1 (inv_nonneg.mpr hk_pos.le)
  have hrk : r ^ k = (Δ : ℝ) := by
    dsimp only [r]
    rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hΔ_pos.le, inv_mul_cancel₀ hk_ne, Real.rpow_one]
  have hrk1 : r ^ (k - 1) = (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) := by
    dsimp only [r]
    rw [← Real.rpow_natCast _ (k - 1), ← Real.rpow_mul hΔ_pos.le]
    congr 1
    rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    field_simp [hk_ne]
  exact ⟨hr1, hrk, hrk1⟩

private lemma eight_mul_log_pow_four_add_two_le_rpow_inv {k Δ : ℕ} (hk : 2 ≤ k)
    (hΔ : nibbleDeltaMin k ≤ Δ) :
    8 * (Real.log (Δ : ℝ)) ^ 4 + 2 ≤ (Δ : ℝ) ^ ((k : ℝ)⁻¹) := by
  have hΔ4 : 4 ≤ Δ := (le_max_left 4 _).trans hΔ
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by exact_mod_cast (by omega : 0 < Δ)
  have hceil_le : Nat.ceil (Real.exp (nibbleLogMin k)) ≤ Δ :=
    (le_max_left _ _).trans ((le_max_right 4 _).trans hΔ)
  have hexp_le : Real.exp (nibbleLogMin k) ≤ (Δ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hceil_le)
  have hlog_ge_min : nibbleLogMin k ≤ Real.log (Δ : ℝ) := by
    calc nibbleLogMin k = Real.log (Real.exp (nibbleLogMin k)) := (Real.log_exp _).symm
      _ ≤ Real.log (Δ : ℝ) := Real.log_le_log (Real.exp_pos _) hexp_le
  set L_log : ℝ := Real.log (Δ : ℝ)
  have hL_ge_k5 : 31250 * ((k : ℝ) ^ 5) ≤ L_log :=
    (le_max_left _ _).trans hlog_ge_min
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL1 : 1 ≤ L_log := by
    have hk5_pos : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    linarith
  let y : ℝ := L_log / (5 * (k : ℝ))
  have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by positivity)
  have hy_exp : y ≤ Real.exp y :=
    (by linarith : y ≤ y + 1).trans (Real.add_one_le_exp y)
  have hy5_le : y ^ 5 ≤ (Δ : ℝ) ^ ((k : ℝ)⁻¹) := by
    have h5y : (5 : ℕ) * y = L_log * (k : ℝ)⁻¹ := by
      dsimp only [y]
      push_cast
      field_simp [hk_pos.ne']
    calc y ^ 5 ≤ (Real.exp y) ^ 5 := pow_le_pow_left₀ hy_nn hy_exp 5
      _ = Real.exp ((5 : ℕ) * y) := (Real.exp_natCast_mul 5 y).symm
      _ = Real.exp (Real.log (Δ : ℝ) * (k : ℝ)⁻¹) := by rw [h5y]
      _ = (Δ : ℝ) ^ ((k : ℝ)⁻¹) := (Real.rpow_def_of_pos hΔ_pos _).symm
  have h10_le : 10 * L_log ^ 4 ≤ y ^ 5 := by
    dsimp only [y]
    rw [div_pow, le_div_iff₀ (by positivity)]
    have hconst : (10 : ℝ) * (5 * (k : ℝ)) ^ 5 = 31250 * ((k : ℝ) ^ 5) := by ring
    calc 10 * L_log ^ 4 * (5 * (k : ℝ)) ^ 5
        = (10 * (5 * (k : ℝ)) ^ 5) * L_log ^ 4 := by ring
      _ = (31250 * ((k : ℝ) ^ 5)) * L_log ^ 4 := by rw [hconst]
      _ ≤ L_log * L_log ^ 4 := mul_le_mul_of_nonneg_right hL_ge_k5 (pow_nonneg (by linarith) 4)
      _ = L_log ^ 5 := by ring
  have h1_le_L4 : 1 ≤ L_log ^ 4 := one_le_pow₀ hL1
  linarith

private lemma active_forbidProb_ge {k ℓ D : ℕ} {L_log : ℝ} (hk : 2 ≤ k) (hℓ : 1 ≤ ℓ)
    (hDℓ : D ≤ ℓ) (hact : ℓ < 8 * k * D) (hL_k : 4 * (k : ℝ) ≤ L_log) :
    1 / (16 * (k : ℝ) * L_log) ≤ nibbleForbidProb k ℓ D (1 / L_log) ∧
      1 - nibbleForbidProb k ℓ D (1 / L_log) ≤ Real.exp (-1 / (16 * (k : ℝ) * L_log)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hL_pos : 0 < L_log := by linarith
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  set θ : ℝ := 1 / L_log
  have hθ_nn : 0 ≤ θ := by positivity
  have hkθ_le : (k : ℝ) * θ ≤ 1 / 4 := by
    dsimp only [θ]
    rw [mul_one_div, div_le_iff₀ hL_pos]
    linarith
  have hθ_le1 : θ ≤ 1 := by
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    nlinarith
  have hq_le1 : θ / (ℓ : ℝ) ≤ 1 :=
    (div_le_one hℓ_pos).mpr (hθ_le1.trans (by exact_mod_cast hℓ))
  have hpow_ge : 1 / 2 ≤ (1 - θ / (ℓ : ℝ)) ^ (k * D) := by
    have h1 := one_sub_mul_pow_ge hq_le1 (k * D)
    have hDR : (D : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hDℓ
    have hmul_le : ((k * D : ℕ) : ℝ) * (θ / (ℓ : ℝ)) ≤ (k : ℝ) * θ := by
      rw [Nat.cast_mul]
      calc (k : ℝ) * (D : ℝ) * (θ / (ℓ : ℝ))
          ≤ (k : ℝ) * (ℓ : ℝ) * (θ / (ℓ : ℝ)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hDR hk_pos.le) (div_nonneg hθ_nn hℓ_pos.le)
        _ = (k : ℝ) * θ := by
            field_simp [hℓ_pos.ne']
    linarith
  have hratio_ge : 1 / (8 * (k : ℝ)) ≤ (D : ℝ) / (ℓ : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hℓ_pos, one_mul]
    have hle_nat : ℓ ≤ 8 * k * D := hact.le
    have hleR : (ℓ : ℝ) ≤ (8 : ℝ) * (k : ℝ) * (D : ℝ) := by exact_mod_cast hle_nat
    linarith
  have hforb_ge : 1 / (16 * (k : ℝ) * L_log) ≤ nibbleForbidProb k ℓ D θ := by
    rw [nibbleForbidProb_def, nibbleRetentionProb_def]
    calc 1 / (16 * (k : ℝ) * L_log)
        = (1 / (8 * (k : ℝ))) * θ * (1 / 2) := by
          dsimp only [θ]
          field_simp [hk_pos.ne', hL_pos.ne']
          ring
      _ ≤ ((D : ℝ) / (ℓ : ℝ)) * θ * (1 - θ / (ℓ : ℝ)) ^ (k * D) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hratio_ge hθ_nn) hpow_ge
            (by norm_num) (mul_nonneg (div_nonneg (Nat.cast_nonneg D) hℓ_pos.le) hθ_nn)
      _ = (D : ℝ) * ((θ / (ℓ : ℝ)) * (1 - θ / (ℓ : ℝ)) ^ (k * D)) := by ring
  refine ⟨hforb_ge, ?_⟩
  calc 1 - nibbleForbidProb k ℓ D θ
      ≤ -1 / (16 * (k : ℝ) * L_log) + 1 := by
        rw [neg_div]
        linarith
    _ ≤ Real.exp (-1 / (16 * (k : ℝ) * L_log)) := Real.add_one_le_exp _

private lemma step_error_le_budget {k ℓ Δ G₀ T_max : ℕ} {A A' : ℝ}
    (hk : 2 ≤ k) (hΔ : nibbleDeltaMin k ≤ Δ) (hA_pos : 0 < A) (hA'_pos : 0 < A')
    (hA_le : A ≤ 2 * A') (hℓ_ub : (ℓ : ℝ) ≤ 2 * (Δ : ℝ) * A ^ k)
    (hrA' : (Real.log (Δ : ℝ)) ^ 4 ≤ ((Δ : ℝ) ^ ((k : ℝ)⁻¹)) * A')
    (hG₀ : 8 * ((Δ : ℝ) ^ ((k : ℝ)⁻¹)) ^ (k - 1) * (Real.log (Δ : ℝ)) ^ 4 ≤ (G₀ : ℝ))
    (hT_pos : 0 < T_max)
    (hT_ub : (T_max : ℝ) ≤ 17 * (k : ℝ) * (Real.log (Δ : ℝ)) ^ 2) :
    2 * nibbleStepDev k ℓ Δ + 2 * nibbleExpError k + 2 ≤
      ((G₀ : ℝ) / (2 * (T_max : ℝ))) * (A') ^ (k - 1) := by
  have hΔ4 : 4 ≤ Δ := (le_max_left 4 _).trans hΔ
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  set L_log : ℝ := Real.log (Δ : ℝ)
  set r : ℝ := (Δ : ℝ) ^ ((k : ℝ)⁻¹)
  obtain ⟨hr1, hrk, _⟩ := rpow_inv_pow_eq hk hΔ_pos hΔ1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hceil_le : Nat.ceil (Real.exp (nibbleLogMin k)) ≤ Δ :=
    (le_max_left _ _).trans ((le_max_right 4 _).trans hΔ)
  have hlog_ge_min : nibbleLogMin k ≤ L_log := by
    calc nibbleLogMin k = Real.log (Real.exp (nibbleLogMin k)) := (Real.log_exp _).symm
      _ ≤ L_log := Real.log_le_log (Real.exp_pos _)
          ((Nat.le_ceil _).trans (by exact_mod_cast hceil_le))
  have h17_le : 17 * (k : ℝ) * stepErrCoeff k ≤ L_log :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlog_ge_min)
  have hL1 : 1 ≤ L_log := by
    have hk5 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
    have h31 : 31250 * ((k : ℝ) ^ 5) ≤ L_log := (le_max_left _ _).trans hlog_ge_min
    linarith
  have h1_le_rA' : 1 ≤ r * A' := (one_le_pow₀ hL1).trans hrA'
  have hdev_le : 2 * nibbleStepDev k ℓ Δ ≤
      4 * (2 ^ k : ℝ) * Real.sqrt (160 * nibbleConcConst k) *
        (r ^ (k - 1) * L_log * (A') ^ (k - 1)) := by
    have hℓ_le' : (ℓ : ℝ) ≤ 2 * (2 ^ k : ℝ) * (r ^ k * (A') ^ k) := by
      calc (ℓ : ℝ) ≤ 2 * (Δ : ℝ) * A ^ k := hℓ_ub
        _ ≤ 2 * r ^ k * (2 * A') ^ k := by
            rw [← hrk]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hA_pos.le hA_le k) (by positivity)
        _ = 2 * (2 ^ k : ℝ) * (r ^ k * (A') ^ k) := by
            rw [mul_pow]
            ring
    have hrk_sq : r ^ k * (A') ^ k * L_log ≤ (r ^ (k - 1) * L_log * (A') ^ (k - 1)) ^ 2 := by
      have hexp : k + (k - 2) = (k - 1) + (k - 1) := by omega
      have hpow_ge1 : 1 ≤ (r * A') ^ (k - 2) := one_le_pow₀ h1_le_rA'
      have hL_sq : L_log ≤ L_log ^ 2 := le_self_pow₀ hL1 (by decide)
      calc r ^ k * (A') ^ k * L_log
          = (r ^ k * (A') ^ k) * 1 * L_log := by ring
        _ ≤ (r ^ k * (A') ^ k) * ((r * A') ^ (k - 2)) * L_log ^ 2 :=
            mul_le_mul (mul_le_mul_of_nonneg_left hpow_ge1 (by positivity)) hL_sq
              (by linarith) (by positivity)
        _ = (r ^ k * r ^ (k - 2)) * ((A') ^ k * (A') ^ (k - 2)) * L_log ^ 2 := by
            rw [mul_pow]
            ring
        _ = (r ^ (k - 1) * L_log * (A') ^ (k - 1)) ^ 2 := by
            rw [← pow_add, ← pow_add, hexp, pow_add, pow_add]
            ring
    let B : ℝ := 2 * (2 ^ k : ℝ) * Real.sqrt (160 * nibbleConcConst k) *
      (r ^ (k - 1) * L_log * (A') ^ (k - 1))
    have hB_nn : 0 ≤ B := by positivity
    have hrad_le : 80 * nibbleConcConst k * (ℓ : ℝ) * L_log ≤ B ^ 2 := by
      have h2k_ge1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
      have hcoeff : 160 * (2 ^ k : ℝ) * nibbleConcConst k ≤
          (2 * (2 ^ k : ℝ) * Real.sqrt (160 * nibbleConcConst k)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (mul_nonneg (by norm_num) (nibbleConcConst_pos k).le)]
        have hsq_ge : (2 ^ k : ℝ) ≤ (2 * (2 ^ k : ℝ)) ^ 2 := by nlinarith
        nlinarith [nibbleConcConst_pos k]
      calc 80 * nibbleConcConst k * (ℓ : ℝ) * L_log
          ≤ 80 * nibbleConcConst k * (2 * (2 ^ k : ℝ) * (r ^ k * (A') ^ k)) * L_log :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hℓ_le'
                (mul_nonneg (by norm_num) (nibbleConcConst_pos k).le)) (by linarith)
        _ = (160 * (2 ^ k : ℝ) * nibbleConcConst k) * (r ^ k * (A') ^ k * L_log) := by ring
        _ ≤ (2 * (2 ^ k : ℝ) * Real.sqrt (160 * nibbleConcConst k)) ^ 2 *
              (r ^ (k - 1) * L_log * (A') ^ (k - 1)) ^ 2 :=
            mul_le_mul hcoeff hrk_sq (by positivity) (by positivity)
        _ = B ^ 2 := by
            dsimp only [B]
            ring
    have hsqrt_le : nibbleStepDev k ℓ Δ ≤ B := by
      rw [nibbleStepDev_def, ← Real.sqrt_sq hB_nn]
      exact Real.sqrt_le_sqrt hrad_le
    dsimp only [B] at hsqrt_le
    linarith
  have hconst_le : 2 * nibbleExpError k + 2 ≤
      (2 * nibbleExpError k + 2) * (r ^ (k - 1) * L_log * (A') ^ (k - 1)) := by
    have hprod_ge1 : 1 ≤ r ^ (k - 1) * L_log * (A') ^ (k - 1) := by
      have h1 : 1 ≤ (r * A') ^ (k - 1) := one_le_pow₀ h1_le_rA'
      rw [mul_pow] at h1
      calc (1 : ℝ) ≤ (r ^ (k - 1) * (A') ^ (k - 1)) * 1 := by linarith
        _ ≤ (r ^ (k - 1) * (A') ^ (k - 1)) * L_log :=
            mul_le_mul_of_nonneg_left hL1 (by positivity)
        _ = r ^ (k - 1) * L_log * (A') ^ (k - 1) := by ring
    exact le_mul_of_one_le_right (by linarith [nibbleExpError_pos k]) hprod_ge1
  have hsum_le : 2 * nibbleStepDev k ℓ Δ + 2 * nibbleExpError k + 2 ≤
      stepErrCoeff k * r ^ (k - 1) * L_log * (A') ^ (k - 1) := by
    rw [stepErrCoeff]
    linarith
  suffices hcoeff_le : stepErrCoeff k * r ^ (k - 1) * L_log ≤ (G₀ : ℝ) / (2 * (T_max : ℝ)) by
    exact hsum_le.trans (mul_le_mul_of_nonneg_right hcoeff_le (pow_nonneg hA'_pos.le _))
  have h2T_pos : (0 : ℝ) < 2 * (T_max : ℝ) := by exact_mod_cast (by omega : 0 < 2 * T_max)
  rw [le_div_iff₀ h2T_pos]
  have hse_nn : 0 ≤ stepErrCoeff k := by
    rw [stepErrCoeff]
    exact add_nonneg
      (add_nonneg (by positivity) (mul_nonneg (by norm_num) (nibbleExpError_pos k).le))
      (by norm_num)
  calc stepErrCoeff k * r ^ (k - 1) * L_log * (2 * (T_max : ℝ))
      ≤ stepErrCoeff k * r ^ (k - 1) * L_log * (2 * (17 * (k : ℝ) * L_log ^ 2)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ = 2 * (17 * (k : ℝ) * stepErrCoeff k) * r ^ (k - 1) * L_log ^ 3 := by ring
    _ ≤ 2 * L_log * r ^ (k - 1) * L_log ^ 3 :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hr_pos.le _))
          (pow_nonneg (by linarith) 3)
    _ = 2 * r ^ (k - 1) * L_log ^ 4 := by ring
    _ ≤ 8 * r ^ (k - 1) * L_log ^ 4 := by
        nlinarith [show 0 ≤ r ^ (k - 1) * L_log ^ 4 by positivity]
    _ ≤ (G₀ : ℝ) := hG₀

end ParametersAndAlgebra

/-! ### 2. Iterative Wasteful Coloring and Complete `k ≥ 2` Molloy–Reed Theorem -/

section IterativeNibbleProof

/-- **Large-Degree Iterative Wasteful Coloring Theorem**: for `2 ≤ k` and any linear `k`-uniform
hypergraph `G` of maximum degree `Δ = G.maxDegree ≥ nibbleDeltaMin k`, `G` is
`(Δ + ⌈8 * Δ ^ (1 - k⁻¹) * (log Δ) ^ 4⌉₊)`-edge-list colorable. -/
theorem isEdgeListColorable_of_nibbleDeltaMin_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : UniformHypergraph k V} (hk : 2 ≤ k) (hlin : G.IsLinear)
    (hΔ : nibbleDeltaMin k ≤ G.maxDegree) :
    G.IsEdgeListColorable
      (G.maxDegree +
        Nat.ceil (8 * (G.maxDegree : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (G.maxDegree : ℝ)) ^ 4)) := by
  set Δ : ℕ := G.maxDegree
  have hΔ4 : 4 ≤ Δ := (le_max_left 4 _).trans hΔ
  have hΔ2 : 2 ≤ Δ := by omega
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by linarith
  have hk1 : 1 ≤ k := by omega
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  set L_log : ℝ := Real.log (Δ : ℝ)
  set r : ℝ := (Δ : ℝ) ^ ((k : ℝ)⁻¹)
  obtain ⟨hr1, hrk, hrk1⟩ := rpow_inv_pow_eq hk hΔ_pos hΔ1
  have hr_pos : 0 < r := zero_lt_one.trans_le hr1
  have hceil_log : Nat.ceil (Real.exp (nibbleLogMin k)) ≤ Δ :=
    (le_max_left _ _).trans ((le_max_right 4 _).trans hΔ)
  have hlog_ge_min : nibbleLogMin k ≤ L_log := by
    calc nibbleLogMin k = Real.log (Real.exp (nibbleLogMin k)) := (Real.log_exp _).symm
      _ ≤ L_log := Real.log_le_log (Real.exp_pos _)
          ((Nat.le_ceil _).trans (by exact_mod_cast hceil_log))
  have hL_ge_k5 : 31250 * ((k : ℝ) ^ 5) ≤ L_log := (le_max_left _ _).trans hlog_ge_min
  have hL_ge_4k4 : 4 * ((k + 1 : ℝ) ^ 4) ≤ L_log :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hlog_ge_min)
  have hL_ge_4k : 4 * (k : ℝ) ≤ L_log := by
    have hk_le : (k : ℝ) ≤ (k + 1 : ℝ) ^ 4 :=
      (by linarith : (k : ℝ) ≤ (k : ℝ) + 1).trans
        (le_self_pow₀ (show (1 : ℝ) ≤ (k : ℝ) + 1 by
          linarith [show (0 : ℝ) ≤ k by positivity]) (by decide))
    linarith
  have hk1R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hL4 : 4 ≤ L_log := by nlinarith only [hL_ge_4k, hk1R]
  set G₀ : ℕ := Nat.ceil (8 * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * L_log ^ 4)
  have hG₀_ge : 8 * r ^ (k - 1) * L_log ^ 4 ≤ (G₀ : ℝ) := by
    rw [hrk1]
    exact Nat.le_ceil _
  have hG₀_le_Δ : G₀ ≤ Δ := by
    have h8_le_r := eight_mul_log_pow_four_add_two_le_rpow_inv hk hΔ
    have hceil_lt : (G₀ : ℝ) < 8 * r ^ (k - 1) * L_log ^ 4 + 1 := by
      rw [hrk1]
      exact Nat.ceil_lt_add_one (by positivity)
    have h8_mul : 8 * r ^ (k - 1) * L_log ^ 4 + 2 ≤ (Δ : ℝ) := by
      have hk_split : k - 1 + 1 = k := by omega
      calc 8 * r ^ (k - 1) * L_log ^ 4 + 2
          ≤ 8 * r ^ (k - 1) * L_log ^ 4 + 2 * r ^ (k - 1) := by
            nlinarith [one_le_pow₀ hr1 (n := k - 1)]
        _ = (8 * L_log ^ 4 + 2) * r ^ (k - 1) := by ring
        _ ≤ r * r ^ (k - 1) := mul_le_mul_of_nonneg_right h8_le_r (pow_nonneg hr_pos.le _)
        _ = (Δ : ℝ) := by rw [mul_comm, ← pow_succ, hk_split, hrk]
    have hleR : (G₀ : ℝ) ≤ (Δ : ℝ) := by linarith
    exact_mod_cast hleR
  set T_max : ℕ := Nat.ceil (16 * (k : ℝ) * L_log ^ 2) + 1
  have hT_pos : 0 < T_max := Nat.succ_pos _
  have hT_gt : 16 * (k : ℝ) * L_log ^ 2 < (T_max : ℝ) := by
    dsimp only [T_max]
    rw [Nat.cast_add, Nat.cast_one]
    linarith [Nat.le_ceil (16 * (k : ℝ) * L_log ^ 2)]
  have hT_ub : (T_max : ℝ) ≤ 17 * (k : ℝ) * L_log ^ 2 := by
    dsimp only [T_max]
    rw [Nat.cast_add, Nat.cast_one]
    have hceil_lt := Nat.ceil_lt_add_one (show 0 ≤ 16 * (k : ℝ) * L_log ^ 2 by positivity)
    have hkL2 : 2 ≤ (k : ℝ) * L_log ^ 2 := by
      calc (2 : ℝ) ≤ 1 * 4 ^ 2 := by norm_num
        _ ≤ (k : ℝ) * L_log ^ 2 :=
            mul_le_mul hk1R (pow_le_pow_left₀ (by norm_num) hL4 2) (by norm_num) hk_pos.le
    linarith only [hceil_lt, hkL2]
  have hLLL_of_le : ∀ {ℓ : ℕ}, ℓ ≤ 2 * Δ →
      96 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5) * (ℓ : ℝ) ≤ (Δ : ℝ) ^ 14 := by
    intro ℓ hℓ_2Δ
    have hceil_lll : Nat.ceil (192 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5)) ≤ Δ :=
      (le_max_right _ _).trans ((le_max_right 4 _).trans hΔ)
    have h192_le : 192 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5) ≤ (Δ : ℝ) ^ 13 := by
      calc 192 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5)
          ≤ (Δ : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hceil_lll)
        _ = (Δ : ℝ) ^ 1 := (pow_one _).symm
        _ ≤ (Δ : ℝ) ^ 13 := pow_le_pow_right₀ hΔ1 (by decide)
    have hℓR : (ℓ : ℝ) ≤ 2 * (Δ : ℝ) := by exact_mod_cast hℓ_2Δ
    calc 96 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5) * (ℓ : ℝ)
        ≤ 96 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5) * (2 * (Δ : ℝ)) :=
          mul_le_mul_of_nonneg_left hℓR (by positivity)
      _ = (192 * (3 ^ k : ℝ) * Real.exp 16 * ((k : ℝ) ^ 5)) * (Δ : ℝ) := by ring
      _ ≤ (Δ : ℝ) ^ 13 * (Δ : ℝ) := mul_le_mul_of_nonneg_right h192_le hΔ_pos.le
      _ = (Δ : ℝ) ^ 14 := by ring
  suffices hrec : ∀ (rem t : ℕ), t + rem = T_max →
      ∀ (H : UniformHypergraph k V) (L : Finset V → Finset ℕ) (ℓ D : ℕ) (A : ℝ),
        H.IsLinear → H.maxDegree ≤ Δ →
        (∀ e ∈ H.edges, #(L e) = ℓ) →
        (∀ v : V, ∀ γ : ℕ, H.colorDegree L v γ ≤ D) →
        D ≤ ℓ →
        0 < A → A ≤ Real.exp (-(t : ℝ) / (16 * (k : ℝ) * L_log)) →
        (ℓ : ℝ) ≤ 2 * (Δ : ℝ) * A ^ k →
        ((G₀ : ℝ) - (t : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) * A ^ (k - 1) ≤
          (ℓ : ℝ) - (D : ℝ) →
        ∃ c : Finset V → ℕ, H.IsListEdgeColoring L c by
    intro L₀ hL₀
    refine hrec T_max 0 (Nat.zero_add T_max) G L₀ (Δ + G₀) Δ 1 hlin le_rfl hL₀
      (fun v γ ↦ G.colorDegree_le_maxDegree L₀ v γ) (Nat.le_add_right Δ G₀) zero_lt_one ?_ ?_ ?_
    · simp
    · rw [one_pow, mul_one, Nat.cast_add]
      have hGR : (G₀ : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hG₀_le_Δ
      linarith
    · rw [Nat.cast_zero, zero_mul, sub_zero, one_pow, mul_one, Nat.cast_add, add_sub_cancel_left]
  intro rem
  induction rem with
  | zero =>
    intro t ht_eq H L ℓ D A _ _ _ _ _ hA_pos hA_exp hℓ_ub hgap
    exfalso
    have ht_T : t = T_max := by omega
    subst ht_T
    have hT_ne : (T_max : ℝ) ≠ 0 := by positivity
    have hcoeff_eq : (G₀ : ℝ) - (T_max : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ))) = (G₀ : ℝ) / 2 := by
      field_simp [hT_ne]
      ring
    rw [hcoeff_eq] at hgap
    have hgap_le : ((G₀ : ℝ) / 2) * A ^ (k - 1) ≤ (2 * (Δ : ℝ) * A) * A ^ (k - 1) := by
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hApow : A ^ (k - 1) * A = A ^ k := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hpow_k : 2 * (Δ : ℝ) * A ^ k = (2 * (Δ : ℝ) * A) * A ^ (k - 1) := by
        rw [← hApow]
        ring
      linarith only [hgap, hℓ_ub, hD_nn, hpow_k]
    have hG_le_4ΔA : (G₀ : ℝ) / 2 ≤ 2 * (Δ : ℝ) * A :=
      le_of_mul_le_mul_right hgap_le (pow_pos hA_pos (k - 1))
    have hA_gt_inv : 1 / (Δ : ℝ) < A := by
      rw [div_lt_iff₀ hΔ_pos]
      have h1_le_rk : 1 ≤ r ^ (k - 1) * L_log ^ 4 :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ hr1) (one_le_pow₀ (by linarith))
      linarith
    have hexp_lt : Real.exp (-(T_max : ℝ) / (16 * (k : ℝ) * L_log)) < 1 / (Δ : ℝ) := by
      have hdiv_lt : -(T_max : ℝ) / (16 * (k : ℝ) * L_log) < -L_log := by
        rw [neg_div, neg_lt_neg_iff, lt_div_iff₀ (by positivity)]
        nlinarith [hT_gt]
      calc Real.exp (-(T_max : ℝ) / (16 * (k : ℝ) * L_log))
          < Real.exp (-L_log) := Real.exp_lt_exp.mpr hdiv_lt
        _ = 1 / (Δ : ℝ) := by
            dsimp only [L_log]
            rw [Real.exp_neg, Real.exp_log hΔ_pos, one_div]
    linarith
  | succ m ih =>
    intro t ht_eq H L ℓ D A hH_lin hH_deg hL hD hDℓ hA_pos hA_exp hℓ_ub hgap
    have ht_le_T : (t : ℝ) ≤ (T_max : ℝ) := by exact_mod_cast (by omega : t ≤ T_max)
    have hG_half : (G₀ : ℝ) / 2 ≤ (G₀ : ℝ) - (t : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ))) := by
      have hmul_le : (t : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ))) ≤ (G₀ : ℝ) / 2 := by
        have hT_ne : (T_max : ℝ) ≠ 0 := by positivity
        calc (t : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))
            ≤ (T_max : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ))) :=
              mul_le_mul_of_nonneg_right ht_le_T (by positivity)
          _ = (G₀ : ℝ) / 2 := by
              field_simp [hT_ne]
      linarith
    have hgap_half : ((G₀ : ℝ) / 2) * A ^ (k - 1) ≤ (ℓ : ℝ) - (D : ℝ) :=
      (mul_le_mul_of_nonneg_right hG_half (pow_nonneg hA_pos.le _)).trans hgap
    have hrA_ge : 2 * L_log ^ 4 ≤ r * A := by
      have hgap_le : ((G₀ : ℝ) / 2) * A ^ (k - 1) ≤ (2 * r ^ k * A) * A ^ (k - 1) := by
        have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
        have hApow : A ^ (k - 1) * A = A ^ k := by
          rw [← pow_succ, show k - 1 + 1 = k by omega]
        have hpow_k : 2 * (Δ : ℝ) * A ^ k = (2 * r ^ k * A) * A ^ (k - 1) := by
          rw [← hrk, ← hApow]
          ring
        linarith only [hgap_half, hℓ_ub, hD_nn, hpow_k]
      have h1 := le_of_mul_le_mul_right hgap_le (pow_pos hA_pos (k - 1))
      have hrpow : r ^ (k - 1) * r = r ^ k := by
        rw [← pow_succ, show k - 1 + 1 = k by omega]
      have hG_le' : (4 * L_log ^ 4) * r ^ (k - 1) ≤ (2 * (r * A)) * r ^ (k - 1) := by
        have hrk_eq : 2 * r ^ k * A = (2 * (r * A)) * r ^ (k - 1) := by
          rw [← hrpow]
          ring
        linarith only [hG₀_ge, h1, hrk_eq]
      have h2 := le_of_mul_le_mul_right hG_le' (pow_pos hr_pos (k - 1))
      linarith only [h2]
    have hℓ_big : 4 * (k + 1) ^ 4 ≤ ℓ := by
      have hrA_pow : (2 * L_log ^ 4) ^ (k - 1) ≤ (r * A) ^ (k - 1) :=
        pow_le_pow_left₀ (by positivity) hrA_ge (k - 1)
      rw [mul_pow r A] at hrA_pow
      have h1 : 4 * L_log ^ 4 ≤ 4 * (r ^ (k - 1) * L_log ^ 4) * A ^ (k - 1) := by
        have h2_ge1 : (1 : ℝ) ≤ (2 * L_log ^ 4) ^ (k - 1) :=
          one_le_pow₀ (by nlinarith [one_le_pow₀ (by linarith : (1 : ℝ) ≤ L_log) (n := 4)])
        calc 4 * L_log ^ 4 = 4 * L_log ^ 4 * 1 := (mul_one _).symm
          _ ≤ 4 * L_log ^ 4 * ((2 * L_log ^ 4) ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left h2_ge1 (by positivity)
          _ ≤ 4 * L_log ^ 4 * (r ^ (k - 1) * A ^ (k - 1)) :=
              mul_le_mul_of_nonneg_left hrA_pow (by positivity)
          _ = 4 * (r ^ (k - 1) * L_log ^ 4) * A ^ (k - 1) := by ring
      have h2 : 4 * (r ^ (k - 1) * L_log ^ 4) * A ^ (k - 1) ≤ ((G₀ : ℝ) / 2) * A ^ (k - 1) :=
        mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hA_pos.le _)
      have hL_le_L4 : L_log ≤ L_log ^ 4 := le_self_pow₀ (by linarith only [hL4]) (by decide)
      have hD_nn : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
      have hℓR_ge : (4 * (k + 1) ^ 4 : ℝ) ≤ (ℓ : ℝ) := by
        linarith only [hL_ge_4k4, hL_le_L4, h1, h2, hgap_half, hD_nn]
      exact_mod_cast hℓR_ge
    have hℓ1 : 1 ≤ ℓ :=
      Nat.one_le_of_lt (lt_of_lt_of_le (by positivity : 0 < 4 * (k + 1) ^ 4) hℓ_big)
    by_cases hreed : 8 * k * D ≤ ℓ
    · exact exists_isListEdgeColoring_of_colorDegree_le hℓ1
        (fun e he ↦ (hL e he).symm.le) hD hreed
    · have hact : ℓ < 8 * k * D := not_le.mp hreed
      have hA_le1 : A ≤ 1 := by
        refine hA_exp.trans ?_
        rw [Real.exp_le_one_iff, neg_div]
        exact neg_nonpos.mpr (div_nonneg (Nat.cast_nonneg t) (by positivity))
      have hℓ_2Δ : ℓ ≤ 2 * Δ := by
        have h1 : (ℓ : ℝ) ≤ 2 * (Δ : ℝ) := by
          calc (ℓ : ℝ) ≤ 2 * (Δ : ℝ) * A ^ k := hℓ_ub
            _ ≤ 2 * (Δ : ℝ) * 1 :=
                mul_le_mul_of_nonneg_left (pow_le_one₀ hA_pos.le hA_le1) (by positivity)
            _ = 2 * (Δ : ℝ) := mul_one _
        exact_mod_cast h1
      set θ : ℝ := 1 / L_log
      have hθ0 : 0 ≤ θ := by positivity
      have hθ_quar : θ ≤ 1 / 4 := by
        dsimp only [θ]
        rw [div_le_div_iff₀ (by linarith only [hL4]) (by norm_num)]
        linarith only [hL4]
      have hθ_half : θ ≤ 1 / 2 := by linarith only [hθ_quar]
      have hprob_bds := nibbleProb_bounds (k := k) hℓ1 hDℓ hθ0 (by linarith only [hθ_quar])
      set q_col : ℝ := nibbleColoredProb k ℓ D θ
      set q_forb : ℝ := nibbleForbidProb k ℓ D θ
      have h1f_half : 1 / 2 ≤ 1 - q_forb := by
        linarith only [hprob_bds.2.2.2.1, hprob_bds.2.2.2.2, hθ_quar]
      have h1f_pos : 0 < 1 - q_forb := by linarith only [h1f_half]
      set A' : ℝ := A * (1 - q_forb)
      have hA'_pos : 0 < A' := mul_pos hA_pos h1f_pos
      have hA_le_2A' : A ≤ 2 * A' := by
        dsimp only [A']
        calc A = A * 1 := (mul_one A).symm
          _ ≤ A * (2 * (1 - q_forb)) :=
              mul_le_mul_of_nonneg_left (by linarith only [h1f_half]) hA_pos.le
          _ = 2 * (A * (1 - q_forb)) := by ring
      have hrA'_ge : L_log ^ 4 ≤ r * A' := by
        dsimp only [A']
        calc L_log ^ 4 = (2 * L_log ^ 4) * (1 / 2) := by ring
          _ ≤ (r * A) * (1 - q_forb) :=
              mul_le_mul hrA_ge h1f_half (by norm_num) (mul_nonneg hr_pos.le hA_pos.le)
          _ = r * (A * (1 - q_forb)) := by ring
      obtain ⟨_, h1f_exp⟩ := active_forbidProb_ge hk hℓ1 hDℓ hact hL_ge_4k
      have hA'_exp : A' ≤ Real.exp (-((t + 1 : ℕ) : ℝ) / (16 * (k : ℝ) * L_log)) := by
        calc A' ≤ Real.exp (-(t : ℝ) / (16 * (k : ℝ) * L_log)) *
              Real.exp (-1 / (16 * (k : ℝ) * L_log)) :=
            mul_le_mul hA_exp h1f_exp h1f_pos.le (Real.exp_pos _).le
          _ = Real.exp (-((t + 1 : ℕ) : ℝ) / (16 * (k : ℝ) * L_log)) := by
              rw [← Real.exp_add]
              congr 1
              rw [Nat.cast_add, Nat.cast_one]
              ring
      set E_ℓ : ℝ := (ℓ : ℝ) * (1 - q_forb) ^ k - nibbleExpError k - nibbleStepDev k ℓ Δ
      set E_D : ℝ := (D : ℝ) * (1 - q_col) * (1 - q_forb) ^ (k - 1) +
        nibbleExpError k + nibbleStepDev k ℓ Δ
      have herr_bud := step_error_le_budget hk hΔ hA_pos hA'_pos hA_le_2A' hℓ_ub hrA'_ge
        hG₀_ge hT_pos hT_ub
      have hED_nn : 0 ≤ E_D := by
        have h1col_nn : 0 ≤ 1 - q_col := by linarith only [hprob_bds.2.2.2.2, hθ_half]
        dsimp only [E_D]
        exact add_nonneg (add_nonneg
          (mul_nonneg (mul_nonneg (Nat.cast_nonneg D) h1col_nn) (pow_nonneg h1f_pos.le _))
          (nibbleExpError_pos k).le) (nibbleStepDev_nonneg k ℓ Δ)
      have hdiff_ED : ((G₀ : ℝ) - ((t + 1 : ℕ) : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) *
          (A') ^ (k - 1) ≤ E_ℓ - E_D - 2 := by
        have hint := integrating_factor_identity hk1 θ (ℓ := ℓ) (D := D)
        have hEl_ED : E_ℓ - E_D - 2 =
            ((ℓ : ℝ) - (D : ℝ)) * (1 - q_forb) ^ (k - 1) -
              (2 * nibbleStepDev k ℓ Δ + 2 * nibbleExpError k + 2) := by
          dsimp only [E_ℓ, E_D, q_forb, q_col]
          linarith only [hint]
        have hmain_ge : ((G₀ : ℝ) - (t : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) *
            (A') ^ (k - 1) ≤ ((ℓ : ℝ) - (D : ℝ)) * (1 - q_forb) ^ (k - 1) := by
          dsimp only [A']
          rw [mul_pow, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hgap (pow_nonneg h1f_pos.le _)
        rw [hEl_ED, Nat.cast_add, Nat.cast_one]
        have hsplit_t : ((G₀ : ℝ) - ((t : ℝ) + 1) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) *
            (A') ^ (k - 1) =
            ((G₀ : ℝ) - (t : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) * (A') ^ (k - 1) -
              ((G₀ : ℝ) / (2 * (T_max : ℝ))) * (A') ^ (k - 1) := by ring
        linarith only [hsplit_t, hmain_ge, herr_bud]
      have hcoeff_next_pos :
          0 < ((G₀ : ℝ) - ((t + 1 : ℕ) : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) *
            (A') ^ (k - 1) := by
        have ht1_le_T : ((t + 1 : ℕ) : ℝ) ≤ (T_max : ℝ) := by
          exact_mod_cast (by omega : t + 1 ≤ T_max)
        have hT_ne : (T_max : ℝ) ≠ 0 := by positivity
        have hmul_le : ((t + 1 : ℕ) : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ))) ≤ (G₀ : ℝ) / 2 := by
          calc ((t + 1 : ℕ) : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))
              ≤ (T_max : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ))) :=
                mul_le_mul_of_nonneg_right ht1_le_T (by positivity)
            _ = (G₀ : ℝ) / 2 := by field_simp [hT_ne]
        have hG₀_pos : 0 < (G₀ : ℝ) := lt_of_lt_of_le (by positivity) hG₀_ge
        exact mul_pos (by linarith only [hmul_le, hG₀_pos]) (pow_pos hA'_pos _)
      have hEℓ_nn : 0 ≤ E_ℓ := by linarith only [hdiff_ED, hcoeff_next_pos, hED_nn]
      set ℓ' : ℕ := Nat.floor E_ℓ
      set D' : ℕ := Nat.ceil E_D
      have hℓ'_le : (ℓ' : ℝ) ≤ E_ℓ := Nat.floor_le hEℓ_nn
      have hℓ'_ge : E_ℓ - 1 ≤ (ℓ' : ℝ) := by linarith only [(Nat.lt_floor_add_one E_ℓ).le]
      have hD'_ge : E_D ≤ (D' : ℝ) := Nat.le_ceil E_D
      have hD'_le : (D' : ℝ) ≤ E_D + 1 := (Nat.ceil_lt_add_one hED_nn).le
      have hgap_next : ((G₀ : ℝ) - ((t + 1 : ℕ) : ℝ) * ((G₀ : ℝ) / (2 * (T_max : ℝ)))) *
          (A') ^ (k - 1) ≤ (ℓ' : ℝ) - (D' : ℝ) := by linarith only [hdiff_ED, hℓ'_ge, hD'_le]
      have hD'ℓ' : D' ≤ ℓ' := by
        have hleR : (D' : ℝ) ≤ (ℓ' : ℝ) := by linarith only [hgap_next, hcoeff_next_pos]
        exact_mod_cast hleR
      have hℓ'_ub : (ℓ' : ℝ) ≤ 2 * (Δ : ℝ) * (A') ^ k := by
        calc (ℓ' : ℝ) ≤ E_ℓ := hℓ'_le
          _ ≤ (ℓ : ℝ) * (1 - q_forb) ^ k := by
              dsimp only [E_ℓ]
              linarith only [nibbleExpError_pos k, nibbleStepDev_nonneg k ℓ Δ]
          _ ≤ (2 * (Δ : ℝ) * A ^ k) * (1 - q_forb) ^ k :=
              mul_le_mul_of_nonneg_right hℓ_ub (pow_nonneg h1f_pos.le _)
          _ = 2 * (Δ : ℝ) * (A') ^ k := by
              dsimp only [A']
              rw [mul_pow, mul_assoc]
      obtain ⟨H', L', hH'_lin, hH'_deg, hL', hD', hglue⟩ :=
        exists_wastefulColoring_step hH_lin hk1 hΔ2 hH_deg hℓ_big hL hD hDℓ hθ0 hθ_half
          (hLLL_of_le hℓ_2Δ) hℓ'_le hD'_ge
      exact hglue (ih (t + 1) (by omega) H' L' ℓ' D' A' hH'_lin hH'_deg hL' hD' hD'ℓ'
        hA'_pos hA'_exp hℓ'_ub hgap_next)

/-- **Molloy–Reed List-Chromatic-Index Bound for `2 ≤ k` and `2 ≤ G.maxDegree`**:
every linear `k`-uniform hypergraph `G` (`2 ≤ k`) on a finite nonempty vertex type `V` with
`2 ≤ G.maxDegree` satisfies
`(G.listChromaticIndex : ℝ) ≤ G.maxDegree + molloyReedConst k * G.maxDegree ^ (1 - k⁻¹) *
  (log G.maxDegree) ^ 4`. -/
theorem listChromaticIndex_le_of_two_le {k : ℕ} {V : Type*} [Fintype V] [Nonempty V]
    [DecidableEq V] {G : UniformHypergraph k V} (hk : 2 ≤ k) (hlin : G.IsLinear)
    (hdeg2 : 2 ≤ G.maxDegree) :
    (G.listChromaticIndex : ℝ) ≤
      (G.maxDegree : ℝ) +
        molloyReedConst k * (G.maxDegree : ℝ) ^ (1 - (k : ℝ)⁻¹) *
          (Real.log (G.maxDegree : ℝ)) ^ 4 := by
  set Δ : ℕ := G.maxDegree
  have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast (by omega : 1 ≤ Δ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hexp_nn : 0 ≤ 1 - (k : ℝ)⁻¹ :=
    sub_nonneg.mpr (inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k)))
  have hrpow_ge1 : 1 ≤ (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) := Real.one_le_rpow hΔ1 hexp_nn
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_ge : Real.log 2 ≤ Real.log (Δ : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hdeg2)
  by_cases hbig : nibbleDeltaMin k ≤ Δ
  · have hcol := isEdgeListColorable_of_nibbleDeltaMin_le hk hlin hbig
    have hlci_le : G.listChromaticIndex ≤
        Δ + Nat.ceil (8 * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4) :=
      listChromaticIndex_le_iff.mpr hcol
    have hL1 : 1 ≤ Real.log (Δ : ℝ) := by
      have hceil_log : Nat.ceil (Real.exp (nibbleLogMin k)) ≤ Δ :=
        (le_max_left _ _).trans ((le_max_right 4 _).trans hbig)
      have hmin_le : nibbleLogMin k ≤ Real.log (Δ : ℝ) := by
        calc nibbleLogMin k = Real.log (Real.exp (nibbleLogMin k)) := (Real.log_exp _).symm
          _ ≤ Real.log (Δ : ℝ) := Real.log_le_log (Real.exp_pos _)
              ((Nat.le_ceil _).trans (by exact_mod_cast hceil_log))
      have hk5 : (1 : ℝ) ≤ (k : ℝ) ^ 5 := one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ k))
      have h31 : 31250 * ((k : ℝ) ^ 5) ≤ Real.log (Δ : ℝ) := (le_max_left _ _).trans hmin_le
      linarith
    have hprod_ge1 : 1 ≤ (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4 :=
      one_le_mul_of_one_le_of_one_le hrpow_ge1 (one_le_pow₀ hL1)
    have hceil_lt := Nat.ceil_lt_add_one
      (show 0 ≤ 8 * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4 by positivity)
    have h9_le : (9 : ℝ) ≤ molloyReedConst k := le_max_left 9 _
    have hlciR : (G.listChromaticIndex : ℝ) ≤
        (Δ : ℝ) + (Nat.ceil (8 * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4) : ℝ) := by
      exact_mod_cast hlci_le
    have hceil_le_c :
        (Nat.ceil (8 * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4) : ℝ) ≤
          molloyReedConst k * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4 := by
      calc (Nat.ceil (8 * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4) : ℝ)
          ≤ 9 * ((Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4) := by linarith
        _ ≤ molloyReedConst k * ((Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_right h9_le (by positivity)
        _ = molloyReedConst k * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4 := by ring
    linarith
  · have hΔ_lt : Δ ≤ nibbleDeltaMin k := (not_le.mp hbig).le
    have hgreedy : G.listChromaticIndex ≤ 2 * k * nibbleDeltaMin k := by
      calc G.listChromaticIndex ≤ k * (Δ - 1) + 1 := G.listChromaticIndex_le_greedy
        _ ≤ k * Δ + k * Δ := by
            have hkΔ : 1 ≤ k * Δ := Nat.mul_pos (by omega) (by omega)
            have hsub : k * (Δ - 1) ≤ k * Δ := Nat.mul_le_mul_left k (Nat.sub_le Δ 1)
            omega
        _ = 2 * k * Δ := by ring
        _ ≤ 2 * k * nibbleDeltaMin k := Nat.mul_le_mul_left (2 * k) hΔ_lt
    have hgreedyR : (G.listChromaticIndex : ℝ) ≤ 2 * (k : ℝ) * (nibbleDeltaMin k : ℝ) := by
      exact_mod_cast hgreedy
    have hc_ge : (2 * (k : ℝ) * (nibbleDeltaMin k : ℝ)) / (Real.log 2) ^ 4 ≤ molloyReedConst k :=
      le_max_right 9 _
    have hlog4_ge : (Real.log 2) ^ 4 ≤ (Real.log (Δ : ℝ)) ^ 4 :=
      pow_le_pow_left₀ hlog2_pos.le hlog_ge 4
    have hlog4_ne : ((Real.log 2) ^ 4) ≠ 0 := (pow_pos hlog2_pos 4).ne'
    have hterm_ge : 2 * (k : ℝ) * (nibbleDeltaMin k : ℝ) ≤
        molloyReedConst k * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4 := by
      calc 2 * (k : ℝ) * (nibbleDeltaMin k : ℝ)
          = ((2 * (k : ℝ) * (nibbleDeltaMin k : ℝ)) / (Real.log 2) ^ 4) * 1 *
              (Real.log 2) ^ 4 := by
            rw [mul_one, div_mul_cancel₀ _ hlog4_ne]
        _ ≤ molloyReedConst k * (Δ : ℝ) ^ (1 - (k : ℝ)⁻¹) * (Real.log (Δ : ℝ)) ^ 4 := by
            refine mul_le_mul
              (mul_le_mul hc_ge hrpow_ge1 zero_le_one (molloyReedConst_nonneg k))
              hlog4_ge (pow_nonneg hlog2_pos.le 4)
              (mul_nonneg (molloyReedConst_nonneg k) (by positivity))
    linarith [show (0 : ℝ) ≤ Δ by positivity]

end IterativeNibbleProof

/-- Definitional unfolding of `TauCeti.UniformHypergraph.stepErrCoeff`. -/
@[scoped simp]
theorem stepErrCoeff_def (k : ℕ) :
    stepErrCoeff k =
      4 * (2 ^ k : ℝ) * Real.sqrt (160 * nibbleConcConst k) + 2 * nibbleExpError k + 2 :=
  rfl

end TauCeti.UniformHypergraph
