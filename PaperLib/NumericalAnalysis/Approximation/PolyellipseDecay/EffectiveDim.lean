module

public import PaperLib.Analysis.IntegralEquation.Compact
public import PaperLib.Analysis.OperatorIdeal.HilbertSchmidtTrace
public import PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.SingularDecay
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Basic

import PaperLib.Analysis.IntegralEquation.HilbertSchmidt
import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Polylogarithmic Ridge Effective Dimension and Positive/Obstruction Witnesses

This module proves polylogarithmic effective-dimension bounds from stretched-exponential decay
(`PaperLib.NumericalAnalysis.Approximation.PolyellipseDecay.SingularDecay`) and provides
operator-trace corollaries and concrete witnesses:

1. **Abstract sequence bound (`Real.tsum_div_add_le_log_pow_of_exp_decay`)**: integer-shell
   partitioning over $[k^d, (k + 1)^d)$ gives summability and
   $\sum_{j=0}^\infty \tau_j / (\tau_j + \ell) \le C_2 (1 + \log(C_1 / \ell))^d$ for all
   $\ell \in (0, C_1]$.
2. **Operator corollaries (`namespace MeasureTheory`)**: for integral operators with
   polyellipse-analytic kernels, establishes `tsum_singularValue_div_add_le_log_pow_of_polyellipse`,
   trace-class finiteness `nuclearENorm_lt_top_of_polyellipse`, and—for positive operators—the
   exact resolvent trace identity and bound `operatorTrace_comp_inv_le_log_pow_of_polyellipse`.
3. **Witnesses**:
   - Positive witness on $[0, 1]^2$ (`d = 2`) with constant kernel $k \equiv 1$.
   - Pole obstruction $(z - 2)^{-1}$ inside `Complex.bernsteinEllipse 4`.
   - Harmonic-sequence obstruction showing divergence and failure of any polylogarithmic bound.

## Main declarations

* `Real.tsum_div_add_le_log_pow_of_exp_decay`
* `MeasureTheory.tsum_singularValue_div_add_le_log_pow_of_polyellipse`
* `MeasureTheory.nuclearENorm_lt_top_of_polyellipse`
* `MeasureTheory.operatorTrace_comp_inv_le_log_pow_of_polyellipse`
* `MeasureTheory.exists_polyellipse_decay_unitSquare_witness`
* `Complex.not_differentiableOn_inv_sub_two_bernsteinEllipse`
* `Real.not_summable_harmonic_ridge_and_not_log_pow`

## References

* Jiale Linghu, Yangshuai Wang, *Residual-Christoffel Sampling for Random Feature Collocation of
  Linear PDEs*, arXiv:2607.13382 (2026) (source licensed under CC0 1.0).
-/

public section

open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Polylogarithmic ridge effective dimension (sequences) -/

namespace Real

private lemma shell_sum_partition {d : ℕ} (f : ℕ → ℝ) (K r : ℕ) :
    ∑ j ∈ Finset.Ico ((K + 1) ^ d) ((K + 1 + r) ^ d), f j =
      ∑ m ∈ Finset.range r,
        ∑ j ∈ Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d), f j := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 : (K + 1) ^ d ≤ (K + 1 + r) ^ d := Nat.pow_le_pow_left (by omega) d
    have h2 : (K + 1 + r) ^ d ≤ (K + 1 + (r + 1)) ^ d := Nat.pow_le_pow_left (by omega) d
    rw [← Finset.sum_Ico_consecutive f h1 h2, ih, Finset.sum_range_succ,
      show K + 1 + (r + 1) = K + 1 + r + 1 by omega]

private lemma nat_pow_add_le_mul_pow (K m d : ℕ) :
    (K + 2 + m) ^ d ≤ (K + 1) ^ d * (m + 2) ^ d := by
  rw [← Nat.mul_pow]
  refine Nat.pow_le_pow_left ?_ d
  nlinarith

private lemma summable_add_two_pow_mul_exp (d : ℕ) {c₁ : ℝ} (hc₁ : 0 < c₁) :
    Summable (fun m : ℕ ↦ ((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m) := by
  have hq_nn : 0 ≤ Real.exp (-c₁) := (Real.exp_pos _).le
  have hq_lt : Real.exp (-c₁) < 1 := Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hc₁)
  have hq_norm : ‖Real.exp (-c₁)‖ < 1 := by rwa [Real.norm_of_nonneg hq_nn]
  have hs1 : Summable (fun m : ℕ ↦ (2 : ℝ) ^ d * ((m : ℝ) ^ d * (Real.exp (-c₁)) ^ m)) :=
    (summable_pow_mul_geometric_of_norm_lt_one d hq_norm).mul_left ((2 : ℝ) ^ d)
  have hs2 : Summable (fun m : ℕ ↦ (2 : ℝ) ^ d * ((2 : ℝ) ^ d * (Real.exp (-c₁)) ^ m)) :=
    ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left ((2 : ℝ) ^ d)).mul_left ((2 : ℝ) ^ d)
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun m ↦ ?_) (hs1.add hs2)
  have hpow : ((m : ℝ) + 2) ^ d ≤ (2 : ℝ) ^ d * ((m : ℝ) ^ d + (2 : ℝ) ^ d) := by
    rcases le_total (m : ℝ) 2 with hm | hm
    · calc ((m : ℝ) + 2) ^ d ≤ (2 * 2 : ℝ) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = (2 : ℝ) ^ d * (2 : ℝ) ^ d := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ d * ((m : ℝ) ^ d + (2 : ℝ) ^ d) := by
          gcongr; exact le_add_of_nonneg_left (by positivity)
    · calc ((m : ℝ) + 2) ^ d ≤ (2 * (m : ℝ)) ^ d :=
          pow_le_pow_left₀ (by positivity) (by linarith) d
        _ = (2 : ℝ) ^ d * (m : ℝ) ^ d := by rw [mul_pow]
        _ ≤ (2 : ℝ) ^ d * ((m : ℝ) ^ d + (2 : ℝ) ^ d) := by
          gcongr; exact le_add_of_nonneg_right (by positivity)
  have hstep : ((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m ≤
      ((2 : ℝ) ^ d * ((m : ℝ) ^ d + (2 : ℝ) ^ d)) * (Real.exp (-c₁)) ^ m :=
    mul_le_mul_of_nonneg_right hpow (pow_nonneg hq_nn m)
  refine hstep.trans_eq ?_
  ring

/-- **Polylogarithmic ridge effective dimension**: for $d \ge 1$, $C_1 > 0$, $c_1 > 0$, and any
nonnegative sequence $\tau : \mathbb{N} \to \mathbb{R}$ satisfying
$\tau_j \le C_1 \exp(-c_1 (j + 1)^{1/d})$, there exists $C_2 > 0$ depending only on $(c_1, d)$
such that for every $\ell \in (0, C_1]$, the series $\sum_{j=0}^\infty \tau_j / (\tau_j + \ell)$
is summable and bounded by $C_2 (1 + \log(C_1 / \ell))^d$. -/
theorem tsum_div_add_le_log_pow_of_exp_decay {d : ℕ} (hd : 1 ≤ d) {C₁ c₁ : ℝ}
    (hC₁ : 0 < C₁) (hc₁ : 0 < c₁) (τ : ℕ → ℝ)
    (hτ : ∀ j : ℕ, 0 ≤ τ j ∧ τ j ≤ C₁ * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹))) :
    ∃ C₂ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ C₁ →
      Summable (fun j : ℕ ↦ τ j / (τ j + ℓ)) ∧
        ∑' j : ℕ, τ j / (τ j + ℓ) ≤ C₂ * (1 + Real.log (C₁ / ℓ)) ^ d := by
  have hs_tail := summable_add_two_pow_mul_exp d hc₁
  let M : ℝ := ∑' m : ℕ, ((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m
  have hM_nn : 0 ≤ M := tsum_nonneg fun _ ↦ by positivity
  let C₂ : ℝ := (max 1 c₁⁻¹) ^ d * (1 + M)
  have hC₂_pos : 0 < C₂ := by
    have h1 : (1 : ℝ) ≤ max 1 c₁⁻¹ := le_max_left _ _
    have h2 : (1 : ℝ) ≤ (max 1 c₁⁻¹) ^ d := one_le_pow₀ h1
    nlinarith
  refine ⟨C₂, hC₂_pos, fun ℓ hℓ0 hℓ1 ↦ ?_⟩
  let R : ℝ := Real.log (C₁ / ℓ)
  have hR_nn : 0 ≤ R := Real.log_nonneg ((one_le_div hℓ0).mpr hℓ1)
  let K : ℕ := Nat.floor (R / c₁)
  have hK_le : (K : ℝ) ≤ R / c₁ := Nat.floor_le (div_nonneg hR_nn hc₁.le)
  have hR_lt : R < c₁ * ((K : ℝ) + 1) := by
    have hlt := Nat.lt_floor_add_one (R / c₁)
    exact (div_lt_iff₀' hc₁).mp hlt
  let f : ℕ → ℝ := fun j ↦ τ j / (τ j + ℓ)
  have hf_nn : 0 ≤ f := fun j ↦ div_nonneg (hτ j).1 (by linarith [(hτ j).1])
  have hf_le_one : ∀ j, f j ≤ 1 := fun j ↦
    div_le_one_of_le₀ (by linarith [(hτ j).1]) (by linarith [(hτ j).1])
  have hsum_le : ∀ s : Finset ℕ, ∑ j ∈ s, f j ≤ C₂ * (1 + R) ^ d := fun s ↦ by
    let N : ℕ := max K (s.sup id + 1)
    have hKN : K ≤ N := le_max_left _ _
    have hs_sub : s ⊆ Finset.range ((N + 1) ^ d) := fun j hj ↦ by
      have hj_le : j ≤ s.sup id := Finset.le_sup (f := id) hj
      have hj_lt : j < N + 1 := lt_of_le_of_lt hj_le (by omega)
      have hpow_ge : N + 1 ≤ (N + 1) ^ d := Nat.le_self_pow (by omega) (N + 1)
      exact Finset.mem_range.mpr (lt_of_lt_of_le hj_lt hpow_ge)
    have hKN_pow : (K + 1) ^ d ≤ (N + 1) ^ d := Nat.pow_le_pow_left (by omega) d
    have hs_range : ∑ j ∈ s, f j ≤ ∑ j ∈ Finset.range ((N + 1) ^ d), f j :=
      Finset.sum_le_sum_of_subset_of_nonneg hs_sub fun j _ _ ↦ hf_nn j
    have hsplit : ∑ j ∈ Finset.range ((N + 1) ^ d), f j =
        (∑ j ∈ Finset.range ((K + 1) ^ d), f j) +
          ∑ j ∈ Finset.Ico ((K + 1) ^ d) ((N + 1) ^ d), f j :=
      (Finset.sum_range_add_sum_Ico f hKN_pow).symm
    have hcore : ∑ j ∈ Finset.range ((K + 1) ^ d), f j ≤ ((K + 1 : ℕ) ^ d : ℝ) := by
      calc ∑ j ∈ Finset.range ((K + 1) ^ d), f j
          ≤ ∑ _ ∈ Finset.range ((K + 1) ^ d), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ hf_le_one j
        _ = ((K + 1 : ℕ) ^ d : ℝ) := by simp
    have htail_shells : ∑ j ∈ Finset.Ico ((K + 1) ^ d) ((N + 1) ^ d), f j ≤
        ((K + 1 : ℕ) ^ d : ℝ) * M := by
      have hN_eq : N + 1 = K + 1 + (N - K) := by omega
      rw [hN_eq, shell_sum_partition f K (N - K)]
      have hshell_bound : ∀ m ∈ Finset.range (N - K),
          ∑ j ∈ Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d), f j ≤
            ((K + 1 : ℕ) ^ d : ℝ) * (((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m) := fun m _ ↦ by
        have hterm_m : ∀ j ∈ Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d),
            f j ≤ (Real.exp (-c₁)) ^ m := fun j hj ↦ by
          have hj_ge : (K + 1 + m) ^ d ≤ j := (Finset.mem_Ico.mp hj).1
          have hj_cast : ((K + 1 + m : ℝ) ^ d) ≤ ((j + 1 : ℕ) : ℝ) := by
            exact_mod_cast hj_ge.trans (Nat.le_succ j)
          have hrpow_ge : (K + 1 + m : ℝ) ≤ ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) := by
            calc (K + 1 + m : ℝ)
                = ((K + 1 + m : ℝ) ^ d) ^ ((d : ℝ)⁻¹) :=
                  (Real.pow_rpow_inv_natCast (by positivity) (by omega)).symm
              _ ≤ ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹) :=
                  Real.rpow_le_rpow (by positivity) hj_cast (by positivity)
          have hC₁_div : C₁ / ℓ = Real.exp R := (Real.exp_log (div_pos hC₁ hℓ0)).symm
          have hexp_split : Real.exp (-c₁ * (K + 1 + m : ℝ)) =
              Real.exp (-c₁ * ((K : ℝ) + 1)) * (Real.exp (-c₁)) ^ m := by
            rw [← exp_natCast_mul, ← Real.exp_add]
            congr 1
            ring
          calc f j ≤ τ j / ℓ := div_le_div_of_nonneg_left (hτ j).1 hℓ0 (by linarith [(hτ j).1])
            _ ≤ (C₁ / ℓ) * Real.exp (-c₁ * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) := by
                rw [div_mul_eq_mul_div]
                exact div_le_div_of_nonneg_right (hτ j).2 hℓ0.le
            _ ≤ (C₁ / ℓ) * Real.exp (-c₁ * (K + 1 + m : ℝ)) :=
                mul_le_mul_of_nonneg_left
                  (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hrpow_ge (by linarith)))
                  (div_pos hC₁ hℓ0).le
            _ = Real.exp (R - c₁ * ((K : ℝ) + 1)) * (Real.exp (-c₁)) ^ m := by
                rw [hC₁_div, hexp_split, ← mul_assoc, ← Real.exp_add]
                congr 2
                ring
            _ ≤ 1 * (Real.exp (-c₁)) ^ m := by
                gcongr
                rw [Real.exp_le_one_iff]
                linarith
            _ = (Real.exp (-c₁)) ^ m := one_mul _
        have hcard : ((Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d)).card : ℝ) ≤
            ((K + 1 : ℕ) ^ d : ℝ) * ((m + 2 : ℝ) ^ d) := by
          rw [Nat.card_Ico, show K + 1 + m + 1 = K + 2 + m by omega]
          have hnat : (K + 2 + m) ^ d - (K + 1 + m) ^ d ≤ (K + 1) ^ d * (m + 2) ^ d :=
            (Nat.sub_le _ _).trans (nat_pow_add_le_mul_pow K m d)
          exact_mod_cast hnat
        calc ∑ j ∈ Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d), f j
            ≤ ∑ _ ∈ Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d), (Real.exp (-c₁)) ^ m :=
              Finset.sum_le_sum hterm_m
          _ = ((Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d)).card : ℝ) *
                (Real.exp (-c₁)) ^ m := by simp
          _ ≤ (((K + 1 : ℕ) ^ d : ℝ) * ((m + 2 : ℝ) ^ d)) * (Real.exp (-c₁)) ^ m :=
              mul_le_mul_of_nonneg_right hcard (pow_nonneg (Real.exp_pos _).le m)
          _ = ((K + 1 : ℕ) ^ d : ℝ) * (((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m) := by ring
      calc ∑ m ∈ Finset.range (N - K),
              ∑ j ∈ Finset.Ico ((K + 1 + m) ^ d) ((K + 1 + m + 1) ^ d), f j
          ≤ ∑ m ∈ Finset.range (N - K),
              ((K + 1 : ℕ) ^ d : ℝ) * (((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m) :=
            Finset.sum_le_sum hshell_bound
        _ = ((K + 1 : ℕ) ^ d : ℝ) *
              ∑ m ∈ Finset.range (N - K), ((m + 2 : ℝ) ^ d) * (Real.exp (-c₁)) ^ m := by
            rw [← Finset.mul_sum]
        _ ≤ ((K + 1 : ℕ) ^ d : ℝ) * M := by
            gcongr
            exact hs_tail.sum_le_tsum (Finset.range (N - K)) fun m _ ↦ by positivity
    have hK_bound : ((K + 1 : ℕ) ^ d : ℝ) ≤ (max 1 c₁⁻¹) ^ d * (1 + R) ^ d := by
      have hK1 : ((K + 1 : ℕ) : ℝ) ≤ max 1 c₁⁻¹ * (1 + R) := by
        calc ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
          _ ≤ R / c₁ + 1 := by linarith
          _ = 1 + c₁⁻¹ * R := by rw [div_eq_inv_mul]; ring
          _ ≤ max 1 c₁⁻¹ * 1 + max 1 c₁⁻¹ * R :=
              add_le_add (by simp)
                (mul_le_mul_of_nonneg_right (le_max_right _ _) hR_nn)
          _ = max 1 c₁⁻¹ * (1 + R) := by ring
      have hpow := pow_le_pow_left₀ (by positivity) hK1 d
      rw [mul_pow] at hpow
      exact_mod_cast hpow
    calc ∑ j ∈ s, f j
        ≤ ((K + 1 : ℕ) ^ d : ℝ) + ((K + 1 : ℕ) ^ d : ℝ) * M :=
          hs_range.trans (hsplit ▸ add_le_add hcore htail_shells)
      _ = ((K + 1 : ℕ) ^ d : ℝ) * (1 + M) := by ring
      _ ≤ ((max 1 c₁⁻¹) ^ d * (1 + R) ^ d) * (1 + M) :=
          mul_le_mul_of_nonneg_right hK_bound (by positivity)
      _ = C₂ * (1 + R) ^ d := by dsimp only [C₂]; ring
  exact ⟨summable_of_sum_le hf_nn hsum_le, Real.tsum_le_of_sum_le hf_nn hsum_le⟩

end Real

/-! ### 2. Operator effective-dimension and trace-class corollaries -/

namespace MeasureTheory

section EffectiveDimension

/-- **Polylogarithmic singular-value effective-dimension bound for analytic integral operators**:
under the polyellipse analyticity hypotheses of `singularValue_le_exp_neg_rpow_of_polyellipse`,
with $C_1 = ((\rho + 1)/(\rho - 1))^d C_k \rho$, there exists $C_2 > 0$ such that for all
$\ell \in (0, C_1]$, the ridge-weighted singular-value series is summable and bounded by
$C_2 (1 + \log(C_1 / \ell))^d$. -/
theorem tsum_singularValue_div_add_le_log_pow_of_polyellipse {d : ℕ} (hd : 1 ≤ d)
    (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) {ρ C_k : ℝ} (hρ : 1 < ρ) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k)) :
    let T := hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))
    let C₁ : ℝ := ((ρ + 1) / (ρ - 1)) ^ d * C_k * ρ
    ∃ C₂ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ C₁ →
      Summable (fun j : ℕ ↦ (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ)) ∧
        ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ) ≤
          C₂ * (1 + Real.log (C₁ / ℓ)) ^ d := by
  intro T C₁
  have hdec :=
    singularValue_le_exp_neg_rpow_of_polyellipse hd a b hab Ω hΩ μ hμΩ hk hρ hCk hanalytic
  exact Real.tsum_div_add_le_log_pow_of_exp_decay hd hdec.1 hdec.2.1
    (fun j ↦ (T.singularValue j : ℝ)) fun j ↦ ⟨NNReal.coe_nonneg _, hdec.2.2 j⟩

/-- **Trace-class membership of analytic Hilbert–Schmidt integral operators**: under the
polyellipse analyticity hypotheses of `singularValue_le_exp_neg_rpow_of_polyellipse`,
$T = \mathcal{T}_k$ has finite nuclear norm (`T.nuclearENorm < ⊤`). -/
theorem nuclearENorm_lt_top_of_polyellipse {d : ℕ} (hd : 1 ≤ d)
    (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) {ρ C_k : ℝ} (hρ : 1 < ρ) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k)) :
    (hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))).nuclearENorm < ⊤ := by
  let T := hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))
  let C₁ : ℝ := ((ρ + 1) / (ρ - 1)) ^ d * C_k * ρ
  have hdec :=
    singularValue_le_exp_neg_rpow_of_polyellipse hd a b hab Ω hΩ μ hμΩ hk hρ hCk hanalytic
  obtain ⟨_, _, hC₁_bound⟩ := tsum_singularValue_div_add_le_log_pow_of_polyellipse
    hd a b hab Ω hΩ μ hμΩ hk hρ hCk hanalytic
  have hsum_C₁ :
      Summable (fun j : ℕ ↦ (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + C₁)) :=
    (hC₁_bound C₁ hdec.1 le_rfl).1
  have hsum_real : Summable (fun j : ℕ ↦ (T.singularValue j : ℝ)) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ NNReal.coe_nonneg _) (fun j ↦ ?_)
      (hsum_C₁.mul_left (2 * C₁))
    have hτ_le : (T.singularValue j : ℝ) ≤ C₁ := by
      refine (hdec.2.2 j).trans ?_
      have hneg : -((Real.log ρ / 3) * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) ≤ 0 :=
        neg_nonpos.mpr (mul_nonneg hdec.2.1.le (by positivity))
      have hexp : Real.exp (-(Real.log ρ / 3) * ((j + 1 : ℕ) : ℝ) ^ ((d : ℝ)⁻¹)) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        linarith
      exact mul_le_of_le_one_right hdec.1.le hexp
    have hden_pos : 0 < (T.singularValue j : ℝ) + C₁ := by positivity
    rw [mul_div_assoc', le_div_iff₀ hden_pos]
    nlinarith [NNReal.coe_nonneg (T.singularValue j)]
  exact lt_of_le_of_ne le_top
    ((T.nuclearENorm_ne_top_iff_summable).2 (NNReal.summable_coe.mp hsum_real))

/-- **Operator-trace ridge effective dimension for positive analytic integral operators**: if in
addition $T = \mathcal{T}_k$ is positive on $L^2(\mu)$, then $T + \ell I$ is invertible for every
$\ell > 0$, $(T(T + \ell I)^{-1})$ is positive and trace-class with operator trace equal to
$\sum_j \sigma_j(T) / (\sigma_j(T) + \ell)$, and consequently
$\mathrm{tr}(T(T + \ell I)^{-1}) \le C_2 (1 + \log(C_1 / \ell))^d$ for all $\ell \in (0, C_1]$. -/
theorem operatorTrace_comp_inv_le_log_pow_of_polyellipse {d : ℕ} (hd : 1 ≤ d)
    (a b : Fin d → ℝ) (hab : ∀ i, a i < b i) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (hΩ : Ω ⊆ {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc (a i) (b i)})
    (μ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure μ] (hμΩ : μ Ωᶜ = 0)
    {k : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)) {ρ C_k : ℝ} (hρ : 1 < ρ) (hCk : 0 < C_k)
    (hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin d → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b ρ) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a b ρ, ‖F ξ‖ ≤ C_k))
    (hT_pos : (hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))).IsPositive) :
    let T := hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))
    let C₁ : ℝ := ((ρ + 1) / (ρ - 1)) ^ d * C_k * ρ
    T.operatorTrace = T.nuclearENorm.toReal ∧
      ∃ C₂ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ C₁ →
        ∃ R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ,
          (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) ∘L R = ContinuousLinearMap.id ℝ _ ∧
          R ∘L (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) = ContinuousLinearMap.id ℝ _ ∧
          (T ∘L R).IsPositive ∧ (T ∘L R).nuclearENorm < ⊤ ∧
          (T ∘L R).operatorTrace =
            ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ) ∧
          (T ∘L R).operatorTrace ≤ C₂ * (1 + Real.log (C₁ / ℓ)) ^ d := by
  intro T C₁
  have hT_fin : T.nuclearENorm < ⊤ :=
    nuclearENorm_lt_top_of_polyellipse hd a b hab Ω hΩ μ hμΩ hk hρ hCk hanalytic
  have hT_trace : T.operatorTrace = T.nuclearENorm.toReal :=
    PaperLib.ContinuousLinearMap.operatorTrace_eq_nuclearENorm_real_of_isPositive hT_pos hT_fin
  obtain ⟨C₂, hC₂_pos, hbound⟩ := tsum_singularValue_div_add_le_log_pow_of_polyellipse
    hd a b hab Ω hΩ μ hμΩ hk hρ hCk hanalytic
  refine ⟨hT_trace, C₂, hC₂_pos, fun ℓ hℓ0 hℓ1 ↦ ?_⟩
  have hunit : IsUnit (T + ℓ • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) := by
    refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _
      (c := ⟨ℓ, hℓ0.le⟩) hℓ0 fun v ↦ ?_
    have hTv : 0 ≤ ⟪T v, v⟫_ℝ := by simpa using hT_pos.re_inner_nonneg_left v
    calc ‖v‖ ^ 2 * ((⟨ℓ, hℓ0.le⟩ : ℝ≥0) : ℝ)
        ≤ ⟪T v, v⟫_ℝ + ℓ * ⟪v, v⟫_ℝ := by
          rw [real_inner_self_eq_norm_sq, mul_comm]
          exact le_add_of_nonneg_left hTv
      _ = ⟪(T + ℓ • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) v, v⟫_ℝ := by
          simp [inner_add_left, real_inner_smul_left]
      _ ≤ ‖⟪(T + ℓ • (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) v, v⟫_ℝ‖ :=
          Real.le_norm_self _
  let R : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ↑(hunit.unit⁻¹)
  have hTR1 : (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) ∘L R =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
    change (hunit.unit : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) * R = 1
    simp [R]
  have hRT1 : R ∘L (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) =
      ContinuousLinearMap.id ℝ (Lp ℝ 2 μ) := by
    change R * (hunit.unit : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) = 1
    simp [R]
  have hT_sym : ∀ x y : Lp ℝ 2 μ, ⟪T x, y⟫_ℝ = ⟪x, T y⟫_ℝ := hT_pos.isSymmetric
  have hTR_pos : (T ∘L R).IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    have hR_symm : ∀ u v : Lp ℝ 2 μ, ⟪R u, v⟫_ℝ = ⟪u, R v⟫_ℝ := fun u v ↦ by
      let A := T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)
      have hA_symm : ∀ x y : Lp ℝ 2 μ, ⟪A x, y⟫_ℝ = ⟪x, A y⟫_ℝ := fun x y ↦ by
        simp only [A, add_apply, smul_apply, ContinuousLinearMap.id_apply, inner_add_left,
          inner_add_right, real_inner_smul_left, real_inner_smul_right]
        rw [hT_sym x y]
      have hAR1 : ∀ x : Lp ℝ 2 μ, A (R x) = x := fun x ↦ by
        simpa [A] using DFunLike.congr_fun hTR1 x
      have h := hA_symm (R u) (R v)
      rw [hAR1 u, hAR1 v] at h
      exact h.symm
    have hcomm : T ∘L R = R ∘L T := by
      ext v : 1
      have hinj : Function.Injective (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) := by
        intro x y hxy
        have h1 := congrArg R hxy
        have hRA : ∀ z : Lp ℝ 2 μ, R ((T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) z) = z :=
          fun z ↦ DFunLike.congr_fun hRT1 z
        exact (hRA x).symm.trans (h1.trans (hRA y))
      apply hinj
      have hAR1 : ∀ x : Lp ℝ 2 μ, (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (R x) = x :=
        fun x ↦ DFunLike.congr_fun hTR1 x
      simp only [ContinuousLinearMap.comp_apply]
      calc (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (T (R v))
          = T ((T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (R v)) := by
              simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add, map_smul]
        _ = T v := by rw [hAR1 v]
        _ = (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (R (T v)) := (hAR1 (T v)).symm
    have hTR_adj : IsSelfAdjoint (T ∘L R) := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro u v
      calc ⟪(T ∘L R) u, v⟫_ℝ = ⟪R u, T v⟫_ℝ := by
            simp only [ContinuousLinearMap.comp_apply]; exact hT_sym _ _
        _ = ⟪u, R (T v)⟫_ℝ := hR_symm u (T v)
        _ = ⟪u, (T ∘L R) v⟫_ℝ := by rw [← ContinuousLinearMap.comp_apply, ← hcomm]
    refine ⟨hTR_adj, fun v ↦ ?_⟩
    have hv_eq : v = T (R v) + ℓ • R v := by
      have h1 := DFunLike.congr_fun hTR1 v
      simpa using h1.symm
    have hTv_nn : 0 ≤ ⟪T (R v), R v⟫_ℝ := by simpa using hT_pos.re_inner_nonneg_left (R v)
    change 0 ≤ ⟪T (R v), v⟫_ℝ
    nth_rw 2 [hv_eq]
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hℓ0.le hTv_nn)
  have hTR_fin : (T ∘L R).nuclearENorm < ⊤ := by
    have hid : ‖ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 ContinuousLinearMap.norm_id_le
    have hle : (T ∘L R).nuclearENorm ≤ ‖ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)‖ₑ *
        T.nuclearENorm * ‖R‖ₑ :=
      ContinuousLinearMap.nuclearENorm_comp_comp_le (ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) T R
    exact hle.trans_lt (ENNReal.mul_lt_top
      (ENNReal.mul_lt_top (hid.trans_lt ENNReal.one_lt_top) hT_fin) eNorm_lt_top)
  have hTc : IsCompactOperator T := isCompactOperator_hilbertSchmidtIntegralCLM _
  obtain ⟨s, e, ν, he_coe, hev⟩ :=
    ContinuousLinearMap.exists_hilbertBasis_forall_hasEigenvector hTc hT_pos.isSymmetric
  have hTe : ∀ i : s, T (e i) = ν i • e i := fun i ↦ by
    rw [he_coe]; exact (hev i).apply_eq_smul
  have hν_nn : ∀ i : s, 0 ≤ ν i := fun i ↦ by
    have h1 := hT_pos.re_inner_nonneg_left (e i)
    rw [hTe i, real_inner_smul_left, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one] at h1
    simpa using h1
  have hTRe : ∀ i : s, (T ∘L R) (e i) = (ν i / (ν i + ℓ)) • e i := fun i ↦ by
    have hden : ν i + ℓ ≠ 0 := by linarith [hν_nn i]
    have hAe : (T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (e i) = (ν i + ℓ) • e i := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, hTe i, add_smul]
    have hRe : R (e i) = (ν i + ℓ)⁻¹ • e i := by
      have h1 := congrArg R hAe
      have hRA : R ((T + ℓ • ContinuousLinearMap.id ℝ (Lp ℝ 2 μ)) (e i)) = e i :=
        DFunLike.congr_fun hRT1 (e i)
      rw [hRA, map_smul] at h1
      have h2 := congrArg ((ν i + ℓ)⁻¹ • ·) h1
      rw [smul_smul, inv_mul_cancel₀ hden, one_smul] at h2
      exact h2.symm
    rw [ContinuousLinearMap.comp_apply, hRe, map_smul, hTe i, smul_smul, mul_comm,
      ← div_eq_mul_inv]
  have hTR_mem : T ∘L R ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
        (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
    rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
      TauCeti.OperatorIdealFamily.operatorGauge_apply, TauCeti.OperatorIdealFamily.gauge_traceClass]
  have hdiag : (T ∘L R).operatorTrace = ∑' i : s, ν i / (ν i + ℓ) := by
    rw [← ContinuousLinearMap.tsum_inner_apply_eq_operatorTrace_of_mem_traceClass hTR_mem e]
    refine tsum_congr fun i ↦ ?_
    rw [hTRe i, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
      mul_one]
  have hT_orth : Pairwise fun i j : s ↦ ⟪T (e i), T (e j)⟫_ℝ = 0 := fun i j hij ↦ by
    dsimp only
    rw [hTe i, hTe j, real_inner_smul_left, real_inner_smul_right,
      e.orthonormal.inner_eq_zero hij, mul_zero, mul_zero]
  have hnorm_ν : ∀ i : s, ‖T (e i)‖ = ν i := fun i ↦ by
    rw [hTe i, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hν_nn i), e.orthonormal.1 i, mul_one]
  have hν_null : Filter.Tendsto ν Filter.cofinite (𝓝 0) := by
    simpa only [hnorm_ν] using e.orthonormal.tendsto_norm_apply_cofinite hTc
  have hsing_rearr : ∀ j : ℕ, (T.singularValue j : ℝ) = TauCeti.decreasingRearrangement ν j :=
    fun j ↦ by simpa only [hnorm_ν] using e.singularValue_eq_decreasingRearrangement hT_orth j
  let Φ : ℝ≥0∞ → ℝ≥0∞ := fun x ↦ if x = ⊤ then 1 else x / (x + ENNReal.ofReal ℓ)
  have hΦ_mono : Monotone Φ := fun x y hxy ↦ by
    dsimp only [Φ]
    by_cases hx : x = ⊤ <;> by_cases hy : y = ⊤
    · simp [hx, hy]
    · exact (hy (top_le_iff.mp (hx ▸ hxy))).elim
    · simp only [ite_eq_right hx, ite_eq_left hy]
      exact ENNReal.div_le_of_le_mul (by rw [one_mul]; exact le_self_add)
    · simp only [ite_eq_right hx, ite_eq_right hy]
      rw [← ENNReal.ofReal_toReal hx, ← ENNReal.ofReal_toReal hy,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hℓ0.le,
        ← ENNReal.ofReal_add ENNReal.toReal_nonneg hℓ0.le,
        ← ENNReal.ofReal_div_of_pos (by positivity),
        ← ENNReal.ofReal_div_of_pos (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hxy' : x.toReal ≤ y.toReal := ENNReal.toReal_mono hy hxy
      have hden_x : 0 < x.toReal + ℓ := by linarith [ENNReal.toReal_nonneg (a := x)]
      have hden_y : 0 < y.toReal + ℓ := by linarith [ENNReal.toReal_nonneg (a := y)]
      rw [div_le_div_iff₀ hden_x hden_y]
      nlinarith
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hequi := TauCeti.tsum_comp_ofReal_decreasingRearrangement hν_nn hν_null hΦ_mono hΦ0
  have hΦ_ofReal : ∀ r : ℝ, 0 ≤ r →
      Φ (ENNReal.ofReal r) = ENNReal.ofReal (r / (r + ℓ)) := fun r hr ↦ by
    dsimp only [Φ]
    rw [ite_eq_right ENNReal.ofReal_ne_top, ← ENNReal.ofReal_add hr hℓ0.le,
      ENNReal.ofReal_div_of_pos (by linarith)]
  have hsum_s : Summable (fun i : s ↦ ν i / (ν i + ℓ)) := by
    have hT_mem : T ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge
          (Lp ℝ 2 μ) (Lp ℝ 2 μ)).finiteSubmodule := by
      rwa [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
    have hdiagT := ContinuousLinearMap.summable_norm_inner_apply_of_mem_traceClass hT_mem e
    have hsum_ν : Summable ν := by
      refine Summable.of_nonneg_of_le hν_nn (fun i ↦ ?_) hdiagT
      rw [hTe i, real_inner_smul_right, real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow,
        mul_one, Real.norm_eq_abs, abs_of_nonneg (hν_nn i)]
    refine Summable.of_nonneg_of_le (fun i ↦ div_nonneg (hν_nn i) (by linarith [hν_nn i]))
      (fun i ↦ ?_) (hsum_ν.mul_left ℓ⁻¹)
    rw [← div_eq_inv_mul]
    exact div_le_div_of_nonneg_left (hν_nn i) hℓ0 (by linarith [hν_nn i])
  have htsum_eq : ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ) =
      ∑' i : s, ν i / (ν i + ℓ) := by
    have hlhs : ∑' j : ℕ, Φ (ENNReal.ofReal (TauCeti.decreasingRearrangement ν j)) =
        ENNReal.ofReal (∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun j ↦ div_nonneg (NNReal.coe_nonneg _) (by positivity))
        (hbound ℓ hℓ0 hℓ1).1]
      refine tsum_congr fun j ↦ ?_
      rw [← hsing_rearr j, hΦ_ofReal _ (NNReal.coe_nonneg _)]
    have hrhs : ∑' i : s, Φ (ENNReal.ofReal (ν i)) =
        ENNReal.ofReal (∑' i : s, ν i / (ν i + ℓ)) := by
      rw [ENNReal.ofReal_tsum_of_nonneg
        (fun i ↦ div_nonneg (hν_nn i) (by linarith [hν_nn i])) hsum_s]
      exact tsum_congr fun i ↦ hΦ_ofReal (ν i) (hν_nn i)
    rw [hlhs, hrhs] at hequi
    exact (ENNReal.ofReal_eq_ofReal_iff
      (tsum_nonneg fun j ↦ div_nonneg (NNReal.coe_nonneg _) (by positivity))
      (tsum_nonneg fun i ↦ div_nonneg (hν_nn i) (by linarith [hν_nn i]))).mp hequi
  have htrace_eq_sum : (T ∘L R).operatorTrace =
      ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ) :=
    hdiag.trans htsum_eq.symm
  exact ⟨R, hTR1, hRT1, hTR_pos, hTR_fin, htrace_eq_sum,
    htrace_eq_sum ▸ (hbound ℓ hℓ0 hℓ1).2⟩

end EffectiveDimension

end MeasureTheory

/-! ### 3. Positive and Pole-Obstruction Witnesses -/

section Witnesses

namespace MeasureTheory

/-- **Positive witness on $[0, 1]^2$**: with the product Lebesgue probability measure on
$[0, 1]^2 \subset \mathbb{R}^2$ ($d = 2$) and constant kernel $k(x, y) \equiv 1$, the integral
operator $T = \mathcal{T}_k$ satisfies $T \ne 0$, $\sigma_0(T) = 1 > 0$, positivity, stretched-
exponential singular-value decay, and polylogarithmic ridge effective dimension. -/
theorem exists_polyellipse_decay_unitSquare_witness :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}
    let μ₀ : Measure (Fin 2 → ℝ) :=
      Measure.pi (fun _ : Fin 2 ↦ volume.restrict (Set.Icc (0 : ℝ) 1))
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := μ₀.map (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    let k : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1
    ∃ (_ : IsProbabilityMeasure μ) (hk : MemLp (Function.uncurry k) 2 (μ.prod μ)),
      μ Ωᶜ = 0 ∧
        (∀ x' ∈ Ω, ∃ F : (Fin 2 → ℂ) → ℂ,
          DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b 2) ∧
            (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
            (∀ ξ ∈ Complex.bernsteinPolyellipse a b 2, ‖F ξ‖ ≤ 1)) ∧
        let T := hilbertSchmidtIntegralCLM (hk.toLp (Function.uncurry k))
        T ≠ 0 ∧ (T.singularValue 0 : ℝ) = 1 ∧ T.IsPositive ∧
          (∀ j : ℕ, (T.singularValue j : ℝ) ≤
            (18 : ℝ) * Real.exp (-(Real.log 2 / 3) * ((j + 1 : ℕ) : ℝ) ^ ((2 : ℝ)⁻¹))) ∧
          (∃ C₂ > 0, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 18 →
            Summable (fun j : ℕ ↦ (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ)) ∧
              ∑' j : ℕ, (T.singularValue j : ℝ) / ((T.singularValue j : ℝ) + ℓ) ≤
                C₂ * (1 + Real.log (18 / ℓ)) ^ 2) := by
  intro a b Ω μ₀ μ k
  let μ₁ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hunit_univ : μ₁ Set.univ = 1 := by simp [μ₁, Real.volume_Icc]
  let _ : IsProbabilityMeasure μ₁ := ⟨hunit_univ⟩
  let eLp : (Fin 2 → ℝ) → EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm
  have heLp_cont : Continuous eLp :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous
  have heLp_meas : Measurable eLp := heLp_cont.measurable
  let instProbμ : IsProbabilityMeasure μ := inferInstance
  have hΩ_meas : MeasurableSet Ω := by
    have hΩ_eq : Ω = ⋂ i : Fin 2, (fun x : EuclideanSpace ℝ (Fin 2) ↦ x i) ⁻¹' Set.Icc 0 1 := by
      ext x
      simp [Ω]
    rw [hΩ_eq]
    exact MeasurableSet.iInter fun i ↦
      measurableSet_Icc.preimage (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) i).measurable
  have hμΩ : μ Ωᶜ = 0 := by
    rw [Measure.map_apply heLp_meas hΩ_meas.compl]
    have hpre : eLp ⁻¹' Ωᶜ = (Set.univ.pi fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1)ᶜ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Icc]
      rfl
    rw [hpre, measure_compl (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc) (measure_ne_top _ _),
      measure_univ, Measure.pi_pi]
    have hIcc : μ₁ (Set.Icc (0 : ℝ) 1) = 1 := by simp [μ₁, Real.volume_Icc]
    simp [μ₁, hIcc]
  have hk : MemLp (Function.uncurry k) 2 (μ.prod μ) := memLp_const (1 : ℝ)
  let K : Lp ℝ 2 (μ.prod μ) := hk.toLp (Function.uncurry k)
  let T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := hilbertSchmidtIntegralCLM K
  have hab : ∀ i : Fin 2, a i < b i := fun _ ↦ zero_lt_one
  have hΩ_sub : Ω ⊆ {x : EuclideanSpace ℝ (Fin 2) | ∀ i, x i ∈ Set.Icc (a i) (b i)} :=
    fun _ hx ↦ hx
  have hanalytic : ∀ x' ∈ Ω, ∃ F : (Fin 2 → ℂ) → ℂ,
      DifferentiableOn ℂ F (Complex.bernsteinPolyellipse a b 2) ∧
        (∀ x ∈ Ω, F (Complex.ofRealVec x) = (k x x' : ℂ)) ∧
        (∀ ξ ∈ Complex.bernsteinPolyellipse a b 2, ‖F ξ‖ ≤ 1) := fun _ _ ↦
    ⟨fun _ ↦ 1, differentiableOn_const 1, fun _ _ ↦ rfl, fun _ _ ↦ by simp⟩
  have hdec := singularValue_le_exp_neg_rpow_of_polyellipse (by omega : 1 ≤ 2) a b hab Ω hΩ_sub
    μ hμΩ hk (by norm_num : (1 : ℝ) < 2) zero_lt_one hanalytic
  have hC₁_val : ((2 + 1 : ℝ) / (2 - 1)) ^ 2 * 1 * 2 = 18 := by norm_num
  obtain ⟨C₂, hC₂_pos, hdim⟩ := tsum_singularValue_div_add_le_log_pow_of_polyellipse
    (by omega : 1 ≤ 2) a b hab Ω hΩ_sub μ hμΩ hk (by norm_num : (1 : ℝ) < 2) zero_lt_one hanalytic
  rw [hC₁_val] at hdec hdim
  let u : Lp ℝ 2 μ := Lp.const 2 μ (1 : ℝ)
  have hu_norm : ‖u‖ = 1 := by
    rw [Lp.norm_const' 2 _ _ two_ne_zero ENNReal.ofNat_ne_top, Measure.real, measure_univ,
      ENNReal.toReal_one, Real.one_rpow, mul_one, norm_one]
  have hTu : T u = u := by
    refine hilbertSchmidtIntegralCLM_eq_iff.2 ?_
    filter_upwards [Measure.ae_ae_of_ae_prod hk.coeFn_toLp, Lp.coeFn_const 2 μ (1 : ℝ)]
      with x hxK hxu
    rw [hxu, Function.const_apply]
    have hint : ∫ y, K (x, y) * u y ∂μ = ∫ _ : EuclideanSpace ℝ (Fin 2), (1 : ℝ) ∂μ :=
      integral_congr_ae ((hxK.and (Lp.coeFn_const 2 μ (1 : ℝ))).mono fun y ⟨hyK, hyu⟩ ↦ by
        change K (x, y) * u y = 1
        rw [hyK, hyu, Function.const_apply, Function.uncurry_apply_pair]
        dsimp only [k]
        rw [mul_one])
    rw [hint, integral_const, probReal_univ, smul_eq_mul, mul_one]
  have hT_norm : ‖T‖ = 1 := by
    refine le_antisymm ?_ ?_
    · calc ‖T‖ ≤ ‖K‖ := norm_hilbertSchmidtIntegralCLM_apply_le K
        _ ≤ 1 := by
          have h := eLpNorm_le_of_ae_bound (p := 2) (Lp.aestronglyMeasurable K)
            (hk.coeFn_toLp.mono fun p hp ↦ by
              rw [hp, Function.uncurry_apply_pair]
              dsimp only [k]
              rw [norm_one])
          rw [measure_univ, ENNReal.one_rpow, one_mul] at h
          rw [Lp.norm_def]
          exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq (by simp)
    · have := T.le_opNorm u
      rw [hTu, hu_norm, mul_one] at this
      exact this
  have hT_ne : T ≠ 0 := fun h0 ↦ by
    have := hT_norm
    rw [h0, norm_zero] at this
    exact zero_ne_one this
  have hT_s0 : (T.singularValue 0 : ℝ) = 1 := by
    rw [ContinuousLinearMap.singularValue_zero, coe_nnNorm, hT_norm]
  have hT_pos : T.IsPositive := by
    rw [ContinuousLinearMap.isPositive_iff']
    have hinner : ∀ f g : Lp ℝ 2 μ, ⟪f, T g⟫_ℝ = (∫ x, f x ∂μ) * (∫ y, g y ∂μ) := fun f g ↦ by
      rw [inner_hilbertSchmidtIntegralCLM_right]
      have hint_eq : ∫ p, starRingEnd ℝ (f p.1) * K p * g p.2 ∂(μ.prod μ) =
          ∫ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2), f p.1 * g p.2 ∂(μ.prod μ) :=
        integral_congr_ae (hk.coeFn_toLp.mono fun p hp ↦ by
          dsimp only
          rw [hp, Function.uncurry_apply_pair, conj_trivial]
          dsimp only [k]
          rw [mul_one])
      rw [hint_eq, ← integral_prod_mul]
    refine ⟨?_, fun f ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro f g
      change ⟪T f, g⟫_ℝ = ⟪f, T g⟫_ℝ
      rw [real_inner_comm, hinner g f, hinner f g, mul_comm]
    · change 0 ≤ ⟪T f, f⟫_ℝ
      rw [real_inner_comm, hinner f f, ← sq]
      exact sq_nonneg _
  refine ⟨instProbμ, hk, hμΩ, hanalytic, hT_ne, hT_s0, hT_pos, hdec.2.2, ⟨C₂, hC₂_pos, hdim⟩⟩

end MeasureTheory

namespace Complex

/-- **Pole-obstruction witness**: $(2 : \mathbb{C}) \in \mathcal{E}_4$, so $z \mapsto (z - 2)^{-1}$
is not complex differentiable on `Complex.bernsteinEllipse 4`. -/
theorem not_differentiableOn_inv_sub_two_bernsteinEllipse :
    (2 : ℂ) ∈ bernsteinEllipse 4 ∧
      ¬ DifferentiableOn ℂ (fun z : ℂ ↦ (z - 2)⁻¹) (bernsteinEllipse 4) := by
  have h4 : (1 : ℝ) < 4 := by norm_num
  have h2_mem : (2 : ℂ) ∈ bernsteinEllipse 4 := by
    rw [mem_bernsteinEllipse_iff h4, bernsteinSemiMajor_def]
    norm_num
  refine ⟨h2_mem, fun hdiff ↦ ?_⟩
  have hcont : ContinuousAt (fun z : ℂ ↦ (z - 2)⁻¹) 2 :=
    (hdiff.differentiableAt ((isOpen_bernsteinEllipse h4).mem_nhds h2_mem)).continuousAt
  have htend_seq : Filter.Tendsto (fun n : ℕ ↦ (2 : ℂ) + (1 : ℂ) / ((n + 1 : ℕ) : ℂ))
      Filter.atTop (𝓝 (2 : ℂ)) := by
    have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℂ) / ((n + 1 : ℕ) : ℂ)) Filter.atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simp only [norm_div, norm_one, Complex.norm_natCast]
      exact tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
    simpa using tendsto_const_nhds.add hinv
  have htend : Filter.Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) Filter.atTop (𝓝 0) := by
    have hcomp := (hcont.tendsto.comp htend_seq).congr
      (f₂ := fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ)) fun n ↦ by simp [add_sub_cancel_left]
    simpa using hcomp
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend 1 zero_lt_one)
  have hdist := hN N le_rfl
  rw [dist_zero_right, Complex.norm_natCast] at hdist
  have : (1 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos N
  linarith

end Complex

namespace Real

/-- **Harmonic effective-dimension obstruction**: for $\tau_j = (j + 1)^{-1}$,
$\sum_{j=0}^\infty \tau_j / (\tau_j + \ell)$ diverges for every $\ell > 0$, and the finite partial
sums violate every polylogarithmic bound $C_2 (1 + \log(1 / \ell))^d$ as $\ell \to 0^+$. -/
theorem not_summable_harmonic_ridge_and_not_log_pow :
    let τ : ℕ → ℝ := fun j ↦ ((j : ℝ) + 1)⁻¹
    (∀ ℓ : ℝ, 0 < ℓ → ¬ Summable (fun j : ℕ ↦ τ j / (τ j + ℓ))) ∧
      ∀ (d : ℕ) (C₂ : ℝ), ∃ ℓ ∈ Set.Ioc (0 : ℝ) 1, ∃ N : ℕ,
        C₂ * (1 + Real.log (1 / ℓ)) ^ d < ∑ j ∈ Finset.range N, τ j / (τ j + ℓ) := by
  intro τ
  refine ⟨fun ℓ hℓ hsum ↦ ?_, fun d C₂ ↦ ?_⟩
  · have hcomp : ∀ j : ℕ, (1 + ℓ)⁻¹ * ((j : ℝ) + 1)⁻¹ ≤ τ j / (τ j + ℓ) := fun j ↦ by
      have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
      have hden : 0 < τ j + ℓ := by dsimp only [τ]; positivity
      rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) hden]
      dsimp only [τ]
      field_simp [hj.ne']
      nlinarith [show (0 : ℝ) ≤ j from Nat.cast_nonneg j]
    have hsub : Summable (fun j : ℕ ↦ (1 + ℓ)⁻¹ * ((j : ℝ) + 1)⁻¹) :=
      Summable.of_nonneg_of_le (fun j ↦ by positivity) hcomp hsum
    have hharm : Summable (fun j : ℕ ↦ ((j + 1 : ℕ) : ℝ)⁻¹) :=
      (hsub.mul_left (1 + ℓ)).congr fun j ↦ by
        push_cast
        simp [← mul_assoc, mul_inv_cancel₀ (by linarith : 1 + ℓ ≠ 0)]
    rw [summable_nat_add_iff (f := fun j : ℕ ↦ (j : ℝ)⁻¹) 1] at hharm
    exact Real.not_summable_natCast_inv hharm
  · let M : ℝ := (|C₂| + 1) * (2 : ℝ) ^ d
    have hM_pos : 0 < M := by positivity
    have htend : Filter.Tendsto (fun x : ℝ ↦ M * (Real.log x ^ d / x)) Filter.atTop (𝓝 0) := by
      have h0 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 d one_ne_zero).const_mul M
      simpa [mul_zero] using h0
    have htend_nat :
        Filter.Tendsto (fun N : ℕ ↦ M * (Real.log ((N : ℝ) + 1) ^ d / ((N : ℝ) + 1)))
          Filter.atTop (𝓝 0) :=
      htend.comp (Filter.tendsto_atTop_mono (fun N : ℕ ↦ by linarith) tendsto_natCast_atTop_atTop)
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (htend_nat (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)))
    let N : ℕ := max N₀ (max 4 (Nat.ceil (Real.exp 1)))
    have hN_ge_N₀ : N₀ ≤ N := le_max_left _ _
    have hN_ge_4 : 4 ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hN_ge_exp : Real.exp 1 ≤ (N : ℝ) := (Nat.le_ceil (Real.exp 1)).trans
      (Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _)))
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hlog_ge : 1 ≤ Real.log ((N : ℝ) + 1) := by
      nth_rw 1 [← Real.log_exp 1]
      exact Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlt_quarter : M * (Real.log ((N : ℝ) + 1) ^ d / ((N : ℝ) + 1)) < 1 / 4 := hN₀ N hN_ge_N₀
    have hM_lt : M * Real.log ((N : ℝ) + 1) ^ d < ((N : ℝ) + 1) / 4 := by
      rw [mul_div_assoc', div_lt_iff₀ hN1_pos] at hlt_quarter
      linarith
    have hpow_le : (1 + Real.log ((N : ℝ) + 1)) ^ d ≤ (2 : ℝ) ^ d * Real.log ((N : ℝ) + 1) ^ d := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by linarith) (by linarith) d
    have hC₂_lt : C₂ * (1 + Real.log ((N : ℝ) + 1)) ^ d < (N : ℝ) / 2 := by
      have hC₂_le : C₂ ≤ |C₂| + 1 := (le_abs_self C₂).trans (by linarith)
      have hN4 : (4 : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN_ge_4
      calc C₂ * (1 + Real.log ((N : ℝ) + 1)) ^ d
          ≤ (|C₂| + 1) * (1 + Real.log ((N : ℝ) + 1)) ^ d :=
            mul_le_mul_of_nonneg_right hC₂_le (pow_nonneg (by linarith) d)
        _ ≤ (|C₂| + 1) * ((2 : ℝ) ^ d * Real.log ((N : ℝ) + 1) ^ d) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
        _ = M * Real.log ((N : ℝ) + 1) ^ d := by dsimp only [M]; ring
        _ < ((N : ℝ) + 1) / 4 := hM_lt
        _ ≤ (N : ℝ) / 2 := by linarith
    let ℓ : ℝ := ((N : ℝ) + 1)⁻¹
    have hℓ_mem : ℓ ∈ Set.Ioc (0 : ℝ) 1 :=
      ⟨inv_pos.mpr hN1_pos, inv_le_one_of_one_le₀ (by linarith)⟩
    have hlog_ℓ : Real.log (1 / ℓ) = Real.log ((N : ℝ) + 1) := by
      simp [ℓ]
    have hsum_ge : (N : ℝ) / 2 ≤ ∑ j ∈ Finset.range N, τ j / (τ j + ℓ) := by
      have hterm : ∀ j ∈ Finset.range N, (1 / 2 : ℝ) ≤ τ j / (τ j + ℓ) := fun j hj ↦ by
        have hjN : j < N := Finset.mem_range.mp hj
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have hτ_pos : 0 < τ j := inv_pos.mpr hj_pos
        have hℓ_pos : 0 < ℓ := inv_pos.mpr hN1_pos
        have hℓ_le_τ : ℓ ≤ τ j := by
          dsimp only [ℓ, τ]
          exact inv_anti₀ hj_pos (by exact_mod_cast (by omega : j + 1 ≤ N + 1))
        have hden : 0 < τ j + ℓ := add_pos hτ_pos hℓ_pos
        rw [div_le_div_iff₀ two_pos hden]
        linarith
      calc (N : ℝ) / 2 = ∑ _ ∈ Finset.range N, (1 / 2 : ℝ) := by simp; ring
        _ ≤ ∑ j ∈ Finset.range N, τ j / (τ j + ℓ) := Finset.sum_le_sum hterm
    refine ⟨ℓ, hℓ_mem, N, ?_⟩
    rw [hlog_ℓ]
    exact hC₂_lt.trans_le hsum_ge

end Real

end Witnesses
