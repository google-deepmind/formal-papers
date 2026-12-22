module

public import PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing
public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Complexification

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import TauCeti.Analysis.Normed.Operator.Dense
import TauCeti.Analysis.Normed.Operator.Exponential
import TauCeti.Analysis.Semigroups.Generator.SmoothVectors

/-!
# Pazy's Real-Axis Criterion for Bounded Analytic Semigroups

This module proves the converse to `PaperLib.Analysis.SectorialCalculus.ParabolicSmoothing`,
establishing Pazy's real-axis characterization of bounded analytic $C_0$-semigroups
(Pazy, Theorem 2.5.2; Engel–Nagel, Theorem II.4.6): a uniformly bounded complex-linear
$C_0$-semigroup $S$ on a complex Banach space $X$ with complex infinitesimal generator $G$ extends
to a bounded analytic $C_0$-semigroup on an open sector $\Sigma_\theta$ ($0 < \theta < \pi / 2$)
with strong convergence $\lim_{\Sigma_\theta \ni z \to 0} T_{\mathrm{ext}}(z) x = x$ whenever
$S(t)(X) \subseteq D(G)$ for all $t > 0$ and $\|G S(t) x\| \le (C / t) \|x\|$ for all $t > 0$ and
$x \in X$ ($C \ge 0$).

## Main declarations

* `StronglyContinuousSemigroup.realOperator_mem_complexGenerator_domainPow_of_parabolic`
* `StronglyContinuousSemigroup.norm_complexGenerator_pow_realOperator_le`
* `StronglyContinuousSemigroup.generatorPowCompRealOperator`
* `StronglyContinuousSemigroup.iteratedDeriv_realOperator_eq_complexGenerator_pow`
* `StronglyContinuousSemigroup.exists_isBoundedAnalyticExtension_of_parabolicSmoothing`
* `StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_of_parabolicSmoothing`
* `StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_of_hasGrowthBound_of_parabolicSmoothing`
* `StronglyContinuousSemigroup.isSectorialOfAngle_neg_complexGenerator_of_parabolicSmoothing`
* `StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_iff_parabolicSmoothing`
* `StronglyContinuousSemigroup`
  `.isBoundedAnalyticSemigroup_iff_exists_uniform_bound_and_parabolicSmoothing`
* `StronglyContinuousSemigroup.isBoundedAnalyticSemigroup_tfae`
* `StronglyContinuousSemigroup.complexify_isBoundedAnalyticSemigroup_of_parabolicSmoothing`
* `StronglyContinuousSemigroup`
  `.complexify_isBoundedAnalyticSemigroup_of_hasGrowthBound_of_parabolicSmoothing`
* Witnesses: `diagDecaySemigroup_parabolicSmoothing_witness`,
  `realScalarDecaySemigroup_complexify_witness`,
  `unitaryPhaseSemigroup_local_parabolicSmoothing_not_global`.

## References

* Pierre Magal, *A return-to-home model with commuting people and workers*, arXiv:2309.17030
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal Real

namespace TauCeti.Semigroups.StronglyContinuousSemigroup

/-! ### Section 1: Stirling-free combinatorial bounds and uniform norm helpers -/

section Helpers

private lemma pow_add_one_div_factorial_le_exp (n : ℕ) :
    ((n : ℝ) + 1) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hstep : (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) ≤ Real.exp 1 := by
      have h1 : ((n : ℝ) + 2) / ((n : ℝ) + 1) = 1 + ((n : ℝ) + 1)⁻¹ := by
        field_simp [hn1.ne']; ring
      have hadd : 1 + ((n : ℝ) + 1)⁻¹ ≤ Real.exp (((n : ℝ) + 1)⁻¹) := by
        simpa [add_comm] using Real.add_one_le_exp (((n : ℝ) + 1)⁻¹)
      have hpow := pow_le_pow_left₀ (by positivity) hadd (n + 1)
      rw [← h1] at hpow
      refine hpow.trans_eq ?_
      rw [← Real.exp_natCast_mul, Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ hn1.ne']
    have hsplit : (((n + 1 : ℕ) : ℝ) + 1) ^ (n + 1) / ((n + 1).factorial : ℝ) =
        (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) * (((n : ℝ) + 1) ^ n / (n.factorial : ℝ)) := by
      rw [Nat.factorial_succ, div_pow]
      push_cast
      have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      field_simp [hn1.ne', hnf]
      ring
    rw [hsplit]
    calc (((n : ℝ) + 2) / ((n : ℝ) + 1)) ^ (n + 1) * (((n : ℝ) + 1) ^ n / (n.factorial : ℝ))
        ≤ Real.exp 1 * Real.exp n := mul_le_mul hstep ih (by positivity) (Real.exp_pos 1).le
      _ = Real.exp ((n + 1 : ℕ) : ℝ) := by
        rw [← Real.exp_add, Nat.cast_add, Nat.cast_one, add_comm]

private lemma nat_pow_self_div_factorial_le_exp (n : ℕ) :
    (n : ℝ) ^ n / (n.factorial : ℝ) ≤ Real.exp n := by
  cases n with
  | zero => simp
  | succ k =>
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hnf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have heq : ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        ((k : ℝ) + 1) ^ k / (k.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hk.ne', hnf]
    rw [heq]
    exact (pow_add_one_div_factorial_le_exp k).trans
      (Real.exp_le_exp.mpr (by push_cast; linarith))

private lemma inv_factorial_mul_pow_div_le {C r u v : ℝ} (hC : 0 ≤ C) (hu : 0 < u)
    (hv : 0 ≤ v) (hvr : v / u ≤ r) (hr : r * max C 1 * Real.exp 1 ≤ 1 / 4) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * (C * (n : ℝ) / u) ^ n * v ^ n ≤ (1 / 4 : ℝ) ^ n := by
  have hr0 : 0 ≤ r := (div_nonneg hv hu.le).trans hvr
  have hK : C ≤ max C 1 := le_max_left C 1
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_natCast_mul, mul_one]
  calc (n.factorial : ℝ)⁻¹ * (C * (n : ℝ) / u) ^ n * v ^ n
      = ((n : ℝ) ^ n / (n.factorial : ℝ)) * (C * (v / u)) ^ n := by
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        simp only [div_pow, mul_pow]
        field_simp [hnf, hu.ne']
    _ ≤ Real.exp n * (max C 1 * r) ^ n := by
        have hfn := nat_pow_self_div_factorial_le_exp n
        gcongr
    _ = (r * max C 1 * Real.exp 1) ^ n := by rw [hexp, mul_pow, mul_pow]; ring
    _ ≤ (1 / 4 : ℝ) ^ n := by gcongr

private lemma div_factorial_mul_pow_succ_div_le {C r u v : ℝ} (hC : 0 ≤ C) (hu : 0 < u)
    (hv : 0 ≤ v) (hvr : v / u ≤ r) (hr : r * max C 1 * Real.exp 1 ≤ 1 / 4) (n : ℕ) :
    (v ^ n / (n.factorial : ℝ)) * (C * ((n + 1 : ℕ) : ℝ) / u) ^ (n + 1) ≤
      ((n : ℝ) + 1) * (C / u) * (1 / 4 : ℝ) ^ n := by
  have hr0 : 0 ≤ r := (div_nonneg hv hu.le).trans hvr
  have hK : C ≤ max C 1 := le_max_left C 1
  have hexp : Real.exp (n : ℝ) = (Real.exp 1) ^ n := by rw [← Real.exp_natCast_mul, mul_one]
  calc (v ^ n / (n.factorial : ℝ)) * (C * ((n + 1 : ℕ) : ℝ) / u) ^ (n + 1)
      = (((n : ℝ) + 1) ^ n / (n.factorial : ℝ)) *
          (((n : ℝ) + 1) * (C / u) * (C * (v / u)) ^ n) := by
        have hnf : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        simp only [Nat.cast_add, Nat.cast_one, div_pow, mul_pow]
        field_simp [hnf, hu.ne']
        ring
    _ ≤ Real.exp n * (((n : ℝ) + 1) * (C / u) * (max C 1 * r) ^ n) := by
        have hfn := pow_add_one_div_factorial_le_exp n
        gcongr
    _ = ((n : ℝ) + 1) * (C / u) * (r * max C 1 * Real.exp 1) ^ n := by
        rw [hexp, mul_pow, mul_pow]; ring
    _ ≤ ((n : ℝ) + 1) * (C / u) * (1 / 4 : ℝ) ^ n := by gcongr

private lemma one_le_of_nontrivial_of_norm_realOperator_zero_le {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [Nontrivial X]
    {S : StronglyContinuousSemigroup X} {M₀ : ℝ} (hb0 : ‖S.realOperator 0‖ ≤ M₀) :
    1 ≤ M₀ := by
  calc (1 : ℝ) = ‖ContinuousLinearMap.id ℝ X‖ := ContinuousLinearMap.norm_id.symm
    _ = ‖S.realOperator 0‖ := by rw [S.realOperator_zero]
    _ ≤ M₀ := hb0

end Helpers

/-! ### Section 2: Iterated complex generator domains and `G^n S(t)` -/

section IteratedDomainAndPower

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- Applying the complex generator `k` times and then once on the outside agrees with
`((S.complexGenerator hS).pow (k + 1))`. -/
theorem complexGenerator_pow_succ_eq_apply (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (k : ℕ) {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow (k + 1)) :
    ∃ hmem : (S.complexGenerator hS).pow k
        ⟨x, (S.complexGenerator hS).domainPow_antitone (Nat.le_succ k) hx⟩ ∈
          (S.complexGenerator hS).domain,
      (S.complexGenerator hS).pow (k + 1) ⟨x, hx⟩ =
        S.complexGenerator hS
          ⟨(S.complexGenerator hS).pow k
            ⟨x, (S.complexGenerator hS).domainPow_antitone (Nat.le_succ k) hx⟩, hmem⟩ := by
  induction k generalizing x with
  | zero =>
    have hx1 : x ∈ (S.complexGenerator hS).domain := by
      simpa only [zero_add, LinearPMap.domainPow_one] using hx
    refine ⟨hx1, ?_⟩
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_zero_apply]
    exact congrArg (S.complexGenerator hS) (Subtype.ext rfl)
  | succ k ih =>
    have hx_dom := LinearPMap.domainPow_succ_le_domain (S.complexGenerator hS) (k + 1) hx
    obtain ⟨hmem, heq⟩ := ih (LinearPMap.apply_mem_domainPow hx)
    have hpow_eq : (S.complexGenerator hS).pow (k + 1)
        ⟨x, (S.complexGenerator hS).domainPow_antitone (Nat.le_succ (k + 1)) hx⟩ =
        (S.complexGenerator hS).pow k
          ⟨S.complexGenerator hS ⟨x, hx_dom⟩,
            (S.complexGenerator hS).domainPow_antitone (Nat.le_succ k)
              (LinearPMap.apply_mem_domainPow hx)⟩ :=
      (LinearPMap.pow_succ_apply (S.complexGenerator hS) k _).trans
        (congrArg ((S.complexGenerator hS).pow k)
          (Subtype.ext (congrArg (S.complexGenerator hS) (Subtype.ext rfl))))
    have hmem' : (S.complexGenerator hS).pow (k + 1)
        ⟨x, (S.complexGenerator hS).domainPow_antitone (Nat.le_succ (k + 1)) hx⟩ ∈
          (S.complexGenerator hS).domain :=
      hpow_eq.symm ▸ hmem
    refine ⟨hmem', ?_⟩
    rw [LinearPMap.pow_succ_apply]
    exact heq.trans (congrArg (S.complexGenerator hS) (Subtype.ext hpow_eq.symm))

/-- A vector lies in `(S.complexGenerator hS).domainPow n` if and only if it lies in the real
iterated domain `S.generator.domainPow n`. -/
theorem mem_complexGenerator_domainPow_iff (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (n : ℕ) (x : X) :
    x ∈ (S.complexGenerator hS).domainPow n ↔ x ∈ S.generator.domainPow n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [LinearPMap.mem_domainPow_succ, LinearPMap.mem_domainPow_succ]
    constructor
    · rintro ⟨hx, hAx⟩
      have hx' : x ∈ S.generator.domain := by
        rwa [S.generator_domain, ← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
      exact ⟨hx', (ih _).mp (by simpa only [S.complexGenerator_apply hS] using hAx)⟩
    · rintro ⟨hx, hAx⟩
      have hx' : x ∈ (S.complexGenerator hS).domain := by
        rwa [S.complexGenerator_domain hS, S.mem_complexDomain_iff hS, ← S.generator_domain]
      exact ⟨hx', (ih _).mpr (by simpa only [S.complexGenerator_apply hS] using hAx)⟩

private theorem realOperator_complexGenerator_commute (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ) {x : X} (hx : x ∈ (S.complexGenerator hS).domain) :
    ∃ hmem : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      S.complexGenerator hS ⟨S.realOperator t x, hmem⟩ =
        S.realOperator t (S.complexGenerator hS ⟨x, hx⟩) := by
  obtain ⟨hmem_comm, hcomm⟩ := S.complexGenerator_commute hS
    (S.complexLinearOperator hS t.toNNReal)
    (fun s y ↦ by
      rw [S.complexLinearOperator_apply hS, S.complexLinearOperator_apply hS,
        ← S.map_add_apply, add_comm, S.map_add_apply])
    ⟨x, hx⟩
  have hSt_dom : S.realOperator t x ∈ (S.complexGenerator hS).domain := by
    rw [S.realOperator_def, ← S.complexLinearOperator_apply hS]; exact hmem_comm
  have hval : S.realOperator t x = S.complexLinearOperator hS t.toNNReal x := by
    rw [S.complexLinearOperator_apply hS, S.realOperator_def]
  refine ⟨hSt_dom, ?_⟩
  calc S.complexGenerator hS ⟨S.realOperator t x, hSt_dom⟩
      = S.complexGenerator hS ⟨S.complexLinearOperator hS t.toNNReal x, hmem_comm⟩ :=
        congrArg (S.complexGenerator hS) (Subtype.ext hval)
    _ = S.complexLinearOperator hS t.toNNReal (S.complexGenerator hS ⟨x, hx⟩) := hcomm
    _ = S.realOperator t (S.complexGenerator hS ⟨x, hx⟩) := by
        rw [S.complexLinearOperator_apply hS, S.realOperator_def]

/-- Every real-time operator `S.realOperator t` preserves `(S.complexGenerator hS).domainPow n`
and intertwines `(S.complexGenerator hS).pow n`. -/
theorem realOperator_mem_complexGenerator_domainPow_comm (S : StronglyContinuousSemigroup X)
    (hS : S.IsComplexLinear) (t : ℝ) (n : ℕ) {x : X}
    (hx : x ∈ (S.complexGenerator hS).domainPow n) :
    ∃ hmem : S.realOperator t x ∈ (S.complexGenerator hS).domainPow n,
      (S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem⟩ =
        S.realOperator t ((S.complexGenerator hS).pow n ⟨x, hx⟩) := by
  induction n generalizing x with
  | zero =>
    exact ⟨by rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top,
      by simp only [LinearPMap.pow_zero_apply]⟩
  | succ n ih =>
    have hx_dom := LinearPMap.domainPow_succ_le_domain (S.complexGenerator hS) n hx
    obtain ⟨hSt_dom, hGSt⟩ := S.realOperator_complexGenerator_commute hS t hx_dom
    obtain ⟨hmem_n, heq_n⟩ := ih (LinearPMap.apply_mem_domainPow hx)
    refine ⟨LinearPMap.mem_domainPow_succ.mpr ⟨hSt_dom, by rwa [hGSt]⟩, ?_⟩
    rw [LinearPMap.pow_succ_apply, LinearPMap.pow_succ_apply, ← heq_n]
    exact congrArg ((S.complexGenerator hS).pow n) (Subtype.ext hGSt)

private theorem realOperator_natCast_mul_mem_and_norm_le
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear} {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {s : ℝ} (hs : 0 < s) (k : ℕ) (x : X) :
    ∃ hx : S.realOperator ((k : ℝ) * s) x ∈ (S.complexGenerator hS).domainPow k,
      ‖(S.complexGenerator hS).pow k ⟨S.realOperator ((k : ℝ) * s) x, hx⟩‖ ≤
        (C / s) ^ k * ‖x‖ := by
  induction k generalizing x with
  | zero =>
    exact ⟨by rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top, by
      simp only [Nat.cast_zero, zero_mul, S.realOperator_zero_apply, LinearPMap.pow_zero_apply,
        pow_zero, one_mul, le_rfl]⟩
  | succ k ih =>
    obtain ⟨hy, hy_norm⟩ := hdom s hs x
    let y : X := S.realOperator s x
    let z : X := S.complexGenerator hS ⟨y, hy⟩
    obtain ⟨hks_dom, hG_eq⟩ := S.realOperator_complexGenerator_commute hS ((k : ℝ) * s) hy
    have hks_val : S.realOperator (((k + 1 : ℕ) : ℝ) * s) x =
        S.realOperator ((k : ℝ) * s) y := by
      have hadd : ((k + 1 : ℕ) : ℝ) * s = (k : ℝ) * s + s := by push_cast; ring
      rw [hadd, S.realOperator_add_apply ((k : ℝ) * s) s (by positivity) hs.le]
    obtain ⟨hz_mem, hz_norm⟩ := ih z
    have hmem_succ : S.realOperator (((k + 1 : ℕ) : ℝ) * s) x ∈
        (S.complexGenerator hS).domainPow (k + 1) := by
      rw [hks_val]; exact LinearPMap.mem_domainPow_succ.mpr ⟨hks_dom, by rwa [hG_eq]⟩
    refine ⟨hmem_succ, ?_⟩
    have hpow_eq : (S.complexGenerator hS).pow (k + 1)
          ⟨S.realOperator (((k + 1 : ℕ) : ℝ) * s) x, hmem_succ⟩ =
        (S.complexGenerator hS).pow k ⟨S.realOperator ((k : ℝ) * s) z, hz_mem⟩ := by
      rw [LinearPMap.pow_succ_apply]
      refine congrArg ((S.complexGenerator hS).pow k) (Subtype.ext ?_)
      calc S.complexGenerator hS ⟨S.realOperator (((k + 1 : ℕ) : ℝ) * s) x, _⟩
          = S.complexGenerator hS ⟨S.realOperator ((k : ℝ) * s) y, hks_dom⟩ :=
            congrArg (S.complexGenerator hS) (Subtype.ext hks_val)
        _ = S.realOperator ((k : ℝ) * s) z := hG_eq
    rw [hpow_eq, pow_succ']
    calc ‖(S.complexGenerator hS).pow k ⟨S.realOperator ((k : ℝ) * s) z, hz_mem⟩‖
        ≤ (C / s) ^ k * ‖z‖ := hz_norm
      _ ≤ (C / s) ^ k * ((C / s) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hy_norm (pow_nonneg (div_nonneg hC hs.le) k)
      _ = (C / s) * (C / s) ^ k * ‖x‖ := by ring

/-- **Iterated domain smoothing**: if $S(t)(X) \subseteq D(G)$ with $\|G S(t) x\| \le (C / t) \|x\|$
for all $t > 0$ ($C \ge 0$), then $S(t) x \in D(G^n)$ for every $n \in \mathbb{N}$ and $t > 0$. -/
theorem realOperator_mem_complexGenerator_domainPow_of_parabolic
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    (n : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    S.realOperator t x ∈ (S.complexGenerator hS).domainPow n := by
  cases n with
  | zero => rw [LinearPMap.domainPow_zero]; exact Submodule.mem_top
  | succ k =>
    have hs : 0 < t / ((k + 1 : ℕ) : ℝ) := div_pos ht (Nat.cast_pos.mpr (Nat.succ_pos k))
    obtain ⟨hx, _⟩ := realOperator_natCast_mul_mem_and_norm_le hC hdom hs (k + 1) x
    have hmul : ((k + 1 : ℕ) : ℝ) * (t / ((k + 1 : ℕ) : ℝ)) = t := by
      have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      field_simp [hne]
    rwa [hmul] at hx

/-- **Iterated parabolic smoothing estimate**: under the hypotheses of
`realOperator_mem_complexGenerator_domainPow_of_parabolic`, for every $n \ge 1$, $t > 0$, and
$x \in X$, $\|G^n S(t) x\| \le (C n / t)^n \|x\|$. -/
theorem norm_complexGenerator_pow_realOperator_le
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {n : ℕ} (hn : 1 ≤ n) {t : ℝ} (ht : 0 < t) (x : X) :
    ‖(S.complexGenerator hS).pow n
        ⟨S.realOperator t x,
          S.realOperator_mem_complexGenerator_domainPow_of_parabolic hS hC hdom n ht x⟩‖ ≤
      (C * (n : ℝ) / t) ^ n * ‖x‖ := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
  have hs : 0 < t / (n : ℝ) := div_pos ht (Nat.cast_pos.mpr hn)
  obtain ⟨hx, hnorm⟩ := realOperator_natCast_mul_mem_and_norm_le hC hdom hs n x
  have hmul : (n : ℝ) * (t / (n : ℝ)) = t := by field_simp [hn0]
  have hdiv : C / (t / (n : ℝ)) = C * (n : ℝ) / t := by field_simp [hn0, ht.ne']
  have heq : S.realOperator t x = S.realOperator ((n : ℝ) * (t / (n : ℝ))) x := by rw [hmul]
  rw [← hdiv]
  exact le_trans (le_of_eq (congrArg (fun z ↦ ‖(S.complexGenerator hS).pow n z‖)
    (Subtype.ext heq))) hnorm

/-- Bounded complex-linear operator $x \mapsto G^n S(t) x$ on $X$ whenever $S(t)(X) \subseteq
D(G^n)$ with an operator-norm bound $K \ge 0$. -/
def generatorPowCompRealOperator
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (n : ℕ) {t : ℝ} (_ : 0 < t)
    (hmem : ∀ x : X, S.realOperator t x ∈ (S.complexGenerator hS).domainPow n)
    (K : ℝ)
    (hbound : ∀ x : X, ‖(S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem x⟩‖ ≤ K * ‖x‖) :
    X →L[ℂ] X :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem x⟩
      map_add' := fun x y ↦ by
        have hdom_w : ∀ w, S.realOperator t w ∈ ((S.complexGenerator hS).pow n).domain :=
          fun w ↦ by rw [LinearPMap.pow_domain]; exact hmem w
        have hmk : (⟨S.realOperator t (x + y), hdom_w (x + y)⟩ :
            ((S.complexGenerator hS).pow n).domain) =
            ⟨S.realOperator t x, hdom_w x⟩ + ⟨S.realOperator t y, hdom_w y⟩ := by
          ext; exact (S.realOperator t).map_add x y
        exact (congrArg ((S.complexGenerator hS).pow n) hmk).trans
          (((S.complexGenerator hS).pow n).map_add _ _)
      map_smul' := fun c x ↦ by
        have hdom_w : ∀ w, S.realOperator t w ∈ ((S.complexGenerator hS).pow n).domain :=
          fun w ↦ by rw [LinearPMap.pow_domain]; exact hmem w
        have hmk : (⟨S.realOperator t (c • x), hdom_w (c • x)⟩ :
            ((S.complexGenerator hS).pow n).domain) =
            c • ⟨S.realOperator t x, hdom_w x⟩ := by
          ext; exact hS.realOperator_map_smul t c x
        exact (congrArg ((S.complexGenerator hS).pow n) hmk).trans
          (((S.complexGenerator hS).pow n).map_smul c _) }
    K hbound

@[simp, grind =]
theorem generatorPowCompRealOperator_apply
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (n : ℕ) {t : ℝ} (ht : 0 < t)
    (hmem : ∀ x : X, S.realOperator t x ∈ (S.complexGenerator hS).domainPow n)
    (K : ℝ)
    (hbound : ∀ x : X, ‖(S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem x⟩‖ ≤ K * ‖x‖)
    (x : X) :
    S.generatorPowCompRealOperator hS n ht hmem K hbound x =
      (S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem x⟩ := by
  rw [generatorPowCompRealOperator, LinearMap.mkContinuous_apply]
  rfl

theorem norm_generatorPowCompRealOperator_le
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    (n : ℕ) {t : ℝ} (ht : 0 < t)
    (hmem : ∀ x : X, S.realOperator t x ∈ (S.complexGenerator hS).domainPow n)
    (K : ℝ) (hK : 0 ≤ K)
    (hbound : ∀ x : X, ‖(S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem x⟩‖ ≤ K * ‖x‖) :
    ‖S.generatorPowCompRealOperator hS n ht hmem K hbound‖ ≤ K :=
  LinearMap.mkContinuous_norm_le _ hK _

theorem generatorPowCompRealOperator_zero
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {t : ℝ} (ht : 0 < t)
    (hmem : ∀ x : X, S.realOperator t x ∈ (S.complexGenerator hS).domainPow 0)
    (K : ℝ)
    (hbound : ∀ x : X, ‖(S.complexGenerator hS).pow 0 ⟨S.realOperator t x, hmem x⟩‖ ≤ K * ‖x‖) :
    S.generatorPowCompRealOperator hS 0 ht hmem K hbound =
      S.complexLinearOperator hS t.toNNReal := by
  ext x
  rw [generatorPowCompRealOperator_apply, LinearPMap.pow_zero_apply]
  dsimp only
  rw [S.complexLinearOperator_apply hS, S.realOperator_def]

theorem generatorPowCompRealOperator_succ_apply_of_mem_domain
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) (n : ℕ) {t : ℝ} (ht : 0 < t)
    (hmem₁ : ∀ x : X, S.realOperator t x ∈ (S.complexGenerator hS).domainPow (n + 1))
    (K₁ : ℝ)
    (hbound₁ : ∀ x : X,
      ‖(S.complexGenerator hS).pow (n + 1) ⟨S.realOperator t x, hmem₁ x⟩‖ ≤ K₁ * ‖x‖)
    (hmem₀ : ∀ x : X, S.realOperator t x ∈ (S.complexGenerator hS).domainPow n)
    (K₀ : ℝ)
    (hbound₀ : ∀ x : X, ‖(S.complexGenerator hS).pow n ⟨S.realOperator t x, hmem₀ x⟩‖ ≤ K₀ * ‖x‖)
    {y : X} (hy : y ∈ (S.complexGenerator hS).domain) :
    S.generatorPowCompRealOperator hS (n + 1) ht hmem₁ K₁ hbound₁ y =
      S.generatorPowCompRealOperator hS n ht hmem₀ K₀ hbound₀
        (S.complexGenerator hS ⟨y, hy⟩) := by
  rw [generatorPowCompRealOperator_apply, generatorPowCompRealOperator_apply,
    LinearPMap.pow_succ_apply]
  obtain ⟨_, hG⟩ := S.realOperator_complexGenerator_commute hS t hy
  exact congrArg ((S.complexGenerator hS).pow n) (Subtype.ext hG)

section OrbitSmoothness

variable [CompleteSpace X]

/-- Every orbit $t \mapsto S(t) x$ is $C^n$ on $[a, \infty)$ for every $a > 0$ and
$n \in \mathbb{N}$ under the parabolic smoothing hypothesis. -/
theorem contDiffOn_realOperator_Ici_of_parabolic
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {a : ℝ} (ha : 0 < a) (n : ℕ) (x : X) :
    ContDiffOn ℝ n (fun u : ℝ ↦ S.realOperator u x) (Set.Ici a) := by
  have hmem : S.realOperator a x ∈ S.generator.domainPow n :=
    (S.mem_complexGenerator_domainPow_iff hS n _).mp
      (S.realOperator_mem_complexGenerator_domainPow_of_parabolic hS hC hdom n ha x)
  have hcd := S.contDiffOn_realOperator_of_mem_domainPow n hmem
  have hcomp : ContDiffOn ℝ n (fun u : ℝ ↦ S.realOperator (u - a) (S.realOperator a x))
      (Set.Ici a) :=
    hcd.comp (contDiff_id.sub contDiff_const).contDiffOn fun u (hu : a ≤ u) ↦
      show (0 : ℝ) ≤ u - a from sub_nonneg.mpr hu
  refine hcomp.congr fun u (hu : a ≤ u) ↦ ?_
  rw [← S.realOperator_add_apply (u - a) a (sub_nonneg.mpr hu) ha.le, sub_add_cancel]

/-- At any $t > 0$, the $k$-th real derivative of $u \mapsto S(u) x$ equals $G^k S(t) x$. -/
theorem iteratedDeriv_realOperator_eq_complexGenerator_pow
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) {C : ℝ} (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    (k : ℕ) {t : ℝ} (ht : 0 < t) (x : X) :
    iteratedDeriv k (fun u : ℝ ↦ S.realOperator u x) t =
      (S.complexGenerator hS).pow k
        ⟨S.realOperator t x,
          S.realOperator_mem_complexGenerator_domainPow_of_parabolic hS hC hdom k ht x⟩ := by
  induction k generalizing t with
  | zero => simp only [iteratedDeriv_zero, LinearPMap.pow_zero_apply]
  | succ k ih =>
    let a : ℝ := t / 2
    have ha : 0 < a := half_pos ht
    have hta : a < t := half_lt_self ht
    have hmem_a :=
      S.realOperator_mem_complexGenerator_domainPow_of_parabolic hS hC hdom (k + 1) ha x
    let y : X := (S.complexGenerator hS).pow k
      ⟨S.realOperator a x, (S.complexGenerator hS).domainPow_antitone (Nat.le_succ k) hmem_a⟩
    obtain ⟨hy_cdom, hy_succ⟩ := S.complexGenerator_pow_succ_eq_apply hS k hmem_a
    have hy_rdom : y ∈ S.domain := by
      rwa [← S.mem_complexDomain_iff hS, ← S.complexGenerator_domain hS]
    have hev : iteratedDeriv k (fun u : ℝ ↦ S.realOperator u x) =ᶠ[𝓝 t]
        fun u : ℝ ↦ S.realOperator (u - a) y := by
      filter_upwards [isOpen_Ioi.mem_nhds hta] with u (hu : a < u)
      rw [ih (ha.trans hu)]
      obtain ⟨hmem_ua, heq_ua⟩ := S.realOperator_mem_complexGenerator_domainPow_comm hS (u - a) k
        ((S.complexGenerator hS).domainPow_antitone (Nat.le_succ k) hmem_a)
      have hua_eq : S.realOperator (u - a) (S.realOperator a x) = S.realOperator u x := by
        rw [← S.realOperator_add_apply (u - a) a (sub_nonneg.mpr hu.le) ha.le, sub_add_cancel]
      exact (congrArg ((S.complexGenerator hS).pow k) (Subtype.ext hua_eq.symm)).trans heq_ua
    have hder_shift : HasDerivAt (fun u : ℝ ↦ S.realOperator (u - a) y)
        (S.generator ⟨S.realOperator (t - a) y, by
          rw [S.generator_domain]; exact S.realOperator_mem_domain hy_rdom⟩) t := by
      have hder0 := (S.realOperator_hasDerivWithinAt_Ici ⟨y, hy_rdom⟩
        (sub_nonneg.mpr hta.le)).hasDerivAt (Ici_mem_nhds (sub_pos.mpr hta))
      simpa only [Function.comp_def, id_eq, one_smul] using
        hder0.scomp t ((hasDerivAt_id t).sub_const a)
    rw [iteratedDeriv_succ, hev.deriv_eq, hder_shift.deriv,
      S.realOperator_generator_map ⟨y, hy_rdom⟩]
    have hGy : S.generator ⟨y, by rw [S.generator_domain]; exact hy_rdom⟩ =
        (S.complexGenerator hS).pow (k + 1) ⟨S.realOperator a x, hmem_a⟩ := by
      rw [← S.complexGenerator_apply hS ⟨y, hy_cdom⟩]; exact hy_succ.symm
    rw [hGy]
    obtain ⟨_, hcomm_ta⟩ :=
      S.realOperator_mem_complexGenerator_domainPow_comm hS (t - a) (k + 1) hmem_a
    have heq_ta : S.realOperator (t - a) (S.realOperator a x) = S.realOperator t x := by
      rw [← S.realOperator_add_apply (t - a) a (sub_nonneg.mpr hta.le) ha.le, sub_add_cancel]
    exact hcomm_ta.symm.trans (congrArg ((S.complexGenerator hS).pow (k + 1)) (Subtype.ext heq_ta))

end OrbitSmoothness

end IteratedDomainAndPower

/-! ### Section 3: Local Taylor power series, remainder, and analytic gluing -/

section LocalTaylorExtension

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

private def analyticCritRadius (C : ℝ) : ℝ :=
  1 / (4 * max C 1 * Real.exp 1 + 4)

private lemma analyticCritRadius_pos (C : ℝ) : 0 < analyticCritRadius C := by
  dsimp only [analyticCritRadius]
  have h1 : 0 < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have he : 0 < Real.exp 1 := Real.exp_pos 1
  positivity

private lemma analyticCritRadius_lt_quarter (C : ℝ) : analyticCritRadius C < 1 / 4 := by
  dsimp only [analyticCritRadius]
  have h1 : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
  linarith [mul_pos h1 he]

private lemma analyticCritRadius_mul_max_mul_exp_le (C : ℝ) :
    analyticCritRadius C * max C 1 * Real.exp 1 ≤ 1 / 4 := by
  dsimp only [analyticCritRadius]
  have hK : (0 : ℝ) < max C 1 := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have he : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith

private lemma analyticCritRadius_lt_one (C : ℝ) : analyticCritRadius C < 1 :=
  (analyticCritRadius_lt_quarter C).trans (by norm_num)

private def localTaylorOp (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    (n : ℕ) {t : ℝ} (ht : 0 < t) : X →L[ℂ] X :=
  S.generatorPowCompRealOperator hS n ht
    (S.realOperator_mem_complexGenerator_domainPow_of_parabolic hS hC hdom n ht)
    (if n = 0 then M₀ else (C * (n : ℝ) / t) ^ n)
    (fun x ↦ by
      split_ifs with hn
      · subst hn; simp only [LinearPMap.pow_zero_apply]
        exact (S.realOperator t).le_of_opNorm_le (hb t ht.le) x
      · exact S.norm_complexGenerator_pow_realOperator_le hS hC hdom
          (Nat.pos_of_ne_zero hn) ht x)

private lemma norm_localTaylorOp_le
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    (n : ℕ) {t : ℝ} (ht : 0 < t) :
    ‖localTaylorOp S hS hb hC hdom n ht‖ ≤
      if n = 0 then M₀ else (C * (n : ℝ) / t) ^ n :=
  S.norm_generatorPowCompRealOperator_le hS n ht _ _
    (by split_ifs
        · exact (norm_nonneg _).trans (hb 0 le_rfl)
        · positivity) _

private lemma localTaylorOp_succ_apply_of_mem_domain
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    (n : ℕ) {t : ℝ} (ht : 0 < t) {y : X} (hy : y ∈ (S.complexGenerator hS).domain) :
    localTaylorOp S hS hb hC hdom (n + 1) ht y =
      localTaylorOp S hS hb hC hdom n ht (S.complexGenerator hS ⟨y, hy⟩) :=
  S.generatorPowCompRealOperator_succ_apply_of_mem_domain hS n ht _ _ _ _ _ _ hy

private def localTaylorSeries (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) : FormalMultilinearSeries ℂ ℂ (X →L[ℂ] X) :=
  fun n ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin n)
    (((n.factorial : ℂ)⁻¹) • localTaylorOp S hS hb hC hdom n ht₀)

private lemma norm_localTaylorSeries_mul_pow_le
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (n : ℕ) :
    ‖localTaylorSeries S hS hb hC hdom ht₀ n‖ * (analyticCritRadius C * t₀) ^ n ≤
      M₀ * (1 / 4 : ℝ) ^ n := by
  dsimp only [localTaylorSeries]
  rw [ContinuousMultilinearMap.norm_mkPiRing, norm_smul, norm_inv, Complex.norm_natCast]
  have hr_pos : 0 < analyticCritRadius C := analyticCritRadius_pos C
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hb 0 le_rfl)
  rcases subsingleton_or_nontrivial X with _ | _
  · have hzero : localTaylorOp S hS hb hC hdom n ht₀ = 0 := by ext x; exact Subsingleton.elim _ _
    rw [hzero, norm_zero, mul_zero, zero_mul]; positivity
  · have h1M₀ : 1 ≤ M₀ := one_le_of_nontrivial_of_norm_realOperator_zero_le (hb 0 le_rfl)
    cases n with
    | zero =>
      have hnorm0 : ‖localTaylorOp S hS hb hC hdom 0 ht₀‖ ≤ M₀ :=
        (norm_localTaylorOp_le hb hC hdom 0 ht₀).trans_eq (by simp only [↓reduceIte])
      simpa only [Nat.factorial_zero, Nat.cast_one, inv_one, one_mul, pow_zero, mul_one]
        using hnorm0
    | succ k =>
      have hnorm : ‖localTaylorOp S hS hb hC hdom (k + 1) ht₀‖ ≤
          (C * ((k + 1 : ℕ) : ℝ) / t₀) ^ (k + 1) :=
        (norm_localTaylorOp_le hb hC hdom (k + 1) ht₀).trans_eq
          (by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte])
      have hfact := inv_factorial_mul_pow_div_le hC ht₀ (mul_pos hr_pos ht₀).le
        (by rw [mul_div_cancel_right₀ _ ht₀.ne'])
        (analyticCritRadius_mul_max_mul_exp_le C) (k + 1)
      have hstep : ((k + 1).factorial : ℝ)⁻¹ * ‖localTaylorOp S hS hb hC hdom (k + 1) ht₀‖ *
          (analyticCritRadius C * t₀) ^ (k + 1) ≤ (1 / 4 : ℝ) ^ (k + 1) :=
        (by gcongr : ((k + 1).factorial : ℝ)⁻¹ * ‖localTaylorOp S hS hb hC hdom (k + 1) ht₀‖ *
            (analyticCritRadius C * t₀) ^ (k + 1) ≤
          ((k + 1).factorial : ℝ)⁻¹ * (C * ((k + 1 : ℕ) : ℝ) / t₀) ^ (k + 1) *
            (analyticCritRadius C * t₀) ^ (k + 1)).trans hfact
      exact hstep.trans (le_mul_of_one_le_left (by positivity) h1M₀)

section Complete

variable [CompleteSpace X]

private def localTaylorExt (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (z : ℂ) : X →L[ℂ] X :=
  (localTaylorSeries S hS hb hC hdom ht₀).sum (z - (t₀ : ℂ))

private lemma hasFPowerSeriesOnBall_localTaylorExt
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasFPowerSeriesOnBall (localTaylorExt S hS hb hC hdom ht₀)
      (localTaylorSeries S hS hb hC hdom ht₀) (t₀ : ℂ)
      (ENNReal.ofReal (analyticCritRadius C * t₀)) := by
  have hr_pos : 0 < analyticCritRadius C * t₀ := mul_pos (analyticCritRadius_pos C) ht₀
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hb 0 le_rfl)
  let rNN : ℝ≥0 := ⟨analyticCritRadius C * t₀, hr_pos.le⟩
  have hrad : ENNReal.ofReal (analyticCritRadius C * t₀) ≤
      (localTaylorSeries S hS hb hC hdom ht₀).radius := by
    rw [ENNReal.ofReal_eq_coe_nnreal hr_pos.le]
    refine FormalMultilinearSeries.le_radius_of_bound _ M₀ fun n ↦ ?_
    exact (norm_localTaylorSeries_mul_pow_le hb hC hdom ht₀ n).trans
      (mul_le_of_le_one_right hM₀ (pow_le_one₀ (by norm_num) (by norm_num)))
  have h0 := (localTaylorSeries S hS hb hC hdom ht₀).hasFPowerSeriesOnBall
    ((ENNReal.ofReal_pos.mpr hr_pos).trans_le hrad)
  have hcomp := (h0.mono (ENNReal.ofReal_pos.mpr hr_pos) hrad).comp_sub (t₀ : ℂ)
  rw [zero_add] at hcomp
  exact hcomp

private lemma hasSum_localTaylorSeries_apply
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {z : ℂ}
    (hz : z ∈ Metric.ball (t₀ : ℂ) (analyticCritRadius C * t₀)) (x : X) :
    HasSum (fun n : ℕ ↦ (localTaylorSeries S hS hb hC hdom ht₀ n fun _ ↦ z - (t₀ : ℂ)) x)
      (localTaylorExt S hS hb hC hdom ht₀ z x) := by
  have hz_eb : z ∈ Metric.eball (t₀ : ℂ) (ENNReal.ofReal (analyticCritRadius C * t₀)) := by
    rw [Metric.mem_eball, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (analyticCritRadius_pos C) ht₀)).mpr
      (Metric.mem_ball.mp hz)
  have hsum_op := (hasFPowerSeriesOnBall_localTaylorExt hb hC hdom ht₀).hasSum_sub hz_eb
  have hsum_vec := (ContinuousLinearMap.apply ℂ X x).hasSum hsum_op
  simp only [ContinuousLinearMap.apply_apply] at hsum_vec
  exact hsum_vec

private lemma analyticOnNhd_localTaylorExt
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) :
    AnalyticOnNhd ℂ (localTaylorExt S hS hb hC hdom ht₀)
      (Metric.ball (t₀ : ℂ) (analyticCritRadius C * t₀)) := by
  refine (hasFPowerSeriesOnBall_localTaylorExt hb hC hdom ht₀).analyticOnNhd.mono fun z hz ↦ ?_
  rw [Metric.mem_eball, edist_dist]
  exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (analyticCritRadius_pos C) ht₀)).mpr
    (Metric.mem_ball.mp hz)

private lemma norm_localTaylorExt_le
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {z : ℂ}
    (hz : z ∈ Metric.ball (t₀ : ℂ) (analyticCritRadius C * t₀)) :
    ‖localTaylorExt S hS hb hC hdom ht₀ z‖ ≤ (4 / 3 : ℝ) * M₀ := by
  have hz_eb : z ∈ Metric.eball (t₀ : ℂ) (ENNReal.ofReal (analyticCritRadius C * t₀)) := by
    rw [Metric.mem_eball, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos (analyticCritRadius_pos C) ht₀)).mpr
      (Metric.mem_ball.mp hz)
  have hsum := (hasFPowerSeriesOnBall_localTaylorExt hb hC hdom ht₀).hasSum_sub hz_eb
  have hgeom : HasSum (fun n : ℕ ↦ M₀ * (1 / 4 : ℝ) ^ n) ((4 / 3 : ℝ) * M₀) := by
    simpa only [show M₀ * (1 - (1 / 4 : ℝ))⁻¹ = (4 / 3 : ℝ) * M₀ by ring] using
      (hasSum_geometric_of_norm_lt_one (ξ := (1 / 4 : ℝ)) (by norm_num)).mul_left M₀
  refine hsum.norm_le_of_bounded hgeom fun n ↦ ?_
  have hdist : ‖z - (t₀ : ℂ)‖ ≤ analyticCritRadius C * t₀ := by
    simpa only [Complex.dist_eq] using (Metric.mem_ball.mp hz).le
  calc ‖localTaylorSeries S hS hb hC hdom ht₀ n fun _ ↦ z - (t₀ : ℂ)‖
      ≤ ‖localTaylorSeries S hS hb hC hdom ht₀ n‖ * ‖z - (t₀ : ℂ)‖ ^ n := by
        simpa using (localTaylorSeries S hS hb hC hdom ht₀ n).le_opNorm fun _ ↦ z - (t₀ : ℂ)
    _ ≤ ‖localTaylorSeries S hS hb hC hdom ht₀ n‖ * (analyticCritRadius C * t₀) ^ n := by gcongr
    _ ≤ M₀ * (1 / 4 : ℝ) ^ n := norm_localTaylorSeries_mul_pow_le hb hC hdom ht₀ n

private lemma localTaylorExt_eq_complexLinearOperator_of_mem_Ioo
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₀ : ℝ} (ht₀ : 0 < t₀) {s : ℝ}
    (hs : s ∈ Set.Ioo ((1 - analyticCritRadius C) * t₀) ((1 + analyticCritRadius C) * t₀)) :
    localTaylorExt S hS hb hC hdom ht₀ (s : ℂ) = S.complexLinearOperator hS s.toNNReal := by
  have hs_pos : 0 < s := lt_trans (mul_pos (sub_pos.mpr (analyticCritRadius_lt_one C)) ht₀) hs.1
  have hst_abs : |s - t₀| < analyticCritRadius C * t₀ := by
    rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
  have hs_ball : (s : ℂ) ∈ Metric.ball (t₀ : ℂ) (analyticCritRadius C * t₀) := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
    exact hst_abs
  ext x
  rw [S.complexLinearOperator_apply hS, ← S.realOperator_def]
  have hhasSum := hasSum_localTaylorSeries_apply hb hC hdom ht₀ hs_ball x
  have htaylor_tend : Tendsto
      (fun n : ℕ ↦ ∑ k ∈ Finset.range (n + 1),
        (((k.factorial : ℝ)⁻¹ * (s - t₀) ^ k) • localTaylorOp S hS hb hC hdom k ht₀ x))
      atTop (𝓝 (localTaylorExt S hS hb hC hdom ht₀ (s : ℂ) x)) := by
    refine (hhasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦
      Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp only [localTaylorSeries]
    rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
      smul_apply, smul_apply, smul_smul, ← Complex.ofReal_sub, ← Complex.ofReal_pow,
      ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.coe_smul,
      mul_comm ((s - t₀) ^ k)]
  have hrem_tend : Tendsto
      (fun n : ℕ ↦ S.realOperator s x - ∑ k ∈ Finset.range (n + 1),
        (((k.factorial : ℝ)⁻¹ * (s - t₀) ^ k) • localTaylorOp S hS hb hC hdom k ht₀ x))
      atTop (𝓝 0) := by
    rcases eq_or_ne s t₀ with rfl | hne
    · have hsum_zero : ∀ n : ℕ, (∑ k ∈ Finset.range (n + 1),
          (((k.factorial : ℝ)⁻¹ * (s - s) ^ k) • localTaylorOp S hS hb hC hdom k ht₀ x)) =
          S.realOperator s x := fun n ↦ by
        rw [Finset.sum_eq_single 0]
        · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, mul_one, one_smul]
          rw [localTaylorOp, S.generatorPowCompRealOperator_apply, LinearPMap.pow_zero_apply]
        · intro k _ hk; simp [sub_self, zero_pow hk]
        · intro h0; exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos n)))
      simp_rw [hsum_zero, sub_self]; exact tendsto_const_nhds
    · let f : ℝ → X := fun u ↦ S.realOperator u x
      let m : ℝ := min t₀ s
      have hm_pos : 0 < m := lt_min ht₀ hs_pos
      have hsub_Ici : Set.uIcc t₀ s ⊆ Set.Ici m := fun u hu ↦ by
        rcases Set.mem_uIcc.mp hu with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact (min_le_left _ _).trans h1
        · exact (min_le_right _ _).trans h1
      have huniq : UniqueDiffOn ℝ (Set.uIcc t₀ s) := uniqueDiffOn_uIcc hne.symm
      have hcd_all : ∀ (k : ℕ) {u : ℝ}, 0 < u → ContDiffAt ℝ k f u := fun k {u} hu ↦
        (S.contDiffOn_realOperator_Ici_of_parabolic hS hC hdom (half_pos hu) k x).contDiffAt
          (Ici_mem_nhds (half_lt_self hu))
      have hrem_bound : ∀ n : ℕ,
          ‖S.realOperator s x - ∑ k ∈ Finset.range (n + 1),
            (((k.factorial : ℝ)⁻¹ * (s - t₀) ^ k) • localTaylorOp S hS hb hC hdom k ht₀ x)‖ ≤
          (|s - t₀| * (C / m)) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) * ‖x‖ := fun n ↦ by
        have hcd : ContDiffOn ℝ (n + 1 : ℕ) f (Set.uIcc t₀ s) :=
          (S.contDiffOn_realOperator_Ici_of_parabolic hS hC hdom hm_pos (n + 1) x).mono hsub_Ici
        have hpoly : taylorWithinEval f n (Set.uIcc t₀ s) t₀ s =
            ∑ k ∈ Finset.range (n + 1),
              (((k.factorial : ℝ)⁻¹ * (s - t₀) ^ k) • localTaylorOp S hS hb hC hdom k ht₀ x) := by
          rw [taylor_within_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hcd_all k ht₀) Set.left_mem_uIcc,
            S.iteratedDeriv_realOperator_eq_complexGenerator_pow hS hC hdom k ht₀ x]; rfl
        rw [← hpoly, taylor_integral_remainder hcd]
        have hint_bound : ∀ u ∈ Set.uIoc t₀ s,
            ‖((s - u) ^ n / (n.factorial : ℝ)) •
                iteratedDerivWithin (n + 1) f (Set.uIcc t₀ s) u‖ ≤
              (C / m) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) * ‖x‖ := fun u hu ↦ by
          have hu_uIcc : u ∈ Set.uIcc t₀ s := Set.Ioc_subset_Icc_self hu
          have hm_le_u : m ≤ u := hsub_Ici hu_uIcc
          have hu_pos : 0 < u := lt_of_lt_of_le hm_pos hm_le_u
          have hratio : |s - u| / u ≤ analyticCritRadius C := by
            refine le_trans ?_ ((div_le_iff₀ ht₀).mpr hst_abs.le)
            rw [div_le_div_iff₀ hu_pos ht₀]
            rcases Set.mem_uIcc.mp hu_uIcc with ⟨ht₀u, hus⟩ | ⟨hsu, hut₀⟩
            · rw [abs_of_nonneg (sub_nonneg.mpr hus),
                abs_of_nonneg (sub_nonneg.mpr (ht₀u.trans hus))]
              nlinarith
            · rw [abs_sub_comm s u, abs_of_nonneg (sub_nonneg.mpr hsu),
                abs_sub_comm s t₀, abs_of_nonneg (sub_nonneg.mpr (hsu.trans hut₀))]
              nlinarith
          rw [iteratedDerivWithin_eq_iteratedDeriv huniq (hcd_all (n + 1) hu_pos) hu_uIcc,
            S.iteratedDeriv_realOperator_eq_complexGenerator_pow hS hC hdom (n + 1) hu_pos x,
            norm_smul, Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
          have hpow := S.norm_complexGenerator_pow_realOperator_le hS hC hdom
            (Nat.succ_pos n) hu_pos x
          have hfact := div_factorial_mul_pow_succ_div_le hC hu_pos (abs_nonneg (s - u))
            hratio (analyticCritRadius_mul_max_mul_exp_le C) n
          calc (|s - u| ^ n / (n.factorial : ℝ)) * ‖(S.complexGenerator hS).pow (n + 1) _‖
              ≤ ((|s - u| ^ n / (n.factorial : ℝ)) *
                  (C * ((n + 1 : ℕ) : ℝ) / u) ^ (n + 1)) * ‖x‖ := by
                rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hpow (by positivity)
            _ ≤ ((n : ℝ) + 1) * (C / u) * (1 / 4 : ℝ) ^ n * ‖x‖ := by gcongr
            _ ≤ (C / m) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) * ‖x‖ := by
                have hcu : C / u ≤ C / m := div_le_div_of_nonneg_left hC hm_pos hm_le_u
                have h1 : ((n : ℝ) + 1) * (C / u) * (1 / 4 : ℝ) ^ n ≤
                    (C / m) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by
                  calc ((n : ℝ) + 1) * (C / u) * (1 / 4 : ℝ) ^ n
                      = (C / u) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by ring
                    _ ≤ (C / m) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) := by gcongr
                gcongr
        calc ‖∫ u in t₀..s, ((s - u) ^ n / (n.factorial : ℝ)) •
                iteratedDerivWithin (n + 1) f (Set.uIcc t₀ s) u‖
            ≤ ((C / m) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) * ‖x‖) * |s - t₀| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hint_bound
          _ = (|s - t₀| * (C / m)) * (((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) * ‖x‖ := by ring
      have hgeom1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) := by
        have hs1 := (summable_norm_pow_mul_geometric_of_norm_lt_one (k := 1)
          (r := (1 / 4 : ℝ)) (by norm_num)).tendsto_atTop_zero
        have hs1' : Tendsto (fun n : ℕ ↦ (n : ℝ) * (1 / 4 : ℝ) ^ n) atTop (𝓝 0) :=
          hs1.congr fun n ↦ by
            rw [pow_one, norm_mul, norm_pow, Real.norm_natCast,
              Real.norm_of_nonneg (show (0 : ℝ) ≤ 1 / 4 by norm_num)]
        have hs0 := (summable_geometric_of_norm_lt_one
          (show ‖(1 / 4 : ℝ)‖ < 1 by norm_num)).tendsto_atTop_zero
        simpa only [add_mul, one_mul, add_zero] using hs1'.add hs0
      exact squeeze_zero_norm hrem_bound
        (by simpa using (hgeom1.const_mul (|s - t₀| * (C / m))).mul_const ‖x‖)
  exact tendsto_nhds_unique htaylor_tend
    (by simpa only [sub_sub_cancel, sub_zero] using
      (tendsto_const_nhds (x := S.realOperator s x)).sub hrem_tend)

private lemma localTaylorExt_eq_of_mem_inter
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) {z : ℂ}
    (hz₁ : z ∈ Metric.ball (t₁ : ℂ) (analyticCritRadius C * t₁))
    (hz₂ : z ∈ Metric.ball (t₂ : ℂ) (analyticCritRadius C * t₂)) :
    localTaylorExt S hS hb hC hdom ht₁ z = localTaylorExt S hS hb hC hdom ht₂ z := by
  let U := Metric.ball (t₁ : ℂ) (analyticCritRadius C * t₁) ∩
    Metric.ball (t₂ : ℂ) (analyticCritRadius C * t₂)
  have hU_conn : IsPreconnected U :=
    ((convex_ball (t₁ : ℂ) (analyticCritRadius C * t₁)).inter
      (convex_ball (t₂ : ℂ) (analyticCritRadius C * t₂))).isPreconnected
  have hproj : ∀ {t : ℝ}, z ∈ Metric.ball (t : ℂ) (analyticCritRadius C * t) →
      (z.re : ℂ) ∈ Metric.ball (t : ℂ) (analyticCritRadius C * t) := fun {t} hz ↦ by
    rw [Metric.mem_ball, Complex.dist_eq] at hz ⊢
    refine lt_of_le_of_lt ?_ hz
    rw [← Complex.ofReal_sub, Complex.norm_real, show z.re - t = (z - (t : ℂ)).re by simp]
    exact Complex.abs_re_le_norm _
  have hre_mem : (z.re : ℂ) ∈ U := ⟨hproj hz₁, hproj hz₂⟩
  obtain ⟨δ, hδ_pos, hball⟩ :=
    Metric.isOpen_iff.mp (Metric.isOpen_ball.inter Metric.isOpen_ball) (z.re : ℂ) hre_mem
  have hfreq : ∃ᶠ w in 𝓝[≠] (z.re : ℂ),
      localTaylorExt S hS hb hC hdom ht₁ w = localTaylorExt S hS hb hC hdom ht₂ w := by
    rw [Filter.frequently_iff]
    intro V hV
    obtain ⟨u, hu, huV⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hV
    obtain ⟨ε, hε_pos, hεu⟩ := Metric.mem_nhds_iff.mp hu
    let η : ℝ := min δ ε / 2
    have hη_pos : 0 < η := half_pos (lt_min hδ_pos hε_pos)
    let w : ℂ := ((z.re + η : ℝ) : ℂ)
    have hw_dist : dist w (z.re : ℂ) = η := by
      rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
        add_sub_cancel_left, abs_of_pos hη_pos]
    have hw_ne : w ≠ (z.re : ℂ) := fun heq ↦ by rw [heq, dist_self] at hw_dist; linarith
    have hη_lt : η < min δ ε := half_lt_self (lt_min hδ_pos hε_pos)
    have hw_U : w ∈ U :=
      hball (by rw [Metric.mem_ball, hw_dist]; exact hη_lt.trans_le (min_le_left δ ε))
    have hw_V : w ∈ V :=
      huV ⟨hεu (by rw [Metric.mem_ball, hw_dist]; exact hη_lt.trans_le (min_le_right δ ε)), hw_ne⟩
    have hmem_Ioo : ∀ {t : ℝ}, w ∈ Metric.ball (t : ℂ) (analyticCritRadius C * t) →
        z.re + η ∈ Set.Ioo ((1 - analyticCritRadius C) * t) ((1 + analyticCritRadius C) * t) :=
      fun {t} hw_b ↦ by
        rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_lt] at hw_b
        constructor <;> linarith [hw_b.1, hw_b.2]
    refine ⟨w, hw_V, ?_⟩
    rw [localTaylorExt_eq_complexLinearOperator_of_mem_Ioo hb hC hdom ht₁ (hmem_Ioo hw_U.1),
      localTaylorExt_eq_complexLinearOperator_of_mem_Ioo hb hC hdom ht₂ (hmem_Ioo hw_U.2)]
  exact ((analyticOnNhd_localTaylorExt hb hC hdom ht₁).mono Set.inter_subset_left)
    |>.eqOn_of_preconnected_of_frequently_eq
      ((analyticOnNhd_localTaylorExt hb hC hdom ht₂).mono Set.inter_subset_right)
      hU_conn hre_mem hfreq ⟨hz₁, hz₂⟩

end Complete

end LocalTaylorExtension

/-! ### Section 4: Pazy's real-axis criterion and four-way equivalence -/

section AnalyticCriterion

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

private lemma mem_ball_re_of_mem_openSector_arctan {r : ℝ} {z : ℂ}
    (hz : z ∈ Complex.openSector (Real.arctan r)) :
    0 < z.re ∧ z ∈ Metric.ball (z.re : ℂ) (r * z.re) := by
  have hθπ : Real.arctan r < Real.pi / 2 := Real.arctan_lt_pi_div_two r
  obtain ⟨hz0, hzarg⟩ := Complex.mem_openSector_iff.mp hz
  have hcos_pos : 0 < Real.cos z.arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [abs_lt.mp hzarg], by linarith [abs_lt.mp hzarg]⟩
  have hre : 0 < z.re := by
    rw [← Complex.norm_mul_cos_arg z]
    exact mul_pos (norm_pos_iff.mpr hz0) hcos_pos
  refine ⟨hre, ?_⟩
  rw [Metric.mem_ball, Complex.dist_eq,
    show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
  have hratio_eq : z.im / z.re = Real.tan z.arg := by
    rw [← Complex.norm_mul_sin_arg z, ← Complex.norm_mul_cos_arg z, Real.tan_eq_sin_div_cos]
    have hnorm0 : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    field_simp [hnorm0, hcos_pos.ne']
  have htan_abs : |Real.tan z.arg| < r := by
    rw [abs_lt, ← Real.tan_arctan r]
    have hlo := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (x := -Real.arctan r) (y := z.arg)
      (by linarith : -(Real.pi / 2) < -Real.arctan r)
      (by linarith [(abs_lt.mp hzarg).2, hθπ] : z.arg < Real.pi / 2) (abs_lt.mp hzarg).1
    have hhi := Real.tan_lt_tan_of_lt_of_lt_pi_div_two
      (x := z.arg) (y := Real.arctan r)
      (by linarith [(abs_lt.mp hzarg).1] : -(Real.pi / 2) < z.arg) hθπ (abs_lt.mp hzarg).2
    rw [Real.tan_neg] at hlo
    exact ⟨hlo, hhi⟩
  have hdiv : |z.im| / z.re < r := by
    rw [← abs_of_pos hre, ← abs_div, hratio_eq]
    exact htan_abs
  exact (div_lt_iff₀ hre).mp hdiv

private lemma tendsto_localTaylorExt_sub_realOperator_zero
    {S : StronglyContinuousSemigroup X} {hS : S.IsComplexLinear}
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖)
    {y : X} (hy : y ∈ (S.complexGenerator hS).domain) :
    Tendsto (fun z : ℂ ↦
      (if hz : 0 < z.re then localTaylorExt S hS hb hC hdom hz z else 0) y -
        S.realOperator z.re y)
      (𝓝[Complex.openSector (Real.arctan (analyticCritRadius C))] 0) (𝓝 0) := by
  let Gy : X := S.complexGenerator hS ⟨y, hy⟩
  have hbd_y : ∀ᶠ z in 𝓝[Complex.openSector (Real.arctan (analyticCritRadius C))] 0,
      ‖(if hz : 0 < z.re then localTaylorExt S hS hb hC hdom hz z else 0) y -
        S.realOperator z.re y‖ ≤ ((4 / 3 : ℝ) * M₀ * ‖Gy‖) * |z.im| := by
    filter_upwards [self_mem_nhdsWithin] with z
      (hz : z ∈ Complex.openSector (Real.arctan (analyticCritRadius C)))
    obtain ⟨hz_re, hz_ball⟩ := mem_ball_re_of_mem_openSector_arctan hz
    simp only [hz_re, ↓reduceDIte]
    have hhasSum := hasSum_localTaylorSeries_apply hb hC hdom hz_re hz_ball y
    have hsum_tail : HasSum
        (fun m : ℕ ↦ (localTaylorSeries S hS hb hC hdom hz_re (m + 1) fun _ ↦ z - (z.re : ℂ)) y)
        (localTaylorExt S hS hb hC hdom hz_re z y - S.realOperator z.re y) := by
      have htail := (hasSum_nat_add_iff' 1).mpr hhasSum
      rw [Finset.sum_range_one] at htail
      have h0 : (localTaylorSeries S hS hb hC hdom hz_re 0 fun _ ↦ z - (z.re : ℂ)) y =
          S.realOperator z.re y := by
        dsimp only [localTaylorSeries]
        rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin, pow_zero,
          one_smul, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, localTaylorOp,
          S.generatorPowCompRealOperator_apply, LinearPMap.pow_zero_apply]
      rwa [h0] at htail
    have hgeom : HasSum (fun m : ℕ ↦ (M₀ * ‖Gy‖ * |z.im|) * (1 / 4 : ℝ) ^ m)
        (((4 / 3 : ℝ) * M₀ * ‖Gy‖) * |z.im|) := by
      simpa only [show (M₀ * ‖Gy‖ * |z.im|) * (1 - (1 / 4 : ℝ))⁻¹ =
          ((4 / 3 : ℝ) * M₀ * ‖Gy‖) * |z.im| by ring] using
        (hasSum_geometric_of_norm_lt_one (ξ := (1 / 4 : ℝ)) (by norm_num)).mul_left
          (M₀ * ‖Gy‖ * |z.im|)
    refine hsum_tail.norm_le_of_bounded hgeom fun m ↦ ?_
    have hdist_im : ‖z - (z.re : ℂ)‖ = |z.im| := by
      rw [show z - (z.re : ℂ) = (z.im : ℂ) * Complex.I by apply Complex.ext <;> simp,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I, mul_one]
    have him_lt : |z.im| < analyticCritRadius C * z.re := by
      simpa [Complex.dist_eq, hdist_im] using Metric.mem_ball.mp hz_ball
    have hterm_eq : (localTaylorSeries S hS hb hC hdom hz_re (m + 1)
          fun _ ↦ z - (z.re : ℂ)) y =
        ((z - (z.re : ℂ)) ^ (m + 1) * (((m + 1).factorial : ℂ)⁻¹)) •
          localTaylorOp S hS hb hC hdom m hz_re Gy := by
      dsimp only [localTaylorSeries]
      rw [ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_fin,
        smul_apply, smul_apply, smul_smul]
      congr 1
      exact localTaylorOp_succ_apply_of_mem_domain hb hC hdom m hz_re hy
    rw [hterm_eq, norm_smul, norm_mul, norm_pow, hdist_im, norm_inv, Complex.norm_natCast]
    cases m with
    | zero =>
      have hnorm0_op : ‖localTaylorOp S hS hb hC hdom 0 hz_re‖ ≤ M₀ :=
        (norm_localTaylorOp_le hb hC hdom 0 hz_re).trans_eq (by simp only [↓reduceIte])
      have hnorm0 : ‖localTaylorOp S hS hb hC hdom 0 hz_re Gy‖ ≤ M₀ * ‖Gy‖ :=
        (localTaylorOp S hS hb hC hdom 0 hz_re).le_of_opNorm_le hnorm0_op Gy
      simp only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, inv_one, mul_one, pow_zero]
      exact (mul_le_mul_of_nonneg_left hnorm0 (abs_nonneg z.im)).trans_eq (by ring)
    | succ j =>
      have hnorm_j_op : ‖localTaylorOp S hS hb hC hdom (j + 1) hz_re‖ ≤
          (C * ((j + 1 : ℕ) : ℝ) / z.re) ^ (j + 1) :=
        (norm_localTaylorOp_le hb hC hdom (j + 1) hz_re).trans_eq
          (by simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte])
      have hnorm_j : ‖localTaylorOp S hS hb hC hdom (j + 1) hz_re Gy‖ ≤
          (C * ((j + 1 : ℕ) : ℝ) / z.re) ^ (j + 1) * ‖Gy‖ :=
        (localTaylorOp S hS hb hC hdom (j + 1) hz_re).le_of_opNorm_le hnorm_j_op Gy
      have hfact_mono : ((j + 1).factorial : ℝ) ≤ ((j + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ (j + 1))
      have hfact := inv_factorial_mul_pow_div_le hC hz_re (abs_nonneg z.im)
        ((div_le_iff₀ hz_re).mpr him_lt.le) (analyticCritRadius_mul_max_mul_exp_le C) (j + 1)
      have hsub : |z.im| ^ (j + 2) * ((j + 2).factorial : ℝ)⁻¹ *
          ‖localTaylorOp S hS hb hC hdom (j + 1) hz_re Gy‖ ≤
          (1 / 4 : ℝ) ^ (j + 1) * ‖Gy‖ * |z.im| := by
        calc |z.im| ^ (j + 2) * ((j + 2).factorial : ℝ)⁻¹ *
              ‖localTaylorOp S hS hb hC hdom (j + 1) hz_re Gy‖
            ≤ |z.im| ^ (j + 2) * ((j + 1).factorial : ℝ)⁻¹ *
                ((C * ((j + 1 : ℕ) : ℝ) / z.re) ^ (j + 1) * ‖Gy‖) := by gcongr
          _ = (((j + 1).factorial : ℝ)⁻¹ * (C * ((j + 1 : ℕ) : ℝ) / z.re) ^ (j + 1) *
                |z.im| ^ (j + 1)) * ‖Gy‖ * |z.im| := by rw [pow_succ |z.im|]; ring
          _ ≤ (1 / 4 : ℝ) ^ (j + 1) * ‖Gy‖ * |z.im| := by gcongr
      rcases subsingleton_or_nontrivial X with _ | _
      · simp [Subsingleton.elim Gy 0]
      · have h1M₀ := one_le_of_nontrivial_of_norm_realOperator_zero_le (hb 0 le_rfl)
        calc |z.im| ^ (j + 1 + 1) * ((j + 1 + 1).factorial : ℝ)⁻¹ *
              ‖localTaylorOp S hS hb hC hdom (j + 1) hz_re Gy‖
            ≤ (1 / 4 : ℝ) ^ (j + 1) * ‖Gy‖ * |z.im| := hsub
          _ ≤ M₀ * ‖Gy‖ * |z.im| * (1 / 4 : ℝ) ^ (j + 1) := by
              have hnn : 0 ≤ (1 / 4 : ℝ) ^ (j + 1) * ‖Gy‖ * |z.im| := by positivity
              calc (1 / 4 : ℝ) ^ (j + 1) * ‖Gy‖ * |z.im|
                  ≤ M₀ * ((1 / 4 : ℝ) ^ (j + 1) * ‖Gy‖ * |z.im|) :=
                    le_mul_of_one_le_left hnn h1M₀
                _ = M₀ * ‖Gy‖ * |z.im| * (1 / 4 : ℝ) ^ (j + 1) := by ring
  have hz_im : Tendsto (fun z : ℂ ↦ |z.im|)
      (𝓝[Complex.openSector (Real.arctan (analyticCritRadius C))] 0) (𝓝 0) := by
    have h0 := (Complex.continuous_im.continuousAt (x := (0 : ℂ))).abs.tendsto.mono_left
      (nhdsWithin_le_nhds (a := (0 : ℂ))
        (s := Complex.openSector (Real.arctan (analyticCritRadius C))))
    simpa only [Complex.zero_im, abs_zero] using h0
  exact squeeze_zero_norm' hbd_y (by simpa using hz_im.const_mul ((4 / 3 : ℝ) * M₀ * ‖Gy‖))

/-- **Pazy's real-axis analyticity criterion** (strong extension form): if $S$ is a uniformly
bounded complex-linear $C_0$-semigroup on a complex Banach space $X$ with $\|S(t)\| \le M_0$
($t \ge 0$) whose complex generator $G$ satisfies $S(t)(X) \subseteq D(G)$ and
$\|G S(t) x\| \le (C / t) \|x\|$ for all $t > 0$ and $x \in X$ ($C \ge 0$), then there exist
$\theta \in (0, \pi / 2)$ and a bounded analytic extension
$T_{\mathrm{ext}} \colon \Sigma_\theta \to \mathcal{L}(X)$ of $S$ satisfying
$\|T_{\mathrm{ext}}(z)\| \le 2 M_0$ on $\Sigma_\theta$ and
$\lim_{\Sigma_\theta \ni z \to 0} T_{\mathrm{ext}}(z) x = x$ for every $x \in X$. -/
theorem exists_isBoundedAnalyticExtension_of_parabolicSmoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) :
    ∃ θ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∃ T_ext : ℂ → X →L[ℂ] X,
      S.IsBoundedAnalyticExtension hS θ T_ext ∧
      (∀ z ∈ Complex.openSector θ, ‖T_ext z‖ ≤ 2 * M₀) ∧
      (∀ x : X, Tendsto (fun z : ℂ ↦ T_ext z x) (𝓝[Complex.openSector θ] 0) (𝓝 x)) := by
  let θ : ℝ := Real.arctan (analyticCritRadius C)
  have hr_pos : 0 < analyticCritRadius C := analyticCritRadius_pos C
  have hθ0 : 0 < θ := Real.arctan_pos.mpr hr_pos
  have hθπ : θ < Real.pi / 2 := Real.arctan_lt_pi_div_two (analyticCritRadius C)
  let T_ext : ℂ → X →L[ℂ] X := fun z ↦
    if hz : 0 < z.re then localTaylorExt S hS hb hC hdom hz z else 0
  have hM₀ : 0 ≤ M₀ := (norm_nonneg _).trans (hb 0 le_rfl)
  have hdiff : DifferentiableOn ℂ T_ext (Complex.openSector θ) := by
    intro z₀ hz₀
    obtain ⟨hz₀_re, hz₀_ball⟩ := mem_ball_re_of_mem_openSector_arctan hz₀
    have hV_nhds : (Complex.openSector θ ∩
        Metric.ball (z₀.re : ℂ) (analyticCritRadius C * z₀.re)) ∈ 𝓝 z₀ :=
      ((Complex.isOpen_openSector θ).inter Metric.isOpen_ball).mem_nhds ⟨hz₀, hz₀_ball⟩
    have heq : T_ext =ᶠ[𝓝 z₀] localTaylorExt S hS hb hC hdom hz₀_re := by
      filter_upwards [hV_nhds] with w ⟨hw_sec, hw_ball0⟩
      obtain ⟨hw_re, hw_ball⟩ := mem_ball_re_of_mem_openSector_arctan hw_sec
      dsimp only [T_ext]
      simp only [hw_re, ↓reduceDIte]
      exact localTaylorExt_eq_of_mem_inter hb hC hdom hw_re hz₀_re hw_ball hw_ball0
    have hda := (analyticOnNhd_localTaylorExt hb hC hdom hz₀_re z₀ hz₀_ball).differentiableAt
    exact (hda.congr_of_eventuallyEq heq).differentiableWithinAt
  have hpos : ∀ t : ℝ, 0 < t → T_ext (t : ℂ) = S.complexLinearOperator hS t.toNNReal :=
    fun t ht ↦ by
      have htre : 0 < (t : ℂ).re := by simpa using ht
      dsimp only [T_ext]
      simp only [htre, ↓reduceDIte]
      have hmem : t ∈
          Set.Ioo ((1 - analyticCritRadius C) * t) ((1 + analyticCritRadius C) * t) := by
        have hr_lt := analyticCritRadius_lt_one C; constructor <;> nlinarith
      exact localTaylorExt_eq_complexLinearOperator_of_mem_Ioo hb hC hdom ht hmem
  have hbound : ∀ z ∈ Complex.openSector θ, ‖T_ext z‖ ≤ 2 * M₀ := fun z hz ↦ by
    obtain ⟨hz_re, hz_ball⟩ := mem_ball_re_of_mem_openSector_arctan hz
    dsimp only [T_ext]
    simp only [hz_re, ↓reduceDIte]
    exact (norm_localTaylorExt_le hb hC hdom hz_re hz_ball).trans (by linarith)
  have hlim_dom : ∀ y ∈ ((S.complexGenerator hS).domain : Set X),
      Tendsto (fun z : ℂ ↦ T_ext z y) (𝓝[Complex.openSector θ] 0) (𝓝 y) := fun y hy ↦ by
    have hz_re : Tendsto (fun z : ℂ ↦ z.re) (𝓝[Complex.openSector θ] 0) (𝓝 0) := by
      have h0 := (Complex.continuous_re.continuousAt (x := (0 : ℂ))).tendsto.mono_left
        (nhdsWithin_le_nhds (a := (0 : ℂ)) (s := Complex.openSector θ))
      simpa only [Complex.zero_re] using h0
    have hre_tend : Tendsto (fun z : ℂ ↦ S.realOperator z.re y)
        (𝓝[Complex.openSector θ] 0) (𝓝 y) := by
      have h1 := ((S.continuous_realOperator_apply y).tendsto 0).comp hz_re
      change Tendsto (fun z : ℂ ↦ S.realOperator z.re y)
        (𝓝[Complex.openSector θ] 0) (𝓝 (S.realOperator 0 y)) at h1
      rwa [S.realOperator_zero_apply] at h1
    have hsub := tendsto_localTaylorExt_sub_realOperator_zero hb hC hdom hy
    change Tendsto (fun z : ℂ ↦ T_ext z y - S.realOperator z.re y)
      (𝓝[Complex.openSector θ] 0) (𝓝 0) at hsub
    simpa only [sub_add_cancel, zero_add] using hsub.add hre_tend
  have hlim : ∀ x : X, Tendsto (fun z : ℂ ↦ T_ext z x) (𝓝[Complex.openSector θ] 0) (𝓝 x) :=
    fun x ↦ by
      have hdense : Dense ((S.complexGenerator hS).domain : Set X) := by
        rw [S.complexGenerator_domain hS]; exact S.dense_complexDomain hS
      have hbd_ev : ∀ᶠ z : ℂ in 𝓝[Complex.openSector θ] 0, ‖T_ext z‖ ≤ 2 * M₀ := by
        filter_upwards [self_mem_nhdsWithin] with z hz; exact hbound z hz
      simpa only [ContinuousLinearMap.id_apply] using
        ContinuousLinearMap.tendsto_apply_of_dense (g := ContinuousLinearMap.id ℂ X)
          hdense hbd_ev
          (fun y hy ↦ by simpa only [ContinuousLinearMap.id_apply] using hlim_dom y hy) x
  exact ⟨θ, ⟨hθ0, hθπ⟩, T_ext,
    (S.isBoundedAnalyticExtension_iff hS θ T_ext).mpr
      ⟨hθ0, hdiff, hpos, 2 * M₀, by linarith, hbound⟩,
    hbound, hlim⟩

/-- **Pazy's real-axis analyticity criterion**: a uniformly bounded complex-linear $C_0$-semigroup
on a complex Banach space whose operators map into $D(G)$ at positive times with $\|G S(t) x\| \le
(C / t) \|x\|$ ($C \ge 0$) is a bounded analytic $C_0$-semigroup. -/
theorem isBoundedAnalyticSemigroup_of_parabolicSmoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) :
    S.IsBoundedAnalyticSemigroup hS := by
  obtain ⟨θ, hθ, T_ext, hT, _, _⟩ :=
    S.exists_isBoundedAnalyticExtension_of_parabolicSmoothing hS hb hC hdom
  exact (S.isBoundedAnalyticSemigroup_iff hS).mpr ⟨θ, hθ, T_ext, hT⟩

/-- Helper variant of `isBoundedAnalyticSemigroup_of_parabolicSmoothing` taking
`S.HasGrowthBound 0 M₀`. -/
theorem isBoundedAnalyticSemigroup_of_hasGrowthBound_of_parabolicSmoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : S.HasGrowthBound 0 M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) :
    S.IsBoundedAnalyticSemigroup hS :=
  S.isBoundedAnalyticSemigroup_of_parabolicSmoothing hS
    (fun t ht ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t ht) hC hdom

/-- Sectoriality conclusion from Pazy's real-axis criterion: the negative complex generator $-G$ is
sectorial of some angle $\omega \in (0, \pi / 2)$. -/
theorem isSectorialOfAngle_neg_complexGenerator_of_parabolicSmoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
      ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) :
    ∃ ω ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), (-S.complexGenerator hS).IsSectorialOfAngle ω :=
  (S.isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle hS).mp
    (S.isBoundedAnalyticSemigroup_of_parabolicSmoothing hS hb hC hdom)

/-- Bidirectional equivalence between `IsBoundedAnalyticSemigroup` and uniform boundedness plus
two-constant $(M_0, C)$ parabolic smoothing. -/
theorem isBoundedAnalyticSemigroup_iff_parabolicSmoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsBoundedAnalyticSemigroup hS ↔
      ∃ M₀ C : ℝ, 0 ≤ M₀ ∧ 0 ≤ C ∧ (∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) ∧
        (∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
          ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) := by
  constructor
  · intro hba
    obtain ⟨M, hM, hb, hsm⟩ := hba.exists_uniform_bound_and_parabolicSmoothing
    exact ⟨M, M, hM.le, hM.le, hb, fun t ht x ↦
      ⟨hba.realOperator_mem_complexDomain ht x,
        hba.norm_complexGenerator_realOperator_le ht (hsm ht) x⟩⟩
  · rintro ⟨_, C, _, hC, hb, hdom⟩
    exact S.isBoundedAnalyticSemigroup_of_parabolicSmoothing hS hb hC hdom

/-- Single-constant bidirectional equivalence between `IsBoundedAnalyticSemigroup` and uniform
boundedness plus parabolic smoothing matching
`IsBoundedAnalyticSemigroup.exists_uniform_bound_and_parabolicSmoothing`. -/
theorem isBoundedAnalyticSemigroup_iff_exists_uniform_bound_and_parabolicSmoothing
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    S.IsBoundedAnalyticSemigroup hS ↔
      ∃ M : ℝ, 0 < M ∧ (∀ t ≥ 0, ‖S.realOperator t‖ ≤ M) ∧
        (∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
          ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (M / t) * ‖x‖) := by
  constructor
  · intro hba
    obtain ⟨M, hM, hb, hsm⟩ := hba.exists_uniform_bound_and_parabolicSmoothing
    exact ⟨M, hM, hb, fun t ht x ↦
      ⟨hba.realOperator_mem_complexDomain ht x,
        hba.norm_complexGenerator_realOperator_le ht (hsm ht) x⟩⟩
  · rintro ⟨M, hM, hb, hdom⟩
    exact S.isBoundedAnalyticSemigroup_of_parabolicSmoothing hS hb hM.le hdom

/-- **Engel–Nagel / Pazy four-way characterization of bounded analytic $C_0$-semigroups**:
equivalence of bounded analyticity, sectoriality of $-G$ of angle $\omega \in (0, \pi / 2)$,
uniform boundedness with real-axis $O(1 / t)$ parabolic smoothing, and bounded analytic extension
with strong convergence $\lim_{\Sigma_\alpha \ni z \to 0} T_{\mathrm{ext}}(z) x = x$. -/
theorem isBoundedAnalyticSemigroup_tfae
    (S : StronglyContinuousSemigroup X) (hS : S.IsComplexLinear) :
    List.TFAE [
      S.IsBoundedAnalyticSemigroup hS,
      ∃ ω ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), (-S.complexGenerator hS).IsSectorialOfAngle ω,
      ∃ M : ℝ, 0 < M ∧ (∀ t ≥ 0, ‖S.realOperator t‖ ≤ M) ∧
        (∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ (S.complexGenerator hS).domain,
          ‖S.complexGenerator hS ⟨S.realOperator t x, hx⟩‖ ≤ (M / t) * ‖x‖),
      ∃ α ∈ Set.Ioo (0 : ℝ) (Real.pi / 2), ∃ T_ext : ℂ → X →L[ℂ] X,
        S.IsBoundedAnalyticExtension hS α T_ext ∧
        (∀ x : X, Tendsto (fun z : ℂ ↦ T_ext z x) (𝓝[Complex.openSector α] 0) (𝓝 x))
    ] := by
  tfae_have 1 ↔ 2 := S.isBoundedAnalyticSemigroup_iff_exists_isSectorialOfAngle hS
  tfae_have 1 → 3 := fun hba ↦
    (S.isBoundedAnalyticSemigroup_iff_exists_uniform_bound_and_parabolicSmoothing hS).mp hba
  tfae_have 3 → 4 := by
    rintro ⟨M, hM, hb, hdom⟩
    obtain ⟨θ, hθ, T_ext, hT, _, hlim⟩ :=
      S.exists_isBoundedAnalyticExtension_of_parabolicSmoothing hS hb hM.le hdom
    exact ⟨θ, hθ, T_ext, hT, hlim⟩
  tfae_have 4 → 1 := by
    rintro ⟨α, hα, T_ext, hT, _⟩
    exact (S.isBoundedAnalyticSemigroup_iff hS).mpr ⟨α, hα, T_ext, hT⟩
  tfae_finish

end AnalyticCriterion

/-! ### Section 5: Real-Banach-space complexification bridge -/

section ComplexificationBridge

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- **Real-Banach-space complexification bridge**: if a $C_0$-semigroup $S$ on a real Banach space
$X$ satisfies $\|S(t)\| \le M_0$ ($t \ge 0$) and $S(t) x \in D(A)$ with
$\|A S(t) x\| \le (C / t) \|x\|$ ($t > 0$, $x \in X$, $C \ge 0$), then its Taylor-norm
complexification `S.complexify` satisfies the complex parabolic smoothing hypotheses with the exact
same constants $(M_0, C)$ and is therefore a bounded analytic $C_0$-semigroup on
`TauCeti.Complexification X`. -/
theorem complexify_isBoundedAnalyticSemigroup_of_parabolicSmoothing
    (S : StronglyContinuousSemigroup X)
    {M₀ C : ℝ} (hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ S.generator.domain,
      ‖S.generator ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) :
    S.complexify.IsBoundedAnalyticSemigroup S.isComplexLinear_complexify := by
  refine S.complexify.isBoundedAnalyticSemigroup_of_parabolicSmoothing S.isComplexLinear_complexify
    (M₀ := M₀) (C := C)
    (fun t ht ↦ by rw [S.norm_complexify_realOperator t]; exact hb t ht)
    hC fun t ht z ↦ ?_
  obtain ⟨hre, _⟩ := hdom t ht z.re
  obtain ⟨him, _⟩ := hdom t ht z.im
  have hz_re : (S.complexify.realOperator t z).re = S.realOperator t z.re := by
    rw [S.complexify_realOperator, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.complexify_apply_re]
  have hz_im : (S.complexify.realOperator t z).im = S.realOperator t z.im := by
    rw [S.complexify_realOperator, ContinuousLinearMap.coe_restrictScalars',
      ContinuousLinearMap.complexify_apply_im]
  have hz_dom : S.complexify.realOperator t z ∈
      (S.complexify.complexGenerator S.isComplexLinear_complexify).domain := by
    rw [complexGenerator_domain, mem_complexDomain_iff, S.mem_complexify_domain_iff, hz_re, hz_im]
    exact ⟨by rwa [← S.generator_domain], by rwa [← S.generator_domain]⟩
  refine ⟨hz_dom, ?_⟩
  rw [TauCeti.Complexification.norm_le_iff]
  intro w
  let xw : X := ((w : ℂ) • z).re
  obtain ⟨hxw, hxw_le⟩ := hdom t ht xw
  have hz_cdom : S.complexify.realOperator t z ∈ S.complexify.domain := by
    rwa [← S.complexify.mem_complexDomain_iff S.isComplexLinear_complexify,
      ← complexGenerator_domain]
  have hgen_re : (S.complexify.complexGenerator S.isComplexLinear_complexify
        ⟨S.complexify.realOperator t z, hz_dom⟩).re = S.generator ⟨S.realOperator t z.re, hre⟩ := by
    rw [complexGenerator_apply, S.complexify_generator_apply_re hz_cdom]
    exact congrArg S.generator (Subtype.ext hz_re)
  have hgen_im : (S.complexify.complexGenerator S.isComplexLinear_complexify
        ⟨S.complexify.realOperator t z, hz_dom⟩).im = S.generator ⟨S.realOperator t z.im, him⟩ := by
    rw [complexGenerator_apply, S.complexify_generator_apply_im hz_cdom]
    exact congrArg S.generator (Subtype.ext hz_im)
  have hrot_eq : ((w : ℂ) • S.complexify.complexGenerator S.isComplexLinear_complexify
        ⟨S.complexify.realOperator t z, hz_dom⟩).re = S.generator ⟨S.realOperator t xw, hxw⟩ := by
    rw [TauCeti.Complexification.smul_re, hgen_re, hgen_im, ← S.generator.map_smul,
      ← S.generator.map_smul, ← S.generator.map_sub]
    refine congrArg S.generator (Subtype.ext ?_)
    change (w : ℂ).re • S.realOperator t z.re - (w : ℂ).im • S.realOperator t z.im =
      S.realOperator t (((w : ℂ) • z).re)
    rw [TauCeti.Complexification.smul_re, (S.realOperator t).map_sub,
      (S.realOperator t).map_smul, (S.realOperator t).map_smul]
  rw [hrot_eq]
  exact hxw_le.trans (mul_le_mul_of_nonneg_left
    (TauCeti.Complexification.norm_circle_smul_re_le w z) (div_nonneg hC ht.le))

/-- Helper variant of `complexify_isBoundedAnalyticSemigroup_of_parabolicSmoothing` taking
`S.HasGrowthBound 0 M₀`. -/
theorem complexify_isBoundedAnalyticSemigroup_of_hasGrowthBound_of_parabolicSmoothing
    (S : StronglyContinuousSemigroup X)
    {M₀ C : ℝ} (hb : S.HasGrowthBound 0 M₀) (hC : 0 ≤ C)
    (hdom : ∀ t > 0, ∀ x : X, ∃ hx : S.realOperator t x ∈ S.generator.domain,
      ‖S.generator ⟨S.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) :
    S.complexify.IsBoundedAnalyticSemigroup S.isComplexLinear_complexify :=
  S.complexify_isBoundedAnalyticSemigroup_of_parabolicSmoothing
    (fun t ht ↦ by simpa only [zero_mul, Real.exp_zero, mul_one] using hb.bound t ht) hC hdom

end ComplexificationBridge

/-! ### Section 6: Positive, real-complexification, and sharpness witnesses -/

section Witnesses

/-- Positive witness: `diagDecaySemigroup` on `EuclideanSpace ℂ (Fin 2)` satisfies Pazy's real-axis
criterion with $M_0 = C = 1$, giving an independent verification of
`isBoundedAnalyticSemigroup_diagDecaySemigroup` via
`isBoundedAnalyticSemigroup_of_parabolicSmoothing`. -/
theorem diagDecaySemigroup_parabolicSmoothing_witness :
    (∀ t ≥ 0, ‖diagDecaySemigroup.realOperator t‖ ≤ 1) ∧
    (∀ t > 0, ∀ x : EuclideanSpace ℂ (Fin 2),
      ∃ hx : diagDecaySemigroup.realOperator t x ∈
          (diagDecaySemigroup.complexGenerator isComplexLinear_diagDecaySemigroup).domain,
        ‖diagDecaySemigroup.complexGenerator isComplexLinear_diagDecaySemigroup
            ⟨diagDecaySemigroup.realOperator t x, hx⟩‖ ≤ (1 / t) * ‖x‖) ∧
    diagDecaySemigroup.IsBoundedAnalyticSemigroup isComplexLinear_diagDecaySemigroup := by
  have hb : ∀ t ≥ 0, ‖diagDecaySemigroup.realOperator t‖ ≤ 1 := fun t ht ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hasGrowthBound_diagDecaySemigroup.bound t ht
  have hdom : ∀ t > 0, ∀ x : EuclideanSpace ℂ (Fin 2),
      ∃ hx : diagDecaySemigroup.realOperator t x ∈
          (diagDecaySemigroup.complexGenerator isComplexLinear_diagDecaySemigroup).domain,
        ‖diagDecaySemigroup.complexGenerator isComplexLinear_diagDecaySemigroup
            ⟨diagDecaySemigroup.realOperator t x, hx⟩‖ ≤ (1 / t) * ‖x‖ := fun t ht x ↦
    ⟨isBoundedAnalyticSemigroup_diagDecaySemigroup.realOperator_mem_complexDomain ht x,
      isBoundedAnalyticSemigroup_diagDecaySemigroup.norm_complexGenerator_realOperator_le ht
        (parabolicSmoothing_diagDecaySemigroup ht) x⟩
  exact ⟨hb, hdom, diagDecaySemigroup.isBoundedAnalyticSemigroup_of_parabolicSmoothing
    isComplexLinear_diagDecaySemigroup hb zero_le_one hdom⟩

/-- Real-Banach-space complexification witness: the scalar decay semigroup
$S(t) x = e^{-t} x$ on $\mathbb{R}$ generated by $-\mathrm{id}_{\mathbb{R}}$ satisfies the
real-space hypotheses with $M_0 = C = 1$, so `S.complexify` is a bounded analytic
$C_0$-semigroup on `TauCeti.Complexification ℝ`. -/
theorem realScalarDecaySemigroup_complexify_witness :
    let A : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    let S : StronglyContinuousSemigroup ℝ := StronglyContinuousSemigroup.ofBounded A
    (∀ t ≥ 0, ‖S.realOperator t‖ ≤ 1) ∧
    (∀ t > 0, ∀ x : ℝ,
      ∃ hx : S.realOperator t x ∈ S.generator.domain,
        ‖S.generator ⟨S.realOperator t x, hx⟩‖ ≤ (1 / t) * ‖x‖) ∧
    S.complexify.IsBoundedAnalyticSemigroup S.isComplexLinear_complexify := by
  intro A S
  have hexp_op : ∀ t ≥ 0, S.realOperator t = Real.exp (-t) • ContinuousLinearMap.id ℝ ℝ :=
    fun t ht ↦ by
      refine ContinuousLinearMap.ext fun x ↦ ?_
      dsimp only [S]
      rw [StronglyContinuousSemigroup.realOperator_def, ofBounded_apply_apply,
        Real.coe_toNNReal t ht, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
        Real.exp_eq_exp_ℝ,
        ContinuousLinearMap.exp_apply_of_apply_eq_smul (t • A) (show (t • A) x = (-t) • x by
          simp [A]),
        smul_eq_mul]
  have hb : ∀ t ≥ 0, ‖S.realOperator t‖ ≤ 1 := fun t ht ↦ by
    rw [hexp_op t ht, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
      ContinuousLinearMap.norm_id, mul_one]
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hdom : ∀ t > 0, ∀ x : ℝ, ∃ hx : S.realOperator t x ∈ S.generator.domain,
      ‖S.generator ⟨S.realOperator t x, hx⟩‖ ≤ (1 / t) * ‖x‖ := fun t ht x ↦ by
    have hx : S.realOperator t x ∈ S.generator.domain := by
      dsimp only [S]
      rw [StronglyContinuousSemigroup.generator_domain, ofBounded_domain_eq_top]; trivial
    refine ⟨hx, ?_⟩
    have hgen_eq : S.generator ⟨S.realOperator t x, hx⟩ = A (S.realOperator t x) := by
      have hheq : S.generator = A.toLinearMap.toPMap ⊤ := by
        dsimp only [S]; exact ofBounded_generator A
      have hx' : S.realOperator t x ∈ (A.toLinearMap.toPMap ⊤).domain := trivial
      calc S.generator ⟨S.realOperator t x, hx⟩
          = (A.toLinearMap.toPMap ⊤) ⟨S.realOperator t x, hx'⟩ := by
            revert hx; rw [hheq]; intro hx; rfl
        _ = A (S.realOperator t x) := rfl
    rw [hgen_eq, hexp_op t ht.le]
    simp only [A, neg_apply, ContinuousLinearMap.id_apply, smul_apply, smul_eq_mul, norm_neg,
      Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos (-t))]
    have ht_exp : t * Real.exp (-t) ≤ 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos t)]
      linarith [Real.add_one_le_exp t]
    exact mul_le_mul_of_nonneg_right ((le_div_iff₀' ht).mpr ht_exp) (abs_nonneg x)
  exact ⟨hb, hdom,
    S.complexify_isBoundedAnalyticSemigroup_of_parabolicSmoothing hb zero_le_one hdom⟩

/-- Sharpness witness: `unitaryPhaseSemigroup` on $\mathbb{C}$ is uniformly bounded
($\|S(t)\| \le 1$), maps $\mathbb{C}$ into $D(G)$ for all $t > 0$, and even satisfies the local
$O(1 / t)$ bound on $(0, 1]$, yet fails the global $O(1 / t)$ parabolic smoothing hypothesis on
$(0, \infty)$ and is not a bounded analytic semigroup. -/
theorem unitaryPhaseSemigroup_local_parabolicSmoothing_not_global :
    (∀ t ≥ 0, ‖unitaryPhaseSemigroup.realOperator t‖ ≤ 1) ∧
    (∀ t > 0, t ≤ 1 → ∀ x : ℂ,
      ∃ hx : unitaryPhaseSemigroup.realOperator t x ∈
          (unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup).domain,
        ‖unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup
            ⟨unitaryPhaseSemigroup.realOperator t x, hx⟩‖ ≤ (1 / t) * ‖x‖) ∧
    (¬ ∃ C : ℝ, ∀ t > 0, ∀ x : ℂ,
      ∃ hx : unitaryPhaseSemigroup.realOperator t x ∈
          (unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup).domain,
        ‖unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup
            ⟨unitaryPhaseSemigroup.realOperator t x, hx⟩‖ ≤ (C / t) * ‖x‖) ∧
    ¬ unitaryPhaseSemigroup.IsBoundedAnalyticSemigroup isComplexLinear_unitaryPhaseSemigroup := by
  have hb : ∀ t ≥ 0, ‖unitaryPhaseSemigroup.realOperator t‖ ≤ 1 := fun t ht ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using
      hasGrowthBound_unitaryPhaseSemigroup.bound t ht
  have horb : HasDerivWithinAt (fun s : ℝ ↦ unitaryPhaseSemigroup.realOperator s (1 : ℂ))
      Complex.I (Set.Ici 0) 0 := by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * Complex.I) Complex.I 0 := by
      simpa only [id_eq, Complex.ofReal_one, one_mul] using
        (hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const Complex.I
    refine ((hlin.cexp.hasDerivWithinAt (s := Set.Ici 0)).congr_deriv (by simp)).congr ?_ ?_
    · intro s (hs : 0 ≤ s)
      rw [unitaryPhaseSemigroup.realOperator_def,
        ← unitaryPhaseSemigroup.complexLinearOperator_apply isComplexLinear_unitaryPhaseSemigroup]
      simp [unitaryPhaseSemigroup_apply, Real.coe_toNNReal s hs]
    · simp
  obtain ⟨h1_dom, hgen1⟩ :=
    (unitaryPhaseSemigroup.realOperator_hasDerivWithinAt_zero_iff 1 Complex.I).mp horb
  have h1_cdom : (1 : ℂ) ∈ (unitaryPhaseSemigroup.complexGenerator
      isComplexLinear_unitaryPhaseSemigroup).domain := by
    rwa [complexGenerator_domain, mem_complexDomain_iff]
  have hloc : ∀ t > 0, t ≤ 1 → ∀ x : ℂ,
      ∃ hx : unitaryPhaseSemigroup.realOperator t x ∈
          (unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup).domain,
        ‖unitaryPhaseSemigroup.complexGenerator
            isComplexLinear_unitaryPhaseSemigroup
            ⟨unitaryPhaseSemigroup.realOperator t x, hx⟩‖ ≤ (1 / t) * ‖x‖ := by
    intro t ht ht1 x
    let y : ℂ := unitaryPhaseSemigroup.realOperator t x
    have hy_dom : y ∈ (unitaryPhaseSemigroup.complexGenerator
        isComplexLinear_unitaryPhaseSemigroup).domain := by
      simpa only [smul_eq_mul, mul_one] using
        (unitaryPhaseSemigroup.complexGenerator
          isComplexLinear_unitaryPhaseSemigroup).domain.smul_mem y h1_cdom
    refine ⟨hy_dom, ?_⟩
    have hy_eq : y = Complex.exp ((t : ℂ) * Complex.I) * x := by
      dsimp only [y]
      rw [unitaryPhaseSemigroup.realOperator_def,
        ← unitaryPhaseSemigroup.complexLinearOperator_apply isComplexLinear_unitaryPhaseSemigroup]
      simp [unitaryPhaseSemigroup_apply, Real.coe_toNNReal t ht.le]
    have hmk : (⟨y, hy_dom⟩ : (unitaryPhaseSemigroup.complexGenerator
        isComplexLinear_unitaryPhaseSemigroup).domain) = y • ⟨1, h1_cdom⟩ :=
      Subtype.ext (by simp)
    have hgen_y : unitaryPhaseSemigroup.complexGenerator isComplexLinear_unitaryPhaseSemigroup
        ⟨y, hy_dom⟩ = y * Complex.I := by
      rw [hmk, (unitaryPhaseSemigroup.complexGenerator
          isComplexLinear_unitaryPhaseSemigroup).map_smul,
        complexGenerator_apply, hgen1, smul_eq_mul]
    rw [hgen_y, hy_eq, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I,
      one_mul, mul_one]
    exact le_mul_of_one_le_left (norm_nonneg x) ((one_le_div ht).mpr ht1)
  refine ⟨hb, hloc, ?_, not_isBoundedAnalyticSemigroup_unitaryPhaseSemigroup⟩
  rintro ⟨C, hC⟩
  apply unitaryPhaseSemigroup_not_parabolicSmoothing
  refine ⟨C, fun {t} ht x ↦ ?_⟩
  obtain ⟨hx, hbd⟩ := hC t ht x
  refine ⟨hx, ?_⟩
  exact (mul_le_mul_of_nonneg_left hbd ht.le).trans_eq (by field_simp [ht.ne'])

end Witnesses

end TauCeti.Semigroups.StronglyContinuousSemigroup

end
