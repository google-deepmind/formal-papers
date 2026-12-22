module

public import PaperLib.Analysis.PositiveTypeOperator.Semigroup
public import TauCeti.Analysis.Semigroups.GrowthBound

import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# General Moment Interpolation, Injectivity, and Restricted $C_0$-Semigroup

This module develops the general moment interpolation inequality, kernel invariance, and
restricted $C_0$-semigroup theory for the Balakrishnan fractional powers $G^p$ ($p \ge 0$) of a
positive-type bounded linear operator $G \in \mathcal{L}(E)$ on a real Banach space $E$, without
requiring $G$ to have dense range.

## Main declarations

* `ContinuousLinearMap.norm_posResolvent_comp_posTypePow_le`: fractional resolvent bound
  $\|(G + s I)^{-1} G^r\| \le 2(\kappa + 1)^2 s^{r - 1}$ for $0 < r < 1$ and $s > 0$.
* `ContinuousLinearMap.exists_norm_posTypePow_apply_le_interp`: general moment interpolation
  inequality $\|G^p u\| \le c \|G^q u\|^{p / q} \|u\|^{1 - p / q}$ for arbitrary $0 < p < q$.
* `ContinuousLinearMap.ker_posTypePow_eq_ker`,
  `ContinuousLinearMap.posTypePow_injective_of_injective`: exact kernel invariance
  $\ker(G^p) = \ker(G)$ and preservation of injectivity for all $p > 0$.
* `ContinuousLinearMap.range_posTypePow_le_range_posTypePow`,
  `ContinuousLinearMap.range_posTypePow_subset_closure_range`,
  `ContinuousLinearMap.tendsto_posTypePow_comp_self_zero`,
  `ContinuousLinearMap.tendsto_posTypePow_zero_iff_mem_closure_range`,
  `ContinuousLinearMap.tendsto_posTypePow_zero_of_mem_closure_range`: nested range chain,
  operator-norm convergence on $\mathrm{ran}(G)$, and strong continuity at $p = 0$ on
  $\overline{\mathrm{ran}(G)}$.
* `ContinuousLinearMap.posTypePowSemigroup`, `ContinuousLinearMap.posTypePowSemigroup_apply`,
  `ContinuousLinearMap.posTypePowSemigroup_hasGrowthBound`: the restricted strongly continuous
  semigroup $(G^p|_{\overline{\mathrm{ran}(G)}})_{p \ge 0}$ on $\overline{\mathrm{ran}(G)}$ with
  exponential growth bound $(\max(0, \log \|G\|), 2(\kappa + 1))$.

## References

* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped NNReal

namespace ContinuousLinearMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### 1. Fractional resolvent bound and general moment interpolation inequality -/

section MomentInterpolation

/-- Fractional resolvent operator-norm bound: for `0 < r < 1` and `s > 0`,
`‖(G.posResolvent s).comp (G.posTypePow r)‖ ≤ 2 * (κ + 1) ^ 2 * s ^ (r - 1)`. -/
theorem norm_posResolvent_comp_posTypePow_le [CompleteSpace E] {G : E →L[ℝ] E} {κ r s : ℝ}
    (hG : G.IsPositiveType κ) (hr0 : 0 < r) (hr1 : r < 1) (hs : 0 < s) :
    ‖(G.posResolvent s).comp (G.posTypePow r)‖ ≤ 2 * (κ + 1) ^ 2 * s ^ (r - 1) := by
  have hκ : 0 < κ := hG.pos
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hcomm : (G.posResolvent s).comp (G.posTypePow r) =
      (G.posTypePow r).comp (G.posResolvent s) :=
    posTypePow_comm_of_comm hG (posResolvent_comm_self hG hs) r
  rw [hcomm]
  refine opNorm_le_bound _ (by positivity) fun w ↦ ?_
  have h1 := norm_posTypePow_apply_le_one hG hr0 hr1 (G.posResolvent s w)
  have hGR : ‖G (G.posResolvent s w)‖ ≤ (κ + 1) * ‖w‖ := by
    have heq : G (G.posResolvent s w) = ((G.posResolvent s).comp G) w :=
      (DFunLike.congr_fun (posResolvent_comm_self hG hs) w).symm
    rw [heq]
    exact (le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (norm_posResolvent_comp_self_le hG hs) (norm_nonneg w))
  have hR : ‖G.posResolvent s w‖ ≤ (κ / s) * ‖w‖ :=
    (le_opNorm _ w).trans
      (mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs) (norm_nonneg w))
  have hκ_le : κ ≤ κ + 1 := by linarith
  have hpow_k : (κ + 1) ^ r * κ ^ (1 - r) ≤ κ + 1 := by
    calc (κ + 1) ^ r * κ ^ (1 - r)
        ≤ (κ + 1) ^ r * (κ + 1) ^ (1 - r) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hκ.le hκ_le h1r.le) (by positivity)
      _ = (κ + 1) ^ (r + (1 - r)) := (Real.rpow_add (by linarith) r (1 - r)).symm
      _ = κ + 1 := by rw [add_sub_cancel, Real.rpow_one]
  have hpow_s : (s⁻¹) ^ (1 - r) = s ^ (r - 1) := by
    rw [Real.inv_rpow hs.le, ← Real.rpow_neg hs.le, neg_sub]
  have hpow_w : ‖w‖ ^ r * ‖w‖ ^ (1 - r) = ‖w‖ := by
    rcases eq_or_lt_of_le (norm_nonneg w) with hw | hw
    · rw [← hw, Real.zero_rpow hr0.ne', zero_mul]
    · rw [← Real.rpow_add hw, add_sub_cancel, Real.rpow_one]
  calc ‖((G.posTypePow r).comp (G.posResolvent s)) w‖
      ≤ 2 * (κ + 1) * ‖G (G.posResolvent s w)‖ ^ r * ‖G.posResolvent s w‖ ^ (1 - r) := h1
    _ ≤ 2 * (κ + 1) * ((κ + 1) * ‖w‖) ^ r * ((κ / s) * ‖w‖) ^ (1 - r) := by gcongr
    _ = 2 * (κ + 1) * ((κ + 1) ^ r * ‖w‖ ^ r) *
          ((κ ^ (1 - r) * (s⁻¹) ^ (1 - r)) * ‖w‖ ^ (1 - r)) := by
        rw [Real.mul_rpow (by linarith) (norm_nonneg w),
          Real.mul_rpow (by positivity) (norm_nonneg w), div_eq_mul_inv,
          Real.mul_rpow hκ.le (inv_nonneg.mpr hs.le)]
    _ = 2 * (κ + 1) * ((κ + 1) ^ r * κ ^ (1 - r)) * s ^ (r - 1) * (‖w‖ ^ r * ‖w‖ ^ (1 - r)) := by
        rw [hpow_s]; ring
    _ ≤ 2 * (κ + 1) * (κ + 1) * s ^ (r - 1) * ‖w‖ := by
        rw [hpow_w]; gcongr
    _ = 2 * (κ + 1) ^ 2 * s ^ (r - 1) * ‖w‖ := by ring

/-- Step 1 of general moment interpolation: sub-unit exponents `0 < p < q < 1`. -/
private theorem norm_posTypePow_apply_le_interp_sub_unit [CompleteSpace E] {G : E →L[ℝ] E}
    {κ p q : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hpq : p < q) (hq1 : q < 1) (u : E) :
    ‖G.posTypePow p u‖ ≤
      ((Real.sin (Real.pi * p) / Real.pi) * ((κ + 1) / p + 2 * (κ + 1) ^ 2 / (q - p))) *
        ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q) := by
  have hκ : 0 < κ := hG.pos
  have hp1 : p < 1 := hpq.trans hq1
  have hq0 : 0 < q := hp0.trans hpq
  have hqp : 0 < q - p := sub_pos.mpr hpq
  have h1q0 : 0 < 1 - q := sub_pos.mpr hq1
  have h1q1 : 1 - q < 1 := by linarith
  have hsin_pos : 0 < Real.sin (Real.pi * p) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp0) (by nlinarith [Real.pi_pos]))
      Real.pi_pos
  have hsplit_bound : ∀ ρ : ℝ, 0 < ρ →
      ‖G.posTypePow p u‖ ≤ (Real.sin (Real.pi * p) / Real.pi) *
        (((κ + 1) / p) * ρ ^ p * ‖u‖ +
          (2 * (κ + 1) ^ 2 / (q - p)) * ρ ^ (p - q) * ‖G.posTypePow q u‖) := by
    intro ρ hρ
    rw [posTypePow_eq_balakrishnanPosPow G hp0 hp1, balakrishnanPosPow_apply hG hp0 hp1 u,
      norm_smul, Real.norm_of_nonneg hsin_pos.le]
    have hint_vec : IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) • G.posResolvent s (G u)) (Ioi 0) :=
      (ContinuousLinearMap.apply ℝ E u).integrable_comp (integrableOn_balakrishnanPosPow hG hp0 hp1)
    rw [show Ioi (0 : ℝ) = Ioc 0 ρ ∪ Ioi ρ from (Ioc_union_Ioi_eq_Ioi hρ.le).symm,
      setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
        (hint_vec.mono_set Ioc_subset_Ioi_self) (hint_vec.mono_set (Ioi_subset_Ioi hρ.le))]
    have hpart1 : ‖∫ s in Ioc 0 ρ, s ^ (p - 1) • G.posResolvent s (G u)‖ ≤
        ((κ + 1) / p) * ρ ^ p * ‖u‖ := by
      have hint1 : IntegrableOn (fun s : ℝ ↦ (κ + 1) * ‖u‖ * s ^ (p - 1)) (Ioc 0 ρ) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hρ.le).mp
          ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
      refine (norm_integral_le_of_norm_le hint1 ?_).trans (le_of_eq ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        have hs0 : 0 < s := hs.1
        rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), mul_comm]
        have hRG : ‖G.posResolvent s (G u)‖ ≤ (κ + 1) * ‖u‖ :=
          (le_opNorm ((G.posResolvent s).comp G) u).trans
            (mul_le_mul_of_nonneg_right (norm_posResolvent_comp_self_le hG hs0) (norm_nonneg u))
        exact mul_le_mul_of_nonneg_right hRG (Real.rpow_nonneg hs0.le _)
      · rw [integral_const_mul, ← intervalIntegral.integral_of_le hρ.le,
          integral_rpow (Or.inl (by linarith : -1 < p - 1)),
          Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero, show p - 1 + 1 = p by ring]
        ring
    have hpart2 : ‖∫ s in Ioi ρ, s ^ (p - 1) • G.posResolvent s (G u)‖ ≤
        (2 * (κ + 1) ^ 2 / (q - p)) * ρ ^ (p - q) * ‖G.posTypePow q u‖ := by
      have hGu_eq : G u = G.posTypePow (1 - q) (G.posTypePow q u) := by
        have h := posTypePow_comp_posTypePow hG h1q0.le hq0.le
        rw [sub_add_cancel, posTypePow_one] at h
        exact (DFunLike.congr_fun h u).symm
      have hint2 : IntegrableOn (fun s : ℝ ↦
          2 * (κ + 1) ^ 2 * ‖G.posTypePow q u‖ * s ^ (p - q - 1)) (Ioi ρ) :=
        (integrableOn_Ioi_rpow_of_lt (by linarith : p - q - 1 < -1) hρ).const_mul _
      refine (norm_integral_le_of_norm_le hint2 ?_).trans (le_of_eq ?_)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : ρ < s)
        have hs0 : 0 < s := hρ.trans hs
        rw [hGu_eq, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
        have hfrac : ‖G.posResolvent s (G.posTypePow (1 - q) (G.posTypePow q u))‖ ≤
            2 * (κ + 1) ^ 2 * s ^ ((1 - q) - 1) * ‖G.posTypePow q u‖ :=
          (le_opNorm ((G.posResolvent s).comp (G.posTypePow (1 - q))) (G.posTypePow q u)).trans
            (mul_le_mul_of_nonneg_right
              (norm_posResolvent_comp_posTypePow_le hG h1q0 h1q1 hs0) (norm_nonneg _))
        have hpow : s ^ (p - 1) * s ^ ((1 - q) - 1) = s ^ (p - q - 1) := by
          rw [← Real.rpow_add hs0]; congr 1; ring
        calc s ^ (p - 1) * ‖G.posResolvent s (G.posTypePow (1 - q) (G.posTypePow q u))‖
            ≤ s ^ (p - 1) * (2 * (κ + 1) ^ 2 * s ^ ((1 - q) - 1) * ‖G.posTypePow q u‖) :=
              mul_le_mul_of_nonneg_left hfrac (Real.rpow_nonneg hs0.le _)
          _ = 2 * (κ + 1) ^ 2 * ‖G.posTypePow q u‖ * (s ^ (p - 1) * s ^ ((1 - q) - 1)) := by ring
          _ = 2 * (κ + 1) ^ 2 * ‖G.posTypePow q u‖ * s ^ (p - q - 1) := by rw [hpow]
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - q - 1 < -1) hρ,
          show p - q - 1 + 1 = -(q - p) by ring, show -(q - p) = p - q by ring]
        have hqp_ne : (q - p : ℝ) ≠ 0 := hqp.ne'
        have hpq_ne : (p - q : ℝ) ≠ 0 := by linarith
        field_simp [hqp_ne, hpq_ne]
        ring
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2)) hsin_pos.le
  by_cases hGqu : G.posTypePow q u = 0
  · have hzero : ‖G.posTypePow p u‖ ≤ 0 := by
      have hlim : Tendsto (fun ρ : ℝ ↦ (Real.sin (Real.pi * p) / Real.pi) *
          (((κ + 1) / p) * ρ ^ p * ‖u‖ + 0)) (𝓝[>] 0) (𝓝 0) := by
        have hrp : Tendsto (fun ρ : ℝ ↦ ρ ^ p) (𝓝[>] 0) (𝓝 0) := by
          have h0 : ContinuousAt (fun ρ : ℝ ↦ ρ ^ p) 0 :=
            (Real.continuous_rpow_const hp0.le).continuousAt
          have h1 : Tendsto (fun ρ : ℝ ↦ ρ ^ p) (𝓝 (0 : ℝ)) (𝓝 0) := by
            simpa [Real.zero_rpow hp0.ne'] using h0.tendsto
          exact h1.mono_left nhdsWithin_le_nhds
        have hmul := (((hrp.const_mul ((κ + 1) / p)).mul_const ‖u‖).add
          (tendsto_const_nhds (x := (0 : ℝ)))).const_mul (Real.sin (Real.pi * p) / Real.pi)
        simpa only [mul_zero, zero_mul, add_zero] using hmul
      refine ge_of_tendsto hlim ?_
      filter_upwards [self_mem_nhdsWithin] with ρ (hρ : 0 < ρ)
      simpa [hGqu] using hsplit_bound ρ hρ
    have hpu0 : ‖G.posTypePow p u‖ = 0 := le_antisymm hzero (norm_nonneg _)
    rw [hpu0, hGqu, norm_zero, Real.zero_rpow (div_pos hp0 hq0).ne']
    simp
  have hGqu_pos : 0 < ‖G.posTypePow q u‖ := norm_pos_iff.mpr hGqu
  have hu_ne : u ≠ 0 := fun h ↦ hGqu (by simp [h])
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set ρ : ℝ := (‖G.posTypePow q u‖ / ‖u‖) ^ (1 / q)
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos (div_pos hGqu_pos hu_pos) _
  have hρp : ρ ^ p * ‖u‖ = ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul (div_pos hGqu_pos hu_pos).le, one_div_mul_eq_div,
      Real.div_rpow hGqu_pos.le hu_pos.le]
    have h1 : ‖u‖ / ‖u‖ ^ (p / q) = ‖u‖ ^ (1 - p / q) := by
      rw [Real.rpow_sub hu_pos, Real.rpow_one]
    linear_combination ‖G.posTypePow q u‖ ^ (p / q) * h1
  have hρpq : ρ ^ (p - q) * ‖G.posTypePow q u‖ =
      ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q) := by
    dsimp only [ρ]
    rw [← Real.rpow_mul (div_pos hGqu_pos hu_pos).le, one_div_mul_eq_div,
      Real.div_rpow hGqu_pos.le hu_pos.le, show (p - q) / q = p / q - 1 by field_simp [hq0.ne']]
    have h1 : ‖G.posTypePow q u‖ ^ (p / q - 1) * ‖G.posTypePow q u‖ =
        ‖G.posTypePow q u‖ ^ (p / q) := by
      rw [Real.rpow_sub_one hGqu_pos.ne', div_mul_cancel₀ _ hGqu_pos.ne']
    have h2 : (‖u‖ ^ (p / q - 1))⁻¹ = ‖u‖ ^ (1 - p / q) := by
      rw [← Real.rpow_neg hu_pos.le, neg_sub]
    rw [div_eq_mul_inv, mul_right_comm, h1, h2]
  calc ‖G.posTypePow p u‖
      ≤ (Real.sin (Real.pi * p) / Real.pi) *
          (((κ + 1) / p) * (ρ ^ p * ‖u‖) +
            (2 * (κ + 1) ^ 2 / (q - p)) * (ρ ^ (p - q) * ‖G.posTypePow q u‖)) := by
        simpa only [mul_assoc] using hsplit_bound ρ hρ_pos
    _ = ((Real.sin (Real.pi * p) / Real.pi) * ((κ + 1) / p + 2 * (κ + 1) ^ 2 / (q - p))) *
          ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q) := by
        rw [hρp, hρpq]; ring

/-- Discrete convexity secant bound: if `z : ℕ → ℝ` satisfies `2 * z k ≤ z (k - 1) + z (k + 1)`
for all `1 ≤ k < N`, then `N * z k ≤ (N - k) * z 0 + k * z N` for all `0 ≤ k ≤ N`. -/
private theorem discrete_convex_secant {N : ℕ} {z : ℕ → ℝ}
    (hz : ∀ k : ℕ, 1 ≤ k → k < N → 2 * z k ≤ z (k - 1) + z (k + 1)) :
    ∀ k : ℕ, k ≤ N → (N : ℝ) * z k ≤ ((N : ℝ) - (k : ℝ)) * z 0 + (k : ℝ) * z N := by
  have hmono : ∀ j : ℕ, j + 1 < N → z (j + 1) - z j ≤ z (j + 2) - z (j + 1) := by
    intro j hj
    have h := hz (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) hj
    simp only [Nat.add_sub_cancel] at h
    linarith
  have hmono_le : ∀ i j : ℕ, i ≤ j → j < N → z (i + 1) - z i ≤ z (j + 1) - z j := by
    intro i j hij hjN
    induction hij with
    | refl => exact le_rfl
    | @step m him ih =>
      exact (ih (Nat.lt_of_succ_lt hjN)).trans (hmono m hjN)
  intro k hkN
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  rcases eq_or_lt_of_le hkN with rfl | hklt
  · simp
  have hleft : z k - z 0 = ∑ i ∈ Finset.range k, (z (i + 1) - z i) := by
    rw [Finset.sum_range_sub]
  have hright : z N - z k = ∑ j ∈ Finset.Ico k N, (z (j + 1) - z j) := by
    have h := Finset.sum_Ico_consecutive (f := fun i ↦ z (i + 1) - z i)
      (Nat.zero_le k) hkN
    rw [← Finset.range_eq_Ico, ← Finset.range_eq_Ico, Finset.sum_range_sub,
      Finset.sum_range_sub] at h
    linarith
  have hsum_le : ((N - k : ℕ) : ℝ) * (z k - z 0) ≤ (k : ℝ) * (z N - z k) := by
    have h1 : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.Ico k N,
        z (i + 1) - z i ≤ z (j + 1) - z j := fun i hi j hj ↦
      hmono_le i j ((Finset.mem_range.mp hi).le.trans (Finset.mem_Ico.mp hj).1)
        (Finset.mem_Ico.mp hj).2
    have h2 : ∑ j ∈ Finset.Ico k N, ∑ i ∈ Finset.range k, (z (i + 1) - z i) ≤
        ∑ j ∈ Finset.Ico k N, ∑ _i ∈ Finset.range k, (z (j + 1) - z j) :=
      Finset.sum_le_sum fun j hj ↦ Finset.sum_le_sum fun i hi ↦ h1 i hi j hj
    rw [Finset.sum_const, nsmul_eq_mul, Nat.card_Ico, ← hleft] at h2
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← Finset.mul_sum, ← hright] at h2
    exact h2
  rw [Nat.cast_sub hkN] at hsum_le
  linarith

/-- **General moment interpolation inequality**: for every `0 < p < q`, there exists `c > 0`
(independent of `u`) such that for all `u : E`,
`‖G.posTypePow p u‖ ≤ c * ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q)`. -/
theorem exists_norm_posTypePow_apply_le_interp [CompleteSpace E] {G : E →L[ℝ] E} {κ p q : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hpq : p < q) :
    ∃ c > 0, ∀ u : E,
      ‖G.posTypePow p u‖ ≤ c * ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q) := by
  have hκ : 0 < κ := hG.pos
  have hq0 : 0 < q := hp0.trans hpq
  let c0 : ℝ → ℝ → ℝ := fun a b ↦
    (Real.sin (Real.pi * a) / Real.pi) * ((κ + 1) / a + 2 * (κ + 1) ^ 2 / (b - a))
  have hc0_pos : ∀ a b : ℝ, 0 < a → a < b → b < 1 → 0 < c0 a b := by
    intro a b ha hab hb
    have hsin : 0 < Real.sin (Real.pi * a) / Real.pi :=
      div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ha) (by nlinarith [Real.pi_pos]))
        Real.pi_pos
    have hba : 0 < b - a := sub_pos.mpr hab
    dsimp only [c0]
    positivity
  set N : ℕ := ⌊2 * q⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 2 * q < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one (2 * q)
  set δ : ℝ := q / (N : ℝ)
  have hδ0 : 0 < δ := div_pos hq0 (Nat.cast_pos.mpr hN_pos)
  have h2δ1 : 2 * δ < 1 := by
    dsimp only [δ]
    rw [mul_div_assoc', div_lt_one (Nat.cast_pos.mpr hN_pos)]
    exact hN_gt
  have hδ1 : δ < 1 := by linarith
  have hNδ : (N : ℝ) * δ = q := mul_div_cancel₀ q (Nat.cast_ne_zero.mpr hN_pos.ne')
  set C : ℝ := max 1 (c0 δ (2 * δ))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC_pos : 0 < C := zero_lt_one.trans_le hC1
  -- Three-point estimate at step `δ`.
  have h3pt : ∀ v : E,
      ‖G.posTypePow δ v‖ ≤ C * ‖G.posTypePow (2 * δ) v‖ ^ (1 / 2 : ℝ) * ‖v‖ ^ (1 / 2 : ℝ) := by
    intro v
    have h := norm_posTypePow_apply_le_interp_sub_unit hG hδ0 (by linarith) h2δ1 v
    have hrat : δ / (2 * δ) = 1 / 2 := by field_simp [hδ0.ne']
    have h1rat : 1 - (1 / 2 : ℝ) = 1 / 2 := by norm_num
    rw [hrat, h1rat] at h
    exact h.trans (by gcongr; exact le_max_right _ _)
  -- Discrete grid interpolation for every `0 ≤ k ≤ N` and every `u : E`.
  have hgrid : ∀ (u : E) (k : ℕ), k ≤ N →
      ‖G.posTypePow ((k : ℝ) * δ) u‖ ≤
        C ^ (k * (N - k)) * ‖G.posTypePow q u‖ ^ ((k : ℝ) / (N : ℝ)) *
          ‖u‖ ^ (1 - (k : ℝ) / (N : ℝ)) := by
    intro u k hkN
    by_cases hGqu : G.posTypePow q u = 0
    · -- Induct downward from `k = N` to show `G.posTypePow (j * δ) u = 0` for all `1 ≤ j ≤ N`.
      have hvanish : ∀ d : ℕ, d < N → G.posTypePow (((N - d : ℕ) : ℝ) * δ) u = 0 := by
        intro d
        induction d with
        | zero =>
          intro _
          simpa [Nat.sub_zero, hNδ] using hGqu
        | succ d ih =>
          intro hd
          have hd' : d < N := Nat.lt_of_succ_lt hd
          have hprev := ih hd'
          have hpos_m : 0 < N - (d + 1) := Nat.sub_pos_of_lt hd
          set j : ℕ := N - (d + 1)
          have hj_add : ((j : ℝ) * δ) = ((j - 1 : ℕ) : ℝ) * δ + δ := by
            have h1 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub hpos_m, Nat.cast_one]; ring
            rw [h1]; ring
          have hj2 : ((N - d : ℕ) : ℝ) * δ = ((j - 1 : ℕ) : ℝ) * δ + 2 * δ := by
            have h1 : N - d = j + 1 := by dsimp [j]; omega
            have h2 : (j : ℝ) = ((j - 1 : ℕ) : ℝ) + 1 := by
              rw [Nat.cast_sub hpos_m, Nat.cast_one]; ring
            rw [h1, Nat.cast_add, Nat.cast_one, h2]; ring
          have hstep1 : G.posTypePow ((j : ℝ) * δ) u =
              G.posTypePow δ (G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u) := by
            rw [hj_add, add_comm,
              ← posTypePow_comp_posTypePow hG hδ0.le (by positivity), comp_apply]
          have hstep2 : G.posTypePow (2 * δ) (G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u) = 0 := by
            rw [← comp_apply, posTypePow_comp_posTypePow hG (by positivity) (by positivity),
              add_comm, ← hj2]
            exact hprev
          have hbd := h3pt (G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u)
          rw [← hstep1, hstep2, norm_zero, Real.zero_rpow (by norm_num : (1 / 2 : ℝ) ≠ 0),
            mul_zero, zero_mul] at hbd
          exact norm_le_zero_iff.mp hbd
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · simp [hGqu]
      · have hzero : G.posTypePow ((k : ℝ) * δ) u = 0 := by
          have hk_eq : N - (N - k) = k := Nat.sub_sub_self hkN
          have hlt : N - k < N := Nat.sub_lt hN_pos hk0
          simpa [hk_eq] using hvanish (N - k) hlt
        rw [hzero, norm_zero]
        positivity
    · -- Nonzero case: apply discrete convexity to `z j = log ‖G^(j δ) u‖ - (log C) * j * (N - j)`.
      have hne_all : ∀ j : ℕ, j ≤ N → G.posTypePow ((j : ℝ) * δ) u ≠ 0 := by
        intro j hj hzero
        apply hGqu
        have hdiff : q = ((N - j : ℕ) : ℝ) * δ + (j : ℝ) * δ := by
          rw [← add_mul, ← Nat.cast_add, Nat.sub_add_cancel hj, hNδ]
        rw [hdiff, ← posTypePow_comp_posTypePow hG (by positivity) (by positivity),
          comp_apply, hzero, map_zero]
      let γ : ℝ := Real.log C
      have hγ_nn : 0 ≤ γ := Real.log_nonneg hC1
      let y : ℕ → ℝ := fun j ↦ Real.log ‖G.posTypePow ((j : ℝ) * δ) u‖
      let z : ℕ → ℝ := fun j ↦ y j - γ * (j : ℝ) * ((N : ℝ) - (j : ℝ))
      have hz_conv : ∀ j : ℕ, 1 ≤ j → j < N → 2 * z j ≤ z (j - 1) + z (j + 1) := by
        intro j hj1 hjN
        have hj_pos : 0 < ‖G.posTypePow ((j : ℝ) * δ) u‖ := norm_pos_iff.mpr (hne_all j hjN.le)
        have hjm_pos : 0 < ‖G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u‖ :=
          norm_pos_iff.mpr (hne_all (j - 1) (Nat.sub_le j 1 |>.trans hjN.le))
        have hjp_pos : 0 < ‖G.posTypePow (((j + 1 : ℕ) : ℝ) * δ) u‖ :=
          norm_pos_iff.mpr (hne_all (j + 1) hjN)
        have hstep1 : G.posTypePow ((j : ℝ) * δ) u =
            G.posTypePow δ (G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u) := by
          have heq : (j : ℝ) * δ = δ + ((j - 1 : ℕ) : ℝ) * δ := by
            rw [Nat.cast_sub hj1, Nat.cast_one]; ring
          rw [heq, ← posTypePow_comp_posTypePow hG hδ0.le (by positivity), comp_apply]
        have hstep2 : G.posTypePow (((j + 1 : ℕ) : ℝ) * δ) u =
            G.posTypePow (2 * δ) (G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u) := by
          have heq : ((j + 1 : ℕ) : ℝ) * δ = 2 * δ + ((j - 1 : ℕ) : ℝ) * δ := by
            rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hj1, Nat.cast_one]; ring
          rw [heq, ← posTypePow_comp_posTypePow hG (by positivity) (by positivity), comp_apply]
        have hbd := h3pt (G.posTypePow (((j - 1 : ℕ) : ℝ) * δ) u)
        rw [← hstep1, ← hstep2] at hbd
        have hlog := Real.log_le_log hj_pos hbd
        rw [Real.log_mul (by positivity) (by positivity),
          Real.log_mul hC_pos.ne' (by positivity),
          Real.log_rpow hjp_pos, Real.log_rpow hjm_pos] at hlog
        have hjm_cast : ((j - 1 : ℕ) : ℝ) = (j : ℝ) - 1 := by rw [Nat.cast_sub hj1, Nat.cast_one]
        have hquad : γ * (((j : ℝ) - 1) * ((N : ℝ) - ((j : ℝ) - 1)) +
            ((j : ℝ) + 1) * ((N : ℝ) - ((j : ℝ) + 1))) =
            2 * (γ * (j : ℝ) * ((N : ℝ) - (j : ℝ))) - 2 * γ := by ring
        have hlog' : 2 * y j ≤ y (j - 1) + y (j + 1) + 2 * γ := by
          dsimp only [y, γ]; linarith
        dsimp only [z]
        rw [hjm_cast, Nat.cast_add j 1, Nat.cast_one]
        linarith
      have hsec := discrete_convex_secant hz_conv k hkN
      have hz0 : z 0 = Real.log ‖u‖ := by simp [z, y]
      have hzN : z N = Real.log ‖G.posTypePow q u‖ := by simp [z, y, hNδ]
      rw [hz0, hzN] at hsec
      have hN_pos' : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hyk : y k ≤ γ * ((k * (N - k) : ℕ) : ℝ) +
          ((k : ℝ) / (N : ℝ)) * Real.log ‖G.posTypePow q u‖ +
          (1 - (k : ℝ) / (N : ℝ)) * Real.log ‖u‖ := by
        have hdiv : z k ≤ (1 - (k : ℝ) / (N : ℝ)) * Real.log ‖u‖ +
            ((k : ℝ) / (N : ℝ)) * Real.log ‖G.posTypePow q u‖ := by
          have h1 : (((N : ℝ) - (k : ℝ)) * Real.log ‖u‖ + (k : ℝ) * Real.log ‖G.posTypePow q u‖) /
              (N : ℝ) = (1 - (k : ℝ) / (N : ℝ)) * Real.log ‖u‖ +
                ((k : ℝ) / (N : ℝ)) * Real.log ‖G.posTypePow q u‖ := by
            field_simp [hN_pos'.ne']
          rw [← h1, le_div_iff₀ hN_pos', mul_comm]
          exact hsec
        dsimp only [z] at hdiv
        rw [Nat.cast_mul, Nat.cast_sub hkN]
        linarith
      have hk_pos : 0 < ‖G.posTypePow ((k : ℝ) * δ) u‖ := norm_pos_iff.mpr (hne_all k hkN)
      have hq_pos : 0 < ‖G.posTypePow q u‖ := norm_pos_iff.mpr hGqu
      have hu_pos : 0 < ‖u‖ := by
        have h0 := hne_all 0 (Nat.zero_le N)
        simpa using norm_pos_iff.mpr h0
      have hexp := Real.exp_le_exp.mpr hyk
      rw [Real.exp_log hk_pos, Real.exp_add, Real.exp_add,
        mul_comm γ _, Real.exp_natCast_mul, Real.exp_log hC_pos,
        mul_comm ((k : ℝ) / (N : ℝ)), ← Real.rpow_def_of_pos hq_pos,
        mul_comm (1 - (k : ℝ) / (N : ℝ)), ← Real.rpow_def_of_pos hu_pos] at hexp
      exact hexp
  -- Step 3: General `p ∈ (0, q)`.
  set m : ℕ := ⌊p / δ⌋₊
  have hm_lt : m < N := by
    have hpδ : p / δ < (N : ℝ) := by
      rw [div_lt_iff₀ hδ0, hNδ]; exact hpq
    exact Nat.floor_lt (div_nonneg hp0.le hδ0.le) |>.mpr hpδ
  have hm_le : (m : ℝ) * δ ≤ p := by
    have := Nat.floor_le (div_nonneg hp0.le hδ0.le)
    exact (le_div_iff₀ hδ0).mp this
  set r : ℝ := p - (m : ℝ) * δ
  have hr_nn : 0 ≤ r := sub_nonneg.mpr hm_le
  have hr_lt : r < δ := by
    have h := Nat.lt_floor_add_one (p / δ)
    have h' : p < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ0).mp h
    dsimp only [r]; linarith
  rcases eq_or_lt_of_le hr_nn with hr0 | hr0
  · refine ⟨C ^ (m * (N - m)), pow_pos hC_pos _, fun u ↦ ?_⟩
    have hp_eq : p = (m : ℝ) * δ := by linarith
    have hrat : p / q = (m : ℝ) / (N : ℝ) := by
      rw [hp_eq, ← hNδ]; field_simp [hδ0.ne', (Nat.cast_pos.mpr hN_pos).ne']
    rw [hrat, hp_eq]
    exact hgrid u m hm_lt.le
  · set θ : ℝ := r / δ
    have hθ0 : 0 < θ := div_pos hr0 hδ0
    have hθ1 : θ < 1 := (div_lt_one hδ0).mpr hr_lt
    have hc_pos : 0 < c0 r δ * (C ^ ((m + 1) * (N - (m + 1)))) ^ θ *
        (C ^ (m * (N - m))) ^ (1 - θ) := by
      have h1 := hc0_pos r δ hr0 hr_lt hδ1
      positivity
    refine ⟨c0 r δ * (C ^ ((m + 1) * (N - (m + 1)))) ^ θ * (C ^ (m * (N - m))) ^ (1 - θ),
      hc_pos, fun u ↦ ?_⟩
    have hStep1 := norm_posTypePow_apply_le_interp_sub_unit hG hr0 hr_lt hδ1
      (G.posTypePow ((m : ℝ) * δ) u)
    have hp_eq : G.posTypePow p u = G.posTypePow r (G.posTypePow ((m : ℝ) * δ) u) := by
      have : p = r + (m : ℝ) * δ := (sub_add_cancel p _).symm
      rw [this, ← posTypePow_comp_posTypePow hG hr0.le (by positivity), comp_apply]
    have hm1_eq : G.posTypePow δ (G.posTypePow ((m : ℝ) * δ) u) =
        G.posTypePow (((m + 1 : ℕ) : ℝ) * δ) u := by
      rw [← comp_apply, posTypePow_comp_posTypePow hG hδ0.le (by positivity)]
      congr 1; push_cast; ring_nf
    rw [← hp_eq, hm1_eq] at hStep1
    have hg1 := hgrid u (m + 1) hm_lt
    have hg0 := hgrid u m hm_lt.le
    set A1 : ℝ := C ^ ((m + 1) * (N - (m + 1)))
    set A0 : ℝ := C ^ (m * (N - m))
    set a1 : ℝ := ((m + 1 : ℕ) : ℝ) / (N : ℝ)
    set a0 : ℝ := (m : ℝ) / (N : ℝ)
    have hexp_sum : θ * a1 + (1 - θ) * a0 = p / q := by
      dsimp only [θ, a1, a0]
      push_cast
      have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN_pos).ne'
      have hq_ne : q ≠ 0 := hq0.ne'
      rw [← hNδ]
      field_simp [hδ0.ne', hN_ne]
      dsimp only [r]
      ring
    have hq_combine : (‖G.posTypePow q u‖ ^ a1) ^ θ * (‖G.posTypePow q u‖ ^ a0) ^ (1 - θ) =
        ‖G.posTypePow q u‖ ^ (p / q) := by
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      rcases eq_or_lt_of_le (norm_nonneg (G.posTypePow q u)) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by positivity), Real.zero_rpow (div_pos hp0 hq0).ne', zero_mul]
      · rw [← Real.rpow_add hpos, mul_comm a1 θ, mul_comm a0 (1 - θ), hexp_sum]
    have hu_combine : (‖u‖ ^ (1 - a1)) ^ θ * (‖u‖ ^ (1 - a0)) ^ (1 - θ) =
        ‖u‖ ^ (1 - p / q) := by
      rw [← Real.rpow_mul (norm_nonneg _), ← Real.rpow_mul (norm_nonneg _)]
      rcases eq_or_lt_of_le (norm_nonneg u) with h0 | hpos
      · have h1pq_pos : 0 < 1 - p / q := sub_pos.mpr ((div_lt_one hq0).mpr hpq)
        have h1a0_pos : 0 < 1 - a0 := sub_pos.mpr ((div_lt_one (Nat.cast_pos.mpr hN_pos)).mpr
          (Nat.cast_lt.mpr hm_lt))
        rw [← h0, Real.zero_rpow (mul_pos h1a0_pos (sub_pos.mpr hθ1)).ne',
          Real.zero_rpow h1pq_pos.ne', mul_zero]
      · rw [← Real.rpow_add hpos]
        congr 1
        linarith [hexp_sum]
    have hA1_nn : 0 ≤ A1 := by positivity
    have hA0_nn : 0 ≤ A0 := by positivity
    calc ‖G.posTypePow p u‖
        ≤ c0 r δ * ‖G.posTypePow (((m + 1 : ℕ) : ℝ) * δ) u‖ ^ θ *
            ‖G.posTypePow ((m : ℝ) * δ) u‖ ^ (1 - θ) := hStep1
      _ ≤ c0 r δ * (A1 * ‖G.posTypePow q u‖ ^ a1 * ‖u‖ ^ (1 - a1)) ^ θ *
            (A0 * ‖G.posTypePow q u‖ ^ a0 * ‖u‖ ^ (1 - a0)) ^ (1 - θ) := by
          have hc0_nn : 0 ≤ c0 r δ := (hc0_pos r δ hr0 hr_lt hδ1).le
          gcongr
      _ = (c0 r δ * A1 ^ θ * A0 ^ (1 - θ)) *
            ((‖G.posTypePow q u‖ ^ a1) ^ θ * (‖G.posTypePow q u‖ ^ a0) ^ (1 - θ)) *
            ((‖u‖ ^ (1 - a1)) ^ θ * (‖u‖ ^ (1 - a0)) ^ (1 - θ)) := by
          rw [Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hA1_nn (by positivity),
            Real.mul_rpow (by positivity) (by positivity),
            Real.mul_rpow hA0_nn (by positivity)]
          ring
      _ = (c0 r δ * A1 ^ θ * A0 ^ (1 - θ)) *
            ‖G.posTypePow q u‖ ^ (p / q) * ‖u‖ ^ (1 - p / q) := by
          rw [hq_combine, hu_combine]

end MomentInterpolation

/-! ### 2. Kernel invariance and injectivity -/

section KernelAndInjectivity

/-- **Kernel invariance** of positive Balakrishnan fractional powers: for every `p > 0`,
`(G.posTypePow p).ker = G.ker`. -/
theorem ker_posTypePow_eq_ker [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 < p) :
    (G.posTypePow p).ker = G.ker := by
  ext u
  simp only [LinearMap.mem_ker, coe_coe]
  constructor
  · intro hpu
    set q : ℝ := max p 1 + 1
    have hq_gt_p : p < q := lt_of_le_of_lt (le_max_left p 1) (lt_add_one _)
    have hq_gt_1 : 1 < q := lt_of_le_of_lt (le_max_right p 1) (lt_add_one _)
    have hqu : G.posTypePow q u = 0 := by
      rw [show q = (q - p) + p by ring,
        ← posTypePow_comp_posTypePow hG (sub_nonneg.mpr hq_gt_p.le) hp.le,
        comp_apply, hpu, map_zero]
    obtain ⟨c, _, hc⟩ := exists_norm_posTypePow_apply_le_interp hG zero_lt_one hq_gt_1
    have hbd := hc u
    have hpow_ne : (1 / q : ℝ) ≠ 0 := (div_pos zero_lt_one (zero_lt_one.trans hq_gt_1)).ne'
    rw [posTypePow_one, hqu, norm_zero, Real.zero_rpow hpow_ne, mul_zero, zero_mul] at hbd
    exact norm_le_zero_iff.mp hbd
  · intro hGu
    by_cases hp1 : p < 1
    · rw [posTypePow_eq_balakrishnanPosPow G hp hp1, balakrishnanPosPow_apply hG hp hp1 u]
      simp [hGu]
    · push Not at hp1
      rw [show p = (p - 1) + 1 by ring,
        ← posTypePow_comp_posTypePow hG (sub_nonneg.mpr hp1) zero_le_one,
        comp_apply, posTypePow_one, hGu, map_zero]

/-- If `G` is injective, then `G.posTypePow p` is injective for every `p > 0`. -/
theorem posTypePow_injective_of_injective [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hinj : Function.Injective G) (hp : 0 < p) :
    Function.Injective (G.posTypePow p) := by
  have hkerG : G.ker = ⊥ := LinearMap.ker_eq_bot.mpr hinj
  have hkerP : (G.posTypePow p).ker = ⊥ := (ker_posTypePow_eq_ker hG hp).trans hkerG
  exact LinearMap.ker_eq_bot.mp hkerP

end KernelAndInjectivity

/-! ### 3. Range chain, strong continuity on `closure (range G)`, and `C₀`-semigroup -/

section RangeAndSemigroup

/-- **Range inclusion chain**: for `0 < τ₁ ≤ τ₂`,
`range (G.posTypePow τ₂) ≤ range (G.posTypePow τ₁)`. -/
theorem range_posTypePow_le_range_posTypePow [CompleteSpace E] {G : E →L[ℝ] E} {κ τ₁ τ₂ : ℝ}
    (hG : G.IsPositiveType κ) (hτ₁ : 0 < τ₁) (hτ : τ₁ ≤ τ₂) :
    (G.posTypePow τ₂).range ≤ (G.posTypePow τ₁).range := by
  rintro _ ⟨u, rfl⟩
  refine ⟨G.posTypePow (τ₂ - τ₁) u, ?_⟩
  change ((G.posTypePow τ₁).comp (G.posTypePow (τ₂ - τ₁))) u = G.posTypePow τ₂ u
  rw [posTypePow_comp_posTypePow hG hτ₁.le (sub_nonneg.mpr hτ), add_sub_cancel]

/-- Every positive fractional power maps into `closure (range G)`. -/
theorem range_posTypePow_subset_closure_range [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 < p) :
    ((G.posTypePow p).range : Set E) ⊆ closure (G.range : Set E) := by
  rintro _ ⟨u, rfl⟩
  exact posTypePow_apply_mem_closure_range hG hp u

private theorem posResolvent_comp_self_sub_inv_id {G : E →L[ℝ] E} {κ s : ℝ}
    (hG : G.IsPositiveType κ) (hs : 0 < s) :
    (G.posResolvent s).comp G - (1 + s)⁻¹ • ContinuousLinearMap.id ℝ E =
      (s * (1 + s)⁻¹) • ((G.posResolvent s).comp (G - ContinuousLinearMap.id ℝ E)) := by
  have h1s : (1 + s : ℝ) ≠ 0 := by linarith
  have hleft : (G.posResolvent s).comp
      (((1 + s) • G) - (G + s • ContinuousLinearMap.id ℝ E)) =
      (1 + s) • ((G.posResolvent s).comp G) - ContinuousLinearMap.id ℝ E := by
    rw [comp_sub, comp_smul, posResolvent_comp_add_smul_id hG hs]
  have hmid : (1 + s) • G - (G + s • ContinuousLinearMap.id ℝ E) =
      s • (G - ContinuousLinearMap.id ℝ E) := by
    ext u
    simp only [sub_apply, smul_apply, add_apply, id_apply]
    rw [add_smul, one_smul, smul_sub]
    abel
  rw [hmid, comp_smul] at hleft
  have hscaled := congrArg (fun T : E →L[ℝ] E ↦ (1 + s)⁻¹ • T) hleft
  rw [smul_sub, smul_smul, smul_smul, inv_mul_cancel₀ h1s, one_smul, mul_comm (1 + s)⁻¹ s]
    at hscaled
  exact hscaled.symm

/-- Explicit operator-norm bound for `(G.posTypePow p).comp G - G` on `(0, 1)`. -/
private theorem norm_posTypePow_comp_self_sub_self_le [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hp1 : p < 1) :
    ‖(G.posTypePow p).comp G - G‖ ≤
      (Real.sin (Real.pi * p) / Real.pi) *
        ((κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖ +
          (κ / (1 - p)) * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖) := by
  have hκ : 0 < κ := hG.pos
  have hsin_pos' : 0 < Real.sin (Real.pi * p) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp0) (by nlinarith [Real.pi_pos])
  have hsin_pos : 0 < Real.sin (Real.pi * p) / Real.pi := div_pos hsin_pos' Real.pi_pos
  have hbeta : (Real.sin (Real.pi * p) / Real.pi) *
      ∫ s in Ioi (0 : ℝ), s ^ (p - 1) / (s + 1) = 1 := by
    rw [TauCeti.integral_rpow_div_add p 1 hp0 hp1 zero_lt_one, Real.one_rpow, one_mul]
    field_simp [Real.pi_ne_zero, hsin_pos'.ne']
  have hint_beta : IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) • ((1 + s)⁻¹ • G)) (Ioi 0) := by
    have h : IntegrableOn (fun s : ℝ ↦ (s ^ (p - 1) / (s + 1)) • G) (Ioi 0) :=
      (TauCeti.integrableOn_rpow_div_add p 1 hp0 hp1 zero_lt_one).smul_const G
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    dsimp only; rw [div_eq_mul_inv, add_comm, mul_smul]
  have hG_eq : G = (Real.sin (Real.pi * p) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((1 + s)⁻¹ • G) := by
    have hcongr : ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((1 + s)⁻¹ • G) =
        (∫ s in Ioi (0 : ℝ), s ^ (p - 1) / (s + 1)) • G := by
      rw [← integral_smul_const (f := fun s : ℝ ↦ s ^ (p - 1) / (s + 1)) (c := G)]
      refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [div_eq_mul_inv, add_comm, mul_smul]
    rw [hcongr, smul_smul, hbeta, one_smul]
  let L : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E E E).flip G
  have hint_balG : IntegrableOn (fun s : ℝ ↦
      s ^ (p - 1) • (((G.posResolvent s).comp G).comp G)) (Ioi 0) := by
    have h : IntegrableOn (fun s : ℝ ↦ L (s ^ (p - 1) • ((G.posResolvent s).comp G))) (Ioi 0) :=
      L.integrable_comp (integrableOn_balakrishnanPosPow hG hp0 hp1)
    refine h.congr_fun (fun s _ ↦ ?_) measurableSet_Ioi
    change (s ^ (p - 1) • ((G.posResolvent s).comp G)).comp G = _
    rw [smul_comp]
  have hbalG : (G.posTypePow p).comp G = (Real.sin (Real.pi * p) / Real.pi) •
      ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • (((G.posResolvent s).comp G).comp G) := by
    rw [posTypePow_eq_balakrishnanPosPow G hp0 hp1, balakrishnanPosPow_def, smul_comp]
    congr 1
    have h1 : (∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((G.posResolvent s).comp G)).comp G =
        ∫ s in Ioi (0 : ℝ), (s ^ (p - 1) • ((G.posResolvent s).comp G)).comp G :=
      (L.integral_comp_comm (integrableOn_balakrishnanPosPow hG hp0 hp1)).symm
    rw [h1]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    rw [smul_comp]
  set f : ℝ → (E →L[ℝ] E) := fun s ↦
    (s ^ p * (1 + s)⁻¹) • ((G.posResolvent s).comp (G.comp (G - ContinuousLinearMap.id ℝ E)))
  have hpt_eq : ∀ s ∈ Ioi (0 : ℝ),
      s ^ (p - 1) • (((G.posResolvent s).comp G).comp G) - s ^ (p - 1) • ((1 + s)⁻¹ • G) = f s := by
    intro s (hs : 0 < s)
    have h1 : ((G.posResolvent s).comp G).comp G - (1 + s)⁻¹ • G =
        ((G.posResolvent s).comp G - (1 + s)⁻¹ • ContinuousLinearMap.id ℝ E).comp G := by
      rw [sub_comp, smul_comp, id_comp]
    rw [← smul_sub, h1, posResolvent_comp_self_sub_inv_id hG hs, smul_comp, smul_smul]
    dsimp only [f]
    have hpow : s ^ (p - 1) * (s * (1 + s)⁻¹) = s ^ p * (1 + s)⁻¹ := by
      have : s ^ (p - 1) * s = s ^ p := by
        rw [Real.rpow_sub_one hs.ne', div_mul_cancel₀ _ hs.ne']
      linear_combination (1 + s)⁻¹ * this
    have hcomm : ((G.posResolvent s).comp (G - ContinuousLinearMap.id ℝ E)).comp G =
        (G.posResolvent s).comp (G.comp (G - ContinuousLinearMap.id ℝ E)) := by
      rw [comp_assoc]
      congr 1
      ext u; simp
    rw [hpow, hcomm]
  have hint_f : IntegrableOn f (Ioi 0) :=
    (hint_balG.sub hint_beta).congr_fun hpt_eq measurableSet_Ioi
  have hdiff : (G.posTypePow p).comp G - G =
      (Real.sin (Real.pi * p) / Real.pi) • ∫ s in Ioi (0 : ℝ), f s := by
    calc (G.posTypePow p).comp G - G
        = (Real.sin (Real.pi * p) / Real.pi) •
            (∫ s in Ioi (0 : ℝ), s ^ (p - 1) • (((G.posResolvent s).comp G).comp G)) -
          (Real.sin (Real.pi * p) / Real.pi) •
            (∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((1 + s)⁻¹ • G)) := by
          rw [hbalG]; conv_lhs => rhs; rw [hG_eq]
      _ = (Real.sin (Real.pi * p) / Real.pi) •
            ((∫ s in Ioi (0 : ℝ), s ^ (p - 1) • (((G.posResolvent s).comp G).comp G)) -
              ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((1 + s)⁻¹ • G)) := (smul_sub _ _ _).symm
      _ = (Real.sin (Real.pi * p) / Real.pi) •
            ∫ s in Ioi (0 : ℝ), (s ^ (p - 1) • (((G.posResolvent s).comp G).comp G) -
              s ^ (p - 1) • ((1 + s)⁻¹ • G)) := by
          rw [integral_sub hint_balG hint_beta]
      _ = (Real.sin (Real.pi * p) / Real.pi) • ∫ s in Ioi (0 : ℝ), f s := by
          congr 1
          exact setIntegral_congr_fun measurableSet_Ioi hpt_eq
  rw [hdiff, norm_smul, Real.norm_of_nonneg hsin_pos.le,
    show Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 from (Ioc_union_Ioi_eq_Ioi zero_le_one).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_f.mono_set Ioc_subset_Ioi_self) (hint_f.mono_set (Ioi_subset_Ioi zero_le_one))]
  have hpart1 : ‖∫ s in Ioc (0 : ℝ) 1, f s‖ ≤ (κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖ := by
    have hint1 : IntegrableOn (fun _ : ℝ ↦ (κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖) (Ioc 0 1) :=
      integrableOn_const (by simp)
    refine (norm_integral_le_of_norm_le hint1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      have hsp_le : s ^ p ≤ 1 := Real.rpow_le_one hs0.le hs.2 hp0.le
      have h1s_le : (1 + s)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (by positivity)),
        ← comp_assoc]
      have hnorm_op : ‖((G.posResolvent s).comp G).comp (G - ContinuousLinearMap.id ℝ E)‖ ≤
          (κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖ :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_comp_self_le hG hs0) (norm_nonneg _))
      calc s ^ p * (1 + s)⁻¹ * ‖((G.posResolvent s).comp G).comp (G - ContinuousLinearMap.id ℝ E)‖
          ≤ 1 * 1 * ((κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖) := by gcongr
        _ = (κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖ := by ring
    · simp
  have hpart2 : ‖∫ s in Ioi (1 : ℝ), f s‖ ≤
      (κ / (1 - p)) * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖ := by
    have hint2 : IntegrableOn (fun s : ℝ ↦
        κ * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖ * s ^ (p - 2)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) zero_lt_one).const_mul _
    refine (norm_integral_le_of_norm_le hint2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 1 < s)
      have hs0 : 0 < s := zero_lt_one.trans hs
      have h1s_le : (1 + s)⁻¹ ≤ s⁻¹ := inv_anti₀ hs0 (by linarith)
      dsimp only [f]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hs0.le _) (by positivity))]
      have hnorm_op : ‖(G.posResolvent s).comp (G.comp (G - ContinuousLinearMap.id ℝ E))‖ ≤
          (κ / s) * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖ :=
        (opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs0) (norm_nonneg _))
      have hrpow : s ^ p * s⁻¹ * s⁻¹ = s ^ (p - 2) := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hs0, ← Real.rpow_add hs0]; ring_nf
      calc s ^ p * (1 + s)⁻¹ * ‖(G.posResolvent s).comp (G.comp (G - ContinuousLinearMap.id ℝ E))‖
          ≤ s ^ p * s⁻¹ * ((κ / s) * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖) := by gcongr
        _ = κ * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖ * (s ^ p * s⁻¹ * s⁻¹) := by
            rw [div_eq_mul_inv]; ring
        _ = κ * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖ * s ^ (p - 2) := by rw [hrpow]
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 2 < -1) zero_lt_one,
        Real.one_rpow, show p - 2 + 1 = -(1 - p) by ring]
      have h1p : (1 - p : ℝ) ≠ 0 := by linarith
      field_simp [h1p]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2)) hsin_pos.le

/-- Operator-norm convergence on `range G`: `(G.posTypePow p).comp G → G` as `p → 0⁺`. -/
theorem tendsto_posTypePow_comp_self_zero [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) :
    Tendsto (fun p : ℝ ↦ (G.posTypePow p).comp G) (𝓝[>] 0) (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  let g : ℝ → ℝ := fun p ↦
    (Real.sin (Real.pi * p) / Real.pi) *
      ((κ + 1) * ‖G - ContinuousLinearMap.id ℝ E‖ +
        (κ / (1 - p)) * ‖G.comp (G - ContinuousLinearMap.id ℝ E)‖)
  refine squeeze_zero_norm' (a := g) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_posTypePow_comp_self_sub_self_le hG hp.1 hp.2
  · have hg : ContinuousAt g 0 := by
      dsimp only [g]
      have h1 : (1 - 0 : ℝ) ≠ 0 := by norm_num
      fun_prop (disch := assumption)
    have hg0 : g 0 = 0 := by simp [g]
    simpa [hg0] using hg.continuousWithinAt.tendsto

/-- Strong convergence `G.posTypePow p u → u` as `p → 0⁺` holds for every
`u ∈ closure (range G)`. -/
theorem tendsto_posTypePow_zero_of_mem_closure_range [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {u : E} (hu : u ∈ closure (G.range : Set E)) :
    Tendsto (fun p : ℝ ↦ G.posTypePow p u) (𝓝[>] 0) (𝓝 u) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hκ : 0 < κ := hG.pos
  set M1 : ℝ := 2 * (κ + 1) * max 1 ‖G‖
  have hM1_pos : 0 < M1 + 1 := by
    have : 0 < max (1 : ℝ) ‖G‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  obtain ⟨v, hv_range, hv_dist⟩ := Metric.mem_closure_iff.mp hu (ε / (2 * (M1 + 1))) (by positivity)
  obtain ⟨w, rfl⟩ := hv_range
  have hGw : Tendsto (fun p : ℝ ↦ G.posTypePow p (G w)) (𝓝[>] 0) (𝓝 (G w)) :=
    ((ContinuousLinearMap.apply ℝ E w).continuous.continuousAt.tendsto).comp
      (tendsto_posTypePow_comp_self_zero hG)
  rw [Metric.tendsto_nhdsWithin_nhds] at hGw
  obtain ⟨δ, hδ_pos, hδ⟩ := hGw (ε / 2) (half_pos hε)
  refine ⟨min δ 1, lt_min hδ_pos zero_lt_one, fun p (hp : 0 < p) hdist ↦ ?_⟩
  have hp_lt_δ : dist p 0 < δ := hdist.trans_le (min_le_left _ _)
  have hp_le_1 : p ≤ 1 := by
    have h := hdist.trans_le (min_le_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_pos hp] at h
    exact h.le
  have hterm2 : ‖G.posTypePow p (G w) - G w‖ < ε / 2 := by
    simpa [dist_eq_norm] using hδ hp hp_lt_δ
  have hGp_le : ‖G.posTypePow p‖ ≤ M1 := norm_posTypePow_le_of_mem_Icc hG hp.le hp_le_1
  have hsplit : G.posTypePow p u - u =
      G.posTypePow p (u - G w) + (G.posTypePow p (G w) - G w) + (G w - u) := by
    rw [map_sub]; abel
  rw [dist_eq_norm, hsplit]
  have hterm1 : ‖G.posTypePow p (u - G w)‖ + ‖G w - u‖ < ε / 2 := by
    have h1 : ‖G.posTypePow p (u - G w)‖ ≤ M1 * ‖u - G w‖ :=
      (le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hGp_le (norm_nonneg _))
    have h2 : ‖G w - u‖ = ‖u - G w‖ := norm_sub_rev (G w) u
    have h3 : ‖u - G w‖ < ε / (2 * (M1 + 1)) := by rwa [← dist_eq_norm]
    calc ‖G.posTypePow p (u - G w)‖ + ‖G w - u‖
        ≤ (M1 + 1) * ‖u - G w‖ := by linarith
      _ < (M1 + 1) * (ε / (2 * (M1 + 1))) := mul_lt_mul_of_pos_left h3 hM1_pos
      _ = ε / 2 := by field_simp [hM1_pos.ne']
  calc ‖G.posTypePow p (u - G w) + (G.posTypePow p (G w) - G w) + (G w - u)‖
      ≤ ‖G.posTypePow p (u - G w) + (G.posTypePow p (G w) - G w)‖ + ‖G w - u‖ := norm_add_le _ _
    _ ≤ ‖G.posTypePow p (u - G w)‖ + ‖G.posTypePow p (G w) - G w‖ + ‖G w - u‖ := by
        gcongr; exact norm_add_le _ _
    _ < ε := by linarith

/-- Characterization of strong continuity at `p = 0`: `G.posTypePow p u → u` as `p → 0⁺` if and
only if `u ∈ closure (range G)`. -/
theorem tendsto_posTypePow_zero_iff_mem_closure_range [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (u : E) :
    Tendsto (fun p : ℝ ↦ G.posTypePow p u) (𝓝[>] 0) (𝓝 u) ↔ u ∈ closure (G.range : Set E) := by
  refine ⟨fun hlim ↦ ?_, tendsto_posTypePow_zero_of_mem_closure_range hG⟩
  refine isClosed_closure.mem_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin] with p (hp : 0 < p)
  exact posTypePow_apply_mem_closure_range hG hp u

/-- The restricted `C₀`-semigroup `(G.posTypePow p)|_{closure (range G)}` on the closed invariant
subspace `↥G.range.topologicalClosure`. -/
def posTypePowSemigroup [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) :
    TauCeti.Semigroups.StronglyContinuousSemigroup ↥G.range.topologicalClosure where
  toFun t :=
    (G.posTypePow (t : ℝ)).restrict (p := G.range.topologicalClosure)
      (q := G.range.topologicalClosure) fun x hx ↦ by
        rcases eq_or_lt_of_le (NNReal.coe_nonneg t) with ht0 | ht0
        · rw [← ht0, posTypePow_zero, id_apply]; exact hx
        · exact posTypePow_apply_mem_closure_range hG ht0 x
  map_zero' := by
    ext ⟨x, hx⟩
    simp
  map_add' s t := by
    ext ⟨x, hx⟩
    change G.posTypePow ((s : ℝ) + (t : ℝ)) x = G.posTypePow (s : ℝ) (G.posTypePow (t : ℝ) x)
    rw [← comp_apply, posTypePow_comp_posTypePow hG (NNReal.coe_nonneg s) (NNReal.coe_nonneg t)]
  continuousAt_zero' := by
    rintro ⟨u, hu⟩
    rw [ContinuousAt, tendsto_subtype_rng]
    have hcont_at : Tendsto (fun p : ℝ ↦ G.posTypePow p u) (𝓝[≥] 0) (𝓝 u) := by
      have hgt := tendsto_posTypePow_zero_of_mem_closure_range hG hu
      rw [← Ioi_union_left, nhdsWithin_union, tendsto_sup]
      refine ⟨hgt, ?_⟩
      rw [nhdsWithin_singleton, tendsto_pure_left]
      intro s hs
      simpa using mem_of_mem_nhds hs
    have hcoe : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝 (0 : ℝ≥0)) (𝓝[≥] (0 : ℝ)) := by
      rw [tendsto_nhdsWithin_iff]
      exact ⟨NNReal.continuous_coe.continuousAt.tendsto,
        Filter.Eventually.of_forall fun t ↦ NNReal.coe_nonneg t⟩
    simpa [Function.comp_def, NNReal.coe_zero, posTypePow_zero, id_apply] using
      hcont_at.comp hcoe

/-- Pointwise evaluation of `posTypePowSemigroup hG` on `↥G.range.topologicalClosure`. -/
@[simp, grind =]
theorem posTypePowSemigroup_apply [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (t : ℝ≥0) (x : ↥G.range.topologicalClosure) :
    ((posTypePowSemigroup hG t x) : E) = G.posTypePow (t : ℝ) (x : E) := by
  rfl

/-- Explicit exponential growth bound `(max 0 (Real.log ‖G‖), 2 * (κ + 1))` for
`posTypePowSemigroup hG`. -/
theorem posTypePowSemigroup_hasGrowthBound [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) :
    (posTypePowSemigroup hG).HasGrowthBound (max 0 (Real.log ‖G‖)) (2 * (κ + 1)) := by
  have hκ : 0 < κ := hG.pos
  refine TauCeti.Semigroups.StronglyContinuousSemigroup.hasGrowthBound_of_bound (by linarith)
    fun t ht ↦ ?_
  refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
  rw [TauCeti.Semigroups.StronglyContinuousSemigroup.realOperator_def]
  have hcoe : ((posTypePowSemigroup hG t.toNNReal x) : E) = G.posTypePow t (x : E) := by
    rw [posTypePowSemigroup_apply, Real.coe_toNNReal t ht]
  calc ‖(posTypePowSemigroup hG t.toNNReal) x‖
      = ‖((posTypePowSemigroup hG t.toNNReal x) : E)‖ := rfl
    _ = ‖G.posTypePow t (x : E)‖ := by rw [hcoe]
    _ ≤ ‖G.posTypePow t‖ * ‖(x : E)‖ := le_opNorm _ _
    _ ≤ (2 * (κ + 1) * Real.exp (max 0 (Real.log ‖G‖) * t)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_posTypePow_le_exp hG ht) (norm_nonneg x)

end RangeAndSemigroup

end ContinuousLinearMap
