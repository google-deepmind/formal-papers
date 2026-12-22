module

public import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Abel's Five-Term Relation and Telescoping Series for the Rogers Dilogarithm

This module develops Abel's five-term functional equation for `Real.rogersDilogarithm`, deduces
the five classical closed-form evaluations at $0, 1, 1/2, \varphi^{-1}, \varphi^{-2}$, proves
the Richmond--Szekeres and two-parameter Hoorfar--Qi telescoping series identities, and supplies
ordering and domain-sharpness witnesses.

## Main declarations

- `Real.rogersDilogarithm_abel`: Abel's five-term functional equation on $(0, 1)^2$.
- `Real.rogersDilogarithm_one_half`, `Real.rogersDilogarithm_inv_goldenRatio`,
  `Real.rogersDilogarithm_inv_goldenRatio_sq`: exact closed-form evaluations at $1/2$,
  $\varphi^{-1}$, and $\varphi^{-2}$.
- `Real.hasSum_rogersDilogarithm_one_div_sq`, `Real.tsum_rogersDilogarithm_one_div_sq`:
  the Richmond--Szekeres series identity $\sum_{n=0}^{\infty} \mathcal{L}(1/(n+2)^2) = \pi^2 / 6$.
- `Real.hasSum_rogersDilogarithm_hoorfar_qi`, `Real.tsum_rogersDilogarithm_hoorfar_qi`:
  the Hoorfar--Qi two-parameter telescoping series identity.
- `Real.rogersDilogarithm_special_chain`, `Real.not_strictMono_rogersDilogarithm_beyond_one`:
  positivity/ordering and domain-sharpness witnesses.

## References

* Chance Sanford, *A Dilogarithm Series and a Generalization of a Theorem of Bridgeman*,
  arXiv:2410.21619 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Set
open scoped Topology

namespace Real

/-! ### Abel's Five-Term Relation and Classical Special Values -/

section AbelAndSpecialValues

/-- Abel's five-term functional equation for the Rogers dilogarithm: for $x, y \in (0, 1)$,
$\mathcal{L}(x) + \mathcal{L}(y) = \mathcal{L}(xy) + \mathcal{L}\left(\frac{x(1 - y)}{1 - xy}\right)
+ \mathcal{L}\left(\frac{y(1 - x)}{1 - xy}\right)$. -/
theorem rogersDilogarithm_abel {x y : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    rogersDilogarithm x + rogersDilogarithm y =
      rogersDilogarithm (x * y) +
        rogersDilogarithm (x * (1 - y) / (1 - x * y)) +
        rogersDilogarithm (y * (1 - x) / (1 - x * y)) := by
  let u : ℝ → ℝ := fun t ↦ t * y
  let v : ℝ → ℝ := fun t ↦ t * (1 - y) / (1 - t * y)
  let w : ℝ → ℝ := fun t ↦ y * (1 - t) / (1 - t * y)
  let F : ℝ → ℝ := fun t ↦
    rogersDilogarithm (u t) + rogersDilogarithm (v t) + rogersDilogarithm (w t) -
      rogersDilogarithm t - rogersDilogarithm y
  have hmem : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      0 < 1 - t * y ∧ u t ∈ Set.Ioo 0 1 ∧ v t ∈ Set.Ioo 0 1 ∧ w t ∈ Set.Ioo 0 1 := by
    intro t ht
    have h1ty : 0 < 1 - t * y := by nlinarith [ht.1, ht.2, hy0, hy1]
    have hu : u t ∈ Set.Ioo 0 1 := ⟨mul_pos ht.1 hy0, by nlinarith [ht.1, ht.2, hy0, hy1]⟩
    have hv1 : v t < 1 := (div_lt_one h1ty).mpr (by nlinarith [ht.1, ht.2, hy0, hy1])
    have hv : v t ∈ Set.Ioo 0 1 := ⟨div_pos (mul_pos ht.1 (by linarith)) h1ty, hv1⟩
    have hw1 : w t < 1 := (div_lt_one h1ty).mpr (by nlinarith [ht.1, ht.2, hy0, hy1])
    have hw : w t ∈ Set.Ioo 0 1 := ⟨div_pos (mul_pos hy0 (by linarith [ht.2])) h1ty, hw1⟩
    exact ⟨h1ty, hu, hv, hw⟩
  have hF_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F 0 t := by
    intro t ht
    obtain ⟨h1ty, hu, hv, hw⟩ := hmem t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
    have hy0' : y ≠ 0 := hy0.ne'
    have h1y0 : 1 - y ≠ 0 := by linarith
    have h1ty0 : 1 - t * y ≠ 0 := h1ty.ne'
    have hdu : HasDerivAt u y t := by
      simpa [u] using (hasDerivAt_id t).mul_const y
    have hdv : HasDerivAt v ((1 - y) / (1 - t * y) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ s * (1 - y)) (1 - y) t := by
        simpa using (hasDerivAt_id t).mul_const (1 - y)
      have hden : HasDerivAt (fun s : ℝ ↦ 1 - s * y) (-y) t := by
        simpa using ((hasDerivAt_id t).mul_const y).const_sub 1
      refine (hnum.div hden h1ty0).congr_deriv ?_
      field_simp [h1ty0]
      ring
    have hdw : HasDerivAt w (-y * (1 - y) / (1 - t * y) ^ 2) t := by
      have hnum : HasDerivAt (fun s : ℝ ↦ y * (1 - s)) (-y) t := by
        simpa using ((hasDerivAt_id t).const_sub 1).const_mul y
      have hden : HasDerivAt (fun s : ℝ ↦ 1 - s * y) (-y) t := by
        simpa using ((hasDerivAt_id t).mul_const y).const_sub 1
      refine (hnum.div hden h1ty0).congr_deriv ?_
      field_simp [h1ty0]
      ring
    have hf1 := (hasDerivAt_rogersDilogarithm hu.1 hu.2).comp t hdu
    have hf2 := (hasDerivAt_rogersDilogarithm hv.1 hv.2).comp t hdv
    have hf3 := (hasDerivAt_rogersDilogarithm hw.1 hw.2).comp t hdw
    have hf4 := hasDerivAt_rogersDilogarithm ht.1 ht.2
    have hf5 := hasDerivAt_const t (rogersDilogarithm y)
    refine ((((hf1.add hf2).add hf3).sub hf4).sub hf5).congr_deriv ?_
    have hlog_u : Real.log (u t) = Real.log t + Real.log y :=
      Real.log_mul ht0 hy0'
    have hlog_v : Real.log (v t) = Real.log t + Real.log (1 - y) - Real.log (1 - t * y) := by
      rw [show v t = t * (1 - y) / (1 - t * y) from rfl,
        Real.log_div (mul_ne_zero ht0 h1y0) h1ty0, Real.log_mul ht0 h1y0]
    have hlog_1v : Real.log (1 - v t) = Real.log (1 - t) - Real.log (1 - t * y) := by
      rw [show 1 - v t = (1 - t) / (1 - t * y) by
        dsimp only [v]; rw [sub_div' h1ty0, div_eq_div_iff h1ty0 h1ty0]; ring,
        Real.log_div h1t0 h1ty0]
    have hlog_w : Real.log (w t) = Real.log y + Real.log (1 - t) - Real.log (1 - t * y) := by
      rw [show w t = y * (1 - t) / (1 - t * y) from rfl,
        Real.log_div (mul_ne_zero hy0' h1t0) h1ty0, Real.log_mul hy0' h1t0]
    have hlog_1w : Real.log (1 - w t) = Real.log (1 - y) - Real.log (1 - t * y) := by
      rw [show 1 - w t = (1 - y) / (1 - t * y) by
        dsimp only [w]; rw [sub_div' h1ty0, div_eq_div_iff h1ty0 h1ty0]; ring,
        Real.log_div h1y0 h1ty0]
    have hvu : u t = t * y := rfl
    have hvv : v t = t * (1 - y) / (1 - t * y) := rfl
    have hvw : w t = y * (1 - t) / (1 - t * y) := rfl
    have hv1' : 1 - v t = (1 - t) / (1 - t * y) := by
      dsimp only [v]; rw [sub_div' h1ty0, div_eq_div_iff h1ty0 h1ty0]; ring
    have hw1' : 1 - w t = (1 - y) / (1 - t * y) := by
      dsimp only [w]; rw [sub_div' h1ty0, div_eq_div_iff h1ty0 h1ty0]; ring
    rw [hlog_u, hlog_v, hlog_1v, hlog_w, hlog_1w, hvu, hv1', hw1', hvv, hvw]
    field_simp [ht0, h1t0, hy0', h1y0, h1ty0]
    ring
  have hF_const : ∀ t ∈ Set.Ioo (0 : ℝ) 1, F t = F x := fun t ht ↦
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hF_deriv s hs).deriv) ht ⟨hx0, hx1⟩
  have hlim_const : Tendsto F (𝓝[>] 0) (𝓝 (F x)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    exact (hF_const t ht).symm
  have hcont_at_0 : ContinuousWithinAt rogersDilogarithm (Set.Icc 0 1) 0 :=
    continuousOn_rogersDilogarithm 0 ⟨le_rfl, zero_le_one⟩
  have hcont_at_y : ContinuousWithinAt rogersDilogarithm (Set.Icc 0 1) y :=
    continuousOn_rogersDilogarithm y ⟨hy0.le, hy1.le⟩
  have hlu : Tendsto (fun t ↦ rogersDilogarithm (u t)) (𝓝[>] 0) (𝓝 0) := by
    have hc := hcont_at_0.tendsto
    rw [rogersDilogarithm_zero] at hc
    refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have h1 : Tendsto (fun t : ℝ ↦ t * y) (𝓝[>] 0) (𝓝 (0 * y)) :=
        ((continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul_const y
      simpa only [zero_mul, u] using h1
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have h := (hmem t ht).2.1
      exact ⟨h.1.le, h.2.le⟩
  have hlv : Tendsto (fun t ↦ rogersDilogarithm (v t)) (𝓝[>] 0) (𝓝 0) := by
    have hc := hcont_at_0.tendsto
    rw [rogersDilogarithm_zero] at hc
    refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hcont : ContinuousAt v 0 :=
        ((continuous_id.mul continuous_const).continuousAt.div
          ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt)
          (by norm_num))
      simpa [v] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have h := (hmem t ht).2.2.1
      exact ⟨h.1.le, h.2.le⟩
  have hlw : Tendsto (fun t ↦ rogersDilogarithm (w t)) (𝓝[>] 0) (𝓝 (rogersDilogarithm y)) := by
    refine hcont_at_y.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hcont : ContinuousAt w 0 :=
        ((continuous_const.mul (continuous_const.sub continuous_id)).continuousAt.div
          ((continuous_const.sub (continuous_id.mul continuous_const)).continuousAt)
          (by norm_num))
      simpa [w] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      have h := (hmem t ht).2.2.2
      exact ⟨h.1.le, h.2.le⟩
  have hlid : Tendsto rogersDilogarithm (𝓝[>] 0) (𝓝 0) := by
    have hc := hcont_at_0.tendsto
    rw [rogersDilogarithm_zero] at hc
    refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · exact (continuousAt_id (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      exact ⟨ht.1.le, ht.2.le⟩
  have hlim_zero : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have hc : Tendsto (fun _ : ℝ ↦ rogersDilogarithm y) (𝓝[>] 0) (𝓝 (rogersDilogarithm y)) :=
      tendsto_const_nhds
    have hsum := (((hlu.add hlv).add hlw).sub hlid).sub hc
    simpa only [zero_add, sub_zero, sub_self] using hsum
  have hFx : F x = 0 := tendsto_nhds_unique hlim_const hlim_zero
  dsimp only [F, u, v, w] at hFx
  linarith

/-- Classical value of the Rogers dilogarithm at $1/2$: $\mathcal{L}(1/2) = \pi^2 / 12$. -/
theorem rogersDilogarithm_one_half :
    rogersDilogarithm (1 / 2) = Real.pi ^ 2 / 12 := by
  have h := rogersDilogarithm_add_one_sub (x := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h
  linarith

private lemma goldenRatio_inv_bounds :
    (0 : ℝ) < Real.goldenRatio⁻¹ ∧ Real.goldenRatio⁻¹ < 1 := by
  have hpos : 0 < Real.goldenRatio := Real.goldenRatio_pos
  have hgt : 1 < Real.goldenRatio := Real.one_lt_goldenRatio
  exact ⟨inv_pos.mpr hpos, inv_lt_one_of_one_lt₀ hgt⟩

private lemma one_sub_inv_goldenRatio :
    (1 : ℝ) - Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
  have hpos : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hmul : ((1 : ℝ) - Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2 = 1 := by
    calc ((1 : ℝ) - Real.goldenRatio⁻¹) * Real.goldenRatio ^ 2
        = Real.goldenRatio ^ 2 - Real.goldenRatio⁻¹ * (Real.goldenRatio * Real.goldenRatio) := by
            rw [sub_mul, one_mul, sq]
      _ = Real.goldenRatio ^ 2 - Real.goldenRatio := by
            rw [inv_mul_cancel_left₀ hpos]
      _ = 1 := by linarith [Real.goldenRatio_sq]
  exact eq_inv_of_mul_eq_one_left hmul

/-- Classical golden-ratio evaluation $\mathcal{L}(\varphi^{-2}) = \pi^2 / 15$. -/
theorem rogersDilogarithm_inv_goldenRatio_sq :
    rogersDilogarithm (Real.goldenRatio ^ 2)⁻¹ = Real.pi ^ 2 / 15 := by
  obtain ⟨hinv0, hinv1⟩ := goldenRatio_inv_bounds
  have href := rogersDilogarithm_add_one_sub hinv0.le hinv1.le
  rw [one_sub_inv_goldenRatio] at href
  have habel := rogersDilogarithm_abel hinv0 hinv1 hinv0 hinv1
  have hpos : Real.goldenRatio ≠ 0 := Real.goldenRatio_pos.ne'
  have hpos2 : Real.goldenRatio ^ 2 ≠ 0 := pow_ne_zero 2 hpos
  have hmul : Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹ = (Real.goldenRatio ^ 2)⁻¹ := by
    field_simp [hpos, hpos2]
  have hquot :
      Real.goldenRatio⁻¹ * (1 - Real.goldenRatio⁻¹) /
          (1 - Real.goldenRatio⁻¹ * Real.goldenRatio⁻¹) =
        (Real.goldenRatio ^ 2)⁻¹ := by
    rw [one_sub_inv_goldenRatio, hmul]
    have hden : (1 : ℝ) - (Real.goldenRatio ^ 2)⁻¹ = Real.goldenRatio⁻¹ := by
      linarith [one_sub_inv_goldenRatio]
    rw [hden]
    field_simp [hpos, hpos2]
  rw [hquot, hmul] at habel
  linarith

/-- Classical golden-ratio evaluation $\mathcal{L}(\varphi^{-1}) = \pi^2 / 10$. -/
theorem rogersDilogarithm_inv_goldenRatio :
    rogersDilogarithm Real.goldenRatio⁻¹ = Real.pi ^ 2 / 10 := by
  obtain ⟨hinv0, hinv1⟩ := goldenRatio_inv_bounds
  have href := rogersDilogarithm_add_one_sub hinv0.le hinv1.le
  rw [one_sub_inv_goldenRatio, rogersDilogarithm_inv_goldenRatio_sq] at href
  linarith

end AbelAndSpecialValues

/-! ### Richmond--Szekeres and Hoorfar--Qi Series Identities -/

section SeriesIdentities

private lemma tendsto_finset_range_sum {α : Type*} {l : Filter α} (k : ℕ) (f : ℕ → α → ℝ)
    (a : ℕ → ℝ) (hf : ∀ i < k, Tendsto (fun x ↦ f i x) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ Finset.range k, f i x) l (𝓝 (∑ i ∈ Finset.range k, a i)) := by
  induction k with
  | zero => simpa using tendsto_const_nhds
  | succ m ih =>
    simp_rw [Finset.sum_range_succ]
    exact (ih fun i hi ↦ hf i (Nat.lt_succ_of_lt hi)).add (hf m (Nat.lt_succ_self m))

private lemma sum_range_sub_add_eq (f : ℕ → ℝ) (d N : ℕ) :
    ∑ n ∈ Finset.range N, (f n - f (n + d)) =
      ∑ k ∈ Finset.range d, f k - ∑ k ∈ Finset.range d, f (N + k) := by
  cases d with
  | zero => simp
  | succ m =>
    induction N with
    | zero => simp
    | succ N ih =>
      have h1 : ∑ k ∈ Finset.range (m + 1), f (N + k) =
          f N + ∑ k ∈ Finset.range m, f (N + (k + 1)) := by
        rw [Finset.sum_range_succ', add_comm _ (f (N + 0)), add_zero]
      have h2 : ∑ k ∈ Finset.range (m + 1), f (N + 1 + k) =
          ∑ k ∈ Finset.range m, f (N + (k + 1)) + f (N + (m + 1)) := by
        rw [Finset.sum_range_succ]
        refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ ?_) ?_ <;> ring_nf
      rw [Finset.sum_range_succ, ih, h1, h2]
      ring

/-- **Richmond--Szekeres identity**:
$\sum_{n=0}^{\infty} \mathcal{L}\bigl(1 / (n + 2)^2\bigr) = \pi^2 / 6$. -/
theorem hasSum_rogersDilogarithm_one_div_sq :
    HasSum (fun n : ℕ ↦ rogersDilogarithm (1 / ((n + 2 : ℝ) ^ 2))) (Real.pi ^ 2 / 6) := by
  have hterm : ∀ n : ℕ, rogersDilogarithm (1 / ((n + 2 : ℝ) ^ 2)) =
      2 * rogersDilogarithm (1 / (n + 2 : ℝ)) - 2 * rogersDilogarithm (1 / (n + 3 : ℝ)) := by
    intro n
    have hn_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
    have h3 : (n + 3 : ℝ) ≠ 0 := by positivity
    have hx0 : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
    have hx1 : 1 / (n + 2 : ℝ) < 1 :=
      (div_lt_one hn_pos).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hy0 : (0 : ℝ) < (n + 2 : ℝ) / (n + 3 : ℝ) := by positivity
    have hy1 : (n + 2 : ℝ) / (n + 3 : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    have habel := rogersDilogarithm_abel hx0 hx1 hy0 hy1
    have h1 : (1 / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 3 : ℝ)) = 1 / (n + 3 : ℝ) := by
      field_simp [hn_pos.ne']
    have hden : 1 - (1 / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 3 : ℝ)) =
        (n + 2 : ℝ) / (n + 3 : ℝ) := by
      rw [h1]
      field_simp [h3]
      ring
    have h2 : (1 / (n + 2 : ℝ)) * (1 - (n + 2 : ℝ) / (n + 3 : ℝ)) /
        (1 - (1 / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 3 : ℝ))) = 1 / ((n + 2 : ℝ) ^ 2) := by
      rw [hden]
      field_simp [hn_pos.ne', h3]
      ring
    have h3' : ((n + 2 : ℝ) / (n + 3 : ℝ)) * (1 - 1 / (n + 2 : ℝ)) /
        (1 - (1 / (n + 2 : ℝ)) * ((n + 2 : ℝ) / (n + 3 : ℝ))) =
        1 - 1 / (n + 2 : ℝ) := by
      rw [hden]
      field_simp [hn_pos.ne', h3]
    have hy_sub : (n + 2 : ℝ) / (n + 3 : ℝ) = 1 - 1 / (n + 3 : ℝ) := by
      field_simp [h3]
      ring
    rw [h2, h3', h1, hy_sub] at habel
    have href1 := rogersDilogarithm_add_one_sub (x := 1 / (n + 2 : ℝ)) hx0.le hx1.le
    have href2 := rogersDilogarithm_add_one_sub (x := 1 / (n + 3 : ℝ)) (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n]))
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ rogersDilogarithm (1 / ((n + 2 : ℝ) ^ 2)) := fun n ↦
    rogersDilogarithm_nonneg (by positivity)
      ((div_le_one (by positivity)).mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) n]))
  refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr ?_
  have hsum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, rogersDilogarithm (1 / ((n + 2 : ℝ) ^ 2)) =
        Real.pi ^ 2 / 6 - 2 * rogersDilogarithm (1 / (N + 2 : ℝ)) := by
    intro N
    simp_rw [hterm]
    have htel := sum_range_sub_add_eq (fun k ↦ 2 * rogersDilogarithm (1 / (k + 2 : ℝ))) 1 N
    simp only [Finset.sum_range_one, Nat.cast_zero, zero_add, add_zero] at htel
    have hhalf : 2 * rogersDilogarithm (1 / (2 : ℝ)) = Real.pi ^ 2 / 6 := by
      rw [rogersDilogarithm_one_half]
      ring
    have hcongr : ∑ n ∈ Finset.range N,
        (2 * rogersDilogarithm (1 / (n + 2 : ℝ)) -
          2 * rogersDilogarithm (1 / ((n + 1 : ℕ) + 2 : ℝ))) =
        ∑ n ∈ Finset.range N,
          (2 * rogersDilogarithm (1 / (n + 2 : ℝ)) - 2 * rogersDilogarithm (1 / (n + 3 : ℝ))) := by
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      push_cast
      ring_nf
    rw [hcongr, hhalf] at htel
    exact htel
  simp_rw [hsum]
  have harg : Tendsto (fun N : ℕ ↦ 1 / (N + 2 : ℝ)) atTop (𝓝[Set.Icc (0 : ℝ) 1] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hinv : Tendsto (fun N : ℕ ↦ (N + 2 : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa only [one_div] using hinv
    · filter_upwards with N
      exact ⟨by positivity,
        (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) N])⟩
  have hL0 : Tendsto (fun N : ℕ ↦ rogersDilogarithm (1 / (N + 2 : ℝ))) atTop (𝓝 0) := by
    have hc := (continuousOn_rogersDilogarithm 0 ⟨le_rfl, zero_le_one⟩).tendsto.comp harg
    simpa only [Function.comp_def, rogersDilogarithm_zero] using hc
  simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (hL0.const_mul 2)

/-- Series form of the Richmond--Szekeres identity. -/
theorem tsum_rogersDilogarithm_one_div_sq :
    ∑' n : ℕ, rogersDilogarithm (1 / ((n + 2 : ℝ) ^ 2)) = Real.pi ^ 2 / 6 :=
  hasSum_rogersDilogarithm_one_div_sq.tsum_eq

/-- **Hoorfar--Qi series identity**: for all $p, q \in \mathbb{N}$ and $\theta, \beta \in (0, 1)$,
$\sum_{n=0}^{\infty} \mathcal{L}\left(\frac{\beta(1 - \theta^p)(1 - \theta^q)\theta^n}
{(1 - \beta\theta^{n+p})(1 - \beta\theta^{n+q})}\right)
= \sum_{n=0}^{q-1} \mathcal{L}\left(\frac{\beta(1 - \theta^p)\theta^n}{1 - \beta\theta^{n+p}}\right)
+ \sum_{n=0}^{p-1} \mathcal{L}\left(\frac{1 - \theta^q}{1 - \beta\theta^{n+q}}\right)
- p\,\mathcal{L}(1 - \theta^q)$. -/
theorem hasSum_rogersDilogarithm_hoorfar_qi (p q : ℕ) {θ β : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    HasSum
      (fun n : ℕ ↦ rogersDilogarithm
        (β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
          ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q)))))
      (∑ n ∈ Finset.range q,
          rogersDilogarithm (β * (1 - θ ^ p) * θ ^ n / (1 - β * θ ^ (n + p))) +
        ∑ n ∈ Finset.range p,
          rogersDilogarithm ((1 - θ ^ q) / (1 - β * θ ^ (n + q))) -
        (p : ℝ) * rogersDilogarithm (1 - θ ^ q)) := by
  rcases eq_or_lt_of_le (Nat.zero_le p) with rfl | hp_pos
  · simp [hasSum_zero]
  rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq_pos
  · simp [hasSum_zero]
  let A : ℕ → ℝ := fun n ↦ β * (1 - θ ^ p) * θ ^ n / (1 - β * θ ^ (n + p))
  let B : ℕ → ℝ := fun n ↦ (1 - θ ^ q) / (1 - β * θ ^ (n + q))
  have hθp_lt : θ ^ p < 1 := pow_lt_one₀ hθ0.le hθ1 hp_pos.ne'
  have hθq_lt : θ ^ q < 1 := pow_lt_one₀ hθ0.le hθ1 hq_pos.ne'
  have hbn : ∀ n : ℕ, 0 < 1 - β * θ ^ n := fun n ↦ by
    have hpow : β * θ ^ n < 1 := by
      calc β * θ ^ n ≤ β * 1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hθ0.le hθ1.le) hβ0.le
        _ < 1 := by linarith
    linarith
  have hA_mem : ∀ n : ℕ, A n ∈ Set.Ioo 0 1 := by
    intro n
    have hden : 0 < 1 - β * θ ^ (n + p) := hbn (n + p)
    have hnum : 0 < β * (1 - θ ^ p) * θ ^ n :=
      mul_pos (mul_pos hβ0 (sub_pos.mpr hθp_lt)) (pow_pos hθ0 n)
    have hdiff : 1 - β * θ ^ (n + p) - β * (1 - θ ^ p) * θ ^ n = 1 - β * θ ^ n := by
      rw [pow_add]; ring
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by linarith [hbn n, hdiff])⟩
  have hB_mem : ∀ n : ℕ, B n ∈ Set.Ioo 0 1 := by
    intro n
    have hden : 0 < 1 - β * θ ^ (n + q) := hbn (n + q)
    have hnum : 0 < 1 - θ ^ q := sub_pos.mpr hθq_lt
    have hdiff : 1 - β * θ ^ (n + q) - (1 - θ ^ q) = θ ^ q * (1 - β * θ ^ n) := by
      rw [pow_add]; ring
    exact ⟨div_pos hnum hden, (div_lt_one hden).mpr (by
      have := mul_pos (pow_pos hθ0 q) (hbn n); linarith [hdiff])⟩
  have hterm : ∀ n : ℕ,
      rogersDilogarithm
          (β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
            ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q)))) =
        (rogersDilogarithm (A n) - rogersDilogarithm (A (n + q))) +
          (rogersDilogarithm (B n) - rogersDilogarithm (B (n + p))) := by
    intro n
    have habel := rogersDilogarithm_abel (hA_mem n).1 (hA_mem n).2 (hB_mem n).1 (hB_mem n).2
    have hdp : 1 - β * θ ^ (n + p) ≠ 0 := (hbn (n + p)).ne'
    have hdq : 1 - β * θ ^ (n + q) ≠ 0 := (hbn (n + q)).ne'
    have hdn : 1 - β * θ ^ n ≠ 0 := (hbn n).ne'
    have hdpq : 1 - β * θ ^ (n + p + q) ≠ 0 := (hbn (n + p + q)).ne'
    have hnqp : 1 - β * θ ^ (n + q + p) ≠ 0 := (hbn (n + q + p)).ne'
    have hab : A n * B n =
        β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
          ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q))) := by
      dsimp only [A, B]
      rw [div_mul_div_comm]
      ring_nf
    have h1ab : 1 - A n * B n =
        (1 - β * θ ^ n) * (1 - β * θ ^ (n + p + q)) /
          ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q))) := by
      rw [hab]
      field_simp [hdp, hdq]
      simp only [pow_add]
      ring
    have hAq : A n * (1 - B n) / (1 - A n * B n) = A (n + q) := by
      rw [h1ab]
      dsimp only [A, B]
      have hadd : n + q + p = n + p + q := by omega
      field_simp [hdp, hdq, hdn, hdpq, hnqp]
      rw [hadd]
      simp only [pow_add]
      ring
    have hBp : B n * (1 - A n) / (1 - A n * B n) = B (n + p) := by
      rw [h1ab]
      dsimp only [A, B]
      field_simp [hdp, hdq, hdn, hdpq]
      simp only [pow_add]
      ring
    rw [hAq, hBp, hab] at habel
    linarith
  have hnonneg : ∀ n : ℕ, 0 ≤ rogersDilogarithm
      (β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
        ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q)))) := by
    intro n
    have hprod_lo : 0 ≤ A n * B n := mul_nonneg (hA_mem n).1.le (hB_mem n).1.le
    have hprod_hi : A n * B n ≤ 1 := by
      nlinarith [(hA_mem n).1, (hA_mem n).2, (hB_mem n).1, (hB_mem n).2]
    have heq : A n * B n = β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
        ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q))) := by
      dsimp only [A, B]
      rw [div_mul_div_comm]
      ring_nf
    rw [← heq]
    exact rogersDilogarithm_nonneg hprod_lo hprod_hi
  refine (hasSum_iff_tendsto_nat_of_nonneg hnonneg _).mpr ?_
  have hsum : ∀ N : ℕ,
      ∑ n ∈ Finset.range N,
          rogersDilogarithm
            (β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
              ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q)))) =
        (∑ n ∈ Finset.range q, rogersDilogarithm (A n) +
          ∑ n ∈ Finset.range p, rogersDilogarithm (B n)) -
          (∑ k ∈ Finset.range q, rogersDilogarithm (A (N + k)) +
            ∑ k ∈ Finset.range p, rogersDilogarithm (B (N + k))) := by
    intro N
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [sum_range_sub_add_eq (fun k ↦ rogersDilogarithm (A k)) q N,
      sum_range_sub_add_eq (fun k ↦ rogersDilogarithm (B k)) p N]
    ring
  simp_rw [hsum]
  have hpow_zero : Tendsto (fun N : ℕ ↦ θ ^ N) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hθ0.le hθ1
  have hA_lim : ∀ k : ℕ, Tendsto (fun N : ℕ ↦ rogersDilogarithm (A (N + k))) atTop (𝓝 0) := by
    intro k
    have hc := (continuousOn_rogersDilogarithm 0 ⟨le_rfl, zero_le_one⟩).tendsto
    rw [rogersDilogarithm_zero] at hc
    refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hnum : Tendsto (fun N : ℕ ↦ β * (1 - θ ^ p) * θ ^ (N + k)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ θ ^ (N + k)) atTop (𝓝 0) :=
          hpow_zero.comp (tendsto_add_atTop_nat k)
        simpa only [mul_zero] using h1.const_mul (β * (1 - θ ^ p))
      have hden : Tendsto (fun N : ℕ ↦ 1 - β * θ ^ (N + k + p)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun N : ℕ ↦ θ ^ (N + k + p)) atTop (𝓝 0) :=
          (hpow_zero.comp (tendsto_add_atTop_nat (k + p))).congr fun N ↦ by
            simp only [Function.comp_apply, add_assoc]
        simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (h1.const_mul β)
      have hq : Tendsto
          (fun N : ℕ ↦ (β * (1 - θ ^ p) * θ ^ (N + k)) / (1 - β * θ ^ (N + k + p)))
          atTop (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
      simpa only [zero_div, A] using hq
    · filter_upwards with N
      exact ⟨(hA_mem (N + k)).1.le, (hA_mem (N + k)).2.le⟩
  have hB_lim : ∀ k : ℕ,
      Tendsto (fun N : ℕ ↦ rogersDilogarithm (B (N + k))) atTop
        (𝓝 (rogersDilogarithm (1 - θ ^ q))) := by
    intro k
    have hc := (continuousOn_rogersDilogarithm (1 - θ ^ q)
      ⟨sub_nonneg.mpr hθq_lt.le, sub_le_self 1 (pow_nonneg hθ0.le q)⟩).tendsto
    refine hc.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_)
    · have hden : Tendsto (fun N : ℕ ↦ 1 - β * θ ^ (N + k + q)) atTop (𝓝 1) := by
        have h1 : Tendsto (fun N : ℕ ↦ θ ^ (N + k + q)) atTop (𝓝 0) :=
          (hpow_zero.comp (tendsto_add_atTop_nat (k + q))).congr fun N ↦ by
            simp only [Function.comp_apply, add_assoc]
        simpa only [mul_zero, sub_zero] using tendsto_const_nhds.sub (h1.const_mul β)
      have hq : Tendsto (fun N : ℕ ↦ (1 - θ ^ q) / (1 - β * θ ^ (N + k + q)))
          atTop (𝓝 ((1 - θ ^ q) / 1)) := tendsto_const_nhds.div hden one_ne_zero
      simpa only [div_one, B] using hq
    · filter_upwards with N
      exact ⟨(hB_mem (N + k)).1.le, (hB_mem (N + k)).2.le⟩
  have hsumA : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range q, rogersDilogarithm (A (N + k)))
      atTop (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using
      tendsto_finset_range_sum q (fun k N ↦ rogersDilogarithm (A (N + k))) (fun _ ↦ 0)
        fun k _ ↦ hA_lim k
  have hsumB : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range p, rogersDilogarithm (B (N + k)))
      atTop (𝓝 ((p : ℝ) * rogersDilogarithm (1 - θ ^ q))) := by
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      tendsto_finset_range_sum p (fun k N ↦ rogersDilogarithm (B (N + k)))
        (fun _ ↦ rogersDilogarithm (1 - θ ^ q)) fun k _ ↦ hB_lim k
  simpa only [zero_add, A, B] using tendsto_const_nhds.sub (hsumA.add hsumB)

/-- Series-sum form of the Hoorfar--Qi identity. -/
theorem tsum_rogersDilogarithm_hoorfar_qi (p q : ℕ) {θ β : ℝ}
    (hθ0 : 0 < θ) (hθ1 : θ < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    ∑' n : ℕ, rogersDilogarithm
        (β * (1 - θ ^ p) * (1 - θ ^ q) * θ ^ n /
          ((1 - β * θ ^ (n + p)) * (1 - β * θ ^ (n + q)))) =
      ∑ n ∈ Finset.range q,
          rogersDilogarithm (β * (1 - θ ^ p) * θ ^ n / (1 - β * θ ^ (n + p))) +
        ∑ n ∈ Finset.range p,
          rogersDilogarithm ((1 - θ ^ q) / (1 - β * θ ^ (n + q))) -
        (p : ℝ) * rogersDilogarithm (1 - θ ^ q) :=
  (hasSum_rogersDilogarithm_hoorfar_qi p q hθ0 hθ1 hβ0 hβ1).tsum_eq

end SeriesIdentities

/-! ### Non-Vacuity and Domain-Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity and ordering chain on classical evaluations:
$0 < \mathcal{L}(\varphi^{-2}) < \mathcal{L}(1/2) < \mathcal{L}(\varphi^{-1}) < \mathcal{L}(1)$. -/
theorem rogersDilogarithm_special_chain :
    0 < rogersDilogarithm (Real.goldenRatio ^ 2)⁻¹ ∧
      rogersDilogarithm (Real.goldenRatio ^ 2)⁻¹ < rogersDilogarithm (1 / 2) ∧
      rogersDilogarithm (1 / 2) < rogersDilogarithm Real.goldenRatio⁻¹ ∧
      rogersDilogarithm Real.goldenRatio⁻¹ < rogersDilogarithm 1 := by
  rw [rogersDilogarithm_inv_goldenRatio_sq, rogersDilogarithm_one_half,
    rogersDilogarithm_inv_goldenRatio, rogersDilogarithm_one]
  have hpi : 0 < Real.pi ^ 2 := sq_pos_of_pos Real.pi_pos
  refine ⟨by positivity, by linarith, by linarith, by linarith⟩

/-- Domain sharpness of monotonicity: outside $[0, 1]$, power-series totalization yields
$\mathcal{L}(2) = 0 < \pi^2 / 6 = \mathcal{L}(1)$. -/
theorem not_strictMono_rogersDilogarithm_beyond_one :
    rogersDilogarithm 2 < rogersDilogarithm 1 := by
  have hnot : ¬ Summable (fun n : ℕ ↦ (2 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2)) := by
    intro hs
    have ht := hs.tendsto_atTop_zero
    have hbound : ∀ m : ℕ, ((m + 4 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (m + 4) := by
      intro m
      induction m with
      | zero => norm_num
      | succ k ih =>
        have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
        have hpoly : ((k + 1 + 4 : ℕ) : ℝ) ^ 2 ≤ 2 * ((k + 4 : ℕ) : ℝ) ^ 2 := by
          push_cast
          nlinarith
        have hpow : (2 : ℝ) ^ (k + 1 + 4) = 2 * (2 : ℝ) ^ (k + 4) := by ring
        push_cast at ih hpoly ⊢
        linarith
    have hge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ (2 : ℝ) ^ (n + 1) / ((n + 1 : ℝ) ^ 2) := by
      refine eventually_atTop.mpr ⟨3, fun n hn ↦ ?_⟩
      rw [one_le_div (by positivity)]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      have h31 : m + 3 + 1 = m + 4 := by omega
      have h31r : ((m + 3 : ℕ) : ℝ) + 1 = ((m + 4 : ℕ) : ℝ) := by push_cast; ring
      rw [h31, h31r]
      exact hbound m
    have hge_lim := ge_of_tendsto ht hge
    linarith
  have hli : MultipleZeta.polylog 2 2 = 0 := by
    rw [MultipleZeta.polylog_def]
    exact tsum_eq_zero_of_not_summable hnot
  have hval : rogersDilogarithm 2 = 0 := by
    rw [rogersDilogarithm_def, hli, show (1 - 2 : ℝ) = -1 by norm_num, Real.log_neg_eq_log,
      Real.log_one]
    simp
  rw [hval, rogersDilogarithm_one]
  positivity

end Witnesses

end Real
