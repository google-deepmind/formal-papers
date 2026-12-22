module

public import PaperLib.Geometry.IsotropicConvex.Isotropic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.MeasureTheory.Measure.Lebesgue.BrunnMinkowski.Section

/-!
# Grünbaum's Centroid Halfspace Volume Theorem

Grünbaum's (1960) centroid halfspace volume theorem states that for any compact convex body
`K ⊆ E` with positive volume in a finite-dimensional real inner product space `E` of dimension
`d ≥ 1` and any nonzero vector `v ∈ E`, the closed halfspace through the barycenter `b(K)` in
direction `v` captures at least `(d / (d + 1)) ^ d` of the volume of `K` (and consequently at
least `1 / e` of the volume, while its complement captures at most `1 - 1 / e`).

The proof follows the 1D truncated-cone comparison method:
1. Establish the elementary inequality `(Real.exp 1)⁻¹ < (d / (d + 1 : ℝ)) ^ d` for all `d ≥ 1`.
2. Prove the 1D integral theorem for a nonnegative compactly supported `1/k`-concave function
   `f : ℝ → ℝ` (`k ≥ 1`) with `∫ f > 0` and `∫ t * f t = 0`:
   `((k + 1) / (k + 2)) ^ (k + 1) * ∫ f ≤ ∫ t in Ici 0, f t`.
3. Handle the one-dimensional case `d = 1` directly using the interval representation of `K`.
4. For `d ≥ 2`, translate `K` so that `Convex.barycenter K = 0`, slice along the unit direction
   `e = ‖v‖⁻¹ • v` via Cavalieri's principle (`TauCeti.MeasureTheory.Measure.Lebesgue`) and Brunn's
   concavity principle (`Convex.concaveOn_volume_real_hyperplaneSection_rpow`), and apply the 1D
   theorem to the `(d - 1)`-dimensional hyperplane section volume profile.

## Main declarations

- `Convex.inv_exp_lt_pow_div_add_one`: for every integer `d ≥ 1`,
  `(Real.exp 1)⁻¹ < (d / (d + 1 : ℝ)) ^ d`.
- `Convex.grunbaum_one_dim_concave`: 1D Grünbaum inequality for a nonnegative `1/k`-concave
  function (`k ≥ 1`) supported on a compact interval with zero first moment.
- `Convex.grunbaum_halfspace_volume`: Grünbaum's theorem:
  `(d / (d + 1)) ^ d * volume.real K ≤ volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫}`.
- `Convex.grunbaum_halfspace_volume_nonpos`: symmetric halfspace version with
  `⟪v, x - barycenter K⟫ ≤ 0`.
- `Convex.grunbaum_halfspace_volume_inv_exp`: dimension-free `e⁻¹` lower bound.
- `Convex.grunbaum_halfspace_volume_le`: upper bound
  `volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} ≤ (1 - (Real.exp 1)⁻¹) * volume.real K`.
- `Convex.grunbaum_halfspace_volume_le_one_sub_pow`: sharp upper bound
  `volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} ≤ (1 - (d / (d + 1)) ^ d) * volume.real K`.
- Concrete witnesses: `Convex.grunbaum_witness_Icc`, `Convex.grunbaum_witness_fullSimplex_two`.

## References

* Mikhail Rudomanov, Ivan Fomin, Alexander V. Gasnikov, Fedor S. Stonyakin, *Descending Everest,
  Part I: Oracle Complexity of Convex Optimization under $(L_0,L_1)$-Smoothness*,
  arXiv:2610.21461 (2026) (source licensed under CC BY 4.0).
-/

public section

open Set MeasureTheory
open scoped Pointwise RealInnerProductSpace

namespace Convex

section ExpBound

/-- For every integer `d ≥ 1`, `e⁻¹ < (d / (d + 1)) ^ d`. -/
theorem inv_exp_lt_pow_div_add_one {d : ℕ} (hd : 1 ≤ d) :
    (Real.exp 1)⁻¹ < ((d : ℝ) / ((d : ℝ) + 1)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
  have hlt : 1 + (d : ℝ)⁻¹ < Real.exp ((d : ℝ)⁻¹) := by
    have h := Real.add_one_lt_exp (inv_ne_zero hd_pos.ne')
    linarith
  have h1 : ((d : ℝ) + 1) / (d : ℝ) < Real.exp ((d : ℝ)⁻¹) := by
    rwa [add_div, div_self hd_pos.ne', one_div]
  have hpow : (((d : ℝ) + 1) / (d : ℝ)) ^ d < (Real.exp ((d : ℝ)⁻¹)) ^ d :=
    pow_lt_pow_left₀ h1 (by positivity) (by omega)
  have hexp : (Real.exp ((d : ℝ)⁻¹)) ^ d = Real.exp 1 := by
    rw [← Real.exp_natCast_mul, mul_inv_cancel₀ hd_pos.ne']
  rw [hexp] at hpow
  have hinv := inv_strictAnti₀ (by positivity : (0 : ℝ) < (((d : ℝ) + 1) / (d : ℝ)) ^ d) hpow
  rwa [← inv_pow, inv_div] at hinv

end ExpBound

section OneDimTruncatedCone

/-- Additivity of Lebesgue integrals over adjacent closed intervals `[u, w]`, `[w, v]`. -/
private lemma setIntegral_Icc_add_Icc {f : ℝ → ℝ} {u w v : ℝ} (huw : u ≤ w) (hwv : w ≤ v)
    (hf1 : IntegrableOn f (Icc u w)) (hf2 : IntegrableOn f (Icc w v)) :
    (∫ t in Icc u w, f t) + (∫ t in Icc w v, f t) = ∫ t in Icc u v, f t := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le huw, ← intervalIntegral.integral_of_le hwv,
    ← intervalIntegral.integral_of_le (huw.trans hwv)]
  exact intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_iff_integrableOn_Ioc_of_le huw |>.mpr (hf1.mono_set Ioc_subset_Icc_self))
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hwv |>.mpr (hf2.mono_set Ioc_subset_Icc_self))

/-- Splitting a Lebesgue integral over `ℝ` at `0` into `Iic 0` and `Ici 0`. -/
private lemma integral_eq_add_Iic_Ici {f : ℝ → ℝ} (hf : Integrable f) :
    ∫ t, f t = (∫ t in Iic (0 : ℝ), f t) + ∫ t in Ici (0 : ℝ), f t := by
  rw [integral_Ici_eq_integral_Ioi, ← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
    hf.integrableOn hf.integrableOn, Iic_union_Ioi, setIntegral_univ]

/-- Evaluation of `∫ t in Icc u v, (c * (1 - t / r)) ^ k` by the fundamental theorem of calculus. -/
private lemma integral_cone_pow {k : ℕ} {c r u v : ℝ} (hr : 0 < r) (huv : u ≤ v) :
    ∫ t in Icc u v, (c * (1 - t / r)) ^ k =
      c ^ k * r / ((k : ℝ) + 1) * ((1 - u / r) ^ (k + 1) - (1 - v / r) ^ (k + 1)) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
  let F : ℝ → ℝ := fun t ↦ -(c ^ k * r / ((k : ℝ) + 1)) * (1 - t / r) ^ (k + 1)
  have hderiv : ∀ t ∈ uIcc u v, HasDerivAt F ((c * (1 - t / r)) ^ k) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s / r) (-(1 / r)) t := by
      have ha : HasDerivAt (fun s : ℝ ↦ s / r) (1 / r) t := (hasDerivAt_id t).div_const r
      have hb := (hasDerivAt_const t (1 : ℝ)).sub ha
      convert hb using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (1 - s / r) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (1 - t / r) ^ k * (-(1 / r))) t := by
      have hp := h1.pow (k + 1)
      convert hp using 1
      simp
    have h3 := h2.const_mul (-(c ^ k * r / ((k : ℝ) + 1)))
    convert h3 using 1
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [mul_pow]
    field_simp [hr.ne', hk1]
  have hcont : Continuous (fun t : ℝ ↦ (c * (1 - t / r)) ^ k) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable u v)]
  simp only [F]
  ring

/-- Evaluation of `∫ t in Icc u v, t * (c * (1 - t / r)) ^ k` via `t = r - r * (1 - t / r)`. -/
private lemma integral_mul_cone_pow {k : ℕ} {c r u v : ℝ} (hr : 0 < r) (huv : u ≤ v) :
    ∫ t in Icc u v, t * (c * (1 - t / r)) ^ k =
      c ^ k * r ^ 2 *
        (((1 - u / r) ^ (k + 1) - (1 - v / r) ^ (k + 1)) / ((k : ℝ) + 1) -
          ((1 - u / r) ^ (k + 2) - (1 - v / r) ^ (k + 2)) / ((k : ℝ) + 2)) := by
  have hcont1 : Continuous (fun t : ℝ ↦ (c * (1 - t / r)) ^ k) :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  have hcont2 : Continuous (fun t : ℝ ↦ (1 - t / r) ^ (k + 1)) :=
    (continuous_const.sub (continuous_id.div_const r)).pow (k + 1)
  have heq : ∀ t : ℝ, t * (c * (1 - t / r)) ^ k =
      r * (c * (1 - t / r)) ^ k - c ^ k * r * (1 - t / r) ^ (k + 1) := fun t ↦ by
    have htr : t = r - r * (1 - t / r) := by field_simp [hr.ne']; ring
    rw [mul_pow, pow_succ]
    nth_rw 1 [htr]
    ring
  simp_rw [heq]
  rw [integral_sub ((hcont1.const_mul r).continuousOn.integrableOn_Icc)
        ((hcont2.const_mul (c ^ k * r)).continuousOn.integrableOn_Icc),
      integral_const_mul, integral_const_mul, integral_cone_pow hr huv]
  have h2 : ∫ t in Icc u v, (1 - t / r) ^ (k + 1) =
      r / ((k : ℝ) + 2) * ((1 - u / r) ^ (k + 2) - (1 - v / r) ^ (k + 2)) := by
    have h := integral_cone_pow (k := k + 1) (c := (1 : ℝ)) hr huv
    simpa [one_mul, one_pow, Nat.cast_add, Nat.cast_one, add_assoc, (by norm_num : (1 : ℝ) + 1 = 2)]
      using h
  rw [h2]
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hk1, hk2]

/-- Convex combination producing `0` from `u < 0 < v`: for any concave function `φ` on `[a, b]`
with `u ∈ (a, 0)` and `v ∈ (0, b)`, `v * φ u + (-u) * φ v ≤ (v - u) * φ 0`. -/
private lemma concaveOn_zero_mul_le {a b u v : ℝ} {φ : ℝ → ℝ}
    (hφ : ConcaveOn ℝ (Icc a b) φ) (hu : u ∈ Ioo a 0) (hv : v ∈ Ioo 0 b) :
    v * φ u + (-u) * φ v ≤ (v - u) * φ 0 := by
  have huv : 0 < v - u := by linarith [hu.2, hv.1]
  have hα : 0 ≤ v / (v - u) := div_nonneg hv.1.le huv.le
  have hβ : 0 ≤ (-u) / (v - u) := div_nonneg (by linarith [hu.2]) huv.le
  have hsum : v / (v - u) + (-u) / (v - u) = 1 := by
    rw [← add_div, ← sub_eq_add_neg, div_self huv.ne']
  have hcomb : (v / (v - u)) • u + ((-u) / (v - u)) • v = 0 := by
    simp only [smul_eq_mul]
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div]
    have : v * u + -u * v = 0 := by ring
    rw [this, zero_div]
  have hu_mem : u ∈ Icc a b := ⟨hu.1.le, by linarith [hu.2, hv.1, hv.2]⟩
  have hv_mem : v ∈ Icc a b := ⟨by linarith [hu.1, hu.2, hv.1], hv.2.le⟩
  have hc := hφ.2 hu_mem hv_mem hα hβ hsum
  rw [hcomb] at hc
  simp only [smul_eq_mul] at hc
  have hmul := mul_le_mul_of_nonneg_left hc huv.le
  have hlhs : (v - u) * (v / (v - u) * φ u + -u / (v - u) * φ v) = v * φ u + (-u) * φ v := by
    field_simp [huv.ne']
  linarith

/-- Moment-comparison helper: if `∫ t in s, (hT t - f t) = 0` and `0 ≤ᵐ (t - c) * (hT t - f t)` on
`s`, then `∫ t in s, t * f t ≤ ∫ t in s, t * hT t`. -/
private lemma setIntegral_mul_le_of_eq_integral_of_ae_sign {s : Set ℝ} {f hT : ℝ → ℝ} {c : ℝ}
    (hf : IntegrableOn f s) (hhT : IntegrableOn hT s)
    (htf : IntegrableOn (fun t ↦ t * f t) s) (hthT : IntegrableOn (fun t ↦ t * hT t) s)
    (heq : ∫ t in s, (hT t - f t) = 0)
    (hnn : ∀ᵐ t ∂volume.restrict s, 0 ≤ (t - c) * (hT t - f t)) :
    ∫ t in s, t * f t ≤ ∫ t in s, t * hT t := by
  have hge : 0 ≤ ∫ t in s, (t - c) * (hT t - f t) := integral_nonneg_of_ae hnn
  have h1 : IntegrableOn (fun t ↦ t * hT t - t * f t) s := hthT.sub htf
  have h2 : IntegrableOn (fun t ↦ c * (hT t - f t)) s := (hhT.sub hf).const_mul c
  have hrew : (fun t ↦ (t - c) * (hT t - f t)) = fun t ↦ (t * hT t - t * f t) - c * (hT t - f t) :=
    funext fun t ↦ by ring
  rw [hrew, integral_sub h1 h2, integral_sub hthT htf, integral_const_mul, heq, mul_zero,
    sub_zero] at hge
  linarith

/-- For a nonnegative integrable function supported on `[a, b]` with positive integral and zero
first moment, we have `a < 0 < b` and strictly positive mass on both `(a, 0)` and `(0, b)`. -/
private lemma grunbaum_1d_support_signs {a b : ℝ} {f : ℝ → ℝ}
    (hf_nn : ∀ t, 0 ≤ f t) (hf_supp : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_int : Integrable f) (htf_int : Integrable (fun t ↦ t * f t))
    (hf_pos : 0 < ∫ t, f t) (hf_mean : ∫ t, t * f t = 0) :
    a < 0 ∧ 0 < b ∧ 0 < ∫ t in Ioo a 0, f t ∧ 0 < ∫ t in Ioo 0 b, f t := by
  have hint_eq_Icc : ∫ t, f t = ∫ t in Icc a b, f t := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext t; by_cases ht : t ∈ Icc a b <;> simp [ht, hf_supp t]
  have hint_eq_Ioo : ∫ t, f t = ∫ t in Ioo a b, f t := by
    rw [hint_eq_Icc, integral_Icc_eq_integral_Ioo]
  have hmean_eq_Ioo : ∫ t in Ioo a b, t * f t = 0 := by
    rw [← integral_Icc_eq_integral_Ioo, ← hf_mean, ← integral_indicator measurableSet_Icc]
    congr 1; ext t; by_cases ht : t ∈ Icc a b <;> simp [ht, hf_supp t]
  have hneg_int : Integrable (fun t ↦ (-t) * f t) :=
    htf_int.neg.congr (ae_of_all _ fun t ↦ by simp [Pi.neg_apply, neg_mul])
  have ha_neg : a < 0 := by
    by_contra ha0; push Not at ha0
    have hpos : 0 < ∫ t in Ioo a b, t * f t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg (ha0.trans ht.1.le) (hf_nn t)) htf_int.integrableOn]
      have hsupp_f := (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ hf_nn) hf_int.integrableOn).mp (hint_eq_Ioo ▸ hf_pos)
      exact lt_of_lt_of_le hsupp_f (measure_mono fun t ⟨hft, ht⟩ ↦
        ⟨mul_ne_zero (lt_of_le_of_lt ha0 ht.1).ne' hft, ht⟩)
    linarith
  have hb_pos : 0 < b := by
    by_contra hb0; push Not at hb0
    have hpos : 0 < ∫ t in Ioo a b, (-t) * f t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg (by linarith [ht.2]) (hf_nn t)) hneg_int.integrableOn]
      have hsupp_f := (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ hf_nn) hf_int.integrableOn).mp (hint_eq_Ioo ▸ hf_pos)
      exact lt_of_lt_of_le hsupp_f (measure_mono fun t ⟨hft, ht⟩ ↦
        ⟨mul_ne_zero (by linarith [ht.2]) hft, ht⟩)
    have hzero : ∫ t in Ioo a b, (-t) * f t = -(∫ t in Ioo a b, t * f t) := by
      rw [← integral_neg]; congr 1; ext t; ring
    linarith
  have hsplit_f : (∫ t in Ioo a 0, f t) + ∫ t in Ioo 0 b, f t = ∫ t in Ioo a b, f t := by
    rw [← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    exact setIntegral_Icc_add_Icc ha_neg.le hb_pos.le hf_int.integrableOn hf_int.integrableOn
  have hsplit_tf :
      (∫ t in Ioo a 0, t * f t) + ∫ t in Ioo 0 b, t * f t = ∫ t in Ioo a b, t * f t := by
    rw [← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo,
      ← integral_Icc_eq_integral_Ioo]
    exact setIntegral_Icc_add_Icc ha_neg.le hb_pos.le htf_int.integrableOn htf_int.integrableOn
  have hIpos : 0 < ∫ t in Ioo 0 b, f t := by
    by_contra hle; push Not at hle
    have hzero_pos : ∫ t in Ioo 0 b, f t = 0 :=
      le_antisymm hle (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hf_nn t)
    have hae_pos : ∀ᵐ t ∂volume.restrict (Ioo 0 b), f t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.integrableOn).mp hzero_pos
    have htf_pos_zero : ∫ t in Ioo 0 b, t * f t = 0 :=
      integral_eq_zero_of_ae (hae_pos.mono fun t ht ↦ by simp [ht])
    have hneg_pos : 0 < ∫ t in Ioo a 0, f t := by linarith [hint_eq_Ioo]
    have hneg_tf : 0 < ∫ t in Ioo a 0, (-t) * f t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg (by linarith [ht.2]) (hf_nn t)) hneg_int.integrableOn]
      have hsupp := (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ hf_nn) hf_int.integrableOn).mp hneg_pos
      exact lt_of_lt_of_le hsupp (measure_mono fun t ⟨hft, ht⟩ ↦
        ⟨mul_ne_zero (by linarith [ht.2]) hft, ht⟩)
    have h1 : ∫ t in Ioo a 0, (-t) * f t = -(∫ t in Ioo a 0, t * f t) := by
      rw [← integral_neg]; congr 1; ext t; ring
    linarith
  have hIneg : 0 < ∫ t in Ioo a 0, f t := by
    by_contra hle; push Not at hle
    have hzero_neg : ∫ t in Ioo a 0, f t = 0 :=
      le_antisymm hle (setIntegral_nonneg measurableSet_Ioo fun t _ ↦ hf_nn t)
    have hae_neg : ∀ᵐ t ∂volume.restrict (Ioo a 0), f t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hf_nn) hf_int.integrableOn).mp hzero_neg
    have htf_neg_zero : ∫ t in Ioo a 0, t * f t = 0 :=
      integral_eq_zero_of_ae (hae_neg.mono fun t ht ↦ by simp [ht])
    have hpos_tf : 0 < ∫ t in Ioo 0 b, t * f t := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦
          mul_nonneg ht.1.le (hf_nn t)) htf_int.integrableOn]
      have hsupp := (setIntegral_pos_iff_support_of_nonneg_ae
        (ae_of_all _ hf_nn) hf_int.integrableOn).mp hIpos
      exact lt_of_lt_of_le hsupp (measure_mono fun t ⟨hft, ht⟩ ↦
        ⟨mul_ne_zero ht.1.ne' hft, ht⟩)
    linarith
  exact ⟨ha_neg, hb_pos, hIneg, hIpos⟩

/-- Degenerate branch of the single-crossing comparison where `g ≤ L` throughout `(0, b)`. -/
private lemma grunbaum_1d_crossing_le_branch {k : ℕ} (hk : 1 ≤ k) {a b a' r : ℝ}
    (ha_neg : a < 0) (hb_pos : 0 < b) (ha'_neg : a' < 0) (hr_pos : 0 < r)
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_int : Integrable f)
    (hg_conc : ConcaveOn ℝ (Icc a b) (fun t ↦ (f t) ^ ((k : ℝ)⁻¹)))
    (hg0_pos : 0 < (f 0) ^ ((k : ℝ)⁻¹))
    (h_pos_int : ∫ t in Icc 0 r, ((f 0) ^ ((k : ℝ)⁻¹) * (1 - t / r)) ^ k = ∫ t in Icc 0 b, f t)
    (hcase : ∀ t ∈ Ioo 0 b, (f t) ^ ((k : ℝ)⁻¹) ≤ (f 0) ^ ((k : ℝ)⁻¹) * (1 - t / r)) :
    let L : ℝ → ℝ := fun t ↦ (f 0) ^ ((k : ℝ)⁻¹) * (1 - t / r)
    let h : ℝ → ℝ := fun t ↦ (L t) ^ k
    let hT : ℝ → ℝ := (Icc a' r).indicator h
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ r ∧
      (∀ t ∈ Ioo a 0, f t ≤ h t) ∧
      (∀ t ∈ Ioo 0 t₁, h t ≤ f t) ∧
      (∀ t ∈ Ioo t₁ b, f t ≤ hT t) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun t ↦ (f t) ^ ((k : ℝ)⁻¹)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ Real.rpow_nonneg (hf_nn t) _
  have hg_pow : ∀ t, g t ^ k = f t := fun t ↦ by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn t), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have hf_cont_Ioo : ContinuousOn f (Ioo a b) := by
    have hcont_g : ContinuousOn g (Ioo a b) := by
      have h := hg_conc.continuousOn_interior; rwa [interior_Icc] at h
    exact (hcont_g.pow k).congr fun t _ ↦ (hg_pow t).symm
  let L : ℝ → ℝ := fun t ↦ g 0 * (1 - t / r)
  let h : ℝ → ℝ := fun t ↦ (L t) ^ k
  let hT : ℝ → ℝ := (Icc a' r).indicator h
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  let d : ℝ → ℝ := fun t ↦ g t - L t
  have hd0 : d 0 = 0 := by simp [d, L]
  have hd_conc : ConcaveOn ℝ (Icc a b) d := by
    refine ⟨convex_Icc a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
    have h1 : α * g x + β * g y ≤ g (α * x + β * y) := by
      simpa [smul_eq_mul, g] using hg_conc.2 hx hy hα hβ hαβ
    have hL : α * L x + β * L y = L (α * x + β * y) := by
      dsimp only [L]
      calc α * (g 0 * (1 - x / r)) + β * (g 0 * (1 - y / r))
          = g 0 * ((α + β) - (α * x + β * y) / r) := by ring
        _ = g 0 * (1 - (α * x + β * y) / r) := by rw [hαβ]
    simp only [d, smul_eq_mul]; linarith
  have hbr : b ≤ r := by
    by_contra hlt; push Not at hlt
    have hle := hcase ((r + b) / 2) ⟨by linarith, by linarith⟩
    have hLneg : L ((r + b) / 2) < 0 := by
      dsimp only [L]
      have : 1 < (r + b) / 2 / r := by rw [one_lt_div hr_pos]; linarith
      nlinarith
    linarith [hg_nn ((r + b) / 2)]
  have hfh : ∀ t ∈ Ioo 0 b, f t ≤ h t := fun t ht ↦ by
    rw [← hg_pow t]; exact pow_le_pow_left₀ (hg_nn t) (hcase t ht) k
  have hsub_int : ∫ t in Icc 0 b, h t ≤ ∫ t in Icc 0 r, h t :=
    setIntegral_mono_set hh_cont.continuousOn.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦
        pow_nonneg (mul_nonneg hg0_pos.le (sub_nonneg.mpr ((div_le_one hr_pos).mpr ht.2))) k)
      (ae_of_all _ fun t ht ↦ ⟨ht.1, ht.2.trans hbr⟩)
  have hfh_int : ∫ t in Icc 0 b, f t ≤ ∫ t in Icc 0 b, h t := by
    rw [integral_Icc_eq_integral_Ioo, integral_Icc_eq_integral_Ioo]
    exact setIntegral_mono_on hf_int.integrableOn
      (hh_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
      measurableSet_Ioo hfh
  have heq_br : ∫ t in Icc 0 b, h t = ∫ t in Icc 0 r, h t :=
    le_antisymm hsub_int (h_pos_int.symm ▸ hfh_int)
  have hfeq_pos : ∀ t ∈ Ioo 0 b, f t = h t := by
    have hdiff_int : ∫ t in Ioo 0 b, (h t - f t) = 0 := by
      rw [integral_sub (hh_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
        hf_int.integrableOn, ← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo]
      linarith [heq_br, h_pos_int]
    have hae : ∀ᵐ t ∂volume.restrict (Ioo 0 b), h t - f t = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ sub_nonneg.mpr (hfh t ht))
        ((hh_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).sub
          hf_int.integrableOn)).mp hdiff_int
    intro t ht; by_contra hne
    have hgt : 0 < h t - f t :=
      lt_of_le_of_ne (sub_nonneg.mpr (hfh t ht)) (Ne.symm (sub_ne_zero.mpr (Ne.symm hne)))
    have hcont_sub : ContinuousOn (fun s ↦ h s - f s) (Ioo 0 b) :=
      hh_cont.continuousOn.sub (hf_cont_Ioo.mono (Ioo_subset_Ioo ha_neg.le le_rfl))
    have hU : IsOpen ({s ∈ Ioo 0 b | 0 < h s - f s}) :=
      hcont_sub.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
    have hUpos : 0 < volume {s ∈ Ioo 0 b | 0 < h s - f s} :=
      hU.measure_pos volume ⟨t, ht, hgt⟩
    have hzero_set : volume {s ∈ Ioo 0 b | 0 < h s - f s} = 0 := by
      rw [ae_restrict_iff' measurableSet_Ioo] at hae
      refine measure_mono_null (fun s hs ↦ ?_) hae
      simp only [mem_compl_iff, mem_ofPred_eq, not_imp]
      exact ⟨hs.1, hs.2.ne'⟩
    exact hUpos.ne' hzero_set
  have hg_neg : ∀ t ∈ Ioo a 0, f t ≤ h t := by
    intro t ht
    have hs_mem : b / 2 ∈ Ioo 0 b := ⟨half_pos hb_pos, half_lt_self hb_pos⟩
    have hds : d (b / 2) = 0 := by
      have hfeq := hfeq_pos (b / 2) hs_mem
      have hLnn : 0 ≤ L (b / 2) :=
        mul_nonneg hg0_pos.le (sub_nonneg.mpr ((div_le_one hr_pos).mpr (by linarith [hbr])))
      have hgeq : g (b / 2) = L (b / 2) := by
        have := congrArg (fun z : ℝ ↦ z ^ ((k : ℝ)⁻¹)) hfeq
        dsimp only [g, h] at this ⊢
        rw [← Real.rpow_natCast (L (b / 2)) k, ← Real.rpow_mul hLnn,
          mul_inv_cancel₀ hk_pos.ne', Real.rpow_one] at this
        exact this
      simp [d, hgeq]
    have hc := concaveOn_zero_mul_le hd_conc ht hs_mem
    rw [hd0, hds, mul_zero, add_zero, mul_zero] at hc
    have hdt : d t ≤ 0 := nonpos_of_mul_nonpos_right hc (half_pos hb_pos)
    rw [← hg_pow t]
    exact pow_le_pow_left₀ (hg_nn t) (sub_nonpos.mp hdt) k
  refine ⟨0, le_rfl, hr_pos.le, hg_neg, fun t ht ↦ absurd (ht.1.trans ht.2) (lt_irrefl 0),
    fun t ht ↦ ?_⟩
  have ht_mem : t ∈ Icc a' r := ⟨ha'_neg.le.trans ht.1.le, ht.2.le.trans hbr⟩
  dsimp only [hT]
  rw [hfeq_pos t ht, indicator_of_mem ht_mem]

/-- Single-crossing comparison between a `1/k`-concave density `f` and its matching truncated cone
`hT = (Icc a' r).indicator (fun t ↦ (g 0 * (1 - t / r)) ^ k)`. -/
private lemma grunbaum_1d_crossing {k : ℕ} (hk : 1 ≤ k) {a b a' r : ℝ}
    (ha_neg : a < 0) (hb_pos : 0 < b) (ha'_neg : a' < 0) (hr_pos : 0 < r)
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_int : Integrable f)
    (hg_conc : ConcaveOn ℝ (Icc a b) (fun t ↦ (f t) ^ ((k : ℝ)⁻¹)))
    (hg0_pos : 0 < (f 0) ^ ((k : ℝ)⁻¹))
    (h_pos_int : ∫ t in Icc 0 r, ((f 0) ^ ((k : ℝ)⁻¹) * (1 - t / r)) ^ k = ∫ t in Icc 0 b, f t) :
    let L : ℝ → ℝ := fun t ↦ (f 0) ^ ((k : ℝ)⁻¹) * (1 - t / r)
    let h : ℝ → ℝ := fun t ↦ (L t) ^ k
    let hT : ℝ → ℝ := (Icc a' r).indicator h
    ∃ t₁ : ℝ, 0 ≤ t₁ ∧ t₁ ≤ r ∧
      (∀ t ∈ Ioo a 0, f t ≤ h t) ∧
      (∀ t ∈ Ioo 0 t₁, h t ≤ f t) ∧
      (∀ t ∈ Ioo t₁ b, f t ≤ hT t) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hk_ne : k ≠ 0 := by omega
  let g : ℝ → ℝ := fun t ↦ (f t) ^ ((k : ℝ)⁻¹)
  have hg_nn : ∀ t, 0 ≤ g t := fun t ↦ Real.rpow_nonneg (hf_nn t) _
  have hg_pow : ∀ t, g t ^ k = f t := fun t ↦ by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn t), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have hf_cont_Ioo : ContinuousOn f (Ioo a b) := by
    have hcont_g : ContinuousOn g (Ioo a b) := by
      have h := hg_conc.continuousOn_interior; rwa [interior_Icc] at h
    exact (hcont_g.pow k).congr fun t _ ↦ (hg_pow t).symm
  let L : ℝ → ℝ := fun t ↦ g 0 * (1 - t / r)
  let h : ℝ → ℝ := fun t ↦ (L t) ^ k
  let hT : ℝ → ℝ := (Icc a' r).indicator h
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  let d : ℝ → ℝ := fun t ↦ g t - L t
  have hd0 : d 0 = 0 := by simp [d, L]
  have hd_conc : ConcaveOn ℝ (Icc a b) d := by
    refine ⟨convex_Icc a b, fun x hx y hy α β hα hβ hαβ ↦ ?_⟩
    have h1 : α * g x + β * g y ≤ g (α * x + β * y) := by
      simpa [smul_eq_mul, g] using hg_conc.2 hx hy hα hβ hαβ
    have hL : α * L x + β * L y = L (α * x + β * y) := by
      dsimp only [L]
      calc α * (g 0 * (1 - x / r)) + β * (g 0 * (1 - y / r))
          = g 0 * ((α + β) - (α * x + β * y) / r) := by ring
        _ = g 0 * (1 - (α * x + β * y) / r) := by rw [hαβ]
    simp only [d, smul_eq_mul]; linarith
  have h0_mem : (0 : ℝ) ∈ Icc a b := ⟨ha_neg.le, hb_pos.le⟩
  by_cases hcase : ∀ t ∈ Ioo 0 b, g t ≤ L t
  · exact grunbaum_1d_crossing_le_branch hk ha_neg hb_pos ha'_neg hr_pos hf_nn hf_int hg_conc
      hg0_pos h_pos_int hcase
  · push Not at hcase
    obtain ⟨t₀, ht₀, hdt₀⟩ := hcase
    have hdt₀_pos : 0 < d t₀ := sub_pos.mpr hdt₀
    have hneg_le : ∀ t ∈ Ioo a 0, f t ≤ h t := by
      intro t ht
      have hc := concaveOn_zero_mul_le hd_conc ht ht₀
      rw [hd0, mul_zero] at hc
      have hdt : d t ≤ 0 := by
        have : 0 < (-t) * d t₀ := mul_pos (by linarith [ht.2]) hdt₀_pos
        nlinarith [ht₀.1]
      rw [← hg_pow t]
      exact pow_le_pow_left₀ (hg_nn t) (sub_nonpos.mp hdt) k
    set S : Set ℝ := {t ∈ Ioo 0 b | 0 ≤ d t}
    have hS_ne : S.Nonempty := ⟨t₀, ht₀, hdt₀_pos.le⟩
    have hS_bdd : BddAbove S := ⟨b, fun _ ht ↦ ht.1.2.le⟩
    set t₁ : ℝ := sSup S
    have ht₁_pos : 0 < t₁ := lt_of_lt_of_le ht₀.1 (le_csSup hS_bdd ⟨ht₀, hdt₀_pos.le⟩)
    have ht₁_le_b : t₁ ≤ b := csSup_le hS_ne fun _ ht ↦ ht.1.2.le
    have hpos_ge : ∀ t ∈ Ioo 0 t₁, 0 ≤ d t := by
      intro t ht
      obtain ⟨s, hsS, hts⟩ := exists_lt_of_lt_csSup hS_ne ht.2
      have hs_pos : 0 < s := hsS.1.1
      have hα : 0 ≤ 1 - t / s := sub_nonneg.mpr ((div_le_one hs_pos).mpr hts.le)
      have hβ : 0 ≤ t / s := div_nonneg ht.1.le hs_pos.le
      have hsum : (1 - t / s) + t / s = 1 := sub_add_cancel _ _
      have hcomb : (1 - t / s) • (0 : ℝ) + (t / s) • s = t := by
        simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [hs_pos.ne']
      have hc := hd_conc.2 h0_mem ⟨ha_neg.le.trans hs_pos.le, hsS.1.2.le⟩ hα hβ hsum
      rw [hcomb, hd0] at hc
      simp only [smul_eq_mul, mul_zero, zero_add] at hc
      exact (mul_nonneg hβ hsS.2).trans hc
    have ht₁_le_r : t₁ ≤ r := by
      by_contra hlt; push Not at hlt
      have hle_on_r : ∀ t ∈ Ioo 0 r, h t ≤ f t := fun t ht ↦ by
        have hLnn : 0 ≤ L t :=
          mul_nonneg hg0_pos.le (sub_nonneg.mpr ((div_le_one hr_pos).mpr ht.2.le))
        rw [← hg_pow t]
        exact pow_le_pow_left₀ hLnn (sub_nonneg.mp (hpos_ge t ⟨ht.1, ht.2.trans hlt⟩)) k
      have hrb : r ≤ b := hlt.le.trans ht₁_le_b
      have hint_rb : (∫ t in Icc 0 r, f t) + (∫ t in Icc r b, f t) = ∫ t in Icc 0 b, f t :=
        setIntegral_Icc_add_Icc hr_pos.le hrb hf_int.integrableOn hf_int.integrableOn
      have hs_strict : ∃ s ∈ Ioo 0 r, h s < f s := by
        let s := min t₀ (r / 2)
        have hs_mem : s ∈ Ioo 0 r := ⟨lt_min ht₀.1 (half_pos hr_pos),
          (min_le_right _ _).trans_lt (half_lt_self hr_pos)⟩
        have hds_pos : 0 < d s := by
          have hα : 0 ≤ 1 - s / t₀ := sub_nonneg.mpr ((div_le_one ht₀.1).mpr (min_le_left _ _))
          have hβ : 0 < s / t₀ := div_pos hs_mem.1 ht₀.1
          have hsum : (1 - s / t₀) + s / t₀ = 1 := sub_add_cancel _ _
          have hcomb : (1 - s / t₀) • (0 : ℝ) + (s / t₀) • t₀ = s := by
            simp only [smul_eq_mul, mul_zero, zero_add]; field_simp [ht₀.1.ne']
          have hc := hd_conc.2 h0_mem ⟨ha_neg.le.trans ht₀.1.le, ht₀.2.le⟩ hα hβ.le hsum
          rw [hcomb, hd0] at hc
          simp only [smul_eq_mul, mul_zero, zero_add] at hc
          exact lt_of_lt_of_le (mul_pos hβ hdt₀_pos) hc
        have hLs_nn : 0 ≤ L s :=
          mul_nonneg hg0_pos.le (sub_nonneg.mpr ((div_le_one hr_pos).mpr hs_mem.2.le))
        refine ⟨s, hs_mem, ?_⟩
        rw [← hg_pow s]
        exact pow_lt_pow_left₀ (sub_pos.mp hds_pos) hLs_nn hk_ne
      obtain ⟨s, hs_mem, hsf⟩ := hs_strict
      have hcont_sub : ContinuousOn (fun t ↦ f t - h t) (Ioo 0 r) :=
        (hf_cont_Ioo.mono (Ioo_subset_Ioo ha_neg.le hrb)).sub hh_cont.continuousOn
      have hU : IsOpen ({t ∈ Ioo 0 r | 0 < f t - h t}) :=
        hcont_sub.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
      have hstrict : 0 < ∫ t in Ioo 0 r, (f t - h t) := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae
          (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ sub_nonneg.mpr (hle_on_r t ht))
          (hf_int.integrableOn.sub
            (hh_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self))]
        exact lt_of_lt_of_le (hU.measure_pos volume ⟨s, hs_mem, sub_pos.mpr hsf⟩)
          (measure_mono fun t ht ↦ ⟨ht.2.ne', ht.1⟩)
      rw [integral_sub hf_int.integrableOn
        (hh_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
        ← integral_Icc_eq_integral_Ioo, ← integral_Icc_eq_integral_Ioo] at hstrict
      have hrb_nn : 0 ≤ ∫ t in Icc r b, f t :=
        setIntegral_nonneg measurableSet_Icc fun t _ ↦ hf_nn t
      linarith [h_pos_int]
    have h_ge_left : ∀ t ∈ Ioo 0 t₁, h t ≤ f t := fun t ht ↦ by
      have hLnn : 0 ≤ L t :=
        mul_nonneg hg0_pos.le (sub_nonneg.mpr ((div_le_one hr_pos).mpr (ht.2.le.trans ht₁_le_r)))
      rw [← hg_pow t]
      exact pow_le_pow_left₀ hLnn (sub_nonneg.mp (hpos_ge t ht)) k
    have h_le_right : ∀ t ∈ Ioo t₁ b, f t ≤ hT t := fun t ht ↦ by
      have hnotS : t ∉ S := fun hmem ↦ (not_le_of_gt ht.1) (le_csSup hS_bdd hmem)
      have hdt_neg : d t < 0 := by
        by_contra hge; push Not at hge
        exact hnotS ⟨⟨ht₁_pos.trans ht.1, ht.2⟩, hge⟩
      have hg_lt_L : g t < L t := sub_neg.mp hdt_neg
      have hL_pos : 0 < L t := lt_of_le_of_lt (hg_nn t) hg_lt_L
      have ht_lt_r : t < r := by
        dsimp only [L] at hL_pos
        exact (div_lt_one hr_pos).mp (sub_pos.mp (pos_of_mul_pos_right hL_pos hg0_pos.le))
      have ht_mem : t ∈ Icc a' r := ⟨ha'_neg.le.trans (ht₁_pos.trans ht.1).le, ht_lt_r.le⟩
      dsimp only [hT]
      rw [indicator_of_mem ht_mem, ← hg_pow t]
      exact pow_le_pow_left₀ (hg_nn t) hg_lt_L.le k
    exact ⟨t₁, ht₁_pos.le, ht₁_le_r, hneg_le, h_ge_left, h_le_right⟩

/-- First-moment nonnegativity of the matching truncated cone deduced from the single-crossing
comparison on `(-∞, 0]` and `[0, ∞)`. -/
private lemma grunbaum_1d_moment_comparison {k : ℕ} {a b a' r c t₁ Mneg Mpos : ℝ}
    (ha'_neg : a' < 0) (hr_pos : 0 < r) (hc_nn : 0 ≤ c) (ht₁_le_r : t₁ ≤ r)
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_supp : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_int : Integrable f) (htf_int : Integrable (fun t ↦ t * f t))
    (hf_mean : ∫ t, t * f t = 0)
    (hMneg_eq : ∫ t in Icc a 0, f t = Mneg)
    (hIpos_eq : ∫ t in Ici (0 : ℝ), f t = Mpos)
    (h_neg_int : ∫ t in Icc a' 0, (c * (1 - t / r)) ^ k = Mneg)
    (h_pos_int : ∫ t in Icc 0 r, (c * (1 - t / r)) ^ k = Mpos)
    (hneg_le : ∀ t ∈ Ioo a 0, f t ≤ (c * (1 - t / r)) ^ k)
    (hpos_ge : ∀ t ∈ Ioo 0 t₁, (c * (1 - t / r)) ^ k ≤ f t)
    (hpos_le : ∀ t ∈ Ioo t₁ b, f t ≤ (Icc a' r).indicator (fun s ↦ (c * (1 - s / r)) ^ k) t) :
    0 ≤ ∫ t in Icc a' r, t * (c * (1 - t / r)) ^ k := by
  let L : ℝ → ℝ := fun t ↦ c * (1 - t / r)
  let h : ℝ → ℝ := fun t ↦ (L t) ^ k
  let hT : ℝ → ℝ := (Icc a' r).indicator h
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_const.sub (continuous_id.div_const r))).pow k
  have hhT_int : Integrable hT :=
    (integrable_indicator_iff measurableSet_Icc).mpr hh_cont.continuousOn.integrableOn_Icc
  have hthT_int : Integrable (fun t ↦ t * hT t) := by
    have heq : (fun t ↦ t * hT t) = (Icc a' r).indicator (fun t ↦ t * h t) := by
      ext t; by_cases ht : t ∈ Icc a' r <;> simp [hT, ht]
    rw [heq, integrable_indicator_iff measurableSet_Icc]
    exact (continuous_id.mul hh_cont).continuousOn.integrableOn_Icc
  have hdiff_neg_int : ∫ t in Iic (0 : ℝ), (hT t - f t) = 0 := by
    have h1 : ∫ t in Iic (0 : ℝ), hT t = Mneg := by
      rw [← h_neg_int, ← integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ≤ 0
      · by_cases hta : a' ≤ t
        · simp [hT, h, L, ht, hta, ht.trans hr_pos.le]
        · simp [hT, ht, hta]
      · simp [ht]
    have h2 : ∫ t in Iic (0 : ℝ), f t = Mneg := by
      rw [← hMneg_eq, ← integral_indicator measurableSet_Iic,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ≤ 0
      · by_cases hta : a ≤ t
        · simp [ht, hta]
        · simp [ht, hta, hf_supp t fun hm ↦ hta hm.1]
      · simp [ht]
    rw [integral_sub hhT_int.integrableOn hf_int.integrableOn, h1, h2, sub_self]
  have hmom_neg : ∫ t in Iic (0 : ℝ), t * f t ≤ ∫ t in Iic (0 : ℝ), t * hT t := by
    refine setIntegral_mul_le_of_eq_integral_of_ae_sign (c := a')
      hf_int.integrableOn hhT_int.integrableOn htf_int.integrableOn hthT_int.integrableOn
      hdiff_neg_int ?_
    have hae_ne : ∀ᵐ t : ℝ, t ≠ a ∧ t ≠ 0 :=
      (by rw [ae_iff]; simp : ∀ᵐ t : ℝ, t ≠ a).and (by rw [ae_iff]; simp)
    rw [ae_restrict_iff' measurableSet_Iic]
    filter_upwards [hae_ne] with t ⟨hta_ne, ht0_ne⟩ ht0
    have ht_lt_0 : t < 0 := lt_of_le_of_ne ht0 ht0_ne
    by_cases hta' : a' ≤ t
    · have ht_mem : t ∈ Icc a' r := ⟨hta', ht0.trans hr_pos.le⟩
      have hht : hT t = h t := indicator_of_mem ht_mem h
      rw [hht]
      have hfh : f t ≤ h t := by
        by_cases hta : a < t
        · exact hneg_le t ⟨hta, ht_lt_0⟩
        · push Not at hta
          rw [hf_supp t fun hm ↦ hta_ne (le_antisymm hta hm.1)]
          have hLnn : 0 ≤ L t := mul_nonneg hc_nn (by
            have : t / r ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht0 hr_pos.le; linarith)
          exact pow_nonneg hLnn k
      exact mul_nonneg (sub_nonneg.mpr hta') (sub_nonneg.mpr hfh)
    · push Not at hta'
      have ht_not : t ∉ Icc a' r := fun hm ↦ (not_le_of_gt hta') hm.1
      have hht : hT t = 0 := indicator_of_notMem ht_not h
      rw [hht, zero_sub]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hta'.le) (neg_nonpos.mpr (hf_nn t))
  have hdiff_pos_int : ∫ t in Ici (0 : ℝ), (hT t - f t) = 0 := by
    have h1 : ∫ t in Ici (0 : ℝ), hT t = Mpos := by
      rw [← h_pos_int, ← integral_indicator measurableSet_Ici,
        ← integral_indicator measurableSet_Icc]
      congr 1; ext t
      by_cases ht : t ≤ 0
      · by_cases ht0 : 0 ≤ t
        · have ht_eq : t = 0 := le_antisymm ht ht0
          subst ht_eq
          simp [hT, h, L, ha'_neg.le, hr_pos.le]
        · simp [ht0]
      · push Not at ht
        by_cases htr : t ≤ r
        · simp [hT, h, L, ht.le, htr, ha'_neg.le.trans ht.le]
        · simp [hT, ht.le, htr]
    rw [integral_sub hhT_int.integrableOn hf_int.integrableOn, h1, hIpos_eq, sub_self]
  have hmom_pos : ∫ t in Ici (0 : ℝ), t * f t ≤ ∫ t in Ici (0 : ℝ), t * hT t := by
    refine setIntegral_mul_le_of_eq_integral_of_ae_sign (c := t₁)
      hf_int.integrableOn hhT_int.integrableOn htf_int.integrableOn hthT_int.integrableOn
      hdiff_pos_int ?_
    have hae_ne : ∀ᵐ t : ℝ, t ≠ 0 ∧ t ≠ t₁ ∧ t ≠ b :=
      (by rw [ae_iff]; simp : ∀ᵐ t : ℝ, t ≠ (0 : ℝ)).and
        ((by rw [ae_iff]; simp : ∀ᵐ t : ℝ, t ≠ t₁).and (by rw [ae_iff]; simp))
    rw [ae_restrict_iff' measurableSet_Ici]
    filter_upwards [hae_ne] with t ⟨ht0_ne, htt₁_ne, htb_ne⟩ ht0
    have ht_pos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0_ne)
    by_cases htt₁ : t < t₁
    · have ht_mem : t ∈ Icc a' r := ⟨ha'_neg.le.trans ht0, htt₁.le.trans ht₁_le_r⟩
      have hht : hT t = h t := indicator_of_mem ht_mem h
      rw [hht]
      exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr htt₁.le)
        (sub_nonpos.mpr (hpos_ge t ⟨ht_pos, htt₁⟩))
    · push Not at htt₁
      have htt₁_gt : t₁ < t := lt_of_le_of_ne htt₁ (Ne.symm htt₁_ne)
      have hfh : f t ≤ hT t := by
        by_cases htb : t < b
        · exact hpos_le t ⟨htt₁_gt, htb⟩
        · push Not at htb
          rw [hf_supp t fun hm ↦ htb_ne (le_antisymm hm.2 htb)]
          by_cases hmem : t ∈ Icc a' r
          · simp only [hT, indicator_of_mem hmem]
            exact pow_nonneg (mul_nonneg hc_nn
              (sub_nonneg.mpr ((div_le_one hr_pos).mpr hmem.2))) k
          · simp [hT, hmem]
      exact mul_nonneg (sub_nonneg.mpr htt₁_gt.le) (sub_nonneg.mpr hfh)
  have hsplit_f0 := integral_eq_add_Iic_Ici htf_int
  have hsplit_h0 := integral_eq_add_Iic_Ici hthT_int
  have hhT_Icc : ∫ t, t * hT t = ∫ t in Icc a' r, t * h t := by
    rw [← integral_indicator measurableSet_Icc]
    congr 1; ext t; by_cases ht : t ∈ Icc a' r <;> simp [hT, ht]
  linarith [hf_mean]

/-- **1D Grünbaum inequality for `1/k`-concave densities**:
let `k ≥ 1` and let `f : ℝ → ℝ` be nonnegative, vanishing outside `[a, b]`, integrable on `ℝ`,
with `g(t) = (f t) ^ (1 / k : ℝ)` concave on `[a, b]`, `0 < ∫ t, f t`, and `∫ t, t * f t = 0`.
Then `((k + 1 : ℝ) / (k + 2 : ℝ)) ^ (k + 1) * ∫ t, f t ≤ ∫ t in Ici 0, f t`. -/
theorem grunbaum_one_dim_concave {k : ℕ} (hk : 1 ≤ k) {a b : ℝ}
    {f : ℝ → ℝ} (hf_nn : ∀ t, 0 ≤ f t) (hf_supp : ∀ t, t ∉ Icc a b → f t = 0)
    (hf_int : Integrable f)
    (hg_conc : ConcaveOn ℝ (Icc a b) (fun t ↦ (f t) ^ ((k : ℝ)⁻¹)))
    (hf_pos : 0 < ∫ t, f t) (hf_mean : ∫ t, t * f t = 0) :
    (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 1) * ∫ t, f t ≤ ∫ t in Ici (0 : ℝ), f t := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  let g : ℝ → ℝ := fun t ↦ (f t) ^ ((k : ℝ)⁻¹)
  have hg_pow : ∀ t, g t ^ k = f t := fun t ↦ by
    dsimp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf_nn t), inv_mul_cancel₀ hk_pos.ne', Real.rpow_one]
  have htf_int : Integrable (fun t ↦ t * f t) := by
    have h1 : IntegrableOn (fun t ↦ t * f t) (Icc a b) := by
      have hM : ∀ t ∈ Icc a b, ‖t‖ ≤ max |a| |b| := fun t ht ↦ by
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨by linarith [ht.1, neg_abs_le a, le_max_left |a| |b|],
               by linarith [ht.2, le_abs_self b, le_max_right |a| |b|]⟩
      exact hf_int.integrableOn.bdd_mul continuous_id.aestronglyMeasurable
        (ae_restrict_of_forall_mem measurableSet_Icc hM)
    exact (integrableOn_iff_integrable_of_support_subset (s := Icc a b) fun t ht ↦ by
      by_contra hnot; exact ht (by simp [hf_supp t hnot])).mp h1
  obtain ⟨ha_neg, hb_pos, hIneg, hIpos⟩ :=
    grunbaum_1d_support_signs hf_nn hf_supp hf_int htf_int hf_pos hf_mean
  have hg0_pos : 0 < g 0 := by
    have hex_neg : ∃ t ∈ Ioo a 0, 0 < f t := by
      by_contra h; push Not at h
      have h0 : ∫ t in Ioo a 0, f t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ le_antisymm (h t ht) (hf_nn t)
      linarith
    have hex_pos : ∃ t ∈ Ioo 0 b, 0 < f t := by
      by_contra h; push Not at h
      have h0 : ∫ t in Ioo 0 b, f t = 0 :=
        setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ le_antisymm (h t ht) (hf_nn t)
      linarith
    obtain ⟨u, hu, hfu⟩ := hex_neg
    obtain ⟨v, hv, hfv⟩ := hex_pos
    have hconc := concaveOn_zero_mul_le hg_conc hu hv
    have hgu : 0 < g u := Real.rpow_pos_of_pos hfu _
    have hgv : 0 < g v := Real.rpow_pos_of_pos hfv _
    nlinarith [hu.2, hv.1]
  have hf0_pos : 0 < f 0 := by rw [← hg_pow 0]; exact pow_pos hg0_pos k
  set Mpos : ℝ := ∫ t in Icc 0 b, f t with hMpos_def
  set Mneg : ℝ := ∫ t in Icc a 0, f t with hMneg_def
  have hIpos_eq : ∫ t in Ici (0 : ℝ), f t = Mpos := by
    rw [hMpos_def, ← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : 0 ≤ t
    · by_cases htb : t ≤ b
      · simp [ht, htb]
      · simp [ht, htb, hf_supp t fun h ↦ htb h.2]
    · simp [ht]
  have hMpos_pos : 0 < Mpos := by rw [hMpos_def, integral_Icc_eq_integral_Ioo]; exact hIpos
  have hMneg_pos : 0 < Mneg := by rw [hMneg_def, integral_Icc_eq_integral_Ioo]; exact hIneg
  have hMtot : ∫ t, f t = Mneg + Mpos := by
    have hint_eq_Icc : ∫ t, f t = ∫ t in Icc a b, f t := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Icc a b <;> simp [ht, hf_supp t]
    rw [hint_eq_Icc, hMneg_def, hMpos_def]
    exact (setIntegral_Icc_add_Icc ha_neg.le hb_pos.le hf_int.integrableOn hf_int.integrableOn).symm
  set r : ℝ := ((k : ℝ) + 1) * Mpos / f 0
  have hr_pos : 0 < r := by positivity
  let L : ℝ → ℝ := fun t ↦ g 0 * (1 - t / r)
  let h : ℝ → ℝ := fun t ↦ (L t) ^ k
  have h_pos_int : ∫ t in Icc 0 r, h t = Mpos := by
    have hcalc := integral_cone_pow (k := k) (c := g 0) hr_pos hr_pos.le
    change ∫ t in Icc 0 r, (g 0 * (1 - t / r)) ^ k = Mpos
    rw [hcalc, hg_pow 0, zero_div, sub_zero, div_self hr_pos.ne', sub_self,
      one_pow, zero_pow (Nat.succ_ne_zero k), sub_zero, mul_one]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [r]
    field_simp [hf0_pos.ne', hk1]
  set u : ℝ := ((Mneg + Mpos) / Mpos) ^ (((k : ℝ) + 1)⁻¹)
  have hratio_gt_one : 1 < (Mneg + Mpos) / Mpos := by rw [one_lt_div hMpos_pos]; linarith
  have hu_gt_one : 1 < u := Real.one_lt_rpow hratio_gt_one (inv_pos.mpr (by positivity))
  have hu_pow : u ^ (k + 1) = (Mneg + Mpos) / Mpos := by
    dsimp only [u]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), Nat.cast_add, Nat.cast_one,
      inv_mul_cancel₀ (by positivity), Real.rpow_one]
  set a' : ℝ := r * (1 - u)
  have ha'_neg : a' < 0 := mul_neg_of_pos_of_neg hr_pos (by linarith)
  have h1_sub_a' : 1 - a' / r = u := by dsimp only [a']; field_simp [hr_pos.ne']; ring
  have h_neg_int : ∫ t in Icc a' 0, h t = Mneg := by
    have hcalc := integral_cone_pow (k := k) (c := g 0) hr_pos ha'_neg.le
    change ∫ t in Icc a' 0, (g 0 * (1 - t / r)) ^ k = Mneg
    rw [hcalc, hg_pow 0, h1_sub_a', zero_div, sub_zero, one_pow, hu_pow]
    have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
    dsimp only [r]
    field_simp [hf0_pos.ne', hk1, hMpos_pos.ne']
    ring
  obtain ⟨t₁, _, ht₁_le_r, hneg_le, hpos_ge, hpos_le⟩ :=
    grunbaum_1d_crossing hk ha_neg hb_pos ha'_neg hr_pos hf_nn hf_int hg_conc hg0_pos h_pos_int
  have hmom_tot : 0 ≤ ∫ t in Icc a' r, t * (g 0 * (1 - t / r)) ^ k :=
    grunbaum_1d_moment_comparison ha'_neg hr_pos hg0_pos.le ht₁_le_r hf_nn hf_supp hf_int htf_int
      hf_mean hMneg_def.symm hIpos_eq h_neg_int h_pos_int hneg_le hpos_ge hpos_le
  have hmom_eval := integral_mul_cone_pow (k := k) (c := g 0) hr_pos (ha'_neg.le.trans hr_pos.le)
  rw [hmom_eval, hg_pow 0, h1_sub_a', div_self hr_pos.ne', sub_self,
    zero_pow (Nat.succ_ne_zero k), zero_pow (Nat.succ_ne_zero (k + 1)),
    sub_zero, sub_zero] at hmom_tot
  have hbracket : 0 ≤ u ^ (k + 1) / ((k : ℝ) + 1) - u ^ (k + 2) / ((k : ℝ) + 2) :=
    nonneg_of_mul_nonneg_right hmom_tot (by positivity : 0 < f 0 * r ^ 2)
  have hu_le : u ≤ ((k : ℝ) + 2) / ((k : ℝ) + 1) := by
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hu_pos : 0 < u ^ (k + 1) := pow_pos (by linarith) (k + 1)
    have h1 : u ^ (k + 2) / ((k : ℝ) + 2) ≤ u ^ (k + 1) / ((k : ℝ) + 1) := sub_nonneg.mp hbracket
    rw [pow_succ, div_le_div_iff₀ hk2 hk1] at h1
    exact (le_div_iff₀ hk1).mpr (by nlinarith)
  have hu_pow_le : (Mneg + Mpos) / Mpos ≤ (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1) := by
    rw [← hu_pow]
    exact pow_le_pow_left₀ (by linarith) hu_le (k + 1)
  rw [hMtot, hIpos_eq]
  have hdiv : (((k : ℝ) + 1) / ((k : ℝ) + 2)) ^ (k + 1) =
      ((((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1))⁻¹ := by
    rw [← inv_pow, inv_div]
  rw [hdiv]
  have hpos_rhs : (0 : ℝ) < (((k : ℝ) + 2) / ((k : ℝ) + 1)) ^ (k + 1) := by positivity
  rw [inv_mul_le_iff₀ hpos_rhs]
  have hmul := (div_le_iff₀ hMpos_pos).mp hu_pow_le
  linarith

end OneDimTruncatedCone

section GrunbaumEuclidean

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- For a bounded measurable set `K` and a unit vector `e`, the hyperplane-section volume profile
`φ(t) = volume.real {y : (ℝ ∙ e)ᗮ | y + t • e ∈ K}` is integrable on `ℝ` with integral
`volume.real K`, and `∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I}` for every Borel `I`. -/
private lemma section_profile_integral {K : Set E} (hK_bdd : Bornology.IsBounded K)
    (hK_meas : MeasurableSet K) {e : E} (he : ‖e‖ = 1) :
    let φ : ℝ → ℝ := fun t ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K}
    Integrable φ ∧ (∫ t, φ t = volume.real K) ∧
      (∀ {I : Set ℝ}, MeasurableSet I →
        ∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I}) := by
  intro φ
  have hfin (t : ℝ) := (hK_bdd.volume_hyperplaneSection_lt_top e t).ne
  have hm := TauCeti.measurable_volume_hyperplaneSection e he hK_meas
  have hφ_int : Integrable φ := integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by
    rw [← TauCeti.volume_eq_lintegral_volume_hyperplaneSection e he hK_meas.nullMeasurableSet]
    exact hK_bdd.measure_lt_top.ne)
  have hI : ∀ {I : Set ℝ}, MeasurableSet I →
      ∫ t in I, φ t = volume.real {x ∈ K | ⟪e, x⟫ ∈ I} := fun {I} hIm ↦ by
    have hlin : ∫⁻ t in I, volume {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} =
        ENNReal.ofReal (∫ t in I, φ t) := by
      rw [ofReal_integral_eq_lintegral_ofReal hφ_int.integrableOn
        (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)]
      exact setLIntegral_congr_fun hIm fun t _ ↦ (ENNReal.ofReal_toReal (hfin t)).symm
    rw [measureReal_def,
      TauCeti.volume_sep_inner_mem_eq_setLIntegral e he hK_meas.nullMeasurableSet hIm, hlin]
    exact (ENNReal.toReal_ofReal (setIntegral_nonneg hIm fun _ _ ↦ ENNReal.toReal_nonneg)).symm
  refine ⟨hφ_int, ?_, hI⟩
  have huniv := hI MeasurableSet.univ
  simpa using huniv

/-- First moment along a unit vector `e` via orthogonal slicing:
`∫ x in K, ⟪e, x⟫ = ∫ t, t * volume.real {y : (ℝ ∙ e)ᗮ | y + t • e ∈ K}`. -/
private lemma setIntegral_inner_eq_integral_mul_section {K : Set E}
    (hK_bdd : Bornology.IsBounded K) (hK_meas : MeasurableSet K) {e : E} (he : ‖e‖ = 1) :
    ∫ x in K, ⟪e, x⟫ =
      ∫ t : ℝ, t * volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} := by
  let Φ := TauCeti.orthogonalLineEquiv e he
  have hΦ_mp : MeasurePreserving Φ (volume.prod volume) volume :=
    TauCeti.measurePreserving_orthogonalLineEquiv e he
  have hK_int : IntegrableOn (fun x : E ↦ ⟪e, x⟫) K := by
    obtain ⟨R, hR⟩ := hK_bdd.subset_closedBall (0 : E)
    exact ((continuous_const.inner continuous_id).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 R)).mono_set hR
  have hind_int : Integrable (K.indicator (fun x : E ↦ ⟪e, x⟫)) :=
    (integrable_indicator_iff hK_meas).mpr hK_int
  have hcomp_int : Integrable (fun p : (ℝ ∙ e)ᗮ × ℝ ↦
      K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ p)) (volume.prod volume) :=
    hΦ_mp.integrable_comp_of_integrable hind_int
  calc ∫ x in K, ⟪e, x⟫
      = ∫ x, K.indicator (fun x : E ↦ ⟪e, x⟫) x := (integral_indicator hK_meas).symm
    _ = ∫ p : (ℝ ∙ e)ᗮ × ℝ, K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ p) ∂(volume.prod volume) :=
        (hΦ_mp.integral_comp Φ.toHomeomorph.measurableEmbedding _).symm
    _ = ∫ t : ℝ, ∫ y : (ℝ ∙ e)ᗮ, K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ (y, t)) :=
        integral_prod_symm _ hcomp_int
    _ = ∫ t : ℝ, t * volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} := by
        congr 1; ext t
        have hsec_meas : MeasurableSet {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} :=
          hK_meas.preimage (continuous_subtypeVal.add continuous_const).measurable
        have hpt : ∀ y : (ℝ ∙ e)ᗮ, K.indicator (fun x : E ↦ ⟪e, x⟫) (Φ (y, t)) =
            {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K}.indicator (fun _ ↦ t) y := fun y ↦ by
          simp only [Φ, TauCeti.orthogonalLineEquiv_apply]
          by_cases hy : (y : E) + t • e ∈ K
          · simp [hy, TauCeti.inner_add_smul e he y t]
          · simp [hy]
        simp_rw [hpt]
        rw [integral_indicator hsec_meas, setIntegral_const, smul_eq_mul, mul_comm]

/-- A hyperplane `{x ∈ E | ⟪e, x⟫ = 0}` has zero Lebesgue measure when `‖e‖ = 1`. -/
private lemma volume_hyperplane_eq_zero {e : E} (he : ‖e‖ = 1) :
    volume {x : E | ⟪e, x⟫ = 0} = 0 := by
  have hsub : {x : E | ⟪e, x⟫ = 0} = ((ℝ ∙ e)ᗮ : Set E) := by
    ext x
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [hsub]
  have hne_top : (ℝ ∙ e)ᗮ ≠ ⊤ := by
    intro htop
    have hmem : e ∈ (ℝ ∙ e)ᗮ := htop ▸ Submodule.mem_top
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, real_inner_self_eq_norm_sq, he] at hmem
    norm_num at hmem
  exact Measure.addHaar_submodule volume (ℝ ∙ e)ᗮ hne_top

/-- One-dimensional case (`Module.finrank ℝ E = 1`) of Grünbaum's theorem for a centered body. -/
private lemma grunbaum_centered_unit_one {K : Set E} {e : E} (hfin1 : Module.finrank ℝ E = 1)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    (hK_ne : K.Nonempty) (hinner_zero : ∫ x in K, ⟪e, x⟫ = 0) (he : ‖e‖ = 1) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E) *
        volume.real K ≤
      volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hspan_eq_top : (ℝ ∙ e) = ⊤ :=
    Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_singleton (norm_ne_zero_iff.mp (by rw [he]; exact one_ne_zero)), hfin1]
  let I : Set ℝ := (fun x ↦ ⟪e, x⟫) '' K
  have hI_eq : I = Icc (sInf I) (sSup I) :=
    eq_Icc_of_connected_compact
      ⟨hK_ne.image _, (hK_conv.linear_image (innerₛₗ ℝ e)).isPreconnected⟩
      (hK_comp.image (continuous_const.inner continuous_id))
  set a := sInf I
  set b := sSup I
  have hmem_K_iff : ∀ x : E, x ∈ K ↔ ⟪e, x⟫ ∈ Icc a b := fun x ↦ by
    have hx_eq : x = ⟪e, x⟫ • e := by
      have hx_span : x ∈ ℝ ∙ e := hspan_eq_top ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx_span
      simp [inner_smul_right, he]
    refine ⟨fun hx ↦ hI_eq ▸ ⟨x, hx, rfl⟩, fun hx ↦ ?_⟩
    obtain ⟨y, hyK, hy⟩ := hI_eq ▸ hx
    have hy_eq : y = ⟪e, y⟫ • e := by
      have hy_span : y ∈ ℝ ∙ e := hspan_eq_top ▸ Submodule.mem_top
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
      simp [inner_smul_right, he]
    have hy' : ⟪e, y⟫ = ⟪e, x⟫ := hy
    exact (show x = y by rw [hx_eq, hy_eq, hy']) ▸ hyK
  have hvol_sec : ∀ t : ℝ, volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} =
      if t ∈ Icc a b then volume.real (univ : Set (ℝ ∙ e)ᗮ) else 0 := fun t ↦ by
    by_cases ht : t ∈ Icc a b
    · simp only [ht, ↓reduceIte]; congr 1; ext y
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      rw [hmem_K_iff, TauCeti.inner_add_smul e he y t]; exact ht
    · simp only [ht, ↓reduceIte]
      have hemp : {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        rw [hmem_K_iff, TauCeti.inner_add_smul e he y t]; exact ht
      simp [hemp]
  set c₀ : ℝ := volume.real (univ : Set (ℝ ∙ e)ᗮ)
  obtain ⟨_, htot, hpart⟩ := section_profile_integral hK_bdd hK_meas he
  have hprof_ind : (fun t : ℝ ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K}) =
      (Icc a b).indicator (fun _ ↦ c₀) := funext fun t ↦ by
    rw [hvol_sec t]; by_cases ht : t ∈ Icc a b <;> simp [ht]
  have htot_eval : volume.real K = c₀ * volume.real (Icc a b) := by
    rw [← htot, hprof_ind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      mul_comm]
  have hc₀_pos : 0 < c₀ := by
    have h1 : 0 ≤ volume.real (Icc a b) := ENNReal.toReal_nonneg
    have h2 : 0 ≤ c₀ := ENNReal.toReal_nonneg
    nlinarith
  have hab : a < b := by
    by_contra hle; push Not at hle
    have hvolI : volume.real (Icc a b) = 0 := by
      rw [Real.volume_real_Icc, max_eq_right (sub_nonpos.mpr hle)]
    rw [hvolI, mul_zero] at htot_eval; linarith
  have hmom_eval := setIntegral_inner_eq_integral_mul_section hK_bdd hK_meas he
  rw [hinner_zero] at hmom_eval
  have hmom_Icc : ∫ t : ℝ, t * volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} =
      c₀ * ((b ^ 2 - a ^ 2) / 2) := by
    have hrew : (fun t : ℝ ↦ t * volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K}) =
        (Icc a b).indicator (fun t ↦ c₀ * t) := funext fun t ↦ by
      rw [hvol_sec t]; by_cases ht : t ∈ Icc a b <;> simp [ht, mul_comm]
    rw [hrew, integral_indicator measurableSet_Icc, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab.le, integral_id]
  have hab_sum : a + b = 0 := by
    have hfac : (b - a) * (a + b) = 0 := by nlinarith [hmom_eval, hmom_Icc]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_pos.mpr hab).ne'
  have ha_neg : a < 0 := by linarith
  have hb_pos : 0 < b := by linarith
  have hhalf_eq : volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} = c₀ * b := by
    have hset : {x ∈ K | 0 ≤ ⟪e, x⟫} = {x ∈ K | ⟪e, x⟫ ∈ Ici (0 : ℝ)} := rfl
    rw [hset, ← hpart measurableSet_Ici, hprof_ind, ← integral_indicator measurableSet_Ici]
    have hind : (Ici (0 : ℝ)).indicator ((Icc a b).indicator (fun _ : ℝ ↦ c₀)) =
        (Icc (0 : ℝ) b).indicator (fun _ : ℝ ↦ c₀) := funext fun t ↦ by
      by_cases h0 : 0 ≤ t
      · by_cases hb' : t ≤ b
        · simp [h0, hb', ha_neg.le.trans h0]
        · simp [h0, hb']
      · simp [h0]
    rw [hind, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
      Real.volume_real_Icc_of_le hb_pos.le, sub_zero, mul_comm]
  rw [hfin1, hhalf_eq, htot_eval, Real.volume_real_Icc_of_le hab.le]
  norm_num
  nlinarith [hab_sum, hc₀_pos]

/-- **Grünbaum's Centroid Halfspace Volume Theorem (1960)** for a centered compact convex body
along a unit vector `e`. -/
private lemma grunbaum_centered_unit {K : Set E} (hd : 1 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    (hK_bar : barycenter K = 0) {e : E} (he : ‖e‖ = 1) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E) *
        volume.real K ≤
      volume.real {x ∈ K | 0 ≤ ⟪e, x⟫} := by
  have hK_bdd : Bornology.IsBounded K := hK_comp.isBounded
  have hK_meas : MeasurableSet K := hK_comp.isClosed.measurableSet
  have hK_ne : K.Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp; simp [hemp] at hK_vol
  have hK_int_id : IntegrableOn (fun x : E ↦ x) K :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  have hinner_zero : ∫ x in K, ⟪e, x⟫ = 0 := by
    have hcomm := (InnerProductSpace.toDual ℝ E e).integral_comp_comm hK_int_id
    have hbar0 : ∫ x in K, x = 0 := by
      have hb := hK_bar; rw [barycenter_def] at hb
      exact (smul_eq_zero.mp hb).resolve_left (inv_ne_zero hK_vol.ne')
    have h1 : ∫ x in K, ⟪e, x⟫ = ⟪e, ∫ x in K, x⟫ := hcomm
    rw [h1, hbar0, inner_zero_right]
  rcases eq_or_lt_of_le hd with hd1 | hd2
  · exact grunbaum_centered_unit_one hd1.symm hK_conv hK_comp hK_vol hK_ne hinner_zero he
  · set k : ℕ := Module.finrank ℝ E - 1
    have hk : 1 ≤ k := by omega
    have hk_add : k + 1 = Module.finrank ℝ E := by omega
    let φ : ℝ → ℝ := fun t ↦ volume.real {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K}
    obtain ⟨hφ_int, hφ_tot, hφ_part⟩ := section_profile_integral hK_bdd hK_meas he
    let I : Set ℝ := (fun x ↦ ⟪e, x⟫) '' K
    have hI_eq : I = Icc (sInf I) (sSup I) :=
      eq_Icc_of_connected_compact
        ⟨hK_ne.image _, (hK_conv.linear_image (innerₛₗ ℝ e)).isPreconnected⟩
        (hK_comp.image (continuous_const.inner continuous_id))
    set a := sInf I
    set b := sSup I
    have hφ_nn : ∀ t, 0 ≤ φ t := fun _ ↦ ENNReal.toReal_nonneg
    have hφ_supp : ∀ t, t ∉ Icc a b → φ t = 0 := fun t ht ↦ by
      have hemp : {y : (ℝ ∙ e)ᗮ | (y : E) + t • e ∈ K} = ∅ := by
        ext y; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro hmem; apply ht; rw [← hI_eq]
        exact ⟨(y : E) + t • e, hmem, TauCeti.inner_add_smul e he y t⟩
      simp [φ, hemp]
    have hφ_conc : ConcaveOn ℝ (Icc a b) (fun t ↦ (φ t) ^ ((k : ℝ)⁻¹)) := by
      have h := hK_conv.concaveOn_volume_real_hyperplaneSection_rpow he
        (fun t ↦ (hK_bdd.volume_hyperplaneSection_lt_top e t).ne)
      rwa [← hI_eq]
    have hφ_pos : 0 < ∫ t, φ t := by rw [hφ_tot]; exact hK_vol
    have hφ_mean : ∫ t, t * φ t = 0 := by
      rw [← setIntegral_inner_eq_integral_mul_section hK_bdd hK_meas he, hinner_zero]
    have h1d := grunbaum_one_dim_concave hk hφ_nn hφ_supp hφ_int hφ_conc hφ_pos hφ_mean
    have hcast1 : (k : ℝ) + 1 = (Module.finrank ℝ E : ℝ) := by exact_mod_cast hk_add
    have hcast2 : (k : ℝ) + 2 = (Module.finrank ℝ E : ℝ) + 1 := by linarith
    rw [hcast1, hcast2, hk_add, hφ_tot, hφ_part measurableSet_Ici] at h1d
    exact h1d

/-- **Grünbaum's Centroid Halfspace Volume Theorem (1960)**:
let `K ⊆ E` be a compact convex body of positive volume in a finite-dimensional real inner product
space `E` of dimension `d = Module.finrank ℝ E ≥ 1`, and let `v ≠ 0`. Then the closed halfspace
`{x ∈ E | 0 ≤ ⟪v, x - barycenter K⟫}` through the barycenter captures at least
`(d / (d + 1)) ^ d` of the volume of `K`. -/
theorem grunbaum_halfspace_volume {K : Set E} (hd : 1 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    {v : E} (hv : v ≠ 0) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E) *
        volume.real K ≤
      volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} := by
  let K₀ : Set E := (-barycenter K) +ᵥ K
  let e : E := ‖v‖⁻¹ • v
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have he : ‖e‖ = 1 := by
    simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
      inv_mul_cancel₀ hv_pos.ne']
  have hK_int_id : IntegrableOn (fun x : E ↦ x) K :=
    continuous_id.continuousOn.integrableOn_compact hK_comp
  have hK₀_conv : Convex ℝ K₀ := hK_conv.vadd (-barycenter K)
  have hK₀_comp : IsCompact K₀ := hK_comp.vadd (-barycenter K)
  have hK₀_vol_eq : volume.real K₀ = volume.real K := by simp [K₀, Measure.real]
  have hK₀_vol : 0 < volume.real K₀ := hK₀_vol_eq ▸ hK_vol
  have hK₀_bar : barycenter K₀ = 0 := barycenter_vadd_neg_barycenter hK_vol hK_int_id
  have hset_eq : {x ∈ K₀ | 0 ≤ ⟪e, x⟫} =
      (-barycenter K) +ᵥ {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} := by
    ext y
    simp only [K₀, mem_ofPred_eq, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨⟨x, hxK, rfl⟩, hinner⟩
      refine ⟨x, ⟨hxK, ?_⟩, rfl⟩
      have h1 : ⟪e, -barycenter K + x⟫ = ‖v‖⁻¹ * ⟪v, x - barycenter K⟫ := by
        simp only [e, inner_smul_left, conj_trivial,
          show -barycenter K + x = x - barycenter K by abel]
      rw [h1] at hinner
      exact nonneg_of_mul_nonneg_right hinner (inv_pos.mpr hv_pos)
    · rintro ⟨x, ⟨hxK, hinner⟩, rfl⟩
      refine ⟨⟨x, hxK, rfl⟩, ?_⟩
      have h1 : ⟪e, -barycenter K + x⟫ = ‖v‖⁻¹ * ⟪v, x - barycenter K⟫ := by
        simp only [e, inner_smul_left, conj_trivial,
          show -barycenter K + x = x - barycenter K by abel]
      rw [h1]
      exact mul_nonneg (inv_nonneg.mpr hv_pos.le) hinner
  have hmain := grunbaum_centered_unit hd hK₀_conv hK₀_comp hK₀_vol hK₀_bar he
  rw [hK₀_vol_eq, hset_eq] at hmain
  simpa [Measure.real] using hmain

/-- Symmetric form of Grünbaum's theorem for the opposite closed halfspace
`{x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0}`. -/
theorem grunbaum_halfspace_volume_nonpos {K : Set E} (hd : 1 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    {v : E} (hv : v ≠ 0) :
    ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E) *
        volume.real K ≤
      volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} := by
  have h := grunbaum_halfspace_volume hd hK_conv hK_comp hK_vol (v := -v) (neg_ne_zero.mpr hv)
  have hset : {x ∈ K | 0 ≤ ⟪-v, x - barycenter K⟫} = {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} := by
    ext x; simp [inner_neg_left]
  rwa [hset] at h

/-- Dimension-free `e⁻¹` lower bound corollary of Grünbaum's theorem:
`(Real.exp 1)⁻¹ * volume.real K ≤ volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫}`. -/
theorem grunbaum_halfspace_volume_inv_exp {K : Set E} (hd : 1 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    {v : E} (hv : v ≠ 0) :
    (Real.exp 1)⁻¹ * volume.real K ≤ volume.real {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫} :=
  le_trans (mul_le_mul_of_nonneg_right (inv_exp_lt_pow_div_add_one hd).le hK_vol.le)
    (grunbaum_halfspace_volume hd hK_conv hK_comp hK_vol hv)

/-- Sharp upper bound form of Grünbaum's theorem:
`volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} ≤ (1 - (d / (d + 1)) ^ d) * volume.real K`. -/
theorem grunbaum_halfspace_volume_le_one_sub_pow {K : Set E} (hd : 1 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    {v : E} (hv : v ≠ 0) :
    volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} ≤
      (1 - ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 1)) ^ (Module.finrank ℝ E)) *
        volume.real K := by
  have hlow := grunbaum_halfspace_volume hd hK_conv hK_comp hK_vol hv
  let A : Set E := {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0}
  let B : Set E := {x ∈ K | 0 ≤ ⟪v, x - barycenter K⟫}
  have hK_fin : volume K ≠ ⊤ := hK_comp.measure_lt_top.ne
  have hA_fin : volume A ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono fun _ hx ↦ hx.1)
  have hB_fin : volume B ≠ ⊤ := ne_top_of_le_ne_top hK_fin (measure_mono fun _ hx ↦ hx.1)
  have hB_meas : MeasurableSet B := by
    have hcont : Continuous (fun x : E ↦ ⟪v, x - barycenter K⟫) :=
      continuous_const.inner (continuous_id.sub continuous_const)
    exact hK_comp.isClosed.measurableSet.inter (isClosed_le continuous_const hcont).measurableSet
  have hunion : A ∪ B = K := by
    ext x; simp only [A, B, mem_union, mem_ofPred_eq]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hx ↦
      (le_total ⟪v, x - barycenter K⟫ 0).imp (fun h ↦ ⟨hx, h⟩) (fun h ↦ ⟨hx, h⟩)⟩
  have hinter_zero : volume (A ∩ B) = 0 := by
    let e : E := ‖v‖⁻¹ • v
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have he : ‖e‖ = 1 := by
      simp only [e, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv_pos),
        inv_mul_cancel₀ hv_pos.ne']
    have hsub : A ∩ B ⊆ barycenter K +ᵥ {y : E | ⟪e, y⟫ = 0} := by
      intro x ⟨hA, hB⟩
      have h0 : ⟪v, x - barycenter K⟫ = 0 := le_antisymm hA.2 hB.2
      refine ⟨x - barycenter K, ?_, by simp [vadd_eq_add]⟩
      simp only [e, mem_ofPred_eq, inner_smul_left, conj_trivial, h0, mul_zero]
    refine measure_mono_null hsub ?_
    rw [measure_vadd, volume_hyperplane_eq_zero he]
  have hsum : volume.real A + volume.real B = volume.real K := by
    have h := measure_union_add_inter (μ := volume) A hB_meas
    rw [hunion, hinter_zero, add_zero] at h
    have hreal := congrArg ENNReal.toReal h
    rw [ENNReal.toReal_add hA_fin hB_fin] at hreal
    exact hreal.symm
  linarith

/-- Dimension-free upper bound corollary of Grünbaum's theorem:
`volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} ≤ (1 - (Real.exp 1)⁻¹) * volume.real K`. -/
theorem grunbaum_halfspace_volume_le {K : Set E} (hd : 1 ≤ Module.finrank ℝ E)
    (hK_conv : Convex ℝ K) (hK_comp : IsCompact K) (hK_vol : 0 < volume.real K)
    {v : E} (hv : v ≠ 0) :
    volume.real {x ∈ K | ⟪v, x - barycenter K⟫ ≤ 0} ≤ (1 - (Real.exp 1)⁻¹) * volume.real K := by
  have h1 := grunbaum_halfspace_volume_le_one_sub_pow hd hK_conv hK_comp hK_vol hv
  have h2 := inv_exp_lt_pow_div_add_one hd
  nlinarith

end GrunbaumEuclidean

section ConcreteWitnesses

/-- Concrete 1D witness on `[-1, 1] ⊂ ℝ` attaining equality `(1 / 2) ^ 1 * 2 = 1` in Grünbaum's
theorem. -/
theorem grunbaum_witness_Icc :
    ((Module.finrank ℝ ℝ : ℝ) / ((Module.finrank ℝ ℝ : ℝ) + 1)) ^ (Module.finrank ℝ ℝ) *
        volume.real (Icc (-1 : ℝ) 1) =
      volume.real {x ∈ Icc (-1 : ℝ) 1 | 0 ≤ ⟪(1 : ℝ), x - barycenter (Icc (-1 : ℝ) 1)⟫} := by
  have hab : (-1 : ℝ) < 1 := by norm_num
  have hbar : barycenter (Icc (-1 : ℝ) 1) = 0 := by rw [barycenter_Icc hab]; norm_num
  have hset : {x ∈ Icc (-1 : ℝ) 1 | 0 ≤ ⟪(1 : ℝ), x - barycenter (Icc (-1 : ℝ) 1)⟫} =
      Icc (0 : ℝ) 1 := by
    ext x
    simp only [hbar, sub_zero, mem_ofPred_eq, RCLike.inner_apply, conj_trivial, mul_one]
    exact ⟨fun ⟨⟨_, hx1⟩, hx0⟩ ↦ ⟨hx0, hx1⟩, fun ⟨hx0, hx1⟩ ↦ ⟨⟨by linarith, hx1⟩, hx0⟩⟩
  rw [hset, Module.finrank_self, Real.volume_real_Icc_of_le hab.le,
    Real.volume_real_Icc_of_le zero_le_one]
  norm_num

/-- Concrete 2D witness on `TauCeti.fullSimplex 2 ⊂ EuclideanSpace ℝ (Fin 2)` applying
`Convex.grunbaum_halfspace_volume` in direction `e₀`. -/
theorem grunbaum_witness_fullSimplex_two :
    ((2 : ℝ) / 3) ^ 2 * volume.real (TauCeti.fullSimplex 2) ≤
      volume.real {x ∈ TauCeti.fullSimplex 2 |
        0 ≤ ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
          x - barycenter (TauCeti.fullSimplex 2)⟫} := by
  have hrank : Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp
  have hd : 1 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) := by omega
  have hconv : Convex ℝ (TauCeti.fullSimplex 2) := TauCeti.convex_fullSimplex 2
  have hcomp : IsCompact (TauCeti.fullSimplex 2) := TauCeti.isCompact_fullSimplex 2
  have hvol : 0 < volume.real (TauCeti.fullSimplex 2) :=
    ENNReal.toReal_pos
      (lt_of_lt_of_le (isOpen_interior.measure_pos volume (TauCeti.nonempty_interior_fullSimplex 2))
        (measure_mono interior_subset)).ne'
      hcomp.measure_lt_top.ne
  have hv : EuclideanSpace.single (0 : Fin 2) (1 : ℝ) ≠ 0 := by
    intro h0
    have := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp at this
  have h := grunbaum_halfspace_volume hd hconv hcomp hvol hv
  rw [hrank] at h
  norm_num at h ⊢
  exact h

end ConcreteWitnesses

end Convex
