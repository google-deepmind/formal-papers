module

public import PaperLib.Analysis.Complex.ExteriorConformal
public import PaperLib.Analysis.Complex.LogarithmicCapacity.Basic
public import Mathlib.LinearAlgebra.Lagrange

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Harmonic.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Exterior Conformal Capacity and Bieberbach's Diameter Upper Bound

This module establishes closure invariance of Chebyshev numbers and logarithmic capacity, connects
logarithmic capacity of planar Jordan domains to the asymptotic conformal radius of their normalized
exterior conformal mapping, and proves Bieberbach's diameter upper bound
`logCapacity A ≤ diam A / 2` for arbitrary bounded planar sets along with sharpness witnesses on
closed discs and Euclidean segments.

## Main declarations

* `Complex.chebyshevNumber_closure`, `Complex.logCapacity_closure`: closure invariance of Chebyshev
  numbers and logarithmic capacity.
* `Complex.exteriorConformalCapacity`, `Complex.exteriorConformalCapacity_def`,
  `Complex.exteriorConformalCapacity_of_not_isJordanDomain`,
  `Complex.exteriorConformalCapacity_pos`, `Complex.exteriorConformalCapacity_nonneg`,
  `Complex.exteriorConformalInv_tendsto_div_id_exteriorConformalCapacity`,
  `Complex.exteriorConformalMap_tendsto_div_id_inv_exteriorConformalCapacity`,
  `Complex.exteriorConformalCapacity_le_logCapacity_closure`,
  `Complex.logCapacity_closure_eq_exteriorConformalCapacity`,
  `Complex.logCapacity_eq_exteriorConformalCapacity`: exterior conformal capacity of a Jordan domain
  and its equality with `Complex.logCapacity`.
* `Complex.exteriorConformalCapacity_le_div_two_diam`, `Complex.logCapacity_le_div_two_diam`,
  `Complex.logCapacity_eq_div_two_diam_closedBall`, `Complex.logCapacity_segment_eq_div_four_diam`:
  Bieberbach's diameter upper bound and sharpness witnesses on closed discs and segments.
* `Complex.tendstoUniformlyOn_jordanNode_compl_closure`,
  `Complex.tendstoUniformlyOn_jordanNode_interior`: uniform root-asymptotics of nodal polynomials
  at exterior conformal images of roots of unity off the closure and in the interior of a Jordan
  domain.

## References

* Davide Pradovera, *Interpolatory rational model order reduction of parametric problems lacking
  uniform inf-sup stability*, arXiv:1905.12954 (2019) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Function Metric Polynomial Set
open scoped ComplexConjugate Interval Real Topology

namespace Complex

/-! ### Private analytic, uniform-convergence, and Riemann-sum helpers -/

section PrivateHelpers

private lemma eventually_ne_zero_cobounded' : ∀ᶠ z : ℂ in cobounded ℂ, z ≠ 0 :=
  eventually_ne_of_tendsto_norm_atTop tendsto_norm_cobounded_atTop 0

private lemma tendsto_cobounded_of_tendsto_div_id' {f : ℂ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (ht : Tendsto (fun z ↦ f z / z) (cobounded ℂ) (𝓝 c)) :
    Tendsto f (cobounded ℂ) (cobounded ℂ) := by
  rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
  intro R _
  have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
  have h1 : ∀ᶠ z in cobounded ℂ, ‖c‖ / 2 ≤ ‖f z / z‖ :=
    ht.norm.eventually (le_mem_nhds (half_lt_self hc_pos))
  have h2 : ∀ᶠ z : ℂ in cobounded ℂ, max (2 * R / ‖c‖) 1 ≤ ‖z‖ :=
    tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [h1, h2] with z hz1 hz2
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le one_pos ((le_max_right _ _).trans hz2)
  rw [norm_div] at hz1
  calc R = (‖c‖ / 2) * (2 * R / ‖c‖) := by field_simp [hc_pos.ne']
    _ ≤ (‖c‖ / 2) * ‖z‖ := by gcongr; exact (le_max_left _ _).trans hz2
    _ ≤ (‖f z‖ / ‖z‖) * ‖z‖ := by gcongr
    _ = ‖f z‖ := div_mul_cancel₀ _ hz_pos.ne'

private lemma tendsto_eval_div_pow_cobounded' {P : ℂ[X]} (hP : P.Monic) :
    Tendsto (fun z : ℂ ↦ P.eval z / z ^ P.natDegree) (cobounded ℂ) (𝓝 1) := by
  set d := P.natDegree
  have hterm : ∀ k ∈ Finset.range d,
      Tendsto (fun z : ℂ ↦ P.coeff k / z ^ (d - k)) (cobounded ℂ) (𝓝 0) := by
    intro k hk
    have hdk : d - k ≠ 0 := by have := Finset.mem_range.mp hk; omega
    have hpow : Tendsto (fun z : ℂ ↦ z ^ (d - k)) (cobounded ℂ) (cobounded ℂ) := by
      rw [← tendsto_norm_atTop_iff_cobounded]
      exact ((tendsto_pow_atTop hdk).comp tendsto_norm_cobounded_atTop).congr
        fun z ↦ (norm_pow z (d - k)).symm
    simpa [div_eq_mul_inv] using tendsto_const_nhds.mul (Filter.tendsto_inv₀_cobounded.comp hpow)
  have hstep : ∀ m ≤ d, Tendsto (fun z : ℂ ↦ ∑ k ∈ Finset.range m, P.coeff k / z ^ (d - k))
      (cobounded ℂ) (𝓝 0) := by
    intro m hm; induction m with
    | zero => simp
    | succ m ihm =>
      simp_rw [Finset.sum_range_succ]
      simpa using (ihm (Nat.le_of_succ_le hm)).add (hterm m (Finset.mem_range.mpr hm))
  have hsum : Tendsto (fun z : ℂ ↦ (∑ k ∈ Finset.range d, P.coeff k / z ^ (d - k)) + 1)
      (cobounded ℂ) (𝓝 1) := by simpa using (hstep d le_rfl).add tendsto_const_nhds
  refine hsum.congr' ?_
  filter_upwards [eventually_ne_zero_cobounded'] with z hz
  rw [eval_eq_sum_range' (Nat.lt_succ_self d), Finset.sum_range_succ, add_div, Finset.sum_div,
    coeff_natDegree, hP.leadingCoeff, one_mul, div_self (pow_ne_zero d hz)]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [show z ^ d = z ^ (d - k) * z ^ k by
    rw [← pow_add, Nat.sub_add_cancel (le_of_lt (Finset.mem_range.mp hk))] ]
  exact (mul_div_mul_right (P.coeff k) (z ^ (d - k)) (pow_ne_zero k hz)).symm

private lemma tendsto_const_rpow_inv_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun S : ℕ ↦ c ^ ((S : ℝ)⁻¹)) atTop (𝓝 1) := by
  have h0 : Tendsto (fun S : ℕ ↦ (S : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have h1 := (Real.continuousAt_const_rpow (a := c) hc.ne').tendsto.comp h0
  rw [Real.rpow_zero] at h1
  exact h1

private lemma tendstoUniformlyOn_riemannSum {K : Set ℂ} (hK : IsCompact K) {T : ℝ} (hT : 0 < T)
    {f : ℂ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (K ×ˢ Set.Icc 0 T)) :
    TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦ (S : ℝ)⁻¹ * ∑ k : Fin S, f z ((k : ℝ) * T / (S : ℝ)))
      (fun z : ℂ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, f z t)
      atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hunif := (hK.prod isCompact_Icc).uniformContinuousOn_of_continuous hf
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  obtain ⟨S₀, hS₀⟩ := exists_nat_gt (max (T / δ) 1)
  filter_upwards [Filter.eventually_ge_atTop S₀] with S hS z hz
  have hS_pos_nat : 0 < S := by
    have : (1 : ℝ) < (S : ℝ) := (le_max_right _ _).trans_lt (hS₀.trans_le (Nat.cast_le.mpr hS))
    exact_mod_cast zero_lt_one.trans this
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos_nat
  have hTS_lt : T / (S : ℝ) < δ := by
    rw [div_lt_iff₀ hS_pos]
    have : T / δ < (S : ℝ) := (le_max_left _ _).trans_lt (hS₀.trans_le (Nat.cast_le.mpr hS))
    linarith [(div_lt_iff₀ hδ_pos).mp this]
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * T / (S : ℝ)
  have ha0 : a 0 = 0 := by simp [a]
  have haS : a S = T := by simp [a, mul_div_cancel_left₀ T hS_pos.ne']
  have ha_sub : ∀ k : ℕ, a (k + 1) - a k = T / (S : ℝ) := fun k ↦ by dsimp [a]; push_cast; ring
  have ha_le : ∀ k : ℕ, a k ≤ a (k + 1) := fun k ↦ by linarith [ha_sub k, div_pos hT hS_pos]
  have ha_Icc : ∀ k ≤ S, a k ∈ Set.Icc 0 T := fun k hk ↦ by
    refine ⟨by positivity, ?_⟩
    have hkS : (k : ℝ) ≤ (S : ℝ) := Nat.cast_le.mpr hk
    calc (k : ℝ) * T / (S : ℝ) ≤ (S : ℝ) * T / (S : ℝ) := by gcongr
      _ = T := mul_div_cancel_left₀ T hS_pos.ne'
  have hcont_z : ContinuousOn (f z) (Set.Icc 0 T) :=
    hf.comp (continuousOn_const.prodMk continuousOn_id) fun t ht ↦ ⟨hz, ht⟩
  have hint : ∀ k < S, IntervalIntegrable (f z) MeasureTheory.volume (a k) (a (k + 1)) :=
    fun k hk ↦ (hcont_z.mono (Icc_subset_Icc (ha_Icc k hk.le).1 (ha_Icc (k + 1) hk).2)
      ).intervalIntegrable_of_Icc (ha_le k)
  let Iv : Fin S → ℝ := fun k ↦ ∫ t in (a k)..(a (k + 1)), f z t
  let Ic : Fin S → ℝ := fun k ↦ ∫ _ in (a k)..(a (k + 1)), f z (a k)
  have hdecomp : ∫ t in (0 : ℝ)..T, f z t = ∑ k : Fin S, Iv k := by
    rw [← ha0, ← haS, ← intervalIntegral.sum_integral_adjacent_intervals hint,
      ← Fin.sum_univ_eq_sum_range]
  have hsum_const : (S : ℝ)⁻¹ * ∑ k : Fin S, f z (a k) = T⁻¹ * ∑ k : Fin S, Ic k := by
    simp only [Ic, intervalIntegral.integral_const, ha_sub, smul_eq_mul, ← Finset.mul_sum]
    have : T⁻¹ * (T / (S : ℝ)) = (S : ℝ)⁻¹ := by field_simp [hT.ne', hS_pos.ne']
    rw [← mul_assoc, this]
  rw [Real.dist_eq, hdecomp, hsum_const, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
    abs_of_pos (inv_pos.mpr hT)]
  have hpiece : ∀ k : Fin S, |Iv k - Ic k| ≤ (ε / 2) * (T / (S : ℝ)) := fun k ↦ by
    dsimp only [Iv, Ic]
    rw [← intervalIntegral.integral_sub (hint k k.isLt) intervalIntegrable_const,
      ← Real.norm_eq_abs]
    have hle_piece : ∀ t ∈ Set.uIoc (a k) (a (k + 1)), ‖f z t - f z (a k)‖ ≤ ε / 2 := by
      intro t ht
      rw [Set.uIoc_of_le (ha_le k)] at ht
      have ht_Icc : t ∈ Set.Icc 0 T :=
        ⟨(ha_Icc k k.isLt.le).1.trans ht.1.le, ht.2.trans (ha_Icc (k + 1) k.isLt).2⟩
      have hdist_lt : dist (z, t) (z, a k) < δ := by
        rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Real.dist_eq,
          abs_of_nonneg (sub_nonneg.mpr ht.1.le)]
        exact (sub_le_sub_right ht.2 (a k)).trans_lt (by rwa [ha_sub])
      exact (hδ (z, t) ⟨hz, ht_Icc⟩ (z, a k) ⟨hz, ha_Icc k k.isLt.le⟩ hdist_lt).le
    simpa [ha_sub k, abs_of_pos (div_pos hT hS_pos)] using
      intervalIntegral.norm_integral_le_of_norm_le_const hle_piece
  calc T⁻¹ * |∑ k : Fin S, (Iv k - Ic k)|
      ≤ T⁻¹ * ∑ k : Fin S, |Iv k - Ic k| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hT.le)
    _ ≤ T⁻¹ * ∑ _k : Fin S, (ε / 2) * (T / (S : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ hpiece k) (inv_nonneg.mpr hT.le)
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hT.ne', hS_pos.ne']
    _ < ε := half_lt_self hε

private lemma tendstoUniformlyOn_exp {K : Set ℂ} (hK : IsCompact K) {F : ℕ → ℂ → ℝ} {g : ℂ → ℝ}
    (hg : ContinuousOn g K) (hF : TendstoUniformlyOn F g atTop K) :
    TendstoUniformlyOn (fun S z ↦ Real.exp (F S z)) (fun z ↦ Real.exp (g z)) atTop K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hg
  set R : ℝ := max M 0 + 1
  have hunif := (isCompact_Icc (a := -R) (b := R)).uniformContinuousOn_of_continuous
    Real.continuous_exp.continuousOn
  rw [Metric.tendstoUniformlyOn_iff] at hF ⊢
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp hunif ε hε
  filter_upwards [hF (min δ 1) (lt_min hδ_pos one_pos)] with S hS z hz
  have hgz : |g z| ≤ max M 0 := (Real.norm_eq_abs _ ▸ hM z hz).trans (le_max_left M 0)
  have hdist := hS z hz
  have hFz_abs : |F S z| ≤ R := by
    have : |F S z - g z| < 1 := by
      rw [← Real.dist_eq, dist_comm]; exact hdist.trans_le (min_le_right δ 1)
    linarith [abs_sub_abs_le_abs_sub (F S z) (g z)]
  exact hδ (g z) (abs_le.mp (hgz.trans (by linarith))) (F S z) (abs_le.mp hFz_abs)
    (hdist.trans_le (min_le_left δ 1))

private lemma tendstoUniformlyOn_mul_of_continuousOn {K : Set ℂ} (hK : IsCompact K)
    {F₁ F₂ : ℕ → ℂ → ℝ} {g₁ g₂ : ℂ → ℝ} (hg₁ : ContinuousOn g₁ K) (hg₂ : ContinuousOn g₂ K)
    (hF₁ : TendstoUniformlyOn F₁ g₁ atTop K) (hF₂ : TendstoUniformlyOn F₂ g₂ atTop K) :
    TendstoUniformlyOn (fun S z ↦ F₁ S z * F₂ S z) (fun z ↦ g₁ z * g₂ z) atTop K := by
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn hg₁
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn hg₂
  set B : ℝ := max (max M₁ M₂) 1 + 1
  have hB_pos : 0 < B := by positivity
  rw [Metric.tendstoUniformlyOn_iff] at hF₁ hF₂ ⊢
  intro ε hε
  have hδ : 0 < min 1 (ε / (3 * B)) := lt_min one_pos (div_pos hε (by positivity))
  filter_upwards [hF₁ _ hδ, hF₂ _ hδ] with S hS₁ hS₂ z hz
  have hg₁z : |g₁ z| ≤ B - 1 := by
    have := Real.norm_eq_abs _ ▸ hM₁ z hz
    linarith [le_max_left M₁ M₂, le_max_left (max M₁ M₂) 1]
  have hg₂z : |g₂ z| ≤ B := by
    have := Real.norm_eq_abs _ ▸ hM₂ z hz
    linarith [le_max_right M₁ M₂, le_max_left (max M₁ M₂) 1]
  have hd₁ : |g₁ z - F₁ S z| < min 1 (ε / (3 * B)) := Real.dist_eq _ _ ▸ hS₁ z hz
  have hd₂ : |g₂ z - F₂ S z| < min 1 (ε / (3 * B)) := Real.dist_eq _ _ ▸ hS₂ z hz
  have hF₁z : |F₁ S z| ≤ B := by
    have : |F₁ S z - g₁ z| < 1 := by rw [abs_sub_comm]; exact hd₁.trans_le (min_le_left _ _)
    linarith [abs_sub_abs_le_abs_sub (F₁ S z) (g₁ z)]
  rw [Real.dist_eq, show g₁ z * g₂ z - F₁ S z * F₂ S z =
      (g₁ z - F₁ S z) * g₂ z + F₁ S z * (g₂ z - F₂ S z) by ring]
  calc |(g₁ z - F₁ S z) * g₂ z + F₁ S z * (g₂ z - F₂ S z)|
      ≤ |g₁ z - F₁ S z| * |g₂ z| + |F₁ S z| * |g₂ z - F₂ S z| := by
        simpa [abs_mul] using abs_add_le ((g₁ z - F₁ S z) * g₂ z) (F₁ S z * (g₂ z - F₂ S z))
    _ ≤ (ε / (3 * B)) * B + B * (ε / (3 * B)) := by
        gcongr
        · exact hd₁.le.trans (min_le_right _ _)
        · exact hd₂.le.trans (min_le_right _ _)
    _ = 2 * ε / 3 := by field_simp [hB_pos.ne']; ring
    _ < ε := by linarith

private noncomputable def unitRoot (S : ℕ) (k : Fin S) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ))

private lemma unitRoot_eq_circleMap (S : ℕ) (k : Fin S) :
    unitRoot S k = circleMap 0 1 ((k : ℝ) * (2 * Real.pi) / (S : ℝ)) := by
  simp only [unitRoot, circleMap, zero_add, ofReal_one, one_mul, ofReal_div, ofReal_mul,
    ofReal_natCast, ofReal_ofNat]
  congr 1; ring

private lemma unitRoot_mem_sphere (S : ℕ) (k : Fin S) :
    unitRoot S k ∈ sphere (0 : ℂ) 1 := by
  rw [unitRoot_eq_circleMap]; exact circleMap_mem_sphere 0 zero_le_one _

private lemma norm_unitRoot (S : ℕ) (k : Fin S) : ‖unitRoot S k‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (unitRoot_mem_sphere S k)

private lemma unitRoot_injective (S : ℕ) : Function.Injective (unitRoot S) := by
  intro j k hjk
  have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ j)
  have hS : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS_pos
  have hur : ∀ i : Fin S, unitRoot S i =
      Complex.exp ((((i : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I) := fun i ↦ by
    simp only [unitRoot, ofReal_div, ofReal_mul, ofReal_natCast, ofReal_ofNat]
    congr 1; ring
  rw [hur j, hur k] at hjk
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.mp hjk
  have him : (j : ℝ) * (2 * Real.pi) / (S : ℝ) =
      (k : ℝ) * (2 * Real.pi) / (S : ℝ) + (m : ℝ) * (2 * Real.pi) := by
    have h := congrArg Complex.im hm
    have hlhs : (((((j : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I)).im =
        (j : ℝ) * (2 * Real.pi) / (S : ℝ) := by simp
    have hrhs : ((((k : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I +
        (m : ℂ) * (2 * (Real.pi : ℂ) * I)).im =
        (k : ℝ) * (2 * Real.pi) / (S : ℝ) + (m : ℝ) * (2 * Real.pi) := by
      rw [show ((((k : ℝ) * (2 * Real.pi) / (S : ℝ) : ℝ) : ℂ) * I +
          (m : ℂ) * (2 * (Real.pi : ℂ) * I)) =
          ((((k : ℝ) * (2 * Real.pi) / (S : ℝ) + (m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I) by
        push_cast; ring]; simp
    rwa [hlhs, hrhs] at h
  have hdiff : ((j : ℝ) - (k : ℝ)) = (m : ℝ) * (S : ℝ) := by
    have hpi : 2 * Real.pi ≠ 0 := by positivity
    field_simp [hS.ne', hpi] at him
    nlinarith [Real.pi_pos]
  have hj_lt : (j : ℝ) < (S : ℝ) := Nat.cast_lt.mpr j.isLt
  have hk_lt : (k : ℝ) < (S : ℝ) := Nat.cast_lt.mpr k.isLt
  have hm0 : m = 0 := by
    have h1 : (m : ℝ) * (S : ℝ) < 1 * (S : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k.val]
    have h2 : (-1 : ℝ) * (S : ℝ) < (m : ℝ) * (S : ℝ) := by
      linarith [Nat.cast_nonneg (α := ℝ) j.val]
    have hm_lt : m < 1 := by exact_mod_cast lt_of_mul_lt_mul_right h1 hS.le
    have hm_gt : -1 < m := by exact_mod_cast lt_of_mul_lt_mul_right h2 hS.le
    omega
  subst hm0
  simp only [Int.cast_zero, zero_mul, sub_eq_zero] at hdiff
  exact Fin.ext (Nat.cast_injective (R := ℝ) hdiff)

private def unitRootInvEquiv (S : ℕ) : Fin S ≃ Fin S where
  toFun k := if h : k.val = 0 then k else ⟨S - k.val, by omega⟩
  invFun k := if h : k.val = 0 then k else ⟨S - k.val, by omega⟩
  left_inv k := by
    by_cases hk : k.val = 0
    · simp [hk]
    · have hne : S - k.val ≠ 0 := by omega
      ext; simp [hk, hne]; omega
  right_inv k := by
    by_cases hk : k.val = 0
    · simp [hk]
    · have hne : S - k.val ≠ 0 := by omega
      ext; simp [hk, hne]; omega

private lemma unitRoot_inv_eq (S : ℕ) (k : Fin S) :
    (unitRoot S k)⁻¹ = unitRoot S (unitRootInvEquiv S k) := by
  have hS_pos : 0 < S := Nat.pos_of_ne_zero fun h0 ↦ Fin.elim0 (h0 ▸ k)
  have hS : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hS_pos.ne'
  by_cases hk : k.val = 0
  · simp [unitRootInvEquiv, hk, unitRoot]
  · simp only [unitRootInvEquiv, Equiv.coe_fn_mk, hk, ↓reduceDIte, unitRoot, ← Complex.exp_neg]
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨-1, ?_⟩
    have hsub : ((S - k.val : ℕ) : ℂ) = (S : ℂ) - (k.val : ℂ) := Nat.cast_sub k.isLt.le
    rw [hsub]
    field_simp [hS]; ring

private lemma prod_unitRoot_inv {M : Type*} [CommMonoid M] (S : ℕ) (g : ℂ → M) :
    ∏ k : Fin S, g ((unitRoot S k)⁻¹) = ∏ k : Fin S, g (unitRoot S k) := by
  simp_rw [unitRoot_inv_eq]
  exact Equiv.prod_comp (unitRootInvEquiv S) fun k ↦ g (unitRoot S k)

private lemma prod_X_sub_C_unitRoot {S : ℕ} (hS : 1 ≤ S) :
    ∏ k : Fin S, (X - C (unitRoot S k)) = (X : ℂ[X]) ^ S - 1 := by
  have hdeg_lt : (1 : ℂ[X]).degree < ((X : ℂ[X]) ^ S).degree := by
    rw [degree_one, degree_X_pow]; exact Nat.cast_pos.mpr hS
  have hmon_rhs : ((X : ℂ[X]) ^ S - 1).Monic := (monic_X_pow S).sub_of_left hdeg_lt
  have hdeg_rhs : ((X : ℂ[X]) ^ S - 1).degree = S := by
    rw [degree_sub_eq_left_of_degree_lt hdeg_lt, degree_X_pow]
  change Lagrange.nodal Finset.univ (unitRoot S) = X ^ S - 1
  refine Polynomial.eq_of_degree_le_of_eval_index_eq Finset.univ
    (unitRoot_injective S).injOn ?_ ?_ ?_ fun k _ ↦ ?_
  · simp
  · rw [Lagrange.degree_nodal, Finset.card_univ, Fintype.card_fin, hdeg_rhs]
  · rw [Lagrange.nodal_monic.leadingCoeff, hmon_rhs.leadingCoeff]
  · rw [Lagrange.eval_nodal_at_node (Finset.mem_univ k), eval_sub, eval_pow, eval_X, eval_one]
    have hpow : (unitRoot S k) ^ S = 1 := by
      have hS_ne : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hexp_arg : (S : ℂ) * (2 * (Real.pi : ℂ) * I * (k : ℂ) / (S : ℂ)) =
          (k.val : ℂ) * (2 * (Real.pi : ℂ) * I) := by field_simp [hS_ne]
      rw [unitRoot, ← exp_natCast_mul, hexp_arg]
      exact Complex.exp_nat_mul_two_pi_mul_I k.val
    rw [hpow, sub_self]

private lemma prod_norm_unitRoot_sub {S : ℕ} (hS : 1 ≤ S) (u : ℂ) :
    ∏ k : Fin S, ‖unitRoot S k - u‖ = ‖u ^ S - 1‖ := by
  have heval := congrArg (fun P : ℂ[X] ↦ ‖P.eval u‖) (prod_X_sub_C_unitRoot hS)
  simp only [eval_prod, eval_sub, eval_X, eval_C, eval_pow, eval_one, norm_prod] at heval
  simpa [norm_sub_rev] using heval

private lemma tendstoUniformlyOn_norm_pow_sub_one_rpow {K : Set ℂ} {u : ℂ → ℂ} {ρ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hu : ∀ z ∈ K, ‖u z‖ ≤ ρ) :
    TendstoUniformlyOn (fun (S : ℕ) (z : ℂ) ↦ ‖(u z) ^ S - 1‖ ^ ((S : ℝ)⁻¹))
      (fun _ ↦ (1 : ℝ)) atTop K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hlow := (tendsto_const_rpow_inv_atTop h1ρ).eventually (Metric.ball_mem_nhds 1 hε)
  have hhigh := (tendsto_const_rpow_inv_atTop two_pos).eventually (Metric.ball_mem_nhds 1 hε)
  filter_upwards [Filter.eventually_ge_atTop 1, hlow, hhigh] with S hS hSl hSh z hz
  have huS : ‖(u z) ^ S‖ ≤ ρ := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) (hu z hz) S).trans
      ((pow_le_pow_of_le_one hρ0 hρ1.le hS).trans_eq (pow_one ρ))
  have hge : 1 - ρ ≤ ‖(u z) ^ S - 1‖ := by
    have htri : ‖(1 : ℂ)‖ - ‖(u z) ^ S‖ ≤ ‖1 - (u z) ^ S‖ := norm_sub_norm_le 1 ((u z) ^ S)
    rw [norm_one, norm_sub_rev] at htri; linarith
  have hle : ‖(u z) ^ S - 1‖ ≤ 2 := by
    have htri : ‖(u z) ^ S - 1‖ ≤ ‖(u z) ^ S‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    rw [norm_one] at htri; linarith
  have hrpow_ge : (1 - ρ) ^ ((S : ℝ)⁻¹) ≤ ‖(u z) ^ S - 1‖ ^ ((S : ℝ)⁻¹) :=
    Real.rpow_le_rpow h1ρ.le hge (by positivity)
  have hrpow_le : ‖(u z) ^ S - 1‖ ^ ((S : ℝ)⁻¹) ≤ (2 : ℝ) ^ ((S : ℝ)⁻¹) :=
    Real.rpow_le_rpow (norm_nonneg _) hle (by positivity)
  rw [Real.dist_eq] at hSl hSh ⊢
  rw [abs_lt]
  constructor <;> linarith [abs_lt.mp hSl, abs_lt.mp hSh]

private lemma isBounded_closure_iff {A : Set ℂ} : IsBounded (closure A) ↔ IsBounded A :=
  ⟨fun h ↦ h.subset subset_closure, fun h ↦ by
    obtain ⟨R, hR⟩ := h.subset_closedBall 0
    exact isBounded_closedBall.subset (closure_minimal hR isClosed_closedBall)⟩

end PrivateHelpers

/-! ### Section 1: Closure Invariance, Exterior Conformal Capacity, and Bieberbach's Bound -/

section ClosureAndExteriorCapacity

/-- Closure invariance of `Complex.chebyshevNumber`: for every `n : ℕ` and `A : Set ℂ`,
`chebyshevNumber n (closure A) = chebyshevNumber n A`. -/
theorem chebyshevNumber_closure (n : ℕ) (A : Set ℂ) :
    chebyshevNumber n (closure A) = chebyshevNumber n A := by
  classical
  rw [chebyshevNumber_def, chebyshevNumber_def]
  have hcond : ((closure A).Nonempty ∧ IsBounded (closure A)) ↔ (A.Nonempty ∧ IsBounded A) :=
    and_congr closure_nonempty_iff isBounded_closure_iff
  have hset : {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧
        ∀ z ∈ closure A, ‖P.eval z‖ ≤ r} =
      {r : ℝ | 0 ≤ r ∧ ∃ P : ℂ[X], P.Monic ∧ P.natDegree = n ∧ ∀ z ∈ A, ‖P.eval z‖ ≤ r} := by
    ext r; refine and_congr_right fun _ ↦ exists_congr fun P ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun h z hz ↦ h z (subset_closure hz), fun h z hz ↦
        closure_minimal (s := A) (t := {w : ℂ | ‖P.eval w‖ ≤ r}) h
          (isClosed_le P.continuous.norm continuous_const) hz⟩
  by_cases h : A.Nonempty ∧ IsBounded A
  · simp [hcond.mpr h, h, hset]
  · simp [h]

/-- Closure invariance of `Complex.logCapacity`: for every `A : Set ℂ`,
`logCapacity (closure A) = logCapacity A`. -/
@[simp, grind =]
theorem logCapacity_closure (A : Set ℂ) : logCapacity (closure A) = logCapacity A := by
  classical
  rw [logCapacity_def, logCapacity_def]
  simp_rw [isBounded_closure_iff, chebyshevNumber_closure]

/-- The **exterior conformal capacity** (conformal radius at infinity) of a planar Jordan domain
`D : Set ℂ`, defined as the unique positive limit `lim_{w → ∞} exteriorConformalInv D w / w` when
`TauCeti.IsJordanDomain D`, and `0` otherwise. -/
noncomputable def exteriorConformalCapacity (D : Set ℂ) : ℝ := by
  classical
  exact if hD : TauCeti.IsJordanDomain D then
    (exteriorConformalInv_tendsto_div_id hD).choose
  else 0

/-- Definitional formula for `Complex.exteriorConformalCapacity`. -/
theorem exteriorConformalCapacity_def (D : Set ℂ) [Decidable (TauCeti.IsJordanDomain D)] :
    exteriorConformalCapacity D =
      if hD : TauCeti.IsJordanDomain D then
        (exteriorConformalInv_tendsto_div_id hD).choose
      else 0 := by
  unfold exteriorConformalCapacity; split_ifs <;> rfl

/-- When `D` is not a planar Jordan domain, `Complex.exteriorConformalCapacity D = 0`. -/
theorem exteriorConformalCapacity_of_not_isJordanDomain {D : Set ℂ}
    (hD : ¬ TauCeti.IsJordanDomain D) : exteriorConformalCapacity D = 0 := by
  classical rw [exteriorConformalCapacity_def, dite_eq_right hD]

/-- For every planar Jordan domain `D`, `0 < exteriorConformalCapacity D`. -/
theorem exteriorConformalCapacity_pos {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    0 < exteriorConformalCapacity D := by
  classical rw [exteriorConformalCapacity_def, dite_eq_left hD]
  exact (exteriorConformalInv_tendsto_div_id hD).choose_spec.1

/-- `Complex.exteriorConformalCapacity` is always nonnegative. -/
theorem exteriorConformalCapacity_nonneg (D : Set ℂ) : 0 ≤ exteriorConformalCapacity D := by
  by_cases hD : TauCeti.IsJordanDomain D
  · exact (exteriorConformalCapacity_pos hD).le
  · rw [exteriorConformalCapacity_of_not_isJordanDomain hD]

/-- Normalization at infinity of `Complex.exteriorConformalInv` in terms of
`Complex.exteriorConformalCapacity`. -/
theorem exteriorConformalInv_tendsto_div_id_exteriorConformalCapacity {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    Tendsto (fun w ↦ exteriorConformalInv D w / w) (cobounded ℂ)
      (𝓝 (exteriorConformalCapacity D : ℂ)) := by
  classical rw [exteriorConformalCapacity_def, dite_eq_left hD]
  exact (exteriorConformalInv_tendsto_div_id hD).choose_spec.2

/-- Normalization at infinity of `Complex.exteriorConformalMap` in terms of
`Complex.exteriorConformalCapacity`:
`exteriorConformalMap D z / z → (exteriorConformalCapacity D)⁻¹`. -/
theorem exteriorConformalMap_tendsto_div_id_inv_exteriorConformalCapacity {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    Tendsto (fun z ↦ exteriorConformalMap D z / z) (cobounded ℂ)
      (𝓝 ((exteriorConformalCapacity D)⁻¹ : ℂ)) := by
  obtain ⟨c, _, hφ_lim⟩ := exteriorConformalMap_tendsto_div_id hD
  have hψ_lim := exteriorConformalInv_tendsto_div_id_exteriorConformalCapacity hD
  have hγ_pos := exteriorConformalCapacity_pos hD
  have hψ_cb := tendsto_cobounded_of_tendsto_div_id' (ofReal_ne_zero.mpr hγ_pos.ne') hψ_lim
  have hcomp := (hφ_lim.comp hψ_cb).mul hψ_lim
  have h1 : Tendsto (fun _ : ℂ ↦ (1 : ℂ)) (cobounded ℂ)
      (𝓝 ((c : ℂ) * (exteriorConformalCapacity D : ℂ))) := by
    refine hcomp.congr' ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_gt_atTop 1),
      hψ_cb.eventually eventually_ne_zero_cobounded'] with w hw hψ_ne
    have hw_ne : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw; linarith
    have hw_compl : w ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt]; exact hw.le
    change (exteriorConformalMap D (exteriorConformalInv D w) / exteriorConformalInv D w) *
      (exteriorConformalInv D w / w) = 1
    rw [exteriorConformalInv_rightInvOn hD hw_compl]
    field_simp [hw_ne, hψ_ne]
  have hmul : (c : ℂ) * (exteriorConformalCapacity D : ℂ) = 1 :=
    tendsto_nhds_unique h1 tendsto_const_nhds
  have hc_eq : (c : ℂ) = ((exteriorConformalCapacity D)⁻¹ : ℂ) := by
    simpa [ofReal_inv] using eq_inv_of_mul_eq_one_left hmul
  rwa [← hc_eq]

/-- **Conformal capacity lower bound**: for every planar Jordan domain `D`,
`exteriorConformalCapacity D ≤ logCapacity (closure D)`. -/
theorem exteriorConformalCapacity_le_logCapacity_closure {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    exteriorConformalCapacity D ≤ logCapacity (closure D) := by
  classical
  have hbdd_cl : IsBounded (closure D) := hD.isCompact_closure.isBounded
  rw [logCapacity_def, ite_eq_left hbdd_cl]
  refine le_ciInf fun m ↦ ?_
  set n := m + 1
  obtain ⟨P, hPmon, hPdeg, hPr⟩ :=
    exists_monic_chebyshevPolynomial hD.isCompact_closure hD.nonempty.closure n
  set r := chebyshevNumber n (closure D)
  set ψ := exteriorConformalInv D
  set γ := exteriorConformalCapacity D
  have hγ_pos := exteriorConformalCapacity_pos hD
  let g : ℂ → ℂ := fun w ↦ P.eval (ψ w) / w ^ n
  have hw_ne_ball : ∀ w ∈ (ball (0 : ℂ) 1)ᶜ, w ^ n ≠ 0 := fun w hw ↦ by
    have : 1 ≤ ‖w‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hw
    exact pow_ne_zero n fun h0 ↦ by rw [h0, norm_zero] at this; linarith
  have hg_cont : ContinuousOn g (ball (0 : ℂ) 1)ᶜ :=
    (P.continuous.comp_continuousOn (exteriorConformalInv_continuousOn hD)).div
      (continuousOn_id.pow n) hw_ne_ball
  have hg_diff : DifferentiableOn ℂ g (closedBall (0 : ℂ) 1)ᶜ :=
    (P.differentiable.comp_differentiableOn (exteriorConformalInv_differentiableOn hD)).div
      (differentiableOn_id.pow n) fun w hw ↦
        hw_ne_ball w (compl_subset_compl.mpr ball_subset_closedBall hw)
  have hψ_lim := exteriorConformalInv_tendsto_div_id_exteriorConformalCapacity hD
  have hψ_cb := tendsto_cobounded_of_tendsto_div_id' (ofReal_ne_zero.mpr hγ_pos.ne') hψ_lim
  have hg_lim : Tendsto g (cobounded ℂ) (𝓝 ((γ ^ n : ℝ) : ℂ)) := by
    have hP_lim := (tendsto_eval_div_pow_cobounded' hPmon).comp hψ_cb
    rw [hPdeg] at hP_lim
    have hmul := hP_lim.mul (hψ_lim.pow n)
    rw [one_mul, ← ofReal_pow] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded',
      hψ_cb.eventually eventually_ne_zero_cobounded'] with w hw hψw
    change (P.eval (ψ w) / (ψ w) ^ n) * (ψ w / w) ^ n = P.eval (ψ w) / w ^ n
    rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero n hψw)]
  have hg_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖g ζ‖ ≤ r := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hψζ : ψ ζ ∈ closure D :=
      frontier_subset_closure ((exteriorConformalInv_bijOn_sphere hD).mapsTo hζ)
    simpa [g, norm_div, norm_pow, hζ1] using hPr (ψ ζ) hψζ
  have hbound := norm_le_of_forall_sphere_norm_le_exterior one_pos hg_cont hg_diff
    hg_lim.norm.isBoundedUnder_le hg_sph
  have hγn_le : γ ^ n ≤ r := by
    have hlim_norm := hg_lim.norm
    rw [norm_real, Real.norm_of_nonneg (pow_nonneg hγ_pos.le n)] at hlim_norm
    refine le_of_tendsto hlim_norm ?_
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with w hw
    exact hbound w hw
  exact (Real.pow_rpow_inv_natCast hγ_pos.le (Nat.succ_ne_zero m)).symm.trans_le
    (Real.rpow_le_rpow (pow_nonneg hγ_pos.le n) hγn_le (by positivity))

/-- **Bieberbach diameter upper bound for exterior conformal capacity**: for every planar Jordan
domain `D`, `exteriorConformalCapacity D ≤ Metric.diam D / 2`. -/
theorem exteriorConformalCapacity_le_div_two_diam {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    exteriorConformalCapacity D ≤ Metric.diam D / 2 := by
  set ψ := exteriorConformalInv D
  set γ := exteriorConformalCapacity D
  have hγ_pos := exteriorConformalCapacity_pos hD
  let F : ℂ → ℂ := fun w ↦ (ψ w - ψ (-w)) / (2 * w)
  have hneg_ball : MapsTo Neg.neg (ball (0 : ℂ) 1)ᶜ (ball (0 : ℂ) 1)ᶜ := fun w hw ↦ by
    simpa [mem_compl_iff, mem_ball_zero_iff] using hw
  have hneg_cball : MapsTo Neg.neg (closedBall (0 : ℂ) 1)ᶜ (closedBall (0 : ℂ) 1)ᶜ := fun w hw ↦ by
    simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw
  have hw2_ne : ∀ w ∈ (ball (0 : ℂ) 1)ᶜ, 2 * w ≠ 0 := fun w hw ↦ by
    have : 1 ≤ ‖w‖ := by simpa [mem_compl_iff, mem_ball_zero_iff] using hw
    exact mul_ne_zero two_ne_zero fun h0 ↦ by rw [h0, norm_zero] at this; linarith
  have hF_cont : ContinuousOn F (ball (0 : ℂ) 1)ᶜ :=
    ((exteriorConformalInv_continuousOn hD).sub
      ((exteriorConformalInv_continuousOn hD).comp continuousOn_neg hneg_ball)).div
      (continuousOn_const.mul continuousOn_id) hw2_ne
  have hF_diff : DifferentiableOn ℂ F (closedBall (0 : ℂ) 1)ᶜ :=
    ((exteriorConformalInv_differentiableOn hD).sub
      ((exteriorConformalInv_differentiableOn hD).comp differentiableOn_id.neg hneg_cball)).div
      (differentiableOn_const 2 |>.mul differentiableOn_id) fun w hw ↦
        hw2_ne w (compl_subset_compl.mpr ball_subset_closedBall hw)
  have hneg_cb : Tendsto (fun w : ℂ ↦ -w) (cobounded ℂ) (cobounded ℂ) := by
    rw [Filter.hasBasis_cobounded_norm.tendsto_right_iff]
    intro R _
    filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop R)] with w hw
    simpa using hw
  have hψ_lim := exteriorConformalInv_tendsto_div_id_exteriorConformalCapacity hD
  have hF_lim : Tendsto F (cobounded ℂ) (𝓝 (γ : ℂ)) := by
    have hsum := (hψ_lim.add (hψ_lim.comp hneg_cb)).const_mul (2⁻¹ : ℂ)
    have htarget : (2⁻¹ : ℂ) * ((γ : ℂ) + (γ : ℂ)) = (γ : ℂ) := by ring
    rw [htarget] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_ne_zero_cobounded'] with w hw
    change (2⁻¹ : ℂ) * (ψ w / w + ψ (-w) / (-w)) = (ψ w - ψ (-w)) / (2 * w)
    field_simp [hw]; ring
  have hF_sph : ∀ ζ ∈ sphere (0 : ℂ) 1, ‖F ζ‖ ≤ Metric.diam D / 2 := fun ζ hζ ↦ by
    have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hneg_ζ : -ζ ∈ sphere (0 : ℂ) 1 := by simp [hζ1]
    have h1 : ψ ζ ∈ closure D :=
      frontier_subset_closure ((exteriorConformalInv_bijOn_sphere hD).mapsTo hζ)
    have h2 : ψ (-ζ) ∈ closure D :=
      frontier_subset_closure ((exteriorConformalInv_bijOn_sphere hD).mapsTo hneg_ζ)
    have hdist : ‖ψ ζ - ψ (-ζ)‖ ≤ Metric.diam D := by
      rw [← dist_eq_norm, ← Metric.diam_closure]
      exact Metric.dist_le_diam_of_mem hD.isCompact_closure.isBounded h1 h2
    calc ‖F ζ‖ = ‖ψ ζ - ψ (-ζ)‖ / 2 := by simp [F, hζ1]
      _ ≤ Metric.diam D / 2 := by linarith
  have hbound := norm_le_of_forall_sphere_norm_le_exterior one_pos hF_cont hF_diff
    hF_lim.norm.isBoundedUnder_le hF_sph
  have hlim_norm := hF_lim.norm
  rw [norm_real, Real.norm_of_nonneg hγ_pos.le] at hlim_norm
  refine le_of_tendsto hlim_norm ?_
  filter_upwards [tendsto_norm_cobounded_atTop.eventually (eventually_ge_atTop 1)] with w hw
  exact hbound w hw

private noncomputable def jordanH (D : Set ℂ) (u : ℂ) : ℂ :=
  if u = 0 then (exteriorConformalCapacity D : ℂ) else u * exteriorConformalInv D u⁻¹

private lemma jordanH_continuousAt_zero {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ContinuousAt (jordanH D) 0 := by
  rw [← continuousWithinAt_compl_self, ContinuousWithinAt]
  have hcomp := (exteriorConformalInv_tendsto_div_id_exteriorConformalCapacity hD).comp
    tendsto_inv₀_nhdsNE_zero
  simpa [jordanH] using hcomp.congr' (eventually_nhdsWithin_of_forall fun u (hu : u ≠ 0) ↦ by
    simp [jordanH, hu, div_inv_eq_mul, mul_comm])

private lemma jordanH_differentiableOn_ball {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    DifferentiableOn ℂ (jordanH D) (ball (0 : ℂ) 1) := by
  refine (differentiableOn_compl_singleton_and_continuousAt_iff
    (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mp ⟨fun u ⟨hu_ball, hu_ne⟩ ↦ ?_,
      jordanH_continuousAt_zero hD⟩
  have hu_inv : u⁻¹ ∈ (closedBall (0 : ℂ) 1)ᶜ := by
    rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, norm_inv]
    exact one_lt_inv_iff₀.mpr ⟨norm_pos_iff.mpr hu_ne, mem_ball_zero_iff.mp hu_ball⟩
  have hda : DifferentiableAt ℂ (fun v : ℂ ↦ v * exteriorConformalInv D v⁻¹) u :=
    differentiableAt_id.mul (((exteriorConformalInv_differentiableOn hD).differentiableAt
      (isClosed_closedBall.isOpen_compl.mem_nhds hu_inv)).comp u (differentiableAt_id.inv hu_ne))
  have heq : jordanH D =ᶠ[𝓝 u] fun v : ℂ ↦ v * exteriorConformalInv D v⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hu_ne] with v hv; simp [jordanH, hv]
  exact (heq.differentiableAt_iff.mpr hda).differentiableWithinAt

private lemma jordanH_continuousOn_closedBall {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    ContinuousOn (jordanH D) (closedBall (0 : ℂ) 1) := by
  intro u hu
  rcases eq_or_ne u 0 with rfl | hu_ne
  · exact (jordanH_continuousAt_zero hD).continuousWithinAt
  · have hmap : ∀ v ∈ closedBall (0 : ℂ) 1 \ {0}, v⁻¹ ∈ (ball (0 : ℂ) 1)ᶜ := fun v ⟨hv1, hv0⟩ ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv]
      exact (one_le_inv₀ (norm_pos_iff.mpr hv0)).mpr (mem_closedBall_zero_iff.mp hv1)
    have hcw : ContinuousWithinAt (fun v : ℂ ↦ v * exteriorConformalInv D v⁻¹)
        (closedBall (0 : ℂ) 1 \ {0}) u :=
      continuousWithinAt_id.mul (((exteriorConformalInv_continuousOn hD) u⁻¹
        (hmap u ⟨hu, hu_ne⟩)).comp (continuousAt_inv₀ hu_ne).continuousWithinAt hmap)
    have hcw' : ContinuousWithinAt (jordanH D) (closedBall (0 : ℂ) 1 \ {0}) u :=
      hcw.congr (fun v hv ↦ by have hv0 : v ≠ 0 := hv.2; simp [jordanH, hv0])
        (by simp [jordanH, hu_ne])
    rwa [ContinuousWithinAt, ← hu_ne.nhdsWithin_sdiff_singleton]

private lemma prod_norm_sub_jordanNodeAux (D : Set ℂ) (S : ℕ) (z : ℂ) :
    ∏ k : Fin S, ‖z - exteriorConformalInv D (unitRoot S k)‖ =
      ∏ k : Fin S, ‖unitRoot S k * z - jordanH D (unitRoot S k)‖ := by
  rw [← prod_unitRoot_inv S (fun u ↦ ‖z - exteriorConformalInv D u‖)]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  have hu_norm : ‖unitRoot S k‖ = 1 := norm_unitRoot S k
  have hu_ne : unitRoot S k ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  calc ‖z - exteriorConformalInv D (unitRoot S k)⁻¹‖
      = ‖unitRoot S k‖ * ‖z - exteriorConformalInv D (unitRoot S k)⁻¹‖ := by rw [hu_norm, one_mul]
    _ = ‖unitRoot S k * (z - exteriorConformalInv D (unitRoot S k)⁻¹)‖ := (norm_mul _ _).symm
    _ = ‖unitRoot S k * z - jordanH D (unitRoot S k)‖ := by simp [jordanH, hu_ne, mul_sub]

private noncomputable def jordanQ (D : Set ℂ) (z : ℂ) : ℂ → ℂ :=
  dslope (fun u ↦ u * z - jordanH D u) (exteriorConformalMap D z)⁻¹

private lemma jordanQ_props {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) {z : ℂ}
    (hz : z ∈ (closure D)ᶜ) :
    (∀ u, (u - (exteriorConformalMap D z)⁻¹) * jordanQ D z u = u * z - jordanH D u) ∧
      (∀ u ∈ closedBall (0 : ℂ) 1, jordanQ D z u ≠ 0) ∧
      Real.circleAverage (fun u ↦ Real.log ‖jordanQ D z u‖) 0 1 =
        Real.log (exteriorConformalCapacity D * ‖exteriorConformalMap D z‖) := by
  set γ := exteriorConformalCapacity D
  set φ := exteriorConformalMap D
  set ψ := exteriorConformalInv D
  set w := φ z
  set u₀ := w⁻¹
  let G : ℂ → ℂ := fun u ↦ u * z - jordanH D u
  have hγ_pos := exteriorConformalCapacity_pos hD
  have hz_complD : z ∈ Dᶜ := compl_subset_compl.mpr subset_closure hz
  have hw_cball : w ∈ (closedBall (0 : ℂ) 1)ᶜ :=
    (exteriorConformalMap_bijOn_compl_closure hD).mapsTo hz
  have hw_gt : 1 < ‖w‖ := by simpa [mem_compl_iff, mem_closedBall_zero_iff] using hw_cball
  have hw_ne' : w ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hw_gt; linarith
  have hu₀_ne : u₀ ≠ 0 := inv_ne_zero hw_ne'
  have hu₀_ball : u₀ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; dsimp only [u₀]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ hw_gt
  have hψw : ψ w = z := exteriorConformalInv_leftInvOn hD hz_complD
  have hGu₀ : G u₀ = 0 := by
    dsimp only [G, jordanH, u₀]
    rw [ite_eq_right hu₀_ne, inv_inv]
    change w⁻¹ * z - w⁻¹ * ψ w = 0
    rw [hψw, sub_self]
  have hfact : ∀ u, (u - u₀) * jordanQ D z u = G u := fun u ↦ sub_smul_dslope_of_zero hGu₀ u
  have hG_diff : DifferentiableOn ℂ G (ball (0 : ℂ) 1) :=
    (differentiableOn_id.mul_const z).sub (jordanH_differentiableOn_ball hD)
  have hG_cont : ContinuousOn G (closedBall (0 : ℂ) 1) :=
    (continuousOn_id.mul continuousOn_const).sub (jordanH_continuousOn_closedBall hD)
  have hQ_diff : DifferentiableOn ℂ (jordanQ D z) (ball (0 : ℂ) 1) :=
    (differentiableOn_dslope (isOpen_ball.mem_nhds hu₀_ball)).mpr hG_diff
  have hQ_cont : ContinuousOn (jordanQ D z) (closedBall (0 : ℂ) 1) :=
    (continuousOn_dslope (Filter.mem_of_superset (isOpen_ball.mem_nhds hu₀_ball)
      ball_subset_closedBall)).mpr
      ⟨hG_cont, hG_diff.differentiableAt (isOpen_ball.mem_nhds hu₀_ball)⟩
  have hderiv_G : deriv G u₀ = w * deriv ψ w := by
    have hψ_da : HasDerivAt ψ (deriv ψ w) w :=
      ((exteriorConformalInv_differentiableOn hD).differentiableAt
        (isClosed_closedBall.isOpen_compl.mem_nhds hw_cball)).hasDerivAt
    have hψ_da' : HasDerivAt ψ (deriv ψ w) u₀⁻¹ := by simpa [u₀] using hψ_da
    have hinv_da : HasDerivAt Inv.inv (-(u₀ ^ 2)⁻¹) u₀ := hasDerivAt_inv hu₀_ne
    have hcomp_da : HasDerivAt (fun v : ℂ ↦ z - ψ v⁻¹) (0 - deriv ψ w * -(u₀ ^ 2)⁻¹) u₀ :=
      (hasDerivAt_const u₀ z).sub (hψ_da'.comp u₀ hinv_da)
    have hmul_da : HasDerivAt (fun v : ℂ ↦ v * (z - ψ v⁻¹))
        (1 * (z - ψ u₀⁻¹) + u₀ * (0 - deriv ψ w * -(u₀ ^ 2)⁻¹)) u₀ :=
      (hasDerivAt_id u₀).mul hcomp_da
    have hval : (1 : ℂ) * (z - ψ u₀⁻¹) + u₀ * (0 - deriv ψ w * -(u₀ ^ 2)⁻¹) =
        w * deriv ψ w := by
      have hu₀w : u₀⁻¹ = w := inv_inv w
      rw [hu₀w, hψw, sub_self, mul_zero, zero_add, zero_sub]
      dsimp [u₀]; field_simp [hw_ne']
    rw [hval] at hmul_da
    have heq : G =ᶠ[𝓝 u₀] fun v : ℂ ↦ v * (z - ψ v⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hu₀_ne] with v hv
      simp [G, jordanH, hv, ψ, mul_sub]
    exact (hmul_da.congr_of_eventuallyEq heq).deriv
  have hQ_ne : ∀ u ∈ closedBall (0 : ℂ) 1, jordanQ D z u ≠ 0 := fun u hu hQu ↦ by
    rcases eq_or_ne u u₀ with rfl | hne
    · change dslope G u₀ u₀ = 0 at hQu
      rw [dslope_same, hderiv_G] at hQu
      exact mul_ne_zero hw_ne' (exteriorConformalInv_deriv_ne_zero hD hw_cball) hQu
    · have hGu : G u = 0 := by rw [← hfact u, hQu, mul_zero]
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [G, jordanH, hγ_pos.ne'] at hGu
      · simp only [G, jordanH, hu0, ↓reduceIte] at hGu
        have hsub0 : z - ψ u⁻¹ = 0 :=
          (mul_eq_zero.mp (by rw [mul_sub]; exact hGu)).resolve_left hu0
        have hψ_eq : ψ u⁻¹ = ψ w := by rw [← sub_eq_zero.mp hsub0, hψw]
        have hu_inv_compl : u⁻¹ ∈ (ball (0 : ℂ) 1)ᶜ := by
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv]
          exact (one_le_inv₀ (norm_pos_iff.mpr hu0)).mpr (mem_closedBall_zero_iff.mp hu)
        have hw_compl : w ∈ (ball (0 : ℂ) 1)ᶜ :=
          compl_subset_compl.mpr ball_subset_closedBall hw_cball
        have hinv_eq : u⁻¹ = w :=
          (exteriorConformalInv_bijOn_compl_ball hD).injOn hu_inv_compl hw_compl hψ_eq
        exact hne (by rw [← inv_inv u, hinv_eq])
  have hQ0 : ‖jordanQ D z 0‖ = γ * ‖w‖ := by
    have h0 := hfact 0
    simp only [zero_sub, G, zero_mul, jordanH, ↓reduceIte, neg_mul] at h0
    have hQ0_eq : jordanQ D z 0 = (γ : ℂ) * w := by
      have h1 : u₀ * jordanQ D z 0 = (γ : ℂ) := neg_inj.mp h0
      dsimp [u₀] at h1
      calc jordanQ D z 0 = w * (w⁻¹ * jordanQ D z 0) := by field_simp [hw_ne']
        _ = (γ : ℂ) * w := by rw [h1, mul_comm]
    rw [hQ0_eq, norm_mul, norm_real, Real.norm_of_nonneg hγ_pos.le]
  have hQ_anal : AnalyticOnNhd ℂ (jordanQ D z) (ball (0 : ℂ) 1) :=
    hQ_diff.analyticOnNhd isOpen_ball
  have hharm : InnerProductSpace.HarmonicContOnCl (fun u ↦ Real.log ‖jordanQ D z u‖)
      (ball (0 : ℂ) |1|) := by
    rw [abs_one]
    refine ⟨fun u hu ↦ AnalyticAt.harmonicAt_log_norm (hQ_anal u hu)
      (hQ_ne u (ball_subset_closedBall hu)), ?_⟩
    rw [closure_ball 0 one_ne_zero]
    exact hQ_cont.norm.log fun u hu ↦ norm_ne_zero_iff.mpr (hQ_ne u hu)
  have havg := hharm.circleAverage_eq
  rw [hQ0] at havg
  exact ⟨hfact, hQ_ne, havg⟩

private lemma continuousOn_log_norm_jordanQ_circleMap {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {K : Set ℂ} (hsub : K ⊆ (closure D)ᶜ) :
    ContinuousOn
      (Function.uncurry fun (z : ℂ) (θ : ℝ) ↦ Real.log ‖jordanQ D z (circleMap 0 1 θ)‖)
      (K ×ˢ Set.Icc 0 (2 * Real.pi)) := by
  set φ := exteriorConformalMap D
  set ψ := exteriorConformalInv D
  have hK_complD : K ⊆ Dᶜ := hsub.trans (compl_subset_compl.mpr subset_closure)
  have hφ_contK : ContinuousOn φ K := (exteriorConformalMap_continuousOn hD).mono hK_complD
  have hw_gt : ∀ z ∈ K, 1 < ‖φ z‖ := fun z hz ↦ by
    simpa [mem_compl_iff, mem_closedBall_zero_iff] using
      (exteriorConformalMap_bijOn_compl_closure hD).mapsTo (hsub hz)
  have hw_ne : ∀ z ∈ K, φ z ≠ 0 := fun z hz h0 ↦ by
    have := hw_gt z hz; rw [h0, norm_zero] at this; linarith
  have hcmap : Continuous (fun p : ℂ × ℝ ↦ circleMap 0 1 p.2) :=
    (continuous_circleMap 0 1).comp continuous_snd
  have hcmap_inv_mem : ∀ p : ℂ × ℝ, (circleMap 0 1 p.2)⁻¹ ∈ (ball (0 : ℂ) 1)ᶜ := fun p ↦ by
    rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv, norm_circleMap_zero, abs_one, inv_one]
  have hψ_comp : ContinuousOn (fun p : ℂ × ℝ ↦ ψ (circleMap 0 1 p.2)⁻¹)
      (K ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (exteriorConformalInv_continuousOn hD).comp
      (hcmap.inv₀ fun _ ↦ circleMap_ne_center one_ne_zero).continuousOn
      fun p _ ↦ hcmap_inv_mem p
  have hφ_inv_comp : ContinuousOn (fun p : ℂ × ℝ ↦ (φ p.1)⁻¹)
      (K ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    (hφ_contK.comp continuousOn_fst fun p (hp : p ∈ K ×ˢ _) ↦ hp.1).inv₀
      fun p hp ↦ hw_ne p.1 hp.1
  have hden_ne : ∀ p ∈ K ×ˢ Set.Icc 0 (2 * Real.pi), circleMap 0 1 p.2 - (φ p.1)⁻¹ ≠ 0 := by
    intro p hp h0
    have h1 : ‖circleMap 0 1 p.2‖ = 1 := by simp [norm_circleMap_zero]
    have h2 : ‖(φ p.1)⁻¹‖ < 1 := by
      rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hw_gt p.1 hp.1)
    rw [sub_eq_zero.mp h0] at h1; linarith
  let q : ℂ × ℝ → ℂ := fun p ↦
    (circleMap 0 1 p.2 - (φ p.1)⁻¹)⁻¹ *
      (circleMap 0 1 p.2 * (p.1 - ψ (circleMap 0 1 p.2)⁻¹))
  have hq_cont : ContinuousOn q (K ×ˢ Set.Icc 0 (2 * Real.pi)) :=
    ((hcmap.continuousOn.sub hφ_inv_comp).inv₀ hden_ne).mul
      (hcmap.continuousOn.mul (continuousOn_fst.sub hψ_comp))
  have hq_eq : ∀ p ∈ K ×ˢ Set.Icc 0 (2 * Real.pi), jordanQ D p.1 (circleMap 0 1 p.2) = q p := by
    intro p hp
    have hden := hden_ne p hp
    have hc0 : circleMap 0 1 p.2 ≠ 0 := circleMap_ne_center one_ne_zero
    have hmul_eq := (jordanQ_props hD (hsub hp.1)).1 (circleMap 0 1 p.2)
    have hG_val : circleMap 0 1 p.2 * p.1 - jordanH D (circleMap 0 1 p.2) =
        circleMap 0 1 p.2 * (p.1 - ψ (circleMap 0 1 p.2)⁻¹) := by
      simp [jordanH, hc0, ψ, mul_sub]
    rw [hG_val] at hmul_eq
    calc jordanQ D p.1 (circleMap 0 1 p.2)
        = (circleMap 0 1 p.2 - (φ p.1)⁻¹)⁻¹ *
            ((circleMap 0 1 p.2 - (φ p.1)⁻¹) * jordanQ D p.1 (circleMap 0 1 p.2)) := by
          rw [inv_mul_cancel_left₀ hden]
      _ = q p := by rw [hmul_eq]
  have hQ_prod_cont : ContinuousOn (fun p : ℂ × ℝ ↦ jordanQ D p.1 (circleMap 0 1 p.2))
      (K ×ˢ Set.Icc 0 (2 * Real.pi)) := hq_cont.congr hq_eq
  exact hQ_prod_cont.norm.log fun p hp ↦ norm_ne_zero_iff.mpr
    ((jordanQ_props hD (hsub hp.1)).2.1 (circleMap 0 1 p.2)
      (sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one p.2)))

/-- Uniform root-asymptotics of nodal polynomials at exterior conformal images of roots of unity
on compact subsets of `(closure D)ᶜ` for any planar Jordan domain `D`. -/
theorem tendstoUniformlyOn_jordanNode_compl_closure {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ (closure D)ᶜ) :
    TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦
        (∏ k : Fin S, ‖z - exteriorConformalInv D
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))‖) ^ ((S : ℝ)⁻¹))
      (fun z : ℂ ↦ exteriorConformalCapacity D * ‖exteriorConformalMap D z‖)
      atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact tendstoUniformlyOn_empty
  set γ := exteriorConformalCapacity D
  set φ := exteriorConformalMap D
  have hγ_pos := exteriorConformalCapacity_pos hD
  have hK_complD : K ⊆ Dᶜ := hsub.trans (compl_subset_compl.mpr subset_closure)
  have hφ_contK : ContinuousOn φ K := (exteriorConformalMap_continuousOn hD).mono hK_complD
  have hw_gt : ∀ z ∈ K, 1 < ‖φ z‖ := fun z hz ↦ by
    simpa [mem_compl_iff, mem_closedBall_zero_iff] using
      (exteriorConformalMap_bijOn_compl_closure hD).mapsTo (hsub hz)
  have hw_ne : ∀ z ∈ K, φ z ≠ 0 := fun z hz h0 ↦ by
    have := hw_gt z hz; rw [h0, norm_zero] at this; linarith
  have hu_cont : ContinuousOn (fun z : ℂ ↦ ‖(φ z)⁻¹‖) K := (hφ_contK.inv₀ hw_ne).norm
  obtain ⟨z_max, hz_max_mem, hz_max⟩ := hK.exists_isMaxOn hKne hu_cont
  set ρ : ℝ := ‖(φ z_max)⁻¹‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ1 : ρ < 1 := by
    dsimp only [ρ]; rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hw_gt z_max hz_max_mem)
  have hu_le_ρ : ∀ z ∈ K, ‖(φ z)⁻¹‖ ≤ ρ := fun z hz ↦ hz_max hz
  let f : ℂ → ℝ → ℝ := fun z θ ↦ Real.log ‖jordanQ D z (circleMap 0 1 θ)‖
  have hriem := tendstoUniformlyOn_riemannSum hK Real.two_pi_pos
    (continuousOn_log_norm_jordanQ_circleMap hD hsub)
  have hlim_eq : ∀ z ∈ K,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f z θ = Real.log (γ * ‖φ z‖) := by
    intro z hz
    rw [← (jordanQ_props hD (hsub hz)).2.2, Real.circleAverage_def, smul_eq_mul]
  have hriem' : TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦ (S : ℝ)⁻¹ * ∑ k : Fin S, Real.log ‖jordanQ D z (unitRoot S k)‖)
      (fun z : ℂ ↦ Real.log (γ * ‖φ z‖)) atTop K := by
    refine (hriem.congr_right hlim_eq).congr ?_
    exact Eventually.of_forall fun S z _ ↦ by simp_rw [unitRoot_eq_circleMap]
  have hlog_cont : ContinuousOn (fun z : ℂ ↦ Real.log (γ * ‖φ z‖)) K :=
    (continuousOn_const.mul hφ_contK.norm).log fun z hz ↦
      mul_ne_zero hγ_pos.ne' (norm_ne_zero_iff.mpr (hw_ne z hz))
  have hexp := (tendstoUniformlyOn_exp hK hlog_cont hriem').congr_right fun z hz ↦
    Real.exp_log (mul_pos hγ_pos (zero_lt_one.trans (hw_gt z hz)))
  have hpow1 := tendstoUniformlyOn_norm_pow_sub_one_rpow hρ0 hρ1 hu_le_ρ
  have hprod := (tendstoUniformlyOn_mul_of_continuousOn hK continuousOn_const
    (continuousOn_const.mul hφ_contK.norm) hpow1 hexp).congr_right fun z _ ↦ one_mul _
  refine hprod.congr ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S hS z hz
  symm
  change (∏ k : Fin S, ‖z - exteriorConformalInv D (unitRoot S k)‖) ^ ((S : ℝ)⁻¹) = _
  rw [prod_norm_sub_jordanNodeAux]
  have hfact_prod : ∏ k : Fin S, ‖unitRoot S k * z - jordanH D (unitRoot S k)‖ =
      ‖((φ z)⁻¹) ^ S - 1‖ * ∏ k : Fin S, ‖jordanQ D z (unitRoot S k)‖ := by
    have h1 : ∀ k : Fin S, ‖unitRoot S k * z - jordanH D (unitRoot S k)‖ =
        ‖unitRoot S k - (φ z)⁻¹‖ * ‖jordanQ D z (unitRoot S k)‖ := fun k ↦ by
      rw [← norm_mul, (jordanQ_props hD (hsub hz)).1 (unitRoot S k)]
    simp_rw [h1, Finset.prod_mul_distrib, prod_norm_unitRoot_sub hS]
  rw [hfact_prod, Real.mul_rpow (norm_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)]
  congr 1
  have hpos_k : ∀ k : Fin S, 0 < ‖jordanQ D z (unitRoot S k)‖ := fun k ↦
    norm_pos_iff.mpr ((jordanQ_props hD (hsub hz)).2.1 _
      (sphere_subset_closedBall (unitRoot_mem_sphere S k)))
  rw [← Real.exp_log (Finset.prod_pos fun k _ ↦ hpos_k k),
    Real.log_prod fun k _ ↦ (hpos_k k).ne', ← Real.exp_mul, mul_comm]

/-- Uniform root-asymptotics of nodal polynomials at exterior conformal images of roots of unity
on compact subsets of the interior `D` for any planar Jordan domain `D`. -/
theorem tendstoUniformlyOn_jordanNode_interior {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) {K : Set ℂ} (hK : IsCompact K) (hsub : K ⊆ D) :
    TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦
        (∏ k : Fin S, ‖z - exteriorConformalInv D
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))‖) ^ ((S : ℝ)⁻¹))
      (fun _ : ℂ ↦ exteriorConformalCapacity D)
      atTop K := by
  rcases K.eq_empty_or_nonempty with rfl | _
  · exact tendstoUniformlyOn_empty
  set γ := exteriorConformalCapacity D
  set ψ := exteriorConformalInv D
  have hγ_pos := exteriorConformalCapacity_pos hD
  let G : ℂ → ℂ → ℂ := fun z u ↦ u * z - jordanH D u
  have hG_props : ∀ z ∈ K,
      (∀ u ∈ closedBall (0 : ℂ) 1, G z u ≠ 0) ∧
      Real.circleAverage (fun u ↦ Real.log ‖G z u‖) 0 1 = Real.log γ := by
    intro z hz
    have hzD : z ∈ D := hsub hz
    have hG_ne : ∀ u ∈ closedBall (0 : ℂ) 1, G z u ≠ 0 := fun u hu hGu ↦ by
      rcases eq_or_ne u 0 with rfl | hu0
      · simp [G, jordanH, hγ_pos.ne'] at hGu
      · simp only [G, jordanH, hu0, ↓reduceIte] at hGu
        have hsub0 : z - ψ u⁻¹ = 0 :=
          (mul_eq_zero.mp (by rw [mul_sub]; exact hGu)).resolve_left hu0
        have hu_inv_compl : u⁻¹ ∈ (ball (0 : ℂ) 1)ᶜ := by
          rw [mem_compl_iff, mem_ball_zero_iff, not_lt, norm_inv]
          exact (one_le_inv₀ (norm_pos_iff.mpr hu0)).mpr (mem_closedBall_zero_iff.mp hu)
        have hψ_mem : ψ u⁻¹ ∈ Dᶜ :=
          (exteriorConformalInv_bijOn_compl_ball hD).mapsTo hu_inv_compl
        exact hψ_mem (sub_eq_zero.mp hsub0 ▸ hzD)
    have hG_diff : DifferentiableOn ℂ (G z) (ball (0 : ℂ) 1) :=
      (differentiableOn_id.mul_const z).sub (jordanH_differentiableOn_ball hD)
    have hG_cont : ContinuousOn (G z) (closedBall (0 : ℂ) 1) :=
      (continuousOn_id.mul continuousOn_const).sub (jordanH_continuousOn_closedBall hD)
    have hG_anal : AnalyticOnNhd ℂ (G z) (ball (0 : ℂ) 1) := hG_diff.analyticOnNhd isOpen_ball
    have hharm : InnerProductSpace.HarmonicContOnCl (fun u ↦ Real.log ‖G z u‖)
        (ball (0 : ℂ) |1|) := by
      rw [abs_one]
      refine ⟨fun u hu ↦ AnalyticAt.harmonicAt_log_norm (hG_anal u hu)
        (hG_ne u (ball_subset_closedBall hu)), ?_⟩
      rw [closure_ball 0 one_ne_zero]
      exact hG_cont.norm.log fun u hu ↦ norm_ne_zero_iff.mpr (hG_ne u hu)
    have havg := hharm.circleAverage_eq
    have hG0 : ‖G z 0‖ = γ := by
      simp [G, jordanH, Real.norm_of_nonneg hγ_pos.le]
      rfl
    rw [hG0] at havg
    exact ⟨hG_ne, havg⟩
  let f : ℂ → ℝ → ℝ := fun z θ ↦ Real.log ‖G z (circleMap 0 1 θ)‖
  have hf_cont : ContinuousOn (Function.uncurry f) (K ×ˢ Set.Icc 0 (2 * Real.pi)) := by
    have hcmap : Continuous (fun p : ℂ × ℝ ↦ circleMap 0 1 p.2) :=
      (continuous_circleMap 0 1).comp continuous_snd
    have hcmap_mem : ∀ p : ℂ × ℝ, circleMap 0 1 p.2 ∈ closedBall (0 : ℂ) 1 := fun p ↦
      sphere_subset_closedBall (circleMap_mem_sphere 0 zero_le_one p.2)
    have hG_prod : ContinuousOn (fun p : ℂ × ℝ ↦ G p.1 (circleMap 0 1 p.2))
        (K ×ˢ Set.Icc 0 (2 * Real.pi)) :=
      (hcmap.continuousOn.mul continuousOn_fst).sub
        ((jordanH_continuousOn_closedBall hD).comp hcmap.continuousOn fun p _ ↦ hcmap_mem p)
    exact hG_prod.norm.log fun p hp ↦
      norm_ne_zero_iff.mpr ((hG_props p.1 hp.1).1 (circleMap 0 1 p.2) (hcmap_mem p))
  have hriem := tendstoUniformlyOn_riemannSum hK Real.two_pi_pos hf_cont
  have hlim_eq : ∀ z ∈ K,
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f z θ = Real.log γ := by
    intro z hz
    rw [← (hG_props z hz).2, Real.circleAverage_def, smul_eq_mul]
  have hriem' : TendstoUniformlyOn
      (fun (S : ℕ) (z : ℂ) ↦ (S : ℝ)⁻¹ * ∑ k : Fin S, Real.log ‖G z (unitRoot S k)‖)
      (fun _ : ℂ ↦ Real.log γ) atTop K := by
    refine (hriem.congr_right hlim_eq).congr ?_
    exact Eventually.of_forall fun S z _ ↦ by simp_rw [f, unitRoot_eq_circleMap]
  have hexp := (tendstoUniformlyOn_exp hK continuousOn_const hriem').congr_right fun _ _ ↦
    Real.exp_log hγ_pos
  refine hexp.congr ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with S _ z hz
  symm
  change (∏ k : Fin S, ‖z - exteriorConformalInv D (unitRoot S k)‖) ^ ((S : ℝ)⁻¹) = _
  rw [prod_norm_sub_jordanNodeAux]
  have hpos_k : ∀ k : Fin S, 0 < ‖G z (unitRoot S k)‖ := fun k ↦
    norm_pos_iff.mpr ((hG_props z hz).1 _ (sphere_subset_closedBall (unitRoot_mem_sphere S k)))
  rw [← Real.exp_log (Finset.prod_pos fun k _ ↦ hpos_k k),
    Real.log_prod fun k _ ↦ (hpos_k k).ne', ← Real.exp_mul, mul_comm]

private def jordanSublevelOpen (D : Set ℂ) (r : ℝ) : Set ℂ :=
  (Dᶜ ∩ {z : ℂ | r ≤ ‖exteriorConformalMap D z‖})ᶜ

private lemma jordanSublevelOpen_props {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) {r : ℝ}
    (hr : 1 < r) :
    IsOpen (jordanSublevelOpen D r) ∧
    IsBounded (jordanSublevelOpen D r) ∧
    closure D ⊆ jordanSublevelOpen D r ∧
    frontier (jordanSublevelOpen D r) ⊆ exteriorConformalInv D '' sphere (0 : ℂ) r := by
  have hclosed_compl : IsClosed (Dᶜ ∩ {z : ℂ | r ≤ ‖exteriorConformalMap D z‖}) := by
    have hpre := (exteriorConformalMap_continuousOn hD).norm.preimage_isClosed_of_isClosed
      hD.isOpen.isClosed_compl (isClosed_Ici (a := r))
    convert hpre using 1
    ext z; simp
  have hopen : IsOpen (jordanSublevelOpen D r) := hclosed_compl.isOpen_compl
  have hcl_sub : closure D ⊆ jordanSublevelOpen D r := by
    rintro z hz ⟨hzDc, hrz⟩
    change r ≤ ‖exteriorConformalMap D z‖ at hrz
    have hz_fr : z ∈ frontier D := by rw [frontier, hD.isOpen.interior_eq]; exact ⟨hz, hzDc⟩
    have h1 : ‖exteriorConformalMap D z‖ = 1 :=
      mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hz_fr)
    linarith
  have hbdd : IsBounded (jordanSublevelOpen D r) := by
    let A : Set ℂ := closedBall (0 : ℂ) r \ ball (0 : ℂ) 1
    have hA_comp : IsCompact A := (isCompact_closedBall 0 r).diff isOpen_ball
    have himg_comp : IsCompact (exteriorConformalInv D '' A) :=
      hA_comp.image_of_continuousOn
        ((exteriorConformalInv_continuousOn hD).mono fun _ hw ↦ hw.2)
    refine (hD.isBounded.union himg_comp.isBounded).subset fun z hz ↦ ?_
    by_cases hzD : z ∈ D
    · exact Or.inl hzD
    · refine Or.inr ⟨exteriorConformalMap D z, ⟨?_, ?_⟩, exteriorConformalInv_leftInvOn hD hzD⟩
      · rw [mem_closedBall_zero_iff]
        exact le_of_not_ge fun hge ↦ hz ⟨hzD, hge⟩
      · exact (exteriorConformalMap_bijOn_compl hD).mapsTo hzD
  have hfront : frontier (jordanSublevelOpen D r) ⊆
      exteriorConformalInv D '' sphere (0 : ℂ) r := by
    intro z hz
    rw [hopen.frontier_eq] at hz
    obtain ⟨hz_cl, hz_not⟩ := hz
    have hz_in : z ∈ Dᶜ ∩ {z : ℂ | r ≤ ‖exteriorConformalMap D z‖} :=
      Classical.not_not.mp hz_not
    obtain ⟨hzDc, hrz⟩ := hz_in
    change r ≤ ‖exteriorConformalMap D z‖ at hrz
    have hz_eq : ‖exteriorConformalMap D z‖ = r := by
      refine le_antisymm (by_contra fun hnot ↦ ?_) hrz
      push Not at hnot
      have hz_clc : z ∈ (closure D)ᶜ := fun hzcl ↦ by
        have hz_fr : z ∈ frontier D := by rw [frontier, hD.isOpen.interior_eq]; exact ⟨hzcl, hzDc⟩
        have h1 : ‖exteriorConformalMap D z‖ = 1 :=
          mem_sphere_zero_iff_norm.mp ((exteriorConformalMap_bijOn_frontier hD).mapsTo hz_fr)
        linarith
      let V : Set ℂ := (closure D)ᶜ ∩ (fun w ↦ ‖exteriorConformalMap D w‖) ⁻¹' Set.Ioi r
      have hV_open : IsOpen V := by
        have h := ((exteriorConformalMap_continuousOn hD).mono
          (compl_subset_compl.mpr subset_closure)).norm.isOpen_inter_preimage
          isClosed_closure.isOpen_compl (isOpen_Ioi (a := r))
        simpa [V, inter_comm] using h
      obtain ⟨w, hwV, hwU⟩ := _root_.mem_closure_iff.mp hz_cl V hV_open ⟨hz_clc, hnot⟩
      exact hwU ⟨compl_subset_compl.mpr subset_closure hwV.1, le_of_lt hwV.2⟩
    exact ⟨exteriorConformalMap D z, mem_sphere_zero_iff_norm.mpr hz_eq,
      exteriorConformalInv_leftInvOn hD hzDc⟩
  exact ⟨hopen, hbdd, hcl_sub, hfront⟩

private lemma logCapacity_closure_le_exteriorConformalCapacity {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    logCapacity (closure D) ≤ exteriorConformalCapacity D := by
  set γ := exteriorConformalCapacity D
  have hγ_pos := exteriorConformalCapacity_pos hD
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set r : ℝ := 1 + ε / (2 * γ)
  have hr : 1 < r := lt_add_of_pos_right 1 (by positivity)
  let Γ : Set ℂ := exteriorConformalInv D '' sphere (0 : ℂ) r
  have hΓ_comp : IsCompact Γ := (isCompact_sphere 0 r).image_of_continuousOn
    ((exteriorConformalInv_continuousOn hD).mono fun w hw ↦ by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.mp hw]; exact hr.le)
  have hΓ_sub : Γ ⊆ (closure D)ᶜ := by
    rintro _ ⟨w, hw, rfl⟩
    exact (exteriorConformalInv_bijOn_compl_closedBall hD).mapsTo (by
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le, mem_sphere_zero_iff_norm.mp hw]
      exact hr)
  have htend := tendstoUniformlyOn_jordanNode_compl_closure hD hΓ_comp hΓ_sub
  rw [Metric.tendstoUniformlyOn_iff] at htend
  obtain ⟨S, hS1, hS_unif⟩ := (Filter.eventually_ge_atTop 1 |>.and
    (htend (ε / 2) (half_pos hε))).exists
  have hS_pos : (0 : ℝ) < (S : ℝ) := Nat.cast_pos.mpr hS1
  let P : ℂ[X] := ∏ k : Fin S,
    (X - C (exteriorConformalInv D (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))))
  have hP_mon : P.Monic := monic_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _
  have hP_deg : P.natDegree = S := by
    rw [natDegree_prod_of_monic _ _ fun k _ ↦ monic_X_sub_C _]; simp
  obtain ⟨_, hU_bdd, hcl_sub, hU_front⟩ := jordanSublevelOpen_props hD hr
  have hΓ_bound : ∀ z ∈ Γ, ‖P.eval z‖ ≤ (γ + ε) ^ S := by
    rintro _ ⟨w, hw, rfl⟩
    set z := exteriorConformalInv D w
    have hw_compl : w ∈ (ball (0 : ℂ) 1)ᶜ := by
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt, mem_sphere_zero_iff_norm.mp hw]; exact hr.le
    have hφz : ‖exteriorConformalMap D z‖ = r := by
      rw [exteriorConformalInv_rightInvOn hD hw_compl]; exact mem_sphere_zero_iff_norm.mp hw
    have hd := hS_unif z ⟨w, hw, rfl⟩
    have hγr : γ * r = γ + ε / 2 := by
      have hγ_ne : γ ≠ 0 := hγ_pos.ne'
      dsimp only [r]
      field_simp [hγ_ne]
    rw [Real.dist_eq, hφz, hγr] at hd
    have hrpow_le : (∏ k : Fin S, ‖z - exteriorConformalInv D
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))‖) ^ ((S : ℝ)⁻¹) ≤
        γ + ε := by
      have hlt : γ + ε / 2 - (∏ k : Fin S, ‖z - exteriorConformalInv D
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))‖) ^ ((S : ℝ)⁻¹) < ε / 2 :=
        (abs_lt.mp hd).2
      have hgt : -(ε / 2) < γ + ε / 2 - (∏ k : Fin S, ‖z - exteriorConformalInv D
          (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))‖) ^ ((S : ℝ)⁻¹) :=
        (abs_lt.mp hd).1
      linarith
    have hprod_eq : ‖P.eval z‖ = ∏ k : Fin S, ‖z - exteriorConformalInv D
        (Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (S : ℂ)))‖ := by
      simp [P, eval_prod, norm_prod]
    rw [← hprod_eq] at hrpow_le
    calc ‖P.eval z‖ = (‖P.eval z‖ ^ ((S : ℝ)⁻¹)) ^ S := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
            inv_mul_cancel₀ hS_pos.ne', Real.rpow_one]
      _ ≤ (γ + ε) ^ S := pow_le_pow_left₀ (by positivity) hrpow_le S
  have hP_cl : ∀ z ∈ closure D, ‖P.eval z‖ ≤ (γ + ε) ^ S := fun z hz ↦
    norm_le_of_forall_mem_frontier_norm_le hU_bdd
      ⟨P.differentiable.differentiableOn, P.continuous.continuousOn⟩
      (fun w hw ↦ hΓ_bound w (hU_front hw)) (subset_closure (hcl_sub hz))
  have hcap := logCapacity_le_of_monic hD.isCompact_closure.isBounded hP_mon
    (hP_deg ▸ hS1) (by positivity) hP_cl
  rwa [hP_deg, Real.pow_rpow_inv_natCast (by positivity) (by omega)] at hcap

/-- **Logarithmic capacity of the closure of a Jordan domain equals its exterior conformal
capacity**: for every planar Jordan domain `D`,
`logCapacity (closure D) = exteriorConformalCapacity D`. -/
theorem logCapacity_closure_eq_exteriorConformalCapacity {D : Set ℂ}
    (hD : TauCeti.IsJordanDomain D) :
    logCapacity (closure D) = exteriorConformalCapacity D :=
  le_antisymm (logCapacity_closure_le_exteriorConformalCapacity hD)
    (exteriorConformalCapacity_le_logCapacity_closure hD)

/-- **Logarithmic capacity of a Jordan domain equals its exterior conformal capacity**: for every
planar Jordan domain `D`, `logCapacity D = exteriorConformalCapacity D`. -/
theorem logCapacity_eq_exteriorConformalCapacity {D : Set ℂ} (hD : TauCeti.IsJordanDomain D) :
    logCapacity D = exteriorConformalCapacity D := by
  rw [← logCapacity_closure, logCapacity_closure_eq_exteriorConformalCapacity hD]

/-- **Bieberbach's diameter upper bound for logarithmic capacity**: for every bounded subset
`A ⊆ ℂ`, `logCapacity A ≤ Metric.diam A / 2`. -/
theorem logCapacity_le_div_two_diam {A : Set ℂ} (hA : IsBounded A) :
    logCapacity A ≤ Metric.diam A / 2 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set C : Set ℂ := convexHull ℝ A
    have hC_conv : Convex ℝ C := convex_convexHull ℝ A
    have hC_bdd : IsBounded C := isBounded_convexHull.mpr hA
    set U : Set ℂ := Metric.thickening ε C
    have hAU : A ⊆ U := (subset_convexHull ℝ A).trans (Metric.self_subset_thickening hε C)
    have hU_bdd : IsBounded U := hC_bdd.thickening
    have hU_jd : TauCeti.IsJordanDomain U :=
      TauCeti.isJordanDomain_of_convex (hC_conv.thickening ε) Metric.isOpen_thickening
        (hne.mono hAU) hU_bdd
    have hdiam_U : Metric.diam U ≤ Metric.diam A + 2 * ε := by
      refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
      obtain ⟨a, ha, hxa⟩ := Metric.mem_thickening_iff.mp hx
      obtain ⟨b, hb, hyb⟩ := Metric.mem_thickening_iff.mp hy
      have hab : dist a b ≤ Metric.diam A := by
        rw [← convexHull_diam A]; exact Metric.dist_le_diam_of_mem hC_bdd ha hb
      linarith [dist_triangle4 x a b y, dist_comm y b]
    calc logCapacity A
        ≤ logCapacity U := logCapacity_mono hAU hU_bdd
      _ = exteriorConformalCapacity U := logCapacity_eq_exteriorConformalCapacity hU_jd
      _ ≤ Metric.diam U / 2 := exteriorConformalCapacity_le_div_two_diam hU_jd
      _ ≤ Metric.diam A / 2 + ε := by linarith

/-- **Equality in Bieberbach's diameter bound on closed discs**: for every `z₀ : ℂ` and `0 ≤ r`,
`logCapacity (Metric.closedBall z₀ r) = Metric.diam (Metric.closedBall z₀ r) / 2`. -/
theorem logCapacity_eq_div_two_diam_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    logCapacity (Metric.closedBall z₀ r) = Metric.diam (Metric.closedBall z₀ r) / 2 := by
  rw [logCapacity_closedBall z₀ hr, Metric.diam_closedBall_eq z₀ hr]; ring

/-- **Sharp `1 / 4` diameter ratio on Euclidean segments**: for any `z₁ z₂ : ℂ`,
`logCapacity (segment ℝ z₁ z₂) = Metric.diam (segment ℝ z₁ z₂) / 4`. -/
theorem logCapacity_segment_eq_div_four_diam (z₁ z₂ : ℂ) :
    logCapacity (segment ℝ z₁ z₂) = Metric.diam (segment ℝ z₁ z₂) / 4 := by
  have hdiam : Metric.diam (segment ℝ z₁ z₂) = ‖z₂ - z₁‖ := by
    rw [← convexHull_pair, convexHull_diam, Metric.diam_pair, dist_comm, dist_eq_norm]
  rw [logCapacity_segment, hdiam]

end ClosureAndExteriorCapacity

end Complex
