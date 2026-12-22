/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.UnitBallAutomorphism
public import PaperLib.Analysis.SeveralComplexVariables.UnitBallMeasure
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SeveralComplexVariables.ForelliRudin
import PaperLib.Analysis.SeveralComplexVariables.KobayashiMetric
import PaperLib.Analysis.SeveralComplexVariables.KoranyiBall
import PaperLib.Analysis.SeveralComplexVariables.KoranyiShells
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Two-Point Forelli–Rudin Spherical Estimates Across All Six Exponent Regimes

This module establishes the complete six-regime characterization of bidirectional two-point
Forelli–Rudin integrals
`I_{w, u} = ∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-δ) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n)`
on the complex unit sphere `S_n = Metric.sphere (0 : EuclideanSpace ℂ (Fin n)) 1` (`n ≥ 1`),
uniformly for `w, u ∈ B_n = Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1`:

* `Complex.twoPointForelliRudin_sphere_lt_lt` (`0 < δ < n`, `0 < l < n`, `n < δ + l`):
  `I_{w, u} ≍ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(δ + l - n))`.
* `Complex.twoPointForelliRudin_sphere_eq_lt` (`δ = n`, `0 < l < n`):
  `I_{w, u} ≍ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * log (exp 1 / ‖1 - ⟪w, φ_w(u)⟫_ℂ‖)`.
* `Complex.twoPointForelliRudin_sphere_eq_eq` (`δ = n`, `l = n`):
  `I_{w, u} ≍ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-n) * log (exp 1 / (1 - ‖φ_w(u)‖ ^ 2))`.
* `Complex.twoPointForelliRudin_sphere_gt_gt` (`n < δ`, `n < l`):
  `I_{w, u} ≍ (1 - ‖w‖ ^ 2) ^ (n - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l +`
  `(1 - ‖u‖ ^ 2) ^ (n - l) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ`.
* `Complex.twoPointForelliRudin_sphere_gt_eq` (`n < δ`, `l = n`):
  `I_{w, u} ≍ (1 - ‖w‖ ^ 2) ^ (n - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ n +`
  `log (exp 1 / (1 - ‖φ_u(w)‖ ^ 2)) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ`.
* `Complex.twoPointForelliRudin_sphere_gt_lt` (`n < δ`, `0 ≤ l < n`):
  `I_{w, u} ≍ (1 - ‖w‖ ^ 2) ^ (n - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l`.

## References

* Hongxin Chen, Xuejun Zhang, *Composition Operators on $\bf H^{p,q,s}(B_{n})$ of $\bf
  \mathbb{C}^{n}$*, arXiv:2505.08661 (2025) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped InnerProductSpace Real

namespace Complex

/-! ### 1. Private norm, integrability, and Korányi-ball helpers -/

section Helpers

private lemma norm_one_sub_inner_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] (x y : E) :
    ‖1 - ⟪x, y⟫_ℂ‖ = ‖1 - ⟪y, x⟫_ℂ‖ := by
  have h := Complex.norm_conj (1 - ⟪x, y⟫_ℂ)
  rw [map_sub, map_one, inner_conj_symm] at h
  exact h.symm

private lemma one_sub_norm_le_norm_one_sub_inner {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hy : ‖y‖ ≤ 1) :
    1 - ‖x‖ ≤ ‖1 - ⟪x, y⟫_ℂ‖ := by
  have htri := norm_sub_norm_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma norm_one_sub_inner_pos {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ < 1) (hy : ‖y‖ ≤ 1) :
    0 < ‖1 - ⟪x, y⟫_ℂ‖ :=
  lt_of_lt_of_le (sub_pos.mpr hx) (one_sub_norm_le_norm_one_sub_inner hy)

private lemma norm_one_sub_inner_le_two {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {x y : E} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) :
    ‖1 - ⟪x, y⟫_ℂ‖ ≤ 2 := by
  have htri := norm_sub_le (1 : ℂ) ⟪x, y⟫_ℂ
  rw [norm_one] at htri
  have hcs := norm_inner_le_norm (𝕜 := ℂ) x y
  nlinarith [norm_nonneg x, norm_nonneg y]

private lemma div_four_rpow_neg {a : ℝ} (ha : 0 ≤ a) (e : ℝ) :
    (a / 4) ^ (-e) = (4 : ℝ) ^ e * a ^ (-e) := by
  rw [Real.div_rpow ha (by norm_num), div_eq_mul_inv, Real.rpow_neg ha,
    Real.rpow_neg (by norm_num), inv_inv, mul_comm]

private lemma integral_twoPoint_comm {n : ℕ} (w u : EuclideanSpace ℂ (Fin n)) (a b : ℝ) :
    ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ a *
        ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ b ∂(unitSphereMeasure n) =
      ∫ η, ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ a *
        ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ b ∂(unitSphereMeasure n) := by
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  dsimp only
  rw [norm_one_sub_inner_comm (η : EuclideanSpace ℂ (Fin n)) w,
    norm_one_sub_inner_comm (η : EuclideanSpace ℂ (Fin n)) u]

private noncomputable def unitVec {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (hw : 0 < ‖w‖) :
    sphere (0 : EuclideanSpace ℂ (Fin n)) 1 :=
  ⟨((‖w‖⁻¹ : ℝ) : ℂ) • w, by
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le), inv_mul_cancel₀ hw.ne']⟩

private lemma continuous_norm_one_sub_inner_rpow {n : ℕ} {w : EuclideanSpace ℂ (Fin n)}
    (hw : ‖w‖ < 1) (s : ℝ) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ s) :=
  Continuous.rpow_const
    (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm
    fun ξ ↦ Or.inl (norm_one_sub_inner_pos hw (norm_eq_of_mem_sphere ξ).le).ne'

private lemma integrable_inner_rpow {n : ℕ} [NeZero n] {w : EuclideanSpace ℂ (Fin n)}
    (hw : ‖w‖ < 1) (s : ℝ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ s) (unitSphereMeasure n) :=
  (continuous_norm_one_sub_inner_rpow hw s).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma integrable_twoPoint {n : ℕ} [NeZero n] {w u : EuclideanSpace ℂ (Fin n)}
    (hw : ‖w‖ < 1) (hu : ‖u‖ < 1) (a b : ℝ) :
    Integrable (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ a *
        ‖1 - ⟪u, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ b) (unitSphereMeasure n) :=
  ((continuous_norm_one_sub_inner_rpow hw a).mul
    (continuous_norm_one_sub_inner_rpow hu b)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_norm_one_sub_inner {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) :
    Continuous (fun ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 ↦
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖) :=
  (continuous_const.sub (continuous_const.inner continuous_subtypeVal)).norm

private lemma measurableSet_inner_le {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (r : ℝ) :
    MeasurableSet {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ r} :=
  (isClosed_le (continuous_norm_one_sub_inner w) continuous_const).measurableSet

private lemma measurableSet_inner_Ioc {n : ℕ} (w : EuclideanSpace ℂ (Fin n)) (a b : ℝ) :
    MeasurableSet {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
      a < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ b} :=
  (isOpen_lt continuous_const (continuous_norm_one_sub_inner w)).measurableSet.inter
    (measurableSet_inner_le w b)

private lemma setIntegral_nonneg_le_integral {n : ℕ}
    {E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)}
    {f : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hf : Integrable f (unitSphereMeasure n)) (hf_nn : ∀ ξ, 0 ≤ f ξ) :
    ∫ ξ in E, f ξ ∂(unitSphereMeasure n) ≤ ∫ ξ, f ξ ∂(unitSphereMeasure n) := by
  calc ∫ ξ in E, f ξ ∂(unitSphereMeasure n)
      ≤ ∫ ξ in univ, f ξ ∂(unitSphereMeasure n) :=
        setIntegral_mono_set hf.integrableOn (ae_of_all _ hf_nn)
          (Eventually.of_forall (subset_univ _))
    _ = ∫ ξ, f ξ ∂(unitSphereMeasure n) := setIntegral_univ

private lemma setIntegral_le_sum_of_cover {n : ℕ}
    {E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)} (hE : MeasurableSet E)
    {g : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ}
    (hg_int : Integrable g (unitSphereMeasure n)) (hg_nn : ∀ ξ, 0 ≤ g ξ)
    {N : ℕ} {S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1)}
    (hS : ∀ k, MeasurableSet (S k))
    (hcover : ∀ ξ ∈ E, ∃ k ∈ Finset.range N, ξ ∈ S k)
    {f : ℕ → ℝ} (hf : ∀ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) ≤ f k) :
    ∫ ξ in E, g ξ ∂(unitSphereMeasure n) ≤ ∑ k ∈ Finset.range N, f k := by
  have hind_le : ∀ ξ, E.indicator g ξ ≤ ∑ k ∈ Finset.range N, (S k).indicator g ξ := fun ξ ↦ by
    by_cases hξ : ξ ∈ E
    · rw [indicator_of_mem hξ]
      obtain ⟨k, hk, hξk⟩ := hcover ξ hξ
      have h1 := Finset.single_le_sum (f := fun j ↦ (S j).indicator g ξ)
        (fun j _ ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) _) hk
      rwa [indicator_of_mem hξk] at h1
    · rw [indicator_of_notMem hξ]
      exact Finset.sum_nonneg fun j _ ↦ indicator_nonneg (fun _ _ ↦ hg_nn _) _
  have hsum_le : ∫ ξ in E, g ξ ∂(unitSphereMeasure n) ≤
      ∑ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) := by
    rw [← integral_indicator hE]
    calc ∫ ξ, E.indicator g ξ ∂(unitSphereMeasure n)
        ≤ ∫ ξ, (∑ k ∈ Finset.range N, (S k).indicator g ξ) ∂(unitSphereMeasure n) :=
          integral_mono (hg_int.indicator hE)
            (integrable_finsetSum (Finset.range N) fun k _ ↦ hg_int.indicator (hS k)) hind_le
      _ = ∑ k ∈ Finset.range N, ∫ ξ, (S k).indicator g ξ ∂(unitSphereMeasure n) :=
          integral_finsetSum (Finset.range N) fun k _ ↦ hg_int.indicator (hS k)
      _ = ∑ k ∈ Finset.range N, ∫ ξ in S k, g ξ ∂(unitSphereMeasure n) :=
          Finset.sum_congr rfl fun k _ ↦ integral_indicator (hS k)
  exact hsum_le.trans (Finset.sum_le_sum hf)

private lemma exists_measure_inner_le_const {n : ℕ} [NeZero n] :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ t : ℝ, 0 < t →
      (unitSphereMeasure n).real
          {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
            ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ t} ≤ C * t ^ n := by
  obtain ⟨C, hC, h0⟩ :=
    setIntegral_inner_rpow_le_of_lt (n := n) (s := 0) le_rfl (Nat.cast_pos.mpr (NeZero.pos n))
  refine ⟨C, hC, fun w hw t ht ↦ ?_⟩
  simpa only [neg_zero, Real.rpow_zero, setIntegral_const, smul_eq_mul, mul_one, sub_zero,
    Real.rpow_natCast] using h0 w hw t ht

private lemma radial_expansion_inner_eq {n : ℕ} {w : EuclideanSpace ℂ (Fin n)} (hw : 0 < ‖w‖)
    (ζ : EuclideanSpace ℂ (Fin n)) :
    1 - ⟪w, ζ⟫_ℂ = ((1 - ‖w‖ : ℝ) : ℂ) + (‖w‖ : ℂ) * (1 - ⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, ζ⟫_ℂ) := by
  have hw_eq : w = (‖w‖ : ℂ) • (((‖w‖⁻¹ : ℝ) : ℂ) • w) := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw.ne', Complex.ofReal_one, one_smul]
  conv_lhs => rw [hw_eq]
  rw [inner_smul_left, Complex.conj_ofReal, Complex.ofReal_sub, Complex.ofReal_one]
  ring

private lemma norm_one_sub_inner_le_two_mul_of_koranyi {n : ℕ} {w : EuclideanSpace ℂ (Fin n)}
    (hw_pos : 0 < ‖w‖) (hw_lt : ‖w‖ < 1) {t : ℝ} (h1w : 1 - ‖w‖ ≤ t)
    {ζ : EuclideanSpace ℂ (Fin n)} (hζ : ‖1 - ⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, ζ⟫_ℂ‖ ≤ t) :
    ‖1 - ⟪w, ζ⟫_ℂ‖ ≤ 2 * t := by
  rw [radial_expansion_inner_eq hw_pos ζ]
  have htri := norm_add_le ((1 - ‖w‖ : ℝ) : ℂ)
    ((‖w‖ : ℂ) * (1 - ⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, ζ⟫_ℂ))
  rw [Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hw_lt.le), norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hw_pos.le] at htri
  have hnn : 0 ≤ ‖1 - ⟪((‖w‖⁻¹ : ℝ) : ℂ) • w, ζ⟫_ℂ‖ := norm_nonneg _
  nlinarith

private lemma setIntegral_inner_rpow_le_eq {n : ℕ} [NeZero n] :
    ∃ C > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1, ∀ R : ℝ,
      0 < R → 1 - ‖w‖ ≤ R →
      ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
          ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R},
        ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) ≤
      C * Real.log (Real.exp 1 * R / (1 - ‖w‖)) := by
  obtain ⟨C_K, hCK, hmeas⟩ := exists_measure_inner_le_const (n := n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := (2 : ℝ) ^ n * C_K * ((Real.log 2)⁻¹ + 1)
  refine ⟨C, by positivity, fun w hw R hR h1wR ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_norm
  obtain ⟨M, hM⟩ := exists_nat_gt (R / (1 - ‖w‖))
  have h2M : R / (1 - ‖w‖) < (2 : ℝ) ^ M :=
    hM.trans (by exact_mod_cast Nat.lt_two_pow_self (n := M))
  set T : Finset ℕ := (Finset.range (M + 1)).filter fun m ↦ R / (2 : ℝ) ^ m < 1 - ‖w‖
  have hT_ne : T.Nonempty := ⟨M, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self M),
    by rw [div_lt_iff₀ (pow_pos two_pos M)]; linarith [(div_lt_iff₀ h1w_pos).mp h2M]⟩⟩
  set N := T.min' hT_ne
  have hN_mem : N ∈ T := Finset.min'_mem T hT_ne
  have hRN : R / (2 : ℝ) ^ N < 1 - ‖w‖ := (Finset.mem_filter.mp hN_mem).2
  have hN_pos : 0 < N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    rw [hN0, pow_zero, div_one] at hRN; linarith
  have hprev_ge : 1 - ‖w‖ ≤ R / (2 : ℝ) ^ (N - 1) := by
    by_contra hlt
    push Not at hlt
    have hN_lt : N < M + 1 := Finset.mem_range.mp (Finset.mem_filter.mp hN_mem).1
    have hle := Finset.min'_le T (N - 1)
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hlt⟩)
    omega
  set E : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
    {ξ | ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R}
  set S : ℕ → Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) := fun k ↦
    {ξ | R / (2 : ℝ) ^ (k + 1) < ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ∧
      ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R / (2 : ℝ) ^ k}
  have hcover : ∀ ξ ∈ E, ∃ k ∈ Finset.range N, ξ ∈ S k := by
    intro ξ hξ
    set d : ℝ := ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖
    have hd_gt : R / (2 : ℝ) ^ N < d :=
      hRN.trans_le (one_sub_norm_le_norm_one_sub_inner (norm_eq_of_mem_sphere ξ).le)
    set U : Finset ℕ := (Finset.range N).filter fun k ↦ R / (2 : ℝ) ^ (k + 1) < d
    have hU_ne : U.Nonempty := ⟨N - 1, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hN_pos]; exact hd_gt⟩⟩
    set k := U.min' hU_ne
    have hk_mem : k ∈ U := Finset.min'_mem U hU_ne
    refine ⟨k, Finset.mem_range.mpr (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1),
      (Finset.mem_filter.mp hk_mem).2, ?_⟩
    rcases Nat.eq_zero_or_pos k with hk0 | hk_pos
    · rw [hk0, pow_zero, div_one]; exact hξ
    · by_contra hgt
      have hk_lt : k < N := Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1
      have hmem : k - 1 ∈ U := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by
        rw [Nat.sub_add_cancel hk_pos]; exact not_le.mp hgt⟩
      have hle := Finset.min'_le U (k - 1) hmem
      omega
  have hshell : ∀ k ∈ Finset.range N,
      ∫ ξ in S k, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ))
          ∂(unitSphereMeasure n) ≤ (2 : ℝ) ^ n * C_K := by
    intro k _
    have hbase_pos : 0 < R / (2 : ℝ) ^ (k + 1) := div_pos hR (pow_pos two_pos _)
    have hmono := setIntegral_mono_on (integrable_inner_rpow hw_norm (-(n : ℝ))).integrableOn
      (integrable_const ((R / (2 : ℝ) ^ (k + 1)) ^ (-(n : ℝ)))).integrableOn
      (measurableSet_inner_Ioc w (R / (2 : ℝ) ^ (k + 1)) (R / (2 : ℝ) ^ k)) fun ξ hξ ↦
      Real.rpow_le_rpow_of_nonpos hbase_pos hξ.1.le (neg_nonpos.mpr (Nat.cast_nonneg n))
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hmeas_Sk : (unitSphereMeasure n).real (S k) ≤ C_K * (R / (2 : ℝ) ^ k) ^ n :=
      (ENNReal.toReal_mono (measure_ne_top _ _)
        (measure_mono fun _ (hξ : _ ∈ S k) ↦ hξ.2)).trans
        (hmeas w hw (R / (2 : ℝ) ^ k) (div_pos hR (pow_pos two_pos k)))
    refine (hmono.trans (mul_le_mul_of_nonneg_left hmeas_Sk
      (Real.rpow_nonneg hbase_pos.le _))).trans_eq ?_
    rw [Real.rpow_neg hbase_pos.le, Real.rpow_natCast, div_pow, pow_succ (2 : ℝ) k, div_pow,
      inv_div, mul_pow]
    field_simp [hR.ne', (pow_pos (two_pos : (0 : ℝ) < 2) k).ne']
  have hsum := setIntegral_le_sum_of_cover (measurableSet_inner_le w R)
    (integrable_inner_rpow hw_norm (-(n : ℝ))) (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
    (fun k ↦ measurableSet_inner_Ioc w _ _) hcover hshell
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have harg_ge : Real.exp 1 ≤ Real.exp 1 * R / (1 - ‖w‖) := by
    rw [mul_div_assoc, le_mul_iff_one_le_right (Real.exp_pos 1)]
    exact (one_le_div h1w_pos).mpr h1wR
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * R / (1 - ‖w‖)) := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) harg_ge
  have hlog_eq : Real.log (R / (1 - ‖w‖)) = Real.log (Real.exp 1 * R / (1 - ‖w‖)) - 1 := by
    rw [show Real.exp 1 * R / (1 - ‖w‖) = Real.exp 1 * (R / (1 - ‖w‖)) by ring,
      Real.log_mul (Real.exp_pos 1).ne' (div_pos hR h1w_pos).ne', Real.log_exp]
    ring
  have hpow_le : (2 : ℝ) ^ (N - 1) ≤ R / (1 - ‖w‖) := by
    rw [le_div_iff₀ h1w_pos]
    have h1 := (le_div_iff₀ (pow_pos two_pos (N - 1))).mp hprev_ge
    linarith
  have hlog_pow : ((N - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (R / (1 - ‖w‖)) := by
    rw [← Real.log_pow 2 (N - 1)]
    exact Real.log_le_log (pow_pos two_pos _) hpow_le
  have hN1_le : ((N - 1 : ℕ) : ℝ) ≤ (Real.log 2)⁻¹ * Real.log (Real.exp 1 * R / (1 - ‖w‖)) := by
    rw [← div_eq_inv_mul, le_div_iff₀ hlog2_pos]; linarith
  have hN_eq : (N : ℝ) = ((N - 1 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (Nat.sub_add_cancel hN_pos).symm
  have hN_bound : (N : ℝ) ≤ ((Real.log 2)⁻¹ + 1) * Real.log (Real.exp 1 * R / (1 - ‖w‖)) := by
    rw [hN_eq]; linarith
  calc ∫ ξ in E, ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n)
      ≤ (N : ℝ) * ((2 : ℝ) ^ n * C_K) := hsum
    _ ≤ ((Real.log 2)⁻¹ + 1) * Real.log (Real.exp 1 * R / (1 - ‖w‖)) * ((2 : ℝ) ^ n * C_K) :=
        mul_le_mul_of_nonneg_right hN_bound (by positivity)
    _ = C * Real.log (Real.exp 1 * R / (1 - ‖w‖)) := by dsimp only [C]; ring

private lemma log_exp_div_sq_le {ε x : ℝ} (hε : 0 < ε) (hx0 : 0 < x) (hx2 : x ≤ 2) :
    Real.log (Real.exp 1 / x ^ 2) ≤ (2 ^ ε + 2 / ε) * x ^ (-ε) := by
  have hx_sq : 0 < x ^ 2 := sq_pos_of_pos hx0
  have hlog_eq : Real.log (Real.exp 1 / x ^ 2) = 1 + (2 / ε) * Real.log (x ^ (-ε)) := by
    rw [Real.log_div (Real.exp_pos 1).ne' hx_sq.ne', Real.log_exp, Real.log_pow,
      Real.log_rpow hx0 (-ε)]
    field_simp [hε.ne']; ring
  have hlog_le : Real.log (x ^ (-ε)) ≤ x ^ (-ε) := by
    have h := Real.add_one_le_exp (Real.log (x ^ (-ε)))
    rw [Real.exp_log (Real.rpow_pos_of_pos hx0 _)] at h; linarith
  have h1_le : 1 ≤ 2 ^ ε * x ^ (-ε) := by
    have hpow : (2 : ℝ) ^ (-ε) ≤ x ^ (-ε) :=
      Real.rpow_le_rpow_of_nonpos hx0 hx2 (neg_nonpos.mpr hε.le)
    have hmul := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg two_pos.le ε)
    rwa [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero] at hmul
  have h2_le : (2 / ε) * Real.log (x ^ (-ε)) ≤ (2 / ε) * x ^ (-ε) :=
    mul_le_mul_of_nonneg_left hlog_le (by positivity)
  rw [hlog_eq]; linarith

private lemma rpow_sub_add_le_term {n : ℕ} {δ : ℝ} (hδ : (n : ℝ) < δ)
    {w u : EuclideanSpace ℂ (Fin n)} (hw : ‖w‖ < 1) (hu : ‖u‖ < 1) (l : ℝ) :
    ‖1 - ⟪w, u⟫_ℂ‖ ^ ((n : ℝ) - (δ + l)) ≤
      (2 : ℝ) ^ (δ - (n : ℝ)) *
        ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l) := by
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw hu.le
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1w2_le : 1 - ‖w‖ ^ 2 ≤ 2 * d := by
    have h1w := one_sub_norm_le_norm_one_sub_inner (x := w) (y := u) hu.le
    nlinarith [norm_nonneg w]
  have hrpow := Real.rpow_le_rpow_of_nonpos h1w2_pos h1w2_le (by linarith : (n : ℝ) - δ ≤ 0)
  rw [Real.mul_rpow two_pos.le hd_pos.le] at hrpow
  have hd_nd : d ^ ((n : ℝ) - δ) ≤ (2 : ℝ) ^ (δ - (n : ℝ)) * (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) := by
    have hmul := mul_le_mul_of_nonneg_left hrpow (Real.rpow_nonneg two_pos.le (δ - (n : ℝ)))
    have hcancel : (2 : ℝ) ^ (δ - (n : ℝ)) * ((2 : ℝ) ^ ((n : ℝ) - δ) * d ^ ((n : ℝ) - δ)) =
        d ^ ((n : ℝ) - δ) := by
      rw [← mul_assoc, ← Real.rpow_add two_pos, show δ - (n : ℝ) + ((n : ℝ) - δ) = 0 by ring,
        Real.rpow_zero, one_mul]
    rwa [hcancel] at hmul
  have hmul_l := mul_le_mul_of_nonneg_right hd_nd (Real.rpow_nonneg hd_pos.le (-l))
  have hlhs : d ^ ((n : ℝ) - δ) * d ^ (-l) = d ^ ((n : ℝ) - (δ + l)) := by
    rw [← Real.rpow_add hd_pos]; congr 1; ring
  have hrhs : (2 : ℝ) ^ (δ - (n : ℝ)) * (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) * d ^ (-l) =
      (2 : ℝ) ^ (δ - (n : ℝ)) * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ l) := by
    rw [Real.rpow_neg hd_pos.le, div_eq_mul_inv]; ring
  rwa [hlhs, hrhs] at hmul_l

private lemma setIntegral_B1_le {n : ℕ} [NeZero n] {δ : ℝ} (hδ : (n : ℝ) < δ) :
    ∃ A > 0, ∀ {w u : EuclideanSpace ℂ (Fin n)},
      w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 →
      u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 →
      ∀ l : ℝ,
        (‖1 - ⟪w, u⟫_ℂ‖ / 4) ^ (-l) *
            ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
                ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ ‖1 - ⟪w, u⟫_ℂ‖ / 4},
              ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) ∂(unitSphereMeasure n) ≤
          ((4 : ℝ) ^ l * A) * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l) := by
  obtain ⟨_, _, A, hA, hPos⟩ := forelliRudin_sphere_pos (n := n) (sub_pos.mpr hδ)
  refine ⟨A, hA, fun {w u} hw hu l ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
  have hset_le := setIntegral_nonneg_le_integral
    (E := {ξ | ‖1 - ⟪w, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ d / 4})
    (integrable_inner_rpow hw_norm (-δ)) (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  have hup := (hPos w hw).2
  rw [show -((n : ℝ) + (δ - (n : ℝ))) = -δ by ring,
    show -(δ - (n : ℝ)) = (n : ℝ) - δ by ring] at hup
  have hmul := mul_le_mul_of_nonneg_left (hset_le.trans hup)
    (Real.rpow_nonneg (div_pos hd_pos (by norm_num : (0 : ℝ) < 4)).le (-l))
  refine hmul.trans_eq ?_
  rw [div_four_rpow_neg hd_pos.le l, Real.rpow_neg hd_pos.le]
  dsimp only [d]; rw [div_eq_mul_inv]; ring

private lemma twoPoint_lower_of_gt_left {n : ℕ} [NeZero n] {δ l : ℝ}
    (hδ : 0 < δ) (hl : 0 ≤ l) :
    ∃ c > 0, ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        c * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) := by
  obtain ⟨K₁, hK₁, _, _, hK⟩ := koranyiBall_measure_bounds (n := n)
  set c : ℝ := min ((2 : ℝ) ^ (-l))
    (K₁ * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l))
  refine ⟨c, by positivity, fun w hw u hu ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  rw [integral_twoPoint_comm]
  have hint := integrable_twoPoint hw_norm hu_norm (-δ) (-l)
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
  by_cases hw0 : ‖w‖ = 0
  · have hw_zero : w = 0 := norm_eq_zero.mp hw0
    subst hw_zero
    have hpt : ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        (2 : ℝ) ^ (-l) ≤
          ‖1 - ⟪(0 : EuclideanSpace ℂ (Fin n)), (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) := fun η ↦ by
      simp only [inner_zero_left, sub_zero, norm_one, Real.one_rpow, one_mul]
      exact Real.rpow_le_rpow_of_nonpos
        (norm_one_sub_inner_pos hu_norm (norm_eq_of_mem_sphere η).le)
        (norm_one_sub_inner_le_two hu_norm.le (norm_eq_of_mem_sphere η).le) (neg_nonpos.mpr hl)
    have hconst : ∫ _η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, (2 : ℝ) ^ (-l)
        ∂(unitSphereMeasure n) = (2 : ℝ) ^ (-l) := by
      simp [Measure.real_def]
    have hm := integral_mono (integrable_const ((2 : ℝ) ^ (-l))) hint hpt
    rw [hconst] at hm
    have hd1 : d = 1 := by simp [d]
    rw [show (1 - ‖(0 : EuclideanSpace ℂ (Fin n))‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ l = 1 by
      simp [hd1], mul_one]
    exact (min_le_left _ _).trans (hm.trans_eq (by simp))
  · have hw_pos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
    have h1w_pos : 0 < 1 - ‖w‖ := sub_pos.mpr hw_norm
    have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    set ζ₀ := unitVec w hw_pos
    set Q : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
      {η | ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 1 - ‖w‖}
    have hQ_meas : MeasurableSet Q := measurableSet_inner_le _ _
    have h1w_le_d : 1 - ‖w‖ ≤ d := one_sub_norm_le_norm_one_sub_inner hu_norm.le
    have hpt : ∀ η ∈ Q,
        (2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * ((1 - ‖w‖ ^ 2) ^ (-δ) / d ^ l) ≤
          ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) := by
      intro η hη
      have hwη_le_1w : ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 2 * (1 - ‖w‖) :=
        norm_one_sub_inner_le_two_mul_of_koranyi hw_pos hw_norm le_rfl hη
      have hwη_le_1w2 : ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 2 * (1 - ‖w‖ ^ 2) := by
        have h1w_le_1w2 : 1 - ‖w‖ ≤ 1 - ‖w‖ ^ 2 := by nlinarith [hw_norm, hw_pos]
        linarith
      have huη_le : ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 6 * d := by
        have htri := norm_one_sub_inner_le_two_mul_add hu_norm.le (norm_eq_of_mem_sphere η).le
          hw_norm.le
        rw [norm_one_sub_inner_comm u w] at htri
        linarith
      have h1 := Real.rpow_le_rpow_of_nonpos
        (norm_one_sub_inner_pos hw_norm (norm_eq_of_mem_sphere η).le) hwη_le_1w2
        (neg_nonpos.mpr hδ.le)
      have h2 := Real.rpow_le_rpow_of_nonpos
        (norm_one_sub_inner_pos hu_norm (norm_eq_of_mem_sphere η).le) huη_le (neg_nonpos.mpr hl)
      rw [Real.mul_rpow two_pos.le h1w2_pos.le] at h1
      rw [Real.mul_rpow (by positivity) hd_pos.le, Real.rpow_neg hd_pos.le] at h2
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' ?_
      rw [div_eq_mul_inv]; ring
    have hset_low : ((2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * ((1 - ‖w‖ ^ 2) ^ (-δ) / d ^ l)) *
          (unitSphereMeasure n).real Q ≤
        ∫ η in Q, ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
          ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) := by
      have hmono := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
        hint.integrableOn hQ_meas hpt
      rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
    have hset_le := setIntegral_nonneg_le_integral (E := Q) hint
      (fun η ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
        (Real.rpow_nonneg (norm_nonneg _) _))
    have hK_low : K₁ * (1 - ‖w‖) ^ n ≤ (unitSphereMeasure n).real Q :=
      (hK ζ₀ (1 - ‖w‖) ⟨h1w_pos, by linarith⟩).1
    have hQ_low : K₁ * (2 : ℝ) ^ (-(n : ℝ)) * (1 - ‖w‖ ^ 2) ^ (n : ℝ) ≤
        (unitSphereMeasure n).real Q := by
      have hhalf : (1 - ‖w‖ ^ 2) / 2 ≤ 1 - ‖w‖ := by nlinarith [hw_norm, hw_pos]
      have hpow := pow_le_pow_left₀ (by positivity) hhalf n
      rw [div_pow, ← Real.rpow_natCast (1 - ‖w‖ ^ 2) n, ← Real.rpow_natCast (2 : ℝ) n,
        div_eq_mul_inv, ← Real.rpow_neg two_pos.le] at hpow
      calc K₁ * (2 : ℝ) ^ (-(n : ℝ)) * (1 - ‖w‖ ^ 2) ^ (n : ℝ)
          = K₁ * ((1 - ‖w‖ ^ 2) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ))) := by ring
        _ ≤ K₁ * (1 - ‖w‖) ^ n := mul_le_mul_of_nonneg_left hpow hK₁.le
        _ ≤ (unitSphereMeasure n).real Q := hK_low
    have h1w2_pow : (1 - ‖w‖ ^ 2) ^ (-δ) * (1 - ‖w‖ ^ 2) ^ (n : ℝ) =
        (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) := by
      rw [← Real.rpow_add h1w2_pos]; congr 1; ring
    have hterm_nn : 0 ≤ (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ l :=
      div_nonneg (Real.rpow_nonneg h1w2_pos.le _) (Real.rpow_nonneg hd_pos.le _)
    calc c * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ l)
        ≤ (K₁ * (2 : ℝ) ^ (-(n : ℝ)) * (2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l)) *
            ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ l) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) hterm_nn
      _ = ((2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * ((1 - ‖w‖ ^ 2) ^ (-δ) / d ^ l)) *
            (K₁ * (2 : ℝ) ^ (-(n : ℝ)) * (1 - ‖w‖ ^ 2) ^ (n : ℝ)) := by
          rw [← h1w2_pow]; ring
      _ ≤ ((2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * ((1 - ‖w‖ ^ 2) ^ (-δ) / d ^ l)) *
            (unitSphereMeasure n).real Q :=
          mul_le_mul_of_nonneg_left hQ_low (by positivity)
      _ ≤ ∫ η, ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) :=
          hset_low.trans hset_le

private lemma twoPoint_gt_eq_lower_annuli {n : ℕ} [NeZero n] {δ : ℝ} (hδ : (n : ℝ) < δ)
    {M : ℕ} {A_low : ℝ} (hA_low : 0 < A_low) (hM8 : 8 ≤ M)
    (hAnn : ∀ (ζ₀ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) {ρ c₀ : ℝ},
      0 < ρ → ρ ≤ 2 / (M : ℝ) ^ 4 → ρ ≤ 2 / Real.exp 1 → 0 < c₀ →
      ∀ {g : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 → ℝ},
        Integrable g (unitSphereMeasure n) → (∀ ξ, 0 ≤ g ξ) →
        (∀ k : ℕ, 1 ≤ k → (M : ℝ) ^ (k + 1) * ρ ≤ 2 →
          ∀ ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
            (M : ℝ) ^ k * ρ < ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)),
              (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ →
            ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
              (M : ℝ) ^ (k + 1) * ρ →
            c₀ * ((M : ℝ) ^ k * ρ) ^ (-(n : ℝ)) ≤ g ξ) →
        c₀ * A_low * Real.log (Real.exp 1 / ρ) ≤ ∫ ξ, g ξ ∂(unitSphereMeasure n))
    {w u : EuclideanSpace ℂ (Fin n)} (hw : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (hu : u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1)
    (ht_half : 1 - ‖ballAutomorphism u w‖ ^ 2 < 1 / 2)
    (ht_M : 1 - ‖ballAutomorphism u w‖ ^ 2 < (2 / (M : ℝ) ^ 4 / 4) ^ 2)
    (ht_e : 1 - ‖ballAutomorphism u w‖ ^ 2 < (2 / Real.exp 1 / 4) ^ 2)
    (hyx : (1 - ‖u‖ ^ 2) / ‖1 - ⟪w, u⟫_ℂ‖ < (1 - ‖w‖ ^ 2) / ‖1 - ⟪w, u⟫_ℂ‖) :
    ((16 : ℝ) ^ (-(δ - (n : ℝ))) * (2 * (M : ℝ)) ^ (-δ) * A_low / 6) *
        (Real.log (Real.exp 1 / (1 - ‖ballAutomorphism u w‖ ^ 2)) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ) ≤
      ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
          ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) := by
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  have hδ0 : 0 < δ := lt_of_le_of_lt (Nat.cast_nonneg n) hδ
  have hdn_pos : 0 < δ - (n : ℝ) := sub_pos.mpr hδ
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
  set v : EuclideanSpace ℂ (Fin n) := ballAutomorphism u w
  have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp (mapsTo_ballAutomorphism hu hw)
  have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
  have h1u2_pos : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  set x : ℝ := (1 - ‖w‖ ^ 2) / d
  set y : ℝ := (1 - ‖u‖ ^ 2) / d
  have hx_pos : 0 < x := div_pos h1w2_pos hd_pos
  have hy_pos : 0 < y := div_pos h1u2_pos hd_pos
  have hx_le2 : x ≤ 2 := by
    rw [div_le_iff₀ hd_pos]
    have h1w := one_sub_norm_le_norm_one_sub_inner (x := w) (y := u) hu_norm.le
    nlinarith [norm_nonneg w]
  set t : ℝ := 1 - ‖v‖ ^ 2
  have ht_pos : 0 < t := by dsimp only [t]; nlinarith [norm_nonneg v]
  have ht_eq : t = x * y := by
    have hmob := one_sub_norm_sq_ballAutomorphism hu_norm hw_norm
    rw [norm_one_sub_inner_comm u w] at hmob
    change t = (1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2) / d ^ 2 at hmob
    rw [hmob]; dsimp only [x, y]; ring
  have hy2_lt_t : y ^ 2 < t := by rw [ht_eq]; nlinarith
  set ρ₁ : ℝ := 4 * y
  have hρ₁_pos : 0 < ρ₁ := mul_pos (by norm_num) hy_pos
  have hρ₁_M : ρ₁ ≤ 2 / (M : ℝ) ^ 4 := (sq_le_sq₀ hρ₁_pos.le (by positivity)).mp (by
    have h1 : (4 * y) ^ 2 = 16 * y ^ 2 := by ring
    have h2 : (2 / (M : ℝ) ^ 4) ^ 2 = 16 * (2 / (M : ℝ) ^ 4 / 4) ^ 2 := by ring
    have hlt : t < (2 / (M : ℝ) ^ 4 / 4) ^ 2 := ht_M
    dsimp only [ρ₁]; linarith only [h1, h2, hy2_lt_t, hlt])
  have hρ₁_e : ρ₁ ≤ 2 / Real.exp 1 := (sq_le_sq₀ hρ₁_pos.le (by positivity)).mp (by
    have h1 : (4 * y) ^ 2 = 16 * y ^ 2 := by ring
    have h2 : (2 / Real.exp 1) ^ 2 = 16 * (2 / Real.exp 1 / 4) ^ 2 := by ring
    have hlt : t < (2 / Real.exp 1 / 4) ^ 2 := ht_e
    dsimp only [ρ₁]; linarith only [h1, h2, hy2_lt_t, hlt])
  have hlog_t_le : Real.log (Real.exp 1 / t) ≤ 6 * Real.log (Real.exp 1 / ρ₁) := by
    have h1 : Real.log (Real.exp 1 / t) ≤ Real.log (Real.exp 1 / y ^ 2) := by
      refine Real.log_le_log (div_pos (Real.exp_pos 1) ht_pos) ?_; gcongr
    have h2 : Real.log (Real.exp 1 / y ^ 2) ≤ 2 * Real.log (Real.exp 1 / y) := by
      rw [Real.log_div (Real.exp_pos 1).ne' (sq_pos_of_pos hy_pos).ne',
        Real.log_div (Real.exp_pos 1).ne' hy_pos.ne', Real.log_exp, Real.log_pow]
      push_cast; linarith
    have hy_small : 8 ≤ Real.exp 1 / y := by
      have he_gt : 2.7 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have h4y : 4 * y * Real.exp 1 ≤ 2 := by
        have := (le_div_iff₀ (Real.exp_pos 1)).mp hρ₁_e
        dsimp only [ρ₁] at this; linarith
      rw [le_div_iff₀ hy_pos]
      nlinarith only [he_gt, h4y]
    have hlog4_le : Real.log 4 ≤ (2 / 3) * Real.log (Real.exp 1 / y) := by
      have hlog8 : Real.log 8 ≤ Real.log (Real.exp 1 / y) :=
        Real.log_le_log (by norm_num) hy_small
      have h84 : (2 : ℝ) * Real.log 8 = 3 * Real.log 4 := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          ← Real.log_pow, ← Real.log_pow, show (8 : ℝ) ^ 2 = (4 : ℝ) ^ 3 by norm_num]
      linarith
    have hlog_rho : Real.log (Real.exp 1 / ρ₁) = Real.log (Real.exp 1 / y) - Real.log 4 := by
      rw [show Real.exp 1 / ρ₁ = (Real.exp 1 / y) / 4 by dsimp only [ρ₁]; ring_nf,
        Real.log_div (div_pos (Real.exp_pos 1) hy_pos).ne' (by norm_num)]
    linarith
  have hv_half : 1 / 2 < ‖v‖ := by
    have hv_sq : 1 / 2 < ‖v‖ ^ 2 := by change 1 - ‖v‖ ^ 2 < 1 / 2 at ht_half; linarith
    nlinarith [norm_nonneg v]
  have hv_pos : 0 < ‖v‖ := by linarith
  set ζ₁ := unitVec v hv_pos
  have h1v_le : 1 - ‖v‖ ≤ ρ₁ / 2 := by
    have h1v_t : 1 - ‖v‖ ≤ t := by dsimp only [t]; nlinarith [hv_norm, hv_pos]
    have ht_2y : t ≤ 2 * y := by rw [ht_eq]; nlinarith
    dsimp only [ρ₁]; linarith
  have huv_eq : ‖1 - ⟪u, v⟫_ℂ‖ = y := by
    have hid := one_sub_inner_ballAutomorphism_self hu_norm hw_norm.le
    change 1 - ⟪u, v⟫_ℂ = ((1 - ‖u‖ ^ 2 : ℝ) : ℂ) / (1 - ⟪u, w⟫_ℂ) at hid
    rw [hid, norm_div, Complex.norm_real, Real.norm_of_nonneg h1u2_pos.le,
      norm_one_sub_inner_comm u w]
  have htrans := twoPointIntegral_ballAutomorphism_eq hu hw (n : ℝ) δ
  rw [sub_self, Real.rpow_zero, one_div, norm_one_sub_inner_comm u w] at htrans
  simp_rw [show (n : ℝ) + δ - 2 * (n : ℝ) = δ - (n : ℝ) by ring] at htrans
  have hswap_int :
      ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
          ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) =
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ)) *
          ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) ∂(unitSphereMeasure n) :=
    integral_congr_ae (ae_of_all _ fun η ↦ mul_comm _ _)
  set c₀ : ℝ := (16 : ℝ) ^ (-(δ - (n : ℝ))) * (2 * (M : ℝ)) ^ (-δ)
  have hint := integrable_twoPoint hu_norm hv_norm (δ - (n : ℝ)) (-δ)
  have hAnn_low := hAnn ζ₁ hρ₁_pos hρ₁_M hρ₁_e (by positivity : 0 < c₀) hint
    (fun ζ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (norm_nonneg _) _))
    (fun k hk1 _ ζ hζ_low hζ_up ↦ by
      set rk : ℝ := (M : ℝ) ^ k * ρ₁
      have hrk_pos : 0 < rk := mul_pos (pow_pos (by positivity) k) hρ₁_pos
      have hM8r : (8 : ℝ) ≤ M := by exact_mod_cast hM8
      have hMk_ge8 : (8 : ℝ) ≤ (M : ℝ) ^ k := by
        have hpow : (M : ℝ) ^ 1 ≤ (M : ℝ) ^ k := pow_le_pow_right₀ (by linarith) hk1
        linarith [pow_one (M : ℝ)]
      have hρ_rk : ρ₁ ≤ (1 / 8 : ℝ) * rk := by dsimp only [rk]; nlinarith only [hMk_ge8, hρ₁_pos]
      have hMrk : (M : ℝ) ^ (k + 1) * ρ₁ = (M : ℝ) * rk := by
        dsimp only [rk]; rw [pow_succ]; ring
      have hvζ_up : ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 2 * ((M : ℝ) * rk) :=
        norm_one_sub_inner_le_two_mul_of_koranyi hv_pos hv_norm
          (by nlinarith only [h1v_le, hρ_rk, hM8r, hrk_pos]) (hζ_up.trans_eq hMrk)
      have hvζ_low : (1 / 4 : ℝ) * rk ≤ ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
        have hdiff := radial_expansion_inner_eq hv_pos (ζ : EuclideanSpace ℂ (Fin n))
        have hsub : (‖v‖ : ℂ) * (1 - ⟪(ζ₁ : EuclideanSpace ℂ (Fin n)),
              (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ) =
            (1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ) - ((1 - ‖v‖ : ℝ) : ℂ) := by
          change 1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ =
            ((1 - ‖v‖ : ℝ) : ℂ) + (‖v‖ : ℂ) * (1 - ⟪(ζ₁ : EuclideanSpace ℂ (Fin n)),
              (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ) at hdiff
          rw [hdiff]; ring
        have htri := norm_sub_le (1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ) ((1 - ‖v‖ : ℝ) : ℂ)
        rw [← hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
          Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hv_norm.le)] at htri
        have hprod : (1 / 2 : ℝ) * rk ≤ ‖v‖ * ‖1 - ⟪(ζ₁ : EuclideanSpace ℂ (Fin n)),
            (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ :=
          mul_le_mul hv_half.le hζ_low.le hrk_pos.le (by positivity)
        linarith only [htri, hprod, h1v_le, hρ_rk, hrk_pos]
      have huζ_low : (1 / 16 : ℝ) * rk ≤ ‖1 - ⟪u, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ := by
        have htri := norm_one_sub_inner_le_two_mul_add hv_norm.le (norm_eq_of_mem_sphere ζ).le
          hu_norm.le
        rw [norm_one_sub_inner_comm v u, huv_eq] at htri
        have hy_rk : y ≤ (1 / 32 : ℝ) * rk := by dsimp only [ρ₁] at hρ_rk; linarith
        linarith only [htri, hvζ_low, hy_rk, hrk_pos]
      have h1 := Real.rpow_le_rpow (by positivity) huζ_low hdn_pos.le
      have h2 := Real.rpow_le_rpow_of_nonpos
        (norm_one_sub_inner_pos hv_norm (norm_eq_of_mem_sphere ζ).le) hvζ_up
        (neg_nonpos.mpr hδ0.le)
      refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' ?_
      rw [show (1 / 16 : ℝ) * rk = (16 : ℝ)⁻¹ * rk by ring,
        Real.mul_rpow (by positivity) hrk_pos.le, Real.inv_rpow (by norm_num),
        ← Real.rpow_neg (by norm_num), ← mul_assoc (2 : ℝ) (M : ℝ) rk,
        Real.mul_rpow (by positivity) hrk_pos.le]
      have hrk_pow : rk ^ (δ - (n : ℝ)) * rk ^ (-δ) = rk ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add hrk_pos]; congr 1; ring
      dsimp only [c₀]
      rw [show (16 : ℝ) ^ (-(δ - (n : ℝ))) * rk ^ (δ - (n : ℝ)) *
            ((2 * (M : ℝ)) ^ (-δ) * rk ^ (-δ)) =
          (16 : ℝ) ^ (-(δ - (n : ℝ))) * (2 * (M : ℝ)) ^ (-δ) *
            (rk ^ (δ - (n : ℝ)) * rk ^ (-δ)) by ring, hrk_pow])
  rw [hswap_int, htrans]
  have hd_rpow_nn : 0 ≤ (d ^ δ)⁻¹ := inv_nonneg.mpr (Real.rpow_nonneg hd_pos.le δ)
  calc (c₀ * A_low / 6) * (Real.log (Real.exp 1 / t) / d ^ δ)
      ≤ (c₀ * A_low / 6) * (6 * Real.log (Real.exp 1 / ρ₁) / d ^ δ) :=
        mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlog_t_le (Real.rpow_nonneg hd_pos.le δ))
          (by positivity)
    _ = (d ^ δ)⁻¹ * (c₀ * A_low * Real.log (Real.exp 1 / ρ₁)) := by ring
    _ ≤ (d ^ δ)⁻¹ * ∫ ζ, ‖1 - ⟪u, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (δ - (n : ℝ)) *
          ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) ∂(unitSphereMeasure n) :=
        mul_le_mul_of_nonneg_left hAnn_low hd_rpow_nn

end Helpers

/-! ### 2. Six two-point Forelli–Rudin spherical estimates -/

section TwoPointForelliRudin

/-- Subcritical–subcritical two-point Forelli–Rudin estimate on `S_n` (`0 < δ, l < n`,
`δ + l > n`):
`∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-δ) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-l) ∂σ ≍ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(δ + l - n))`
uniformly for `w, u ∈ B_n`. -/
theorem twoPointForelliRudin_sphere_lt_lt {n : ℕ} [NeZero n] {δ l : ℝ}
    (hδ0 : 0 < δ) (hl0 : 0 < l) (hδn : δ < n) (hln : l < n) (hsum : (n : ℝ) < δ + l) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        C₁ * ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(δ + l - (n : ℝ))) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ∧
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ≤
          C₂ * ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(δ + l - (n : ℝ))) := by
  obtain ⟨K₁, hK₁, _, _, hK⟩ := koranyiBall_measure_bounds (n := n)
  obtain ⟨A₁, hA₁, hltδ⟩ := setIntegral_inner_rpow_le_of_lt (n := n) hδ0.le hδn
  obtain ⟨A₂, hA₂, hltl⟩ := setIntegral_inner_rpow_le_of_lt (n := n) hl0.le hln
  obtain ⟨A₃, hA₃, hgt⟩ := setIntegral_inner_rpow_gt_of_gt (n := n) hsum
  set C₁ : ℝ := min ((2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * K₁)
    ((2 : ℝ) ^ (-(δ + l)) * (2 : ℝ) ^ (-(δ + l - (n : ℝ))))
  set C₂ : ℝ := (4 : ℝ) ^ (δ + l - (n : ℝ)) * (A₁ + A₂ + 2 * A₃)
  refine ⟨C₁, by positivity, C₂, by positivity, fun w hw u hu ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
  rw [integral_twoPoint_comm]
  have hint := integrable_twoPoint hw_norm hu_norm (-δ) (-l)
  constructor
  · by_cases hd_half : 1 / 2 ≤ d
    · have hpt : ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (2 : ℝ) ^ (-(δ + l)) ≤
            ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) := fun η ↦ by
        have h1 := Real.rpow_le_rpow_of_nonpos
          (norm_one_sub_inner_pos hw_norm (norm_eq_of_mem_sphere η).le)
          (norm_one_sub_inner_le_two hw_norm.le (norm_eq_of_mem_sphere η).le)
          (neg_nonpos.mpr hδ0.le)
        have h2 := Real.rpow_le_rpow_of_nonpos
          (norm_one_sub_inner_pos hu_norm (norm_eq_of_mem_sphere η).le)
          (norm_one_sub_inner_le_two hu_norm.le (norm_eq_of_mem_sphere η).le)
          (neg_nonpos.mpr hl0.le)
        rw [show (2 : ℝ) ^ (-(δ + l)) = (2 : ℝ) ^ (-δ) * (2 : ℝ) ^ (-l) by
          rw [← Real.rpow_add two_pos]; congr 1; ring]
        exact mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      have hconst : ∫ _η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, (2 : ℝ) ^ (-(δ + l))
          ∂(unitSphereMeasure n) = (2 : ℝ) ^ (-(δ + l)) := by
        simp [Measure.real_def]
      have hlow := integral_mono (integrable_const ((2 : ℝ) ^ (-(δ + l)))) hint hpt
      rw [hconst] at hlow
      have hd_rpow : d ^ (-(δ + l - (n : ℝ))) ≤ (2 : ℝ) ^ (δ + l - (n : ℝ)) := by
        have h1 : (1 / 2 : ℝ) ^ (-(δ + l - (n : ℝ))) = (2 : ℝ) ^ (δ + l - (n : ℝ)) := by
          rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le, inv_inv]
        rw [← h1]
        exact Real.rpow_le_rpow_of_nonpos (by norm_num) hd_half
          (neg_nonpos.mpr (sub_pos.mpr hsum).le)
      have hmul_cancel : (2 : ℝ) ^ (-(δ + l - (n : ℝ))) * (2 : ℝ) ^ (δ + l - (n : ℝ)) = 1 := by
        rw [← Real.rpow_add two_pos, neg_add_cancel, Real.rpow_zero]
      have hC1_le : C₁ * d ^ (-(δ + l - (n : ℝ))) ≤ (2 : ℝ) ^ (-(δ + l)) := by
        calc C₁ * d ^ (-(δ + l - (n : ℝ)))
            ≤ ((2 : ℝ) ^ (-(δ + l)) * (2 : ℝ) ^ (-(δ + l - (n : ℝ)))) *
                (2 : ℝ) ^ (δ + l - (n : ℝ)) :=
              mul_le_mul (min_le_right _ _) hd_rpow (Real.rpow_nonneg hd_pos.le _) (by positivity)
          _ = (2 : ℝ) ^ (-(δ + l)) := by rw [mul_assoc, hmul_cancel, mul_one]
      exact hC1_le.trans hlow
    · push Not at hd_half
      have h1w_le_d : 1 - ‖w‖ ≤ d := one_sub_norm_le_norm_one_sub_inner hu_norm.le
      have hw_pos : 0 < ‖w‖ := by linarith
      set ζ₀ := unitVec w hw_pos
      set Q : Set (sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :=
        {η | ‖1 - ⟪(ζ₀ : EuclideanSpace ℂ (Fin n)), (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ d}
      have hQ_meas : MeasurableSet Q := measurableSet_inner_le _ _
      have hpt : ∀ η ∈ Q, (2 * d) ^ (-δ) * (6 * d) ^ (-l) ≤
          ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) := fun η hη ↦ by
        have hwη_le : ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 2 * d :=
          norm_one_sub_inner_le_two_mul_of_koranyi hw_pos hw_norm h1w_le_d hη
        have huη_le : ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ 6 * d := by
          have htri := norm_one_sub_inner_le_two_mul_add hu_norm.le (norm_eq_of_mem_sphere η).le
            hw_norm.le
          rw [norm_one_sub_inner_comm u w] at htri; linarith
        exact mul_le_mul
          (Real.rpow_le_rpow_of_nonpos
            (norm_one_sub_inner_pos hw_norm (norm_eq_of_mem_sphere η).le)
            hwη_le (neg_nonpos.mpr hδ0.le))
          (Real.rpow_le_rpow_of_nonpos
            (norm_one_sub_inner_pos hu_norm (norm_eq_of_mem_sphere η).le)
            huη_le (neg_nonpos.mpr hl0.le))
          (by positivity) (by positivity)
      have hset_low : ((2 * d) ^ (-δ) * (6 * d) ^ (-l)) * (unitSphereMeasure n).real Q ≤
          ∫ η in Q, ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) := by
        have hmono := setIntegral_mono_on (integrableOn_const (measure_ne_top _ _))
          hint.integrableOn hQ_meas hpt
        rwa [setIntegral_const, smul_eq_mul, mul_comm] at hmono
      have hset_le := setIntegral_nonneg_le_integral (E := Q) hint
        (fun η ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
      have hK_low := (hK ζ₀ d ⟨hd_pos, by linarith⟩).1
      have hd_pow : d ^ (-δ) * d ^ (-l) * d ^ (n : ℝ) = d ^ (-(δ + l - (n : ℝ))) := by
        rw [← Real.rpow_add hd_pos, ← Real.rpow_add hd_pos]; congr 1; ring
      have hpow_eq : ((2 * d) ^ (-δ) * (6 * d) ^ (-l)) * (K₁ * d ^ n) =
          ((2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * K₁) * d ^ (-(δ + l - (n : ℝ))) := by
        rw [Real.mul_rpow two_pos.le hd_pos.le, Real.mul_rpow (by positivity) hd_pos.le,
          ← Real.rpow_natCast d n, ← hd_pow]; ring
      calc C₁ * d ^ (-(δ + l - (n : ℝ)))
          ≤ ((2 : ℝ) ^ (-δ) * (6 : ℝ) ^ (-l) * K₁) * d ^ (-(δ + l - (n : ℝ))) :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg hd_pos.le _)
        _ = ((2 * d) ^ (-δ) * (6 * d) ^ (-l)) * (K₁ * d ^ n) := hpow_eq.symm
        _ ≤ ((2 * d) ^ (-δ) * (6 * d) ^ (-l)) * (unitSphereMeasure n).real Q :=
            mul_le_mul_of_nonneg_left hK_low (by positivity)
        _ ≤ ∫ η, ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) :=
            hset_low.trans hset_le
  · set R : ℝ := d / 4
    have hR_pos : 0 < R := div_pos hd_pos (by norm_num)
    have hsplit := integral_twoPoint_split_le hw_norm hu_norm hδ0.le hl0.le
    have h1 := hltδ w hw R hR_pos
    have h2 := hltl u hu R hR_pos
    have h3 := hgt w hw R hR_pos
    have h4 := hgt u hu R hR_pos
    have hR_pow : R ^ (-(δ + l - (n : ℝ))) = (4 : ℝ) ^ (δ + l - (n : ℝ)) *
        d ^ (-(δ + l - (n : ℝ))) :=
      div_four_rpow_neg hd_pos.le (δ + l - (n : ℝ))
    have hterm1 : R ^ (-l) * (A₁ * R ^ ((n : ℝ) - δ)) =
        A₁ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * d ^ (-(δ + l - (n : ℝ))) := by
      have hpow : R ^ (-l) * R ^ ((n : ℝ) - δ) = R ^ (-(δ + l - (n : ℝ))) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      rw [show R ^ (-l) * (A₁ * R ^ ((n : ℝ) - δ)) = A₁ * (R ^ (-l) * R ^ ((n : ℝ) - δ)) by ring,
        hpow, hR_pow]; ring
    have hterm2 : R ^ (-δ) * (A₂ * R ^ ((n : ℝ) - l)) =
        A₂ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * d ^ (-(δ + l - (n : ℝ))) := by
      have hpow : R ^ (-δ) * R ^ ((n : ℝ) - l) = R ^ (-(δ + l - (n : ℝ))) := by
        rw [← Real.rpow_add hR_pos]; congr 1; ring
      rw [show R ^ (-δ) * (A₂ * R ^ ((n : ℝ) - l)) = A₂ * (R ^ (-δ) * R ^ ((n : ℝ) - l)) by ring,
        hpow, hR_pow]; ring
    have hterm3 : A₃ * R ^ ((n : ℝ) - (δ + l)) =
        A₃ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * d ^ (-(δ + l - (n : ℝ))) := by
      rw [show (n : ℝ) - (δ + l) = -(δ + l - (n : ℝ)) by ring, hR_pow]; ring
    have hm1 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR_pos.le (-l))
    have hm2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR_pos.le (-δ))
    dsimp only [C₂]; linarith

/-- Critical–subcritical two-point Forelli–Rudin estimate on `S_n` (`δ = n`, `0 < l < n`):
`∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-n) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-l) ∂σ ≍`
`‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * log (exp 1 / ‖1 - ⟪w, φ_w(u)⟫_ℂ‖)` uniformly for `w, u ∈ B_n`. -/
theorem twoPointForelliRudin_sphere_eq_lt {n : ℕ} [NeZero n] {l : ℝ}
    (hl0 : 0 < l) (hln : l < n) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        C₁ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) *
            Real.log (Real.exp 1 / ‖1 - ⟪w, ballAutomorphism w u⟫_ℂ‖)) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-(n : ℝ)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ∧
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-(n : ℝ)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ≤
          C₂ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) *
            Real.log (Real.exp 1 / ‖1 - ⟪w, ballAutomorphism w u⟫_ℂ‖)) := by
  have hnml_pos : 0 < (n : ℝ) - l := sub_pos.mpr hln
  have hnml_lt : (n : ℝ) - l < n := by linarith
  obtain ⟨A₁, hA₁, hlt_nml⟩ := setIntegral_inner_rpow_le_of_lt (n := n) hnml_pos.le hnml_lt
  obtain ⟨A₂, hA₂, hlt_l⟩ := setIntegral_inner_rpow_le_of_lt (n := n) hl0.le hln
  obtain ⟨A₃, hA₃, heq_n⟩ := setIntegral_inner_rpow_gt_of_eq (n := n)
  obtain ⟨M, A_low, hA_low, hM8, hAnn⟩ := exists_koranyiAnnuli_lower (n := n)
  have h1log2_pos : 0 < 1 - Real.log 2 := by linarith [Real.log_two_lt_d9]
  set d₀ : ℝ := min (1 / 2) (min (2 / (M : ℝ) ^ 4) (2 / Real.exp 1))
  have hd₀_pos : 0 < d₀ := by positivity
  have hlog_d0_pos : 0 < Real.log (Real.exp 1 / d₀) := by
    have h2 : 2 ≤ Real.exp 1 / d₀ := by
      rw [le_div_iff₀ hd₀_pos]
      have hd0_half : d₀ ≤ 1 / 2 := min_le_left _ _
      linarith [Real.exp_one_gt_d9]
    exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos h2)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  set C₁ : ℝ := min ((2 : ℝ) ^ (-(n : ℝ)) / Real.log (Real.exp 1 / d₀))
    ((2 : ℝ) ^ (-((n : ℝ) - l)) * (6 : ℝ) ^ (-l) * (M : ℝ) ^ (-(n : ℝ)) * A_low)
  set C₂ : ℝ := (A₁ + A₂) * (1 - Real.log 2)⁻¹ +
    2 * A₃ * (Real.log 4 * (1 - Real.log 2)⁻¹ + 1)
  refine ⟨C₁, by positivity, C₂, by positivity, fun w hw u hu ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  set v : EuclideanSpace ℂ (Fin n) := ballAutomorphism w u
  have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp (mapsTo_ballAutomorphism hw hu)
  set d : ℝ := ‖1 - ⟪w, v⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hv_norm.le
  have hd_le2 : d ≤ 2 := norm_one_sub_inner_le_two hw_norm.le hv_norm.le
  have hlog_ge : 1 - Real.log 2 ≤ Real.log (Real.exp 1 / d) := by
    have h1 : Real.log (Real.exp 1 / 2) ≤ Real.log (Real.exp 1 / d) := by
      refine Real.log_le_log (by positivity) ?_; gcongr
    have h2 : Real.log (Real.exp 1 / 2) = 1 - Real.log 2 := by
      rw [Real.log_div (Real.exp_pos 1).ne' two_ne_zero, Real.log_exp]
    linarith
  have hlog_pos : 0 < Real.log (Real.exp 1 / d) := lt_of_lt_of_le h1log2_pos hlog_ge
  have htrans := twoPointIntegral_ballAutomorphism_eq hw hu (n : ℝ) l
  rw [sub_self, Real.rpow_zero, one_div, ← Real.rpow_neg (norm_nonneg _),
    show (n : ℝ) + l - 2 * (n : ℝ) = -((n : ℝ) - l) by ring] at htrans
  have hwu_rpow_nn : 0 ≤ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) := Real.rpow_nonneg (norm_nonneg _) _
  have hinner_low : C₁ * Real.log (Real.exp 1 / d) ≤
      ∫ ζ, ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) - l)) *
          ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) := by
    have hint := integrable_twoPoint hw_norm hv_norm (-((n : ℝ) - l)) (-l)
    by_cases hd0 : d₀ ≤ d
    · have hpt : ∀ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          (2 : ℝ) ^ (-(n : ℝ)) ≤
            ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) - l)) *
              ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) := fun ζ ↦ by
        have h1 := Real.rpow_le_rpow_of_nonpos
          (norm_one_sub_inner_pos hw_norm (norm_eq_of_mem_sphere ζ).le)
          (norm_one_sub_inner_le_two hw_norm.le (norm_eq_of_mem_sphere ζ).le)
          (neg_nonpos.mpr hnml_pos.le)
        have h2 := Real.rpow_le_rpow_of_nonpos
          (norm_one_sub_inner_pos hv_norm (norm_eq_of_mem_sphere ζ).le)
          (norm_one_sub_inner_le_two hv_norm.le (norm_eq_of_mem_sphere ζ).le)
          (neg_nonpos.mpr hl0.le)
        rw [show (2 : ℝ) ^ (-(n : ℝ)) = (2 : ℝ) ^ (-((n : ℝ) - l)) * (2 : ℝ) ^ (-l) by
          rw [← Real.rpow_add two_pos]; congr 1; ring]
        exact mul_le_mul h1 h2 (by positivity) (Real.rpow_nonneg (norm_nonneg _) _)
      have hconst : ∫ _ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, (2 : ℝ) ^ (-(n : ℝ))
          ∂(unitSphereMeasure n) = (2 : ℝ) ^ (-(n : ℝ)) := by
        simp [Measure.real_def]
      have hlow := integral_mono (integrable_const ((2 : ℝ) ^ (-(n : ℝ)))) hint hpt
      rw [hconst] at hlow
      have hlog_le : Real.log (Real.exp 1 / d) ≤ Real.log (Real.exp 1 / d₀) := by
        refine Real.log_le_log (div_pos (Real.exp_pos 1) hd_pos) ?_; gcongr
      have hC1_le : C₁ * Real.log (Real.exp 1 / d) ≤ (2 : ℝ) ^ (-(n : ℝ)) := by
        calc C₁ * Real.log (Real.exp 1 / d)
            ≤ ((2 : ℝ) ^ (-(n : ℝ)) / Real.log (Real.exp 1 / d₀)) *
                Real.log (Real.exp 1 / d₀) :=
              mul_le_mul (min_le_left _ _) hlog_le hlog_pos.le (by positivity)
          _ = (2 : ℝ) ^ (-(n : ℝ)) := div_mul_cancel₀ _ hlog_d0_pos.ne'
      exact hC1_le.trans hlow
    · push Not at hd0
      have hd_half : d < 1 / 2 := lt_of_lt_of_le hd0 (min_le_left _ _)
      have hd_M : d ≤ 2 / (M : ℝ) ^ 4 := (lt_of_lt_of_le hd0
        ((min_le_right _ _).trans (min_le_left _ _))).le
      have hd_e : d ≤ 2 / Real.exp 1 := (lt_of_lt_of_le hd0
        ((min_le_right _ _).trans (min_le_right _ _))).le
      have h1w_le_d : 1 - ‖w‖ ≤ d := one_sub_norm_le_norm_one_sub_inner hv_norm.le
      have hw_pos : 0 < ‖w‖ := by linarith
      set ζ₀ := unitVec w hw_pos
      set c₀ : ℝ := (2 : ℝ) ^ (-((n : ℝ) - l)) * (6 : ℝ) ^ (-l) * (M : ℝ) ^ (-(n : ℝ))
      have hAnn_low := hAnn ζ₀ hd_pos hd_M hd_e (by positivity : 0 < c₀) hint
        (fun ζ ↦ mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg (norm_nonneg _) _))
        (fun k hk1 _ ζ _ hζ_up ↦ by
          have hM_ge1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
          have hd_le_M : d ≤ (M : ℝ) ^ (k + 1) * d :=
            le_mul_of_one_le_left hd_pos.le (one_le_pow₀ hM_ge1)
          have hwζ_le : ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
              2 * ((M : ℝ) ^ (k + 1) * d) :=
            norm_one_sub_inner_le_two_mul_of_koranyi hw_pos hw_norm (h1w_le_d.trans hd_le_M) hζ_up
          have hvζ_le : ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤
              6 * ((M : ℝ) ^ (k + 1) * d) := by
            have htri := norm_one_sub_inner_le_two_mul_add hv_norm.le
              (norm_eq_of_mem_sphere ζ).le hw_norm.le
            rw [norm_one_sub_inner_comm v w] at htri; linarith
          have hbase_pos : 0 < (M : ℝ) ^ (k + 1) * d := mul_pos (pow_pos (by positivity) _) hd_pos
          have hk_pos : 0 < (M : ℝ) ^ k * d := mul_pos (pow_pos (by positivity) _) hd_pos
          have h1 := Real.rpow_le_rpow_of_nonpos
            (norm_one_sub_inner_pos hw_norm (norm_eq_of_mem_sphere ζ).le) hwζ_le
            (neg_nonpos.mpr hnml_pos.le)
          have h2 := Real.rpow_le_rpow_of_nonpos
            (norm_one_sub_inner_pos hv_norm (norm_eq_of_mem_sphere ζ).le) hvζ_le
            (neg_nonpos.mpr hl0.le)
          refine (mul_le_mul h1 h2 (by positivity) (by positivity)).trans_eq' ?_
          rw [Real.mul_rpow two_pos.le hbase_pos.le, Real.mul_rpow (by positivity) hbase_pos.le,
            show (M : ℝ) ^ (k + 1) * d = (M : ℝ) * ((M : ℝ) ^ k * d) by rw [pow_succ]; ring,
            Real.mul_rpow (by positivity) hk_pos.le, Real.mul_rpow (by positivity) hk_pos.le]
          have hm1 : (M : ℝ) ^ (-((n : ℝ) - l)) * (M : ℝ) ^ (-l) = (M : ℝ) ^ (-(n : ℝ)) := by
            rw [← Real.rpow_add (by positivity)]; congr 1; ring
          have hm2 : ((M : ℝ) ^ k * d) ^ (-((n : ℝ) - l)) * ((M : ℝ) ^ k * d) ^ (-l) =
              ((M : ℝ) ^ k * d) ^ (-(n : ℝ)) := by
            rw [← Real.rpow_add hk_pos]; congr 1; ring
          dsimp only [c₀]
          rw [show (2 : ℝ) ^ (-((n : ℝ) - l)) * ((M : ℝ) ^ (-((n : ℝ) - l)) *
                ((M : ℝ) ^ k * d) ^ (-((n : ℝ) - l))) *
              ((6 : ℝ) ^ (-l) * ((M : ℝ) ^ (-l) * ((M : ℝ) ^ k * d) ^ (-l))) =
              (2 : ℝ) ^ (-((n : ℝ) - l)) * (6 : ℝ) ^ (-l) *
                (((M : ℝ) ^ (-((n : ℝ) - l)) * (M : ℝ) ^ (-l)) *
                  (((M : ℝ) ^ k * d) ^ (-((n : ℝ) - l)) * ((M : ℝ) ^ k * d) ^ (-l))) by ring,
            hm1, hm2]; ring)
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hlog_pos.le).trans hAnn_low
  have hinner_up :
      ∫ ζ, ‖1 - ⟪w, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-((n : ℝ) - l)) *
          ‖1 - ⟪v, (ζ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) ≤
        C₂ * Real.log (Real.exp 1 / d) := by
    have hv : v ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1 := mapsTo_ballAutomorphism hw hu
    set R : ℝ := d / 4
    have hR_pos : 0 < R := div_pos hd_pos (by norm_num)
    have hR_mem : R ∈ Set.Ioc (0 : ℝ) 2 := ⟨hR_pos, by dsimp only [R]; linarith⟩
    have hsplit := integral_twoPoint_split_le hw_norm hv_norm hnml_pos.le hl0.le
    dsimp only at hsplit
    simp_rw [show (n : ℝ) - l + l = (n : ℝ) by ring] at hsplit
    have h1 := hlt_nml w hw R hR_pos
    have h2 := hlt_l v hv R hR_pos
    have h3 := heq_n w hw R hR_mem
    have h4 := heq_n v hv R hR_mem
    have hR1 : R ^ (-l) * (A₁ * R ^ ((n : ℝ) - ((n : ℝ) - l))) = A₁ := by
      rw [show (n : ℝ) - ((n : ℝ) - l) = l by ring,
        show R ^ (-l) * (A₁ * R ^ l) = A₁ * (R ^ (-l) * R ^ l) by ring,
        ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have hR2 : R ^ (-((n : ℝ) - l)) * (A₂ * R ^ ((n : ℝ) - l)) = A₂ := by
      rw [show R ^ (-((n : ℝ) - l)) * (A₂ * R ^ ((n : ℝ) - l)) =
          A₂ * (R ^ (-((n : ℝ) - l)) * R ^ ((n : ℝ) - l)) by ring,
        ← Real.rpow_add hR_pos, neg_add_cancel, Real.rpow_zero, mul_one]
    have h1_le_log : 1 ≤ (1 - Real.log 2)⁻¹ * Real.log (Real.exp 1 / d) := by
      rw [← div_eq_inv_mul, le_div_iff₀ h1log2_pos]; linarith
    have hlog_R : Real.log (Real.exp 1 / R) ≤
        (Real.log 4 * (1 - Real.log 2)⁻¹ + 1) * Real.log (Real.exp 1 / d) := by
      have hlog_rel : Real.log (Real.exp 1 / R) = Real.log 4 + Real.log (Real.exp 1 / d) := by
        have harg : Real.exp 1 / R = 4 * (Real.exp 1 / d) := by
          dsimp only [R]; field_simp [hd_pos.ne']
        rw [harg, Real.log_mul (by norm_num) (div_pos (Real.exp_pos 1) hd_pos).ne']
      rw [hlog_rel, add_mul, one_mul]; nlinarith
    have hm1 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hR_pos.le (-l))
    have hm2 := mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR_pos.le (-((n : ℝ) - l)))
    rw [hR1] at hm1
    rw [hR2] at hm2
    have hm3 := h3.trans (mul_le_mul_of_nonneg_left hlog_R hA₃.le)
    have hm4 := h4.trans (mul_le_mul_of_nonneg_left hlog_R hA₃.le)
    have hsum12 : A₁ + A₂ ≤ (A₁ + A₂) * ((1 - Real.log 2)⁻¹ * Real.log (Real.exp 1 / d)) :=
      le_mul_of_one_le_right (by positivity) h1_le_log
    dsimp only [R, d] at hm1 hm2 hm3 hm4 hsum12
    dsimp only [C₂, d]
    linarith only [hsplit, hm1, hm2, hm3, hm4, hsum12]
  rw [htrans]
  exact ⟨by calc C₁ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * Real.log (Real.exp 1 / d))
        = ‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * (C₁ * Real.log (Real.exp 1 / d)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hinner_low hwu_rpow_nn,
    by calc ‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * _
        ≤ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * (C₂ * Real.log (Real.exp 1 / d)) :=
          mul_le_mul_of_nonneg_left hinner_up hwu_rpow_nn
      _ = C₂ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-l) * Real.log (Real.exp 1 / d)) := by ring⟩

/-- Critical–critical two-point Forelli–Rudin estimate on `S_n` (`δ = n`, `l = n`):
`∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-n) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-n) ∂σ ≍`
`‖1 - ⟪w, u⟫_ℂ‖ ^ (-n) * log (exp 1 / (1 - ‖φ_w(u)‖²))` uniformly for `w, u ∈ B_n`. -/
theorem twoPointForelliRudin_sphere_eq_eq {n : ℕ} [NeZero n] :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        C₁ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) *
            Real.log (Real.exp 1 / (1 - ‖ballAutomorphism w u‖ ^ 2))) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-(n : ℝ)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(unitSphereMeasure n) ∧
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-(n : ℝ)) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(unitSphereMeasure n) ≤
          C₂ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) *
            Real.log (Real.exp 1 / (1 - ‖ballAutomorphism w u‖ ^ 2))) := by
  obtain ⟨C₁, hC₁, C₂, hC₂, hZero⟩ := forelliRudin_sphere_zero (n := n)
  refine ⟨C₁, hC₁, C₂, hC₂, fun w hw u hu ↦ ?_⟩
  have htrans := twoPointIntegral_ballAutomorphism_eq hw hu (n : ℝ) (n : ℝ)
  rw [sub_self, Real.rpow_zero, one_div, ← Real.rpow_neg (norm_nonneg _)] at htrans
  simp_rw [show (n : ℝ) + (n : ℝ) - 2 * (n : ℝ) = 0 by ring, Real.rpow_zero, one_mul] at htrans
  obtain ⟨hlow, hup⟩ := hZero (ballAutomorphism w u) (mapsTo_ballAutomorphism hw hu)
  have hwu_nn : 0 ≤ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  rw [htrans]
  exact ⟨by calc C₁ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) *
          Real.log (Real.exp 1 / (1 - ‖ballAutomorphism w u‖ ^ 2)))
        = ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) *
            (C₁ * Real.log (Real.exp 1 / (1 - ‖ballAutomorphism w u‖ ^ 2))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow hwu_nn,
    by calc ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) * _
        ≤ ‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) *
            (C₂ * Real.log (Real.exp 1 / (1 - ‖ballAutomorphism w u‖ ^ 2))) :=
          mul_le_mul_of_nonneg_left hup hwu_nn
      _ = C₂ * (‖1 - ⟪w, u⟫_ℂ‖ ^ (-(n : ℝ)) *
          Real.log (Real.exp 1 / (1 - ‖ballAutomorphism w u‖ ^ 2))) := by ring⟩

/-- Supercritical–supercritical two-point Forelli–Rudin estimate on `S_n` (`n < δ`, `n < l`):
`∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-δ) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-l) ∂σ ≍`
`(1 - ‖w‖²) ^ (n - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l + (1 - ‖u‖²) ^ (n - l) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ`
uniformly for `w, u ∈ B_n`. -/
theorem twoPointForelliRudin_sphere_gt_gt {n : ℕ} [NeZero n] {δ l : ℝ}
    (hδ : (n : ℝ) < δ) (hl : (n : ℝ) < l) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        C₁ * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l +
            (1 - ‖u‖ ^ 2) ^ ((n : ℝ) - l) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ∧
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ≤
          C₂ * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l +
            (1 - ‖u‖ ^ 2) ^ ((n : ℝ) - l) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ) := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (Nat.cast_nonneg n) hδ
  have hl0 : 0 < l := lt_of_le_of_lt (Nat.cast_nonneg n) hl
  have hsum : (n : ℝ) < δ + l := by linarith
  obtain ⟨c₁, hc₁, hlow1⟩ := twoPoint_lower_of_gt_left (n := n) hδ0 hl0.le
  obtain ⟨c₂, hc₂, hlow2⟩ := twoPoint_lower_of_gt_left (n := n) hl0 hδ0.le
  obtain ⟨A₁, hA₁, hB1⟩ := setIntegral_B1_le (n := n) hδ
  obtain ⟨A₂, hA₂, hB2⟩ := setIntegral_B1_le (n := n) hl
  obtain ⟨A₃, hA₃, hgt⟩ := setIntegral_inner_rpow_gt_of_gt (n := n) hsum
  set C₁ : ℝ := min c₁ c₂ / 2
  set C₂ : ℝ := max ((4 : ℝ) ^ l * A₁ + 2 * A₃ * (4 : ℝ) ^ (δ + l - (n : ℝ)) *
    (2 : ℝ) ^ (δ - (n : ℝ))) ((4 : ℝ) ^ δ * A₂)
  refine ⟨C₁, by positivity, C₂, by positivity, fun w hw u hu ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  set T₁ : ℝ := (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l
  set T₂ : ℝ := (1 - ‖u‖ ^ 2) ^ ((n : ℝ) - l) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ
  have hT₁_nn : 0 ≤ T₁ := div_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  have hT₂_nn : 0 ≤ T₂ := div_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg u]) _)
    (Real.rpow_nonneg (norm_nonneg _) _)
  constructor
  · have ha := hlow1 w hw u hu
    have hb := hlow2 u hu w hw
    have hswap_int :
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) ∂(unitSphereMeasure n) =
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l) ∂(unitSphereMeasure n) :=
      integral_congr_ae (ae_of_all _ fun η ↦ mul_comm _ _)
    rw [hswap_int, norm_one_sub_inner_comm u w] at hb
    have hm1 : min c₁ c₂ * T₁ ≤ c₁ * T₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hT₁_nn
    have hm2 : min c₁ c₂ * T₂ ≤ c₂ * T₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hT₂_nn
    dsimp only [C₁]; linarith
  · rw [integral_twoPoint_comm]
    set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
    have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
    set R : ℝ := d / 4
    have hR_pos : 0 < R := div_pos hd_pos (by norm_num)
    have hsplit := integral_twoPoint_split_le hw_norm hu_norm hδ0.le hl0.le
    have hb1 := hB1 hw hu l
    have hb2 := hB2 hu hw δ
    rw [norm_one_sub_inner_comm u w] at hb2
    have h3 := hgt w hw R hR_pos
    have h4 := hgt u hu R hR_pos
    have hR_pow : R ^ ((n : ℝ) - (δ + l)) = (4 : ℝ) ^ (δ + l - (n : ℝ)) *
        d ^ ((n : ℝ) - (δ + l)) := by
      dsimp only [R]
      rw [show (n : ℝ) - (δ + l) = -(δ + l - (n : ℝ)) by ring]
      exact div_four_rpow_neg hd_pos.le (δ + l - (n : ℝ))
    have hd_le := rpow_sub_add_le_term hδ hw_norm hu_norm l
    have hC_term : A₃ * R ^ ((n : ℝ) - (δ + l)) ≤
        A₃ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by
      rw [hR_pow]
      calc A₃ * ((4 : ℝ) ^ (δ + l - (n : ℝ)) * d ^ ((n : ℝ) - (δ + l)))
          ≤ A₃ * ((4 : ℝ) ^ (δ + l - (n : ℝ)) * ((2 : ℝ) ^ (δ - (n : ℝ)) * T₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hd_le (by positivity)) hA₃.le
        _ = A₃ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by ring
    have h1_le : ((4 : ℝ) ^ l * A₁ + 2 * A₃ * (4 : ℝ) ^ (δ + l - (n : ℝ)) *
        (2 : ℝ) ^ (δ - (n : ℝ))) * T₁ ≤ C₂ * T₁ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hT₁_nn
    have h2_le : ((4 : ℝ) ^ δ * A₂) * T₂ ≤ C₂ * T₂ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hT₂_nn
    linarith

/-- Supercritical–critical two-point Forelli–Rudin estimate on `S_n` (`n < δ`, `l = n`):
`∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-δ) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-n) ∂σ ≍`
`(1 - ‖w‖²) ^ (n - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ n +`
`log (exp 1 / (1 - ‖φ_u(w)‖²)) / ‖1 - ⟪w, u⟫_ℂ‖ ^ δ` uniformly for `w, u ∈ B_n`. -/
theorem twoPointForelliRudin_sphere_gt_eq {n : ℕ} [NeZero n] {δ : ℝ} (hδ : (n : ℝ) < δ) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        C₁ * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ n +
            Real.log (Real.exp 1 / (1 - ‖ballAutomorphism u w‖ ^ 2)) /
              ‖1 - ⟪w, u⟫_ℂ‖ ^ δ) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(unitSphereMeasure n) ∧
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ))
            ∂(unitSphereMeasure n) ≤
          C₂ * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ n +
            Real.log (Real.exp 1 / (1 - ‖ballAutomorphism u w‖ ^ 2)) /
              ‖1 - ⟪w, u⟫_ℂ‖ ^ δ) := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (Nat.cast_nonneg n) hδ
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hdn_pos : 0 < δ - (n : ℝ) := sub_pos.mpr hδ
  have hsum : (n : ℝ) < δ + (n : ℝ) := by linarith
  obtain ⟨c₁, hc₁, hlow1⟩ := twoPoint_lower_of_gt_left (n := n) hδ0 hn0
  obtain ⟨A₁, hA₁, hB1⟩ := setIntegral_B1_le (n := n) hδ
  obtain ⟨A₂, hA₂, hle_eq⟩ := setIntegral_inner_rpow_le_eq (n := n)
  obtain ⟨A₃, hA₃, hgt⟩ := setIntegral_inner_rpow_gt_of_gt (n := n) hsum
  obtain ⟨M, A_low, hA_low, hM8, hAnn⟩ := exists_koranyiAnnuli_lower (n := n)
  set t₀ : ℝ := min (1 / 2) (min ((2 / (M : ℝ) ^ 4 / 4) ^ 2) ((2 / Real.exp 1 / 4) ^ 2))
  have ht₀_pos : 0 < t₀ := by positivity
  have hlog_t0_pos : 0 < Real.log (Real.exp 1 / t₀) := by
    have h2_le : 2 ≤ Real.exp 1 / t₀ := by
      rw [le_div_iff₀ ht₀_pos]
      have hhalf : t₀ ≤ 1 / 2 := min_le_left _ _
      linarith [Real.exp_one_gt_d9]
    exact lt_of_lt_of_le (Real.log_pos one_lt_two) (Real.log_le_log two_pos h2_le)
  set K₁ : ℝ := Real.log (Real.exp 1 / t₀) * (2 : ℝ) ^ (δ - (n : ℝ))
  set K₂ : ℝ := (2 : ℝ) ^ (δ - (n : ℝ)) + 2 / (δ - (n : ℝ))
  set c₀ : ℝ := (16 : ℝ) ^ (-(δ - (n : ℝ))) * (2 * (M : ℝ)) ^ (-δ)
  set c₂ : ℝ := min (c₁ / K₁) (min (c₁ / K₂) (c₀ * A_low / 6))
  set C₁ : ℝ := min c₁ c₂ / 2
  set C₂ : ℝ := max ((4 : ℝ) ^ n * A₁ + 2 * A₃ * (4 : ℝ) ^ δ * (2 : ℝ) ^ (δ - (n : ℝ)))
    ((4 : ℝ) ^ δ * A₂)
  refine ⟨C₁, by positivity, C₂, by positivity, fun w hw u hu ↦ ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
  set v : EuclideanSpace ℂ (Fin n) := ballAutomorphism u w
  have hv_norm : ‖v‖ < 1 := mem_ball_zero_iff.mp (mapsTo_ballAutomorphism hu hw)
  set t : ℝ := 1 - ‖v‖ ^ 2
  have ht_pos : 0 < t := by dsimp only [t]; nlinarith [norm_nonneg v]
  set T₁ : ℝ := (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ n
  set T₂ : ℝ := Real.log (Real.exp 1 / t) / d ^ δ
  have hT₁_nn : 0 ≤ T₁ := div_nonneg (Real.rpow_nonneg (by nlinarith [norm_nonneg w]) _)
    (pow_nonneg hd_pos.le n)
  have hT₂_nn : 0 ≤ T₂ := by
    have ht_le1 : t ≤ 1 := by dsimp only [t]; linarith [sq_nonneg ‖v‖]
    have he_le : Real.exp 1 ≤ Real.exp 1 / t :=
      (le_div_iff₀ ht_pos).mpr (by nlinarith [Real.exp_pos 1])
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 / t) := by
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) he_le
    exact div_nonneg (by linarith) (Real.rpow_nonneg hd_pos.le δ)
  have hlow_T1 : c₁ * T₁ ≤
      ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
          ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) := by
    have h := hlow1 w hw u hu
    rwa [Real.rpow_natCast] at h
  constructor
  · have hlow_T2 : c₂ * T₂ ≤
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
            ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) := by
      set x : ℝ := (1 - ‖w‖ ^ 2) / d
      set y : ℝ := (1 - ‖u‖ ^ 2) / d
      have h1w2_pos : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hx_pos : 0 < x := div_pos h1w2_pos hd_pos
      have hx_le2 : x ≤ 2 := by
        rw [div_le_iff₀ hd_pos]
        have h1w := one_sub_norm_le_norm_one_sub_inner (x := w) (y := u) hu_norm.le
        nlinarith [norm_nonneg w]
      have ht_eq : t = x * y := by
        have hmob := one_sub_norm_sq_ballAutomorphism hu_norm hw_norm
        rw [norm_one_sub_inner_comm u w] at hmob
        change t = (1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2) / d ^ 2 at hmob
        rw [hmob]; dsimp only [x, y]; ring
      have hT1_eq : T₁ = x ^ ((n : ℝ) - δ) / d ^ δ := by
        dsimp only [T₁, x]
        rw [Real.div_rpow h1w2_pos.le hd_pos.le, ← Real.rpow_natCast d n]
        have hpow : d ^ ((n : ℝ) - δ) * d ^ δ = d ^ (n : ℝ) := by
          rw [← Real.rpow_add hd_pos]; congr 1; ring
        rw [← hpow]
        field_simp [(Real.rpow_pos_of_pos hd_pos _).ne']
      by_cases ht_ge : t₀ ≤ t
      · have hlog_le : Real.log (Real.exp 1 / t) ≤ Real.log (Real.exp 1 / t₀) := by
          refine Real.log_le_log (div_pos (Real.exp_pos 1) ht_pos) ?_; gcongr
        have hx_pow : (2 : ℝ) ^ ((n : ℝ) - δ) ≤ x ^ ((n : ℝ) - δ) :=
          Real.rpow_le_rpow_of_nonpos hx_pos hx_le2 (by linarith)
        have h1_le : 1 ≤ (2 : ℝ) ^ (δ - (n : ℝ)) * x ^ ((n : ℝ) - δ) := by
          have hmul :=
            mul_le_mul_of_nonneg_left hx_pow (Real.rpow_nonneg two_pos.le (δ - (n : ℝ)))
          have hcancel : (2 : ℝ) ^ (δ - (n : ℝ)) * (2 : ℝ) ^ ((n : ℝ) - δ) = 1 := by
            rw [← Real.rpow_add two_pos, show δ - (n : ℝ) + ((n : ℝ) - δ) = 0 by ring,
              Real.rpow_zero]
          rwa [hcancel] at hmul
        have hT2_le : T₂ ≤ K₁ * T₁ := by
          dsimp only [T₂, K₁]
          rw [hT1_eq]
          calc Real.log (Real.exp 1 / t) / d ^ δ
              ≤ Real.log (Real.exp 1 / t₀) / d ^ δ :=
                div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hd_pos.le _)
            _ ≤ Real.log (Real.exp 1 / t₀) * ((2 : ℝ) ^ (δ - (n : ℝ)) * x ^ ((n : ℝ) - δ)) /
                  d ^ δ :=
                div_le_div_of_nonneg_right (le_mul_of_one_le_right hlog_t0_pos.le h1_le)
                  (Real.rpow_nonneg hd_pos.le _)
            _ = Real.log (Real.exp 1 / t₀) * (2 : ℝ) ^ (δ - (n : ℝ)) *
                  (x ^ ((n : ℝ) - δ) / d ^ δ) := by ring
        calc c₂ * T₂ ≤ (c₁ / K₁) * (K₁ * T₁) :=
              mul_le_mul (min_le_left _ _) hT2_le hT₂_nn (by positivity)
          _ = c₁ * T₁ := by field_simp [K₁]
          _ ≤ _ := hlow_T1
      · push Not at ht_ge
        by_cases hxy : x ≤ y
        · have hx2_le_t : x ^ 2 ≤ t := by rw [ht_eq]; nlinarith
          have hlog_le : Real.log (Real.exp 1 / t) ≤ Real.log (Real.exp 1 / x ^ 2) := by
            refine Real.log_le_log (div_pos (Real.exp_pos 1) ht_pos) ?_; gcongr
          have hlog_x : Real.log (Real.exp 1 / x ^ 2) ≤ K₂ * x ^ ((n : ℝ) - δ) := by
            simpa only [K₂, neg_sub] using log_exp_div_sq_le hdn_pos hx_pos hx_le2
          have hT2_le : T₂ ≤ K₂ * T₁ := by
            dsimp only [T₂]
            rw [hT1_eq]
            calc Real.log (Real.exp 1 / t) / d ^ δ
                ≤ Real.log (Real.exp 1 / x ^ 2) / d ^ δ :=
                  div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hd_pos.le _)
              _ ≤ (K₂ * x ^ ((n : ℝ) - δ)) / d ^ δ :=
                  div_le_div_of_nonneg_right hlog_x (Real.rpow_nonneg hd_pos.le _)
              _ = K₂ * (x ^ ((n : ℝ) - δ) / d ^ δ) := by ring
          calc c₂ * T₂ ≤ (c₁ / K₂) * (K₂ * T₁) :=
                mul_le_mul ((min_le_right _ _).trans (min_le_left _ _)) hT2_le hT₂_nn
                  (by positivity)
            _ = c₁ * T₁ := by field_simp [K₂]
            _ ≤ _ := hlow_T1
        · push Not at hxy
          have hAnn_res := twoPoint_gt_eq_lower_annuli hδ hA_low hM8 hAnn hw hu
            (lt_of_lt_of_le ht_ge (min_le_left _ _))
            (lt_of_lt_of_le ht_ge ((min_le_right _ _).trans (min_le_left _ _)))
            (lt_of_lt_of_le ht_ge ((min_le_right _ _).trans (min_le_right _ _))) hxy
          exact (mul_le_mul_of_nonneg_right
            ((min_le_right _ _).trans (min_le_right _ _)) hT₂_nn).trans hAnn_res
    have hm1 : min c₁ c₂ * T₁ ≤ c₁ * T₁ := mul_le_mul_of_nonneg_right (min_le_left _ _) hT₁_nn
    have hm2 : min c₁ c₂ * T₂ ≤ c₂ * T₂ := mul_le_mul_of_nonneg_right (min_le_right _ _) hT₂_nn
    dsimp only [C₁]; linarith only [hm1, hm2, hlow_T1, hlow_T2]
  · rw [integral_twoPoint_comm]
    set R : ℝ := d / 4
    have hR_pos : 0 < R := div_pos hd_pos (by norm_num)
    have hsplit := integral_twoPoint_split_le hw_norm hu_norm hδ0.le hn0
    dsimp only at hsplit
    have hb1 := hB1 hw hu (n : ℝ)
    simp_rw [Real.rpow_natCast] at hb1
    have h3 := hgt w hw R hR_pos
    have h4 := hgt u hu R hR_pos
    have hR_pow : R ^ ((n : ℝ) - (δ + (n : ℝ))) =
        (4 : ℝ) ^ δ * d ^ ((n : ℝ) - (δ + (n : ℝ))) := by
      dsimp only [R]
      rw [show (n : ℝ) - (δ + (n : ℝ)) = -δ by ring]
      exact div_four_rpow_neg hd_pos.le δ
    have hd_le := rpow_sub_add_le_term hδ hw_norm hu_norm (n : ℝ)
    rw [Real.rpow_natCast] at hd_le
    have hC_term : A₃ * R ^ ((n : ℝ) - (δ + (n : ℝ))) ≤
        A₃ * (4 : ℝ) ^ δ * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by
      rw [hR_pow]
      calc A₃ * ((4 : ℝ) ^ δ * d ^ ((n : ℝ) - (δ + (n : ℝ))))
          ≤ A₃ * ((4 : ℝ) ^ δ * ((2 : ℝ) ^ (δ - (n : ℝ)) * T₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hd_le (by positivity)) hA₃.le
        _ = A₃ * (4 : ℝ) ^ δ * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by ring
    have hb2 : R ^ (-δ) * ∫ ξ in {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
          ‖1 - ⟪u, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R},
        ‖1 - ⟪u, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) ≤
        ((4 : ℝ) ^ δ * A₂) * T₂ := by
      by_cases h1uR : 1 - ‖u‖ ≤ R
      · have heq := hle_eq u hu R hR_pos h1uR
        have h1u2_le : 1 - ‖u‖ ^ 2 ≤ 2 * (1 - ‖u‖) := by nlinarith [norm_nonneg u]
        have h1w2_le : 1 - ‖w‖ ^ 2 ≤ 2 * d := by
          have h1w := one_sub_norm_le_norm_one_sub_inner (x := w) (y := u) hu_norm.le
          nlinarith [norm_nonneg w]
        have ht_le : t ≤ (1 - ‖u‖) / R := by
          have hmob := one_sub_norm_sq_ballAutomorphism hu_norm hw_norm
          rw [norm_one_sub_inner_comm u w] at hmob
          change t = (1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2) / d ^ 2 at hmob
          rw [hmob]
          calc (1 - ‖u‖ ^ 2) * (1 - ‖w‖ ^ 2) / d ^ 2
              ≤ (2 * (1 - ‖u‖)) * (2 * d) / d ^ 2 :=
                div_le_div_of_nonneg_right
                  (mul_le_mul h1u2_le h1w2_le (by nlinarith [norm_nonneg w]) (by positivity))
                  (sq_nonneg d)
            _ = (1 - ‖u‖) / R := by dsimp only [R]; field_simp [hd_pos.ne']; norm_num
        have harg_le : Real.exp 1 * R / (1 - ‖u‖) ≤ Real.exp 1 / t := by
          have h1u_pos : 0 < 1 - ‖u‖ := sub_pos.mpr hu_norm
          have hinv : R / (1 - ‖u‖) ≤ 1 / t := by
            rw [div_le_div_iff₀ h1u_pos ht_pos, one_mul, mul_comm]
            exact (le_div_iff₀ hR_pos).mp ht_le
          have hmul_e := mul_le_mul_of_nonneg_left hinv (Real.exp_pos 1).le
          rwa [← mul_div_assoc, mul_one_div] at hmul_e
        have hlog_le : Real.log (Real.exp 1 * R / (1 - ‖u‖)) ≤ Real.log (Real.exp 1 / t) :=
          Real.log_le_log (by positivity : 0 < Real.exp 1 * R / (1 - ‖u‖)) harg_le
        have hmul := mul_le_mul_of_nonneg_left
          (heq.trans (mul_le_mul_of_nonneg_left hlog_le hA₂.le))
          (Real.rpow_nonneg hR_pos.le (-δ))
        refine hmul.trans_eq ?_
        dsimp only [R, T₂]
        rw [div_four_rpow_neg hd_pos.le δ, Real.rpow_neg hd_pos.le, div_eq_mul_inv]
        ring
      · push Not at h1uR
        have hB2_empty : {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 |
            ‖1 - ⟪u, (ξ : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ≤ R} = ∅ := by
          ext ξ
          simp only [Set.mem_ofPred_eq, mem_empty_iff_false, iff_false]
          have h1u := one_sub_norm_le_norm_one_sub_inner (x := u)
            (y := (ξ : EuclideanSpace ℂ (Fin n))) (norm_eq_of_mem_sphere ξ).le
          linarith
        rw [hB2_empty, setIntegral_empty, mul_zero]
        exact mul_nonneg (by positivity) hT₂_nn
    have h1_le : ((4 : ℝ) ^ n * A₁ + 2 * A₃ * (4 : ℝ) ^ δ * (2 : ℝ) ^ (δ - (n : ℝ))) * T₁ ≤
        C₂ * T₁ :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hT₁_nn
    have h2_le : ((4 : ℝ) ^ δ * A₂) * T₂ ≤ C₂ * T₂ :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hT₂_nn
    change ∫ η, ‖1 - ⟪w, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-δ) *
        ‖1 - ⟪u, (η : EuclideanSpace ℂ (Fin n))⟫_ℂ‖ ^ (-(n : ℝ)) ∂(unitSphereMeasure n) ≤
      C₂ * (T₁ + T₂)
    dsimp only [R, d, T₁, T₂] at hb2 h3 h4 hC_term h1_le h2_le
    dsimp only [T₁, T₂, d]
    linarith only [hsplit, hb1, hb2, h3, h4, hC_term, h1_le, h2_le]

/-- Supercritical–subcritical two-point Forelli–Rudin estimate on `S_n` (`n < δ`, `0 ≤ l < n`):
`∫ η, ‖1 - ⟪η, w⟫_ℂ‖ ^ (-δ) * ‖1 - ⟪η, u⟫_ℂ‖ ^ (-l) ∂σ ≍`
`(1 - ‖w‖²) ^ (n - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l` uniformly for `w, u ∈ B_n`. -/
theorem twoPointForelliRudin_sphere_gt_lt {n : ℕ} [NeZero n] {δ l : ℝ}
    (hδ : (n : ℝ) < δ) (hl0 : 0 ≤ l) (hln : l < n) :
    ∃ C₁ > 0, ∃ C₂ > 0,
      ∀ w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
      ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin n)) 1,
        C₁ * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l) ≤
          ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ∧
        ∫ η, ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), w⟫_ℂ‖ ^ (-δ) *
              ‖1 - ⟪(η : EuclideanSpace ℂ (Fin n)), u⟫_ℂ‖ ^ (-l)
            ∂(unitSphereMeasure n) ≤
          C₂ * ((1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / ‖1 - ⟪w, u⟫_ℂ‖ ^ l) := by
  have hδ0 : 0 < δ := lt_of_le_of_lt (Nat.cast_nonneg n) hδ
  have hsum : (n : ℝ) < δ + l := by linarith
  obtain ⟨c₁, hc₁, hlow⟩ := twoPoint_lower_of_gt_left (n := n) hδ0 hl0
  obtain ⟨A₁, hA₁, hB1⟩ := setIntegral_B1_le (n := n) hδ
  obtain ⟨A₂, hA₂, hltl⟩ := setIntegral_inner_rpow_le_of_lt (n := n) hl0 hln
  obtain ⟨A₃, hA₃, hgt⟩ := setIntegral_inner_rpow_gt_of_gt (n := n) hsum
  set C₂ : ℝ := (4 : ℝ) ^ l * A₁ +
    (A₂ + 2 * A₃) * (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ))
  refine ⟨c₁, hc₁, C₂, by positivity, fun w hw u hu ↦ ?_⟩
  refine ⟨hlow w hw u hu, ?_⟩
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have hu_norm : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
  rw [integral_twoPoint_comm]
  set d : ℝ := ‖1 - ⟪w, u⟫_ℂ‖
  have hd_pos : 0 < d := norm_one_sub_inner_pos hw_norm hu_norm.le
  set R : ℝ := d / 4
  have hR_pos : 0 < R := div_pos hd_pos (by norm_num)
  set T₁ : ℝ := (1 - ‖w‖ ^ 2) ^ ((n : ℝ) - δ) / d ^ l
  have hsplit := integral_twoPoint_split_le hw_norm hu_norm hδ0.le hl0
  have hb1 := hB1 hw hu l
  have h2 := hltl u hu R hR_pos
  have h3 := hgt w hw R hR_pos
  have h4 := hgt u hu R hR_pos
  have hR_pow : R ^ ((n : ℝ) - (δ + l)) = (4 : ℝ) ^ (δ + l - (n : ℝ)) *
      d ^ ((n : ℝ) - (δ + l)) := by
    dsimp only [R]
    rw [show (n : ℝ) - (δ + l) = -(δ + l - (n : ℝ)) by ring]
    exact div_four_rpow_neg hd_pos.le (δ + l - (n : ℝ))
  have hd_le := rpow_sub_add_le_term hδ hw_norm hu_norm l
  have hR_term : R ^ ((n : ℝ) - (δ + l)) ≤
      (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by
    rw [hR_pow]
    calc (4 : ℝ) ^ (δ + l - (n : ℝ)) * d ^ ((n : ℝ) - (δ + l))
        ≤ (4 : ℝ) ^ (δ + l - (n : ℝ)) * ((2 : ℝ) ^ (δ - (n : ℝ)) * T₁) :=
          mul_le_mul_of_nonneg_left hd_le (by positivity)
      _ = (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by ring
  have hb2 : R ^ (-δ) * (A₂ * R ^ ((n : ℝ) - l)) ≤
      A₂ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ := by
    have hpow : R ^ (-δ) * (A₂ * R ^ ((n : ℝ) - l)) = A₂ * R ^ ((n : ℝ) - (δ + l)) := by
      rw [mul_left_comm, ← Real.rpow_add hR_pos]; congr 2; ring
    rw [hpow]
    exact (mul_le_mul_of_nonneg_left hR_term hA₂.le).trans_eq (by ring)
  have hm2 := (mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hR_pos.le (-δ))).trans hb2
  have hC_term : A₃ * R ^ ((n : ℝ) - (δ + l)) ≤
      A₃ * (4 : ℝ) ^ (δ + l - (n : ℝ)) * (2 : ℝ) ^ (δ - (n : ℝ)) * T₁ :=
    (mul_le_mul_of_nonneg_left hR_term hA₃.le).trans_eq (by ring)
  dsimp only [C₂]; linarith

end TwoPointForelliRudin

end Complex
