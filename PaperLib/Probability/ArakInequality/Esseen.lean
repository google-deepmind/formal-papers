module

public import PaperLib.Probability.ArakInequality.Concentration
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.EuclideanKernel
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Multivariate Esseen Concentration Inequality and Subcube Covering Bounds

Establishes the volumetric subcube covering bound, the multivariate Esseen small-ball upper bound
(on both `ℓ^∞` cubes and Euclidean balls, unscaled and scaled), and the reverse multivariate Esseen
lower bound for probability measures with nonnegative real part of the characteristic function via
the tensor-product Bartlett window and Euclidean Fejér kernel, under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.concFunc_le_mul_ceil_pow`: volumetric subcube covering inequality bounding
  `concFunc F μ` by `(max 1 ⌈√d⌉)^d * ⌈μ / lam⌉^d * concFunc F lam`.
* `ProbabilityTheory.concFunc_le_integral_charFun_cube`: multivariate Esseen upper bound
  $Q(F, \tau) \le 4^d\,\tau^d \int_{\|\cdot\|_\infty \le 1/\tau} |\widehat{F}(t)|\,dt$.
* `ProbabilityTheory.concFunc_le_integral_charFun_euclidean`: multivariate Esseen inequality
  $Q(F, \tau) \le (4 \max(1, \sqrt{d}))^d\,\tau^d \int_{\|t\| \le 1/\tau} |\widehat{F}(t)|\,dt$.
* `ProbabilityTheory.concFunc_le_integral_charFun_euclidean_scale`: scaled multivariate Esseen
  inequality over $\{\|t\| \le a / \tau\}$ for arbitrary $a > 0$.
* `ProbabilityTheory.reverseEsseenConst`, `ProbabilityTheory.reverseEsseenConst_def`,
  `ProbabilityTheory.reverseEsseenConst_pos`, and
  `ProbabilityTheory.integral_cube_charFun_le_concFunc`: explicit dimension-dependent reverse
  Esseen inequality on the `ℓ^∞` cube $\{\|\cdot\|_\infty \le 1/\tau\}$.
* `ProbabilityTheory.integral_charFun_le_concFunc_euclidean`: reverse Esseen bound for probability
  measures with nonnegative real part of the characteristic function,
  $\tau^d \int_{\|t\| \le 1/\tau} (\widehat{F}(t)).\mathrm{re}\,dt \le
  (12\pi(1+d))^d\,Q(F, \tau)$.

## References

* C.-G. Esseen, *On the concentration function of a sum of independent random variables*,
  Z. Wahrsch. Verw. Gebiete 9 (1968), 290–308.
* G. Halász, *Estimates for the concentration function of combinatorial number theory and
  probability*, Period. Math. Hungar. 8 (1977), 197–211.
* T. V. Arak and A. Yu. Zaitsev, *Uniform limit theorems for sums of independent random
  variables*, Proc. Steklov Inst. Math. 174 (1988), 1–222.
* Friedrich Götze, Andrei Yu. Zaitsev, *Improved applications of Arak's inequalities to the
  Littlewood--Offord problem*, arXiv:2304.02268 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory RealInnerProductSpace Topology

namespace ProbabilityTheory

/-! ### 1. Volumetric Subcube Covering Bound -/

/-- Partitioning a closed Euclidean ball of diameter `μ > 0` into `(max 1 ⌈√d⌉ * ⌈μ / lam⌉)^d`
subcubes of side length at most `lam / √d` yields the volumetric covering upper bound for
`concFunc`. -/
theorem concFunc_le_mul_ceil_pow {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure F] {μ lam : ℝ} (hμ : 0 < μ) (hlam : 0 < lam) :
    concFunc F μ ≤
      ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ) ^ d * (⌈μ / lam⌉ : ℝ) ^ d * concFunc F lam := by
  let a : ℤ := max 1 ⌈Real.sqrt d⌉
  let b : ℤ := ⌈μ / lam⌉
  have ha1 : (1 : ℤ) ≤ a := le_max_left 1 _
  have hb1 : (1 : ℤ) ≤ b := Int.ceil_pos.mpr (div_pos hμ hlam)
  have ha_pos : (0 : ℝ) < (a : ℝ) := by dsimp [a]; exact_mod_cast lt_of_lt_of_le zero_lt_one ha1
  have ha_sqrt : Real.sqrt d ≤ (a : ℝ) :=
    (Int.le_ceil (Real.sqrt d)).trans
      (by dsimp [a]; exact_mod_cast le_max_right (1 : ℤ) ⌈Real.sqrt d⌉)
  have hb_div : μ / lam ≤ (b : ℝ) := Int.le_ceil (μ / lam)
  let N : ℕ := a.toNat * b.toNat
  have ha_int : (a.toNat : ℤ) = a := Int.toNat_of_nonneg (le_trans zero_le_one ha1)
  have hb_int : (b.toNat : ℤ) = b := Int.toNat_of_nonneg (le_trans zero_le_one hb1)
  have ha_cast : (a.toNat : ℝ) = (a : ℝ) := by exact_mod_cast ha_int
  have hb_cast : (b.toNat : ℝ) = (b : ℝ) := by exact_mod_cast hb_int
  have hN_cast : (N : ℝ) = (a : ℝ) * (b : ℝ) := by
    simp only [N, Nat.cast_mul, ha_cast, hb_cast]
  have hN_pos : 0 < N :=
    Nat.mul_pos (Int.pos_iff_toNat_pos.mp (lt_of_lt_of_le zero_lt_one ha1))
      (Int.pos_iff_toNat_pos.mp (lt_of_lt_of_le zero_lt_one hb1))
  have hN_rpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  let s : ℝ := μ / (N : ℝ)
  have hs_pos : 0 < s := div_pos hμ hN_rpos
  refine concFunc_le_of_forall fun x ↦ ?_
  let center : (Fin d → Fin N) → EuclideanSpace ℝ (Fin d) := fun k ↦
    WithLp.toLp 2 fun i : Fin d ↦ x.ofLp i - μ / 2 + (((k i : ℕ) : ℝ) + 1 / 2) * s
  have hcov : Metric.closedBall x (μ / 2) ⊆
      ⋃ k : Fin d → Fin N, Metric.closedBall (center k) (lam / 2) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm] at hy
    have hcoord_ex : ∀ i : Fin d, ∃ ki : Fin N,
        |y.ofLp i - (x.ofLp i - μ / 2 + (((ki : ℕ) : ℝ) + 1 / 2) * s)| ≤ s / 2 := by
      intro i
      have habs_i : |y.ofLp i - x.ofLp i| ≤ μ / 2 :=
        (PiLp.norm_apply_le (y - x) i).trans hy
      obtain ⟨hlo, hhi⟩ := abs_le.mp habs_i
      let u : ℝ := (y.ofLp i - x.ofLp i + μ / 2) / s
      have hu0 : 0 ≤ u := div_nonneg (by linarith) hs_pos.le
      have huN : u ≤ (N : ℝ) := by
        rw [div_le_iff₀ hs_pos]
        have hNs : (N : ℝ) * s = μ := mul_div_cancel₀ μ hN_rpos.ne'
        linarith
      by_cases hu_eq : u = (N : ℝ)
      · let ki : Fin N := ⟨N - 1, Nat.sub_lt hN_pos zero_lt_one⟩
        refine ⟨ki, ?_⟩
        have hk_cast : ((ki : ℕ) : ℝ) = (N : ℝ) - 1 := by
          dsimp [ki]
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hdiff_eq : y.ofLp i - x.ofLp i + μ / 2 = (N : ℝ) * s := by
          have h := congrArg (· * s) hu_eq
          dsimp [u] at h
          rwa [div_mul_cancel₀ _ hs_pos.ne'] at h
        have hval : y.ofLp i - (x.ofLp i - μ / 2 + (((ki : ℕ) : ℝ) + 1 / 2) * s) = s / 2 := by
          rw [hk_cast]
          linarith
        rw [hval, abs_of_pos (half_pos hs_pos)]
      · have hu_lt : u < (N : ℝ) := lt_of_le_of_ne huN hu_eq
        let ki : Fin N := ⟨⌊u⌋₊, (Nat.floor_lt hu0).mpr hu_lt⟩
        refine ⟨ki, ?_⟩
        have hfl_le : ((ki : ℕ) : ℝ) ≤ u := Nat.floor_le hu0
        have hlt_fl : u ≤ ((ki : ℕ) : ℝ) + 1 := (Nat.lt_floor_add_one u).le
        have hu_mul : y.ofLp i - x.ofLp i + μ / 2 = u * s :=
          (div_mul_cancel₀ _ hs_pos.ne').symm
        have hdiff : y.ofLp i - (x.ofLp i - μ / 2 + (((ki : ℕ) : ℝ) + 1 / 2) * s) =
            (u - (((ki : ℕ) : ℝ) + 1 / 2)) * s := by
          linarith
        have habs_u : |u - (((ki : ℕ) : ℝ) + 1 / 2)| ≤ 1 / 2 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        rw [hdiff, abs_mul, abs_of_pos hs_pos]
        calc |u - (((ki : ℕ) : ℝ) + 1 / 2)| * s ≤ (1 / 2 : ℝ) * s :=
              mul_le_mul_of_nonneg_right habs_u hs_pos.le
          _ = s / 2 := by ring
    choose k hk using hcoord_ex
    refine Set.mem_iUnion.mpr ⟨k, ?_⟩
    rw [Metric.mem_closedBall, dist_eq_norm]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Subsingleton.elim y (center k), sub_self, norm_zero]
      exact (half_pos hlam).le
    · have hsq_d : 0 < Real.sqrt d := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hd)
      have hs_half : s / 2 ≤ (lam / 2) / Real.sqrt d := by
        have hprod_ge : Real.sqrt d * (μ / lam) ≤ (N : ℝ) := by
          rw [hN_cast]
          exact mul_le_mul ha_sqrt hb_div (div_nonneg hμ.le hlam.le) ha_pos.le
        have hden_pos : 0 < 2 * (Real.sqrt d * (μ / lam)) := by positivity
        calc s / 2 = μ / (2 * (N : ℝ)) := by dsimp [s]; ring
          _ ≤ μ / (2 * (Real.sqrt d * (μ / lam))) := by gcongr
          _ = (lam / 2) / Real.sqrt d := by
              field_simp [hμ.ne', hlam.ne', hsq_d.ne']
      have hnorm_sq : ‖y - center k‖ ^ 2 ≤ (lam / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖(y - center k).ofLp i‖ ^ 2
            ≤ ∑ _i : Fin d, (s / 2) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos (half_pos hs_pos)]
              exact hk i
          _ = (d : ℝ) * (s / 2) ^ 2 := by simp
          _ ≤ (d : ℝ) * ((lam / 2) / Real.sqrt d) ^ 2 := by gcongr
          _ = (lam / 2) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg d)]
              field_simp [(Nat.cast_ne_zero.mpr hd.ne')]
      nlinarith [norm_nonneg (y - center k), half_pos hlam]
  have hsum_le : F.real (Metric.closedBall x (μ / 2)) ≤
      ∑ k : Fin d → Fin N, F.real (Metric.closedBall (center k) (lam / 2)) := by
    calc F.real (Metric.closedBall x (μ / 2))
        ≤ F.real (⋃ k : Fin d → Fin N, Metric.closedBall (center k) (lam / 2)) :=
          measureReal_mono hcov
      _ ≤ ∑ k : Fin d → Fin N, F.real (Metric.closedBall (center k) (lam / 2)) :=
          measureReal_iUnion_fintype_le _
  have hcard : (Fintype.card (Fin d → Fin N) : ℝ) = (a : ℝ) ^ d * (b : ℝ) ^ d := by
    simp [Fintype.card_fin, hN_cast, mul_pow]
  calc F.real (Metric.closedBall x (μ / 2))
      ≤ ∑ k : Fin d → Fin N, F.real (Metric.closedBall (center k) (lam / 2)) := hsum_le
    _ ≤ ∑ _k : Fin d → Fin N, concFunc F lam :=
        Finset.sum_le_sum fun k _ ↦ measureReal_closedBall_le_concFunc F (center k) lam
    _ = ((a : ℝ) ^ d * (b : ℝ) ^ d) * concFunc F lam := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]

/-! ### 2. Multivariate Esseen Small-Ball Upper Bounds -/

/-- Lower bound `2 / π ≤ Real.sinc u` for `|u| ≤ π / 2`. -/
private lemma two_div_pi_le_sinc_of_abs_le_pi_div_two {u : ℝ} (hu : |u| ≤ Real.pi / 2) :
    2 / Real.pi ≤ Real.sinc u := by
  have haux : ∀ {t : ℝ}, 0 ≤ t → t ≤ Real.pi / 2 → 2 / Real.pi ≤ Real.sinc t := by
    intro t ht0 ht
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · rw [Real.sinc_zero]
      exact (div_le_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
    · rw [Real.sinc_of_ne_zero ht_pos.ne', le_div_iff₀ ht_pos]
      exact Real.mul_le_sin ht0 ht
  rcases le_total 0 u with hu0 | hu0
  · exact haux hu0 ((abs_of_nonneg hu0) ▸ hu)
  · rw [← Real.sinc_neg]
    exact haux (neg_nonneg.mpr hu0) (by rwa [abs_of_nonpos hu0] at hu)

/-- Finite product monotonicity for nonnegative real factors. -/
private lemma prod_le_prod_real {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a s))
    have hprod_f : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hprod_f hga

/-- Pointwise lower bound on `PaperLib.Real.mEuclideanFejerKernel` at bandwidth `(2 * π * τ)⁻¹`
inside the closed Euclidean ball of radius `τ / 2`. -/
private lemma inv_eight_pi_tau_pow_le_mEuclideanFejerKernel {d : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ Metric.closedBall 0 (τ / 2)) :
    ((8 * Real.pi * τ)⁻¹) ^ d ≤
      PaperLib.Real.mEuclideanFejerKernel (fun _ : Fin d ↦ (2 * Real.pi * τ)⁻¹) y.ofLp := by
  rw [Metric.mem_closedBall, dist_zero_right] at hy
  let T₁ : ℝ := (2 * Real.pi * τ)⁻¹
  have hT₁ : 0 < T₁ := inv_pos.mpr (by positivity)
  have hcoord :
      ∀ i : Fin d, (8 * Real.pi * τ)⁻¹ ≤ PaperLib.Real.euclideanFejerKernel T₁ (y.ofLp i) := by
    intro i
    have hyi : |y.ofLp i| ≤ τ / 2 := (PiLp.norm_apply_le y i).trans hy
    have hu : |Real.pi * T₁ * y.ofLp i| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos hT₁]
      calc Real.pi * T₁ * |y.ofLp i|
          ≤ Real.pi * (2 * Real.pi * τ)⁻¹ * (τ / 2) := by gcongr
        _ = 1 / 4 := by field_simp [Real.pi_pos.ne', hτ.ne']; ring
        _ ≤ Real.pi / 2 := by linarith [Real.pi_gt_three]
    have hsinc : 1 / 2 ≤ Real.sinc (Real.pi * T₁ * y.ofLp i) := by
      calc (1 / 2 : ℝ) = 2 / 4 := by norm_num
        _ ≤ 2 / Real.pi := div_le_div_of_nonneg_left zero_le_two Real.pi_pos Real.pi_lt_four.le
        _ ≤ Real.sinc (Real.pi * T₁ * y.ofLp i) := two_div_pi_le_sinc_of_abs_le_pi_div_two hu
    have hsq : 1 / 4 ≤ Real.sinc (Real.pi * T₁ * y.ofLp i) ^ 2 := by nlinarith
    rw [PaperLib.Real.euclideanFejerKernel_of_pos hT₁]
    calc (8 * Real.pi * τ)⁻¹ = T₁ * (1 / 4) := by dsimp [T₁]; ring
      _ ≤ T₁ * Real.sinc (Real.pi * T₁ * y.ofLp i) ^ 2 := by gcongr
  rw [PaperLib.Real.mEuclideanFejerKernel_def]
  calc ((8 * Real.pi * τ)⁻¹) ^ d
      = ∏ _i : Fin d, (8 * Real.pi * τ)⁻¹ := by simp
    _ ≤ ∏ i : Fin d, PaperLib.Real.euclideanFejerKernel T₁ (y.ofLp i) :=
        prod_le_prod_real Finset.univ (fun _ _ ↦ inv_nonneg.mpr (by positivity))
          (fun i _ ↦ hcoord i)

/-- Characterization and compactness of the `ℓ^∞`-box
`{t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ R}` for `R ≥ 0`. -/
private lemma setOf_norm_ofLp_le_eq_forall {d : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ R} =
      {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |t.ofLp i| ≤ R} := by
  ext t
  simp only [Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg hR, Real.norm_eq_abs]

private lemma measurableSet_norm_ofLp_le {d : ℕ} (R : ℝ) :
    MeasurableSet {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ R} :=
  measurableSet_Iic.preimage ((EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable.norm)

private lemma isCompact_norm_ofLp_le {d : ℕ} (R : ℝ) :
    IsCompact {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ R} := by
  by_cases hR : 0 ≤ R
  · have heq : {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ R} =
        (WithLp.ofLp) ⁻¹' (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-R) R) := by
      rw [setOf_norm_ofLp_le_eq_forall hR]
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, abs_le]
    rw [heq]
    exact (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)
  · have hempty : {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ R} = ∅ := by
      ext t
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro hle
      exact hR ((norm_nonneg _).trans hle)
    rw [hempty]
    exact isCompact_empty

/-- Change of variables `t = (2 * π) • WithLp.toLp 2 ξ` for nonnegative measurable functions on
`EuclideanSpace ℝ (Fin d)`. -/
private lemma integral_two_pi_smul_toLp {d : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : MeasurableSet S)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_int : IntegrableOn g S) :
    ∫ ξ in (fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) ⁻¹' S,
      g ((2 * Real.pi) • WithLp.toLp 2 ξ) =
      ((2 * Real.pi)⁻¹) ^ d * ∫ t in S, g t := by
  have hc : 0 < 2 * Real.pi := by positivity
  let φ : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d) :=
    fun ξ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have hφ_meas : Measurable φ :=
    (continuous_const_smul (2 * Real.pi)).measurable.comp htoLp_meas
  have hmap : Measure.map φ volume =
      ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    have hcomp : φ = (fun t : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) • t) ∘ WithLp.toLp 2 := rfl
    rw [hcomp, ← Measure.map_map (continuous_const_smul (2 * Real.pi)).measurable htoLp_meas,
      (PiLp.volume_preserving_toLp (Fin d)).map_eq,
      Measure.map_addHaar_smul volume hc.ne', finrank_euclideanSpace_fin,
      abs_of_pos (inv_pos.mpr (pow_pos hc d)), inv_pow]
  have hlint : ∫⁻ ξ in φ ⁻¹' S, ENNReal.ofReal (g (φ ξ)) =
      ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) * ∫⁻ t in S, ENNReal.ofReal (g t) := by
    rw [← setLIntegral_map hS (hg_meas.ennreal_ofReal) hφ_meas, hmap,
      Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]
  have hint_φ : IntegrableOn (fun ξ ↦ g (φ ξ)) (φ ⁻¹' S) := by
    refine (MeasureTheory.integrable_indicator_iff (hφ_meas hS)).mp ?_
    have heq : (φ ⁻¹' S).indicator (fun ξ ↦ g (φ ξ)) = (S.indicator g) ∘ φ := by
      ext ξ
      by_cases hξ : φ ξ ∈ S <;> simp [hξ]
    rw [heq]
    have hmap_int : Integrable (S.indicator g) (Measure.map φ volume) := by
      rw [hmap]
      exact (hg_int.integrable_indicator hS).smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure (hg_meas.indicator hS).aestronglyMeasurable
      hφ_meas.aemeasurable).mp hmap_int
  have hreal := congrArg ENNReal.toReal hlint
  rw [← ofReal_integral_eq_lintegral_ofReal hint_φ (ae_of_all _ fun ξ ↦ hg_nonneg (φ ξ)),
    ENNReal.toReal_ofReal (setIntegral_nonneg (hφ_meas hS) fun ξ _ ↦ hg_nonneg (φ ξ)),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg),
    ENNReal.toReal_ofReal (setIntegral_nonneg hS fun t _ ↦ hg_nonneg t)] at hreal
  exact hreal

/-- Origin-centered Esseen small-ball upper bound via the multidimensional Bartlett window and
Euclidean Fejér kernel. -/
private lemma measureReal_closedBall_zero_le_esseen {d : ℕ}
    (F : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure F]
    {τ : ℝ} (hτ : 0 < τ) :
    F.real (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (τ / 2)) ≤
      (4 : ℝ) ^ d * τ ^ d *
        ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹},
          ‖MeasureTheory.charFun F t‖ := by
  let T₁ : ℝ := (2 * Real.pi * τ)⁻¹
  let T : Fin d → ℝ := fun _ ↦ T₁
  have hT₁ : 0 < T₁ := inv_pos.mpr (by positivity)
  have hT : ∀ i : Fin d, 0 < T i := fun _ ↦ hT₁
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have hK_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      PaperLib.Real.mEuclideanFejerKernel T y.ofLp) :=
    (PaperLib.Real.continuous_mEuclideanFejerKernel T).measurable.comp hofLp_meas
  have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      PaperLib.Real.mEuclideanFejerKernel T y.ofLp) F := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (∏ _i : Fin d, T₁) ?_
    exact ae_of_all F fun y ↦ by
      rw [Real.norm_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg T y.ofLp)]
      exact PaperLib.Real.mEuclideanFejerKernel_le (fun _ ↦ hT₁.le) y.ofLp
  have hball_le : ((8 * Real.pi * τ)⁻¹) ^ d * F.real (Metric.closedBall 0 (τ / 2)) ≤
      ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F := by
    calc ((8 * Real.pi * τ)⁻¹) ^ d * F.real (Metric.closedBall 0 (τ / 2))
        = ∫ _y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (τ / 2),
            ((8 * Real.pi * τ)⁻¹) ^ d ∂F := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (τ / 2),
            PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top F _))
            hK_int.integrableOn Metric.isClosed_closedBall.measurableSet fun y hy ↦ ?_
          exact inv_eight_pi_tau_pow_le_mEuclideanFejerKernel hτ hy
      _ ≤ ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F :=
          setIntegral_le_integral hK_int
            (ae_of_all F fun y ↦ PaperLib.Real.mEuclideanFejerKernel_nonneg T _)
  let G : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℂ := fun y ξ ↦
    (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ξ i * y.ofLp i)
  have hG_meas : Measurable (uncurry G) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        (PaperLib.Real.mEuclideanBartlettWeight T p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable.comp measurable_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * p.1.ofLp i)) := by
      refine Complex.continuous_exp.measurable.comp (Measurable.const_mul ?_ _)
      exact Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_snd).mul
            ((measurable_pi_apply i).comp (hofLp_meas.comp measurable_fst)))
    exact h1.mul h2
  have hG_int : Integrable (uncurry G) (F.prod volume) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    have hnorm : ∀ p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ),
        ‖uncurry G p‖ₑ = ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T p.2) := by
      intro p
      dsimp [uncurry, G]
      have hexp :
          ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * p.1.ofLp i)‖ = 1 := by
        have harg : 2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * p.1.ofLp i =
            ((2 * Real.pi * ∑ i : Fin d, p.2 i * p.1.ofLp i : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T p.2), hexp, mul_one]
    have hnorm_fun : (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ ‖uncurry G p‖ₑ) =
        fun p ↦ ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T p.2) := funext hnorm
    change ∫⁻ p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ), ‖uncurry G p‖ₑ ∂(F.prod volume) < ⊤
    rw [hnorm_fun, lintegral_prod_symm
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T p.2))
      ((ENNReal.measurable_ofReal.comp
        ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable.comp
          measurable_snd)).aemeasurable)]
    have hconst_lint : (∫⁻ (x : Fin d → ℝ),
        ∫⁻ (_y : EuclideanSpace ℝ (Fin d)),
          ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T x) ∂F) =
        ∫⁻ (x : Fin d → ℝ), ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T x) := by
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const, measure_univ, mul_one]
    rw [hconst_lint]
    have hfin : ∫⁻ x : Fin d → ℝ, ‖PaperLib.Real.mEuclideanBartlettWeight T x‖ₑ < ⊤ :=
      (PaperLib.Real.integrable_mEuclideanBartlettWeight T).2
    convert hfin using 2
    ext x
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T x)]
  have hfubini : ((∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F : ℝ) : ℂ) =
      ∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
        MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ) := by
    rw [← integral_complex_ofReal]
    have hleft : (∫ y, (PaperLib.Real.mEuclideanFejerKernel T y.ofLp : ℂ) ∂F) =
        ∫ y, (∫ ξ : Fin d → ℝ, G y ξ) ∂F := by
      refine integral_congr_ae (ae_of_all F fun y ↦ ?_)
      exact (PaperLib.Real.integral_mEuclideanBartlettWeight_mul_cexp hT y.ofLp).symm
    rw [hleft, MeasureTheory.integral_integral_swap hG_int]
    refine integral_congr_ae (ae_of_all volume fun ξ ↦ ?_)
    dsimp [G]
    rw [integral_const_mul, MeasureTheory.charFun_apply]
    congr 1
    refine integral_congr_ae (ae_of_all F fun y ↦ ?_)
    dsimp only
    congr 1
    rw [PiLp.inner_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hnorm_bound : ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F ≤
      ∫ ξ : Fin d → ℝ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
        ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by
    have hnonneg_int : 0 ≤ ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F :=
      integral_nonneg fun y ↦ PaperLib.Real.mEuclideanFejerKernel_nonneg T y.ofLp
    calc ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F
        = ‖((∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg hnonneg_int]
      _ = ‖∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
            MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by rw [hfubini]
      _ ≤ ∫ ξ : Fin d → ℝ, ‖(PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
            MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ :=
          norm_integral_le_integral_norm _
      _ = ∫ ξ : Fin d → ℝ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
            ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by
          refine integral_congr_ae (ae_of_all volume fun ξ ↦ ?_)
          dsimp only
          rw [norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T ξ)]
  let C_T : Set (Fin d → ℝ) := Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-T₁) T₁
  let Q_τ : Set (EuclideanSpace ℝ (Fin d)) :=
    {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹}
  have hQ_meas : MeasurableSet Q_τ := measurableSet_norm_ofLp_le τ⁻¹
  have hφ_meas : Measurable (fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) :=
    (continuous_const_smul (2 * Real.pi)).measurable.comp htoLp_meas
  have hpre_eq :
      (fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) ⁻¹' Q_τ = C_T := by
    have hQ_eq := setOf_norm_ofLp_le_eq_forall (d := d) (inv_nonneg.mpr hτ.le)
    ext ξ
    simp only [Set.mem_preimage, Q_τ, hQ_eq, C_T, Set.mem_ofPred_eq, Set.mem_univ_pi, Set.mem_Icc,
      PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
    refine forall_congr' fun i ↦ ?_
    rw [← abs_le, ← le_div_iff₀' (by positivity : 0 < 2 * Real.pi)]
    have hdiv : τ⁻¹ / (2 * Real.pi) = T₁ := by
      dsimp [T₁]; field_simp [Real.pi_pos.ne', hτ.ne']
    rw [hdiv]
  have hC_meas : MeasurableSet C_T := hpre_eq ▸ hφ_meas hQ_meas
  have hQ_compact : IsCompact Q_τ := isCompact_norm_ofLp_le τ⁻¹
  have hchar_int : IntegrableOn (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖MeasureTheory.charFun F t‖)
      Q_τ :=
    IntegrableOn.of_bound hQ_compact.measure_lt_top
      (MeasureTheory.stronglyMeasurable_charFun.norm.aestronglyMeasurable) 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact MeasureTheory.norm_charFun_le_one t)
  have hξ_int : Integrable (fun ξ : Fin d → ℝ ↦ PaperLib.Real.mEuclideanBartlettWeight T ξ *
      ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖) := by
    refine (PaperLib.Real.integrable_mEuclideanBartlettWeight T).mono' ?_ ?_
    · exact ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable.mul
        (MeasureTheory.measurable_charFun.norm.comp hφ_meas)).aestronglyMeasurable
    · exact ae_of_all volume fun ξ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T ξ)
          (norm_nonneg _))]
        exact mul_le_of_le_one_right (PaperLib.Real.mEuclideanBartlettWeight_nonneg T ξ)
          (MeasureTheory.norm_charFun_le_one _)
  have hbox_le : ∫ ξ : Fin d → ℝ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
      ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ ≤
      ∫ ξ in C_T, ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ := by
    have hsupp : ∫ ξ in C_Tᶜ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
        ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun ξ hξ ↦ ?_
      simp only [C_T, Set.mem_compl_iff, Set.mem_univ_pi, Set.mem_Icc, not_forall] at hξ
      obtain ⟨i, hi⟩ := hξ
      have hbw0 : PaperLib.Real.mEuclideanBartlettWeight T ξ = 0 := by
        rw [PaperLib.Real.mEuclideanBartlettWeight_def]
        refine Finset.prod_eq_zero (Finset.mem_univ i)
          (PaperLib.Real.euclideanBartlettWeight_of_le_abs ?_)
        by_contra! hlt
        exact hi (abs_le.mp hlt.le)
      simp [hbw0]
    rw [← integral_add_compl hC_meas hξ_int, hsupp, add_zero]
    have hchar_ξ_int : IntegrableOn
        (fun ξ : Fin d → ℝ ↦ ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖)
        C_T := by
      rw [← hpre_eq]
      refine (MeasureTheory.integrable_indicator_iff (hφ_meas hQ_meas)).mp ?_
      have heq : ((fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) ⁻¹' Q_τ).indicator
          (fun ξ ↦ ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖) =
          (Q_τ.indicator (fun t ↦ ‖MeasureTheory.charFun F t‖)) ∘
            (fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) := by
        ext ξ
        by_cases hξ : (2 * Real.pi) • WithLp.toLp 2 ξ ∈ Q_τ <;> simp [hξ]
      rw [heq]
      have hmap : Measure.map (fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) volume =
          ENNReal.ofReal (((2 * Real.pi)⁻¹) ^ d) •
            (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
        have hc : 0 < 2 * Real.pi := by positivity
        have hcomp : (fun ξ : Fin d → ℝ ↦ (2 * Real.pi) • WithLp.toLp 2 ξ) =
            (fun t : EuclideanSpace ℝ (Fin d) ↦ (2 * Real.pi) • t) ∘ WithLp.toLp 2 := rfl
        rw [hcomp, ← Measure.map_map (continuous_const_smul (2 * Real.pi)).measurable htoLp_meas,
          (PiLp.volume_preserving_toLp (Fin d)).map_eq,
          Measure.map_addHaar_smul volume hc.ne', finrank_euclideanSpace_fin,
          abs_of_pos (inv_pos.mpr (pow_pos hc d)), inv_pow]
      refine (integrable_map_measure
        (MeasureTheory.stronglyMeasurable_charFun.norm.indicator hQ_meas).aestronglyMeasurable
        hφ_meas.aemeasurable).mp ?_
      rw [hmap]
      exact (hchar_int.integrable_indicator hQ_meas).smul_measure ENNReal.ofReal_ne_top
    refine setIntegral_mono_on hξ_int.integrableOn hchar_ξ_int hC_meas fun ξ _ ↦ ?_
    exact mul_le_of_le_one_left (norm_nonneg _)
      (PaperLib.Real.mEuclideanBartlettWeight_le_one T ξ)
  have hcov_var : ∫ ξ in C_T, ‖MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)‖ =
      ((2 * Real.pi)⁻¹) ^ d * ∫ t in Q_τ, ‖MeasureTheory.charFun F t‖ := by
    rw [← hpre_eq]
    exact integral_two_pi_smul_toLp hQ_meas MeasureTheory.measurable_charFun.norm
      (fun _ ↦ norm_nonneg _) hchar_int
  have hchain : ((8 * Real.pi * τ)⁻¹) ^ d * F.real (Metric.closedBall 0 (τ / 2)) ≤
      ((2 * Real.pi)⁻¹) ^ d * ∫ t in Q_τ, ‖MeasureTheory.charFun F t‖ :=
    hball_le.trans (hnorm_bound.trans (hbox_le.trans_eq hcov_var))
  have hpos_pow : 0 < (8 * Real.pi * τ) ^ d := by positivity
  have hmul := mul_le_mul_of_nonneg_left hchain hpos_pow.le
  have hlhs_simp : (8 * Real.pi * τ) ^ d *
      (((8 * Real.pi * τ)⁻¹) ^ d * F.real (Metric.closedBall 0 (τ / 2))) =
      F.real (Metric.closedBall 0 (τ / 2)) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul]
  have hrhs_simp : (8 * Real.pi * τ) ^ d *
      (((2 * Real.pi)⁻¹) ^ d * ∫ t in Q_τ, ‖MeasureTheory.charFun F t‖) =
      (4 : ℝ) ^ d * τ ^ d * ∫ t in Q_τ, ‖MeasureTheory.charFun F t‖ := by
    rw [← mul_assoc, ← mul_pow, ← mul_pow]
    congr 2
    field_simp [Real.pi_pos.ne']
    ring
  linarith [hlhs_simp, hrhs_simp]

/-- **Multivariate Esseen small-ball inequality on the `ℓ^∞` cube**: for any Borel probability
measure `F` on `EuclideanSpace ℝ (Fin d)` and any `τ > 0`,
`concFunc F τ ≤ 4^d τ^d ∫_{‖t.ofLp‖ ≤ τ⁻¹} ‖charFun F t‖ dt`. -/
theorem concFunc_le_integral_charFun_cube {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F] {τ : ℝ} (hτ : 0 < τ) :
    concFunc F τ ≤
      (4 : ℝ) ^ d * τ ^ d *
        ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹},
          ‖MeasureTheory.charFun F t‖ := by
  refine concFunc_le_of_forall fun x₀ ↦ ?_
  let F₀ : Measure (EuclideanSpace ℝ (Fin d)) := F.map (fun y ↦ y + (-x₀))
  have hmeas_shift : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦ y + (-x₀)) :=
    (continuous_add_const (-x₀)).measurable
  have hF₀_prob : IsProbabilityMeasure F₀ :=
    isProbabilityMeasure_iff.mpr (by
      rw [Measure.map_apply hmeas_shift MeasurableSet.univ, Set.preimage_univ, measure_univ])
  have hball_shift : F.real (Metric.closedBall x₀ (τ / 2)) =
      F₀.real (Metric.closedBall 0 (τ / 2)) := by
    rw [measureReal_def, measureReal_def,
      Measure.map_apply hmeas_shift Metric.isClosed_closedBall.measurableSet]
    congr 2
    ext y
    simp [Metric.mem_closedBall, dist_eq_norm, sub_eq_add_neg]
  have hchar_shift : ∀ t : EuclideanSpace ℝ (Fin d),
      ‖MeasureTheory.charFun F₀ t‖ = ‖MeasureTheory.charFun F t‖ := by
    intro t
    dsimp [F₀]
    rw [MeasureTheory.charFun_map_add_const (-x₀) t, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hball_shift]
  simpa only [hchar_shift] using measureReal_closedBall_zero_le_esseen F₀ hτ

/-- **Multivariate Esseen concentration inequality**: for any Borel probability measure `F` on
$\mathbb{R}^d$ and any $\tau > 0$,
$Q(F, \tau) \le (4 \max(1, \sqrt{d}))^d \tau^d \int_{\|t\| \le 1/\tau} \|\widehat{F}(t)\|\,dt$. -/
theorem concFunc_le_integral_charFun_euclidean {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F] {τ : ℝ} (hτ : 0 < τ) :
    concFunc F τ ≤
      (4 * max 1 (Real.sqrt d)) ^ d * τ ^ d *
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), ‖charFun F t‖ := by
  let s : ℝ := max 1 (Real.sqrt d)
  have hs_ge : 1 ≤ s := le_max_left 1 _
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge
  have hsτ_pos : 0 < s * τ := mul_pos hs_pos hτ
  have hmono : concFunc F τ ≤ concFunc F (s * τ) :=
    concFunc_mono F (le_mul_of_one_le_left hτ.le hs_ge)
  have hcube := concFunc_le_integral_charFun_cube F hsτ_pos
  have hsub : {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ (s * τ)⁻¹} ⊆
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ) := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · rw [Subsingleton.elim t 0, norm_zero]
      exact (one_div_pos.mpr hτ).le
    · have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hsd_pos : 0 < Real.sqrt d := Real.sqrt_pos.mpr hd_pos
      have hsd_le : Real.sqrt d ≤ s := le_max_right 1 _
      have hsq : ‖t‖ ^ 2 ≤ (1 / τ) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        calc ∑ i : Fin d, ‖t.ofLp i‖ ^ 2
            ≤ ∑ _i : Fin d, ((s * τ)⁻¹) ^ 2 := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              have hi : ‖t.ofLp i‖ ≤ (s * τ)⁻¹ := (norm_le_pi_norm t.ofLp i).trans ht
              exact pow_le_pow_left₀ (norm_nonneg _) hi 2
          _ = (d : ℝ) * ((s * τ)⁻¹) ^ 2 := by simp
          _ ≤ (d : ℝ) * ((Real.sqrt d * τ)⁻¹) ^ 2 := by gcongr
          _ = (1 / τ) ^ 2 := by
              rw [inv_pow, mul_pow, Real.sq_sqrt hd_pos.le]
              field_simp [hd_pos.ne', hτ.ne']
      nlinarith [norm_nonneg t, one_div_pos.mpr hτ]
  have hint : IntegrableOn (fun t : EuclideanSpace ℝ (Fin d) ↦ ‖charFun F t‖)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ)) volume :=
    IntegrableOn.of_bound (isCompact_closedBall 0 (1 / τ)).measure_lt_top
      (MeasureTheory.stronglyMeasurable_charFun.norm.aestronglyMeasurable) 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        exact MeasureTheory.norm_charFun_le_one t)
  have hint_le : ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ (s * τ)⁻¹}, ‖charFun F t‖ ≤
      ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), ‖charFun F t‖ :=
    setIntegral_mono_set hint (ae_of_all _ fun _ ↦ norm_nonneg _) (Eventually.of_forall hsub)
  calc concFunc F τ
      ≤ concFunc F (s * τ) := hmono
    _ ≤ (4 : ℝ) ^ d * (s * τ) ^ d *
          ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ (s * τ)⁻¹}, ‖charFun F t‖ := hcube
    _ ≤ (4 : ℝ) ^ d * (s * τ) ^ d *
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), ‖charFun F t‖ :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ = (4 * s) ^ d * τ ^ d *
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), ‖charFun F t‖ := by
        rw [mul_pow (4 : ℝ) s, mul_pow s τ]; ring

/-- Scaled multivariate Esseen inequality over $\{\|t\| \le a / \tau\}$ for arbitrary $a > 0$:
combines `concFunc_scale_le_euclidean` with `concFunc_le_integral_charFun_euclidean`. -/
theorem concFunc_le_integral_charFun_euclidean_scale {d : ℕ}
    (F : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure F] {a τ : ℝ} (ha : 0 < a)
    (hτ : 0 < τ) :
    concFunc F τ ≤
      ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊a⌋₊ : ℝ))) ^ d *
        (4 * max 1 (Real.sqrt d)) ^ d * (τ / a) ^ d *
          ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / τ), ‖charFun F t‖ := by
  have h1 := concFunc_scale_le_euclidean F ha (div_pos hτ ha)
  rw [mul_div_cancel₀ τ ha.ne'] at h1
  have h2 := concFunc_le_integral_charFun_euclidean F (div_pos hτ ha)
  rw [one_div_div] at h2
  calc concFunc F τ
      ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊a⌋₊ : ℝ))) ^ d * concFunc F (τ / a) := h1
    _ ≤ ((max 1 (Nat.ceil (Real.sqrt d)) : ℝ) * (1 + (⌊a⌋₊ : ℝ))) ^ d *
          ((4 * max 1 (Real.sqrt d)) ^ d * (τ / a) ^ d *
            ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (a / τ),
              ‖charFun F t‖) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

/-! ### 3. Reverse Multivariate Esseen Lower Bounds -/

/-- Univariate `τ`-independent profile majorizing `euclideanFejerKernel ((π τ)⁻¹)` on intervals
`[m δ, (m + 1) δ)` with `δ = τ / M`. -/
private noncomputable def fejerGridBound (M : ℝ) (m : ℤ) : ℝ :=
  if m = 0 ∨ m = -1 then 1
  else if 0 < m then M ^ 2 / (m : ℝ) ^ 2
  else M ^ 2 / ((m + 1 : ℝ) ^ 2)

private lemma fejerGridBound_nonneg (M : ℝ) (m : ℤ) : 0 ≤ fejerGridBound M m := by
  dsimp [fejerGridBound]
  split_ifs <;> positivity

private lemma fejerGridBound_zero (M : ℝ) : fejerGridBound M 0 = 1 := by
  simp [fejerGridBound]

private lemma summable_fejerGridBound (M : ℝ) : Summable (fejerGridBound M) := by
  have hp : Summable (fun m : ℤ ↦ M ^ 2 * (1 / (m : ℝ) ^ 2)) :=
    (Real.summable_one_div_int_pow.mpr (by norm_num : 1 < 2)).mul_left (M ^ 2)
  have hshift : Summable (fun m : ℤ ↦ M ^ 2 * (1 / ((m + 1 : ℝ) ^ 2))) := by
    have hcomp : Summable ((fun m : ℤ ↦ M ^ 2 * (1 / (m : ℝ) ^ 2)) ∘ Equiv.addRight (1 : ℤ)) :=
      (Equiv.addRight (1 : ℤ)).summable_iff.mpr hp
    refine hcomp.congr fun m ↦ ?_
    dsimp [Function.comp]
    push_cast
    rfl
  have hdom : Summable (fun m : ℤ ↦
      (if m = 0 ∨ m = -1 then (1 : ℝ) else 0) +
        M ^ 2 * (1 / (m : ℝ) ^ 2) + M ^ 2 * (1 / ((m + 1 : ℝ) ^ 2))) := by
    refine Summable.add (Summable.add ?_ hp) hshift
    refine summable_of_ne_finset_zero (s := ({0, -1} : Finset ℤ)) fun m hm ↦ ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
    simp [hm.1, hm.2]
  refine Summable.of_nonneg_of_le (fejerGridBound_nonneg M) (fun m ↦ ?_) hdom
  dsimp [fejerGridBound]
  split_ifs with h01 hpos
  · have h1 : 0 ≤ M ^ 2 * (1 / (m : ℝ) ^ 2) := by positivity
    have h2 : 0 ≤ M ^ 2 * (1 / ((m + 1 : ℝ) ^ 2)) := by positivity
    linarith
  · have h2 : 0 ≤ M ^ 2 * (1 / ((m + 1 : ℝ) ^ 2)) := by positivity
    linarith [show M ^ 2 / (m : ℝ) ^ 2 = M ^ 2 * (1 / (m : ℝ) ^ 2) by ring]
  · have h1 : 0 ≤ M ^ 2 * (1 / (m : ℝ) ^ 2) := by positivity
    linarith [show M ^ 2 / ((m + 1 : ℝ) ^ 2) = M ^ 2 * (1 / ((m + 1 : ℝ) ^ 2)) by ring]

private lemma euclideanFejerKernel_le_mul_fejerGridBound {τ M y : ℝ}
    (hτ : 0 < τ) (hM : 0 < M) {m : ℤ}
    (hy : y ∈ Set.Ico ((m : ℝ) * (τ / M)) (((m : ℝ) + 1) * (τ / M))) :
    PaperLib.Real.euclideanFejerKernel (Real.pi * τ)⁻¹ y ≤
      (Real.pi * τ)⁻¹ * fejerGridBound M m := by
  let T : ℝ := (Real.pi * τ)⁻¹
  let δ : ℝ := τ / M
  have hT : 0 < T := inv_pos.mpr (by positivity)
  have hδ : 0 < δ := div_pos hτ hM
  dsimp [fejerGridBound]
  split_ifs with h01 hpos
  · rw [mul_one]
    exact PaperLib.Real.euclideanFejerKernel_le hT.le y
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Int.cast_pos.mpr hpos
    have hy_ge : (m : ℝ) * δ ≤ y := hy.1
    have hy_pos : 0 < y := lt_of_lt_of_le (mul_pos hm_pos hδ) hy_ge
    rw [PaperLib.Real.euclideanFejerKernel_of_ne_zero hT hy_pos.ne']
    have hsin : Real.sin (Real.pi * T * y) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hy_sq : ((m : ℝ) * δ) ^ 2 ≤ y ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_pos (mul_pos hm_pos hδ), abs_of_pos hy_pos]; exact hy_ge)
    have hden_pos : 0 < Real.pi ^ 2 * T * ((m : ℝ) * δ) ^ 2 := by positivity
    calc Real.sin (Real.pi * T * y) ^ 2 / (Real.pi ^ 2 * T * y ^ 2)
        ≤ 1 / (Real.pi ^ 2 * T * y ^ 2) := by gcongr
      _ ≤ 1 / (Real.pi ^ 2 * T * ((m : ℝ) * δ) ^ 2) := by gcongr
      _ = T * (M ^ 2 / (m : ℝ) ^ 2) := by
          dsimp [T, δ]
          field_simp [Real.pi_pos.ne', hτ.ne', hM.ne', hm_pos.ne']
  · push Not at h01 hpos
    have hm1_neg : (m : ℝ) + 1 < 0 := by exact_mod_cast (show m + 1 < 0 by omega)
    have hy_lt : y < ((m : ℝ) + 1) * δ := hy.2
    have hm1_δ_neg : ((m : ℝ) + 1) * δ < 0 := mul_neg_of_neg_of_pos hm1_neg hδ
    have hy_neg : y < 0 := lt_trans hy_lt hm1_δ_neg
    rw [PaperLib.Real.euclideanFejerKernel_of_ne_zero hT hy_neg.ne]
    have hsin : Real.sin (Real.pi * T * y) ^ 2 ≤ 1 := Real.sin_sq_le_one _
    have hy_sq : (((m : ℝ) + 1) * δ) ^ 2 ≤ y ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_neg hm1_δ_neg, abs_of_neg hy_neg]; linarith)
    have hden_pos : 0 < Real.pi ^ 2 * T * (((m : ℝ) + 1) * δ) ^ 2 :=
      mul_pos (mul_pos (sq_pos_of_pos Real.pi_pos) hT) (sq_pos_of_ne_zero hm1_δ_neg.ne)
    calc Real.sin (Real.pi * T * y) ^ 2 / (Real.pi ^ 2 * T * y ^ 2)
        ≤ 1 / (Real.pi ^ 2 * T * y ^ 2) := by gcongr
      _ ≤ 1 / (Real.pi ^ 2 * T * (((m : ℝ) + 1) * δ) ^ 2) := by gcongr
      _ = T * (M ^ 2 / ((m + 1 : ℝ) ^ 2)) := by
          dsimp [T, δ]
          field_simp [Real.pi_pos.ne', hτ.ne', hM.ne', hm1_neg.ne]

private lemma hasSum_prod_fejerGridBound (d : ℕ) (M : ℝ) :
    HasSum (fun k : Fin d → ℤ ↦ ∏ i : Fin d, fejerGridBound M (k i))
      ((∑' m : ℤ, fejerGridBound M m) ^ d) := by
  induction d with
  | zero =>
    have h0 : (fun k : Fin 0 → ℤ ↦ ∏ i : Fin 0, fejerGridBound M (k i)) = fun _ ↦ 1 := by
      ext k; simp
    rw [h0, pow_zero]
    exact hasSum_unique 1
  | succ d ih =>
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) :=
      { toFun := fun k ↦ (k 0, Fin.tail k)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun k ↦ Fin.cons_self_tail k
        right_inv := fun p ↦ by ext <;> simp }
    refine (e.symm.hasSum_iff).mp ?_
    rw [pow_succ']
    have hprod_eq : ((fun k : Fin (d + 1) → ℤ ↦ ∏ i : Fin (d + 1), fejerGridBound M (k i)) ∘
        e.symm) = fun p : ℤ × (Fin d → ℤ) ↦
          fejerGridBound M p.1 * ∏ i : Fin d, fejerGridBound M (p.2 i) := by
      ext p
      simp [e, Fin.prod_univ_succ]
    rw [hprod_eq]
    have hf := summable_fejerGridBound M
    have hg := ih.summable
    have hf_norm : Summable (fun m : ℤ ↦ ‖fejerGridBound M m‖) := by
      simpa only [Real.norm_of_nonneg (fejerGridBound_nonneg M _)] using hf
    have hg_norm : Summable (fun k : Fin d → ℤ ↦ ‖∏ i : Fin d, fejerGridBound M (k i)‖) := by
      have hnonneg : ∀ k : Fin d → ℤ, 0 ≤ ∏ i : Fin d, fejerGridBound M (k i) :=
        fun k ↦ Finset.prod_nonneg fun i _ ↦ fejerGridBound_nonneg M (k i)
      simpa only [Real.norm_of_nonneg (hnonneg _)] using hg
    have hfg := summable_mul_of_summable_norm hf_norm hg_norm
    have htsum_eq : (∑' m : ℤ, fejerGridBound M m) * (∑' m : ℤ, fejerGridBound M m) ^ d =
        ∑' p : ℤ × (Fin d → ℤ),
          fejerGridBound M p.1 * ∏ i : Fin d, fejerGridBound M (p.2 i) := by
      rw [← ih.tsum_eq]
      exact hf.tsum_mul_tsum hg hfg
    rw [htsum_eq]
    exact hfg.hasSum

/-- Explicit dimension-dependent constant appearing in the reverse Esseen characteristic-function
bound `ProbabilityTheory.integral_cube_charFun_le_concFunc`, defined in terms of
`M = max 1 ⌈√d⌉` as `4^d * (∑' m : ℤ, ...)^d` so it depends only on `d`. -/
noncomputable def reverseEsseenConst (d : ℕ) : ℝ :=
  (4 : ℝ) ^ d *
    (∑' m : ℤ,
      if m = 0 ∨ m = -1 then (1 : ℝ)
      else if 0 < m then ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ) ^ 2 / (m : ℝ) ^ 2
      else ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ) ^ 2 / ((m + 1 : ℝ) ^ 2)) ^ d

/-- Definitional unfolding of `ProbabilityTheory.reverseEsseenConst`. -/
theorem reverseEsseenConst_def (d : ℕ) :
    reverseEsseenConst d =
      (4 : ℝ) ^ d *
        (∑' m : ℤ,
          if m = 0 ∨ m = -1 then (1 : ℝ)
          else if 0 < m then ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ) ^ 2 / (m : ℝ) ^ 2
          else ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ) ^ 2 / ((m + 1 : ℝ) ^ 2)) ^ d := by
  rfl

private lemma reverseEsseenConst_eq_fejerGridBound (d : ℕ) :
    reverseEsseenConst d =
      (4 : ℝ) ^ d * (∑' m : ℤ, fejerGridBound ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ) m) ^ d := by
  rfl

/-- `reverseEsseenConst d` is strictly positive for every dimension `d : ℕ`. -/
theorem reverseEsseenConst_pos (d : ℕ) : 0 < reverseEsseenConst d := by
  rw [reverseEsseenConst_eq_fejerGridBound]
  let M : ℝ := ((max 1 ⌈Real.sqrt d⌉ : ℤ) : ℝ)
  have htsum_pos : 0 < ∑' m : ℤ, fejerGridBound M m := by
    have hpos0 : 0 < fejerGridBound M 0 := by rw [fejerGridBound_zero]; exact zero_lt_one
    exact (summable_fejerGridBound M).tsum_pos (fejerGridBound_nonneg M) 0 hpos0
  exact mul_pos (pow_pos (by norm_num) d) (pow_pos htsum_pos d)

/-- **Reverse Esseen inequality on the `ℓ^∞` cube**: if `(charFun F t).re` is everywhere
nonnegative, then `τ^d ∫_{‖t.ofLp‖ ≤ τ⁻¹} (charFun F t).re dt` is bounded above by
`reverseEsseenConst d * concFunc F τ`. -/
theorem integral_cube_charFun_le_concFunc {d : ℕ}
    (F : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure F]
    (hchar_re : ∀ t : EuclideanSpace ℝ (Fin d), 0 ≤ (MeasureTheory.charFun F t).re)
    {τ : ℝ} (hτ : 0 < τ) :
    τ ^ d *
      ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹},
        (MeasureTheory.charFun F t).re ≤
      reverseEsseenConst d * concFunc F τ := by
  let T₁ : ℝ := (Real.pi * τ)⁻¹
  let T : Fin d → ℝ := fun _ ↦ T₁
  have hT₁ : 0 < T₁ := inv_pos.mpr (by positivity)
  have hT : ∀ i : Fin d, 0 < T i := fun _ ↦ hT₁
  have hofLp_meas : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).continuous.measurable
  let Q_τ : Set (EuclideanSpace ℝ (Fin d)) :=
    {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹}
  have hQ_meas : MeasurableSet Q_τ := measurableSet_norm_ofLp_le τ⁻¹
  have hQ_compact : IsCompact Q_τ := isCompact_norm_ofLp_le τ⁻¹
  let w : EuclideanSpace ℝ (Fin d) → ℝ := fun t ↦
    PaperLib.Real.mEuclideanBartlettWeight T (fun i : Fin d ↦ t.ofLp i / (2 * Real.pi))
  have hw_meas : Measurable w :=
    (PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable.comp
      (Measurable.of_eval fun i ↦
        ((measurable_pi_apply i).comp hofLp_meas).div_const _)
  have hw_nonneg : ∀ t, 0 ≤ w t := fun t ↦ PaperLib.Real.mEuclideanBartlettWeight_nonneg T _
  have hre_meas : Measurable (fun t : EuclideanSpace ℝ (Fin d) ↦
      (MeasureTheory.charFun F t).re) :=
    Complex.continuous_re.measurable.comp MeasureTheory.measurable_charFun
  have hre_le_one : ∀ t, (MeasureTheory.charFun F t).re ≤ 1 := fun t ↦
    (Complex.re_le_norm _).trans (MeasureTheory.norm_charFun_le_one t)
  have hQ_re_int : IntegrableOn (fun t : EuclideanSpace ℝ (Fin d) ↦
      (MeasureTheory.charFun F t).re) Q_τ :=
    IntegrableOn.of_bound hQ_compact.measure_lt_top hre_meas.aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (hchar_re t)]; exact hre_le_one t)
  have hw_lower : ∀ t ∈ Q_τ, (1 / 2 : ℝ) ^ d ≤ w t := by
    intro t ht
    have ht_all : ∀ i : Fin d, |t.ofLp i| ≤ τ⁻¹ := by
      have hQ_eq := setOf_norm_ofLp_le_eq_forall (d := d) (inv_nonneg.mpr hτ.le)
      have hmem : t ∈ {t : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, |t.ofLp i| ≤ τ⁻¹} :=
        hQ_eq ▸ ht
      exact hmem
    have hcoord : ∀ i : Fin d,
        1 / 2 ≤ PaperLib.Real.euclideanBartlettWeight T₁ (t.ofLp i / (2 * Real.pi)) := by
      intro i
      have habs : |t.ofLp i / (2 * Real.pi)| ≤ T₁ := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
        calc |t.ofLp i| / (2 * Real.pi)
            ≤ τ⁻¹ / (2 * Real.pi) := by gcongr; exact ht_all i
          _ ≤ T₁ := by
              dsimp [T₁]
              rw [div_le_iff₀ (by positivity : 0 < 2 * Real.pi)]
              have hmul : (Real.pi * τ)⁻¹ * (2 * Real.pi) = 2 * τ⁻¹ := by
                field_simp [Real.pi_pos.ne', hτ.ne']
              linarith [inv_pos.mpr hτ]
      rw [PaperLib.Real.euclideanBartlettWeight_of_abs_le hT₁ habs]
      have hdiv_le : |t.ofLp i / (2 * Real.pi)| / T₁ ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), div_le_iff₀ hT₁]
        calc |t.ofLp i| / (2 * Real.pi)
            ≤ τ⁻¹ / (2 * Real.pi) := by gcongr; exact ht_all i
          _ = 1 / 2 * T₁ := by dsimp [T₁]; field_simp [Real.pi_pos.ne', hτ.ne']
      linarith
    dsimp [w]
    rw [PaperLib.Real.mEuclideanBartlettWeight_def]
    calc (1 / 2 : ℝ) ^ d = ∏ _i : Fin d, (1 / 2 : ℝ) := by simp
      _ ≤ ∏ i : Fin d,
            PaperLib.Real.euclideanBartlettWeight T₁ (t.ofLp i / (2 * Real.pi)) :=
          prod_le_prod_real Finset.univ (fun _ _ ↦ by norm_num) (fun i _ ↦ hcoord i)
  have hprod_int : Integrable (fun t : EuclideanSpace ℝ (Fin d) ↦
      w t * (MeasureTheory.charFun F t).re) := by
    have hsupp_w : Integrable w := by
      let B_w : Set (EuclideanSpace ℝ (Fin d)) :=
        (WithLp.ofLp) ⁻¹'
          (Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-(2 * Real.pi * T₁)) (2 * Real.pi * T₁))
      have hBw_comp : IsCompact B_w :=
        (EuclideanSpace.equiv (Fin d) ℝ).toHomeomorph.isCompact_preimage.mpr
          (isCompact_univ_pi fun _ ↦ isCompact_Icc)
      have hsupp_sub : Function.support w ⊆ B_w := by
        intro t ht
        rw [Function.mem_support] at ht
        simp only [B_w, Set.mem_preimage, Set.mem_univ_pi, Set.mem_Icc, ← abs_le]
        intro i
        by_contra! hgt
        apply ht
        dsimp [w]
        rw [PaperLib.Real.mEuclideanBartlettWeight_def]
        refine Finset.prod_eq_zero (Finset.mem_univ i)
          (PaperLib.Real.euclideanBartlettWeight_of_le_abs ?_)
        rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi), le_div_iff₀ (by positivity)]
        linarith
      exact ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).comp
        (continuous_pi fun i ↦ ((continuous_apply i).comp
          (EuclideanSpace.equiv (Fin d) ℝ).continuous).div_const _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_support_subset_isCompact hBw_comp hsupp_sub)
    refine hsupp_w.mono' (hw_meas.mul hre_meas).aestronglyMeasurable ?_
    exact ae_of_all _ fun t ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (hw_nonneg t) (hchar_re t))]
      exact mul_le_of_le_one_right (hw_nonneg t) (hre_le_one t)
  have hstep1 : (1 / 2 : ℝ) ^ d * ∫ t in Q_τ, (MeasureTheory.charFun F t).re ≤
      ∫ t : EuclideanSpace ℝ (Fin d), w t * (MeasureTheory.charFun F t).re := by
    calc (1 / 2 : ℝ) ^ d * ∫ t in Q_τ, (MeasureTheory.charFun F t).re
        = ∫ t in Q_τ, (1 / 2 : ℝ) ^ d * (MeasureTheory.charFun F t).re :=
          (integral_const_mul _ _).symm
      _ ≤ ∫ t in Q_τ, w t * (MeasureTheory.charFun F t).re := by
          refine setIntegral_mono_on (hQ_re_int.const_mul _) hprod_int.integrableOn hQ_meas
            fun t ht ↦ ?_
          exact mul_le_mul_of_nonneg_right (hw_lower t ht) (hchar_re t)
      _ ≤ ∫ t : EuclideanSpace ℝ (Fin d), w t * (MeasureTheory.charFun F t).re :=
          setIntegral_le_integral hprod_int
            (ae_of_all _ fun t ↦ mul_nonneg (hw_nonneg t) (hchar_re t))
  have hchg : ∫ t : EuclideanSpace ℝ (Fin d), w t * (MeasureTheory.charFun F t).re =
      (2 * Real.pi) ^ d * ∫ ξ : Fin d → ℝ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
        (MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)).re := by
    have hcov := integral_two_pi_smul_toLp (S := Set.univ)
      (g := fun t ↦ w t * (MeasureTheory.charFun F t).re) MeasurableSet.univ
      (hw_meas.mul hre_meas) (fun t ↦ mul_nonneg (hw_nonneg t) (hchar_re t))
      hprod_int.integrableOn
    simp only [Set.preimage_univ, Measure.restrict_univ] at hcov
    have hsimp : (fun ξ : Fin d → ℝ ↦
        w ((2 * Real.pi) • WithLp.toLp 2 ξ) *
          (MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)).re) =
        fun ξ : Fin d → ℝ ↦ PaperLib.Real.mEuclideanBartlettWeight T ξ *
          (MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)).re := by
      ext ξ
      congr 1
      dsimp [w]
      congr 1
      ext i
      simp [mul_div_cancel_left₀ _ (by positivity : (2 * Real.pi) ≠ 0)]
    rw [hsimp] at hcov
    have hmul := congrArg ((2 * Real.pi) ^ d * ·) hcov
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ (by positivity), one_pow, one_mul] at hmul
    exact hmul.symm
  let G : EuclideanSpace ℝ (Fin d) → (Fin d → ℝ) → ℂ := fun y ξ ↦
    (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, ξ i * y.ofLp i)
  have hG_meas : Measurable (uncurry G) := by
    have h1 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        (PaperLib.Real.mEuclideanBartlettWeight T p.2 : ℂ)) :=
      Complex.continuous_ofReal.measurable.comp
        ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable.comp measurable_snd)
    have h2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * p.1.ofLp i)) := by
      refine Complex.continuous_exp.measurable.comp (Measurable.const_mul ?_ _)
      exact Complex.continuous_ofReal.measurable.comp
        (Finset.measurable_sum Finset.univ fun i _ ↦
          ((measurable_pi_apply i).comp measurable_snd).mul
            ((measurable_pi_apply i).comp (hofLp_meas.comp measurable_fst)))
    exact h1.mul h2
  have hG_int : Integrable (uncurry G) (F.prod volume) := by
    refine ⟨hG_meas.aestronglyMeasurable, ?_⟩
    have hnorm : ∀ p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ),
        ‖uncurry G p‖ₑ = ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T p.2) := by
      intro p
      dsimp [uncurry, G]
      have hexp :
          ‖Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * p.1.ofLp i)‖ = 1 := by
        have harg : 2 * Real.pi * Complex.I * ∑ i : Fin d, p.2 i * p.1.ofLp i =
            ((2 * Real.pi * ∑ i : Fin d, p.2 i * p.1.ofLp i : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        rw [harg, Complex.norm_exp_ofReal_mul_I]
      rw [← ofReal_norm, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T p.2), hexp, mul_one]
    have hnorm_fun : (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦ ‖uncurry G p‖ₑ) =
        fun p ↦ ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T p.2) := funext hnorm
    change ∫⁻ p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ), ‖uncurry G p‖ₑ ∂(F.prod volume) < ⊤
    rw [hnorm_fun, lintegral_prod_symm
      (fun p : EuclideanSpace ℝ (Fin d) × (Fin d → ℝ) ↦
        ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T p.2))
      ((ENNReal.measurable_ofReal.comp
        ((PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable.comp
          measurable_snd)).aemeasurable)]
    have hconst_lint : (∫⁻ (x : Fin d → ℝ),
        ∫⁻ (_y : EuclideanSpace ℝ (Fin d)),
          ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T x) ∂F) =
        ∫⁻ (x : Fin d → ℝ), ENNReal.ofReal (PaperLib.Real.mEuclideanBartlettWeight T x) := by
      refine lintegral_congr fun x ↦ ?_
      rw [lintegral_const, measure_univ, mul_one]
    rw [hconst_lint]
    have hfin : ∫⁻ x : Fin d → ℝ, ‖PaperLib.Real.mEuclideanBartlettWeight T x‖ₑ < ⊤ :=
      (PaperLib.Real.integrable_mEuclideanBartlettWeight T).2
    convert hfin using 2
    ext x
    rw [Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T x)]
  have htoLp_meas : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have hξ_cint : Integrable (fun ξ : Fin d → ℝ ↦
      (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
        MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)) := by
    refine (PaperLib.Real.integrable_mEuclideanBartlettWeight T).mono' ?_ ?_
    · exact ((Complex.continuous_ofReal.measurable.comp
        (PaperLib.Real.continuous_mEuclideanBartlettWeight T).measurable).mul
          (MeasureTheory.measurable_charFun.comp
            ((continuous_const_smul (2 * Real.pi)).measurable.comp
              htoLp_meas))).aestronglyMeasurable
    · exact ae_of_all _ fun ξ ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (PaperLib.Real.mEuclideanBartlettWeight_nonneg T ξ)]
        exact mul_le_of_le_one_right (PaperLib.Real.mEuclideanBartlettWeight_nonneg T ξ)
          (MeasureTheory.norm_charFun_le_one _)
  have hinv_eq : ∫ ξ : Fin d → ℝ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
      (MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)).re =
      ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F := by
    have hre_int : (∫ ξ : Fin d → ℝ, PaperLib.Real.mEuclideanBartlettWeight T ξ *
        (MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)).re) =
        (∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
          MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)).re := by
      simpa using integral_re hξ_cint
    rw [hre_int]
    have hswap : (∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
        MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)) =
        ∫ y, (PaperLib.Real.mEuclideanFejerKernel T y.ofLp : ℂ) ∂F := by
      have hleft : (∫ ξ : Fin d → ℝ, (PaperLib.Real.mEuclideanBartlettWeight T ξ : ℂ) *
          MeasureTheory.charFun F ((2 * Real.pi) • WithLp.toLp 2 ξ)) =
          ∫ ξ : Fin d → ℝ, ∫ y, G y ξ ∂F := by
        refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
        dsimp [G]
        rw [integral_const_mul, MeasureTheory.charFun_apply]
        congr 1
        refine integral_congr_ae (ae_of_all F fun y ↦ ?_)
        dsimp only
        congr 1
        rw [PiLp.inner_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, conj_trivial]
        push_cast
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hleft, ← MeasureTheory.integral_integral_swap hG_int]
      refine integral_congr_ae (ae_of_all F fun y ↦ ?_)
      exact PaperLib.Real.integral_mEuclideanBartlettWeight_mul_cexp hT y.ofLp
    rw [hswap, integral_complex_ofReal, Complex.ofReal_re]
  let M_int : ℤ := max 1 ⌈Real.sqrt d⌉
  let M : ℝ := (M_int : ℝ)
  have hM1 : (1 : ℤ) ≤ M_int := le_max_left 1 _
  have hM_pos : 0 < M := by dsimp [M]; exact_mod_cast lt_of_lt_of_le zero_lt_one hM1
  have hM_sqrt : Real.sqrt d ≤ M :=
    (Int.le_ceil (Real.sqrt d)).trans
      (by dsimp [M, M_int]; exact_mod_cast le_max_right (1 : ℤ) ⌈Real.sqrt d⌉)
  let δ : ℝ := τ / M
  have hδ_pos : 0 < δ := div_pos hτ hM_pos
  let cell : (Fin d → ℤ) → Set (EuclideanSpace ℝ (Fin d)) := fun k ↦
    {y : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d,
      y.ofLp i ∈ Set.Ico ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ)}
  have hcell_meas : ∀ k : Fin d → ℤ, MeasurableSet (cell k) := fun k ↦ by
    have heq_cell : cell k = ⋂ i : Fin d,
        {y : EuclideanSpace ℝ (Fin d) |
          y.ofLp i ∈ Set.Ico ((k i : ℝ) * δ) (((k i : ℝ) + 1) * δ)} := by
      ext y; simp [cell]
    rw [heq_cell]
    exact MeasurableSet.iInter fun i ↦ measurableSet_Ico.preimage
      ((measurable_pi_apply i).comp hofLp_meas)
  have hcell_disj : Pairwise (Disjoint on cell) := by
    intro k₁ k₂ hne
    rw [Function.onFun, Set.disjoint_left]
    intro y hy₁ hy₂
    apply hne
    ext i
    have h1 := hy₁ i
    have h2 := hy₂ i
    rw [Set.mem_Ico] at h1 h2
    have hlt1 : (k₁ i : ℝ) < (k₂ i : ℝ) + 1 := by
      have : (k₁ i : ℝ) * δ < ((k₂ i : ℝ) + 1) * δ := lt_of_le_of_lt h1.1 h2.2
      exact (mul_lt_mul_iff_of_pos_right hδ_pos).mp this
    have hlt2 : (k₂ i : ℝ) < (k₁ i : ℝ) + 1 := by
      have : (k₂ i : ℝ) * δ < ((k₁ i : ℝ) + 1) * δ := lt_of_le_of_lt h2.1 h1.2
      exact (mul_lt_mul_iff_of_pos_right hδ_pos).mp this
    have hk1 : k₁ i < k₂ i + 1 := by exact_mod_cast hlt1
    have hk2 : k₂ i < k₁ i + 1 := by exact_mod_cast hlt2
    omega
  have hcell_union : (⋃ k : Fin d → ℤ, cell k) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    refine ⟨fun i : Fin d ↦ ⌊y.ofLp i / δ⌋, fun i ↦ ?_⟩
    rw [Set.mem_Ico]
    constructor
    · exact (le_div_iff₀ hδ_pos).mp (Int.floor_le (y.ofLp i / δ))
    · exact (div_lt_iff₀ hδ_pos).mp (Int.lt_floor_add_one (y.ofLp i / δ))
  have hK_meas : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
      PaperLib.Real.mEuclideanFejerKernel T y.ofLp) :=
    (PaperLib.Real.continuous_mEuclideanFejerKernel T).measurable.comp hofLp_meas
  have hK_int : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦
      PaperLib.Real.mEuclideanFejerKernel T y.ofLp) F := by
    refine Integrable.of_bound hK_meas.aestronglyMeasurable (∏ _i : Fin d, T₁) ?_
    exact ae_of_all F fun y ↦ by
      rw [Real.norm_of_nonneg (PaperLib.Real.mEuclideanFejerKernel_nonneg T y.ofLp)]
      exact PaperLib.Real.mEuclideanFejerKernel_le (fun _ ↦ hT₁.le) y.ofLp
  have hdecomp : ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F =
      ∑' k : Fin d → ℤ, ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F := by
    rw [← setIntegral_univ, ← hcell_union]
    exact integral_iUnion hcell_meas hcell_disj hK_int.integrableOn
  have hcell_bound : ∀ k : Fin d → ℤ,
      ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F ≤
        T₁ ^ d * concFunc F τ * ∏ i : Fin d, fejerGridBound M (k i) := by
    intro k
    let c_k : EuclideanSpace ℝ (Fin d) :=
      WithLp.toLp 2 fun i : Fin d ↦ ((k i : ℝ) + 1 / 2) * δ
    have hsub_ball : cell k ⊆ Metric.closedBall c_k (τ / 2) := by
      intro y hy
      rw [Metric.mem_closedBall, dist_eq_norm]
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · rw [Subsingleton.elim y c_k, sub_self, norm_zero]
        exact (half_pos hτ).le
      · have hnorm_sq : ‖y - c_k‖ ^ 2 ≤ (τ / 2) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          calc ∑ i : Fin d, ‖(y - c_k).ofLp i‖ ^ 2
              ≤ ∑ _i : Fin d, (δ / 2) ^ 2 := by
                refine Finset.sum_le_sum fun i _ ↦ ?_
                have hi := hy i
                rw [Set.mem_Ico] at hi
                have habs : |(y - c_k).ofLp i| ≤ δ / 2 := by
                  rw [abs_le]
                  simp only [PiLp.sub_apply, c_k]
                  constructor <;> linarith [hi.1, hi.2]
                rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos (half_pos hδ_pos)]
                exact habs
            _ = (d : ℝ) * (δ / 2) ^ 2 := by simp
            _ ≤ M ^ 2 * ((τ / M) / 2) ^ 2 := by
                have hd_le : (d : ℝ) ≤ M ^ 2 := by
                  calc (d : ℝ) = Real.sqrt d ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg d)).symm
                    _ ≤ M ^ 2 := by gcongr
                dsimp [δ]
                gcongr
            _ = (τ / 2) ^ 2 := by field_simp [hM_pos.ne']
        nlinarith [norm_nonneg (y - c_k), half_pos hτ]
    have hF_cell : F.real (cell k) ≤ concFunc F τ :=
      (measureReal_mono hsub_ball).trans (measureReal_closedBall_le_concFunc F c_k τ)
    let B_k : ℝ := T₁ ^ d * ∏ i : Fin d, fejerGridBound M (k i)
    have hpt_le : ∀ y ∈ cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ≤ B_k := by
      intro y hy
      rw [PaperLib.Real.mEuclideanFejerKernel_def]
      calc ∏ i : Fin d, PaperLib.Real.euclideanFejerKernel T₁ (y.ofLp i)
          ≤ ∏ i : Fin d, (T₁ * fejerGridBound M (k i)) :=
            prod_le_prod_real Finset.univ
              (fun _ _ ↦ PaperLib.Real.euclideanFejerKernel_nonneg T₁ _)
              (fun i _ ↦ euclideanFejerKernel_le_mul_fejerGridBound hτ hM_pos (hy i))
        _ = B_k := by simp [B_k, Finset.prod_mul_distrib]
    calc ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F
        ≤ ∫ _y in cell k, B_k ∂F :=
          setIntegral_mono_on hK_int.integrableOn
            (integrableOn_const (hs := measure_ne_top F _)) (hcell_meas k) hpt_le
      _ = B_k * F.real (cell k) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ B_k * concFunc F τ :=
          mul_le_mul_of_nonneg_left hF_cell (mul_nonneg (pow_nonneg hT₁.le d)
            (Finset.prod_nonneg fun i _ ↦ fejerGridBound_nonneg M (k i)))
      _ = T₁ ^ d * concFunc F τ * ∏ i : Fin d, fejerGridBound M (k i) := by
          dsimp [B_k]; ring
  have hsum_cells :
      (∑' k : Fin d → ℤ, ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F) ≤
      T₁ ^ d * concFunc F τ * (∑' m : ℤ, fejerGridBound M m) ^ d := by
    have hsum_rhs : Summable (fun k : Fin d → ℤ ↦
        T₁ ^ d * concFunc F τ * ∏ i : Fin d, fejerGridBound M (k i)) :=
      (hasSum_prod_fejerGridBound d M).summable.mul_left _
    have hsum_lhs : Summable (fun k : Fin d → ℤ ↦
        ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F) :=
      Summable.of_nonneg_of_le
        (fun k ↦ setIntegral_nonneg (hcell_meas k) fun y _ ↦
          PaperLib.Real.mEuclideanFejerKernel_nonneg T y.ofLp)
        hcell_bound hsum_rhs
    calc ∑' k : Fin d → ℤ, ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F
        ≤ ∑' k : Fin d → ℤ,
            T₁ ^ d * concFunc F τ * ∏ i : Fin d, fejerGridBound M (k i) :=
          hsum_lhs.tsum_le_tsum hcell_bound hsum_rhs
      _ = T₁ ^ d * concFunc F τ * ∑' k : Fin d → ℤ, ∏ i : Fin d, fejerGridBound M (k i) :=
          tsum_mul_left
      _ = T₁ ^ d * concFunc F τ * (∑' m : ℤ, fejerGridBound M m) ^ d := by
          rw [(hasSum_prod_fejerGridBound d M).tsum_eq]
  have htotal : (1 / 2 : ℝ) ^ d * ∫ t in Q_τ, (MeasureTheory.charFun F t).re ≤
      (2 * Real.pi) ^ d *
        (T₁ ^ d * concFunc F τ * (∑' m : ℤ, fejerGridBound M m) ^ d) := by
    calc (1 / 2 : ℝ) ^ d * ∫ t in Q_τ, (MeasureTheory.charFun F t).re
        ≤ ∫ t : EuclideanSpace ℝ (Fin d), w t * (MeasureTheory.charFun F t).re := hstep1
      _ = (2 * Real.pi) ^ d * ∫ y, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F := by
          rw [hchg, hinv_eq]
      _ = (2 * Real.pi) ^ d *
            ∑' k : Fin d → ℤ, ∫ y in cell k, PaperLib.Real.mEuclideanFejerKernel T y.ofLp ∂F := by
          rw [hdecomp]
      _ ≤ (2 * Real.pi) ^ d *
            (T₁ ^ d * concFunc F τ * (∑' m : ℤ, fejerGridBound M m) ^ d) :=
          mul_le_mul_of_nonneg_left hsum_cells (by positivity)
  have hmul_pos : 0 < (2 * τ) ^ d := by positivity
  have hmul := mul_le_mul_of_nonneg_left htotal hmul_pos.le
  have hlhs_simp : (2 * τ) ^ d *
      ((1 / 2 : ℝ) ^ d * ∫ t in Q_τ, (MeasureTheory.charFun F t).re) =
      τ ^ d * ∫ t in Q_τ, (MeasureTheory.charFun F t).re := by
    rw [← mul_assoc, ← mul_pow]
    congr 2
    ring
  have hrhs_simp : (2 * τ) ^ d *
      ((2 * Real.pi) ^ d *
        (T₁ ^ d * concFunc F τ * (∑' m : ℤ, fejerGridBound M m) ^ d)) =
      reverseEsseenConst d * concFunc F τ := by
    rw [reverseEsseenConst_eq_fejerGridBound]
    have h4 : (2 * τ) ^ d * ((2 * Real.pi) ^ d * T₁ ^ d) = (4 : ℝ) ^ d := by
      rw [← mul_pow, ← mul_pow]
      congr 1
      dsimp [T₁]
      field_simp [Real.pi_pos.ne', hτ.ne']
      ring
    calc (2 * τ) ^ d *
          ((2 * Real.pi) ^ d *
            (T₁ ^ d * concFunc F τ * (∑' m : ℤ, fejerGridBound M m) ^ d))
        = ((2 * τ) ^ d * ((2 * Real.pi) ^ d * T₁ ^ d)) *
            ((∑' m : ℤ, fejerGridBound M m) ^ d * concFunc F τ) := by ring
      _ = (4 : ℝ) ^ d *
            ((∑' m : ℤ, fejerGridBound M m) ^ d * concFunc F τ) := by
          rw [h4]
      _ = (4 : ℝ) ^ d * (∑' m : ℤ, fejerGridBound M m) ^ d * concFunc F τ := by
          dsimp [M, M_int]
          ring
  linarith [hlhs_simp, hrhs_simp]

private lemma tsum_pnat_inv_sq_le :
    ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 2 := by
  have hsum_nat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
  have hpart : ∀ N : ℕ, ∑ k ∈ Finset.range N,
      (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤ 2 := fun N ↦ by
    have hind : ∀ n : ℕ, 1 ≤ n →
        ∑ k ∈ Finset.range (n + 1), (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤
          2 - 1 / (n : ℝ) := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => simp [Finset.sum_range_succ]; norm_num
      | succ m hm ih =>
        rw [Finset.sum_range_succ]
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hstep : (((m + 1 : ℕ) : ℝ) ^ 2)⁻¹ ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast
          have hdiff : 1 / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) := by
            field_simp; ring
          rw [hdiff, one_div]
          exact inv_anti₀ (by positivity) (by nlinarith)
        linarith
    rcases eq_or_lt_of_le (Nat.zero_le N) with rfl | hN
    · simp
    · have := hind N hN
      have hle : ∑ k ∈ Finset.range N, (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) ≤
          ∑ k ∈ Finset.range (N + 1), (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ N))
          (fun k _ _ ↦ by split_ifs <;> positivity)
      linarith [div_nonneg zero_le_one (Nat.cast_nonneg (α := ℝ) N)]
  have hs : Summable (fun k : ℕ ↦ if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) :=
    hsum_nat.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity)
      (fun k ↦ by split_ifs <;> simp)
  have hshift_eq : ∑' k : ℕ, (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ =
      ∑' k : ℕ, (if k = 0 then (0 : ℝ) else ((k : ℝ) ^ 2)⁻¹) := by
    rw [hs.tsum_eq_zero_add]
    simp
  rw [hshift_eq]
  exact hs.tsum_le_of_sum_range_le hpart

private lemma reverseEsseenConst_le (d : ℕ) :
    reverseEsseenConst d ≤ (12 * Real.pi * (1 + (d : ℝ))) ^ d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [reverseEsseenConst_def]
  · rw [reverseEsseenConst_eq_fejerGridBound]
    let M_int : ℤ := max 1 ⌈Real.sqrt d⌉
    let M : ℝ := (M_int : ℝ)
    have hM_nn : 0 ≤ M := by
      dsimp [M, M_int]
      exact_mod_cast le_trans zero_le_one (le_max_left (1 : ℤ) _)
    have hs := summable_fejerGridBound M
    have hsplit : ∑' m : ℤ, fejerGridBound M m =
        fejerGridBound M 0 + ∑' n : ℕ+, fejerGridBound M (n : ℤ) +
          ∑' n : ℕ+, fejerGridBound M (-(n : ℤ)) :=
      tsum_int_eq_zero_add_tsum_pnat hs
    have hpos_sum : ∑' n : ℕ+, fejerGridBound M (n : ℤ) ≤ 2 * M ^ 2 := by
      have heq : ∑' n : ℕ+, fejerGridBound M (n : ℤ) =
          ∑' k : ℕ, M ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        rw [(Equiv.pnatEquivNat.symm.tsum_eq fun n : ℕ+ ↦ fejerGridBound M (n : ℤ)).symm]
        refine tsum_congr fun k ↦ ?_
        change fejerGridBound M ((k + 1 : ℕ) : ℤ) = _
        dsimp [fejerGridBound]
        split_ifs with h01 hpos
        · omega
        · push_cast; ring
        · omega
      rw [heq, tsum_mul_left]
      linarith [mul_le_mul_of_nonneg_left tsum_pnat_inv_sq_le (sq_nonneg M)]
    have hneg_sum : ∑' n : ℕ+, fejerGridBound M (-(n : ℤ)) ≤ 1 + 2 * M ^ 2 := by
      have heq : ∑' n : ℕ+, fejerGridBound M (-(n : ℤ)) =
          ∑' k : ℕ, fejerGridBound M (-((k + 1 : ℕ) : ℤ)) :=
        (Equiv.pnatEquivNat.symm.tsum_eq fun n : ℕ+ ↦ fejerGridBound M (-(n : ℤ))).symm
      have hs_neg : Summable (fun k : ℕ ↦ fejerGridBound M (-((k + 1 : ℕ) : ℤ))) := by
        have h1 : Summable (fun n : ℕ ↦ fejerGridBound M (-(n : ℤ))) :=
          (summable_int_iff_summable_nat_and_neg.mp hs).2
        exact (summable_nat_add_iff 1).mpr h1
      rw [heq, hs_neg.tsum_eq_zero_add]
      have h0 : fejerGridBound M (-((0 + 1 : ℕ) : ℤ)) = 1 := by simp [fejerGridBound]
      have htail : ∑' k : ℕ, fejerGridBound M (-((k + 1 + 1 : ℕ) : ℤ)) =
          ∑' k : ℕ, M ^ 2 * (((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        refine tsum_congr fun k ↦ ?_
        dsimp [fejerGridBound]
        split_ifs with h01 hpos
        · omega
        · omega
        · push_cast; ring
      rw [h0, htail, tsum_mul_left]
      linarith [mul_le_mul_of_nonneg_left tsum_pnat_inv_sq_le (sq_nonneg M)]
    have hsum_le : ∑' m : ℤ, fejerGridBound M m ≤ 2 + 4 * M ^ 2 := by
      rw [hsplit, fejerGridBound_zero]
      linarith
    have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
    have hsd1 : 1 ≤ Real.sqrt d := by simpa using Real.sqrt_le_sqrt hd1
    have hceil1 : (1 : ℤ) ≤ ⌈Real.sqrt d⌉ := by
      exact_mod_cast hsd1.trans (Int.le_ceil (Real.sqrt d))
    have hM_eq : M_int = ⌈Real.sqrt d⌉ := max_eq_right hceil1
    have hM_lt : M < Real.sqrt d + 1 := by
      change ((M_int : ℤ) : ℝ) < Real.sqrt d + 1
      rw [hM_eq]
      exact Int.ceil_lt_add_one (Real.sqrt d)
    have h2sd : 2 * Real.sqrt d ≤ (d : ℝ) + 1 := by
      nlinarith [sq_nonneg (Real.sqrt d - 1), Real.sq_sqrt (Nat.cast_nonneg d)]
    have hM_sq : M ^ 2 ≤ 2 * (1 + (d : ℝ)) := by
      calc M ^ 2 ≤ (Real.sqrt d + 1) ^ 2 := pow_le_pow_left₀ hM_nn hM_lt.le 2
        _ = (d : ℝ) + 2 * Real.sqrt d + 1 := by
            rw [add_sq, Real.sq_sqrt (Nat.cast_nonneg d)]; ring
        _ ≤ 2 * (1 + (d : ℝ)) := by linarith
    have hbase : 4 * ∑' m : ℤ, fejerGridBound M m ≤ 12 * Real.pi * (1 + (d : ℝ)) := by
      calc 4 * ∑' m : ℤ, fejerGridBound M m
          ≤ 4 * (2 + 4 * M ^ 2) := by gcongr
        _ = 8 + 16 * M ^ 2 := by ring
        _ ≤ 4 * (1 + (d : ℝ)) + 16 * (2 * (1 + (d : ℝ))) := by linarith
        _ = 12 * 3 * (1 + (d : ℝ)) := by ring
        _ ≤ 12 * Real.pi * (1 + (d : ℝ)) := by
            gcongr; exact Real.pi_gt_three.le
    rw [← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg zero_le_four (tsum_nonneg (fejerGridBound_nonneg M))) hbase d

/-- **Reverse multivariate Esseen bound** for probability measures with nonnegative real part of
the characteristic function: for any `F` with `∀ t, 0 ≤ (charFun F t).re` and `τ > 0`,
$\tau^d \int_{\|t\| \le 1/\tau} (\widehat{F}(t)).\mathrm{re}\,dt \le C_d\,Q(F, \tau)$. -/
theorem integral_charFun_le_concFunc_euclidean {d : ℕ} (F : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure F]
    (hchar_re : ∀ t : EuclideanSpace ℝ (Fin d), 0 ≤ (charFun F t).re)
    {τ : ℝ} (hτ : 0 < τ) :
    τ ^ d *
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), (charFun F t).re ≤
      (12 * Real.pi * (1 + (d : ℝ))) ^ d * concFunc F τ := by
  have hsub : Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ) ⊆
      {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹} := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right] at ht
    rw [Set.mem_ofPred_eq, pi_norm_le_iff_of_nonneg (inv_nonneg.mpr hτ.le)]
    intro i
    simpa [one_div] using (PiLp.norm_apply_le t i).trans ht
  have hint : IntegrableOn (fun t : EuclideanSpace ℝ (Fin d) ↦ (charFun F t).re)
      {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹} volume :=
    IntegrableOn.of_bound (isCompact_norm_ofLp_le τ⁻¹).measure_lt_top
      (Complex.continuous_re.measurable.comp
        MeasureTheory.measurable_charFun).aestronglyMeasurable 1
      (ae_of_all _ fun t ↦ by
        rw [Real.norm_of_nonneg (hchar_re t)]
        exact (Complex.re_le_norm _).trans (MeasureTheory.norm_charFun_le_one t))
  have hint_le : ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ),
        (charFun F t).re ≤
      ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹}, (charFun F t).re :=
    setIntegral_mono_set hint (ae_of_all _ hchar_re) (Eventually.of_forall hsub)
  calc τ ^ d *
        ∫ t in Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (1 / τ), (charFun F t).re
      ≤ τ ^ d *
          ∫ t in {t : EuclideanSpace ℝ (Fin d) | ‖t.ofLp‖ ≤ τ⁻¹}, (charFun F t).re :=
        mul_le_mul_of_nonneg_left hint_le (by positivity)
    _ ≤ reverseEsseenConst d * concFunc F τ :=
        integral_cube_charFun_le_concFunc F hchar_re hτ
    _ ≤ (12 * Real.pi * (1 + (d : ℝ))) ^ d * concFunc F τ :=
        mul_le_mul_of_nonneg_right (reverseEsseenConst_le d) (concFunc_nonneg F τ)

end ProbabilityTheory
