module

public import PaperLib.NumberTheory.Prime.Goldbach.CircleMethodArcs
public import PaperLib.NumberTheory.Prime.Goldbach.Ternary
public import Mathlib.Basic.Real.Basic

import PaperLib.NumberTheory.Prime.Goldbach.SingularSeries
import PaperLib.NumberTheory.Sieve.BombieriVinogradov
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Unconditional Circle-Method Asymptotic Lower Bound for Ternary Goldbach

This module combines the major-arc Siegel–Walfisz approximation and minor-arc cubic cancellation
bound from `PaperLib.NumberTheory.Prime.Goldbach.CircleMethodArcs` with the uniform positive odd
singular-series lower bound from `PaperLib.NumberTheory.Prime.Goldbach.SingularSeries` to establish
an unconditional asymptotic lower bound for `PaperLib.Goldbach.weightedTernaryCount N` on odd
integers, together with the prime-power error estimate relating
`PaperLib.Goldbach.weightedTernaryCount N` to the unweighted ternary prime representation count
`PaperLib.Goldbach.ternaryRepCount N`. Every declaration is proved under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Goldbach.exists_weightedTernaryCount_lower_bound`: unconditional asymptotic lower bound
  $(1 / 16) N^2 \le R_3^{\Lambda}(N)$ for all sufficiently large odd $N \in \mathbb{N}$.
- `PaperLib.Goldbach.weightedTernaryCount_le_ternaryRepCount_mul_log_cube_add`: prime-power
  comparison bound $R_3^{\Lambda}(N) \le R_3(N) (\log N)^3 + 3 N^{3/2} (\log N)^3$ for all
  $N \ge 1$.

## References

* John M. Campbell, *On a problem on partitions into distinct primes*, arXiv:2610.19534 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Goldbach

/-! ### 1. Major-Arc Integration and Singular-Integral Tail Bound -/

private noncomputable def ternaryCircleIntegrand (N : ℕ) (α : ℝ) : ℂ :=
  (CircleMethod.primeExpSum (N : ℝ) α) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * α)

private lemma continuous_ternaryCircleIntegrand (N : ℕ) :
    Continuous (ternaryCircleIntegrand N) := by
  unfold ternaryCircleIntegrand
  fun_prop

private lemma periodic_ternaryCircleIntegrand (N : ℕ) :
    Function.Periodic (ternaryCircleIntegrand N) 1 := by
  intro α
  dsimp only [ternaryCircleIntegrand]
  rw [CircleMethod.primeExpSum_periodic (N : ℝ) α,
    show -(N : ℝ) * (α + 1) = -(N : ℝ) * α + (-(N : ℤ) : ℤ) by push_cast; ring,
    CircleMethod.stdExp_add_intCast]

private lemma setIntegral_majorArc_eq {F : ℝ → ℂ} (hcont : Continuous F)
    (hper : Function.Periodic F 1) {q a : ℕ} {K : ℝ}
    (hq : 1 ≤ q) (ha : 1 ≤ a) (haq : a ≤ q) (hcop : Nat.Coprime a q) (hK : 2 < K) :
    ∫ α in CircleMethod.majorArc q a K, F α =
      ∫ β in Set.Icc (-(1 / ((q : ℝ) * K))) (1 / ((q : ℝ) * K)),
        F ((a : ℝ) / q + β) := by
  rcases eq_or_lt_of_le hq with rfl | hq2
  · obtain rfl : a = 1 := by omega
    rw [CircleMethod.majorArc_one_one_eq_union hK]
    let r : ℝ := 1 / K
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have hr_lt : r < 1 - r := by
      have h2K : 2 / K < 1 := (div_lt_one (by linarith)).mpr hK
      dsimp [r]
      rw [lt_sub_iff_add_lt, ← two_mul, mul_one_div]
      exact h2K
    have hdisj : Disjoint (Set.Icc (0 : ℝ) r) (Set.Ico (1 - r) 1) :=
      Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
    have hint1 : MeasureTheory.IntegrableOn F (Set.Icc (0 : ℝ) r) :=
      hcont.continuousOn.integrableOn_Icc
    have hint2 : MeasureTheory.IntegrableOn F (Set.Ico (1 - r) 1) :=
      hcont.continuousOn.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self
    rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ico hint1 hint2]
    have hper1 : ∫ α in Set.Icc (0 : ℝ) r, F α =
        ∫ β in (0 : ℝ)..r, F ((1 : ℝ) / 1 + β) := by
      rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr_pos.le]
      refine intervalIntegral.integral_congr fun β _ ↦ ?_
      rw [div_one, add_comm, hper β]
    have hshift : ∫ α in Set.Ico (1 - r) 1, F α =
        ∫ β in (-r)..0, F ((1 : ℝ) / 1 + β) := by
      rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by linarith : 1 - r ≤ 1)]
      symm
      simp [add_comm, sub_eq_add_neg]
    have hint_neg : IntervalIntegrable (fun β ↦ F ((1 : ℝ) / 1 + β))
        MeasureTheory.volume (-r) 0 :=
      (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    have hint_pos : IntervalIntegrable (fun β ↦ F ((1 : ℝ) / 1 + β))
        MeasureTheory.volume 0 r :=
      (hcont.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [hper1, hshift, add_comm,
      intervalIntegral.integral_add_adjacent_intervals hint_neg hint_pos,
      intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    simp [r]
  · have haq_lt : a < q := lt_of_le_of_ne haq (fun h ↦ by
      subst h
      rw [Nat.coprime_self] at hcop
      omega)
    rw [CircleMethod.majorArc_eq_Icc hq2 ha haq_lt hK.le]
    let r : ℝ := 1 / ((q : ℝ) * K)
    have hr_nn : 0 ≤ r := by dsimp [r]; positivity
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : (a : ℝ) / q - r ≤ (a : ℝ) / q + r)]
    have hshift : ∫ β in (-r)..r, F ((a : ℝ) / q + β) =
        ∫ α in ((a : ℝ) / q - r)..((a : ℝ) / q + r), F α := by
      simp [add_comm, sub_eq_add_neg]
    rw [← hshift, intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]

private lemma setIntegral_majorArcUnion_eq {F : ℝ → ℂ} (hcont : Continuous F)
    (hper : Function.Periodic F 1) {Q : ℕ} {K : ℝ} (hQ : 1 ≤ Q) (hK : 2 * (Q : ℝ) < K) :
    ∫ α in CircleMethod.majorArcUnion Q K, F α =
      ∑ q ∈ Finset.Icc 1 Q,
        ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          ∫ β in Set.Icc (-(1 / ((q : ℝ) * K))) (1 / ((q : ℝ) * K)),
            F ((a : ℝ) / q + β) := by
  have hK2 : 2 < K := by
    have h2Q : (2 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * Q)
    linarith
  let A : ℕ → Finset ℕ := fun q ↦ (Finset.Icc 1 q).filter (Nat.Coprime · q)
  let M : ℕ → Set ℝ := fun q ↦ ⋃ a ∈ A q, CircleMethod.majorArc q a K
  have hM_meas : ∀ q ∈ Finset.Icc 1 Q, MeasurableSet (M q) := fun q _ ↦
    Finset.measurableSet_biUnion _ fun a _ ↦ CircleMethod.measurableSet_majorArc q a K
  have hM_disj : (↑(Finset.Icc 1 Q) : Set ℕ).Pairwise (Function.onFun Disjoint M) := by
    intro q₁ hq₁ q₂ hq₂ hne
    dsimp only [Function.onFun, M]
    refine Set.disjoint_iUnion₂_left.mpr fun a₁ ha₁ ↦
      Set.disjoint_iUnion₂_right.mpr fun a₂ ha₂ ↦ ?_
    rw [Finset.mem_filter] at ha₁ ha₂
    exact CircleMethod.disjoint_majorArc hq₁ hq₂ ha₁.1 ha₂.1 ha₁.2 ha₂.2 hK
      (fun h ↦ hne (Prod.ext_iff.mp h).1)
  have hM_int : ∀ q ∈ Finset.Icc 1 Q, MeasureTheory.IntegrableOn F (M q) := by
    intro q _
    have hsub : M q ⊆ Set.Ico (0 : ℝ) 1 :=
      Set.iUnion₂_subset fun a _ ↦ CircleMethod.majorArc_subset_Ico q a K
    exact hcont.continuousOn.integrableOn_Icc.mono_set (hsub.trans Set.Ico_subset_Icc_self)
  rw [CircleMethod.majorArcUnion_def,
    MeasureTheory.integral_biUnion_finset _ hM_meas hM_disj hM_int]
  refine Finset.sum_congr rfl fun q hq ↦ ?_
  have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
  have ha_meas : ∀ a ∈ A q, MeasurableSet (CircleMethod.majorArc q a K) :=
    fun a _ ↦ CircleMethod.measurableSet_majorArc q a K
  have ha_disj :
      (↑(A q) : Set ℕ).Pairwise (Function.onFun Disjoint (CircleMethod.majorArc q · K)) := by
    intro a₁ ha₁ a₂ ha₂ hne
    dsimp only [A] at ha₁ ha₂
    rw [Finset.mem_coe, Finset.mem_filter] at ha₁ ha₂
    exact CircleMethod.disjoint_majorArc hq hq ha₁.1 ha₂.1 ha₁.2 ha₂.2 hK
      (fun h ↦ hne (Prod.ext_iff.mp h).2)
  have ha_int : ∀ a ∈ A q, MeasureTheory.IntegrableOn F (CircleMethod.majorArc q a K) :=
    fun a _ ↦ hcont.continuousOn.integrableOn_Icc.mono_set
      ((CircleMethod.majorArc_subset_Ico q a K).trans Set.Ico_subset_Icc_self)
  rw [MeasureTheory.integral_biUnion_finset (A q) ha_meas ha_disj ha_int]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Finset.mem_filter, Finset.mem_Icc] at ha
  exact setIntegral_majorArc_eq hcont hper hq1 ha.1.1 ha.1.2 ha.2 hK2

private lemma hasDerivAt_neg_inv_two_mul_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ -(2 * t ^ 2)⁻¹) (1 / x ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2)⁻¹) (-(2 * (2 * x)) / (2 * x ^ 2) ^ 2) x :=
    h1.inv (by positivity)
  convert h2.neg using 1
  field_simp [hx]

private lemma hasDerivAt_inv_two_mul_sq {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2)⁻¹) (1 / (-x) ^ 3) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t ^ 2) (2 * (2 * x)) x := by
    simpa using (hasDerivAt_pow 2 x).const_mul 2
  have h2 : HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2)⁻¹) (-(2 * (2 * x)) / (2 * x ^ 2) ^ 2) x :=
    h1.inv (by positivity)
  convert h2 using 1
  field_simp [hx]

private lemma norm_geomExpSum_cube_tail_le {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr_lt : r < 1 / 2) :
    ‖(∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2),
        (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β)) -
      (∫ β in Set.Icc (-r) r,
        (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β))‖ ≤ 1 / r ^ 2 := by
  let h : ℝ → ℂ := fun β ↦ (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β)
  have hcont : Continuous h := by dsimp only [h]; fun_prop
  have hint_Icc : MeasureTheory.IntegrableOn h (Set.Icc (-(1 / 2 : ℝ)) (1 / 2)) :=
    hcont.continuousOn.integrableOn_Icc
  have hint_left : MeasureTheory.IntegrableOn h (Set.Ico (-(1 / 2 : ℝ)) (-r)) :=
    hint_Icc.mono_set (fun x hx ↦ ⟨hx.1, by linarith [hx.2]⟩)
  have hint_left_ioc : MeasureTheory.IntegrableOn h (Set.Ioc (-(1 / 2 : ℝ)) (-r)) :=
    hint_Icc.mono_set (fun x hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩)
  have hint_mid : MeasureTheory.IntegrableOn h (Set.Icc (-r) r) :=
    hint_Icc.mono_set (fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  have hint_right : MeasureTheory.IntegrableOn h (Set.Ioc r (1 / 2)) :=
    hint_Icc.mono_set (fun x hx ↦ ⟨by linarith [hx.1], hx.2⟩)
  have hU1 : Set.Ico (-(1 / 2 : ℝ)) (-r) ∪ Set.Icc (-r) r = Set.Icc (-(1 / 2 : ℝ)) r := by
    ext x
    simp only [Set.mem_union, Set.mem_Ico, Set.mem_Icc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases lt_or_ge x (-r) with hlt | hge
      · exact Or.inl ⟨h1, hlt⟩
      · exact Or.inr ⟨hge, h2⟩
  have hU2 : Set.Icc (-(1 / 2 : ℝ)) r ∪ Set.Ioc r (1 / 2) = Set.Icc (-(1 / 2 : ℝ)) (1 / 2) := by
    ext x
    simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      rcases le_or_gt x r with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨hgt, h2⟩
  have hdisj1 : Disjoint (Set.Ico (-(1 / 2 : ℝ)) (-r)) (Set.Icc (-r) r) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hdisj2 : Disjoint (Set.Icc (-(1 / 2 : ℝ)) r) (Set.Ioc r (1 / 2)) :=
    Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
  have hint_U1 : MeasureTheory.IntegrableOn h (Set.Icc (-(1 / 2 : ℝ)) r) :=
    hU1 ▸ hint_left.union hint_mid
  have hsplit : (∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), h β) - (∫ β in Set.Icc (-r) r, h β) =
      (∫ β in Set.Ico (-(1 / 2 : ℝ)) (-r), h β) + (∫ β in Set.Ioc r (1 / 2), h β) := by
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← hU2,
      MeasureTheory.setIntegral_union hdisj2 measurableSet_Ioc hint_U1 hint_right,
      ← hU1, MeasureTheory.setIntegral_union hdisj1 measurableSet_Icc hint_left hint_mid]
    ring
  have hright_bound : ‖∫ β in Set.Ioc r (1 / 2), h β‖ ≤ 1 / (2 * r ^ 2) := by
    have hpt : ∀ β ∈ Set.Ioc r (1 / 2), ‖h β‖ ≤ 1 / β ^ 3 := by
      intro β hβ
      rw [Set.mem_Ioc] at hβ
      have hβ_pos : 0 < β := lt_trans hr0 hβ.1
      have hβ_abs : |β| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, hβ.2⟩
      have hG := norm_geomExpSum_le_inv_abs (N := N) hβ_pos.ne' hβ_abs
      rw [abs_of_pos hβ_pos] at hG
      calc ‖h β‖ = ‖geomExpSum N β‖ ^ 3 := by
            simp [h, norm_pow, CircleMethod.norm_stdExp]
        _ ≤ (β⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hG 3
        _ = 1 / β ^ 3 := by ring
    have hint_inv : IntervalIntegrable (fun β : ℝ ↦ 1 / β ^ 3) MeasureTheory.volume r (1 / 2) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const
        (continuousOn_pow 3) fun β hβ ↦ ?_)
      rw [Set.uIcc_of_le hr_lt.le, Set.mem_Icc] at hβ
      exact pow_ne_zero 3 (by linarith)
    have hderiv : ∀ β ∈ Set.uIcc r (1 / 2),
        HasDerivAt (fun t : ℝ ↦ -(2 * t ^ 2)⁻¹) (1 / β ^ 3) β := by
      intro β hβ
      rw [Set.uIcc_of_le hr_lt.le, Set.mem_Icc] at hβ
      exact hasDerivAt_neg_inv_two_mul_sq (by linarith)
    have hint_eq : ∫ β in Set.Ioc r (1 / 2), (1 / β ^ 3 : ℝ) = 1 / (2 * r ^ 2) - 2 := by
      rw [← intervalIntegral.integral_of_le hr_lt.le,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    calc ‖∫ β in Set.Ioc r (1 / 2), h β‖
        ≤ ∫ β in Set.Ioc r (1 / 2), ‖h β‖ := MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ β in Set.Ioc r (1 / 2), (1 / β ^ 3 : ℝ) :=
          MeasureTheory.setIntegral_mono_on hint_right.norm
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hr_lt.le).mp hint_inv)
            measurableSet_Ioc hpt
      _ = 1 / (2 * r ^ 2) - 2 := hint_eq
      _ ≤ 1 / (2 * r ^ 2) := by linarith
  have hleft_bound : ‖∫ β in Set.Ico (-(1 / 2 : ℝ)) (-r), h β‖ ≤ 1 / (2 * r ^ 2) := by
    have hpt : ∀ β ∈ Set.Ioc (-(1 / 2 : ℝ)) (-r), ‖h β‖ ≤ 1 / (-β) ^ 3 := by
      intro β hβ
      rw [Set.mem_Ioc] at hβ
      have hβ_neg : β < 0 := lt_of_le_of_lt hβ.2 (neg_lt_zero.mpr hr0)
      have hβ_abs : |β| ≤ 1 / 2 := abs_le.mpr ⟨hβ.1.le, by linarith⟩
      have hG := norm_geomExpSum_le_inv_abs (N := N) hβ_neg.ne hβ_abs
      rw [abs_of_neg hβ_neg] at hG
      calc ‖h β‖ = ‖geomExpSum N β‖ ^ 3 := by
            simp [h, norm_pow, CircleMethod.norm_stdExp]
        _ ≤ ((-β)⁻¹) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hG 3
        _ = 1 / (-β) ^ 3 := by ring
    have hle_neg : -(1 / 2 : ℝ) ≤ -r := by linarith
    have hint_inv : IntervalIntegrable (fun β : ℝ ↦ 1 / (-β) ^ 3)
        MeasureTheory.volume (-(1 / 2 : ℝ)) (-r) := by
      refine ContinuousOn.intervalIntegrable (ContinuousOn.div continuousOn_const
        ((continuousOn_neg).pow 3) fun β hβ ↦ ?_)
      rw [Set.uIcc_of_le hle_neg, Set.mem_Icc] at hβ
      exact pow_ne_zero 3 (by linarith)
    have hderiv : ∀ β ∈ Set.uIcc (-(1 / 2 : ℝ)) (-r),
        HasDerivAt (fun t : ℝ ↦ (2 * t ^ 2)⁻¹) (1 / (-β) ^ 3) β := by
      intro β hβ
      rw [Set.uIcc_of_le hle_neg, Set.mem_Icc] at hβ
      exact hasDerivAt_inv_two_mul_sq (by linarith)
    have hint_eq : ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-r), (1 / (-β) ^ 3 : ℝ) =
        1 / (2 * r ^ 2) - 2 := by
      rw [← intervalIntegral.integral_of_le hle_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_inv]
      ring
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc]
    calc ‖∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-r), h β‖
        ≤ ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-r), ‖h β‖ :=
          MeasureTheory.norm_integral_le_integral_norm _
      _ ≤ ∫ β in Set.Ioc (-(1 / 2 : ℝ)) (-r), (1 / (-β) ^ 3 : ℝ) :=
          MeasureTheory.setIntegral_mono_on hint_left_ioc.norm
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hle_neg).mp hint_inv)
            measurableSet_Ioc hpt
      _ = 1 / (2 * r ^ 2) - 2 := hint_eq
      _ ≤ 1 / (2 * r ^ 2) := by linarith
  rw [hsplit]
  calc ‖(∫ β in Set.Ico (-(1 / 2 : ℝ)) (-r), h β) + (∫ β in Set.Ioc r (1 / 2), h β)‖
      ≤ ‖∫ β in Set.Ico (-(1 / 2 : ℝ)) (-r), h β‖ + ‖∫ β in Set.Ioc r (1 / 2), h β‖ :=
        norm_add_le _ _
    _ ≤ 1 / (2 * r ^ 2) + 1 / (2 * r ^ 2) := add_le_add hleft_bound hright_bound
    _ = 1 / r ^ 2 := by ring

private lemma norm_moebius_div_totient_le_one (q : ℕ) (hq : 1 ≤ q) :
    ‖(ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_intCast, Complex.norm_natCast]
  have hmu : (|(ArithmeticFunction.moebius q : ℤ)| : ℝ) ≤ 1 := by
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one
  have htot : (1 : ℝ) ≤ (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  exact (div_le_one (by positivity)).mpr (hmu.trans htot)

private lemma norm_majorArc_sub_main_le {N Q q a : ℕ} {K C_maj : ℝ}
    (hq : 1 ≤ q) (hK_gt : 2 * (Q : ℝ) < K) (hQ1 : 1 ≤ Q)
    (hN_pos : (0 : ℝ) < N) (hL1 : 1 ≤ Real.log (N : ℝ))
    (hNK : (N : ℝ) / K = (Real.log (N : ℝ)) ^ (34 : ℕ))
    (hL68 : 2 * C_maj ≤ (Real.log (N : ℝ)) ^ (68 : ℕ))
    (hC_maj_nn : 0 ≤ C_maj)
    (happrox : ∀ β : ℝ,
      ‖CircleMethod.primeExpSum (N : ℝ) ((a : ℝ) / q + β) -
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) * geomExpSum N β‖ ≤
        C_maj * (N : ℝ) * (1 + (N : ℝ) * |β|) / (Real.log (N : ℝ)) ^ (102 : ℕ)) :
    ‖(∫ β in Set.Icc (-(1 / ((q : ℝ) * K))) (1 / ((q : ℝ) * K)),
        ternaryCircleIntegrand N ((a : ℝ) / q + β)) -
      ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 3 *
        CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) *
        (∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2),
          (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β))‖ ≤
      28 * C_maj * (N : ℝ) ^ 2 / (Real.log (N : ℝ)) ^ (34 : ℕ) +
        ((q : ℝ) * K) ^ 2 := by
  set L : ℝ := Real.log (N : ℝ)
  set r : ℝ := 1 / ((q : ℝ) * K)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr hQ1
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := by linarith
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hr_lt : r < 1 / 2 := by
    have h2 : (2 : ℝ) < (q : ℝ) * K := by
      have h1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
      have h2Q : (2 : ℝ) ≤ 2 * (Q : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * Q)
      nlinarith
    dsimp [r]
    rw [div_lt_div_iff₀ (by positivity) two_pos]
    linarith
  let cq : ℂ := (ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)
  have hcq_le : ‖cq‖ ≤ 1 := norm_moebius_div_totient_le_one q hq
  let h : ℝ → ℂ := fun β ↦ (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β)
  let F1 : ℝ → ℂ := fun β ↦ ternaryCircleIntegrand N ((a : ℝ) / q + β)
  let F2 : ℝ → ℂ := fun β ↦ cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) * h β
  have hF1_int : MeasureTheory.IntegrableOn F1 (Set.Icc (-r) r) :=
    ((continuous_ternaryCircleIntegrand N).comp
      (continuous_const.add continuous_id)).continuousOn.integrableOn_Icc
  have hF2_int : MeasureTheory.IntegrableOn F2 (Set.Icc (-r) r) := by
    have hcont : Continuous F2 := by dsimp only [F2, h]; fun_prop
    exact hcont.continuousOn.integrableOn_Icc
  have hpt : ∀ β ∈ Set.Icc (-r) r, ‖F1 β - F2 β‖ ≤ 14 * C_maj * (N : ℝ) ^ 3 / L ^ (68 : ℕ) := by
    intro β hβ
    rw [Set.mem_Icc] at hβ
    have hβ_abs : |β| ≤ r := abs_le.mpr hβ
    have hNβ : (N : ℝ) * |β| ≤ L ^ (34 : ℕ) := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      calc (N : ℝ) * |β| ≤ (N : ℝ) * r := mul_le_mul_of_nonneg_left hβ_abs hN_pos.le
        _ = (N : ℝ) / ((q : ℝ) * K) := by dsimp [r]; ring
        _ ≤ (N : ℝ) / (1 * K) := by gcongr
        _ = (N : ℝ) / K := by ring
        _ = L ^ (34 : ℕ) := hNK
    have h1L34 : 1 + (N : ℝ) * |β| ≤ 2 * L ^ (34 : ℕ) := by
      have h1_le : (1 : ℝ) ≤ L ^ (34 : ℕ) := one_le_pow₀ hL1
      linarith
    set S : ℂ := CircleMethod.primeExpSum (N : ℝ) ((a : ℝ) / q + β)
    set G : ℂ := geomExpSum N β
    set M : ℂ := cq * G
    have hSM_diff : ‖S - M‖ ≤ 2 * C_maj * (N : ℝ) / L ^ (68 : ℕ) := by
      calc ‖S - M‖
          ≤ C_maj * (N : ℝ) * (1 + (N : ℝ) * |β|) / L ^ (102 : ℕ) := happrox β
        _ ≤ C_maj * (N : ℝ) * (2 * L ^ (34 : ℕ)) / L ^ (102 : ℕ) := by gcongr
        _ = 2 * C_maj * (N : ℝ) / L ^ (68 : ℕ) := by
            field_simp [hL_pos.ne']
    have hSM_N : ‖S - M‖ ≤ (N : ℝ) := by
      have hdiv : 2 * C_maj * (N : ℝ) / L ^ (68 : ℕ) ≤ (N : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith
      exact hSM_diff.trans hdiv
    have hM_N : ‖M‖ ≤ (N : ℝ) := by
      calc ‖M‖ = ‖cq‖ * ‖G‖ := norm_mul _ _
        _ ≤ 1 * (N : ℝ) := mul_le_mul hcq_le (norm_geomExpSum_le N β) (norm_nonneg _) zero_le_one
        _ = (N : ℝ) := one_mul _
    have hS_2N : ‖S‖ ≤ 2 * (N : ℝ) := by
      calc ‖S‖ = ‖M + (S - M)‖ := by ring_nf
        _ ≤ ‖M‖ + ‖S - M‖ := norm_add_le _ _
        _ ≤ (N : ℝ) + (N : ℝ) := add_le_add hM_N hSM_N
        _ = 2 * (N : ℝ) := by ring
    have hquad : ‖S ^ 2 + S * M + M ^ 2‖ ≤ 7 * (N : ℝ) ^ 2 := by
      calc ‖S ^ 2 + S * M + M ^ 2‖
          ≤ ‖S ^ 2 + S * M‖ + ‖M ^ 2‖ := norm_add_le _ _
        _ ≤ (‖S ^ 2‖ + ‖S * M‖) + ‖M ^ 2‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖S‖ ^ 2 + ‖S‖ * ‖M‖ + ‖M‖ ^ 2 := by simp [norm_pow]
        _ ≤ (2 * (N : ℝ)) ^ 2 + (2 * (N : ℝ)) * (N : ℝ) + (N : ℝ) ^ 2 := by gcongr
        _ = 7 * (N : ℝ) ^ 2 := by ring
    have hcube : ‖S ^ 3 - M ^ 3‖ ≤ 14 * C_maj * (N : ℝ) ^ 3 / L ^ (68 : ℕ) := by
      rw [show S ^ 3 - M ^ 3 = (S - M) * (S ^ 2 + S * M + M ^ 2) by ring, norm_mul]
      calc ‖S - M‖ * ‖S ^ 2 + S * M + M ^ 2‖
          ≤ (2 * C_maj * (N : ℝ) / L ^ (68 : ℕ)) * (7 * (N : ℝ) ^ 2) :=
            mul_le_mul hSM_diff hquad (norm_nonneg _) (by positivity)
        _ = 14 * C_maj * (N : ℝ) ^ 3 / L ^ (68 : ℕ) := by ring
    have hexp_split : CircleMethod.stdExp (-(N : ℝ) * ((a : ℝ) / q + β)) =
        CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) *
          CircleMethod.stdExp (-(N : ℝ) * β) := by
      rw [← CircleMethod.stdExp_add]
      congr 1
      ring
    have hF_eq : F1 β - F2 β =
        (S ^ 3 - M ^ 3) * CircleMethod.stdExp (-(N : ℝ) * ((a : ℝ) / q + β)) := by
      dsimp only [F1, F2, ternaryCircleIntegrand, h, S, G, M]
      rw [hexp_split]
      ring
    rw [hF_eq, norm_mul, CircleMethod.norm_stdExp, mul_one]
    exact hcube
  have harc_diff : ‖(∫ β in Set.Icc (-r) r, F1 β) - (∫ β in Set.Icc (-r) r, F2 β)‖ ≤
      28 * C_maj * (N : ℝ) ^ 2 / L ^ (34 : ℕ) := by
    rw [← MeasureTheory.integral_sub hF1_int hF2_int]
    have hvol : (MeasureTheory.volume).real (Set.Icc (-r) r) = 2 * r := by
      rw [MeasureTheory.measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
      ring
    have hbound := MeasureTheory.norm_setIntegral_le_of_norm_le_const
      (μ := MeasureTheory.volume) (s := Set.Icc (-r) r)
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top) hpt
    rw [hvol] at hbound
    have hr_le_K : r ≤ 1 / K := by
      have hq1R : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
      have hK_le : K ≤ (q : ℝ) * K := by
        calc K = 1 * K := (one_mul K).symm
          _ ≤ (q : ℝ) * K := mul_le_mul_of_nonneg_right hq1R hK_pos.le
      dsimp [r]
      exact one_div_le_one_div_of_le hK_pos hK_le
    calc ‖∫ β in Set.Icc (-r) r, (F1 β - F2 β)‖
        ≤ (14 * C_maj * (N : ℝ) ^ 3 / L ^ (68 : ℕ)) * (2 * r) := hbound
      _ ≤ (14 * C_maj * (N : ℝ) ^ 3 / L ^ (68 : ℕ)) * (2 * (1 / K)) := by
          gcongr
      _ = 28 * C_maj * (N : ℝ) ^ 2 * ((N : ℝ) / K) / L ^ (68 : ℕ) := by ring
      _ = 28 * C_maj * (N : ℝ) ^ 2 * L ^ (34 : ℕ) / L ^ (68 : ℕ) := by rw [hNK]
      _ = 28 * C_maj * (N : ℝ) ^ 2 / L ^ (34 : ℕ) := by
          field_simp [hL_pos.ne']
  have hF2_eq : ∫ β in Set.Icc (-r) r, F2 β =
      cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) *
        ∫ β in Set.Icc (-r) r, h β := by
    dsimp only [F2]
    exact MeasureTheory.integral_const_mul _ _
  have htail : ‖cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) *
      ((∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), h β) - (∫ β in Set.Icc (-r) r, h β))‖ ≤
      ((q : ℝ) * K) ^ 2 := by
    have hcoef : ‖cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ)))‖ ≤ 1 := by
      rw [norm_mul, norm_pow, CircleMethod.norm_stdExp, mul_one]
      exact pow_le_one₀ (norm_nonneg _) hcq_le
    have htail_r := norm_geomExpSum_cube_tail_le (N := N) hr_pos hr_lt
    have hr_inv : 1 / r ^ 2 = ((q : ℝ) * K) ^ 2 := by
      dsimp [r]
      field_simp
    rw [norm_mul]
    calc ‖cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ)))‖ *
          ‖(∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), h β) - (∫ β in Set.Icc (-r) r, h β)‖
        ≤ 1 * (1 / r ^ 2) := mul_le_mul hcoef htail_r (norm_nonneg _) zero_le_one
      _ = ((q : ℝ) * K) ^ 2 := by rw [one_mul, hr_inv]
  have hdiff_split : (∫ β in Set.Icc (-r) r, F1 β) -
      cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) *
        (∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), h β) =
      ((∫ β in Set.Icc (-r) r, F1 β) - (∫ β in Set.Icc (-r) r, F2 β)) -
      cq ^ 3 * CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) *
        ((∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), h β) - (∫ β in Set.Icc (-r) r, h β)) := by
    rw [hF2_eq]
    ring
  rw [hdiff_split]
  exact (norm_sub_le _ _).trans (add_le_add harc_diff htail)

/-! ### 2. Unconditional Weighted Ternary Lower Bound -/

private lemma eventually_mul_log_pow_le_rpow_asymp (c : ℝ) (hc : 0 < c) (k : ℕ)
    {p : ℝ} (hp : 0 < p) :
    ∀ᶠ x : ℝ in Filter.atTop, c * (Real.log x) ^ k ≤ x ^ p := by
  have ho := (isLittleO_log_rpow_rpow_atTop (k : ℝ) hp).bound (inv_pos.mpr hc)
  filter_upwards [ho, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hx0 : 0 ≤ x ^ p := Real.rpow_nonneg (by linarith) p
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hx0] at hx
  calc c * (Real.log x) ^ k
      = c * (Real.log x) ^ (k : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ c * (c⁻¹ * x ^ p) := mul_le_mul_of_nonneg_left hx hc.le
    _ = x ^ p := by field_simp [hc.ne']

/-- Unconditional circle-method asymptotic lower bound for `Goldbach.weightedTernaryCount`:
there exists $N_0 \ge 3$ such that every odd natural number $N \ge N_0$ satisfies
$(1 / 16) N^2 \le R_3^{\Lambda}(N)$. -/
theorem exists_weightedTernaryCount_lower_bound :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → Odd N →
      (1 / 16 : ℝ) * (N : ℝ) ^ 2 ≤ weightedTernaryCount N := by
  obtain ⟨C_min, N_min, hC_min_pos, _, hminor⟩ := exists_minorArc_integral_bound
  obtain ⟨C_maj, hC_maj_pos, hmajor⟩ :=
    exists_primeExpSum_majorArc_approx 16 102 (by norm_num) (by norm_num)
  obtain ⟨Q₀, hQ₀2, hSS⟩ := exists_half_le_ternarySingularSeriesPartial
  let threshLog : ℝ := max 4 (max (Q₀ + 1 : ℝ) (max (2 * C_maj)
    (16 * (28 * C_maj + 1 + C_min))))
  have hev : ∀ᶠ x : ℝ in Filter.atTop,
      Real.exp threshLog ≤ x ∧
      3 * (Real.log x) ^ (50 : ℕ) ≤ x := by
    refine (Filter.eventually_ge_atTop (Real.exp threshLog)).and
      (eventually_mul_log_pow_le_rpow_asymp 3 (by norm_num) 50 zero_lt_one |>.mono
        fun x hx ↦ by simpa using hx)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (tendsto_natCast_atTop_atTop.eventually hev)
  refine ⟨max 6 (max N_min N₁), by omega, fun N hN hodd ↦ ?_⟩
  have hN6 : 6 ≤ N := (le_max_left 6 _).trans hN
  have hN3 : 3 ≤ N := by omega
  have hN_min : N_min ≤ N := ((le_max_left N_min N₁).trans (le_max_right 6 _)).trans hN
  have hN_1 : N₁ ≤ N := ((le_max_right N_min N₁).trans (le_max_right 6 _)).trans hN
  rcases hN₁ N hN_1 with ⟨hexp, hlog50⟩
  set L : ℝ := Real.log (N : ℝ)
  set Q : ℕ := ⌊L ^ (16 : ℕ)⌋₊
  set K : ℝ := (N : ℝ) / L ^ (34 : ℕ)
  have hN_pos : (0 : ℝ) < N := by positivity
  have hL_ge : threshLog ≤ L := by
    have := Real.log_le_log (Real.exp_pos threshLog) hexp
    simpa [L] using this
  have hL4 : 4 ≤ L := (le_max_left _ _).trans hL_ge
  have hL1 : 1 ≤ L := by linarith
  have hL_pos : 0 < L := by linarith
  have hQ₀_le : (Q₀ : ℝ) + 1 ≤ L ^ (16 : ℕ) := by
    have h1 : (Q₀ : ℝ) + 1 ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL_ge)
    have h2 : L ≤ L ^ (16 : ℕ) := le_self_pow₀ hL1 (by norm_num)
    linarith
  have hQ₀Q : Q₀ ≤ Q := Nat.le_floor (by linarith)
  have hQ1 : 1 ≤ Q := by omega
  have hQ_le : (Q : ℝ) ≤ L ^ (16 : ℕ) := Nat.floor_le (by positivity)
  have hK_gt : 2 * (Q : ℝ) < K := by
    have hL50_pos : 0 < L ^ (50 : ℕ) := by positivity
    have h1 : 2 * (Q : ℝ) * L ^ (34 : ℕ) < N := by
      calc 2 * (Q : ℝ) * L ^ (34 : ℕ)
          ≤ 2 * L ^ (16 : ℕ) * L ^ (34 : ℕ) := by gcongr
        _ = 2 * L ^ (50 : ℕ) := by ring
        _ < 3 * L ^ (50 : ℕ) := by linarith
        _ ≤ N := hlog50
    rw [lt_div_iff₀ (by positivity)]
    exact h1
  have hNK : (N : ℝ) / K = L ^ (34 : ℕ) := by
    dsimp [K]
    field_simp [hL_pos.ne']
  have hL68 : 2 * C_maj ≤ L ^ (68 : ℕ) := by
    have h1 : 2 * C_maj ≤ L :=
      (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
    have h2 : L ≤ L ^ (68 : ℕ) := le_self_pow₀ hL1 (by norm_num)
    linarith
  have hL2 : 16 * (28 * C_maj + 1 + C_min) ≤ L ^ 2 := by
    have h1 : 16 * (28 * C_maj + 1 + C_min) ≤ L :=
      (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL_ge))
    have h2 : L ≤ L ^ 2 := le_self_pow₀ hL1 (by norm_num)
    linarith
  let h : ℝ → ℂ := fun β ↦ (geomExpSum N β) ^ 3 * CircleMethod.stdExp (-(N : ℝ) * β)
  let H_int : ℂ := ∫ β in Set.Ico (-(1 / 2 : ℝ)) (1 / 2), h β
  have hH_eq : H_int = (((N - 1) * (N - 2) / 2 : ℕ) : ℂ) :=
    integral_Ico_neg_half_half_geomExpSum_cube hN3
  let mainTerm : ℂ :=
    ∑ q ∈ Finset.Icc 1 Q,
      ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
        ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 3 *
          CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) * H_int
  have hmain_eq : mainTerm = (ternarySingularSeriesPartial N Q : ℂ) *
      (((N - 1) * (N - 2) / 2 : ℕ) : ℂ) := by
    dsimp only [mainTerm]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
    rw [sum_Icc_moebius_div_totient_cube_mul_sum_stdExp N Q, hH_eq]
  let errBound : ℝ := 28 * C_maj * (N : ℝ) ^ 2 / L ^ (34 : ℕ) +
    ((Q : ℝ) * K) ^ 2
  have hmaj_err : ‖(∫ α in CircleMethod.majorArcUnion Q K, ternaryCircleIntegrand N α) -
      mainTerm‖ ≤ (Q : ℝ) ^ 2 * errBound := by
    rw [setIntegral_majorArcUnion_eq (continuous_ternaryCircleIntegrand N)
      (periodic_ternaryCircleIntegrand N) hQ1 hK_gt]
    dsimp only [mainTerm]
    rw [← Finset.sum_sub_distrib]
    calc ‖∑ q ∈ Finset.Icc 1 Q,
          ((∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            ∫ β in Set.Icc (-(1 / ((q : ℝ) * K))) (1 / ((q : ℝ) * K)),
              ternaryCircleIntegrand N ((a : ℝ) / q + β)) -
          ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
            ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 3 *
              CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) * H_int)‖
        ≤ ∑ q ∈ Finset.Icc 1 Q,
            ‖(∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
              ∫ β in Set.Icc (-(1 / ((q : ℝ) * K))) (1 / ((q : ℝ) * K)),
                ternaryCircleIntegrand N ((a : ℝ) / q + β)) -
            ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
              ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 3 *
                CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) * H_int‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _q ∈ Finset.Icc 1 Q, (Q : ℝ) * errBound := by
          refine Finset.sum_le_sum fun q hq ↦ ?_
          rw [Finset.mem_Icc] at hq
          rw [← Finset.sum_sub_distrib]
          have hqK_le : ((q : ℝ) * K) ^ 2 ≤ ((Q : ℝ) * K) ^ 2 := by
            have hK_nn : 0 ≤ K := by linarith
            gcongr
            exact_mod_cast hq.2
          have hq_le_L16 : (q : ℝ) ≤ Real.log (N : ℝ) ^ (16 : ℝ) := by
            rw [show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            exact le_trans (by exact_mod_cast hq.2) hQ_le
          have harc : ∀ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
              ‖(∫ β in Set.Icc (-(1 / ((q : ℝ) * K))) (1 / ((q : ℝ) * K)),
                ternaryCircleIntegrand N ((a : ℝ) / q + β)) -
              ((ArithmeticFunction.moebius q : ℂ) / (q.totient : ℂ)) ^ 3 *
                CircleMethod.stdExp (-((a : ℝ) * (N : ℝ) / (q : ℝ))) * H_int‖ ≤ errBound := by
            intro a ha
            rw [Finset.mem_filter] at ha
            have h1 := norm_majorArc_sub_main_le hq.1 hK_gt hQ1 hN_pos hL1 hNK hL68
              hC_maj_pos.le (fun β ↦ by
                simpa using hmajor N q a β hN3 hq.1 hq_le_L16 ha.2)
            exact h1.trans (add_le_add le_rfl hqK_le)
          calc ‖∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), _‖
              ≤ ∑ a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), _ := norm_sum_le _ _
            _ ≤ ∑ _a ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), errBound :=
                Finset.sum_le_sum harc
            _ = (((Finset.Icc 1 q).filter (Nat.Coprime · q)).card : ℝ) * errBound := by simp
            _ ≤ (Q : ℝ) * errBound := by
                have herr_nn : 0 ≤ errBound := by dsimp [errBound]; positivity
                refine mul_le_mul_of_nonneg_right ?_ herr_nn
                exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp [hq.2]))
      _ = (Q : ℝ) ^ 2 * errBound := by
          simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          ring
  have hQ2_err : (Q : ℝ) ^ 2 * errBound ≤ (28 * C_maj + 1) * (N : ℝ) ^ 2 / L ^ 2 := by
    have hQ2_L32 : (Q : ℝ) ^ 2 ≤ L ^ (32 : ℕ) := by
      calc (Q : ℝ) ^ 2 ≤ (L ^ (16 : ℕ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hQ_le 2
        _ = L ^ (32 : ℕ) := by ring
    have hQK : ((Q : ℝ) * K) ^ 2 ≤ (N : ℝ) ^ 2 / L ^ (36 : ℕ) := by
      calc ((Q : ℝ) * K) ^ 2
          ≤ (L ^ (16 : ℕ) * K) ^ 2 := by
            have hK_nn : 0 ≤ K := by linarith
            gcongr
        _ = (N : ℝ) ^ 2 / L ^ (36 : ℕ) := by
            dsimp [K]
            field_simp [hL_pos.ne']
    have hL2_L4 : L ^ 2 ≤ L ^ (4 : ℕ) := pow_le_pow_right₀ hL1 (by norm_num)
    have hN2_L4 : (N : ℝ) ^ 2 / L ^ (4 : ℕ) ≤ (N : ℝ) ^ 2 / L ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hL2_L4
    calc (Q : ℝ) ^ 2 * errBound
        ≤ L ^ (32 : ℕ) * (28 * C_maj * (N : ℝ) ^ 2 / L ^ (34 : ℕ) +
            (N : ℝ) ^ 2 / L ^ (36 : ℕ)) :=
          mul_le_mul hQ2_L32 (add_le_add le_rfl hQK) (by dsimp [errBound]; positivity)
            (by positivity)
      _ = 28 * C_maj * (N : ℝ) ^ 2 / L ^ 2 + (N : ℝ) ^ 2 / L ^ (4 : ℕ) := by
          field_simp [hL_pos.ne']
      _ ≤ 28 * C_maj * (N : ℝ) ^ 2 / L ^ 2 + (N : ℝ) ^ 2 / L ^ 2 :=
          add_le_add le_rfl hN2_L4
      _ = (28 * C_maj + 1) * (N : ℝ) ^ 2 / L ^ 2 := by ring
  have hmin_err : ‖∫ α in CircleMethod.minorArcs Q K, ternaryCircleIntegrand N α‖ ≤
      C_min * (N : ℝ) ^ 2 / L ^ 2 :=
    hminor N hN_min
  have hfull_eq : (weightedTernaryCount N : ℂ) =
      (∫ α in CircleMethod.majorArcUnion Q K, ternaryCircleIntegrand N α) +
      (∫ α in CircleMethod.minorArcs Q K, ternaryCircleIntegrand N α) := by
    have hw : (weightedTernaryCount N : ℂ) =
        ∫ α in Set.Ico (0 : ℝ) 1, ternaryCircleIntegrand N α :=
      weightedTernaryCount_eq_integral N
    rw [hw]
    have hint_Ico : MeasureTheory.IntegrableOn (ternaryCircleIntegrand N) (Set.Ico (0 : ℝ) 1) :=
      (continuous_ternaryCircleIntegrand N).continuousOn.integrableOn_Icc.mono_set
        Set.Ico_subset_Icc_self
    have hint_maj : MeasureTheory.IntegrableOn (ternaryCircleIntegrand N)
        (CircleMethod.majorArcUnion Q K) :=
      hint_Ico.mono_set (CircleMethod.majorArcUnion_subset_Ico Q K)
    have hint_min : MeasureTheory.IntegrableOn (ternaryCircleIntegrand N)
        (CircleMethod.minorArcs Q K) :=
      hint_Ico.mono_set (CircleMethod.minorArcs_subset_Ico Q K)
    rw [← CircleMethod.majorArcUnion_union_minorArcs Q K,
      MeasureTheory.setIntegral_union (CircleMethod.disjoint_majorArcUnion_minorArcs Q K)
        (CircleMethod.measurableSet_minorArcs Q K) hint_maj hint_min]
  have htotal_err : ‖(weightedTernaryCount N : ℂ) - mainTerm‖ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ 2 := by
    have hsub : (weightedTernaryCount N : ℂ) - mainTerm =
        ((∫ α in CircleMethod.majorArcUnion Q K, ternaryCircleIntegrand N α) - mainTerm) +
        (∫ α in CircleMethod.minorArcs Q K, ternaryCircleIntegrand N α) := by
      rw [hfull_eq]
      ring
    have herr_le : (28 * C_maj + 1 + C_min) * (N : ℝ) ^ 2 / L ^ 2 ≤
        (1 / 16 : ℝ) * (N : ℝ) ^ 2 := by
      rw [div_le_iff₀ (by positivity)]
      calc (28 * C_maj + 1 + C_min) * (N : ℝ) ^ 2
          = (1 / 16 : ℝ) * (N : ℝ) ^ 2 * (16 * (28 * C_maj + 1 + C_min)) := by ring
        _ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ 2 * L ^ 2 := by gcongr
    calc ‖(weightedTernaryCount N : ℂ) - mainTerm‖
        ≤ ‖(∫ α in CircleMethod.majorArcUnion Q K, ternaryCircleIntegrand N α) - mainTerm‖ +
            ‖∫ α in CircleMethod.minorArcs Q K, ternaryCircleIntegrand N α‖ := by
          rw [hsub]
          exact norm_add_le _ _
      _ ≤ (28 * C_maj + 1) * (N : ℝ) ^ 2 / L ^ 2 + C_min * (N : ℝ) ^ 2 / L ^ 2 :=
          add_le_add (hmaj_err.trans hQ2_err) hmin_err
      _ = (28 * C_maj + 1 + C_min) * (N : ℝ) ^ 2 / L ^ 2 := by ring
      _ ≤ (1 / 16 : ℝ) * (N : ℝ) ^ 2 := herr_le
  have hmain_re : (1 / 8 : ℝ) * (N : ℝ) ^ 2 ≤ mainTerm.re := by
    have hSS_ge : (1 / 2 : ℝ) ≤ ternarySingularSeriesPartial N Q := hSS Q hQ₀Q N hodd
    have hcomb_ge : (1 / 4 : ℝ) * (N : ℝ) ^ 2 ≤ (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) := by
      have heven : 2 ∣ (N - 1) * (N - 2) := by
        rcases Nat.even_or_odd (N - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
        · exact ⟨k * (N - 2), by rw [hk]; ring⟩
        · have hsub : N - 2 = 2 * k := by omega
          exact ⟨(N - 1) * k, by rw [hsub]; ring⟩
      have hdiv_cast : (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) =
          (((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ)) / 2 := by
        have hmul : 2 * ((N - 1) * (N - 2) / 2) = (N - 1) * (N - 2) := Nat.mul_div_cancel' heven
        have hmulR : (2 : ℝ) * (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) =
            ((N - 1 : ℕ) : ℝ) * ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hmul
        linarith
      have hN1_nat : (N - 1) + 1 = N := by omega
      have hN2_nat : (N - 2) + 2 = N := by omega
      have hN1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        have h : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by exact_mod_cast hN1_nat
        linarith
      have hN2_cast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        have h : ((N - 2 : ℕ) : ℝ) + 2 = (N : ℝ) := by exact_mod_cast hN2_nat
        linarith
      rw [hdiv_cast, hN1_cast, hN2_cast]
      have hN6R : (6 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN6
      nlinarith
    have hre_eq : mainTerm.re =
        ternarySingularSeriesPartial N Q * (((N - 1) * (N - 2) / 2 : ℕ) : ℝ) := by
      rw [hmain_eq]
      simp
    rw [hre_eq]
    nlinarith
  have hre_diff : |weightedTernaryCount N - mainTerm.re| ≤ (1 / 16 : ℝ) * (N : ℝ) ^ 2 := by
    have h1 : |((weightedTernaryCount N : ℂ) - mainTerm).re| ≤
        ‖(weightedTernaryCount N : ℂ) - mainTerm‖ := Complex.abs_re_le_norm _
    simpa using h1.trans htotal_err
  linarith [(abs_le.mp hre_diff).1]

/-! ### 3. Prime-Power Contribution Bound -/

private lemma sum_union_le_of_nonneg {ι : Type*} [DecidableEq ι] (A B : Finset ι)
    (g : ι → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ A ∪ B, g x ≤ ∑ x ∈ A, g x + ∑ x ∈ B, g x := by
  rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
  exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
    Finset.sdiff_subset fun x _ _ ↦ hg x)

private lemma sum_biUnion_le_of_nonneg {ι κ : Type*} [DecidableEq ι] (P : Finset κ)
    (f : κ → Finset ι) (g : ι → ℝ) (hg : ∀ x, 0 ≤ g x) :
    ∑ x ∈ P.biUnion f, g x ≤ ∑ p ∈ P, ∑ x ∈ f p, g x := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | insert p P hpP ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hpP]
    exact (sum_union_le_of_nonneg (f p) (P.biUnion f) g hg).trans (add_le_add le_rfl ih)

private lemma sum_vonMangoldt_not_prime_le (N : ℕ) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
      ArithmeticFunction.vonMangoldt n ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  let H : Finset ℕ := (Finset.Icc 1 N).filter (fun n ↦ IsPrimePow n ∧ ¬ n.Prime)
  let P : Finset ℕ := (Finset.Icc 1 (Nat.sqrt N)).filter Nat.Prime
  have hfilter_eq :
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
        ∑ n ∈ H, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter_add_sum_filter_not ((Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime))
      IsPrimePow]
    have hzero : ∑ n ∈ ((Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime)).filter
        (fun n ↦ ¬ IsPrimePow n), ArithmeticFunction.vonMangoldt n = 0 := by
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [Finset.mem_filter] at hn
      exact ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hn.2
    have hH_eq : ((Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime)).filter IsPrimePow = H := by
      ext n
      simp only [H, Finset.mem_filter]
      tauto
    rw [hH_eq, hzero, add_zero]
  have hH_sub : H ⊆ P.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun m ↦ p ∣ m)) := by
    intro n hn
    simp only [H, Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, ⟨p, k, hp, hk_pos, rfl⟩, hnp⟩
    have hk2 : 2 ≤ k := by
      rcases eq_or_ne k 1 with rfl | hk1
      · simp only [pow_one] at hnp
        exact absurd hp.nat_prime hnp
      · omega
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.nat_prime.pos hk2
        _ ≤ N := hnN
    have hp_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hp.nat_prime.pos, hp_sqrt⟩, hp.nat_prime⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1, hnN⟩, dvd_pow_self p (by omega)⟩
  calc ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime), ArithmeticFunction.vonMangoldt n
      = ∑ n ∈ H, ArithmeticFunction.vonMangoldt n := hfilter_eq
    _ ≤ ∑ n ∈ P.biUnion (fun p ↦ (Finset.Icc 1 N).filter (fun m ↦ p ∣ m)),
          ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hH_sub
          fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg
    _ ≤ ∑ p ∈ P, ∑ m ∈ (Finset.Icc 1 N).filter (fun m ↦ p ∣ m),
          ArithmeticFunction.vonMangoldt m :=
        sum_biUnion_le_of_nonneg P (fun p ↦ (Finset.Icc 1 N).filter (fun m ↦ p ∣ m))
          ArithmeticFunction.vonMangoldt (fun _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [Finset.mem_filter] at hp
        exact Chebyshev.sum_Icc_vonMangoldt_dvd_prime_le_log hp.2 N
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by simp
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        refine mul_le_mul_of_nonneg_right ?_ hlog_nn
        have hP_card : (P.card : ℝ) ≤ (Nat.sqrt N : ℝ) := by
          exact_mod_cast ((Finset.card_filter_le _ _).trans (by simp))
        have hsqrt_le : (Nat.sqrt N : ℝ) ≤ Real.sqrt (N : ℝ) := by
          refine Real.le_sqrt_of_sq_le ?_
          rw [sq]
          exact_mod_cast Nat.sqrt_le N
        exact hP_card.trans hsqrt_le

private lemma sum_ternaryTriples_not_prime_coord_le (N : ℕ) (hN : 1 ≤ N)
    (coord other : ℕ × ℕ × ℕ → ℕ)
    (hcoord_mem : ∀ t ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = N), coord t ∈ Finset.Icc 1 N)
    (hother_mem : ∀ t ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = N), other t ∈ Finset.Icc 1 N)
    (hinj : ∀ t₁ ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
      ∀ t₂ ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
      coord t₁ = coord t₂ → other t₁ = other t₂ → t₁ = t₂)
    (hle : ∀ t ∈ ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
      (fun t ↦ t.1 + t.2.1 + t.2.2 = N),
      ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
        ArithmeticFunction.vonMangoldt t.2.2 ≤
        ArithmeticFunction.vonMangoldt (coord t) * (Real.log (N : ℝ)) ^ 2) :
    ∑ t ∈ (((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
        (fun t ↦ t.1 + t.2.1 + t.2.2 = N)).filter (fun t ↦ ¬ (coord t).Prime),
      ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
        ArithmeticFunction.vonMangoldt t.2.2 ≤
      (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
  let T := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = N)
  let E := T.filter (fun t ↦ ¬ (coord t).Prime)
  let B := ((Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime)) ×ˢ (Finset.Icc 1 N)
  have hE_le : ∑ t ∈ E,
      ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
        ArithmeticFunction.vonMangoldt t.2.2 ≤
      ∑ t ∈ E, ArithmeticFunction.vonMangoldt (coord t) * (Real.log (N : ℝ)) ^ 2 := by
    refine Finset.sum_le_sum fun t ht ↦ ?_
    exact hle t (Finset.mem_filter.mp ht).1
  have hinj_on : Set.InjOn (fun t ↦ (coord t, other t)) (E : Set (ℕ × ℕ × ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    rw [Finset.mem_coe, Finset.mem_filter] at ht₁ ht₂
    exact hinj t₁ ht₁.1 t₂ ht₂.1 (Prod.mk.inj heq).1 (Prod.mk.inj heq).2
  have hmaps : Finset.image (fun t ↦ (coord t, other t)) E ⊆ B := by
    intro p hp
    rw [Finset.mem_image] at hp
    rcases hp with ⟨t, ht, rfl⟩
    rw [Finset.mem_filter] at ht
    exact Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨hcoord_mem t ht.1, ht.2⟩, hother_mem t ht.1⟩
  have hsum_inj : ∑ t ∈ E, ArithmeticFunction.vonMangoldt (coord t) ≤
      ∑ p ∈ B, ArithmeticFunction.vonMangoldt p.1 :=
    Finset.sum_le_sum_of_injOn (fun t ↦ (coord t, other t)) hinj_on hmaps
      (fun _ _ ↦ le_rfl) (fun _ _ _ ↦ ArithmeticFunction.vonMangoldt_nonneg)
  have hB_eq : ∑ p ∈ B, ArithmeticFunction.vonMangoldt p.1 =
      (N : ℝ) * ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
        ArithmeticFunction.vonMangoldt n := by
    dsimp only [B]
    rw [Finset.sum_product]
    simp only [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
    rw [← Finset.mul_sum]
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hrpow : (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) ^ (3 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hN_pos.le (by norm_num)]
    norm_num
  calc ∑ t ∈ E,
        ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
          ArithmeticFunction.vonMangoldt t.2.2
      ≤ ∑ t ∈ E, ArithmeticFunction.vonMangoldt (coord t) * (Real.log (N : ℝ)) ^ 2 := hE_le
    _ = (∑ t ∈ E, ArithmeticFunction.vonMangoldt (coord t)) * (Real.log (N : ℝ)) ^ 2 := by
        rw [← Finset.sum_mul]
    _ ≤ (∑ p ∈ B, ArithmeticFunction.vonMangoldt p.1) * (Real.log (N : ℝ)) ^ 2 :=
        mul_le_mul_of_nonneg_right hsum_inj (sq_nonneg _)
    _ = (N : ℝ) * (∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ ¬ n.Prime),
          ArithmeticFunction.vonMangoldt n) * (Real.log (N : ℝ)) ^ 2 := by
        rw [hB_eq]
    _ ≤ (N : ℝ) * (Real.sqrt (N : ℝ) * Real.log (N : ℝ)) * (Real.log (N : ℝ)) ^ 2 := by
        gcongr
        exact sum_vonMangoldt_not_prime_le N
    _ = ((N : ℝ) * Real.sqrt (N : ℝ)) * (Real.log (N : ℝ)) ^ 3 := by ring
    _ = (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by rw [hrpow]

/-- Prime-power comparison bound relating `Goldbach.weightedTernaryCount N` and
`Goldbach.ternaryRepCount N` for all $N \ge 1$. -/
theorem weightedTernaryCount_le_ternaryRepCount_mul_log_cube_add {N : ℕ} (hN : 1 ≤ N) :
    weightedTernaryCount N ≤
      (ternaryRepCount N : ℝ) * (Real.log (N : ℝ)) ^ 3 +
        3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
  let T := ((Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N) ×ˢ (Finset.Icc 1 N)).filter
    (fun t ↦ t.1 + t.2.1 + t.2.2 = N)
  let Qp := T.filter (fun t ↦ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime)
  let Qnp := T.filter (fun t ↦ ¬ (t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime))
  have hlog_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have hvon_le : ∀ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn.1
    exact ArithmeticFunction.vonMangoldt_le_log.trans
      (Real.log_le_log hn_pos (by exact_mod_cast hn.2))
  have hQp_sub : Qp ⊆ ternaryTriples N := by
    intro t ht
    simp only [Qp, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
    rw [mem_ternaryTriples_iff]
    exact ⟨ht.2.1, ht.2.2.1, ht.2.2.2, ht.1.2⟩
  have hQp_le : ∑ t ∈ Qp,
      ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
        ArithmeticFunction.vonMangoldt t.2.2 ≤
      (ternaryRepCount N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    have hterm : ∀ t ∈ Qp,
        ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
          ArithmeticFunction.vonMangoldt t.2.2 ≤ (Real.log (N : ℝ)) ^ 3 := by
      intro t ht
      simp only [Qp, T, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at ht
      have h1 := hvon_le t.1 (Finset.mem_Icc.mpr ht.1.1.1)
      have h2 := hvon_le t.2.1 (Finset.mem_Icc.mpr ht.1.1.2.1)
      have h3 := hvon_le t.2.2 (Finset.mem_Icc.mpr ht.1.1.2.2)
      have hn1 : 0 ≤ ArithmeticFunction.vonMangoldt t.1 := ArithmeticFunction.vonMangoldt_nonneg
      have hn2 : 0 ≤ ArithmeticFunction.vonMangoldt t.2.1 := ArithmeticFunction.vonMangoldt_nonneg
      have hn3 : 0 ≤ ArithmeticFunction.vonMangoldt t.2.2 := ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
            ArithmeticFunction.vonMangoldt t.2.2
          ≤ Real.log (N : ℝ) * Real.log (N : ℝ) * Real.log (N : ℝ) := by gcongr
        _ = (Real.log (N : ℝ)) ^ 3 := by ring
    calc ∑ t ∈ Qp,
          ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
            ArithmeticFunction.vonMangoldt t.2.2
        ≤ ∑ _t ∈ Qp, (Real.log (N : ℝ)) ^ 3 := Finset.sum_le_sum hterm
      _ = (Qp.card : ℝ) * (Real.log (N : ℝ)) ^ 3 := by simp
      _ ≤ (ternaryRepCount N : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
          rw [ternaryRepCount_def]
          gcongr
  let E₁ := T.filter (fun t ↦ ¬ t.1.Prime)
  let E₂ := T.filter (fun t ↦ ¬ t.2.1.Prime)
  let E₃ := T.filter (fun t ↦ ¬ t.2.2.Prime)
  have hQnp_sub : Qnp ⊆ E₁ ∪ E₂ ∪ E₃ := by
    intro t ht
    simp only [Qnp, E₁, E₂, E₃, Finset.mem_union, Finset.mem_filter] at ht ⊢
    tauto
  let f : ℕ × ℕ × ℕ → ℝ := fun t ↦
    ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
      ArithmeticFunction.vonMangoldt t.2.2
  have hterm_nn : ∀ t : ℕ × ℕ × ℕ, 0 ≤ f t := fun _ ↦
    mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg
      ArithmeticFunction.vonMangoldt_nonneg) ArithmeticFunction.vonMangoldt_nonneg
  have hE1 : ∑ t ∈ E₁, f t ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    refine sum_ternaryTriples_not_prime_coord_le N hN Prod.fst (fun t ↦ t.2.1)
      (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
      (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp ht).1).2).1)
      (fun t₁ ht₁ t₂ ht₂ h1 h2 ↦ ?_) (fun t ht ↦ ?_)
    · have hs₁ := (Finset.mem_filter.mp ht₁).2
      have hs₂ := (Finset.mem_filter.mp ht₂).2
      exact Prod.ext h1 (Prod.ext h2 (by omega))
    · have hm := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
      have h2 := hvon_le t.2.1 (Finset.mem_product.mp hm.2).1
      have h3 := hvon_le t.2.2 (Finset.mem_product.mp hm.2).2
      have hn1 : 0 ≤ ArithmeticFunction.vonMangoldt t.1 := ArithmeticFunction.vonMangoldt_nonneg
      have hn2 : 0 ≤ ArithmeticFunction.vonMangoldt t.2.1 := ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
            ArithmeticFunction.vonMangoldt t.2.2
          ≤ ArithmeticFunction.vonMangoldt t.1 * Real.log (N : ℝ) * Real.log (N : ℝ) := by gcongr
        _ = ArithmeticFunction.vonMangoldt t.1 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hE2 : ∑ t ∈ E₂, f t ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    refine sum_ternaryTriples_not_prime_coord_le N hN (fun t ↦ t.2.1) Prod.fst
      (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp ht).1).2).1)
      (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
      (fun t₁ ht₁ t₂ ht₂ h1 h2 ↦ ?_) (fun t ht ↦ ?_)
    · have hs₁ := (Finset.mem_filter.mp ht₁).2
      have hs₂ := (Finset.mem_filter.mp ht₂).2
      exact Prod.ext h2 (Prod.ext h1 (by omega))
    · have hm := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
      have h1 := hvon_le t.1 hm.1
      have h3 := hvon_le t.2.2 (Finset.mem_product.mp hm.2).2
      have hn1 : 0 ≤ ArithmeticFunction.vonMangoldt t.1 := ArithmeticFunction.vonMangoldt_nonneg
      have hn2 : 0 ≤ ArithmeticFunction.vonMangoldt t.2.1 := ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
            ArithmeticFunction.vonMangoldt t.2.2
          ≤ Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt t.2.1 * Real.log (N : ℝ) := by gcongr
        _ = ArithmeticFunction.vonMangoldt t.2.1 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hE3 : ∑ t ∈ E₃, f t ≤ (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    refine sum_ternaryTriples_not_prime_coord_le N hN (fun t ↦ t.2.2) Prod.fst
      (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_product.mp
        (Finset.mem_filter.mp ht).1).2).2)
      (fun t ht ↦ (Finset.mem_product.mp (Finset.mem_filter.mp ht).1).1)
      (fun t₁ ht₁ t₂ ht₂ h1 h2 ↦ ?_) (fun t ht ↦ ?_)
    · have hs₁ := (Finset.mem_filter.mp ht₁).2
      have hs₂ := (Finset.mem_filter.mp ht₂).2
      exact Prod.ext h2 (Prod.ext (by omega) h1)
    · have hm := Finset.mem_product.mp (Finset.mem_filter.mp ht).1
      have h1 := hvon_le t.1 hm.1
      have h2 := hvon_le t.2.1 (Finset.mem_product.mp hm.2).1
      have hn1 : 0 ≤ ArithmeticFunction.vonMangoldt t.1 := ArithmeticFunction.vonMangoldt_nonneg
      have hn3 : 0 ≤ ArithmeticFunction.vonMangoldt t.2.2 := ArithmeticFunction.vonMangoldt_nonneg
      calc ArithmeticFunction.vonMangoldt t.1 * ArithmeticFunction.vonMangoldt t.2.1 *
            ArithmeticFunction.vonMangoldt t.2.2
          ≤ Real.log (N : ℝ) * Real.log (N : ℝ) * ArithmeticFunction.vonMangoldt t.2.2 := by gcongr
        _ = ArithmeticFunction.vonMangoldt t.2.2 * (Real.log (N : ℝ)) ^ 2 := by ring
  have hQnp_le : ∑ t ∈ Qnp, f t ≤
      3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by
    calc ∑ t ∈ Qnp, f t
        ≤ ∑ t ∈ E₁ ∪ E₂ ∪ E₃, f t :=
          Finset.sum_le_sum_of_subset_of_nonneg hQnp_sub fun t _ _ ↦ hterm_nn t
      _ ≤ (∑ t ∈ E₁ ∪ E₂, f t) + (∑ t ∈ E₃, f t) :=
          sum_union_le_of_nonneg (E₁ ∪ E₂) E₃ f hterm_nn
      _ ≤ ((∑ t ∈ E₁, f t) + (∑ t ∈ E₂, f t)) + (∑ t ∈ E₃, f t) :=
          add_le_add (sum_union_le_of_nonneg E₁ E₂ f hterm_nn) le_rfl
      _ ≤ ((N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 +
            (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3) +
            (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 :=
          add_le_add (add_le_add hE1 hE2) hE3
      _ = 3 * (N : ℝ) ^ (3 / 2 : ℝ) * (Real.log (N : ℝ)) ^ 3 := by ring
  rw [weightedTernaryCount_def]
  change ∑ t ∈ T, f t ≤ _
  rw [← Finset.sum_filter_add_sum_filter_not T (fun t ↦ t.1.Prime ∧ t.2.1.Prime ∧ t.2.2.Prime)]
  exact add_le_add hQp_le hQnp_le

end PaperLib.Goldbach
