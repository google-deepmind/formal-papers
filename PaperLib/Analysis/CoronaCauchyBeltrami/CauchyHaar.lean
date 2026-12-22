module

public import PaperLib.Analysis.CoronaCauchyBeltrami.CauchyKernel
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Dyadic Haar System and Analytic Helpers for the Lipschitz Cauchy Operator

This module develops the one-dimensional dyadic Haar orthonormal system on $\mathbb{R}$, its $L^2$
density via telescoping dyadic conditional expectations, fixed-$\varepsilon$ $L^2$ mapping and
skew-symmetry properties of `Complex.lipschitzCauchyOp`, and the elementary AM-GM, dyadic harmonic
sum, and finite Schur test bounds used in the Haar $T(1)$ proof.
-/

@[expose] public section

open Set Metric MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace Complex

/-! ### 1. Dyadic intervals on $\mathbb{R}$ -/

/-- The one-dimensional dyadic interval $[m \cdot 2^k, (m + 1) \cdot 2^k)$. -/
noncomputable def dyadicIco (k m : ℤ) : Set ℝ :=
  Set.Ico ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k)

/-- Definitional formula for `Complex.dyadicIco`. -/
theorem dyadicIco_def (k m : ℤ) :
    dyadicIco k m = Set.Ico ((m : ℝ) * (2 : ℝ) ^ k) (((m : ℝ) + 1) * (2 : ℝ) ^ k) := rfl

theorem measurableSet_dyadicIco (k m : ℤ) : MeasurableSet (dyadicIco k m) :=
  measurableSet_Ico

theorem volume_dyadicIco (k m : ℤ) : volume (dyadicIco k m) = ENNReal.ofReal ((2 : ℝ) ^ k) := by
  rw [dyadicIco_def, Real.volume_Ico]
  congr 1
  ring

theorem volume_dyadicIco_ne_top (k m : ℤ) : volume (dyadicIco k m) ≠ ⊤ := by
  rw [volume_dyadicIco]
  exact ENNReal.ofReal_ne_top

theorem dyadicIco_nonempty (k m : ℤ) : (dyadicIco k m).Nonempty := by
  refine ⟨(m : ℝ) * (2 : ℝ) ^ k, le_rfl, ?_⟩
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  linarith

theorem mem_dyadicIco_iff_floor {k m : ℤ} {x : ℝ} :
    x ∈ dyadicIco k m ↔ ⌊x / (2 : ℝ) ^ k⌋ = m := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  simp only [dyadicIco_def, Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ h2, div_lt_iff₀ h2]

theorem dyadicIco_split (k m : ℤ) :
    dyadicIco k m = dyadicIco (k - 1) (2 * m) ∪ dyadicIco (k - 1) (2 * m + 1) := by
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; ring
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos two_pos (k - 1)
  ext x
  simp only [dyadicIco_def, Set.mem_union, Set.mem_Ico, Int.cast_add, Int.cast_mul,
    Int.cast_ofNat, Int.cast_one, hpow]
  constructor
  · rintro ⟨h1, h2'⟩
    by_cases hm : x < ((2 : ℝ) * (m : ℝ) + 1) * (2 : ℝ) ^ (k - 1)
    · exact Or.inl ⟨by linarith, hm⟩
    · exact Or.inr ⟨not_lt.mp hm, by linarith⟩
  · rintro (⟨h1, h2'⟩ | ⟨h1, h2'⟩)
    · exact ⟨by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith⟩

theorem disjoint_dyadicIco_children (k m : ℤ) :
    Disjoint (dyadicIco (k - 1) (2 * m)) (dyadicIco (k - 1) (2 * m + 1)) := by
  refine Set.disjoint_left.mpr fun x h1 h2 ↦ ?_
  rw [dyadicIco_def, Set.mem_Ico] at h1 h2
  push_cast at h1 h2
  linarith [h1.2, h2.1]

theorem disjoint_dyadicIco_of_ne {k m m' : ℤ} (h : m ≠ m') :
    Disjoint (dyadicIco k m) (dyadicIco k m') :=
  Set.disjoint_left.mpr fun _ hx hx' ↦
    h ((mem_dyadicIco_iff_floor.mp hx).symm.trans (mem_dyadicIco_iff_floor.mp hx'))

private lemma floor_div_zpow_succ (k : ℤ) (x : ℝ) :
    ⌊x / (2 : ℝ) ^ (k + 1)⌋ = ⌊x / (2 : ℝ) ^ k⌋ / 2 := by
  rw [zpow_add_one₀ two_ne_zero, ← div_div]
  exact_mod_cast Int.floor_div_natCast (x / (2 : ℝ) ^ k) 2

private lemma floor_div_zpow_eq_of_le {k l : ℤ} (hkl : k ≤ l) {x y : ℝ}
    (h : ⌊x / (2 : ℝ) ^ k⌋ = ⌊y / (2 : ℝ) ^ k⌋) :
    ⌊x / (2 : ℝ) ^ l⌋ = ⌊y / (2 : ℝ) ^ l⌋ := by
  induction l, hkl using Int.leInduction with
  | base => exact h
  | succ l _ ih => rw [floor_div_zpow_succ, floor_div_zpow_succ, ih]

theorem dyadicIco_subset_or_disjoint {k l : ℤ} (hkl : k ≤ l) (m n : ℤ) :
    dyadicIco k m ⊆ dyadicIco l n ∨ Disjoint (dyadicIco k m) (dyadicIco l n) := by
  rw [or_iff_not_imp_right, Set.not_disjoint_iff]
  rintro ⟨x, hxk, hxl⟩ y hyk
  rw [mem_dyadicIco_iff_floor] at hxk hxl hyk ⊢
  rw [← hxl]
  exact floor_div_zpow_eq_of_le hkl (hyk.trans hxk.symm)

theorem dyadicIco_subset_child_of_lt {k l m n : ℤ} (hkl : k < l)
    (hsub : dyadicIco k m ⊆ dyadicIco l n) :
    dyadicIco k m ⊆ dyadicIco (l - 1) (2 * n) ∨
      dyadicIco k m ⊆ dyadicIco (l - 1) (2 * n + 1) := by
  have hle : k ≤ l - 1 := by omega
  obtain ⟨x, hx⟩ := dyadicIco_nonempty k m
  have hx' : x ∈ dyadicIco l n := hsub hx
  rw [dyadicIco_split] at hx'
  rcases hx' with hL | hR
  · rcases dyadicIco_subset_or_disjoint hle m (2 * n) with h1 | hdisj
    · exact Or.inl h1
    · exact False.elim (Set.disjoint_left.mp hdisj hx hL)
  · rcases dyadicIco_subset_or_disjoint hle m (2 * n + 1) with h1 | hdisj
    · exact Or.inr h1
    · exact False.elim (Set.disjoint_left.mp hdisj hx hR)

/-! ### 2. Dyadic Haar orthonormal system on $\mathbb{R}$ -/

/-- The real-valued $L^2$-normalized Haar function supported on `Complex.dyadicIco k m`:
equal to $+2^{-k/2}$ on the left half, $-2^{-k/2}$ on the right half, and $0$ elsewhere. -/
noncomputable def haarFun (k m : ℤ) (x : ℝ) : ℝ :=
  (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
    (Set.indicator (dyadicIco (k - 1) (2 * m)) (fun _ ↦ (1 : ℝ)) x -
      Set.indicator (dyadicIco (k - 1) (2 * m + 1)) (fun _ ↦ (1 : ℝ)) x)

/-- Definitional formula for `Complex.haarFun`. -/
theorem haarFun_def (k m : ℤ) (x : ℝ) :
    haarFun k m x = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ *
      (Set.indicator (dyadicIco (k - 1) (2 * m)) (fun _ ↦ (1 : ℝ)) x -
        Set.indicator (dyadicIco (k - 1) (2 * m + 1)) (fun _ ↦ (1 : ℝ)) x) := rfl

theorem measurable_haarFun (k m : ℤ) : Measurable (haarFun k m) :=
  measurable_const.mul
    ((measurable_const.indicator (measurableSet_dyadicIco _ _)).sub
      (measurable_const.indicator (measurableSet_dyadicIco _ _)))

theorem haarFun_eq_zero_of_not_mem {k m : ℤ} {x : ℝ} (hx : x ∉ dyadicIco k m) :
    haarFun k m x = 0 := by
  rw [dyadicIco_split, Set.mem_union, not_or] at hx
  simp [haarFun_def, Set.indicator_of_notMem hx.1, Set.indicator_of_notMem hx.2]

theorem haarFun_on_left {k m : ℤ} {x : ℝ} (hx : x ∈ dyadicIco (k - 1) (2 * m)) :
    haarFun k m x = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  have hx2 : x ∉ dyadicIco (k - 1) (2 * m + 1) :=
    Set.disjoint_left.mp (disjoint_dyadicIco_children k m) hx
  simp [haarFun_def, Set.indicator_of_mem hx, Set.indicator_of_notMem hx2]

theorem haarFun_on_right {k m : ℤ} {x : ℝ} (hx : x ∈ dyadicIco (k - 1) (2 * m + 1)) :
    haarFun k m x = -(Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  have hx1 : x ∉ dyadicIco (k - 1) (2 * m) :=
    Set.disjoint_right.mp (disjoint_dyadicIco_children k m) hx
  simp [haarFun_def, Set.indicator_of_notMem hx1, Set.indicator_of_mem hx]

theorem abs_haarFun_le (k m : ℤ) (x : ℝ) :
    |haarFun k m x| ≤ (Real.sqrt ((2 : ℝ) ^ k))⁻¹ := by
  by_cases h1 : x ∈ dyadicIco (k - 1) (2 * m)
  · rw [haarFun_on_left h1, abs_of_nonneg (by positivity)]
  · by_cases h2 : x ∈ dyadicIco (k - 1) (2 * m + 1)
    · rw [haarFun_on_right h2, abs_neg, abs_of_nonneg (by positivity)]
    · have hnot : x ∉ dyadicIco k m := by rw [dyadicIco_split]; exact fun h ↦ h.elim h1 h2
      rw [haarFun_eq_zero_of_not_mem hnot, abs_zero]
      positivity

theorem haarFun_const_on_sub {k l m n : ℤ} (hkl : k < l)
    (hsub : dyadicIco k m ⊆ dyadicIco l n) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ x ∈ dyadicIco k m, haarFun l n x = σ * (Real.sqrt ((2 : ℝ) ^ l))⁻¹ := by
  rcases dyadicIco_subset_child_of_lt hkl hsub with hL | hR
  · exact ⟨1, Or.inl rfl, fun x hx ↦ by rw [one_mul, haarFun_on_left (hL hx)]⟩
  · exact ⟨-1, Or.inr rfl, fun x hx ↦ by rw [neg_one_mul, haarFun_on_right (hR hx)]⟩

theorem integrable_haarFun (k m : ℤ) : Integrable (haarFun k m) := by
  have h1 : Integrable
      (Set.indicator (dyadicIco (k - 1) (2 * m)) (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := volume_dyadicIco_ne_top _ _)).integrable_indicator
      (measurableSet_dyadicIco _ _)
  have h2 : Integrable
      (Set.indicator (dyadicIco (k - 1) (2 * m + 1)) (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := volume_dyadicIco_ne_top _ _)).integrable_indicator
      (measurableSet_dyadicIco _ _)
  exact (h1.sub h2).const_mul _

theorem integral_haarFun (k m : ℤ) : ∫ x : ℝ, haarFun k m x = 0 := by
  have h1 : Integrable
      (Set.indicator (dyadicIco (k - 1) (2 * m)) (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := volume_dyadicIco_ne_top _ _)).integrable_indicator
      (measurableSet_dyadicIco _ _)
  have h2 : Integrable
      (Set.indicator (dyadicIco (k - 1) (2 * m + 1)) (fun _ : ℝ ↦ (1 : ℝ))) :=
    (integrableOn_const (hs := volume_dyadicIco_ne_top _ _)).integrable_indicator
      (measurableSet_dyadicIco _ _)
  simp_rw [haarFun_def]
  rw [integral_const_mul, integral_sub h1 h2,
    integral_indicator (measurableSet_dyadicIco _ _),
    integral_indicator (measurableSet_dyadicIco _ _),
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
    Measure.real_def, Measure.real_def, volume_dyadicIco, volume_dyadicIco, sub_self, mul_zero]

theorem integral_haarFun_sq (k m : ℤ) : ∫ x : ℝ, haarFun k m x * haarFun k m x = 1 := by
  have heq : (fun x : ℝ ↦ haarFun k m x * haarFun k m x) =
      Set.indicator (dyadicIco k m) (fun _ ↦ ((2 : ℝ) ^ k)⁻¹) := by
    ext x
    by_cases h1 : x ∈ dyadicIco (k - 1) (2 * m)
    · have hmem : x ∈ dyadicIco k m := by rw [dyadicIco_split]; exact Or.inl h1
      rw [haarFun_on_left h1, Set.indicator_of_mem hmem, ← mul_inv,
        Real.mul_self_sqrt (zpow_pos two_pos k).le]
    · by_cases h2 : x ∈ dyadicIco (k - 1) (2 * m + 1)
      · have hmem : x ∈ dyadicIco k m := by rw [dyadicIco_split]; exact Or.inr h2
        rw [haarFun_on_right h2, Set.indicator_of_mem hmem, neg_mul_neg, ← mul_inv,
          Real.mul_self_sqrt (zpow_pos two_pos k).le]
      · have hnot : x ∉ dyadicIco k m := by rw [dyadicIco_split]; exact fun h ↦ h.elim h1 h2
        rw [haarFun_eq_zero_of_not_mem hnot, Set.indicator_of_notMem hnot, mul_zero]
  rw [heq, integral_indicator (measurableSet_dyadicIco _ _), setIntegral_const, smul_eq_mul,
    Measure.real_def, volume_dyadicIco, ENNReal.toReal_ofReal (zpow_pos two_pos k).le,
    mul_inv_cancel₀ (zpow_ne_zero k two_ne_zero)]

theorem integral_haarFun_mul_haarFun (k₁ m₁ k₂ m₂ : ℤ) :
    ∫ x : ℝ, haarFun k₁ m₁ x * haarFun k₂ m₂ x =
      if (k₁, m₁) = (k₂, m₂) then 1 else 0 := by
  by_cases heq : (k₁, m₁) = (k₂, m₂)
  · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    simp [integral_haarFun_sq]
  · simp only [heq, ↓reduceIte]
    have hvanish : ∀ {k l m n : ℤ}, k < l →
        ∫ x : ℝ, haarFun k m x * haarFun l n x = 0 := by
      intro k l m n hkl
      rcases dyadicIco_subset_or_disjoint hkl.le m n with hsub | hdisj
      · obtain ⟨σ, _, hσ⟩ := haarFun_const_on_sub hkl hsub
        have hfun : (fun x : ℝ ↦ haarFun k m x * haarFun l n x) =
            fun x ↦ (σ * (Real.sqrt ((2 : ℝ) ^ l))⁻¹) * haarFun k m x := by
          ext x
          by_cases hx : x ∈ dyadicIco k m
          · rw [hσ x hx, mul_comm]
          · rw [haarFun_eq_zero_of_not_mem hx, zero_mul, mul_zero]
        rw [hfun, integral_const_mul, integral_haarFun, mul_zero]
      · have hzero : ∀ x : ℝ, haarFun k m x * haarFun l n x = 0 := by
          intro x
          by_cases hx : x ∈ dyadicIco k m
          · rw [haarFun_eq_zero_of_not_mem (Set.disjoint_left.mp hdisj hx), mul_zero]
          · rw [haarFun_eq_zero_of_not_mem hx, zero_mul]
        simp_rw [hzero]; exact integral_zero _ _
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact hvanish hlt
    · have hm : m₁ ≠ m₂ := fun h ↦ heq (by rw [h])
      have hdisj := disjoint_dyadicIco_of_ne (k := k₁) hm
      have hzero : ∀ x : ℝ, haarFun k₁ m₁ x * haarFun k₁ m₂ x = 0 := by
        intro x
        by_cases hx : x ∈ dyadicIco k₁ m₁
        · rw [haarFun_eq_zero_of_not_mem (Set.disjoint_left.mp hdisj hx), mul_zero]
        · rw [haarFun_eq_zero_of_not_mem hx, zero_mul]
      simp_rw [hzero]; exact integral_zero _ _
    · simp_rw [mul_comm (haarFun k₁ m₁ _) (haarFun k₂ m₂ _)]
      exact hvanish hgt

theorem memLp_two_haarFun (k m : ℤ) : MemLp (fun x : ℝ ↦ (haarFun k m x : ℂ)) 2 volume := by
  have hmeas : Measurable (fun x : ℝ ↦ (haarFun k m x : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (measurable_haarFun k m)
  rw [memLp_two_iff_integrable_sq_norm hmeas.aestronglyMeasurable]
  have heq : (fun x : ℝ ↦ ‖(haarFun k m x : ℂ)‖ ^ 2) =
      Set.indicator (dyadicIco k m) (fun _ ↦ ((2 : ℝ) ^ k)⁻¹) := by
    ext x
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    by_cases h1 : x ∈ dyadicIco (k - 1) (2 * m)
    · have hmem : x ∈ dyadicIco k m := by rw [dyadicIco_split]; exact Or.inl h1
      rw [haarFun_on_left h1, Set.indicator_of_mem hmem, inv_pow,
        Real.sq_sqrt (zpow_pos two_pos k).le]
    · by_cases h2 : x ∈ dyadicIco (k - 1) (2 * m + 1)
      · have hmem : x ∈ dyadicIco k m := by rw [dyadicIco_split]; exact Or.inr h2
        rw [haarFun_on_right h2, Set.indicator_of_mem hmem, neg_sq, inv_pow,
          Real.sq_sqrt (zpow_pos two_pos k).le]
      · have hnot : x ∉ dyadicIco k m := by rw [dyadicIco_split]; exact fun h ↦ h.elim h1 h2
        rw [haarFun_eq_zero_of_not_mem hnot, Set.indicator_of_notMem hnot, zero_pow two_ne_zero]
  rw [heq]
  exact (integrableOn_const (hs := volume_dyadicIco_ne_top _ _)).integrable_indicator
    (measurableSet_dyadicIco _ _)

theorem integrable_haarFun_mul_haarFun (k₁ m₁ k₂ m₂ : ℤ) :
    Integrable (fun x : ℝ ↦ haarFun k₁ m₁ x * haarFun k₂ m₂ x) := by
  refine Integrable.mono' ((integrable_haarFun k₁ m₁).norm.const_mul
      ((Real.sqrt ((2 : ℝ) ^ k₂))⁻¹))
    ((measurable_haarFun k₁ m₁).mul (measurable_haarFun k₂ m₂)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_haarFun_le k₂ m₂ x) (abs_nonneg _)

/-- Exact Parseval identity for finite complex Haar polynomials. -/
theorem integral_sq_finset_haarFun (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ) :
    ∫ x : ℝ, ‖∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)‖ ^ 2 = ∑ q ∈ S, ‖a q‖ ^ 2 := by
  have hint_prod : ∀ q r : ℤ × ℤ,
      Integrable (fun x : ℝ ↦ (a q * star (a r)) *
        ((haarFun q.1 q.2 x * haarFun r.1 r.2 x : ℝ) : ℂ)) := fun q r ↦
    ((integrable_haarFun_mul_haarFun q.1 q.2 r.1 r.2).ofReal).const_mul _
  have hpt : ∀ x : ℝ, ‖∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)‖ ^ 2 =
      (∑ q ∈ S, ∑ r ∈ S, (a q * star (a r)) *
        ((haarFun q.1 q.2 x * haarFun r.1 r.2 x : ℝ) : ℂ)).re := by
    intro x
    have hmul : (∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)) *
        star (∑ r ∈ S, a r * (haarFun r.1 r.2 x : ℂ)) =
        ∑ q ∈ S, ∑ r ∈ S, (a q * star (a r)) *
          ((haarFun q.1 q.2 x * haarFun r.1 r.2 x : ℝ) : ℂ) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [star_mul', Complex.star_def, Complex.conj_ofReal]
      push_cast; ring
    have hsq : ‖∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)‖ ^ 2 =
        ((∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)) *
          star (∑ r ∈ S, a r * (haarFun r.1 r.2 x : ℂ))).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [hsq, hmul]
  simp_rw [hpt]
  have hint_sum : Integrable (fun x : ℝ ↦ ∑ q ∈ S, ∑ r ∈ S, (a q * star (a r)) *
      ((haarFun q.1 q.2 x * haarFun r.1 r.2 x : ℝ) : ℂ)) :=
    integrable_finsetSum S fun q _ ↦ integrable_finsetSum S fun r _ ↦ hint_prod q r
  simp_rw [← Complex.reCLM_apply]
  rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sum, Complex.reCLM_apply,
    integral_finsetSum S (fun q _ ↦ integrable_finsetSum S fun r _ ↦ hint_prod q r)]
  have hinner : ∀ q ∈ S,
      (∫ x : ℝ, ∑ r ∈ S, (a q * star (a r)) *
        ((haarFun q.1 q.2 x * haarFun r.1 r.2 x : ℝ) : ℂ)) =
        (‖a q‖ ^ 2 : ℝ) := by
    intro q hq
    rw [integral_finsetSum S (fun r _ ↦ hint_prod q r)]
    have hterm : ∀ r : ℤ × ℤ,
        (∫ x : ℝ, (a q * star (a r)) *
          ((haarFun q.1 q.2 x * haarFun r.1 r.2 x : ℝ) : ℂ)) =
          if r = q then (‖a q‖ ^ 2 : ℝ) else 0 := by
      intro r
      rw [integral_const_mul, integral_complex_ofReal, integral_haarFun_mul_haarFun]
      by_cases hrq : r = q
      · subst hrq
        simp only [↓reduceIte, Complex.ofReal_one, mul_one, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      · have hqr : (q.1, q.2) ≠ (r.1, r.2) := fun h ↦ hrq (Prod.ext (Prod.mk.inj h).1.symm
          (Prod.mk.inj h).2.symm)
        simp [hrq, hqr]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, Finset.sum_ite_eq' S q]
    simp only [hq, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Bessel's inequality for the dyadic Haar system on any $f \in L^2(\mathbb{R}, \mathbb{C})$. -/
theorem bessel_haarFun (S : Finset (ℤ × ℤ)) {f : ℝ → ℂ} (hf : MemLp f 2 volume) :
    ∑ q ∈ S, ‖∫ x : ℝ, f x * (haarFun q.1 q.2 x : ℂ)‖ ^ 2 ≤ ∫ x : ℝ, ‖f x‖ ^ 2 := by
  let c : ℤ × ℤ → ℂ := fun q ↦ ∫ x : ℝ, f x * (haarFun q.1 q.2 x : ℂ)
  let g : ℝ → ℂ := fun x ↦ ∑ q ∈ S, c q * (haarFun q.1 q.2 x : ℂ)
  have hg_mem : MemLp g 2 volume := by
    have hsum : MemLp (∑ q ∈ S, fun x : ℝ ↦ c q * (haarFun q.1 q.2 x : ℂ)) 2 volume :=
      memLp_finsetSum' S fun q _ ↦ (memLp_two_haarFun q.1 q.2).const_mul (c q)
    convert hsum using 1
    ext x; simp [g, Finset.sum_apply]
  have hf_sq : Integrable (fun x : ℝ ↦ ‖f x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hg_sq : Integrable (fun x : ℝ ↦ ‖g x‖ ^ 2) :=
    (memLp_two_iff_integrable_sq_norm hg_mem.aestronglyMeasurable).mp hg_mem
  have hfg_int : Integrable (fun x : ℝ ↦ f x * star (g x)) :=
    hf.integrable_mul (hg_mem.star)
  have hcross_term : ∀ q ∈ S, Integrable (fun x : ℝ ↦ f x * (haarFun q.1 q.2 x : ℂ)) :=
    fun q _ ↦ hf.integrable_mul (memLp_two_haarFun q.1 q.2)
  have hcross : ∫ x : ℝ, (f x * star (g x)).re = ∑ q ∈ S, ‖c q‖ ^ 2 := by
    simp_rw [← Complex.reCLM_apply]
    rw [ContinuousLinearMap.integral_comp_comm Complex.reCLM hfg_int, Complex.reCLM_apply]
    have hexp : (fun x : ℝ ↦ f x * star (g x)) =
        fun x ↦ ∑ q ∈ S, star (c q) * (f x * (haarFun q.1 q.2 x : ℂ)) := by
      ext x
      dsimp [g]
      rw [map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul, Complex.conj_ofReal]; ring
    rw [hexp, integral_finsetSum S (fun q hq ↦ (hcross_term q hq).const_mul _)]
    have hterm : ∀ q ∈ S,
        (∫ x : ℝ, star (c q) * (f x * (haarFun q.1 q.2 x : ℂ))) = (‖c q‖ ^ 2 : ℝ) := by
      intro q _
      rw [integral_const_mul]
      change star (c q) * c q = (‖c q‖ ^ 2 : ℝ)
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hdiff_pt : ∀ x : ℝ, 0 ≤ ‖f x‖ ^ 2 - 2 * (f x * star (g x)).re + ‖g x‖ ^ 2 := by
    intro x
    have hsq : ‖f x - g x‖ ^ 2 = ‖f x‖ ^ 2 - 2 * (f x * star (g x)).re + ‖g x‖ ^ 2 := by
      have h1 : ‖f x - g x‖ ^ 2 = ((f x - g x) * star (f x - g x)).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      have h2 : (f x - g x) * star (f x - g x) =
          f x * star (f x) - f x * star (g x) - g x * star (f x) + g x * star (g x) := by
        rw [star_sub]; ring
      have h3 : (g x * star (f x)).re = (f x * star (g x)).re := by
        have hs : star (f x * star (g x)) = g x * star (f x) := by
          rw [star_mul', star_star, mul_comm]
        rw [← hs, Complex.star_def, Complex.conj_re]
      rw [h1, h2, Complex.add_re, Complex.sub_re, Complex.sub_re, h3,
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
        Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      ring
    linarith [sq_nonneg ‖f x - g x‖]
  have hre_int : Integrable (fun x : ℝ ↦ (f x * star (g x)).re) :=
    Complex.reCLM.integrable_comp hfg_int
  have hnonneg : 0 ≤ ∫ x : ℝ, (‖f x‖ ^ 2 - 2 * (f x * star (g x)).re + ‖g x‖ ^ 2) :=
    integral_nonneg hdiff_pt
  rw [integral_add (f := fun x ↦ ‖f x‖ ^ 2 - 2 * (f x * star (g x)).re)
      (hf_sq.sub (hre_int.const_mul 2)) hg_sq,
    integral_sub hf_sq (hre_int.const_mul 2), integral_const_mul,
    hcross, integral_sq_finset_haarFun S c] at hnonneg
  linarith

/-! ### 3. Density of finite Haar polynomials in $L^2(\mathbb{R}, \mathbb{C})$ -/

private noncomputable def dyadicProj (k : ℤ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  (((2 : ℝ) ^ k)⁻¹ : ℝ) * ∫ t in dyadicIco k ⌊x / (2 : ℝ) ^ k⌋, g t

private lemma dyadicProj_step {g : ℝ → ℂ} (hg : Integrable g) (k : ℤ) (x : ℝ) :
    dyadicProj (k - 1) g x - dyadicProj k g x =
      (∫ t : ℝ, g t * (haarFun k ⌊x / (2 : ℝ) ^ k⌋ t : ℂ)) *
        (haarFun k ⌊x / (2 : ℝ) ^ k⌋ x : ℂ) := by
  set m : ℤ := ⌊x / (2 : ℝ) ^ k⌋
  have hx : x ∈ dyadicIco k m := mem_dyadicIco_iff_floor.mpr rfl
  have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
    rw [← zpow_one_add₀ two_ne_zero]; congr 1; ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
  have hsplit : ∫ t in dyadicIco k m, g t =
      (∫ t in dyadicIco (k - 1) (2 * m), g t) + (∫ t in dyadicIco (k - 1) (2 * m + 1), g t) := by
    rw [dyadicIco_split, setIntegral_union (disjoint_dyadicIco_children k m)
      (measurableSet_dyadicIco _ _) hg.integrableOn hg.integrableOn]
  have hcoeff : ∫ t : ℝ, g t * (haarFun k m t : ℂ) =
      (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
        ((∫ t in dyadicIco (k - 1) (2 * m), g t) -
          (∫ t in dyadicIco (k - 1) (2 * m + 1), g t)) := by
    have hfun : (fun t : ℝ ↦ g t * (haarFun k m t : ℂ)) =
        fun t ↦ (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
          (Set.indicator (dyadicIco (k - 1) (2 * m)) g t -
            Set.indicator (dyadicIco (k - 1) (2 * m + 1)) g t) := by
      ext t
      by_cases h1 : t ∈ dyadicIco (k - 1) (2 * m)
      · have h2 : t ∉ dyadicIco (k - 1) (2 * m + 1) :=
          Set.disjoint_left.mp (disjoint_dyadicIco_children k m) h1
        rw [haarFun_on_left h1, Set.indicator_of_mem h1, Set.indicator_of_notMem h2, sub_zero,
          mul_comm]
      · by_cases h2 : t ∈ dyadicIco (k - 1) (2 * m + 1)
        · rw [haarFun_on_right h2, Set.indicator_of_notMem h1, Set.indicator_of_mem h2, zero_sub]
          push_cast; ring
        · have hnot : t ∉ dyadicIco k m := by rw [dyadicIco_split]; exact fun h ↦ h.elim h1 h2
          rw [haarFun_eq_zero_of_not_mem hnot, Set.indicator_of_notMem h1,
            Set.indicator_of_notMem h2, sub_self, mul_zero, Complex.ofReal_zero, mul_zero]
    rw [hfun, integral_const_mul,
      integral_sub (hg.indicator (measurableSet_dyadicIco _ _))
        (hg.indicator (measurableSet_dyadicIco _ _)),
      integral_indicator (measurableSet_dyadicIco _ _),
      integral_indicator (measurableSet_dyadicIco _ _)]
  have hsq : (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) *
      (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ) = (((2 : ℝ) ^ k)⁻¹ : ℝ) := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt h2pos.le]
  have hinv : (((2 : ℝ) ^ (k - 1))⁻¹ : ℝ) = 2 * ((2 : ℝ) ^ k)⁻¹ := by
    rw [hpow, mul_inv]; field_simp [h2pos.ne']
  set A : ℂ := ∫ t in dyadicIco (k - 1) (2 * m), g t
  set B : ℂ := ∫ t in dyadicIco (k - 1) (2 * m + 1), g t
  set s : ℂ := (((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ) : ℂ)
  rw [dyadicIco_split] at hx
  rcases hx with hL | hR
  · have hfl : ⌊x / (2 : ℝ) ^ (k - 1)⌋ = 2 * m := mem_dyadicIco_iff_floor.mp hL
    rw [dyadicProj, dyadicProj, hfl, hsplit, hcoeff, haarFun_on_left hL, hinv]
    change (((2 : ℝ) * ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * A - ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * (A + B) =
      s * (A - B) * s
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← hsq]; ring
  · have hfl : ⌊x / (2 : ℝ) ^ (k - 1)⌋ = 2 * m + 1 := mem_dyadicIco_iff_floor.mp hR
    rw [dyadicProj, dyadicProj, hfl, hsplit, hcoeff, haarFun_on_right hR, hinv]
    change (((2 : ℝ) * ((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * B - ((((2 : ℝ) ^ k)⁻¹ : ℝ) : ℂ) * (A + B) =
      s * (A - B) * ((-(((Real.sqrt ((2 : ℝ) ^ k))⁻¹ : ℝ)) : ℝ) : ℂ)
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_neg, ← hsq]; ring

private lemma dyadicProj_eq_zero_of_outside {g : ℝ → ℂ} {M : ℤ}
    (hsupp : ∀ t : ℝ, g t ≠ 0 → t ∈ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M))
    {k : ℤ} (hkM : k ≤ M) {x : ℝ} (hx : x ∉ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M)) :
    dyadicProj k g x = 0 := by
  have hdisj : ∀ t ∈ dyadicIco k ⌊x / (2 : ℝ) ^ k⌋, g t = 0 := by
    intro t ht
    by_contra hne
    have htM := hsupp t hne
    have hfl_t : ⌊t / (2 : ℝ) ^ M⌋ = ⌊x / (2 : ℝ) ^ M⌋ :=
      floor_div_zpow_eq_of_le hkM (mem_dyadicIco_iff_floor.mp ht)
    have ht_dyad : t ∈ dyadicIco M (-1) ∪ dyadicIco M 0 := by
      simp only [dyadicIco_def, Set.mem_union, Set.mem_Ico, Int.cast_neg, Int.cast_one,
        Int.cast_zero, neg_one_mul, neg_add_cancel, zero_mul, zero_add, one_mul]
      rcases lt_or_ge t 0 with hlt | hge
      · exact Or.inl ⟨htM.1, hlt⟩
      · exact Or.inr ⟨hge, htM.2⟩
    have hx_dyad : x ∈ dyadicIco M (-1) ∪ dyadicIco M 0 := by
      rcases ht_dyad with h1 | h2
      · exact Or.inl (mem_dyadicIco_iff_floor.mpr (hfl_t.symm.trans
          (mem_dyadicIco_iff_floor.mp h1)))
      · exact Or.inr (mem_dyadicIco_iff_floor.mpr (hfl_t.symm.trans
          (mem_dyadicIco_iff_floor.mp h2)))
    have hx_mem : x ∈ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M) := by
      simp only [dyadicIco_def, Set.mem_union, Set.mem_Ico, Int.cast_neg, Int.cast_one,
        Int.cast_zero, neg_one_mul, neg_add_cancel, zero_mul, zero_add, one_mul] at hx_dyad
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos two_pos M
      rcases hx_dyad with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1, by linarith⟩
      · exact ⟨by linarith, h2⟩
    exact hx hx_mem
  rw [dyadicProj, setIntegral_eq_zero_of_forall_eq_zero hdisj, mul_zero]

private lemma dyadicProj_sub_eq_haar_sum {g : ℝ → ℂ} (hg : Integrable g) {M : ℤ}
    (hsupp : ∀ t : ℝ, g t ≠ 0 → t ∈ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M))
    {L : ℤ} (hLM : L ≤ M) (x : ℝ) :
    dyadicProj L g x - dyadicProj M g x =
      ∑ k ∈ Finset.Ioc L M,
        ∑ m ∈ Finset.Ico (-(2 ^ (M - k).toNat : ℤ)) (2 ^ (M - k).toNat : ℤ),
          (∫ t : ℝ, g t * (haarFun k m t : ℂ)) * (haarFun k m x : ℂ) := by
  have htel : ∀ M' : ℤ, L ≤ M' →
      dyadicProj L g x - dyadicProj M' g x =
        ∑ k ∈ Finset.Ioc L M', (dyadicProj (k - 1) g x - dyadicProj k g x) := by
    intro M' hLM'
    induction M', hLM' using Int.leInduction with
    | base => simp
    | succ M' _ ih =>
      have hIoc : Finset.Ioc L (M' + 1) = insert (M' + 1) (Finset.Ioc L M') := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hnot : M' + 1 ∉ Finset.Ioc L M' := by simp
      rw [hIoc, Finset.sum_insert hnot, ← ih]
      simp only [add_sub_cancel_right]; ring
  have hsingle : ∀ k ∈ Finset.Ioc L M,
      dyadicProj (k - 1) g x - dyadicProj k g x =
        ∑ m ∈ Finset.Ico (-(2 ^ (M - k).toNat : ℤ)) (2 ^ (M - k).toNat : ℤ),
          (∫ t : ℝ, g t * (haarFun k m t : ℂ)) * (haarFun k m x : ℂ) := by
    intro k hk
    have hkM : k ≤ M := (Finset.mem_Ioc.mp hk).2
    rw [dyadicProj_step hg k x]
    set m₀ : ℤ := ⌊x / (2 : ℝ) ^ k⌋
    by_cases hm₀ : m₀ ∈ Finset.Ico (-(2 ^ (M - k).toNat : ℤ)) (2 ^ (M - k).toNat : ℤ)
    · rw [Finset.sum_eq_single m₀]
      · intro m _ hne
        have hnot : x ∉ dyadicIco k m := fun hx ↦ hne (mem_dyadicIco_iff_floor.mp hx).symm
        rw [haarFun_eq_zero_of_not_mem hnot, Complex.ofReal_zero, mul_zero]
      · intro h; exact False.elim (h hm₀)
    · have hxout : x ∉ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M) := by
        intro hxM
        apply hm₀
        rw [Finset.mem_Ico]
        have h2k : (0 : ℝ) < (2 : ℝ) ^ k := zpow_pos two_pos k
        have hpow : (2 : ℝ) ^ M = ((2 ^ (M - k).toNat : ℤ) : ℝ) * (2 : ℝ) ^ k := by
          have hsub : ((M - k).toNat : ℤ) = M - k := Int.toNat_of_nonneg (by omega)
          rw [Int.cast_pow, Int.cast_ofNat, ← zpow_natCast, hsub, ← zpow_add₀ two_ne_zero]
          congr 1; omega
        rw [hpow] at hxM
        have h1 : -((2 ^ (M - k).toNat : ℤ) : ℝ) ≤ x / (2 : ℝ) ^ k := by
          rw [le_div_iff₀ h2k]; linarith [hxM.1]
        have h2 : x / (2 : ℝ) ^ k < ((2 ^ (M - k).toNat : ℤ) : ℝ) := by
          rw [div_lt_iff₀ h2k]; linarith [hxM.2]
        exact ⟨Int.le_floor.mpr (by exact_mod_cast h1), Int.floor_lt.mpr (by exact_mod_cast h2)⟩
      have hL0 : dyadicProj (k - 1) g x = 0 :=
        dyadicProj_eq_zero_of_outside hsupp (by omega) hxout
      have hR0 : dyadicProj k g x = 0 :=
        dyadicProj_eq_zero_of_outside hsupp hkM hxout
      rw [← dyadicProj_step hg k x, hL0, hR0, sub_zero]
      symm
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hne : m ≠ m₀ := fun h ↦ hm₀ (h ▸ hm)
      have hnot : x ∉ dyadicIco k m := fun hx ↦ hne (mem_dyadicIco_iff_floor.mp hx).symm
      rw [haarFun_eq_zero_of_not_mem hnot, Complex.ofReal_zero, mul_zero]
  rw [htel M hLM, Finset.sum_congr rfl hsingle]

/-- Finite complex linear combinations of Haar functions are dense in $L^2(\mathbb{R}, \mathbb{C})$.
-/
theorem exists_finset_haarFun_eLpNorm_sub_le {f : ℝ → ℂ} (hf : MemLp f 2 volume)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (S : Finset (ℤ × ℤ)) (a : ℤ × ℤ → ℂ),
      eLpNorm (fun x : ℝ ↦ f x - ∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)) 2 volume ≤
        ENNReal.ofReal δ := by
  have hδ3 : (0 : ℝ) < δ / 3 := by positivity
  obtain ⟨g, hg_supp, hfg, hg_cont, hg_mem⟩ :=
    hf.exists_hasCompactSupport_eLpNorm_sub_le (by norm_num) (ENNReal.ofReal_pos.mpr hδ3).ne'
  have hg_int : Integrable g := hg_cont.integrable_of_hasCompactSupport hg_supp
  obtain ⟨R, hR⟩ := hg_supp.isBounded.subset_closedBall (0 : ℝ)
  have hR_pow : ∃ M₀ : ℕ, max R 1 < (2 : ℝ) ^ M₀ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  obtain ⟨M₀, hM₀⟩ := hR_pow
  set I₁ : ℝ := ∫ t : ℝ, ‖g t‖
  have hI₁_nn : 0 ≤ I₁ := integral_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨M₁, hM₁⟩ : ∃ M₁ : ℕ, 2 * I₁ ^ 2 / (δ / 3) ^ 2 < (2 : ℝ) ^ M₁ := by
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * I₁ ^ 2 / (δ / 3) ^ 2)
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  let M : ℤ := (max M₀ M₁ : ℕ)
  have hM_supp : ∀ t : ℝ, g t ≠ 0 → t ∈ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M) := by
    intro t ht
    have ht_ball : t ∈ Metric.closedBall (0 : ℝ) R := hR (subset_tsupport g ht)
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero] at ht_ball
    have hRM : R < (2 : ℝ) ^ M := by
      have h1 : (2 : ℝ) ^ M₀ ≤ (2 : ℝ) ^ M := by
        rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ (max M₀ M₁) by exact zpow_natCast 2 _]
        exact pow_le_pow_right₀ (by norm_num) (le_max_left M₀ M₁)
      linarith [le_max_left R 1]
    exact ⟨by linarith [(abs_le.mp ht_ball).1], by linarith [(abs_le.mp ht_ball).2]⟩
  have hg_uc : UniformContinuous g := hg_supp.uniformContinuous_of_continuous hg_cont
  have hη_val : 0 < (δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M) := by
    have h2M : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos two_pos M
    positivity
  obtain ⟨η, hη_pos, hη⟩ := Metric.uniformContinuous_iff.mp hg_uc _ hη_val
  obtain ⟨N, hN⟩ : ∃ N : ℕ, η⁻¹ < (2 : ℝ) ^ N := by
    obtain ⟨n, hn⟩ := exists_nat_gt η⁻¹
    exact ⟨n, hn.trans (by exact_mod_cast Nat.lt_two_pow_self)⟩
  let L : ℤ := -(N : ℤ)
  have hLM : L ≤ M := by omega
  have h2L_lt : (2 : ℝ) ^ L < η := by
    rw [show (2 : ℝ) ^ L = ((2 : ℝ) ^ N)⁻¹ by simp [L, zpow_neg]]
    exact (inv_lt_comm₀ hη_pos (pow_pos two_pos N)).mp hN
  let S : Finset (ℤ × ℤ) :=
    (Finset.Ioc L M).biUnion fun k ↦
      (Finset.Ico (-(2 ^ (M - k).toNat : ℤ)) (2 ^ (M - k).toNat : ℤ)).image fun m ↦ (k, m)
  let a : ℤ × ℤ → ℂ := fun q ↦ ∫ t : ℝ, g t * (haarFun q.1 q.2 t : ℂ)
  refine ⟨S, a, ?_⟩
  have hsum_eq : ∀ x : ℝ,
      ∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ) = dyadicProj L g x - dyadicProj M g x := by
    intro x
    rw [dyadicProj_sub_eq_haar_sum hg_int hM_supp hLM x]
    dsimp [S, a]
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_image]
      intro m₁ _ m₂ _ h; exact (Prod.mk.inj h).2
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      rcases Finset.mem_image.mp hq1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hq2 with ⟨_, _, h⟩
      exact hne (Prod.mk.inj h).1.symm
  have hproj_meas : ∀ k : ℤ, Measurable (dyadicProj k g) := by
    intro k
    have hfl : Measurable (fun x : ℝ ↦ ⌊x / (2 : ℝ) ^ k⌋) :=
      Int.measurable_floor.comp (measurable_id.div_const _)
    exact measurable_const.mul ((measurable_from_top (f := fun m : ℤ ↦
      ∫ t in dyadicIco k m, g t)).comp hfl)
  have hM_bound : eLpNorm (dyadicProj M g) 2 volume ≤ ENNReal.ofReal (δ / 3) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hproj_meas M).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    have hpt : ∀ x : ℝ, ‖dyadicProj M g x‖ₑ ^ 2 ≤
        Set.indicator (Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M))
          (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹ * I₁) ^ 2) x := by
      intro x
      by_cases hx : x ∈ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M)
      · rw [Set.indicator_of_mem hx, ← ofReal_norm]
        have hbd : ‖dyadicProj M g x‖ ≤ ((2 : ℝ) ^ M)⁻¹ * I₁ := by
          rw [dyadicProj, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr (zpow_pos two_pos M).le)]
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (zpow_pos two_pos M).le)
          calc ‖∫ t in dyadicIco M ⌊x / (2 : ℝ) ^ M⌋, g t‖
              ≤ ∫ t in dyadicIco M ⌊x / (2 : ℝ) ^ M⌋, ‖g t‖ := norm_integral_le_integral_norm _
            _ ≤ ∫ t : ℝ, ‖g t‖ := setIntegral_le_integral hg_int.norm
                (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        exact pow_le_pow_left (ENNReal.ofReal_le_ofReal hbd) 2
      · rw [dyadicProj_eq_zero_of_outside hM_supp le_rfl hx, eNorm_zero, zero_pow two_ne_zero]
        exact bot_le
    have hlint : ∫⁻ x : ℝ, ‖dyadicProj M g x‖ₑ ^ 2 ≤ ENNReal.ofReal ((δ / 3) ^ 2) := by
      calc ∫⁻ x : ℝ, ‖dyadicProj M g x‖ₑ ^ 2
          ≤ ∫⁻ x : ℝ, Set.indicator (Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M))
              (fun _ ↦ ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹ * I₁) ^ 2) x := lintegral_mono hpt
        _ = ENNReal.ofReal (((2 : ℝ) ^ M)⁻¹ * I₁) ^ 2 *
              ENNReal.ofReal (2 * (2 : ℝ) ^ M) := by
            rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
            congr 2; ring
        _ = ENNReal.ofReal (2 * I₁ ^ 2 / (2 : ℝ) ^ M) := by
            have h2M : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos two_pos M
            rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; field_simp [h2M.ne']
        _ ≤ ENNReal.ofReal ((δ / 3) ^ 2) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have h2M_pos : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos two_pos M
            have hM1M : (2 : ℝ) ^ M₁ ≤ (2 : ℝ) ^ M := by
              rw [show (2 : ℝ) ^ M = (2 : ℝ) ^ (max M₀ M₁) by exact zpow_natCast 2 _]
              exact pow_le_pow_right₀ (by norm_num) (le_max_right M₀ M₁)
            have hlt : 2 * I₁ ^ 2 / (δ / 3) ^ 2 < (2 : ℝ) ^ M := lt_of_lt_of_le hM₁ hM1M
            rw [div_le_iff₀ h2M_pos]
            have := (div_lt_iff₀ (sq_pos_of_pos hδ3)).mp hlt
            linarith
    calc (∫⁻ x : ℝ, ‖dyadicProj M g x‖ₑ ^ 2) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((δ / 3) ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hlint (by norm_num)
      _ = ENNReal.ofReal (δ / 3) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
            ← Real.sqrt_eq_rpow, Real.sqrt_sq hδ3.le]
  have hL_bound : eLpNorm (g - dyadicProj L g) 2 volume ≤ ENNReal.ofReal (δ / 3) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (hg_cont.measurable.sub (hproj_meas L)).aestronglyMeasurable]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, Pi.sub_apply]
    have hpt : ∀ x : ℝ, ‖g x - dyadicProj L g x‖ₑ ^ 2 ≤
        Set.indicator (Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M))
          (fun _ ↦ ENNReal.ofReal ((δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M)) ^ 2) x := by
      intro x
      by_cases hx : x ∈ Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M)
      · rw [Set.indicator_of_mem hx, ← ofReal_norm]
        have hbd : ‖g x - dyadicProj L g x‖ ≤ (δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M) := by
          set m : ℤ := ⌊x / (2 : ℝ) ^ L⌋
          have hxI : x ∈ dyadicIco L m := mem_dyadicIco_iff_floor.mpr rfl
          have h2L : (0 : ℝ) < (2 : ℝ) ^ L := zpow_pos two_pos L
          have hgx_eq : g x = (((2 : ℝ) ^ L)⁻¹ : ℝ) * ∫ _ in dyadicIco L m, g x := by
            rw [setIntegral_const, Measure.real_def, volume_dyadicIco,
              ENNReal.toReal_ofReal h2L.le, Complex.real_smul, ← mul_assoc,
              ← Complex.ofReal_mul, inv_mul_cancel₀ h2L.ne', Complex.ofReal_one, one_mul]
          have hsub_eq : g x - dyadicProj L g x =
              (((2 : ℝ) ^ L)⁻¹ : ℝ) * ∫ t in dyadicIco L m, (g x - g t) := by
            rw [integral_sub (integrableOn_const (hs := volume_dyadicIco_ne_top _ _))
              hg_int.integrableOn, mul_sub, ← hgx_eq, dyadicProj]
          rw [hsub_eq, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr h2L.le)]
          have hclose : ∀ t ∈ dyadicIco L m, ‖g x - g t‖ ≤
              (δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M) := by
            intro t ht
            have hdist : dist x t < η := by
              rw [Real.dist_eq]
              rw [dyadicIco_def, Set.mem_Ico] at hxI ht
              exact lt_of_lt_of_le (abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩) h2L_lt.le
            simpa [dist_eq_norm] using (hη hdist).le
          calc ((2 : ℝ) ^ L)⁻¹ * ‖∫ t in dyadicIco L m, (g x - g t)‖
              ≤ ((2 : ℝ) ^ L)⁻¹ * ∫ t in dyadicIco L m, ‖g x - g t‖ :=
                mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
                  (inv_nonneg.mpr h2L.le)
            _ ≤ ((2 : ℝ) ^ L)⁻¹ *
                  ∫ _ in dyadicIco L m, ((δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M)) :=
                mul_le_mul_of_nonneg_left
                  (setIntegral_mono_on
                    ((integrableOn_const (hs := volume_dyadicIco_ne_top _ _)).sub
                      hg_int.integrableOn).norm
                    (integrableOn_const (hs := volume_dyadicIco_ne_top _ _))
                    (measurableSet_dyadicIco _ _) hclose)
                  (inv_nonneg.mpr h2L.le)
            _ = (δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M) := by
                rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_dyadicIco,
                  ENNReal.toReal_ofReal h2L.le]
                field_simp [h2L.ne']
        exact pow_le_pow_left (ENNReal.ofReal_le_ofReal hbd) 2
      · have hgx0 : g x = 0 := by
          by_contra hne; exact hx (hM_supp x hne)
        rw [hgx0, dyadicProj_eq_zero_of_outside hM_supp hLM hx, sub_self, eNorm_zero,
          zero_pow two_ne_zero]
        exact bot_le
    have hlint : ∫⁻ x : ℝ, ‖g x - dyadicProj L g x‖ₑ ^ 2 ≤
        ENNReal.ofReal ((δ / 3) ^ 2) := by
      have h2M : (0 : ℝ) < (2 : ℝ) ^ M := zpow_pos two_pos M
      calc ∫⁻ x : ℝ, ‖g x - dyadicProj L g x‖ₑ ^ 2
          ≤ ∫⁻ x : ℝ, Set.indicator (Set.Ico (-(2 : ℝ) ^ M) ((2 : ℝ) ^ M))
              (fun _ ↦ ENNReal.ofReal ((δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M)) ^ 2) x :=
            lintegral_mono hpt
        _ = ENNReal.ofReal ((δ / 3) / Real.sqrt (2 * (2 : ℝ) ^ M)) ^ 2 *
              ENNReal.ofReal (2 * (2 : ℝ) ^ M) := by
            rw [lintegral_indicator measurableSet_Ico, setLIntegral_const, Real.volume_Ico]
            congr 2; ring
        _ = ENNReal.ofReal ((δ / 3) ^ 2) := by
            rw [← ENNReal.ofReal_pow hη_val.le, ← ENNReal.ofReal_mul (sq_nonneg _),
              div_pow, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ (by positivity)]
    calc (∫⁻ x : ℝ, ‖g x - dyadicProj L g x‖ₑ ^ 2) ^ (1 / (2 : ℝ))
        ≤ (ENNReal.ofReal ((δ / 3) ^ 2)) ^ (1 / (2 : ℝ)) :=
          ENNReal.rpow_le_rpow hlint (by norm_num)
      _ = ENNReal.ofReal (δ / 3) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity),
            ← Real.sqrt_eq_rpow, Real.sqrt_sq hδ3.le]
  have hrew : (fun x : ℝ ↦ f x - ∑ q ∈ S, a q * (haarFun q.1 q.2 x : ℂ)) =
      (f - g) + ((g - dyadicProj L g) + dyadicProj M g) := by
    ext x; simp only [Pi.add_apply, Pi.sub_apply, hsum_eq x]; ring
  rw [hrew]
  calc eLpNorm ((f - g) + ((g - dyadicProj L g) + dyadicProj M g)) 2 volume
      ≤ eLpNorm (f - g) 2 volume + eLpNorm ((g - dyadicProj L g) + dyadicProj M g) 2 volume :=
        eLpNorm_add_le (by norm_num)
    _ ≤ eLpNorm (f - g) 2 volume +
          (eLpNorm (g - dyadicProj L g) 2 volume + eLpNorm (dyadicProj M g) 2 volume) :=
        add_le_add le_rfl (eLpNorm_add_le (by norm_num))
    _ ≤ ENNReal.ofReal (δ / 3) + (ENNReal.ofReal (δ / 3) + ENNReal.ofReal (δ / 3)) :=
        add_le_add hfg (add_le_add hL_bound hM_bound)
    _ = ENNReal.ofReal δ := by
        rw [← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add hδ3.le (by positivity)]
        congr 1; ring

/-! ### 4. Fixed-$\varepsilon$ $L^2$ properties and skew-symmetry of `Complex.lipschitzCauchyOp` -/

/-- The smooth Lipschitz Cauchy kernel at fixed $\varepsilon > 0$ has $L^2$ norm at most
$2 \varepsilon^{-1/2}$ uniformly in the basepoint $x \in \mathbb{R}$. -/
theorem lintegral_sq_smoothCauchyKernel_lipschitz_le (φ : ℝ → ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    ∫⁻ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 / ε) := by
  let g1 : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (x - ε) (x + ε)) (fun _ ↦ ENNReal.ofReal (ε⁻¹ ^ 2))
  let g2 : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioi (x + ε))
    (fun y ↦ ENNReal.ofReal ((y - x) ^ 2)⁻¹)
  let g3 : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (x - ε))
    (fun y ↦ ENNReal.ofReal ((x - y) ^ 2)⁻¹)
  have hpt : ∀ y : ℝ,
      ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ ^ 2 ≤
        g1 y + g2 y + g3 y := by
    intro y
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases h1 : |y - x| ≤ ε
    · have hmem : y ∈ Set.Icc (x - ε) (x + ε) :=
        ⟨by linarith [(abs_le.mp h1).1], by linarith [(abs_le.mp h1).2]⟩
      have hsq : ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ ^ 2 ≤
          ε⁻¹ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_smoothCauchyKernel_le_inv_eps hε _) 2
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      dsimp [g1]; rw [Set.indicator_of_mem hmem]
      exact le_add_right (le_add_right le_rfl)
    · have hgt : ε < |y - x| := lt_of_not_ge h1
      have habs_pos : 0 < |y - x| := hε.trans hgt
      have hnorm_le :
          ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ ≤ |y - x|⁻¹ :=
        (norm_smoothCauchyKernel_le_inv ε _).trans
          ((inv_le_inv₀ (lt_of_lt_of_le habs_pos (abs_sub_le_norm_lipschitzGraphPt_sub φ y x))
            habs_pos).mpr (abs_sub_le_norm_lipschitzGraphPt_sub φ y x))
      have hsq : ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ ^ 2 ≤
          ((y - x) ^ 2)⁻¹ := by
        calc ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ ^ 2
            ≤ (|y - x|⁻¹) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
          _ = ((y - x) ^ 2)⁻¹ := by rw [inv_pow, sq_abs]
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rcases le_or_gt x y with hxy | hyx
      · have hgt' : ε < y - x := by rwa [abs_of_nonneg (sub_nonneg.mpr hxy)] at hgt
        have hmem : y ∈ Set.Ioi (x + ε) := Set.mem_Ioi.mpr (by linarith)
        dsimp [g2]; rw [Set.indicator_of_mem hmem]
        exact le_add_right le_add_self
      · have hgt' : ε < -(y - x) := by rwa [abs_of_neg (sub_neg.mpr hyx)] at hgt
        have hmem : y ∈ Set.Iio (x - ε) := Set.mem_Iio.mpr (by linarith)
        dsimp [g3]; rw [Set.indicator_of_mem hmem, show (y - x) ^ 2 = (x - y) ^ 2 by ring]
        exact le_add_self
  have hL1 : ∫⁻ y : ℝ, g1 y = ENNReal.ofReal (2 / ε) := by
    rw [lintegral_indicator measurableSet_Icc, setLIntegral_const, Real.volume_Icc,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; field_simp [hε.ne']; ring
  have hL2 : ∫⁻ y : ℝ, g2 y = ENNReal.ofReal ε⁻¹ := by
    rw [lintegral_indicator measurableSet_Ioi]
    have hsh : ∫⁻ y in Set.Ioi (x + ε), ENNReal.ofReal ((y - x) ^ 2)⁻¹ =
        ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (t ^ 2)⁻¹ := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
      have heq : (fun y : ℝ ↦ Set.indicator (Set.Ioi (x + ε))
          (fun y ↦ ENNReal.ofReal ((y - x) ^ 2)⁻¹) y) =
          fun y ↦ Set.indicator (Set.Ioi ε) (fun t ↦ ENNReal.ofReal (t ^ 2)⁻¹) (y - x) := by
        ext y; by_cases hy : x + ε < y
        · simp [Set.mem_Ioi, hy, show ε < y - x by linarith]
        · simp [Set.mem_Ioi, hy, show ¬ ε < y - x by linarith]
      rw [heq, lintegral_sub_right_eq_self _ x]
    rw [hsh, lintegral_inv_sq_Ioi hε]
  have hL3 : ∫⁻ y : ℝ, g3 y = ENNReal.ofReal ε⁻¹ := by
    rw [lintegral_indicator measurableSet_Iio]
    have hsh : ∫⁻ y in Set.Iio (x - ε), ENNReal.ofReal ((x - y) ^ 2)⁻¹ =
        ∫⁻ t in Set.Ioi ε, ENNReal.ofReal (t ^ 2)⁻¹ := by
      rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
      have heq : (fun y : ℝ ↦ Set.indicator (Set.Iio (x - ε))
          (fun y ↦ ENNReal.ofReal ((x - y) ^ 2)⁻¹) y) =
          fun y ↦ Set.indicator (Set.Ioi ε) (fun t ↦ ENNReal.ofReal (t ^ 2)⁻¹) (x - y) := by
        ext y; by_cases hy : y < x - ε
        · simp [Set.mem_Iio, Set.mem_Ioi, hy, show ε < x - y by linarith]
        · simp [Set.mem_Iio, Set.mem_Ioi, hy, show ¬ ε < x - y by linarith]
      rw [heq, lintegral_sub_left_eq_self _ x]
    rw [hsh, lintegral_inv_sq_Ioi hε]
  have hm1 : Measurable g1 := measurable_const.indicator measurableSet_Icc
  have hm2 : Measurable g2 :=
    (ENNReal.measurable_ofReal.comp
      (((measurable_id.sub measurable_const).pow_const 2).inv)).indicator measurableSet_Ioi
  calc ∫⁻ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ ^ 2
      ≤ ∫⁻ y : ℝ, ((fun y ↦ g1 y + g2 y) y + g3 y) := lintegral_mono hpt
    _ = (∫⁻ y : ℝ, (g1 y + g2 y)) + ∫⁻ y : ℝ, g3 y := lintegral_add_left (hm1.add hm2) _
    _ = (∫⁻ y : ℝ, g1 y) + (∫⁻ y : ℝ, g2 y) + ∫⁻ y : ℝ, g3 y := by rw [lintegral_add_left hm1 _]
    _ = ENNReal.ofReal (2 / ε) + ENNReal.ofReal ε⁻¹ + ENNReal.ofReal ε⁻¹ := by rw [hL1, hL2, hL3]
    _ = ENNReal.ofReal (4 / ε) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; field_simp [hε.ne']; ring

/-- Pointwise fixed-$\varepsilon$ $L^2 \to L^\infty$ continuity bound for
`Complex.lipschitzCauchyOp`. -/
theorem norm_lipschitzCauchyOp_le_mul_eLpNorm {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf : MemLp f 2 volume) (x : ℝ) :
    ‖lipschitzCauchyOp φ ε f x‖ ≤ 2 * (Real.sqrt ε)⁻¹ * (eLpNorm f 2 volume).toReal := by
  have hγ : Continuous (lipschitzGraphPt φ) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have hK_cont : Continuous
      (fun y : ℝ ↦ smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)) :=
    (continuous_smoothCauchyKernel hε).comp (hγ.sub continuous_const)
  have hcs : ∫⁻ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ *
      ‖f y‖ₑ ≤ ENNReal.ofReal (2 * (Real.sqrt ε)⁻¹) * eLpNorm f 2 volume := by
    have hholder := ENNReal.lintegral_mul_le_Lp_mul_Lq volume Real.HolderConjugate.two_two
      hK_cont.measurable.eNorm.aemeasurable hf.aestronglyMeasurable.eNorm
    refine hholder.trans ?_
    refine mul_le_mul ?_ ?_ bot_le bot_le
    · simp only [ENNReal.rpow_two]
      calc (∫⁻ y : ℝ,
            ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ ^ 2) ^
              (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal (4 / ε)) ^ (1 / (2 : ℝ)) :=
            ENNReal.rpow_le_rpow (lintegral_sq_smoothCauchyKernel_lipschitz_le φ hε x) (by norm_num)
        _ = ENNReal.ofReal (2 * (Real.sqrt ε)⁻¹) := by
            rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
              ← Real.sqrt_eq_rpow, div_eq_mul_inv, Real.sqrt_mul (by norm_num),
              show Real.sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)],
              Real.sqrt_inv]
    · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
        hf.aestronglyMeasurable]
      simp
  have hnorm_enn : ‖lipschitzCauchyOp φ ε f x‖ₑ ≤
      ENNReal.ofReal (2 * (Real.sqrt ε)⁻¹) * eLpNorm f 2 volume := by
    calc ‖lipschitzCauchyOp φ ε f x‖ₑ
        ≤ ∫⁻ y : ℝ, ‖smoothCauchyKernel ε
            (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y‖ₑ :=
          eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ₑ *
            ‖f y‖ₑ := by simp_rw [eNorm_mul]
      _ ≤ ENNReal.ofReal (2 * (Real.sqrt ε)⁻¹) * eLpNorm f 2 volume := hcs
  have hfin : eLpNorm f 2 volume ≠ ⊤ := hf.eLpNorm_ne_top
  rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm] at hnorm_enn
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm_enn

/-- For any bounded compactly supported measurable $f : \mathbb{R} \to \mathbb{C}$,
`lipschitzCauchyOp φ ε f` lies in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem memLp_two_lipschitzCauchyOp_of_compact_bdd {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℂ} (hf_meas : Measurable f)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 < R) (hbd : ∀ y : ℝ, ‖f y‖ ≤ M)
    (hsupp : ∀ y : ℝ, R < |y| → f y = 0) :
    MemLp (lipschitzCauchyOp φ ε f) 2 volume := by
  have hγ : Continuous (lipschitzGraphPt φ) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have hK_meas : Measurable (fun p : ℝ × ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1) * f p.2) :=
    ((continuous_smoothCauchyKernel hε).comp
      ((hγ.comp continuous_snd).sub (hγ.comp continuous_fst))).measurable.mul
      (hf_meas.comp measurable_snd)
  have hT_meas : Measurable (lipschitzCauchyOp φ ε f) :=
    hK_meas.stronglyMeasurable.integral_prod_right.measurable
  rw [memLp_iff_eLpNorm_of_ne_zero (by norm_num),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      hT_meas.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  have hbound_near : ∀ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ ≤ 2 * R * M * ε⁻¹ := by
    intro x
    have hpt : ∀ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) *
        f y‖ ≤ Set.indicator (Set.Icc (-R) R) (fun _ ↦ ε⁻¹ * M) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hy, norm_mul]
        exact mul_le_mul (norm_smoothCauchyKernel_le_inv_eps hε _) (hbd y)
          (norm_nonneg _) (by positivity)
      · have hgt : R < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        rw [hsupp y hgt, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
    have hint_dom : Integrable (Set.indicator (Set.Icc (-R) R) (fun _ : ℝ ↦ ε⁻¹ * M)) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint_ker : Integrable (fun y : ℝ ↦
        smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y) :=
      Integrable.mono' hint_dom
        (((continuous_smoothCauchyKernel hε).comp (hγ.sub continuous_const)).measurable.mul
          hf_meas).aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    calc ‖lipschitzCauchyOp φ ε f x‖
        ≤ ∫ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ ε⁻¹ * M) y :=
          integral_mono hint_ker.norm hint_dom hpt
      _ = 2 * R * M * ε⁻¹ := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hbound_far : ∀ x : ℝ, 2 * R < |x| →
      ‖lipschitzCauchyOp φ ε f x‖ ≤ 4 * R * M / |x| := by
    intro x hx
    have hpt : ∀ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) *
        f y‖ ≤ Set.indicator (Set.Icc (-R) R) (fun _ ↦ (2 / |x|) * M) y := by
      intro y
      by_cases hy : y ∈ Set.Icc (-R) R
      · rw [Set.indicator_of_mem hy, norm_mul]
        have hyx : |x| / 2 ≤ |y - x| := by
          have habs : |y| ≤ R := abs_le.mpr hy
          have htri : |x| ≤ |y| + |y - x| := by
            have := abs_sub_abs_le_abs_sub x y; rw [abs_sub_comm] at this; linarith
          linarith
        have hker : ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x)‖ ≤
            2 / |x| := by
          refine (norm_smoothCauchyKernel_le_inv ε _).trans ?_
          have hle : |x| / 2 ≤ ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖ :=
            hyx.trans (abs_sub_le_norm_lipschitzGraphPt_sub φ y x)
          have hpos : 0 < |x| / 2 := by linarith
          calc ‖lipschitzGraphPt φ y - lipschitzGraphPt φ x‖⁻¹
              ≤ (|x| / 2)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le hpos hle) hpos).mpr hle
            _ = 2 / |x| := by rw [inv_div]
        exact mul_le_mul hker (hbd y) (norm_nonneg _) (by positivity)
      · have hgt : R < |y| := by
          rw [Set.mem_Icc, not_and_or, not_le, not_le] at hy
          rcases hy with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        rw [hsupp y hgt, mul_zero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ ↦ by positivity) y
    have hint_dom : Integrable (Set.indicator (Set.Icc (-R) R) (fun _ : ℝ ↦ (2 / |x|) * M)) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have hint_ker : Integrable (fun y : ℝ ↦
        smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y) :=
      Integrable.mono' hint_dom
        (((continuous_smoothCauchyKernel hε).comp (hγ.sub continuous_const)).measurable.mul
          hf_meas).aestronglyMeasurable (Filter.Eventually.of_forall hpt)
    calc ‖lipschitzCauchyOp φ ε f x‖
        ≤ ∫ y : ℝ, ‖smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ y : ℝ, Set.indicator (Set.Icc (-R) R) (fun _ ↦ (2 / |x|) * M) y :=
          integral_mono hint_ker.norm hint_dom hpt
      _ = 4 * R * M / |x| := by
          rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
            Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  let C₁ : ℝ := (2 * R * M * ε⁻¹) ^ 2
  let C₂ : ℝ := (4 * R * M) ^ 2
  let g1 : ℝ → ℝ≥0∞ := Set.indicator (Set.Icc (-(2 * R)) (2 * R)) (fun _ ↦ ENNReal.ofReal C₁)
  let g2 : ℝ → ℝ≥0∞ := Set.indicator (Set.Ioi (2 * R))
    (fun x ↦ ENNReal.ofReal C₂ * ENNReal.ofReal (x ^ 2)⁻¹)
  let g3 : ℝ → ℝ≥0∞ := Set.indicator (Set.Iio (-(2 * R)))
    (fun x ↦ ENNReal.ofReal C₂ * ENNReal.ofReal ((-x) ^ 2)⁻¹)
  have hpt_sq : ∀ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ₑ ^ 2 ≤ g1 x + g2 x + g3 x := by
    intro x
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    by_cases hx : |x| ≤ 2 * R
    · have hmem : x ∈ Set.Icc (-(2 * R)) (2 * R) := abs_le.mp hx
      refine (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hbound_near x) 2)).trans ?_
      dsimp [g1, C₁]; rw [Set.indicator_of_mem hmem]
      exact le_add_right (le_add_right le_rfl)
    · have hgt : 2 * R < |x| := lt_of_not_ge hx
      have hsq : ‖lipschitzCauchyOp φ ε f x‖ ^ 2 ≤ C₂ * (x ^ 2)⁻¹ := by
        calc ‖lipschitzCauchyOp φ ε f x‖ ^ 2
            ≤ (4 * R * M / |x|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hbound_far x hgt) 2
          _ = C₂ * (x ^ 2)⁻¹ := by dsimp [C₂]; rw [div_pow, sq_abs, div_eq_mul_inv]
      refine (ENNReal.ofReal_le_ofReal hsq).trans ?_
      rw [ENNReal.ofReal_mul (sq_nonneg _)]
      rcases le_or_gt 0 x with hx0 | hx0
      · have hmem : x ∈ Set.Ioi (2 * R) := by rwa [abs_of_nonneg hx0] at hgt
        dsimp [g2]; rw [Set.indicator_of_mem hmem]; exact le_add_right le_add_self
      · have hmem : x ∈ Set.Iio (-(2 * R)) := by
          rw [abs_of_neg hx0] at hgt; exact Set.mem_Iio.mpr (by linarith)
        dsimp [g3]; rw [Set.indicator_of_mem hmem, neg_sq]; exact le_add_self
  have hfin_int : ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ₑ ^ 2 < ⊤ := by
    have hm1 : Measurable g1 := measurable_const.indicator measurableSet_Icc
    have hm2 : Measurable g2 := (measurable_const.mul (ENNReal.measurable_ofReal.comp
      ((measurable_id.pow_const 2).inv))).indicator measurableSet_Ioi
    have hL1 : ∫⁻ x : ℝ, g1 x < ⊤ := by
      rw [lintegral_indicator measurableSet_Icc, setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_Icc_lt_top
    have hL2 : ∫⁻ x : ℝ, g2 x < ⊤ := by
      rw [lintegral_indicator measurableSet_Ioi, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_inv_sq_Ioi (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    have hL3 : ∫⁻ x : ℝ, g3 x < ⊤ := by
      rw [lintegral_indicator measurableSet_Iio, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      have hsh : ∫⁻ x in Set.Iio (-(2 * R)), ENNReal.ofReal ((-x) ^ 2)⁻¹ =
          ∫⁻ t in Set.Ioi (2 * R), ENNReal.ofReal (t ^ 2)⁻¹ := by
        rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi]
        have heq : (fun x : ℝ ↦ Set.indicator (Set.Iio (-(2 * R)))
            (fun x ↦ ENNReal.ofReal ((-x) ^ 2)⁻¹) x) =
            fun x ↦ Set.indicator (Set.Ioi (2 * R)) (fun t ↦ ENNReal.ofReal (t ^ 2)⁻¹) (-x) := by
          ext x; by_cases hx : x < -(2 * R)
          · simp [Set.mem_Iio, Set.mem_Ioi, hx, show 2 * R < -x by linarith]
          · simp [Set.mem_Iio, Set.mem_Ioi, hx, show ¬ 2 * R < -x by linarith]
        rw [heq, lintegral_neg_eq_self]
      rw [hsh, lintegral_inv_sq_Ioi (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    calc ∫⁻ x : ℝ, ‖lipschitzCauchyOp φ ε f x‖ₑ ^ 2
        ≤ ∫⁻ x : ℝ, (g1 x + g2 x + g3 x) := lintegral_mono hpt_sq
      _ = (∫⁻ x : ℝ, g1 x) + (∫⁻ x : ℝ, g2 x) + ∫⁻ x : ℝ, g3 x := by
          rw [lintegral_add_left (f := fun x ↦ g1 x + g2 x) (hm1.add hm2) g3,
            lintegral_add_left hm1 g2]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.add_lt_top.mpr ⟨hL1, hL2⟩, hL3⟩
  exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hfin_int.ne

/-- Skew-symmetry of `Complex.lipschitzCauchyOp` for bounded compactly supported functions. -/
theorem integral_lipschitzCauchyOp_mul_skew {L₀ : ℝ≥0} {φ : ℝ → ℝ}
    (hφ : LipschitzWith L₀ φ) {ε : ℝ} (hε : 0 < ε) {f g : ℝ → ℂ}
    (hf_meas : Measurable f) (hg_meas : Measurable g)
    {M R : ℝ} (hM : 0 ≤ M) (hR : 0 ≤ R)
    (hf_bd : ∀ y, ‖f y‖ ≤ M) (hg_bd : ∀ x, ‖g x‖ ≤ M)
    (hf_supp : ∀ y, R < |y| → f y = 0) (hg_supp : ∀ x, R < |x| → g x = 0) :
    ∫ x : ℝ, lipschitzCauchyOp φ ε f x * g x =
      -∫ y : ℝ, f y * lipschitzCauchyOp φ ε g y := by
  have hγ : Continuous (lipschitzGraphPt φ) :=
    Complex.continuous_ofReal.add
      (continuous_const.mul (Complex.continuous_ofReal.comp hφ.continuous))
  have hmeas : Measurable (fun p : ℝ × ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1) * f p.2 * g p.1) :=
    (((continuous_smoothCauchyKernel hε).comp
      ((hγ.comp continuous_snd).sub (hγ.comp continuous_fst))).measurable.mul
      (hf_meas.comp measurable_snd)).mul (hg_meas.comp measurable_fst)
  have hint_prod : Integrable (fun p : ℝ × ℝ ↦
      smoothCauchyKernel ε (lipschitzGraphPt φ p.2 - lipschitzGraphPt φ p.1) * f p.2 * g p.1)
      (volume.prod volume) := by
    let Q : Set (ℝ × ℝ) := Set.Icc (-R) R ×ˢ Set.Icc (-R) R
    have hQ_meas : MeasurableSet Q := measurableSet_Icc.prod measurableSet_Icc
    have hQ_fin : (volume.prod volume) Q < ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top measure_Icc_lt_top measure_Icc_lt_top
    refine Integrable.mono'
      ((integrableOn_const (s := Q) (hs := hQ_fin.ne) (C := ε⁻¹ * M * M)).integrable_indicator
        hQ_meas)
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp : p ∈ Q
    · rw [Set.indicator_of_mem hp, norm_mul, norm_mul]
      exact mul_le_mul
        (mul_le_mul (norm_smoothCauchyKernel_le_inv_eps hε _) (hf_bd p.2)
          (norm_nonneg _) (by positivity))
        (hg_bd p.1) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hp]
      have hzero : f p.2 = 0 ∨ g p.1 = 0 := by
        rw [Set.mem_prod, not_and_or] at hp
        rcases hp with h1 | h2
        · right; apply hg_supp; rw [Set.mem_Icc, not_and_or, not_le, not_le] at h1
          rcases h1 with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
        · left; apply hf_supp; rw [Set.mem_Icc, not_and_or, not_le, not_le] at h2
          rcases h2 with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; exact h
      rcases hzero with h | h <;> simp [h]
  calc ∫ x : ℝ, lipschitzCauchyOp φ ε f x * g x
      = ∫ x : ℝ, ∫ y : ℝ,
          smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y * g x := by
        simp_rw [lipschitzCauchyOp_def, ← integral_mul_const]
    _ = ∫ y : ℝ, ∫ x : ℝ,
          smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) * f y * g x :=
        integral_integral_swap hint_prod
    _ = ∫ y : ℝ, -(f y * lipschitzCauchyOp φ ε g y) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [lipschitzCauchyOp_def, ← integral_const_mul, ← integral_neg]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        dsimp only
        have hneg : smoothCauchyKernel ε (lipschitzGraphPt φ y - lipschitzGraphPt φ x) =
            -smoothCauchyKernel ε (lipschitzGraphPt φ x - lipschitzGraphPt φ y) := by
          rw [← smoothCauchyKernel_neg, neg_sub]
        rw [hneg]; ring
    _ = -∫ y : ℝ, f y * lipschitzCauchyOp φ ε g y := integral_neg _

/-! ### 5. Pure analytic helpers: AM-GM kernel integral, dyadic harmonic sum, Schur test -/

/-- Monotone-convergence evaluation of $\int_0^L t^{-1/2} \, dt \le 2 \sqrt{L}$ without `rpow`. -/
theorem lintegral_inv_sqrt_Ioo_le {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ t in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (Real.sqrt t)⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt L) := by
  by_cases hL0 : L = 0
  · subst hL0; simp
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  let seq : ℕ → ℝ → ℝ≥0∞ := fun n t ↦
    Set.indicator (Set.Ioc (L / ((n : ℝ) + 2)) L) (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) t
  have hmono : Monotone seq := by
    intro m n hmn t
    dsimp [seq]
    by_cases ht : t ∈ Set.Ioc (L / ((m : ℝ) + 2)) L
    · have hsub : L / ((n : ℝ) + 2) ≤ L / ((m : ℝ) + 2) :=
        div_le_div_of_nonneg_left hL (by positivity) (by gcongr)
      have ht' : t ∈ Set.Ioc (L / ((n : ℝ) + 2)) L := ⟨lt_of_le_of_lt hsub ht.1, ht.2⟩
      rw [Set.indicator_of_mem ht, Set.indicator_of_mem ht']
    · rw [Set.indicator_of_notMem ht]; exact bot_le
  have hmeas : ∀ n : ℕ, Measurable (seq n) := fun n ↦
    (ENNReal.measurable_ofReal.comp Real.continuous_sqrt.measurable.inv).indicator measurableSet_Ioc
  have hsup : ∀ t : ℝ,
      Set.indicator (Set.Ioo (0 : ℝ) L) (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) t ≤
        ⨆ n : ℕ, seq n t := by
    intro t
    by_cases ht : t ∈ Set.Ioo (0 : ℝ) L
    · rw [Set.indicator_of_mem ht]
      obtain ⟨n, hn⟩ := exists_nat_gt (L / t)
      have hlt : L / ((n : ℝ) + 2) < t := by
        rw [div_lt_iff₀ (by positivity)]
        have h1 := (div_lt_iff₀ ht.1).mp hn
        linarith [ht.1]
      refine le_iSup_of_le n ?_
      dsimp [seq]
      have hmem : t ∈ Set.Ioc (L / ((n : ℝ) + 2)) L := ⟨hlt, ht.2.le⟩
      rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem ht]; exact bot_le
  have hstep : ∀ n : ℕ, ∫⁻ t : ℝ, seq n t ≤ ENNReal.ofReal (2 * Real.sqrt L) := by
    intro n
    set δ : ℝ := L / ((n : ℝ) + 2)
    have hδpos : 0 < δ := by positivity
    have hδle : δ ≤ L := div_le_self hL (by linarith)
    dsimp [seq]
    rw [lintegral_indicator measurableSet_Ioc]
    have hcont : ContinuousOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Set.Icc δ L) :=
      fun t ht ↦ (Real.continuous_sqrt.continuousAt.inv₀
        (Real.sqrt_pos.mpr (lt_of_lt_of_le hδpos ht.1)).ne').continuousWithinAt
    have hint : IntegrableOn (fun t : ℝ ↦ (Real.sqrt t)⁻¹) (Set.Ioc δ L) :=
      (hcont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun _ ↦ by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← intervalIntegral.integral_of_le hδle]
    have hderiv : ∀ t ∈ Set.uIcc δ L,
        HasDerivAt (fun s : ℝ ↦ 2 * Real.sqrt s) ((Real.sqrt t)⁻¹) t := by
      intro t ht
      rw [Set.uIcc_of_le hδle] at ht
      have htpos : 0 < t := lt_of_lt_of_le hδpos ht.1
      have h1 := HasDerivAt.const_mul (2 : ℝ) (Real.hasDerivAt_sqrt htpos.ne')
      convert h1 using 1
      field_simp [(Real.sqrt_pos.mpr htpos).ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable_of_Icc hδle)]
    linarith [Real.sqrt_nonneg δ]
  calc ∫⁻ t in Set.Ioo (0 : ℝ) L, ENNReal.ofReal (Real.sqrt t)⁻¹
      = ∫⁻ t : ℝ, Set.indicator (Set.Ioo (0 : ℝ) L)
          (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) t :=
        (lintegral_indicator measurableSet_Ioo _).symm
    _ ≤ ∫⁻ t : ℝ, ⨆ n : ℕ, seq n t := lintegral_mono hsup
    _ = ⨆ n : ℕ, ∫⁻ t : ℝ, seq n t := lintegral_iSup hmeas hmono
    _ ≤ ENNReal.ofReal (2 * Real.sqrt L) := iSup_le hstep

/-- AM-GM bound for the double integral of $|y - x|^{-1}$ over disjoint intervals $[a, b]$ and
$[c, d]$ with $a \le b \le c \le d$. -/
theorem lintegral_inv_abs_sub_Icc_le {a b c d : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    ∫⁻ x in Set.Icc c d, ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt (b - a) * Real.sqrt (d - c)) := by
  have hIoo_ab : volume.restrict (Set.Icc a b) = volume.restrict (Set.Ioo a b) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  have hIoo_cd : volume.restrict (Set.Icc c d) = volume.restrict (Set.Ioo c d) :=
    Measure.restrict_congr_set Ioo_ae_eq_Icc.symm
  rw [hIoo_cd]
  simp_rw [hIoo_ab]
  have hpt : ∀ x ∈ Set.Ioo c d, ∀ y ∈ Set.Ioo a b,
      ENNReal.ofReal |y - x|⁻¹ ≤
        ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.sqrt (x - c))⁻¹ *
          ENNReal.ofReal (Real.sqrt (b - y))⁻¹ := by
    intro x hx y hy
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : 0 < x - c := sub_pos.mpr hx.1
    have h2 : 0 < b - y := sub_pos.mpr hy.2
    have hxy : 0 < x - y := by linarith [hx.1, hy.2]
    rw [abs_sub_comm, abs_of_pos hxy]
    have hamgm : 2 * Real.sqrt (x - c) * Real.sqrt (b - y) ≤ x - y := by
      have hsq : 0 ≤ (Real.sqrt (x - c) - Real.sqrt (b - y)) ^ 2 := sq_nonneg _
      have hmul : (Real.sqrt (x - c)) ^ 2 = x - c := Real.sq_sqrt h1.le
      have hmul2 : (Real.sqrt (b - y)) ^ 2 = b - y := Real.sq_sqrt h2.le
      nlinarith
    have hpos : 0 < 2 * Real.sqrt (x - c) * Real.sqrt (b - y) := by positivity
    calc (x - y)⁻¹ ≤ (2 * Real.sqrt (x - c) * Real.sqrt (b - y))⁻¹ :=
          (inv_le_inv₀ hxy hpos).mpr hamgm
      _ = 1 / 2 * (Real.sqrt (x - c))⁻¹ * (Real.sqrt (b - y))⁻¹ := by
          field_simp [(Real.sqrt_pos.mpr h1).ne', (Real.sqrt_pos.mpr h2).ne']
  have hint_y : ∫⁻ y in Set.Ioo a b, ENNReal.ofReal (Real.sqrt (b - y))⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt (b - a)) := by
    have hsh : ∫⁻ y in Set.Ioo a b, ENNReal.ofReal (Real.sqrt (b - y))⁻¹ =
        ∫⁻ t in Set.Ioo (0 : ℝ) (b - a), ENNReal.ofReal (Real.sqrt t)⁻¹ := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      have heq : (fun y : ℝ ↦ Set.indicator (Set.Ioo a b)
          (fun y ↦ ENNReal.ofReal (Real.sqrt (b - y))⁻¹) y) =
          fun y ↦ Set.indicator (Set.Ioo (0 : ℝ) (b - a))
            (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) (b - y) := by
        ext y; by_cases hy : y ∈ Set.Ioo a b
        · have hy' : b - y ∈ Set.Ioo (0 : ℝ) (b - a) := ⟨by linarith [hy.2], by linarith [hy.1]⟩
          rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy']
        · have hnot : b - y ∉ Set.Ioo (0 : ℝ) (b - a) :=
            fun h ↦ hy ⟨by linarith [h.2], by linarith [h.1]⟩
          rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hnot]
      rw [heq, lintegral_sub_left_eq_self _ b]
    rw [hsh]
    exact lintegral_inv_sqrt_Ioo_le (sub_nonneg.mpr hab)
  have hint_x : ∫⁻ x in Set.Ioo c d, ENNReal.ofReal (Real.sqrt (x - c))⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt (d - c)) := by
    have hsh : ∫⁻ x in Set.Ioo c d, ENNReal.ofReal (Real.sqrt (x - c))⁻¹ =
        ∫⁻ t in Set.Ioo (0 : ℝ) (d - c), ENNReal.ofReal (Real.sqrt t)⁻¹ := by
      rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
      have heq : (fun x : ℝ ↦ Set.indicator (Set.Ioo c d)
          (fun x ↦ ENNReal.ofReal (Real.sqrt (x - c))⁻¹) x) =
          fun x ↦ Set.indicator (Set.Ioo (0 : ℝ) (d - c))
            (fun t ↦ ENNReal.ofReal (Real.sqrt t)⁻¹) (x - c) := by
        ext x; by_cases hx : x ∈ Set.Ioo c d
        · have hx' : x - c ∈ Set.Ioo (0 : ℝ) (d - c) := ⟨by linarith [hx.1], by linarith [hx.2]⟩
          rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx']
        · have hnot : x - c ∉ Set.Ioo (0 : ℝ) (d - c) :=
            fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩
          rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hnot]
      rw [heq, lintegral_sub_right_eq_self _ c]
    rw [hsh]
    exact lintegral_inv_sqrt_Ioo_le (sub_nonneg.mpr hcd)
  calc ∫⁻ x in Set.Ioo c d, ∫⁻ y in Set.Ioo a b, ENNReal.ofReal |y - x|⁻¹
      ≤ ∫⁻ x in Set.Ioo c d, ∫⁻ y in Set.Ioo a b,
          (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.sqrt (x - c))⁻¹) *
            ENNReal.ofReal (Real.sqrt (b - y))⁻¹ :=
        setLIntegral_mono' measurableSet_Ioo fun x hx ↦
          setLIntegral_mono' measurableSet_Ioo fun y hy ↦ hpt x hx y hy
    _ = ∫⁻ x in Set.Ioo c d,
          (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.sqrt (x - c))⁻¹) *
            (∫⁻ y in Set.Ioo a b, ENNReal.ofReal (Real.sqrt (b - y))⁻¹) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun x _ ↦ ?_
        exact lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
    _ ≤ ∫⁻ x in Set.Ioo c d,
          (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (Real.sqrt (x - c))⁻¹) *
            ENNReal.ofReal (2 * Real.sqrt (b - a)) :=
        setLIntegral_mono' measurableSet_Ioo fun _ _ ↦ mul_le_mul_right hint_y _
    _ = ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.sqrt (b - a)) *
          ∫⁻ x in Set.Ioo c d, ENNReal.ofReal (Real.sqrt (x - c))⁻¹ := by
        have hrew : (fun x : ℝ ↦ (ENNReal.ofReal (1 / 2) *
            ENNReal.ofReal (Real.sqrt (x - c))⁻¹) * ENNReal.ofReal (2 * Real.sqrt (b - a))) =
            fun x ↦ (ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.sqrt (b - a))) *
              ENNReal.ofReal (Real.sqrt (x - c))⁻¹ := by ext x; ring
        rw [hrew, lintegral_const_mul' _ _
          (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    _ ≤ ENNReal.ofReal (1 / 2) * ENNReal.ofReal (2 * Real.sqrt (b - a)) *
          ENNReal.ofReal (2 * Real.sqrt (d - c)) :=
        mul_le_mul_right hint_x _
    _ = ENNReal.ofReal (2 * Real.sqrt (b - a) * Real.sqrt (d - c)) := by
        rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring

/-- Symmetric AM-GM bound for disjoint intervals with $c \le d \le a \le b$. -/
theorem lintegral_inv_abs_sub_Icc_le_left {a b c d : ℝ} (hcd : c ≤ d) (hda : d ≤ a) (hab : a ≤ b) :
    ∫⁻ x in Set.Icc c d, ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ ≤
      ENNReal.ofReal (2 * Real.sqrt (b - a) * Real.sqrt (d - c)) := by
  have hswap : ∫⁻ x in Set.Icc c d, ∫⁻ y in Set.Icc a b, ENNReal.ofReal |y - x|⁻¹ =
      ∫⁻ y in Set.Icc a b, ∫⁻ x in Set.Icc c d, ENNReal.ofReal |x - y|⁻¹ := by
    have hmeas : Measurable (fun p : ℝ × ℝ ↦ ENNReal.ofReal |p.2 - p.1|⁻¹) :=
      ENNReal.measurable_ofReal.comp ((continuous_snd.sub continuous_fst).abs.measurable.inv)
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    simp_rw [abs_sub_comm]
  rw [hswap]
  simpa [mul_comm, mul_assoc, mul_left_comm] using
    lintegral_inv_abs_sub_Icc_le hcd hda hab

/-- Elementary dyadic harmonic sum bound $\sum_{j=1}^{2^n - 1} j^{-1} \le n$. -/
theorem harmonic_dyadic_sum_le (n : ℕ) :
    ∑ j ∈ Finset.Ico (1 : ℕ) (2 ^ n), ((j : ℝ)⁻¹) ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hpow2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)
    rw [← Finset.sum_Ico_consecutive (f := fun j : ℕ ↦ ((j : ℝ)⁻¹)) hpow hpow2]
    have hblock : ∑ j ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), ((j : ℝ)⁻¹) ≤ 1 := by
      calc ∑ j ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), ((j : ℝ)⁻¹)
          ≤ ∑ _ ∈ Finset.Ico (2 ^ n : ℕ) (2 ^ (n + 1) : ℕ), (((2 ^ n : ℕ) : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            have hge : (2 ^ n : ℕ) ≤ j := (Finset.mem_Ico.mp hj).1
            have h2pos : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast pow_pos (by norm_num) n
            have hjpos : (0 : ℝ) < (j : ℝ) := lt_of_lt_of_le h2pos (by exact_mod_cast hge)
            exact (inv_le_inv₀ hjpos h2pos).mpr (by exact_mod_cast hge)
        _ = 1 := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
              show 2 ^ (n + 1) - 2 ^ n = 2 ^ n by rw [pow_succ]; omega]
            field_simp [(pow_pos (two_pos : (0 : ℝ) < 2) n).ne']
    push_cast
    linarith

/-- Finite Schur test for nonnegative matrices: if all row sums are at most $R$ and all column sums
are at most $C$, then
$(\sum_{i, j \in S} K_{i, j} |a_i| |b_j|)^2 \le (R \sum_i a_i^2)(C \sum_j b_j^2)$. -/
theorem schur_test_finset {α : Type*} (S : Finset α)
    (K : α → α → ℝ) (hK : ∀ i ∈ S, ∀ j ∈ S, 0 ≤ K i j)
    {R C : ℝ} (hR : ∀ i ∈ S, ∑ j ∈ S, K i j ≤ R) (hC : ∀ j ∈ S, ∑ i ∈ S, K i j ≤ C)
    (a b : α → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, K i j * |a i| * |b j|) ^ 2 ≤
      (R * ∑ i ∈ S, a i ^ 2) * (C * ∑ j ∈ S, b j ^ 2) := by
  have hrew : ∑ i ∈ S, ∑ j ∈ S, K i j * |a i| * |b j| =
      ∑ p ∈ S ×ˢ S, (Real.sqrt (K p.1 p.2) * |a p.1|) * (Real.sqrt (K p.1 p.2) * |b p.2|) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    calc K i j * |a i| * |b j|
        = (Real.sqrt (K i j) * Real.sqrt (K i j)) * |a i| * |b j| := by
          rw [Real.mul_self_sqrt (hK i hi j hj)]
      _ = (Real.sqrt (K i j) * |a i|) * (Real.sqrt (K i j) * |b j|) := by ring
  rw [hrew]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (S ×ˢ S)
    (fun p : α × α ↦ Real.sqrt (K p.1 p.2) * |a p.1|)
    (fun p : α × α ↦ Real.sqrt (K p.1 p.2) * |b p.2|)
  have h1 : ∑ p ∈ S ×ˢ S, (Real.sqrt (K p.1 p.2) * |a p.1|) ^ 2 ≤ R * ∑ i ∈ S, a i ^ 2 := by
    rw [Finset.sum_product]
    calc ∑ i ∈ S, ∑ j ∈ S, (Real.sqrt (K i j) * |a i|) ^ 2
        = ∑ i ∈ S, (∑ j ∈ S, K i j) * a i ^ 2 := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hK i hi j hj), sq_abs]
      _ ≤ ∑ i ∈ S, R * a i ^ 2 :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_right (hR i hi) (sq_nonneg _)
      _ = R * ∑ i ∈ S, a i ^ 2 := (Finset.mul_sum S _ R).symm
  have h2 : ∑ p ∈ S ×ˢ S, (Real.sqrt (K p.1 p.2) * |b p.2|) ^ 2 ≤ C * ∑ j ∈ S, b j ^ 2 := by
    rw [Finset.sum_product_right]
    calc ∑ j ∈ S, ∑ i ∈ S, (Real.sqrt (K i j) * |b j|) ^ 2
        = ∑ j ∈ S, (∑ i ∈ S, K i j) * b j ^ 2 := by
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          rw [mul_pow, Real.sq_sqrt (hK i hi j hj), sq_abs]
      _ ≤ ∑ j ∈ S, C * b j ^ 2 :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (hC j hj) (sq_nonneg _)
      _ = C * ∑ j ∈ S, b j ^ 2 := (Finset.mul_sum S _ C).symm
  have hnn1 : 0 ≤ ∑ p ∈ S ×ˢ S, (Real.sqrt (K p.1 p.2) * |a p.1|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnn2 : 0 ≤ ∑ p ∈ S ×ˢ S, (Real.sqrt (K p.1 p.2) * |b p.2|) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact hcs.trans (mul_le_mul h1 h2 hnn2 (hnn1.trans h1))

end Complex
