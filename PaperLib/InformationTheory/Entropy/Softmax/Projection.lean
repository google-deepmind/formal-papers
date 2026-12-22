/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Entropy.Softmax.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.InformationTheory.KullbackLeibler.KLFun
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity

/-!
# KL Information Projections, Bregman–Pythagorean Identity, and Temperature Limits

Kullback–Leibler zero characterization and strict positivity, exact Bregman–Pythagorean
identity on iso-entropy slices, existence and uniqueness of the iso-entropy KL information
projection for full-support and support-restricted distributions, and high-temperature
($\beta \downarrow 0$ and $\beta \to 0$) and low-temperature ($\beta \to \infty$) asymptotic
limits.

## Main results

* KL divergence zero characterization, strict positivity, and continuity:
  `PaperLib.InformationTheory.discreteKLDiv_comp_equiv`,
  `PaperLib.InformationTheory.continuous_finiteShannonEntropy`,
  `PaperLib.InformationTheory.continuous_discreteKLDiv_left`,
  `PaperLib.InformationTheory.discreteKLDiv_eq_zero_iff`,
  `PaperLib.InformationTheory.discreteKLDiv_pos_of_ne`.
* Exact Bregman–Pythagorean identity on iso-entropy slices:
  `PaperLib.InformationTheory.finiteShannonEntropy_uniform`,
  `PaperLib.InformationTheory.bregman_pythagorean_temperedProb`,
  `PaperLib.InformationTheory.bregman_pythagorean_isoEntropy`.
* High- and low-temperature limits:
  `PaperLib.InformationTheory.continuous_temperedSoftmax`,
  `PaperLib.InformationTheory.continuous_temperedProb_of_pos`,
  `PaperLib.InformationTheory.tendsto_temperedProb_nhdsGT_zero`,
  `PaperLib.InformationTheory.tendsto_temperedSoftmax_zero`,
  `PaperLib.InformationTheory.tendsto_temperedProb_atTop`,
  `PaperLib.InformationTheory.tendsto_temperedProb_atTop_uniqueMode`,
  `PaperLib.InformationTheory.tendsto_temperedSoftmax_atTop`,
  `PaperLib.InformationTheory.tendsto_temperedSoftmax_atTop_uniqueMode`,
  `PaperLib.InformationTheory.tendsto_finiteShannonEntropy_temperedProb_atTop`.
* Existence and uniqueness of iso-entropy KL information projections:
  `PaperLib.InformationTheory.existsUnique_temperedProb_entropy_eq`,
  `PaperLib.InformationTheory.pos_of_temperedProb_entropy_eq_lt`,
  `PaperLib.InformationTheory.discreteKLDiv_temperedProb_le_of_entropy_eq`,
  `PaperLib.InformationTheory.discreteKLDiv_temperedProb_lt_of_entropy_eq`,
  `PaperLib.InformationTheory.existsUnique_kl_isoEntropy_projection`,
  `PaperLib.InformationTheory.existsUnique_temperedProb_entropy_eq_of_support`,
  `PaperLib.InformationTheory.existsUnique_kl_isoEntropy_projection_of_support`.

## References

* I. Csiszár, *I-divergence geometry of probability distributions and minimization problems*,
  Annals of Probability **3** (1975), 146–158 (DOI `10.1214/aop/1176996454`).
* I. Csiszár and J. Körner, *Information Theory: Coding Theorems for Discrete Memoryless Systems*,
  2nd ed., Cambridge University Press, 2011 (ISBN `978-0-521-19681-9`).
* S. Amari, *Information Geometry and Its Applications*, Springer, Tokyo, 2016
  (DOI `10.1007/978-4-431-55978-8`).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006 (DOI `10.1002/047174882x`).
* Pierre-Alexandre Mattei, Bruno Loureiro, *The Well-Tempered Classifier: Some Elementary
  Properties of Temperature Scaling*, arXiv:2602.14862 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators Topology
open Filter Finset ProbabilityTheory Set

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### 1. KL Divergence Zero Characterization, Strict Positivity, and Continuity -/

section KLZeroAndContinuity

variable {X Y : Type*}

/-- Bijection invariance of `InformationTheory.discreteKLDiv`. -/
theorem discreteKLDiv_comp_equiv [Fintype X] [Fintype Y] (e : X ≃ Y) (p q : Y → ℝ) :
    discreteKLDiv (p ∘ e) (q ∘ e) = discreteKLDiv p q := by
  rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum]
  exact Equiv.sum_comp e fun y ↦ p y * Real.log (p y / q y)

/-- Discrete Shannon entropy `finiteShannonEntropy` is continuous on `Y → ℝ`. -/
@[fun_prop]
theorem continuous_finiteShannonEntropy [Fintype Y] :
    Continuous (fun q : Y → ℝ ↦ finiteShannonEntropy q) := by
  simp_rw [finiteShannonEntropy_def]
  exact continuous_neg.comp (continuous_finsetSum Finset.univ fun y _ ↦
    Real.continuous_mul_log.comp (continuous_apply y))

/-- For a strictly nonzero reference vector `p`, `q ↦ discreteKLDiv q p` is continuous on
`Y → ℝ`. -/
theorem continuous_discreteKLDiv_left [Fintype Y] {p : Y → ℝ} (hp : ∀ y, p y ≠ 0) :
    Continuous (fun q : Y → ℝ ↦ discreteKLDiv q p) := by
  have hterm : ∀ y : Y, Continuous (fun u : ℝ ↦ u * Real.log (u / p y)) := fun y ↦ by
    have heq : (fun u : ℝ ↦ u * Real.log (u / p y)) =
        fun u : ℝ ↦ u * Real.log u - u * Real.log (p y) := by
      ext u
      by_cases hu : u = 0
      · simp [hu]
      · rw [Real.log_div hu (hp y)]; ring
    rw [heq]
    exact Real.continuous_mul_log.sub (continuous_id.mul continuous_const)
  simp_rw [discreteKLDiv_eq_sum]
  exact continuous_finsetSum Finset.univ fun y _ ↦ (hterm y).comp (continuous_apply y)

/-- **Zero characterization of discrete KL divergence**: for finite probability distributions `p`
and `q` with `supp(p) ⊆ supp(q)`, `discreteKLDiv p q = 0 ↔ p = q`. -/
theorem discreteKLDiv_eq_zero_iff [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, q y = 0 → p y = 0) :
    discreteKLDiv p q = 0 ↔ p = q := by
  refine ⟨fun hkl ↦ ?_, fun heq ↦ by rw [heq, discreteKLDiv_self]⟩
  classical
  let term : Y → ℝ := fun y ↦ if q y = 0 then 0 else q y * klFun (p y / q y)
  have hterm_eq : ∀ y : Y, term y = p y * Real.log (p y / q y) - p y + q y := fun y ↦ by
    dsimp only [term]
    by_cases hqy : q y = 0
    · simp [hqy, hsupp y hqy]
    · simp only [hqy, ↓reduceIte, klFun_apply]
      field_simp [hqy]
      ring
  have hterm_nn : ∀ y ∈ (Finset.univ : Finset Y), 0 ≤ term y := fun y _ ↦ by
    dsimp only [term]
    by_cases hqy : q y = 0
    · simp [hqy]
    · simp only [hqy, ↓reduceIte]
      exact mul_nonneg (hq.nonneg y) (klFun_nonneg (div_nonneg (hp.nonneg y) (hq.nonneg y)))
  have hsum_zero : ∑ y : Y, term y = 0 := by
    have hsum_eq : ∑ y : Y, term y =
        (∑ y : Y, p y * Real.log (p y / q y)) - (∑ y : Y, p y) + ∑ y : Y, q y := by
      simp_rw [hterm_eq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hsum_eq, ← discreteKLDiv_eq_sum, hkl, hp.sum_eq_one, hq.sum_eq_one]
    ring
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
  ext y
  by_cases hqy : q y = 0
  · rw [hqy, hsupp y hqy]
  · have hy0 := hall y (Finset.mem_univ y)
    dsimp only [term] at hy0
    simp only [↓reduceIte, mul_eq_zero, hqy, false_or] at hy0
    exact (div_eq_one_iff_eq hqy).mp
      ((klFun_eq_zero_iff (div_nonneg (hp.nonneg y) (hq.nonneg y))).mp hy0)

/-- **Strict positivity of discrete KL divergence**: for distinct finite probability distributions
`p ≠ q` with `supp(p) ⊆ supp(q)`, `0 < discreteKLDiv p q`. -/
theorem discreteKLDiv_pos_of_ne [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, q y = 0 → p y = 0)
    (hne : p ≠ q) : 0 < discreteKLDiv p q :=
  lt_of_le_of_ne (discreteKLDiv_nonneg hp.nonneg hq.nonneg hp.sum_eq_one hq.sum_eq_one hsupp)
    (Ne.symm (mt (discreteKLDiv_eq_zero_iff hp hq hsupp).mp hne))

end KLZeroAndContinuity

/-! ### 2. Exact Bregman–Pythagorean Identity on Iso-Entropy Slices -/

section BregmanPythagorean

variable {Y : Type*}

/-- Discrete Shannon entropy of the uniform distribution on a nonempty finite type `Y` equals
`Real.log (Fintype.card Y)`. -/
theorem finiteShannonEntropy_uniform (Y : Type*) [Fintype Y] [Nonempty Y] :
    finiteShannonEntropy (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) = Real.log (Fintype.card Y) := by
  have hprob : IsProbDist (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) := by
    refine isProbDist_iff.mpr ⟨fun _ ↦ by positivity, ?_⟩
    simp
  exact (finiteShannonEntropy_eq_log_card_iff hprob).mpr fun _ ↦ rfl

private lemma discreteKLDiv_eq_neg_entropy_sub [Fintype Y] {q p : Y → ℝ}
    (hsupp : ∀ y, p y = 0 → q y = 0) :
    discreteKLDiv q p = -finiteShannonEntropy q - ∑ y : Y, q y * Real.log (p y) := by
  rw [discreteKLDiv_eq_sum, finiteShannonEntropy_def, neg_neg, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hpy : p y = 0
  · simp [hpy, hsupp y hpy]
  · by_cases hqy : q y = 0
    · simp [hqy]
    · rw [Real.log_div hqy hpy]; ring

private lemma sum_mul_log_temperedProb [Fintype Y] {p v : Y → ℝ}
    (hp : IsProbDist p) (β : ℝ)
    (hv_sum : ∑ y : Y, v y = 1) (hv_supp : ∀ y, p y = 0 → v y = 0) :
    ∑ y : Y, v y * Real.log (temperedProb β p y) =
      β * (∑ y : Y, v y * Real.log (p y)) - Real.log (∑ y' : Y, p y' ^ β) := by
  set Z : ℝ := ∑ y' : Y, p y' ^ β
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hZ_pos : 0 < Z := lt_of_lt_of_le (Real.rpow_pos_of_pos hy₀ β)
    (Finset.single_le_sum (fun y' _ ↦ Real.rpow_nonneg (hp.nonneg y') β) (Finset.mem_univ y₀))
  have hterm : ∀ y : Y, v y * Real.log (temperedProb β p y) =
      β * (v y * Real.log (p y)) - v y * Real.log Z := fun y ↦ by
    by_cases hpy : p y = 0
    · simp [hv_supp y hpy]
    · have hpy_pos : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm hpy)
      rw [temperedProb_apply, Real.log_div (Real.rpow_pos_of_pos hpy_pos β).ne' hZ_pos.ne',
        Real.log_rpow hpy_pos]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv_sum, one_mul]

/-- **Exact Bregman–Pythagorean identity**: for finite probability distributions `p, q` with
`supp(q) ⊆ supp(p)` and any inverse temperature `β : ℝ`,
`β * (D(q ‖ p) - D(p_β ‖ p)) = D(q ‖ p_β) + (β - 1) * (H(p_β) - H(q))`. -/
theorem bregman_pythagorean_temperedProb [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, p y = 0 → q y = 0) (β : ℝ) :
    β * (discreteKLDiv q p - discreteKLDiv (temperedProb β p) p) =
      discreteKLDiv q (temperedProb β p) +
        (β - 1) * (finiteShannonEntropy (temperedProb β p) - finiteShannonEntropy q) := by
  by_cases hβ : β = 0
  · subst hβ
    have hneY : Nonempty Y := hp.nonempty
    have hcard_pos : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
    have hsupp_u : ∀ y : Y, (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) y = 0 → q y = 0 :=
      fun y hy ↦ absurd hy (inv_ne_zero hcard_pos.ne')
    have hkl : discreteKLDiv q (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) =
        -finiteShannonEntropy q + Real.log (Fintype.card Y) := by
      rw [discreteKLDiv_eq_neg_entropy_sub hsupp_u]
      simp [Real.log_inv, ← Finset.sum_mul, hq.sum_eq_one]
    rw [temperedProb_zero, finiteShannonEntropy_uniform, hkl]
    ring
  · set r : Y → ℝ := temperedProb β p
    have hr : IsProbDist r := isProbDist_temperedProb β hp.nonneg hp.exists_pos
    have hsupp_r : ∀ y, p y = 0 → r y = 0 := fun y hpy ↦ by
      simp [r, temperedProb_apply, hpy, Real.zero_rpow hβ]
    have hsupp_qr : ∀ y, r y = 0 → q y = 0 := fun y hry ↦ by
      by_contra hqy
      have hpy : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm fun h0 ↦ hqy (hsupp y h0))
      exact (temperedProb_pos_of_pos β hp.nonneg hpy).ne' hry
    have hqp := discreteKLDiv_eq_neg_entropy_sub hsupp
    have hrp := discreteKLDiv_eq_neg_entropy_sub hsupp_r
    have hqr := discreteKLDiv_eq_neg_entropy_sub hsupp_qr
    have hvr := sum_mul_log_temperedProb hp β hr.sum_eq_one hsupp_r
    have hvq := sum_mul_log_temperedProb hp β hq.sum_eq_one hsupp
    have hent_r : ∑ y : Y, r y * Real.log (r y) = -finiteShannonEntropy r := by
      rw [finiteShannonEntropy_def, neg_neg]
    rw [hent_r] at hvr
    linear_combination β * hqp - β * hrp - hqr - hvr + hvq

/-- **Iso-entropy Bregman–Pythagorean identity**: when `H(q) = H(p_β)` and `supp(q) ⊆ supp(p)`,
`β * (D(q ‖ p) - D(p_β ‖ p)) = D(q ‖ p_β)`. -/
theorem bregman_pythagorean_isoEntropy [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, p y = 0 → q y = 0) (β : ℝ)
    (hent : finiteShannonEntropy q = finiteShannonEntropy (temperedProb β p)) :
    β * (discreteKLDiv q p - discreteKLDiv (temperedProb β p) p) =
      discreteKLDiv q (temperedProb β p) := by
  rw [bregman_pythagorean_temperedProb hp hq hsupp β, hent, sub_self, mul_zero, add_zero]

end BregmanPythagorean

/-! ### 3. High- and Low-Temperature Limits -/

section TemperatureLimits

variable {Y : Type*}

/-- Each coordinate `β ↦ temperedSoftmax β z y` is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_temperedSoftmax [Fintype Y] (z : Y → ℝ) (y : Y) :
    Continuous (fun β ↦ temperedSoftmax β z y) := by
  have hneY : Nonempty Y := ⟨y⟩
  simp_rw [temperedSoftmax_apply]
  refine Continuous.div (Real.continuous_exp.comp (continuous_id.mul continuous_const))
    (continuous_finsetSum Finset.univ fun y' _ ↦
      Real.continuous_exp.comp (continuous_id.mul continuous_const))
    fun β ↦ by rw [← partitionFun_apply]; exact (partitionFun_pos β z).ne'

/-- When `p` has full support `∀ y, 0 < p y`, each coordinate `β ↦ temperedProb β p y` is
continuous on `ℝ`. -/
theorem continuous_temperedProb_of_pos [Fintype Y] {p : Y → ℝ} (hp : ∀ y, 0 < p y) (y : Y) :
    Continuous (fun β ↦ temperedProb β p y) := by
  have heq : (fun β ↦ temperedProb β p y) =
      fun β ↦ temperedSoftmax β (fun y' ↦ Real.log (p y')) y :=
    funext fun β ↦ congrFun (temperedProb_eq_temperedSoftmax_log β hp) y
  rw [heq]
  exact continuous_temperedSoftmax _ y

/-- **High-temperature limit for power-tempered distributions**: as `β → 0⁺`, `temperedProb β p y`
converges to the support-uniform weight `|supp(p)|⁻¹` on `supp(p)` and `0` outside `supp(p)`. -/
theorem tendsto_temperedProb_nhdsGT_zero [Fintype Y] {p : Y → ℝ} (hp : IsProbDist p) (y : Y) :
    Filter.Tendsto (fun β ↦ temperedProb β p y) (𝓝[>] 0)
      (𝓝 (if 0 < p y then ((Finset.univ.filter fun y' ↦ 0 < p y').card : ℝ)⁻¹ else 0)) := by
  classical
  let suppP : Finset Y := Finset.univ.filter fun y' ↦ 0 < p y'
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hcard_pos : 0 < suppP.card :=
    Finset.card_pos.mpr ⟨y₀, Finset.mem_filter.mpr ⟨Finset.mem_univ y₀, hy₀⟩⟩
  have hcard_ne : (suppP.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have hterm : ∀ y' : Y, Filter.Tendsto (fun β : ℝ ↦ p y' ^ β) (𝓝[>] 0)
      (𝓝 (if 0 < p y' then (1 : ℝ) else 0)) := fun y' ↦ by
    by_cases hy' : 0 < p y'
    · have hcont : ContinuousAt (fun β : ℝ ↦ p y' ^ β) (0 : ℝ) :=
        Real.continuousAt_const_rpow hy'.ne'
      simpa [hy'] using hcont.continuousWithinAt.tendsto
    · have hp0 : p y' = 0 := le_antisymm (not_lt.mp hy') (hp.nonneg y')
      simp only [hy', ↓reduceIte]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with β hβ
      rw [Set.mem_Ioi] at hβ
      rw [hp0, Real.zero_rpow hβ.ne']
  have hden : Filter.Tendsto (fun β : ℝ ↦ ∑ y' : Y, p y' ^ β) (𝓝[>] 0)
      (𝓝 (suppP.card : ℝ)) := by
    have hsum := tendsto_finsetSum Finset.univ fun y' _ ↦ hterm y'
    simpa [suppP] using hsum
  simp_rw [temperedProb_apply]
  have hlim_eq : (if 0 < p y then ((Finset.univ.filter fun y' ↦ 0 < p y').card : ℝ)⁻¹ else 0) =
      (if 0 < p y then (1 : ℝ) else 0) / (suppP.card : ℝ) := by
    have hfilt : (Finset.univ.filter fun y' ↦ 0 < p y') = suppP :=
      Finset.filter_congr_decidable _ _ _
    rw [hfilt]
    split_ifs <;> simp [one_div]
  rw [hlim_eq]
  exact (hterm y).div hden hcard_ne

/-- **High-temperature limit for tempered softmax**: as `β → 0`, `temperedSoftmax β z y`
converges to the uniform weight `|Y|⁻¹`. -/
theorem tendsto_temperedSoftmax_zero [Fintype Y] (z : Y → ℝ) (y : Y) :
    Filter.Tendsto (fun β ↦ temperedSoftmax β z y) (𝓝 0) (𝓝 ((Fintype.card Y : ℝ)⁻¹)) := by
  have h := (continuous_temperedSoftmax z y).continuousAt (x := 0)
  simpa only [temperedSoftmax_zero] using h.tendsto

/-- **Low-temperature concentration for power-tempered distributions**: as `β → ∞`,
`temperedProb β p y` converges to `|M(p)|⁻¹` on the modal set `M(p) = argmax p` and `0`
elsewhere. -/
theorem tendsto_temperedProb_atTop [Fintype Y] [DecidableEq Y] [Nonempty Y] {p : Y → ℝ}
    (hp : IsProbDist p) (y : Y) :
    Filter.Tendsto (fun β ↦ temperedProb β p y) Filter.atTop
      (𝓝 (if y ∈ Finset.univ.filter (fun y' ↦
          p y' = Finset.univ.sup' Finset.univ_nonempty p) then
        ((Finset.univ.filter (fun y' ↦
          p y' = Finset.univ.sup' Finset.univ_nonempty p)).card : ℝ)⁻¹ else 0)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  let argmaxP : Finset Y := Finset.univ.filter fun y' ↦ p y' = M
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hM_pos : 0 < M := lt_of_lt_of_le hy₀ (Finset.le_sup' p (Finset.mem_univ y₀))
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hcard_pos : 0 < argmaxP.card :=
    Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hy₁.symm⟩⟩
  have hcard_ne : (argmaxP.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have heq : ∀ β : ℝ, temperedProb β p y =
      (p y / M) ^ β / ∑ y' : Y, (p y' / M) ^ β := fun β ↦ by
    have hMβ : M ^ β ≠ 0 := (Real.rpow_pos_of_pos hM_pos β).ne'
    rw [temperedProb_apply, ← div_div_div_cancel_right₀ hMβ (p y ^ β), Finset.sum_div]
    simp_rw [← Real.div_rpow (hp.nonneg _) hM_pos.le β]
  simp_rw [heq]
  have hterm : ∀ y' : Y, Filter.Tendsto (fun β : ℝ ↦ (p y' / M) ^ β) Filter.atTop
      (𝓝 (if y' ∈ argmaxP then (1 : ℝ) else 0)) := fun y' ↦ by
    by_cases hy' : y' ∈ argmaxP
    · have h1 : p y' / M = 1 := by
        rw [(Finset.mem_filter.mp hy').2, div_self hM_pos.ne']
      simp [hy', h1]
    · have hne : p y' ≠ M := fun h ↦ hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ y', h⟩)
      have hlt : p y' < M := lt_of_le_of_ne (Finset.le_sup' p (Finset.mem_univ y')) hne
      have hdiv_lt : p y' / M < 1 := (div_lt_one hM_pos).mpr hlt
      have hdiv_nn : 0 ≤ p y' / M := div_nonneg (hp.nonneg y') hM_pos.le
      have hneg1 : -1 < p y' / M := by linarith
      simp only [hy', ↓reduceIte]
      exact tendsto_rpow_atTop_of_base_lt_one (p y' / M) hneg1 hdiv_lt
  have hden : Filter.Tendsto (fun β : ℝ ↦ ∑ y' : Y, (p y' / M) ^ β) Filter.atTop
      (𝓝 (argmaxP.card : ℝ)) := by
    have hsum := tendsto_finsetSum Finset.univ fun y' _ ↦ hterm y'
    simpa [argmaxP] using hsum
  have hlim_eq : (if y ∈ Finset.univ.filter (fun y' ↦
        p y' = Finset.univ.sup' Finset.univ_nonempty p) then
      ((Finset.univ.filter (fun y' ↦
        p y' = Finset.univ.sup' Finset.univ_nonempty p)).card : ℝ)⁻¹ else 0) =
      (if y ∈ argmaxP then (1 : ℝ) else 0) / (argmaxP.card : ℝ) := by
    have hfilt : (Finset.univ.filter fun y' ↦
        p y' = Finset.univ.sup' Finset.univ_nonempty p) = argmaxP :=
      Finset.filter_congr_decidable _ _ _
    rw [hfilt]
    split_ifs <;> simp [one_div]
  rw [hlim_eq]
  exact (hterm y).div hden hcard_ne

/-- **Low-temperature concentration for unique-mode distributions**: when `argmax p = {y₀}`,
`temperedProb β p y` converges to `1` at `y = y₀` and `0` elsewhere as `β → ∞`. -/
theorem tendsto_temperedProb_atTop_uniqueMode [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {p : Y → ℝ} (hp : IsProbDist p) (y₀ : Y)
    (hmax : (Finset.univ.filter fun y' ↦
      p y' = Finset.univ.sup' Finset.univ_nonempty p) = {y₀}) (y : Y) :
    Filter.Tendsto (fun β ↦ temperedProb β p y) Filter.atTop
      (𝓝 (if y = y₀ then (1 : ℝ) else 0)) := by
  have h := tendsto_temperedProb_atTop hp y
  rw [hmax] at h
  simpa using h

/-- **Low-temperature concentration for tempered softmax**: as `β → ∞`, `temperedSoftmax β z y`
converges to `|M(z)|⁻¹` on the maximizer set `M(z) = argmax z` and `0` elsewhere. -/
theorem tendsto_temperedSoftmax_atTop [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (z : Y → ℝ) (y : Y) :
    Filter.Tendsto (fun β ↦ temperedSoftmax β z y) Filter.atTop
      (𝓝 (if y ∈ Finset.univ.filter (fun y' ↦
          z y' = Finset.univ.sup' Finset.univ_nonempty z) then
        ((Finset.univ.filter (fun y' ↦
          z y' = Finset.univ.sup' Finset.univ_nonempty z)).card : ℝ)⁻¹ else 0)) := by
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty z
  let argmaxZ : Finset Y := Finset.univ.filter fun y' ↦ z y' = M
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty z
  have hcard_pos : 0 < argmaxZ.card :=
    Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hy₁.symm⟩⟩
  have hcard_ne : (argmaxZ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have heq : ∀ β : ℝ, temperedSoftmax β z y =
      Real.exp ((z y - M) * β) / ∑ y' : Y, Real.exp ((z y' - M) * β) := fun β ↦ by
    have hshift := congrFun (temperedSoftmax_add_const β z (-M)) y
    rw [← hshift, temperedSoftmax_apply]
    simp_rw [← sub_eq_add_neg, mul_comm β _]
  simp_rw [heq]
  have hterm : ∀ y' : Y, Filter.Tendsto (fun β ↦ Real.exp ((z y' - M) * β)) Filter.atTop
      (𝓝 (if y' ∈ argmaxZ then (1 : ℝ) else 0)) := fun y' ↦ by
    by_cases hy' : y' ∈ argmaxZ
    · have h0 : z y' - M = 0 := sub_eq_zero.mpr (Finset.mem_filter.mp hy').2
      simp [hy', h0]
    · have hne : z y' ≠ M := fun h ↦ hy' (Finset.mem_filter.mpr ⟨Finset.mem_univ y', h⟩)
      have hlt : z y' < M := lt_of_le_of_ne (Finset.le_sup' z (Finset.mem_univ y')) hne
      simp only [hy', ↓reduceIte]
      exact Real.tendsto_exp_atBot.comp
        ((tendsto_const_mul_atBot_of_neg (sub_neg.mpr hlt)).mpr tendsto_id)
  have hden : Filter.Tendsto (fun β ↦ ∑ y' : Y, Real.exp ((z y' - M) * β)) Filter.atTop
      (𝓝 (argmaxZ.card : ℝ)) := by
    have hsum := tendsto_finsetSum Finset.univ fun y' _ ↦ hterm y'
    simpa [argmaxZ] using hsum
  have hlim_eq : (if y ∈ Finset.univ.filter (fun y' ↦
        z y' = Finset.univ.sup' Finset.univ_nonempty z) then
      ((Finset.univ.filter (fun y' ↦
        z y' = Finset.univ.sup' Finset.univ_nonempty z)).card : ℝ)⁻¹ else 0) =
      (if y ∈ argmaxZ then (1 : ℝ) else 0) / (argmaxZ.card : ℝ) := by
    have hfilt : (Finset.univ.filter fun y' ↦
        z y' = Finset.univ.sup' Finset.univ_nonempty z) = argmaxZ :=
      Finset.filter_congr_decidable _ _ _
    rw [hfilt]
    split_ifs <;> simp [one_div]
  rw [hlim_eq]
  exact (hterm y).div hden hcard_ne

/-- **Low-temperature concentration for unique-maximizer softmax**: when `argmax z = {y₀}`,
`temperedSoftmax β z y` converges to `1` at `y = y₀` and `0` elsewhere as `β → ∞`. -/
theorem tendsto_temperedSoftmax_atTop_uniqueMode [Fintype Y] [DecidableEq Y] [Nonempty Y]
    (z : Y → ℝ) (y₀ : Y)
    (hmax : (Finset.univ.filter fun y' ↦
      z y' = Finset.univ.sup' Finset.univ_nonempty z) = {y₀}) (y : Y) :
    Filter.Tendsto (fun β ↦ temperedSoftmax β z y) Filter.atTop
      (𝓝 (if y = y₀ then (1 : ℝ) else 0)) := by
  have h := tendsto_temperedSoftmax_atTop z y
  rw [hmax] at h
  simpa using h

/-- **Low-temperature Shannon entropy limit**: as `β → ∞`, `finiteShannonEntropy (temperedProb β p)`
converges to `Real.log |argmax p|`. -/
theorem tendsto_finiteShannonEntropy_temperedProb_atTop [Fintype Y] [Nonempty Y] {p : Y → ℝ}
    (hp : IsProbDist p) :
    Filter.Tendsto (fun β ↦ finiteShannonEntropy (temperedProb β p)) Filter.atTop
      (𝓝 (Real.log (Finset.univ.filter fun y' ↦
        p y' = Finset.univ.sup' Finset.univ_nonempty p).card)) := by
  classical
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  let argmaxP : Finset Y := Finset.univ.filter fun y' ↦ p y' = M
  let uMax : Y → ℝ := fun y ↦ if y ∈ argmaxP then (argmaxP.card : ℝ)⁻¹ else 0
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hcard_pos : 0 < argmaxP.card :=
    Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hy₁.symm⟩⟩
  have hcard_ne : (argmaxP.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  have huMax_ent : finiteShannonEntropy uMax = Real.log (argmaxP.card) := by
    rw [finiteShannonEntropy_def]
    have hterm : ∀ y : Y, uMax y * Real.log (uMax y) =
        if y ∈ argmaxP then (argmaxP.card : ℝ)⁻¹ * (-Real.log (argmaxP.card)) else 0 :=
      fun y ↦ by
        dsimp only [uMax]
        split_ifs with hy
        · rw [Real.log_inv]
        · simp
    simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, neg_neg]
  have hpi : Filter.Tendsto (fun β ↦ temperedProb β p) Filter.atTop (𝓝 uMax) :=
    tendsto_pi_nhds.mpr fun y ↦ tendsto_temperedProb_atTop hp y
  rw [← huMax_ent]
  exact continuous_finiteShannonEntropy.continuousAt.tendsto.comp hpi

end TemperatureLimits

/-! ### 4. Uniqueness of the Iso-Entropy KL Information Projection -/

section KLProjection

variable {Y : Type*}

private lemma existsUnique_temperedProb_entropy_eq_of_pos [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p) (hp_pos : ∀ y, 0 < p y) (hne : ∃ y₁ y₂ : Y, p y₁ ≠ p y₂)
    {h₀ : ℝ}
    (hh : h₀ ∈ Set.Ioc
      (Real.log (Finset.univ.filter fun y ↦
        p y = Finset.univ.sup' (@Finset.univ_nonempty Y _ hp.nonempty) p).card)
      (Real.log (Fintype.card Y))) :
    ∃! β : ℝ, 0 ≤ β ∧ finiteShannonEntropy (temperedProb β p) = h₀ := by
  have hneY : Nonempty Y := hp.nonempty
  let z : Y → ℝ := fun y ↦ Real.log (p y)
  have hz : ∃ y₁ y₂ : Y, z y₁ ≠ z y₂ := by
    obtain ⟨y₁, y₂, hy⟩ := hne
    exact ⟨y₁, y₂, fun hlog ↦ hy (Real.log_injOn_pos (hp_pos y₁) (hp_pos y₂) hlog)⟩
  let f : ℝ → ℝ := fun β ↦ finiteShannonEntropy (temperedProb β p)
  have hf_eq : f = fun β ↦ finiteShannonEntropy (temperedSoftmax β z) :=
    funext fun β ↦ by dsimp only [f]; rw [temperedProb_eq_temperedSoftmax_log β hp_pos]
  have hf_anti : StrictAntiOn f (Set.Ici 0) := by
    rw [hf_eq]
    exact strictAntiOn_finiteShannonEntropy_temperedSoftmax hz
  have hf_cont : Continuous f :=
    continuous_finiteShannonEntropy.comp
      (continuous_pi fun y ↦ continuous_temperedProb_of_pos hp_pos y)
  have hf0 : f 0 = Real.log (Fintype.card Y) := by
    dsimp only [f]
    rw [temperedProb_zero, finiteShannonEntropy_uniform]
  have hf_top := tendsto_finiteShannonEntropy_temperedProb_atTop hp
  obtain ⟨β₀, hβ₀_nn, hβ₀_eq⟩ : ∃ β : ℝ, 0 ≤ β ∧ f β = h₀ := by
    rcases eq_or_lt_of_le hh.2 with heq | _
    · exact ⟨0, le_rfl, hf0.trans heq.symm⟩
    · obtain ⟨B₀, hB₀⟩ := Filter.eventually_atTop.mp (hf_top.eventually (gt_mem_nhds hh.1))
      set B : ℝ := max B₀ 1
      have hB_nonneg : (0 : ℝ) ≤ B := le_trans zero_le_one (le_max_right B₀ 1)
      have hB_le : f B ≤ h₀ := (hB₀ B (le_max_left B₀ 1)).le
      have h0_ge : h₀ ≤ f 0 := hh.2.trans_eq hf0.symm
      obtain ⟨β, hβ_mem, hβ_eq⟩ :=
        intermediate_value_Icc' hB_nonneg hf_cont.continuousOn ⟨hB_le, h0_ge⟩
      exact ⟨β, hβ_mem.1, hβ_eq⟩
  exact ⟨β₀, ⟨hβ₀_nn, hβ₀_eq⟩, fun β₁ ⟨hβ₁, h₁⟩ ↦ hf_anti.injOn hβ₁ hβ₀_nn (h₁.trans hβ₀_eq.symm)⟩

private lemma argmax_card_eq_one_of_uniqueMode [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p) (hmode : ∃! y₀ : Y, ∀ y, p y ≤ p y₀) :
    (Finset.univ.filter fun y ↦
      p y = Finset.univ.sup' (@Finset.univ_nonempty Y _ hp.nonempty) p).card = 1 ∧
      ∃ y₀ : Y, ∀ y, p y ≤ p y₀ ∧ (p y = p y₀ → y = y₀) := by
  classical
  have hneY : Nonempty Y := hp.nonempty
  obtain ⟨y₀, hy₀_le, hy₀_uniq⟩ := hmode
  have hsup : Finset.univ.sup' Finset.univ_nonempty p = p y₀ :=
    le_antisymm (Finset.sup'_le _ _ fun y _ ↦ hy₀_le y)
      (Finset.le_sup' p (Finset.mem_univ y₀))
  have hfilt : (Finset.univ.filter fun y ↦
      p y = Finset.univ.sup' Finset.univ_nonempty p) = {y₀} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsup, Finset.mem_singleton]
    exact ⟨fun hy ↦ hy₀_uniq y fun y' ↦ hy ▸ hy₀_le y', fun hy ↦ hy ▸ rfl⟩
  refine ⟨by rw [hfilt, Finset.card_singleton], y₀, fun y ↦ ⟨hy₀_le y, fun hy ↦
    hy₀_uniq y fun y' ↦ hy ▸ hy₀_le y'⟩⟩

/-- **Unique inverse temperature for full-support unique-mode distributions**: for `p` with full
support `∀ y, 0 < p y`, unique mode, `2 ≤ |Y|`, and target entropy `h₀ ∈ (0, log |Y|]`, there exists
a unique `β ≥ 0` with `H(p_β) = h₀`. -/
theorem existsUnique_temperedProb_entropy_eq [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p) (hp_pos : ∀ y, 0 < p y) (hmode : ∃! y₀ : Y, ∀ y, p y ≤ p y₀)
    (hcard : 2 ≤ Fintype.card Y) {h₀ : ℝ} (hh : h₀ ∈ Set.Ioc 0 (Real.log (Fintype.card Y))) :
    ∃! β : ℝ, 0 ≤ β ∧ finiteShannonEntropy (temperedProb β p) = h₀ := by
  obtain ⟨hcard_max, y₀, hy₀⟩ := argmax_card_eq_one_of_uniqueMode hp hmode
  have hne : ∃ y₁ y₂ : Y, p y₁ ≠ p y₂ := by
    by_contra! hconst
    have hle : Fintype.card Y ≤ 1 :=
      Fintype.card_le_one_iff.mpr fun y₁ y₂ ↦
        (hy₀ y₁).2 (hconst y₁ y₀) |>.trans ((hy₀ y₂).2 (hconst y₂ y₀)).symm
    omega
  refine existsUnique_temperedProb_entropy_eq_of_pos hp hp_pos hne ?_
  simpa [hcard_max] using hh

/-- Any inverse temperature `β ≥ 0` achieving Shannon entropy strictly below `Real.log |Y|`
is strictly positive (`0 < β`). -/
theorem pos_of_temperedProb_entropy_eq_lt [Fintype Y] [Nonempty Y] (p : Y → ℝ)
    {β : ℝ} (hβ : 0 ≤ β)
    (hent : finiteShannonEntropy (temperedProb β p) < Real.log (Fintype.card Y)) :
    0 < β := by
  refine lt_of_le_of_ne hβ fun h0 ↦ ?_
  rw [← h0, temperedProb_zero, finiteShannonEntropy_uniform] at hent
  exact lt_irrefl _ hent

/-- **Iso-entropy KL optimality**: for `β ≥ 0` and any probability distribution `q` with
`supp(q) ⊆ supp(p)` and `H(q) = H(p_β)`, one has `D(p_β ‖ p) ≤ D(q ‖ p)`. -/
theorem discreteKLDiv_temperedProb_le_of_entropy_eq [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, p y = 0 → q y = 0)
    {β : ℝ} (hβ : 0 ≤ β)
    (hent : finiteShannonEntropy q = finiteShannonEntropy (temperedProb β p)) :
    discreteKLDiv (temperedProb β p) p ≤ discreteKLDiv q p := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hneY : Nonempty Y := hp.nonempty
    have hq_unif : q = temperedProb 0 p := by
      have hent_log : finiteShannonEntropy q = Real.log (Fintype.card Y) := by
        rwa [temperedProb_zero, finiteShannonEntropy_uniform] at hent
      ext y
      rw [temperedProb_zero]
      exact (finiteShannonEntropy_eq_log_card_iff hq).mp hent_log y
    rw [hq_unif]
  · have hbreg := bregman_pythagorean_isoEntropy hp hq hsupp β hent
    have hr := isProbDist_temperedProb β hp.nonneg hp.exists_pos
    have hsupp_r : ∀ y, temperedProb β p y = 0 → q y = 0 := fun y hy ↦ by
      by_contra hqy
      have hpy : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm fun h0 ↦ hqy (hsupp y h0))
      exact (temperedProb_pos_of_pos β hp.nonneg hpy).ne' hy
    have hkl_nn : 0 ≤ discreteKLDiv q (temperedProb β p) :=
      discreteKLDiv_nonneg hq.nonneg hr.nonneg hq.sum_eq_one hr.sum_eq_one hsupp_r
    rw [← hbreg] at hkl_nn
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hkl_nn hβ_pos)

/-- **Strict iso-entropy KL optimality**: for `β ≥ 0` and any probability distribution `q ≠ p_β`
with `supp(q) ⊆ supp(p)` and `H(q) = H(p_β)`, one has `D(p_β ‖ p) < D(q ‖ p)`. -/
theorem discreteKLDiv_temperedProb_lt_of_entropy_eq [Fintype Y] {p q : Y → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hsupp : ∀ y, p y = 0 → q y = 0)
    {β : ℝ} (hβ : 0 ≤ β)
    (hent : finiteShannonEntropy q = finiteShannonEntropy (temperedProb β p))
    (hne : q ≠ temperedProb β p) :
    discreteKLDiv (temperedProb β p) p < discreteKLDiv q p := by
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hneY : Nonempty Y := hp.nonempty
    have hq_unif : q = temperedProb 0 p := by
      have hent_log : finiteShannonEntropy q = Real.log (Fintype.card Y) := by
        rwa [temperedProb_zero, finiteShannonEntropy_uniform] at hent
      ext y
      rw [temperedProb_zero]
      exact (finiteShannonEntropy_eq_log_card_iff hq).mp hent_log y
    exact absurd hq_unif hne
  · have hbreg := bregman_pythagorean_isoEntropy hp hq hsupp β hent
    have hr := isProbDist_temperedProb β hp.nonneg hp.exists_pos
    have hsupp_r : ∀ y, temperedProb β p y = 0 → q y = 0 := fun y hy ↦ by
      by_contra hqy
      have hpy : 0 < p y := lt_of_le_of_ne (hp.nonneg y) (Ne.symm fun h0 ↦ hqy (hsupp y h0))
      exact (temperedProb_pos_of_pos β hp.nonneg hpy).ne' hy
    have hkl_pos : 0 < discreteKLDiv q (temperedProb β p) :=
      discreteKLDiv_pos_of_ne hq hr hsupp_r hne
    rw [← hbreg] at hkl_pos
    exact sub_pos.mp (pos_of_mul_pos_right hkl_pos hβ_pos.le)

/-- **Uniqueness of the iso-entropy KL information projection**: for full-support `p` with a
unique mode, `2 ≤ |Y|`, and target entropy `h₀ ∈ (0, log |Y|]`, there exists a unique probability
distribution `q₀` minimizing `q ↦ D(q ‖ p)` on `{q | IsProbDist q ∧ H(q) = h₀}`, and `q₀ = p_β`
for a unique `β ≥ 0`. -/
theorem existsUnique_kl_isoEntropy_projection [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p) (hp_pos : ∀ y, 0 < p y) (hmode : ∃! y₀ : Y, ∀ y, p y ≤ p y₀)
    (hcard : 2 ≤ Fintype.card Y) {h₀ : ℝ} (hh : h₀ ∈ Set.Ioc 0 (Real.log (Fintype.card Y))) :
    ∃! q₀ : Y → ℝ,
      (IsProbDist q₀ ∧ finiteShannonEntropy q₀ = h₀ ∧
        ∀ q : Y → ℝ, IsProbDist q → finiteShannonEntropy q = h₀ →
          discreteKLDiv q₀ p ≤ discreteKLDiv q p) ∧
      (∃! β : ℝ, 0 ≤ β ∧ q₀ = temperedProb β p) := by
  obtain ⟨β₀, ⟨hβ₀_nn, hβ₀_ent⟩, hβ₀_uniq⟩ :=
    existsUnique_temperedProb_entropy_eq hp hp_pos hmode hcard hh
  have hsupp_all : ∀ q : Y → ℝ, ∀ y : Y, p y = 0 → q y = 0 :=
    fun _ y hy ↦ absurd hy (hp_pos y).ne'
  refine ⟨temperedProb β₀ p, ⟨⟨isProbDist_temperedProb β₀ hp.nonneg hp.exists_pos, hβ₀_ent,
    fun q hq hent ↦ discreteKLDiv_temperedProb_le_of_entropy_eq hp hq (hsupp_all q) hβ₀_nn
      (hent.trans hβ₀_ent.symm)⟩,
    ⟨β₀, ⟨hβ₀_nn, rfl⟩, fun β ⟨hβ_nn, hβ_eq⟩ ↦
      hβ₀_uniq β ⟨hβ_nn, hβ_eq ▸ hβ₀_ent⟩⟩⟩, ?_⟩
  intro q ⟨⟨hq, hent, hmin⟩, _⟩
  by_contra hne
  have hlt := discreteKLDiv_temperedProb_lt_of_entropy_eq hp hq (hsupp_all q) hβ₀_nn
    (hent.trans hβ₀_ent.symm) hne
  have hle := hmin (temperedProb β₀ p) (isProbDist_temperedProb β₀ hp.nonneg hp.exists_pos) hβ₀_ent
  linarith

private lemma temperedProb_support_restriction [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p) {β : ℝ} (hβ : 0 < β) :
    let S := {y : Y // 0 < p y}
    let pS : S → ℝ := fun y ↦ p y.val
    (∀ y : S, temperedProb β p y.val = temperedProb β pS y) ∧
      (∀ y : Y, ¬ 0 < p y → temperedProb β p y = 0) ∧
      finiteShannonEntropy (temperedProb β p) = finiteShannonEntropy (temperedProb β pS) := by
  classical
  intro S pS
  have hden : ∑ y' : Y, p y' ^ β = ∑ y' : S, pS y' ^ β := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun y' : Y ↦ 0 < p y') (fun y' ↦ p y' ^ β)
    have hzero : ∑ y' : {y' : Y // ¬ 0 < p y'}, p y'.val ^ β = 0 :=
      Finset.sum_eq_zero fun y' _ ↦ by
        have hp0 : p y'.val = 0 := le_antisymm (not_lt.mp y'.property) (hp.nonneg y'.val)
        rw [hp0, Real.zero_rpow hβ.ne']
    rw [hzero, add_zero] at hsplit
    exact hsplit.symm
  have hval : ∀ y : S, temperedProb β p y.val = temperedProb β pS y := fun y ↦ by
    rw [temperedProb_apply, temperedProb_apply, hden]
  have hout : ∀ y : Y, ¬ 0 < p y → temperedProb β p y = 0 := fun y hy ↦ by
    have hp0 : p y = 0 := le_antisymm (not_lt.mp hy) (hp.nonneg y)
    simp [temperedProb_apply, hp0, Real.zero_rpow hβ.ne']
  have hent : finiteShannonEntropy (temperedProb β p) =
      finiteShannonEntropy (temperedProb β pS) := by
    rw [finiteShannonEntropy_def, finiteShannonEntropy_def]
    congr 1
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun y' : Y ↦ 0 < p y')
      (fun y' ↦ temperedProb β p y' * Real.log (temperedProb β p y'))
    have hzero : ∑ y' : {y' : Y // ¬ 0 < p y'},
        temperedProb β p y'.val * Real.log (temperedProb β p y'.val) = 0 :=
      Finset.sum_eq_zero fun y' _ ↦ by rw [hout y'.val y'.property, zero_mul]
    rw [hzero, add_zero] at hsplit
    rw [← hsplit]
    exact Finset.sum_congr rfl fun y' _ ↦ by rw [hval y']
  exact ⟨hval, hout, hent⟩

private lemma isProbDist_support_restriction [Fintype Y] {p : Y → ℝ} (hp : IsProbDist p) :
    let S := {y : Y // 0 < p y}
    let pS : S → ℝ := fun y ↦ p y.val
    IsProbDist pS ∧
      Fintype.card S = (Finset.univ.filter fun y ↦ 0 < p y).card ∧
      (Finset.univ.filter fun y : S ↦
        pS y = Finset.univ.sup' (by
          obtain ⟨y₀, hy₀⟩ := hp.exists_pos
          exact ⟨⟨y₀, hy₀⟩, Finset.mem_univ _⟩) pS).card =
        (Finset.univ.filter fun y : Y ↦
          p y = Finset.univ.sup' (@Finset.univ_nonempty Y _ hp.nonempty) p).card := by
  classical
  intro S pS
  have hneY : Nonempty Y := hp.nonempty
  have hpS : IsProbDist pS := by
    refine isProbDist_iff.mpr ⟨fun y ↦ y.property.le, ?_⟩
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun y : Y ↦ 0 < p y) p
    have hzero : ∑ y : {y : Y // ¬ 0 < p y}, p y.val = 0 :=
      Finset.sum_eq_zero fun y _ ↦ le_antisymm (not_lt.mp y.property) (hp.nonneg y.val)
    rw [hzero, add_zero, hp.sum_eq_one] at hsplit
    exact hsplit
  have hcardS : Fintype.card S = (Finset.univ.filter fun y ↦ 0 < p y).card := by
    rw [← Fintype.card_coe (Finset.univ.filter fun y ↦ 0 < p y)]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp)
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  obtain ⟨y₀, hy₀⟩ := hp.exists_pos
  have hneS : Nonempty S := ⟨⟨y₀, hy₀⟩⟩
  have hM_pos : 0 < M := lt_of_lt_of_le hy₀ (Finset.le_sup' p (Finset.mem_univ y₀))
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  have hy₁_pos : 0 < p y₁ := hy₁ ▸ hM_pos
  have hsup_eq : Finset.univ.sup' Finset.univ_nonempty pS = M := by
    refine le_antisymm (Finset.sup'_le _ _ fun y _ ↦ Finset.le_sup' p (Finset.mem_univ y.val)) ?_
    calc
      M = p y₁ := hy₁
      _ = pS ⟨y₁, hy₁_pos⟩ := rfl
      _ ≤ Finset.univ.sup' Finset.univ_nonempty pS :=
        Finset.le_sup' pS (Finset.mem_univ (⟨y₁, hy₁_pos⟩ : S))
  have hcard_max : (Finset.univ.filter fun y : S ↦
      pS y = Finset.univ.sup' Finset.univ_nonempty pS).card =
      (Finset.univ.filter fun y : Y ↦ p y = M).card := by
    refine Finset.card_bij (fun (y : S) _ ↦ y.val) ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hsup_eq] at hy
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ y.val, hy⟩
    · intro a _ b _ hab
      exact Subtype.ext hab
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
      have hy_pos : 0 < p y := hy ▸ hM_pos
      refine ⟨⟨y, hy_pos⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
      rw [hsup_eq]; exact hy
  exact ⟨hpS, hcardS, hcard_max⟩

/-- **Unique inverse temperature on the support of `p`**: for any finite probability distribution
`p` with `2 ≤ |supp(p)|` and any target entropy `h₀ ∈ (log |M(p)|, log |supp(p)|)`, there exists a
unique `β ≥ 0` (in fact `0 < β`) with `H(p_β) = h₀`. -/
theorem existsUnique_temperedProb_entropy_eq_of_support [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p)
    (hsupp_card : 2 ≤ (Finset.univ.filter fun y ↦ 0 < p y).card)
    {h₀ : ℝ}
    (hh : h₀ ∈ Set.Ioo
      (Real.log (Finset.univ.filter fun y ↦
        p y = Finset.univ.sup' (@Finset.univ_nonempty Y _ hp.nonempty) p).card)
      (Real.log (Finset.univ.filter fun y ↦ 0 < p y).card)) :
    ∃! β : ℝ, 0 ≤ β ∧ finiteShannonEntropy (temperedProb β p) = h₀ := by
  classical
  have hneY : Nonempty Y := hp.nonempty
  have hsupp_pos : 0 < (Finset.univ.filter fun y ↦ 0 < p y).card :=
    lt_of_lt_of_le (by omega) hsupp_card
  let S := {y : Y // 0 < p y}
  let pS : S → ℝ := fun y ↦ p y.val
  obtain ⟨hpS, hcardS, hcard_max⟩ := isProbDist_support_restriction hp
  have hneS' : Nonempty S := hpS.nonempty
  let argmaxPS := Finset.univ.filter fun y : S ↦
    pS y = Finset.univ.sup' Finset.univ_nonempty pS
  obtain ⟨y₁, _, hy₁⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty pS
  have hcard_max_pos : 0 < argmaxPS.card :=
    Finset.card_pos.mpr ⟨y₁, Finset.mem_filter.mpr ⟨Finset.mem_univ y₁, hy₁.symm⟩⟩
  have hlt_card : argmaxPS.card < Fintype.card S := by
    have hlog_lt : Real.log (argmaxPS.card : ℝ) < Real.log (Fintype.card S : ℝ) := by
      rw [hcardS, hcard_max]
      exact hh.1.trans hh.2
    exact Nat.cast_lt.mp ((Real.log_lt_log_iff (Nat.cast_pos.mpr hcard_max_pos)
      (Nat.cast_pos.mpr (lt_of_lt_of_le hcard_max_pos
        (by simpa [← Finset.card_univ] using Finset.card_le_univ argmaxPS)))).mp hlog_lt)
  have hneS : ∃ a b : S, pS a ≠ pS b := by
    by_contra! hconst
    have huniv : argmaxPS = Finset.univ := Finset.eq_univ_iff_forall.mpr fun y ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ y, (hconst y y₁).trans hy₁.symm⟩
    rw [huniv, Finset.card_univ] at hlt_card
    exact lt_irrefl _ hlt_card
  have hhS : h₀ ∈ Set.Ioc (Real.log (argmaxPS.card : ℝ)) (Real.log (Fintype.card S : ℝ)) := by
    rw [hcardS, hcard_max]
    exact ⟨hh.1, hh.2.le⟩
  obtain ⟨β₀, ⟨hβ₀_nn, hβ₀_ent⟩, hβ₀_uniq⟩ :=
    existsUnique_temperedProb_entropy_eq_of_pos hpS (fun y ↦ y.property) hneS hhS
  have hsupp_le_card : (Finset.univ.filter fun y ↦ 0 < p y).card ≤ Fintype.card Y := by
    simpa [← Finset.card_univ] using Finset.card_le_univ (Finset.univ.filter fun y ↦ 0 < p y)
  have h0_ne : finiteShannonEntropy (fun _ : Y ↦ (Fintype.card Y : ℝ)⁻¹) ≠ h₀ := by
    rw [finiteShannonEntropy_uniform]
    have hlog_le : Real.log ((Finset.univ.filter fun y ↦ 0 < p y).card : ℝ) ≤
        Real.log (Fintype.card Y : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr hsupp_pos) (Nat.cast_le.mpr hsupp_le_card)
    exact ne_of_gt (lt_of_lt_of_le hh.2 hlog_le)
  have h0_neS : finiteShannonEntropy (fun _ : S ↦ (Fintype.card S : ℝ)⁻¹) ≠ h₀ := by
    rw [finiteShannonEntropy_uniform, hcardS]
    exact ne_of_gt hh.2
  have hequiv : ∀ β : ℝ, (0 ≤ β ∧ finiteShannonEntropy (temperedProb β p) = h₀) ↔
      (0 ≤ β ∧ finiteShannonEntropy (temperedProb β pS) = h₀) := fun β ↦ by
    rcases lt_trichotomy β 0 with hneg | rfl | hpos
    · simp [not_le_of_gt hneg]
    · simp [temperedProb_zero, h0_ne, h0_neS]
    · rw [(temperedProb_support_restriction hp hpos).2.2]
  refine ⟨β₀, (hequiv β₀).mpr ⟨hβ₀_nn, hβ₀_ent⟩, fun β hβ ↦ hβ₀_uniq β ((hequiv β).mp hβ)⟩

/-- **Support-restricted uniqueness of the iso-entropy KL information projection**: for any finite
probability distribution `p` with `2 ≤ |supp(p)|` and any target entropy
`h₀ ∈ (log |M(p)|, log |supp(p)|]`, there exists a unique probability distribution `q₀` supported on
`supp(p)` minimizing `q ↦ D(q ‖ p)` on `{q | IsProbDist q ∧ supp(q) ⊆ supp(p) ∧ H(q) = h₀}`. For
`h₀ < log |supp(p)|`, `q₀ = p_β` for a unique `β ≥ 0`; for `h₀ = log |supp(p)|`, `q₀` is the
support-uniform distribution. -/
theorem existsUnique_kl_isoEntropy_projection_of_support [Fintype Y] {p : Y → ℝ}
    (hp : IsProbDist p)
    (hsupp_card : 2 ≤ (Finset.univ.filter fun y ↦ 0 < p y).card)
    {h₀ : ℝ}
    (hh : h₀ ∈ Set.Ioc
      (Real.log (Finset.univ.filter fun y ↦
        p y = Finset.univ.sup' (@Finset.univ_nonempty Y _ hp.nonempty) p).card)
      (Real.log (Finset.univ.filter fun y ↦ 0 < p y).card)) :
    ∃! q₀ : Y → ℝ,
      (IsProbDist q₀ ∧ (∀ y, p y = 0 → q₀ y = 0) ∧
        finiteShannonEntropy q₀ = h₀ ∧
        ∀ q : Y → ℝ, IsProbDist q → (∀ y, p y = 0 → q y = 0) →
          finiteShannonEntropy q = h₀ → discreteKLDiv q₀ p ≤ discreteKLDiv q p) ∧
      (h₀ < Real.log (Finset.univ.filter fun y ↦ 0 < p y).card →
        ∃! β : ℝ, 0 ≤ β ∧ q₀ = temperedProb β p) ∧
      (h₀ = Real.log (Finset.univ.filter fun y ↦ 0 < p y).card →
        q₀ = fun y ↦ if 0 < p y then
          ((Finset.univ.filter fun y' ↦ 0 < p y').card : ℝ)⁻¹ else 0) := by
  classical
  rcases eq_or_lt_of_le hh.2 with heq | hlt
  · let suppP : Finset Y := Finset.univ.filter fun y ↦ 0 < p y
    let q₀ : Y → ℝ := fun y ↦ if 0 < p y then (suppP.card : ℝ)⁻¹ else 0
    have hcard_pos : 0 < suppP.card := lt_of_lt_of_le (by omega) hsupp_card
    have hcard_ne : (suppP.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
    have huniq_slice : ∀ q : Y → ℝ, IsProbDist q → (∀ y, p y = 0 → q y = 0) →
        finiteShannonEntropy q = h₀ → q = q₀ := fun q hq hsupp hent ↦ by
      let S := {y : Y // 0 < p y}
      let qS : S → ℝ := fun y ↦ q y.val
      have hq_out : ∀ y : Y, ¬ 0 < p y → q y = 0 :=
        fun y hy ↦ hsupp y (le_antisymm (not_lt.mp hy) (hp.nonneg y))
      have hqS : IsProbDist qS := by
        refine isProbDist_iff.mpr ⟨fun y ↦ hq.nonneg y.val, ?_⟩
        have hsplit := Fintype.sum_subtype_add_sum_subtype (fun y : Y ↦ 0 < p y) q
        have hzero : ∑ y : {y : Y // ¬ 0 < p y}, q y.val = 0 :=
          Finset.sum_eq_zero fun y _ ↦ hq_out y.val y.property
        rw [hzero, add_zero, hq.sum_eq_one] at hsplit
        exact hsplit
      have hentS : finiteShannonEntropy qS = finiteShannonEntropy q := by
        rw [finiteShannonEntropy_def, finiteShannonEntropy_def]
        congr 1
        have hsplit := Fintype.sum_subtype_add_sum_subtype (fun y : Y ↦ 0 < p y)
          (fun y ↦ q y * Real.log (q y))
        have hzero : ∑ y : {y : Y // ¬ 0 < p y}, q y.val * Real.log (q y.val) = 0 :=
          Finset.sum_eq_zero fun y _ ↦ by rw [hq_out y.val y.property, zero_mul]
        rw [hzero, add_zero] at hsplit
        rw [← hsplit]
      have hcardS : Fintype.card S = suppP.card := by
        rw [← Fintype.card_coe suppP]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun y ↦ by simp [suppP])
      have hunif := (finiteShannonEntropy_eq_log_card_iff hqS).mp (by
        rw [hentS, hent, heq, hcardS])
      ext y
      dsimp only [q₀]
      split_ifs with hy
      · exact (hunif ⟨y, hy⟩).trans (by rw [hcardS])
      · exact hq_out y hy
    have hq₀_prob : IsProbDist q₀ := by
      refine isProbDist_iff.mpr ⟨fun y ↦ by dsimp only [q₀]; split_ifs <;> positivity, ?_⟩
      have hite : ∀ y : Y, q₀ y = if y ∈ suppP then (suppP.card : ℝ)⁻¹ else 0 :=
        fun y ↦ by simp [q₀, suppP]
      simp_rw [hite, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
        mul_inv_cancel₀ hcard_ne]
    have hq₀_supp : ∀ y, p y = 0 → q₀ y = 0 := fun y hy ↦ by simp [q₀, hy]
    have hq₀_ent : finiteShannonEntropy q₀ = h₀ := by
      rw [finiteShannonEntropy_def]
      have hterm : ∀ y : Y, q₀ y * Real.log (q₀ y) =
          if y ∈ suppP then (suppP.card : ℝ)⁻¹ * (-Real.log (suppP.card)) else 0 := fun y ↦ by
        dsimp only [q₀, suppP]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        split_ifs with hy
        · rw [Real.log_inv]
        · simp
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
      rw [← mul_assoc, mul_inv_cancel₀ hcard_ne, one_mul, neg_neg, heq]
    refine ⟨q₀, ⟨⟨hq₀_prob, hq₀_supp, hq₀_ent, fun q hq hsupp hent ↦ by
      rw [huniq_slice q hq hsupp hent]⟩,
      fun hlt' ↦ absurd (heq ▸ hlt') (lt_irrefl _), fun _ ↦ rfl⟩, ?_⟩
    intro q ⟨⟨hq, hsupp, hent, _⟩, _⟩
    exact huniq_slice q hq hsupp hent
  · obtain ⟨β₀, ⟨hβ₀_nn, hβ₀_ent⟩, hβ₀_uniq⟩ :=
      existsUnique_temperedProb_entropy_eq_of_support hp hsupp_card ⟨hh.1, hlt⟩
    have hβ₀_pos : 0 < β₀ := by
      refine lt_of_le_of_ne hβ₀_nn fun h0 ↦ ?_
      have hneY : Nonempty Y := hp.nonempty
      rw [← h0, temperedProb_zero, finiteShannonEntropy_uniform] at hβ₀_ent
      have hsupp_le : (Finset.univ.filter fun y ↦ 0 < p y).card ≤ Fintype.card Y := by
        simpa [← Finset.card_univ] using Finset.card_le_univ (Finset.univ.filter fun y ↦ 0 < p y)
      have hlog_le : Real.log ((Finset.univ.filter fun y ↦ 0 < p y).card : ℝ) ≤
          Real.log (Fintype.card Y : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (lt_of_lt_of_le (by omega) hsupp_card))
          (Nat.cast_le.mpr hsupp_le)
      linarith
    have hq₀_supp : ∀ y, p y = 0 → temperedProb β₀ p y = 0 :=
      fun y hy ↦ (temperedProb_support_restriction hp hβ₀_pos).2.1 y (by linarith)
    refine ⟨temperedProb β₀ p, ⟨⟨isProbDist_temperedProb β₀ hp.nonneg hp.exists_pos, hq₀_supp,
      hβ₀_ent, fun q hq hsupp hent ↦
        discreteKLDiv_temperedProb_le_of_entropy_eq hp hq hsupp hβ₀_nn
          (hent.trans hβ₀_ent.symm)⟩,
      fun _ ↦ ⟨β₀, ⟨hβ₀_nn, rfl⟩, fun β ⟨hβ_nn, hβ_eq⟩ ↦
        hβ₀_uniq β ⟨hβ_nn, hβ_eq ▸ hβ₀_ent⟩⟩,
      fun heq' ↦ absurd heq' hlt.ne⟩, ?_⟩
    intro q ⟨⟨hq, hsupp, hent, hmin⟩, _⟩
    by_contra hne
    have hkl_lt := discreteKLDiv_temperedProb_lt_of_entropy_eq hp hq hsupp hβ₀_nn
      (hent.trans hβ₀_ent.symm) hne
    have hkl_le := hmin (temperedProb β₀ p)
      (isProbDist_temperedProb β₀ hp.nonneg hp.exists_pos) hq₀_supp hβ₀_ent
    linarith

end KLProjection

/-! ### 5. Binary (`Fin 2`) and Ternary (`Fin 3`) Separation Witnesses -/

section SeparationWitnesses

/-- **Binary (`Fin 2`) tempered softmax witness**: for `z = ![Real.log 3, 0]`,
`temperedSoftmax β z 0 = 3 ^ β / (3 ^ β + 1)`, `temperedSoftmax β z 1 = 1 / (3 ^ β + 1)`, and
`temperedVariance β z z = 3 ^ β * (Real.log 3) ^ 2 / (3 ^ β + 1) ^ 2 > 0` for all `β : ℝ`. -/
private theorem binary_witness_temperedSoftmax_eval (β : ℝ) :
    temperedSoftmax β ![Real.log 3, 0] 0 = (3 : ℝ) ^ β / ((3 : ℝ) ^ β + 1) ∧
      temperedSoftmax β ![Real.log 3, 0] 1 = 1 / ((3 : ℝ) ^ β + 1) ∧
      temperedVariance β ![Real.log 3, 0] ![Real.log 3, 0] =
        (3 : ℝ) ^ β * (Real.log 3) ^ 2 / ((3 : ℝ) ^ β + 1) ^ 2 ∧
      0 < temperedVariance β ![Real.log 3, 0] ![Real.log 3, 0] := by
  let z : Fin 2 → ℝ := ![Real.log 3, 0]
  have hexp0 : Real.exp (β * z 0) = (3 : ℝ) ^ β := by
    simp only [z, Matrix.cons_val_zero]
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3) β]
  have hexp1 : Real.exp (β * z 1) = 1 := by
    simp [z]
  have hden : ∑ y' : Fin 2, Real.exp (β * z y') = (3 : ℝ) ^ β + 1 := by
    rw [Fin.sum_univ_two, hexp0, hexp1]
  have hs0 : temperedSoftmax β z 0 = (3 : ℝ) ^ β / ((3 : ℝ) ^ β + 1) := by
    rw [temperedSoftmax_apply, hden, hexp0]
  have hs1 : temperedSoftmax β z 1 = 1 / ((3 : ℝ) ^ β + 1) := by
    rw [temperedSoftmax_apply, hden, hexp1]
  have hexp_val : temperedExpectation β z z = (3 : ℝ) ^ β * Real.log 3 / ((3 : ℝ) ^ β + 1) := by
    rw [temperedExpectation_apply, Fin.sum_univ_two, hs0, hs1]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, add_zero]
    ring
  have hden_pos : (0 : ℝ) < (3 : ℝ) ^ β + 1 := by positivity
  have hvar : temperedVariance β z z =
      (3 : ℝ) ^ β * (Real.log 3) ^ 2 / ((3 : ℝ) ^ β + 1) ^ 2 := by
    rw [temperedVariance_eq_sum_sq_sub, Fin.sum_univ_two, hs0, hs1, hexp_val]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, add_zero]
    field_simp [hden_pos.ne']
    ring
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hvar_pos : 0 < temperedVariance β z z := by
    rw [hvar]
    exact div_pos (mul_pos (Real.rpow_pos_of_pos (by norm_num) β) (sq_pos_of_pos hlog3))
      (sq_pos_of_pos hden_pos)
  exact ⟨hs0, hs1, hvar, hvar_pos⟩

/-- **Binary (`Fin 2`) log-partition convexity and temperature limits**: for `z = ![Real.log 3, 0]`,
`logPartition β z = Real.log (3 ^ β + 1)` is strictly convex on `ℝ`, `temperedSoftmax β z 0`
converges to `1 / 2` as `β → 0` and to `1` as `β → ∞`. -/
private theorem binary_witness_temperedSoftmax_limits :
    (∀ β : ℝ, logPartition β ![Real.log 3, 0] = Real.log ((3 : ℝ) ^ β + 1)) ∧
      StrictConvexOn ℝ Set.univ (fun β ↦ logPartition β ![Real.log 3, 0]) ∧
      Filter.Tendsto (fun β ↦ temperedSoftmax β ![Real.log 3, 0] 0) (𝓝 0) (𝓝 (1 / 2 : ℝ)) ∧
      Filter.Tendsto (fun β ↦ temperedSoftmax β ![Real.log 3, 0] 0) Filter.atTop (𝓝 (1 : ℝ)) := by
  let z : Fin 2 → ℝ := ![Real.log 3, 0]
  have hlog_part : ∀ β : ℝ, logPartition β z = Real.log ((3 : ℝ) ^ β + 1) := fun β ↦ by
    rw [logPartition_apply, partitionFun_apply, Fin.sum_univ_two]
    simp only [z, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, Real.exp_zero]
    rw [mul_comm, ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3) β]
  have hne : ∃ y₁ y₂ : Fin 2, z y₁ ≠ z y₂ :=
    ⟨0, 1, by simp [z, (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne']⟩
  have h0 : Filter.Tendsto (fun β ↦ temperedSoftmax β z 0) (𝓝 0) (𝓝 (1 / 2 : ℝ)) := by
    simpa [Fintype.card_fin, one_div] using tendsto_temperedSoftmax_zero z 0
  have hmax : (Finset.univ.filter fun y' : Fin 2 ↦
      z y' = Finset.univ.sup' Finset.univ_nonempty z) = {0} := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hsup : Finset.univ.sup' Finset.univ_nonempty z = Real.log 3 :=
      le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by fin_cases y <;> simp [z, hlog3.le])
        (Finset.le_sup' z (Finset.mem_univ (0 : Fin 2)))
    ext y
    fin_cases y <;> simp [z, hsup, hlog3.ne]
  have htop : Filter.Tendsto (fun β ↦ temperedSoftmax β z 0) Filter.atTop (𝓝 (1 : ℝ)) := by
    simpa using tendsto_temperedSoftmax_atTop_uniqueMode z 0 hmax 0
  exact ⟨hlog_part, strictConvexOn_logPartition hne, h0, htop⟩

private lemma log_le_entropy_of_equal_first_two {a : ℝ} (ha₀ : 1 / 4 ≤ a) (ha₁ : a ≤ 1 / 2) :
    Real.log 2 ≤ finiteShannonEntropy ![a, a, 1 - 2 * a] := by
  have hw₁ : 0 ≤ 2 - 4 * a := by linarith
  have hw₂ : 0 ≤ 4 * a - 1 := by linarith
  have hwsum : (2 - 4 * a) + (4 * a - 1) = 1 := by ring
  have hc1 := Real.concaveOn_negMulLog.2 (by norm_num : (1 / 4 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0) hw₁ hw₂ hwsum
  have hc2 := Real.concaveOn_negMulLog.2 (by norm_num : (1 / 2 : ℝ) ∈ Set.Ici 0)
    (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hw₁ hw₂ hwsum
  have ha_comb : (2 - 4 * a) • (1 / 4 : ℝ) + (4 * a - 1) • (1 / 2 : ℝ) = a := by
    simp only [smul_eq_mul]; ring
  have hb_comb : (2 - 4 * a) • (1 / 2 : ℝ) + (4 * a - 1) • (0 : ℝ) = 1 - 2 * a := by
    simp only [smul_eq_mul]; ring
  rw [ha_comb] at hc1
  rw [hb_comb] at hc2
  have hn0 : Real.negMulLog 0 = 0 := Real.negMulLog_zero
  have hn2 : Real.negMulLog (1 / 2) = Real.log 2 / 2 := by
    rw [Real.negMulLog, one_div, Real.log_inv]; ring
  have hn4 : Real.negMulLog (1 / 4) = Real.log 2 / 2 := by
    rw [Real.negMulLog, show (1 / 4 : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, Real.log_pow,
      Nat.cast_ofNat, Real.log_inv]
    ring
  have hlog2_nn : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hent : finiteShannonEntropy ![a, a, 1 - 2 * a] =
      2 * Real.negMulLog a + Real.negMulLog (1 - 2 * a) := by
    rw [finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  simp only [smul_eq_mul, hn0, hn2, hn4, mul_zero, add_zero] at hc1 hc2
  rw [hent]
  nlinarith

private lemma ternary_witness_slice_nonempty {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < Real.log 2) :
    ∃ q : Fin 3 → ℝ, IsProbDist q ∧ finiteShannonEntropy q = h := by
  let γ : ℝ → Fin 3 → ℝ := fun t ↦ ![1 - t, t, 0]
  have hγ_cont : Continuous γ := continuous_pi fun i ↦ by
    fin_cases i <;> dsimp only [γ] <;> fun_prop
  have hf_cont : Continuous (fun t ↦ finiteShannonEntropy (γ t)) :=
    continuous_finiteShannonEntropy.comp hγ_cont
  have hf0 : finiteShannonEntropy (γ 0) = 0 := by
    rw [finiteShannonEntropy_def, Fin.sum_univ_three]
    simp [γ]
  have hf_half : finiteShannonEntropy (γ (1 / 2)) = Real.log 2 := by
    rw [finiteShannonEntropy_def, Fin.sum_univ_three]
    simp only [γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_mul, add_zero]
    rw [show (1 : ℝ) - 1 / 2 = 2⁻¹ by norm_num, show (1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv]
    ring
  obtain ⟨t, ht_mem, ht_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hf_cont.continuousOn ⟨hf0 ▸ hh₀, hf_half ▸ hh₁.le⟩
  refine ⟨γ t, isProbDist_iff.mpr ⟨fun i ↦ by
    fin_cases i <;> simp [γ] <;> linarith [ht_mem.1, ht_mem.2],
    by simp [γ, Fin.sum_univ_three]⟩, ht_eq⟩

private lemma ternary_witness_kl_min_exists {h : ℝ} (hh₀ : 0 ≤ h) (hh₁ : h < Real.log 2) :
    let p : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
    ∃ q₁ : Fin 3 → ℝ, IsProbDist q₁ ∧ finiteShannonEntropy q₁ = h ∧
      ∀ q : Fin 3 → ℝ, IsProbDist q → finiteShannonEntropy q = h →
        discreteKLDiv q₁ p ≤ discreteKLDiv q p := by
  intro p
  let S : Set (Fin 3 → ℝ) := {q | IsProbDist q ∧ finiteShannonEntropy q = h}
  have hS_closed : IsClosed S := by
    have heq : S = {q : Fin 3 → ℝ | ∀ y, 0 ≤ q y} ∩
        {q : Fin 3 → ℝ | ∑ y, q y = 1} ∩
        {q : Fin 3 → ℝ | finiteShannonEntropy q = h} := by
      ext q
      simp [S, isProbDist_iff, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · have hset : {q : Fin 3 → ℝ | ∀ y, 0 ≤ q y} = ⋂ y : Fin 3, {q : Fin 3 → ℝ | 0 ≤ q y} := by
        ext q; simp
      rw [hset]
      exact isClosed_iInter fun y ↦ isClosed_le continuous_const (continuous_apply y)
    · exact isClosed_eq (continuous_finsetSum Finset.univ fun y _ ↦ continuous_apply y)
        continuous_const
    · exact isClosed_eq continuous_finiteShannonEntropy continuous_const
  have hS_sub : S ⊆ Set.univ.pi fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1 :=
    fun q hq y _ ↦ hq.1.mem_Icc y
  have hS_compact : IsCompact S :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hS_closed hS_sub
  have hp_ne : ∀ y : Fin 3, p y ≠ 0 := fun y ↦ by
    fin_cases y <;> dsimp [p] <;> norm_num
  obtain ⟨q₁, hq₁_mem, hq₁_min⟩ := hS_compact.exists_isMinOn
    (ternary_witness_slice_nonempty hh₀ hh₁) (continuous_discreteKLDiv_left hp_ne).continuousOn
  exact ⟨q₁, hq₁_mem.1, hq₁_mem.2, fun q hq hent ↦ hq₁_min ⟨hq, hent⟩⟩

private lemma ternary_witness_min_ne_zero_one {h : ℝ} (hh₁ : h < Real.log 2)
    {q₁ : Fin 3 → ℝ} (hq₁ : IsProbDist q₁) (hent₁ : finiteShannonEntropy q₁ = h)
    (hmin : ∀ q : Fin 3 → ℝ, IsProbDist q → finiteShannonEntropy q = h →
      discreteKLDiv q₁ ![9 / 20, 9 / 20, 1 / 10] ≤
        discreteKLDiv q ![9 / 20, 9 / 20, 1 / 10]) :
    q₁ 0 ≠ q₁ 1 := by
  let p : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
  intro heq01
  set a : ℝ := q₁ 0
  have ha_nn : 0 ≤ a := hq₁.nonneg 0
  have hq₁2_nn : 0 ≤ q₁ 2 := hq₁.nonneg 2
  have hsum1 : a + a + q₁ 2 = 1 := by
    have hsum := hq₁.sum_eq_one
    rw [Fin.sum_univ_three] at hsum
    simpa [a, heq01] using hsum
  have hq2_eq : q₁ 2 = 1 - 2 * a := by linarith
  have hq₁_eq : q₁ = ![a, a, 1 - 2 * a] := by
    ext y
    fin_cases y
    · rfl
    · exact heq01.symm
    · exact hq2_eq
  have ha_le : a ≤ 1 / 2 := by linarith
  rcases le_or_gt (1 / 4 : ℝ) a with ha_ge | ha_lt
  · have hlog_le : Real.log 2 ≤ finiteShannonEntropy q₁ := by
      rw [hq₁_eq]
      exact log_le_entropy_of_equal_first_two ha_ge ha_le
    linarith
  · let q' : Fin 3 → ℝ := ![1 - 2 * a, a, a]
    have hq' : IsProbDist q' :=
      isProbDist_iff.mpr ⟨fun i ↦ by fin_cases i <;> simp [q'] <;> linarith,
        by simp [q', Fin.sum_univ_three]; ring⟩
    have hent' : finiteShannonEntropy q' = h := by
      rw [← hent₁, hq₁_eq, finiteShannonEntropy_def, finiteShannonEntropy_def,
        Fin.sum_univ_three, Fin.sum_univ_three]
      simp only [q', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    have hkl_le := hmin q' hq' hent'
    rcases eq_or_lt_of_le ha_nn with ha0 | ha_pos
    · have hq₁_0 : q₁ = ![0, 0, 1] := by rw [hq₁_eq, ← ha0]; norm_num
      have hq'_0 : q' = ![1, 0, 0] := by simp only [q', ← ha0]; norm_num
      have hkl1 : discreteKLDiv q₁ p = Real.log 10 := by
        rw [hq₁_0, discreteKLDiv_eq_sum, Fin.sum_univ_three]
        simp [p]
      have hkl2 : discreteKLDiv q' p = Real.log (20 / 9) := by
        rw [hq'_0, discreteKLDiv_eq_sum, Fin.sum_univ_three]
        simp [p]
      have hlt_log : Real.log (20 / 9) < Real.log 10 :=
        Real.log_lt_log (by norm_num) (by norm_num)
      linarith
    · have hb_pos : 0 < 1 - 2 * a := by linarith
      have hkl1 : discreteKLDiv q₁ p =
          2 * (a * (Real.log a - Real.log (9 / 20))) +
            (1 - 2 * a) * (Real.log (1 - 2 * a) - Real.log (1 / 10)) := by
        rw [hq₁_eq, discreteKLDiv_eq_sum, Fin.sum_univ_three]
        simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Real.log_div ha_pos.ne' (by norm_num), Real.log_div hb_pos.ne' (by norm_num)]
        ring
      have hkl2 : discreteKLDiv q' p =
          (1 - 2 * a) * (Real.log (1 - 2 * a) - Real.log (9 / 20)) +
            a * (Real.log a - Real.log (9 / 20)) +
            a * (Real.log a - Real.log (1 / 10)) := by
        rw [discreteKLDiv_eq_sum, Fin.sum_univ_three]
        simp only [q', p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [Real.log_div hb_pos.ne' (by norm_num), Real.log_div ha_pos.ne' (by norm_num),
          Real.log_div ha_pos.ne' (by norm_num)]
      have hdiff : discreteKLDiv q₁ p - discreteKLDiv q' p =
          (1 - 3 * a) * (Real.log (9 / 20) - Real.log (1 / 10)) := by
        rw [hkl1, hkl2]; ring
      have h13a : 0 < 1 - 3 * a := by linarith
      have hlog_pos : 0 < Real.log (9 / 20) - Real.log (1 / 10) :=
        sub_pos.mpr (Real.log_lt_log (by norm_num) (by norm_num))
      have hpos_diff : 0 < discreteKLDiv q₁ p - discreteKLDiv q' p := by
        rw [hdiff]
        exact mul_pos h13a hlog_pos
      linarith

/-- **Ternary (`Fin 3`) KL projection non-uniqueness below `log |M(p)|`**: for
`p = ![9 / 20, 9 / 20, 1 / 10]` (which has two modes `|M(p)| = 2`) and any target entropy
`h ∈ [0, log 2)`, there exist two distinct KL-optimal distributions `q₁ ≠ q₂` (related by the
coordinate swap `Equiv.swap 0 1`) on `{q | IsProbDist q ∧ H(q) = h}`. -/
private theorem ternary_witness_kl_nonunique_below_mode_log {h : ℝ} (hh₀ : 0 ≤
    h) (hh₁ : h < Real.log 2) :
    let p : Fin 3 → ℝ := ![9 / 20, 9 / 20, 1 / 10]
    (Finset.univ.filter fun y ↦ p y = Finset.univ.sup' Finset.univ_nonempty p).card = 2 ∧
      ∃ q₁ q₂ : Fin 3 → ℝ, q₁ ≠ q₂ ∧ q₂ = q₁ ∘ Equiv.swap 0 1 ∧
        IsProbDist q₁ ∧ finiteShannonEntropy q₁ = h ∧
        IsProbDist q₂ ∧ finiteShannonEntropy q₂ = h ∧
        (∀ q : Fin 3 → ℝ, IsProbDist q → finiteShannonEntropy q = h →
          discreteKLDiv q₁ p ≤ discreteKLDiv q p) ∧
        (∀ q : Fin 3 → ℝ, IsProbDist q → finiteShannonEntropy q = h →
          discreteKLDiv q₂ p ≤ discreteKLDiv q p) := by
  intro p
  have hcard_max : (Finset.univ.filter fun y ↦
      p y = Finset.univ.sup' Finset.univ_nonempty p).card = 2 := by
    have hsup : Finset.univ.sup' Finset.univ_nonempty p = 9 / 20 :=
      le_antisymm (Finset.sup'_le _ _ fun y _ ↦ by fin_cases y <;> dsimp [p] <;> norm_num)
        (Finset.le_sup' p (Finset.mem_univ (0 : Fin 3)))
    have hp0 : p 0 = 9 / 20 := rfl
    have hp1 : p 1 = 9 / 20 := rfl
    have hp2 : p 2 = 1 / 10 := rfl
    have hfilt : (Finset.univ.filter fun y ↦
        p y = Finset.univ.sup' Finset.univ_nonempty p) = {0, 1} := by
      ext y
      fin_cases y
      · simp [hsup, hp0]
      · simp [hsup, hp1]
      · simp [hsup, hp2]; norm_num
    rw [hfilt]
    decide
  obtain ⟨q₁, hq₁, hent₁, hmin₁⟩ := ternary_witness_kl_min_exists hh₀ hh₁
  have hne01 : q₁ 0 ≠ q₁ 1 := ternary_witness_min_ne_zero_one hh₁ hq₁ hent₁ hmin₁
  let q₂ : Fin 3 → ℝ := q₁ ∘ Equiv.swap 0 1
  have hne12 : q₁ ≠ q₂ := fun heq ↦ hne01 (congrFun heq 0)
  have hq₂ : IsProbDist q₂ := hq₁.comp_equiv (Equiv.swap 0 1)
  have hent₂ : finiteShannonEntropy q₂ = h :=
    (finiteShannonEntropy_comp_equiv (Equiv.swap 0 1) q₁).trans hent₁
  have hp_swap : p ∘ Equiv.swap (0 : Fin 3) 1 = p := by
    ext y
    fin_cases y <;> rfl
  have hkl_eq : discreteKLDiv q₂ p = discreteKLDiv q₁ p := by
    conv_lhs => rw [← hp_swap]
    exact discreteKLDiv_comp_equiv (Equiv.swap 0 1) q₁ p
  refine ⟨hcard_max, q₁, q₂, hne12, rfl, hq₁, hent₁, hq₂, hent₂, hmin₁, fun q hq hent ↦ ?_⟩
  rw [hkl_eq]
  exact hmin₁ q hq hent

end SeparationWitnesses

end PaperLib.InformationTheory

end
end
