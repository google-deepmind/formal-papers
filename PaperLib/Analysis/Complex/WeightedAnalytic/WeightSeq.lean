/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weight Sequences and Associated Weight Functions

Reusable theory of positive weight sequences $M = (M_p)_{p \in \mathbb{N}}$, logarithmic convexity,
moderate growth, comparison relations ($\preceq, \approx, \triangleleft$), Gevrey sequences, the
Komatsu associated function $\omega_M$, and radial weights $v_M(t) = e^{-\omega_M(t)}$ and
$v_{M,\mathbb{D}}(t) = e^{-\omega_M(1/(1-t))}$.

## Main declarations

* `Complex.WeightedAnalytic.quotSeq`, `IsWeightSeq`, `IsLogConvexSeq`, `IsLogConvexWeightSeq`,
  `IsLCWeightSeq`, `HasModerateGrowth`, `SeqPreceq`, `SeqEquiv`, `SeqTriangle`, `scaleSeq`,
  `gevreySeq`, `assocFun`, `seqWeight`, `seqDiskWeight`.
* `Complex.WeightedAnalytic.IsWeightSeq.continuous_assocFun`,
  `IsLogConvexWeightSeq.isGreatest_pow_mul_seqWeight`,
  `IsLogConvexWeightSeq.eq_iSup_pow_mul_seqWeight`.
* Examples: `isLCWeightSeq_gevreyOne`, `not_isWeightSeq_const_one`.

## References

* Gerhard Schindl, *The differentiation and integration operator on weighted spaces of analytic
  functions in the weight sequence setting*, arXiv:2610.11902 (2026) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Filter Finset Set Topology

namespace Complex.WeightedAnalytic

/-! ### Section 1: Quotient Sequence and Basic Predicates -/

/-- Consecutive ratios $\mu_p = M_p / M_{p-1}$ for $p \ge 1$, with $\mu_0 = 1$. -/
@[expose] def quotSeq (M : ℕ → ℝ) (p : ℕ) : ℝ := if p = 0 then 1 else M p / M (p - 1)

theorem quotSeq_def (M : ℕ → ℝ) (p : ℕ) :
    quotSeq M p = if p = 0 then 1 else M p / M (p - 1) := rfl

@[simp, grind =] theorem quotSeq_zero (M : ℕ → ℝ) : quotSeq M 0 = 1 := rfl

@[simp, grind =] theorem quotSeq_succ (M : ℕ → ℝ) (p : ℕ) :
    quotSeq M (p + 1) = M (p + 1) / M p := by simp [quotSeq]

theorem quotSeq_of_pos (M : ℕ → ℝ) {p : ℕ} (hp : 1 ≤ p) : quotSeq M p = M p / M (p - 1) := by
  simp [quotSeq, show p ≠ 0 by omega]

/-- A positive normalized sequence $M$ with $M_p^{1/p} \to \infty$ as $p \to \infty$. -/
@[expose] def IsWeightSeq (M : ℕ → ℝ) : Prop :=
  (∀ p, 0 < M p) ∧ M 0 = 1 ∧ Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop

theorem isWeightSeq_iff (M : ℕ → ℝ) : IsWeightSeq M ↔
    (∀ p, 0 < M p) ∧ M 0 = 1 ∧ Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := Iff.rfl

namespace IsWeightSeq
variable {M : ℕ → ℝ}
lemma pos (hM : IsWeightSeq M) (p : ℕ) : 0 < M p := hM.1 p

lemma zero_eq (hM : IsWeightSeq M) : M 0 = 1 := hM.2.1

lemma ne_zero (hM : IsWeightSeq M) (p : ℕ) : M p ≠ 0 := (hM.pos p).ne'

lemma tendsto_root (hM : IsWeightSeq M) :
    Tendsto (fun p : ℕ ↦ (M p) ^ ((p : ℝ)⁻¹)) atTop atTop := hM.2.2
end IsWeightSeq

/-- A positive sequence satisfying $M_p^2 \le M_{p-1} M_{p+1}$ for all $p \ge 1$. -/
@[expose] def IsLogConvexSeq (M : ℕ → ℝ) : Prop :=
  (∀ p, 0 < M p) ∧ ∀ p ≥ 1, M p ^ 2 ≤ M (p - 1) * M (p + 1)

theorem isLogConvexSeq_iff (M : ℕ → ℝ) :
    IsLogConvexSeq M ↔ (∀ p, 0 < M p) ∧ ∀ p ≥ 1, M p ^ 2 ≤ M (p - 1) * M (p + 1) := Iff.rfl

namespace IsLogConvexSeq
variable {M : ℕ → ℝ}
lemma pos (hM : IsLogConvexSeq M) (p : ℕ) : 0 < M p := hM.1 p

lemma ne_zero (hM : IsLogConvexSeq M) (p : ℕ) : M p ≠ 0 := (hM.pos p).ne'

lemma sq_le (hM : IsLogConvexSeq M) {p : ℕ} (hp : 1 ≤ p) :
    M p ^ 2 ≤ M (p - 1) * M (p + 1) := hM.2 p hp

lemma quotSeq_pos (hM : IsLogConvexSeq M) (p : ℕ) : 0 < quotSeq M p := by
  cases p with | zero => simp | succ n => rw [quotSeq_succ]; exact div_pos (hM.pos _) (hM.pos _)

theorem monotoneOn_quotSeq (hM : IsLogConvexSeq M) : MonotoneOn (quotSeq M) (Set.Ici 1) := by
  have hstep : ∀ n ≥ 1, quotSeq M n ≤ quotSeq M (n + 1) := fun n hn ↦ by
    rw [quotSeq_of_pos M hn, quotSeq_succ, div_le_div_iff₀ (hM.pos (n - 1)) (hM.pos n), ← sq]
    simpa [mul_comm] using hM.sq_le hn
  intro a ha b hb hab; have ha1 : 1 ≤ a := ha; clear hb
  induction hab with
  | refl => exact le_rfl
  | @step m hm ih => exact ih.trans (hstep m (le_trans ha1 hm))
end IsLogConvexSeq

/-- A positive sequence with monotone ratios on `Set.Ici 1` is log-convex. -/
theorem isLogConvexSeq_of_monotoneOn_quotSeq {M : ℕ → ℝ} (hpos : ∀ p, 0 < M p)
    (hmono : MonotoneOn (quotSeq M) (Set.Ici 1)) : IsLogConvexSeq M := by
  refine ⟨hpos, fun p hp ↦ ?_⟩
  have hle := hmono hp (Nat.le_trans hp (Nat.le_succ p)) (Nat.le_succ p)
  rw [quotSeq_of_pos M hp, quotSeq_succ, div_le_div_iff₀ (hpos (p - 1)) (hpos p), ← sq] at hle
  simpa [mul_comm] using hle

/-- Telescoping product of ratios over `Finset.Ioc p q`. -/
theorem mul_prod_Ioc_quotSeq {M : ℕ → ℝ} (hM : ∀ k, M k ≠ 0) {p q : ℕ} (hpq : p ≤ q) :
    M p * ∏ i ∈ Finset.Ioc p q, quotSeq M i = M q := by
  induction hpq with | refl => simp | @step m hm ih =>
    rw [Finset.prod_Ioc_succ_top hm, ← mul_assoc, ih, quotSeq_succ, mul_div_cancel₀ _ (hM m)]

/-- Ratio-product representation of `M p` when `M 0 = 1`. -/
theorem prod_quotSeq_eq {M : ℕ → ℝ} (hM : ∀ p, M p ≠ 0) (h0 : M 0 = 1) (p : ℕ) :
    ∏ i ∈ Finset.Icc 1 p, quotSeq M i = M p := by
  rw [show Finset.Icc 1 p = Finset.Ioc 0 p by ext k; simp [Nat.succ_le_iff]]
  simpa [h0] using mul_prod_Ioc_quotSeq hM (Nat.zero_le p)

private lemma rpow_inv_nat_pow {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p) :
    (x ^ p) ^ ((p : ℝ)⁻¹) = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    Real.rpow_one]

private lemma rpow_inv_nat_pow_right {x : ℝ} (hx : 0 ≤ x) {p : ℕ} (hp : 1 ≤ p) :
    (x ^ ((p : ℝ)⁻¹)) ^ p = x := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)),
    Real.rpow_one]

/-- For a normalized log-convex sequence, $M_p^{1/p} \le \mu_p$ for $p \ge 1$. -/
theorem IsLogConvexSeq.root_le_quotSeq {M : ℕ → ℝ} (hM : IsLogConvexSeq M) (h0 : M 0 = 1)
    {p : ℕ} (hp : 1 ≤ p) : (M p) ^ ((p : ℝ)⁻¹) ≤ quotSeq M p := by
  have hle : M p ≤ (quotSeq M p) ^ p := by
    rw [← prod_quotSeq_eq hM.ne_zero h0 p]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ (hM.quotSeq_pos i).le) fun i hi ↦
      hM.monotoneOn_quotSeq (Finset.mem_Icc.mp hi).1 hp (Finset.mem_Icc.mp hi).2).trans_eq
      (by simp [Nat.card_Icc])
  exact (Real.rpow_le_rpow (hM.pos p).le hle (by positivity)).trans_eq
    (rpow_inv_nat_pow (hM.quotSeq_pos p).le hp)

/-- A sequence that is both a weight sequence and log-convex. -/
@[expose] def IsLogConvexWeightSeq (M : ℕ → ℝ) : Prop := IsWeightSeq M ∧ IsLogConvexSeq M

theorem isLogConvexWeightSeq_iff (M : ℕ → ℝ) :
    IsLogConvexWeightSeq M ↔ IsWeightSeq M ∧ IsLogConvexSeq M := Iff.rfl

namespace IsLogConvexWeightSeq
variable {M : ℕ → ℝ}
lemma isWeightSeq (hM : IsLogConvexWeightSeq M) : IsWeightSeq M := hM.1

lemma isLogConvexSeq (hM : IsLogConvexWeightSeq M) : IsLogConvexSeq M := hM.2

lemma pos (hM : IsLogConvexWeightSeq M) (p : ℕ) : 0 < M p := hM.1.pos p

lemma ne_zero (hM : IsLogConvexWeightSeq M) (p : ℕ) : M p ≠ 0 := hM.1.ne_zero p

lemma zero_eq (hM : IsLogConvexWeightSeq M) : M 0 = 1 := hM.1.zero_eq

lemma quotSeq_pos (hM : IsLogConvexWeightSeq M) (p : ℕ) : 0 < quotSeq M p := hM.2.quotSeq_pos p

lemma monotoneOn_quotSeq (hM : IsLogConvexWeightSeq M) : MonotoneOn (quotSeq M) (Set.Ici 1) :=
  hM.2.monotoneOn_quotSeq

theorem tendsto_quotSeq (hM : IsLogConvexWeightSeq M) : Tendsto (quotSeq M) atTop atTop :=
  tendsto_atTop_mono' atTop
    (eventually_atTop.mpr ⟨1, fun _ hp ↦ hM.2.root_le_quotSeq hM.zero_eq hp⟩) hM.1.tendsto_root
end IsLogConvexWeightSeq

/-- A log-convex weight sequence additionally normalized by $1 \le M_1$. -/
@[expose] def IsLCWeightSeq (M : ℕ → ℝ) : Prop := IsLogConvexWeightSeq M ∧ 1 ≤ M 1

theorem isLCWeightSeq_iff (M : ℕ → ℝ) :
    IsLCWeightSeq M ↔ IsLogConvexWeightSeq M ∧ 1 ≤ M 1 := Iff.rfl

namespace IsLCWeightSeq
variable {M : ℕ → ℝ}
lemma isLogConvexWeightSeq (hM : IsLCWeightSeq M) : IsLogConvexWeightSeq M := hM.1

lemma isWeightSeq (hM : IsLCWeightSeq M) : IsWeightSeq M := hM.1.isWeightSeq

lemma isLogConvexSeq (hM : IsLCWeightSeq M) : IsLogConvexSeq M := hM.1.isLogConvexSeq

lemma one_le_one (hM : IsLCWeightSeq M) : 1 ≤ M 1 := hM.2

theorem one_le_quotSeq (hM : IsLCWeightSeq M) (p : ℕ) : 1 ≤ quotSeq M p := by
  cases p with | zero => simp | succ n =>
    have h1 : 1 ≤ quotSeq M 1 := by rw [quotSeq_succ, hM.1.zero_eq, div_one]; exact hM.2
    exact h1.trans (hM.1.monotoneOn_quotSeq (le_rfl : 1 ≤ 1) (Nat.succ_pos n) (Nat.succ_pos n))
end IsLCWeightSeq

/-! ### Section 2: Moderate Growth, Growth Relations, Scaling, and Gevrey Scale -/

/-- Moderate growth (mg): $\exists C \ge 1,\ \forall p, q,\ M_{p+q} \le C^{p+q+1} M_p M_q$. -/
@[expose] def HasModerateGrowth (M : ℕ → ℝ) : Prop :=
  ∃ C ≥ (1 : ℝ), ∀ p q : ℕ, M (p + q) ≤ C ^ (p + q + 1) * M p * M q

theorem hasModerateGrowth_iff (M : ℕ → ℝ) :
    HasModerateGrowth M ↔ ∃ C ≥ (1 : ℝ), ∀ p q : ℕ, M (p + q) ≤ C ^ (p + q + 1) * M p * M q :=
  Iff.rfl

/-- Growth domination $M \preceq N$: $\exists C > 0,\ \forall p \ge 1,\ (M_p / N_p)^{1/p} \le C$. -/
@[expose] def SeqPreceq (M N : ℕ → ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ p ≥ 1, (M p / N p) ^ ((p : ℝ)⁻¹) ≤ C

theorem seqPreceq_iff (M N : ℕ → ℝ) :
    SeqPreceq M N ↔ ∃ C > (0 : ℝ), ∀ p ≥ 1, (M p / N p) ^ ((p : ℝ)⁻¹) ≤ C := Iff.rfl

theorem SeqPreceq.refl (M : ℕ → ℝ) : SeqPreceq M M := ⟨1, zero_lt_one, fun p hp ↦ by
  by_cases h : M p = 0
  · simp [h, Real.zero_rpow (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp hp)))]
  · simp [div_self h]⟩

theorem SeqPreceq.trans {M N K : ℕ → ℝ} (hMN : SeqPreceq M N) (hNK : SeqPreceq N K)
    (hM : ∀ p, 0 < M p) (hN : ∀ p, 0 < N p) (hK : ∀ p, 0 < K p) : SeqPreceq M K := by
  obtain ⟨C₁, hC₁, h1⟩ := hMN; obtain ⟨C₂, hC₂, h2⟩ := hNK
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun p hp ↦ ?_⟩
  rw [show M p / K p = (M p / N p) * (N p / K p) by field_simp [(hN p).ne', (hK p).ne'],
    Real.mul_rpow (div_nonneg (hM p).le (hN p).le) (div_nonneg (hN p).le (hK p).le)]
  exact mul_le_mul (h1 p hp) (h2 p hp)
    (Real.rpow_nonneg (div_nonneg (hN p).le (hK p).le) _) hC₁.le

/-- Growth equivalence $M \approx N$: mutual growth domination $M \preceq N \land N \preceq M$. -/
@[expose] def SeqEquiv (M N : ℕ → ℝ) : Prop := SeqPreceq M N ∧ SeqPreceq N M

theorem seqEquiv_iff (M N : ℕ → ℝ) :
    SeqEquiv M N ↔ SeqPreceq M N ∧ SeqPreceq N M := Iff.rfl

namespace SeqEquiv
theorem refl (M : ℕ → ℝ) : SeqEquiv M M := ⟨SeqPreceq.refl M, SeqPreceq.refl M⟩

theorem symm {M N : ℕ → ℝ} (h : SeqEquiv M N) : SeqEquiv N M := ⟨h.2, h.1⟩

theorem trans {M N K : ℕ → ℝ} (hMN : SeqEquiv M N) (hNK : SeqEquiv N K)
    (hM : ∀ p, 0 < M p) (hN : ∀ p, 0 < N p) (hK : ∀ p, 0 < K p) : SeqEquiv M K :=
  ⟨hMN.1.trans hNK.1 hM hN hK, hNK.2.trans hMN.2 hK hN hM⟩
end SeqEquiv

/-- Strict growth domination $M \triangleleft N$: $(M_p / N_p)^{1/p} \to 0$ as $p \to \infty$. -/
@[expose] def SeqTriangle (M N : ℕ → ℝ) : Prop :=
  Tendsto (fun p : ℕ ↦ (M p / N p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0)

theorem seqTriangle_iff (M N : ℕ → ℝ) :
    SeqTriangle M N ↔ Tendsto (fun p : ℕ ↦ (M p / N p) ^ ((p : ℝ)⁻¹)) atTop (𝓝 0) := Iff.rfl

/-- Exponentially scaled sequence $p \mapsto c^p M_p$. -/
@[expose] def scaleSeq (M : ℕ → ℝ) (c : ℝ) (p : ℕ) : ℝ := c ^ p * M p

@[simp, grind =] theorem scaleSeq_apply (M : ℕ → ℝ) (c : ℝ) (p : ℕ) :
    scaleSeq M c p = c ^ p * M p := rfl

/-- The Gevrey sequence $G^s_p = (p!)^s$. -/
@[expose] def gevreySeq (s : ℝ) (p : ℕ) : ℝ := ((p.factorial : ℝ)) ^ s

@[simp, grind =] theorem gevreySeq_apply (s : ℝ) (p : ℕ) :
    gevreySeq s p = ((p.factorial : ℝ)) ^ s := rfl

theorem gevreySeq_one_eq_factorial (p : ℕ) : gevreySeq 1 p = (p.factorial : ℝ) := by simp

theorem quotSeq_gevreySeq (s : ℝ) {p : ℕ} (hp : 1 ≤ p) : quotSeq (gevreySeq s) p = (p : ℝ) ^ s := by
  cases p with | zero => omega | succ n =>
    rw [quotSeq_succ, gevreySeq_apply, gevreySeq_apply, Nat.factorial_succ, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), mul_div_cancel_right₀]; positivity

private lemma pow_sub_le_factorial (k p : ℕ) (hk : k ≤ p) : k ^ (p - k) ≤ p.factorial := by
  induction p with
  | zero => simp [Nat.le_zero.mp hk]
  | succ n ih =>
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [Nat.sub_self, pow_zero]; exact Nat.factorial_pos _
    · rw [Nat.succ_sub (Nat.lt_succ_iff.mp hlt), pow_succ, Nat.factorial_succ, mul_comm (n + 1)]
      exact Nat.mul_le_mul (ih (Nat.lt_succ_iff.mp hlt)) hlt.le

theorem isLCWeightSeq_gevreySeq {s : ℝ} (hs : 0 < s) : IsLCWeightSeq (gevreySeq s) := by
  have hpos : ∀ p, 0 < gevreySeq s p :=
    fun p ↦ Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos p)) s
  have hmono : MonotoneOn (quotSeq (gevreySeq s)) (Set.Ici 1) := fun a ha b _ hab ↦ by
    rw [quotSeq_gevreySeq s ha, quotSeq_gevreySeq s (ha.trans hab)]
    exact Real.rpow_le_rpow (Nat.cast_nonneg a) (Nat.cast_le.mpr hab) hs.le
  refine ⟨⟨⟨hpos, by simp, tendsto_atTop_atTop.mpr fun B ↦ ?_⟩,
    isLogConvexSeq_of_monotoneOn_quotSeq hpos hmono⟩, by simp⟩
  set m : ℕ := Nat.ceil ((max B 1) ^ (2 / s)) + 1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm_ge : (max B 1) ^ (2 / s) ≤ m := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  refine ⟨2 * m, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hexp : (1 / 2 : ℝ) ≤ ((p - m : ℕ) : ℝ) / p := by
    rw [le_div_iff₀ hp_pos, one_div, inv_mul_eq_div, div_le_iff₀ zero_lt_two]
    exact_mod_cast (by omega : p ≤ (p - m) * 2)
  have hfac : (m : ℝ) ^ (p - m) ≤ (p.factorial : ℝ) := by
    exact_mod_cast pow_sub_le_factorial m p (by omega)
  have hpow_fac : (m : ℝ) ^ (1 / 2 : ℝ) ≤ (p.factorial : ℝ) ^ ((p : ℝ)⁻¹) :=
    (Real.rpow_le_rpow_of_exponent_le hm1 hexp).trans <|
      (by rw [← Real.rpow_natCast (m : ℝ), ← Real.rpow_mul (by positivity), div_eq_mul_inv] :
        (m : ℝ) ^ (((p - m : ℕ) : ℝ) / p) = ((m : ℝ) ^ (p - m)) ^ ((p : ℝ)⁻¹)).symm ▸
      Real.rpow_le_rpow (by positivity) hfac (by positivity)
  have hm_rpow : max B 1 ≤ (m : ℝ) ^ (s / 2) := by
    simpa [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ max B 1),
      show (2 / s) * (s / 2) = 1 by field_simp [hs.ne']] using
      Real.rpow_le_rpow (by positivity) hm_ge (div_nonneg hs.le zero_le_two)
  calc B ≤ max B 1 := le_max_left B 1
    _ ≤ (m : ℝ) ^ (s / 2) := hm_rpow
    _ = ((m : ℝ) ^ (1 / 2 : ℝ)) ^ s := by
        rw [← Real.rpow_mul (by positivity), one_div, inv_mul_eq_div]
    _ ≤ ((p.factorial : ℝ) ^ ((p : ℝ)⁻¹)) ^ s := Real.rpow_le_rpow (by positivity) hpow_fac hs.le
    _ = (gevreySeq s p) ^ ((p : ℝ)⁻¹) := by
        rw [gevreySeq_apply, ← Real.rpow_mul (Nat.cast_nonneg _),
          ← Real.rpow_mul (Nat.cast_nonneg _), mul_comm]

/-! ### Section 3: Associated Weight Function, Induced Weights, and Komatsu Duality -/

/-- Komatsu associated weight function $\omega_M(t) = \sup_p \log(M_0 t^p / M_p)$ for $t > 0$,
and $0$ for $t \le 0$. -/
@[expose] def assocFun (M : ℕ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else ⨆ p : ℕ, Real.log (M 0 * t ^ p / M p)

theorem assocFun_def (M : ℕ → ℝ) (t : ℝ) :
    assocFun M t = if t ≤ 0 then 0 else ⨆ p : ℕ, Real.log (M 0 * t ^ p / M p) := rfl

@[simp, grind =] theorem assocFun_of_nonpos (M : ℕ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    assocFun M t = 0 := by simp [assocFun, ht]

theorem assocFun_zero (M : ℕ → ℝ) : assocFun M 0 = 0 := assocFun_of_nonpos M le_rfl

theorem assocFun_of_pos (M : ℕ → ℝ) {t : ℝ} (ht : 0 < t) :
    assocFun M t = ⨆ p : ℕ, Real.log (M 0 * t ^ p / M p) := by simp [assocFun, not_le.mpr ht]

/-- The radial entire-function weight $v_M(t) = e^{-\omega_M(t)}$. -/
@[expose] def seqWeight (M : ℕ → ℝ) (t : ℝ) : ℝ := Real.exp (-assocFun M t)

@[simp, grind =] theorem seqWeight_apply (M : ℕ → ℝ) (t : ℝ) :
    seqWeight M t = Real.exp (-assocFun M t) := rfl

theorem seqWeight_pos (M : ℕ → ℝ) (t : ℝ) : 0 < seqWeight M t := Real.exp_pos _

theorem neg_log_seqWeight (M : ℕ → ℝ) (t : ℝ) : -Real.log (seqWeight M t) = assocFun M t := by
  simp [seqWeight]

/-- The radial unit-disc weight $v_{M,\mathbb{D}}(t) = e^{-\omega_M(1/(1-t))}$. -/
@[expose] def seqDiskWeight (M : ℕ → ℝ) (t : ℝ) : ℝ := Real.exp (-assocFun M (1 / (1 - t)))

@[simp, grind =] theorem seqDiskWeight_apply (M : ℕ → ℝ) (t : ℝ) :
    seqDiskWeight M t = Real.exp (-assocFun M (1 / (1 - t))) := rfl

theorem seqDiskWeight_pos (M : ℕ → ℝ) (t : ℝ) : 0 < seqDiskWeight M t := Real.exp_pos _

theorem seqDiskWeight_eq_seqWeight (M : ℕ → ℝ) (t : ℝ) :
    seqDiskWeight M t = seqWeight M (1 / (1 - t)) := rfl

namespace IsWeightSeq
variable {M : ℕ → ℝ}

theorem assocFun_bddAbove (hM : IsWeightSeq M) {t : ℝ} (ht : 0 < t) :
    BddAbove (Set.range fun p : ℕ ↦ Real.log (M 0 * t ^ p / M p)) := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hM.tendsto_root t
  let f : ℕ → ℝ := fun k ↦ |Real.log (M 0 * t ^ k / M k)|
  refine ⟨∑ k ∈ Finset.range (max N 1), f k, fun _ ⟨p, hp⟩ ↦ hp ▸ ?_⟩
  by_cases hlt : p < max N 1
  · exact (le_abs_self _).trans
      (Finset.single_le_sum (f := f) (fun _ _ ↦ abs_nonneg _) (Finset.mem_range.mpr hlt))
  · have h1 := pow_le_pow_left₀ ht.le (hN p (le_trans (le_max_left N 1) (not_lt.mp hlt))) p
    rw [rpow_inv_nat_pow_right (hM.pos p).le (le_trans (le_max_right N 1) (not_lt.mp hlt))] at h1
    dsimp only; rw [hM.zero_eq, one_mul]
    exact (Real.log_nonpos (div_nonneg (pow_nonneg ht.le p) (hM.pos p).le)
      ((div_le_one (hM.pos p)).mpr h1)).trans (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

theorem assocFun_nonneg (hM : IsWeightSeq M) (t : ℝ) : 0 ≤ assocFun M t := by
  by_cases ht : t ≤ 0
  · rw [assocFun_of_nonpos M ht]
  · push Not at ht; rw [assocFun_of_pos M ht]
    simpa [hM.zero_eq] using le_ciSup (hM.assocFun_bddAbove ht) 0

theorem le_assocFun (hM : IsWeightSeq M) {t : ℝ} (ht : 0 < t) (p : ℕ) :
    Real.log (M 0 * t ^ p / M p) ≤ assocFun M t := by
  rw [assocFun_of_pos M ht]; exact le_ciSup (hM.assocFun_bddAbove ht) p

theorem pow_mul_seqWeight_le (hM : IsWeightSeq M) {t : ℝ} (ht : 0 ≤ t) (p : ℕ) :
    t ^ p * seqWeight M t ≤ M p := by
  rcases eq_or_lt_of_le ht with rfl | htpos
  · cases p with | zero => simp [hM.zero_eq] | succ n => simp [(hM.pos (n + 1)).le]
  · have hlog := hM.le_assocFun htpos p; rw [hM.zero_eq, one_mul] at hlog
    have hexp : t ^ p / M p ≤ Real.exp (assocFun M t) :=
      (Real.exp_log (div_pos (pow_pos htpos p) (hM.pos p))) ▸ Real.exp_le_exp.mpr hlog
    rw [seqWeight_apply, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [(div_le_iff₀ (hM.pos p)).mp hexp]

theorem monotoneOn_assocFun (hM : IsWeightSeq M) : MonotoneOn (assocFun M) (Set.Ici 0) := by
  intro s hs t _ hst
  rcases eq_or_lt_of_le hs with rfl | hspos
  · rw [assocFun_zero]; exact hM.assocFun_nonneg t
  · rw [assocFun_of_pos M hspos]
    refine ciSup_le fun p ↦ (Real.log_le_log (by positivity [hM.pos 0, hM.pos p]) ?_).trans
      (hM.le_assocFun (lt_of_lt_of_le hspos hst) p)
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hspos.le hst p) (hM.pos 0).le) (hM.pos p).le

theorem antitoneOn_seqWeight (hM : IsWeightSeq M) : AntitoneOn (seqWeight M) (Set.Ici 0) :=
  fun _ hs _ ht hst ↦ Real.exp_le_exp.mpr (neg_le_neg (hM.monotoneOn_assocFun hs ht hst))

theorem tendsto_assocFun_atTop (hM : IsWeightSeq M) : Tendsto (assocFun M) atTop atTop := by
  refine tendsto_atTop_mono' atTop (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    (Real.tendsto_log_atTop.atTop_add (tendsto_const_nhds (x := -Real.log (M 1))))
  have htpos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have h1 := hM.le_assocFun htpos 1
  rw [hM.zero_eq, one_mul, pow_one, Real.log_div htpos.ne' (hM.ne_zero 1)] at h1; linarith

theorem convexOn_assocFun_exp (hM : IsWeightSeq M) :
    ConvexOn ℝ Set.univ (fun u : ℝ ↦ assocFun M (Real.exp u)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only; rw [assocFun_of_pos M (Real.exp_pos _)]; refine ciSup_le fun p ↦ ?_
  have hsimp : ∀ u : ℝ, Real.log (M 0 * (Real.exp u) ^ p / M p) =
      (p : ℝ) * u - Real.log (M p) := fun u ↦ by
    rw [hM.zero_eq, one_mul, ← Real.exp_natCast_mul,
      Real.log_div (Real.exp_ne_zero _) (hM.ne_zero p),
      Real.log_exp]
  rw [hsimp (a • x + b • y), smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have hx := hM.le_assocFun (Real.exp_pos x) p; rw [hsimp x] at hx
  have hy := hM.le_assocFun (Real.exp_pos y) p; rw [hsimp y] at hy
  exact (by linear_combination Real.log (M p) * hab : (p : ℝ) * (a * x + b * y) - Real.log (M p) =
    a * ((p : ℝ) * x - Real.log (M p)) + b * ((p : ℝ) * y - Real.log (M p))) ▸
    add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)

theorem exists_pos_assocFun_eq_zero (hM : IsWeightSeq M) :
    ∃ δ > (0 : ℝ), ∀ t ≤ δ, assocFun M t = 0 := by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp hM.tendsto_root 1
  let f : ℕ → ℝ := fun k ↦ ((M k) ^ ((k : ℝ)⁻¹))⁻¹
  set S : ℝ := 1 + ∑ k ∈ Finset.Ico 1 N, f k
  have hS : 1 ≤ S := le_add_of_nonneg_right
    (Finset.sum_nonneg fun k _ ↦ inv_nonneg.mpr (Real.rpow_nonneg (hM.pos k).le _))
  refine ⟨S⁻¹, inv_pos.mpr (zero_lt_one.trans_le hS), fun t ht ↦ ?_⟩
  by_cases ht0 : t ≤ 0
  · exact assocFun_of_nonpos M ht0
  · push Not at ht0; refine le_antisymm ?_ (hM.assocFun_nonneg t)
    rw [assocFun_of_pos M ht0]; refine ciSup_le fun p ↦ ?_
    cases p with | zero => simp [hM.zero_eq] | succ n =>
      have ht_le : t ≤ (M (n + 1)) ^ (((n + 1 : ℕ) : ℝ)⁻¹) := by
        by_cases hlt : n + 1 < N
        · have hs := Finset.single_le_sum (f := f) (fun k _ ↦ inv_nonneg.mpr
            (Real.rpow_nonneg (hM.pos k).le _)) (Finset.mem_Ico.mpr ⟨Nat.succ_pos n, hlt⟩)
          exact ht.trans ((inv_le_comm₀ (zero_lt_one.trans_le hS)
            (Real.rpow_pos_of_pos (hM.pos _) _)).mpr (by dsimp only [f] at hs; linarith))
        · exact ht.trans ((inv_le_one_of_one_le₀ hS).trans (hN (n + 1) (not_lt.mp hlt)))
      have hpow := pow_le_pow_left₀ ht0.le ht_le (n + 1)
      rw [rpow_inv_nat_pow_right (hM.pos (n + 1)).le (Nat.succ_pos n)] at hpow
      rw [hM.zero_eq, one_mul]
      exact Real.log_nonpos (div_nonneg (pow_nonneg ht0.le _) (hM.pos _).le)
        ((div_le_one (hM.pos _)).mpr hpow)

theorem continuous_assocFun (hM : IsWeightSeq M) : Continuous (assocFun M) := by
  have hg := continuousOn_univ.mp (hM.convexOn_assocFun_exp.continuousOn isOpen_univ)
  obtain ⟨δ, hδ, hzero⟩ := hM.exists_pos_assocFun_eq_zero
  refine continuous_iff_continuousAt.mpr fun t ↦ ?_
  by_cases ht : 0 < t
  · exact (hg.continuousAt.comp (Real.continuousAt_log ht.ne')).congr
      (Eventually.mono (Ioi_mem_nhds ht) fun x hx ↦ congrArg (assocFun M) (Real.exp_log hx))
  · exact (continuousAt_const (y := (0 : ℝ))).congr
      (Eventually.mono (Iio_mem_nhds (lt_of_le_of_lt (not_lt.mp ht) hδ)) fun x hx ↦
        (hzero x (le_of_lt hx)).symm)

lemma continuousOn_assocFun (hM : IsWeightSeq M) : ContinuousOn (assocFun M) (Set.Ici 0) :=
  hM.continuous_assocFun.continuousOn

lemma continuous_seqWeight (hM : IsWeightSeq M) : Continuous (seqWeight M) :=
  Real.continuous_exp.comp hM.continuous_assocFun.neg

theorem tendsto_pow_mul_seqWeight_zero (hM : IsWeightSeq M) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * seqWeight M t) atTop (𝓝 0) := by
  refine squeeze_zero' (eventually_atTop.mpr ⟨1, fun t ht ↦
    mul_nonneg (pow_nonneg (by linarith) k) (seqWeight_pos M t).le⟩)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    (tendsto_const_nhds.div_atTop tendsto_id : Tendsto (fun t : ℝ ↦ M (k + 1) / t) atTop (𝓝 0))
  rw [le_div_iff₀ (by linarith : (0 : ℝ) < t)]
  have h := hM.pow_mul_seqWeight_le (by linarith : (0 : ℝ) ≤ t) (k + 1)
  rwa [pow_succ, mul_right_comm] at h
end IsWeightSeq

namespace IsLogConvexWeightSeq
variable {M : ℕ → ℝ}

theorem assocFun_eq_zero_of_le_quotOne (hM : IsLogConvexWeightSeq M) {t : ℝ}
    (ht : t ≤ quotSeq M 1) : assocFun M t = 0 := by
  by_cases ht0 : t ≤ 0
  · exact assocFun_of_nonpos M ht0
  · push Not at ht0; refine le_antisymm ?_ (hM.isWeightSeq.assocFun_nonneg t)
    rw [assocFun_of_pos M ht0]; refine ciSup_le fun p ↦ ?_
    cases p with | zero => simp [hM.zero_eq] | succ n =>
      have hMp : t ^ (n + 1) ≤ M (n + 1) := by
        rw [← prod_quotSeq_eq hM.ne_zero hM.zero_eq (n + 1)]
        exact (by simp [Nat.card_Icc] : t ^ (n + 1) = ∏ _i ∈ Finset.Icc 1 (n + 1), t) ▸
          Finset.prod_le_prod₀ (fun _ _ ↦ ht0.le) fun i hi ↦ ht.trans (hM.monotoneOn_quotSeq
            (le_rfl : 1 ≤ 1) (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).1)
      rw [hM.zero_eq, one_mul]
      exact Real.log_nonpos (div_nonneg (pow_nonneg ht0.le _) (hM.pos _).le)
        ((div_le_one (hM.pos _)).mpr hMp)

theorem assocFun_eq_log_of_mem_Icc (hM : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p)
    {t : ℝ} (hlo : quotSeq M p ≤ t) (hhi : t ≤ quotSeq M (p + 1)) :
    assocFun M t = Real.log (M 0 * t ^ p / M p) := by
  have htpos : 0 < t := lt_of_lt_of_le (hM.quotSeq_pos p) hlo
  refine le_antisymm ?_ (hM.isWeightSeq.le_assocFun htpos p); rw [assocFun_of_pos M htpos]
  refine ciSup_le fun k ↦ Real.log_le_log (by positivity [hM.pos 0, hM.pos k]) ?_
  rw [hM.zero_eq, one_mul, one_mul, div_le_div_iff₀ (hM.pos k) (hM.pos p)]
  rcases le_total k p with hkp | hpk
  · have hprod : ∏ i ∈ Finset.Ioc k p, quotSeq M i ≤ t ^ (p - k) :=
      (Finset.prod_le_prod₀ (fun i _ ↦ (hM.quotSeq_pos i).le) fun i hi ↦
        (hM.monotoneOn_quotSeq (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le k)
          (Finset.mem_Ioc.mp hi).1)) hp (Finset.mem_Ioc.mp hi).2).trans hlo).trans_eq
        (by simp [Nat.card_Ioc])
    rw [← mul_prod_Ioc_quotSeq hM.ne_zero hkp]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (hM.pos k).le)
      (by positivity)).trans_eq (by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hkp, mul_comm])
  · have hprod : t ^ (k - p) ≤ ∏ i ∈ Finset.Ioc p k, quotSeq M i :=
      (by simp [Nat.card_Ioc] : t ^ (k - p) = ∏ _i ∈ Finset.Ioc p k, t) ▸
        Finset.prod_le_prod₀ (fun _ _ ↦ htpos.le) fun i hi ↦ hhi.trans (hM.monotoneOn_quotSeq
          (Nat.le_trans hp (Nat.le_succ p)) (le_trans hp (Finset.mem_Ioc.mp hi).1.le)
          (Finset.mem_Ioc.mp hi).1)
    rw [← mul_prod_Ioc_quotSeq hM.ne_zero hpk]
    exact (by rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hpk, mul_comm] :
      t ^ k * M p = t ^ p * (M p * t ^ (k - p))) ▸
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hprod (hM.pos p).le) (by positivity)

theorem seqWeight_eq_div_pow (hM : IsLogConvexWeightSeq M) {p : ℕ} (hp : 1 ≤ p)
    {t : ℝ} (hlo : quotSeq M p ≤ t) (hhi : t ≤ quotSeq M (p + 1)) :
    seqWeight M t = M p / t ^ p := by
  have htpos : 0 < t := lt_of_lt_of_le (hM.quotSeq_pos p) hlo
  rw [seqWeight_apply, hM.assocFun_eq_log_of_mem_Icc hp hlo hhi, hM.zero_eq, one_mul,
    Real.exp_neg, Real.exp_log (div_pos (pow_pos htpos p) (hM.pos p)), inv_div]

theorem isGreatest_pow_mul_seqWeight (hM : IsLogConvexWeightSeq M) (p : ℕ) :
    IsGreatest ((fun t : ℝ ↦ t ^ p * seqWeight M t) '' Set.Ici 0) (M p) := by
  refine ⟨?_, fun _ ⟨t, ht, h⟩ ↦ h ▸ hM.isWeightSeq.pow_mul_seqWeight_le ht p⟩
  cases p with | zero => exact ⟨0, le_rfl, by simp [hM.zero_eq]⟩ | succ n =>
    have hp : 1 ≤ n + 1 := Nat.succ_pos n
    refine ⟨quotSeq M (n + 1), (hM.quotSeq_pos (n + 1)).le, ?_⟩; dsimp only
    rw [hM.seqWeight_eq_div_pow hp le_rfl
        (hM.monotoneOn_quotSeq hp (Nat.le_trans hp (Nat.le_succ _)) (Nat.le_succ _)),
      mul_div_cancel₀ _ (pow_ne_zero _ (hM.quotSeq_pos (n + 1)).ne')]

theorem eq_iSup_pow_mul_seqWeight (hM : IsLogConvexWeightSeq M) (p : ℕ) :
    M p = ⨆ t : Set.Ici (0 : ℝ), (t : ℝ) ^ p * seqWeight M t := by
  have hset : Set.range (fun t : Set.Ici (0 : ℝ) ↦ (t : ℝ) ^ p * seqWeight M t) =
      (fun t : ℝ ↦ t ^ p * seqWeight M t) '' Set.Ici 0 := by ext y; simp
  rw [iSup, hset, (hM.isGreatest_pow_mul_seqWeight p).csSup_eq]
end IsLogConvexWeightSeq

/-! ### Section 4: Concrete Examples -/

/-- The Gevrey sequence `gevreySeq 1` (i.e., `p!`) is a normalized log-convex weight sequence. -/
theorem isLCWeightSeq_gevreyOne : IsLCWeightSeq (gevreySeq 1) := isLCWeightSeq_gevreySeq zero_lt_one

/-- The constant sequence `1` is not a weight sequence. -/
theorem not_isWeightSeq_const_one : ¬ IsWeightSeq (fun _ : ℕ ↦ (1 : ℝ)) := fun h ↦ by
  obtain ⟨N, hN⟩ := tendsto_atTop_atTop.mp h.tendsto_root 2
  have h1 := hN N le_rfl; norm_num at h1

end Complex.WeightedAnalytic
