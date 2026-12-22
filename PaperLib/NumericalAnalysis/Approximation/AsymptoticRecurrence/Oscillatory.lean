module

public import PaperLib.NumericalAnalysis.Approximation.AsymptoticRecurrence.LevinSidi
public import Mathlib.Basic.Complex.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Levin–Sidi Closure, Oscillatory Poincaré Pairs, and Sharpness Counterexamples

General closure and scaling operations for the Poincaré Levin–Sidi class `IsLevinSidiSeq`
(constants, eventual congruence, order monotonicity, scalar and ratio multiplication, real-power
weights $k^\alpha$, and alternating Poincaré series $(-1)^{s k} b(k)$), second-order recurrences for
oscillatory real parts $\mathrm{Re}(e^{i(\omega k + \varphi)} A(k))$ of complex Poincaré amplitude
expansions, and strictly nonvanishing counterexamples demonstrating that the unrestricted Poincaré
class $B^{(m)}$ fails sum closure $B^{(1)} + B^{(1)} \not\subseteq B^{(m)}$.

## Main declarations

* `AsymptoticRecurrence.isLevinSidiSeq_const`, `AsymptoticRecurrence.IsLevinSidiSeq.congr`,
  `AsymptoticRecurrence.IsLevinSidiSeq.mono`, `AsymptoticRecurrence.IsLevinSidiSeq.smul`,
  `AsymptoticRecurrence.IsLevinSidiSeq.mul_of_ratio_isAsymptoticInvPow`,
  `AsymptoticRecurrence.IsLevinSidiSeq.rpow_mul`,
  `AsymptoticRecurrence.isLevinSidiSeq_alternating_of_hasInvPowAsymptotic`: general closure,
  power-scaling, and alternating-series memberships for `IsLevinSidiSeq`.
* `AsymptoticRecurrence.HasComplexInvPowAsymptotic`,
  `AsymptoticRecurrence.isLevinSidiSeq_re_exp_mul_of_hasComplexInvPowAsymptotic`: order-$2$
  recurrences for oscillatory real parts of complex Poincaré amplitude expansions.
* `AsymptoticRecurrence.exists_isLevinSidiSeq_one_add_not_mem`,
  `AsymptoticRecurrence.exists_isLevinSidiSeq_add_not_mem`: strictly nonvanishing counterexamples
  separating unrestricted Poincaré $B^{(m)}$ from convergent/subfield $B^{(m)}$.

## References

* David Levin, *Behaviour Preserving Extensions of Univariate and Bivariate Functions*,
  arXiv:2410.09423 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AsymptoticRecurrence

open Filter Asymptotics
open scoped Topology

private lemma tendsto_inv_natCast_zero : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).congr (fun _ ↦ rfl)

private lemma tendsto_zpow_neg_one_zero :
    Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℤ)) Filter.atTop (𝓝 0) := by
  simpa only [zpow_neg_one] using tendsto_inv_natCast_zero

/-! ### 1. Closure and scaling properties of general Levin–Sidi sequences -/

/-- Every constant sequence `fun _ ↦ c` belongs to `IsLevinSidiSeq 1`. -/
theorem isLevinSidiSeq_const (c : ℝ) : IsLevinSidiSeq 1 (fun _ ↦ c) := by
  rw [isLevinSidiSeq_iff]
  refine ⟨fun _ _ ↦ 1, fun _ ↦ isAsymptoticInvPow_one, Eventually.of_forall fun _ ↦ ?_⟩
  simp only [Fin.sum_univ_one, one_mul]

/-- Congruence of `IsLevinSidiSeq` under `Filter.EventuallyEq Filter.atTop`. -/
theorem IsLevinSidiSeq.congr {m : ℕ} {a b : ℕ → ℝ} (ha : IsLevinSidiSeq m a)
    (hab : a =ᶠ[Filter.atTop] b) : IsLevinSidiSeq m b := by
  rw [isLevinSidiSeq_iff] at ha ⊢
  rcases ha with ⟨p, hp, hrec⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hab
  refine ⟨p, hp, ?_⟩
  filter_upwards [hrec, eventually_ge_atTop K] with k hk hkK
  rw [← hK (k + m) (by omega), hk]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [hK (k + i.val) (by omega)]

private lemma isLevinSidiSeq_succ {m : ℕ} {a : ℕ → ℝ} (ha : IsLevinSidiSeq m a) :
    IsLevinSidiSeq (m + 1) a := by
  rw [isLevinSidiSeq_iff] at ha ⊢
  rcases ha with ⟨p, hp, hrec⟩
  refine ⟨Fin.cons 0 (fun i k ↦ p i (k + 1)),
    Fin.cases isAsymptoticInvPow_zero (fun i ↦ (hp i).shift 1), ?_⟩
  filter_upwards [(tendsto_add_atTop_nat 1).eventually hrec] with k hk
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Pi.zero_apply, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ]
  rw [show k + (m + 1) = k + 1 + m by omega, hk]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [show k + (i.val + 1) = k + 1 + i.val by omega]

/-- Order monotonicity for `IsLevinSidiSeq`: if `m₁ ≤ m₂`, then `IsLevinSidiSeq m₁ a` implies
`IsLevinSidiSeq m₂ a`. -/
theorem IsLevinSidiSeq.mono {m₁ m₂ : ℕ} {a : ℕ → ℝ} (hm : m₁ ≤ m₂)
    (ha : IsLevinSidiSeq m₁ a) : IsLevinSidiSeq m₂ a := by
  induction hm with
  | refl => exact ha
  | step _ ih => exact isLevinSidiSeq_succ ih

/-- Scalar multiplication preserves `IsLevinSidiSeq m`. -/
theorem IsLevinSidiSeq.smul {m : ℕ} {a : ℕ → ℝ} (c : ℝ) (ha : IsLevinSidiSeq m a) :
    IsLevinSidiSeq m (fun k ↦ c * a k) := by
  rw [isLevinSidiSeq_iff] at ha ⊢
  rcases ha with ⟨p, hp, hrec⟩
  refine ⟨p, hp, ?_⟩
  filter_upwards [hrec] with k hk
  rw [hk, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma prod_ratio_mul_eq (r : ℕ → ℝ) (n d : ℕ)
    (hne : ∀ j < d, r (n + j) ≠ 0) :
    (∏ j ∈ Finset.range d, (r (n + j + 1) / r (n + j))) * r n = r (n + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.prod_range_succ, mul_right_comm, ih (fun j hj ↦ hne j (Nat.lt_succ_of_lt hj)),
      mul_div_cancel₀ _ (hne d (Nat.lt_succ_self d)), Nat.add_assoc]

private lemma isAsymptoticInvPow_prod_shift {ρ : ℕ → ℝ} (hρ : IsAsymptoticInvPow ρ)
    (s d : ℕ) :
    IsAsymptoticInvPow (fun k ↦ ∏ j ∈ Finset.range d, ρ (k + (s + j))) := by
  induction d with
  | zero =>
    simpa only [Finset.range_zero, Finset.prod_empty] using isAsymptoticInvPow_const 1
  | succ d ih =>
    have hmul := ih.mul (hρ.shift (s + d))
    refine hmul.congr (Eventually.of_forall fun k ↦ ?_)
    simp only [Pi.mul_apply, Finset.prod_range_succ]

/-- Multiplying an order-`m` Levin–Sidi sequence `w` by an eventually nonvanishing factor `r`
whose consecutive ratio `r (k + 1) / r k` lies in `IsAsymptoticInvPow` preserves
`IsLevinSidiSeq m`. -/
theorem IsLevinSidiSeq.mul_of_ratio_isAsymptoticInvPow {m : ℕ} {r w : ℕ → ℝ}
    (hr_ne : ∀ᶠ k in Filter.atTop, r k ≠ 0)
    (hr_rat : IsAsymptoticInvPow (fun k ↦ r (k + 1) / r k))
    (hw : IsLevinSidiSeq m w) :
    IsLevinSidiSeq m (fun k ↦ r k * w k) := by
  rw [isLevinSidiSeq_iff] at hw ⊢
  rcases hw with ⟨p, hp, hrec⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp hr_ne
  let ρ : ℕ → ℝ := fun k ↦ r (k + 1) / r k
  refine ⟨fun i k ↦ p i k * ∏ j ∈ Finset.range (m - i.val), ρ (k + (i.val + j)),
    fun i ↦ (hp i).mul (isAsymptoticInvPow_prod_shift hr_rat i.val (m - i.val)), ?_⟩
  filter_upwards [hrec, eventually_ge_atTop K] with k hk hkK
  rw [hk, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hprod : (∏ j ∈ Finset.range (m - i.val), ρ (k + (i.val + j))) * r (k + i.val) =
      r (k + m) := by
    have heq : (∏ j ∈ Finset.range (m - i.val), ρ (k + (i.val + j))) =
        ∏ j ∈ Finset.range (m - i.val), (r (k + i.val + j + 1) / r (k + i.val + j)) :=
      Finset.prod_congr rfl fun j _ ↦ by dsimp only [ρ]; rw [Nat.add_assoc k i.val j]
    rw [heq, prod_ratio_mul_eq r (k + i.val) (m - i.val) (fun j _ ↦ hK _ (by omega)),
      show k + i.val + (m - i.val) = k + m by omega]
  linear_combination p i k * w (k + i.val) * hprod.symm

/-- Multiplying an order-`m` Levin–Sidi sequence by `k ^ α` preserves `IsLevinSidiSeq m`. -/
theorem IsLevinSidiSeq.rpow_mul {m : ℕ} {w : ℕ → ℝ} (α : ℝ) (hw : IsLevinSidiSeq m w) :
    IsLevinSidiSeq m (fun k ↦ (k : ℝ) ^ α * w k) := by
  refine hw.mul_of_ratio_isAsymptoticInvPow ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    exact (Real.rpow_pos_of_pos (by positivity) α).ne'
  · refine (isAsymptoticInvPow_exp_mul_one_sub_inv_rpow 0 (-α)).congr ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (0 : ℝ) < (k : ℝ) := by positivity
    have hk1 : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [Real.exp_zero, one_mul,
      show 1 - 1 / ((k : ℝ) + 1) = (k : ℝ) / ((k + 1 : ℕ) : ℝ) by
        push_cast; field_simp [hk0.ne']; ring,
      Real.rpow_neg (by positivity), Real.div_rpow hk0.le hk1.le, inv_div]

/-- Any sequence `fun k ↦ (-1) ^ (s * k) * b k` where `b` admits a Poincaré expansion with
nonzero leading coefficient `c 0 ≠ 0` belongs to `IsLevinSidiSeq 1`. -/
theorem isLevinSidiSeq_alternating_of_hasInvPowAsymptotic {b : ℕ → ℝ} {r : ℤ} {c : ℕ → ℝ}
    (hb : HasInvPowAsymptotic b r c) (hc0 : c 0 ≠ 0) (s : ℕ) :
    IsLevinSidiSeq 1 (fun k ↦ (-1 : ℝ) ^ (s * k) * b k) := by
  have hb_tend : Tendsto (fun k : ℕ ↦ (k : ℝ) ^ (-r) * b k) Filter.atTop (𝓝 (c 0)) := by
    have hmul := hasInvPowAsymptotic_iff _ _ _ |>.mp ((hasInvPowAsymptotic_zpow (-r)).mul hb) 1
    simp only [Pi.mul_apply, neg_add_cancel, Finset.range_one, Finset.sum_singleton, zero_add,
      Nat.sub_zero, ↓reduceIte, one_mul, Nat.cast_zero, sub_zero, zpow_zero, mul_one,
      Nat.cast_one] at hmul
    simpa only [zero_add, sub_add_cancel] using
      (hmul.trans_tendsto tendsto_zpow_neg_one_zero).add_const (c 0)
  have hb_ls : IsLevinSidiSeq 1 b := by
    rw [isLevinSidiSeq_iff]
    have hbinv : IsAsymptoticInvPow b⁻¹ := isAsymptoticInvPow_iff _ |>.mpr ⟨-r, _, hb.inv hc0⟩
    have hb1 : IsAsymptoticInvPow (fun k ↦ b (k + 1)) :=
      (isAsymptoticInvPow_iff _ |>.mpr ⟨r, c, hb⟩).shift 1
    refine ⟨fun _ k ↦ b (k + 1) * (b k)⁻¹, fun _ ↦ hb1.mul hbinv, ?_⟩
    filter_upwards [hb_tend.eventually_ne hc0] with k hbk
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero]
    rw [mul_assoc, inv_mul_cancel₀ (right_ne_zero_of_mul hbk), mul_one]
  refine hb_ls.mul_of_ratio_isAsymptoticInvPow
    (Eventually.of_forall fun k ↦ pow_ne_zero _ (by norm_num)) ?_
  refine (isAsymptoticInvPow_const ((-1 : ℝ) ^ s)).congr (Eventually.of_forall fun k ↦ ?_)
  dsimp only
  rw [Nat.mul_succ, pow_add, mul_div_cancel_left₀ _ (pow_ne_zero _ (by norm_num))]

/-! ### 2. Oscillatory Poincaré pairs -/

/-- A complex sequence `A : ℕ → ℂ` admits a complex Poincaré inverse-power asymptotic expansion of
order `r : ℤ` with coefficients `c : ℕ → ℂ`. -/
def HasComplexInvPowAsymptotic (A : ℕ → ℂ) (r : ℤ) (c : ℕ → ℂ) : Prop :=
  ∀ N : ℕ, (fun k : ℕ ↦ A k - ∑ j ∈ Finset.range N, c j * (((k : ℝ) ^ (r - (j : ℤ)) : ℝ) : ℂ))
    =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ)))

/-- Unfolding formula for `AsymptoticRecurrence.HasComplexInvPowAsymptotic`. -/
theorem hasComplexInvPowAsymptotic_def (A : ℕ → ℂ) (r : ℤ) (c : ℕ → ℂ) :
    HasComplexInvPowAsymptotic A r c =
      ∀ N : ℕ, (fun k : ℕ ↦ A k - ∑ j ∈ Finset.range N, c j * (((k : ℝ) ^ (r - (j : ℤ)) : ℝ) : ℂ))
        =O[Filter.atTop] (fun k : ℕ ↦ (k : ℝ) ^ (r - (N : ℤ))) := rfl

private lemma hasInvPowAsymptotic_re_of_complex {A : ℕ → ℂ} {r : ℤ} {c : ℕ → ℂ}
    (hA : HasComplexInvPowAsymptotic A r c) :
    HasInvPowAsymptotic (fun k ↦ (A k).re) r (fun j ↦ (c j).re) := fun N ↦ by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hA N)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with k hk
  have hre : (A k).re - ∑ j ∈ Finset.range N, (c j).re * (k : ℝ) ^ (r - (j : ℤ)) =
      (A k - ∑ j ∈ Finset.range N, c j * (((k : ℝ) ^ (r - (j : ℤ)) : ℝ) : ℂ)).re := by
    simp only [Complex.sub_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
  rw [hre, Real.norm_eq_abs]; exact (Complex.abs_re_le_norm _).trans hk

private lemma hasInvPowAsymptotic_im_of_complex {A : ℕ → ℂ} {r : ℤ} {c : ℕ → ℂ}
    (hA : HasComplexInvPowAsymptotic A r c) :
    HasInvPowAsymptotic (fun k ↦ (A k).im) r (fun j ↦ (c j).im) := fun N ↦ by
  obtain ⟨C, hC⟩ := isBigO_iff.mp (hA N)
  refine isBigO_iff.mpr ⟨C, ?_⟩
  filter_upwards [hC] with k hk
  have him : (A k).im - ∑ j ∈ Finset.range N, (c j).im * (k : ℝ) ^ (r - (j : ℤ)) =
      (A k - ∑ j ∈ Finset.range N, c j * (((k : ℝ) ^ (r - (j : ℤ)) : ℝ) : ℂ)).im := by
    simp only [Complex.sub_im, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add]
  rw [him, Real.norm_eq_abs]; exact (Complex.abs_im_le_norm _).trans hk

/-- Any oscillatory real sequence `a k := (Complex.exp (Complex.I * (om * k + phi)) * A k).re`
associated to `HasComplexInvPowAsymptotic A r c` with `c 0 ≠ 0` and `Real.sin om ≠ 0` belongs to
`IsLevinSidiSeq 2`. -/
theorem isLevinSidiSeq_re_exp_mul_of_hasComplexInvPowAsymptotic
    {A : ℕ → ℂ} {r : ℤ} {c : ℕ → ℂ} (hA : HasComplexInvPowAsymptotic A r c)
    (hc0 : c 0 ≠ 0) {om : ℝ} (hom : Real.sin om ≠ 0) (phi : ℝ) :
    IsLevinSidiSeq 2
      (fun k : ℕ ↦ (Complex.exp (Complex.I * ((om * (k : ℝ) + phi : ℝ) : ℂ)) * A k).re) := by
  let are : ℕ → ℝ := fun k ↦ (A k).re; let aim : ℕ → ℝ := fun k ↦ (A k).im
  have hare := hasInvPowAsymptotic_re_of_complex hA
  have haim := hasInvPowAsymptotic_im_of_complex hA
  let D : ℕ → ℝ := fun k ↦ are k * are k + aim k * aim k
  have hcD : (c 0).re * (c 0).re + (c 0).im * (c 0).im ≠ 0 := by
    rcases not_and_or.mp (mt Complex.ext_iff.mpr hc0) with h | h
    · exact (add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg _)).ne'
    · exact (add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.mpr h)).ne'
  have hDinv_is : IsAsymptoticInvPow D⁻¹ :=
    ⟨_, _, ((hare.mul hare).add (haim.mul haim)).inv (by simpa using hcD)⟩
  have hare_is : IsAsymptoticInvPow are := ⟨r, _, hare⟩
  have haim_is : IsAsymptoticInvPow aim := ⟨r, _, haim⟩
  have hu1 : IsAsymptoticInvPow (fun k ↦ are (k + 1) * are k + aim (k + 1) * aim k) :=
    ((hare_is.shift 1).mul hare_is).add ((haim_is.shift 1).mul haim_is)
  have hu2 : IsAsymptoticInvPow (fun k ↦ aim (k + 1) * are k - are (k + 1) * aim k) :=
    ((haim_is.shift 1).mul hare_is).sub ((hare_is.shift 1).mul haim_is)
  let eom : ℂ := Complex.exp (Complex.I * (om : ℂ))
  let q : ℕ → ℂ := fun k ↦ eom * (A (k + 1) * star (A k) * (((D k)⁻¹ : ℝ) : ℂ))
  let qre : ℕ → ℝ := fun k ↦ (q k).re; let qim : ℕ → ℝ := fun k ↦ (q k).im
  have hqre_is : IsAsymptoticInvPow qre := by
    have hf : qre = fun k ↦ (eom.re * (are (k + 1) * are k + aim (k + 1) * aim k) -
        eom.im * (aim (k + 1) * are k - are (k + 1) * aim k)) * (D k)⁻¹ := by
      ext k; simp only [qre, q, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, are, aim]; ring
    rw [hf]; exact ((hu1.smul eom.re).sub (hu2.smul eom.im)).mul hDinv_is
  have hqim_is : IsAsymptoticInvPow qim := by
    have hf : qim = fun k ↦ (eom.re * (aim (k + 1) * are k - are (k + 1) * aim k) +
        eom.im * (are (k + 1) * are k + aim (k + 1) * aim k)) * (D k)⁻¹ := by
      ext k; simp only [qim, q, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, are, aim]; ring
    rw [hf]; exact ((hu2.smul eom.re).add (hu1.smul eom.im)).mul hDinv_is
  have hA_tendsto : Tendsto (fun k : ℕ ↦ (((k : ℝ) ^ (-r) : ℝ) : ℂ) * A k) atTop (𝓝 (c 0)) := by
    obtain ⟨C, hC⟩ := isBigO_iff.mp (hA 1)
    have hnorm : (fun k : ℕ ↦ (((k : ℝ) ^ (-r) : ℝ) : ℂ) * A k - c 0) =O[atTop]
        (fun k : ℕ ↦ (k : ℝ) ^ (-1 : ℤ)) := by
      refine isBigO_iff.mpr ⟨C, ?_⟩
      filter_upwards [hC, eventually_ge_atTop 1] with k hk hke
      have hk0 : (k : ℝ) ≠ 0 := by positivity
      have hsub : (((k : ℝ) ^ (-r) : ℝ) : ℂ) * A k - c 0 =
          (((k : ℝ) ^ (-r) : ℝ) : ℂ) * (A k - c 0 * (((k : ℝ) ^ r : ℝ) : ℂ)) := by
        rw [mul_sub, mul_left_comm, ← Complex.ofReal_mul, ← zpow_add₀ hk0, neg_add_cancel,
          zpow_zero, Complex.ofReal_one, mul_one]
      simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, sub_zero,
        Nat.cast_one] at hk
      rw [hsub, norm_mul, Complex.norm_real]
      calc ‖(k : ℝ) ^ (-r)‖ * ‖A k - c 0 * (((k : ℝ) ^ r : ℝ) : ℂ)‖
          ≤ ‖(k : ℝ) ^ (-r)‖ * (C * ‖(k : ℝ) ^ (r - 1)‖) :=
            mul_le_mul_of_nonneg_left hk (norm_nonneg _)
        _ = C * |(k : ℝ) ^ (-r) * (k : ℝ) ^ (r - 1)| := by
            simp only [Real.norm_eq_abs, abs_mul]; ring
        _ = C * ‖(k : ℝ) ^ (-1 : ℤ)‖ := by
            rw [← zpow_add₀ hk0, show -r + (r - 1) = (-1 : ℤ) by ring, Real.norm_eq_abs]
    simpa only [zero_add, sub_add_cancel] using
      (hnorm.trans_tendsto tendsto_zpow_neg_one_zero).add_const (c 0)
  have hA1_tendsto :
      Tendsto (fun k : ℕ ↦ (((k : ℝ) ^ (-r) : ℝ) : ℂ) * A (k + 1)) atTop (𝓝 (c 0)) := by
    have hratio : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) / (k : ℝ)) atTop (𝓝 1) := by
      refine Tendsto.congr' ?_ (by simpa using tendsto_const_nhds.add tendsto_inv_natCast_zero)
      filter_upwards [eventually_ge_atTop 1] with k hk
      push_cast; field_simp [(by positivity : (k : ℝ) ≠ 0)]
    have hrat := hratio.zpow₀ r (Or.inl one_ne_zero); rw [one_zpow] at hrat
    have hmul : Tendsto (fun k : ℕ ↦ (((((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ r : ℝ) : ℂ) *
        ((((k + 1 : ℕ) : ℝ) ^ (-r) : ℝ) : ℂ) * A (k + 1)) atTop (𝓝 ((1 : ℂ) * c 0)) := by
      simpa only [Function.comp_def, mul_assoc, Complex.ofReal_one] using
        (Complex.continuous_ofReal.continuousAt.tendsto.comp hrat).mul
          (hA_tendsto.comp (tendsto_add_atTop_nat 1))
    refine (hmul.congr' ?_).trans (by simp)
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hk0 : (k : ℝ) ≠ 0 := by positivity
    have hk10 : ((k + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hreal : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ r * ((k + 1 : ℕ) : ℝ) ^ (-r) = (k : ℝ) ^ (-r) := by
      rw [div_zpow, zpow_neg, zpow_neg]; field_simp [hk0, hk10]
    rw [← Complex.ofReal_mul, hreal]
  have hD_pos : ∀ᶠ k in atTop, D k ≠ 0 := by
    filter_upwards [hA_tendsto.eventually_ne hc0] with k hk heq
    have hsq : (A k).re * (A k).re + (A k).im * (A k).im = 0 := heq
    have hr0 : (A k).re = 0 := by nlinarith [mul_self_nonneg (A k).re, mul_self_nonneg (A k).im]
    have hi0 : (A k).im = 0 := by nlinarith [mul_self_nonneg (A k).re, mul_self_nonneg (A k).im]
    exact (right_ne_zero_of_mul hk) (Complex.ext hr0 hi0)
  have hnormSq : ∀ n : ℕ, A n * star (A n) = (D n : ℂ) := fun n ↦ by
    apply Complex.ext <;> simp [D, are, aim, Complex.mul_re, Complex.mul_im]; ring
  have hq_eq_div : ∀ n : ℕ, D n ≠ 0 → q n = eom * (A (n + 1) / A n) := fun n hDn ↦ by
    have hAn0 : A n ≠ 0 := fun h0 ↦ hDn (by simp [D, are, aim, h0])
    simp only [q]; congr 1; rw [eq_div_iff hAn0]
    calc A (n + 1) * star (A n) * (((D n)⁻¹ : ℝ) : ℂ) * A n
        = A (n + 1) * ((A n * star (A n)) * (((D n)⁻¹ : ℝ) : ℂ)) := by ring
      _ = A (n + 1) := by
          rw [hnormSq n, ← Complex.ofReal_mul, mul_inv_cancel₀ hDn, Complex.ofReal_one, mul_one]
  have hq_tendsto : Tendsto q atTop (𝓝 eom) := by
    have hdiv := (tendsto_const_nhds (x := eom)).mul (hA1_tendsto.div hA_tendsto hc0)
    rw [div_self hc0, mul_one] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hD_pos, eventually_ge_atTop 1] with k hDk hk
    have hkz : (((k : ℝ) ^ (-r) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (zpow_ne_zero (-r) (by positivity))
    dsimp only [Pi.div_apply]; rw [hq_eq_div k hDk, mul_div_mul_left _ _ hkz]
  have hqim_tendsto : Tendsto qim atTop (𝓝 (Real.sin om)) := by
    have heom : eom.im = Real.sin om := by
      simp [eom, mul_comm Complex.I _, Complex.exp_ofReal_mul_I_im]
    exact heom ▸ (Complex.continuous_im.continuousAt.tendsto.comp hq_tendsto)
  let a : ℕ → ℝ := fun k ↦ (Complex.exp (Complex.I * ((om * (k : ℝ) + phi : ℝ) : ℂ)) * A k).re
  let b : ℕ → ℝ := fun k ↦ (Complex.exp (Complex.I * ((om * (k : ℝ) + phi : ℝ) : ℂ)) * A k).im
  let p₀ : ℕ → ℝ := fun k ↦ -(qim (k + 1) * qim k + (qim (k + 1) * (qim k)⁻¹) * (qre k * qre k))
  let p₁ : ℕ → ℝ := fun k ↦ qre (k + 1) + (qim (k + 1) * (qim k)⁻¹) * qre k
  refine ⟨Fin.cons p₀ (Fin.cons p₁ finZeroElim), fun i ↦ ?_, ?_⟩
  · fin_cases i
    · exact ((hqim_is.shift 1 |>.mul hqim_is).add
        (((hqim_is.shift 1).mul (hqim_is.inv_of_tendsto_ne_zero hqim_tendsto hom)).mul
          (hqre_is.mul hqre_is))).neg
    · exact (hqre_is.shift 1).add
        (((hqim_is.shift 1).mul (hqim_is.inv_of_tendsto_ne_zero hqim_tendsto hom)).mul hqre_is)
  · filter_upwards [hD_pos, hqim_tendsto.eventually_ne hom,
      (tendsto_add_atTop_nat 1).eventually hD_pos] with k hDk hqimk hDk1
    have hstep : ∀ n : ℕ, D n ≠ 0 →
        Complex.exp (Complex.I * ((om * ((n + 1 : ℕ) : ℝ) + phi : ℝ) : ℂ)) * A (n + 1) =
          q n * (Complex.exp (Complex.I * ((om * (n : ℝ) + phi : ℝ) : ℂ)) * A n) := fun n hDn ↦ by
      have hAn0 : A n ≠ 0 := fun h0 ↦ hDn (by simp [D, are, aim, h0])
      have hexp : Complex.exp (Complex.I * ((om * ((n + 1 : ℕ) : ℝ) + phi : ℝ) : ℂ)) =
          eom * Complex.exp (Complex.I * ((om * (n : ℝ) + phi : ℝ) : ℂ)) := by
        simp only [eom, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hq_eq_div n hDn, hexp]; field_simp [hAn0]
    have ha1 : a (k + 1) = qre k * a k - qim k * b k := by
      have h := congrArg Complex.re (hstep k hDk); nth_rw 2 [Complex.mul_re] at h; exact h
    have hb1 : b (k + 1) = qim k * a k + qre k * b k := by
      have h := congrArg Complex.im (hstep k hDk); nth_rw 2 [Complex.mul_im] at h; linarith
    have ha2 : a (k + 2) = qre (k + 1) * a (k + 1) - qim (k + 1) * b (k + 1) := by
      have h := congrArg Complex.re (hstep (k + 1) hDk1); nth_rw 2 [Complex.mul_re] at h; exact h
    have hbk : b k = (qre k * a k - a (k + 1)) * (qim k)⁻¹ := by
      rw [ha1]; field_simp [hqimk]; ring
    change a (k + 2) = _
    simp only [Fin.sum_univ_two, Fin.val_zero, add_zero, Fin.val_one, Fin.cons_zero]
    change a (k + 2) = p₀ k * a k + p₁ k * a (k + 1)
    rw [ha2, hb1, hbk]; dsimp only [p₀, p₁]; field_simp [hqimk]; ring

/-! ### 3. Sharpness counterexample for unrestricted Poincaré expansions -/

/-- Strictly nonvanishing counterexample showing that for every `m : ℕ`, `B^{(1)} + B^{(1)}` is not
contained in `IsLevinSidiSeq m`. -/
theorem exists_isLevinSidiSeq_one_add_not_mem (m : ℕ) :
    ∃ a b : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, b k ≠ 0) ∧ (∀ k, 0 < (a + b) k) ∧
      IsLevinSidiSeq 1 a ∧ IsLevinSidiSeq 1 b ∧ ¬ IsLevinSidiSeq m (a + b) := by
  let c : ℕ → ℝ := fun k ↦
    if k % (m + 1) = 0 then Real.exp (-(k : ℝ)) else Real.exp (-2 * (k : ℝ))
  let a : ℕ → ℝ := fun k ↦ 1 + c k; let b : ℕ → ℝ := fun _ ↦ -1
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by dsimp [c]; split_ifs <;> exact Real.exp_pos _
  have hc_le : ∀ k, c k ≤ Real.exp (-(k : ℝ)) := fun k ↦ by
    dsimp [c]; split_ifs
    · exact le_rfl
    · exact Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k])
  have ha_pos : ∀ k, 0 < a k := fun k ↦ by dsimp [a]; linarith [hc_pos k]
  have hab_eq : a + b = c := by ext k; simp [a, b]
  have ha_mem : IsLevinSidiSeq 1 a := by
    let pa : ℕ → ℝ := fun k ↦ a (k + 1) / a k
    have hpa : HasInvPowAsymptotic pa 0 (fun j ↦ if j = 0 then 1 else 0) := fun N ↦ by
      rcases Nat.eq_zero_or_pos N with rfl | hN
      · refine IsBigO.of_bound 2 ?_
        filter_upwards [eventually_ge_atTop 1] with k _
        have ha1 : 1 ≤ a k := by dsimp [a]; linarith [hc_pos k]
        have ha2 : a (k + 1) ≤ 2 := by
          dsimp [a]
          have := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Nat.cast_nonneg (k + 1)))
          linarith [hc_le (k + 1)]
        simp only [Finset.range_zero, Finset.sum_empty, sub_zero, Real.norm_eq_abs,
          Nat.cast_zero, zpow_zero, mul_one, abs_one]
        rw [abs_of_pos (div_pos (ha_pos (k + 1)) (ha_pos k)), div_le_iff₀ (ha_pos k)]; nlinarith
      · have hdiff : (fun k : ℕ ↦ pa k - ∑ j ∈ Finset.range N,
            (if j = 0 then (1 : ℝ) else 0) * (k : ℝ) ^ ((0 : ℤ) - (j : ℤ))) =ᶠ[atTop]
            fun k : ℕ ↦ (c (k + 1) - c k) / a k := by
          filter_upwards [eventually_ge_atTop 1] with k _
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hN),
            Finset.sum_eq_zero (fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1])]
          simp only [↓reduceIte, Nat.cast_zero, sub_zero, zpow_zero, mul_one, add_zero, pa, a]
          have hane : 1 + c k ≠ 0 := by linarith [hc_pos k]
          field_simp [hane]; ring
        have hexp_big : (fun k : ℕ ↦ Real.exp (-(k : ℝ))) =O[atTop]
            (fun k : ℕ ↦ (k : ℝ) ^ ((0 : ℤ) - (N : ℤ))) := by
          have htn :=
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp tendsto_natCast_atTop_atTop
          obtain ⟨K, hK⟩ := eventually_atTop.mp (htn.eventually (Metric.ball_mem_nhds 0 one_pos))
          refine IsBigO.of_bound 1 ?_
          filter_upwards [eventually_ge_atTop (max 1 K)] with k hk
          have hk0 : (0 : ℝ) < (k : ℝ) := by
            have : 1 ≤ k := le_trans (le_max_left _ _) hk; positivity
          have hball := Metric.mem_ball.mp (hK k (le_trans (le_max_right _ _) hk))
          simp only [Function.comp_apply, Real.dist_eq, sub_zero, abs_mul, abs_pow,
            abs_of_pos hk0, abs_of_pos (Real.exp_pos _)] at hball
          simp only [Real.norm_eq_abs, one_mul, abs_of_pos (Real.exp_pos _), zero_sub, zpow_neg,
            zpow_natCast, abs_inv, abs_pow, abs_of_pos hk0]
          rw [← one_div, le_div_iff₀ (pow_pos hk0 N)]; linarith
        have hbound : (fun k : ℕ ↦ (c (k + 1) - c k) / a k) =O[atTop]
            (fun k : ℕ ↦ Real.exp (-(k : ℝ))) := by
          refine IsBigO.of_bound 2 ?_
          filter_upwards [eventually_ge_atTop 1] with k _
          have ha1 : 1 ≤ a k := by dsimp [a]; linarith [hc_pos k]
          have h1 : |c (k + 1)| ≤ Real.exp (-(k : ℝ)) := by
            rw [abs_of_pos (hc_pos (k + 1))]
            exact (hc_le (k + 1)).trans (Real.exp_le_exp.mpr (by push_cast; linarith))
          have h2 : |c k| ≤ Real.exp (-(k : ℝ)) := by rw [abs_of_pos (hc_pos k)]; exact hc_le k
          have hsub_le : |c (k + 1) - c k| ≤ 2 * Real.exp (-(k : ℝ)) :=
            (abs_sub (c (k + 1)) (c k)).trans (by linarith)
          simp only [Real.norm_eq_abs, abs_div, abs_of_pos (ha_pos k), abs_of_pos (Real.exp_pos _)]
          rw [div_le_iff₀ (ha_pos k)]; nlinarith [Real.exp_pos (-(k : ℝ))]
        exact (hbound.trans hexp_big).congr' hdiff.symm EventuallyEq.rfl
    refine ⟨fun _ ↦ pa, fun _ ↦ ⟨0, _, hpa⟩, Eventually.of_forall fun k ↦ ?_⟩
    simp only [Fin.sum_univ_one, Fin.val_zero, add_zero, pa]; rw [div_mul_cancel₀ _ (ha_pos k).ne']
  refine ⟨a, b, ha_pos, fun _ ↦ by norm_num [b], fun k ↦ by rw [hab_eq]; exact hc_pos k, ha_mem,
    ⟨fun _ _ ↦ 1, fun _ ↦ isAsymptoticInvPow_one, Eventually.of_forall fun _ ↦ by simp [b]⟩, ?_⟩
  rintro ⟨q, hq, hrec⟩
  have hpoly_bound : ∃ (C : ℝ) (R : ℕ), 0 ≤ C ∧
      ∀ᶠ k in atTop, ∀ i : Fin m, |q i k| ≤ C * (k : ℝ) ^ R := by
    have hq_each : ∀ i : Fin m, ∃ (C : ℝ) (R : ℕ), 0 ≤ C ∧
        ∀ᶠ k in atTop, |q i k| ≤ C * (k : ℝ) ^ R := fun i ↦ by
      rcases hq i with ⟨r, _, hd⟩
      obtain ⟨C, hC⟩ := isBigO_iff.mp (by simpa using hd 0 : q i =O[atTop] _)
      refine ⟨max C 0, r.natAbs, le_max_right _ _, ?_⟩
      filter_upwards [hC, eventually_ge_atTop 1] with k hk hke
      have hpow : (k : ℝ) ^ r ≤ (k : ℝ) ^ r.natAbs := by
        simpa only [zpow_natCast] using zpow_le_zpow_right₀ (by exact_mod_cast hke)
          (Int.le_natAbs (a := r))
      calc |q i k| ≤ C * |(k : ℝ) ^ r| := by simpa [Real.norm_eq_abs] using hk
        _ = C * (k : ℝ) ^ r := by rw [abs_of_nonneg (zpow_nonneg (by positivity) _)]
        _ ≤ max C 0 * (k : ℝ) ^ r :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (zpow_nonneg (by positivity) _)
        _ ≤ max C 0 * (k : ℝ) ^ r.natAbs := mul_le_mul_of_nonneg_left hpow (le_max_right _ _)
    choose Ci Ri hCi0 hCi using hq_each
    refine ⟨∑ i : Fin m, Ci i, Finset.univ.sup Ri, Finset.sum_nonneg fun i _ ↦ hCi0 i,
      eventually_all.mpr fun i ↦ ?_⟩
    filter_upwards [hCi i, eventually_ge_atTop 1] with k hki hke
    exact hki.trans (mul_le_mul (Finset.single_le_sum (fun j _ ↦ hCi0 j) (Finset.mem_univ i))
      (pow_le_pow_right₀ (by exact_mod_cast hke) (Finset.le_sup (Finset.mem_univ i)))
      (pow_nonneg (by positivity) _) (Finset.sum_nonneg fun j _ ↦ hCi0 j))
  rcases hpoly_bound with ⟨C, R, hC0, hCbound⟩
  obtain ⟨K, hK⟩ := eventually_atTop.mp (hrec.and hCbound)
  have hlim : Tendsto (fun n : ℕ ↦ (m : ℝ) * C * (((m + 1) * n + 1 : ℕ) : ℝ) ^ R *
      Real.exp (-(((m + 1) * n + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
    have hsub : Tendsto (fun n : ℕ ↦ (m + 1) * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun n hn ↦ by nlinarith⟩
    have hcomp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero R).comp
      (tendsto_natCast_atTop_atTop.comp hsub)
    simpa [mul_assoc] using (tendsto_const_nhds (x := (m : ℝ) * C)).mul hcomp
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (Real.exp_pos (-(m : ℝ)))))
  let n : ℕ := max K N; let k : ℕ := (m + 1) * n + 1
  have ⟨hrec_k, hbound_k⟩ := hK k ((le_max_left K N).trans
    ((Nat.le_mul_of_pos_left n (Nat.succ_pos m)).trans (Nat.le_succ _)))
  rw [hab_eq] at hrec_k
  have hmod_top : (k + m) % (m + 1) = 0 := by
    rw [show k + m = (m + 1) * (n + 1) by dsimp [k]; ring, Nat.mul_mod_right]
  have hmod_sub : ∀ i : Fin m, (k + i.val) % (m + 1) ≠ 0 := fun i ↦ by
    rw [show k + i.val = (m + 1) * n + (i.val + 1) by dsimp [k]; ring, Nat.mul_add_mod,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hrhs_le : |∑ i : Fin m, q i k * c (k + i.val)| ≤
      (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-2 * (k : ℝ)) := by
    calc |∑ i : Fin m, q i k * c (k + i.val)|
        ≤ ∑ i : Fin m, |q i k * c (k + i.val)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, (C * (k : ℝ) ^ R) * Real.exp (-2 * (k : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            have hci_le : |c (k + i.val)| ≤ Real.exp (-2 * (k : ℝ)) := by
              rw [show c (k + i.val) =
                  Real.exp (-2 * ((k + i.val : ℕ) : ℝ)) by simp [c, hmod_sub i],
                abs_of_pos (Real.exp_pos _)]
              exact Real.exp_le_exp.mpr (by push_cast; linarith)
            exact mul_le_mul (hbound_k i) hci_le (abs_nonneg _)
              (mul_nonneg hC0 (pow_nonneg (Nat.cast_nonneg k) R))
      _ = (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-2 * (k : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hineq : Real.exp (-((k + m : ℕ) : ℝ)) ≤
      (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-2 * (k : ℝ)) := by
    have h1 : |c (k + m)| = Real.exp (-((k + m : ℕ) : ℝ)) := by
      simp [c, hmod_top, abs_of_pos (Real.exp_pos _)]
    rw [hrec_k] at h1; linarith [hrhs_le]
  have hscaled : Real.exp (-(m : ℝ)) ≤ (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-(k : ℝ)) := by
    have hmul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos (k : ℝ)).le
    have hL : Real.exp (k : ℝ) * Real.exp (-((k + m : ℕ) : ℝ)) = Real.exp (-(m : ℝ)) := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have hR : Real.exp (k : ℝ) * ((m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-2 * (k : ℝ))) =
        (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-(k : ℝ)) := by
      calc Real.exp (k : ℝ) * ((m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-2 * (k : ℝ)))
          = (m : ℝ) * C * (k : ℝ) ^ R * (Real.exp (k : ℝ) * Real.exp (-2 * (k : ℝ))) := by ring
        _ = (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-(k : ℝ)) := by
            rw [← Real.exp_add]; congr 2; ring
    linarith
  have hlt : (m : ℝ) * C * (k : ℝ) ^ R * Real.exp (-(k : ℝ)) < Real.exp (-(m : ℝ)) :=
    hN n (le_max_right K N)
  linarith

/-- Concrete nonvanishing counterexample showing $B^{(1)} + B^{(1)} \not\subseteq B^{(2)}$ for the
unrestricted Poincaré Levin–Sidi class. -/
theorem exists_isLevinSidiSeq_add_not_mem :
    ∃ a b : ℕ → ℝ, (∀ k, 0 < a k) ∧ (∀ k, b k ≠ 0) ∧ (∀ k, 0 < (a + b) k) ∧
      IsLevinSidiSeq 1 a ∧ IsLevinSidiSeq 1 b ∧ ¬ IsLevinSidiSeq 2 (a + b) :=
  exists_isLevinSidiSeq_one_add_not_mem 2

end AsymptoticRecurrence

end
