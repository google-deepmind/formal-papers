module

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log

import Mathlib.FieldTheory.Finiteness

/-!
# Normalized $q$-ary Entropy, Asymptotic Ball Volumes, and First-Order Covering Rates

Base-$q$ normalized $q$-ary entropy, Hamming sphere/ball volume entropy bounds, greedy nonlinear
and Cohen–Frankl linear covering codes, and first-order asymptotic covering rates.

## Main declarations
* `Real.qaryEntropyBase`, `Real.qaryEntropyBase_def`, `Real.qaryEntropyBase_zero`,
  `Real.qaryEntropyBase_one`, `Real.qaryEntropyBase_eq_logb`, `Real.qaryEntropyBase_one_sub_inv`,
  `Real.qaryEntropyBase_two_half`, `Real.qaryEntropyBase_nonneg`, `Real.qaryEntropyBase_pos`,
  `Real.qaryEntropyBase_le_one`, `Real.qaryEntropyBase_lt_one`, `Real.qaryEntropyBase_continuous`,
  `Real.hasDerivAt_qaryEntropyBase`, `Real.qaryEntropyBase_strictMonoOn`,
  `Real.qaryEntropyBase_strictAntiOn`, `Real.strictConcaveOn_qaryEntropyBase`.
* `TauCeti.hammingSphereVolume_le_rpow_qaryEntropyBase`, `TauCeti.minCoveringCard`,
  `TauCeti.rpow_qaryEntropyBase_div_le_hammingSphereVolume`, `TauCeti.minCoveringCard_def`,
  `TauCeti.hammingBallVolume_le_rpow_qaryEntropyBase`, `TauCeti.minCoveringCard_pos`,
  `TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase`, `TauCeti.minCoveringCard_le_pow`,
  `TauCeti.rpow_qaryEntropyBase_div_le_hammingBallVolume`, `TauCeti.hammingBallVolume_le_pow`,
  `TauCeti.minCoveringCard_eq_one_of_le`,
  `TauCeti.tendsto_logb_hammingBallVolume_div`, `TauCeti.tendsto_logb_hammingBallVolume_div_of_ge`,
  `TauCeti.exists_code_of_minCoveringCard`, `TauCeti.minCoveringCard_le_natCard`,
  `TauCeti.pow_le_minCoveringCard_mul_hammingBallVolume`, `TauCeti.minCoveringCard_two_three_one`,
  `TauCeti.exists_code_greedy_covering`, `TauCeti.tendsto_logb_minCoveringCard_div`,
  `TauCeti.tendsto_logb_minCoveringCard_div_of_ge`.
* `TauCeti.minLinearCoveringDim`, `TauCeti.minLinearCoveringDim_def`,
  `TauCeti.minLinearCoveringDim_le`,
  `TauCeti.exists_linearCode_of_minLinearCoveringDim`, `TauCeti.minLinearCoveringDim_le_finrank`,
  `TauCeti.pow_le_pow_minLinearCoveringDim_mul_hammingBallVolume`,
  `TauCeti.minLinearCoveringDim_eq_zero_of_le`, `TauCeti.minLinearCoveringDim_zmod_two_three_one`,
  `TauCeti.LinearCode.exists_add_span_uncovered_sq_le`,
  `TauCeti.LinearCode.exists_linearCode_covering_bound`,
  `TauCeti.LinearCode.tendsto_minLinearCoveringDim_div`,
  `TauCeti.LinearCode.tendsto_minLinearCoveringDim_div_of_ge`.

## References

* João F. Doriguello, Ashley Montanaro, *Quantum Random Access Codes for Boolean Functions*,
  arXiv:2011.06535 (2020) (source licensed under CC BY 4.0).
-/

@[expose] public section
open Filter Finset Function Set
open scoped Topology

namespace Real
private lemma qaryEntropy_eq_mul_log_add_binEntropy (q : ℕ) (p : ℝ) :
    qaryEntropy q p = p * log ((q : ℝ) - 1) + binEntropy p := by
  let g : ℝ → ℝ := fun x ↦ qaryEntropy q x - (x * log ((q : ℝ) - 1) + binEntropy x)
  have hg : Continuous g := by dsimp [g]; fun_prop
  have hd : ∀ x, x ≠ 0 → x ≠ 1 → HasDerivAt g 0 x := fun x hx0 hx1 ↦ by
    have h1 := (hasDerivAt_id x).mul_const (log ((q : ℝ) - 1))
    have h2 := (hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
      (h1.add (hasDerivAt_binEntropy hx0 hx1))
    have h3 : (log ((q : ℝ) - 1) + log (1 - x) - log x) -
        (1 * log ((q : ℝ) - 1) + (log (1 - x) - log x)) = 0 := by ring
    exact h3 ▸ h2
  have hc : ∀ {s : Set ℝ}, Convex ℝ s → (∀ x ∈ interior s, x ≠ 0 ∧ x ≠ 1) →
      ∀ {x y}, x ∈ s → y ∈ s → g x = g y := fun {s} hs hi {x y} hx hy ↦ by
    have hdiff : DifferentiableOn ℝ g (interior s) := fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).differentiableAt.differentiableWithinAt
    have hm := monotoneOn_of_deriv_nonneg hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.ge
    have ha := antitoneOn_of_deriv_nonpos hs hg.continuousOn hdiff fun z hz ↦
      (hd z (hi z hz).1 (hi z hz).2).deriv.le
    rcases le_total x y with h | h <;>
      [exact le_antisymm (hm hx hy h) (ha hx hy h); exact le_antisymm (ha hy hx h) (hm hy hx h)]
  suffices g p = 0 by dsimp [g] at this; linarith
  rcases le_or_gt p 0 with hp0 | hp0
  · exact (hc (convex_Iic 0) (fun x hx ↦ by rw [interior_Iic, Set.mem_Iio] at hx; exact ⟨hx.ne,
      (hx.trans zero_lt_one).ne⟩) hp0 le_rfl).trans (by simp [g])
  rcases le_or_gt p 1 with hp1 | hp1
  · exact (hc (convex_Icc 0 1) (fun x hx ↦ by rw [interior_Icc, Set.mem_Ioo] at hx; exact ⟨hx.1.ne',
      hx.2.ne⟩) ⟨hp0.le, hp1⟩ ⟨le_rfl, zero_le_one⟩).trans (by simp [g])
  · exact (hc (convex_Ici 1) (fun x hx ↦ by rw [interior_Ici, Set.mem_Ioi] at hx; exact
      ⟨(zero_lt_one.trans hx).ne', hx.ne'⟩) hp1.le le_rfl).trans (by simp [g, Int.cast_sub])

private lemma log_natCast_pos_of_two_le {q : ℕ} (hq : 2 ≤ q) : 0 < log (q : ℝ) :=
  log_pos (by exact_mod_cast (by omega : 1 < q))

/-- Base-$q$ normalized $q$-ary entropy $H_q(x) = h_q(x) / \log q$. -/
noncomputable def qaryEntropyBase (q : ℕ) (x : ℝ) : ℝ := qaryEntropy q x / log q

theorem qaryEntropyBase_def (q : ℕ) (x : ℝ) : qaryEntropyBase q x = qaryEntropy q x / log q := rfl

@[simp] theorem qaryEntropyBase_zero (q : ℕ) : qaryEntropyBase q 0 = 0 := by
  simp [qaryEntropyBase_def]

@[simp] theorem qaryEntropyBase_one (q : ℕ) : qaryEntropyBase q 1 = log (q - 1 : ℤ) / log q := by
  simp [qaryEntropyBase_def]

/-- Base-$q$ logarithmic expansion of `Real.qaryEntropyBase`. -/
theorem qaryEntropyBase_eq_logb (q : ℕ) (x : ℝ) :
    qaryEntropyBase q x = x * logb q ((q : ℝ) - 1) - x * logb q x - (1 - x) * logb q (1 - x) := by
  rw [qaryEntropyBase_def, qaryEntropy_eq_mul_log_add_binEntropy,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub]; simp only [negMulLog_def, logb]; ring

/-- At `x = 1 - 1 / q`, `qaryEntropyBase q (1 - 1 / q) = 1` for every `2 ≤ q`. -/
theorem qaryEntropyBase_one_sub_inv {q : ℕ} (hq : 2 ≤ q) :
    qaryEntropyBase q (1 - 1 / (q : ℝ)) = 1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  rw [qaryEntropyBase_def, qaryEntropy_eq_mul_log_add_binEntropy,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, show 1 - (1 - 1 / (q : ℝ)) = 1 / (q : ℝ) by ring]
  simp only [negMulLog_def]; rw [show 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / q by field_simp,
    log_div hq1.ne' hq0.ne', one_div, log_inv]
  field_simp [(log_natCast_pos_of_two_le hq).ne']; ring

/-- Concrete witness: `qaryEntropyBase 2 (1 / 2) = 1`. -/
theorem qaryEntropyBase_two_half : qaryEntropyBase 2 (1 / 2) = 1 := by
  have h := qaryEntropyBase_one_sub_inv (q := 2) (by decide); norm_num at h ⊢; exact h

/-- On `[0, 1]`, `qaryEntropyBase q x` is nonnegative. -/
theorem qaryEntropyBase_nonneg (q : ℕ) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    0 ≤ qaryEntropyBase q x := div_nonneg (qaryEntropy_nonneg hx0 hx1) (log_natCast_nonneg q)

/-- On `(0, 1)`, `qaryEntropyBase q x` is strictly positive for `2 ≤ q`. -/
theorem qaryEntropyBase_pos {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    0 < qaryEntropyBase q x := div_pos (qaryEntropy_pos hx0 hx1) (log_natCast_pos_of_two_le hq)

/-- `qaryEntropyBase q` is continuous everywhere. -/
@[fun_prop] theorem qaryEntropyBase_continuous (q : ℕ) : Continuous (qaryEntropyBase q) :=
  qaryEntropy_continuous.div_const _

/-- Derivative of `qaryEntropyBase q` away from `0` and `1`. -/
theorem hasDerivAt_qaryEntropyBase (q : ℕ) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) :
    HasDerivAt (qaryEntropyBase q) ((log ((q : ℝ) - 1) + log (1 - x) - log x) / log q) x :=
  (hasDerivAt_qaryEntropy (q := q) hx0 hx1).div_const (log q)

/-- For `2 ≤ q`, `qaryEntropyBase q` is strictly increasing on `[0, 1 - 1 / q]`. -/
theorem qaryEntropyBase_strictMonoOn {q : ℕ} (hq : 2 ≤ q) :
    StrictMonoOn (qaryEntropyBase q) (Icc 0 (1 - 1 / (q : ℝ))) := fun _ hx _ hy hxy ↦
  div_lt_div_of_pos_right (qaryEntropy_strictMonoOn hq hx hy hxy) (log_natCast_pos_of_two_le hq)

/-- For `2 ≤ q`, `qaryEntropyBase q` is strictly decreasing on `[1 - 1 / q, 1]`. -/
theorem qaryEntropyBase_strictAntiOn {q : ℕ} (hq : 2 ≤ q) :
    StrictAntiOn (qaryEntropyBase q) (Icc (1 - 1 / (q : ℝ)) 1) := fun _ hx _ hy hxy ↦
  div_lt_div_of_pos_right (qaryEntropy_strictAntiOn hq hx hy hxy) (log_natCast_pos_of_two_le hq)

/-- For `2 ≤ q`, `qaryEntropyBase q` is strictly concave on `[0, 1]`. -/
theorem strictConcaveOn_qaryEntropyBase {q : ℕ} (hq : 2 ≤ q) :
    StrictConcaveOn ℝ (Icc 0 1) (qaryEntropyBase q) := by
  refine ⟨convex_Icc 0 1, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  have h := (strictConcaveOn_qaryEntropy (q := q)).2 hx hy hxy ha hb hab
  simp only [qaryEntropyBase_def, smul_eq_mul] at h ⊢
  rw [← mul_div_assoc, ← mul_div_assoc, ← add_div]
  exact div_lt_div_of_pos_right h (log_natCast_pos_of_two_le hq)

/-- On `[0, 1]`, `qaryEntropyBase q x < 1` away from `1 - 1 / q`. -/
theorem qaryEntropyBase_lt_one {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hne : x ≠ 1 - 1 / (q : ℝ)) : qaryEntropyBase q x < 1 := by
  have hq_ge : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hinv_le : 1 / (q : ℝ) ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hinv_pos : 0 < 1 / (q : ℝ) := by positivity
  rw [← qaryEntropyBase_one_sub_inv hq]; rcases lt_or_gt_of_ne hne with hlt | hgt <;>
    [exact qaryEntropyBase_strictMonoOn hq ⟨hx0, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt;
     exact qaryEntropyBase_strictAntiOn hq ⟨le_rfl, by linarith⟩ ⟨hgt.le, hx1⟩ hgt]

/-- On `[0, 1]`, `qaryEntropyBase q x ≤ 1`. -/
theorem qaryEntropyBase_le_one {q : ℕ} (hq : 2 ≤ q) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    qaryEntropyBase q x ≤ 1 := by
  by_cases hne : x = 1 - 1 / (q : ℝ) <;>
    [rw [hne, qaryEntropyBase_one_sub_inv hq]; exact (qaryEntropyBase_lt_one hq hx0 hx1 hne).le]
end Real

namespace TauCeti
section VolumeEntropyBounds
private lemma rpow_qaryEntropyBase_mul_binom_weight {q n m : ℕ} (hq : 2 ≤ q) (hm0 : 0 < m)
    (hmn : m < n) : (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((m : ℝ) / n)) *
      (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m)) = ((q : ℝ) - 1) ^ m := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm0.trans hmn)
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hp0 : (0 : ℝ) < (m : ℝ) / n := div_pos (by exact_mod_cast hm0) hn0
  have hp1 : (0 : ℝ) < 1 - (m : ℝ) / n := by rw [sub_pos, div_lt_one hn0]; exact_mod_cast hmn
  have hlogq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hq0, Real.log_pow, Real.log_pow, Real.log_pow, Nat.cast_sub hmn.le,
    Real.qaryEntropyBase_eq_logb]; simp only [Real.logb]; field_simp [hlogq, hn0.ne']; ring

private lemma hammingSphereVolume_cast {q : ℕ} (hq : 1 ≤ q) (n m : ℕ) :
    (hammingSphereVolume q n m : ℝ) = (n.choose m : ℝ) * ((q : ℝ) - 1) ^ m := by
  rw [hammingSphereVolume_def]; push_cast; rw [Nat.cast_sub hq, Nat.cast_one]

private lemma rpow_qaryEntropyBase_one {q n : ℕ} (hq : 2 ≤ q) :
    (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q 1) = ((q : ℝ) - 1) ^ n := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  have hlogq : Real.log (q : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (by omega : 1 < q))).ne'
  rw [Real.qaryEntropyBase_one, Real.rpow_def_of_pos hq0,
    show ((q - 1 : ℤ) : ℝ) = (q : ℝ) - 1 by push_cast; rfl,
    show Real.log (q : ℝ) * ((n : ℝ) * (Real.log ((q : ℝ) - 1) / Real.log (q : ℝ))) =
      (n : ℝ) * Real.log ((q : ℝ) -
          1) by field_simp [hlogq], Real.exp_natCast_mul, Real.exp_log hq1]

private lemma sum_binom_prob (p : ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range (n + 1), (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)) = 1 := by
  have h := add_pow p (1 - p) n; rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun j _ ↦ by ring).trans h.symm

/-- **Upper entropy bound on Hamming sphere volume**: `V_q^\circ(n, m) ≤ q ^ (n * H_q(m / n))`. -/
theorem hammingSphereVolume_le_rpow_qaryEntropyBase {q n m : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hm : m ≤ n) : (hammingSphereVolume q n m : ℝ) ≤
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((m : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0; · simp
  rcases eq_or_lt_of_le hm with rfl | hmn
  · rw [hammingSphereVolume_cast (by omega), Nat.choose_self, Nat.cast_one, one_mul,
      div_self (by positivity), rpow_qaryEntropyBase_one hq]
  · set p : ℝ := (m : ℝ) / n; have hp0 : 0 < p := div_pos (by exact_mod_cast hm0) (by positivity)
    have hp1 : 0 < 1 - p := by rw [sub_pos, div_lt_one (by positivity)]; exact_mod_cast hmn
    have hbin := (Finset.single_le_sum (f := fun j ↦ (n.choose j : ℝ) * (p ^ j * (1 - p) ^ (n - j)))
      (fun j _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hm))).trans_eq
      (sum_binom_prob p n)
    rw [hammingSphereVolume_cast (by omega), ← rpow_qaryEntropyBase_mul_binom_weight hq hm0 hmn]
    have hle := mul_le_mul_of_nonneg_left hbin
      (by positivity : 0 ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p))
    linarith [show (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) * ((n.choose m : ℝ) *
      (p ^ m * (1 - p) ^ (n - m))) = (n.choose m : ℝ) * ((q : ℝ) ^ ((n : ℝ) *
      Real.qaryEntropyBase q p) * (p ^ m * (1 - p) ^ (n - m))) by ring]

private lemma binom_term_le_mode {n m j : ℕ} (hm0 : 0 < m) (hmn : m < n) (hj : j ≤ n) :
    (n.choose j : ℝ) * (((m : ℝ) / n) ^ j * (1 - (m : ℝ) / n) ^ (n - j)) ≤
      (n.choose m : ℝ) * (((m : ℝ) / n) ^ m * (1 - (m : ℝ) / n) ^ (n - m)) := by
  set p : ℝ := (m : ℝ) / n; let f : ℕ → ℝ := fun k ↦ (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k))
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (hm0.trans hmn)
  have hp0 : 0 < p := div_pos (by exact_mod_cast hm0) hn0
  have hp1 : 0 < 1 - p := by rw [sub_pos, div_lt_one hn0]; exact_mod_cast hmn
  have h1mp : 1 - p = ((n : ℝ) - m) / n := by dsimp [p]; field_simp [hn0.ne']
  have hstep : ∀ k < n, ((k + 1 : ℝ) * (n - m : ℝ)) * f (k + 1) = ((n - k : ℝ) * m) * f k :=
    fun k hk ↦ by
      have hch : ((k : ℝ) + 1) * (n.choose (k + 1) : ℝ) = ((n : ℝ) - k) * (n.choose k : ℝ) := by
        simpa [Nat.cast_add, Nat.cast_one, Nat.cast_sub hk.le] using congrArg (Nat.cast (R := ℝ))
          (show (k + 1) * n.choose (k + 1) = (n - k) * n.choose k by
            linarith [Nat.choose_succ_right_eq n k])
      dsimp [f]; rw [show n - k = (n - (k + 1)) + 1 by omega, pow_succ p, pow_succ (1 - p),
        show ((k + 1 : ℝ) * (n - m : ℝ)) * ((n.choose (k + 1) : ℝ) * ((p ^ k * p) *
          (1 - p) ^ (n - (k + 1)))) = (((k : ℝ) + 1) * (n.choose (k + 1) : ℝ)) * ((n - m : ℝ) * p) *
          (p ^ k * (1 - p) ^ (n - (k + 1))) by ring, hch,
        show (n - m : ℝ) * p = m * (1 - p) by rw [h1mp]; dsimp [p]; ring]; ring
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by dsimp [f]; positivity
  have hmn_r : (m : ℝ) < n := by exact_mod_cast hmn
  have hup : ∀ d k, k + d = m → f k ≤ f m := fun d ↦ by
    induction d with
    | zero => intro k hk; rw [show k = m by omega]
    | succ d ih =>
      intro k hk; have hk1 : (k : ℝ) + 1 ≤ m := by exact_mod_cast (by omega : k + 1 ≤ m)
      have hcmp : (k + 1 : ℝ) * (n - m : ℝ) ≤ (n - k : ℝ) * m := by nlinarith
      have hpos : 0 < (k + 1 : ℝ) * (n - m : ℝ) := by positivity
      exact (by nlinarith [hstep k (by omega), hf_nn k] : f k ≤ f (k + 1)).trans (ih _ (by omega))
  have hdown : ∀ d k, m + d = k → k ≤ n → f k ≤ f m := fun d ↦ by
    induction d with
    | zero => intro k hk _; rw [← hk]; simp
    | succ d ih =>
      intro k hk hkn; have hmd : (m : ℝ) ≤ (m + d : ℕ) := by exact_mod_cast Nat.le_add_right m d
      have hcmp : (n - (m + d : ℕ) : ℝ) * m ≤ ((m + d : ℕ) + 1 : ℝ) * (n - m : ℝ) := by nlinarith
      have hpos : 0 < ((m + d : ℕ) + 1 : ℝ) * (n - m : ℝ) := by positivity
      rw [← hk]; exact (by nlinarith [hstep (m + d) (by omega), hf_nn (m + d)] :
        f (m + d + 1) ≤ f (m + d)).trans (ih (m + d) rfl (by omega))
  rcases le_total j m with hjm | hmj <;>
    [exact hup (m - j) j (by omega); exact hdown (j - m) j (by omega) hj]

/-- **Lower entropy bound on Hamming sphere volume**: `q^(n H_q(m/n)) / (n + 1) ≤ V_q^\circ`. -/
theorem rpow_qaryEntropyBase_div_le_hammingSphereVolume {q n m : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hm : m ≤ n) : (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((m : ℝ) / n)) / (n + 1 : ℝ) ≤
      (hammingSphereVolume q n m : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp only [Nat.cast_zero, zero_div, Real.qaryEntropyBase_zero, mul_zero, Real.rpow_zero,
      hammingSphereVolume_zero_right, Nat.cast_one]; exact div_le_one_of_le₀ hn1 (by positivity)
  rcases eq_or_lt_of_le hm with rfl | hmn
  · rw [hammingSphereVolume_cast (by omega), Nat.choose_self, Nat.cast_one, one_mul,
      div_self (by positivity), rpow_qaryEntropyBase_one hq]
    have hq1 : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
    exact div_le_self (by positivity) hn1
  · set p : ℝ := (m : ℝ) / n
    have hbound : (1 : ℝ) ≤ ((n : ℝ) + 1) * ((n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m))) :=
      (sum_binom_prob p n).symm.trans_le ((Finset.sum_le_sum fun j hj ↦
        binom_term_le_mode hm0 hmn (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).trans_eq
        (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl))
    have hmode : 1 / ((n : ℝ) + 1) ≤ (n.choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m)) :=
      (div_le_iff₀ (by positivity)).mpr (by linarith)
    rw [hammingSphereVolume_cast (by omega), ← rpow_qaryEntropyBase_mul_binom_weight hq hm0 hmn]
    have hmul := mul_le_mul_of_nonneg_left hmode
      (by positivity : 0 ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p))
    linarith [show (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) * (1 / ((n : ℝ) + 1)) =
        (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) / ((n : ℝ) + 1) by ring,
      show (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) * ((n.choose m : ℝ) *
        (p ^ m * (1 - p) ^ (n - m))) = (n.choose m : ℝ) * ((q : ℝ) ^ ((n : ℝ) *
        Real.qaryEntropyBase q p) * (p ^ m * (1 - p) ^ (n - m))) by ring]

/-- **Upper entropy bound on Hamming ball volume** (`r / n ≤ 1 - 1 / q`). -/
theorem hammingBallVolume_le_rpow_qaryEntropyBase {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : (r : ℝ) / n ≤ 1 - 1 / (q : ℝ)) :
    (hammingBallVolume q n r : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((r : ℝ) / n)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0; · simp
  have hn0 : (0 : ℝ) < n := by positivity
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ q by exact_mod_cast hq]
  set p : ℝ := (r : ℝ) / n; have hp0 : 0 < p := div_pos (by exact_mod_cast hr0) hn0
  have hp_lt_one : p < 1 := by linarith [show 0 < 1 / (q : ℝ) by positivity]
  have hp1 : 0 < 1 - p := sub_pos.mpr hp_lt_one
  have hrn : r < n := by exact_mod_cast (div_lt_one hn0).mp hp_lt_one
  set lam : ℝ := p / (((q : ℝ) - 1) * (1 - p))
  have hlam0 : 0 < lam := div_pos hp0 (mul_pos hq1 hp1)
  have hlam1 : lam ≤ 1 := by
    rw [div_le_one (mul_pos hq1 hp1)]; have hqp := mul_le_mul_of_nonneg_left hr hq0.le
    rw [show (q : ℝ) * (1 - 1 / (q : ℝ)) = (q : ℝ) - 1 by field_simp [hq0.ne']] at hqp; linarith
  have hsum_le : lam ^ r * (hammingBallVolume q n r : ℝ) ≤ (1 - p)⁻¹ ^ n := by
    rw [hammingBallVolume_def]; push_cast
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, Finset.mul_sum]
    refine ((Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hlam0.le
      hlam1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))) (by positivity)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hrn.le))
        fun _ _ _ ↦ by positivity)).trans_eq ?_
    rw [show (1 - p)⁻¹ = ((q : ℝ) - 1) * lam + 1 by
          dsimp [lam]; field_simp [hq1.ne', hp1.ne']; ring, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one, mul_pow]; ring
  have hprod : lam ^ r * (1 - p) ^ n * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) = 1 := by
    rw [show lam ^ r = p ^ r / (((q : ℝ) - 1) ^ r * (1 - p) ^ r) by dsimp [lam]; rw [div_pow,
      mul_pow], show (1 - p) ^ n = (1 - p) ^ r * (1 - p) ^ (n - r) by
      rw [← pow_add, Nat.add_sub_of_le hrn.le], show p ^ r / (((q : ℝ) - 1) ^ r * (1 - p) ^ r) *
      ((1 - p) ^ r * (1 - p) ^ (n - r)) * (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) =
      (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q p) * (p ^ r * (1 - p) ^ (n - r)) /
      ((q : ℝ) - 1) ^ r by field_simp [hq1.ne', hp1.ne'],
      rpow_qaryEntropyBase_mul_binom_weight hq hr0 hrn, div_self (by positivity)]
  have h := mul_le_mul_of_nonneg_left hsum_le (by positivity : 0 ≤ (1 - p) ^ n)
  have hinv : (1 - p) ^ n * (1 - p)⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hp1.ne', one_pow]
  have hpos : 0 < lam ^ r * (1 - p) ^ n := by positivity
  nlinarith

/-- **Floored upper entropy bound on Hamming ball volume** (`ρ ∈ [0, 1 - 1 / q]`). -/
theorem hammingBallVolume_floor_le_rpow_qaryEntropyBase {q n : ℕ} {ρ : ℝ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hρ : ρ ∈ Icc (0 : ℝ) (1 - 1 / (q : ℝ))) :
    (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) ≤ (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ρ) := by
  have hn0 : (0 : ℝ) < n := by positivity
  have hle_ρ : ((⌊ρ * n⌋₊ : ℕ) : ℝ) / n ≤ ρ :=
    (div_le_iff₀ hn0).mpr (Nat.floor_le (mul_nonneg hρ.1 hn0.le))
  exact (hammingBallVolume_le_rpow_qaryEntropyBase hq hn (hle_ρ.trans hρ.2)).trans
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ q))
      (mul_le_mul_of_nonneg_left ((Real.qaryEntropyBase_strictMonoOn hq).monotoneOn
        ⟨by positivity, hle_ρ.trans hρ.2⟩ hρ hle_ρ) hn0.le))

/-- **Lower entropy bound on Hamming ball volume**: `q ^ (n * H_q(r / n)) / (n + 1) ≤ V_q(n, r)`. -/
theorem rpow_qaryEntropyBase_div_le_hammingBallVolume {q n r : ℕ} (hq : 2 ≤ q) (hn : 1 ≤ n)
    (hr : r ≤ n) : (q : ℝ) ^ ((n : ℝ) * Real.qaryEntropyBase q ((r : ℝ) / n)) / (n + 1 : ℝ) ≤
      (hammingBallVolume q n r : ℝ) := by
  refine (rpow_qaryEntropyBase_div_le_hammingSphereVolume hq hn hr).trans (Nat.cast_le.mpr ?_)
  rw [hammingBallVolume_eq_sum_hammingSphereVolume]; exact Finset.single_le_sum
    (f := fun j ↦ hammingSphereVolume q n j) (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.lt_succ_self r))

private lemma hammingBallVolume_mono_radius (q n : ℕ) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    hammingBallVolume q n r₁ ≤ hammingBallVolume q n r₂ := by
  rw [hammingBallVolume_eq_sum_hammingSphereVolume, hammingBallVolume_eq_sum_hammingSphereVolume]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

/-- For `1 ≤ q`, the Hamming ball volume `V_q(n, r)` is at most `q ^ n`. -/
theorem hammingBallVolume_le_pow {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    hammingBallVolume q n r ≤ q ^ n := by
  rcases le_total r n with hrn | hnr
  · exact (hammingBallVolume_mono_radius q n hrn).trans_eq (hammingBallVolume_self hq n)
  · rw [hammingBallVolume_eq_sum_hammingSphereVolume, ← sum_hammingSphereVolume_eq_pow hq n]
    exact (Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnr)) fun j _ hj ↦
      hammingSphereVolume_eq_zero_of_lt q (by rw [Finset.mem_range] at hj; omega)).ge

private lemma tendsto_logb_linear_div {q a b : ℝ} (ha : 0 < a) :
    Tendsto (fun n : ℕ ↦ Real.logb q ((n : ℝ) * a + b) / (n : ℝ)) atTop (nhds 0) :=
  ((Real.tendsto_pow_logb_div_mul_add_atTop (b := q) a⁻¹ (-b / a) 1 (inv_ne_zero ha.ne')).comp
    ((Tendsto.atTop_mul_const ha tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)).congr'
    (by filter_upwards [Filter.eventually_ge_atTop 1] with n _; dsimp [Function.comp_def]
        rw [pow_one, show a⁻¹ * ((n : ℝ) * a + b) + -b / a = (n : ℝ) by field_simp [ha.ne']; ring])

private lemma tendsto_floor_mul_div {ρ : ℝ} (hρ : 0 ≤ ρ) :
    Tendsto (fun n : ℕ ↦ ((⌊ρ * (n : ℝ)⌋₊ : ℕ) : ℝ) / (n : ℝ)) atTop (nhds ρ) := by
  have hlo : Tendsto (fun n : ℕ ↦ ρ - 1 / (n : ℝ)) atTop (nhds ρ) := by
    simpa using (tendsto_const_nhds (x := ρ)).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    rw [le_div_iff₀ hn0, show (ρ - 1 / (n : ℝ)) * (n : ℝ) = ρ * (n : ℝ) - 1 by field_simp [hn0.ne']]
    linarith [Nat.lt_floor_add_one (ρ * (n : ℝ))]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    exact (div_le_iff₀ hn0).mpr (Nat.floor_le (mul_nonneg hρ hn0.le))

/-- **Asymptotic Hamming ball log-volume limit** (`ρ ∈ [0, 1 - 1 / q]`): `→ H_q(ρ)`. -/
theorem tendsto_logb_hammingBallVolume_div {q : ℕ} {ρ : ℝ} (hq : 2 ≤ q)
    (hρ : ρ ∈ Icc (0 : ℝ) (1 - 1 / (q : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) / n)
      atTop (nhds (Real.qaryEntropyBase q ρ)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlo : Tendsto (fun n : ℕ ↦ Real.qaryEntropyBase q (((⌊ρ * n⌋₊ : ℕ) : ℝ) / n) -
      Real.logb q ((n : ℝ) + 1) / (n : ℝ)) atTop (nhds (Real.qaryEntropyBase q ρ)) := by
    simpa [sub_zero, mul_one] using ((Real.qaryEntropyBase_continuous q).continuousAt.tendsto.comp
      (tendsto_floor_mul_div hρ.1)).sub (tendsto_logb_linear_div (q := q) (a := 1) (b := 1) one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    have hρn : ρ * (n : ℝ) ≤ n :=
      mul_le_of_le_one_left hn0.le (by linarith [hρ.2, show 0 < 1 / (q : ℝ) by positivity])
    have hlog := Real.logb_le_logb_of_le hq1 (by positivity)
      (rpow_qaryEntropyBase_div_le_hammingBallVolume hq hn (Nat.floor_le_of_le hρn))
    rw [Real.logb_div (by positivity) (by positivity), Real.logb_rpow (by positivity) hq1.ne']
      at hlog; rw [le_div_iff₀ hn0]; nlinarith [div_mul_cancel₀ (Real.logb q ((n : ℝ) + 1)) hn0.ne']
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    have hlog := Real.logb_le_logb_of_le hq1 (by exact_mod_cast hammingBallVolume_pos q n ⌊ρ * n⌋₊)
      (hammingBallVolume_floor_le_rpow_qaryEntropyBase hq hn hρ)
    rw [Real.logb_rpow (by positivity) hq1.ne'] at hlog; rw [div_le_iff₀ hn0]; linarith

/-- **Asymptotic Hamming ball log-volume limit** (`ρ ≥ 1 - 1 / q`): `→ 1`. -/
theorem tendsto_logb_hammingBallVolume_div_of_ge {q : ℕ} {ρ : ℝ} (hq : 2 ≤ q)
    (hρ : 1 - 1 / (q : ℝ) ≤ ρ) :
    Tendsto (fun n : ℕ ↦ Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) / n) atTop (nhds 1) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hinv_le : 1 / (q : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  have hlo := tendsto_logb_hammingBallVolume_div hq ⟨by linarith, le_rfl⟩
  rw [Real.qaryEntropyBase_one_sub_inv hq] at hlo
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    exact div_le_div_of_nonneg_right (Real.logb_le_logb_of_le hq1
      (Nat.cast_pos.mpr (hammingBallVolume_pos q n _)) (Nat.cast_le.mpr
        (hammingBallVolume_mono_radius q n (Nat.floor_mono
          (mul_le_mul_of_nonneg_right hρ hn0.le))))) hn0.le
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    have hlog := Real.logb_le_logb_of_le hq1 (Nat.cast_pos.mpr (hammingBallVolume_pos q n _))
      (by exact_mod_cast hammingBallVolume_le_pow (by omega) n _ :
        (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) ≤ (q : ℝ) ^ n)
    rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog; rw [div_le_iff₀ hn0]; linarith

private lemma tendsto_covering_rate_sandwich {q : ℕ} {ρ L : ℝ} {f err : ℕ → ℝ}
    (hV : Tendsto (fun n : ℕ ↦ Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) / n) atTop (nhds L))
    (herr : Tendsto err atTop (nhds 0)) (hlo : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) - Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) ≤ (n : ℝ) * f n)
    (hhi : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * f n ≤ (n : ℝ) - Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) + (n : ℝ) * err n) :
    Tendsto f atTop (nhds (1 - L)) := by
  have h1 := tendsto_const_nhds (x := (1 : ℝ)).sub hV
  have h2 : Tendsto (fun n : ℕ ↦ 1 - Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) / n + err n)
      atTop (nhds (1 - L)) := by simpa [add_zero] using h1.add herr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h2 ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1, hlo] with n hn h
    have hn0 : (0 : ℝ) < n := by positivity
    nlinarith [div_mul_cancel₀ (Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊)) hn0.ne']
  · filter_upwards [Filter.eventually_ge_atTop 1, hhi] with n hn h
    have hn0 : (0 : ℝ) < n := by positivity
    nlinarith [div_mul_cancel₀ (Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊)) hn0.ne']
end VolumeEntropyBounds

section MinCoveringCard
/-- Minimal size $K_q(n, r)$ of a nonempty code in $\mathrm{Fin}\,n \to \mathrm{Fin}\,q$ of
covering radius $\le r$. -/
noncomputable def minCoveringCard (q n r : ℕ) : ℕ :=
  sInf {M : ℕ | ∃ C : Set (Fin n → Fin q), C.Nonempty ∧ Nat.card C = M ∧ coveringRadius C ≤ r}

theorem minCoveringCard_def (q n r : ℕ) : minCoveringCard q n r =
    sInf {M : ℕ | ∃ C : Set (Fin n → Fin q), C.Nonempty ∧ Nat.card C = M ∧ coveringRadius C ≤ r} :=
  rfl

/-- For `1 ≤ q`, `minCoveringCard q n r` is attained by a nonempty code of covering radius `≤ r`. -/
theorem exists_code_of_minCoveringCard {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    ∃ C : Set (Fin n → Fin q), C.Nonempty ∧ Nat.card C = minCoveringCard q n r ∧
      coveringRadius C ≤ r := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  rw [minCoveringCard_def]
  exact Nat.sInf_mem
    (s := {M : ℕ | ∃ C : Set (Fin n → Fin q), C.Nonempty ∧ Nat.card C = M ∧ coveringRadius C ≤ r})
    ⟨Nat.card (Set.univ : Set (Fin n → Fin q)), Set.univ, Set.univ_nonempty, rfl,
      (coveringRadius_le_iff Set.univ_nonempty).mpr fun y ↦
        ⟨y, Set.mem_univ y, self_mem_hammingBall y r⟩⟩

/-- Any nonempty code `C` with `coveringRadius C ≤ r` upper-bounds `minCoveringCard q n r`. -/
theorem minCoveringCard_le_natCard {q n r : ℕ} {C : Set (Fin n → Fin q)} (hC : C.Nonempty)
    (hr : coveringRadius C ≤ r) : minCoveringCard q n r ≤ Nat.card C := by
  rw [minCoveringCard_def]; exact Nat.sInf_le ⟨C, hC, rfl, hr⟩

/-- **Sphere-covering lower bound**: `q ^ n ≤ minCoveringCard q n r * V_q(n, r)`. -/
theorem pow_le_minCoveringCard_mul_hammingBallVolume {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) :
    q ^ n ≤ minCoveringCard q n r * hammingBallVolume q n r := by
  obtain ⟨C, hC, hcard, hr⟩ := exists_code_of_minCoveringCard hq n r
  simpa [hcard, Fintype.card_fin] using
    pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le hC hr

/-- For `1 ≤ q`, `minCoveringCard q n r` is strictly positive. -/
theorem minCoveringCard_pos {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) : 0 < minCoveringCard q n r := by
  have h := pow_le_minCoveringCard_mul_hammingBallVolume hq n r
  have hpow : 0 < q ^ n := pow_pos (by omega : 0 < q) n
  exact Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at h; omega

/-- For `1 ≤ q`, `minCoveringCard q n r ≤ q ^ n`. -/
theorem minCoveringCard_le_pow {q : ℕ} (hq : 1 ≤ q) (n r : ℕ) : minCoveringCard q n r ≤ q ^ n := by
  have : Nonempty (Fin q) := ⟨⟨0, hq⟩⟩
  simpa [Nat.card_eq_fintype_card, Fintype.card_pi, Fintype.card_fin] using
    minCoveringCard_le_natCard (C := (Set.univ : Set (Fin n → Fin q))) Set.univ_nonempty
      ((coveringRadius_le_iff Set.univ_nonempty).mpr fun y ↦
        ⟨y, Set.mem_univ y, self_mem_hammingBall y r⟩)

/-- Whenever `n ≤ r` and `1 ≤ q`, `minCoveringCard q n r = 1`. -/
theorem minCoveringCard_eq_one_of_le {q : ℕ} (hq : 1 ≤ q) {n r : ℕ} (hr : n ≤ r) :
    minCoveringCard q n r = 1 := by
  let x₀ : Fin n → Fin q := fun _ ↦ ⟨0, hq⟩
  have hle := minCoveringCard_le_natCard (Set.singleton_nonempty x₀)
    ((coveringRadius_le_iff (Set.singleton_nonempty x₀)).mpr fun y ↦ ⟨x₀, Set.mem_singleton x₀,
      mem_hammingBall.mpr ((hammingDist_le_card_fintype (x := x₀) (y := y)).trans
        (by simpa [Fintype.card_fin]))⟩)
  have hpos := minCoveringCard_pos hq n r
  simp only [Nat.card_eq_fintype_card, Set.card_singleton] at hle; omega

/-- Concrete `[Nontrivial]` witness: `K_2(3, 1) = 2` (attained by the binary repetition code). -/
theorem minCoveringCard_two_three_one : minCoveringCard 2 3 1 = 2 := by
  have hlb : 2 ≤ minCoveringCard 2 3 1 := by
    have h := pow_le_minCoveringCard_mul_hammingBallVolume (q := 2) (by decide) 3 1
    have hV : hammingBallVolume 2 3 1 = 4 := by
      rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]; decide
    rw [hV] at h; omega
  let c₀ : Fin 3 → Fin 2 := fun _ ↦ 0; let c₁ : Fin 3 → Fin 2 := fun _ ↦ 1
  have hne : c₀ ≠ c₁ := fun h ↦ by have := congrFun h 0; simp [c₀, c₁] at this
  have hcov : coveringRadius ({c₀, c₁} : Set (Fin 3 → Fin 2)) ≤ 1 := by
    rw [coveringRadius_le_iff (Set.insert_nonempty c₀ _)]; intro y
    have hsum : hammingDist c₀ y + hammingDist c₁ y = 3 := by
      simp only [hammingDist, Finset.card_filter, Fin.sum_univ_three, c₀, c₁]
      generalize y 0 = a; generalize y 1 = b; generalize y 2 = c
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    by_cases h0 : hammingDist c₀ y ≤ 1 <;>
      [exact ⟨c₀, Set.mem_insert c₀ _, mem_hammingBall.mpr h0⟩;
       exact ⟨c₁, Set.mem_insert_of_mem c₀ (Set.mem_singleton c₁), mem_hammingBall.mpr (by omega)⟩]
  have hub := minCoveringCard_le_natCard (Set.insert_nonempty c₀ _) hcov
  have hcard : Nat.card ({c₀, c₁} : Set (Fin 3 → Fin 2)) = 2 := by
    classical
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; simp [Finset.card_pair hne]
  omega

/-- **Greedy nonlinear covering**: `∃ C ⊆ ι → α` nonempty with `coveringRadius C ≤ r` and
`|C| ≤ q^n * log(q^n) / V_q(n, r) + 1`. -/
theorem exists_code_greedy_covering {ι α : Type*} [Fintype ι] [Fintype α] [Nonempty α]
    [DecidableEq α] (r : ℕ) : ∃ C : Set (ι → α), C.Nonempty ∧ coveringRadius C ≤ r ∧
      (Nat.card C : ℝ) ≤ ((Fintype.card α : ℝ) ^ Fintype.card ι) *
        Real.log ((Fintype.card α : ℝ) ^ Fintype.card ι) /
        (hammingBallVolume (Fintype.card α) (Fintype.card ι) r : ℝ) + 1 := by
  classical
  set q : ℕ := Fintype.card α; set n : ℕ := Fintype.card ι
  set Vnat : ℕ := hammingBallVolume q n r; set N : ℝ := (q : ℝ) ^ n; set V : ℝ := (Vnat : ℝ)
  have hN1 : 1 ≤ N := one_le_pow₀ (by exact_mod_cast Fintype.card_pos)
  have hN0 : 0 < N := by linarith
  have hV0 : 0 < V := by dsimp [V, Vnat]; exact_mod_cast hammingBallVolume_pos q n r
  have h1m_nn : 0 ≤ 1 - V / N := sub_nonneg.mpr ((div_le_one hN0).mpr
    (by dsimp [V, Vnat, N]; exact_mod_cast hammingBallVolume_le_pow Fintype.card_pos n r))
  let unc : Finset (ι → α) → Finset (ι → α) :=
    fun S ↦ Finset.univ.filter fun y ↦ ∀ c ∈ S, y ∉ hammingBall c r
  have hstep : ∀ S : Finset (ι → α), ∃ x : ι → α,
      ((unc (insert x S)).card : ℝ) ≤ ((unc S).card : ℝ) * (1 - V / N) := fun S ↦ by
    have hsum : ∑ x : ι → α, (unc S ∩ hammingBall x r).card = (unc S).card * Vnat := by
      simp_rw [← Finset.filter_mem_eq_inter, Finset.card_filter]; rw [Finset.sum_comm]
      have hinner : ∀ y ∈ unc S, (∑ x : ι → α, if y ∈ hammingBall x r then 1 else 0) = Vnat := by
        intro y _
        rw [← Finset.card_filter,
          show (Finset.univ.filter fun x : ι → α ↦ y ∈ hammingBall x r) = hammingBall y r by
            ext x; simp [mem_hammingBall, hammingDist_comm],
          card_hammingBall]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
    obtain ⟨x, -, hxmax⟩ := Finset.exists_max_image Finset.univ
      (fun z : ι → α ↦ (unc S ∩ hammingBall z r).card) Finset.univ_nonempty
    have havg : (unc S).card * Vnat ≤ q ^ n * (unc S ∩ hammingBall x r).card :=
      hsum.symm.trans_le ((Finset.sum_le_sum fun z hz ↦ hxmax z hz).trans_eq (by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, smul_eq_mul]; simp [q, n]))
    refine ⟨x, ?_⟩; rw [show unc (insert x S) = unc S \ hammingBall x r by
      ext y; simp [unc, Finset.mem_sdiff, and_comm]]
    have hr : ((unc S ∩ hammingBall x r).card : ℝ) + ((unc S \ hammingBall x r).card : ℝ) =
        ((unc S).card : ℝ) := by exact_mod_cast Finset.card_inter_add_card_sdiff _ _
    have havg_r : ((unc S).card : ℝ) * V / N ≤ ((unc S ∩ hammingBall x r).card : ℝ) :=
      (div_le_iff₀ hN0).mpr (by dsimp [V, N]; linarith [show ((unc S).card : ℝ) * (Vnat : ℝ) ≤
        (q : ℝ) ^ n * ((unc S ∩ hammingBall x r).card : ℝ) by exact_mod_cast havg])
    linarith [show ((unc S).card : ℝ) * (1 - V / N) =
      ((unc S).card : ℝ) - ((unc S).card : ℝ) * V / N by ring]
  have hiter : ∀ k : ℕ, ∃ S : Finset (ι → α), (0 < k → S.Nonempty) ∧ S.card ≤ k ∧
      ((unc S).card : ℝ) ≤ N * (1 - V / N) ^ k := fun k ↦ by
    induction k with
    | zero => exact ⟨∅, fun h ↦ absurd h (Nat.lt_irrefl 0), le_rfl,
        by simp [unc, N, q, n, Fintype.card_pi]⟩
    | succ k ih =>
      obtain ⟨S, -, hcard, hunc⟩ := ih; obtain ⟨x, hx⟩ := hstep S
      exact ⟨insert x S, fun _ ↦ Finset.insert_nonempty x S,
        (Finset.card_insert_le x S).trans (Nat.succ_le_succ hcard),
        hx.trans ((mul_le_mul_of_nonneg_right hunc h1m_nn).trans_eq (by rw [pow_succ]; ring))⟩
  set t : ℝ := N * Real.log N / V; set m : ℕ := ⌊t⌋₊ + 1
  have ht0 : 0 ≤ t := div_nonneg (mul_nonneg hN0.le (Real.log_nonneg hN1)) hV0.le
  obtain ⟨S, hSne, hScard, hSunc⟩ := hiter m; have hS_ne : S.Nonempty := hSne (Nat.succ_pos _)
  have hlog_lt : Real.log N < (m : ℝ) * (V / N) := by
    have h := mul_lt_mul_of_pos_right (show t < (m : ℝ) by
      dsimp [m]; push_cast; exact Nat.lt_floor_add_one t) (div_pos hV0 hN0)
    rwa [show t * (V / N) = Real.log N by dsimp [t]; field_simp [hV0.ne', hN0.ne']] at h
  have h1e : 1 - V / N ≤ Real.exp (-(V / N)) := by linarith [Real.add_one_le_exp (-(V / N))]
  have hpow : (1 - V / N) ^ m ≤ Real.exp (-((m : ℝ) * (V / N))) :=
    (pow_le_pow_left₀ h1m_nn h1e m).trans_eq (by rw [← Real.exp_natCast_mul]; ring_nf)
  have hexp_lt : Real.exp (-((m : ℝ) * (V / N))) < N⁻¹ :=
    (Real.exp_lt_exp.mpr (by linarith : -((m : ℝ) * (V / N)) < -Real.log N)).trans_eq
      (by rw [Real.exp_neg, Real.exp_log hN0])
  have hunc_lt_nat : (unc S).card < 1 := by
    exact_mod_cast (hSunc.trans (mul_le_mul_of_nonneg_left hpow hN0.le)).trans_lt
      ((mul_lt_mul_of_pos_left hexp_lt hN0).trans_eq (mul_inv_cancel₀ hN0.ne'))
  refine ⟨(S : Set (ι → α)), Finset.coe_nonempty.mpr hS_ne, ?_, ?_⟩
  · rw [coveringRadius_le_iff (Finset.coe_nonempty.mpr hS_ne)]; intro y; by_contra hnot
    push Not at hnot
    have : 0 < (unc S).card :=
      Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun c hc ↦ hnot c hc⟩⟩
    omega
  · rw [Nat.card_coe_set_eq, Set.ncard_coe_finset]
    exact (Nat.cast_le.mpr hScard).trans
      (by simp only [m, Nat.cast_add, Nat.cast_one]; linarith [Nat.floor_le ht0])

private lemma tendsto_logb_minCoveringCard_div_aux {q : ℕ} {ρ L : ℝ} (hq : 2 ≤ q)
    (hV : Tendsto (fun n : ℕ ↦ Real.logb q (hammingBallVolume q n ⌊ρ * n⌋₊) / n) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ Real.logb q (minCoveringCard q n ⌊ρ * n⌋₊) / n) atTop (nhds (1 - L)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  refine tendsto_covering_rate_sandwich hV
    (tendsto_logb_linear_div (q := q) (a := Real.log q) (b := 1) (Real.log_pos hq1)) ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    have hK0 : (0 : ℝ) < minCoveringCard q n ⌊ρ * n⌋₊ :=
      Nat.cast_pos.mpr (minCoveringCard_pos (by omega) n _)
    have hV0 : (0 : ℝ) < hammingBallVolume q n ⌊ρ * n⌋₊ :=
      Nat.cast_pos.mpr (hammingBallVolume_pos q n _)
    have hlog := Real.logb_le_logb_of_le hq1 (by positivity)
      (by exact_mod_cast pow_le_minCoveringCard_mul_hammingBallVolume (by omega) n _ :
        (q : ℝ) ^ n ≤ (minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) * (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ))
    rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one, Real.logb_mul hK0.ne' hV0.ne'] at hlog
    rw [mul_div_cancel₀ _ hn0.ne']; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    have : Nonempty (Fin q) := ⟨⟨0, by omega⟩⟩
    obtain ⟨C, hCne, hCcov, hCcard⟩ :=
      exists_code_greedy_covering (ι := Fin n) (α := Fin q) ⌊ρ * n⌋₊
    simp only [Fintype.card_fin] at hCcard
    have hKle : (minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) ≤ (Nat.card C : ℝ) :=
      Nat.cast_le.mpr (minCoveringCard_le_natCard hCne hCcov)
    have hV0 : (0 : ℝ) < hammingBallVolume q n ⌊ρ * n⌋₊ :=
      Nat.cast_pos.mpr (hammingBallVolume_pos q n _)
    have h1_le : (1 : ℝ) ≤ (q : ℝ) ^ n / (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) :=
      (one_le_div hV0).mpr (by exact_mod_cast hammingBallVolume_le_pow (by omega) n _)
    have hK_ub : (minCoveringCard q n ⌊ρ * n⌋₊ : ℝ) ≤
        ((q : ℝ) ^ n * ((n : ℝ) * Real.log q + 1)) / (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) := by
      rw [Real.log_pow] at hCcard; linarith [show ((q : ℝ) ^ n * ((n : ℝ) * Real.log q + 1)) /
        (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) = (q : ℝ) ^ n * ((n : ℝ) * Real.log q) /
        (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ) + (q : ℝ) ^ n / (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ)
        by ring]
    have hlog := Real.logb_le_logb_of_le hq1
      (Nat.cast_pos.mpr (minCoveringCard_pos (by omega) n _)) hK_ub
    rw [Real.logb_div (by positivity) hV0.ne', Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
    rw [mul_div_cancel₀ _ hn0.ne', mul_div_cancel₀ _ hn0.ne']; linarith

/-- **First-order optimal covering rate** (`ρ ∈ [0, 1 - 1 / q]`): `→ 1 - H_q(ρ)`. -/
theorem tendsto_logb_minCoveringCard_div {q : ℕ} {ρ : ℝ} (hq : 2 ≤ q)
    (hρ : ρ ∈ Icc (0 : ℝ) (1 - 1 / (q : ℝ))) :
    Tendsto (fun n : ℕ ↦ Real.logb q (minCoveringCard q n ⌊ρ * n⌋₊) / n)
      atTop (nhds (1 - Real.qaryEntropyBase q ρ)) :=
  tendsto_logb_minCoveringCard_div_aux hq (tendsto_logb_hammingBallVolume_div hq hρ)

/-- **First-order optimal covering rate** (`ρ ≥ 1 - 1 / q`): `→ 0`. -/
theorem tendsto_logb_minCoveringCard_div_of_ge {q : ℕ} {ρ : ℝ} (hq : 2 ≤ q)
    (hρ : 1 - 1 / (q : ℝ) ≤ ρ) :
    Tendsto (fun n : ℕ ↦ Real.logb q (minCoveringCard q n ⌊ρ * n⌋₊) / n) atTop (nhds 0) := by
  simpa using tendsto_logb_minCoveringCard_div_aux hq
    (tendsto_logb_hammingBallVolume_div_of_ge hq hρ)
end MinCoveringCard

section MinLinearCoveringDim
/-- Minimal $F$-dimension $k_F(n, r)$ of a linear code $C \le F^n$ with covering radius $\le r$. -/
noncomputable def minLinearCoveringDim (F : Type*) [Field F] [Fintype F] (n r : ℕ) : ℕ := by
  classical
  exact sInf {k : ℕ | ∃ C : LinearCode F (Fin n), Module.finrank F C = k ∧
    coveringRadius (C : Set (Fin n → F)) ≤ r}

theorem minLinearCoveringDim_def (F : Type*) [Field F] [Fintype F] [DecidableEq F] (n r : ℕ) :
    minLinearCoveringDim F n r = sInf {k : ℕ | ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ coveringRadius (C : Set (Fin n → F)) ≤ r} := by
  unfold minLinearCoveringDim; congr 1; ext k
  exact exists_congr fun C ↦ and_congr_right fun _ ↦ by
    rw [show @coveringRadius (Fin n) F _ _ (Classical.decEq F) (C : Set (Fin n → F)) =
      coveringRadius (C : Set (Fin n → F)) by congr 1]

/-- `minLinearCoveringDim F n r` is attained by a linear code of covering radius `≤ r`. -/
theorem exists_linearCode_of_minLinearCoveringDim (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (n r : ℕ) : ∃ C : LinearCode F (Fin n), Module.finrank F C = minLinearCoveringDim F n r ∧
      coveringRadius (C : Set (Fin n → F)) ≤ r := by
  rw [minLinearCoveringDim_def]
  exact Nat.sInf_mem
    (s := {k : ℕ | ∃ C : LinearCode F (Fin n),
      Module.finrank F C = k ∧ coveringRadius (C : Set (Fin n → F)) ≤ r})
    ⟨Module.finrank F (⊤ : LinearCode F (Fin n)), ⊤, rfl,
      (coveringRadius_le_iff ⟨0, Submodule.zero_mem ⊤⟩).mpr fun y ↦
        ⟨y, Submodule.mem_top, self_mem_hammingBall y r⟩⟩

/-- Any linear code with `coveringRadius C ≤ r` upper-bounds `minLinearCoveringDim F n r`. -/
theorem minLinearCoveringDim_le_finrank {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n r : ℕ} {C : LinearCode F (Fin n)} (hr : coveringRadius (C : Set (Fin n → F)) ≤ r) :
    minLinearCoveringDim F n r ≤ Module.finrank F C := by
  rw [minLinearCoveringDim_def]; exact Nat.sInf_le ⟨C, rfl, hr⟩

/-- **Sphere-covering lower bound**: `|F|^n ≤ |F|^(minLinearCoveringDim F n r) * V_{|F|}(n, r)`. -/
theorem pow_le_pow_minLinearCoveringDim_mul_hammingBallVolume (F : Type*) [Field F] [Fintype F]
    (n r : ℕ) : Fintype.card F ^ n ≤
      Fintype.card F ^ minLinearCoveringDim F n r * hammingBallVolume (Fintype.card F) n r := by
  classical
  obtain ⟨C, hdim, hr⟩ := exists_linearCode_of_minLinearCoveringDim F n r
  have hcov := pow_le_natCard_mul_hammingBallVolume_of_coveringRadius_le ⟨0, C.zero_mem⟩ hr
  have hcard : Nat.card (C : Set (Fin n → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = Fintype.card F ^ Module.finrank F C
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C)]
  rwa [hcard, hdim, Fintype.card_fin] at hcov

/-- The minimal linear covering dimension never exceeds the block length `n`. -/
theorem minLinearCoveringDim_le (F : Type*) [Field F] [Fintype F] (n r : ℕ) :
    minLinearCoveringDim F n r ≤ n := by
  classical
  simpa [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] using
    minLinearCoveringDim_le_finrank (C := (⊤ : LinearCode F (Fin n)))
      ((coveringRadius_le_iff ⟨0, Submodule.zero_mem ⊤⟩).mpr fun y ↦
        ⟨y, Submodule.mem_top, self_mem_hammingBall y r⟩)

/-- Whenever `n ≤ r`, `minLinearCoveringDim F n r = 0`. -/
theorem minLinearCoveringDim_eq_zero_of_le (F : Type*) [Field F] [Fintype F] {n r : ℕ}
    (hr : n ≤ r) : minLinearCoveringDim F n r = 0 := by
  classical
  simpa [finrank_bot] using minLinearCoveringDim_le_finrank (C := (⊥ : LinearCode F (Fin n)))
    ((coveringRadius_le_iff ⟨0, Submodule.zero_mem ⊥⟩).mpr fun y ↦ ⟨0, Submodule.zero_mem ⊥,
      mem_hammingBall.mpr ((hammingDist_le_card_fintype (x := 0) (y := y)).trans
        (by simpa [Fintype.card_fin]))⟩)

/-- Concrete `[Nontrivial]` witness: `minLinearCoveringDim (ZMod 2) 3 1 = 1` (repetition code). -/
theorem minLinearCoveringDim_zmod_two_three_one : minLinearCoveringDim (ZMod 2) 3 1 = 1 := by
  classical
  have hlb : 1 ≤ minLinearCoveringDim (ZMod 2) 3 1 := by
    have h := pow_le_pow_minLinearCoveringDim_mul_hammingBallVolume (ZMod 2) 3 1
    have hV : hammingBallVolume 2 3 1 = 4 := by
      rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]; decide
    simp only [ZMod.card, hV] at h; by_contra hlt
    rw [show minLinearCoveringDim (ZMod 2) 3 1 = 0 by omega] at h; norm_num at h
  have hub := minLinearCoveringDim_le_finrank
    ((isPerfectCode_iff_coveringRadius_le_and_pairwiseDisjoint.mp
      isPerfectCode_repetitionCode_fin_three_zmod_two).2).1
  have hcard : Nat.card (repetitionCode (ZMod 2) (Fin 3)) = 2 := by
    rw [natCard_repetitionCode]; simp
  rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card] at hcard
  have hdim : Module.finrank (ZMod 2) (repetitionCode (ZMod 2) (Fin 3)) = 1 :=
    Nat.pow_right_injective (by decide : 1 < 2) (by simpa using hcard)
  omega
end MinLinearCoveringDim

namespace LinearCode
section CohenFrankl
private lemma card_filter_equiv_image {α β : Type*} [Fintype α] [DecidableEq β] (e : α ≃ β)
    (T : Finset β) : (Finset.univ.filter fun a : α ↦ e a ∈ T).card = T.card := by
  classical
  exact Finset.card_bij (fun a _ ↦ e a) (fun _ ha ↦ (Finset.mem_filter.mp ha).2)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ⟨e.symm b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hb⟩,
      e.apply_symm_apply b⟩)

/-- **Cohen–Frankl coset-squaring**: adjoining `span F {v}` satisfies `|U'| * |F|^|ι| ≤ |U|^2`. -/
theorem exists_add_span_uncovered_sq_le {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (C : LinearCode F ι) (r : ℕ) :
    ∃ v : ι → F, Nat.card {y : ι → F | ∀ c ∈ C ⊔ Submodule.span F {v}, y ∉ hammingBall c r} *
      Fintype.card F ^ Fintype.card ι ≤
        Nat.card {y : ι → F | ∀ c ∈ C, y ∉ hammingBall c r} ^ 2 := by
  classical
  let U : Finset (ι → F) := Finset.univ.filter fun y ↦ ∀ c ∈ C, y ∉ hammingBall c r
  let U' : (ι → F) → Finset (ι → F) := fun v ↦
    Finset.univ.filter fun y ↦ ∀ c ∈ C ⊔ Submodule.span F {v}, y ∉ hammingBall c r
  have hsub : ∀ v : ι → F, U' v ⊆ U.filter fun y ↦ y - v ∈ U := fun v y hy ↦ by
    have hy' := (Finset.mem_filter.mp hy).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ y, fun c hc ↦
      hy' c (Submodule.mem_sup_left hc)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun c hc hmem ↦
      hy' (c + v) (Submodule.add_mem_sup hc (Submodule.subset_span (Set.mem_singleton v))) ?_⟩⟩
    rw [mem_hammingBall] at hmem ⊢; rwa [show hammingDist (c + v) y = hammingDist c (y - v) by
      simp only [hammingDist]; congr 1; ext i; simp [eq_sub_iff_add_eq]]
  have hsum_le : ∑ v : ι → F, (U' v).card ≤ U.card ^ 2 := by
    refine (Finset.sum_le_sum fun v _ ↦ (Finset.card_le_card (hsub v)).trans_eq
      (Finset.card_filter _ _)).trans_eq ?_
    rw [Finset.sum_comm]
    have hinner : ∀ y ∈ U, (∑ v : ι → F, if y - v ∈ U then 1 else 0) = U.card := fun y _ ↦ by
      rw [← Finset.card_filter]; exact card_filter_equiv_image (Equiv.subLeft y) U
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, sq]
  obtain ⟨v, -, hv_min⟩ := Finset.exists_min_image Finset.univ (fun z : ι → F ↦ (U' z).card)
    Finset.univ_nonempty
  refine ⟨v, ?_⟩
  rw [show Nat.card {y : ι → F | ∀ c ∈ C, y ∉ hammingBall c r} = U.card by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext y; simp [U],
    show Nat.card {y : ι → F | ∀ c ∈ C ⊔ Submodule.span F {v}, y ∉ hammingBall c r} = (U' v).card by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext y; simp [U']]
  exact (by simp [Finset.sum_const, Fintype.card_pi, mul_comm] :
    (U' v).card * Fintype.card F ^ Fintype.card ι = ∑ _z : ι → F, (U' v).card).trans_le
    ((Finset.sum_le_sum fun z hz ↦ hv_min z hz).trans hsum_le)

private lemma card_zero_mul_le_of_moments {Ω : Type*} [Fintype Ω] (X : Ω → ℝ) {μ : ℝ} (hμ : 0 < μ)
    (h1 : ∑ ω, X ω = Fintype.card Ω * μ) (h2 : ∑ ω, (X ω) ^ 2 ≤ Fintype.card Ω * (μ + μ ^ 2))
    (T : Finset Ω) (hT : ∀ ω ∈ T, X ω = 0) : (T.card : ℝ) * μ ≤ Fintype.card Ω := by
  have hexp : ∑ ω : Ω, (X ω - μ) ^ 2 =
      (∑ ω : Ω, (X ω) ^ 2) - 2 * μ * (∑ ω : Ω, X ω) + (Fintype.card Ω : ℝ) * μ ^ 2 := by
    simp_rw [show ∀ ω, (X ω - μ) ^ 2 = (X ω) ^ 2 - 2 * μ * X ω + μ ^ 2 from fun _ ↦ by ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hcheb : (T.card : ℝ) * μ ^ 2 ≤ ∑ ω : Ω, (X ω - μ) ^ 2 :=
    (by rw [Finset.sum_const, nsmul_eq_mul] : (T.card : ℝ) * μ ^ 2 = ∑ _ω ∈ T, μ ^ 2).trans_le
      ((Finset.sum_le_sum fun ω hω ↦ by rw [hT ω hω]; simp).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _))
  rw [h1] at hexp; nlinarith

private lemma card_affine_pair_hits {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype ι]
    [DecidableEq ι] (k : ℕ) (S₁ S₂ : Finset (ι → F)) {u₁ u₂ : Fin k → F} (hne : u₁ ≠ u₂) :
    (Fintype.card F ^ Fintype.card ι) *
      (Finset.univ.filter fun ω : (Fin k → (ι → F)) × (ι → F) ↦
        ω.2 + ∑ j : Fin k, u₁ j • ω.1 j ∈ S₁ ∧ ω.2 + ∑ j : Fin k, u₂ j • ω.1 j ∈ S₂).card =
      (Fintype.card F ^ Fintype.card ι) ^ k * (S₁.card * S₂.card) := by
  classical
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne
  set d : F := u₂ j₀ - u₁ j₀; have hd : d ≠ 0 := sub_ne_zero.mpr hj₀.symm
  let sOf : (Fin k → (ι → F)) → (Fin k → F) → (ι → F) :=
    fun g u ↦ ∑ j ∈ Finset.univ.erase j₀, u j • g j
  have hws : ∀ (g : Fin k → (ι → F)) v b u,
      b + ∑ j : Fin k, u j • Function.update g j₀ v j = b + u j₀ • v + sOf g u := fun g v b u ↦ by
    dsimp [sOf]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), Function.update_self]
    have h2 : ∑ j ∈ Finset.univ.erase j₀, u j • Function.update g j₀ v j = sOf g u :=
      Finset.sum_congr rfl fun j hj ↦ by simp [(Finset.mem_erase.mp hj).1]
    rw [h2]; abel
  let e : (ι → F) × ((Fin k → (ι → F)) × (ι → F)) ≃ (Fin k → (ι → F)) × (ι → F) × (ι → F) :=
    { toFun := fun p ↦ let g' := Function.update p.2.1 j₀ p.1
        (g', p.2.2 + u₁ j₀ • p.2.1 j₀ + sOf g' u₁, p.2.2 + u₂ j₀ • p.2.1 j₀ + sOf g' u₂)
      invFun := fun z ↦ let v := d⁻¹ • ((z.2.2 - sOf z.1 u₂) - (z.2.1 - sOf z.1 u₁))
        (z.1 j₀, (Function.update z.1 j₀ v, (z.2.1 - sOf z.1 u₁) - u₁ j₀ • v))
      left_inv := fun ⟨x, g, b⟩ ↦ by
        set g' := Function.update g j₀ x
        have hv : d⁻¹ • ((b + u₂ j₀ • g j₀ + sOf g' u₂ - sOf g' u₂) -
            (b + u₁ j₀ • g j₀ + sOf g' u₁ - sOf g' u₁)) = g j₀ := by
          rw [show (b + u₂ j₀ • g j₀ + sOf g' u₂ - sOf g' u₂) -
            (b + u₁ j₀ • g j₀ + sOf g' u₁ - sOf g' u₁) = d • g j₀ by rw [sub_smul]; abel,
            inv_smul_smul₀ hd]
        exact Prod.ext (Function.update_self j₀ x g) (Prod.ext
          (by dsimp only; rw [hv, Function.update_idem, Function.update_eq_self])
          (by dsimp only; rw [hv]; abel))
      right_inv := fun ⟨g, z₁, z₂⟩ ↦ by
        set v := d⁻¹ • ((z₂ - sOf g u₂) - (z₁ - sOf g u₁))
        have hup : Function.update (Function.update g j₀ v) j₀ (g j₀) = g := by
          rw [Function.update_idem, Function.update_eq_self]
        have h2 : (z₁ - sOf g u₁) - u₁ j₀ • v + u₂ j₀ • v + sOf g u₂ = z₂ := by
          rw [show u₂ j₀ • v = u₁ j₀ • v + d • v by rw [← add_smul]; congr 1; dsimp [d]; ring,
            smul_inv_smul₀ hd]; abel
        exact Prod.ext hup (Prod.ext (by dsimp only; rw [hup, Function.update_self]; abel)
          (by dsimp only; rw [hup, Function.update_self]; exact h2)) }
  have h := card_filter_equiv_image e ((Finset.univ : Finset (Fin k → (ι → F))) ×ˢ (S₁ ×ˢ S₂))
  rw [show (Finset.univ.filter fun p ↦ e p ∈ (Finset.univ : Finset _) ×ˢ (S₁ ×ˢ S₂)) =
      (Finset.univ : Finset (ι → F)) ×ˢ (Finset.univ.filter fun ω : (Fin k → (ι → F)) × (ι → F) ↦
        ω.2 + ∑ j : Fin k, u₁ j • ω.1 j ∈ S₁ ∧ ω.2 + ∑ j : Fin k, u₂ j • ω.1 j ∈ S₂) by
        ext ⟨x, g, b⟩; simp [e, ← hws],
    Finset.card_product, Finset.card_product, Finset.card_product] at h
  simpa [Fintype.card_fun] using h

private lemma exists_linearCode_chebyshev_init {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (k r : ℕ) : ∃ C : LinearCode F ι, Module.finrank F C ≤ k + 1 ∧
      Nat.card {y : ι → F | ∀ c ∈ C, y ∉ hammingBall c r} *
        (Fintype.card F ^ k * hammingBallVolume (Fintype.card F) (Fintype.card ι) r) ≤
      (Fintype.card F ^ Fintype.card ι) ^ 2 := by
  classical
  set q : ℕ := Fintype.card F; set n : ℕ := Fintype.card ι
  set N : ℕ := q ^ n; set M : ℕ := q ^ k; set V : ℕ := hammingBallVolume q n r
  have hN_card : Fintype.card (ι → F) = N := by simp [N, q, n]
  have hM_card : Fintype.card (Fin k → F) = M := by simp [M, q]
  let Ω := (Fin k → (ι → F)) × (ι → F)
  have hΩ_card : Fintype.card Ω = N ^ (k + 1) := by
    simp only [Ω, Fintype.card_prod, Fintype.card_fun, hN_card, Fintype.card_fin, pow_succ]
  let w : Ω → (Fin k → F) → (ι → F) := fun ω u ↦ ω.2 + ∑ j : Fin k, u j • ω.1 j
  let Cof : Ω → LinearCode F ι := fun ω ↦ Submodule.span F (insert ω.2 (Set.range ω.1))
  let hit : (ι → F) → (Fin k → F) → Finset Ω :=
    fun y u ↦ Finset.univ.filter fun ω ↦ w ω u ∈ hammingBall y r
  let unc : Ω → Finset (ι → F) :=
    fun ω ↦ Finset.univ.filter fun y ↦ ∀ c ∈ Cof ω, y ∉ hammingBall c r
  have hw_mem : ∀ ω u, w ω u ∈ Cof ω := fun ω u ↦
    Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert _ _)) (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨j, rfl⟩)))
  have hdim_le : ∀ ω : Ω, Module.finrank F (Cof ω) ≤ k + 1 := fun ω ↦ by
    let S : Finset (ι → F) := insert ω.2 (Finset.univ.image ω.1)
    have hS : Cof ω = Submodule.span F (S : Set (ι → F)) := by
      dsimp [Cof, S]; congr 1; ext x; simp
    rw [hS]
    exact (finrank_span_le_card (S : Set (ι → F))).trans (by
      simpa [S] using (Finset.card_insert_le ω.2 (Finset.univ.image ω.1)).trans
        (Nat.succ_le_succ (Finset.card_image_le.trans (by simp))))
  have hcard_one : ∀ y u, (hit y u).card = N ^ k * V := fun y u ↦ by
    let e : Ω ≃ (Fin k → (ι → F)) × (ι → F) :=
      { toFun := fun ω ↦ (ω.1, w ω u), invFun := fun p ↦ (p.1, p.2 - ∑ j : Fin k, u j • p.1 j)
        left_inv := fun ⟨g, b⟩ ↦ by ext <;> simp [w]
        right_inv := fun ⟨g, z⟩ ↦ by ext <;> simp [w] }
    simpa [hit, e, Finset.card_product, Fintype.card_fun, hN_card, card_hammingBall] using
      card_filter_equiv_image e ((Finset.univ : Finset (Fin k → (ι → F))) ×ˢ hammingBall y r)
  have hcard_two : ∀ y u₁ u₂, u₁ ≠ u₂ → N * (hit y u₁ ∩ hit y u₂).card = N ^ k * V ^ 2 :=
    fun y u₁ u₂ hne ↦ by
      have h := card_affine_pair_hits k (hammingBall y r) (hammingBall y r) hne
      rw [show (Finset.univ.filter fun ω : Ω ↦ ω.2 + ∑ j, u₁ j • ω.1 j ∈ hammingBall y r ∧
          ω.2 + ∑ j, u₂ j • ω.1 j ∈ hammingBall y r) = hit y u₁ ∩ hit y u₂ by
        ext ω; simp [hit, w, Finset.mem_inter]] at h
      simpa [N, V, q, n, card_hammingBall, sq] using h
  have hN_pos : 0 < N := pow_pos Fintype.card_pos n
  have hM_pos : 0 < M := pow_pos Fintype.card_pos k
  have hV_pos : 0 < V := hammingBallVolume_pos q n r
  have hΩ_pos : 0 < Fintype.card Ω := by rw [hΩ_card]; positivity
  have hpoint : ∀ y : ι → F, ((Finset.univ.filter fun ω : Ω ↦ y ∈ unc ω).card : ℝ) *
      ((M : ℝ) * (V : ℝ)) ≤ (Fintype.card Ω : ℝ) * (N : ℝ) := fun y ↦ by
    let X : Ω → ℝ := fun ω ↦ ((Finset.univ.filter fun u : Fin k → F ↦ ω ∈ hit y u).card : ℝ)
    set μ : ℝ := (M : ℝ) * (V : ℝ) / (N : ℝ)
    have hsum1 : ∑ ω : Ω, X ω = (Fintype.card Ω : ℝ) * μ := by
      have hnat : ∑ ω : Ω, (Finset.univ.filter fun u : Fin k → F ↦ ω ∈ hit y u).card =
          M * (N ^ k * V) := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        simp_rw [← Finset.card_filter, show ∀ u, (Finset.univ.filter fun ω ↦ ω ∈ hit y u) = hit y u
          from fun u ↦ by ext ω; simp, hcard_one y, Finset.sum_const, Finset.card_univ, hM_card,
          smul_eq_mul]
      rw [show ∑ ω : Ω, X ω = (M : ℝ) * ((N : ℝ) ^ k * (V : ℝ)) by
        dsimp [X]; rw [← Nat.cast_sum, hnat]; push_cast; rfl, hΩ_card]
      push_cast; dsimp [μ]; rw [pow_succ]; field_simp [hN_pos.ne']
    have hsum2 : ∑ ω : Ω, (X ω) ^ 2 ≤ (Fintype.card Ω : ℝ) * (μ + μ ^ 2) := by
      have hnat : ∑ ω : Ω, ((Finset.univ.filter fun u : Fin k → F ↦ ω ∈ hit y u).card) ^ 2 =
          ∑ u₁ : Fin k → F, ∑ u₂ : Fin k → F, (hit y u₁ ∩ hit y u₂).card := by
        have hstep : ∀ ω : Ω, ((Finset.univ.filter fun u : Fin k → F ↦ ω ∈ hit y u).card) ^ 2 =
            ∑ u₁ : Fin k → F, ∑ u₂ : Fin k → F,
              if ω ∈ hit y u₁ ∧ ω ∈ hit y u₂ then 1 else 0 := fun ω ↦ by
          rw [sq, Finset.card_filter, Finset.sum_mul]
          refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun u₂ _ ↦ by
            split_ifs <;> simp_all
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₁ _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u₂ _ ↦ ?_
        rw [← Finset.card_filter]; congr 1; ext ω; simp [Finset.mem_inter]
      have hpair_r : ∀ u₁ u₂ : Fin k → F, u₁ ≠ u₂ →
          ((hit y u₁ ∩ hit y u₂).card : ℝ) = (N : ℝ) ^ k * (V : ℝ) ^ 2 / (N : ℝ) := fun u₁ u₂ h ↦ by
        rw [eq_div_iff (by positivity : (N : ℝ) ≠ 0), mul_comm]; exact_mod_cast hcard_two y u₁ u₂ h
      have hterm : ∀ u₁ : Fin k → F, ∑ u₂ : Fin k → F, ((hit y u₁ ∩ hit y u₂).card : ℝ) =
          (N : ℝ) ^ k * (V : ℝ) + ((M : ℝ) - 1) * ((N : ℝ) ^ k * (V : ℝ) ^ 2 / (N : ℝ)) :=
        fun u₁ ↦ by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u₁), Finset.inter_self, hcard_one y u₁,
            Finset.sum_congr rfl fun u₂ hu₂ ↦ hpair_r u₁ u₂ (Finset.mem_erase.mp hu₂).1.symm,
            Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₁), Finset.card_univ,
            hM_card, nsmul_eq_mul, Nat.cast_sub hM_pos]; push_cast; ring
      rw [show ∑ ω : Ω, (X ω) ^ 2 = ∑ u₁, ∑ u₂, ((hit y u₁ ∩ hit y u₂).card : ℝ) by
        simpa [X, Nat.cast_sum, Nat.cast_pow] using congrArg (Nat.cast (R := ℝ)) hnat]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, hM_card, nsmul_eq_mul]
      have hp1 : (Fintype.card Ω : ℝ) * μ = (M : ℝ) * ((N : ℝ) ^ k * (V : ℝ)) := by
        rw [hΩ_card]; push_cast; dsimp [μ]; rw [pow_succ]; field_simp [hN_pos.ne']
      have hp2 : (Fintype.card Ω : ℝ) * μ ^ 2 =
          (M : ℝ) * ((M : ℝ) * ((N : ℝ) ^ k * (V : ℝ) ^ 2 / (N : ℝ))) := by
        rw [hΩ_card]; push_cast; dsimp [μ]; rw [pow_succ]; field_simp [hN_pos.ne']
      nlinarith [show 0 ≤ (M : ℝ) * ((N : ℝ) ^ k * (V : ℝ) ^ 2 / (N : ℝ)) by positivity]
    have hμ_le := card_zero_mul_le_of_moments X (by positivity) hsum1 hsum2
      (Finset.univ.filter fun ω : Ω ↦ y ∈ unc ω) fun ω hω ↦ by
        have hunc := (Finset.mem_filter.mp (Finset.mem_filter.mp hω).2).2
        dsimp [X]; rw [Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun u _ hm ↦
          hunc (w ω u) (hw_mem ω u) (by simpa [hit, mem_hammingBall, hammingDist_comm] using hm)),
          Nat.cast_zero]
    have hmul := mul_le_mul_of_nonneg_right hμ_le (by positivity : 0 ≤ (N : ℝ))
    rwa [show ((Finset.univ.filter fun ω : Ω ↦ y ∈ unc ω).card : ℝ) * μ * (N : ℝ) =
      ((Finset.univ.filter fun ω : Ω ↦ y ∈ unc ω).card : ℝ) * ((M : ℝ) * (V : ℝ))
      by dsimp [μ]; field_simp [hN_pos.ne']] at hmul
  have hsum_all : (∑ ω : Ω, ((unc ω).card : ℝ)) * ((M : ℝ) * (V : ℝ)) ≤
      (Fintype.card Ω : ℝ) * ((N : ℝ) ^ 2) := by
    have hnat : ∑ ω : Ω, (unc ω).card =
        ∑ y : ι → F, (Finset.univ.filter fun ω : Ω ↦ y ∈ unc ω).card := by
      simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun ω _ ↦ by rw [← Finset.card_filter]; congr 1; ext y; simp [unc]
    rw [show ∑ ω : Ω, ((unc ω).card : ℝ) =
      ∑ y : ι → F, ((Finset.univ.filter fun ω : Ω ↦ y ∈ unc ω).card : ℝ) by exact_mod_cast hnat,
      Finset.sum_mul]
    exact (Finset.sum_le_sum fun y _ ↦ hpoint y).trans_eq
      (by rw [Finset.sum_const, Finset.card_univ, hN_card, nsmul_eq_mul]; ring)
  obtain ⟨ω, -, hω_min⟩ := Finset.exists_min_image Finset.univ (fun z : Ω ↦ (unc z).card)
    Finset.univ_nonempty
  refine ⟨Cof ω, hdim_le ω, ?_⟩
  rw [show Nat.card {y : ι → F | ∀ c ∈ Cof ω, y ∉ hammingBall c r} = (unc ω).card by
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card]; congr 1; ext y; simp [unc]]
  have havg : (Fintype.card Ω : ℝ) * ((unc ω).card : ℝ) ≤ ∑ z : Ω, ((unc z).card : ℝ) :=
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] :
      _ = ∑ _z : Ω, ((unc ω).card : ℝ)).trans_le
      (Finset.sum_le_sum fun z hz ↦ by exact_mod_cast hω_min z hz)
  have hΩr : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ_pos
  have hmul := mul_le_mul_of_nonneg_right havg (by positivity : 0 ≤ (M : ℝ) * (V : ℝ))
  exact_mod_cast (by nlinarith : ((unc ω).card : ℝ) * ((M : ℝ) * (V : ℝ)) ≤ (N : ℝ) ^ 2)

/-- **Cohen–Frankl linear covering bound**: `∃ C : LinearCode F ι` with `coveringRadius C ≤ r` and
`finrank F C ≤ Nat.clog q (2 * q ^ n / V_q(n, r) + 1) + Nat.clog 2 (Nat.clog 2 (q ^ n + 1)) + 1`. -/
theorem exists_linearCode_covering_bound {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Fintype ι] (r : ℕ) : ∃ C : LinearCode F ι, coveringRadius (C : Set (ι → F)) ≤ r ∧
      Module.finrank F C ≤ Nat.clog (Fintype.card F) (2 * Fintype.card F ^ Fintype.card ι /
        hammingBallVolume (Fintype.card F) (Fintype.card ι) r + 1) +
        Nat.clog 2 (Nat.clog 2 (Fintype.card F ^ Fintype.card ι + 1)) + 1 := by
  classical
  set q : ℕ := Fintype.card F; set n : ℕ := Fintype.card ι
  set N : ℕ := q ^ n; set V : ℕ := hammingBallVolume q n r; have hq2 : 1 < q := Fintype.one_lt_card
  have hN_pos : 0 < N := pow_pos (by omega) n; have hV_pos : 0 < V := hammingBallVolume_pos q n r
  set k : ℕ := Nat.clog q (2 * N / V + 1); set s : ℕ := Nat.clog 2 (Nat.clog 2 (N + 1))
  obtain ⟨C₀, hdim₀, hunc₀⟩ := exists_linearCode_chebyshev_init (F := F) (ι := ι) k r
  have hk_pow : 2 * N ≤ q ^ k * V :=
    (show 2 * N < (2 * N / V + 1) * V by
      nlinarith [Nat.div_add_mod (2 * N) V, Nat.mod_lt (2 * N) hV_pos]).le.trans
      (Nat.mul_le_mul_right V (Nat.le_pow_clog hq2 _))
  have hbase : 2 * Nat.card {y : ι → F | ∀ c ∈ C₀, y ∉ hammingBall c r} ≤ N := by
    change Nat.card {y : ι → F | ∀ c ∈ C₀, y ∉ hammingBall c r} * (q ^ k * V) ≤ N ^ 2 at hunc₀
    have h := (Nat.mul_le_mul_left _ hk_pow).trans hunc₀; rw [sq] at h
    exact Nat.le_of_mul_le_mul_right (by linarith) hN_pos
  have hiter : ∀ j : ℕ, ∃ C : LinearCode F ι, Module.finrank F C ≤ k + 1 + j ∧
      2 ^ (2 ^ j) * Nat.card {y : ι → F | ∀ c ∈ C, y ∉ hammingBall c r} ≤ N := fun j ↦ by
    induction j with
    | zero => exact ⟨C₀, hdim₀, by simpa using hbase⟩
    | succ j ih =>
      obtain ⟨C, hdimC, huncC⟩ := ih; obtain ⟨v, hv⟩ := exists_add_span_uncovered_sq_le C r
      refine ⟨C ⊔ Submodule.span F {v}, ?_, ?_⟩
      · have hsup := Submodule.finrank_sup_add_finrank_inf_eq C (Submodule.span F {v})
        have hspan : Module.finrank F (Submodule.span F ({v} : Set (ι → F))) ≤ 1 :=
          (finrank_span_le_card _).trans (by simp)
        omega
      · have hsq : (2 ^ (2 ^ (j + 1)) *
            Nat.card {y : ι → F | ∀ c ∈ C ⊔ Submodule.span F {v}, y ∉ hammingBall c r}) * N ≤
            N * N := by
          rw [show 2 ^ (2 ^ (j + 1)) = (2 ^ (2 ^ j)) ^ 2 by rw [pow_succ, pow_mul, sq], mul_assoc]
          exact ((Nat.mul_le_mul_left _ hv).trans_eq (by ring)).trans
            ((Nat.pow_le_pow_left huncC 2).trans_eq (sq N))
        exact Nat.le_of_mul_le_mul_right hsq hN_pos
  obtain ⟨C, hdimC, huncC⟩ := hiter s
  have hN_lt : N < 2 ^ (2 ^ s) :=
    Nat.lt_of_succ_le ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_pow_clog (by decide) _)))
  have hunc0 : Nat.card {y : ι → F | ∀ c ∈ C, y ∉ hammingBall c r} = 0 := by
    by_contra hne; have := Nat.le_mul_of_pos_right (2 ^ (2 ^ s)) (Nat.pos_of_ne_zero hne); omega
  refine ⟨C, ?_, by omega⟩
  rw [coveringRadius_le_iff ⟨0, C.zero_mem⟩]; intro y; by_contra hnot; push Not at hnot
  have hpos : 0 < Nat.card {z : ι → F | ∀ c ∈ C, z ∉ hammingBall c r} := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_pos_iff.mpr ⟨⟨y, hnot⟩⟩
  omega

private lemma clog_cast_le_logb_add_one {b m : ℕ} (hb : 2 ≤ b) (hm : 1 ≤ m) :
    (Nat.clog b m : ℝ) ≤ Real.logb b m + 1 := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast (by omega : 1 < b)
  rcases eq_or_lt_of_le hm with rfl | hm1; · simp
  have hlog := Real.logb_lt_logb hb1 (by positivity)
    (by exact_mod_cast Nat.pow_pred_clog_lt_self b hm1 :
      (b : ℝ) ^ (Nat.clog b m).pred < (m : ℝ))
  rw [Real.logb_pow, Real.logb_self_eq_one hb1, mul_one, Nat.pred_eq_sub_one,
    Nat.cast_sub (Nat.clog_pos (by omega) hm1), Nat.cast_one] at hlog; linarith

private lemma tendsto_minLinearCoveringDim_div_aux {F : Type*} [Field F] [Fintype F] {ρ L : ℝ}
    (hV : Tendsto (fun n : ℕ ↦ Real.logb (Fintype.card F)
      (hammingBallVolume (Fintype.card F) n ⌊ρ * n⌋₊) / n) atTop (nhds L)) :
    Tendsto (fun n : ℕ ↦ (minLinearCoveringDim F n ⌊ρ * n⌋₊ : ℝ) / n) atTop (nhds (1 - L)) := by
  classical
  set q : ℕ := Fintype.card F; have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have herr : Tendsto (fun n : ℕ ↦
      (Real.logb 2 ((n : ℝ) * Real.logb 2 q + 3) + (Real.logb q 3 + 3)) / (n : ℝ))
      atTop (nhds 0) := by
    have h12 := (tendsto_logb_linear_div (q := 2) (a := Real.logb 2 q) (b := 3)
      (Real.logb_pos (by norm_num) hq1)).add
      (tendsto_const_nhds (x := Real.logb q 3 + 3).div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    rw [add_zero] at h12; exact h12.congr fun n ↦ (add_div _ _ _).symm
  refine tendsto_covering_rate_sandwich hV herr ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    have hV0 : (0 : ℝ) < hammingBallVolume q n ⌊ρ * n⌋₊ :=
      Nat.cast_pos.mpr (hammingBallVolume_pos q n _)
    have hlog := Real.logb_le_logb_of_le hq1 (by positivity)
      (by exact_mod_cast pow_le_pow_minLinearCoveringDim_mul_hammingBallVolume F n _ :
        (q : ℝ) ^ n ≤ ((q : ℝ) ^ minLinearCoveringDim F n ⌊ρ * n⌋₊) *
          (hammingBallVolume q n ⌊ρ * n⌋₊ : ℝ))
    rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one, Real.logb_mul (by positivity) hV0.ne',
      Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
    rw [mul_div_cancel₀ _ hn0.ne']; linarith
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn; have hn0 : (0 : ℝ) < n := by positivity
    obtain ⟨C, hcov, hdim⟩ := exists_linearCode_covering_bound (F := F) (ι := Fin n) ⌊ρ * n⌋₊
    simp only [Fintype.card_fin] at hdim; set V : ℕ := hammingBallVolume q n ⌊ρ * n⌋₊
    have hle : (minLinearCoveringDim F n ⌊ρ * n⌋₊ : ℝ) ≤ (Nat.clog q (2 * q ^ n / V + 1) : ℝ) +
        (Nat.clog 2 (Nat.clog 2 (q ^ n + 1)) : ℝ) + 1 := by
      exact_mod_cast (minLinearCoveringDim_le_finrank hcov).trans hdim
    have hV0 : (0 : ℝ) < V := Nat.cast_pos.mpr (hammingBallVolume_pos q n _)
    have hVN : (V : ℝ) ≤ (q : ℝ) ^ n := by exact_mod_cast hammingBallVolume_le_pow (by omega) n _
    have hk_ub : (Nat.clog q (2 * q ^ n / V + 1) : ℝ) ≤
        (n : ℝ) - Real.logb q V + Real.logb q 3 + 1 := by
      have hc := clog_cast_le_logb_add_one (b := q) (m := 2 * q ^ n / V + 1) hq2 (Nat.succ_pos _)
      have hdiv : ((2 * q ^ n / V : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ n / (V : ℝ) :=
        (le_div_iff₀ hV0).mpr (by exact_mod_cast Nat.div_mul_le_self (2 * q ^ n) V)
      have harg : ((2 * q ^ n / V + 1 : ℕ) : ℝ) ≤ 3 * (q : ℝ) ^ n / (V : ℝ) := by
        have h1 : (1 : ℝ) ≤ (q : ℝ) ^ n / (V : ℝ) := (one_le_div hV0).mpr hVN
        push_cast; linarith [show 3 * (q : ℝ) ^ n / (V : ℝ) =
          2 * (q : ℝ) ^ n / (V : ℝ) + (q : ℝ) ^ n / (V : ℝ) by ring]
      have hlog := Real.logb_le_logb_of_le hq1 (by positivity) harg
      rw [Real.logb_div (by positivity) hV0.ne', Real.logb_mul (by norm_num) (by positivity),
        Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog; linarith
    have hs_ub : (Nat.clog 2 (Nat.clog 2 (q ^ n + 1)) : ℝ) ≤
        Real.logb 2 ((n : ℝ) * Real.logb 2 q + 3) + 1 := by
      have ht_pos : 1 ≤ Nat.clog 2 (q ^ n + 1) :=
        Nat.clog_pos (by decide) (by have : 1 ≤ q ^ n := Nat.one_le_pow _ _ (by omega); omega)
      have hc1 :=
        clog_cast_le_logb_add_one (b := 2) (m := Nat.clog 2 (q ^ n + 1)) (by decide) ht_pos
      have hc2 := clog_cast_le_logb_add_one (b := 2) (m := q ^ n + 1) (by decide) (Nat.succ_pos _)
      simp only [Nat.cast_ofNat] at hc1 hc2
      have h2qn : ((q ^ n + 1 : ℕ) : ℝ) ≤ 2 * (q : ℝ) ^ n := by
        have : (1 : ℝ) ≤ (q : ℝ) ^ n := one_le_pow₀ (by linarith); push_cast; linarith
      have hlog2_le := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h2qn
      rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num),
        Real.logb_pow] at hlog2_le
      have hlog_t := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (Nat.cast_pos.mpr ht_pos)
        (by linarith : (Nat.clog 2 (q ^ n + 1) : ℝ) ≤ (n : ℝ) * Real.logb 2 q + 3)
      linarith
    rw [mul_div_cancel₀ _ hn0.ne', mul_div_cancel₀ _ hn0.ne']; linarith

/-- **First-order optimal linear covering rate** (`ρ ∈ [0, 1 - 1 / |F|]`): `→ 1 - H_q(ρ)`. -/
theorem tendsto_minLinearCoveringDim_div {F : Type*} [Field F] [Fintype F] {ρ : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ))) :
    Tendsto (fun n : ℕ ↦ (minLinearCoveringDim F n ⌊ρ * n⌋₊ : ℝ) / n)
      atTop (nhds (1 - Real.qaryEntropyBase (Fintype.card F) ρ)) :=
  tendsto_minLinearCoveringDim_div_aux (tendsto_logb_hammingBallVolume_div Fintype.one_lt_card hρ)

/-- **First-order optimal linear covering rate** (`ρ ≥ 1 - 1 / |F|`): `→ 0`. -/
theorem tendsto_minLinearCoveringDim_div_of_ge {F : Type*} [Field F] [Fintype F] {ρ : ℝ}
    (hρ : 1 - 1 / (Fintype.card F : ℝ) ≤ ρ) :
    Tendsto (fun n : ℕ ↦ (minLinearCoveringDim F n ⌊ρ * n⌋₊ : ℝ) / n) atTop (nhds 0) := by
  simpa using tendsto_minLinearCoveringDim_div_aux
    (tendsto_logb_hammingBallVolume_div_of_ge Fintype.one_lt_card hρ)
end CohenFrankl
end LinearCode
end TauCeti
