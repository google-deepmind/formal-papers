module

public import PaperLib.NumberTheory.Analytic.NormalNumber

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Subword Concentration and Block-Prefix Overlap Bounds

This module proves finite-sample exponential concentration for the number of overlapping
occurrences `List.overlapCount (List.ofFn E) (List.ofFn w)` of a pattern `E : Fin k → Fin g` in a
uniform random word `w : Fin L → Fin g` via residue-class decomposition modulo `k` and a two-sided
Chernoff bound, together with concatenation bounds over prefixes of `Nat.concatSeqDigits g a`.

## Main declarations

- `List.card_overlapCount_dev_le`: exponential upper bound `C * g ^ L * ρ ^ L` (`0 < ρ < 1`) on the
  number of words `w : Fin L → Fin g` whose overlapping subword count deviates from
  `(L + 1 - k) * g ^ (-k)` by more than `δ * L`.
- `List.le_overlapCount_concatBlockPrefix`, `List.overlapCount_concatBlockPrefix_le`: lower and
  upper bounds comparing `List.overlapCount (List.ofFn E)` on the prefix of length
  `Nat.concatBlockStart g a N` of `Nat.concatSeqDigits g a` with the sum of within-block counts
  over `n ∈ [1, N)`.

## References

* John M. Campbell, *The prime-counting Copeland-Erdős constant*, arXiv:2309.13520 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Topology

namespace List

/-! ### 1. Finite-Sample Exponential Concentration for $k$-Spaced Subwords -/

private lemma mgf_bernoulli_sum_eq {A : Type*} [Fintype A] [DecidableEq A]
    (S : Finset A) (m : ℕ) (t : ℝ) :
    ∑ w : Fin m → A,
        Real.exp (t * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) =
      ((S.card : ℝ) * Real.exp t + ((Fintype.card A - S.card : ℕ) : ℝ)) ^ m := by
  have hterm : ∀ w : Fin m → A,
      Real.exp (t * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) =
        ∏ j : Fin m, if w j ∈ S then Real.exp t else 1 := by
    intro w
    have hcard : ((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ) =
        ∑ j : Fin m, if w j ∈ S then (1 : ℝ) else 0 := by
      simp [Finset.sum_boole]
    rw [hcard, Finset.mul_sum, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (_ : Fin m) (a : A) ↦ if a ∈ S then Real.exp t else (1 : ℝ))]
  have hsingle : ∑ a : A, (if a ∈ S then Real.exp t else (1 : ℝ)) =
      (S.card : ℝ) * Real.exp t + ((Fintype.card A - S.card : ℕ) : ℝ) := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hfilter1 : Finset.univ.filter (fun a : A ↦ a ∈ S) = S := by
      ext a
      simp
    have hfilter2 : (Finset.univ.filter (fun a : A ↦ a ∉ S)).card = Fintype.card A - S.card := by
      rw [Finset.filter_not, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hfilter1]
    rw [hfilter1, hfilter2]
  simp [hsingle]

private lemma exists_chernoff_base_lt_one {p δ : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      (∃ t : ℝ, 0 < t ∧ (p * Real.exp t + (1 - p)) / Real.exp (t * (p + δ)) ≤ ρ) ∧
      (∃ s : ℝ, s < 0 ∧ (p * Real.exp s + (1 - p)) / Real.exp (s * (p - δ)) ≤ ρ) := by
  have hderiv_pos : HasDerivAt (fun t : ℝ ↦ Real.exp (t * (p + δ)) - (p * Real.exp t + (1 - p)))
      δ 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t * (p + δ)) (p + δ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (p + δ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (t * (p + δ))) (p + δ) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (0 * (p + δ))).comp 0 h1
    have h3 : HasDerivAt (fun t : ℝ ↦ p * Real.exp t + (1 - p)) p 0 := by
      simpa using ((Real.hasDerivAt_exp 0).const_mul p).add_const (1 - p)
    convert h2.sub h3 using 1
    ring
  have hslope_pos : Tendsto
      (fun t : ℝ ↦ t⁻¹ • (Real.exp (t * (p + δ)) - (p * Real.exp t + (1 - p))))
      (nhdsWithin 0 {0}ᶜ) (𝓝 δ) := by
    convert hderiv_pos.tendsto_slope_zero using 2
    simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
    ring
  have hev_pos : ∀ᶠ t : ℝ in nhdsWithin 0 {0}ᶜ,
      0 < t⁻¹ • (Real.exp (t * (p + δ)) - (p * Real.exp t + (1 - p))) :=
    (tendsto_order.mp hslope_pos).1 0 hδ
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_pos
  obtain ⟨r₁, hr₁, hball₁⟩ := hev_pos
  set t₀ : ℝ := r₁ / 2
  have ht₀_pos : 0 < t₀ := half_pos hr₁
  have ht₀_lt : p * Real.exp t₀ + (1 - p) < Real.exp (t₀ * (p + δ)) := by
    have hdist : dist t₀ 0 < r₁ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht₀_pos]
      dsimp [t₀]
      linarith
    have h := hball₁ hdist (by simp [ht₀_pos.ne'])
    simp only [smul_eq_mul] at h
    have hsub_pos : 0 < Real.exp (t₀ * (p + δ)) - (p * Real.exp t₀ + (1 - p)) :=
      (mul_pos_iff_of_pos_left (inv_pos.mpr ht₀_pos)).mp h
    linarith
  have hderiv_neg : HasDerivAt (fun s : ℝ ↦ Real.exp (s * (p - δ)) - (p * Real.exp s + (1 - p)))
      (-δ) 0 := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s * (p - δ)) (p - δ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (p - δ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (s * (p - δ))) (p - δ) 0 := by
      simpa [Function.comp_def] using (Real.hasDerivAt_exp (0 * (p - δ))).comp 0 h1
    have h3 : HasDerivAt (fun s : ℝ ↦ p * Real.exp s + (1 - p)) p 0 := by
      simpa using ((Real.hasDerivAt_exp 0).const_mul p).add_const (1 - p)
    convert h2.sub h3 using 1
    ring
  have hslope_neg : Tendsto
      (fun s : ℝ ↦ s⁻¹ • (Real.exp (s * (p - δ)) - (p * Real.exp s + (1 - p))))
      (nhdsWithin 0 {0}ᶜ) (𝓝 (-δ)) := by
    convert hderiv_neg.tendsto_slope_zero using 2
    simp only [zero_add, zero_mul, Real.exp_zero, mul_one]
    ring
  have hev_neg : ∀ᶠ s : ℝ in nhdsWithin 0 {0}ᶜ,
      s⁻¹ • (Real.exp (s * (p - δ)) - (p * Real.exp s + (1 - p))) < 0 :=
    (tendsto_order.mp hslope_neg).2 0 (by linarith)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev_neg
  obtain ⟨r₂, hr₂, hball₂⟩ := hev_neg
  set s₀ : ℝ := -(r₂ / 2)
  have hs₀_neg : s₀ < 0 := neg_lt_zero.mpr (half_pos hr₂)
  have hs₀_lt : p * Real.exp s₀ + (1 - p) < Real.exp (s₀ * (p - δ)) := by
    have hdist : dist s₀ 0 < r₂ := by
      rw [Real.dist_eq, sub_zero]
      dsimp [s₀]
      rw [abs_neg, abs_of_pos (half_pos hr₂)]
      linarith
    have h := hball₂ hdist (by simp [hs₀_neg.ne])
    simp only [smul_eq_mul] at h
    have hsub_pos : 0 < Real.exp (s₀ * (p - δ)) - (p * Real.exp s₀ + (1 - p)) :=
      (mul_neg_iff.mp h).resolve_left (by
        intro h1
        have : s₀⁻¹ < 0 := inv_lt_zero.mpr hs₀_neg
        linarith) |>.2
    linarith
  set ρ₁ : ℝ := (p * Real.exp t₀ + (1 - p)) / Real.exp (t₀ * (p + δ))
  set ρ₂ : ℝ := (p * Real.exp s₀ + (1 - p)) / Real.exp (s₀ * (p - δ))
  have hρ₁_pos : 0 < ρ₁ := by
    have hnum : 0 < p * Real.exp t₀ + (1 - p) := by
      have : 1 ≤ Real.exp t₀ := Real.one_le_exp ht₀_pos.le
      nlinarith
    exact div_pos hnum (Real.exp_pos _)
  have hρ₁_lt1 : ρ₁ < 1 := (div_lt_one (Real.exp_pos _)).mpr ht₀_lt
  have hρ₂_pos : 0 < ρ₂ := by
    have hnum : 0 < p * Real.exp s₀ + (1 - p) := by
      by_cases hp1' : p = 1
      · subst hp1'
        simp [Real.exp_pos]
      · have h1 : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp1')
        have h2 : 0 ≤ p * Real.exp s₀ := by positivity
        linarith
    exact div_pos hnum (Real.exp_pos _)
  have hρ₂_lt1 : ρ₂ < 1 := (div_lt_one (Real.exp_pos _)).mpr hs₀_lt
  refine ⟨max ρ₁ ρ₂, lt_of_lt_of_le hρ₁_pos (le_max_left _ _), max_lt hρ₁_lt1 hρ₂_lt1, ?_, ?_⟩
  · exact ⟨t₀, ht₀_pos, le_max_left _ _⟩
  · exact ⟨s₀, hs₀_neg, le_max_right _ _⟩

private lemma card_bernoulli_dev_le {A : Type*} [Fintype A] [DecidableEq A]
    (hA : 0 < Fintype.card A) (S : Finset A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ,
      (((Finset.univ.filter fun w : Fin m → A ↦
          |(((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ)) -
            ((S.card : ℝ) / (Fintype.card A : ℝ)) * (m : ℝ)| > δ * (m : ℝ)).card : ℝ)) ≤
        2 * (Fintype.card A : ℝ) ^ m * ρ ^ m := by
  let p : ℝ := (S.card : ℝ) / (Fintype.card A : ℝ)
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Finset.card_le_univ S
  obtain ⟨ρ, hρ0, hρ1, ⟨t₀, ht₀, hρ_up⟩, ⟨s₀, hs₀, hρ_lo⟩⟩ := exists_chernoff_base_lt_one hp0 hp1 hδ
  refine ⟨ρ, hρ0, hρ1, fun m ↦ ?_⟩
  have hA_ne : (Fintype.card A : ℝ) ≠ 0 := by positivity
  have hbase_id : (S.card : ℝ) * Real.exp t₀ + ((Fintype.card A - S.card : ℕ) : ℝ) =
      (Fintype.card A : ℝ) * (p * Real.exp t₀ + (1 - p)) := by
    rw [Nat.cast_sub (Finset.card_le_univ S)]
    dsimp [p]
    field_simp
  have hbase_id_s : (S.card : ℝ) * Real.exp s₀ + ((Fintype.card A - S.card : ℕ) : ℝ) =
      (Fintype.card A : ℝ) * (p * Real.exp s₀ + (1 - p)) := by
    rw [Nat.cast_sub (Finset.card_le_univ S)]
    dsimp [p]
    field_simp
  let BadUp := Finset.univ.filter fun w : Fin m → A ↦
    p * (m : ℝ) + δ * (m : ℝ) < ((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ)
  let BadLo := Finset.univ.filter fun w : Fin m → A ↦
    ((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ) < p * (m : ℝ) - δ * (m : ℝ)
  have hup_le : (BadUp.card : ℝ) ≤ (Fintype.card A : ℝ) ^ m * ρ ^ m := by
    have hsum_ge : (BadUp.card : ℝ) * Real.exp (t₀ * (p + δ) * (m : ℝ)) ≤
        ∑ w : Fin m → A,
          Real.exp (t₀ * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) := by
      calc
        (BadUp.card : ℝ) * Real.exp (t₀ * (p + δ) * (m : ℝ))
            = ∑ _w ∈ BadUp, Real.exp (t₀ * (p + δ) * (m : ℝ)) := by simp
        _ ≤ ∑ w ∈ BadUp,
              Real.exp (t₀ * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) := by
            refine Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr ?_
            have hw' := (Finset.mem_filter.mp hw).2
            nlinarith
        _ ≤ ∑ w : Fin m → A,
              Real.exp (t₀ * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              (Real.exp_pos _).le
    rw [mgf_bernoulli_sum_eq, hbase_id, mul_pow] at hsum_ge
    have hexp_eq : Real.exp (t₀ * (p + δ) * (m : ℝ)) = (Real.exp (t₀ * (p + δ))) ^ m := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hexp_eq] at hsum_ge
    have hdiv := (le_div_iff₀ (pow_pos (Real.exp_pos _) m)).mpr hsum_ge
    rw [mul_div_assoc, ← div_pow] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_up m)
      (by positivity))
  have hlo_le : (BadLo.card : ℝ) ≤ (Fintype.card A : ℝ) ^ m * ρ ^ m := by
    have hsum_ge : (BadLo.card : ℝ) * Real.exp (s₀ * (p - δ) * (m : ℝ)) ≤
        ∑ w : Fin m → A,
          Real.exp (s₀ * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) := by
      calc
        (BadLo.card : ℝ) * Real.exp (s₀ * (p - δ) * (m : ℝ))
            = ∑ _w ∈ BadLo, Real.exp (s₀ * (p - δ) * (m : ℝ)) := by simp
        _ ≤ ∑ w ∈ BadLo,
              Real.exp (s₀ * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) := by
            refine Finset.sum_le_sum fun w hw ↦ Real.exp_le_exp.mpr ?_
            have hw' := (Finset.mem_filter.mp hw).2
            nlinarith
        _ ≤ ∑ w : Fin m → A,
              Real.exp (s₀ * (((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ))) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦
              (Real.exp_pos _).le
    rw [mgf_bernoulli_sum_eq, hbase_id_s, mul_pow] at hsum_ge
    have hexp_eq : Real.exp (s₀ * (p - δ) * (m : ℝ)) = (Real.exp (s₀ * (p - δ))) ^ m := by
      rw [← Real.exp_natCast_mul]
      ring_nf
    rw [hexp_eq] at hsum_ge
    have hdiv := (le_div_iff₀ (pow_pos (Real.exp_pos _) m)).mpr hsum_ge
    rw [mul_div_assoc, ← div_pow] at hdiv
    exact hdiv.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hρ_lo m)
      (by positivity))
  have hsub : (Finset.univ.filter fun w : Fin m → A ↦
      |(((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ)) - p * (m : ℝ)| >
        δ * (m : ℝ)) ⊆ BadUp ∪ BadLo := by
    intro w hw
    have hw' := (Finset.mem_filter.mp hw).2
    rw [Finset.mem_union]
    rcases lt_abs.mp hw' with h1 | h2
    · left
      simp only [BadUp, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
    · right
      simp only [BadLo, Finset.mem_filter, Finset.mem_univ, true_and]
      linarith
  have hcard_union : ((Finset.univ.filter fun w : Fin m → A ↦
      |(((Finset.univ.filter fun j : Fin m ↦ w j ∈ S).card : ℝ)) - p * (m : ℝ)| >
        δ * (m : ℝ)).card : ℝ) ≤ (BadUp.card : ℝ) + (BadLo.card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  linarith

private lemma residue_pos_lt {L k r j : ℕ} (hr : r < k)
    (hj : j < (L + 1 - k - r + (k - 1)) / k) :
    r + j * k + k ≤ L := by
  have hdiv : ((L + 1 - k - r + (k - 1)) / k) * k ≤ L + 1 - k - r + (k - 1) :=
    Nat.div_mul_le_self _ k
  have hstep : (j + 1) * k ≤ ((L + 1 - k - r + (k - 1)) / k) * k :=
    Nat.mul_le_mul_right k hj
  have hexp : (j + 1) * k = j * k + k := by ring
  omega

private def residueEmb (k : ℕ) (hk : 0 < k) (r : Fin k) : ℕ ↪ ℕ :=
  ⟨fun j ↦ r.val + j * k,
   fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hk (Nat.add_left_cancel h)⟩

@[simp]
private lemma residueEmb_apply (k : ℕ) (hk : 0 < k) (r : Fin k) (j : ℕ) :
    residueEmb k hk r j = r.val + j * k :=
  rfl

/-- **Exponential subword concentration**: For any alphabet size `g ≥ 2`, block length `k ≥ 1`,
pattern `E : Fin k → Fin g`, and tolerance `δ > 0`, there exist `C > 0` and `0 < ρ < 1` such that
for all `L ≥ k`, the number of words `w : Fin L → Fin g` whose overlapping count of `E` deviates
from `(L + 1 - k) * g ^ (-k)` by more than `δ * L` is at most `C * g ^ L * ρ ^ L`. -/
theorem card_overlapCount_dev_le {g k : ℕ} (hg : 2 ≤ g) (hk : 1 ≤ k)
    (E : Fin k → Fin g) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ L : ℕ, k ≤ L →
      (((Finset.univ.filter fun w : Fin L → Fin g ↦
          |(overlapCount (ofFn E) (ofFn w) : ℝ) -
            ((L + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (L : ℝ)).card : ℝ)) ≤
        C * (g : ℝ) ^ L * ρ ^ L := by
  let A := Fin k → Fin g
  have hA_card : Fintype.card A = g ^ k := by simp [A]
  have hA_pos : 0 < Fintype.card A := by
    rw [hA_card]
    exact pow_pos (by omega) k
  let S : Finset A := {E}
  have hS_card : S.card = 1 := Finset.card_singleton E
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_lt1, hchernoff⟩ :=
    card_bernoulli_dev_le hA_pos S (δ := δ / (2 * (k : ℝ))) (by positivity)
  set ρ : ℝ := ρ₀ ^ ((1 : ℝ) / (k : ℝ))
  have hρ_pos : 0 < ρ := Real.rpow_pos_of_pos hρ₀_pos _
  have hρ_lt1 : ρ < 1 := Real.rpow_lt_one hρ₀_pos.le hρ₀_lt1 (by positivity)
  refine ⟨2 * (k : ℝ) / ρ₀ ^ 2, by positivity, ρ, hρ_pos, hρ_lt1, fun L hLk ↦ ?_⟩
  let Bad := Finset.univ.filter fun w : Fin L → Fin g ↦
    |(overlapCount (ofFn E) (ofFn w) : ℝ) -
      ((L + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| > δ * (L : ℝ)
  let BadRes (r : Fin k) := Finset.univ.filter fun w : Fin L → Fin g ↦
    let m := (L + 1 - k - r.val + (k - 1)) / k
    |(((Finset.univ.filter fun j : Fin m ↦
        (fun i : Fin k ↦ w ⟨r.val + j.val * k + i.val, by
          have hi := i.isLt
          have hbound := residue_pos_lt r.isLt j.isLt
          omega⟩) ∈ S).card : ℝ)) -
      ((g : ℝ) ^ k)⁻¹ * (m : ℝ)| > (δ / (2 * (k : ℝ))) * (m : ℝ)
  have hres_bound : ∀ r : Fin k, ((BadRes r).card : ℝ) ≤ 2 * (g : ℝ) ^ L * ρ ^ L / ρ₀ ^ 2 := by
    intro r
    let m := (L + 1 - k - r.val + (k - 1)) / k
    have hmk_le : r.val + m * k ≤ L := by
      have hr : r.val < k := r.isLt
      by_cases hkr : k + r.val ≤ L + 1
      · have hdiv : ((L + 1 - k - r.val + (k - 1)) / k) * k ≤ L + 1 - k - r.val + (k - 1) :=
          Nat.div_mul_le_self _ k
        have hsub1 : L + 1 - k - r.val + (k - 1) = L - r.val := by
          rw [Nat.sub_sub]
          have h1 : L + 1 - (k + r.val) + (k + r.val) = L + 1 := Nat.sub_add_cancel hkr
          have h2 : L - r.val + r.val = L := Nat.sub_add_cancel (by omega)
          have h3 : k - 1 + 1 = k := Nat.sub_add_cancel hk
          omega
        have hsub2 : r.val + (L - r.val) = L := Nat.add_sub_of_le (by omega)
        calc
          r.val + m * k ≤ r.val + (L + 1 - k - r.val + (k - 1)) := Nat.add_le_add_left hdiv r.val
          _ = r.val + (L - r.val) := by rw [hsub1]
          _ = L := hsub2
      · have hzero : L + 1 - k - r.val = 0 := by omega
        have hm0 : m = 0 := by
          dsimp [m]
          rw [hzero, zero_add]
          exact Nat.div_eq_of_lt (by omega)
        rw [hm0, zero_mul, add_zero]
        omega
    let rem := L - m * k
    let φ : (Fin L → Fin g) ≃ (Fin m → A) × (Fin rem → Fin g) :=
      { toFun := fun w ↦
          (fun j i ↦ w ⟨r.val + j.val * k + i.val, by
              have hi := i.isLt
              have hbound := residue_pos_lt r.isLt j.isLt
              omega⟩,
           fun u ↦ w ⟨if u.val < r.val then u.val else m * k + u.val, by
              have hu := u.isLt
              split_ifs <;> omega⟩)
        invFun := fun p idx ↦
          if h1 : idx.val < r.val then
            p.2 ⟨idx.val, by omega⟩
          else if h2 : idx.val < r.val + m * k then
            let offset := idx.val - r.val
            p.1 ⟨offset / k, Nat.div_lt_of_lt_mul (by
              have hsub : idx.val - r.val < m * k := by omega
              rw [mul_comm]
              exact hsub)⟩
              ⟨offset % k, Nat.mod_lt _ (by omega)⟩
          else
            p.2 ⟨idx.val - m * k, by omega⟩
        left_inv := fun w ↦ by
          ext idx
          dsimp only
          split_ifs with h1 h2 h3
          · rfl
          · refine congrArg (fun x ↦ (w x).val) (Fin.ext ?_)
            dsimp only
            have hmod := Nat.div_add_mod (idx.val - r.val) k
            have hcomm : (idx.val - r.val) / k * k = k * ((idx.val - r.val) / k) := mul_comm _ _
            omega
          · omega
          · refine congrArg (fun x ↦ (w x).val) (Fin.ext ?_)
            dsimp only
            omega
        right_inv := fun p ↦ by
          refine Prod.ext ?_ ?_
          · funext j i
            dsimp only
            have hi := i.isLt
            have hnot1 : ¬ (r.val + j.val * k + i.val < r.val) := by omega
            have hlt2 : r.val + j.val * k + i.val < r.val + m * k := by
              have hmul : (j.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k j.isLt
              rw [Nat.add_mul, Nat.one_mul] at hmul
              omega
            simp only [hnot1, ↓reduceDIte, hlt2]
            refine congrArg₂ p.1 (Fin.ext ?_) (Fin.ext ?_)
            · have hsub : r.val + j.val * k + i.val - r.val = i.val + k * j.val := by
                rw [Nat.add_assoc, Nat.add_sub_cancel_left]
                ring
              change (r.val + j.val * k + i.val - r.val) / k = j.val
              rw [hsub, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hi, zero_add]
            · have hsub : r.val + j.val * k + i.val - r.val = i.val + k * j.val := by
                rw [Nat.add_assoc, Nat.add_sub_cancel_left]
                ring
              change (r.val + j.val * k + i.val - r.val) % k = i.val
              rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
          · funext u
            simp only
            split_ifs with h1 h2 h3
            · rfl
            · omega
            · omega
            · refine congrArg p.2 (Fin.ext ?_)
              dsimp only
              omega }
    let T_good := Finset.univ.filter fun y : Fin m → A ↦
      |(((Finset.univ.filter fun j : Fin m ↦ y j ∈ S).card : ℝ)) -
        ((S.card : ℝ) / (Fintype.card A : ℝ)) * (m : ℝ)| > (δ / (2 * (k : ℝ))) * (m : ℝ)
    have hmap_eq : (BadRes r).map φ.toEmbedding =
        T_good ×ˢ (Finset.univ : Finset (Fin rem → Fin g)) := by
      ext ⟨y, z⟩
      simp only [Finset.mem_map, BadRes, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.coe_toEmbedding, Finset.mem_product, T_good, and_true]
      refine ⟨?_, ?_⟩
      · rintro ⟨w, hw, hφw⟩
        have hy : (φ w).1 = y := congrArg Prod.fst hφw
        rw [← hy]
        simpa [φ, S, hS_card, hA_card] using hw
      · intro hy
        refine ⟨φ.symm (y, z), ?_, φ.apply_symm_apply (y, z)⟩
        have hfst : (φ (φ.symm (y, z))).1 = y := congrArg Prod.fst (φ.apply_symm_apply (y, z))
        have hy' : |(((Finset.univ.filter fun j : Fin m ↦ (φ (φ.symm (y, z))).1 j ∈ S).card : ℝ)) -
            ((S.card : ℝ) / (Fintype.card A : ℝ)) * (m : ℝ)| > (δ / (2 * (k : ℝ))) * (m : ℝ) := by
          rw [hfst]
          exact hy
        simpa [φ, S, hS_card, hA_card] using hy'
    have hcard_eq : (BadRes r).card = T_good.card * g ^ rem := by
      have h1 := congrArg Finset.card hmap_eq
      simp only [Finset.card_map, Finset.card_product, Finset.card_univ, Fintype.card_pi,
        Fintype.card_fin, Finset.prod_const] at h1
      exact h1
    have hT := hchernoff m
    have hpow_g : (g : ℝ) ^ (m * k + rem) = (g : ℝ) ^ L := by
      congr 1
      omega
    have hm_ge : (L : ℝ) / (k : ℝ) - 2 ≤ (m : ℝ) := by
      have hr := r.isLt
      have hdiv : L + 1 - k - r.val + (k - 1) < k * (m + 1) :=
        Nat.lt_mul_div_succ (L + 1 - k - r.val + (k - 1)) (by omega : 0 < k)
      have hmul : (m + 2) * k = k * (m + 1) + k := by ring
      have hnat : L ≤ (m + 2) * k := by omega
      have hreal : (L : ℝ) ≤ ((m : ℝ) + 2) * (k : ℝ) := by exact_mod_cast hnat
      have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
      linarith [(div_le_iff₀ hk_pos).mpr hreal]
    have hρ_pow : ρ₀ ^ m ≤ ρ ^ L / ρ₀ ^ 2 := by
      have h1 : ρ ^ L = ρ₀ ^ ((L : ℝ) / (k : ℝ)) := by
        dsimp [ρ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ₀_pos.le]
        ring_nf
      rw [h1, le_div_iff₀ (pow_pos hρ₀_pos 2), ← Real.rpow_natCast ρ₀ m, ← Real.rpow_natCast ρ₀ 2,
        ← Real.rpow_add hρ₀_pos]
      exact Real.rpow_le_rpow_of_exponent_ge hρ₀_pos hρ₀_lt1.le (by linarith)
    calc
      ((BadRes r).card : ℝ)
          = (T_good.card : ℝ) * (g : ℝ) ^ rem := by exact_mod_cast hcard_eq
      _ ≤ (2 * (Fintype.card A : ℝ) ^ m * ρ₀ ^ m) * (g : ℝ) ^ rem :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = 2 * ((g : ℝ) ^ (m * k + rem)) * ρ₀ ^ m := by
          rw [hA_card]
          push_cast
          rw [← pow_mul, pow_add]
          ring
      _ = 2 * (g : ℝ) ^ L * ρ₀ ^ m := by rw [hpow_g]
      _ ≤ 2 * (g : ℝ) ^ L * (ρ ^ L / ρ₀ ^ 2) :=
          mul_le_mul_of_nonneg_left hρ_pow (by positivity)
      _ = 2 * (g : ℝ) ^ L * ρ ^ L / ρ₀ ^ 2 := by ring
  have hsub_union : Bad ⊆ Finset.univ.biUnion BadRes := by
    intro w hw
    by_contra hnot
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, not_exists] at hnot
    have hgood : ∀ r : Fin k,
        let m := (L + 1 - k - r.val + (k - 1)) / k
        |(((Finset.univ.filter fun j : Fin m ↦
            (fun i : Fin k ↦ w ⟨r.val + j.val * k + i.val, by
              have hi := i.isLt
              have hbound := residue_pos_lt r.isLt j.isLt
              omega⟩) ∈ S).card : ℝ)) -
          ((g : ℝ) ^ k)⁻¹ * (m : ℝ)| ≤ (δ / (2 * (k : ℝ))) * (m : ℝ) := by
      intro r
      have hr := hnot r
      simp only [BadRes, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      exact hr
    have hk_pos : 0 < k := by omega
    let allIdx := Finset.univ.biUnion fun r : Fin k ↦
      (Finset.range ((L + 1 - k - r.val + (k - 1)) / k)).map (residueEmb k hk_pos r)
    have hallIdx_eq : allIdx = Finset.range (L + 1 - k) := by
      ext pos
      simp only [allIdx, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
        Finset.mem_range, residueEmb_apply]
      refine ⟨?_, ?_⟩
      · rintro ⟨r, j, hj, rfl⟩
        have hbound := residue_pos_lt r.isLt hj
        omega
      · intro hpos
        refine ⟨⟨pos % k, Nat.mod_lt _ hk_pos⟩, pos / k, ?_, ?_⟩
        · have hrem_lt : pos % k < k := Nat.mod_lt pos hk_pos
          have hmod : pos % k + k * (pos / k) = pos := Nat.mod_add_div pos k
          have hsucc := Nat.lt_mul_div_succ (L + 1 - k - pos % k + (k - 1)) hk_pos
          rw [Nat.mul_add, mul_one] at hsucc
          have hmul_lt : k * (pos / k) < k * ((L + 1 - k - pos % k + (k - 1)) / k) := by
            omega
          exact Nat.lt_of_mul_lt_mul_left hmul_lt
        · dsimp only
          have hmod := Nat.mod_add_div pos k
          have hcomm : pos / k * k = k * (pos / k) := mul_comm _ _
          omega
    have hdisj_res : ∀ r₁ ∈ (Finset.univ : Finset (Fin k)),
        ∀ r₂ ∈ (Finset.univ : Finset (Fin k)), r₁ ≠ r₂ →
        _root_.Disjoint
          ((Finset.range ((L + 1 - k - r₁.val + (k - 1)) / k)).map (residueEmb k hk_pos r₁))
          ((Finset.range ((L + 1 - k - r₂.val + (k - 1)) / k)).map (residueEmb k hk_pos r₂)) := by
      intro r₁ _ r₂ _ hne
      refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
      simp only [Finset.mem_map, Finset.mem_range, residueEmb_apply] at hx1 hx2
      obtain ⟨j₁, _, rfl⟩ := hx1
      obtain ⟨j₂, _, heq⟩ := hx2
      have hr₁ := r₁.isLt
      have hr₂ := r₂.isLt
      have hmod1 : (r₁.val + j₁ * k) % k = r₁.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₁]
      have hmod2 : (r₂.val + j₂ * k) % k = r₂.val := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr₂]
      rw [heq, hmod1] at hmod2
      exact hne (Fin.ext hmod2)
    have hoverlap_eq : overlapCount (ofFn E) (ofFn w) =
        ∑ r : Fin k, (Finset.univ.filter fun j : Fin ((L + 1 - k - r.val + (k - 1)) / k) ↦
          (fun i : Fin k ↦ w ⟨r.val + j.val * k + i.val, by
            have hi := i.isLt
            have hbound := residue_pos_lt r.isLt j.isLt
            omega⟩) ∈ S).card := by
      rw [overlapCount_def]
      simp only [length_ofFn, hLk, ↓reduceIte, ← hallIdx_eq]
      rw [Finset.filter_biUnion, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ ↦ ?_
        let m := (L + 1 - k - r.val + (k - 1)) / k
        have hbij : ((Finset.range m).map (residueEmb k hk_pos r)).filter
            (fun i ↦ ((ofFn w).drop i).take k = ofFn E) =
            ((Finset.univ.filter fun j : Fin m ↦
              (fun i : Fin k ↦ w ⟨r.val + j.val * k + i.val, by
                have hi := i.isLt
                have hbound := residue_pos_lt r.isLt j.isLt
                omega⟩) ∈ S).map
              ⟨fun j : Fin m ↦ residueEmb k hk_pos r j.val, fun a b h ↦
                Fin.ext ((residueEmb k hk_pos r).injective h)⟩) := by
          ext pos
          simp only [Finset.mem_filter, Finset.mem_map, Finset.mem_range, Finset.mem_univ,
            true_and, Function.Embedding.coeFn_mk, residueEmb_apply, S, Finset.mem_singleton]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨j, hjm, rfl⟩, htake⟩
            refine ⟨⟨j, hjm⟩, ?_, rfl⟩
            ext i
            have hi := i.isLt
            have hget := congrArg (fun l : List (Fin g) ↦ l[i.val]?) htake
            have hbound := residue_pos_lt r.isLt hjm
            have hltL : r.val + j * k + i.val < L := by omega
            simp only [getElem?_take, getElem?_drop, List.getElem?_ofFn, hltL, hi,
              ↓reduceDIte, ↓reduceIte] at hget
            exact congrArg Fin.val ((Option.some.inj hget).trans (congrArg E (Fin.ext rfl)))
          · rintro ⟨j, heq, rfl⟩
            refine ⟨⟨j.val, j.isLt, rfl⟩, ?_⟩
            apply List.ext_getElem
            · simp only [length_take, length_drop, length_ofFn]
              have hbound := residue_pos_lt r.isLt j.isLt
              omega
            · intro idx hidx1 hidx2
              have hidx_k : idx < k := by simpa using hidx2
              simp only [getElem_take, getElem_drop, List.getElem_ofFn]
              exact congrFun heq ⟨idx, hidx_k⟩
        rw [hbij, Finset.card_map]
      · intro r₁ hr₁ r₂ hr₂ hne
        exact Finset.disjoint_filter_filter (hdisj_res r₁ hr₁ r₂ hr₂ hne)
    have hsum_m : (∑ r : Fin k, ((L + 1 - k - r.val + (k - 1)) / k : ℕ)) = L + 1 - k := by
      have h1 := congrArg Finset.card hallIdx_eq
      simp only [allIdx, Finset.card_biUnion (fun r₁ hr₁ r₂ hr₂ hne ↦ hdisj_res r₁ hr₁ r₂ hr₂ hne),
        Finset.card_map, Finset.card_range] at h1
      exact h1
    have hsum_m_real :
        (∑ r : Fin k, (((L + 1 - k - r.val + (k - 1)) / k : ℕ) : ℝ)) =
          ((L + 1 - k : ℕ) : ℝ) := by
      exact_mod_cast hsum_m
    have habs_total :
        |(overlapCount (ofFn E) (ofFn w) : ℝ) -
          ((L + 1 - k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| ≤ δ * (L : ℝ) := by
      rw [hoverlap_eq, Nat.cast_sum, ← hsum_m_real, Finset.sum_mul, ← Finset.sum_sub_distrib]
      calc
        |∑ r : Fin k, ((((Finset.univ.filter fun j : Fin ((L + 1 - k - r.val + (k - 1)) / k) ↦
            (fun i : Fin k ↦ w ⟨r.val + j.val * k + i.val, by
              have hi := i.isLt
              have hbound := residue_pos_lt r.isLt j.isLt
              omega⟩) ∈ S).card : ℝ)) -
            (((L + 1 - k - r.val + (k - 1)) / k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹)|
            ≤ ∑ r : Fin k, |(((Finset.univ.filter fun j : Fin ((L + 1 - k - r.val + (k - 1)) / k) ↦
                (fun i : Fin k ↦ w ⟨r.val + j.val * k + i.val, by
                  have hi := i.isLt
                  have hbound := residue_pos_lt r.isLt j.isLt
                  omega⟩) ∈ S).card : ℝ)) -
                (((L + 1 - k - r.val + (k - 1)) / k : ℕ) : ℝ) * ((g : ℝ) ^ k)⁻¹| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r : Fin k, (δ / (2 * (k : ℝ))) *
              (((L + 1 - k - r.val + (k - 1)) / k : ℕ) : ℝ) := by
              refine Finset.sum_le_sum fun r _ ↦ ?_
              have hgr := hgood r
              dsimp at hgr
              rwa [mul_comm (((g : ℝ) ^ k)⁻¹)] at hgr
        _ = (δ / (2 * (k : ℝ))) * ((L + 1 - k : ℕ) : ℝ) := by
              rw [← Finset.mul_sum, hsum_m_real]
        _ ≤ (δ / (2 * (k : ℝ))) * (L : ℝ) := by
              have hle : L + 1 - k ≤ L := by have : 1 ≤ k := hk; omega
              gcongr
        _ ≤ δ * (L : ℝ) := by
              have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
              have hL0 : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
              have hdiv_le : δ / (2 * (k : ℝ)) ≤ δ := by
                rw [div_le_iff₀ (by positivity)]
                nlinarith
              exact mul_le_mul_of_nonneg_right hdiv_le hL0
    have hw' := (Finset.mem_filter.mp hw).2
    linarith
  calc
    (Bad.card : ℝ) ≤ ((Finset.univ.biUnion BadRes).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub_union
    _ ≤ ∑ r : Fin k, ((BadRes r).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _r : Fin k, 2 * (g : ℝ) ^ L * ρ ^ L / ρ₀ ^ 2 :=
      Finset.sum_le_sum fun r _ ↦ hres_bound r
    _ = (2 * (k : ℝ) / ρ₀ ^ 2) * (g : ℝ) ^ L * ρ ^ L := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-! ### 2. Overlapping Subword Counts Along Concatenated Block Prefixes -/

private lemma concatSeqDigits_prefix_eq_flatMap {g : ℕ} [NeZero g] (a : ℕ → ℕ) (M : ℕ) :
    (ofFn fun i : Fin (Nat.concatBlockStart g a M) ↦ Nat.concatSeqDigits g a i.val) =
      ((List.range M).drop 1).flatMap (fun n ↦ Nat.baseDigits g (a n)) := by
  induction M with
  | zero => simp
  | succ M ih =>
    by_cases hM0 : M = 0
    · subst hM0; simp
    · have hM1 : 1 ≤ M := by omega
      have hdrop : (List.range (M + 1)).drop 1 = (List.range M).drop 1 ++ [M] := by
        rw [List.range_succ, List.drop_append_of_le_length (by simp; omega)]
      rw [hdrop, List.flatMap_append, List.flatMap_singleton, ← ih]
      apply List.ext_getElem
      · simp [Nat.concatBlockStart_succ g a hM1]
      · intro idx h1 h2
        rw [List.getElem_ofFn]
        by_cases hidx : idx < Nat.concatBlockStart g a M
        · rw [List.getElem_append_left (by simpa using hidx), List.getElem_ofFn]
        · push Not at hidx
          rw [List.getElem_append_right (by simpa using hidx)]
          simp only [List.length_ofFn]
          have hj : idx - Nat.concatBlockStart g a M < (Nat.baseDigits g (a M)).length := by
            simp only [List.length_ofFn, Nat.concatBlockStart_succ g a hM1] at h1
            omega
          have hadd : Nat.concatBlockStart g a M + (idx - Nat.concatBlockStart g a M) = idx :=
            Nat.add_sub_of_le hidx
          conv_lhs => rw [← hadd]
          exact Nat.concatSeqDigits_concatBlockStart_add g a hM1 hj

/-- Lower bound for `List.overlapCount` on the concatenated digit prefix of length
`Nat.concatBlockStart g a N`. -/
theorem le_overlapCount_concatBlockPrefix {g k : ℕ} [NeZero g]
    (a : ℕ → ℕ) (E : Fin k → Fin g) (hk : 1 ≤ k) (N : ℕ) :
    (∑ n ∈ Finset.Ico 1 N, overlapCount (ofFn E) (Nat.baseDigits g (a n))) ≤
      overlapCount (ofFn E)
        (ofFn fun i : Fin (Nat.concatBlockStart g a N) ↦ Nat.concatSeqDigits g a i.val) := by
  rw [concatSeqDigits_prefix_eq_flatMap]
  induction N with
  | zero => simp
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hN1 : 1 ≤ N := by omega
      have hdrop : (List.range (N + 1)).drop 1 = (List.range N).drop 1 ++ [N] := by
        rw [List.range_succ, List.drop_append_of_le_length (by simp; omega)]
      rw [hdrop, List.flatMap_append, List.flatMap_singleton, Finset.sum_Ico_succ_top hN1]
      have hlo := le_overlapCount_append (length_ofFn (f := E) ▸ hk)
        (((List.range N).drop 1).flatMap (fun n ↦ Nat.baseDigits g (a n)))
        (Nat.baseDigits g (a N))
      omega

/-- Upper bound for `List.overlapCount` on the concatenated digit prefix of length
`Nat.concatBlockStart g a N`. -/
theorem overlapCount_concatBlockPrefix_le {g k : ℕ} [NeZero g]
    (a : ℕ → ℕ) (E : Fin k → Fin g) (hk : 1 ≤ k) (N : ℕ) :
    overlapCount (ofFn E)
      (ofFn fun i : Fin (Nat.concatBlockStart g a N) ↦ Nat.concatSeqDigits g a i.val) ≤
      (∑ n ∈ Finset.Ico 1 N, overlapCount (ofFn E) (Nat.baseDigits g (a n))) +
        N * (k - 1) := by
  have hnil : overlapCount (ofFn E) [] = 0 := by
    rw [overlapCount_def]
    simp only [length_ofFn, length_nil]
    have hnot : ¬ k ≤ 0 := by omega
    simp [hnot]
  rw [concatSeqDigits_prefix_eq_flatMap]
  induction N with
  | zero => simp [hnil]
  | succ N ih =>
    by_cases hN0 : N = 0
    · subst hN0; simp [hnil]
    · have hN1 : 1 ≤ N := by omega
      have hdrop : (List.range (N + 1)).drop 1 = (List.range N).drop 1 ++ [N] := by
        rw [List.range_succ, List.drop_append_of_le_length (by simp; omega)]
      rw [hdrop, List.flatMap_append, List.flatMap_singleton, Finset.sum_Ico_succ_top hN1]
      have hhi := overlapCount_append_le (ofFn E)
        (((List.range N).drop 1).flatMap (fun n ↦ Nat.baseDigits g (a n)))
        (Nat.baseDigits g (a N))
      simp only [length_ofFn] at hhi
      have hmul : N * (k - 1) + (k - 1) = (N + 1) * (k - 1) := by ring
      omega

end List
