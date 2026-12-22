module

public import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Basic
public import TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic

/-!
# Lagrange's Law of Best Approximations and Unimodular Adjacency

This module develops Lagrange's continued-fraction characterization of best rational approximations
of the second kind and best approximation denominators on top of
`PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Basic` and
`TauCeti.NumberTheory.DiophantineApproximation.ContinuedFractions.Basic`:

- Continued-fraction convergent determinant and positive-term linear-form error identities
  (`Real.num_convergent_mul_den_sub`, `Real.den_convergent_mul_abs_err_add_eq_one`), strict decrease
  of convergent linear-form errors (`Real.abs_den_convergent_succ_mul_sub_num_lt`), and sharp
  linear-form lower bounds below $q_{k+1}(\xi)$ (`Real.abs_den_convergent_mul_sub_num_le`,
  `Real.abs_den_convergent_mul_sub_num_le_distInt`,
  `Real.abs_den_convergent_mul_sub_num_lt_of_lt`,
  `Real.abs_den_convergent_mul_sub_num_lt_of_ne`).
- Second-kind optimality of regular continued-fraction convergents
  (`Real.isBestApproxSecondKind_convergent_zero_iff`, `Real.isBestApproxSecondKind_convergent`,
  `Real.isBestApproxSecondKind_convergent_of_one_le`,
  `Irrational.isBestApproxSecondKind_convergent_of_one_le`), converse identification of every best
  approximation of the second kind as a convergent
  (`Real.IsBestApproxSecondKind.exists_eq_convergent`,
  `Real.IsBestApproxSecondKind.exists_div_eq_convergent`), and exact characterizations of best
  approximation denominators (`Real.isBestApproxDen_den_convergent`,
  `Real.isBestApproxDen_iff_exists_eq_den_convergent`,
  `Real.isBestApproxDen_iff_exists_isBestApproxSecondKind`,
  `Real.isBestApproxDen_iff_exists_secondKind_of_ne_add_half`,
  `Irrational.isBestApproxDen_iff_exists_isBestApproxSecondKind`).
- Unimodular determinant $|p q' - p' q| = 1$ for consecutive best approximations of the second kind
  (`Real.IsBestApproxSecondKind.natAbs_det_eq_one_of_consecutive`,
  `Real.IsBestApproxSecondKind.abs_det_eq_one_of_consecutive`).

## Main declarations

- `Real.num_convergent_mul_den_sub`, `Real.den_convergent_mul_abs_err_add_eq_one`: convergent
  determinant and positive-term linear-form error identities.
- `Real.abs_den_convergent_succ_mul_sub_num_lt`, `Real.abs_den_convergent_mul_sub_num_le`,
  `Real.abs_den_convergent_mul_sub_num_le_distInt`: Lagrange's linear-form optimality bounds.
- `Real.isBestApproxSecondKind_convergent`, `Real.isBestApproxSecondKind_convergent_of_one_le`,
  `Real.IsBestApproxSecondKind.exists_eq_convergent`,
  `Real.isBestApproxDen_iff_exists_eq_den_convergent`: Lagrange's law of best approximations.
- `Real.IsBestApproxSecondKind.natAbs_det_eq_one_of_consecutive`,
  `Real.IsBestApproxSecondKind.abs_det_eq_one_of_consecutive`: unimodular determinant of
  consecutive best approximations of the second kind.

## References

* Jasem Hamoud, *Duality in Biperiodic Fibonacci Words: Substitution, Frequencies and
  Combinatorial Invariants*, arXiv:2607.16844 (2026) (source licensed under CC BY 4.0).
-/

public section

open GenContFract
open GenContFract (of)

namespace Real

/-! ### Continued-fraction convergent identities and terminal partial quotients -/

private lemma round_eq_of_abs_sub_lt_half {x : ℝ} {m : ℤ} (h : |x - m| < 1 / 2) :
    round x = m := by
  have hr : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have hdiff : |((round x - m : ℤ) : ℝ)| < 1 := by
    calc |((round x - m : ℤ) : ℝ)| = |(x - m) - (x - round x)| := by push_cast; ring_nf
      _ ≤ |x - m| + |x - round x| := abs_sub _ _
      _ < 1 := by linarith
  exact sub_eq_zero.mp (Int.abs_lt_one_iff.mp (by exact_mod_cast hdiff))

private lemma abs_sub_lt_of_abs_sub_lt_half {x : ℝ} {m p' : ℤ}
    (hm : |x - m| < 1 / 2) (hp' : p' ≠ m) : |x - m| < |x - p'| := by
  have h1 : (1 : ℝ) ≤ |(m - p' : ℤ)| :=
    by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hp'.symm)
  have htri : |(m : ℝ) - p'| ≤ |x - m| + |x - p'| := by
    calc |(m : ℝ) - p'| = |(x - p') - (x - m)| := by ring_nf
      _ ≤ |x - p'| + |x - m| := abs_sub _ _
      _ = |x - m| + |x - p'| := add_comm _ _
  push_cast at h1; linarith

private lemma num_convergent_zero (ξ : ℝ) : (ξ.convergent 0).num = ⌊ξ⌋ := by simp [convergent_zero]

private lemma den_convergent_zero (ξ : ℝ) : (ξ.convergent 0).den = 1 := by simp [convergent_zero]

private lemma den_convergent_mul_sub_num_eq_zero_of_terminatedAt {ξ : ℝ} {k : ℕ}
    (ht : (of ξ).TerminatedAt k) :
    ((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num = 0 := by
  have hξ : ξ = ξ.convergent k := by
    rw [← convs_eq_convergent]; exact of_correctness_of_terminatedAt ht
  have hden : ((ξ.convergent k).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ξ.convergent k).pos.ne'
  rw [show ((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num =
      ((ξ.convergent k).den : ℝ) * (ξ - ξ.convergent k) by
        rw [Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden],
    sub_eq_zero.mpr hξ, mul_zero]

private lemma stream_some_of_not_terminatedAt {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k) :
    ∃ ifp : IntFractPair ℝ,
      IntFractPair.stream ξ k = some ifp ∧ ifp.fr ≠ 0 ∧
        IntFractPair.stream ξ (k + 1) = some (IntFractPair.of ifp.fr⁻¹) := by
  have hne : IntFractPair.stream ξ (k + 1) ≠ none :=
    (not_congr of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none).mp ht
  obtain ⟨ifp', h1⟩ := Option.ne_none_iff_exists'.mp hne
  obtain ⟨ifp, h0, hfr, rfl⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp h1
  exact ⟨ifp, h0, hfr, h1⟩

private lemma neg_one_pow_mul_convergent_err {ξ : ℝ} {j : ℕ} {ifp : IntFractPair ℝ}
    (hs : IntFractPair.stream ξ j = some ifp) :
    (-1 : ℝ) ^ j * (((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num) =
      |((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num| ∧
      (ifp.fr = 0 ↔ ((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num = 0) := by
  have hsub := sub_convs_eq hs
  have hB : ((of ξ).contsAux (j + 1)).b = ((ξ.convergent j).den : ℝ) := by
    rw [← nth_cont_eq_succ_nth_contAux, ← den_eq_conts_b, den_convergent]
  have hpB : 0 ≤ ((of ξ).contsAux j).b := zero_le_of_contsAux_b
  have hden_pos : (0 : ℝ) < (ξ.convergent j).den := by exact_mod_cast (ξ.convergent j).pos
  have hlin : ((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num =
      ((ξ.convergent j).den : ℝ) * (ξ - (of ξ).convs j) := by
    rw [convs_eq_convergent, Rat.cast_def, mul_sub, mul_div_cancel₀ _ hden_pos.ne']
  by_cases hfr : ifp.fr = 0
  · simp only [hfr, ↓reduceIte] at hsub
    rw [hlin, hsub, mul_zero]; simp [hfr]
  · simp only [hfr, ↓reduceIte] at hsub
    have hfr_pos : 0 < ifp.fr := (IntFractPair.nth_stream_fr_nonneg hs).lt_of_ne' hfr
    have hD_pos : 0 < ((of ξ).contsAux (j + 1)).b *
        (ifp.fr⁻¹ * ((of ξ).contsAux (j + 1)).b + ((of ξ).contsAux j).b) := by
      rw [hB]; positivity
    set c : ℝ := ((ξ.convergent j).den : ℝ) /
      (((of ξ).contsAux (j + 1)).b *
        (ifp.fr⁻¹ * ((of ξ).contsAux (j + 1)).b + ((of ξ).contsAux j).b))
    have hc_pos : 0 < c := div_pos hden_pos hD_pos
    have herr : ((ξ.convergent j).den : ℝ) * ξ - (ξ.convergent j).num = (-1 : ℝ) ^ j * c := by
      rw [hlin, hsub]; simp only [c]; ring
    refine ⟨?_, ⟨fun h ↦ absurd h hfr, fun h0 ↦ ?_⟩⟩
    · rw [herr, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul,
        abs_mul, abs_neg_one_pow, one_mul, abs_of_pos hc_pos]
    · rcases mul_eq_zero.mp (herr ▸ h0) with hpow | hc0
      · exact absurd hpow (pow_ne_zero j (by norm_num))
      · exact absurd hc0 hc_pos.ne'

/-- Determinant identity `p_k q_{k+1} - q_k p_{k+1} = (-1)^{k+1}` for consecutive reduced
convergents before termination. -/
theorem num_convergent_mul_den_sub {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k) :
    (ξ.convergent k).num * ((ξ.convergent (k + 1)).den : ℤ) -
      (ξ.convergent k).den * (ξ.convergent (k + 1)).num = (-1) ^ (k + 1) := by
  have hdet : (of ξ).nums k * (of ξ).dens (k + 1) - (of ξ).dens k * (of ξ).nums (k + 1) =
      (-1 : ℝ) ^ (k + 1) := (SimpContFract.of ξ).determinant ht
  rw [← num_convergent, ← den_convergent, ← den_convergent, ← num_convergent] at hdet
  exact_mod_cast hdet

/-- Positive-term error identity `q_{k+1} |q_k ξ - p_k| + q_k |q_{k+1} ξ - p_{k+1}| = 1` whenever
the regular continued fraction of `ξ` has not terminated at step `k`. -/
theorem den_convergent_mul_abs_err_add_eq_one {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k) :
    ((ξ.convergent (k + 1)).den : ℝ) * |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| +
      ((ξ.convergent k).den : ℝ) *
        |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| = 1 := by
  obtain ⟨ifp, hs0, _, hs1⟩ := stream_some_of_not_terminatedAt ht
  have herr0 := (neg_one_pow_mul_convergent_err hs0).1
  have herr1 := (neg_one_pow_mul_convergent_err hs1).1
  have hdet : ((ξ.convergent k).num : ℝ) * (ξ.convergent (k + 1)).den -
      (ξ.convergent k).den * (ξ.convergent (k + 1)).num = (-1 : ℝ) ^ (k + 1) := by
    exact_mod_cast num_convergent_mul_den_sub ht
  have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
  rw [← herr0, ← herr1, pow_succ]
  calc ((ξ.convergent (k + 1)).den : ℝ) *
        ((-1 : ℝ) ^ k * (((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num)) +
        ((ξ.convergent k).den : ℝ) *
          ((-1 : ℝ) ^ k * -1 * (((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num))
      = -((-1 : ℝ) ^ k * (((ξ.convergent k).num : ℝ) * (ξ.convergent (k + 1)).den -
          (ξ.convergent k).den * (ξ.convergent (k + 1)).num)) := by ring
    _ = -((-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1)) := by rw [hdet]
    _ = (-1 : ℝ) ^ k * (-1 : ℝ) ^ k := by rw [pow_succ]; ring
    _ = 1 := hsq

private lemma den_convergent_add_le_succ_succ {ξ : ℝ} {j : ℕ}
    (ht : ¬(of ξ).TerminatedAt (j + 1)) :
    (ξ.convergent j).den + (ξ.convergent (j + 1)).den ≤ (ξ.convergent (j + 2)).den := by
  obtain ⟨gp, hs⟩ := Option.ne_none_iff_exists'.mp ht
  have ha : gp.a = 1 := of_partNum_eq_one (partNum_eq_s_a hs)
  have hb : (1 : ℝ) ≤ gp.b := of_one_le_get?_partDen (partDen_eq_s_b hs)
  have hrec : (of ξ).dens (j + 2) = gp.b * (of ξ).dens (j + 1) + gp.a * (of ξ).dens j :=
    dens_recurrence hs rfl rfl
  rw [ha, one_mul, ← den_convergent, ← den_convergent, ← den_convergent] at hrec
  have hden_nonneg : (0 : ℝ) ≤ (ξ.convergent (j + 1)).den := Nat.cast_nonneg _
  exact_mod_cast (show ((ξ.convergent j).den : ℝ) + (ξ.convergent (j + 1)).den ≤
      (ξ.convergent (j + 2)).den by nlinarith)

private lemma terminal_partDen_ge_two {ξ : ℝ} {m : ℕ}
    (hnot : ¬(of ξ).TerminatedAt m) (hterm : (of ξ).TerminatedAt (m + 1)) :
    ∃ b : ℤ, 2 ≤ b ∧ (of ξ).s.get? m = some ⟨1, (b : ℝ)⟩ := by
  obtain ⟨ifp, hs0, hfr0, hs1⟩ := stream_some_of_not_terminatedAt hnot
  have hs2_none : IntFractPair.stream ξ (m + 2) = none :=
    of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mp hterm
  have hfr1_zero : (IntFractPair.of ifp.fr⁻¹).fr = 0 := by
    rcases IntFractPair.succ_nth_stream_eq_none_iff.mp hs2_none with hnone | ⟨ifp', hsome, hz⟩
    · rw [hs1] at hnone; cases hnone
    · rw [hs1, Option.some.injEq] at hsome; exact hsome ▸ hz
  obtain ⟨ifp', hs0', hinv_eq⟩ := IntFractPair.exists_succ_nth_stream_of_fr_zero hs1 hfr1_zero
  have h_eq : ifp' = ifp := Option.some.inj (hs0'.symm.trans hs0)
  subst h_eq
  obtain ⟨hfr_nonneg, hfr_lt1⟩ := IntFractPair.nth_stream_fr_nonneg_lt_one hs0
  have hinv_gt1 : 1 < ifp'.fr⁻¹ := (one_lt_inv₀ (hfr_nonneg.lt_of_ne' hfr0)).mpr hfr_lt1
  rw [hinv_eq] at hinv_gt1
  have hb_gt1 : 1 < ⌊ifp'.fr⁻¹⌋ := by exact_mod_cast hinv_gt1
  exact ⟨⌊ifp'.fr⁻¹⌋, by omega, get?_of_eq_some_of_succ_get?_intFractPair_stream hs1⟩

private lemma two_mul_den_add_le_of_terminal {ξ : ℝ} {j : ℕ}
    (hnot : ¬(of ξ).TerminatedAt (j + 1)) (hterm : (of ξ).TerminatedAt (j + 2)) :
    2 * (ξ.convergent (j + 1)).den + (ξ.convergent j).den ≤ (ξ.convergent (j + 2)).den := by
  obtain ⟨b, hb2, hs⟩ := terminal_partDen_ge_two hnot hterm
  have hrec : (of ξ).dens (j + 2) = (b : ℝ) * (of ξ).dens (j + 1) + (1 : ℝ) * (of ξ).dens j :=
    dens_recurrence hs rfl rfl
  rw [one_mul, ← den_convergent, ← den_convergent, ← den_convergent] at hrec
  have hbR : (2 : ℝ) ≤ b := by exact_mod_cast hb2
  have hden_nonneg : (0 : ℝ) ≤ (ξ.convergent (j + 1)).den := Nat.cast_nonneg _
  exact_mod_cast (show 2 * ((ξ.convergent (j + 1)).den : ℝ) + (ξ.convergent j).den ≤
      (ξ.convergent (j + 2)).den by nlinarith)

/-! ### Lagrange's Law of Best Approximations -/

/-- **Lagrange's Law (1a): strict decrease of convergent linear-form errors.** Whenever the regular
continued fraction of `ξ` has not terminated at step `k`, the `(k + 1)`-st convergent has strictly
smaller homogeneous error than the `k`-th convergent:
`|q_{k+1}(ξ) * ξ - p_{k+1}(ξ)| < |q_k(ξ) * ξ - p_k(ξ)|`. -/
theorem abs_den_convergent_succ_mul_sub_num_lt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) :
    |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| <
      |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| := by
  obtain ⟨ifp, hs0, hfr0, _⟩ := stream_some_of_not_terminatedAt ht
  have hrk_pos : 0 < |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| :=
    abs_pos.mpr (mt (neg_one_pow_mul_convergent_err hs0).2.mpr hfr0)
  by_cases ht1 : (of ξ).TerminatedAt (k + 1)
  · rw [den_convergent_mul_sub_num_eq_zero_of_terminatedAt ht1, abs_zero]; exact hrk_pos
  · obtain ⟨_, hs1, hfr1, _⟩ := stream_some_of_not_terminatedAt ht1
    have hrk1_pos : 0 < |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| :=
      abs_pos.mpr (mt (neg_one_pow_mul_convergent_err hs1).2.mpr hfr1)
    have hid0 := den_convergent_mul_abs_err_add_eq_one ht
    have hid1 := den_convergent_mul_abs_err_add_eq_one ht1
    have hq1_pos : (0 : ℝ) < (ξ.convergent (k + 1)).den :=
      by exact_mod_cast (ξ.convergent (k + 1)).pos
    have hsum_lt_one : (((ξ.convergent k).den : ℝ) + (ξ.convergent (k + 1)).den) *
        |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| < 1 := by
      by_cases ht2 : (of ξ).TerminatedAt (k + 2)
      · rw [den_convergent_mul_sub_num_eq_zero_of_terminatedAt ht2, abs_zero, mul_zero, add_zero]
          at hid1
        have h2 := two_mul_den_add_le_of_terminal ht1 ht2
        have hpos : 0 < (ξ.convergent (k + 1)).den := (ξ.convergent (k + 1)).pos
        have hden_gt_R : ((ξ.convergent k).den : ℝ) + (ξ.convergent (k + 1)).den <
            (ξ.convergent (k + 2)).den := by exact_mod_cast (by omega :
              (ξ.convergent k).den + (ξ.convergent (k + 1)).den < (ξ.convergent (k + 2)).den)
        nlinarith
      · obtain ⟨_, hs2, hfr2, _⟩ := stream_some_of_not_terminatedAt ht2
        have hrk2_pos : 0 < |((ξ.convergent (k + 2)).den : ℝ) * ξ - (ξ.convergent (k + 2)).num| :=
          abs_pos.mpr (mt (neg_one_pow_mul_convergent_err hs2).2.mpr hfr2)
        have hden_le : ((ξ.convergent k).den : ℝ) + (ξ.convergent (k + 1)).den ≤
            (ξ.convergent (k + 2)).den := by exact_mod_cast den_convergent_add_le_succ_succ ht1
        nlinarith
    nlinarith

private lemma unimodular_decomp_convergent {ξ : ℝ} {k : ℕ} (ht : ¬(of ξ).TerminatedAt k)
    (p : ℤ) (q : ℕ) :
    ∃ u v : ℤ,
      (q : ℤ) = u * (ξ.convergent k).den + v * (ξ.convergent (k + 1)).den ∧
      p = u * (ξ.convergent k).num + v * (ξ.convergent (k + 1)).num ∧
      |(q : ℝ) * ξ - p| =
        abs ((u : ℝ) * |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| -
          (v : ℝ) * |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|) := by
  let pk : ℤ := (ξ.convergent k).num
  let qk : ℤ := ((ξ.convergent k).den : ℤ)
  let pk1 : ℤ := (ξ.convergent (k + 1)).num
  let qk1 : ℤ := ((ξ.convergent (k + 1)).den : ℤ)
  let s : ℤ := (-1) ^ (k + 1)
  have hdet : pk * qk1 - qk * pk1 = s := num_convergent_mul_den_sub ht
  have hs2 : s * s = 1 := by simp only [s, ← mul_pow]; norm_num
  let u : ℤ := s * (p * qk1 - (q : ℤ) * pk1)
  let v : ℤ := s * (pk * (q : ℤ) - qk * p)
  have hq_eq : (q : ℤ) = u * qk + v * qk1 := by
    calc (q : ℤ) = (q : ℤ) * (s * s) := by rw [hs2, mul_one]
      _ = (q : ℤ) * (s * (pk * qk1 - qk * pk1)) := by rw [← hdet]
      _ = u * qk + v * qk1 := by dsimp [u, v]; ring
  have hp_eq : p = u * pk + v * pk1 := by
    calc p = p * (s * s) := by rw [hs2, mul_one]
      _ = p * (s * (pk * qk1 - qk * pk1)) := by rw [← hdet]
      _ = u * pk + v * pk1 := by dsimp [u, v]; ring
  obtain ⟨ifp, hs0, _, hs1⟩ := stream_some_of_not_terminatedAt ht
  let rk : ℝ := |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num|
  let rk1 : ℝ := |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|
  have herr0 : (-1 : ℝ) ^ k * (((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num) = rk :=
    (neg_one_pow_mul_convergent_err hs0).1
  have herr1 :
      (-1 : ℝ) ^ (k + 1) * (((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num) =
        rk1 := (neg_one_pow_mul_convergent_err hs1).1
  have hqR : (q : ℝ) = u * (ξ.convergent k).den + v * (ξ.convergent (k + 1)).den :=
    by exact_mod_cast hq_eq
  have hpR : (p : ℝ) = u * (ξ.convergent k).num + v * (ξ.convergent (k + 1)).num :=
    by exact_mod_cast hp_eq
  refine ⟨u, v, hq_eq, hp_eq, ?_⟩
  have hlin : (-1 : ℝ) ^ k * ((q : ℝ) * ξ - p) = (u : ℝ) * rk - (v : ℝ) * rk1 := by
    rw [pow_succ] at herr1
    calc (-1 : ℝ) ^ k * ((q : ℝ) * ξ - p)
        = (u : ℝ) * ((-1 : ℝ) ^ k * (((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num)) -
            (v : ℝ) * ((-1 : ℝ) ^ k * -1 *
              (((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num)) := by
          rw [hqR, hpR]; ring
      _ = (u : ℝ) * rk - (v : ℝ) * rk1 := by rw [herr0, herr1]
  calc |(q : ℝ) * ξ - p| = |(-1 : ℝ) ^ k * ((q : ℝ) * ξ - p)| := by
        rw [abs_mul, abs_neg_one_pow, one_mul]
    _ = |(u : ℝ) * rk - (v : ℝ) * rk1| := by rw [hlin]

/-- **Lagrange's Law (1b): linear-form optimality below `q_{k+1}(ξ)`.** If `(GenContFract.of ξ)`
has not terminated at `k`, then for every `1 ≤ q < (ξ.convergent (k + 1)).den` and every `p ∈ ℤ`
with `(p, q) ≠ ((ξ.convergent k).num, (ξ.convergent k).den)`, one has
`|q_k(ξ) * ξ - p_k(ξ)| ≤ |q * ξ - p|`. -/
theorem abs_den_convergent_mul_sub_num_le {ξ : ℝ} {k : ℕ} {p : ℤ} {q : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) (hq : 1 ≤ q) (hqt : q < (ξ.convergent (k + 1)).den)
    (hne : (p, q) ≠ ((ξ.convergent k).num, (ξ.convergent k).den)) :
    |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| ≤ |(q : ℝ) * ξ - p| := by
  obtain ⟨u, v, hq_eq, hp_eq, habs⟩ := unimodular_decomp_convergent ht p q
  set rk := |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num|
  set rk1 := |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|
  have hrk_nonneg : 0 ≤ rk := abs_nonneg _
  have hrk1_nonneg : 0 ≤ rk1 := abs_nonneg _
  have hqk_pos : (0 : ℤ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
  have hqk1_pos : (0 : ℤ) < (ξ.convergent (k + 1)).den :=
    by exact_mod_cast (ξ.convergent (k + 1)).pos
  have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hqtZ : (q : ℤ) < (ξ.convergent (k + 1)).den := by exact_mod_cast hqt
  rw [habs]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [zero_mul, add_zero, Int.cast_zero, sub_zero] at hq_eq hp_eq ⊢
    have hu_ge1 : 1 ≤ u := by nlinarith
    have hu_ne1 : u ≠ 1 := fun h1 ↦ by
      subst h1; simp only [one_mul] at hq_eq hp_eq
      exact hne (Prod.ext hp_eq (by exact_mod_cast hq_eq))
    have huR : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by omega)
    rw [abs_mul, abs_of_nonneg (by linarith), abs_of_nonneg hrk_nonneg]; nlinarith
  · have hu0 : u ≠ 0 := fun h0 ↦ by
      simp only [h0, zero_mul, zero_add] at hq_eq
      rcases lt_or_gt_of_ne hv0 with hvn | hvp <;> nlinarith
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · have hv_pos : 1 ≤ v := by nlinarith
      have huR : (u : ℝ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
      have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
      rw [abs_of_nonpos (by nlinarith)]; nlinarith
    · have hv_neg : v ≤ -1 := by
        by_contra hv_ge
        have hv1 : 1 ≤ v := by omega
        nlinarith
      have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu_pos
      have hvR : (v : ℝ) ≤ -1 := by exact_mod_cast hv_neg
      rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- **Lagrange's Law (1c): nearest-integer lower bound below `q_{k+1}(ξ)`.** If
`(GenContFract.of ξ)` has not terminated at `k`, then every `1 ≤ q < (ξ.convergent (k + 1)).den`
satisfies `|q_k(ξ) * ξ - p_k(ξ)| ≤ Real.distInt (q * ξ)`. -/
theorem abs_den_convergent_mul_sub_num_le_distInt {ξ : ℝ} {k q : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) (hq : 1 ≤ q) (hqt : q < (ξ.convergent (k + 1)).den) :
    |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| ≤ distInt (q * ξ) := by
  rw [distInt_def]
  set p := round ((q : ℝ) * ξ)
  by_cases h : (p, q) = ((ξ.convergent k).num, (ξ.convergent k).den)
  · injection h with hp hq_eq; rw [← hp, ← hq_eq]
  · exact abs_den_convergent_mul_sub_num_le ht hq hqt h

/-- **Lagrange's Law (1d): strict linear-form optimality below `q_k(ξ)`.** If `(GenContFract.of ξ)`
has not terminated at `k`, then for every `1 ≤ q < (ξ.convergent k).den` and every `p ∈ ℤ`,
`|q_k(ξ) * ξ - p_k(ξ)| < |q * ξ - p|`. -/
theorem abs_den_convergent_mul_sub_num_lt_of_lt {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) {q : ℕ} (hq : 1 ≤ q) (hqt : q < (ξ.convergent k).den)
    (p : ℤ) :
    |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| < |(q : ℝ) * ξ - p| := by
  have hk_ne0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, den_convergent_zero] at hqt; omega
  obtain ⟨ifp, hs0, hfr0, _⟩ := stream_some_of_not_terminatedAt ht
  have hrk_pos : 0 < |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| :=
    abs_pos.mpr (mt (neg_one_pow_mul_convergent_err hs0).2.mpr hfr0)
  obtain ⟨u, v, hq_eq, _, habs⟩ := unimodular_decomp_convergent ht p q
  set rk := |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num|
  set rk1 := |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num|
  have hrk1_nonneg : 0 ≤ rk1 := abs_nonneg _
  have hqZ : (1 : ℤ) ≤ q := by exact_mod_cast hq
  have hqtZ : (q : ℤ) < (ξ.convergent k).den := by exact_mod_cast hqt
  have hleZ : ((ξ.convergent k).den : ℤ) ≤ (ξ.convergent (k + 1)).den :=
    by exact_mod_cast monotone_den_convergent ξ k.le_succ
  rw [habs]
  rcases eq_or_ne v 0 with rfl | hv0
  · simp only [zero_mul, add_zero] at hq_eq
    rcases le_or_gt u 0 with hu0 | hu1 <;> nlinarith
  · have hu0 : u ≠ 0 := fun h0 ↦ by
      simp only [h0, zero_mul, zero_add] at hq_eq
      rcases lt_or_gt_of_ne hv0 with hvn | hvp <;> nlinarith
    rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
    · have hv_pos : 1 ≤ v := by nlinarith
      have hvR : (1 : ℝ) ≤ v := by exact_mod_cast hv_pos
      have huR : (u : ℝ) ≤ -1 := by exact_mod_cast (show u ≤ -1 by omega)
      rw [abs_of_nonpos (by nlinarith)]
      by_cases ht1 : (of ξ).TerminatedAt (k + 1)
      · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk_ne0
        have hterm_den := two_mul_den_add_le_of_terminal ht ht1
        have hpos_j : 0 < (ξ.convergent j).den := (ξ.convergent j).pos
        have hdenZ : 2 * ((ξ.convergent (j + 1)).den : ℤ) + 1 ≤ (ξ.convergent (j + 2)).den :=
          by exact_mod_cast (by omega :
            2 * (ξ.convergent (j + 1)).den + 1 ≤ (ξ.convergent (j + 2)).den)
        have huR2 : (u : ℝ) ≤ -2 := by exact_mod_cast (show u ≤ -2 by nlinarith)
        nlinarith
      · obtain ⟨_, hs1, hfr1, _⟩ := stream_some_of_not_terminatedAt ht1
        have hrk1_pos : 0 < rk1 := abs_pos.mpr (mt (neg_one_pow_mul_convergent_err hs1).2.mpr hfr1)
        nlinarith
    · have hv_neg : v ≤ -1 := by
        by_contra hv_ge
        have hv1 : 1 ≤ v := by omega
        nlinarith
      have huR2 : (2 : ℝ) ≤ u := by exact_mod_cast (show 2 ≤ u by nlinarith)
      have hvR : (v : ℝ) ≤ -1 := by exact_mod_cast hv_neg
      rw [abs_of_nonneg (by nlinarith)]; nlinarith

/-- **Lagrange's Law (1e): strict numerator optimality at `q = q_k(ξ)`.** If `(GenContFract.of ξ)`
has not terminated at `k` and either `2 ≤ (ξ.convergent k).den` or `Int.fract ξ < 1 / 2`, then
`|q_k(ξ) * ξ - p_k(ξ)| < |q_k(ξ) * ξ - p|` for every `p ≠ (ξ.convergent k).num`. -/
theorem abs_den_convergent_mul_sub_num_lt_of_ne {ξ : ℝ} {k : ℕ}
    (ht : ¬(of ξ).TerminatedAt k) (hcond : 2 ≤ (ξ.convergent k).den ∨ Int.fract ξ < 1 / 2)
    {p : ℤ} (hp : p ≠ (ξ.convergent k).num) :
    |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| <
      |((ξ.convergent k).den : ℝ) * ξ - p| := by
  refine abs_sub_lt_of_abs_sub_lt_half ?_ hp
  rcases le_or_gt 2 (ξ.convergent k).den with hq2 | hq1
  · have hid := den_convergent_mul_abs_err_add_eq_one ht
    have hqk1_ge2 : (2 : ℝ) ≤ (ξ.convergent (k + 1)).den :=
      by exact_mod_cast hq2.trans (monotone_den_convergent ξ k.le_succ)
    have hrk_nonneg : 0 ≤ |((ξ.convergent k).den : ℝ) * ξ - (ξ.convergent k).num| := abs_nonneg _
    by_cases ht1 : (of ξ).TerminatedAt (k + 1)
    · have hk_ne0 : k ≠ 0 := fun hk0 ↦ by rw [hk0, den_convergent_zero] at hq2; omega
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk_ne0
      have hterm := two_mul_den_add_le_of_terminal ht ht1
      have hqk1_ge4 : (4 : ℝ) ≤ (ξ.convergent (j + 2)).den :=
        by exact_mod_cast (by omega : 4 ≤ (ξ.convergent (j + 2)).den)
      rw [den_convergent_mul_sub_num_eq_zero_of_terminatedAt ht1, abs_zero, mul_zero, add_zero]
        at hid
      nlinarith
    · obtain ⟨_, hs1, hfr1, _⟩ := stream_some_of_not_terminatedAt ht1
      have hrk1_pos : 0 < |((ξ.convergent (k + 1)).den : ℝ) * ξ - (ξ.convergent (k + 1)).num| :=
        abs_pos.mpr (mt (neg_one_pow_mul_convergent_err hs1).2.mpr hfr1)
      have hqk_pos : (0 : ℝ) < (ξ.convergent k).den := by exact_mod_cast (ξ.convergent k).pos
      nlinarith
  · have hfract : Int.fract ξ < 1 / 2 := hcond.resolve_left (not_le.mpr hq1)
    rcases eq_or_ne k 0 with rfl | hk0
    · rw [den_convergent_zero, num_convergent_zero, Nat.cast_one, one_mul,
        abs_of_nonneg (sub_nonneg.mpr (Int.floor_le ξ))]
      exact hfract
    · have ht0 : ¬(of ξ).TerminatedAt 0 := mt (terminated_stable (Nat.zero_le k)) ht
      obtain ⟨ifp0, hs0, hfr0, _⟩ := stream_some_of_not_terminatedAt ht0
      obtain rfl : ifp0 = IntFractPair.of ξ := Option.some.inj hs0.symm
      have hfr_ne : Int.fract ξ ≠ 0 := hfr0
      have hfr_pos : 0 < Int.fract ξ := (Int.fract_nonneg ξ).lt_of_ne' hfr_ne
      have hden1 : ((ξ.convergent 1).den : ℝ) = (⌊(Int.fract ξ)⁻¹⌋ : ℝ) := by
        rw [den_convergent, first_den_eq (of_s_head hfr_ne)]
      have hinv_gt2 : (2 : ℝ) < (Int.fract ξ)⁻¹ := by
        rw [lt_inv_comm₀ zero_lt_two hfr_pos]; norm_num at hfract ⊢; exact hfract
      have hfloor_ge2 : 2 ≤ ⌊(Int.fract ξ)⁻¹⌋ := Int.le_floor.mpr (by norm_num; linarith)
      have hden1_ge2 : 2 ≤ (ξ.convergent 1).den := by
        have : (2 : ℝ) ≤ (ξ.convergent 1).den := hden1 ▸ by exact_mod_cast hfloor_ge2
        exact_mod_cast this
      exact absurd (hden1_ge2.trans (monotone_den_convergent ξ (by omega))) (not_le.mpr hq1)

/-- The `0`-th convergent `(⌊ξ⌋, 1)` is a best approximation of the second kind to `ξ` if and only
if `Int.fract ξ < 1 / 2`. -/
theorem isBestApproxSecondKind_convergent_zero_iff {ξ : ℝ} :
    IsBestApproxSecondKind ξ (ξ.convergent 0).num (ξ.convergent 0).den ↔ Int.fract ξ < 1 / 2 := by
  rw [num_convergent_zero, den_convergent_zero, isBestApproxSecondKind_one_iff]
  refine ⟨fun h ↦ ?_, fun h p' hp' ↦ abs_sub_lt_of_abs_sub_lt_half ?_ hp'⟩
  · have hlt := h (⌊ξ⌋ + 1) (by omega)
    push_cast at hlt
    have hfr0 : 0 ≤ ξ - ⌊ξ⌋ := Int.fract_nonneg ξ
    have hfr1 : ξ - ⌊ξ⌋ < 1 := Int.fract_lt_one ξ
    rw [abs_of_nonneg hfr0, show ξ - ((⌊ξ⌋ : ℝ) + 1) = (ξ - ⌊ξ⌋) - 1 by ring,
      abs_of_nonpos (by linarith)] at hlt
    change ξ - ⌊ξ⌋ < 1 / 2; linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le ξ))]; exact h

/-- **Lagrange's Law (1f): every convergent of `ξ` before termination with `q_k(ξ) ≥ 2` or
`Real.distInt ξ < 1 / 2` (assuming `1 ≤ k` when `1 / 2 < Int.fract ξ`) is a best approximation of
the second kind.** Specifically, for every `1 ≤ k` with `¬ (GenContFract.of ξ).TerminatedAt (k - 1)`
and `2 ≤ (ξ.convergent k).den ∨ Real.distInt ξ < 1 / 2`, the `k`-th convergent is a best
approximation of the second kind to `ξ`. -/
theorem isBestApproxSecondKind_convergent {ξ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ht : ¬(of ξ).TerminatedAt (k - 1)) (hcond : 2 ≤ (ξ.convergent k).den ∨ distInt ξ < 1 / 2) :
    IsBestApproxSecondKind ξ (ξ.convergent k).num (ξ.convergent k).den := by
  by_cases htk : (of ξ).TerminatedAt k
  · have herr0 := den_convergent_mul_sub_num_eq_zero_of_terminatedAt htk
    refine ⟨(ξ.convergent k).pos, fun p' hp' ↦ ?_, fun q' hq'1 hq'lt p' ↦ ?_⟩
    · rw [herr0, abs_zero, abs_pos, sub_ne_zero]
      exact fun heq ↦ hp' (by exact_mod_cast (show (p' : ℝ) = (ξ.convergent k).num by linarith))
    · rw [herr0, abs_zero, abs_pos, sub_ne_zero]
      intro heq
      have hξ : ξ = ξ.convergent k := by
        rw [← convs_eq_convergent]; exact of_correctness_of_terminatedAt htk
      have hq'R : (q' : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hrat : ξ.convergent k = (p' : ℚ) / q' := Rat.cast_injective (α := ℝ) <| by
        rw [← hξ]; push_cast; field_simp; linarith
      have hdvd : (ξ.convergent k).den ∣ q' := by
        rw [hrat]
        simpa [div_eq_mul_inv, Rat.inv_natCast_den_of_pos (by omega : 0 < q')]
          using Rat.mul_den_dvd (p' : ℚ) (q' : ℚ)⁻¹
      exact hq'lt.not_ge (Nat.le_of_dvd hq'1 hdvd)
  · rcases hcond with hq2 | hdist
    · exact ⟨(ξ.convergent k).pos,
        fun p' hp' ↦ abs_den_convergent_mul_sub_num_lt_of_ne htk (Or.inl hq2) hp',
        fun q' hq'1 hq'lt p' ↦ abs_den_convergent_mul_sub_num_lt_of_lt htk hq'1 hq'lt p'⟩
    · rcases le_or_gt 2 (ξ.convergent k).den with hq2 | hq1
      · exact ⟨(ξ.convergent k).pos,
          fun p' hp' ↦ abs_den_convergent_mul_sub_num_lt_of_ne htk (Or.inl hq2) hp',
          fun q' hq'1 hq'lt p' ↦ abs_den_convergent_mul_sub_num_lt_of_lt htk hq'1 hq'lt p'⟩
      · have hq_eq1 : (ξ.convergent k).den = 1 := by have := (ξ.convergent k).pos; omega
        have hk1 : k = 1 := by
          by_contra hk_ne1
          have hfib : (Nat.fib (k + 1) : ℝ) ≤ (of ξ).dens k :=
            succ_nth_fib_le_of_nth_den (Or.inr ht)
          rw [← den_convergent] at hfib
          have hfib_nat : Nat.fib (k + 1) ≤ (ξ.convergent k).den := by exact_mod_cast hfib
          have hfib3 : 2 ≤ Nat.fib (k + 1) :=
            (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono (by omega))
          omega
        subst hk1
        simp only [Nat.sub_self] at ht
        obtain ⟨ifp0, hs0, hfr0, _⟩ := stream_some_of_not_terminatedAt ht
        obtain rfl : ifp0 = IntFractPair.of ξ := Option.some.inj hs0.symm
        have hfr_ne : Int.fract ξ ≠ 0 := hfr0
        have hfr_pos : 0 < Int.fract ξ := (Int.fract_nonneg ξ).lt_of_ne' hfr_ne
        have hs_head : (of ξ).s.get? 0 = some ⟨1, (⌊(Int.fract ξ)⁻¹⌋ : ℝ)⟩ := of_s_head hfr_ne
        have hden1 : ((ξ.convergent 1).den : ℝ) = (⌊(Int.fract ξ)⁻¹⌋ : ℝ) := by
          rw [den_convergent, first_den_eq hs_head]
        have hfloor_eq1 : ⌊(Int.fract ξ)⁻¹⌋ = 1 := by
          rw [hq_eq1, Nat.cast_one] at hden1; exact_mod_cast hden1.symm
        have hnum1 : (ξ.convergent 1).num = ⌊ξ⌋ + 1 := by
          have h := num_convergent ξ 1
          rw [first_num_eq hs_head, of_h_eq_floor, hfloor_eq1] at h
          push_cast at h
          have h' : ((ξ.convergent 1).num : ℝ) = ((⌊ξ⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
          exact_mod_cast h'
        have hinv_lt2 : (Int.fract ξ)⁻¹ < 2 := by
          have := (Int.floor_eq_iff.mp hfloor_eq1).2; norm_num at this; exact this
        have hhalf_lt : 1 / 2 < Int.fract ξ := by
          have := (inv_lt_comm₀ hfr_pos zero_lt_two).mp hinv_lt2; norm_num at this ⊢; exact this
        have hround : round ξ = ⌊ξ⌋ + 1 := by
          refine round_eq_of_abs_sub_lt_half ?_
          have hfr_lt1 : Int.fract ξ < 1 := Int.fract_lt_one ξ
          rw [show ξ - ((⌊ξ⌋ + 1 : ℤ) : ℝ) = Int.fract ξ - 1 by
            simp only [Int.fract]; push_cast; ring, abs_of_nonpos (by linarith)]
          linarith
        rw [hq_eq1, hnum1, ← hround]
        simpa using (isBestApproxDen_one ξ).isBestApproxSecondKind_round (Or.inr hdist)

/-- Unconditional form of `Real.isBestApproxSecondKind_convergent`: for every `1 ≤ k` such that
`(GenContFract.of ξ)` has not terminated at `k - 1`, the `k`-th convergent is a best approximation
of the second kind to `ξ` (at `k = 1` with `q_1 = 1`, non-termination at `1` precludes half-integer
ties). -/
theorem isBestApproxSecondKind_convergent_of_one_le {ξ : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (ht : ¬(of ξ).TerminatedAt (k - 1)) :
    IsBestApproxSecondKind ξ (ξ.convergent k).num (ξ.convergent k).den := by
  by_cases hcond : 2 ≤ (ξ.convergent k).den ∨ distInt ξ < 1 / 2
  · exact isBestApproxSecondKind_convergent hk ht hcond
  · push Not at hcond
    have hq_eq1 : (ξ.convergent k).den = 1 := by have := (ξ.convergent k).pos; omega
    have hk1 : k = 1 := by
      by_contra hk_ne1
      have hfib : (Nat.fib (k + 1) : ℝ) ≤ (of ξ).dens k :=
        succ_nth_fib_le_of_nth_den (Or.inr ht)
      rw [← den_convergent] at hfib
      have hfib_nat : Nat.fib (k + 1) ≤ (ξ.convergent k).den := by exact_mod_cast hfib
      have hfib3 : 2 ≤ Nat.fib (k + 1) :=
        (show 2 ≤ Nat.fib 3 by decide).trans (Nat.fib_mono (by omega))
      omega
    subst hk1
    have hdist_eq : distInt ξ = 1 / 2 := le_antisymm (distInt_le_half ξ) hcond.2
    have hhalf : ξ = ⌊ξ⌋ + 1 / 2 := by
      by_contra hne
      refine (distInt_lt_half_iff.mpr fun m hm ↦ ?_).ne hdist_eq
      have hfl : ⌊ξ⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
      exact hne (hfl ▸ hm)
    have hfr_half : Int.fract ξ = 1 / 2 := by rw [Int.fract]; linarith
    have hs1 : IntFractPair.stream ξ 1 = some (IntFractPair.of (2 : ℝ)) := by
      have hs0 : IntFractPair.stream ξ 0 = some (IntFractPair.of ξ) := rfl
      have hfr0 : (IntFractPair.of ξ).fr = 1 / 2 := hfr_half
      have h1 := IntFractPair.stream_succ_of_some hs0 (by rw [hfr0]; norm_num)
      rw [hfr0, one_div, inv_inv] at h1
      exact h1
    have hs2 : IntFractPair.stream ξ 2 = none :=
      IntFractPair.stream_eq_none_of_fr_eq_zero hs1 (by simp [IntFractPair.of, Int.fract_ofNat])
    have ht1 : (of ξ).TerminatedAt 1 :=
      of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr hs2
    have hξ : ξ = ξ.convergent 1 := by
      rw [← convs_eq_convergent]; exact of_correctness_of_terminatedAt ht1
    have hden2 : (ξ.convergent 1).den = 2 := by
      set m0 : ℤ := ⌊ξ⌋
      have hrat : ξ.convergent 1 = (m0 : ℚ) + 1 / 2 :=
        Rat.cast_injective (α := ℝ) (by rw [← hξ, hhalf]; push_cast; rfl)
      have hcop : Nat.Coprime (2 * m0 + 1).natAbs 2 := by
        rw [Nat.coprime_two_right, Int.natAbs_odd]
        exact ⟨m0, by ring⟩
      have hdiv : (m0 : ℚ) + 1 / 2 = ((2 * m0 + 1 : ℤ) : ℚ) / (2 : ℕ) := by push_cast; ring
      have hd := Rat.den_div_eq_of_coprime (by decide : (0 : ℤ) < 2) hcop
      rw [hrat, hdiv]
      exact_mod_cast hd
    omega

/-- For irrational `ξ`, every convergent `(ξ.convergent k)` with `1 ≤ k` is a best approximation of
the second kind to `ξ`. -/
theorem _root_.Irrational.isBestApproxSecondKind_convergent_of_one_le {ξ : ℝ} (hξ : Irrational ξ)
    {k : ℕ} (hk : 1 ≤ k) :
    IsBestApproxSecondKind ξ (ξ.convergent k).num (ξ.convergent k).den :=
  Real.isBestApproxSecondKind_convergent_of_one_le hk (hξ.not_of_terminatedAt (k - 1))

/-- **Lagrange's Law (2): every best approximation of the second kind is a convergent.** -/
theorem IsBestApproxSecondKind.exists_eq_convergent {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) :
    ∃ k : ℕ, p = (ξ.convergent k).num ∧ q = (ξ.convergent k).den := by
  classical
  by_cases hex : ∃ m : ℕ, q < (ξ.convergent m).den
  · let m := Nat.find hex
    have hm_spec : q < (ξ.convergent m).den := Nat.find_spec hex
    have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
      rw [hm0, den_convergent_zero] at hm_spec; exact hm_spec.not_ge h.1
    obtain ⟨k, hmk⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne0
    rw [hmk] at hm_spec
    have hk_le : (ξ.convergent k).den ≤ q := not_lt.mp (Nat.find_min hex (by omega : k < m))
    have htk : ¬(of ξ).TerminatedAt k := fun ht ↦ by
      rw [convergent_eq_of_terminatedAt ht k.le_succ] at hm_spec
      exact hm_spec.not_ge hk_le
    refine ⟨k, ?_⟩
    by_contra hne
    have hpair_ne : (p, q) ≠ ((ξ.convergent k).num, (ξ.convergent k).den) :=
      fun heq ↦ hne ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩
    have hle := abs_den_convergent_mul_sub_num_le htk h.1 hm_spec hpair_ne
    rcases eq_or_lt_of_le hk_le with hq_eq | hq_lt
    · rw [hq_eq] at hle
      exact (h.2.1 (ξ.convergent k).num fun hp_eq ↦ hne ⟨hp_eq.symm, hq_eq.symm⟩).not_ge hle
    · exact (h.2.2 (ξ.convergent k).den (ξ.convergent k).pos hq_lt (ξ.convergent k).num).not_ge hle
  · push Not at hex
    set M := max q 5 + 1
    have hterm : (of ξ).TerminatedAt (M - 1) := by
      by_contra hnot
      have hfibR : (Nat.fib (M + 1) : ℝ) ≤ (of ξ).dens M :=
        succ_nth_fib_le_of_nth_den (Or.inr hnot)
      rw [← den_convergent] at hfibR
      have hfib : Nat.fib (M + 1) ≤ (ξ.convergent M).den := by exact_mod_cast hfibR
      have hM_le_fib : M ≤ Nat.fib M := Nat.le_fib_self (by omega)
      have hfib_mono : Nat.fib M ≤ Nat.fib (M + 1) := Nat.fib_le_fib_succ
      have hden_le : (ξ.convergent M).den ≤ q := hex M
      omega
    set N := M - 1
    have herr0 := den_convergent_mul_sub_num_eq_zero_of_terminatedAt (k := N) hterm
    have hq_eq : q = (ξ.convergent N).den := by
      rcases eq_or_lt_of_le (hex N) with heq | hlt
      · exact heq.symm
      · have hlt_err := h.2.2 (ξ.convergent N).den (ξ.convergent N).pos hlt (ξ.convergent N).num
        rw [herr0, abs_zero] at hlt_err
        exact absurd hlt_err (not_lt_of_ge (abs_nonneg _))
    have hp_eq : p = (ξ.convergent N).num := by
      by_contra hp_ne
      have hlt_err := h.2.1 (ξ.convergent N).num (Ne.symm hp_ne)
      rw [hq_eq, herr0, abs_zero] at hlt_err
      exact hlt_err.not_ge (abs_nonneg _)
    exact ⟨N, hp_eq, hq_eq⟩

/-- Rational-fraction form of Lagrange's converse: every best approximation `(p, q)` of the second
kind satisfies `p / q = ξ.convergent k` for some `k ∈ ℕ`. -/
theorem IsBestApproxSecondKind.exists_div_eq_convergent {ξ : ℝ} {p : ℤ} {q : ℕ}
    (h : IsBestApproxSecondKind ξ p q) : ∃ k : ℕ, (p : ℚ) / q = ξ.convergent k := by
  obtain ⟨k, rfl, rfl⟩ := h.exists_eq_convergent
  exact ⟨k, Rat.num_div_den (ξ.convergent k)⟩

/-- Every convergent denominator `(ξ.convergent k).den` is a best approximation denominator for
`ξ`. -/
theorem isBestApproxDen_den_convergent (ξ : ℝ) (k : ℕ) :
    IsBestApproxDen ξ (ξ.convergent k).den := by
  classical
  rcases eq_or_ne (ξ.convergent k).den 1 with h1 | hne1
  · rw [h1]; exact isBestApproxDen_one ξ
  · have hex : ∃ m : ℕ, (ξ.convergent m).den = (ξ.convergent k).den := ⟨k, rfl⟩
    let j := Nat.find hex
    have hj_eq : (ξ.convergent j).den = (ξ.convergent k).den := Nat.find_spec hex
    have hj_ne0 : j ≠ 0 := fun hj0 ↦ by
      rw [hj0, den_convergent_zero] at hj_eq; exact hne1 hj_eq.symm
    have hnot : ¬(of ξ).TerminatedAt (j - 1) := fun ht ↦ by
      have hstab := convergent_eq_of_terminatedAt ht (by omega : j - 1 ≤ j)
      exact Nat.find_min hex (by omega : j - 1 < j) (congrArg Rat.den hstab.symm |>.trans hj_eq)
    rw [← hj_eq]
    exact (isBestApproxSecondKind_convergent_of_one_le (by omega) hnot).isBestApproxDen

/-- **Lagrange's Law (3a): exact characterization of best approximation denominators.** For every
real number `ξ ∈ ℝ` and natural number `q ∈ ℕ`, `q` is a best approximation denominator for `ξ`
if and only if `q = (ξ.convergent k).den` for some `k ∈ ℕ` (holding unconditionally, and in
particular whenever `Real.distInt ξ < 1 / 2` or `Irrational ξ`). -/
theorem isBestApproxDen_iff_exists_eq_den_convergent {ξ : ℝ} {q : ℕ} :
    IsBestApproxDen ξ q ↔ ∃ k : ℕ, q = (ξ.convergent k).den := by
  refine ⟨fun hq ↦ ?_, fun ⟨k, hk⟩ ↦ hk ▸ isBestApproxDen_den_convergent ξ k⟩
  rcases eq_or_ne q 1 with rfl | hq1
  · exact ⟨0, (den_convergent_zero ξ).symm⟩
  · have hq2 : 2 ≤ q := by have := hq.1; omega
    obtain ⟨k, -, hk⟩ := (hq.isBestApproxSecondKind_round (Or.inl hq2)).exists_eq_convergent
    exact ⟨k, hk⟩

/-- **Lagrange's Law (3b): equivalence between best approximation denominators and existence of a
best approximation of the second kind** when `Real.distInt ξ < 1 / 2`. -/
theorem isBestApproxDen_iff_exists_isBestApproxSecondKind {ξ : ℝ} (hξ : distInt ξ < 1 / 2)
    {q : ℕ} :
    IsBestApproxDen ξ q ↔ ∃ p : ℤ, IsBestApproxSecondKind ξ p q :=
  ⟨fun hq ↦ ⟨round ((q : ℝ) * ξ), hq.isBestApproxSecondKind_round (Or.inr hξ)⟩,
    fun ⟨_, hp⟩ ↦ hp.isBestApproxDen⟩

/-- Non-half-integer formulation of `Real.isBestApproxDen_iff_exists_isBestApproxSecondKind`:
if `ξ ≠ m + 1 / 2` for every `m ∈ ℤ`, then `q` is a best approximation denominator for `ξ` if and
only if `(p, q)` is a best approximation of the second kind to `ξ` for some `p ∈ ℤ`. -/
theorem isBestApproxDen_iff_exists_secondKind_of_ne_add_half {ξ : ℝ}
    (hξ : ∀ m : ℤ, ξ ≠ m + 1 / 2) {q : ℕ} :
    IsBestApproxDen ξ q ↔ ∃ p : ℤ, IsBestApproxSecondKind ξ p q :=
  isBestApproxDen_iff_exists_isBestApproxSecondKind (distInt_lt_half_iff.mpr hξ)

/-- For irrational `ξ`, `q` is a best approximation denominator for `ξ` if and only if `(p, q)` is
a best approximation of the second kind to `ξ` for some `p ∈ ℤ`. -/
theorem _root_.Irrational.isBestApproxDen_iff_exists_isBestApproxSecondKind {ξ : ℝ}
    (hξ : Irrational ξ) {q : ℕ} :
    IsBestApproxDen ξ q ↔ ∃ p : ℤ, IsBestApproxSecondKind ξ p q :=
  Real.isBestApproxDen_iff_exists_isBestApproxSecondKind hξ.distInt_lt_half

/-! ### Unimodular determinant of consecutive best approximations of the second kind -/

/-- **Unimodular adjacency of consecutive best approximations (`natAbs` form).** If `(p, q)` and
`(p', q')` are best approximations of the second kind to `ξ` with `q < q'` and no intermediate
`q < q'' < q'` is a best approximation denominator for `ξ`, then `|p * q' - p' * q| = 1`. -/
theorem IsBestApproxSecondKind.natAbs_det_eq_one_of_consecutive {ξ : ℝ} {p p' : ℤ} {q q' : ℕ}
    (hpq : IsBestApproxSecondKind ξ p q) (hp'q' : IsBestApproxSecondKind ξ p' q')
    (hqq' : q < q') (hadj : ∀ q'' : ℕ, q < q'' → q'' < q' → ¬IsBestApproxDen ξ q'') :
    (p * q' - p' * q).natAbs = 1 := by
  classical
  obtain ⟨k₀, hp0, hq0⟩ := hpq.exists_eq_convergent
  obtain ⟨k', -, hq'0⟩ := hp'q'.exists_eq_convergent
  have hex : ∃ m : ℕ, q < (ξ.convergent m).den := ⟨k', hq'0 ▸ hqq'⟩
  let m := Nat.find hex
  have hm_spec : q < (ξ.convergent m).den := Nat.find_spec hex
  have hm_ne0 : m ≠ 0 := fun hm0 ↦ by
    rw [hm0, den_convergent_zero] at hm_spec; exact hm_spec.not_ge hpq.1
  obtain ⟨k, hmk⟩ := Nat.exists_eq_add_one_of_ne_zero hm_ne0
  rw [hmk] at hm_spec
  have hk_le : (ξ.convergent k).den ≤ q := not_lt.mp (Nat.find_min hex (by omega : k < m))
  have htk : ¬(of ξ).TerminatedAt k := fun ht ↦ by
    rw [convergent_eq_of_terminatedAt ht k.le_succ] at hm_spec
    exact hm_spec.not_ge hk_le
  have hkk₀ : (ξ.convergent k).den = q := by
    refine le_antisymm hk_le ?_
    by_contra hlt_k
    have hk₀_gt_k : k < k₀ := not_le.mp fun hle ↦
      (not_le.mp hlt_k).not_ge (hq0 ▸ monotone_den_convergent ξ hle)
    exact hm_spec.not_ge (hq0 ▸ monotone_den_convergent ξ (Nat.succ_le_of_lt hk₀_gt_k))
  have hp_eq : p = (ξ.convergent k).num := by
    rcases le_or_gt k₀ k with hle | hgt
    · by_contra hne
      have hconv_ne : ξ.convergent k₀ ≠ ξ.convergent k := fun hc ↦ hne (hp0.trans (congrArg _ hc))
      have htk₀ : ¬(of ξ).TerminatedAt k₀ := fun ht ↦
        hconv_ne (convergent_eq_of_terminatedAt ht hle).symm
      have herr_lt := abs_den_convergent_succ_mul_sub_num_lt htk₀
      have hle_k : k₀ + 1 ≤ k :=
        Nat.succ_le_of_lt (lt_of_le_of_ne hle fun he ↦ hconv_ne (he ▸ rfl))
      have hden_eq : (ξ.convergent (k₀ + 1)).den = q :=
        le_antisymm (hkk₀ ▸ monotone_den_convergent ξ hle_k)
          (hq0 ▸ monotone_den_convergent ξ k₀.le_succ)
      have hnum_ne : (ξ.convergent (k₀ + 1)).num ≠ p := fun hn ↦ by
        have hdet := num_convergent_mul_den_sub htk₀
        rw [hn, hp0, hden_eq, ← hq0, mul_comm, sub_self] at hdet
        exact pow_ne_zero (k₀ + 1) (by decide) hdet.symm
      have hstrict := hpq.2.1 (ξ.convergent (k₀ + 1)).num hnum_ne
      rw [hden_eq, ← hq0, ← hp0] at herr_lt
      exact hstrict.not_ge herr_lt.le
    · exact absurd (hq0 ▸ monotone_den_convergent ξ (Nat.succ_le_of_lt hgt)) (not_le.mpr hm_spec)
  have hqk1_eq : (ξ.convergent (k + 1)).den = q' := by
    refine le_antisymm ?_ ?_
    · exact hq'0 ▸ monotone_den_convergent ξ (Nat.succ_le_of_lt
        (not_le.mp fun hle ↦ (hq'0 ▸ hqq').not_ge (hkk₀ ▸ monotone_den_convergent ξ hle)))
    · by_contra hlt
      exact hadj (ξ.convergent (k + 1)).den hm_spec (not_le.mp hlt)
        (isBestApproxDen_den_convergent ξ (k + 1))
  have hp'_eq : p' = (ξ.convergent (k + 1)).num := by
    have hround1 := hp'q'.eq_round
    have hround2 := (isBestApproxSecondKind_convergent_of_one_le (Nat.succ_pos k) htk).eq_round
    rw [hqk1_eq] at hround2
    exact hround1.trans hround2.symm
  have hdet_eq : p * (q' : ℤ) - p' * q = (-1) ^ (k + 1) := by
    rw [hp_eq, ← hkk₀, hp'_eq, ← hqk1_eq, mul_comm (ξ.convergent (k + 1)).num _]
    exact num_convergent_mul_den_sub htk
  rw [hdet_eq]
  cases Nat.even_or_odd (k + 1) with
  | inl he => rw [he.neg_one_pow]; rfl
  | inr ho => rw [ho.neg_one_pow]; rfl

/-- **Unimodular adjacency of consecutive best approximations (integer absolute-value form).** If
`(p, q)` and `(p', q')` are best approximations of the second kind to `ξ` with `q < q'` and no
intermediate `q < q'' < q'` is a best approximation denominator for `ξ`, then
`|p * q' - p' * q| = 1`. -/
theorem IsBestApproxSecondKind.abs_det_eq_one_of_consecutive {ξ : ℝ} {p p' : ℤ} {q q' : ℕ}
    (hpq : IsBestApproxSecondKind ξ p q) (hp'q' : IsBestApproxSecondKind ξ p' q')
    (hqq' : q < q') (hadj : ∀ q'' : ℕ, q < q'' → q'' < q' → ¬IsBestApproxDen ξ q'') :
    |p * (q' : ℤ) - p' * q| = 1 := by
  rw [Int.abs_eq_natAbs]
  exact_mod_cast hpq.natAbs_det_eq_one_of_consecutive hp'q' hqq' hadj

end Real
