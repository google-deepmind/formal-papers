module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import Mathlib.Algebra.Polynomial.Div

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Complex Polynomial Dahlquist Root Condition and Homogeneous Recurrence Bounds

Uniform remainder coefficient bounds `(X ^ n %ₘ P).coeff j` and homogeneous linear-recurrence
stability estimates for monic complex polynomials `P : ℂ[X]` (and non-monic complex-coefficient
recurrences with nonzero leading coefficient) satisfying
`LinearMultistep.SatisfiesDahlquistRootCondition P`.

## Main declarations

- `Polynomial.exists_norm_X_pow_modByMonic_le_of_satisfiesDahlquistRootCondition`: uniform `ℂ`-norm
  bound on all coefficients of `X ^ n %ₘ P` when `P` is monic and satisfies the Dahlquist root
  condition.
- `LinearMultistep.eval_complex_recurrence_eq_modByMonic`: exact representation of `u n` via
  `(X ^ n %ₘ P).coeff` and the initial tuple `(u 0, ..., u (d - 1))`.
- `LinearMultistep.exists_complex_homogeneous_recurrence_bound`: uniform constant `C ≥ 1` bounding
  `‖u n‖ ≤ C * ‖fun r : Fin d ↦ u r‖` for every homogeneous complex recurrence solution of `P`.
- `LinearMultistep.exists_complex_recurrence_bound_of_leading_ne_zero`: uniform finite-horizon
  stability estimate for complex-coefficient recurrences `∑ j, c j * u (m + j) = 0` with
  `c (Fin.last d) ≠ 0`.

## References

* Shu-Lin Wu, Tao Zhou, Zhi Zhou, *Stability implies robust convergence of a class of
  preconditioned parallel-in-time iterative algorithms*, arXiv:2102.04646 (2021) (source
  licensed under CC0 1.0).
-/

open Polynomial

namespace Polynomial

private lemma exists_norm_X_pow_modByMonic_le_aux :
    ∀ (d : ℕ) (P : ℂ[X]), P.Monic → P.natDegree = d →
      LinearMultistep.SatisfiesDahlquistRootCondition P →
      ∃ M_rem ≥ (0 : ℝ), ∀ (n j : ℕ), ‖(X ^ n %ₘ P).coeff j‖ ≤ M_rem
  | 0, P, hPmon, hPdeg, _ => by
    rw [eq_one_of_monic_natDegree_zero hPmon hPdeg]; exact ⟨0, le_rfl, fun _ _ ↦ by simp⟩
  | d + 1, P, hPmon, hPdeg, hPcond => by
    obtain ⟨ζ, hζroot⟩ := Complex.exists_root (f := P)
      (by rw [degree_eq_natDegree hPmon.ne_zero, hPdeg]; exact_mod_cast Nat.succ_pos d)
    obtain ⟨hζle, hζunit⟩ := hPcond ζ (by simpa [coe_aeval_eq_eval] using hζroot)
    obtain ⟨Q, hPQ⟩ := dvd_iff_isRoot.mpr hζroot
    have hlin_mon : (X - C ζ).Monic := monic_X_sub_C ζ
    have hQmon : Q.Monic := hlin_mon.of_mul_monic_left (hPQ ▸ hPmon)
    have hQdeg : Q.natDegree = d := by
      have h1 := congr_arg natDegree hPQ
      rw [hPdeg, hlin_mon.natDegree_mul hQmon, natDegree_X_sub_C] at h1; omega
    have hderivP : P.derivative = Q + (X - C ζ) * Q.derivative := by
      rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
    obtain ⟨MT, hMT0, hMT⟩ := exists_norm_X_pow_modByMonic_le_aux d Q hQmon hQdeg fun ξ hξ0 ↦ by
      have hξ0' : Q.eval ξ = 0 := by simpa [coe_aeval_eq_eval] using hξ0
      obtain ⟨hξle, hξunit⟩ := hPcond ξ (by simp [coe_aeval_eq_eval, hPQ, hξ0'])
      exact ⟨hξle, fun hξ1 hQd0 ↦ hξunit hξ1
        (by simp [coe_aeval_eq_eval, hderivP, hξ0', show Q.derivative.eval ξ = 0 by
          simpa [coe_aeval_eq_eval] using hQd0])⟩
    let S : ℕ → ℂ[X] := fun n ↦ X ^ n /ₘ Q
    let T : ℕ → ℂ[X] := fun n ↦ X ^ n %ₘ Q
    have hXn : ∀ n, X ^ n = T n + Q * S n := fun n ↦ (modByMonic_add_div (X ^ n) Q).symm
    have hRn : ∀ n, X ^ n %ₘ P = C ((S n).eval ζ) * Q + T n := fun n ↦ by
      let U := S n /ₘ (X - C ζ)
      have hSn : S n = C ((S n).eval ζ) + (X - C ζ) * U := by
        have hlt := natDegree_modByMonic_lt (S n) hlin_mon fun h1 ↦ by
          have hd1 := natDegree_X_sub_C ζ; rw [h1, natDegree_one] at hd1; omega
        have hdiv := (modByMonic_add_div (S n) (X - C ζ)).symm
        have hev := congr_arg (eval ζ) hdiv
        simp only [eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
          add_zero] at hev
        have hrem_nat : (S n %ₘ (X - C ζ)).natDegree = 0 := by
          rw [natDegree_X_sub_C] at hlt; omega
        rwa [show S n %ₘ (X - C ζ) = C ((S n).eval ζ) by
          rw [hev, eq_C_of_natDegree_eq_zero hrem_nat, eval_C]] at hdiv
      refine (div_modByMonic_unique U (C ((S n).eval ζ) * Q + T n) hPmon ⟨?_, ?_⟩).2
      · calc (C ((S n).eval ζ) * Q + T n) + P * U
            = T n + Q * (C ((S n).eval ζ) + (X - C ζ) * U) := by rw [hPQ]; ring
          _ = X ^ n := by rw [← hSn, ← hXn n]
      · refine (degree_add_le _ _).trans_lt (max_lt ?_ ?_)
        · refine (degree_mul_le _ _).trans_lt ((add_le_add degree_C_le le_rfl).trans_lt ?_)
          rw [zero_add, degree_eq_natDegree hQmon.ne_zero, degree_eq_natDegree hPmon.ne_zero,
            hQdeg, hPdeg]; exact_mod_cast Nat.lt_succ_self d
        · refine (degree_modByMonic_lt _ hQmon).trans ?_
          rw [degree_eq_natDegree hQmon.ne_zero, degree_eq_natDegree hPmon.ne_zero, hQdeg, hPdeg]
          exact_mod_cast Nat.lt_succ_self d
    have hSbound : ∃ MS ≥ (0 : ℝ), ∀ n, ‖(S n).eval ζ‖ ≤ MS := by
      rcases lt_or_eq_of_le hζle with hζlt | hζeq1
      · rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · have hQ1 := eq_one_of_monic_natDegree_zero hQmon hQdeg
          exact ⟨1, zero_le_one, fun n ↦ by
            simpa [S, hQ1, norm_pow] using pow_le_one₀ (norm_nonneg ζ) hζlt.le⟩
        · refine ⟨max ‖(S 0).eval ζ‖ (MT / (1 - ‖ζ‖)), by positivity, fun n ↦ ?_⟩
          have hStep : ∀ m, (S (m + 1)).eval ζ = ζ * (S m).eval ζ + (T m).coeff (d - 1) := by
            intro m; let cm := (T m).coeff (d - 1); let Rm := X * T m - C cm * Q
            have hdegT : (T m).degree < (d : WithBot ℕ) := by
              simpa [degree_eq_natDegree hQmon.ne_zero, hQdeg] using
                degree_modByMonic_lt (X ^ m) hQmon
            have hcoeffRm (j : ℕ) (hj : d ≤ j) : Rm.coeff j = 0 := by
              obtain ⟨r, rfl⟩ : ∃ r, j = r + 1 := ⟨j - 1, by omega⟩
              simp only [Rm, coeff_sub, coeff_C_mul, mul_comm X, coeff_mul_X]
              rcases eq_or_lt_of_le hj with heq | hgt
              · rw [show Q.coeff (r + 1) = 1 from heq ▸ hQdeg ▸ hQmon.coeff_natDegree, mul_one,
                    show r = d - 1 by omega, sub_self]
              · have hdr : (d : WithBot ℕ) ≤ r := by exact_mod_cast (by omega : d ≤ r)
                rw [coeff_eq_zero_of_degree_lt (hdegT.trans_le hdr),
                    coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < r + 1), mul_zero,
                    sub_zero]
            have hdegRm : Rm.degree < Q.degree := by
              rw [degree_eq_natDegree hQmon.ne_zero, hQdeg]
              by_cases hRm0 : Rm = 0
              · simp [hRm0]
              · rw [degree_eq_natDegree hRm0]; exact WithBot.coe_lt_coe.mpr
                  (by by_contra! hge; exact leadingCoeff_ne_zero.mpr hRm0 (hcoeffRm _ hge))
            have hSm1 := (div_modByMonic_unique (f := X ^ (m + 1)) (X * S m + C cm) Rm hQmon
              ⟨by rw [pow_succ', hXn m]; simp only [Rm]; ring, hdegRm⟩).1
            simp [S, hSm1, cm]
          induction n with
          | zero => exact le_max_left _ _
          | succ m ih =>
            rw [hStep m]; let M0 := max ‖(S 0).eval ζ‖ (MT / (1 - ‖ζ‖))
            have hMT_le : MT ≤ (1 - ‖ζ‖) * M0 := by
              simpa [mul_comm] using (div_le_iff₀ (sub_pos.mpr hζlt)).mp (le_max_right _ _)
            calc ‖ζ * (S m).eval ζ + (T m).coeff (d - 1)‖
                ≤ ‖ζ‖ * ‖(S m).eval ζ‖ + ‖(T m).coeff (d - 1)‖ :=
                  (norm_add_le _ _).trans (by rw [norm_mul])
              _ ≤ ‖ζ‖ * M0 + (1 - ‖ζ‖) * M0 := add_le_add
                  (mul_le_mul_of_nonneg_left ih (norm_nonneg ζ)) ((hMT m (d - 1)).trans hMT_le)
              _ = M0 := by ring
      · have hQnz : Q.eval ζ ≠ 0 := by simpa [coe_aeval_eq_eval, hderivP] using hζunit hζeq1
        refine ⟨(1 + d * MT) / ‖Q.eval ζ‖, by positivity, fun n ↦ ?_⟩
        have hev := congr_arg (eval ζ) (hXn n)
        simp only [eval_pow, eval_X, eval_add, eval_mul] at hev
        have hTn_bound : ‖(T n).eval ζ‖ ≤ d * MT := by
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · simp [T, eq_one_of_monic_natDegree_zero hQmon hQdeg]
          · have hQne1 : Q ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hQdeg; omega
            rw [eval_eq_sum_range' (hQdeg ▸ natDegree_modByMonic_lt (X ^ n) hQmon hQne1)]
            calc ‖∑ r ∈ Finset.range d, (T n).coeff r * ζ ^ r‖
                ≤ ∑ r ∈ Finset.range d, ‖(T n).coeff r * ζ ^ r‖ := norm_sum_le _ _
              _ ≤ ∑ _r ∈ Finset.range d, MT := Finset.sum_le_sum fun r _ ↦ by
                  rw [norm_mul, norm_pow, hζeq1, one_pow, mul_one]; exact hMT n r
              _ = d * MT := by simp
        rw [show (S n).eval ζ = (ζ ^ n - (T n).eval ζ) / Q.eval ζ by
          rw [eq_div_iff hQnz]; linear_combination -hev, norm_div]
        exact div_le_div_of_nonneg_right
          ((norm_sub_le _ _).trans (by rw [norm_pow, hζeq1, one_pow]; linarith)) (norm_nonneg _)
    obtain ⟨MS, hMS0, hMS⟩ := hSbound
    let MQ := ∑ r ∈ Finset.range (d + 1), ‖Q.coeff r‖
    have hQcoeff : ∀ j, ‖Q.coeff j‖ ≤ MQ := fun j ↦ by
      by_cases hj : j < d + 1
      · exact Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hj)
      · rw [coeff_eq_zero_of_natDegree_lt (by omega : Q.natDegree < j), norm_zero]
        exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    refine ⟨MS * MQ + MT, by positivity, fun n j ↦ ?_⟩
    rw [hRn n, coeff_add, coeff_C_mul]
    calc ‖(S n).eval ζ * Q.coeff j + (T n).coeff j‖
        ≤ ‖(S n).eval ζ‖ * ‖Q.coeff j‖ + ‖(T n).coeff j‖ :=
          (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ MS * MQ + MT :=
          add_le_add (mul_le_mul (hMS n) (hQcoeff j) (norm_nonneg _) hMS0) (hMT n j)

/-- **Uniform Complex Remainder Bound**: if `P : ℂ[X]` is monic and satisfies the Dahlquist root
condition, all coefficients of `X ^ n %ₘ P` (`n : ℕ`) are uniformly bounded in norm. -/
public theorem exists_norm_X_pow_modByMonic_le_of_satisfiesDahlquistRootCondition
    {P : ℂ[X]} (hPmon : P.Monic) (hPcond : LinearMultistep.SatisfiesDahlquistRootCondition P) :
    ∃ M_rem ≥ (0 : ℝ), ∀ (n j : ℕ), ‖(X ^ n %ₘ P).coeff j‖ ≤ M_rem :=
  exists_norm_X_pow_modByMonic_le_aux P.natDegree P hPmon rfl hPcond

end Polynomial

namespace LinearMultistep

section ComplexRecurrence

private noncomputable def evalSeqMap (u : ℕ → ℂ) : ℂ[X] →ₗ[ℂ] ℂ where
  toFun f := ∑ k ∈ f.support, f.coeff k * u k
  map_add' f g := by
    have hsub : ∀ p : ℂ[X], p.support ⊆ (f.support ∪ g.support) →
        ∑ k ∈ p.support, p.coeff k * u k = ∑ k ∈ f.support ∪ g.support, p.coeff k * u k :=
      fun p hp ↦ Finset.sum_subset hp fun k _ hk ↦ by simp [notMem_support_iff.mp hk]
    rw [hsub (f + g) support_add, hsub f Finset.subset_union_left,
      hsub g Finset.subset_union_right, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coeff_add, add_mul]
  map_smul' c f := by
    have hsub : (c • f).support ⊆ f.support := fun k hk ↦
      mem_support_iff.mpr fun h0 ↦ mem_support_iff.mp hk (by simp [h0])
    rw [Finset.sum_subset hsub fun k _ hk ↦ by rw [notMem_support_iff.mp hk, zero_mul],
      RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

private lemma evalSeqMap_X_pow (u : ℕ → ℂ) (n : ℕ) : evalSeqMap u (X ^ n) = u n := by
  simp [evalSeqMap, support_X_pow]

private lemma evalSeqMap_of_natDegree_lt {u : ℕ → ℂ} {d : ℕ} {f : ℂ[X]}
    (hf : f.natDegree < d) :
    evalSeqMap u f = ∑ j : Fin d, f.coeff (j : ℕ) * u (j : ℕ) := by
  conv_lhs =>
    rw [show f = ∑ j ∈ Finset.range d, f.coeff j • (X ^ j : ℂ[X]) from by
      simpa only [smul_eq_C_mul, C_mul_X_pow_eq_monomial] using as_sum_range' f d hf]
  simp only [map_sum, map_smul, evalSeqMap_X_pow, smul_eq_mul, ← Fin.sum_univ_eq_sum_range]

private lemma evalSeqMap_X_pow_mul {d : ℕ} {P : ℂ[X]} (hPdeg : P.natDegree ≤ d)
    {u : ℕ → ℂ} (hrec : ∀ m : ℕ, ∑ j : Fin (d + 1), P.coeff (j : ℕ) * u (m + (j : ℕ)) = 0)
    (m : ℕ) : evalSeqMap u (X ^ m * P) = 0 := by
  rw [show P = ∑ j : Fin (d + 1), C (P.coeff (j : ℕ)) * X ^ (j : ℕ) from by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ C (P.coeff j) * X ^ j) (d + 1)]
    simpa only [C_mul_X_pow_eq_monomial] using as_sum_range' P (d + 1) (Nat.lt_succ_of_le hPdeg)]
  rw [Finset.mul_sum, map_sum]
  simpa only [show ∀ j : Fin (d + 1),
      X ^ m * (C (P.coeff (j : ℕ)) * X ^ (j : ℕ)) =
        P.coeff (j : ℕ) • (X ^ (m + (j : ℕ)) : ℂ[X]) from fun j ↦ by
      rw [smul_eq_C_mul, pow_add]; ring,
    map_smul, evalSeqMap_X_pow, smul_eq_mul] using hrec m

private lemma evalSeqMap_mul_eq_zero {d : ℕ} {P : ℂ[X]} (hPdeg : P.natDegree ≤ d)
    {u : ℕ → ℂ} (hrec : ∀ m : ℕ, ∑ j : Fin (d + 1), P.coeff (j : ℕ) * u (m + (j : ℕ)) = 0)
    (Q : ℂ[X]) : evalSeqMap u (Q * P) = 0 := by
  have hQ : Q = ∑ m ∈ Q.support, Q.coeff m • (X ^ m : ℂ[X]) := by
    simpa [smul_eq_C_mul, C_mul_X_pow_eq_monomial] using as_sum_support Q
  conv_lhs => rw [hQ, Finset.sum_mul, map_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by
    rw [smul_mul_assoc, map_smul, evalSeqMap_X_pow_mul hPdeg hrec m, smul_zero]

/-- For a monic degree-`d` (`1 ≤ d`) complex polynomial `P`, every homogeneous recurrence solution
`u` satisfies `u n = ∑ j : Fin d, (X ^ n %ₘ P).coeff j * u j`. -/
public theorem eval_complex_recurrence_eq_modByMonic {d : ℕ} (hd : 1 ≤ d) {P : ℂ[X]}
    (hPmon : P.Monic) (hPdeg : P.natDegree = d) {u : ℕ → ℂ}
    (hrec : ∀ m : ℕ, ∑ j : Fin (d + 1), P.coeff (j : ℕ) * u (m + (j : ℕ)) = 0) (n : ℕ) :
    u n = ∑ j : Fin d, (X ^ n %ₘ P).coeff (j : ℕ) * u (j : ℕ) := by
  have hPne1 : P ≠ 1 := fun h1 ↦ by rw [h1, natDegree_one] at hPdeg; omega
  have hdiv : X ^ n = (X ^ n /ₘ P) * P + (X ^ n %ₘ P) := by
    rw [mul_comm, add_comm]; exact (modByMonic_add_div (X ^ n) P).symm
  have hmap := congrArg (evalSeqMap u) hdiv
  rw [evalSeqMap_X_pow, map_add, evalSeqMap_mul_eq_zero hPdeg.le hrec, zero_add] at hmap
  rw [hmap]
  exact evalSeqMap_of_natDegree_lt (hPdeg ▸ natDegree_modByMonic_lt (X ^ n) hPmon hPne1)

/-- **Homogeneous Complex Recurrence Stability Bound**: if `P : ℂ[X]` is monic of degree `d ≥ 1`
and satisfies `SatisfiesDahlquistRootCondition P`, there exists `C ≥ 1` (depending only on `P`) such
that every solution `u : ℕ → ℂ` of `∑ j, P.coeff j * u (m + j) = 0` obeys
`‖u n‖ ≤ C * ‖fun r : Fin d ↦ u r‖` for all `n : ℕ`. -/
public theorem exists_complex_homogeneous_recurrence_bound {d : ℕ} (hd : 1 ≤ d) {P : ℂ[X]}
    (hPmon : P.Monic) (hPdeg : P.natDegree = d) (hPcond : SatisfiesDahlquistRootCondition P) :
    ∃ C ≥ (1 : ℝ), ∀ (u : ℕ → ℂ),
      (∀ m : ℕ, ∑ j : Fin (d + 1), P.coeff (j : ℕ) * u (m + (j : ℕ)) = 0) →
      ∀ n : ℕ, ‖u n‖ ≤ C * ‖fun r : Fin d ↦ u (r : ℕ)‖ := by
  obtain ⟨M_rem, hM0, hM⟩ :=
    Polynomial.exists_norm_X_pow_modByMonic_le_of_satisfiesDahlquistRootCondition hPmon hPcond
  refine ⟨max 1 ((d : ℝ) * M_rem), le_max_left _ _, fun u hrec n ↦ ?_⟩
  rw [eval_complex_recurrence_eq_modByMonic hd hPmon hPdeg hrec n]
  calc ‖∑ j : Fin d, (X ^ n %ₘ P).coeff (j : ℕ) * u (j : ℕ)‖
      ≤ ∑ j : Fin d, ‖(X ^ n %ₘ P).coeff (j : ℕ) * u (j : ℕ)‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin d, M_rem * ‖fun r : Fin d ↦ u (r : ℕ)‖ := Finset.sum_le_sum fun j _ ↦ by
        rw [norm_mul]
        exact mul_le_mul (hM n (j : ℕ)) (norm_le_pi_norm (fun r : Fin d ↦ u (r : ℕ)) j)
          (norm_nonneg _) hM0
    _ = (d : ℝ) * M_rem * ‖fun r : Fin d ↦ u (r : ℕ)‖ := by simp [mul_assoc]
    _ ≤ max 1 ((d : ℝ) * M_rem) * ‖fun r : Fin d ↦ u (r : ℕ)‖ :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)

private noncomputable def recExtend {d : ℕ} (c : Fin (d + 1) → ℂ) (u : ℕ → ℂ) (N : ℕ) : ℕ → ℂ
  | n => if n < N + d then u n
         else -(c (Fin.last d))⁻¹ *
           ∑ j : Fin d, c (Fin.castSucc j) * recExtend c u N (n - d + (j : ℕ))
termination_by n => n
decreasing_by have := j.isLt; omega

private lemma recExtend_lt {d : ℕ} (c : Fin (d + 1) → ℂ) (u : ℕ → ℂ) (N : ℕ) {n : ℕ}
    (hn : n < N + d) : recExtend c u N n = u n := by
  rw [recExtend, ite_eq_left hn]

private lemma recExtend_ge {d : ℕ} (c : Fin (d + 1) → ℂ) (u : ℕ → ℂ) (N m : ℕ) (hm : N ≤ m) :
    recExtend c u N (m + d) = -(c (Fin.last d))⁻¹ *
      ∑ j : Fin d, c (Fin.castSucc j) * recExtend c u N (m + (j : ℕ)) := by
  rw [recExtend, ite_eq_right (by omega : ¬ m + d < N + d)]
  congr 1; exact Finset.sum_congr rfl fun j _ ↦ by
    rw [show m + d - d + (j : ℕ) = m + (j : ℕ) by omega]

/-- **Complex Recurrence Stability Bound with Nonzero Leading Coefficient**: given `d ≥ 1` and
`c : Fin (d + 1) → ℂ` with `c (Fin.last d) ≠ 0` such that `P = ∑ j, C (c j) * X ^ j` satisfies
`SatisfiesDahlquistRootCondition P`, there exists `C ≥ 1` (depending only on `c`) such that every
finite-horizon solution `u` on `[0, N + d)` obeys `‖u n‖ ≤ C * ‖fun r : Fin d ↦ u r‖` for all
`n < N + d`. -/
public theorem exists_complex_recurrence_bound_of_leading_ne_zero {d : ℕ} (hd : 1 ≤ d)
    (c : Fin (d + 1) → ℂ) (hc_lead : c (Fin.last d) ≠ 0)
    (hcond : SatisfiesDahlquistRootCondition (∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ))) :
    ∃ C ≥ (1 : ℝ), ∀ (N : ℕ) (u : ℕ → ℂ),
      (∀ m < N, ∑ j : Fin (d + 1), c j * u (m + (j : ℕ)) = 0) →
      ∀ n < N + d, ‖u n‖ ≤ C * ‖fun r : Fin d ↦ u (r : ℕ)‖ := by
  let P0 : ℂ[X] := ∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ)
  let P : ℂ[X] := C ((c (Fin.last d))⁻¹) * P0
  have hcoeff0 (j : Fin (d + 1)) : P0.coeff (j : ℕ) = c j := by
    rw [Polynomial.finsetSum_coeff]; simp only [coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hi; simp [show (j : ℕ) ≠ (i : ℕ) from fun h ↦ hi (Fin.ext h.symm)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hcoeff0_gt (m : ℕ) (hm : d < m) : P0.coeff m = 0 := by
    rw [Polynomial.finsetSum_coeff]; exact Finset.sum_eq_zero fun j _ ↦ by
      simp [coeff_C_mul, coeff_X_pow, show m ≠ (j : ℕ) by have := j.isLt; omega]
  have hP0_deg : P0.natDegree = d := by
    have hcd : P0.coeff d = c (Fin.last d) := hcoeff0 (Fin.last d)
    exact le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr fun _ hm ↦ hcoeff0_gt _ hm)
      (le_natDegree_of_ne_zero (hcd.symm ▸ hc_lead))
  have hP_deg : P.natDegree = d := by
    rw [show P = C ((c (Fin.last d))⁻¹) * P0 from rfl,
      natDegree_C_mul (inv_ne_zero hc_lead), hP0_deg]
  have hP_mon : P.Monic := by
    rw [Monic, leadingCoeff, hP_deg]
    dsimp only [P]
    rw [coeff_C_mul, show P0.coeff d = c (Fin.last d) from hcoeff0 (Fin.last d),
      inv_mul_cancel₀ hc_lead]
  have hP_cond : SatisfiesDahlquistRootCondition P := by
    intro ζ hζ0
    have hζ0' : aeval ζ P0 = 0 := by
      simp only [P, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_mul, mul_one,
        mul_eq_zero] at hζ0
      exact hζ0.resolve_left (inv_ne_zero hc_lead)
    obtain ⟨hle, hunit⟩ := hcond ζ hζ0'
    refine ⟨hle, fun h1 hd0 ↦ hunit h1 ?_⟩
    simp only [P, derivative_C_mul, map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, smul_eq_mul,
      mul_one, mul_eq_zero] at hd0
    exact hd0.resolve_left (inv_ne_zero hc_lead)
  obtain ⟨K, hK1, hK⟩ := exists_complex_homogeneous_recurrence_bound hd hP_mon hP_deg hP_cond
  refine ⟨K, hK1, fun N u hrec n hn ↦ ?_⟩
  let uExt := recExtend c u N
  have hrec_ext : ∀ m : ℕ, ∑ j : Fin (d + 1), P.coeff (j : ℕ) * uExt (m + (j : ℕ)) = 0 := by
    intro m
    have hc_mul : (∑ j : Fin (d + 1), P.coeff (j : ℕ) * uExt (m + (j : ℕ))) =
        (c (Fin.last d))⁻¹ * ∑ j : Fin (d + 1), c j * uExt (m + (j : ℕ)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by
        simp [P, coeff_C_mul, hcoeff0 j, mul_assoc]
    rw [hc_mul]
    suffices h0 : ∑ j : Fin (d + 1), c j * uExt (m + (j : ℕ)) = 0 by rw [h0, mul_zero]
    by_cases hm : m < N
    · exact (Finset.sum_congr rfl fun j _ ↦ by
        dsimp only [uExt]; rw [recExtend_lt c u N (by have := j.isLt; omega)]).trans (hrec m hm)
    · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]
      dsimp only [uExt]
      rw [recExtend_ge c u N m (by omega),
        show c (Fin.last d) * (-(c (Fin.last d))⁻¹ *
            ∑ j : Fin d, c (Fin.castSucc j) * recExtend c u N (m + (j : ℕ))) =
          -(∑ j : Fin d, c (Fin.castSucc j) * recExtend c u N (m + (j : ℕ))) by
          rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hc_lead, neg_one_mul],
        add_neg_cancel]
  have hbound := hK uExt hrec_ext n
  have hinit : (fun r : Fin d ↦ uExt (r : ℕ)) = fun r : Fin d ↦ u (r : ℕ) :=
    funext fun r ↦ recExtend_lt c u N (by have := r.isLt; omega)
  dsimp only [uExt] at hbound
  rwa [hinit, recExtend_lt c u N hn] at hbound

end ComplexRecurrence

end LinearMultistep
