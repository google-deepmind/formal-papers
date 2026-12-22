module

public import PaperLib.NumericalAnalysis.TimeIntegration.Multistep.Basic
public import PaperLib.NumericalAnalysis.TimeIntegration.RungeKutta

import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dahlquist Zero-Stability Equivalence and Multistep Convergence

Dahlquist's fundamental theory for normalized $k$-step linear multistep methods on Banach spaces:
the equivalence between uniform companion-matrix power boundedness (zero-stability) and the
Dahlquist root condition over $\mathbb{C}$, Banach-contraction solvability of implicit steps, the
global $O(h^p)$ error estimate under zero-stability and consistency, and necessity of zero-stability
and consistency from convergence on constant complex scalar ODEs.

## Main declarations

- `LinearMultistep.isZeroStable_iff_satisfiesDahlquistRootCondition`: Dahlquist root-condition
  characterization of zero-stability.
- `LinearMultistep.existsUnique_step_solution`: Banach-contraction solvability of implicit multistep
  equations when $|h|\,|\beta_k|\,L < 1$.
- `LinearMultistep.global_error_bound_of_isZeroStable`: global $O(h^p)$ Banach-space error bound
  via an adapted companion norm and discrete Grönwall envelope.
- `LinearMultistep.IsConvergentOnConstantComplexODEs`,
  `LinearMultistep.isConvergentOnConstantComplexODEs_def`,
  `LinearMultistep.isConvergentOnConstantComplexODEs_iff`,
  `LinearMultistep.isZeroStable_and_isConsistent_of_convergent`,
  `LinearMultistep.isConvergentOnConstantComplexODEs_of_isZeroStable_of_isConsistent`,
  `LinearMultistep.isConvergentOnConstantComplexODEs_iff_isZeroStable_and_isConsistent`,
  `LinearMultistep.exists_isConvergentOnConstantComplexODEs`,
  `LinearMultistep.exists_not_isConvergentOnConstantComplexODEs`: necessity, sufficiency,
  equivalence, and separation witnesses for convergence on constant complex scalar ODEs.

## References

* Stephen M. McGovern, *Adaptive Step Selection for a Filtered Implicit Method*,
  arXiv:2504.00405 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Polynomial

namespace LinearMultistep

section DahlquistZeroStability
variable {k : ℕ}
private def matrixSpaceAction {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Matrix (Fin k) (Fin k) ℝ) (U : Fin k → E) : Fin k → E :=
  fun r ↦ ∑ s : Fin k, B r s • U s

private lemma norm_matrixSpaceAction_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : Matrix (Fin k) (Fin k) ℝ) (U : Fin k → E) :
    ‖matrixSpaceAction B U‖ ≤ matrixInfNorm B * ‖U‖ := by
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (matrixInfNorm_nonneg B) (norm_nonneg U))]; intro r
  calc ‖∑ s : Fin k, B r s • U s‖ ≤ ∑ s : Fin k, ‖B r s • U s‖ := norm_sum_le _ _
    _ ≤ ∑ s : Fin k, |B r s| * ‖U‖ := Finset.sum_le_sum fun s _ ↦ by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (norm_le_pi_norm U s) (abs_nonneg _)
    _ = (∑ s : Fin k, |B r s|) * ‖U‖ := (Finset.sum_mul _ _ _).symm
    _ ≤ matrixInfNorm B * ‖U‖ :=
        mul_le_mul_of_nonneg_right (row_sum_le_matrixInfNorm B r) (norm_nonneg U)

private lemma matrixSpaceAction_one {E : Type*} [AddCommGroup E] [Module ℝ E] (U : Fin k → E) :
    matrixSpaceAction (1 : Matrix (Fin k) (Fin k) ℝ) U = U := by
  ext r; simp [matrixSpaceAction, Matrix.one_apply]

private lemma matrixSpaceAction_mul {E : Type*} [AddCommGroup E] [Module ℝ E]
    (A B : Matrix (Fin k) (Fin k) ℝ) (U : Fin k → E) :
    matrixSpaceAction (A * B) U = matrixSpaceAction A (matrixSpaceAction B U) := by
  ext r; simp only [matrixSpaceAction, Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, mul_smul]
  rw [Finset.sum_comm]

private lemma companion_step_inhomog {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : LinearMultistep k) (U : Fin k → E) (w : E) :
    matrixSpaceAction M.companionMatrix U + (fun r : Fin k ↦ if (r : ℕ) + 1 < k then 0 else w) =
      fun r : Fin k ↦ if hr : (r : ℕ) + 1 < k then U ⟨(r : ℕ) + 1, hr⟩
        else -∑ j : Fin k, M.alpha (Fin.castSucc j) • U j + w := by
  ext r; simp only [Pi.add_apply, matrixSpaceAction, companionMatrix_apply]
  by_cases hr : (r : ℕ) + 1 < k
  · simp only [ite_eq_left hr, dite_eq_left hr, add_zero]
    rw [Finset.sum_eq_single ⟨(r : ℕ) + 1, hr⟩]
    · simp
    · intro s _ hs; simp [show (s : ℕ) ≠ (r : ℕ) + 1 from fun h ↦ hs (Fin.ext h)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · simp only [ite_eq_right hr, dite_eq_right hr, ← Finset.sum_neg_distrib, neg_smul]

private lemma companion_sliding_window {E : Type*} [AddCommGroup E] [Module ℝ E] (hk : 1 ≤ k)
    {M : LinearMultistep k} (hnorm : M.IsNormalized) {y : ℕ → E}
    (hrec : ∀ m : ℕ, ∑ j : Fin (k + 1), M.alpha j • y (m + (j : ℕ)) = 0) :
    ∀ n : ℕ, matrixSpaceAction (M.companionMatrix ^ n) (fun r : Fin k ↦ y (r : ℕ)) =
      fun r : Fin k ↦ y (n + (r : ℕ))
  | 0 => by rw [pow_zero, matrixSpaceAction_one]; ext r; simp
  | n + 1 => by
    rw [pow_succ', matrixSpaceAction_mul, companion_sliding_window hk hnorm hrec n]
    have hst := companion_step_inhomog M (fun r : Fin k ↦ y (n + (r : ℕ))) 0
    rw [show (fun r : Fin k ↦ if (r : ℕ) + 1 < k then (0 : E) else 0) = 0 from
      funext fun _ ↦ by split_ifs <;> rfl, add_zero] at hst
    rw [hst]; ext r; simp only [add_zero]
    by_cases hr : (r : ℕ) + 1 < k
    · simp only [dite_eq_left hr]; congr 1; omega
    · simp only [dite_eq_right hr]; rw [show n + 1 + (r : ℕ) = n + k by omega]
      have h0 := hrec n; rw [Fin.sum_univ_castSucc] at h0
      simp only [Fin.val_castSucc, Fin.val_last, isNormalized_iff.mp hnorm, one_smul] at h0
      exact (eq_neg_of_add_eq_zero_right h0).symm

private def linRecSeq (M : LinearMultistep k) (u : Fin k → ℝ) : ℕ → ℝ
  | m => if hm : m < k then u ⟨m, hm⟩
         else -∑ j : Fin k, M.alpha (Fin.castSucc j) * linRecSeq M u (m - k + (j : ℕ))
termination_by m => m
decreasing_by have := j.isLt; omega

private lemma linRecSeq_lt (M : LinearMultistep k) (u : Fin k → ℝ) {m : ℕ}
    (hm : m < k) : linRecSeq M u m = u ⟨m, hm⟩ := by rw [linRecSeq, dite_eq_left hm]

private lemma linRecSeq_add (M : LinearMultistep k) (u : Fin k → ℝ) (n : ℕ) :
    linRecSeq M u (n + k) =
      -∑ j : Fin k, M.alpha (Fin.castSucc j) * linRecSeq M u (n + (j : ℕ)) := by
  rw [linRecSeq, dite_eq_right (by omega : ¬ n + k < k)]; congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [show n + k - k + (j : ℕ) = n + (j : ℕ) by omega]

private lemma aeval_companionMatrix_rhoPoly (hk : 1 ≤ k) {M : LinearMultistep k}
    (hnorm : M.IsNormalized) : aeval M.companionMatrix M.rhoPoly = 0 := by
  ext r s
  have hrec : ∀ u m, ∑ j : Fin (k + 1), M.alpha j • linRecSeq M u (m + (j : ℕ)) = 0 := by
    intro u m; rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, isNormalized_iff.mp hnorm, smul_eq_mul, one_mul,
      linRecSeq_add, add_neg_cancel]
  have hpow : ∀ u m, ((M.companionMatrix ^ m).mulVec u) r = linRecSeq M u (m + (r : ℕ)) := by
    intro u m
    have hw := congr_fun (companion_sliding_window hk hnorm (hrec u) m) r
    rw [show (fun i : Fin k ↦ linRecSeq M u (i : ℕ)) = u from
      funext fun i ↦ linRecSeq_lt M u i.isLt] at hw
    simpa [matrixSpaceAction, Matrix.mulVec, dotProduct] using hw
  have hcol : ∀ u : Fin k → ℝ, ((aeval M.companionMatrix M.rhoPoly).mulVec u) r = 0 := by
    intro u; simp only [rhoPoly_def, map_sum, map_mul, aeval_C, map_pow, aeval_X]
    have hmul : ((∑ x : Fin (k + 1), algebraMap ℝ (Matrix (Fin k) (Fin k) ℝ) (M.alpha x) *
        M.companionMatrix ^ (x : ℕ)).mulVec u) r =
        ∑ x : Fin (k + 1), M.alpha x * ((M.companionMatrix ^ (x : ℕ)).mulVec u) r := by
      induction (Finset.univ : Finset (Fin (k + 1))) using Finset.induction_on with
      | empty => simp
      | insert _ _ ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, Pi.add_apply, ih]
        simp [Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec]
    rw [hmul, show (∑ x : Fin (k + 1), M.alpha x * ((M.companionMatrix ^ (x : ℕ)).mulVec u) r) =
      ∑ j : Fin (k + 1), M.alpha j • linRecSeq M u ((r : ℕ) + (j : ℕ)) from
        Finset.sum_congr rfl fun j _ ↦ by rw [hpow u (j : ℕ), add_comm]; rfl]
    exact hrec u (r : ℕ)
  simpa [Matrix.mulVec_single_one] using hcol (Pi.single s 1)

private lemma matrixInfNorm_finset_sum_smul_le {ι : Type*} (S : Finset ι) (c : ι → ℝ)
    (F : ι → Matrix (Fin k) (Fin k) ℝ) :
    matrixInfNorm (∑ i ∈ S, c i • F i) ≤ ∑ i ∈ S, |c i| * matrixInfNorm (F i) := by
  rw [matrixInfNorm_le_iff (Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (abs_nonneg _) (matrixInfNorm_nonneg _))]; intro r
  calc ∑ s : Fin k, |(∑ i ∈ S, c i • F i) r s|
      ≤ ∑ s : Fin k, ∑ i ∈ S, |c i| * |F i r s| := Finset.sum_le_sum fun s _ ↦ by
        rw [Matrix.sum_apply]; exact (Finset.abs_sum_le_sum_abs _ _).trans_eq
          (Finset.sum_congr rfl fun _ _ ↦ by simp [abs_mul])
    _ = ∑ i ∈ S, |c i| * ∑ s : Fin k, |F i r s| := by
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ i ∈ S, |c i| * matrixInfNorm (F i) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (row_sum_le_matrixInfNorm (F i) r) (abs_nonneg _)

private lemma aeval_rhoPoly_geom_rec (M : LinearMultistep k) {ζ : ℂ}
    (hζ0 : aeval ζ M.rhoPoly = 0) (m : ℕ) :
    ∑ j : Fin (k + 1), (M.alpha j : ℂ) * ζ ^ (m + (j : ℕ)) = 0 := by
  have h1 : (∑ j : Fin (k + 1), (M.alpha j : ℂ) * ζ ^ (m + (j : ℕ))) =
      ζ ^ m * aeval ζ M.rhoPoly := by
    simp only [rhoPoly_def, map_sum, map_mul, aeval_C, Complex.real_smul,
      Algebra.algebraMap_eq_smul_one, mul_one, map_pow, aeval_X, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring
  rw [h1, hζ0, mul_zero]

private lemma aeval_rhoPoly_arith_geom_rec (M : LinearMultistep k) {ζ : ℂ}
    (hζ0 : aeval ζ M.rhoPoly = 0) (hderiv0 : aeval ζ M.rhoPoly.derivative = 0) (m : ℕ) :
    ∑ j : Fin (k + 1), (M.alpha j : ℂ) *
      (((m + (j : ℕ) : ℕ) : ℂ) * ζ ^ (m + (j : ℕ))) = 0 := by
  have hderiv_eval : ζ * aeval ζ M.rhoPoly.derivative =
      ∑ j : Fin (k + 1), (M.alpha j : ℂ) * (j : ℂ) * ζ ^ (j : ℕ) := by
    rw [rhoPoly_def, derivative_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | hjpos
    · simp [hj0]
    · rw [derivative_C_mul_X_pow]; simp only [map_mul, aeval_C, Complex.real_smul,
        Algebra.algebraMap_eq_smul_one, mul_one, map_pow, aeval_X]
      rw [show ζ * ((M.alpha j : ℂ) * (((j : ℕ) : ℝ) : ℂ) * ζ ^ ((j : ℕ) - 1)) =
            (M.alpha j : ℂ) * (j : ℂ) * (ζ * ζ ^ ((j : ℕ) - 1)) by push_cast; ring,
        ← pow_succ', Nat.sub_add_cancel (Nat.succ_le_of_lt hjpos)]
  rw [show (∑ j : Fin (k + 1),
        (M.alpha j : ℂ) * (((m + (j : ℕ) : ℕ) : ℂ) * ζ ^ (m + (j : ℕ)))) =
      (m : ℂ) * ζ ^ m * aeval ζ M.rhoPoly + ζ ^ m * (ζ * aeval ζ M.rhoPoly.derivative) by
    rw [show aeval ζ M.rhoPoly = ∑ j, (M.alpha j : ℂ) * ζ ^ (j : ℕ) by
          simp [rhoPoly_def, Complex.real_smul, Algebra.algebraMap_eq_smul_one],
        hderiv_eval, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; push_cast; ring, hζ0, hderiv0]; ring

private lemma complex_root_cond_mod_bounded :
    ∀ (d : ℕ) (P : ℂ[X]), P.Monic → P.natDegree = d →
      SatisfiesDahlquistRootCondition P →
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
    obtain ⟨MT, hMT0, hMT⟩ := complex_root_cond_mod_bounded d Q hQmon hQdeg fun ξ hξ0 ↦ by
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

/-- Dahlquist's root-condition characterization of zero-stability: for a normalized $k$-step
linear multistep method ($k \ge 1$, $\alpha_k = 1$), $\mathcal{M}$ is zero-stable if and only if
$\rho$ satisfies the Dahlquist root condition over $\mathbb{C}$. -/
theorem isZeroStable_iff_satisfiesDahlquistRootCondition {M : LinearMultistep k}
    (hk : 1 ≤ k) (hnorm : M.IsNormalized) :
    M.IsZeroStable ↔ SatisfiesDahlquistRootCondition M.rhoPoly := by
  constructor
  · rintro ⟨K, _, hK⟩ ζ hζ0
    have hseq_bd : ∀ (y : ℕ → ℂ),
        (∀ m, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * y (m + (j : ℕ)) = 0) →
        ∀ n, ‖y n‖ ≤ K * ‖fun r : Fin k ↦ y (r : ℕ)‖ := fun y hrec n ↦ by
      have hw := companion_sliding_window hk hnorm (y := y)
        (fun m ↦ by simpa [Complex.real_smul] using hrec m) n
      calc ‖y n‖ = ‖(fun r : Fin k ↦ y (n + (r : ℕ))) (⟨0, hk⟩ : Fin k)‖ := by simp
        _ ≤ ‖matrixSpaceAction (M.companionMatrix ^ n) (fun r ↦ y (r : ℕ))‖ := by
            rw [hw]; exact norm_le_pi_norm (fun r : Fin k ↦ y (n + (r : ℕ))) ⟨0, hk⟩
        _ ≤ K * ‖fun r : Fin k ↦ y (r : ℕ)‖ := (norm_matrixSpaceAction_le _ _).trans
            (mul_le_mul_of_nonneg_right (hK n) (norm_nonneg _))
    refine ⟨by
      by_contra! hgt
      have hb := hseq_bd (fun m ↦ ζ ^ m) (aeval_rhoPoly_geom_rec M hζ0)
      obtain ⟨n, hn⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hgt).eventually_gt_atTop
        (K * ‖fun r : Fin k ↦ ζ ^ (r : ℕ)‖)).exists
      exact not_le_of_gt hn ((norm_pow ζ n).symm.trans_le (hb n)), fun hζ1 hderiv0 ↦ ?_⟩
    have hb := hseq_bd (fun m ↦ (m : ℂ) * ζ ^ m) (aeval_rhoPoly_arith_geom_rec M hζ0 hderiv0)
    obtain ⟨n, hn⟩ :=
      exists_nat_gt (K * ‖fun r : Fin k ↦ ((r : ℕ) : ℂ) * ζ ^ (r : ℕ)‖)
    exact not_le_of_gt hn (by simpa [norm_pow, hζ1] using hb n)
  · intro hroot
    let Pℂ : ℂ[X] := M.rhoPoly.map (algebraMap ℝ ℂ)
    have hPmon : Pℂ.Monic := hnorm.monic_rhoPoly.map (algebraMap ℝ ℂ)
    have hPdeg : Pℂ.natDegree = k := by
      rw [hnorm.monic_rhoPoly.natDegree_map (algebraMap ℝ ℂ), hnorm.natDegree_rhoPoly]
    obtain ⟨M_rem, _, hMrem⟩ :=
      complex_root_cond_mod_bounded k Pℂ hPmon hPdeg fun ζ hζ0 ↦ by
        obtain ⟨hle, hunit⟩ := hroot ζ
          (by simpa [Pℂ, coe_aeval_eq_eval, aeval_def, eval_map] using hζ0)
        refine ⟨hle, fun h1 hd0 ↦ hunit h1 ?_⟩
        rw [coe_aeval_eq_eval, derivative_map M.rhoPoly (algebraMap ℝ ℂ)] at hd0
        simpa [aeval_def, eval_map] using hd0
    have hrem_real : ∀ (n j : ℕ), |(X ^ n %ₘ M.rhoPoly).coeff j| ≤ M_rem := fun n j ↦ by
      have hmap : ((X ^ n %ₘ M.rhoPoly).map (algebraMap ℝ ℂ)) = X ^ n %ₘ Pℂ := by
        rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hnorm.monic_rhoPoly,
          Polynomial.map_pow, Polynomial.map_X]
      have hc := hMrem n j; rw [← hmap, coeff_map] at hc
      simpa [Algebra.algebraMap_eq_smul_one, Complex.real_smul, Complex.norm_real] using hc
    let K_bound : ℝ :=
      max 1 (∑ j ∈ Finset.range k, M_rem * matrixInfNorm (M.companionMatrix ^ j))
    refine ⟨K_bound, le_max_left _ _, fun n ↦ ?_⟩
    let Rn : ℝ[X] := X ^ n %ₘ M.rhoPoly
    have hrho_ne1 : M.rhoPoly ≠ 1 := fun h1 ↦ by
      have hd := hnorm.natDegree_rhoPoly; rw [h1, natDegree_one] at hd; omega
    have hnat : Rn.natDegree < k :=
      hnorm.natDegree_rhoPoly ▸ natDegree_modByMonic_lt (X ^ n) hnorm.monic_rhoPoly hrho_ne1
    have hRn_sum : Rn = ∑ j ∈ Finset.range k, C (Rn.coeff j) * X ^ j := by
      simpa [C_mul_X_pow_eq_monomial] using as_sum_range' Rn k hnat
    have hpow_eq : M.companionMatrix ^ n =
        ∑ j ∈ Finset.range k, Rn.coeff j • M.companionMatrix ^ j := by
      have haev := aeval_modByMonic_eq_self_of_root (p := (X ^ n : ℝ[X]))
        (aeval_companionMatrix_rhoPoly hk hnorm)
      simp only [map_pow, aeval_X] at haev
      rw [← haev]; change aeval M.companionMatrix Rn = _
      conv_lhs => rw [hRn_sum]
      rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by simp [Algebra.algebraMap_eq_smul_one]
    rw [hpow_eq]
    exact (matrixInfNorm_finset_sum_smul_le _ _ _).trans <|
      (Finset.sum_le_sum fun j _ ↦
        mul_le_mul_of_nonneg_right (hrem_real n j) (matrixInfNorm_nonneg _)).trans
        (le_max_right _ _)

end DahlquistZeroStability

section DahlquistConvergence
variable {k : ℕ}

/-- Banach contraction implicit step solvability: for a normalized $k$-step method ($\alpha_k = 1$),
$L$-Lipschitz $f : E \to E$, $|h|\,|\beta_k|\,L < 1$, and starting history $y_{\mathrm{hist}}$,
there exists a unique $y_k \in E$ solving the multistep step equation. -/
theorem existsUnique_step_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {M : LinearMultistep k} (hnorm : M.IsNormalized) {f : E → E} {L : NNReal}
    (hf : LipschitzWith L f) {h : ℝ} (hstep : |h| * |M.beta (Fin.last k)| * (L : ℝ) < 1)
    (yHist : Fin k → E) :
    ∃! yk : E, M.alpha (Fin.last k) • yk + ∑ j : Fin k, M.alpha (Fin.castSucc j) • yHist j =
      (h * M.beta (Fin.last k)) • f yk +
        ∑ j : Fin k, (h * M.beta (Fin.castSucc j)) • f (yHist j) := by
  let w : E := (∑ j : Fin k, (h * M.beta (Fin.castSucc j)) • f (yHist j)) -
    ∑ j : Fin k, M.alpha (Fin.castSucc j) • yHist j
  let θ : NNReal := ⟨|h| * |M.beta (Fin.last k)| * (L : ℝ), by positivity⟩
  let G : E → E := fun z ↦ w + (h * M.beta (Fin.last k)) • f z
  have hcontr : ContractingWith θ G := by
    refine ⟨by exact_mod_cast hstep, lipschitzWith_iff_dist_le_mul.mpr fun z1 z2 ↦ ?_⟩
    simp only [G, dist_eq_norm, add_sub_add_left_eq_sub, ← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_mul]
    have hfz : ‖f z1 - f z2‖ ≤ (L : ℝ) * ‖z1 - z2‖ := by
      simpa [dist_eq_norm] using hf.dist_le_mul z1 z2
    calc |h| * |M.beta (Fin.last k)| * ‖f z1 - f z2‖
        ≤ |h| * |M.beta (Fin.last k)| * ((L : ℝ) * ‖z1 - z2‖) :=
          mul_le_mul_of_nonneg_left hfz (by positivity)
      _ = (θ : ℝ) * ‖z1 - z2‖ := by
          change _ = (|h| * |M.beta (Fin.last k)| * (L : ℝ)) * _; ring
  have heq_iff (z : E) :
      (M.alpha (Fin.last k) • z + ∑ j : Fin k, M.alpha (Fin.castSucc j) • yHist j =
        (h * M.beta (Fin.last k)) • f z +
          ∑ j : Fin k, (h * M.beta (Fin.castSucc j)) • f (yHist j)) ↔ G z = z := by
    rw [isNormalized_iff.mp hnorm, one_smul]; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · dsimp [G, w]; rw [sub_add_eq_add_sub, add_comm _ ((h * M.beta _) • f z), ← hz]; abel
    · calc z + ∑ j : Fin k, M.alpha (Fin.castSucc j) • yHist j
          = G z + ∑ j : Fin k, M.alpha (Fin.castSucc j) • yHist j := by rw [hz]
        _ = _ := by dsimp [G, w]; abel
  exact ⟨hcontr.fixedPoint G, (heq_iff _).mpr hcontr.fixedPoint_isFixedPt,
    fun z hz ↦ hcontr.fixedPoint_unique ((heq_iff z).mp hz)⟩

private lemma discrete_gronwall_envelope {a : ℕ → ℝ} {h Λ D : ℝ} {p N : ℕ}
    (hh : 0 < h) (hΛ0 : 0 ≤ Λ) (hD0 : 0 ≤ D) (ha0 : 0 ≤ a 0)
    (hstep : ∀ n < N, a (n + 1) ≤ (1 + h * Λ) * a n + D * h ^ (p + 1)) :
    ∀ n ≤ N, a n ≤
      Real.exp (Λ * (n : ℝ) * h) * a 0 + D * h ^ p * gronwallEnvelope Λ ((n : ℝ) * h) := by
  have hgeom : ∀ n ≤ N, a n ≤ (1 + h * Λ) ^ n * a 0 +
      D * h ^ (p + 1) * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := by
    intro n hn; induction n with
    | zero => simp
    | succ m ih =>
      have h1h0 : 0 ≤ 1 + h * Λ := by positivity
      have hmul := mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hn)) h1h0
      have hst := hstep m (Nat.lt_of_succ_le hn)
      calc a (m + 1) ≤ (1 + h * Λ) * ((1 + h * Λ) ^ m * a 0 +
              D * h ^ (p + 1) * ∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) +
                D * h ^ (p + 1) := by linarith
        _ = (1 + h * Λ) ^ (m + 1) * a 0 + D * h ^ (p + 1) *
              ((1 + h * Λ) * (∑ j ∈ Finset.range m, (1 + h * Λ) ^ j) + 1) := by
            rw [pow_succ']; ring
        _ = _ := by
          rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]; congr 1
          exact congrArg ((D * h ^ (p + 1)) * ·)
            (congrArg (· + 1) (Finset.sum_congr rfl fun j _ ↦ (pow_succ' _ j).symm))
  intro n hn
  have hpow : (1 + h * Λ) ^ n ≤ Real.exp (Λ * (n : ℝ) * h) := by
    calc (1 + h * Λ) ^ n ≤ (Real.exp (h * Λ)) ^ n :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (h * Λ)]) n
      _ = Real.exp ((n : ℝ) * (h * Λ)) := (Real.exp_natCast_mul _ _).symm
      _ = Real.exp (Λ * (n : ℝ) * h) := by ring_nf
  have hpsi : h ^ (p + 1) * (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) ≤
      h ^ p * gronwallEnvelope Λ ((n : ℝ) * h) := by
    by_cases hΛ : Λ = 0
    · simp [hΛ, pow_succ]; ring_nf; exact le_rfl
    · have hΛ_pos : 0 < Λ := lt_of_le_of_ne hΛ0 (Ne.symm hΛ)
      have hs :
          (∑ j ∈ Finset.range n, (1 + h * Λ) ^ j) = ((1 + h * Λ) ^ n - 1) / (h * Λ) := by
        rw [eq_div_iff (by positivity : h * Λ ≠ 0)]
        simpa [add_sub_cancel_left] using geom_sum_mul (1 + h * Λ) n
      rw [hs, gronwallEnvelope_of_ne_zero hΛ, pow_succ,
          show h ^ p * h * (((1 + h * Λ) ^ n - 1) / (h * Λ)) =
            h ^ p * (((1 + h * Λ) ^ n - 1) / Λ) by field_simp [hh.ne', hΛ], ← mul_assoc Λ]
      exact mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (sub_le_sub_right hpow 1) hΛ0) (by positivity)
  calc a n ≤ (1 + h * Λ) ^ n * a 0 +
          D * h ^ (p + 1) * ∑ j ∈ Finset.range n, (1 + h * Λ) ^ j := hgeom n hn
    _ ≤ Real.exp (Λ * (n : ℝ) * h) * a 0 + D * (h ^ p * gronwallEnvelope Λ ((n : ℝ) * h)) :=
        add_le_add (mul_le_mul_of_nonneg_right hpow ha0)
          (by rw [mul_assoc D]; exact mul_le_mul_of_nonneg_left hpsi hD0)
    _ = _ := by ring

/-- Global $O(h^p)$ error estimate from zero-stability ($\|C_\rho^m\|_\infty \le K$, $K \ge 1$) and
local consistency defect $C_{\mathrm{loc}} h^{p+1}$ when $K h |\beta_k| L \le \frac{1}{2}$. -/
theorem global_error_bound_of_isZeroStable
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : LinearMultistep k} (hk : 1 ≤ k) (hnorm : M.IsNormalized)
    {K : ℝ} (hK1 : 1 ≤ K) (hK : ∀ m : ℕ, matrixInfNorm (M.companionMatrix ^ m) ≤ K)
    {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {y : ℝ → E} {ySeq : ℕ → E} {h C_loc : ℝ} {p N : ℕ}
    (hh : 0 < h) (hstep : K * h * |M.beta (Fin.last k)| * (L : ℝ) ≤ 1 / 2) (hCloc : 0 ≤ C_loc)
    (hsol : ∀ n < N, ∑ j : Fin (k + 1), M.alpha j • ySeq (n + (j : ℕ)) =
      ∑ j : Fin (k + 1), (h * M.beta j) • f (ySeq (n + (j : ℕ))))
    (hdef : ∀ n < N,
      ‖M.multistepDefect y (f ∘ y) ((n : ℝ) * h) h‖ ≤ C_loc * h ^ (p + 1)) :
    let B : ℝ := ∑ j : Fin k, |M.beta (Fin.castSucc j)|
    let Λ_star : ℝ := 2 * K * (B + |M.beta (Fin.last k)|) * (L : ℝ)
    ∀ n ≤ N, ∀ r : Fin k,
      ‖ySeq (n + (r : ℕ)) - y (((n + (r : ℕ) : ℕ) : ℝ) * h)‖ ≤
        K * Real.exp (Λ_star * (n : ℝ) * h) *
            ‖fun j : Fin k ↦ ySeq (j : ℕ) - y ((j : ℝ) * h)‖ +
          2 * K * C_loc * h ^ p * gronwallEnvelope Λ_star ((n : ℝ) * h) := by
  intro B Λ_star
  have hK0 : 0 ≤ K := by linarith
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hΛ0 : 0 ≤ Λ_star := by dsimp [Λ_star]; positivity
  let adaptNorm (U : Fin k → E) : ℝ :=
    sSup (Set.range fun m : ℕ ↦ ‖matrixSpaceAction (M.companionMatrix ^ m) U‖)
  have hadapt_bdd (U : Fin k → E) :
      BddAbove (Set.range fun m : ℕ ↦ ‖matrixSpaceAction (M.companionMatrix ^ m) U‖) :=
    ⟨K * ‖U‖, fun _ ⟨m, hm⟩ ↦ hm ▸ (norm_matrixSpaceAction_le _ U).trans
      (mul_le_mul_of_nonneg_right (hK m) (norm_nonneg U))⟩
  have hadapt_ge (U : Fin k → E) : ‖U‖ ≤ adaptNorm U :=
    le_csSup (hadapt_bdd U) ⟨0, congr_arg norm (by rw [pow_zero, matrixSpaceAction_one])⟩
  have hadapt_le (U : Fin k → E) : adaptNorm U ≤ K * ‖U‖ :=
    csSup_le (Set.range_nonempty _) fun _ ⟨m, hm⟩ ↦
      hm ▸ (norm_matrixSpaceAction_le _ U).trans
        (mul_le_mul_of_nonneg_right (hK m) (norm_nonneg U))
  have hadapt_step (U V : Fin k → E) :
      adaptNorm (matrixSpaceAction M.companionMatrix U + V) ≤ adaptNorm U + K * ‖V‖ :=
    (csSup_le (Set.range_nonempty _) fun _ ⟨m, hm⟩ ↦ by
      have hadd : matrixSpaceAction (M.companionMatrix ^ m)
          (matrixSpaceAction M.companionMatrix U + V) =
          matrixSpaceAction (M.companionMatrix ^ (m + 1)) U +
            matrixSpaceAction (M.companionMatrix ^ m) V := by
        rw [pow_succ, matrixSpaceAction_mul]; ext r
        simp [matrixSpaceAction, smul_add, Finset.sum_add_distrib]
      rw [← hm]; dsimp only; rw [hadd]
      exact (norm_add_le _ _).trans (add_le_add (le_csSup (hadapt_bdd U) ⟨m + 1, rfl⟩)
        (le_csSup (hadapt_bdd V) ⟨m, rfl⟩))).trans (add_le_add le_rfl (hadapt_le V))
  let e : ℕ → E := fun m ↦ ySeq m - y ((m : ℝ) * h)
  let U : ℕ → Fin k → E := fun n r ↦ e (n + (r : ℕ))
  have hstep_ineq : ∀ n < N, adaptNorm (U (n + 1)) ≤
      (1 + h * Λ_star) * adaptNorm (U n) + (2 * K * C_loc) * h ^ (p + 1) := by
    intro n hn
    let Δf : ℕ → E := fun m ↦ f (ySeq m) - f (y ((m : ℝ) * h))
    have hΔf : ∀ m, ‖Δf m‖ ≤ (L : ℝ) * ‖e m‖ := fun m ↦ by
      simpa [Δf, e, dist_eq_norm] using hf.dist_le_mul (ySeq m) (y ((m : ℝ) * h))
    let wn : E := (∑ j : Fin (k + 1), (h * M.beta j) • Δf (n + (j : ℕ))) -
      M.multistepDefect y (f ∘ y) ((n : ℝ) * h) h
    have he_rec :
        e (n + k) + ∑ j : Fin k, M.alpha (Fin.castSucc j) • e (n + (j : ℕ)) = wn := by
      have hsum_e : ∑ j : Fin (k + 1), M.alpha j • e (n + (j : ℕ)) = wn := by
        dsimp [wn, e, Δf]
        simp only [show ∀ j : Fin (k + 1),
          (n : ℝ) * h + (j : ℝ) * h = ((n + (j : ℕ) : ℕ) : ℝ) * h
          from fun _ ↦ by push_cast; ring, smul_sub, Finset.sum_sub_distrib, hsol n hn]; abel
      rw [Fin.sum_univ_castSucc] at hsum_e
      simpa [Fin.val_castSucc, Fin.val_last, isNormalized_iff.mp hnorm, add_comm] using hsum_e
    let Wvec : Fin k → E := fun r ↦ if (r : ℕ) + 1 < k then 0 else wn
    have hU_step : U (n + 1) = matrixSpaceAction M.companionMatrix (U n) + Wvec := by
      rw [companion_step_inhomog M (U n) wn]; ext r; by_cases hr : (r : ℕ) + 1 < k
      · simp only [dite_eq_left hr, U]; congr 1; omega
      · simp only [dite_eq_right hr, U, show n + 1 + (r : ℕ) = n + k by omega, ← he_rec]; abel
    have hW_norm : ‖Wvec‖ ≤ ‖wn‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg wn)]; intro r; dsimp [Wvec]; split_ifs <;> simp
    have hwn_norm : ‖wn‖ ≤ h * B * (L : ℝ) * adaptNorm (U n) +
        h * |M.beta (Fin.last k)| * (L : ℝ) * adaptNorm (U (n + 1)) + C_loc * h ^ (p + 1) := by
      have h1 := norm_sub_le (∑ j : Fin (k + 1), (h * M.beta j) • Δf (n + (j : ℕ)))
        (M.multistepDefect y (f ∘ y) ((n : ℝ) * h) h)
      have hs_le : ‖∑ j : Fin (k + 1), (h * M.beta j) • Δf (n + (j : ℕ))‖ ≤
          ∑ j : Fin (k + 1), (h * |M.beta j|) * ((L : ℝ) * ‖e (n + (j : ℕ))‖) :=
        (norm_sum_le _ _).trans <| Finset.sum_le_sum fun j _ ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hh]
          exact mul_le_mul_of_nonneg_left (hΔf _) (by positivity)
      have hs_split :
          ∑ j : Fin (k + 1), (h * |M.beta j|) * ((L : ℝ) * ‖e (n + (j : ℕ))‖) =
            (∑ j : Fin k,
              (h * |M.beta (Fin.castSucc j)|) * ((L : ℝ) * ‖e (n + (j : ℕ))‖)) +
              (h * |M.beta (Fin.last k)|) * ((L : ℝ) * ‖e (n + k)‖) := by
        rw [Fin.sum_univ_castSucc]; simp [Fin.val_castSucc, Fin.val_last]
      rw [hs_split] at hs_le
      have h_init :
          ∑ j : Fin k, (h * |M.beta (Fin.castSucc j)|) * ((L : ℝ) * ‖e (n + (j : ℕ))‖) ≤
            h * B * (L : ℝ) * adaptNorm (U n) := by
        refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left ((norm_le_pi_norm (U n) j).trans (hadapt_ge (U n)))
            (NNReal.coe_nonneg L)) (by positivity)).trans_eq ?_
        dsimp [B]; rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      have hek_le : ‖e (n + k)‖ ≤ adaptNorm (U (n + 1)) := by
        have hr : e (n + k) = U (n + 1) ⟨k - 1, by omega⟩ := by dsimp [U]; congr 1; omega
        exact hr ▸ (norm_le_pi_norm (U (n + 1)) _).trans (hadapt_ge (U (n + 1)))
      have h_last : (h * |M.beta (Fin.last k)|) * ((L : ℝ) * ‖e (n + k)‖) ≤
          h * |M.beta (Fin.last k)| * (L : ℝ) * adaptNorm (U (n + 1)) :=
        (by gcongr : _ ≤
          (h * |M.beta (Fin.last k)|) * ((L : ℝ) * adaptNorm (U (n + 1)))).trans_eq (by ring)
      change ‖(∑ j : Fin (k + 1), (h * M.beta j) • Δf (n + (j : ℕ))) -
        M.multistepDefect y (f ∘ y) ((n : ℝ) * h) h‖ ≤ _
      linarith [hdef n hn]
    have hraw : adaptNorm (U (n + 1)) ≤ adaptNorm (U n) +
        K * (h * B * (L : ℝ) * adaptNorm (U n) +
          h * |M.beta (Fin.last k)| * (L : ℝ) * adaptNorm (U (n + 1)) + C_loc * h ^ (p + 1)) :=
      (hU_step ▸ hadapt_step (U n) Wvec).trans <|
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (hW_norm.trans hwn_norm) hK0)
    have h1m_pos : 0 < 1 - K * h * |M.beta (Fin.last k)| * (L : ℝ) := by linarith
    have hadapt_Un0 : 0 ≤ adaptNorm (U n) := le_trans (norm_nonneg _) (hadapt_ge (U n))
    have hfactor : (1 + K * h * B * (L : ℝ)) ≤
        (1 - K * h * |M.beta (Fin.last k)| * (L : ℝ)) * (1 + h * Λ_star) := by
      let α_s := K * h * |M.beta (Fin.last k)| * (L : ℝ); let β_s := K * h * B * (L : ℝ)
      have hα0 : 0 ≤ α_s := by dsimp [α_s]; positivity
      have hβ0 : 0 ≤ β_s := by dsimp [β_s]; positivity
      change 1 + β_s ≤ (1 - α_s) * (1 + h * Λ_star)
      rw [show h * Λ_star = 2 * (β_s + α_s) by dsimp [Λ_star, α_s, β_s]; ring]
      nlinarith [hstep]
    have hterm1 := mul_le_mul_of_nonneg_right hfactor hadapt_Un0
    have hc0 : 0 ≤ K * C_loc * h ^ (p + 1) := by positivity
    exact le_of_mul_le_mul_left (a := 1 - K * h * |M.beta (Fin.last k)| * (L : ℝ))
      (by nlinarith) h1m_pos
  intro n hn r
  have hg := discrete_gronwall_envelope (a := fun m ↦ adaptNorm (U m)) hh hΛ0 (by positivity)
    (le_trans (norm_nonneg _) (hadapt_ge (U 0))) hstep_ineq n hn
  refine ((norm_le_pi_norm (U n) r).trans (hadapt_ge (U n))).trans (hg.trans ?_)
  rw [show U 0 = fun j : Fin k ↦ ySeq (j : ℕ) - y ((j : ℝ) * h) from
    funext fun j ↦ by simp [U, e]]
  linarith [mul_le_mul_of_nonneg_left
    (hadapt_le (fun j : Fin k ↦ ySeq (j : ℕ) - y ((j : ℝ) * h)))
    (Real.exp_nonneg (Λ_star * (n : ℝ) * h))]

/-- Convergence of a $k$-step method on constant scalar ODEs $y' = \mu$ ($\mu \in \mathbb{C}$) on
$[0, 1]$ with step size $h_N = 1 / N$. -/
def IsConvergentOnConstantComplexODEs (M : LinearMultistep k) : Prop :=
  ∀ (y0 μ : ℂ) (yGrid : ℕ → ℕ → ℂ),
    (∀ N ≥ max k 1, ∀ n : ℕ,
      ∑ j : Fin (k + 1), (M.alpha j : ℂ) * yGrid N (n + (j : ℕ)) =
        (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.beta j : ℂ) * μ) →
    Filter.Tendsto (fun N : ℕ ↦
      ‖fun j : Fin k ↦ yGrid N (j : ℕ) - (y0 + μ * ((j : ℂ) / (N : ℂ)))‖)
      Filter.atTop (nhds 0) →
    Filter.Tendsto (fun N : ℕ ↦ yGrid N N) Filter.atTop (nhds (y0 + μ))

/-- Definitional equality unfolding `IsConvergentOnConstantComplexODEs`. -/
lemma isConvergentOnConstantComplexODEs_def (M : LinearMultistep k) :
    M.IsConvergentOnConstantComplexODEs = (∀ (y0 μ : ℂ) (yGrid : ℕ → ℕ → ℂ),
      (∀ N ≥ max k 1, ∀ n, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * yGrid N (n + (j : ℕ)) =
        (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.beta j : ℂ) * μ) →
      Filter.Tendsto
        (fun N : ℕ ↦ ‖fun j : Fin k ↦ yGrid N (j : ℕ) - (y0 + μ * ((j : ℂ) / N))‖)
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun N : ℕ ↦ yGrid N N) Filter.atTop (nhds (y0 + μ))) := rfl

/-- Characterization of `IsConvergentOnConstantComplexODEs` via convergence on constant complex
scalar ODEs. -/
@[simp, grind =] lemma isConvergentOnConstantComplexODEs_iff {M : LinearMultistep k} :
    M.IsConvergentOnConstantComplexODEs ↔ ∀ (y0 μ : ℂ) (yGrid : ℕ → ℕ → ℂ),
      (∀ N ≥ max k 1, ∀ n, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * yGrid N (n + (j : ℕ)) =
        (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.beta j : ℂ) * μ) →
      Filter.Tendsto
        (fun N : ℕ ↦ ‖fun j : Fin k ↦ yGrid N (j : ℕ) - (y0 + μ * ((j : ℂ) / N))‖)
        Filter.atTop (nhds 0) →
      Filter.Tendsto (fun N : ℕ ↦ yGrid N N) Filter.atTop (nhds (y0 + μ)) := Iff.rfl

private lemma rhoPoly_deriv_eval_one (M : LinearMultistep k) :
    M.rhoPoly.derivative.eval 1 = ∑ j : Fin (k + 1), M.alpha j * (j : ℝ) := by
  simp only [rhoPoly_def, derivative_sum, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases Nat.eq_zero_or_pos (j : ℕ) with hj0 | _
  · simp [hj0]
  · rw [derivative_C_mul_X_pow]; simp

private lemma tendsto_scaled_homog_ode {M : LinearMultistep k}
    (hconv : M.IsConvergentOnConstantComplexODEs) (u : ℕ → ℂ)
    (hrec : ∀ n : ℕ, ∑ j : Fin (k + 1), (M.alpha j : ℂ) * u (n + (j : ℕ)) = 0) :
    Filter.Tendsto (fun N : ℕ ↦ (1 / (N : ℝ)) * ‖u N‖) Filter.atTop (nhds 0) := by
  let yGrid : ℕ → ℕ → ℂ := fun N m ↦ if N = 0 then 0 else (1 / (N : ℂ)) * u m
  have hrec_g : ∀ N ≥ max k 1, ∀ n : ℕ,
      ∑ j : Fin (k + 1), (M.alpha j : ℂ) * yGrid N (n + (j : ℕ)) =
        (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.beta j : ℂ) * (0 : ℂ) := fun N hN n ↦ by
    simp only [yGrid, ite_eq_right (by omega : N ≠ 0), mul_zero, Finset.sum_const_zero]
    calc ∑ j : Fin (k + 1), (M.alpha j : ℂ) * ((1 / (N : ℂ)) * u (n + (j : ℕ)))
        = (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.alpha j : ℂ) * u (n + (j : ℕ)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      _ = 0 := by rw [hrec n, mul_zero]
  have hstart : Filter.Tendsto (fun N : ℕ ↦
      ‖fun j : Fin k ↦ yGrid N (j : ℕ) - (0 + 0 * ((j : ℂ) / (N : ℂ)))‖)
      Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      (by simpa [mul_zero] using
        tendsto_one_div_atTop_nhds_zero_nat.mul_const ‖fun j : Fin k ↦ u (j : ℕ)‖)
    rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
    by_cases hN0 : N = 0
    · simp [yGrid, hN0]
    · simpa [yGrid, ite_eq_right hN0] using
        mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i : Fin k ↦ u (i : ℕ)) j)
          (inv_nonneg.mpr (Nat.cast_nonneg N))
  have hlim := (hconv 0 0 yGrid hrec_g hstart).norm; simp only [add_zero, norm_zero] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  simp [yGrid, ite_eq_right (by omega : N ≠ 0)]

/-- Necessity of zero-stability and consistency from convergence on constant scalar ODEs. -/
theorem isZeroStable_and_isConsistent_of_convergent {M : LinearMultistep k}
    (hk : 1 ≤ k) (hnorm : M.IsNormalized) (hconv : M.IsConvergentOnConstantComplexODEs) :
    M.IsZeroStable ∧ M.IsConsistent := by
  have hroot : SatisfiesDahlquistRootCondition M.rhoPoly := by
    intro ζ hζ0
    have hζ_le : ‖ζ‖ ≤ 1 := by
      by_contra! hgt
      have hlim := tendsto_scaled_homog_ode hconv (fun m : ℕ ↦ ζ ^ m)
        (aeval_rhoPoly_geom_rec M hζ0)
      have hbern : ∀ N : ℕ, 1 ≤ N → ‖ζ‖ - 1 ≤ (1 / (N : ℝ)) * ‖ζ ^ N‖ := by
        intro N hN
        rw [norm_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ))]
        have hpow_ge : 1 + (N : ℝ) * (‖ζ‖ - 1) ≤ ‖ζ‖ ^ N := by
          clear hN; induction N with
          | zero => simp
          | succ m ih =>
            rw [pow_succ]; have hd0 : 0 ≤ ‖ζ‖ - 1 := by linarith
            have hm0 : 0 ≤ (m : ℝ) * (‖ζ‖ - 1) ^ 2 := by positivity
            push_cast; nlinarith
        linarith
      obtain ⟨N, hNlt, hNge⟩ := ((hlim.eventually (gt_mem_nhds (sub_pos.mpr hgt))).and
        (Filter.eventually_ge_atTop 1)).exists
      exact not_le_of_gt hNlt (hbern N hNge)
    refine ⟨hζ_le, fun hζ1 hderiv0 ↦ ?_⟩
    have hlim := tendsto_scaled_homog_ode hconv (fun m : ℕ ↦ (m : ℂ) * ζ ^ m)
      (aeval_rhoPoly_arith_geom_rec M hζ0 hderiv0)
    obtain ⟨N, hNlt, hNge⟩ :=
      ((hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).and
        (Filter.eventually_ge_atTop 1)).exists
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    change (1 / (N : ℝ)) * ‖(N : ℂ) * ζ ^ N‖ < 1 / 2 at hNlt
    rw [norm_mul, Complex.norm_natCast, norm_pow, hζ1, one_pow, mul_one,
      one_div_mul_cancel hN_ne] at hNlt; linarith
  have hzs : M.IsZeroStable :=
    (isZeroStable_iff_satisfiesDahlquistRootCondition hk hnorm).mpr hroot
  have hrho1 : M.rhoPoly.eval 1 = 0 := by
    let seq1 : ℕ → ℝ := linRecSeq M (fun _ ↦ 1)
    let yGrid1 : ℕ → ℕ → ℂ := fun _ m ↦ (seq1 m : ℂ)
    have hrec1 : ∀ N ≥ max k 1, ∀ n : ℕ,
        ∑ j : Fin (k + 1), (M.alpha j : ℂ) * yGrid1 N (n + (j : ℕ)) =
          (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.beta j : ℂ) * (0 : ℂ) := fun _ _ n ↦ by
      simp only [yGrid1, mul_zero, Finset.sum_const_zero]; rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, isNormalized_iff.mp hnorm,
        Complex.ofReal_one, one_mul]
      rw [show (seq1 (n + k) : ℂ) =
          -∑ j : Fin k, (M.alpha (Fin.castSucc j) : ℂ) * (seq1 (n + (j : ℕ)) : ℂ) by
          dsimp [seq1]; rw [linRecSeq_add]; push_cast; rfl, add_neg_cancel]
    have hstart1 : Filter.Tendsto (fun N : ℕ ↦
        ‖fun j : Fin k ↦ yGrid1 N (j : ℕ) - (1 + 0 * ((j : ℂ) / (N : ℂ)))‖)
        Filter.atTop (nhds 0) := by
      convert tendsto_const_nhds (x := (0 : ℝ)) using 1; ext N
      rw [show (fun j : Fin k ↦ yGrid1 N (j : ℕ) - (1 + 0 * ((j : ℂ) / N))) = 0 from
        funext fun j ↦ by simp [yGrid1, seq1, linRecSeq_lt M (fun _ ↦ 1) j.isLt], norm_zero]
    have hlim1 := hconv 1 0 yGrid1 hrec1 hstart1; simp only [add_zero] at hlim1
    have hlim_sum : Filter.Tendsto
        (fun N : ℕ ↦ ∑ j : Fin (k + 1), (M.alpha j : ℂ) * (seq1 (N + (j : ℕ)) : ℂ))
        Filter.atTop (nhds (∑ j : Fin (k + 1), (M.alpha j : ℂ) * 1)) :=
      tendsto_finsetSum Finset.univ fun j _ ↦
        (hlim1.comp (Filter.tendsto_add_atTop_nat (j : ℕ))).const_mul (M.alpha j : ℂ)
    rw [show (fun N : ℕ ↦
          ∑ j : Fin (k + 1), (M.alpha j : ℂ) * (seq1 (N + (j : ℕ)) : ℂ)) = fun _ ↦ 0 from
        funext fun N ↦ by simpa [yGrid1] using hrec1 (max k 1) le_rfl N] at hlim_sum
    rw [← errorConstant_zero_eq_eval_one, errorConstant_zero]
    simpa using congr_arg Complex.re (tendsto_nhds_unique hlim_sum tendsto_const_nhds)
  have hderiv1_ne : M.rhoPoly.derivative.eval 1 ≠ 0 := fun hd0 ↦
    (hroot 1
      (by simpa [aeval_def, eval_map] using congr_arg (algebraMap ℝ ℂ) hrho1)).2 (by simp)
      (by simpa [aeval_def, eval_map] using congr_arg (algebraMap ℝ ℂ) hd0)
  have hsigma1 : M.rhoPoly.derivative.eval 1 = M.sigmaPoly.eval 1 := by
    let c : ℝ := M.sigmaPoly.eval 1 / M.rhoPoly.derivative.eval 1
    let yGrid2 : ℕ → ℕ → ℂ :=
      fun N m ↦ if N = 0 then 0 else (c : ℂ) * ((m : ℂ) / (N : ℂ))
    have hsum_j := M.rhoPoly_deriv_eval_one.symm
    have hsum_alpha : ∑ j : Fin (k + 1), M.alpha j = 0 := by
      rwa [← errorConstant_zero, errorConstant_zero_eq_eval_one]
    have hsum_beta : ∑ j : Fin (k + 1), M.beta j = M.sigmaPoly.eval 1 := by
      simp [sigmaPoly_def, eval_finsetSum]
    have hrec2 : ∀ N ≥ max k 1, ∀ n : ℕ,
        ∑ j : Fin (k + 1), (M.alpha j : ℂ) * yGrid2 N (n + (j : ℕ)) =
          (1 / (N : ℂ)) * ∑ j : Fin (k + 1), (M.beta j : ℂ) * (1 : ℂ) := fun N hN n ↦ by
      simp only [yGrid2, ite_eq_right (by omega : N ≠ 0), mul_one]
      have hlin_sum : ∑ j : Fin (k + 1), M.alpha j * ((n : ℝ) + (j : ℝ)) =
          M.rhoPoly.derivative.eval 1 := by
        rw [← hsum_j, ← zero_add (∑ j, M.alpha j * (j : ℝ)), ← mul_zero (n : ℝ),
          ← hsum_alpha, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      calc ∑ j : Fin (k + 1),
              (M.alpha j : ℂ) * ((c : ℂ) * (((n + (j : ℕ) : ℕ) : ℂ) / (N : ℂ)))
          = (1 / (N : ℂ)) * ((c * ∑ j, M.alpha j * ((n : ℝ) + (j : ℝ)) : ℝ) : ℂ) := by
            push_cast; rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (1 / (N : ℂ)) * ∑ j, (M.beta j : ℂ) := by
            rw [hlin_sum, div_mul_cancel₀ _ hderiv1_ne, ← hsum_beta]; push_cast; rfl
    have hstart2 : Filter.Tendsto (fun N : ℕ ↦
        ‖fun j : Fin k ↦ yGrid2 N (j : ℕ) - (0 + 1 * ((j : ℂ) / (N : ℂ)))‖)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
        (by simpa [mul_zero] using
          tendsto_one_div_atTop_nhds_zero_nat.mul_const (|c - 1| * (k : ℝ)))
      rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro j
      by_cases hN0 : N = 0
      · simp [yGrid2, hN0]
      · rw [show yGrid2 N (j : ℕ) - (0 + 1 * ((j : ℂ) / (N : ℂ))) =
            ((c - 1 : ℝ) : ℂ) * ((j : ℂ) / (N : ℂ)) by
          simp only [yGrid2, ite_eq_right hN0]; push_cast; ring,
          norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_div, Complex.norm_natCast,
          Complex.norm_natCast]
        have hj_le : (j : ℝ) ≤ (k : ℝ) := by exact_mod_cast j.isLt.le
        exact (by gcongr : |c - 1| * ((j : ℝ) / (N : ℝ)) ≤
          |c - 1| * ((k : ℝ) / (N : ℝ))).trans_eq (by ring)
    have hlim2 := hconv 0 1 yGrid2 hrec2 hstart2; simp only [zero_add] at hlim2
    have hconst_ev : (fun N : ℕ ↦ yGrid2 N N) =ᶠ[Filter.atTop] fun _ ↦ (c : ℂ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hN0 : N ≠ 0 := by omega
      simp [yGrid2, ite_eq_right hN0, div_self (Nat.cast_ne_zero.mpr hN0 : (N : ℂ) ≠ 0)]
    have hc_eq1 := (tendsto_nhds_unique (hlim2.congr' hconst_ev) tendsto_const_nhds).symm
    exact ((div_eq_one_iff_eq hderiv1_ne).mp (by simpa using congr_arg Complex.re hc_eq1)).symm
  exact ⟨hzs, isConsistent_iff.mpr ⟨hrho1, hsigma1⟩⟩

/-- Sufficiency of zero-stability and consistency for convergence on constant complex scalar ODEs
for any normalized $k$-step method ($k \ge 1$). -/
theorem isConvergentOnConstantComplexODEs_of_isZeroStable_of_isConsistent {M : LinearMultistep k}
    (hk : 1 ≤ k) (hnorm : M.IsNormalized) (hzs : M.IsZeroStable) (hcons : M.IsConsistent) :
    M.IsConvergentOnConstantComplexODEs := by
  obtain ⟨K, hK1, hK⟩ := hzs
  intro y0 μ yGrid hrec hstart
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    (by simpa [mul_zero] using hstart.const_mul K)
  filter_upwards [Filter.eventually_ge_atTop (max k 1)] with N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (le_trans (le_max_right k 1) hN)
  let h : ℝ := 1 / (N : ℝ)
  have hh : 0 < h := one_div_pos.mpr hNpos
  let y : ℝ → ℂ := fun t ↦ y0 + μ * (t : ℂ)
  have hsol : ∀ n < N, ∑ j : Fin (k + 1), M.alpha j • yGrid N (n + (j : ℕ)) =
      ∑ j : Fin (k + 1), (h * M.beta j) • (fun _ : ℂ ↦ μ) (yGrid N (n + (j : ℕ))) := fun n _ ↦ by
    simpa only [Complex.real_smul, Complex.ofReal_mul, h, one_div, Complex.ofReal_inv,
      Complex.ofReal_natCast, Finset.mul_sum, mul_assoc] using hrec N hN n
  have hdef0 : ∀ n < N, ‖M.multistepDefect y (fun _ ↦ μ) ((n : ℝ) * h) h‖ ≤ 0 * h ^ (1 + 1) := by
    intro n _
    have hC0 : ∑ j : Fin (k + 1), M.alpha j = 0 := by simpa [isConsistent_def] using hcons.1
    have hC1 : ∑ j : Fin (k + 1), (M.alpha j * (j : ℝ) - M.beta j) = 0 := by
      have h1 : M.errorConstant 1 = 0 := hcons.2
      simp only [errorConstant_succ, Nat.cast_one, div_one, pow_zero, Nat.factorial_zero] at h1
      simpa [mul_comm] using h1
    have hval : M.multistepDefect y (fun _ ↦ μ) ((n : ℝ) * h) h = 0 := by
      simp only [multistepDefect_apply, y, Complex.real_smul]
      calc ∑ j : Fin (k + 1), ((M.alpha j : ℂ) * (y0 + μ * (((n : ℝ) * h + (j : ℝ) * h : ℝ) : ℂ)) -
              ((h * M.beta j : ℝ) : ℂ) * μ)
          = ((∑ j : Fin (k + 1), M.alpha j : ℝ) : ℂ) * (y0 + μ * (((n : ℝ) * h : ℝ) : ℂ)) +
              (h : ℂ) * ((∑ j : Fin (k + 1), (M.alpha j * (j : ℝ) - M.beta j) : ℝ) : ℂ) * μ := by
            push_cast
            simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = 0 := by rw [hC0, hC1]; simp
    rw [hval]; simp
  have hbound := global_error_bound_of_isZeroStable (E := ℂ) hk hnorm hK1 hK
    (LipschitzWith.const μ) (y := y) (ySeq := yGrid N) (C_loc := 0) (p := 1) (N := N)
    hh (by simp) le_rfl hsol hdef0 N le_rfl ⟨0, hk⟩
  have hNh : ((N + 0 : ℕ) : ℝ) * h = 1 := by
    simp only [Nat.add_zero, h, one_div]; exact mul_inv_cancel₀ hNpos.ne'
  have hstart_eq : (fun j : Fin k ↦ yGrid N (j : ℕ) - y ((j : ℝ) * h)) =
      fun j : Fin k ↦ yGrid N (j : ℕ) - (y0 + μ * ((j : ℂ) / (N : ℂ))) := by
    ext j; simp only [y, h, div_eq_mul_inv]; push_cast; ring
  have h1 : y (((N + (⟨0, hk⟩ : Fin k).val : ℕ) : ℝ) * h) = y0 + μ := by
    rw [hNh]; simp [y]
  rw [h1, hstart_eq] at hbound
  simpa using hbound

/-- Dahlquist equivalence on constant complex scalar ODEs for any normalized $k$-step method
($k \ge 1$): convergence on constant complex scalar ODEs holds if and only if $\mathcal{M}$ is
both zero-stable and consistent. -/
theorem isConvergentOnConstantComplexODEs_iff_isZeroStable_and_isConsistent
    {M : LinearMultistep k} (hk : 1 ≤ k) (hnorm : M.IsNormalized) :
    M.IsConvergentOnConstantComplexODEs ↔ M.IsZeroStable ∧ M.IsConsistent :=
  ⟨isZeroStable_and_isConsistent_of_convergent hk hnorm,
    fun ⟨hzs, hcons⟩ ↦ isConvergentOnConstantComplexODEs_of_isZeroStable_of_isConsistent
      hk hnorm hzs hcons⟩

/-- Positive non-vacuity witness for `IsConvergentOnConstantComplexODEs`: the normalized $1$-step
Forward Euler method $(\alpha = (-1, 1), \beta = (1, 0))$ is zero-stable, consistent, and
convergent on constant complex scalar ODEs. -/
theorem exists_isConvergentOnConstantComplexODEs :
    ∃ M : LinearMultistep 1, M.IsNormalized ∧ M.IsConvergentOnConstantComplexODEs := by
  let M : LinearMultistep 1 := ⟨![-1, 1], ![1, 0]⟩
  have hnorm : M.IsNormalized := rfl
  have hzs : M.IsZeroStable := by
    rw [isZeroStable_iff_satisfiesDahlquistRootCondition le_rfl hnorm]
    intro ζ hζ
    have hρ : aeval ζ M.rhoPoly = ζ - 1 := by simp [M, rhoPoly_def, Fin.sum_univ_two]; ring
    rw [hρ] at hζ; rcases sub_eq_zero.mp hζ with rfl
    exact ⟨by simp, fun _ ↦ by simp [M, rhoPoly_def, Fin.sum_univ_two, derivative_add]⟩
  have hcons : M.IsConsistent := by
    rw [isConsistent_def]; simp [M, Fin.sum_univ_two, Nat.factorial]
  exact ⟨M, hnorm, isConvergentOnConstantComplexODEs_of_isZeroStable_of_isConsistent
    le_rfl hnorm hzs hcons⟩

/-- Negative separation witness for `IsConvergentOnConstantComplexODEs`: the normalized $1$-step
method $(\alpha = (-2, 1), \beta = (1, 0))$ violates consistency ($\rho(1) = -1 \ne 0$) and fails
convergence on constant complex scalar ODEs. -/
theorem exists_not_isConvergentOnConstantComplexODEs :
    ∃ M : LinearMultistep 1, M.IsNormalized ∧ ¬ M.IsConvergentOnConstantComplexODEs := by
  let M : LinearMultistep 1 := ⟨![-2, 1], ![1, 0]⟩
  have hnorm : M.IsNormalized := rfl
  refine ⟨M, hnorm, fun hconv ↦ ?_⟩
  have hC0 : M.errorConstant 0 = 0 :=
    (isZeroStable_and_isConsistent_of_convergent le_rfl hnorm hconv).2.1
  simp [M, Fin.sum_univ_two] at hC0; norm_num at hC0

end DahlquistConvergence

end LinearMultistep
