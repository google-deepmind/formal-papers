module

public import PaperLib.NumberTheory.Multiplicative.Random.Models

import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# $L^2$ Orthogonality and Second-Moment Bounds for Random Multiplicative Functions

Character and sign orthogonality $\int f(m)\overline{f(n)}\,d\mu$ for Steinhaus and Rademacher
random multiplicative functions, exact weighted $L^2$ identities for finite linear combinations
$\sum_{n \in J} a_n f(n)$, and unified second-moment upper bounds.

## Main declarations

- `RandomMultiplicative.IsSteinhausRandomMult.integral_mul_conj_eq`,
  `RandomMultiplicative.IsRademacherRandomMult.integral_mul_conj_eq`: $L^2$ orthogonality of
  values $f(m)$ and $\overline{f(n)}$.
- `RandomMultiplicative.IsSteinhausRandomMult.integral_norm_sum_mul_sq`,
  `RandomMultiplicative.IsRademacherRandomMult.integral_norm_sum_mul_sq`: exact weighted $L^2$
  identities in both models.
- `RandomMultiplicative.IsRandomMultiplicative.integral_norm_sum_mul_sq_le`,
  `RandomMultiplicative.IsRandomMultiplicative.integral_norm_sum_sq_le`: unified second-moment
  upper bounds.

## References

* William Verreault, *Almost sure upper bound for sums of random multiplicative functions and
  critical chaos*, arXiv:2608.21354 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory Set

namespace RandomMultiplicative

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℂ}

private lemma measurableSet_intUnits (s : Set ℤˣ) : MeasurableSet s :=
  ⟨Units.val '' s, MeasurableSet.of_discrete, Units.val_injective.preimage_image s⟩

private lemma factorization_le_one_of_squarefree {n : ℕ} (hn : Squarefree n) (p : ℕ) :
    n.factorization p ≤ 1 := by
  by_cases hp : p.Prime
  · by_contra hgt
    have hdvd : p ^ 2 ∣ n := (hp.pow_dvd_iff_le_factorization hn.ne_zero).mpr (by omega)
    exact hp.ne_one (Nat.isUnit_iff.mp (hn p (by simpa [sq] using hdvd)))
  · simp [Nat.factorization_eq_zero_of_not_prime n hp]

private lemma integral_seqMap_transfer {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : ℕ → α → ℂ} (hf_m : ∀ n, Measurable (f n)) (hg_m : ∀ n, Measurable (g n))
    (hmap : Measure.map (seqMap f) μ = Measure.map (seqMap g) ν) {F : (ℕ → ℂ) → ℂ}
    (hF : Continuous F) :
    (∫ ω, F (seqMap f ω) ∂μ) = ∫ z, F (seqMap g z) ∂ν := by
  calc ∫ ω, F (seqMap f ω) ∂μ
      = ∫ x, F x ∂Measure.map (seqMap f) μ :=
        (integral_map (measurable_seqMap hf_m).aemeasurable hF.aestronglyMeasurable).symm
    _ = ∫ x, F x ∂Measure.map (seqMap g) ν := by rw [hmap]
    _ = ∫ z, F (seqMap g z) ∂ν :=
        integral_map (measurable_seqMap hg_m).aemeasurable hF.aestronglyMeasurable

/-- **Steinhaus $L^2$ orthogonality:** for all $m, n \in \mathbb{N}$,
$\int f(m)\overline{f(n)}\,d\mu = \mathbf{1}_{m = n \wedge m \neq 0}$. -/
theorem IsSteinhausRandomMult.integral_mul_conj_eq (hf : IsSteinhausRandomMult μ f) (m n : ℕ) :
    (∫ ω, f m ω * starRingEnd ℂ (f n ω) ∂μ) = if m = n ∧ m ≠ 0 then 1 else 0 := by
  simpa using hf.isSteinhausRMF.integral_mul_conj_eq_ite m n

/-- **Rademacher $L^2$ orthogonality:** for all $m, n \in \mathbb{N}$,
$\int f(m)\overline{f(n)}\,d\mu = \mathbf{1}_{m = n \wedge \mathrm{Squarefree}(m)}$. -/
theorem IsRademacherRandomMult.integral_mul_conj_eq (hf : IsRademacherRandomMult μ f) (m n : ℕ) :
    (∫ ω, f m ω * starRingEnd ℂ (f n ω) ∂μ) = if m = n ∧ Squarefree m then 1 else 0 := by
  have := hf.isProbabilityMeasure
  simp_rw [hf.conj_eq_self n]
  by_cases hm_sq : Squarefree m
  · by_cases hn_sq : Squarefree n
    · by_cases hmn : m = n
      · subst hmn
        simp_rw [show ∀ ω : Ω, f m ω * f m ω = 1 from fun ω ↦ by
          rcases hf.eq_one_or_neg_one_of_squarefree hm_sq ω with h | h <;> simp [h]]
        simp [hm_sq]
      · simp only [hmn, false_and, ↓reduceIte]
        have hex_p : ∃ p : ℕ, p.Prime ∧ m.factorization p + n.factorization p = 1 := by
          have hne_fac : m.factorization ≠ n.factorization := fun hc ↦
            hmn (Nat.factorization_inj hm_sq.ne_zero hn_sq.ne_zero hc)
          obtain ⟨p, hp_ne⟩ : ∃ p, m.factorization p ≠ n.factorization p := by
            by_contra hall; push Not at hall; exact hne_fac (Finsupp.ext hall)
          have hp_prime : p.Prime := by
            by_contra hnp; exact hp_ne (by simp [Nat.factorization_eq_zero_of_not_prime _ hnp])
          have := factorization_le_one_of_squarefree hm_sq p
          have := factorization_le_one_of_squarefree hn_sq p
          exact ⟨p, hp_prime, by omega⟩
        obtain ⟨p, hp_prime, hsum1⟩ := hex_p
        simp_rw [← seqMap_apply f _ m, ← seqMap_apply f _ n]
        rw [integral_seqMap_transfer (F := fun x ↦ x m * x n) hf.measurable
          isRademacherRandomMult_canonicalRademacher.measurable hf.map_seqMap_eq (by fun_prop)]
        simp only [seqMap_apply]
        set I : ℂ :=
          ∫ ε : ℕ → ℤˣ, canonicalRademacher m ε * canonicalRademacher n ε ∂rademacherMeasure
        let z₀ : ℕ → ℤˣ := Function.update 1 (Nat.count Nat.Prime p) (-1)
        have hz₀_meas : Measurable (z₀ * ·) := measurable_pi_iff.mpr fun k ↦
          Measurable.comp (fun s _ ↦ measurableSet_intUnits ((z₀ k * ·) ⁻¹' s))
            (measurable_pi_apply k)
        have hprod_meas : Measurable
            (fun ε : ℕ → ℤˣ ↦ canonicalRademacher m ε * canonicalRademacher n ε) :=
          (isRademacherRandomMult_canonicalRademacher.measurable m).mul
            (isRademacherRandomMult_canonicalRademacher.measurable n)
        have hshift :
            (∫ ε : ℕ → ℤˣ, canonicalRademacher m (z₀ * ε) * canonicalRademacher n (z₀ * ε)
              ∂rademacherMeasure) = I := by
          calc (∫ ε : ℕ → ℤˣ, canonicalRademacher m (z₀ * ε) * canonicalRademacher n (z₀ * ε)
                  ∂rademacherMeasure)
              = ∫ ε : ℕ → ℤˣ, canonicalRademacher m ε * canonicalRademacher n ε
                  ∂Measure.map (z₀ * ·) rademacherMeasure :=
                (integral_map hz₀_meas.aemeasurable hprod_meas.aestronglyMeasurable).symm
            _ = I := by rw [rademacherMeasure_map_mul_left z₀]
        simp_rw [show ∀ ε : ℕ → ℤˣ,
            canonicalRademacher m (z₀ * ε) * canonicalRademacher n (z₀ * ε) =
              -(canonicalRademacher m ε * canonicalRademacher n ε) from fun ε ↦ by
          rw [canonicalRademacher_mul_update_neg_one hm_sq hp_prime ε,
            canonicalRademacher_mul_update_neg_one hn_sq hp_prime ε,
            mul_mul_mul_comm, ← pow_add, hsum1, pow_one, neg_one_mul]] at hshift
        rw [integral_neg] at hshift
        exact (mul_eq_zero.mp (show (2 : ℂ) * I = 0 by
          linear_combination -hshift)).resolve_left two_ne_zero
    · simp [show ¬ (m = n ∧ Squarefree m) from fun ⟨h, _⟩ ↦ hn_sq (h ▸ hm_sq),
        hf.apply_of_not_squarefree hn_sq]
  · simp [hm_sq, hf.apply_of_not_squarefree hm_sq]

private lemma integral_norm_sum_mul_sq_of_orthog [IsProbabilityMeasure μ]
    (hmeas : ∀ n, Measurable (f n)) (hnorm : ∀ n ω, ‖f n ω‖ ≤ 1) (P : ℕ → Prop)
    [DecidablePred P]
    (horth : ∀ m n, (∫ ω, f m ω * starRingEnd ℂ (f n ω) ∂μ) = if m = n ∧ P m then 1 else 0)
    (J : Finset ℕ) (a : ℕ → ℂ) :
    (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 2 ∂μ) = ∑ n ∈ J.filter P, ‖a n‖ ^ 2 := by
  have hexp : ∀ ω : Ω, ((‖∑ n ∈ J, a n * f n ω‖ ^ 2 : ℝ) : ℂ) =
      ∑ m ∈ J, ∑ n ∈ J, (a m * starRingEnd ℂ (a n)) * (f m ω * starRingEnd ℂ (f n ω)) :=
    fun ω ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, _root_.map_sum,
        Finset.sum_mul_sum, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [map_mul]; ring
  have hint_pair : ∀ m n : ℕ, Integrable
      (fun ω ↦ (a m * starRingEnd ℂ (a n)) * (f m ω * starRingEnd ℂ (f n ω))) μ := fun m n ↦
    Integrable.of_bound
      (measurable_const.mul ((hmeas m).mul
        (Complex.continuous_conj.measurable.comp (hmeas n)))).aestronglyMeasurable
      ‖a m * starRingEnd ℂ (a n)‖
      (Eventually.of_forall fun ω ↦ by
        rw [norm_mul]; refine mul_le_of_le_one_right (norm_nonneg _) ?_
        rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_mul (hnorm m ω) (hnorm n ω) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1))
  refine Complex.ofReal_injective ?_
  calc (((∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 2 ∂μ : ℝ) : ℂ))
      = ∫ ω, ((‖∑ n ∈ J, a n * f n ω‖ ^ 2 : ℝ) : ℂ) ∂μ := (integral_ofReal).symm
    _ = ∑ m ∈ J, ∑ n ∈ J,
          ∫ ω, (a m * starRingEnd ℂ (a n)) * (f m ω * starRingEnd ℂ (f n ω)) ∂μ := by
        simp_rw [hexp]
        rw [integral_finsetSum J fun m _ ↦ integrable_finsetSum J fun n _ ↦ hint_pair m n]
        exact Finset.sum_congr rfl fun m _ ↦ integral_finsetSum J fun n _ ↦ hint_pair m n
    _ = ∑ m ∈ J, if P m then ((‖a m‖ ^ 2 : ℝ) : ℂ) else 0 := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hterm : ∀ n ∈ J,
            (∫ ω, (a m * starRingEnd ℂ (a n)) * (f m ω * starRingEnd ℂ (f n ω)) ∂μ) =
              if n = m ∧ P m then ((‖a m‖ ^ 2 : ℝ) : ℂ) else 0 := fun n _ ↦ by
          rw [integral_const_mul, horth m n]
          by_cases hnm : n = m
          · subst hnm
            by_cases hp : P n <;> simp [hp, ← Complex.normSq_eq_norm_sq, Complex.mul_conj]
          · simp [hnm, Ne.symm hnm]
        rw [Finset.sum_congr rfl hterm]
        by_cases hp : P m <;> simp [hp, hm]
    _ = (((∑ n ∈ J.filter P, ‖a n‖ ^ 2 : ℝ) : ℂ)) := by
        rw [Finset.sum_filter, Complex.ofReal_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- Exact weighted $L^2$ identity in the Steinhaus model:
$\int \|\sum_{n \in J} a_n f(n)\|^2\,d\mu = \sum_{n \in J,\, n \neq 0} \|a_n\|^2$. -/
theorem IsSteinhausRandomMult.integral_norm_sum_mul_sq (hf : IsSteinhausRandomMult μ f)
    (J : Finset ℕ) (a : ℕ → ℂ) :
    (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 2 ∂μ) = ∑ n ∈ J.filter (· ≠ 0), ‖a n‖ ^ 2 := by
  have := hf.isProbabilityMeasure
  exact integral_norm_sum_mul_sq_of_orthog hf.measurable hf.norm_le_one (· ≠ 0)
    hf.integral_mul_conj_eq J a

/-- Exact weighted $L^2$ identity in the Rademacher model:
$\int \|\sum_{n \in J} a_n f(n)\|^2\,d\mu = \sum_{n \in J,\, \mathrm{Squarefree}(n)} \|a_n\|^2$. -/
theorem IsRademacherRandomMult.integral_norm_sum_mul_sq (hf : IsRademacherRandomMult μ f)
    (J : Finset ℕ) (a : ℕ → ℂ) :
    (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 2 ∂μ) = ∑ n ∈ J.filter Squarefree, ‖a n‖ ^ 2 := by
  have := hf.isProbabilityMeasure
  exact integral_norm_sum_mul_sq_of_orthog hf.measurable hf.norm_le_one Squarefree
    hf.integral_mul_conj_eq J a

/-- **Unified weighted $L^2$ upper bound:** in either random multiplicative model,
$\int \|\sum_{n \in J} a_n f(n)\|^2\,d\mu \le \sum_{n \in J} \|a_n\|^2$. -/
theorem IsRandomMultiplicative.integral_norm_sum_mul_sq_le (hf : IsRandomMultiplicative μ f)
    (J : Finset ℕ) (a : ℕ → ℂ) :
    (∫ ω, ‖∑ n ∈ J, a n * f n ω‖ ^ 2 ∂μ) ≤ ∑ n ∈ J, ‖a n‖ ^ 2 :=
  (isRandomMultiplicative_iff.mp hf).elim
    (fun hS ↦ hS.integral_norm_sum_mul_sq J a ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ J) fun _ _ _ ↦ sq_nonneg _)
    (fun hR ↦ hR.integral_norm_sum_mul_sq J a ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ J) fun _ _ _ ↦ sq_nonneg _)

/-- **Unified unweighted second-moment bound:** in either random multiplicative model,
$\int \|\sum_{n \in J} f(n)\|^2\,d\mu \le |J|$ for every finite subset $J \subseteq \mathbb{N}$. -/
theorem IsRandomMultiplicative.integral_norm_sum_sq_le (hf : IsRandomMultiplicative μ f)
    (J : Finset ℕ) :
    (∫ ω, ‖∑ n ∈ J, f n ω‖ ^ 2 ∂μ) ≤ (J.card : ℝ) := by
  simpa using hf.integral_norm_sum_mul_sq_le J (fun _ ↦ 1)

end RandomMultiplicative

end

end
