module

public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Distributions.Hypergeometric.Basic
public import TauCeti.Probability.PopulationSampling.Finite

import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Hypergeometric.Sampling

/-!
# Serfling Concentration Inequality for Sampling Without Replacement

Finite-population exponential concentration for sampling without replacement (Serfling, 1974),
sharpening Hoeffding's replacement bound by the finite-population correction factor
`1 - (s - 1) / N`:

1. **Algebraic telescoping bound**: `ProbabilityTheory.serfling_sum_inv_sq_le` establishes
   `((N - s) ^ 2) * ∑ j ∈ Ico (N - s) N, 1 / j ^ 2 ≤ s * (1 - (s - 1) / N)` for `1 ≤ s < N`.
2. **Uniform fixed-size subsets `A.powersetCard s`**: inductive sequential without-replacement
   martingale MGF bound (`ProbabilityTheory.powersetCard_serfling_mgf_le`), `HasSubgaussianMGF`
   witness (`ProbabilityTheory.powersetCard_hasSubgaussianMGF_sum_sub_mean`), and one-sided and
   two-sided weak and strict tail bounds (`ProbabilityTheory.powersetCard_serfling_upper_tail`,
   `ProbabilityTheory.powersetCard_serfling_lower_tail`,
   `ProbabilityTheory.powersetCard_serfling_tail`, and their `*_lt` variants) for all `1 ≤ s ≤ #A`
   (including the deterministic boundary `s = #A`).
3. **Bridge to `TauCeti.Probability.sampleWithoutReplacement`**: `HasSubgaussianMGF`, MGF, and
   one-sided and two-sided tail bounds for deterministic finite populations under
   `TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)`.
4. **Hypergeometric specialization (`TauCeti.Probability.hypergeometricMeasure`)**: MGF,
   sum-deviation tails, √s-normalized Chernoff–Serfling tails (both `≤` and strict `<`), and
   `HasLaw` wrappers.
5. **Nontrivial strict-improvement witness**: `N = 4, K = 2, s = 3, λ = 1` exhibiting a
   non-degenerate hypergeometric law with `1 - (s - 1) / N = 1 / 2 < 1` and
   `2 * exp (-4) < 2 * exp (-2)`.

## Main declarations

* `ProbabilityTheory.serfling_sum_inv_sq_le`
* `ProbabilityTheory.powersetCard_hasSubgaussianMGF_sum_sub_mean`,
  `ProbabilityTheory.powersetCard_serfling_mgf_le`,
  `ProbabilityTheory.powersetCard_serfling_upper_tail`,
  `ProbabilityTheory.powersetCard_serfling_upper_tail_lt`,
  `ProbabilityTheory.powersetCard_serfling_lower_tail`,
  `ProbabilityTheory.powersetCard_serfling_lower_tail_lt`,
  `ProbabilityTheory.powersetCard_serfling_tail`,
  `ProbabilityTheory.powersetCard_serfling_tail_lt`
* `ProbabilityTheory.sampleWithoutReplacement_hasSubgaussianMGF_sum_sub_mean`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_mgf_le`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_upper_tail`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_upper_tail_lt`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_lower_tail`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_lower_tail_lt`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_tail`,
  `ProbabilityTheory.sampleWithoutReplacement_serfling_tail_lt`
* `ProbabilityTheory.hypergeometricMeasure_hasSubgaussianMGF`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_mgf_le`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_upper_tail`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_upper_tail_lt`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_lower_tail`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_lower_tail_lt`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_tail`,
  `ProbabilityTheory.hypergeometricMeasure_serfling_tail_lt`,
  `ProbabilityTheory.hypergeometricMeasure_chernoff_le`,
  `ProbabilityTheory.hypergeometricMeasure_chernoff_lt`
* `ProbabilityTheory.HasLaw.hasSubgaussianMGF_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_sub_ge_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_sub_gt_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_sub_le_neg_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_sub_lt_neg_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sub_ge_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sub_gt_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sub_ge_mul_sqrt_le_of_hypergeometric`,
  `ProbabilityTheory.HasLaw.measureReal_abs_sub_gt_mul_sqrt_le_of_hypergeometric`

## References

* Jordan Chellig, Nikolaos Fountoulakis, *Majority dynamics on random graphs: the multiple
  states case*, arXiv:2311.09078 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### 1. Algebraic Telescoping Bound for Serfling's Variance Factor -/

section Telescoping

private lemma sum_Ico_sub_succ {a b : ℕ} (hab : a ≤ b) (f : ℕ → ℝ) :
    ∑ j ∈ Finset.Ico a b, (f j - f (j + 1)) = f a - f b := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right a d), ih (Nat.le_add_right a d)]
    ring

/-- **Telescoping Serfling variance bound**: for `1 ≤ s < N`, the sequential martingale
variance sum `(N - s)^2 * ∑_{j = N - s}^{N - 1} 1 / j^2` is at most `s * (1 - (s - 1) / N)`. -/
theorem serfling_sum_inv_sq_le {N s : ℕ} (hs1 : 1 ≤ s) (hsN : s < N) :
    ((N : ℝ) - (s : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico (N - s) N, (1 : ℝ) / (j : ℝ) ^ 2 ≤
      (s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) := by
  set k : ℕ := N - s
  have hk : 1 ≤ k := by omega
  have hkN : k < N := by omega
  have hk_real : (k : ℝ) = (N : ℝ) - (s : ℝ) := by
    rw [Nat.cast_sub hsN.le]
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
  have hsplit : ∑ j ∈ Finset.Ico k N, (1 : ℝ) / (j : ℝ) ^ 2 =
      1 / (k : ℝ) ^ 2 + ∑ j ∈ Finset.Ico (k + 1) N, (1 : ℝ) / (j : ℝ) ^ 2 :=
    Finset.sum_eq_sum_Ico_succ_bot hkN (fun j ↦ (1 : ℝ) / (j : ℝ) ^ 2)
  have hterm : ∀ j ∈ Finset.Ico (k + 1) N,
      (1 : ℝ) / (j : ℝ) ^ 2 ≤
        1 / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2) := by
    intro j hj
    have hj2 : (2 : ℝ) ≤ (j : ℝ) := by
      have : k + 1 ≤ j := (Finset.mem_Ico.mp hj).1
      exact_mod_cast (by omega : 2 ≤ j)
    have h1 : (j : ℝ) - 1 / 2 ≠ 0 := by linarith
    have h2 : (j : ℝ) + 1 / 2 ≠ 0 := by linarith
    have hdiff : (1 : ℝ) / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2) =
        1 / ((j : ℝ) ^ 2 - 1 / 4) := by
      rw [div_sub_div _ _ h1 h2]
      have hsq : ((j : ℝ) - 1 / 2) * ((j : ℝ) + 1 / 2) = (j : ℝ) ^ 2 - 1 / 4 := by ring
      rw [hsq]
      congr 1
      ring
    rw [hdiff]
    exact one_div_le_one_div_of_le (by nlinarith) (by linarith)
  have hteles : ∑ j ∈ Finset.Ico (k + 1) N,
      (1 / ((j : ℝ) - 1 / 2) - 1 / ((j : ℝ) + 1 / 2)) =
      1 / ((k : ℝ) + 1 / 2) - 1 / ((N : ℝ) - 1 / 2) := by
    have h := sum_Ico_sub_succ (by omega : k + 1 ≤ N)
      (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) - 1 / 2))
    convert h using 2 with j
    · push_cast; ring
    · push_cast; ring
  have hsum_le : ∑ j ∈ Finset.Ico (k + 1) N, (1 : ℝ) / (j : ℝ) ^ 2 ≤
      ((s : ℝ) - 1) / (((k : ℝ) + 1 / 2) * ((N : ℝ) - 1 / 2)) := by
    refine (Finset.sum_le_sum hterm).trans_eq (hteles.trans ?_)
    have hk1 : (k : ℝ) + 1 / 2 ≠ 0 := by linarith
    have hN1 : (N : ℝ) - 1 / 2 ≠ 0 := by linarith
    rw [div_sub_div _ _ hk1 hN1]
    congr 1
    rw [hk_real]
    ring
  have hden_le : (k : ℝ) * (N : ℝ) ≤ ((k : ℝ) + 1 / 2) * ((N : ℝ) - 1 / 2) := by
    have : ((k : ℝ) + 1 / 2) * ((N : ℝ) - 1 / 2) - (k : ℝ) * (N : ℝ) =
        ((s : ℝ) - 1 / 2) / 2 := by
      rw [hk_real]; ring
    linarith
  have hfrac_le : ((s : ℝ) - 1) / (((k : ℝ) + 1 / 2) * ((N : ℝ) - 1 / 2)) ≤
      ((s : ℝ) - 1) / ((k : ℝ) * (N : ℝ)) :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr hs_ge) (mul_pos hk_pos hN_pos) hden_le
  calc ((N : ℝ) - (s : ℝ)) ^ 2 * ∑ j ∈ Finset.Ico (N - s) N, (1 : ℝ) / (j : ℝ) ^ 2
      = (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2 +
          ∑ j ∈ Finset.Ico (k + 1) N, (1 : ℝ) / (j : ℝ) ^ 2) := by
        rw [← hk_real, hsplit]
    _ ≤ (k : ℝ) ^ 2 * (1 / (k : ℝ) ^ 2 + ((s : ℝ) - 1) / ((k : ℝ) * (N : ℝ))) := by
        gcongr
        exact hsum_le.trans hfrac_le
    _ = (s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) := by
        field_simp [hk_pos.ne', hN_pos.ne']
        rw [hk_real]
        ring

end Telescoping

/-! ### 2. Sequential Without-Replacement Martingale & `powersetCard` Concentration -/

section InjTuples

private noncomputable def injTuples {α : Type*} (A : Finset α) (s : ℕ) : Finset (Fin s → α) := by
  classical
  exact (Fintype.piFinset fun _ : Fin s ↦ A).filter Function.Injective

private lemma mem_injTuples {α : Type*} {A : Finset α} {s : ℕ} {k : Fin s → α} :
    k ∈ injTuples A s ↔ Function.Injective k ∧ ∀ i : Fin s, k i ∈ A := by
  classical
  simp [injTuples, Fintype.mem_piFinset, and_comm]

private lemma sum_injTuples_succ {α : Type*} [DecidableEq α] (A : Finset α) (s : ℕ)
    (f : (Fin (s + 1) → α) → ℝ) :
    ∑ k ∈ injTuples A (s + 1), f k =
      ∑ u ∈ A, ∑ k' ∈ injTuples (A.erase u) s, f (Fin.cons u k') := by
  classical
  have hsig : ∑ u ∈ A, ∑ k' ∈ injTuples (A.erase u) s, f (Fin.cons u k') =
      ∑ p ∈ A.sigma (fun u ↦ injTuples (A.erase u) s), f (Fin.cons p.1 p.2) :=
    Finset.sum_sigma' A (fun u ↦ injTuples (A.erase u) s) (fun u k' ↦ f (Fin.cons u k'))
  rw [hsig]
  refine Finset.sum_bij (fun k _ ↦ ⟨k 0, fun i ↦ k i.succ⟩) (fun k hk ↦ ?_)
    (fun k₁ _ k₂ _ heq ↦ ?_) (fun p hp ↦ ?_) (fun k _ ↦ ?_)
  · obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
    refine Finset.mem_sigma.mpr ⟨hk_mem 0, mem_injTuples.mpr ⟨?_, fun i ↦ ?_⟩⟩
    · exact hk_inj.comp (Fin.succ_injective s)
    · exact Finset.mem_erase.mpr ⟨fun h ↦ (Fin.succ_ne_zero i) (hk_inj h), hk_mem i.succ⟩
  · have h0 : k₁ 0 = k₂ 0 := congrArg Sigma.fst heq
    have hsuc : (fun i : Fin s ↦ k₁ i.succ) = (fun i : Fin s ↦ k₂ i.succ) := by
      simpa using eq_of_heq (Sigma.ext_iff.mp heq).2
    ext i
    refine Fin.cases h0 (fun j ↦ congrFun hsuc j) i
  · rcases Finset.mem_sigma.mp hp with ⟨huA, hk'⟩
    obtain ⟨hk'_inj, hk'_mem⟩ := mem_injTuples.mp hk'
    refine ⟨Fin.cons p.1 p.2, mem_injTuples.mpr ⟨?_, ?_⟩, ?_⟩
    · intro i j hij
      revert hij
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
      · intro _; rfl
      · intro h
        exfalso
        exact (Finset.mem_erase.mp (hk'_mem j')).1 h.symm
      · intro h
        exfalso
        exact (Finset.mem_erase.mp (hk'_mem i')).1 h
      · intro h
        exact congrArg Fin.succ (hk'_inj h)
    · intro i
      refine Fin.cases huA (fun j ↦ (Finset.mem_erase.mp (hk'_mem j)).2) i
    · exact Sigma.ext rfl (heq_of_eq (by ext j; simp))
  · congr 1
    ext i
    refine Fin.cases rfl (fun j ↦ rfl) i

private lemma card_injTuples {α : Type*} (A : Finset α) (s : ℕ) :
    #(injTuples A s) = (#A).descFactorial s := by
  classical
  induction s generalizing A with
  | zero =>
    have h1 : injTuples A 0 = {Fin.elim0} := by
      ext k
      rw [Finset.mem_singleton, mem_injTuples]
      exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    simp [h1]
  | succ s ih =>
    have hsum : (#(injTuples A (s + 1)) : ℝ) =
        ∑ u ∈ A, (#(injTuples (A.erase u) s) : ℝ) := by
      simpa [Finset.sum_const, nsmul_eq_mul] using
        sum_injTuples_succ A s (fun _ ↦ (1 : ℝ))
    have hnat : #(injTuples A (s + 1)) = ∑ u ∈ A, #(injTuples (A.erase u) s) := by
      exact_mod_cast hsum
    rw [hnat]
    have hconst : ∀ u ∈ A, #(injTuples (A.erase u) s) = (#A - 1).descFactorial s := fun u hu ↦ by
      rw [ih (A.erase u), Finset.card_erase_of_mem hu]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
    rcases Nat.eq_zero_or_pos #A with h0 | hpos
    · simp [h0]
    · conv_rhs => rw [show #A = (#A - 1) + 1 from by omega]
      rw [Nat.succ_descFactorial_succ, Nat.sub_add_cancel hpos]

private lemma injTuples_mgf_le_serflingSum {α : Type*} {A : Finset α} {s : ℕ} (hs : s < #A)
    {x : α → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (t : ℝ) :
    (∑ k ∈ injTuples A s,
        Real.exp (t * ((∑ i : Fin s, x (k i)) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))))) /
        (#(injTuples A s) : ℝ) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 *
        (((#A : ℝ) - (s : ℝ)) ^ 2 *
          ∑ j ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (j : ℝ) ^ 2) / 8) := by
  classical
  induction s generalizing A t with
  | zero =>
    have h0 : injTuples A 0 = {Fin.elim0} := by
      ext k
      rw [Finset.mem_singleton, mem_injTuples]
      exact ⟨fun _ ↦ Subsingleton.elim k Fin.elim0,
        fun _ ↦ ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩⟩
    rw [h0]
    simp
  | succ s ih =>
    set N : ℕ := #A
    have hN2 : 2 ≤ N := by omega
    have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
      linarith
    have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
    set μ : ℝ := (∑ u ∈ A, x u) / (N : ℝ)
    set t' : ℝ := t * (((N : ℝ) - ((s + 1 : ℕ) : ℝ)) / ((N : ℝ) - 1))
    have hsplit_sum :
        ∑ k ∈ injTuples A (s + 1),
          Real.exp (t * ((∑ i : Fin (s + 1), x (k i)) - ((s + 1 : ℕ) : ℝ) * μ)) =
          ∑ u ∈ A, Real.exp (t' * (x u - μ)) *
            ∑ k' ∈ injTuples (A.erase u) s,
              Real.exp (t * ((∑ i : Fin s, x (k' i)) -
                (s : ℝ) * ((∑ v ∈ A.erase u, x v) / (#(A.erase u) : ℝ)))) := by
      rw [sum_injTuples_succ A s]
      refine Finset.sum_congr rfl fun u hu ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      have hsum_erase : ∑ v ∈ A.erase u, x v = (∑ v ∈ A, x v) - x u := by
        rw [← Finset.add_sum_erase A x hu]
        ring
      have hcard_erase : (#(A.erase u) : ℝ) = (N : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hu, Nat.cast_sub (by omega)]
        simp [N]
      have hsumA : ∑ v ∈ A, x v = (N : ℝ) * μ := by
        dsimp [μ]
        field_simp [(by positivity : (N : ℝ) ≠ 0)]
      rw [Fin.sum_univ_succ, Fin.cons_zero]
      simp only [Fin.cons_succ]
      rw [hsum_erase, hcard_erase, hsumA]
      dsimp [t']
      push_cast
      field_simp [hNm1_pos.ne']
      ring
    have hinner : ∀ u ∈ A,
        (∑ k' ∈ injTuples (A.erase u) s,
            Real.exp (t * ((∑ i : Fin s, x (k' i)) -
              (s : ℝ) * ((∑ v ∈ A.erase u, x v) / (#(A.erase u) : ℝ))))) /
          (#(injTuples (A.erase u) s) : ℝ) ≤
          Real.exp (t ^ 2 * (b - a) ^ 2 *
            ((((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ 2 *
              ∑ j ∈ Finset.Ico ((N - 1) - s) (N - 1), (1 : ℝ) / (j : ℝ) ^ 2) / 8) := by
      intro u hu
      have hcard_u : #(A.erase u) = N - 1 := Finset.card_erase_of_mem hu
      have hsu : s < #(A.erase u) := by omega
      have hxu : ∀ v ∈ A.erase u, a ≤ x v ∧ x v ≤ b := fun v hv ↦
        hx v (Finset.mem_of_mem_erase hv)
      simpa [hcard_u] using ih hsu hxu t
    have hcard_pos : ∀ u ∈ A, (0 : ℝ) < (#(injTuples (A.erase u) s) : ℝ) := fun u hu ↦ by
      rw [card_injTuples, Finset.card_erase_of_mem hu]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    have hcard_total : (#(injTuples A (s + 1)) : ℝ) =
        (N : ℝ) * (((N - 1).descFactorial s : ℕ) : ℝ) := by
      rw [card_injTuples]
      have hNat : N.descFactorial (s + 1) = N * (N - 1).descFactorial s := by
        conv_lhs => rw [show N = (N - 1) + 1 from by omega]
        rw [Nat.succ_descFactorial_succ, Nat.sub_add_cancel (by omega)]
      change ((N.descFactorial (s + 1) : ℕ) : ℝ) = _
      rw [hNat]
      push_cast
      ring
    have hcard_u_eq : ∀ u ∈ A, (#(injTuples (A.erase u) s) : ℝ) =
        (((N - 1).descFactorial s : ℕ) : ℝ) := fun u hu ↦ by
      rw [card_injTuples, Finset.card_erase_of_mem hu]
    have hM : (((N - 1).descFactorial s : ℕ) : ℝ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (by omega : s ≤ N - 1)).ne'
    have hstep1 :
        (∑ k ∈ injTuples A (s + 1),
            Real.exp (t * ((∑ i : Fin (s + 1), x (k i)) - ((s + 1 : ℕ) : ℝ) * μ))) /
          (#(injTuples A (s + 1)) : ℝ) ≤
          ((∑ u ∈ A, Real.exp (t' * (x u - μ))) / (N : ℝ)) *
            Real.exp (t ^ 2 * (b - a) ^ 2 *
              ((((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ 2 *
                ∑ j ∈ Finset.Ico ((N - 1) - s) (N - 1), (1 : ℝ) / (j : ℝ) ^ 2) / 8) := by
      rw [hsplit_sum, hcard_total]
      set B := Real.exp (t ^ 2 * (b - a) ^ 2 *
        ((((N - 1 : ℕ) : ℝ) - (s : ℝ)) ^ 2 *
          ∑ j ∈ Finset.Ico ((N - 1) - s) (N - 1), (1 : ℝ) / (j : ℝ) ^ 2) / 8)
      have hterm_le : ∀ u ∈ A,
          Real.exp (t' * (x u - μ)) *
            ∑ k' ∈ injTuples (A.erase u) s,
              Real.exp (t * ((∑ i : Fin s, x (k' i)) -
                (s : ℝ) * ((∑ v ∈ A.erase u, x v) / (#(A.erase u) : ℝ)))) ≤
            Real.exp (t' * (x u - μ)) * ((((N - 1).descFactorial s : ℕ) : ℝ) * B) := by
        intro u hu
        refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
        have hiu := hinner u hu
        rw [hcard_u_eq u hu] at hiu
        rw [div_le_iff₀ (by positivity)] at hiu
        linarith
      calc (∑ u ∈ A, Real.exp (t' * (x u - μ)) *
              ∑ k' ∈ injTuples (A.erase u) s,
                Real.exp (t * ((∑ i : Fin s, x (k' i)) -
                  (s : ℝ) * ((∑ v ∈ A.erase u, x v) / (#(A.erase u) : ℝ))))) /
            ((N : ℝ) * (((N - 1).descFactorial s : ℕ) : ℝ))
          ≤ (∑ u ∈ A, Real.exp (t' * (x u - μ)) *
              ((((N - 1).descFactorial s : ℕ) : ℝ) * B)) /
            ((N : ℝ) * (((N - 1).descFactorial s : ℕ) : ℝ)) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hterm_le) (by positivity)
        _ = ((∑ u ∈ A, Real.exp (t' * (x u - μ))) / (N : ℝ)) * B := by
            rw [← Finset.sum_mul]
            field_simp [hM]
    have houter : (∑ u ∈ A, Real.exp (t' * (x u - μ))) / (N : ℝ) ≤
        Real.exp (t' ^ 2 * (b - a) ^ 2 / 8) := by
      let _ : MeasurableSpace α := ⊤
      let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
      let _ := isProbabilityMeasure_uniformOn A.finite_toSet hA_ne
      have hae : ∀ᵐ u ∂uniformOn (A : Set α), x u ∈ Set.Icc a b := by
        rw [Finset.uniformOn_coe_finset_eq_uniformOfFinset, Measure.uniformOfFinset,
          ae_finsetSum_measure_iff]
        intro u hu
        exact Measure.ae_smul_measure (by simpa using hx u hu) _
      have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc
        (Set.aemeasurable_uniformOn (A : Set α) x) hae
      have hmgf := hsg.mgf_le t'
      rw [mgf, Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset] at hmgf
      simp only [smul_eq_mul, inv_mul_eq_div, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_ofNat,
        coe_nnNorm, Real.norm_of_nonneg (sub_nonneg.mpr hab)] at hmgf
      refine hmgf.trans_eq ?_
      congr 1
      ring
    refine hstep1.trans ((mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le).trans_eq ?_)
    rw [← Real.exp_add]
    congr 1
    have hIco_eq : Finset.Ico (N - (s + 1)) N =
        insert (N - 1) (Finset.Ico ((N - 1) - s) (N - 1)) := by
      ext j
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hIco : ∑ j ∈ Finset.Ico (N - (s + 1)) N, (1 : ℝ) / (j : ℝ) ^ 2 =
        ∑ j ∈ Finset.Ico ((N - 1) - s) (N - 1), (1 : ℝ) / (j : ℝ) ^ 2 +
          1 / ((N - 1 : ℕ) : ℝ) ^ 2 := by
      rw [hIco_eq, Finset.sum_insert (by simp)]
      ring
    have hNm1_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hIco, hNm1_cast]
    dsimp [t']
    push_cast
    field_simp [hNm1_pos.ne']
    ring

private lemma injTuples_mgf_le {α : Type*} {A : Finset α} {s : ℕ} (hs1 : 1 ≤ s) (hsN : s ≤ #A)
    {x : α → ℝ} {a b : ℝ} (hab : a ≤ b) (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (t : ℝ) :
    (∑ k ∈ injTuples A s,
        Real.exp (t * ((∑ i : Fin s, x (k i)) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))))) /
        (#(injTuples A s) : ℝ) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) / 8) := by
  classical
  rcases eq_or_lt_of_le hsN with rfl | hlt
  · have hsum_eq : ∀ k ∈ injTuples A (#A),
        ∑ i : Fin (#A), x (k i) = ∑ u ∈ A, x u := fun k hk ↦ by
      obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
      have himg : Finset.univ.image k = A := by
        refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
        · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
          exact hk_mem i
        · rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]
      calc ∑ i : Fin (#A), x (k i)
          = ∑ u ∈ Finset.univ.image k, x u := by
            rw [Finset.sum_image (fun i _ j _ h ↦ hk_inj h)]
        _ = ∑ u ∈ A, x u := by rw [himg]
    have hA_ne0 : (#A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcard_pos : (0 : ℝ) < (#(injTuples A (#A)) : ℝ) := by
      rw [card_injTuples]
      exact Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr le_rfl)
    have hconst : ∀ k ∈ injTuples A (#A),
        Real.exp (t * ((∑ i : Fin (#A), x (k i)) -
          (#A : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)))) = 1 := fun k hk ↦ by
      rw [hsum_eq k hk, mul_div_cancel₀ _ hA_ne0, sub_self, mul_zero, Real.exp_zero]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, mul_one,
      div_self hcard_pos.ne']
    have hfac : 0 ≤ 1 - ((#A : ℝ) - 1) / (#A : ℝ) := by
      rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
      linarith
    have h1 : 0 ≤ t ^ 2 * (b - a) ^ 2 * (#A : ℝ) := by positivity
    calc (1 : ℝ)
        = Real.exp 0 := Real.exp_zero.symm
      _ ≤ Real.exp (t ^ 2 * (b - a) ^ 2 * (#A : ℝ) *
            (1 - ((#A : ℝ) - 1) / (#A : ℝ)) / 8) :=
          Real.exp_le_exp.mpr (div_nonneg (mul_nonneg h1 hfac) (by norm_num))
  · refine (injTuples_mgf_le_serflingSum hlt hab hx t).trans (Real.exp_le_exp.mpr ?_)
    have htele := serfling_sum_inv_sq_le hs1 hlt
    have hmul : t ^ 2 * (b - a) ^ 2 *
          (((#A : ℝ) - (s : ℝ)) ^ 2 *
            ∑ j ∈ Finset.Ico (#A - s) #A, (1 : ℝ) / (j : ℝ) ^ 2) / 8 ≤
        t ^ 2 * (b - a) ^ 2 * ((s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ))) / 8 := by
      have hnn : 0 ≤ t ^ 2 * (b - a) ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left htele hnn]
    linarith

private lemma injTuples_card_fiber {α : Type*} [DecidableEq α] {A : Finset α} {s : ℕ}
    {Q : Finset α} (hQ : Q ∈ A.powersetCard s) :
    #((injTuples A s).filter (fun k ↦ Finset.univ.image k = Q)) = s.factorial := by
  rcases Finset.mem_powersetCard.mp hQ with ⟨hQA, hQc⟩
  let e : {k : Fin s → α // k ∈ (injTuples A s).filter (fun k ↦ Finset.univ.image k = Q)} ≃
      (Fin s ↪ Q) :=
    { toFun := fun ⟨k, hk⟩ ↦
        ⟨fun i ↦ ⟨k i, by
          have himg : Finset.univ.image k = Q := (Finset.mem_filter.mp hk).2
          rw [← himg]
          exact Finset.mem_image_of_mem k (Finset.mem_univ i)⟩,
        fun i j hij ↦ (mem_injTuples.mp (Finset.mem_filter.mp hk).1).1 (congrArg Subtype.val hij)⟩
      invFun := fun f ↦
        ⟨fun i ↦ (f i).val, Finset.mem_filter.mpr ⟨mem_injTuples.mpr
          ⟨fun i j hij ↦ f.injective (Subtype.ext hij), fun i ↦ hQA (f i).property⟩, by
          refine Finset.eq_of_subset_of_card_le (fun u hu ↦ ?_) ?_
          · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
            exact (f i).property
          · rw [Finset.card_image_of_injective _ (fun i j hij ↦ f.injective (Subtype.ext hij)),
              Finset.card_fin, hQc]⟩⟩
      left_inv := fun ⟨k, _⟩ ↦ Subtype.ext (funext fun _ ↦ rfl)
      right_inv := fun _ ↦ Function.Embedding.ext fun _ ↦ rfl }
  rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_embedding_eq, Fintype.card_coe, hQc,
    Fintype.card_fin, Nat.descFactorial_self]

private lemma map_image_uniformOn_injTuples {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]
    (A : Finset α) (s : ℕ) (hsN : s ≤ #A) :
    (uniformOn (injTuples A s : Set (Fin s → α))).map
        (fun k : Fin s → α ↦ by classical exact Finset.univ.image k) =
      uniformOn (A.powersetCard s : Set (Finset α)) := by
  classical
  let f : (Fin s → α) → Finset α := fun k ↦ Finset.univ.image k
  have hmaps : ∀ k ∈ injTuples A s, f k ∈ A.powersetCard s := fun k hk ↦ by
    obtain ⟨hk_inj, hk_mem⟩ := mem_injTuples.mp hk
    exact Finset.mem_powersetCard.mpr ⟨fun u hu ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hu
      exact hk_mem i, by rw [Finset.card_image_of_injective _ hk_inj, Finset.card_fin]⟩
  have hcard_filter : ∀ (T : Finset (Finset α)), T ⊆ A.powersetCard s →
      #((injTuples A s).filter (fun k ↦ f k ∈ T)) = s.factorial * #T := fun T hTA ↦ by
    have hsum := Finset.sum_fiberwise_of_maps_to (s := (injTuples A s).filter (fun k ↦ f k ∈ T))
      (t := T) (g := f) (fun k hk ↦ (Finset.mem_filter.mp hk).2) (fun _ ↦ (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at hsum
    rw [← hsum]
    have hfib : ∀ Q ∈ T,
        #(((injTuples A s).filter (fun k ↦ f k ∈ T)).filter (fun k ↦ f k = Q)) =
          s.factorial := fun Q hQ ↦ by
      have hflt : ((injTuples A s).filter (fun k ↦ f k ∈ T)).filter (fun k ↦ f k = Q) =
          (injTuples A s).filter (fun k ↦ f k = Q) := by
        ext k
        simp only [Finset.mem_filter, and_assoc]
        exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, h3 ▸ hQ, h3⟩⟩
      rw [hflt]
      exact injTuples_card_fiber (hTA hQ)
    calc ∑ Q ∈ T, #(((injTuples A s).filter (fun k ↦ f k ∈ T)).filter (fun k ↦ f k = Q))
        = ∑ _Q ∈ T, s.factorial := Finset.sum_congr rfl hfib
      _ = #T * s.factorial := by rw [Finset.sum_const, smul_eq_mul]
      _ = s.factorial * #T := mul_comm _ _
  have hcard_total : #(injTuples A s) = s.factorial * #(A.powersetCard s) := by
    have hflt : (injTuples A s).filter (fun k ↦ f k ∈ A.powersetCard s) = injTuples A s :=
      Finset.filter_true_of_mem hmaps
    rw [← hflt]
    exact hcard_filter (A.powersetCard s) Subset.rfl
  apply Measure.ext
  intro T hT
  rw [Measure.map_apply_of_aemeasurable (Set.aemeasurable_uniformOn _ _) hT,
    ← uniformOn_inter_self (injTuples A s).finite_toSet,
    ← uniformOn_inter_self (A.powersetCard s).finite_toSet]
  let T' : Finset (Finset α) := (A.powersetCard s).filter fun Q ↦ Q ∈ T
  have h1 : (injTuples A s : Set (Fin s → α)) ∩ f ⁻¹' T =
      (((injTuples A s).filter fun k ↦ f k ∈ T' : Finset (Fin s → α)) : Set (Fin s → α)) := by
    ext k
    simp only [Set.mem_inter_iff, Finset.mem_coe, Set.mem_preimage, Finset.mem_filter, T']
    exact ⟨fun ⟨hk, hfk⟩ ↦ ⟨hk, hmaps k hk, hfk⟩, fun ⟨hk, _, hfk⟩ ↦ ⟨hk, hfk⟩⟩
  have h2 : (A.powersetCard s : Set (Finset α)) ∩ T = (T' : Set (Finset α)) := by
    ext Q; simp [T']
  rw [h1, h2, uniformOn_apply_finset, uniformOn_apply_finset,
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _),
    Finset.inter_eq_right.mpr (Finset.filter_subset _ _)]
  rw [hcard_filter T' (Finset.filter_subset _ _), hcard_total, Nat.cast_mul, Nat.cast_mul]
  have hfac_ne : (s.factorial : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hfac_top : (s.factorial : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hch_ne : (#(A.powersetCard s) : ℝ≥0∞) ≠ 0 := by
    rw [Finset.card_powersetCard]
    exact Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hsN)
  have hch_top : (#(A.powersetCard s) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (Or.inl hfac_ne) (Or.inl hfac_top),
    mul_assoc (s.factorial : ℝ≥0∞)⁻¹ _ _,
    mul_left_comm (#(A.powersetCard s) : ℝ≥0∞)⁻¹ (s.factorial : ℝ≥0∞) _,
    ← mul_assoc (s.factorial : ℝ≥0∞)⁻¹ (s.factorial : ℝ≥0∞) _,
    ENNReal.inv_mul_cancel hfac_ne hfac_top, one_mul]

end InjTuples

section UniformSubsetSerfling

variable {α : Type*} [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)]

/-- **Serfling sub-Gaussian MGF property on `uniformOn (A.powersetCard s)`**: for a finite
population `A` with real weights `x` bounded in `[a, b]` (`a ≤ b`) and `1 ≤ s ≤ #A`, the
centered subset sum `Q ↦ ∑ u ∈ Q, x u - s * μ` has sub-Gaussian MGF with variance proxy
`(b - a) ^ 2 * s * (1 - (s - 1) / #A) / 4`. -/
theorem powersetCard_hasSubgaussianMGF_sum_sub_mean {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) :
    HasSubgaussianMGF
      (fun Q : Finset α ↦ (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)))
      (Real.toNNReal ((b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) / 4))
      (uniformOn (A.powersetCard s : Set (Finset α))) := by
  classical
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (#A : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsA : (s : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hsN
    linarith
  have hv_nonneg : 0 ≤ (b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) / 4 := by
    positivity
  refine ⟨fun t ↦ Set.integrable_uniformOn _ _, fun t ↦ ?_⟩
  rw [mgf, Finset.integral_uniformOn_finset, smul_eq_mul, inv_mul_eq_div,
    Real.coe_toNNReal _ hv_nonneg]
  let _ : MeasurableSpace α := ⊤
  let _ : MeasurableSingletonClass α := ⟨fun _ ↦ trivial⟩
  have hmap := map_image_uniformOn_injTuples A s hsN
  have hint_eq :
      (∑ Q ∈ A.powersetCard s, Real.exp (t * ((∑ u ∈ Q, x u) -
          (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))))) / (#(A.powersetCard s) : ℝ) =
        (∑ k ∈ injTuples A s, Real.exp (t * ((∑ i : Fin s, x (k i)) -
          (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))))) / (#(injTuples A s) : ℝ) := by
    have hint_map : Integrable (fun Q : Finset α ↦ Real.exp (t * ((∑ u ∈ Q, x u) -
          (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)))))
        ((uniformOn (injTuples A s : Set (Fin s → α))).map
          (fun k : Fin s → α ↦ Finset.univ.image k)) := by
      rw [hmap]
      exact Set.integrable_uniformOn _ _
    have h1 := integral_map (Set.aemeasurable_uniformOn (injTuples A s : Set (Fin s → α))
      (fun k : Fin s → α ↦ Finset.univ.image k)) hint_map.aestronglyMeasurable
    rw [hmap, Finset.integral_uniformOn_finset, Finset.integral_uniformOn_finset] at h1
    simp only [smul_eq_mul, inv_mul_eq_div] at h1
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk_inj, _⟩ := mem_injTuples.mp hk
    congr 3
    exact Finset.sum_image (fun i _ j _ h ↦ hk_inj h)
  rw [hint_eq]
  refine (injTuples_mgf_le hs1 hsN hab hx t).trans_eq ?_
  congr 1
  ring

/-- **Serfling moment-generating function bound on `uniformOn (A.powersetCard s)`**: for a finite
population `A` with real weights `x` bounded in `[a, b]` (`a ≤ b`) and `1 ≤ s ≤ #A`,
`∫ Q, exp (t * (∑ u ∈ Q, x u - s * μ)) ∂(uniformOn (A.powersetCard s)) ≤`
`exp (t ^ 2 * (b - a) ^ 2 * s * (1 - (s - 1) / #A) / 8)`. -/
theorem powersetCard_serfling_mgf_le {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (t : ℝ) :
    ∫ Q, Real.exp (t * ((∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))))
        ∂(uniformOn (A.powersetCard s : Set (Finset α))) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) / 8) := by
  have hsg := powersetCard_hasSubgaussianMGF_sum_sub_mean hs1 hsN hab hx
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (#A : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsA : (s : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hsN
    linarith
  have hv_nonneg : 0 ≤ (b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (#A : ℝ)) / 4 := by
    positivity
  refine (hsg.mgf_le t).trans_eq ?_
  rw [Real.coe_toNNReal _ hv_nonneg]
  congr 1
  ring

private lemma serfling_tail_exp_eq {s N : ℕ} {a b r : ℝ} (hsN : s ≤ N) (hs1 : 1 ≤ s) :
    -r ^ 2 / (2 * ↑(Real.toNNReal ((b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4))) =
      -2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (N : ℝ))) := by
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsN' : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
    linarith
  rw [Real.coe_toNNReal _ (by positivity),
    show 2 * ((b - a) ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4) =
      ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (N : ℝ))) / 2 by ring,
    div_div_eq_mul_div, neg_mul]
  ring_nf

/-- **One-sided upper-tail Serfling inequality on `uniformOn (A.powersetCard s)`** (weak `≥ r`
threshold). -/
theorem powersetCard_serfling_upper_tail {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q | r ≤ (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  have h := (powersetCard_hasSubgaussianMGF_sum_sub_mean hs1 hsN hab hx).measure_ge_le hr
  rwa [serfling_tail_exp_eq hsN hs1] at h

private lemma isProbabilityMeasure_uniformOn_powersetCard {A : Finset α} {s : ℕ} (hsN : s ≤ #A) :
    IsProbabilityMeasure (uniformOn (A.powersetCard s : Set (Finset α))) := by
  have hne : (A.powersetCard s).Nonempty := by
    rw [← Finset.card_pos, Finset.card_powersetCard]
    exact Nat.choose_pos hsN
  exact isProbabilityMeasure_uniformOn (A.powersetCard s).finite_toSet hne

/-- **One-sided upper-tail Serfling inequality on `uniformOn (A.powersetCard s)`** (strict `> r`
threshold). -/
theorem powersetCard_serfling_upper_tail_lt {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q | r < (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  let _ := isProbabilityMeasure_uniformOn_powersetCard hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact powersetCard_serfling_upper_tail hs1 hsN hab hx hr

/-- **One-sided lower-tail Serfling inequality on `uniformOn (A.powersetCard s)`** (weak `≤ -r`
threshold). -/
theorem powersetCard_serfling_lower_tail {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q | (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)) ≤ -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  have h := (powersetCard_hasSubgaussianMGF_sum_sub_mean hs1 hsN hab hx).neg.measure_ge_le hr
  rw [serfling_tail_exp_eq hsN hs1] at h
  refine le_of_eq_of_le ?_ h
  congr 1; ext Q; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro hQ <;> linarith

/-- **One-sided lower-tail Serfling inequality on `uniformOn (A.powersetCard s)`** (strict `< -r`
threshold). -/
theorem powersetCard_serfling_lower_tail_lt {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q | (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)) < -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  let _ := isProbabilityMeasure_uniformOn_powersetCard hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact powersetCard_serfling_lower_tail hs1 hsN hab hx hr

/-- **Two-sided Serfling inequality on `uniformOn (A.powersetCard s)`** (weak `r ≤ |...|`
threshold). -/
theorem powersetCard_serfling_tail {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q | r ≤ |(∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  have hup := powersetCard_serfling_upper_tail hs1 hsN hab hx hr
  have hlo := powersetCard_serfling_lower_tail hs1 hsN hab hx hr
  refine (TauCeti.measureReal_le_abs_le_add (f := fun Q : Finset α ↦
    (∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)))).trans ?_
  have hlo' : (uniformOn (A.powersetCard s : Set (Finset α))).real
      {Q | r ≤ -((∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ)))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
    refine le_of_eq_of_le ?_ hlo
    congr 1; ext Q; simp only [Set.mem_ofPred_eq]; constructor <;> intro hQ <;> linarith
  linarith

/-- **Two-sided Serfling inequality on `uniformOn (A.powersetCard s)`** (strict `r < |...|`
threshold). -/
theorem powersetCard_serfling_tail_lt {A : Finset α} {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ #A) {x : α → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ u ∈ A, a ≤ x u ∧ x u ≤ b) (hr : 0 ≤ r) :
    (uniformOn (A.powersetCard s : Set (Finset α))).real
        {Q | r < |(∑ u ∈ Q, x u) - (s : ℝ) * ((∑ u ∈ A, x u) / (#A : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 * (1 - ((s : ℝ) - 1) / (#A : ℝ)))) := by
  let _ := isProbabilityMeasure_uniformOn_powersetCard hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact powersetCard_serfling_tail hs1 hsN hab hx hr

end UniformSubsetSerfling

/-! ### 3. Bridge to `TauCeti.Probability.sampleWithoutReplacement` -/

section SampleWithoutReplacementSerfling

variable {κ : Type*} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ]

omit [MeasurableSpace κ] [MeasurableSingletonClass κ] in
private lemma injTuples_univ_coe {s : ℕ} :
    (injTuples (Finset.univ : Finset κ) s : Set (Fin s → κ)) =
      {k : Fin s → κ | Function.Injective k} := by
  ext k
  simp [mem_injTuples]

/-- **Serfling sub-Gaussian MGF property for `TauCeti.Probability.sampleWithoutReplacement`**: for
a deterministic finite population `x : κ → ℝ` bounded in `[a, b]` (`a ≤ b`) and sample size
`1 ≤ s ≤ Fintype.card κ`, the centered sample sum under `sampleWithoutReplacement (Measure.dirac x)`
has sub-Gaussian MGF with variance proxy
`(b - a) ^ 2 * s * (1 - (s - 1) / Fintype.card κ) / 4`. -/
theorem sampleWithoutReplacement_hasSubgaussianMGF_sum_sub_mean {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) :
    HasSubgaussianMGF
      (fun ω : Fin s → ℝ ↦
        (∑ i : Fin s, ω i) - (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ)))
      (Real.toNNReal ((b - a) ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)) / 4))
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)) := by
  rw [TauCeti.Probability.sampleWithoutReplacement_dirac]
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsN' : (s : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hsN
    linarith
  have hv_nonneg : 0 ≤ (b - a) ^ 2 * (s : ℝ) *
      (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)) / 4 := by positivity
  have hsub : HasSubgaussianMGF
      ((fun ω : Fin s → ℝ ↦
          (∑ i : Fin s, ω i) - (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))) ∘
        (fun (k : Fin s → κ) (i : Fin s) ↦ x (k i)))
      (Real.toNNReal ((b - a) ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)) / 4))
      (uniformOn {k : Fin s → κ | Function.Injective k}) := by
    rw [← injTuples_univ_coe]
    refine ⟨fun t ↦ Set.integrable_uniformOn _ _, fun t ↦ ?_⟩
    rw [mgf, Finset.integral_uniformOn_finset, smul_eq_mul, inv_mul_eq_div,
      Real.coe_toNNReal _ hv_nonneg]
    have hmgf := injTuples_mgf_le hs1 (by rw [Finset.card_univ]; exact hsN) hab (fun k _ ↦ hx k) t
    rw [Finset.card_univ] at hmgf
    simp only [Function.comp_apply]
    refine hmgf.trans_eq ?_
    congr 1
    ring
  have hmeas_read : Measurable (fun (k : Fin s → κ) (i : Fin s) ↦ x (k i)) :=
    TauCeti.Probability.measurable_readPopulation x
  have hmeas_sum : Measurable (fun ω : Fin s → ℝ ↦
      (∑ i : Fin s, ω i) - (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))) := by fun_prop
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [integrable_map_measure (by fun_prop) hmeas_read.aemeasurable]
    exact hsub.integrable_exp_mul t
  · rw [mgf_map hmeas_read.aemeasurable (by fun_prop)]
    exact hsub.mgf_le t

/-- **Serfling moment-generating function bound for
`TauCeti.Probability.sampleWithoutReplacement`**: for a deterministic finite population `x : κ → ℝ`
bounded in `[a, b]` (`a ≤ b`) and `1 ≤ s ≤ Fintype.card κ`, the MGF of the centered sample sum is
at most `exp (t ^ 2 * (b - a) ^ 2 * s * (1 - (s - 1) / Fintype.card κ) / 8)`. -/
theorem sampleWithoutReplacement_serfling_mgf_le {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (t : ℝ) :
    ∫ ω : Fin s → ℝ, Real.exp (t * ((∑ i : Fin s, ω i) -
        (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))))
        ∂(TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)) ≤
      Real.exp (t ^ 2 * (b - a) ^ 2 * (s : ℝ) *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)) / 8) := by
  have hsg := sampleWithoutReplacement_hasSubgaussianMGF_sum_sub_mean hs1 hsN hab hx
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsN' : (s : ℝ) ≤ (Fintype.card κ : ℝ) := by exact_mod_cast hsN
    linarith
  have hv_nonneg : 0 ≤ (b - a) ^ 2 * (s : ℝ) *
      (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)) / 4 := by positivity
  refine (hsg.mgf_le t).trans_eq ?_
  rw [Real.coe_toNNReal _ hv_nonneg]
  congr 1
  ring

private lemma isProbabilityMeasure_sampleWithoutReplacement_fin {s : ℕ}
    (hsN : s ≤ Fintype.card κ) (x : κ → ℝ) :
    IsProbabilityMeasure
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)) := by
  have hcard : Fintype.card (Fin s) ≤ Fintype.card κ := by simpa using hsN
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  exact TauCeti.Probability.isProbabilityMeasure_sampleWithoutReplacement (Measure.dirac x) e

/-- **One-sided upper-tail Serfling inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (weak `≥ r` threshold). -/
theorem sampleWithoutReplacement_serfling_upper_tail {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | r ≤ (∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  have h :=
    (sampleWithoutReplacement_hasSubgaussianMGF_sum_sub_mean hs1 hsN hab hx).measure_ge_le hr
  rwa [serfling_tail_exp_eq hsN hs1] at h

/-- **One-sided upper-tail Serfling inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (strict `> r` threshold). -/
theorem sampleWithoutReplacement_serfling_upper_tail_lt {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | r < (∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  let _ := isProbabilityMeasure_sampleWithoutReplacement_fin hsN x
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact sampleWithoutReplacement_serfling_upper_tail hs1 hsN hab hx hr

/-- **One-sided lower-tail Serfling inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (weak `≤ -r` threshold). -/
theorem sampleWithoutReplacement_serfling_lower_tail {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | (∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ)) ≤ -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  have h :=
    (sampleWithoutReplacement_hasSubgaussianMGF_sum_sub_mean hs1 hsN hab hx).neg.measure_ge_le hr
  rw [serfling_tail_exp_eq hsN hs1] at h
  refine le_of_eq_of_le ?_ h
  congr 1; ext ω; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro hω <;> linarith

/-- **One-sided lower-tail Serfling inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (strict `< -r` threshold). -/
theorem sampleWithoutReplacement_serfling_lower_tail_lt {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | (∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ)) < -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  let _ := isProbabilityMeasure_sampleWithoutReplacement_fin hsN x
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact sampleWithoutReplacement_serfling_lower_tail hs1 hsN hab hx hr

/-- **Two-sided Serfling inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (weak `r ≤ |...|` threshold). -/
theorem sampleWithoutReplacement_serfling_tail {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | r ≤ |(∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  have hup := sampleWithoutReplacement_serfling_upper_tail hs1 hsN hab hx hr
  have hlo := sampleWithoutReplacement_serfling_lower_tail hs1 hsN hab hx hr
  refine (TauCeti.measureReal_le_abs_le_add (f := fun ω : Fin s → ℝ ↦
    (∑ i : Fin s, ω i) - (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ)))).trans ?_
  have hlo' :
      (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | r ≤ -((∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ)))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
    refine le_of_eq_of_le ?_ hlo
    congr 1; ext ω; simp only [Set.mem_ofPred_eq]; constructor <;> intro hω <;> linarith
  linarith

/-- **Two-sided Serfling inequality for
`TauCeti.Probability.sampleWithoutReplacement`** (strict `r < |...|` threshold). -/
theorem sampleWithoutReplacement_serfling_tail_lt {s : ℕ}
    (hs1 : 1 ≤ s) (hsN : s ≤ Fintype.card κ) {x : κ → ℝ} {a b r : ℝ} (hab : a ≤ b)
    (hx : ∀ k : κ, a ≤ x k ∧ x k ≤ b) (hr : 0 ≤ r) :
    (TauCeti.Probability.sampleWithoutReplacement (ι := Fin s) (Measure.dirac x)).real
        {ω : Fin s → ℝ | r < |(∑ i : Fin s, ω i) -
          (s : ℝ) * ((∑ k : κ, x k) / (Fintype.card κ : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (b - a) ^ 2 *
        (1 - ((s : ℝ) - 1) / (Fintype.card κ : ℝ)))) := by
  let _ := isProbabilityMeasure_sampleWithoutReplacement_fin hsN x
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact sampleWithoutReplacement_serfling_tail hs1 hsN hab hx hr

end SampleWithoutReplacementSerfling

/-! ### 4. Hypergeometric Specialization and `HasLaw` Wrappers -/

section HypergeometricSerfling

/-- **Serfling sub-Gaussian MGF property for `TauCeti.Probability.hypergeometricMeasure`**: for
`K ≤ N` and `1 ≤ s ≤ N`, the centered count `k ↦ k - s * (K / N)` under
`hypergeometricMeasure N K s` has sub-Gaussian MGF with variance proxy
`s * (1 - (s - 1) / N) / 4`. -/
theorem hypergeometricMeasure_hasSubgaussianMGF {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    HasSubgaussianMGF
      (fun k : ℕ ↦ (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)))
      (Real.toNNReal ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4))
      (TauCeti.Probability.hypergeometricMeasure N K s) := by
  classical
  let A : Finset (Fin N) := Finset.univ
  let B : Finset (Fin N) := (Finset.univ : Finset (Fin K)).map (Fin.castLEEmb hK)
  have hB_card : #B = K := by simp [B]
  have hA_card : #A = N := by simp [A]
  have hAB : A ∩ B = B := Finset.univ_inter B
  let x : Fin N → ℝ := fun i ↦ if i ∈ B then 1 else 0
  have hx : ∀ i ∈ A, (0 : ℝ) ≤ x i ∧ x i ≤ 1 := fun i _ ↦ by
    dsimp [x]; split_ifs <;> norm_num
  have hsumA : ∑ i ∈ A, x i = (K : ℝ) := by
    simp [x, A, hB_card]
  have hsumQ : ∀ Q : Finset (Fin N), ∑ i ∈ Q, x i = (#(Q ∩ B) : ℝ) := fun Q ↦ by
    simp [x]
  have hmap := Finset.map_card_inter_uniformOn_powersetCard A B s
  rw [hA_card, hAB, hB_card] at hmap
  have hsg := powersetCard_hasSubgaussianMGF_sum_sub_mean (A := A) hs1
    (by simpa [hA_card] using hsN) zero_le_one hx
  have hcomp :
      HasSubgaussianMGF
        ((fun k : ℕ ↦ (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))) ∘
          (fun Q : Finset (Fin N) ↦ #(Q ∩ B)))
        (Real.toNNReal ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4))
        (uniformOn (A.powersetCard s : Set (Finset (Fin N)))) := by
    convert hsg using 1
    · ext Q
      simp only [Function.comp_apply]
      rw [hsumQ Q, hsumA, hA_card]
    · simp [hA_card]
  have hmeas_inter : AEMeasurable (fun Q : Finset (Fin N) ↦ #(Q ∩ B))
      (uniformOn (A.powersetCard s : Set (Finset (Fin N)))) :=
    Set.aemeasurable_uniformOn _ _
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [← hmap, integrable_map_measure (by fun_prop) hmeas_inter]
    exact hcomp.integrable_exp_mul t
  · rw [← hmap, mgf_map hmeas_inter (by fun_prop)]
    exact hcomp.mgf_le t

/-- **Serfling moment-generating function bound for `TauCeti.Probability.hypergeometricMeasure`**:
for `K ≤ N` and `1 ≤ s ≤ N`,
`∫ k, exp (t * (k - s * (K / N))) ∂(hypergeometricMeasure N K s) ≤`
`exp (t ^ 2 * s * (1 - (s - 1) / N) / 8)`. -/
theorem hypergeometricMeasure_serfling_mgf_le {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) (t : ℝ) :
    ∫ k : ℕ, Real.exp (t * ((k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))))
        ∂(TauCeti.Probability.hypergeometricMeasure N K s) ≤
      Real.exp (t ^ 2 * (s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 8) := by
  have hsg := hypergeometricMeasure_hasSubgaussianMGF hK hs1 hsN
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsN' : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
    linarith
  refine (hsg.mgf_le t).trans_eq ?_
  rw [Real.coe_toNNReal _ (by positivity)]
  congr 1
  ring

private lemma serfling_hyper_tail_exp_eq {s N : ℕ} {r : ℝ} (hsN : s ≤ N) (hs1 : 1 ≤ s) :
    -r ^ 2 / (2 * ↑(Real.toNNReal ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4))) =
      -2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ))) := by
  have hfac_nonneg : 0 ≤ 1 - ((s : ℝ) - 1) / (N : ℝ) := by
    rw [sub_nonneg, div_le_one (Nat.cast_pos.mpr (by omega))]
    have hsN' : (s : ℝ) ≤ (N : ℝ) := by exact_mod_cast hsN
    linarith
  rw [Real.coe_toNNReal _ (by positivity),
    show 2 * ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4) =
      ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ))) / 2 by ring,
    div_div_eq_mul_div, neg_mul]
  ring_nf

/-- **One-sided upper-tail Serfling inequality for `TauCeti.Probability.hypergeometricMeasure`**
(weak `≥ r` threshold). -/
theorem hypergeometricMeasure_serfling_upper_tail {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | r ≤ (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  have h := (hypergeometricMeasure_hasSubgaussianMGF hK hs1 hsN).measure_ge_le hr
  rwa [serfling_hyper_tail_exp_eq hsN hs1] at h

/-- **One-sided upper-tail Serfling inequality for `TauCeti.Probability.hypergeometricMeasure`**
(strict `> r` threshold). -/
theorem hypergeometricMeasure_serfling_upper_tail_lt {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | r < (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact hypergeometricMeasure_serfling_upper_tail hK hs1 hsN hr

/-- **One-sided lower-tail Serfling inequality for `TauCeti.Probability.hypergeometricMeasure`**
(weak `≤ -r` threshold). -/
theorem hypergeometricMeasure_serfling_lower_tail {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)) ≤ -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  have h := (hypergeometricMeasure_hasSubgaussianMGF hK hs1 hsN).neg.measure_ge_le hr
  rw [serfling_hyper_tail_exp_eq hsN hs1] at h
  refine le_of_eq_of_le ?_ h
  congr 1; ext k; simp only [Set.mem_ofPred_eq, Pi.neg_apply]; constructor <;> intro hk <;> linarith

/-- **One-sided lower-tail Serfling inequality for `TauCeti.Probability.hypergeometricMeasure`**
(strict `< -r` threshold). -/
theorem hypergeometricMeasure_serfling_lower_tail_lt {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)) < -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact hypergeometricMeasure_serfling_lower_tail hK hs1 hsN hr

/-- **Two-sided Serfling inequality for `TauCeti.Probability.hypergeometricMeasure`** (weak
`r ≤ |k - s * (K / N)|` threshold). -/
theorem hypergeometricMeasure_serfling_tail {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | r ≤ |(k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  have hup := hypergeometricMeasure_serfling_upper_tail hK hs1 hsN hr
  have hlo := hypergeometricMeasure_serfling_lower_tail hK hs1 hsN hr
  refine (TauCeti.measureReal_le_abs_le_add (f := fun k : ℕ ↦
    (k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)))).trans ?_
  have hlo' :
      (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | r ≤ -((k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
    refine le_of_eq_of_le ?_ hlo
    congr 1; ext k; simp only [Set.mem_ofPred_eq]; constructor <;> intro hk <;> linarith
  linarith

/-- **Two-sided Serfling inequality for `TauCeti.Probability.hypergeometricMeasure`** (strict
`r < |k - s * (K / N)|` threshold). -/
theorem hypergeometricMeasure_serfling_tail_lt {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | r < |(k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  let _ := TauCeti.Probability.isProbabilityMeasure_hypergeometricMeasure hK hsN
  refine (measureReal_mono (fun _ h ↦ Set.mem_ofPred_eq.mpr (le_of_lt (Set.mem_ofPred_eq.mp h)))
    (measure_ne_top _ _)).trans ?_
  exact hypergeometricMeasure_serfling_tail hK hs1 hsN hr

private lemma serfling_sqrt_exponent_eq {s N : ℕ} (hs1 : 1 ≤ s) (lam : ℝ) :
    -2 * (lam * Real.sqrt s) ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ))) =
      -2 * lam ^ 2 / (1 - ((s : ℝ) - 1) / (N : ℝ)) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  rw [mul_pow, Real.sq_sqrt hs_pos.le]
  rw [show -2 * (lam ^ 2 * (s : ℝ)) = (-2 * lam ^ 2) * (s : ℝ) by ring,
    show (s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) = (1 - ((s : ℝ) - 1) / (N : ℝ)) * (s : ℝ) by ring,
    mul_div_mul_right _ _ hs_pos.ne']

/-- **Chernoff–Serfling hypergeometric inequality (`≤` form)**: for `K ≤ N`, `1 ≤ s ≤ N`, and
`0 ≤ lam`, `(hypergeometricMeasure N K s).real {k | lam * √s ≤ |k - s * (K / N)|} ≤`
`2 * exp (-2 * lam ^ 2 / (1 - (s - 1) / N))`. -/
theorem hypergeometricMeasure_chernoff_le {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | lam * Real.sqrt s ≤ |(k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (1 - ((s : ℝ) - 1) / (N : ℝ))) := by
  have h := hypergeometricMeasure_serfling_tail hK hs1 hsN (mul_nonneg hlam (Real.sqrt_nonneg s))
  rwa [serfling_sqrt_exponent_eq hs1] at h

/-- **Chernoff–Serfling hypergeometric inequality (strict `<` form)**: for `K ≤ N`, `1 ≤ s ≤ N`,
and `0 ≤ lam`, `(hypergeometricMeasure N K s).real {k | lam * √s < |k - s * (K / N)|} ≤`
`2 * exp (-2 * lam ^ 2 / (1 - (s - 1) / N))`. -/
theorem hypergeometricMeasure_chernoff_lt {N K s : ℕ}
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    (TauCeti.Probability.hypergeometricMeasure N K s).real
        {k : ℕ | lam * Real.sqrt s < |(k : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (1 - ((s : ℝ) - 1) / (N : ℝ))) := by
  have h := hypergeometricMeasure_serfling_tail_lt hK hs1 hsN (mul_nonneg hlam (Real.sqrt_nonneg s))
  rwa [serfling_sqrt_exponent_eq hs1] at h

end HypergeometricSerfling

namespace HasLaw

section HypergeometricHasLaw

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℕ} {N K s : ℕ}

/-- **Serfling sub-Gaussian MGF property via `HasLaw`**: if `X` has law
`hypergeometricMeasure N K s` with `K ≤ N` and `1 ≤ s ≤ N`, then `ω ↦ (X ω : ℝ) - s * (K / N)`
has sub-Gaussian MGF with variance proxy `s * (1 - (s - 1) / N) / 4`. -/
theorem hasSubgaussianMGF_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) :
    HasSubgaussianMGF (fun ω ↦ (X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)))
      (Real.toNNReal ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)) / 4)) μ := by
  have hsg := hypergeometricMeasure_hasSubgaussianMGF hK hs1 hsN
  rw [← hX.map_eq] at hsg
  exact hsg.of_map hX.aemeasurable

private lemma measureReal_preimage_hypergeometric {S : Set ℕ}
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ) :
    μ.real (X ⁻¹' S) = (TauCeti.Probability.hypergeometricMeasure N K s).real S := by
  rw [← hX.map_eq, Measure.real_def, Measure.real_def,
    Measure.map_apply_of_aemeasurable hX.aemeasurable (MeasurableSet.of_discrete)]

/-- **One-sided upper-tail Serfling bound via `HasLaw`** (`r ≤ X - s * (K / N)`). -/
theorem measureReal_sub_ge_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ (X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | r ≤ (k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ))}) hX).trans_le
      (hypergeometricMeasure_serfling_upper_tail hK hs1 hsN hr)

/-- **One-sided upper-tail Serfling bound via `HasLaw`** (`r < X - s * (K / N)`). -/
theorem measureReal_sub_gt_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r < (X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | r < (k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ))}) hX).trans_le
      (hypergeometricMeasure_serfling_upper_tail_lt hK hs1 hsN hr)

/-- **One-sided lower-tail Serfling bound via `HasLaw`** (`X - s * (K / N) ≤ -r`). -/
theorem measureReal_sub_le_neg_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | (X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)) ≤ -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | (k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ)) ≤ -r}) hX).trans_le
      (hypergeometricMeasure_serfling_lower_tail hK hs1 hsN hr)

/-- **One-sided lower-tail Serfling bound via `HasLaw`** (`X - s * (K / N) < -r`). -/
theorem measureReal_sub_lt_neg_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | (X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ)) < -r} ≤
      Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | (k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ)) < -r}) hX).trans_le
      (hypergeometricMeasure_serfling_lower_tail_lt hK hs1 hsN hr)

/-- **Two-sided Serfling bound via `HasLaw`** (`r ≤ |X - s * (K / N)|`). -/
theorem measureReal_abs_sub_ge_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ |(X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | r ≤ |(k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ))|}) hX).trans_le
      (hypergeometricMeasure_serfling_tail hK hs1 hsN hr)

/-- **Two-sided Serfling bound via `HasLaw`** (`r < |X - s * (K / N)|`). -/
theorem measureReal_abs_sub_gt_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r < |(X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * r ^ 2 / ((s : ℝ) * (1 - ((s : ℝ) - 1) / (N : ℝ)))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | r < |(k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ))|}) hX).trans_le
      (hypergeometricMeasure_serfling_tail_lt hK hs1 hsN hr)

/-- **Chernoff–Serfling hypergeometric inequality via `HasLaw`** (`lam * √s ≤ |X - s * (K / N)|`).
-/
theorem measureReal_abs_sub_ge_mul_sqrt_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam * Real.sqrt s ≤ |(X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (1 - ((s : ℝ) - 1) / (N : ℝ))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | lam * Real.sqrt s ≤ |(k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ))|}) hX).trans_le
      (hypergeometricMeasure_chernoff_le hK hs1 hsN hlam)

/-- **Chernoff–Serfling hypergeometric inequality via `HasLaw`** (`lam * √s < |X - s * (K / N)|`).
-/
theorem measureReal_abs_sub_gt_mul_sqrt_le_of_hypergeometric
    (hX : HasLaw X (TauCeti.Probability.hypergeometricMeasure N K s) μ)
    (hK : K ≤ N) (hs1 : 1 ≤ s) (hsN : s ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    μ.real {ω | lam * Real.sqrt s < |(X ω : ℝ) - (s : ℝ) * ((K : ℝ) / (N : ℝ))|} ≤
      2 * Real.exp (-2 * lam ^ 2 / (1 - ((s : ℝ) - 1) / (N : ℝ))) := by
  simpa only [Set.preimage, Set.mem_ofPred_eq] using
    (measureReal_preimage_hypergeometric (S := {k : ℕ | lam * Real.sqrt s < |(k : ℝ) -
      (s : ℝ) * ((K : ℝ) / (N : ℝ))|}) hX).trans_le
      (hypergeometricMeasure_chernoff_lt hK hs1 hsN hlam)

end HypergeometricHasLaw

end HasLaw

/-! ### 5. Concrete `[Nontrivial]` Witness and Strict Improvement over Replacement Hoeffding -/

section Witnesses

/-- **Concrete nontrivial witness for Serfling concentration**: for `N = 4, K = 2, s = 3, λ = 1`
on the nontrivial carrier `Fin 4`, `hypergeometricMeasure 4 2 3` has positive mass at `1`,
finite-population correction `1 - (s - 1) / N = 1 / 2 < 1`, and satisfies the Chernoff–Serfling tail
bound with rate `2 * exp (-4) < 2 * exp (-2)`, strictly improving replacement Hoeffding. -/
example :
    Nontrivial (Fin 4) ∧
      (2 : ℕ) ≤ 4 ∧ (1 : ℕ) ≤ 3 ∧ (3 : ℕ) ≤ 4 ∧
      (0 : ℝ) < (TauCeti.Probability.hypergeometricMeasure 4 2 3).real {1} ∧
      1 - ((3 : ℝ) - 1) / (4 : ℝ) = 1 / 2 ∧
      (TauCeti.Probability.hypergeometricMeasure 4 2 3).real
        {k : ℕ | (1 : ℝ) * Real.sqrt 3 < |(k : ℝ) - (3 : ℝ) * ((2 : ℝ) / (4 : ℝ))|} ≤
        2 * Real.exp (-2 * (1 : ℝ) ^ 2 / (1 - ((3 : ℝ) - 1) / (4 : ℝ))) ∧
      2 * Real.exp (-2 * (1 : ℝ) ^ 2 / (1 - ((3 : ℝ) - 1) / (4 : ℝ))) = 2 * Real.exp (-4) ∧
      2 * Real.exp (-4) < 2 * Real.exp (-2 * (1 : ℝ) ^ 2) := by
  refine ⟨inferInstance, by norm_num, by norm_num, by norm_num, ?_, by norm_num,
    hypergeometricMeasure_chernoff_lt (by norm_num) (by norm_num) (by norm_num) zero_le_one,
    ?_, ?_⟩
  · rw [TauCeti.Probability.hypergeometricMeasure_real_singleton (by norm_num)]
    norm_num
  · ring_nf
  · gcongr
    norm_num

end Witnesses

end ProbabilityTheory
