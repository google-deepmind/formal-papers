module

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import PaperLib.Combinatorics.PermutationPattern.Catalan
public import Mathlib.Algebra.Order.Antidiag.Pi
public import Mathlib.Combinatorics.Enumerative.Partition.YoungDiagram
public import Mathlib.InformationTheory.KullbackLeibler.KLFun
public import TauCeti.Combinatorics.Young.RSK
public import TauCeti.Combinatorics.Young.StandardTableau.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.List.NodupEquivFin
import TauCeti.Combinatorics.Enumerative.Partition.Conjugate
import TauCeti.Combinatorics.Young.BetaNumbers
import TauCeti.Combinatorics.Young.Diagram
import TauCeti.Combinatorics.Young.HookLength.Formula
import TauCeti.Combinatorics.Young.LongestSubsequence
import TauCeti.Combinatorics.Young.Partitions
import TauCeti.Data.Fin.StrictAnti

/-!
# Strip-Partition RSK Identities and Multinomial Stirling Asymptotics

This module develops the exact combinatorial and analytic infrastructure for counting permutations
avoiding an increasing pattern `12...k` via the Robinson--Schensted correspondence, beta-numbers,
and uniform multinomial Stirling estimates:

1. **Exact RSK and beta-number identities (`YoungDiagram`, `Equiv.Perm`)**:
   - `YoungDiagram.standardCount_transpose`: transposition invariance of `TauCeti.standardCount`.
   - `YoungDiagram.sum_sq_standardCount_colLen_le`: sums of squares of standard Young tableau
     counts over partitions of `n` with at most `d` parts equal `1 / d!` times the beta-number
     Vandermonde-squared sum over
     `Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2)`.
   - `Equiv.Perm.avoidsPattern_increasingPerm_iff_rowLen_rsk_lt` and
     `Equiv.Perm.card_avoidsFinset_increasingPerm_eq_sum_betaNumber`: via Schensted's theorem and
     conjugation, the number of `12...k`-avoiding permutations in `Perm (Fin n)` equals the
     beta-number sum for `d = k - 1`.
2. **KL-divergence estimates (`InformationTheory.klFun`)**:
   - `InformationTheory.sq_div_le_klFun` on `[0, d]` (`1 ≤ d`) and
     `InformationTheory.klFun_taylor_error` on `[-1/2, 1/2]`.
3. **Robbins--Stirling multinomial bounds and pointwise Gaussian asymptotics (`Real`)**:
   - `Real.factorial_ge_sqrt_max_mul_pow` and `Real.factorial_ge_pow_div_exp` for all `k : ℕ`.
   - `Real.multinomial_uniform_le` and `Real.multinomial_uniform_le_of_lower`: uniform
     Gaussian-tail upper bounds on `d^(-M) * M! / ∏ β_i!`.
   - `Real.tendsto_multinomial_uniform_ratio` and `Real.tendsto_multinomial_uniform_latticeRound`:
     pointwise local central limit asymptotic to
     `(2 * π)^(-(d - 1) / 2) * d^(d / 2) * exp (-(d / 2) * ∑ y_i^2)`.
4. **Concrete non-vacuity checks**: verification at `n = 3, k = 3` (`|S_3(123)| = 5`).

## Main declarations

- `YoungDiagram.standardCount_transpose`, `YoungDiagram.sum_sq_standardCount_colLen_le`
- `Equiv.Perm.avoidsPattern_increasingPerm_iff_rowLen_rsk_lt`,
  `Equiv.Perm.card_avoidsFinset_increasingPerm_eq_sum_sq_standardCount`,
  `Equiv.Perm.card_avoidsFinset_increasingPerm_eq_sum_betaNumber`,
  `Equiv.Perm.card_avoidsFinset_perm123_three`
- `InformationTheory.sq_div_le_klFun`, `InformationTheory.klFun_taylor_error`
- `Real.factorial_ge_sqrt_max_mul_pow`, `Real.factorial_ge_pow_div_exp`,
  `Real.multinomial_uniform_le`, `Real.multinomial_uniform_le_of_lower`,
  `Real.tendsto_multinomial_uniform_ratio`, `Real.zeroSumExt`, `Real.latticeRoundBeta`,
  `Real.tendsto_multinomial_uniform_latticeRound`

## References

* Miklós Bóna, *Long increasing subsequences and non-algebraicity*, arXiv:2310.13649 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Nat

namespace YoungDiagram

/-! ### Exact RSK and beta-number identities for strip partitions -/

/-- Transposing a Young diagram preserves its number of standard Young tableaux. -/
theorem standardCount_transpose (μ : YoungDiagram) :
    TauCeti.standardCount μ.transpose = TauCeti.standardCount μ := by
  rw [TauCeti.standardCount_def, TauCeti.standardCount_def]
  exact Fintype.card_congr (TauCeti.StandardYoungTableau.transposeEquiv μ).symm

private theorem sum_fin_sub_one_sub (d : ℕ) :
    ∑ j : Fin d, (d - 1 - (j : ℕ)) = d.choose 2 := by
  have hrev : ∑ j : Fin d, (d - 1 - (j : ℕ)) = ∑ j : Fin d, (j : ℕ) :=
    calc ∑ j : Fin d, (d - 1 - (j : ℕ))
        = ∑ j : Fin d, (Fin.revPerm j : ℕ) := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            have := j.isLt
            simp [Fin.val_rev]
            omega
      _ = ∑ j : Fin d, (j : ℕ) := Equiv.sum_comp Fin.revPerm (fun j : Fin d ↦ (j : ℕ))
  rw [hrev, Fin.sum_univ_eq_sum_range (fun j ↦ j) d, Finset.sum_range_id, Nat.choose_two_right]

private theorem prod_fin_lt_eq_zero_of_not_injective {d : ℕ} {β : Fin d → ℕ}
    (hβ : ¬ Function.Injective β) :
    ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 = 0 := by
  simp only [Function.Injective, not_forall] at hβ
  rcases hβ with ⟨a, b, hab, hne⟩
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · refine Finset.prod_eq_zero (Finset.mem_univ a) ?_
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hlt⟩) ?_
    simp [hab]
  · refine Finset.prod_eq_zero (Finset.mem_univ b) ?_
    refine Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩) ?_
    simp [hab]

private theorem sq_prod_fin_lt_eq_prod_offDiag {α : Type*} [LinearOrder α] [Fintype α]
    (f : α → α → ℝ) (hf : ∀ a b, f a b = f b a) :
    (∏ i : α, ∏ j : α with i < j, f i j) ^ 2 =
      ∏ p ∈ (Finset.univ : Finset α).offDiag, f p.1 p.2 := by
  classical
  let sLT : Finset (α × α) := (Finset.univ : Finset α).offDiag.filter fun p ↦ p.1 < p.2
  let sGT : Finset (α × α) := (Finset.univ : Finset α).offDiag.filter fun p ↦ p.2 < p.1
  have hdisj : Disjoint sLT sGT := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 := (Finset.mem_filter.mp hp1).2
    have h2 := (Finset.mem_filter.mp hp2).2
    exact lt_asymm h1 h2
  have hunion : (Finset.univ : Finset α).offDiag = sLT ∪ sGT := by
    ext ⟨a, b⟩
    simp only [sLT, sGT, Finset.mem_union, Finset.mem_filter, Finset.mem_offDiag,
      Finset.mem_univ, true_and]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact Or.inl ⟨hne, h⟩
      · exact Or.inr ⟨hne, h⟩
    · rintro (⟨hne, _⟩ | ⟨hne, _⟩) <;> exact hne
  have hsLT : ∏ p ∈ sLT, f p.1 p.2 = ∏ i : α, ∏ j : α with i < j, f i j := by
    let emb : (Σ _ : α, α) ↪ α × α :=
      ⟨fun q ↦ (q.1, q.2), fun q₁ q₂ h ↦ by
        cases q₁; cases q₂; simp only [Prod.mk.injEq] at h; simp [h.1, h.2]⟩
    have hs : sLT = (Finset.univ.sigma fun i : α ↦ Finset.univ.filter (fun j : α ↦ i < j)).map
        emb := by
      ext ⟨a, b⟩
      constructor
      · intro h
        rw [Finset.mem_filter, Finset.mem_offDiag] at h
        rw [Finset.mem_map]
        exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr
          ⟨Finset.mem_univ a, Finset.mem_filter.mpr ⟨Finset.mem_univ b, h.2⟩⟩, rfl⟩
      · intro h
        rw [Finset.mem_map] at h
        rcases h with ⟨⟨a', b'⟩, hmem, heq⟩
        rw [Finset.mem_sigma, Finset.mem_filter] at hmem
        have h1 : a' = a := congrArg Prod.fst heq
        have h2 : b' = b := congrArg Prod.snd heq
        subst h1; subst h2
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hmem.2.2.ne⟩, hmem.2.2⟩
    rw [hs, Finset.prod_map, Finset.prod_sigma]
    rfl
  have hsGT : ∏ p ∈ sGT, f p.1 p.2 = ∏ p ∈ sLT, f p.1 p.2 := by
    refine Finset.prod_bij (fun p _ ↦ p.swap) (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_)
      (fun q hq ↦ ?_) (fun p _ ↦ hf p.1 p.2)
    · simp only [sLT, sGT, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and] at hp ⊢
      exact ⟨hp.1.symm, hp.2⟩
    · exact Prod.swap_injective h
    · refine ⟨q.swap, ?_, Prod.swap_swap q⟩
      simp only [sLT, sGT, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
        true_and] at hq ⊢
      exact ⟨hq.1.symm, hq.2⟩
  rw [hunion, Finset.prod_union hdisj, hsGT, hsLT, sq]

private theorem prod_fin_lt_sq_comp_perm {d : ℕ} (β : Fin d → ℕ) (τ : Equiv.Perm (Fin d)) :
    ∏ i : Fin d, ∏ j : Fin d with i < j, ((β (τ i) : ℝ) - (β (τ j) : ℝ)) ^ 2 =
      ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 := by
  have hnonneg₁ :
      0 ≤ ∏ i : Fin d, ∏ j : Fin d with i < j, ((β (τ i) : ℝ) - (β (τ j) : ℝ)) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  have hnonneg₂ :
      0 ≤ ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 :=
    Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _
  refine (sq_eq_sq₀ hnonneg₁ hnonneg₂).mp ?_
  rw [sq_prod_fin_lt_eq_prod_offDiag _ (fun a b ↦ by ring),
    sq_prod_fin_lt_eq_prod_offDiag _ (fun a b ↦ by ring)]
  refine Finset.prod_bij (fun p _ ↦ (τ p.1, τ p.2)) (fun p hp ↦ ?_)
    (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hp ⊢
    exact fun h ↦ hp (τ.injective h)
  · simp only [Prod.mk.injEq] at h
    exact Prod.ext (τ.injective h.1) (τ.injective h.2)
  · refine ⟨(τ.symm q.1, τ.symm q.2), ?_, ?_⟩
    · simp only [Finset.mem_offDiag, Finset.mem_univ, true_and] at hq ⊢
      exact fun h ↦ hq (τ.symm.injective h)
    · ext <;> simp

private noncomputable def betaNumber_perm_equiv {d n : ℕ} :
    {μ : n.Partition // (ofPartition μ).colLen 0 ≤ d} × Equiv.Perm (Fin d) ≃
      {β : Fin d → ℕ // Function.Injective β ∧ ∑ i : Fin d, β i = n + d.choose 2} where
  toFun p :=
    ⟨fun i ↦ (ofPartition p.1.val).betaNumber d (p.2.symm i),
      fun i j h ↦ p.2.symm.injective (Fin.ext ((ofPartition p.1.val).injOn_betaNumber d
        (Set.mem_Iio.mpr (p.2.symm i).isLt) (Set.mem_Iio.mpr (p.2.symm j).isLt) h)),
      by
        have hsum : ∑ i : Fin d, (ofPartition p.1.val).betaNumber d (p.2.symm i) =
            ∑ j : Fin d, (ofPartition p.1.val).betaNumber d j :=
          Equiv.sum_comp p.2.symm (fun j : Fin d ↦ (ofPartition p.1.val).betaNumber d j)
        rw [hsum, sum_betaNumber _ p.1.property, card_ofPartition, sum_fin_sub_one_sub]⟩
  invFun q :=
    let τ := Tuple.sortDesc q.val
    have hη : StrictAnti (q.val ∘ τ) := q.property.1.strictAnti_sortDesc
    let hEx := exists_eq_betaNumber_of_strictAnti hη
    let ν := Classical.choose hEx
    have hν : ν.colLen 0 ≤ d ∧ ∀ j : Fin d, ν.betaNumber d j = (q.val ∘ τ) j :=
      Classical.choose_spec hEx
    have hcard : ν.card = n := by
      have hsum := sum_betaNumber ν hν.1
      have hsumη : ∑ j : Fin d, (q.val ∘ τ) j = n + d.choose 2 := by
        calc ∑ j : Fin d, (q.val ∘ τ) j = ∑ i : Fin d, q.val i := Equiv.sum_comp τ q.val
          _ = n + d.choose 2 := q.property.2
      simp_rw [hν.2] at hsum
      rw [hsumη, sum_fin_sub_one_sub] at hsum
      omega
    (⟨ν.toPartition hcard, by rw [ofPartition_toPartition]; exact hν.1⟩, τ)
  left_inv p := by
    rcases p with ⟨⟨μ, hμ⟩, τ⟩
    dsimp only
    let β : Fin d → ℕ := fun i ↦ (ofPartition μ).betaNumber d (τ.symm i)
    have hinj : Function.Injective β := fun i j h ↦
      τ.symm.injective (Fin.ext ((ofPartition μ).injOn_betaNumber d
        (Set.mem_Iio.mpr (τ.symm i).isLt) (Set.mem_Iio.mpr (τ.symm j).isLt) h))
    have hanti₁ : StrictAnti (β ∘ Tuple.sortDesc β) := hinj.strictAnti_sortDesc
    have hanti₂ : StrictAnti (β ∘ τ) := by
      have hcomp : β ∘ τ = fun j : Fin d ↦ (ofPartition μ).betaNumber d j := by
        ext j; simp [β]
      rw [hcomp]
      exact (ofPartition μ).strictAnti_betaNumber d
    have hτ : Tuple.sortDesc β = τ := StrictAnti.perm_eq hanti₁ hanti₂
    have hν := Classical.choose_spec (exists_eq_betaNumber_of_strictAnti hinj.strictAnti_sortDesc)
    set ν := Classical.choose (exists_eq_betaNumber_of_strictAnti hinj.strictAnti_sortDesc)
    have hν_eq : ν = ofPartition μ := by
      refine eq_of_betaNumber_eq hν.1 hμ fun i hi ↦ ?_
      have h := hν.2 ⟨i, hi⟩
      dsimp only [Function.comp_apply] at h
      rw [h, hτ]
      simp [β]
    refine Prod.ext (Subtype.ext ?_) hτ
    apply ofPartition_injective
    rw [ofPartition_toPartition]
    exact hν_eq
  right_inv q := by
    rcases q with ⟨β, hβ, hsum⟩
    dsimp only
    let τ := Tuple.sortDesc β
    have hν := Classical.choose_spec (exists_eq_betaNumber_of_strictAnti hβ.strictAnti_sortDesc)
    apply Subtype.ext
    funext i
    dsimp only
    rw [ofPartition_toPartition]
    have h := hν.2 (τ.symm i)
    dsimp only [Function.comp_apply] at h
    rw [h]
    simp [τ]

/-- For any `d, n : ℕ`, the sum of squares of `TauCeti.standardCount (ofPartition μ)` over all
partitions `μ` of `n` with at most `d` parts equals `1 / d!` times the Vandermonde-squared
beta-number sum over tuples `β : Fin d → ℕ` summing to `n + d.choose 2`. -/
theorem sum_sq_standardCount_colLen_le (d n : ℕ) :
    ∑ μ : n.Partition with (ofPartition μ).colLen 0 ≤ d,
        (TauCeti.standardCount (ofPartition μ) : ℝ) ^ 2 =
      (1 / (d.factorial : ℝ)) *
        ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2),
          ((n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) ^ 2 *
            ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 := by
  classical
  let g : (Fin d → ℕ) → ℝ := fun β ↦
    ((n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) ^ 2 *
      ∏ i : Fin d, ∏ j : Fin d with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2
  change ∑ μ : n.Partition with (ofPartition μ).colLen 0 ≤ d,
      (TauCeti.standardCount (ofPartition μ) : ℝ) ^ 2 =
    (1 / (d.factorial : ℝ)) *
      ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2), g β
  have hfilter :
      ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2), g β =
        ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2)).filter
          Function.Injective, g β := by
    rw [Finset.sum_filter_of_ne]
    intro β _ hne
    by_contra hnot
    apply hne
    dsimp only [g]
    rw [prod_fin_lt_eq_zero_of_not_injective hnot, mul_zero]
  have hsingle : ∀ (μ : n.Partition) (hμ : (ofPartition μ).colLen 0 ≤ d)
      (τ : Equiv.Perm (Fin d)),
      g (fun i ↦ (ofPartition μ).betaNumber d (τ.symm i)) =
        (TauCeti.standardCount (ofPartition μ) : ℝ) ^ 2 := by
    intro μ hμ τ
    let η : Fin d → ℕ := fun j ↦ (ofPartition μ).betaNumber d j
    have hform := TauCeti.standardCount_mul_prod_factorial_betaNumber (ofPartition μ) hμ
    rw [card_ofPartition] at hform
    have hformR :
        (TauCeti.standardCount (ofPartition μ) : ℝ) * ∏ j : Fin d, ((η j).factorial : ℝ) =
          (n.factorial : ℝ) * ∏ i : Fin d, ∏ j : Fin d with i < j,
            ((η i : ℝ) - (η j : ℝ)) := by
      have hcast := congrArg (Nat.cast : ℕ → ℝ) hform
      simp only [Nat.cast_mul, Nat.cast_prod] at hcast
      rw [← Fin.prod_univ_eq_prod_range
        (fun j ↦ (((ofPartition μ).betaNumber d j).factorial : ℝ)) d] at hcast
      have hV :
          ((∏ k ∈ Finset.range d, ∏ l ∈ Finset.Ico (k + 1) d,
            ((ofPartition μ).betaNumber d k - (ofPartition μ).betaNumber d l) : ℕ) : ℝ) =
            ∏ i : Fin d, ∏ j : Fin d with i < j, ((η i : ℝ) - (η j : ℝ)) := by
        rw [Nat.cast_prod, ← Fin.prod_univ_eq_prod_range _ d]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Nat.cast_prod]
        refine Finset.prod_bij (fun l hl ↦ ⟨l, (Finset.mem_Ico.mp hl).2⟩) (fun l hl ↦ ?_)
          (fun l₁ _ l₂ _ h ↦ by simpa using congrArg Fin.val h) (fun j hj ↦ ?_)
          (fun l hl ↦ ?_)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
          exact (Finset.mem_Ico.mp hl).1
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hj
          exact ⟨j.val, Finset.mem_Ico.mpr ⟨hj, j.isLt⟩, rfl⟩
        · have hle : (ofPartition μ).betaNumber d l ≤ (ofPartition μ).betaNumber d (i : ℕ) :=
            ((ofPartition μ).betaNumber_lt_betaNumber
              (Finset.mem_Ico.mp hl).1 (Finset.mem_Ico.mp hl).2).le
          rw [Nat.cast_sub hle]
      rw [← hV]
      simpa only [Nat.cast_prod] using hcast
    have hprod_ne : (∏ j : Fin d, ((η j).factorial : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hsc :
        (TauCeti.standardCount (ofPartition μ) : ℝ) ^ 2 =
          ((n.factorial : ℝ) / ∏ j : Fin d, ((η j).factorial : ℝ)) ^ 2 *
            ∏ i : Fin d, ∏ j : Fin d with i < j, ((η i : ℝ) - (η j : ℝ)) ^ 2 := by
      have hsc1 :
          (TauCeti.standardCount (ofPartition μ) : ℝ) =
            ((n.factorial : ℝ) / ∏ j : Fin d, ((η j).factorial : ℝ)) *
              ∏ i : Fin d, ∏ j : Fin d with i < j, ((η i : ℝ) - (η j : ℝ)) := by
        rw [div_mul_eq_mul_div, eq_div_iff hprod_ne]
        exact hformR
      rw [hsc1, mul_pow]
      congr 1
      rw [← Finset.prod_pow]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Finset.prod_pow]
    rw [hsc]
    dsimp only [g]
    have hfac :
        ∏ i : Fin d, (((η (τ.symm i)).factorial : ℝ)) = ∏ j : Fin d, ((η j).factorial : ℝ) :=
      Equiv.prod_comp τ.symm (fun j : Fin d ↦ ((η j).factorial : ℝ))
    have hvan :
        ∏ i : Fin d, ∏ j : Fin d with i < j, ((η (τ.symm i) : ℝ) - (η (τ.symm j) : ℝ)) ^ 2 =
          ∏ i : Fin d, ∏ j : Fin d with i < j, ((η i : ℝ) - (η j : ℝ)) ^ 2 :=
      prod_fin_lt_sq_comp_perm η τ.symm
    rw [hfac, hvan]
  rw [hfilter]
  have hbij :
      ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2)).filter
          Function.Injective, g β =
        (d.factorial : ℝ) *
          ∑ μ : n.Partition with (ofPartition μ).colLen 0 ≤ d,
            (TauCeti.standardCount (ofPartition μ) : ℝ) ^ 2 := by
    have hsum_eq :
        ∑ β ∈ (Finset.piAntidiag (Finset.univ : Finset (Fin d)) (n + d.choose 2)).filter
            Function.Injective, g β =
          ∑ p : {μ : n.Partition // (ofPartition μ).colLen 0 ≤ d} × Equiv.Perm (Fin d),
            g (betaNumber_perm_equiv p).val := by
      refine Finset.sum_bij'
        (fun β hβ ↦ betaNumber_perm_equiv.symm
          ⟨β, (Finset.mem_filter.mp hβ).2,
            (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hβ).1).1⟩)
        (fun p _ ↦ (betaNumber_perm_equiv p).val)
        (fun β hβ ↦ Finset.mem_univ _)
        (fun p _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_piAntidiag.mpr ⟨(betaNumber_perm_equiv p).property.2, fun i _ ↦
              Finset.mem_univ i⟩,
            (betaNumber_perm_equiv p).property.1⟩)
        (fun β hβ ↦ by simp)
        (fun p _ ↦ by simp)
        (fun β hβ ↦ by
          have h := congrArg Subtype.val
            (betaNumber_perm_equiv.apply_symm_apply
              ⟨β, (Finset.mem_filter.mp hβ).2,
                (Finset.mem_piAntidiag.mp (Finset.mem_filter.mp hβ).1).1⟩)
          dsimp only at h
          rw [h])
    rw [hsum_eq, Fintype.sum_prod_type]
    have hinner : ∀ x : {μ : n.Partition // (ofPartition μ).colLen 0 ≤ d},
        ∑ τ : Equiv.Perm (Fin d), g (betaNumber_perm_equiv (x, τ)).val =
          (d.factorial : ℝ) * (TauCeti.standardCount (ofPartition x.val) : ℝ) ^ 2 := by
      intro ⟨μ, hμ⟩
      simp_rw [show ∀ τ : Equiv.Perm (Fin d),
          g (betaNumber_perm_equiv (⟨μ, hμ⟩, τ)).val =
            (TauCeti.standardCount (ofPartition μ) : ℝ) ^ 2 from
          fun τ ↦ hsingle μ hμ τ]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    simp_rw [hinner, ← Finset.mul_sum]
    congr 1
    refine Finset.sum_bij (fun (x : {μ : n.Partition // (ofPartition μ).colLen 0 ≤ d}) _ ↦ x.val)
      (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
      (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
      (fun μ hμ ↦ ⟨⟨μ, (Finset.mem_filter.mp hμ).2⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, ← mul_assoc, one_div,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]

end YoungDiagram

namespace Equiv.Perm

/-! ### Increasing-pattern avoidance via RSK and conjugate beta-numbers -/

private theorem containsPattern_increasingPerm_iff_exists_sortedLT_sublist {k n : ℕ} (hk : 0 < k)
    (σ : Perm (Fin n)) :
    σ.ContainsPattern (PatternPerm.increasingPerm k hk) ↔
      ∃ s : List (Fin n), List.Sublist s (List.ofFn σ) ∧ s.SortedLT ∧ s.length = k := by
  rw [containsPattern_iff_exists_orderEmbedding]
  set π := PatternPerm.increasingPerm k hk
  have hsz : π.size = k := PatternPerm.size_increasingPerm k hk
  let iso : Fin π.size ≃o Fin k := Fin.castOrderIso hsz
  have hperm : ∀ i j : Fin π.size, π.perm i < π.perm j ↔ i < j := fun i j ↦ by
    rw [PatternPerm.perm_increasingPerm k hk, Equiv.Perm.one_apply, Equiv.Perm.one_apply]
  constructor
  · rintro ⟨e, hiso⟩
    let e' : Fin k ↪o Fin n := iso.symm.toOrderEmbedding.trans e
    have hsm : StrictMono (fun i : Fin k ↦ σ (e' i)) := fun i j hij ↦
      (((isOrderIsomorphic_def _ _).mp hiso (iso.symm i) (iso.symm j)).trans
        (hperm _ _)).mpr (iso.symm.lt_iff_lt.mpr hij)
    refine ⟨List.ofFn (fun i : Fin k ↦ σ (e' i)), ?_, List.sortedLT_ofFn_iff.mpr hsm,
      List.length_ofFn⟩
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    refine ⟨OrderEmbedding.ofStrictMono
        (fun ix ↦ ⟨(e' ⟨ix.val, by simpa using ix.isLt⟩).val, by simp⟩)
        (fun a b hab ↦ Fin.mk_lt_mk.mpr (e'.strictMono (Fin.mk_lt_mk.mpr hab))),
      fun ix ↦ by
        rw [List.get_eq_getElem, List.get_eq_getElem, List.getElem_ofFn, List.getElem_ofFn]
        exact congrArg σ (Fin.ext rfl)⟩
  · rintro ⟨s, hs, hsort, hlen⟩
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq] at hs
    rcases hs with ⟨f, hf⟩
    let e : Fin π.size ↪o Fin n := OrderEmbedding.ofStrictMono
      (fun t ↦ ⟨(f ⟨(iso t).val, by omega⟩).val, by
        have := (f ⟨(iso t).val, by omega⟩).isLt
        simpa using this⟩)
      (fun a b hab ↦ Fin.mk_lt_mk.mpr (f.strictMono (Fin.mk_lt_mk.mpr (iso.lt_iff_lt.mpr hab))))
    refine ⟨e, (isOrderIsomorphic_def _ _).mpr fun i j ↦ ?_⟩
    have heq : ∀ t : Fin π.size, σ (e t) = s.get ⟨(iso t).val, by omega⟩ := fun t ↦ by
      refine Eq.trans ?_ (hf ⟨(iso t).val, by omega⟩).symm
      rw [List.get_eq_getElem, List.getElem_ofFn]
      rfl
    rw [heq i, heq j, hperm i j]
    have hsm : StrictMono s.get := List.sortedLT_iff_strictMono_get.mp hsort
    exact hsm.lt_iff_lt.trans (Fin.mk_lt_mk.trans (Fin.lt_def.symm.trans iso.lt_iff_lt))

/-- A permutation `σ : Perm (Fin n)` avoids the increasing pattern `12...k` if and only if the
first row of its RSK shape has length strictly less than `k`. -/
theorem avoidsPattern_increasingPerm_iff_rowLen_rsk_lt {k n : ℕ} (hk : 0 < k)
    (σ : Perm (Fin n)) :
    σ.AvoidsPattern (PatternPerm.increasingPerm k hk) ↔
      (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 < k := by
  rw [avoidsPattern_iff, containsPattern_increasingPerm_iff_exists_sortedLT_sublist hk σ,
    TauCeti.exists_sortedLT_sublist_length_iff_le_length_headD_robinsonSchensted_fst
      (List.ofFn σ) (List.nodup_ofFn.mpr σ.injective) k]
  have hhead : ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length =
      (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 := by
    have hlen := congrArg (fun l : List ℕ ↦ l.headD 0) (rowLens_ofPartition_rsk_apply σ)
    have hgetD : (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLens.headD 0 =
        (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLen 0 := by
      rw [← YoungDiagram.getD_rowLens _ 0]
      cases (YoungDiagram.ofPartition (TauCeti.rsk n σ).1).rowLens <;> rfl
    have hmap : ((TauCeti.robinsonSchensted (List.ofFn σ)).1.map List.length).headD 0 =
        ((TauCeti.robinsonSchensted (List.ofFn σ)).1.headD []).length := by
      cases (TauCeti.robinsonSchensted (List.ofFn σ)).1 <;> rfl
    exact hmap.symm.trans (hlen.symm.trans hgetD)
  rw [hhead, not_le]

private theorem sigma_subtype_eq {α : Type*} {P : α → Prop} {F : α → Type*}
    {x : {a // P a}} {fx : F x.val} {z : Σ a, F a} (hz : z = ⟨x.val, fx⟩) (hp : P z.1) :
    (⟨⟨z.1, hp⟩, z.2⟩ : Σ y : {a // P a}, F y.val) = ⟨x, fx⟩ := by
  rcases x with ⟨a, ha⟩
  subst hz
  rfl

/-- The cardinality of `avoidsFinset n (PatternPerm.increasingPerm k hk)` equals the sum of
squares of `TauCeti.standardCount (YoungDiagram.ofPartition μ)` over partitions `μ` of `n` with
at most `k - 1` parts. -/
theorem card_avoidsFinset_increasingPerm_eq_sum_sq_standardCount {k n : ℕ} (hk : 0 < k) :
    ((avoidsFinset n (PatternPerm.increasingPerm k hk)).card : ℝ) =
      ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).colLen 0 ≤ k - 1,
        (TauCeti.standardCount (YoungDiagram.ofPartition μ) : ℝ) ^ 2 := by
  classical
  have hcardNat : (avoidsFinset n (PatternPerm.increasingPerm k hk)).card =
      ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).colLen 0 ≤ k - 1,
        TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
    have hcol : ∀ μ : n.Partition,
        (YoungDiagram.ofPartition μ).rowLen 0 < k ↔
          (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ k - 1 := fun μ ↦ by
      rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.colLen_transpose]
      omega
    have h1 : (avoidsFinset n (PatternPerm.increasingPerm k hk)).card =
        Fintype.card {σ : Perm (Fin n) //
          (YoungDiagram.ofPartition (TauCeti.rsk n σ).1.conjugate).colLen 0 ≤ k - 1} := by
      rw [avoidsFinset_def, Fintype.card_subtype]
      congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [avoidsPattern_increasingPerm_iff_rowLen_rsk_lt hk σ, hcol]
    have heq :
        {σ : Perm (Fin n) //
            (YoungDiagram.ofPartition (TauCeti.rsk n σ).1.conjugate).colLen 0 ≤ k - 1} ≃
          Σ μ : {μ : n.Partition // (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ k - 1},
            TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.val) ×
              TauCeti.StandardYoungTableau (YoungDiagram.ofPartition μ.val) :=
      { toFun := fun σ ↦ ⟨⟨(TauCeti.rsk n σ.val).1, σ.property⟩, (TauCeti.rsk n σ.val).2⟩
        invFun := fun x ↦ ⟨(TauCeti.rsk n).symm ⟨x.1.val, x.2⟩, by
          rw [Equiv.apply_symm_apply]
          exact x.1.property⟩
        left_inv := fun σ ↦ Subtype.ext ((TauCeti.rsk n).symm_apply_apply σ.val)
        right_inv := fun ⟨μ, PQ⟩ ↦
          sigma_subtype_eq ((TauCeti.rsk n).apply_symm_apply ⟨μ.val, PQ⟩) _ }
    have h2 : Fintype.card {σ : Perm (Fin n) //
          (YoungDiagram.ofPartition (TauCeti.rsk n σ).1.conjugate).colLen 0 ≤ k - 1} =
        ∑ μ : n.Partition with (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ k - 1,
          TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
      rw [Fintype.card_congr heq, Fintype.card_sigma]
      simp_rw [Fintype.card_prod, ← TauCeti.standardCount_def, ← sq]
      refine Finset.sum_bij (fun (x : {μ : n.Partition //
            (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ k - 1}) _ ↦ x.val)
        (fun x _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩)
        (fun x₁ _ x₂ _ h ↦ Subtype.ext h)
        (fun μ hμ ↦ ⟨⟨μ, (Finset.mem_filter.mp hμ).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    have h3 :
        ∑ μ : n.Partition with (YoungDiagram.ofPartition μ.conjugate).colLen 0 ≤ k - 1,
            TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 =
          ∑ μ : n.Partition with (YoungDiagram.ofPartition μ).colLen 0 ≤ k - 1,
            TauCeti.standardCount (YoungDiagram.ofPartition μ) ^ 2 := by
      refine Finset.sum_bij (fun μ _ ↦ μ.conjugate) (fun μ hμ ↦ ?_) (fun μ₁ _ μ₂ _ h ↦ ?_)
        (fun μ hμ ↦ ⟨μ.conjugate, ?_, Nat.Partition.conjugate_conjugate μ⟩) (fun μ _ ↦ ?_)
      · simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hμ
      · simpa only [Nat.Partition.conjugate_conjugate] using congrArg Nat.Partition.conjugate h
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Nat.Partition.conjugate_conjugate] at hμ ⊢
        exact hμ
      · rw [YoungDiagram.ofPartition_conjugate, YoungDiagram.standardCount_transpose]
    rw [h1, h2, h3]
  exact_mod_cast hcardNat

/-- **Exact RSK and beta-number formula for `12...k`-avoiding permutations**: for `k ≥ 2` and
`d = k - 1`, the number of `12...k`-avoiding permutations in `Perm (Fin n)` equals `1 / d!` times
the beta-number Vandermonde-squared sum over `Finset.piAntidiag univ (n + d.choose 2)`. -/
theorem card_avoidsFinset_increasingPerm_eq_sum_betaNumber {k n : ℕ} (hk : 2 ≤ k) :
    ((avoidsFinset n (PatternPerm.increasingPerm k (by omega))).card : ℝ) =
      (1 / ((k - 1).factorial : ℝ)) *
        ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin (k - 1)))
            (n + (k - 1).choose 2),
          ((n.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) ^ 2 *
            ∏ i : Fin (k - 1), ∏ j : Fin (k - 1) with i < j,
              ((β i : ℝ) - (β j : ℝ)) ^ 2 := by
  rw [card_avoidsFinset_increasingPerm_eq_sum_sq_standardCount (by omega),
    YoungDiagram.sum_sq_standardCount_colLen_le (k - 1) n]

/-- Non-vacuity witness at `n = 3, k = 3`: `|S_3(123)| = 5`. -/
theorem card_avoidsFinset_perm123_three :
    (avoidsFinset 3 PatternPerm.perm123).card = 5 := by
  decide

/-- Concrete check of the beta-number identity at `n = 3, k = 3` (`d = 2`). -/
theorem card_avoidsFinset_perm123_three_betaNumber :
    (1 / ((2 : ℕ).factorial : ℝ)) *
      ∑ β ∈ Finset.piAntidiag (Finset.univ : Finset (Fin 2)) (3 + (2 : ℕ).choose 2),
        (((3 : ℕ).factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)) ^ 2 *
          ∏ i : Fin 2, ∏ j : Fin 2 with i < j, ((β i : ℝ) - (β j : ℝ)) ^ 2 = 5 := by
  have h := card_avoidsFinset_increasingPerm_eq_sum_betaNumber (k := 3) (n := 3) (by omega)
  have h123 : PatternPerm.increasingPerm 3 (by omega) = PatternPerm.perm123 := rfl
  rw [h123, card_avoidsFinset_perm123_three] at h
  simpa using h.symm

end Equiv.Perm

namespace InformationTheory

open Real Filter Set Topology

/-! ### Kullback--Leibler divergence bounds -/

/-- **Quadratic lower bound for `InformationTheory.klFun`**: for all `d ≥ 1` and `u ∈ [0, d]`,
`(u - 1) ^ 2 / (2 * d) ≤ klFun u`. -/
theorem sq_div_le_klFun {d u : ℝ} (hd : 1 ≤ d) (hu : u ∈ Icc (0 : ℝ) d) :
    (u - 1) ^ 2 / (2 * d) ≤ klFun u := by
  have hd_pos : 0 < d := lt_of_lt_of_le zero_lt_one hd
  rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
  · rw [klFun_zero, zero_sub, neg_sq, one_pow]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  · let f : ℝ → ℝ := fun t ↦ klFun t - (t - 1) ^ 2 / (2 * d)
    let g : ℝ → ℝ := fun t ↦ log t - (t - 1) / d
    have hf_deriv : ∀ t : ℝ, t ≠ 0 → HasDerivAt f (g t) t := fun t ht ↦ by
      have hquad := (((hasDerivAt_id t).sub_const 1).pow 2).div_const (2 * d)
      convert (hasDerivAt_klFun ht).sub hquad using 1
      · rfl
      · dsimp only [g, id]; field_simp [hd_pos.ne']; ring
    have hg_mono : MonotoneOn g (Ioc 0 d) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun t ↦ t⁻¹ - 1 / d)
        (convex_Ioc 0 d) ?_ ?_ ?_
      · exact (continuousOn_log.mono (show Ioc 0 d ⊆ {0}ᶜ from fun _ ht ↦ ht.1.ne')).sub
          ((continuousOn_id.sub continuousOn_const).div_const d)
      · intro t ht
        rw [interior_Ioc] at ht
        have hr : HasDerivAt (fun x : ℝ ↦ (x - 1) / d) (1 / d) t := by
          simpa using ((hasDerivAt_id t).sub_const 1).div_const d
        exact ((hasDerivAt_log ht.1.ne').sub hr).hasDerivWithinAt
      · intro t ht
        rw [interior_Ioc] at ht
        have hle : 1 / d ≤ 1 / t := one_div_le_one_div_of_le ht.1 ht.2.le
        rw [one_div t] at hle
        linarith
    have h1_mem : (1 : ℝ) ∈ Ioc 0 d := ⟨zero_lt_one, hd⟩
    have hg1 : g 1 = 0 := by simp [g]
    have hf1 : f 1 = 0 := by simp [f, klFun_one]
    have hkl_cont : ∀ s : Set ℝ, ContinuousOn f s := fun _ ↦
      continuous_klFun.continuousOn.sub
        (((continuousOn_id.sub continuousOn_const).pow 2).div_const (2 * d))
    rcases le_or_gt u 1 with hu1 | hu1
    · have hf_anti : AntitoneOn f (Ioc 0 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := g) (convex_Ioc 0 1)
          (hkl_cont (Ioc 0 1)) ?_ ?_
        · intro t ht; rw [interior_Ioc] at ht; exact (hf_deriv t ht.1.ne').hasDerivWithinAt
        · intro t ht
          rw [interior_Ioc] at ht
          linarith [hg_mono ⟨ht.1, ht.2.le.trans hd⟩ h1_mem ht.2.le, hg1]
      linarith [hf_anti ⟨hu_pos, hu1⟩ ⟨zero_lt_one, le_rfl⟩ hu1, hf1]
    · have hf_mono : MonotoneOn f (Icc 1 d) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := g) (convex_Icc 1 d)
          (hkl_cont (Icc 1 d)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          exact (hf_deriv t (lt_trans zero_lt_one ht.1).ne').hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          linarith [hg_mono h1_mem ⟨lt_trans zero_lt_one ht.1, ht.2.le⟩ ht.1.le, hg1]
      linarith [hf_mono ⟨le_rfl, hd⟩ ⟨hu1.le, hu.2⟩ hu1.le, hf1]

/-- **Cubic Taylor error bound for `InformationTheory.klFun` around `1`**: whenever `|u| ≤ 1 / 2`,
`|klFun (1 + u) - u ^ 2 / 2| ≤ |u| ^ 3`. -/
theorem klFun_taylor_error {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |klFun (1 + u) - u ^ 2 / 2| ≤ |u| ^ 3 := by
  rw [abs_le] at hu
  let g : ℝ → ℝ := fun t ↦ klFun (1 + t) - t ^ 2 / 2
  have hg_deriv : ∀ t ∈ Icc (-(1 / 2) : ℝ) (1 / 2), HasDerivAt g (log (1 + t) - t) t := by
    intro t ht
    have hkl := (hasDerivAt_klFun (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne').comp t
      ((hasDerivAt_id t).const_add 1)
    have hsq := (hasDerivAt_pow 2 t).div_const 2
    convert hkl.sub hsq using 1
    · ext x; simp [g]
    · norm_num
  have hg_cont : ContinuousOn g (Icc (-(1 / 2) : ℝ) (1 / 2)) :=
    (continuous_klFun.comp (continuous_const.add continuous_id)).continuousOn.sub
      ((continuousOn_id.pow 2).div_const 2)
  have hg_anti : AntitoneOn g (Icc (-(1 / 2) : ℝ) (1 / 2)) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun t ↦ log (1 + t) - t)
      (convex_Icc _ _) hg_cont ?_ ?_
    · intro t ht; rw [interior_Icc] at ht; exact (hg_deriv t ⟨ht.1.le, ht.2.le⟩).hasDerivWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      linarith [log_le_sub_one_of_pos (by linarith [ht.1] : (0 : ℝ) < 1 + t)]
  have hg0 : g 0 = 0 := by simp [g, klFun_one]
  rcases le_or_gt 0 u with hu0 | hu0
  · have hub : g u ≤ |u| ^ 3 := by
      have hle : g u ≤ g 0 := hg_anti ⟨by linarith, by linarith⟩ hu hu0
      have hnonneg : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
      linarith [hg0]
    have hlb : -(|u| ^ 3) ≤ g u := by
      let f : ℝ → ℝ := fun t ↦ g t + t ^ 3
      let f' : ℝ → ℝ := fun t ↦ log (1 + t) - t + 3 * t ^ 2
      have hf'_mono : MonotoneOn f' (Icc 0 (1 / 2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun t ↦ (1 + t)⁻¹ * 1 - 1 + 3 * (2 * t ^ 1)) (convex_Icc _ _) ?_ ?_ ?_
        · refine (ContinuousOn.sub ?_ continuousOn_id).add
            (continuousOn_const.mul (continuousOn_id.pow 2))
          exact continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
        · intro t ht
          rw [interior_Icc] at ht
          have h1 : HasDerivAt (fun x : ℝ ↦ log (1 + x)) ((1 + t)⁻¹ * 1) t :=
            (hasDerivAt_log (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne').comp t
              ((hasDerivAt_id t).const_add 1)
          have h2 : HasDerivAt (fun x : ℝ ↦ 3 * x ^ 2) (3 * (2 * t ^ 1)) t := by
            simpa using (hasDerivAt_pow 2 t).const_mul 3
          exact ((h1.sub (hasDerivAt_id t)).add h2).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hpos : 0 < 1 + t := by linarith [ht.1]
          rw [show (1 + t)⁻¹ * 1 - 1 + 3 * (2 * t ^ 1) =
            t * (5 + 6 * t) / (1 + t) by field_simp [hpos.ne']; ring]
          exact div_nonneg (by nlinarith [ht.1]) hpos.le
      have hf_mono : MonotoneOn f (Icc 0 (1 / 2)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc _ _)
          ((hg_cont.mono (Icc_subset_Icc (by norm_num) le_rfl)).add (continuousOn_id.pow 3)) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have h3 : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
            simpa using hasDerivAt_pow 3 t
          have hf_d : HasDerivAt f (f' t) t :=
            (hg_deriv t ⟨by linarith [ht.1], ht.2.le⟩).add h3
          exact hf_d.hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hle := hf'_mono ⟨le_rfl, by norm_num⟩ ⟨ht.1.le, ht.2.le⟩ ht.1.le
          have h0 : f' 0 = 0 := by simp [f']
          linarith
      have h0 := hf_mono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu.2⟩ hu0
      have hf0 : f 0 = 0 := by simp [f, hg0]
      rw [abs_of_nonneg hu0]
      dsimp only [f] at h0
      linarith [hf0]
    exact abs_le.mpr ⟨hlb, hub⟩
  · have hlb : -(|u| ^ 3) ≤ g u := by
      have hle : g 0 ≤ g u := hg_anti hu ⟨by linarith, by linarith⟩ hu0.le
      have hnonneg : 0 ≤ |u| ^ 3 := pow_nonneg (abs_nonneg u) 3
      linarith [hg0]
    have hub : g u ≤ |u| ^ 3 := by
      let f : ℝ → ℝ := fun t ↦ -t ^ 3 - g t
      let f' : ℝ → ℝ := fun t ↦ -3 * t ^ 2 - log (1 + t) + t
      have hf'_mono : MonotoneOn f' (Icc (-(1 / 2) : ℝ) 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg
          (f' := fun t ↦ -3 * (2 * t ^ 1) - (1 + t)⁻¹ * 1 + 1) (convex_Icc _ _) ?_ ?_ ?_
        · refine ((continuousOn_const.mul (continuousOn_id.pow 2)).sub ?_).add continuousOn_id
          exact continuousOn_log.comp (continuousOn_const.add continuousOn_id)
            fun t ht ↦ (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne'
        · intro t ht
          rw [interior_Icc] at ht
          have h1 : HasDerivAt (fun x : ℝ ↦ log (1 + x)) ((1 + t)⁻¹ * 1) t :=
            (hasDerivAt_log (by linarith [ht.1] : (0 : ℝ) < 1 + t).ne').comp t
              ((hasDerivAt_id t).const_add 1)
          have h2 : HasDerivAt (fun x : ℝ ↦ (-3 : ℝ) * x ^ 2) (-3 * (2 * t ^ 1)) t := by
            simpa using (hasDerivAt_pow 2 t).const_mul (-3 : ℝ)
          exact ((h2.sub h1).add (hasDerivAt_id t)).hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hpos : 0 < 1 + t := by linarith [ht.1]
          rw [show -3 * (2 * t ^ 1) - (1 + t)⁻¹ * 1 + 1 =
            (-t) * (5 + 6 * t) / (1 + t) by field_simp [hpos.ne']; ring]
          exact div_nonneg (by nlinarith [ht.1, ht.2]) hpos.le
      have hf_anti : AntitoneOn f (Icc (-(1 / 2) : ℝ) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := f') (convex_Icc _ _)
          ((continuousOn_id.pow 3).neg.sub
            (hg_cont.mono (Icc_subset_Icc le_rfl (by norm_num)))) ?_ ?_
        · intro t ht
          rw [interior_Icc] at ht
          have h3 : HasDerivAt (fun x : ℝ ↦ -x ^ 3) (-(3 * t ^ 2)) t := by
            simpa using (hasDerivAt_pow 3 t).const_mul (-1 : ℝ)
          have hf_d : HasDerivAt f (f' t) t := by
            rw [show f' t = -(3 * t ^ 2) - (log (1 + t) - t) by dsimp only [f']; ring]
            exact h3.sub (hg_deriv t ⟨ht.1.le, by linarith [ht.2]⟩)
          exact hf_d.hasDerivWithinAt
        · intro t ht
          rw [interior_Icc] at ht
          have hle := hf'_mono ⟨ht.1.le, ht.2.le⟩ ⟨by norm_num, le_rfl⟩ ht.2.le
          have h0 : f' 0 = 0 := by simp [f']
          linarith
      have h0 := hf_anti ⟨hu.1, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0.le
      have hf0 : f 0 = 0 := by simp [f, hg0]
      rw [abs_of_neg hu0, show (-u) ^ 3 = -(u ^ 3) by ring]
      dsimp only [f] at h0
      linarith [hf0]
    exact abs_le.mpr ⟨hlb, hub⟩

end InformationTheory

namespace Real

open Filter Set Topology InformationTheory

/-! ### Factorial lower bounds and uniform multinomial Stirling upper bounds -/

/-- **Stirling--Robbins lower bound for all `k : ℕ`** (including `k = 0`):
`√(max k 1) * (k / e) ^ k ≤ k!`. -/
theorem factorial_ge_sqrt_max_mul_pow (k : ℕ) :
    sqrt (max (k : ℝ) 1) * ((k : ℝ) / exp 1) ^ k ≤ (k.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · norm_num
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    rw [max_eq_left hk1]
    have hrob := stirling_robbins_lt_factorial hk
    have hsqrt : sqrt (k : ℝ) ≤ sqrt (2 * Real.pi * k) := by
      apply sqrt_le_sqrt
      have h2pi : (1 : ℝ) ≤ 2 * Real.pi := by linarith [pi_gt_three]
      nlinarith
    have hexp : (1 : ℝ) ≤ exp (1 / (12 * (k : ℝ) + 1)) := one_le_exp (by positivity)
    have hpow : 0 ≤ ((k : ℝ) / exp 1) ^ k := by positivity
    calc sqrt (k : ℝ) * ((k : ℝ) / exp 1) ^ k
        ≤ sqrt (2 * Real.pi * k) * ((k : ℝ) / exp 1) ^ k :=
          mul_le_mul_of_nonneg_right hsqrt hpow
      _ ≤ sqrt (2 * Real.pi * k) * ((k : ℝ) / exp 1) ^ k * exp (1 / (12 * (k : ℝ) + 1)) :=
          le_mul_of_one_le_right (by positivity) hexp
      _ ≤ (k.factorial : ℝ) := hrob.le

/-- **Exponential Stirling lower bound for all `k : ℕ`**: `(k / e) ^ k ≤ k!`. -/
theorem factorial_ge_pow_div_exp (k : ℕ) :
    ((k : ℝ) / exp 1) ^ k ≤ (k.factorial : ℝ) := by
  have h1 : (1 : ℝ) ≤ sqrt (max (k : ℝ) 1) :=
    calc (1 : ℝ) = sqrt 1 := sqrt_one.symm
      _ ≤ sqrt (max (k : ℝ) 1) := sqrt_le_sqrt (le_max_right (k : ℝ) 1)
  have hpow : 0 ≤ ((k : ℝ) / exp 1) ^ k := by positivity
  exact (le_mul_of_one_le_left hpow h1).trans (factorial_ge_sqrt_max_mul_pow k)

private theorem sqrt_two_pi_mul_exp_inv_twelve_le_four :
    sqrt (2 * Real.pi) * exp (1 / 12) ≤ 4 := by
  have hexp_inv : (11 / 12 : ℝ) ≤ exp (-(1 / 12)) := by
    linarith [add_one_le_exp (-(1 / 12 : ℝ))]
  have hexp : exp (1 / 12) ≤ 12 / 11 := by
    rw [← neg_neg (1 / 12 : ℝ), exp_neg]
    exact (inv_anti₀ (by norm_num) hexp_inv).trans_eq (by norm_num)
  have hsqrt : sqrt (2 * Real.pi) ≤ sqrt (63 / 10) :=
    sqrt_le_sqrt (by linarith [pi_lt_d2])
  have hsq : (sqrt (63 / 10 : ℝ) * (12 / 11)) ^ 2 ≤ 4 ^ 2 := by
    rw [mul_pow, sq_sqrt (by norm_num)]
    norm_num
  have hprod : sqrt (63 / 10 : ℝ) * (12 / 11) ≤ 4 := le_of_sq_le_sq hsq (by norm_num)
  exact (mul_le_mul hsqrt hexp (exp_pos _).le (by positivity)).trans hprod

private theorem factorial_le_four_mul_sqrt {M : ℕ} (hM : 1 ≤ M) :
    (M.factorial : ℝ) ≤ 4 * sqrt M * ((M : ℝ) / exp 1) ^ M := by
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h12 : exp (1 / (12 * (M : ℝ))) ≤ exp (1 / 12) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
  have hsqrt_eq : sqrt (2 * Real.pi * M) = sqrt (2 * Real.pi) * sqrt M :=
    sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi) M
  have hconst : sqrt (2 * Real.pi) * exp (1 / (12 * (M : ℝ))) ≤ 4 :=
    (mul_le_mul_of_nonneg_left h12 (sqrt_nonneg _)).trans
      sqrt_two_pi_mul_exp_inv_twelve_le_four
  calc (M.factorial : ℝ)
      ≤ sqrt (2 * Real.pi * M) * ((M : ℝ) / exp 1) ^ M * exp (1 / (12 * (M : ℝ))) :=
        (factorial_lt_stirling_robbins hM).le
    _ = (sqrt (2 * Real.pi) * exp (1 / (12 * (M : ℝ)))) * sqrt M * ((M : ℝ) / exp 1) ^ M := by
        rw [hsqrt_eq]; ring
    _ ≤ 4 * sqrt M * ((M : ℝ) / exp 1) ^ M := by gcongr

private theorem sum_klFun_eq_sum_mul_log {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {β : Fin d → ℕ} (hβ : ∑ i, β i = M) :
    ∑ i : Fin d, ((M : ℝ) / d) * klFun ((β i : ℝ) * d / M) =
      ∑ i : Fin d, (β i : ℝ) * log ((β i : ℝ) * d / M) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hsumR : ∑ i : Fin d, (β i : ℝ) = M := by exact_mod_cast hβ
  have hterm : ∀ i : Fin d,
      ((M : ℝ) / d) * klFun ((β i : ℝ) * d / M) =
        (β i : ℝ) * log ((β i : ℝ) * d / M) - (β i : ℝ) + (M : ℝ) / d := fun i ↦ by
    rw [klFun_apply]
    field_simp [hd_pos.ne', hM_pos.ne']
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsumR]
  rw [mul_div_cancel₀ _ hd_pos.ne', sub_add_cancel]

private theorem pow_div_prod_pow_eq_exp_neg_kl {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {β : Fin d → ℕ} (hβ : ∑ i, β i = M) :
    (d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M / ∏ i, ((β i : ℝ) / exp 1) ^ (β i) =
      exp (- ∑ i : Fin d, ((M : ℝ) / d) * klFun ((β i : ℝ) * d / M)) := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [sum_klFun_eq_sum_mul_log hd hM hβ, ← Finset.sum_neg_distrib, exp_sum]
  have hpow : (d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M =
      ∏ i : Fin d, ((M : ℝ) / (d * exp 1)) ^ (β i) := by
    rw [Finset.prod_pow_eq_pow_sum, hβ, rpow_neg hd_pos.le, rpow_natCast]
    simp only [div_pow, mul_pow]
    ring
  rw [hpow, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rcases Nat.eq_zero_or_pos (β i) with h0 | hpos
  · simp [h0]
  · have hbi : (0 : ℝ) < β i := by exact_mod_cast hpos
    have hu : (0 : ℝ) < (β i : ℝ) * d / M := by positivity
    rw [← div_pow, show ((M : ℝ) / (d * exp 1)) / ((β i : ℝ) / exp 1) =
        ((β i : ℝ) * d / M)⁻¹ by field_simp [hd_pos.ne', (exp_pos 1).ne', hbi.ne', hM_pos.ne']]
    rw [inv_pow, ← rpow_natCast, rpow_def_of_pos hu, ← exp_neg, mul_comm]

private theorem sum_sq_sub_div_le_sum_klFun {d M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    {β : Fin d → ℕ} (hβ : ∑ i, β i = M) :
    ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) ≤
      ∑ i : Fin d, ((M : ℝ) / d) * klFun ((β i : ℝ) * d / M) := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd_pos : (0 : ℝ) < d := by linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hle : (β i : ℝ) ≤ M := by
    have hi := Finset.single_le_sum (f := β) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact_mod_cast hi.trans_eq hβ
  have hu_mem : (β i : ℝ) * d / M ∈ Icc (0 : ℝ) d :=
    ⟨by positivity, (div_le_iff₀ hM_pos).mpr (by nlinarith [hd_pos])⟩
  have hmul := mul_le_mul_of_nonneg_left (sq_div_le_klFun hd1 hu_mem)
    (by positivity : 0 ≤ (M : ℝ) / d)
  have heq : (M : ℝ) / d * (((β i : ℝ) * d / M - 1) ^ 2 / (2 * d)) =
      ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M) := by
    field_simp [hd_pos.ne', hM_pos.ne']
  linarith [heq]

/-- **Uniform multinomial Stirling upper bound**: for all `d ≥ 2`, `M ≥ 1`, and `β : Fin d → ℕ`
with `∑ i, β i = M`,
`d ^ (-M) * M! / ∏ β_i! ≤ 4 * √M * exp (- ∑ i, (β_i - M / d) ^ 2 / (2 * M))`. -/
theorem multinomial_uniform_le {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) {β : Fin d → ℕ}
    (hβ : ∑ i, β i = M) :
    (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ) ≤
      4 * sqrt M * exp (- ∑ i, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M)) := by
  have hd1 : 1 ≤ d := by omega
  have hden_lb : ∏ i : Fin d, ((β i : ℝ) / exp 1) ^ (β i) ≤ ∏ i : Fin d, ((β i).factorial : ℝ) :=
    Finset.prod_le_prod₀ (fun i _ ↦ by positivity) fun i _ ↦ factorial_ge_pow_div_exp (β i)
  have hden_pos : 0 < ∏ i : Fin d, ((β i : ℝ) / exp 1) ^ (β i) :=
    Finset.prod_pos fun i _ ↦ by
      rcases Nat.eq_zero_or_pos (β i) with h0 | hpos
      · simp [h0]
      · positivity
  have hnum_ub := factorial_le_four_mul_sqrt hM
  have hdiv :
      (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ) ≤
        4 * sqrt M *
          ((d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M / ∏ i, ((β i : ℝ) / exp 1) ^ (β i)) := by
    calc (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)
        ≤ (d : ℝ) ^ (-(M : ℝ)) * (4 * sqrt M * ((M : ℝ) / exp 1) ^ M) /
            ∏ i, ((β i).factorial : ℝ) := by gcongr
      _ ≤ (d : ℝ) ^ (-(M : ℝ)) * (4 * sqrt M * ((M : ℝ) / exp 1) ^ M) /
            ∏ i, ((β i : ℝ) / exp 1) ^ (β i) := by gcongr
      _ = 4 * sqrt M *
            ((d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M /
              ∏ i, ((β i : ℝ) / exp 1) ^ (β i)) := by ring
  rw [pow_div_prod_pow_eq_exp_neg_kl hd1 hM hβ] at hdiv
  have hexp_le :
      exp (- ∑ i : Fin d, ((M : ℝ) / d) * klFun ((β i : ℝ) * d / M)) ≤
        exp (- ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M)) :=
    exp_le_exp.mpr (by linarith [sum_sq_sub_div_le_sum_klFun hd1 hM hβ])
  exact hdiv.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-- **Sharper uniform multinomial Stirling upper bound on the bulk**: when `d ≥ 2`, `M ≥ 1`,
`∑ i, β i = M`, and `∀ i, M / (2 * d) ≤ β i`, the `√M` factor improves to
`d ^ (d / 2) * M ^ (-(d - 1) / 2)`. -/
theorem multinomial_uniform_le_of_lower {d M : ℕ} (hd : 2 ≤ d) (hM : 1 ≤ M) {β : Fin d → ℕ}
    (hβ : ∑ i, β i = M) (hlow : ∀ i : Fin d, (M : ℝ) / (2 * d) ≤ β i) :
    (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ) ≤
      4 * (d : ℝ) ^ ((d : ℝ) / 2) * (M : ℝ) ^ (-(d - 1 : ℝ) / 2) *
        exp (- ∑ i, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M)) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hbi_pos : ∀ i : Fin d, 1 ≤ β i := fun i ↦ by
    have hlt : (0 : ℝ) < β i := lt_of_lt_of_le (by positivity) (hlow i)
    exact_mod_cast hlt
  have hden_lb_i : ∀ i : Fin d,
      sqrt ((M : ℝ) / d) * ((β i : ℝ) / exp 1) ^ (β i) ≤ ((β i).factorial : ℝ) := fun i ↦ by
    have hrob := (stirling_robbins_lt_factorial (hbi_pos i)).le
    have hsqrt : sqrt ((M : ℝ) / d) ≤ sqrt (2 * Real.pi * β i) := by
      apply sqrt_le_sqrt
      have h1 : (M : ℝ) / d ≤ 2 * (β i : ℝ) := by
        have := hlow i
        rw [div_le_iff₀ (by positivity)] at this ⊢
        linarith
      have h2 : (1 : ℝ) ≤ Real.pi := by linarith [pi_gt_three]
      nlinarith
    have hexp1 : (1 : ℝ) ≤ exp (1 / (12 * (β i : ℝ) + 1)) := one_le_exp (by positivity)
    calc sqrt ((M : ℝ) / d) * ((β i : ℝ) / exp 1) ^ (β i)
        ≤ sqrt (2 * Real.pi * β i) * ((β i : ℝ) / exp 1) ^ (β i) :=
          mul_le_mul_of_nonneg_right hsqrt (by positivity)
      _ ≤ sqrt (2 * Real.pi * β i) * ((β i : ℝ) / exp 1) ^ (β i) *
            exp (1 / (12 * (β i : ℝ) + 1)) := le_mul_of_one_le_right (by positivity) hexp1
      _ ≤ ((β i).factorial : ℝ) := hrob
  have hden_lb :
      (∏ i : Fin d, sqrt ((M : ℝ) / d)) * ∏ i : Fin d, ((β i : ℝ) / exp 1) ^ (β i) ≤
        ∏ i : Fin d, ((β i).factorial : ℝ) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i _ ↦ hden_lb_i i
  have hsqrt_prod :
      ∏ i : Fin d, sqrt ((M : ℝ) / d) = (M : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-((d : ℝ) / 2)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, sqrt_eq_rpow, ← rpow_natCast,
      ← rpow_mul (by positivity), div_rpow hM_pos.le hd_pos.le, rpow_neg hd_pos.le,
      div_eq_mul_inv]
    congr 1 <;> ring_nf
  have hden_pos :
      0 < (∏ i : Fin d, sqrt ((M : ℝ) / d)) * ∏ i : Fin d, ((β i : ℝ) / exp 1) ^ (β i) :=
    mul_pos (Finset.prod_pos fun _ _ ↦ sqrt_pos.mpr (by positivity))
      (Finset.prod_pos fun i _ ↦
        pow_pos (div_pos (by exact_mod_cast hbi_pos i) (exp_pos 1)) _)
  have hnum_ub := factorial_le_four_mul_sqrt hM
  have hpow_pref :
      4 * sqrt M / ((M : ℝ) ^ ((d : ℝ) / 2) * (d : ℝ) ^ (-((d : ℝ) / 2))) =
        4 * (d : ℝ) ^ ((d : ℝ) / 2) * (M : ℝ) ^ (-(d - 1 : ℝ) / 2) := by
    rw [sqrt_eq_rpow, rpow_neg hd_pos.le, div_eq_mul_inv, mul_inv, inv_inv]
    have hM_exp : (M : ℝ) ^ (1 / 2 : ℝ) * ((M : ℝ) ^ ((d : ℝ) / 2))⁻¹ =
        (M : ℝ) ^ (-(d - 1 : ℝ) / 2) := by
      rw [← rpow_neg hM_pos.le, ← rpow_add hM_pos]
      congr 1; ring
    calc 4 * (M : ℝ) ^ (1 / 2 : ℝ) * (((M : ℝ) ^ ((d : ℝ) / 2))⁻¹ * (d : ℝ) ^ ((d : ℝ) / 2))
        = 4 * (d : ℝ) ^ ((d : ℝ) / 2) *
            ((M : ℝ) ^ (1 / 2 : ℝ) * ((M : ℝ) ^ ((d : ℝ) / 2))⁻¹) := by ring
      _ = 4 * (d : ℝ) ^ ((d : ℝ) / 2) * (M : ℝ) ^ (-(d - 1 : ℝ) / 2) := by rw [hM_exp]
  have hdiv :
      (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ) ≤
        (4 * (d : ℝ) ^ ((d : ℝ) / 2) * (M : ℝ) ^ (-(d - 1 : ℝ) / 2)) *
          ((d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M / ∏ i, ((β i : ℝ) / exp 1) ^ (β i)) := by
    calc (d : ℝ) ^ (-(M : ℝ)) * (M.factorial : ℝ) / ∏ i, ((β i).factorial : ℝ)
        ≤ (d : ℝ) ^ (-(M : ℝ)) * (4 * sqrt M * ((M : ℝ) / exp 1) ^ M) /
            ∏ i, ((β i).factorial : ℝ) := by gcongr
      _ ≤ (d : ℝ) ^ (-(M : ℝ)) * (4 * sqrt M * ((M : ℝ) / exp 1) ^ M) /
            ((∏ i, sqrt ((M : ℝ) / d)) * ∏ i, ((β i : ℝ) / exp 1) ^ (β i)) := by gcongr
      _ = (4 * sqrt M / (∏ i, sqrt ((M : ℝ) / d))) *
            ((d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M /
              ∏ i, ((β i : ℝ) / exp 1) ^ (β i)) := by ring
      _ = (4 * (d : ℝ) ^ ((d : ℝ) / 2) * (M : ℝ) ^ (-(d - 1 : ℝ) / 2)) *
            ((d : ℝ) ^ (-(M : ℝ)) * ((M : ℝ) / exp 1) ^ M /
              ∏ i, ((β i : ℝ) / exp 1) ^ (β i)) := by rw [hsqrt_prod, hpow_pref]
  rw [pow_div_prod_pow_eq_exp_neg_kl hd1 hM hβ] at hdiv
  have hexp_le :
      exp (- ∑ i : Fin d, ((M : ℝ) / d) * klFun ((β i : ℝ) * d / M)) ≤
        exp (- ∑ i : Fin d, ((β i : ℝ) - (M : ℝ) / d) ^ 2 / (2 * M)) :=
    exp_le_exp.mpr (by linarith [sum_sq_sub_div_le_sum_klFun hd1 hM hβ])
  exact hdiv.trans (mul_le_mul_of_nonneg_left hexp_le (by positivity))

/-! ### Pointwise local central limit asymptotic and lattice rounding -/

private theorem factorial_eq_exp_robbinsRem {k : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) = sqrt (2 * Real.pi * k) * ((k : ℝ) / exp 1) ^ k * exp (robbinsRem k) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  rw [robbinsRem_def]
  have h1 : exp (log (k.factorial : ℝ) - ((k : ℝ) * log k - k + log (2 * Real.pi * k) / 2)) =
      (k.factorial : ℝ) / (sqrt (2 * Real.pi * k) * ((k : ℝ) / exp 1) ^ k) := by
    rw [exp_sub, exp_log hfac_pos, exp_add]
    have hsqrt : exp (log (2 * Real.pi * k) / 2) = sqrt (2 * Real.pi * k) := by
      have hsq : exp (log (2 * Real.pi * k) / 2) ^ 2 = sqrt (2 * Real.pi * k) ^ 2 := by
        rw [← exp_natCast_mul,
          show (2 : ℕ) * (log (2 * Real.pi * k) / 2) = log (2 * Real.pi * k) by push_cast; ring,
          exp_log (by positivity), sq_sqrt (by positivity)]
      exact (sq_eq_sq₀ (exp_nonneg _) (sqrt_nonneg _)).mp hsq
    have hpow : exp ((k : ℝ) * log k - k) = ((k : ℝ) / exp 1) ^ k := by
      rw [show (k : ℝ) * log k - k = (k : ℕ) * (log k - 1) by ring, exp_natCast_mul, exp_sub,
        exp_log hk_pos]
    rw [hpow, hsqrt, mul_comm]
  rw [h1]
  have hne : sqrt (2 * Real.pi * k) * ((k : ℝ) / exp 1) ^ k ≠ 0 := by positivity
  field_simp [hne]

private theorem tendsto_robbinsRem_comp {α : Type*} {f : α → ℕ} {l : Filter α}
    (hf : Tendsto f l atTop) : Tendsto (fun x ↦ robbinsRem (f x)) l (𝓝 0) := by
  have h_ev : ∀ᶠ x in l,
      (0 : ℝ) ≤ robbinsRem (f x) ∧ robbinsRem (f x) ≤ 1 / (12 * (f x : ℝ)) := by
    filter_upwards [hf.eventually (eventually_ge_atTop 1)] with x hx
    exact ⟨(lt_trans (by positivity) (one_div_twelve_mul_add_one_lt_robbinsRem hx)).le,
      (robbinsRem_lt_one_div_twelve_mul hx).le⟩
  have h_ub : Tendsto (fun x ↦ 1 / (12 * (f x : ℝ))) l (𝓝 0) := by
    have hnat : Tendsto (fun x ↦ (f x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hf
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (hnat.const_mul_atTop (by norm_num : (0 : ℝ) < 12))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_ub
    (h_ev.mono fun _ h ↦ h.1) (h_ev.mono fun _ h ↦ h.2)

/-- **Pointwise multinomial Stirling asymptotic ratio**: if `d ≥ 2`, `M n → ∞`, `∑ i, β n i = M n`
eventually, and `((β n i - M n / d) / √(M n)) → y i`, then
`d ^ (-M n) * (M n)! / (∏ i, (β n i)!) * (M n) ^ ((d - 1) / 2)` converges to
`(2 * π) ^ (-(d - 1) / 2) * d ^ (d / 2) * exp (-(d / 2) * ∑ i, y i ^ 2)`. -/
theorem tendsto_multinomial_uniform_ratio {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) {β : ℕ → Fin d → ℕ} {y : Fin d → ℝ}
    (hsum : ∀ᶠ n in atTop, ∑ i, β n i = M n)
    (hlim : ∀ i, Tendsto (fun n ↦ ((β n i : ℝ) - (M n : ℝ) / d) / sqrt (M n)) atTop (𝓝 (y i))) :
    Tendsto
      (fun n ↦ (d : ℝ) ^ (-(M n : ℝ)) * ((M n).factorial : ℝ) / (∏ i, ((β n i).factorial : ℝ)) *
        (M n : ℝ) ^ ((d - 1 : ℝ) / 2))
      atTop
      (𝓝 ((2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
        exp (-((d : ℝ) / 2) * ∑ i, y i ^ 2))) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  let δ : ℕ → Fin d → ℝ := fun n i ↦ ((β n i : ℝ) - (M n : ℝ) / d) / sqrt (M n)
  let u : ℕ → Fin d → ℝ := fun n i ↦ (β n i : ℝ) * d / (M n : ℝ)
  have hu_eq : ∀ (i : Fin d) (n : ℕ), 1 ≤ M n →
      u n i = 1 + ((d : ℝ) / sqrt (M n : ℝ)) * δ n i := fun i n hn ↦ by
    have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hn
    have hsq : sqrt (M n : ℝ) * sqrt (M n : ℝ) = M n := mul_self_sqrt hM_pos.le
    dsimp only [u, δ]
    rw [div_mul_div_comm, hsq]
    field_simp [hd_pos.ne', hM_pos.ne']
    ring
  have hM_real : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hM
  have hsqrt_top : Tendsto (fun n ↦ sqrt (M n : ℝ)) atTop atTop :=
    tendsto_sqrt_atTop.comp hM_real
  have hinv_sqrt : Tendsto (fun n ↦ (d : ℝ) / sqrt (M n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hsqrt_top
  have hu_lim : ∀ i, Tendsto (fun n ↦ u n i) atTop (𝓝 1) := fun i ↦ by
    have h_ev : ∀ᶠ n in atTop, u n i = 1 + ((d : ℝ) / sqrt (M n : ℝ)) * δ n i := by
      filter_upwards [hM.eventually (eventually_ge_atTop 1)] with n hn using hu_eq i n hn
    have h_rhs : Tendsto (fun n ↦ 1 + ((d : ℝ) / sqrt (M n : ℝ)) * δ n i) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv_sqrt.mul (hlim i))
    exact h_rhs.congr' (h_ev.mono fun _ h ↦ h.symm)
  have hβ_top : ∀ i, Tendsto (fun n ↦ β n i) atTop atTop := fun i ↦ by
    refine tendsto_atTop.mpr fun b ↦ ?_
    have h1 : ∀ᶠ n in atTop, (1 / 2 : ℝ) ≤ u n i :=
      (hu_lim i).eventually (Ici_mem_nhds (by norm_num))
    have h2 : ∀ᶠ n in atTop, 2 * (d : ℝ) * b ≤ (M n : ℝ) :=
      hM_real.eventually (eventually_ge_atTop (2 * (d : ℝ) * b))
    filter_upwards [h1, h2, hM.eventually (eventually_ge_atTop 1)] with n hn1 hn2 hMn
    have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
    have hbi : (b : ℝ) ≤ β n i := by
      have hle : (M n : ℝ) / (2 * d) ≤ β n i := by
        dsimp only [u] at hn1
        rw [div_le_iff₀ (by positivity)]
        rw [le_div_iff₀ hM_pos] at hn1
        linarith
      exact ((le_div_iff₀ (by positivity)).mpr (by linarith)).trans hle
    exact_mod_cast hbi
  have hrob_M : Tendsto (fun n ↦ robbinsRem (M n)) atTop (𝓝 0) := tendsto_robbinsRem_comp hM
  have hrob_sum : Tendsto (fun n ↦ ∑ i : Fin d, robbinsRem (β n i)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ ↦ tendsto_robbinsRem_comp (hβ_top i)
  have hpiece1 : Tendsto (fun n ↦ exp (robbinsRem (M n) - ∑ i : Fin d, robbinsRem (β n i)))
      atTop (𝓝 1) := by
    have hsub : Tendsto (fun n ↦ robbinsRem (M n) - ∑ i : Fin d, robbinsRem (β n i))
        atTop (𝓝 0) := by
      simpa using hrob_M.sub hrob_sum
    simpa [Function.comp_def] using (continuous_exp.tendsto 0).comp hsub
  have hpiece2 : Tendsto
      (fun n ↦ (2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
        (∏ i : Fin d, sqrt (u n i))⁻¹)
      atTop (𝓝 ((2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2))) := by
    have hprod : Tendsto (fun n ↦ ∏ i : Fin d, sqrt (u n i)) atTop (𝓝 1) := by
      simpa using tendsto_finsetProd Finset.univ fun i _ ↦ (hu_lim i).sqrt
    simpa using tendsto_const_nhds.mul (hprod.inv₀ one_ne_zero)
  have hkl_i : ∀ i : Fin d,
      Tendsto (fun n ↦ ((M n : ℝ) / d) * klFun (u n i)) atTop (𝓝 (((d : ℝ) / 2) * y i ^ 2)) := by
    intro i
    have hε : Tendsto (fun n ↦ ((d : ℝ) / sqrt (M n : ℝ)) * δ n i) atTop (𝓝 0) := by
      simpa using hinv_sqrt.mul (hlim i)
    have h_ev : ∀ᶠ n in atTop,
        |((M n : ℝ) / d) * klFun (u n i) - ((d : ℝ) / 2) * (δ n i) ^ 2| ≤
          (d : ℝ) ^ 2 * |δ n i| ^ 3 / sqrt (M n : ℝ) := by
      filter_upwards [hM.eventually (eventually_ge_atTop 1),
        hε.eventually (Icc_mem_nhds (by norm_num : -(1 / 2 : ℝ) < 0)
          (by norm_num : (0 : ℝ) < 1 / 2))] with n hMn hεn
      have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
      have hsq_pos : 0 < sqrt (M n : ℝ) := sqrt_pos.mpr hM_pos
      have hmain : ((M n : ℝ) / d) * ((((d : ℝ) / sqrt (M n : ℝ)) * δ n i) ^ 2 / 2) =
          ((d : ℝ) / 2) * (δ n i) ^ 2 := by
        rw [mul_pow, div_pow, sq_sqrt hM_pos.le]
        field_simp [hd_pos.ne', hM_pos.ne']
      have herr := klFun_taylor_error (abs_le.mpr hεn)
      rw [← hu_eq i n hMn] at herr
      have hmul := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ (M n : ℝ) / d)
      rw [← abs_of_nonneg (by positivity : 0 ≤ (M n : ℝ) / d), ← abs_mul, mul_sub, hmain] at hmul
      refine hmul.trans_eq ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ (M n : ℝ) / d), abs_mul, abs_div,
        abs_of_nonneg hd_pos.le, abs_of_nonneg hsq_pos.le, mul_pow, div_pow,
        show sqrt (M n : ℝ) ^ 3 = (M n : ℝ) * sqrt (M n : ℝ) by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, sq_sqrt hM_pos.le]]
      field_simp [hd_pos.ne', hM_pos.ne', hsq_pos.ne']
    have herr_lim : Tendsto (fun n ↦ (d : ℝ) ^ 2 * |δ n i| ^ 3 / sqrt (M n : ℝ)) atTop (𝓝 0) :=
      (tendsto_const_nhds.mul (((hlim i).abs).pow 3)).div_atTop hsqrt_top
    have hdiff_lim :
        Tendsto (fun n ↦ ((M n : ℝ) / d) * klFun (u n i) - ((d : ℝ) / 2) * (δ n i) ^ 2)
          atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds herr_lim
        (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev
    have hmain_lim : Tendsto (fun n ↦ ((d : ℝ) / 2) * (δ n i) ^ 2) atTop
        (𝓝 (((d : ℝ) / 2) * y i ^ 2)) :=
      tendsto_const_nhds.mul ((hlim i).pow 2)
    simpa only [sub_add_cancel, zero_add] using hdiff_lim.add hmain_lim
  have hpiece3 :
      Tendsto (fun n ↦ exp (- ∑ i : Fin d, ((M n : ℝ) / d) * klFun (u n i))) atTop
        (𝓝 (exp (-((d : ℝ) / 2) * ∑ i, y i ^ 2))) := by
    have hsum_lim : Tendsto (fun n ↦ ∑ i : Fin d, ((M n : ℝ) / d) * klFun (u n i)) atTop
        (𝓝 (((d : ℝ) / 2) * ∑ i, y i ^ 2)) := by
      rw [Finset.mul_sum]
      exact tendsto_finsetSum Finset.univ fun i _ ↦ hkl_i i
    have hexp := (continuous_exp.tendsto (-(((d : ℝ) / 2) * ∑ i, y i ^ 2))).comp hsum_lim.neg
    rw [show -(((d : ℝ) / 2) * ∑ i, y i ^ 2) = -((d : ℝ) / 2) * ∑ i, y i ^ 2 by ring] at hexp
    exact hexp
  have h_ev_eq : ∀ᶠ n in atTop,
      (d : ℝ) ^ (-(M n : ℝ)) * ((M n).factorial : ℝ) / (∏ i, ((β n i).factorial : ℝ)) *
          (M n : ℝ) ^ ((d - 1 : ℝ) / 2) =
        exp (robbinsRem (M n) - ∑ i : Fin d, robbinsRem (β n i)) *
          ((2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
            (∏ i : Fin d, sqrt (u n i))⁻¹) *
          exp (- ∑ i : Fin d, ((M n : ℝ) / d) * klFun (u n i)) := by
    have h_ev_β : ∀ᶠ n in atTop, ∀ i : Fin d, 1 ≤ β n i :=
      eventually_all.mpr fun i ↦ (hβ_top i).eventually (eventually_ge_atTop 1)
    filter_upwards [hM.eventually (eventually_ge_atTop 1), hsum, h_ev_β] with n hMn hsn hβn
    have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
    have hbi_pos : ∀ i : Fin d, (0 : ℝ) < β n i := fun i ↦ by exact_mod_cast hβn i
    rw [factorial_eq_exp_robbinsRem hMn]
    have hprod_fac : ∏ i : Fin d, ((β n i).factorial : ℝ) =
        (∏ i : Fin d, sqrt (2 * Real.pi * β n i)) *
          (∏ i : Fin d, ((β n i : ℝ) / exp 1) ^ (β n i)) *
          exp (∑ i : Fin d, robbinsRem (β n i)) := by
      simp_rw [fun i ↦ factorial_eq_exp_robbinsRem (hβn i), Finset.prod_mul_distrib, exp_sum]
    rw [hprod_fac, exp_sub]
    have hsqrt_id :
        sqrt (2 * Real.pi * M n) * (M n : ℝ) ^ ((d - 1 : ℝ) / 2) /
            ∏ i : Fin d, sqrt (2 * Real.pi * β n i) =
          (2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
            (∏ i : Fin d, sqrt (u n i))⁻¹ := by
      have hbi_eq : ∀ i : Fin d, sqrt (2 * Real.pi * β n i) =
          sqrt (2 * Real.pi * M n / d) * sqrt (u n i) := fun i ↦ by
        rw [← sqrt_mul (by positivity)]
        congr 1; dsimp only [u]; field_simp [hd_pos.ne', hM_pos.ne']
      simp_rw [hbi_eq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_natCast, ← rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 by ring,
        mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hM_pos.le,
        div_rpow (by positivity) hd_pos.le,
        mul_rpow (by positivity : (0 : ℝ) ≤ 2 * Real.pi) hM_pos.le]
      have hM_exp : (M n : ℝ) ^ (1 / 2 : ℝ) * (M n : ℝ) ^ ((d - 1 : ℝ) / 2) /
          (M n : ℝ) ^ ((d : ℝ) / 2) = 1 := by
        rw [← rpow_add hM_pos, show (1 / 2 : ℝ) + (d - 1 : ℝ) / 2 = (d : ℝ) / 2 by ring,
          div_self (rpow_pos_of_pos hM_pos _).ne']
      have hpi_exp : (2 * Real.pi) ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2) =
          (2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) := by
        rw [← rpow_sub (by positivity)]; congr 1; ring
      have hne_pi : (2 * Real.pi) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      have hne_d : (d : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      have hne_M : (M n : ℝ) ^ ((d : ℝ) / 2) ≠ 0 := by positivity
      have hne_u : ∏ i : Fin d, sqrt (u n i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ sqrt_ne_zero'.mpr (by
          dsimp only [u]; exact div_pos (mul_pos (hbi_pos i) hd_pos) hM_pos)
      calc (2 * Real.pi) ^ (1 / 2 : ℝ) * (M n : ℝ) ^ (1 / 2 : ℝ) * (M n : ℝ) ^ ((d - 1 : ℝ) / 2) /
            ((2 * Real.pi) ^ ((d : ℝ) / 2) * (M n : ℝ) ^ ((d : ℝ) / 2) /
              (d : ℝ) ^ ((d : ℝ) / 2) * ∏ i : Fin d, sqrt (u n i))
          = ((2 * Real.pi) ^ (1 / 2 : ℝ) / (2 * Real.pi) ^ ((d : ℝ) / 2)) *
              (d : ℝ) ^ ((d : ℝ) / 2) *
              ((M n : ℝ) ^ (1 / 2 : ℝ) * (M n : ℝ) ^ ((d - 1 : ℝ) / 2) /
                (M n : ℝ) ^ ((d : ℝ) / 2)) * (∏ i : Fin d, sqrt (u n i))⁻¹ := by
              field_simp [hne_pi, hne_d, hne_M, hne_u]
        _ = (2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
              (∏ i : Fin d, sqrt (u n i))⁻¹ := by rw [hM_exp, hpi_exp, mul_one]
    rw [← pow_div_prod_pow_eq_exp_neg_kl hd1 hMn hsn, ← hsqrt_id]
    have hprod_pos : 0 < ∏ i : Fin d, ((β n i : ℝ) / exp 1) ^ (β n i) :=
      Finset.prod_pos fun i _ ↦ pow_pos (div_pos (hbi_pos i) (exp_pos 1)) _
    have hsqrt_pos : 0 < ∏ i : Fin d, sqrt (2 * Real.pi * β n i) :=
      Finset.prod_pos fun i _ ↦ sqrt_pos.mpr (mul_pos (by positivity) (hbi_pos i))
    field_simp [hprod_pos.ne', hsqrt_pos.ne', (exp_pos _).ne']
  have hlim_prod := (hpiece1.mul hpiece2).mul hpiece3
  rw [one_mul] at hlim_prod
  exact hlim_prod.congr' (h_ev_eq.mono fun _ h ↦ h.symm)

/-- Zero-sum extension of a vector `y : Fin (d - 1) → ℝ` to `Fin d → ℝ`, setting the final
coordinate `y_{d-1} = - ∑ j, y j`. -/
def zeroSumExt {d : ℕ} (y : Fin (d - 1) → ℝ) (i : Fin d) : ℝ :=
  if hi : (i : ℕ) < d - 1 then y ⟨i, hi⟩ else - ∑ j : Fin (d - 1), y j

/-- Definitional unfolding of `Real.zeroSumExt`. -/
theorem zeroSumExt_def {d : ℕ} (y : Fin (d - 1) → ℝ) (i : Fin d) :
    zeroSumExt y i =
      if hi : (i : ℕ) < d - 1 then y ⟨i, hi⟩ else - ∑ j : Fin (d - 1), y j := by rfl

/-- The extended coordinates `Real.zeroSumExt y` sum to `0` whenever `1 ≤ d`. -/
theorem sum_zeroSumExt {d : ℕ} (hd : 1 ≤ d) (y : Fin (d - 1) → ℝ) :
    ∑ i : Fin d, zeroSumExt y i = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [Fin.sum_univ_castSucc]
  simp only [Nat.add_sub_cancel, zeroSumExt_def, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte,
    Fin.val_last, lt_self_iff_false]
  have hcongr : ∑ x : Fin m, y ⟨x.val, x.isLt⟩ = ∑ j : Fin m, y j :=
    Finset.sum_congr rfl fun _ _ ↦ rfl
  rw [hcongr]
  exact add_neg_cancel _

/-- Lattice rounding `β_M(y) : Fin d → ℕ` around `M / d + √M * y`, choosing the final coordinate
`M - ∑ j < d - 1, β_M(y)_j` so the coordinates sum to `M` for large `M`. -/
noncomputable def latticeRoundBeta (d M : ℕ) (y : Fin (d - 1) → ℝ) (i : Fin d) : ℕ :=
  if hi : (i : ℕ) < d - 1 then Nat.floor ((M : ℝ) / d + sqrt M * y ⟨i, hi⟩)
  else M - ∑ j : Fin (d - 1), Nat.floor ((M : ℝ) / d + sqrt M * y j)

/-- Definitional unfolding of `Real.latticeRoundBeta`. -/
theorem latticeRoundBeta_def (d M : ℕ) (y : Fin (d - 1) → ℝ) (i : Fin d) :
    latticeRoundBeta d M y i =
      if hi : (i : ℕ) < d - 1 then Nat.floor ((M : ℝ) / d + sqrt M * y ⟨i, hi⟩)
      else M - ∑ j : Fin (d - 1), Nat.floor ((M : ℝ) / d + sqrt M * y j) := by rfl

private theorem eventually_latticeRoundBeta_nonneg {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (y : Fin (d - 1) → ℝ) :
    ∀ᶠ n in atTop, (∀ j : Fin (d - 1), 0 ≤ (M n : ℝ) / d + sqrt (M n) * y j) ∧
      ∑ j : Fin (d - 1), Nat.floor ((M n : ℝ) / d + sqrt (M n) * y j) ≤ M n := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hM_real : Tendsto (fun n ↦ (M n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hM
  have hdiv_sqrt : Tendsto (fun n ↦ sqrt (M n : ℝ) / (M n : ℝ)) atTop (𝓝 0) := by
    have h_ev : ∀ᶠ n in atTop, sqrt (M n : ℝ) / (M n : ℝ) = (sqrt (M n : ℝ))⁻¹ := by
      filter_upwards [hM.eventually (eventually_ge_atTop 1)] with n hn
      have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hn
      have hsq : (M n : ℝ) = sqrt (M n : ℝ) * sqrt (M n : ℝ) := (mul_self_sqrt hM_pos.le).symm
      conv_lhs => arg 2; rw [hsq]
      rw [div_mul_cancel_left₀ (sqrt_ne_zero'.mpr hM_pos)]
    exact (tendsto_inv_atTop_zero.comp (tendsto_sqrt_atTop.comp hM_real)).congr'
      (h_ev.mono fun _ h ↦ h.symm)
  have h1 : ∀ j : Fin (d - 1), ∀ᶠ n in atTop, 0 ≤ (M n : ℝ) / d + sqrt (M n) * y j := fun j ↦ by
    have hlin : Tendsto (fun n ↦ (M n : ℝ) * (1 / d + (sqrt (M n : ℝ) / (M n : ℝ)) * y j))
        atTop atTop := by
      refine Tendsto.atTop_mul_pos (by positivity : (0 : ℝ) < 1 / d) hM_real ?_
      simpa using tendsto_const_nhds.add (hdiv_sqrt.mul tendsto_const_nhds)
    filter_upwards [hlin.eventually (eventually_ge_atTop 0),
      hM.eventually (eventually_ge_atTop 1)] with n hn hMn
    have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
    have heq : (M n : ℝ) / d + sqrt (M n) * y j =
        (M n : ℝ) * (1 / d + (sqrt (M n : ℝ) / (M n : ℝ)) * y j) := by
      field_simp [hM_pos.ne']
    linarith [heq]
  have hsum_top : Tendsto (fun n ↦
      (M n : ℝ) / d - sqrt (M n : ℝ) * ∑ j : Fin (d - 1), y j) atTop atTop := by
    have hlin : Tendsto (fun n ↦ (M n : ℝ) * (1 / d -
        (sqrt (M n : ℝ) / (M n : ℝ)) * ∑ j : Fin (d - 1), y j)) atTop atTop := by
      refine Tendsto.atTop_mul_pos (by positivity : (0 : ℝ) < 1 / d) hM_real ?_
      simpa using tendsto_const_nhds.sub (hdiv_sqrt.mul tendsto_const_nhds)
    have h_ev : ∀ᶠ n in atTop,
        (M n : ℝ) / d - sqrt (M n : ℝ) * ∑ j : Fin (d - 1), y j =
          (M n : ℝ) * (1 / d - (sqrt (M n : ℝ) / (M n : ℝ)) * ∑ j : Fin (d - 1), y j) := by
      filter_upwards [hM.eventually (eventually_ge_atTop 1)] with n hMn
      have hM_pos : (0 : ℝ) < M n := by exact_mod_cast hMn
      field_simp [hM_pos.ne']
    exact hlin.congr' (h_ev.mono fun _ h ↦ h.symm)
  filter_upwards [eventually_all.mpr h1,
    hsum_top.eventually (eventually_ge_atTop 0)] with n hn1 hn2
  refine ⟨hn1, ?_⟩
  have hfloor : (∑ j : Fin (d - 1), (Nat.floor ((M n : ℝ) / d + sqrt (M n) * y j) : ℝ)) ≤
      ∑ j : Fin (d - 1), ((M n : ℝ) / d + sqrt (M n) * y j) :=
    Finset.sum_le_sum fun j _ ↦ Nat.floor_le (hn1 j)
  have hsum_eq : ∑ j : Fin (d - 1), ((M n : ℝ) / d + sqrt (M n) * y j) =
      (d - 1 : ℝ) * ((M n : ℝ) / d) + sqrt (M n) * ∑ j : Fin (d - 1), y j := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
  have hsub : (d - 1 : ℝ) * ((M n : ℝ) / d) + sqrt (M n) * ∑ j : Fin (d - 1), y j ≤ M n := by
    have : (d - 1 : ℝ) * ((M n : ℝ) / d) = (M n : ℝ) - (M n : ℝ) / d := by
      rw [sub_mul, one_mul, mul_div_cancel₀ _ hd_pos.ne']
    linarith
  exact_mod_cast hfloor.trans (hsum_eq ▸ hsub)

/-- **Pointwise local central limit asymptotic under lattice rounding**: for `d ≥ 2`, `M n → ∞`,
and fixed `y : Fin (d - 1) → ℝ`,
`d ^ (-M n) * (M n)! / (∏ i, (latticeRoundBeta d (M n) y i)!) * (M n) ^ ((d - 1) / 2)`
converges to `(2 * π) ^ (-(d - 1) / 2) * d ^ (d / 2) * exp (-(d / 2) * ∑ i, zeroSumExt y i ^ 2)`.
-/
theorem tendsto_multinomial_uniform_latticeRound {d : ℕ} (hd : 2 ≤ d) {M : ℕ → ℕ}
    (hM : Tendsto M atTop atTop) (y : Fin (d - 1) → ℝ) :
    Tendsto
      (fun n ↦ (d : ℝ) ^ (-(M n : ℝ)) * ((M n).factorial : ℝ) /
        (∏ i, ((latticeRoundBeta d (M n) y i).factorial : ℝ)) * (M n : ℝ) ^ ((d - 1 : ℝ) / 2))
      atTop
      (𝓝 ((2 * Real.pi) ^ (-(d - 1 : ℝ) / 2) * (d : ℝ) ^ ((d : ℝ) / 2) *
        exp (-((d : ℝ) / 2) * ∑ i : Fin d, zeroSumExt y i ^ 2))) := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast hd1
  have hev := eventually_latticeRoundBeta_nonneg hd hM y
  have hsum : ∀ᶠ n in atTop, ∑ i : Fin d, latticeRoundBeta d (M n) y i = M n := by
    filter_upwards [hev] with n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd1
    rw [Fin.sum_univ_castSucc]
    simp only [Nat.add_sub_cancel, latticeRoundBeta_def, Fin.val_castSucc, Fin.is_lt,
      ↓reduceDIte, Fin.val_last, lt_self_iff_false]
    have hcongr : ∑ x : Fin m, ⌊(M n : ℝ) / ↑(m + 1) + sqrt ↑(M n) * y ⟨x.val, x.isLt⟩⌋₊ =
        ∑ j : Fin m, ⌊(M n : ℝ) / ↑(m + 1) + sqrt ↑(M n) * y j⌋₊ :=
      Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hcongr]
    exact Nat.add_sub_of_le hn.2
  have hlim : ∀ i : Fin d, Tendsto
      (fun n ↦ ((latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / sqrt (M n))
      atTop (𝓝 (zeroSumExt y i)) := fun i ↦ by
    have hdiff_bd : ∀ᶠ n in atTop,
        |(latticeRoundBeta d (M n) y i : ℝ) - ((M n : ℝ) / d + sqrt (M n) * zeroSumExt y i)| ≤
          (d : ℝ) := by
      filter_upwards [hev] with n hn
      by_cases hi : (i : ℕ) < d - 1
      · simp only [latticeRoundBeta_def, zeroSumExt_def, hi, ↓reduceDIte]
        have h1 := Nat.floor_le (hn.1 ⟨i, hi⟩)
        have h2 := Nat.lt_floor_add_one ((M n : ℝ) / d + sqrt (M n) * y ⟨i, hi⟩)
        have hd1R : (1 : ℝ) ≤ d := by exact_mod_cast hd1
        rw [abs_le]
        constructor <;> linarith
      · simp only [latticeRoundBeta_def, zeroSumExt_def, hi, ↓reduceDIte]
        rw [Nat.cast_sub hn.2]
        have hsum_err :
            |∑ j : Fin (d - 1), ((Nat.floor ((M n : ℝ) / d + sqrt (M n) * y j) : ℝ) -
              ((M n : ℝ) / d + sqrt (M n) * y j))| ≤ (d - 1 : ℕ) := by
          calc |∑ j : Fin (d - 1), _|
              ≤ ∑ j : Fin (d - 1), |(Nat.floor ((M n : ℝ) / d + sqrt (M n) * y j) : ℝ) -
                  ((M n : ℝ) / d + sqrt (M n) * y j)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _j : Fin (d - 1), (1 : ℝ) := Finset.sum_le_sum fun j _ ↦ by
                have h1 := Nat.floor_le (hn.1 j)
                have h2 := Nat.lt_floor_add_one ((M n : ℝ) / d + sqrt (M n) * y j)
                rw [abs_le]; constructor <;> linarith
            _ = (d - 1 : ℕ) := by simp
        have hsum_id : ∑ j : Fin (d - 1), ((M n : ℝ) / d + sqrt (M n) * y j) =
            (M n : ℝ) - (M n : ℝ) / d + sqrt (M n) * ∑ j : Fin (d - 1), y j := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, ← Finset.mul_sum, Nat.cast_sub hd1, Nat.cast_one, sub_mul, one_mul,
            mul_div_cancel₀ _ hd_pos.ne']
        have heq : ((M n : ℝ) - ↑(∑ j : Fin (d - 1),
              Nat.floor ((M n : ℝ) / d + sqrt (M n) * y j))) -
              ((M n : ℝ) / d + sqrt (M n) * (-∑ j : Fin (d - 1), y j)) =
            -(∑ j : Fin (d - 1), ((Nat.floor ((M n : ℝ) / d + sqrt (M n) * y j) : ℝ) -
              ((M n : ℝ) / d + sqrt (M n) * y j))) := by
          rw [Nat.cast_sum, Finset.sum_sub_distrib, hsum_id]
          ring
        rw [heq, abs_neg]
        exact hsum_err.trans (by exact_mod_cast Nat.sub_le d 1)
    have hsqrt_top : Tendsto (fun n ↦ sqrt (M n : ℝ)) atTop atTop :=
      tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hM)
    have h_ev_err : ∀ᶠ n in atTop,
        |((latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / sqrt (M n) - zeroSumExt y i| ≤
          (d : ℝ) / sqrt (M n) := by
      filter_upwards [hdiff_bd, hM.eventually (eventually_ge_atTop 1)] with n hn hMn
      have hsq_pos : 0 < sqrt (M n : ℝ) := sqrt_pos.mpr (by exact_mod_cast hMn)
      have hrew : ((latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / sqrt (M n) -
            zeroSumExt y i =
          ((latticeRoundBeta d (M n) y i : ℝ) - ((M n : ℝ) / d + sqrt (M n) * zeroSumExt y i)) /
            sqrt (M n) := by field_simp [hsq_pos.ne']; ring
      rw [hrew, abs_div, abs_of_pos hsq_pos]
      exact div_le_div_of_nonneg_right hn hsq_pos.le
    have hzero : Tendsto
        (fun n ↦ ((latticeRoundBeta d (M n) y i : ℝ) - (M n : ℝ) / d) / sqrt (M n) -
          zeroSumExt y i)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        ((tendsto_const_nhds (x := (d : ℝ))).div_atTop hsqrt_top)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) h_ev_err
    simpa using hzero.add (tendsto_const_nhds (x := zeroSumExt y i))
  exact tendsto_multinomial_uniform_ratio hd hM hsum hlim

end Real
