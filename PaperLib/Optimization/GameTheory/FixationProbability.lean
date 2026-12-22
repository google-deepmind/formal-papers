module

public import PaperLib.Probability.MarkovChain.Unichain
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Tactic.FinCases

/-!
# Finite-Population Birth-Death Fixation Probabilities and Rare-Mutation Chains

This module develops the finite-population birth-death evolutionary dynamics under the Fermi
imitation rule, the closed-form fixation probability for general one-step birth-death processes,
the exponential reversal ratio for Fermi fixation probabilities, and the associated rare-mutation
limit Markov chain on a finite strategy set:

1. **Fermi imitation rule**:
   `GameTheory.fermiImitationProb` defines $p_\beta(\Delta) = (1 + e^{-\beta \Delta})^{-1}$
   together with positivity, upper bound $< 1$, neutral evaluations at $\beta = 0$ and $\Delta = 0$,
   complementary symmetry $p_\beta(\Delta) + p_\beta(-\Delta) = 1$, the detailed-balance ratio
   $p_\beta(-\Delta) / p_\beta(\Delta) = e^{-\beta \Delta}$, and strict monotonicity for
   $\beta > 0$.
2. **Birth-death transition rates and fixation probability**:
   `GameTheory.birthDeathTransitionPos` and `GameTheory.birthDeathTransitionNeg` define the
   one-step birth-death rates $T^+(x)$ and $T^-(x)$ for a population of size $Z$, satisfying
   $T^-(x) / T^+(x) = e^{-\beta (f_I(x) - f_J(x))}$ on interior states $1 \le x < Z$.
   `GameTheory.fixationProb` defines the general birth-death fixation probability
   $\rho = \bigl(1 + \sum_{m=1}^{Z-1} \prod_{k=1}^m T^-(k)/T^+(k)\bigr)^{-1}$, establishing
   positivity, $\rho \le 1$, strict inequality $\rho < 1$ for $Z \ge 2$, the neutral drift value
   $\rho = 1/Z$, and the general reversal ratio `GameTheory.fixationProb_reverse_div`.
   For the Fermi process `GameTheory.fermiFixationProb`, this specializes to the exponential sum
   representation `GameTheory.fermiFixationProb_eq_inv_sum_exp`, the exact reversal ratio
   `GameTheory.fermiFixationProb_reverse_div_eq_exp`, and the strict and non-strict dominance
   characterizations `GameTheory.fermiFixationProb_lt_iff` and
   `GameTheory.fermiFixationProb_le_iff`.
3. **Rare-mutation limit Markov chain**:
   For any finite strategy set $S$ with $|S| \ge 2$ and fixation-probability matrix $\rho$,
   `GameTheory.rareMutationMatrix` constructs the embedded monomorphic transition matrix on $S$,
   shown to be row-stochastic (`GameTheory.isStochasticMatrix_rareMutationMatrix`), irreducible
   when all off-diagonal fixation probabilities are positive
   (`GameTheory.isIrreducible_rareMutationMatrix`), unichain
   (`GameTheory.isUnichain_rareMutationMatrix`), and to admit a unique stationary probability
   distribution (`GameTheory.existsUnique_stationary_rareMutationMatrix`).
4. **Two-strategy witnesses**:
   Explicit neutral-drift and strict-dominance checks on `Fin 2` demonstrate both positive
   stationarity and non-uniformity under asymmetric payoffs.

All results are proved under standard Lean axioms.

## Main declarations

- `GameTheory.fermiImitationProb`, `GameTheory.fermiImitationProb_pos`,
  `GameTheory.fermiImitationProb_lt_one`, `GameTheory.fermiImitationProb_add_neg`,
  `GameTheory.fermiImitationProb_neg_div_pos`, `GameTheory.fermiImitationProb_strictMono`
- `GameTheory.birthDeathTransitionPos`, `GameTheory.birthDeathTransitionNeg`,
  `GameTheory.birthDeathTransitionNeg_div_pos`
- `GameTheory.fixationProb`, `GameTheory.fixationProb_neutral`,
  `GameTheory.fixationProb_reverse_div`
- `GameTheory.fermiFixationProb`, `GameTheory.fermiFixationProb_eq_inv_sum_exp`,
  `GameTheory.fermiFixationProb_reverse_div_eq_exp`, `GameTheory.fermiFixationProb_lt_iff`,
  `GameTheory.fermiFixationProb_le_iff`
- `GameTheory.rareMutationMatrix`, `GameTheory.isStochasticMatrix_rareMutationMatrix`,
  `GameTheory.isIrreducible_rareMutationMatrix`, `GameTheory.isUnichain_rareMutationMatrix`,
  `GameTheory.existsUnique_stationary_rareMutationMatrix`

## References

* Ogbo Ndidi Bianca, Aiman Elgarig, The Anh Han, *Evolution of Coordination in Pairwise and
  Multi-player Interactions via Prior Commitments*, arXiv:2009.11727 (2020) (source licensed
  under CC BY 4.0).
-/

public section

namespace GameTheory

open scoped BigOperators
open ProbabilityTheory

/-! ### Fermi Imitation Rule -/

/-- The Fermi imitation probability `(1 + exp (-β * Δ))⁻¹` at selection intensity `β` and
payoff difference `Δ`. -/
noncomputable def fermiImitationProb (β Δ : ℝ) : ℝ :=
  (1 + Real.exp (-β * Δ))⁻¹

/-- Unapplied definitional equation for `fermiImitationProb`. -/
theorem fermiImitationProb_def :
    fermiImitationProb = fun β Δ ↦ (1 + Real.exp (-β * Δ))⁻¹ := by rfl

/-- Evaluation formula for `fermiImitationProb`. -/
@[simp, grind =]
theorem fermiImitationProb_apply (β Δ : ℝ) :
    fermiImitationProb β Δ = (1 + Real.exp (-β * Δ))⁻¹ := by rfl

/-- The Fermi imitation probability is strictly positive for all `β` and `Δ`. -/
theorem fermiImitationProb_pos (β Δ : ℝ) : 0 < fermiImitationProb β Δ := by
  rw [fermiImitationProb_apply]
  exact inv_pos.mpr (by linarith [Real.exp_pos (-β * Δ)])

/-- The Fermi imitation probability is strictly less than `1` for all `β` and `Δ`. -/
theorem fermiImitationProb_lt_one (β Δ : ℝ) : fermiImitationProb β Δ < 1 := by
  rw [fermiImitationProb_apply]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-β * Δ)])

/-- At zero selection intensity `β = 0`, the Fermi imitation probability equals `1 / 2`. -/
theorem fermiImitationProb_zero_beta (Δ : ℝ) : fermiImitationProb 0 Δ = 1 / 2 := by
  rw [fermiImitationProb_apply]
  norm_num

/-- At zero payoff difference `Δ = 0`, the Fermi imitation probability equals `1 / 2`. -/
theorem fermiImitationProb_zero_diff (β : ℝ) : fermiImitationProb β 0 = 1 / 2 := by
  rw [fermiImitationProb_apply]
  norm_num

/-- Complementary Fermi imitation probabilities sum to `1`. -/
theorem fermiImitationProb_add_neg (β Δ : ℝ) :
    fermiImitationProb β Δ + fermiImitationProb β (-Δ) = 1 := by
  rw [fermiImitationProb_apply, fermiImitationProb_apply]
  have h1 : 0 < 1 + Real.exp (-β * Δ) := by linarith [Real.exp_pos (-β * Δ)]
  have h2 : 0 < 1 + Real.exp (-β * -Δ) := by linarith [Real.exp_pos (-β * -Δ)]
  have hexp : Real.exp (-β * -Δ) = (Real.exp (-β * Δ))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  have he : Real.exp (-β * Δ) ≠ 0 := (Real.exp_pos (-β * Δ)).ne'
  rw [hexp]
  field_simp [h1.ne', h2.ne', he]
  ring

/-- The ratio of reverse to forward Fermi imitation probabilities equals `exp (-β * Δ)`. -/
theorem fermiImitationProb_neg_div_pos (β Δ : ℝ) :
    fermiImitationProb β (-Δ) / fermiImitationProb β Δ = Real.exp (-β * Δ) := by
  rw [fermiImitationProb_apply, fermiImitationProb_apply]
  have h1 : 0 < 1 + Real.exp (-β * Δ) := by linarith [Real.exp_pos (-β * Δ)]
  have h2 : 0 < 1 + Real.exp (-β * -Δ) := by linarith [Real.exp_pos (-β * -Δ)]
  have hexp : Real.exp (-β * -Δ) = (Real.exp (-β * Δ))⁻¹ := by
    rw [← Real.exp_neg]
    ring_nf
  have he : Real.exp (-β * Δ) ≠ 0 := (Real.exp_pos (-β * Δ)).ne'
  rw [hexp]
  field_simp [h1.ne', h2.ne', he]
  ring

/-- For strictly positive selection intensity `β > 0`, the Fermi imitation probability is strictly
increasing in the payoff difference `Δ`. -/
theorem fermiImitationProb_strictMono {β : ℝ} (hβ : 0 < β) :
    StrictMono (fermiImitationProb β) := by
  intro Δ₁ Δ₂ hΔ
  rw [fermiImitationProb_apply, fermiImitationProb_apply]
  have hlt : -β * Δ₂ < -β * Δ₁ := by nlinarith
  have hexp : Real.exp (-β * Δ₂) < Real.exp (-β * Δ₁) := Real.exp_lt_exp.mpr hlt
  have hpos : 0 < 1 + Real.exp (-β * Δ₂) := by linarith [Real.exp_pos (-β * Δ₂)]
  exact inv_strictAnti₀ hpos (by linarith)

/-! ### Finite-Population Birth-Death Transition Rates -/

/-- Forward one-step transition rate `T^+(x)` for the number of `I`-strategists to increase from
`x` to `x + 1` in a population of size `Z` under Fermi imitation with intensity `β`. -/
noncomputable def birthDeathTransitionPos (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) : ℝ :=
  ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) * fermiImitationProb β (fI x - fJ x)

/-- Unapplied definitional equation for `birthDeathTransitionPos`. -/
theorem birthDeathTransitionPos_def :
    birthDeathTransitionPos = fun (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) ↦
      ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) * fermiImitationProb β (fI x - fJ x) := by rfl

/-- Evaluation formula for `birthDeathTransitionPos`. -/
@[simp, grind =]
theorem birthDeathTransitionPos_apply (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) :
    birthDeathTransitionPos Z β fI fJ x =
      ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) * fermiImitationProb β (fI x - fJ x) := by rfl

/-- Backward one-step transition rate `T^-(x)` for the number of `I`-strategists to decrease from
`x` to `x - 1` in a population of size `Z` under Fermi imitation with intensity `β`. -/
noncomputable def birthDeathTransitionNeg (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) : ℝ :=
  ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) * fermiImitationProb β (fJ x - fI x)

/-- Unapplied definitional equation for `birthDeathTransitionNeg`. -/
theorem birthDeathTransitionNeg_def :
    birthDeathTransitionNeg = fun (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) ↦
      ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) * fermiImitationProb β (fJ x - fI x) := by rfl

/-- Evaluation formula for `birthDeathTransitionNeg`. -/
@[simp, grind =]
theorem birthDeathTransitionNeg_apply (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) :
    birthDeathTransitionNeg Z β fI fJ x =
      ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) * fermiImitationProb β (fJ x - fI x) := by rfl

/-- The forward birth-death transition rate is strictly positive on interior states `1 ≤ x < Z`. -/
theorem birthDeathTransitionPos_pos {Z x : ℕ} {β : ℝ} {fI fJ : ℕ → ℝ}
    (hx₁ : 1 ≤ x) (hx₂ : x < Z) :
    0 < birthDeathTransitionPos Z β fI fJ x := by
  rw [birthDeathTransitionPos_apply]
  have hZ : (0 : ℝ) < Z := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hx₁.trans hx₂.le))
  have hx : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hx₁)
  have hZx : (0 : ℝ) < (Z : ℝ) - x := by
    have : (x : ℝ) < Z := by exact_mod_cast hx₂
    linarith
  exact mul_pos (mul_pos (div_pos hZx hZ) (div_pos hx hZ)) (fermiImitationProb_pos β _)

/-- The backward birth-death transition rate is strictly positive on interior states `1 ≤ x < Z`. -/
theorem birthDeathTransitionNeg_pos {Z x : ℕ} {β : ℝ} {fI fJ : ℕ → ℝ}
    (hx₁ : 1 ≤ x) (hx₂ : x < Z) :
    0 < birthDeathTransitionNeg Z β fI fJ x := by
  rw [birthDeathTransitionNeg_apply]
  have hZ : (0 : ℝ) < Z := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hx₁.trans hx₂.le))
  have hx : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hx₁)
  have hZx : (0 : ℝ) < (Z : ℝ) - x := by
    have : (x : ℝ) < Z := by exact_mod_cast hx₂
    linarith
  exact mul_pos (mul_pos (div_pos hZx hZ) (div_pos hx hZ)) (fermiImitationProb_pos β _)

/-- Swapping the payoff functions exchanges the backward and forward birth-death rates. -/
theorem birthDeathTransitionNeg_eq_pos_swap (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) (x : ℕ) :
    birthDeathTransitionNeg Z β fI fJ x = birthDeathTransitionPos Z β fJ fI x := by rfl

/-- On every interior state `1 ≤ x < Z`, the ratio `T^-(x) / T^+(x)` of Fermi birth-death rates
equals `exp (-β * (fI x - fJ x))`. -/
theorem birthDeathTransitionNeg_div_pos {Z x : ℕ} {β : ℝ} {fI fJ : ℕ → ℝ}
    (hx₁ : 1 ≤ x) (hx₂ : x < Z) :
    birthDeathTransitionNeg Z β fI fJ x / birthDeathTransitionPos Z β fI fJ x =
      Real.exp (-β * (fI x - fJ x)) := by
  rw [birthDeathTransitionNeg_apply, birthDeathTransitionPos_apply]
  have hZ : (0 : ℝ) < Z := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (hx₁.trans hx₂.le))
  have hx : (0 : ℝ) < x := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hx₁)
  have hZx : (0 : ℝ) < (Z : ℝ) - x := by
    have : (x : ℝ) < Z := by exact_mod_cast hx₂
    linarith
  have hfac : ((Z : ℝ) - x) / Z * ((x : ℝ) / Z) ≠ 0 :=
    (mul_pos (div_pos hZx hZ) (div_pos hx hZ)).ne'
  rw [mul_div_mul_left _ _ hfac]
  have hneg : fJ x - fI x = -(fI x - fJ x) := by ring
  rw [hneg]
  exact fermiImitationProb_neg_div_pos β (fI x - fJ x)

/-! ### General Birth-Death Fixation Probability -/

/-- Fixation probability of a single mutant in a population of size `Z` evolving according to a
one-step birth-death process with interior rates `tPlus` and `tMinus`. -/
noncomputable def fixationProb (Z : ℕ) (tPlus tMinus : ℕ → ℝ) : ℝ :=
  (1 + ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k)⁻¹

/-- Unapplied definitional equation for `fixationProb`. -/
theorem fixationProb_def :
    fixationProb = fun Z tPlus tMinus ↦
      (1 + ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k)⁻¹ := by rfl

/-- Evaluation formula for `fixationProb`. -/
@[simp, grind =]
theorem fixationProb_apply (Z : ℕ) (tPlus tMinus : ℕ → ℝ) :
    fixationProb Z tPlus tMinus =
      (1 + ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k)⁻¹ := by rfl

private theorem prod_ratio_nonneg {Z m : ℕ} {tPlus tMinus : ℕ → ℝ}
    (hm : m ∈ Finset.Icc 1 (Z - 1))
    (hPlus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tPlus k)
    (hMinus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 ≤ tMinus k) :
    0 ≤ ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k := by
  refine Finset.prod_nonneg fun k hk ↦ ?_
  have hk' : k ∈ Finset.Icc 1 (Z - 1) :=
    Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans
      (Finset.mem_Icc.mp hm).2⟩
  exact div_nonneg (hMinus k hk') (hPlus k hk').le

/-- The birth-death fixation probability is strictly positive when `tPlus > 0` and `tMinus ≥ 0` on
`{1, ..., Z - 1}`. -/
theorem fixationProb_pos {Z : ℕ} {tPlus tMinus : ℕ → ℝ}
    (hPlus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tPlus k)
    (hMinus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 ≤ tMinus k) :
    0 < fixationProb Z tPlus tMinus := by
  rw [fixationProb_apply]
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k :=
    Finset.sum_nonneg fun m hm ↦ prod_ratio_nonneg hm hPlus hMinus
  exact inv_pos.mpr (by linarith)

/-- The birth-death fixation probability is at most `1` when `tPlus > 0` and `tMinus ≥ 0` on
`{1, ..., Z - 1}`. -/
theorem fixationProb_le_one {Z : ℕ} {tPlus tMinus : ℕ → ℝ}
    (hPlus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tPlus k)
    (hMinus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 ≤ tMinus k) :
    fixationProb Z tPlus tMinus ≤ 1 := by
  rw [fixationProb_apply]
  have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k :=
    Finset.sum_nonneg fun m hm ↦ prod_ratio_nonneg hm hPlus hMinus
  exact inv_le_one_of_one_le₀ (by linarith)

/-- For `Z ≥ 2` and strictly positive interior rates, the birth-death fixation probability is
strictly less than `1`. -/
theorem fixationProb_lt_one {Z : ℕ} {tPlus tMinus : ℕ → ℝ} (hZ : 2 ≤ Z)
    (hPlus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tPlus k)
    (hMinus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tMinus k) :
    fixationProb Z tPlus tMinus < 1 := by
  rw [fixationProb_apply]
  have h1mem : (1 : ℕ) ∈ Finset.Icc 1 (Z - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hterm : 0 < ∏ k ∈ Finset.Icc 1 1, tMinus k / tPlus k := by
    simp only [Finset.Icc_self, Finset.prod_singleton]
    exact div_pos (hMinus 1 h1mem) (hPlus 1 h1mem)
  have hsum : 0 < ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k :=
    lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun m hm ↦ prod_ratio_nonneg hm hPlus (fun k hk ↦ (hMinus k hk).le)) h1mem)
  exact inv_lt_one_of_one_lt₀ (by linarith)

/-- In a population of size `1`, the fixation probability equals `1`. -/
theorem fixationProb_one (tPlus tMinus : ℕ → ℝ) :
    fixationProb 1 tPlus tMinus = 1 := by
  rw [fixationProb_apply]
  simp

/-- Under neutral drift (`tMinus = tPlus ≠ 0` on interior states) in a population of size `Z ≥ 1`,
the fixation probability equals `Z⁻¹`. -/
theorem fixationProb_neutral {Z : ℕ} (hZ : 1 ≤ Z) {tPlus tMinus : ℕ → ℝ}
    (hEq : ∀ k ∈ Finset.Icc 1 (Z - 1), tMinus k = tPlus k)
    (hNe : ∀ k ∈ Finset.Icc 1 (Z - 1), tPlus k ≠ 0) :
    fixationProb Z tPlus tMinus = (Z : ℝ)⁻¹ := by
  rw [fixationProb_apply]
  have hprod : ∀ m ∈ Finset.Icc 1 (Z - 1),
      (∏ k ∈ Finset.Icc 1 m, tMinus k / tPlus k) = 1 := by
    intro m hm
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk' : k ∈ Finset.Icc 1 (Z - 1) :=
      Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans
        (Finset.mem_Icc.mp hm).2⟩
    rw [hEq k hk', div_self (hNe k hk')]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  congr 1
  have hsub : Z - 1 + 1 - 1 = Z - 1 := by omega
  rw [hsub, Nat.cast_sub hZ]
  ring

private theorem sum_Icc_zero_eq_one_add {N : ℕ} (f : ℕ → ℝ) (hf0 : f 0 = 1) :
    ∑ m ∈ Finset.Icc 0 N, f m = 1 + ∑ m ∈ Finset.Icc 1 N, f m := by
  have h0 : (0 : ℕ) ∈ Finset.Icc 0 N := Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le N⟩
  rw [← Finset.add_sum_erase _ _ h0, hf0]
  have heq : (Finset.Icc 0 N).erase 0 = Finset.Icc 1 N := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_Icc]
    omega
  rw [heq]

private theorem prod_rev_ratio_mul {Z m : ℕ} (hZ : 1 ≤ Z) (hm : m ≤ Z - 1) {r : ℕ → ℝ}
    (hr : ∀ k ∈ Finset.Icc 1 (Z - 1), r k ≠ 0) :
    (∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹) * (∏ k ∈ Finset.Icc 1 (Z - 1), r k) =
      ∏ k ∈ Finset.Icc 1 (Z - 1 - m), r k := by
  have hdisj : Disjoint (Finset.Icc 1 (Z - 1 - m)) (Finset.Icc (Z - m) (Z - 1)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have hunion : Finset.Icc 1 (Z - 1) =
      Finset.Icc 1 (Z - 1 - m) ∪ Finset.Icc (Z - m) (Z - 1) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hbij : ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹ =
      (∏ j ∈ Finset.Icc (Z - m) (Z - 1), r j)⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_bij (fun k _ ↦ Z - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Icc] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Icc] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_Icc] at hj
      exact ⟨Z - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k _
      rfl
  rw [hbij, hunion, Finset.prod_union hdisj]
  have hne : ∏ j ∈ Finset.Icc (Z - m) (Z - 1), r j ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ hr j ?_
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  rw [← mul_assoc, mul_comm _ (∏ x ∈ Finset.Icc 1 (Z - 1 - m), r x), mul_assoc,
    inv_mul_cancel₀ hne, mul_one]

/-- General birth-death fixation probability reversal ratio: reversing the roles of the two types
scales the fixation probability by the product of all interior backward-to-forward rate ratios. -/
theorem fixationProb_reverse_div {Z : ℕ}
    {tPlus tMinus tPlusRev tMinusRev : ℕ → ℝ}
    (hPlusRev : ∀ k ∈ Finset.Icc 1 (Z - 1), tPlusRev k = tMinus (Z - k))
    (hMinusRev : ∀ k ∈ Finset.Icc 1 (Z - 1), tMinusRev k = tPlus (Z - k))
    (hPlus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tPlus k)
    (hMinus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < tMinus k) :
    fixationProb Z tPlusRev tMinusRev / fixationProb Z tPlus tMinus =
      ∏ k ∈ Finset.Icc 1 (Z - 1), tMinus k / tPlus k := by
  by_cases hZ : 1 ≤ Z
  · let r : ℕ → ℝ := fun k ↦ tMinus k / tPlus k
    have hr_pos : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < r k := fun k hk ↦
      div_pos (hMinus k hk) (hPlus k hk)
    have hP_pos : 0 < ∏ k ∈ Finset.Icc 1 (Z - 1), r k :=
      Finset.prod_pos hr_pos
    have hD_eq : 1 + ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, r k =
        ∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, r k :=
      (sum_Icc_zero_eq_one_add (fun m ↦ ∏ k ∈ Finset.Icc 1 m, r k) (by simp)).symm
    have hDrev_eq :
        1 + ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, tMinusRev k / tPlusRev k =
        ∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹ := by
      rw [sum_Icc_zero_eq_one_add (fun m ↦ ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹) (by simp)]
      congr 1
      refine Finset.sum_congr rfl fun m hm ↦ Finset.prod_congr rfl fun k hk ↦ ?_
      have hk' : k ∈ Finset.Icc 1 (Z - 1) :=
        Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans
          (Finset.mem_Icc.mp hm).2⟩
      rw [hMinusRev k hk', hPlusRev k hk', inv_div]
    have hD_pos : 0 < ∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, r k := by
      rw [← hD_eq]
      have hsum : 0 ≤ ∑ m ∈ Finset.Icc 1 (Z - 1), ∏ k ∈ Finset.Icc 1 m, r k :=
        Finset.sum_nonneg fun m hm ↦ prod_ratio_nonneg hm hPlus (fun k hk ↦ (hMinus k hk).le)
      linarith
    have hmul : (∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹) *
        (∏ k ∈ Finset.Icc 1 (Z - 1), r k) =
        ∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, r k := by
      rw [Finset.sum_mul]
      have hterm : ∀ m ∈ Finset.Icc 0 (Z - 1),
          (∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹) * (∏ k ∈ Finset.Icc 1 (Z - 1), r k) =
            ∏ k ∈ Finset.Icc 1 (Z - 1 - m), r k := fun m hm ↦
        prod_rev_ratio_mul hZ (Finset.mem_Icc.mp hm).2 (fun k hk ↦ (hr_pos k hk).ne')
      rw [Finset.sum_congr rfl hterm]
      refine Finset.sum_bij (fun m _ ↦ Z - 1 - m) ?_ ?_ ?_ ?_
      · intro m hm
        simp only [Finset.mem_Icc] at hm ⊢
        omega
      · intro m₁ hm₁ m₂ hm₂ heq
        simp only [Finset.mem_Icc] at hm₁ hm₂
        omega
      · intro j hj
        simp only [Finset.mem_Icc] at hj
        exact ⟨Z - 1 - j, Finset.mem_Icc.mpr ⟨Nat.zero_le _, by omega⟩, by omega⟩
      · intro m _
        rfl
    have hDrev_pos : 0 < ∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹ := by
      have hnonneg : 0 ≤ ∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹ := by
        refine Finset.sum_nonneg fun m hm ↦ Finset.prod_nonneg fun k hk ↦ ?_
        have hk' : Z - k ∈ Finset.Icc 1 (Z - 1) := by
          simp only [Finset.mem_Icc] at hm hk ⊢
          omega
        exact inv_nonneg.mpr (hr_pos (Z - k) hk').le
      nlinarith
    rw [fixationProb_apply, fixationProb_apply, hDrev_eq, hD_eq]
    rw [div_eq_iff (inv_ne_zero hD_pos.ne')]
    have hinv : (∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, (r (Z - k))⁻¹)⁻¹ =
        (∏ k ∈ Finset.Icc 1 (Z - 1), r k) *
          (∑ m ∈ Finset.Icc 0 (Z - 1), ∏ k ∈ Finset.Icc 1 m, r k)⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq₀ hD_pos.ne', inv_mul_eq_iff_eq_mul₀ hDrev_pos.ne']
      exact hmul.symm
    exact hinv
  · have hZ0 : Z = 0 := by omega
    subst hZ0
    simp [fixationProb_apply]

/-! ### Fermi Process Fixation Probability -/

/-- Fixation probability of a single mutant of type `I` invading a resident population of type `J`
of size `Z` under the Fermi imitation process at selection intensity `β`. -/
noncomputable def fermiFixationProb (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) : ℝ :=
  fixationProb Z (birthDeathTransitionPos Z β fI fJ) (birthDeathTransitionNeg Z β fI fJ)

/-- Unapplied definitional equation for `fermiFixationProb`. -/
theorem fermiFixationProb_def :
    fermiFixationProb = fun Z β fI fJ ↦
      fixationProb Z (birthDeathTransitionPos Z β fI fJ)
        (birthDeathTransitionNeg Z β fI fJ) := by rfl

/-- Evaluation formula for `fermiFixationProb`. -/
@[simp, grind =]
theorem fermiFixationProb_apply (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β fI fJ =
      fixationProb Z (birthDeathTransitionPos Z β fI fJ)
        (birthDeathTransitionNeg Z β fI fJ) := by rfl

/-- The Fermi fixation probability is strictly positive for all `Z`, `β`, `fI`, and `fJ`. -/
theorem fermiFixationProb_pos (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) :
    0 < fermiFixationProb Z β fI fJ := by
  rw [fermiFixationProb_apply]
  refine fixationProb_pos ?_ ?_
  · intro k hk
    exact birthDeathTransitionPos_pos (Finset.mem_Icc.mp hk).1 (by
      have := (Finset.mem_Icc.mp hk).2
      have := (Finset.mem_Icc.mp hk).1
      omega)
  · intro k hk
    exact (birthDeathTransitionNeg_pos (Finset.mem_Icc.mp hk).1 (by
      have := (Finset.mem_Icc.mp hk).2
      have := (Finset.mem_Icc.mp hk).1
      omega)).le

/-- The Fermi fixation probability is at most `1` for all `Z`, `β`, `fI`, and `fJ`. -/
theorem fermiFixationProb_le_one (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β fI fJ ≤ 1 := by
  rw [fermiFixationProb_apply]
  refine fixationProb_le_one ?_ ?_
  · intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    exact birthDeathTransitionPos_pos hk1 (by omega)
  · intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    exact (birthDeathTransitionNeg_pos hk1 (by omega)).le

/-- For `Z ≥ 2`, the Fermi fixation probability is strictly less than `1`. -/
theorem fermiFixationProb_lt_one {Z : ℕ} (hZ : 2 ≤ Z) (β : ℝ) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β fI fJ < 1 := by
  rw [fermiFixationProb_apply]
  refine fixationProb_lt_one hZ ?_ ?_
  · intro k hk
    exact birthDeathTransitionPos_pos (Finset.mem_Icc.mp hk).1 (by
      have := (Finset.mem_Icc.mp hk).2
      omega)
  · intro k hk
    exact birthDeathTransitionNeg_pos (Finset.mem_Icc.mp hk).1 (by
      have := (Finset.mem_Icc.mp hk).2
      omega)

/-- Exponential sum closed form for the Fermi fixation probability. -/
theorem fermiFixationProb_eq_inv_sum_exp (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β fI fJ =
      (1 + ∑ m ∈ Finset.Icc 1 (Z - 1),
        Real.exp (-β * ∑ k ∈ Finset.Icc 1 m, (fI k - fJ k)))⁻¹ := by
  rw [fermiFixationProb_apply, fixationProb_apply]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hprod : ∏ k ∈ Finset.Icc 1 m,
      birthDeathTransitionNeg Z β fI fJ k / birthDeathTransitionPos Z β fI fJ k =
      ∏ k ∈ Finset.Icc 1 m, Real.exp (-β * (fI k - fJ k)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hk2 : k < Z := by
      have hm1 := (Finset.mem_Icc.mp hm).1
      have hm2 := (Finset.mem_Icc.mp hm).2
      have hk2' := (Finset.mem_Icc.mp hk).2
      omega
    exact birthDeathTransitionNeg_div_pos hk1 hk2
  rw [hprod, ← Real.exp_sum, Finset.mul_sum]

/-- Exact exponential reversal ratio for the Fermi fixation probability. -/
theorem fermiFixationProb_reverse_div_eq_exp (Z : ℕ) (β : ℝ) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β (fun y ↦ fJ (Z - y)) (fun y ↦ fI (Z - y)) /
      fermiFixationProb Z β fI fJ =
      Real.exp (-β * ∑ x ∈ Finset.Icc 1 (Z - 1), (fI x - fJ x)) := by
  rw [fermiFixationProb_apply, fermiFixationProb_apply]
  have hrev_pos : ∀ k ∈ Finset.Icc 1 (Z - 1),
      birthDeathTransitionPos Z β (fun y ↦ fJ (Z - y)) (fun y ↦ fI (Z - y)) k =
        birthDeathTransitionNeg Z β fI fJ (Z - k) := by
    intro k hk
    have hkZ : k ≤ Z := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [birthDeathTransitionPos_apply, birthDeathTransitionNeg_apply, Nat.cast_sub hkZ]
    have hcoeff : ((Z : ℝ) - k) / Z * ((k : ℝ) / Z) =
        ((Z : ℝ) - ((Z : ℝ) - k)) / Z * (((Z : ℝ) - k) / Z) := by ring
    rw [hcoeff]
  have hrev_neg : ∀ k ∈ Finset.Icc 1 (Z - 1),
      birthDeathTransitionNeg Z β (fun y ↦ fJ (Z - y)) (fun y ↦ fI (Z - y)) k =
        birthDeathTransitionPos Z β fI fJ (Z - k) := by
    intro k hk
    have hkZ : k ≤ Z := by
      have := (Finset.mem_Icc.mp hk).2
      omega
    rw [birthDeathTransitionNeg_apply, birthDeathTransitionPos_apply, Nat.cast_sub hkZ]
    have hcoeff : ((Z : ℝ) - k) / Z * ((k : ℝ) / Z) =
        ((Z : ℝ) - ((Z : ℝ) - k)) / Z * (((Z : ℝ) - k) / Z) := by ring
    rw [hcoeff]
  have hPlus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < birthDeathTransitionPos Z β fI fJ k := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    exact birthDeathTransitionPos_pos hk1 (by omega)
  have hMinus : ∀ k ∈ Finset.Icc 1 (Z - 1), 0 < birthDeathTransitionNeg Z β fI fJ k := by
    intro k hk
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    exact birthDeathTransitionNeg_pos hk1 (by omega)
  rw [fixationProb_reverse_div hrev_pos hrev_neg hPlus hMinus]
  have hprod : ∏ k ∈ Finset.Icc 1 (Z - 1),
      birthDeathTransitionNeg Z β fI fJ k / birthDeathTransitionPos Z β fI fJ k =
      ∏ k ∈ Finset.Icc 1 (Z - 1), Real.exp (-β * (fI k - fJ k)) := by
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hk1 := (Finset.mem_Icc.mp hk).1
    have hk2 := (Finset.mem_Icc.mp hk).2
    exact birthDeathTransitionNeg_div_pos hk1 (by omega)
  rw [hprod, ← Real.exp_sum, Finset.mul_sum]

/-- For `β > 0`, strategy `I` strictly dominates `J` in fixation probability if and only if the
summed payoff advantage `∑_{x=1}^{Z-1} (fI x - fJ x)` is strictly positive. -/
theorem fermiFixationProb_lt_iff {Z : ℕ} {β : ℝ} (hβ : 0 < β) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β (fun y ↦ fJ (Z - y)) (fun y ↦ fI (Z - y)) <
      fermiFixationProb Z β fI fJ ↔
      0 < ∑ x ∈ Finset.Icc 1 (Z - 1), (fI x - fJ x) := by
  have hpos : 0 < fermiFixationProb Z β fI fJ := fermiFixationProb_pos Z β fI fJ
  rw [← div_lt_one hpos, fermiFixationProb_reverse_div_eq_exp Z β fI fJ, Real.exp_lt_one_iff]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- For `β > 0`, strategy `I` weakly dominates `J` in fixation probability if and only if the
summed payoff advantage `∑_{x=1}^{Z-1} (fI x - fJ x)` is nonnegative. -/
theorem fermiFixationProb_le_iff {Z : ℕ} {β : ℝ} (hβ : 0 < β) (fI fJ : ℕ → ℝ) :
    fermiFixationProb Z β (fun y ↦ fJ (Z - y)) (fun y ↦ fI (Z - y)) ≤
      fermiFixationProb Z β fI fJ ↔
      0 ≤ ∑ x ∈ Finset.Icc 1 (Z - 1), (fI x - fJ x) := by
  have hpos : 0 < fermiFixationProb Z β fI fJ := fermiFixationProb_pos Z β fI fJ
  rw [← div_le_one hpos, fermiFixationProb_reverse_div_eq_exp Z β fI fJ, Real.exp_le_one_iff]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-! ### Rare-Mutation Limit Markov Chain -/

/-- Embedded rare-mutation transition matrix on a finite strategy set `S` induced by pairwise
fixation probabilities `ρ i j` (transition from resident `i` to mutant `j`). -/
noncomputable def rareMutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : S → S → ℝ) : Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      1 - ∑ k ∈ Finset.univ.erase i, ρ i k / ((Fintype.card S : ℝ) - 1)
    else
      ρ i j / ((Fintype.card S : ℝ) - 1)

/-- Unapplied definitional equation for `rareMutationMatrix`. -/
theorem rareMutationMatrix_def {S : Type*} [Fintype S] [DecidableEq S] (ρ : S → S → ℝ) :
    rareMutationMatrix ρ = Matrix.of fun i j ↦
      if i = j then
        1 - ∑ k ∈ Finset.univ.erase i, ρ i k / ((Fintype.card S : ℝ) - 1)
      else
        ρ i j / ((Fintype.card S : ℝ) - 1) := by rfl

/-- Off-diagonal entry of `rareMutationMatrix`. -/
@[simp, grind =]
theorem rareMutationMatrix_apply_ne {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : S → S → ℝ) {i j : S} (hij : i ≠ j) :
    rareMutationMatrix ρ i j = ρ i j / ((Fintype.card S : ℝ) - 1) := by
  rw [rareMutationMatrix_def, Matrix.of_apply]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hij

/-- Diagonal entry of `rareMutationMatrix`. -/
@[simp, grind =]
theorem rareMutationMatrix_apply_diag {S : Type*} [Fintype S] [DecidableEq S]
    (ρ : S → S → ℝ) (i : S) :
    rareMutationMatrix ρ i i =
      1 - ∑ k ∈ Finset.univ.erase i, ρ i k / ((Fintype.card S : ℝ) - 1) := by
  rw [rareMutationMatrix_def, Matrix.of_apply]
  exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h

/-- The rare-mutation transition matrix is row-stochastic whenever `|S| ≥ 2` and all off-diagonal
fixation probabilities lie in `[0, 1]`. -/
theorem isStochasticMatrix_rareMutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {ρ : S → S → ℝ} (hS : 2 ≤ Fintype.card S)
    (hρ : ∀ i j, i ≠ j → 0 ≤ ρ i j ∧ ρ i j ≤ 1) :
    IsStochasticMatrix (rareMutationMatrix ρ) := by
  have hden : 0 < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
    linarith
  rw [isStochasticMatrix_iff]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · by_cases hij : i = j
    · subst hij
      rw [rareMutationMatrix_apply_diag]
      have hle : ∑ k ∈ Finset.univ.erase i, ρ i k / ((Fintype.card S : ℝ) - 1) ≤
          ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) / ((Fintype.card S : ℝ) - 1) := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hik : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        exact div_le_div_of_nonneg_right (hρ i k hik).2 hden.le
      have hcard : ((Finset.univ.erase i).card : ℝ) = (Fintype.card S : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
          Nat.cast_sub (by omega)]
        simp
      have hone : ∑ _k ∈ Finset.univ.erase i, (1 : ℝ) / ((Fintype.card S : ℝ) - 1) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, hcard, mul_one_div_cancel hden.ne']
      linarith
    · rw [rareMutationMatrix_apply_ne ρ hij]
      exact div_nonneg (hρ i j hij).1 hden.le
  · rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), rareMutationMatrix_apply_diag]
    have hsum : ∑ j ∈ Finset.univ.erase i, rareMutationMatrix ρ i j =
        ∑ k ∈ Finset.univ.erase i, ρ i k / ((Fintype.card S : ℝ) - 1) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      exact rareMutationMatrix_apply_ne ρ (Finset.mem_erase.mp hj).1.symm
    rw [hsum]
    ring

/-- The rare-mutation transition matrix is irreducible whenever `|S| ≥ 2` and all off-diagonal
fixation probabilities lie in `(0, 1]`. -/
theorem isIrreducible_rareMutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {ρ : S → S → ℝ} (hS : 2 ≤ Fintype.card S)
    (hρ : ∀ i j, i ≠ j → 0 < ρ i j ∧ ρ i j ≤ 1) :
    (rareMutationMatrix ρ).IsIrreducible := by
  have hStoch : IsStochasticMatrix (rareMutationMatrix ρ) :=
    isStochasticMatrix_rareMutationMatrix hS (fun i j hij ↦ ⟨(hρ i j hij).1.le, (hρ i j hij).2⟩)
  have hnn : ∀ i j, 0 ≤ rareMutationMatrix ρ i j := (isStochasticMatrix_iff _).mp hStoch |>.1
  have hden : 0 < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Fintype.card S := by exact_mod_cast hS
    linarith
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn]
  intro i j
  by_cases hij : i = j
  · subst hij
    have hcard : 0 < (Finset.univ.erase i).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      omega
    obtain ⟨m, hm⟩ := Finset.card_pos.mp hcard
    have hmi : m ≠ i := (Finset.mem_erase.mp hm).1
    have him : i ≠ m := hmi.symm
    refine ⟨2, by omega, ?_⟩
    rw [pow_two, Matrix.mul_apply]
    have hterm : 0 < rareMutationMatrix ρ i m * rareMutationMatrix ρ m i := by
      rw [rareMutationMatrix_apply_ne ρ him, rareMutationMatrix_apply_ne ρ hmi]
      exact mul_pos (div_pos (hρ i m him).1 hden) (div_pos (hρ m i hmi).1 hden)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum
      (fun l _ ↦ mul_nonneg (hnn i l) (hnn l i)) (Finset.mem_univ m))
  · refine ⟨1, by omega, ?_⟩
    rw [pow_one, rareMutationMatrix_apply_ne ρ hij]
    exact div_pos (hρ i j hij).1 hden

/-- The rare-mutation transition matrix is unichain whenever `|S| ≥ 2` and all off-diagonal
fixation probabilities lie in `(0, 1]`. -/
theorem isUnichain_rareMutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {ρ : S → S → ℝ} (hS : 2 ≤ Fintype.card S)
    (hρ : ∀ i j, i ≠ j → 0 < ρ i j ∧ ρ i j ≤ 1) :
    (rareMutationMatrix ρ).IsUnichain := by
  have : Nonempty S := Fintype.card_pos_iff.mp (by omega)
  have hStoch : IsStochasticMatrix (rareMutationMatrix ρ) :=
    isStochasticMatrix_rareMutationMatrix hS (fun i j hij ↦ ⟨(hρ i j hij).1.le, (hρ i j hij).2⟩)
  exact (isIrreducible_rareMutationMatrix hS hρ).isUnichain hStoch

/-- The rare-mutation transition matrix admits a unique stationary probability distribution
whenever `|S| ≥ 2` and all off-diagonal fixation probabilities lie in `(0, 1]`. -/
theorem existsUnique_stationary_rareMutationMatrix {S : Type*} [Fintype S] [DecidableEq S]
    {ρ : S → S → ℝ} (hS : 2 ≤ Fintype.card S)
    (hρ : ∀ i j, i ≠ j → 0 < ρ i j ∧ ρ i j ≤ 1) :
    ∃! π : S → ℝ, IsProbDist π ∧ IsStationaryMeasure (rareMutationMatrix ρ) π := by
  have hStoch : IsStochasticMatrix (rareMutationMatrix ρ) :=
    isStochasticMatrix_rareMutationMatrix hS (fun i j hij ↦ ⟨(hρ i j hij).1.le, (hρ i j hij).2⟩)
  exact (Matrix.isUnichain_iff_existsUnique_stationary hStoch).mp
    (isUnichain_rareMutationMatrix hS hρ)

/-! ### Two-Strategy Non-Vacuity and Sharpness Witnesses -/

/-- Neutral-drift witness on a two-individual population: at `β = 0`, the Fermi fixation
probability equals `1 / 2` regardless of payoff functions. -/
theorem fermiFixationProb_neutral_fin2 (fI fJ : ℕ → ℝ) :
    fermiFixationProb 2 0 fI fJ = 1 / 2 := by
  rw [fermiFixationProb_eq_inv_sum_exp]
  norm_num

/-- Strict dominance witness on a two-individual population: a constant payoff advantage `1 > 0`
at `β = 1` strictly increases the Fermi fixation probability above its reverse. -/
theorem fermiFixationProb_strict_dominance :
    fermiFixationProb 2 1 (fun _ ↦ 0) (fun _ ↦ 1) <
      fermiFixationProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0) := by
  have h := (fermiFixationProb_lt_iff (Z := 2) (β := 1) one_pos
    (fun _ ↦ (1 : ℝ)) (fun _ ↦ (0 : ℝ))).mpr (by norm_num)
  exact h

/-- Positive stationarity witness on `Fin 2`: under symmetric neutral fixation probability `1 / 2`,
the uniform distribution `(1 / 2, 1 / 2)` is stationary for `rareMutationMatrix`. -/
theorem isStationaryMeasure_rareMutationMatrix_neutral_fin2 :
    IsStationaryMeasure (rareMutationMatrix (fun (_ _ : Fin 2) ↦ (1 / 2 : ℝ)))
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  rw [isStationaryMeasure_iff]
  ext j
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  fin_cases j <;> simp [rareMutationMatrix_apply_diag, rareMutationMatrix_apply_ne] <;> norm_num

/-- Negative sharpness witness on `Fin 2`: under asymmetric Fermi fixation probabilities at `Z = 2`
and `β = 1` with constant payoffs `1` vs. `0`, the uniform distribution is not stationary for
`rareMutationMatrix`. -/
theorem not_isStationaryMeasure_uniform_dominant_fin2 :
    ¬ IsStationaryMeasure
      (rareMutationMatrix (fun i j : Fin 2 ↦
        if i = 0 ∧ j = 1 then fermiFixationProb 2 1 (fun _ ↦ 0) (fun _ ↦ 1)
        else fermiFixationProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0)))
      (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  intro hstat
  rw [isStationaryMeasure_iff] at hstat
  have h0 := congr_fun hstat 0
  simp only [Matrix.vecMul, dotProduct, Fin.sum_univ_two] at h0
  have hdiag : rareMutationMatrix (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then fermiFixationProb 2 1 (fun _ ↦ 0) (fun _ ↦ 1)
      else fermiFixationProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0)) 0 0 =
      1 - fermiFixationProb 2 1 (fun _ ↦ 0) (fun _ ↦ 1) := by
    rw [rareMutationMatrix_apply_diag]
    have herase : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
    rw [herase, Finset.sum_singleton]
    norm_num
  have hne : rareMutationMatrix (fun i j : Fin 2 ↦
      if i = 0 ∧ j = 1 then fermiFixationProb 2 1 (fun _ ↦ 0) (fun _ ↦ 1)
      else fermiFixationProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0)) 1 0 =
      fermiFixationProb 2 1 (fun _ ↦ 1) (fun _ ↦ 0) := by
    rw [rareMutationMatrix_apply_ne _ (by decide)]
    norm_num
  rw [hdiag, hne] at h0
  linarith [fermiFixationProb_strict_dominance]

end GameTheory

end
