module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Matrix.Basic

/-!
# Risk-Dominance and Finite-Population Moran–Fermi Fixation Dynamics

This module formalizes pairwise risk-dominance (Harsanyi–Selten 1988) and finite-population
birth-death fixation probabilities under the Fermi imitation rule (Blume 1993; Nowak, Sasaki,
Taylor, and Fudenberg 2004; Imhof and Nowak 2005; Traulsen, Nowak, and Pacheco 2006):

- **Pairwise risk-dominance**: `PaperLib.GameTheory.RiskDominates` on a symmetric two-player
  payoff matrix `A : Matrix S S ℝ`, with asymmetry, irreflexivity, implication from strict
  dominance, and invariance under positive-affine payoff rescalings `c * A i j + d` (`0 < c`).
- **Fermi imitation rule**: `PaperLib.GameTheory.fermiProb`, strict unit-interval bounds,
  complementary symmetry `fermiProb β fSelf fOther + fermiProb β fOther fSelf = 1`,
  neutral-selection value `1 / 2`, exponential odds ratio, and strict monotonicity in payoff
  difference for `0 < β`.
- **Well-mixed Moran–Fermi birth-death chain**: expected two-strategy payoffs
  `PaperLib.GameTheory.wellMixedPairPayoffA` and `PaperLib.GameTheory.wellMixedPairPayoffB`,
  step transition rates `PaperLib.GameTheory.moranFermiStepPlus` and
  `PaperLib.GameTheory.moranFermiStepMinus`, fixation probability
  `PaperLib.GameTheory.moranFermiFixationProb`, neutral-selection fixation `1 / N`, the exact
  finite-`N` fixation comparison criterion, and the large-`N` risk-dominance theorem.
- **Small-mutation-limit Markov chain**: `PaperLib.GameTheory.smallMutationTransitionMatrix` over
  a finite strategy set `S`, with row-sum and nonnegativity guarantees.

All results are proved under standard Lean axioms.

## Main definitions

- `PaperLib.GameTheory.RiskDominates`: pairwise risk-dominance relation on symmetric matrix
  games.
- `PaperLib.GameTheory.fermiProb`: Fermi pairwise imitation probability.
- `PaperLib.GameTheory.wellMixedPairPayoffA`, `PaperLib.GameTheory.wellMixedPairPayoffB`:
  expected per-interaction payoffs in a finite well-mixed population.
- `PaperLib.GameTheory.moranFermiStepPlus`, `PaperLib.GameTheory.moranFermiStepMinus`:
  birth-death transition probabilities under pairwise Fermi imitation.
- `PaperLib.GameTheory.moranFermiFixationProb`: fixation probability of a single mutant in a
  finite well-mixed population.
- `PaperLib.GameTheory.smallMutationTransitionMatrix`: small-mutation-limit monomorphic Markov
  transition matrix over a finite strategy set.

## Main results

- `PaperLib.GameTheory.riskDominates_iff`, `PaperLib.GameTheory.RiskDominates.asymm`,
  `PaperLib.GameTheory.RiskDominates.irrefl`, `PaperLib.GameTheory.RiskDominates.of_strict`,
  `PaperLib.GameTheory.riskDominates_affine_iff`: order and positive-affine invariance
  properties of pairwise risk-dominance.
- `PaperLib.GameTheory.fermiProb_pos`, `PaperLib.GameTheory.fermiProb_lt_one`,
  `PaperLib.GameTheory.fermiProb_add_symm`, `PaperLib.GameTheory.fermiProb_zero_beta`,
  `PaperLib.GameTheory.fermiProb_self`, `PaperLib.GameTheory.fermiProb_div_symm`,
  `PaperLib.GameTheory.fermiProb_strictMono`: analytic bounds, symmetry, odds ratio, and
  monotonicity of the Fermi rule.
- `PaperLib.GameTheory.wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub`,
  `PaperLib.GameTheory.moranFermiStepPlus_pos`, `PaperLib.GameTheory.moranFermiStepMinus_pos`,
  `PaperLib.GameTheory.moranFermiStepMinus_div_stepPlus`: step-rate positivity and
  detailed-balance odds ratios.
- `PaperLib.GameTheory.moranFermiFixationProb_pos`,
  `PaperLib.GameTheory.moranFermiFixationProb_lt_one`,
  `PaperLib.GameTheory.moranFermiFixationProb_zero_beta`,
  `PaperLib.GameTheory.moranFermiFixationProb_div_symm`,
  `PaperLib.GameTheory.moranFermiFixationProb_gt_iff`,
  `PaperLib.GameTheory.moranFermiFixationProb_eventually_gt_of_riskDominates`: neutral fixation
  value `1 / N`, exact reversible fixation ratio, finite-`N` comparison criterion, and large-`N`
  risk-dominance law.
- `PaperLib.GameTheory.smallMutationTransitionMatrix_apply_of_ne`,
  `PaperLib.GameTheory.smallMutationTransitionMatrix_apply_self`,
  `PaperLib.GameTheory.smallMutationTransitionMatrix_sum_row`,
  `PaperLib.GameTheory.smallMutationTransitionMatrix_nonneg`: entry evaluations and
  row-stochasticity of the small-mutation-limit Markov transition matrix.

## References

- J. C. Harsanyi and R. Selten, *A General Theory of Equilibrium Selection in Games*, MIT Press,
  Cambridge, MA, 1988.
- L. E. Blume, "The statistical mechanics of strategic interaction," *Games and Economic Behavior*
  **5** (1993), no. 3, 387–424.
- M. A. Nowak, A. Sasaki, C. Taylor, and D. Fudenberg, "Emergence of cooperation and evolutionary
  stability in finite populations," *Nature* **428** (2004), 646–650.
- L. A. Imhof and M. A. Nowak, "Evolutionary game dynamics in a Wright–Fisher process,"
  *Journal of Mathematical Biology* **52** (2006; online 2005), 667–681 (see also L. A. Imhof,
  D. Fudenberg, and M. A. Nowak, "Evolutionary cycles of cooperation and defection,"
  *Proceedings of the National Academy of Sciences* **102** (2005), 10797–10800).
- A. Traulsen, M. A. Nowak, and J. M. Pacheco, "Stochastic dynamics of invasion and fixation,"
  *Physical Review E* **74** (2006), 011909, `doi:10.1103/physreve.74.011909`.
- M. Kimura, "On the probability of fixation of mutant genes in a population," *Genetics* **47**
  (1962), 713–719.
- S. Karlin and H. M. Taylor, *A First Course in Stochastic Processes*, 2nd ed., Academic Press,
  New York, 1975.
* Theodor Cimpeanu, Luis Moniz Pereira, The Anh Han, *The evolutionary advantage of guilt:
  co-evolution of social and non-social guilt in structured populations*, arXiv:2302.09859
  (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.GameTheory

/-! ### 1. Pairwise risk-dominance -/

section RiskDominance

variable {S : Type*}

/-- Strategy `s₁` risk-dominates strategy `s₂` in a symmetric two-player matrix game `A`
(Harsanyi–Selten 1988) when `A s₁ s₁ + A s₁ s₂ > A s₂ s₁ + A s₂ s₂`. -/
def RiskDominates (A : Matrix S S ℝ) (s₁ s₂ : S) : Prop :=
  A s₁ s₁ + A s₁ s₂ > A s₂ s₁ + A s₂ s₂

/-- Definitional equality for `RiskDominates`. -/
theorem riskDominates_def (A : Matrix S S ℝ) (s₁ s₂ : S) :
    RiskDominates A s₁ s₂ = (A s₁ s₁ + A s₁ s₂ > A s₂ s₁ + A s₂ s₂) := by
  rfl

/-- Characterization of `RiskDominates` as a strict inequality of payoff sums. -/
@[simp, grind =]
theorem riskDominates_iff {A : Matrix S S ℝ} {s₁ s₂ : S} :
    RiskDominates A s₁ s₂ ↔ A s₂ s₁ + A s₂ s₂ < A s₁ s₁ + A s₁ s₂ := by
  rfl

/-- Risk-dominance is asymmetric: if `s₁` risk-dominates `s₂`, then `s₂` does not risk-dominate
`s₁`. -/
theorem RiskDominates.asymm {A : Matrix S S ℝ} {s₁ s₂ : S} (h : RiskDominates A s₁ s₂) :
    ¬ RiskDominates A s₂ s₁ := by
  rw [riskDominates_iff] at h ⊢
  linarith

/-- Risk-dominance is irreflexive. -/
theorem RiskDominates.irrefl (A : Matrix S S ℝ) (s : S) : ¬ RiskDominates A s s := by
  rw [riskDominates_iff]
  exact lt_irrefl _

/-- If `s₁` strictly dominates `s₂` against both `s₁` and `s₂`, then `s₁` risk-dominates `s₂`. -/
theorem RiskDominates.of_strict {A : Matrix S S ℝ} {s₁ s₂ : S}
    (h₁ : A s₂ s₁ < A s₁ s₁) (h₂ : A s₂ s₂ < A s₁ s₂) : RiskDominates A s₁ s₂ := by
  rw [riskDominates_iff]
  linarith

/-- Positive-affine payoff transformations `A i j ↦ c * A i j + d` (`0 < c`) preserve
`RiskDominates`. -/
theorem riskDominates_affine_iff (A : Matrix S S ℝ) {c : ℝ} (hc : 0 < c) (d : ℝ) (s₁ s₂ : S) :
    RiskDominates (Matrix.of fun i j ↦ c * A i j + d) s₁ s₂ ↔ RiskDominates A s₁ s₂ := by
  simp only [riskDominates_iff, Matrix.of_apply]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

end RiskDominance

/-! ### 2. Fermi pairwise imitation probability -/

section FermiRule

/-- Fermi pairwise imitation probability `(1 + exp (-β * (fOther - fSelf)))⁻¹` (Blume 1993;
Traulsen, Nowak, and Pacheco 2006) that an agent with fitness `fSelf` adopts the strategy of a peer
with fitness `fOther` at intensity of selection `β`. -/
noncomputable def fermiProb (β fSelf fOther : ℝ) : ℝ :=
  (1 + Real.exp (-β * (fOther - fSelf)))⁻¹

/-- Definitional equality for `fermiProb`. -/
theorem fermiProb_def (β fSelf fOther : ℝ) :
    fermiProb β fSelf fOther = (1 + Real.exp (-β * (fOther - fSelf)))⁻¹ := by
  rfl

/-- `fermiProb` is strictly positive for all real parameters. -/
theorem fermiProb_pos (β fSelf fOther : ℝ) : 0 < fermiProb β fSelf fOther := by
  rw [fermiProb_def]
  exact inv_pos.mpr (by linarith [Real.exp_pos (-β * (fOther - fSelf))])

/-- `fermiProb` is strictly less than `1` for all real parameters. -/
theorem fermiProb_lt_one (β fSelf fOther : ℝ) : fermiProb β fSelf fOther < 1 := by
  rw [fermiProb_def]
  exact inv_lt_one_of_one_lt₀ (by linarith [Real.exp_pos (-β * (fOther - fSelf))])

/-- Complementary symmetry: `fermiProb β fSelf fOther + fermiProb β fOther fSelf = 1`. -/
theorem fermiProb_add_symm (β fSelf fOther : ℝ) :
    fermiProb β fSelf fOther + fermiProb β fOther fSelf = 1 := by
  simp only [fermiProb_def]
  have hneg : -β * (fSelf - fOther) = -(-β * (fOther - fSelf)) := by ring
  rw [hneg, Real.exp_neg]
  have he : 0 < Real.exp (-β * (fOther - fSelf)) := Real.exp_pos _
  field_simp [he.ne']
  ring

/-- At neutral selection `β = 0`, `fermiProb 0 fSelf fOther = 1 / 2`. -/
@[simp, grind =]
theorem fermiProb_zero_beta (fSelf fOther : ℝ) : fermiProb 0 fSelf fOther = 1 / 2 := by
  simp [fermiProb_def]
  norm_num

/-- Comparing equal fitness values gives `fermiProb β f f = 1 / 2`. -/
@[simp, grind =]
theorem fermiProb_self (β f : ℝ) : fermiProb β f f = 1 / 2 := by
  simp [fermiProb_def]
  norm_num

/-- Ratio of forward to backward Fermi imitation probabilities equals
`exp (β * (fOther - fSelf))`. -/
theorem fermiProb_div_symm (β fSelf fOther : ℝ) :
    fermiProb β fSelf fOther / fermiProb β fOther fSelf = Real.exp (β * (fOther - fSelf)) := by
  simp only [fermiProb_def]
  have hneg : -β * (fSelf - fOther) = β * (fOther - fSelf) := by ring
  have hneg2 : -β * (fOther - fSelf) = -(β * (fOther - fSelf)) := by ring
  rw [hneg, hneg2, Real.exp_neg]
  have he : 0 < Real.exp (β * (fOther - fSelf)) := Real.exp_pos _
  field_simp [he.ne']
  ring

/-- For `0 < β`, `fermiProb β` is strictly increasing in the fitness advantage `fOther - fSelf`. -/
theorem fermiProb_strictMono {β fSelf₁ fOther₁ fSelf₂ fOther₂ : ℝ} (hβ : 0 < β)
    (hdiff : fOther₁ - fSelf₁ < fOther₂ - fSelf₂) :
    fermiProb β fSelf₁ fOther₁ < fermiProb β fSelf₂ fOther₂ := by
  simp only [fermiProb_def]
  have hexp : Real.exp (-β * (fOther₂ - fSelf₂)) < Real.exp (-β * (fOther₁ - fSelf₁)) :=
    Real.exp_lt_exp.mpr (by nlinarith)
  have hden1 : 0 < 1 + Real.exp (-β * (fOther₁ - fSelf₁)) := by
    linarith [Real.exp_pos (-β * (fOther₁ - fSelf₁))]
  have hden2 : 0 < 1 + Real.exp (-β * (fOther₂ - fSelf₂)) := by
    linarith [Real.exp_pos (-β * (fOther₂ - fSelf₂))]
  rw [← one_div, ← one_div, div_lt_div_iff₀ hden1 hden2]
  linarith

end FermiRule

/-! ### 3. Finite-population well-mixed Moran–Fermi fixation dynamics -/

section MoranFermiFixation

variable {S : Type*}

/-- Expected per-interaction payoff of a strategy-`sA` agent in a well-mixed population of size `N`
containing `k` agents playing `sA` and `N - k` agents playing `sB` (Nowak et al. 2004). -/
noncomputable def wellMixedPairPayoffA (A : Matrix S S ℝ) (sA sB : S) (N k : ℕ) : ℝ :=
  (((k : ℝ) - 1) * A sA sA + ((N : ℝ) - (k : ℝ)) * A sA sB) / ((N : ℝ) - 1)

/-- Definitional equality for `wellMixedPairPayoffA`. -/
theorem wellMixedPairPayoffA_def (A : Matrix S S ℝ) (sA sB : S) (N k : ℕ) :
    wellMixedPairPayoffA A sA sB N k =
      (((k : ℝ) - 1) * A sA sA + ((N : ℝ) - (k : ℝ)) * A sA sB) / ((N : ℝ) - 1) := by
  rfl

/-- Expected per-interaction payoff of a strategy-`sB` agent in a well-mixed population of size `N`
containing `k` agents playing `sA` and `N - k` agents playing `sB`. -/
noncomputable def wellMixedPairPayoffB (A : Matrix S S ℝ) (sA sB : S) (N k : ℕ) : ℝ :=
  ((k : ℝ) * A sB sA + ((N : ℝ) - (k : ℝ) - 1) * A sB sB) / ((N : ℝ) - 1)

/-- Definitional equality for `wellMixedPairPayoffB`. -/
theorem wellMixedPairPayoffB_def (A : Matrix S S ℝ) (sA sB : S) (N k : ℕ) :
    wellMixedPairPayoffB A sA sB N k =
      ((k : ℝ) * A sB sA + ((N : ℝ) - (k : ℝ) - 1) * A sB sB) / ((N : ℝ) - 1) := by
  rfl

/-- Symmetry between `wellMixedPairPayoffB` at `(sA, sB, k)` and `wellMixedPairPayoffA` at
`(sB, sA, N - k)` when `k ≤ N`. -/
theorem wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub (A : Matrix S S ℝ) (sA sB : S)
    {N k : ℕ} (hk : k ≤ N) :
    wellMixedPairPayoffB A sA sB N k = wellMixedPairPayoffA A sB sA N (N - k) := by
  simp only [wellMixedPairPayoffB_def, wellMixedPairPayoffA_def, Nat.cast_sub hk]
  ring

/-- Birth-death transition probability `T⁺(k)` that the number `k` of `sA`-players increases by `1`
under pairwise Fermi imitation (Traulsen, Nowak, and Pacheco 2006). -/
noncomputable def moranFermiStepPlus (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) (N k : ℕ) : ℝ :=
  (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((k : ℝ) / (N : ℝ)) *
    fermiProb β (wellMixedPairPayoffB A sA sB N k) (wellMixedPairPayoffA A sA sB N k)

/-- Definitional equality for `moranFermiStepPlus`. -/
theorem moranFermiStepPlus_def (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) (N k : ℕ) :
    moranFermiStepPlus A β sA sB N k =
      (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((k : ℝ) / (N : ℝ)) *
        fermiProb β (wellMixedPairPayoffB A sA sB N k) (wellMixedPairPayoffA A sA sB N k) := by
  rfl

/-- Birth-death transition probability `T⁻(k)` that the number `k` of `sA`-players decreases by `1`
under pairwise Fermi imitation (Traulsen, Nowak, and Pacheco 2006). -/
noncomputable def moranFermiStepMinus (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) (N k : ℕ) : ℝ :=
  (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((k : ℝ) / (N : ℝ)) *
    fermiProb β (wellMixedPairPayoffA A sA sB N k) (wellMixedPairPayoffB A sA sB N k)

/-- Definitional equality for `moranFermiStepMinus`. -/
theorem moranFermiStepMinus_def (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) (N k : ℕ) :
    moranFermiStepMinus A β sA sB N k =
      (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((k : ℝ) / (N : ℝ)) *
        fermiProb β (wellMixedPairPayoffA A sA sB N k) (wellMixedPairPayoffB A sA sB N k) := by
  rfl

/-- For interior states `1 ≤ k ≤ N - 1`, `moranFermiStepPlus` is strictly positive. -/
theorem moranFermiStepPlus_pos (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) : 0 < moranFermiStepPlus A β sA sB N k := by
  rw [moranFermiStepPlus_def]
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  exact mul_pos (mul_pos (div_pos hNk hN) (div_pos hk hN)) (fermiProb_pos _ _ _)

/-- For interior states `1 ≤ k ≤ N - 1`, `moranFermiStepMinus` is strictly positive. -/
theorem moranFermiStepMinus_pos (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) : 0 < moranFermiStepMinus A β sA sB N k := by
  rw [moranFermiStepMinus_def]
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  exact mul_pos (mul_pos (div_pos hNk hN) (div_pos hk hN)) (fermiProb_pos _ _ _)

/-- Ratio `T⁻(k) / T⁺(k)` for an interior state `1 ≤ k ≤ N - 1` equals
`exp (-β * (Π_A(k) - Π_B(k)))`. -/
theorem moranFermiStepMinus_div_stepPlus (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) {N k : ℕ}
    (hk1 : 1 ≤ k) (hkN : k ≤ N - 1) :
    moranFermiStepMinus A β sA sB N k / moranFermiStepPlus A β sA sB N k =
      Real.exp (-β * (wellMixedPairPayoffA A sA sB N k - wellMixedPairPayoffB A sA sB N k)) := by
  simp only [moranFermiStepMinus_def, moranFermiStepPlus_def]
  have hN : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hk : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hNk : (0 : ℝ) < (N : ℝ) - (k : ℝ) := by
    have : (k : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : k < N)
    linarith
  have hpref : (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * ((k : ℝ) / (N : ℝ)) ≠ 0 :=
    (mul_pos (div_pos hNk hN) (div_pos hk hN)).ne'
  rw [mul_div_mul_left _ _ hpref, fermiProb_div_symm]
  ring_nf

/-- Fixation probability `ρ_{sB, sA}` of a single `sA` mutant in a well-mixed population of
`N - 1` `sB`-residents under pairwise Fermi imitation (Traulsen, Nowak, and Pacheco 2006). -/
noncomputable def moranFermiFixationProb (A : Matrix S S ℝ) (β : ℝ) (sB sA : S) (N : ℕ) : ℝ :=
  (1 + ∑ i ∈ Finset.Icc 1 (N - 1),
    ∏ j ∈ Finset.Icc 1 i,
      moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j)⁻¹

/-- Definitional equality for `moranFermiFixationProb`. -/
theorem moranFermiFixationProb_def (A : Matrix S S ℝ) (β : ℝ) (sB sA : S) (N : ℕ) :
    moranFermiFixationProb A β sB sA N =
      (1 + ∑ i ∈ Finset.Icc 1 (N - 1),
        ∏ j ∈ Finset.Icc 1 i,
          moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j)⁻¹ := by
  rfl

private lemma prod_stepRatio_nonneg (A : Matrix S S ℝ) (β : ℝ) (sA sB : S) {N i : ℕ}
    (hiN : i ≤ N - 1) :
    0 ≤ ∏ j ∈ Finset.Icc 1 i,
      moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j := by
  refine Finset.prod_nonneg fun j hj ↦ ?_
  have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
  have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
  exact div_nonneg (moranFermiStepMinus_pos A β sA sB hj1 (by omega)).le
    (moranFermiStepPlus_pos A β sA sB hj1 (by omega)).le

/-- `moranFermiFixationProb` is strictly positive for every population size `N`. -/
theorem moranFermiFixationProb_pos (A : Matrix S S ℝ) (β : ℝ) (sB sA : S) (N : ℕ) :
    0 < moranFermiFixationProb A β sB sA N := by
  rw [moranFermiFixationProb_def]
  have hsum : 0 ≤ ∑ i ∈ Finset.Icc 1 (N - 1),
      ∏ j ∈ Finset.Icc 1 i,
        moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j :=
    Finset.sum_nonneg fun _ hi ↦ prod_stepRatio_nonneg A β sA sB (Finset.mem_Icc.mp hi).2
  exact inv_pos.mpr (by linarith)

/-- For `2 ≤ N`, `moranFermiFixationProb` is strictly less than `1`. -/
theorem moranFermiFixationProb_lt_one (A : Matrix S S ℝ) (β : ℝ) (sB sA : S) {N : ℕ}
    (hN : 2 ≤ N) : moranFermiFixationProb A β sB sA N < 1 := by
  rw [moranFermiFixationProb_def]
  refine inv_lt_one_of_one_lt₀ ?_
  let f : ℕ → ℝ := fun i ↦
    ∏ j ∈ Finset.Icc 1 i,
      moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j
  have h1mem : 1 ∈ Finset.Icc 1 (N - 1) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have hterm_pos : 0 < f 1 := by
    simp only [f, Finset.Icc_self, Finset.prod_singleton]
    exact div_pos (moranFermiStepMinus_pos A β sA sB le_rfl (by omega))
      (moranFermiStepPlus_pos A β sA sB le_rfl (by omega))
  have hsum_ge : f 1 ≤ ∑ i ∈ Finset.Icc 1 (N - 1), f i :=
    Finset.single_le_sum (fun i hi ↦ prod_stepRatio_nonneg A β sA sB (Finset.mem_Icc.mp hi).2)
      h1mem
  linarith

/-- Neutral-selection fixation probability: at `β = 0` and `2 ≤ N`,
`moranFermiFixationProb A 0 sB sA N = 1 / N` (Kimura 1962; Nowak et al. 2004). -/
theorem moranFermiFixationProb_zero_beta (A : Matrix S S ℝ) {N : ℕ} (hN : 2 ≤ N) (sB sA : S) :
    moranFermiFixationProb A 0 sB sA N = 1 / (N : ℝ) := by
  rw [moranFermiFixationProb_def]
  have hterm : ∀ i ∈ Finset.Icc 1 (N - 1),
      (∏ j ∈ Finset.Icc 1 i,
        moranFermiStepMinus A 0 sA sB N j / moranFermiStepPlus A 0 sA sB N j) = 1 := by
    intro i hi
    have hiN : i ≤ N - 1 := (Finset.mem_Icc.mp hi).2
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
    rw [moranFermiStepMinus_div_stepPlus A 0 sA sB hj1 (by omega)]
    simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]
  have hsub : (N - 1 + 1 - 1 : ℕ) = N - 1 := by omega
  rw [hsub, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  ring

private lemma sum_Icc_nat_cast (i : ℕ) :
    (∑ j ∈ Finset.Icc 1 i, (j : ℝ)) = (i : ℝ) * ((i : ℝ) + 1) / 2 := by
  induction i with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih, Nat.cast_succ]
    ring

private lemma sum_wellMixedPairPayoff_diff (A : Matrix S S ℝ) (sA sB : S) {N i : ℕ}
    (hN : 2 ≤ N) :
    (∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) =
      ((i : ℝ) / (2 * ((N : ℝ) - 1))) *
        (((i : ℝ) - 1) * A sA sA + (2 * (N : ℝ) - (i : ℝ) - 1) * A sA sB -
          ((i : ℝ) + 1) * A sB sA - (2 * (N : ℝ) - (i : ℝ) - 3) * A sB sB) := by
  have hN1 : (N : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hrew : ∀ j ∈ Finset.Icc 1 i,
      wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j =
        ((j : ℝ) * (A sA sA - A sA sB - A sB sA + A sB sB) +
          (-A sA sA + (N : ℝ) * A sA sB - ((N : ℝ) - 1) * A sB sB)) * ((N : ℝ) - 1)⁻¹ := by
    intro j _
    simp only [wellMixedPairPayoffA_def, wellMixedPairPayoffB_def]
    ring
  rw [Finset.sum_congr rfl hrew, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_Icc_nat_cast, Finset.sum_const, Nat.card_Icc]
  have hcard : (i + 1 - 1 : ℕ) = i := by omega
  rw [hcard, nsmul_eq_mul]
  field_simp [hN1]
  ring

private lemma prod_stepMinus_div_stepPlus_eq_exp (A : Matrix S S ℝ) (β : ℝ) (sA sB : S)
    {N i : ℕ} (hiN : i ≤ N - 1) :
    (∏ j ∈ Finset.Icc 1 i,
      moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j) =
      Real.exp (-β * ∑ j ∈ Finset.Icc 1 i,
        (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) := by
  have hterm : ∀ j ∈ Finset.Icc 1 i,
      moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j =
        Real.exp (-β * (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hji : j ≤ i := (Finset.mem_Icc.mp hj).2
    exact moranFermiStepMinus_div_stepPlus A β sA sB hj1 (by omega)
  rw [Finset.prod_congr rfl hterm, ← Real.exp_sum, Finset.mul_sum]

/-- Exact reversible birth-death ratio (Karlin and Taylor 1975; Nowak et al. 2004; Traulsen, Nowak,
and Pacheco 2006): for `2 ≤ N`, the ratio of forward to reverse fixation probabilities satisfies
`ρ_{sB, sA} / ρ_{sA, sB} = exp ((β / 2) * ((N - 2) * A sA sA + N * A sA sB - N * A sB sA`
`- (N - 2) * A sB sB))`. -/
theorem moranFermiFixationProb_div_symm (A : Matrix S S ℝ) (β : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (sA sB : S) :
    moranFermiFixationProb A β sB sA N / moranFermiFixationProb A β sA sB N =
      Real.exp ((β / 2) *
        (((N : ℝ) - 2) * A sA sA + (N : ℝ) * A sA sB -
          ((N : ℝ) * A sB sA + ((N : ℝ) - 2) * A sB sB))) := by
  let S_exp : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sA sB N j - wellMixedPairPayoffB A sA sB N j)
  let S_rev : ℕ → ℝ := fun i ↦
    ∑ j ∈ Finset.Icc 1 i,
      (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j)
  have hS_zero : S_exp 0 = 0 := by simp [S_exp]
  have htot : S_exp (N - 1) =
      (1 / 2) * (((N : ℝ) - 2) * A sA sA + (N : ℝ) * A sA sB -
        ((N : ℝ) * A sB sA + ((N : ℝ) - 2) * A sB sB)) := by
    dsimp only [S_exp]
    rw [sum_wellMixedPairPayoff_diff A sA sB hN, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hN1 : (N : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    field_simp [hN1]
    ring
  have hrev_step : ∀ j ∈ Finset.Icc 1 (N - 1),
      wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j =
        -(wellMixedPairPayoffA A sA sB N (N - j) -
          wellMixedPairPayoffB A sA sB N (N - j)) := by
    intro j hj
    have hjN : j ≤ N := by have := (Finset.mem_Icc.mp hj).2; omega
    have hNj : N - j ≤ N := Nat.sub_le N j
    have hsub : N - (N - j) = j := Nat.sub_sub_self hjN
    rw [wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub A sB sA hjN,
      wellMixedPairPayoffB_eq_wellMixedPairPayoffA_sub A sA sB hNj, hsub]
    ring
  have hS_rev_eq : ∀ i ∈ Finset.Icc 1 (N - 1),
      S_rev i = S_exp (N - 1 - i) - S_exp (N - 1) := by
    intro i hi
    have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
    have hiN : i ≤ N - 1 := (Finset.mem_Icc.mp hi).2
    have hsplit : Finset.Icc 1 (N - 1) =
        Finset.Icc 1 (N - 1 - i) ∪ Finset.Icc (N - i) (N - 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 (N - 1 - i)) (Finset.Icc (N - i) (N - 1)) := by
      rw [Finset.disjoint_left]
      intro k hk1 hk2
      simp only [Finset.mem_Icc] at hk1 hk2
      omega
    have htail : S_exp (N - 1) - S_exp (N - 1 - i) =
        ∑ k ∈ Finset.Icc (N - i) (N - 1),
          (wellMixedPairPayoffA A sA sB N k - wellMixedPairPayoffB A sA sB N k) := by
      dsimp only [S_exp]
      rw [hsplit, Finset.sum_union hdisj]
      ring
    have hbij : S_rev i =
        -(∑ k ∈ Finset.Icc (N - i) (N - 1),
          (wellMixedPairPayoffA A sA sB N k - wellMixedPairPayoffB A sA sB N k)) := by
      dsimp only [S_rev]
      rw [Finset.sum_congr rfl fun j hj ↦ hrev_step j
        (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hj).1, le_trans (Finset.mem_Icc.mp hj).2 hiN⟩),
        Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_bij (fun j _ ↦ N - j) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Icc] at hj ⊢; omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂; omega
      · simp only [Finset.mem_Icc] at hk
        exact ⟨N - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    linarith
  have hsum_A : 1 + ∑ i ∈ Finset.Icc 1 (N - 1),
      ∏ j ∈ Finset.Icc 1 i,
        moranFermiStepMinus A β sA sB N j / moranFermiStepPlus A β sA sB N j =
      ∑ i ∈ Finset.Icc 0 (N - 1), Real.exp (-β * S_exp i) := by
    have hsplit0 : Finset.Icc 0 (N - 1) = insert 0 (Finset.Icc 1 (N - 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit0, Finset.sum_insert (by simp), hS_zero, mul_zero, Real.exp_zero]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact prod_stepMinus_div_stepPlus_eq_exp A β sA sB (Finset.mem_Icc.mp hi).2
  have hsum_B : 1 + ∑ i ∈ Finset.Icc 1 (N - 1),
      ∏ j ∈ Finset.Icc 1 i,
        moranFermiStepMinus A β sB sA N j / moranFermiStepPlus A β sB sA N j =
      Real.exp (β * S_exp (N - 1)) * ∑ k ∈ Finset.Icc 0 (N - 1), Real.exp (-β * S_exp k) := by
    have hrewB : (∑ i ∈ Finset.Icc 1 (N - 1),
        ∏ j ∈ Finset.Icc 1 i,
          moranFermiStepMinus A β sB sA N j / moranFermiStepPlus A β sB sA N j) =
        ∑ i ∈ Finset.Icc 1 (N - 1),
          Real.exp (β * S_exp (N - 1)) * Real.exp (-β * S_exp (N - 1 - i)) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [prod_stepMinus_div_stepPlus_eq_exp A β sB sA (Finset.mem_Icc.mp hi).2,
        show (∑ j ∈ Finset.Icc 1 i,
          (wellMixedPairPayoffA A sB sA N j - wellMixedPairPayoffB A sB sA N j)) = S_rev i from rfl,
        hS_rev_eq i hi, ← Real.exp_add]
      congr 1; ring
    have hbij0 : (∑ i ∈ Finset.Icc 1 (N - 1), Real.exp (-β * S_exp (N - 1 - i))) =
        ∑ k ∈ Finset.Icc 0 (N - 2), Real.exp (-β * S_exp k) := by
      refine Finset.sum_bij (fun i _ ↦ N - 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
        (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
      · simp only [Finset.mem_Icc] at hi ⊢; omega
      · simp only [Finset.mem_Icc] at hi₁ hi₂; omega
      · simp only [Finset.mem_Icc] at hk
        exact ⟨N - 1 - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    have hsplitN : Finset.Icc 0 (N - 1) = insert (N - 1) (Finset.Icc 0 (N - 2)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : N - 1 ∉ Finset.Icc 0 (N - 2) := by
      simp only [Finset.mem_Icc]; omega
    rw [hrewB, ← Finset.mul_sum, hbij0, hsplitN, Finset.sum_insert hnotmem, mul_add,
      ← Real.exp_add, show β * S_exp (N - 1) + -β * S_exp (N - 1) = 0 by ring, Real.exp_zero,
      add_comm]
  rw [moranFermiFixationProb_def, moranFermiFixationProb_def, hsum_A, hsum_B]
  set Z : ℝ := ∑ k ∈ Finset.Icc 0 (N - 1), Real.exp (-β * S_exp k)
  have hZ : 0 < Z :=
    Finset.sum_pos (fun k _ ↦ Real.exp_pos _) ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hexp_pos : 0 < Real.exp (β * S_exp (N - 1)) := Real.exp_pos _
  have hdiv : Z⁻¹ / (Real.exp (β * S_exp (N - 1)) * Z)⁻¹ = Real.exp (β * S_exp (N - 1)) := by
    field_simp [hZ.ne', hexp_pos.ne']
  rw [hdiv, htot]
  congr 1
  ring

/-- Exact finite-population fixation-probability comparison (Nowak et al. 2004; Traulsen, Nowak,
and Pacheco 2006): for `2 ≤ N` and `0 < β`, `ρ_{sB, sA} > ρ_{sA, sB}` if and only if
`(N - 2) * A sA sA + N * A sA sB > N * A sB sA + (N - 2) * A sB sB`. -/
theorem moranFermiFixationProb_gt_iff (A : Matrix S S ℝ) {β : ℝ} (hβ : 0 < β) {N : ℕ}
    (hN : 2 ≤ N) (sA sB : S) :
    moranFermiFixationProb A β sA sB N < moranFermiFixationProb A β sB sA N ↔
      (N : ℝ) * A sB sA + ((N : ℝ) - 2) * A sB sB <
        ((N : ℝ) - 2) * A sA sA + (N : ℝ) * A sA sB := by
  have hpos := moranFermiFixationProb_pos A β sA sB N
  rw [← one_lt_div hpos, moranFermiFixationProb_div_symm A β hN sA sB, Real.one_lt_exp_iff]
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-- One-third / risk-dominance law (Nowak et al. 2004): if `sA` risk-dominates `sB` and `0 < β`,
then `moranFermiFixationProb A β sB sA N > moranFermiFixationProb A β sA sB N` for all sufficiently
large population sizes `N`. -/
theorem moranFermiFixationProb_eventually_gt_of_riskDominates {A : Matrix S S ℝ} {sA sB : S}
    (hRD : RiskDominates A sA sB) {β : ℝ} (hβ : 0 < β) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      moranFermiFixationProb A β sA sB N < moranFermiFixationProb A β sB sA N := by
  rw [riskDominates_iff] at hRD
  let Δ : ℝ := (A sA sA + A sA sB) - (A sB sA + A sB sB)
  have hΔ : 0 < Δ := sub_pos.mpr hRD
  let C : ℝ := 2 * |A sB sB - A sA sA|
  obtain ⟨K, hK⟩ := exists_nat_gt (C / Δ)
  refine ⟨max 2 (K + 1), fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := le_trans (le_max_left 2 (K + 1)) hN
  have hNK : K + 1 ≤ N := le_trans (le_max_right 2 (K + 1)) hN
  rw [moranFermiFixationProb_gt_iff A hβ hN2 sA sB]
  have hN_gt : C / Δ < (N : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast (by omega : K ≤ N))
  have hC_lt : C < (N : ℝ) * Δ := (div_lt_iff₀ hΔ).mp hN_gt
  have hiden :
      ((N : ℝ) - 2) * A sA sA + (N : ℝ) * A sA sB -
        ((N : ℝ) * A sB sA + ((N : ℝ) - 2) * A sB sB) =
        (N : ℝ) * Δ + 2 * (A sB sB - A sA sA) := by
    dsimp only [Δ]
    ring
  have habs : -C ≤ 2 * (A sB sB - A sA sA) := by
    dsimp only [C]
    linarith [neg_abs_le (A sB sB - A sA sA)]
  linarith [hiden]

end MoranFermiFixation

/-! ### 4. Small-mutation-limit Markov transition matrix -/

section SmallMutationMarkov

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Small-mutation-limit monomorphic Markov transition matrix `M` over a finite strategy set `S`
(Imhof and Nowak 2005): off-diagonal entry `(i, j)` (`j ≠ i`) is `ρ_{i, j} / (|S| - 1)`, and
diagonal entry `(i, i)` is `1 - ∑_{j ≠ i} M i j`. -/
noncomputable def smallMutationTransitionMatrix (A : Matrix S S ℝ) (β : ℝ) (N : ℕ) :
    Matrix S S ℝ :=
  Matrix.of fun i j ↦
    if j = i then
      1 - ∑ k ∈ Finset.univ.erase i,
        moranFermiFixationProb A β i k N / ((Fintype.card S : ℝ) - 1)
    else
      moranFermiFixationProb A β i j N / ((Fintype.card S : ℝ) - 1)

/-- Definitional equality for `smallMutationTransitionMatrix`. -/
theorem smallMutationTransitionMatrix_def (A : Matrix S S ℝ) (β : ℝ) (N : ℕ) :
    smallMutationTransitionMatrix A β N =
      Matrix.of fun i j ↦
        if j = i then
          1 - ∑ k ∈ Finset.univ.erase i,
            moranFermiFixationProb A β i k N / ((Fintype.card S : ℝ) - 1)
        else
          moranFermiFixationProb A β i j N / ((Fintype.card S : ℝ) - 1) := by
  rfl

/-- Off-diagonal entry evaluation of `smallMutationTransitionMatrix`. -/
theorem smallMutationTransitionMatrix_apply_of_ne (A : Matrix S S ℝ) (β : ℝ) (N : ℕ)
    {i j : S} (hji : j ≠ i) :
    smallMutationTransitionMatrix A β N i j =
      moranFermiFixationProb A β i j N / ((Fintype.card S : ℝ) - 1) := by
  simp [smallMutationTransitionMatrix_def, hji]

/-- Diagonal entry evaluation of `smallMutationTransitionMatrix`. -/
theorem smallMutationTransitionMatrix_apply_self (A : Matrix S S ℝ) (β : ℝ) (N : ℕ) (i : S) :
    smallMutationTransitionMatrix A β N i i =
      1 - ∑ k ∈ Finset.univ.erase i,
        moranFermiFixationProb A β i k N / ((Fintype.card S : ℝ) - 1) := by
  simp [smallMutationTransitionMatrix_def]

/-- Every row of `smallMutationTransitionMatrix` sums to `1`. -/
theorem smallMutationTransitionMatrix_sum_row (A : Matrix S S ℝ) (β : ℝ) (N : ℕ) (i : S) :
    ∑ j : S, smallMutationTransitionMatrix A β N i j = 1 := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
    smallMutationTransitionMatrix_apply_self]
  have hother : ∑ j ∈ Finset.univ.erase i, smallMutationTransitionMatrix A β N i j =
      ∑ k ∈ Finset.univ.erase i,
        moranFermiFixationProb A β i k N / ((Fintype.card S : ℝ) - 1) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    exact smallMutationTransitionMatrix_apply_of_ne A β N (Finset.ne_of_mem_erase hj)
  rw [hother]
  ring

/-- When `2 ≤ Fintype.card S` and `2 ≤ N`, every entry of `smallMutationTransitionMatrix` is
nonnegative. -/
theorem smallMutationTransitionMatrix_nonneg (A : Matrix S S ℝ) (β : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (hS : 2 ≤ Fintype.card S) (i j : S) :
    0 ≤ smallMutationTransitionMatrix A β N i j := by
  have hS1 : (0 : ℝ) < (Fintype.card S : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hS
    linarith
  by_cases hji : j = i
  · subst hji
    rw [smallMutationTransitionMatrix_apply_self]
    have hbound : ∑ k ∈ Finset.univ.erase j,
        moranFermiFixationProb A β j k N / ((Fintype.card S : ℝ) - 1) ≤
        ∑ _k ∈ Finset.univ.erase j, (1 : ℝ) / ((Fintype.card S : ℝ) - 1) := by
      refine Finset.sum_le_sum fun k _ ↦ ?_
      exact div_le_div_of_nonneg_right (moranFermiFixationProb_lt_one A β j k hN).le hS1.le
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ Fintype.card S), Nat.cast_one,
      mul_one_div_cancel hS1.ne'] at hbound
    linarith
  · rw [smallMutationTransitionMatrix_apply_of_ne A β N hji]
    exact div_nonneg (moranFermiFixationProb_pos A β i j N).le hS1.le

end SmallMutationMarkov

end PaperLib.GameTheory
