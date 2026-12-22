module

public import PaperLib.Probability.PureJumpProcess.JumpSemigroup

import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Two-Way CTMC Split Coupling and Bernoulli Thinning

Universe-polymorphic two-way continuous-time Markov chain split coupling over shared finite
channels and clamped Bernoulli Horvitz–Thompson thinning / importance-sampling identities under
standard Lean axioms:

1. **Two-way CTMC split coupling (`splitCouplingJumpMap`, `splitCouplingRate`,
   `splitCouplingLaw`)**: common channel `(i, 0)` jumping jointly at rate $\min(\Phi_1, \Phi_2)$
   and marginal excess channels `(i, 1)`, `(i, 2)` jumping independently at rates
   $\Phi_1 - \min(\Phi_1, \Phi_2)$ and $\Phi_2 - \min(\Phi_1, \Phi_2)$, with total jump rate
   $\sum_i \max(\Phi_{1,i}, \Phi_{2,i})$ and unconditional marginal generator consistency
   (`jumpOp_splitCoupling_fst`, `jumpOp_splitCoupling_snd`).
2. **Finite-state marginal semigroup intertwining**: general projection intertwining
   (`exp_smul_jumpOpMatrix_mulVec_comp`, `integral_jumpProcess_comp_eq_of_jumpOp`,
   `integral_jumpProcess_fst_eq_of_jumpOp`, `integral_jumpProcess_snd_eq_of_jumpOp`) and its
   specialization to `splitCouplingLaw` (`integral_splitCouplingLaw_fst`,
   `integral_splitCouplingLaw_snd`, `integral_splitCouplingLaw_sub`).
3. **Diagonal exact coalescence**: vanishing excess rates on the diagonal and almost-sure
   pathwise equality (`ae_splitCouplingLaw_diag_chain_eq`,
   `ae_splitCouplingLaw_diag_jumpProcess_eq`).
4. **Bernoulli thinning / Horvitz–Thompson importance sampling (`bernoulliThinPMF`)**:
   success probability, unbiasedness of `(if b then v / γ else 0)`, and `min 1 u` cost cap.
5. **Non-vacuity and sharpness witnesses**: concrete `Bool` flip and absorbing split couplings
   from `(false, true)`, unsubtracted excess-rate counterexample, and zero-probability thinning
   sharpness.

## Main declarations

* `splitCouplingJumpMap`, `splitCouplingRate`, `splitCouplingLaw`,
  `totalJumpRate_splitCouplingRate`, `jumpOp_splitCoupling_fst`, `jumpOp_splitCoupling_snd`.
* `exp_smul_jumpOpMatrix_mulVec_comp`, `integral_jumpProcess_comp_eq_of_jumpOp`,
  `integral_jumpProcess_fst_eq_of_jumpOp`, `integral_jumpProcess_snd_eq_of_jumpOp`,
  `integral_splitCouplingLaw_fst`, `integral_splitCouplingLaw_snd`,
  `integral_splitCouplingLaw_sub`.
* `ae_splitCouplingLaw_diag_chain_eq`, `ae_splitCouplingLaw_diag_jumpProcess_eq`.
* `bernoulliThinPMF`, `measureReal_bernoulliThinPMF_true`,
  `integral_bernoulliThinPMF_indicator_one`, `integral_bernoulliThinPMF_div`,
  `integral_bernoulliThinPMF_div_of_nonneg`, `integral_bernoulliThinPMF_min_one_le`.
* `integral_splitCouplingLaw_boolFlip_fst`, `ae_splitCouplingLaw_boolAbsorb_coalesce`,
  `unsubtracted_splitCoupling_sharpness`, `integral_bernoulliThinPMF_div_zero_ne`.

## References

* Quentin Badolle, Ankit Gupta, Mustafa Khammash, *Unbiased Estimation of Second-Order Parameter
  Sensitivities for Stochastic Reaction Networks*, arXiv:2410.11471 (2026) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal Matrix NNReal

namespace ProbabilityTheory

/-! ### 1. Two-Way CTMC Split Coupling -/

section SplitCouplingDefs
variable {S₁ S₂ ι : Type*}

/-- Channelwise jump map on `S₁ × S₂` for the two-way split coupling over `ι × Fin 3`:
channel `(i, 0)` applies both marginal jumps simultaneously, `(i, 1)` jumps only the first
coordinate, and `(i, 2)` jumps only the second coordinate. -/
def splitCouplingJumpMap (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (c : ι × Fin 3) (p : S₁ × S₂) : S₁ × S₂ :=
  if c.2 = 0 then (Δ₁ c.1 p.1, Δ₂ c.1 p.2)
  else if c.2 = 1 then (Δ₁ c.1 p.1, p.2)
  else (p.1, Δ₂ c.1 p.2)

/-- Definitional expansion of `ProbabilityTheory.splitCouplingJumpMap`. -/
lemma splitCouplingJumpMap_def (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂) :
    splitCouplingJumpMap Δ₁ Δ₂ = fun c p ↦
      if c.2 = 0 then (Δ₁ c.1 p.1, Δ₂ c.1 p.2)
      else if c.2 = 1 then (Δ₁ c.1 p.1, p.2)
      else (p.1, Δ₂ c.1 p.2) := by rfl

@[simp, grind =]
lemma splitCouplingJumpMap_apply (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (c : ι × Fin 3) (p : S₁ × S₂) :
    splitCouplingJumpMap Δ₁ Δ₂ c p =
      if c.2 = 0 then (Δ₁ c.1 p.1, Δ₂ c.1 p.2)
      else if c.2 = 1 then (Δ₁ c.1 p.1, p.2)
      else (p.1, Δ₂ c.1 p.2) := by rfl

lemma splitCouplingJumpMap_zero (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (i : ι) (p : S₁ × S₂) :
    splitCouplingJumpMap Δ₁ Δ₂ (i, 0) p = (Δ₁ i p.1, Δ₂ i p.2) := by rfl

lemma splitCouplingJumpMap_one (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (i : ι) (p : S₁ × S₂) :
    splitCouplingJumpMap Δ₁ Δ₂ (i, 1) p = (Δ₁ i p.1, p.2) := by rfl

lemma splitCouplingJumpMap_two (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (i : ι) (p : S₁ × S₂) :
    splitCouplingJumpMap Δ₁ Δ₂ (i, 2) p = (p.1, Δ₂ i p.2) := by rfl

/-- Channelwise jump rates on `S₁ × S₂` for the two-way split coupling over `ι × Fin 3`:
common rate $\min(\Phi_{1,i}(x_1), \Phi_{2,i}(x_2))$ on `(i, 0)`, first-marginal excess rate
$\Phi_{1,i}(x_1) - \min(\Phi_{1,i}(x_1), \Phi_{2,i}(x_2))$ on `(i, 1)`, and second-marginal excess
rate $\Phi_{2,i}(x_2) - \min(\Phi_{1,i}(x_1), \Phi_{2,i}(x_2))$ on `(i, 2)`. -/
def splitCouplingRate (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ)
    (c : ι × Fin 3) (p : S₁ × S₂) : ℝ :=
  if c.2 = 0 then min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)
  else if c.2 = 1 then Φ₁ c.1 p.1 - min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)
  else Φ₂ c.1 p.2 - min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)

/-- Definitional expansion of `ProbabilityTheory.splitCouplingRate`. -/
lemma splitCouplingRate_def (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) :
    splitCouplingRate Φ₁ Φ₂ = fun c p ↦
      if c.2 = 0 then min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)
      else if c.2 = 1 then Φ₁ c.1 p.1 - min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)
      else Φ₂ c.1 p.2 - min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2) := by rfl

@[simp, grind =]
lemma splitCouplingRate_apply (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ)
    (c : ι × Fin 3) (p : S₁ × S₂) :
    splitCouplingRate Φ₁ Φ₂ c p =
      if c.2 = 0 then min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)
      else if c.2 = 1 then Φ₁ c.1 p.1 - min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2)
      else Φ₂ c.1 p.2 - min (Φ₁ c.1 p.1) (Φ₂ c.1 p.2) := by rfl

lemma splitCouplingRate_zero (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (i : ι) (p : S₁ × S₂) :
    splitCouplingRate Φ₁ Φ₂ (i, 0) p = min (Φ₁ i p.1) (Φ₂ i p.2) := by rfl

lemma splitCouplingRate_one (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (i : ι) (p : S₁ × S₂) :
    splitCouplingRate Φ₁ Φ₂ (i, 1) p = Φ₁ i p.1 - min (Φ₁ i p.1) (Φ₂ i p.2) := by rfl

lemma splitCouplingRate_two (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (i : ι) (p : S₁ × S₂) :
    splitCouplingRate Φ₁ Φ₂ (i, 2) p = Φ₂ i p.2 - min (Φ₁ i p.1) (Φ₂ i p.2) := by rfl

/-- Nonnegativity of `ProbabilityTheory.splitCouplingRate` whenever the two marginal rates on
channel `c.1` are nonnegative. -/
lemma splitCouplingRate_nonneg {Φ₁ : ι → S₁ → ℝ} {Φ₂ : ι → S₂ → ℝ} {c : ι × Fin 3}
    {p : S₁ × S₂} (h₁ : 0 ≤ Φ₁ c.1 p.1) (h₂ : 0 ≤ Φ₂ c.1 p.2) :
    0 ≤ splitCouplingRate Φ₁ Φ₂ c p := by
  rw [splitCouplingRate_apply]
  split_ifs
  · exact le_min h₁ h₂
  · exact sub_nonneg.mpr (min_le_left _ _)
  · exact sub_nonneg.mpr (min_le_right _ _)

/-- The total jump rate of the two-way split coupling equals $\sum_{i \in \iota}
\max(\Phi_{1,i}(x_1), \Phi_{2,i}(x_2))$. -/
@[grind =]
theorem totalJumpRate_splitCouplingRate [Fintype ι] (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ)
    (p : S₁ × S₂) :
    totalJumpRate (splitCouplingRate Φ₁ Φ₂) p = ∑ i : ι, max (Φ₁ i p.1) (Φ₂ i p.2) := by
  rw [totalJumpRate_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [splitCouplingRate_apply, Fin.isValue, one_ne_zero, ↓reduceIte,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  linarith [min_add_max (Φ₁ i p.1) (Φ₂ i p.2)]

/-- First-marginal generator consistency of the two-way split coupling. -/
theorem jumpOp_splitCoupling_fst [Fintype ι] (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (f₁ : S₁ → ℝ) (p : S₁ × S₂) :
    jumpOp (splitCouplingJumpMap Δ₁ Δ₂) (splitCouplingRate Φ₁ Φ₂) (fun q ↦ f₁ q.1) p =
      jumpOp Δ₁ Φ₁ f₁ p.1 := by
  rw [jumpOp_apply, jumpOp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [splitCouplingRate_apply, splitCouplingJumpMap_apply, Fin.isValue, one_ne_zero,
    ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

/-- Second-marginal generator consistency of the two-way split coupling. -/
theorem jumpOp_splitCoupling_snd [Fintype ι] (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (f₂ : S₂ → ℝ) (p : S₁ × S₂) :
    jumpOp (splitCouplingJumpMap Δ₁ Δ₂) (splitCouplingRate Φ₁ Φ₂) (fun q ↦ f₂ q.2) p =
      jumpOp Δ₂ Φ₂ f₂ p.2 := by
  rw [jumpOp_apply, jumpOp_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fin.sum_univ_three]
  simp only [splitCouplingRate_apply, splitCouplingJumpMap_apply, Fin.isValue, one_ne_zero,
    ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  ring

end SplitCouplingDefs

section SplitCouplingLaw
variable {S₁ S₂ ι : Type*} [MeasurableSpace S₁] [Countable S₁] [MeasurableSingletonClass S₁]
  [MeasurableSpace S₂] [Countable S₂] [MeasurableSingletonClass S₂] [Fintype ι]

/-- Canonical pure-jump path law on `ℕ → (S₁ × S₂) × ℝ≥0∞` of the two-way split coupling started
at `(x₁, x₂)`. -/
def splitCouplingLaw (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (x₁ : S₁) (x₂ : S₂) :
    Measure (ℕ → (S₁ × S₂) × ℝ≥0∞) :=
  jumpChainLaw (splitCouplingJumpMap Δ₁ Δ₂) (splitCouplingRate Φ₁ Φ₂) (x₁, x₂)

/-- Definitional expansion of `ProbabilityTheory.splitCouplingLaw`. -/
lemma splitCouplingLaw_def (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (x₁ : S₁) (x₂ : S₂) :
    splitCouplingLaw Δ₁ Δ₂ Φ₁ Φ₂ x₁ x₂ =
      jumpChainLaw (splitCouplingJumpMap Δ₁ Δ₂) (splitCouplingRate Φ₁ Φ₂) (x₁, x₂) := by rfl

/-- `ProbabilityTheory.splitCouplingLaw` is a probability measure. -/
instance instIsProbabilityMeasureSplitCouplingLaw (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    (Φ₁ : ι → S₁ → ℝ) (Φ₂ : ι → S₂ → ℝ) (x₁ : S₁) (x₂ : S₂) :
    IsProbabilityMeasure (splitCouplingLaw Δ₁ Δ₂ Φ₁ Φ₂ x₁ x₂) := by
  rw [splitCouplingLaw_def]; infer_instance

end SplitCouplingLaw

/-! ### 2. Finite-State Marginal Semigroup Intertwining -/

section SemigroupIntertwining

private lemma clm_exp_intertwine {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (A : X →L[ℝ] X) (B : Y →L[ℝ] Y) (L : X →L[ℝ] Y) (hBL : ∀ g : X, B (L g) = L (A g))
    (f : X) :
    NormedSpace.exp B (L f) = L (NormedSpace.exp A f) := by
  have hpow : ∀ n : ℕ, (B ^ n) (L f) = L ((A ^ n) f) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hBL]
  let evB : (Y →L[ℝ] Y) →L[ℝ] Y := ContinuousLinearMap.apply ℝ Y (L f)
  let evA : (X →L[ℝ] X) →L[ℝ] Y := L.comp (ContinuousLinearMap.apply ℝ X f)
  have hsumB : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • B ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable' B
  have hsumA : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • A ^ n) := by
    simpa [NormedSpace.expSeries_apply_eq] using NormedSpace.expSeries_summable' A
  have h1 := evB.map_tsum hsumB
  have h2 := evA.map_tsum hsumA
  rw [NormedSpace.exp_eq_tsum ℝ, NormedSpace.exp_eq_tsum ℝ]
  change evB (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • B ^ n) =
    evA (∑' n : ℕ, (n.factorial : ℝ)⁻¹ • A ^ n)
  rw [h1, h2]
  refine tsum_congr fun n ↦ ?_
  simp [evB, evA, hpow n]

private lemma jumpGeneratorCLM_jumpOpMatrix_apply {S ι : Type*} [Fintype S] [DecidableEq S]
    [Fintype ι] (Δ : ι → S → S) (r : ι → S → ℝ) (g : S → ℝ) :
    jumpGeneratorCLM (fun x y ↦ jumpOpMatrix Δ r x y) g = jumpOp Δ r g := by
  ext x
  rw [jumpGeneratorCLM_apply, jumpGenerator_apply]
  have hrow := sum_jumpOpMatrix_row Δ r x
  have hmul := jumpOpMatrix_mulVec_apply Δ r g x
  simp only [Matrix.mulVec, dotProduct] at hmul
  calc ∑ y : S, jumpOpMatrix Δ r x y * (g y - g x)
      = (∑ y : S, jumpOpMatrix Δ r x y * g y) - (∑ y : S, jumpOpMatrix Δ r x y) * g x := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
    _ = jumpOp Δ r g x := by rw [hmul, hrow, zero_mul, sub_zero]

/-- Matrix-exponential intertwining for pure-jump generators along an arbitrary map `π : S' → S`
between finite state spaces. -/
theorem exp_smul_jumpOpMatrix_mulVec_comp {S' S κ ι : Type*} [Fintype S'] [DecidableEq S']
    [Fintype S] [DecidableEq S] [Fintype κ] [Fintype ι]
    (Δ' : κ → S' → S') (Φ' : κ → S' → ℝ) (Δ : ι → S → S) (Φ : ι → S → ℝ) (π : S' → S)
    (hinter : ∀ (g : S → ℝ) (z : S'), jumpOp Δ' Φ' (fun w ↦ g (π w)) z = jumpOp Δ Φ g (π z))
    (t : ℝ) (f : S → ℝ) (z : S') :
    (NormedSpace.exp (t • jumpOpMatrix Δ' Φ') *ᵥ (fun w ↦ f (π w))) z =
      (NormedSpace.exp (t • jumpOpMatrix Δ Φ) *ᵥ f) (π z) := by
  let q' : S' → S' → ℝ := jumpOpMatrix Δ' Φ'
  let q : S → S → ℝ := jumpOpMatrix Δ Φ
  let L : (S → ℝ) →L[ℝ] (S' → ℝ) :=
    ContinuousLinearMap.pi fun w ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) (π w)
  let A : (S → ℝ) →L[ℝ] (S → ℝ) := t • jumpGeneratorCLM q
  let B : (S' → ℝ) →L[ℝ] (S' → ℝ) := t • jumpGeneratorCLM q'
  have hBL : ∀ g : S → ℝ, B (L g) = L (A g) := fun g ↦ by
    ext w
    simp only [A, B, L, q, q', smul_apply, ContinuousLinearMap.pi_apply,
      ContinuousLinearMap.proj_apply, jumpGeneratorCLM_jumpOpMatrix_apply]
    exact congrArg (t * ·) (hinter g w)
  have hB_exp := Matrix.exp_smul_mulVec_eq_jumpSemigroup (sum_jumpOpMatrix_row Δ' Φ') t
    (fun w ↦ f (π w))
  have hA_exp := Matrix.exp_smul_mulVec_eq_jumpSemigroup (sum_jumpOpMatrix_row Δ Φ) t f
  rw [jumpSemigroup_def (q := q')] at hB_exp
  rw [jumpSemigroup_def (q := q)] at hA_exp
  rw [congrFun hB_exp z, congrFun hA_exp (π z)]
  exact congrFun (clm_exp_intertwine A B L hBL f) z

/-- General finite-state pure-jump expectation intertwining along any map `π : S' → S` commuting
with `jumpOp`. Applies equally to two-way, multi-way, and truncated couplings. -/
theorem integral_jumpProcess_comp_eq_of_jumpOp {S' S κ ι : Type*}
    [MeasurableSpace S'] [MeasurableSingletonClass S'] [Finite S']
    [MeasurableSpace S] [MeasurableSingletonClass S] [Finite S]
    [Fintype κ] [Fintype ι]
    (Δ' : κ → S' → S') {Φ' : κ → S' → ℝ} (hΦ' : ∀ k z, 0 ≤ Φ' k z)
    (Δ : ι → S → S) {Φ : ι → S → ℝ} (hΦ : ∀ i x, 0 ≤ Φ i x) (π : S' → S)
    (hinter : ∀ (g : S → ℝ) (z : S'), jumpOp Δ' Φ' (fun w ↦ g (π w)) z = jumpOp Δ Φ g (π z))
    (f : S → ℝ) (t : ℝ≥0) (z₀ : S') :
    ∫ ω, f (π (jumpProcess ω t)) ∂jumpChainLaw Δ' Φ' z₀ =
      ∫ ω, f (jumpProcess ω t) ∂jumpChainLaw Δ Φ (π z₀) := by
  classical
  let _ : Fintype S' := Fintype.ofFinite S'
  let _ : Fintype S := Fintype.ofFinite S
  rw [show (fun ω ↦ f (π (jumpProcess ω t))) = fun ω ↦ (fun w ↦ f (π w)) (jumpProcess ω t)
      from rfl,
    integral_jumpProcess_eq_exp_smul_mulVec Δ' hΦ' (fun w ↦ f (π w)) t z₀,
    integral_jumpProcess_eq_exp_smul_mulVec Δ hΦ f t (π z₀),
    exp_smul_jumpOpMatrix_mulVec_comp Δ' Φ' Δ Φ π hinter (t : ℝ) f z₀]

/-- First-marginal expectation intertwining for any coupled pure-jump process on a finite product
state space `S₁ × S₂`. -/
theorem integral_jumpProcess_fst_eq_of_jumpOp {S₁ S₂ κ ι : Type*}
    [MeasurableSpace S₁] [MeasurableSingletonClass S₁] [Finite S₁]
    [MeasurableSpace S₂] [MeasurableSingletonClass S₂] [Finite S₂]
    [Fintype κ] [Fintype ι]
    (Δ_c : κ → S₁ × S₂ → S₁ × S₂) {Φ_c : κ → S₁ × S₂ → ℝ} (hΦ_c : ∀ k p, 0 ≤ Φ_c k p)
    (Δ₁ : ι → S₁ → S₁) {Φ₁ : ι → S₁ → ℝ} (hΦ₁ : ∀ i x, 0 ≤ Φ₁ i x)
    (hinter : ∀ (g : S₁ → ℝ) (p : S₁ × S₂),
      jumpOp Δ_c Φ_c (fun q ↦ g q.1) p = jumpOp Δ₁ Φ₁ g p.1)
    (f₁ : S₁ → ℝ) (t : ℝ≥0) (x₁ : S₁) (x₂ : S₂) :
    ∫ ω, f₁ (jumpProcess ω t).1 ∂jumpChainLaw Δ_c Φ_c (x₁, x₂) =
      ∫ ω, f₁ (jumpProcess ω t) ∂jumpChainLaw Δ₁ Φ₁ x₁ :=
  integral_jumpProcess_comp_eq_of_jumpOp Δ_c hΦ_c Δ₁ hΦ₁ Prod.fst hinter f₁ t (x₁, x₂)

/-- Second-marginal expectation intertwining for any coupled pure-jump process on a finite product
state space `S₁ × S₂`. -/
theorem integral_jumpProcess_snd_eq_of_jumpOp {S₁ S₂ κ ι : Type*}
    [MeasurableSpace S₁] [MeasurableSingletonClass S₁] [Finite S₁]
    [MeasurableSpace S₂] [MeasurableSingletonClass S₂] [Finite S₂]
    [Fintype κ] [Fintype ι]
    (Δ_c : κ → S₁ × S₂ → S₁ × S₂) {Φ_c : κ → S₁ × S₂ → ℝ} (hΦ_c : ∀ k p, 0 ≤ Φ_c k p)
    (Δ₂ : ι → S₂ → S₂) {Φ₂ : ι → S₂ → ℝ} (hΦ₂ : ∀ i x, 0 ≤ Φ₂ i x)
    (hinter : ∀ (g : S₂ → ℝ) (p : S₁ × S₂),
      jumpOp Δ_c Φ_c (fun q ↦ g q.2) p = jumpOp Δ₂ Φ₂ g p.2)
    (f₂ : S₂ → ℝ) (t : ℝ≥0) (x₁ : S₁) (x₂ : S₂) :
    ∫ ω, f₂ (jumpProcess ω t).2 ∂jumpChainLaw Δ_c Φ_c (x₁, x₂) =
      ∫ ω, f₂ (jumpProcess ω t) ∂jumpChainLaw Δ₂ Φ₂ x₂ :=
  integral_jumpProcess_comp_eq_of_jumpOp Δ_c hΦ_c Δ₂ hΦ₂ Prod.snd hinter f₂ t (x₁, x₂)

private lemma integrable_finite_jumpProcess {S : Type*} [MeasurableSpace S]
    [MeasurableSingletonClass S] [Finite S] (μ : Measure (ℕ → S × ℝ≥0∞))
    [IsFiniteMeasure μ] (g : S → ℝ) (t : ℝ≥0) :
    Integrable (fun ω ↦ g (jumpProcess ω t)) μ := by
  let _ : Fintype S := Fintype.ofFinite S
  by_cases hne : Nonempty S
  · let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun y ↦ ‖g y‖
    exact Integrable.of_bound
      (((measurable_of_countable g).comp (measurable_jumpProcess t)).aestronglyMeasurable) M
      (Filter.Eventually.of_forall fun ω ↦ Finset.le_sup' (fun y ↦ ‖g y‖) (Finset.mem_univ _))
  · exact Integrable.of_bound
      (((measurable_of_countable g).comp (measurable_jumpProcess t)).aestronglyMeasurable) 0
      (Filter.Eventually.of_forall fun ω ↦ (hne ⟨jumpProcess ω t⟩).elim)

/-- First-marginal expectation preservation under `ProbabilityTheory.splitCouplingLaw` on finite
state spaces. -/
theorem integral_splitCouplingLaw_fst {S₁ S₂ ι : Type*}
    [MeasurableSpace S₁] [MeasurableSingletonClass S₁] [Finite S₁]
    [MeasurableSpace S₂] [MeasurableSingletonClass S₂] [Finite S₂] [Fintype ι]
    (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    {Φ₁ : ι → S₁ → ℝ} {Φ₂ : ι → S₂ → ℝ}
    (hΦ₁ : ∀ i x, 0 ≤ Φ₁ i x) (hΦ₂ : ∀ i x, 0 ≤ Φ₂ i x)
    (f₁ : S₁ → ℝ) (t : ℝ≥0) (x₁ : S₁) (x₂ : S₂) :
    ∫ ω, f₁ (jumpProcess ω t).1 ∂splitCouplingLaw Δ₁ Δ₂ Φ₁ Φ₂ x₁ x₂ =
      ∫ ω, f₁ (jumpProcess ω t) ∂jumpChainLaw Δ₁ Φ₁ x₁ := by
  rw [splitCouplingLaw_def]
  exact integral_jumpProcess_fst_eq_of_jumpOp (splitCouplingJumpMap Δ₁ Δ₂)
    (fun c p ↦ splitCouplingRate_nonneg (hΦ₁ c.1 p.1) (hΦ₂ c.1 p.2)) Δ₁ hΦ₁
    (jumpOp_splitCoupling_fst Δ₁ Δ₂ Φ₁ Φ₂) f₁ t x₁ x₂

/-- Second-marginal expectation preservation under `ProbabilityTheory.splitCouplingLaw` on finite
state spaces. -/
theorem integral_splitCouplingLaw_snd {S₁ S₂ ι : Type*}
    [MeasurableSpace S₁] [MeasurableSingletonClass S₁] [Finite S₁]
    [MeasurableSpace S₂] [MeasurableSingletonClass S₂] [Finite S₂] [Fintype ι]
    (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    {Φ₁ : ι → S₁ → ℝ} {Φ₂ : ι → S₂ → ℝ}
    (hΦ₁ : ∀ i x, 0 ≤ Φ₁ i x) (hΦ₂ : ∀ i x, 0 ≤ Φ₂ i x)
    (f₂ : S₂ → ℝ) (t : ℝ≥0) (x₁ : S₁) (x₂ : S₂) :
    ∫ ω, f₂ (jumpProcess ω t).2 ∂splitCouplingLaw Δ₁ Δ₂ Φ₁ Φ₂ x₁ x₂ =
      ∫ ω, f₂ (jumpProcess ω t) ∂jumpChainLaw Δ₂ Φ₂ x₂ := by
  rw [splitCouplingLaw_def]
  exact integral_jumpProcess_snd_eq_of_jumpOp (splitCouplingJumpMap Δ₁ Δ₂)
    (fun c p ↦ splitCouplingRate_nonneg (hΦ₁ c.1 p.1) (hΦ₂ c.1 p.2)) Δ₂ hΦ₂
    (jumpOp_splitCoupling_snd Δ₁ Δ₂ Φ₁ Φ₂) f₂ t x₁ x₂

/-- Coupled difference expectation identity under `ProbabilityTheory.splitCouplingLaw` on finite
state spaces. -/
theorem integral_splitCouplingLaw_sub {S₁ S₂ ι : Type*}
    [MeasurableSpace S₁] [MeasurableSingletonClass S₁] [Finite S₁]
    [MeasurableSpace S₂] [MeasurableSingletonClass S₂] [Finite S₂] [Fintype ι]
    (Δ₁ : ι → S₁ → S₁) (Δ₂ : ι → S₂ → S₂)
    {Φ₁ : ι → S₁ → ℝ} {Φ₂ : ι → S₂ → ℝ}
    (hΦ₁ : ∀ i x, 0 ≤ Φ₁ i x) (hΦ₂ : ∀ i x, 0 ≤ Φ₂ i x)
    (f₁ : S₁ → ℝ) (f₂ : S₂ → ℝ) (t : ℝ≥0) (x₁ : S₁) (x₂ : S₂) :
    ∫ ω, (f₁ (jumpProcess ω t).1 - f₂ (jumpProcess ω t).2)
        ∂splitCouplingLaw Δ₁ Δ₂ Φ₁ Φ₂ x₁ x₂ =
      (∫ ω, f₁ (jumpProcess ω t) ∂jumpChainLaw Δ₁ Φ₁ x₁) -
        (∫ ω, f₂ (jumpProcess ω t) ∂jumpChainLaw Δ₂ Φ₂ x₂) := by
  rw [integral_sub
      (integrable_finite_jumpProcess _ (fun p : S₁ × S₂ ↦ f₁ p.1) t)
      (integrable_finite_jumpProcess _ (fun p : S₁ × S₂ ↦ f₂ p.2) t),
    integral_splitCouplingLaw_fst Δ₁ Δ₂ hΦ₁ hΦ₂ f₁ t x₁ x₂,
    integral_splitCouplingLaw_snd Δ₁ Δ₂ hΦ₁ hΦ₂ f₂ t x₁ x₂]

end SemigroupIntertwining

/-! ### 3. Diagonal Exact Coalescence -/

section DiagonalCoalescence
variable {S ι : Type*}

/-- On the diagonal `(y, y)`, the common channel `(i, 0)` of `splitCouplingRate Φ Φ` fires at rate
`Φ i y`. -/
lemma splitCouplingRate_diag_zero (Φ : ι → S → ℝ) (i : ι) (y : S) :
    splitCouplingRate Φ Φ (i, 0) (y, y) = Φ i y := by
  simp

/-- On the diagonal `(y, y)`, the first-marginal excess channel `(i, 1)` of `splitCouplingRate Φ Φ`
has zero rate. -/
lemma splitCouplingRate_diag_one (Φ : ι → S → ℝ) (i : ι) (y : S) :
    splitCouplingRate Φ Φ (i, 1) (y, y) = 0 := by
  simp

/-- On the diagonal `(y, y)`, the second-marginal excess channel `(i, 2)` of
`splitCouplingRate Φ Φ` has zero rate. -/
lemma splitCouplingRate_diag_two (Φ : ι → S → ℝ) (i : ι) (y : S) :
    splitCouplingRate Φ Φ (i, 2) (y, y) = 0 := by
  simp

section DiagonalLaw
variable [MeasurableSpace S] [Countable S] [MeasurableSingletonClass S] [Fintype ι]

private lemma splitCouplingLaw_diag_eval_one_eq (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i y, 0 ≤ Φ i y) (y : S) :
    splitCouplingLaw Δ Δ Φ Φ y y {ω | (ω 1).1.1 ≠ (ω 1).1.2} = 0 := by
  classical
  have hstep : jumpStepKernel (splitCouplingJumpMap Δ Δ) (splitCouplingRate Φ Φ) (y, y)
      {q : S × S | q.1 ≠ q.2} = 0 := by
    refine (measure_null_iff_singleton (Set.to_countable {q : S × S | q.1 ≠ q.2})).mpr
      fun q hq ↦ ?_
    rw [jumpStepKernel_apply_singleton
      (fun c ↦ splitCouplingRate_nonneg (hΦ c.1 y) (hΦ c.1 y)) q]
    split_ifs with hpos
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [Fin.sum_univ_three]
      have h0 : (Δ i y, Δ i y) ≠ q := fun heq ↦ hq (by rw [← heq])
      simp [h0]
    · rw [Measure.dirac_apply' _ (measurableSet_singleton q)]
      have hyq : (y, y) ≠ q := fun heq ↦ hq (by rw [← heq])
      simp [hyq]
  have hm1 : Measurable fun ω : ℕ → (S × S) × ℝ≥0∞ ↦ ω 1 := measurable_pi_apply 1
  have hset : MeasurableSet {q : S × S | q.1 ≠ q.2} :=
    (Set.to_countable {q : S × S | q.1 ≠ q.2}).measurableSet
  rw [splitCouplingLaw_def,
    show {ω : ℕ → (S × S) × ℝ≥0∞ | (ω 1).1.1 ≠ (ω 1).1.2} =
      (fun ω ↦ ω 1) ⁻¹' ({q : S × S | q.1 ≠ q.2} ×ˢ (Set.univ : Set ℝ≥0∞)) from by ext; simp,
    ← Measure.map_apply hm1 (hset.prod MeasurableSet.univ),
    jumpChainLaw_eval_one, Measure.prod_prod, hstep, zero_mul]

/-- Diagonal exact coalescence of the embedded jump chain: when two identical pure-jump systems
with nonnegative rates are coupled from `(x, x)`, all jump states remain on the diagonal almost
surely. -/
theorem ae_splitCouplingLaw_diag_chain_eq (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i y, 0 ≤ Φ i y) (x : S) :
    ∀ᵐ ω ∂splitCouplingLaw Δ Δ Φ Φ x x, ∀ n : ℕ, (ω n).1.1 = (ω n).1.2 := by
  rw [ae_all_iff]
  intro n
  induction n with
  | zero =>
    filter_upwards [splitCouplingLaw_def Δ Δ Φ Φ x x ▸
      jumpChainLaw_ae_eval_zero (splitCouplingJumpMap Δ Δ) (splitCouplingRate Φ Φ) (x, x)]
      with ω h0
    rw [h0]
  | succ n ih =>
    let D : Set (ℕ → (S × S) × ℝ≥0∞) := {ω | (ω 1).1.1 ≠ (ω 1).1.2}
    have hD : MeasurableSet D := by
      have hset : MeasurableSet {q : S × S | q.1 ≠ q.2} :=
        (Set.to_countable {q : S × S | q.1 ≠ q.2}).measurableSet
      exact hset.preimage (measurable_fst.comp (measurable_pi_apply 1))
    let F : (ℕ → (S × S) × ℝ≥0∞) × (ℕ → (S × S) × ℝ≥0∞) → ℝ≥0∞ :=
      fun p ↦ D.indicator 1 p.2
    have hF : @Measurable _ _
        ((Filtration.piLE (X := fun _ : ℕ ↦ (S × S) × ℝ≥0∞) n).prod inferInstance)
        inferInstance F :=
      (measurable_const.indicator hD).comp (@measurable_snd _ _
        (Filtration.piLE (X := fun _ : ℕ ↦ (S × S) × ℝ≥0∞) n) _)
    rw [ae_iff, show {ω : ℕ → (S × S) × ℝ≥0∞ | ¬ (ω (n + 1)).1.1 = (ω (n + 1)).1.2} =
        jumpShift n ⁻¹' D from by ext ω; simp [D]]
    have hdis := setLIntegral_jumpShift_disintegration
      (splitCouplingJumpMap Δ Δ) (splitCouplingRate Φ Φ) (x, x) n MeasurableSet.univ hF
    rw [Measure.restrict_univ] at hdis
    have hL : splitCouplingLaw Δ Δ Φ Φ x x (jumpShift n ⁻¹' D) =
        ∫⁻ ω, F (ω, jumpShift n ω) ∂splitCouplingLaw Δ Δ Φ Φ x x := by
      rw [← lintegral_indicator_one (hD.preimage (measurable_jumpShift n))]
      rfl
    rw [hL, splitCouplingLaw_def, hdis]
    have hae_zero : (fun ω : ℕ → (S × S) × ℝ≥0∞ ↦
        ∫⁻ ω', F (ω, ω') ∂jumpChainLaw (splitCouplingJumpMap Δ Δ) (splitCouplingRate Φ Φ)
          (ω n).1) =ᵐ[splitCouplingLaw Δ Δ Φ Φ x x] fun _ ↦ 0 := by
      filter_upwards [ih] with ω hω
      have hp : (ω n).1 = ((ω n).1.1, (ω n).1.1) := Prod.ext rfl hω.symm
      dsimp only [F]
      rw [lintegral_indicator_one hD, hp, ← splitCouplingLaw_def]
      exact splitCouplingLaw_diag_eval_one_eq Δ hΦ (ω n).1.1
    rw [← splitCouplingLaw_def, lintegral_congr_ae hae_zero, lintegral_zero]

/-- Diagonal exact coalescence of the continuous-time jump process: when two identical pure-jump
systems with nonnegative rates are coupled from `(x, x)`, `(jumpProcess ω t).1 =
(jumpProcess ω t).2` holds simultaneously for all `t : ℝ≥0` almost surely. -/
theorem ae_splitCouplingLaw_diag_jumpProcess_eq (Δ : ι → S → S) {Φ : ι → S → ℝ}
    (hΦ : ∀ i y, 0 ≤ Φ i y) (x : S) :
    ∀ᵐ ω ∂splitCouplingLaw Δ Δ Φ Φ x x, ∀ t : ℝ≥0, (jumpProcess ω t).1 = (jumpProcess ω t).2 := by
  filter_upwards [ae_splitCouplingLaw_diag_chain_eq Δ hΦ x] with ω hω t
  rw [jumpProcess_def]
  exact hω _

end DiagonalLaw
end DiagonalCoalescence

/-! ### 4. Bernoulli Thinning and Horvitz–Thompson Importance Sampling -/

section BernoulliThinning

/-- Clamped Bernoulli probability mass function on `Bool` with success probability
$\max(0, \min(\gamma, 1))$. -/
def bernoulliThinPMF (γ : ℝ) : PMF Bool :=
  PMF.ofFintype
    (fun b : Bool ↦ if b then (Real.toNNReal (min γ 1) : ℝ≥0∞)
      else ((1 - Real.toNNReal (min γ 1) : ℝ≥0) : ℝ≥0∞))
    (by
      rw [Fintype.sum_bool]
      simp only [↓reduceIte, Bool.false_eq_true]
      rw [← ENNReal.coe_add,
        add_tsub_cancel_of_le (Real.toNNReal_le_one.mpr (min_le_right γ 1)), ENNReal.coe_one])

/-- Definitional expansion of `ProbabilityTheory.bernoulliThinPMF`. -/
lemma bernoulliThinPMF_def (γ : ℝ) :
    bernoulliThinPMF γ =
      PMF.ofFintype
        (fun b : Bool ↦ if b then (Real.toNNReal (min γ 1) : ℝ≥0∞)
          else ((1 - Real.toNNReal (min γ 1) : ℝ≥0) : ℝ≥0∞))
        (by
          rw [Fintype.sum_bool]
          simp only [↓reduceIte, Bool.false_eq_true]
          rw [← ENNReal.coe_add,
            add_tsub_cancel_of_le (Real.toNNReal_le_one.mpr (min_le_right γ 1)),
            ENNReal.coe_one]) := by rfl

@[simp, grind =]
lemma bernoulliThinPMF_apply (γ : ℝ) (b : Bool) :
    bernoulliThinPMF γ b =
      if b then (Real.toNNReal (min γ 1) : ℝ≥0∞)
      else ((1 - Real.toNNReal (min γ 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [bernoulliThinPMF_def, PMF.ofFintype_apply]

lemma bernoulliThinPMF_true (γ : ℝ) :
    bernoulliThinPMF γ true = ENNReal.ofReal (min γ 1) := by
  rw [bernoulliThinPMF_apply]; rfl

lemma bernoulliThinPMF_false (γ : ℝ) :
    bernoulliThinPMF γ false = ((1 - Real.toNNReal (min γ 1) : ℝ≥0) : ℝ≥0∞) := by
  rw [bernoulliThinPMF_apply]; rfl

/-- When `0 ≤ γ ≤ 1`, the real probability of `{true}` under `(bernoulliThinPMF γ).toMeasure` is
`γ`. -/
@[simp, grind =]
theorem measureReal_bernoulliThinPMF_true {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (bernoulliThinPMF γ).toMeasure.real {true} = γ := by
  rw [Measure.real_def, (bernoulliThinPMF γ).toMeasure_apply_singleton true
    (measurableSet_singleton true), bernoulliThinPMF_true, min_eq_left hγ₁,
    ENNReal.toReal_ofReal hγ₀]

/-- Bochner expectation over `(bernoulliThinPMF γ).toMeasure` for `0 ≤ γ ≤ 1`. -/
theorem integral_bernoulliThinPMF {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (g : Bool → E) :
    ∫ b, g b ∂(bernoulliThinPMF γ).toMeasure = γ • g true + (1 - γ) • g false := by
  rw [integral_fintype Integrable.of_finite, Fintype.sum_bool]
  have ht : (bernoulliThinPMF γ).toMeasure.real {true} = γ :=
    measureReal_bernoulliThinPMF_true hγ₀ hγ₁
  have hf : (bernoulliThinPMF γ).toMeasure.real {false} = 1 - γ := by
    rw [Measure.real_def, (bernoulliThinPMF γ).toMeasure_apply_singleton false
      (measurableSet_singleton false), bernoulliThinPMF_false, ENNReal.coe_toReal,
      NNReal.coe_sub (Real.toNNReal_le_one.mpr (min_le_right γ 1)), min_eq_left hγ₁,
      NNReal.coe_one, Real.coe_toNNReal γ hγ₀]
  rw [ht, hf]

/-- Expectation of the `{true}` indicator `(if b then 1 else 0)` under
`(bernoulliThinPMF γ).toMeasure` equals `γ` for `0 ≤ γ ≤ 1`. -/
theorem integral_bernoulliThinPMF_indicator_one {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF γ).toMeasure = γ := by
  rw [integral_bernoulliThinPMF hγ₀ hγ₁]; simp

/-- Horvitz–Thompson unbiasedness of Bernoulli thinning when `0 < γ ≤ 1`. -/
theorem integral_bernoulliThinPMF_div {γ : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) (v : ℝ) :
    ∫ b, (if b then v / γ else 0) ∂(bernoulliThinPMF γ).toMeasure = v := by
  rw [integral_bernoulliThinPMF hγ₀.le hγ₁]
  simp [smul_eq_mul, mul_div_cancel₀ v hγ₀.ne']

/-- Horvitz–Thompson unbiasedness of Bernoulli thinning across the full interval `0 ≤ γ ≤ 1`,
including `γ = 0` when `v = 0`. -/
theorem integral_bernoulliThinPMF_div_of_nonneg {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    {v : ℝ} (hv : γ = 0 → v = 0) :
    ∫ b, (if b then v / γ else 0) ∂(bernoulliThinPMF γ).toMeasure = v := by
  rcases eq_or_lt_of_le hγ₀ with rfl | hpos
  · simp [hv rfl]
  · exact integral_bernoulliThinPMF_div hpos hγ₁ v

/-- Banach-space Horvitz–Thompson unbiasedness of Bernoulli thinning across `0 ≤ γ ≤ 1`. -/
theorem integral_bernoulliThinPMF_inv_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) {v : E} (hv : γ = 0 → v = 0) :
    ∫ b, (if b then γ⁻¹ • v else 0) ∂(bernoulliThinPMF γ).toMeasure = v := by
  rcases eq_or_lt_of_le hγ₀ with rfl | hpos
  · simp [hv rfl]
  · rw [integral_bernoulliThinPMF hpos.le hγ₁]
    simp [smul_smul, mul_inv_cancel₀ hpos.ne']

/-- Exact sampling cost of `bernoulliThinPMF (min 1 u)` for `0 ≤ u`. -/
theorem integral_bernoulliThinPMF_min_one_eq {u : ℝ} (hu : 0 ≤ u) :
    ∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF (min 1 u)).toMeasure = min 1 u :=
  integral_bernoulliThinPMF_indicator_one (le_min zero_le_one hu) (min_le_left 1 u)

/-- Sampling cost cap: when `0 ≤ u`, setting `γ = min 1 u` lies in `[0, 1]` and caps expected
evaluations by `u`. -/
theorem integral_bernoulliThinPMF_min_one_le {u : ℝ} (hu : 0 ≤ u) :
    (0 ≤ min 1 u ∧ min 1 u ≤ 1) ∧
      ∫ b, (if b then (1 : ℝ) else 0) ∂(bernoulliThinPMF (min 1 u)).toMeasure ≤ u :=
  ⟨⟨le_min zero_le_one hu, min_le_left 1 u⟩,
    (integral_bernoulliThinPMF_min_one_eq hu).le.trans (min_le_right 1 u)⟩

end BernoulliThinning

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Non-vacuity witness on `Bool`: starting the split coupling of two symmetric flip chains at the
off-diagonal pair `(false, true)`, the first-marginal expectation matches
`ProbabilityTheory.integral_jumpProcess_boolFlip_eq`. -/
theorem integral_splitCouplingLaw_boolFlip_fst (t : ℝ≥0) :
    ∫ ω, (if (jumpProcess ω t).1 then (1 : ℝ) else 0)
        ∂splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
          boolFlipJumpRate boolFlipJumpRate false true =
      (1 - Real.exp (-2 * (t : ℝ))) / 2 := by
  have h := integral_splitCouplingLaw_fst boolFlipJumpMap boolFlipJumpMap
    (Φ₁ := boolFlipJumpRate) (Φ₂ := boolFlipJumpRate)
    (fun _ b ↦ by rw [boolFlipJumpRate_apply]; exact zero_le_one)
    (fun _ b ↦ by rw [boolFlipJumpRate_apply]; exact zero_le_one)
    (fun b : Bool ↦ if b then (1 : ℝ) else 0) t false true
  exact h.trans (integral_jumpProcess_boolFlip_eq t)

/-- Non-vacuity witness on `Bool` for the absorbing flip chain started at `(false, true)`: the
coupled states coalesce identically after the first jump (`∀ n ≥ 1, (ω n).1.1 = (ω n).1.2`). -/
theorem ae_splitCouplingLaw_boolAbsorb_coalesce :
    ∀ᵐ ω ∂splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
      boolAbsorbJumpRate boolAbsorbJumpRate false true,
      ∀ n : ℕ, 1 ≤ n → (ω n).1.1 = (ω n).1.2 := by
  have hΦ : ∀ i b, 0 ≤ boolAbsorbJumpRate i b :=
    fun _ b ↦ by cases b <;> norm_num [boolAbsorbJumpRate_apply]
  have h1 : splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
      boolAbsorbJumpRate boolAbsorbJumpRate false true {ω | (ω 1).1 ≠ (true, true)} = 0 := by
    have hstep : jumpStepKernel (splitCouplingJumpMap boolFlipJumpMap boolFlipJumpMap)
        (splitCouplingRate boolAbsorbJumpRate boolAbsorbJumpRate) (false, true)
        {q : Bool × Bool | q ≠ (true, true)} = 0 := by
      refine (measure_null_iff_singleton (Set.to_countable _)).mpr fun q hq ↦ ?_
      rw [jumpStepKernel_apply_singleton
        (fun c ↦ splitCouplingRate_nonneg (hΦ c.1 _) (hΦ c.1 _)) q]
      have hpos : 0 < totalJumpRate
          (splitCouplingRate boolAbsorbJumpRate boolAbsorbJumpRate) (false, true) := by
        rw [totalJumpRate_splitCouplingRate, Fintype.sum_unique]
        norm_num [boolAbsorbJumpRate_apply]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hpos).elim, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      rw [Fin.sum_univ_three]
      have hne1 : (true, true) ≠ q := Ne.symm hq
      simp [hne1, boolAbsorbJumpRate_apply]
    have hm1 : Measurable fun ω : ℕ → (Bool × Bool) × ℝ≥0∞ ↦ ω 1 := measurable_pi_apply 1
    have hset : MeasurableSet {q : Bool × Bool | q ≠ (true, true)} :=
      (Set.to_countable _).measurableSet
    rw [splitCouplingLaw_def,
      show {ω : ℕ → (Bool × Bool) × ℝ≥0∞ | (ω 1).1 ≠ (true, true)} =
        (fun ω ↦ ω 1) ⁻¹' ({q : Bool × Bool | q ≠ (true, true)} ×ˢ (Set.univ : Set ℝ≥0∞))
        from by ext; simp,
      ← Measure.map_apply hm1 (hset.prod MeasurableSet.univ),
      jumpChainLaw_eval_one, Measure.prod_prod, hstep, zero_mul]
  have hae1 : ∀ᵐ ω ∂splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
      boolAbsorbJumpRate boolAbsorbJumpRate false true, (ω 1).1 = (true, true) := by
    simpa [ae_iff] using h1
  let D : Set (ℕ → (Bool × Bool) × ℝ≥0∞) := {ω | ∃ m : ℕ, (ω m).1.1 ≠ (ω m).1.2}
  have hD : MeasurableSet D := by
    have hD_eq : D = ⋃ m : ℕ, {ω : ℕ → (Bool × Bool) × ℝ≥0∞ | (ω m).1.1 ≠ (ω m).1.2} := by
      ext ω; simp [D]
    rw [hD_eq]
    refine MeasurableSet.iUnion fun m ↦ ?_
    exact ((Set.to_countable {q : Bool × Bool | q.1 ≠ q.2}).measurableSet).preimage
      (measurable_fst.comp (measurable_pi_apply m))
  let F : (ℕ → (Bool × Bool) × ℝ≥0∞) × (ℕ → (Bool × Bool) × ℝ≥0∞) → ℝ≥0∞ :=
    fun p ↦ D.indicator 1 p.2
  have hF : @Measurable _ _
      ((Filtration.piLE (X := fun _ : ℕ ↦ (Bool × Bool) × ℝ≥0∞) 1).prod inferInstance)
      inferInstance F :=
    (measurable_const.indicator hD).comp (@measurable_snd _ _
      (Filtration.piLE (X := fun _ : ℕ ↦ (Bool × Bool) × ℝ≥0∞) 1) _)
  have hshift : splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
      boolAbsorbJumpRate boolAbsorbJumpRate false true (jumpShift 1 ⁻¹' D) = 0 := by
    have hdis := setLIntegral_jumpShift_disintegration
      (splitCouplingJumpMap boolFlipJumpMap boolFlipJumpMap)
      (splitCouplingRate boolAbsorbJumpRate boolAbsorbJumpRate) (false, true) 1
      MeasurableSet.univ hF
    rw [Measure.restrict_univ] at hdis
    have hL : splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
        boolAbsorbJumpRate boolAbsorbJumpRate false true (jumpShift 1 ⁻¹' D) =
      ∫⁻ ω, F (ω, jumpShift 1 ω) ∂splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
        boolAbsorbJumpRate boolAbsorbJumpRate false true := by
      rw [← lintegral_indicator_one (hD.preimage (measurable_jumpShift 1))]
      rfl
    rw [hL, splitCouplingLaw_def, hdis]
    have hae_zero : (fun ω : ℕ → (Bool × Bool) × ℝ≥0∞ ↦
        ∫⁻ ω', F (ω, ω') ∂jumpChainLaw
          (splitCouplingJumpMap boolFlipJumpMap boolFlipJumpMap)
          (splitCouplingRate boolAbsorbJumpRate boolAbsorbJumpRate) (ω 1).1)
        =ᵐ[splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
          boolAbsorbJumpRate boolAbsorbJumpRate false true] fun _ ↦ 0 := by
      filter_upwards [hae1] with ω hω
      dsimp only [F]
      rw [lintegral_indicator_one hD, hω, ← splitCouplingLaw_def]
      have hdiag := ae_splitCouplingLaw_diag_chain_eq boolFlipJumpMap hΦ true
      rw [ae_iff] at hdiag
      convert hdiag using 2
      ext ω'; simp [D]
    rw [← splitCouplingLaw_def, lintegral_congr_ae hae_zero, lintegral_zero]
  have hae_shift : ∀ᵐ ω ∂splitCouplingLaw boolFlipJumpMap boolFlipJumpMap
      boolAbsorbJumpRate boolAbsorbJumpRate false true, ∀ m : ℕ,
      (jumpShift 1 ω m).1.1 = (jumpShift 1 ω m).1.2 := by
    rw [ae_iff]
    convert hshift using 2
    ext ω; simp [D]
  filter_upwards [hae1, hae_shift] with ω hω1 hωs n hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  rcases m with _ | m
  · simp [hω1]
  · simpa [jumpShift_succ, Nat.add_assoc] using hωs (m + 1)

/-- Sharpness witness for subtracting `min (Φ₁ i x₁) (Φ₂ i x₂)` on the excess channels:
using the unsubtracted marginal rates `Φ₁` and `Φ₂` on channels `1` and `2` violates diagonal
total-rate conservation and strictly doubles the marginal jump generator action. -/
theorem unsubtracted_splitCoupling_sharpness :
    let rBad : (Unit × Fin 3) → Bool × Bool → ℝ := fun c p ↦
      if c.2 = 0 then min (boolFlipJumpRate c.1 p.1) (boolFlipJumpRate c.1 p.2)
      else if c.2 = 1 then boolFlipJumpRate c.1 p.1
      else boolFlipJumpRate c.1 p.2
    let f : Bool → ℝ := fun b ↦ if b then 1 else 0
    totalJumpRate rBad (false, false) ≠ totalJumpRate boolFlipJumpRate false ∧
      jumpOp (splitCouplingJumpMap boolFlipJumpMap boolFlipJumpMap) rBad (fun p ↦ f p.1)
          (false, false) =
        2 * jumpOp boolFlipJumpMap boolFlipJumpRate f false ∧
      jumpOp (splitCouplingJumpMap boolFlipJumpMap boolFlipJumpMap) rBad (fun p ↦ f p.1)
          (false, false) ≠
        jumpOp boolFlipJumpMap boolFlipJumpRate f false := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [totalJumpRate_apply, totalJumpRate_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Fin.sum_univ_three, Fintype.sum_unique]
    norm_num [boolFlipJumpRate_apply]
  · rw [jumpOp_apply, jumpOp_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Fin.sum_univ_three, Fintype.sum_unique]
    simp only [splitCouplingJumpMap_apply, boolFlipJumpRate_apply, boolFlipJumpMap_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    norm_num
  · rw [jumpOp_apply, jumpOp_apply, Fintype.sum_prod_type, Fintype.sum_unique,
      Fin.sum_univ_three, Fintype.sum_unique]
    simp only [splitCouplingJumpMap_apply, boolFlipJumpRate_apply, boolFlipJumpMap_apply,
      Fin.isValue, one_ne_zero, ↓reduceIte, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide]
    norm_num

/-- Sharpness witness for Horvitz–Thompson thinning: at `γ = 0` with nonzero `v = 1`, the
estimator `(if b then v / γ else 0)` has expectation `0 ≠ v`. -/
theorem integral_bernoulliThinPMF_div_zero_ne :
    ∫ b, (if b then (1 : ℝ) / 0 else 0) ∂(bernoulliThinPMF 0).toMeasure ≠ 1 := by
  rw [integral_bernoulliThinPMF le_rfl zero_le_one]
  norm_num

end Witnesses

end ProbabilityTheory

end
