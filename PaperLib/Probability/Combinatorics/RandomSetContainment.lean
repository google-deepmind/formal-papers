module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random Set Containment and Subset Incompressibility

This module develops two general probabilistic combinatorics tools on finite discrete probability
spaces under standard Lean axioms:

1. **Subset Incompressibility and Independent-Marking Incompressibility**:
   Given an oracle distribution `μ : PMF Ω`, a shared-randomness distribution `ρ : PMF R`, a finite
   message alphabet `M`, and a family of valid subsets `{x : X | valid H x = true}`, if every
   `t`-element subset of `X` is contained in the valid set with `μ`-probability at most `b`, then
   any two-party classical communication experiment sending a message in `M` recovers a `t`-element
   valid subset with probability at most `|M| * b`. Moreover, an encoder-independent upper envelope
   yields a simultaneous Markov bound `(|M| * b) / ε` holding uniformly across all encoders.
2. **Containment in an Independent Random Set**:
   Under an independent `Bernoulli(δ)` table `bernoulliTable α p` on a finite universe `α`, if a
   distribution `π : PMF (Finset α)` on subsets of cardinality at most `K ≥ 1` has bounded joint
   element-inclusion probabilities `Pr_{T ← π}[U ⊆ T] ≤ 2 * δ ^ (2 * |U|)` for all nonempty
   `U` with `|U| ≤ K`, then a weighted second-moment argument combined with `s = ⌊1 / (8 K δ)⌋`
   independent union-amplified tables bounds the probability that no `T ∈ supp(π)` is contained in
   the marked set by `(1 / 2) ^ s`.

## Main definitions

- `PaperLib.ProbabilityTheory.bernoulliTable`: independent `Bernoulli(p)` Boolean table on a finite
  index type `α`.
- `PaperLib.ProbabilityTheory.setContainedProb`: probability that all elements of a finite set `S`
  evaluate to `true` under a Boolean-table distribution.
- `PaperLib.ProbabilityTheory.noSupportContainedProb`: probability under `μ` that no set in
  `π.support` has all elements marked `true`.
- `PaperLib.ProbabilityTheory.subsetIncompressibilityCondProb`: conditional success probability of
  an encoder–decoder pair for a fixed oracle `H`.
- `PaperLib.ProbabilityTheory.subsetIncompressibilitySuccessProb`: overall success probability of
  an encoder–decoder pair over `H ← μ` and shared randomness `r ← ρ`.
- `PaperLib.ProbabilityTheory.subsetIncompressibilityEnvelope`: encoder-independent upper envelope
  bounding every encoder's conditional success probability at a fixed oracle `H`.

## Main results

- `PaperLib.ProbabilityTheory.bernoulliTable_prescribed_prob`: exact product formula for the
  probability that a `bernoulliTable` matches prescribed Boolean values on a subset `S`.
- `PaperLib.ProbabilityTheory.setContainedProb_bernoulliTable`: `Pr[S ⊆ MARKED] = p ^ |S|`.
- `PaperLib.ProbabilityTheory.subset_incompressibility_bound`: general message-compression bound
  `|M| * b` and simultaneous encoder Markov tail bound `(|M| * b) / ε`.
- `PaperLib.ProbabilityTheory.independent_marking_incompressibility`: specialization to independent
  `Bernoulli(p)` marking and `s`-bit messages, giving `2 ^ s * p ^ t` and `(2 ^ s * p ^ t) / ε`.
- `PaperLib.ProbabilityTheory.random_set_containment_second_moment`: second-moment failure bound
  `4 * K * δ ^ 2 / p₀` for a single `Bernoulli(p₀)` table.
- `PaperLib.ProbabilityTheory.containment_in_independent_marked_set`: exponential failure bound
  `(1 / 2) ^ s` with `s = ⌊1 / (8 K p)⌋ ≥ 1` via union amplification of independent tables.

## References

- N. Alon and J. H. Spencer, *The Probabilistic Method*, 4th ed., Wiley Series in Discrete
  Mathematics and Optimization, John Wiley & Sons, 2016, Section 4.3, ISBN 978-1-119-06195-3.
- T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  2006, ISBN 978-0-471-24195-9.
-/

public section
noncomputable section

open Finset
open scoped BigOperators ENNReal unitInterval

namespace PaperLib.ProbabilityTheory

private lemma fintype_sum_congr {β : Type*} {i₁ i₂ : Fintype β} (f g : β → ℝ)
    (h : ∀ x, f x = g x) :
    @Finset.sum β ℝ _ (@Finset.univ β i₁) f = @Finset.sum β ℝ _ (@Finset.univ β i₂) g := by
  cases Subsingleton.elim i₁ i₂
  exact Finset.sum_congr rfl fun x _ ↦ h x

/-! ### 1. Independent Bernoulli Tables and Prescribed-Coordinate Probabilities -/

section BernoulliTable

/-- Bernoulli coin with heads probability `p ∈ [0, 1]`. -/
def bernoulliCoin (p : I) : PMF Bool :=
  PMF.ofFintype (fun b : Bool ↦ if b then ENNReal.ofReal (p : ℝ) else ENNReal.ofReal (1 - (p : ℝ)))
    (by
      rw [Fintype.sum_bool]
      simp [← ENNReal.ofReal_add p.property.1 (sub_nonneg.mpr p.property.2)])

private theorem bernoulliCoin_apply_toReal (p : I) (b : Bool) :
    (bernoulliCoin p b).toReal = if b then (p : ℝ) else 1 - (p : ℝ) := by
  cases b
  · simp [bernoulliCoin, PMF.ofFintype_apply, ENNReal.toReal_ofReal (sub_nonneg.mpr p.property.2)]
  · simp [bernoulliCoin, PMF.ofFintype_apply, ENNReal.toReal_ofReal p.property.1]

private def pmfPi {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Finite (β i)]
    (μ : ∀ i, PMF (β i)) : PMF (∀ i, β i) := by
  classical
  haveI : ∀ i, Fintype (β i) := fun i ↦ Fintype.ofFinite (β i)
  exact PMF.ofFintype (fun f ↦ ∏ i, μ i (f i)) (by
    rw [← Fintype.prod_sum (fun i x ↦ μ i x)]
    exact Finset.prod_eq_one fun i _ ↦ by
      rw [← tsum_fintype (L := SummationFilter.unconditional (β i)), (μ i).tsum_coe])

private theorem pmfPi_apply {ι : Type*} [Fintype ι] {β : ι → Type*} [∀ i, Finite (β i)]
    (μ : ∀ i, PMF (β i)) (f : ∀ i, β i) :
    pmfPi μ f = ∏ i, μ i (f i) := by
  classical
  simp [pmfPi, PMF.ofFintype_apply]

private theorem pmf_sum_toReal {β : Type*} [Fintype β] (μ : PMF β) :
    ∑ x : β, (μ x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun x _ ↦ PMF.apply_ne_top μ x),
    ← tsum_fintype (L := SummationFilter.unconditional β), μ.tsum_coe, ENNReal.toReal_one]

private theorem pmf_toReal_apply_le_one {β : Type*} (μ : PMF β) (x : β) :
    (μ x).toReal ≤ 1 := by
  simpa using ENNReal.toReal_mono ENNReal.one_ne_top (PMF.coe_le_one μ x)

private theorem pmf_toReal_true_add_false (μ : PMF Bool) :
    (μ true).toReal + (μ false).toReal = 1 := by
  simpa [Fintype.sum_bool] using pmf_sum_toReal μ

private theorem pmf_sum_map_mul {α β : Type*} [Fintype α] [Fintype β]
    (μ : PMF α) (f : α → β) (g : β → ℝ) :
    ∑ y : β, (μ.map f y).toReal * g y = ∑ x : α, (μ x).toReal * g (f x) := by
  classical
  have hmap : ∀ y : β, (μ.map f y).toReal = ∑ x : α, if y = f x then (μ x).toReal else 0 :=
    fun y ↦ by
      rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ by
        split_ifs; exacts [PMF.apply_ne_top μ x, ENNReal.zero_ne_top])]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  simp_rw [hmap, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [ite_mul]

private def pmfUniform (α : Type*) [Fintype α] [Nonempty α] : PMF α :=
  PMF.ofFintype (fun _ ↦ (Fintype.card α : ℝ≥0∞)⁻¹) (by
    simp [ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)])

private theorem pmfUniform_apply (α : Type*) [Fintype α] [Nonempty α] (a : α) :
    pmfUniform α a = (Fintype.card α : ℝ≥0∞)⁻¹ :=
  PMF.ofFintype_apply _ _

/-- Independent `Bernoulli(p)` Boolean table on a finite type `α`, sampling each coordinate
independently from `bernoulliCoin p`. -/
def bernoulliTable (α : Type*) [Fintype α] (p : I) : PMF (α → Bool) :=
  pmfPi (fun _ : α ↦ bernoulliCoin p)

/-- Real-valued probability mass of a single table `M` under `bernoulliTable α p`. -/
theorem bernoulliTable_apply_toReal {α : Type*} [Fintype α] (p : I) (M : α → Bool) :
    (bernoulliTable α p M).toReal =
      ∏ x : α, (bernoulliCoin p (M x)).toReal := by
  rw [bernoulliTable, pmfPi_apply, ENNReal.toReal_prod]

/-- Probability under a Boolean-table distribution `μ` that every element of `S` is marked
`true`. -/
@[expose]
def setContainedProb {α : Type*} [Fintype α] (μ : PMF (α → Bool)) (S : Finset α) : ℝ :=
  by classical exact ∑ M : α → Bool, if ∀ x ∈ S, M x = true then (μ M).toReal else 0

/-- Sum characterization of `setContainedProb` over all Boolean tables. -/
theorem setContainedProb_eq_sum {α : Type*} [Fintype α] (μ : PMF (α → Bool)) (S : Finset α) :
    setContainedProb μ S =
      by classical exact ∑ M : α → Bool, if ∀ x ∈ S, M x = true then (μ M).toReal else 0 :=
  rfl

/-- The empty subset is contained in every marked table with probability `1`. -/
@[simp]
theorem setContainedProb_empty {α : Type*} [Fintype α] (μ : PMF (α → Bool)) :
    setContainedProb μ ∅ = 1 := by
  classical
  rw [setContainedProb]
  convert pmf_sum_toReal μ using 1
  refine Finset.sum_congr rfl fun M _ ↦ ?_
  exact ite_eq_left (fun x hx ↦ False.elim (Finset.notMem_empty x hx))

/-- Exact product probability that an independent `Bernoulli(p)` table agrees with `target` on
every coordinate in `S`. -/
theorem bernoulliTable_prescribed_prob {α : Type*} [Fintype α]
    (p : I) (S : Finset α) (target : α → Bool) :
    (by classical exact
      ∑ M : α → Bool,
        if ∀ x ∈ S, M x = target x then (bernoulliTable α p M).toReal else 0) =
      ∏ x ∈ S, (bernoulliCoin p (target x)).toReal := by
  classical
  let factor : α → Bool → ℝ := fun x b ↦
    if x ∈ S then
      if b = target x then (bernoulliCoin p b).toReal else 0
    else (bernoulliCoin p b).toReal
  have hsum_congr :
      (∑ M : α → Bool,
        if ∀ x ∈ S, M x = target x then (bernoulliTable α p M).toReal else 0) =
        ∑ M : α → Bool, ∏ x : α, factor x (M x) := by
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    by_cases hM : ∀ x ∈ S, M x = target x
    · rw [ite_eq_left hM, bernoulliTable_apply_toReal]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      dsimp only [factor]
      by_cases hx : x ∈ S
      · rw [ite_eq_left hx, ite_eq_left (hM x hx)]
      · rw [ite_eq_right hx]
    · rw [ite_eq_right hM]
      push Not at hM
      obtain ⟨x₀, hx₀, hne⟩ := hM
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      dsimp only [factor]
      rw [ite_eq_left hx₀, ite_eq_right hne]
  rw [hsum_congr, ← Fintype.prod_sum factor]
  have hcoord : ∀ x : α,
      (∑ b : Bool, factor x b) =
        if x ∈ S then (bernoulliCoin p (target x)).toReal else 1 := by
    intro x
    dsimp only [factor]
    by_cases hx : x ∈ S
    · simp only [hx, ↓reduceIte, Fintype.sum_bool]
      cases target x <;> simp
    · simp only [hx, ↓reduceIte, Fintype.sum_bool]
      exact pmf_toReal_true_add_false (bernoulliCoin p)
  simp_rw [hcoord]
  simp only [Finset.prod_ite_mem, Finset.univ_inter]

/-- Under `bernoulliTable α p`, any finite set `S` is contained in `{x | M x = true}` with
probability `p ^ |S|`. -/
theorem setContainedProb_bernoulliTable {α : Type*} [Fintype α]
    (p : I) (S : Finset α) :
    setContainedProb (bernoulliTable α p) S = (p : ℝ) ^ S.card := by
  rw [setContainedProb, bernoulliTable_prescribed_prob p S (fun _ ↦ true)]
  have htrue : (bernoulliCoin p true).toReal = (p : ℝ) := by
    simp only [bernoulliCoin_apply_toReal, ↓reduceIte]
  simp_rw [htrue]
  exact Finset.prod_const (p : ℝ)

end BernoulliTable

/-! ### 2. General Subset Incompressibility and Independent-Marking Incompressibility -/

section Incompressibility

/-- Conditional success probability, for a fixed oracle `H : Ω`, that shared randomness `r ← ρ`,
encoder message `m ← Enc H r`, and decoder output `T ← Dec m r` yield a `t`-element subset on which
`valid H` holds everywhere. -/
@[expose]
def subsetIncompressibilityCondProb {Ω R M X : Type*} [Fintype R] [Fintype M] [Fintype X]
    (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Enc : Ω → R → PMF M) (Dec : M → R → PMF (Finset X)) (H : Ω) : ℝ :=
  by classical exact
    ∑ r : R, (ρ r).toReal *
      ∑ m : M, (Enc H r m).toReal *
        ∑ T : Finset X,
          if T.card = t ∧ ∀ x ∈ T, valid H x = true then (Dec m r T).toReal else 0

/-- Overall success probability of `(Enc, Dec)` in the subset-compression experiment over `H ← μ`
and independent shared randomness `r ← ρ`. -/
@[expose]
def subsetIncompressibilitySuccessProb {Ω R M X : Type*} [Fintype Ω] [Fintype R] [Fintype M]
    [Fintype X] (μ : PMF Ω) (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Enc : Ω → R → PMF M) (Dec : M → R → PMF (Finset X)) : ℝ :=
  ∑ H : Ω, (μ H).toReal * subsetIncompressibilityCondProb ρ valid t Enc Dec H

/-- Encoder-independent upper envelope at oracle `H`, summing the decoder's success probability
across all messages `m : M`. -/
@[expose]
def subsetIncompressibilityEnvelope {Ω R M X : Type*} [Fintype R] [Fintype M] [Fintype X]
    (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Dec : M → R → PMF (Finset X)) (H : Ω) : ℝ :=
  by classical exact
    ∑ r : R, (ρ r).toReal *
      ∑ m : M, ∑ T : Finset X,
        if T.card = t ∧ ∀ x ∈ T, valid H x = true then (Dec m r T).toReal else 0

/-- Sum characterization of `subsetIncompressibilityEnvelope`. -/
theorem subsetIncompressibilityEnvelope_eq_sum {Ω R M X : Type*} [Fintype R] [Fintype M]
    [Fintype X] (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Dec : M → R → PMF (Finset X)) (H : Ω) :
    subsetIncompressibilityEnvelope ρ valid t Dec H =
      by classical exact
        ∑ r : R, (ρ r).toReal *
          ∑ m : M, ∑ T : Finset X,
            if T.card = t ∧ ∀ x ∈ T, valid H x = true then (Dec m r T).toReal else 0 :=
  rfl

/-- Every encoder's conditional success probability at `H` is bounded by the encoder-independent
envelope `subsetIncompressibilityEnvelope`. -/
theorem subsetIncompressibilityCondProb_le_envelope {Ω R M X : Type*} [Fintype R] [Fintype M]
    [Fintype X] (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Enc : Ω → R → PMF M) (Dec : M → R → PMF (Finset X)) (H : Ω) :
    subsetIncompressibilityCondProb ρ valid t Enc Dec H ≤
      subsetIncompressibilityEnvelope ρ valid t Dec H := by
  classical
  rw [subsetIncompressibilityCondProb, subsetIncompressibilityEnvelope]
  refine Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  refine Finset.sum_le_sum fun m _ ↦ ?_
  have hle1 : (Enc H r m).toReal ≤ 1 := pmf_toReal_apply_le_one (Enc H r) m
  have hsum_nn : 0 ≤ ∑ T : Finset X,
      if T.card = t ∧ ∀ x ∈ T, valid H x = true then (Dec m r T).toReal else 0 :=
    Finset.sum_nonneg fun T _ ↦ by split_ifs <;> positivity
  exact mul_le_of_le_one_left hsum_nn hle1

private lemma sum_envelope_le {Ω R M X : Type*} [Fintype Ω] [Fintype R] [Fintype M] [Fintype X]
    (μ : PMF Ω) (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Dec : M → R → PMF (Finset X)) {b : ℝ} (hb_nn : 0 ≤ b)
    (hfixed : ∀ T : Finset X, T.card = t →
      (by classical exact
        ∑ H : Ω, if ∀ x ∈ T, valid H x = true then (μ H).toReal else 0) ≤ b) :
    (∑ H : Ω, (μ H).toReal * subsetIncompressibilityEnvelope ρ valid t Dec H) ≤
      (Fintype.card M : ℝ) * b := by
  classical
  let innerProb : Finset X → ℝ := fun T ↦
    if T.card = t then
      ∑ H : Ω, if ∀ x ∈ T, valid H x = true then (μ H).toReal else 0
    else 0
  have hswap1 :
      (∑ H : Ω, (μ H).toReal * subsetIncompressibilityEnvelope ρ valid t Dec H) =
        ∑ r : R, ∑ m : M, ∑ T : Finset X, ∑ H : Ω,
          (μ H).toReal * ((ρ r).toReal *
            (if T.card = t ∧ ∀ x ∈ T, valid H x = true then (Dec m r T).toReal else 0)) := by
    rw [Finset.sum_congr rfl fun H _ ↦ by rw [subsetIncompressibilityEnvelope]]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_comm]
  have hswap2 :
      (∑ r : R, ∑ m : M, ∑ T : Finset X, ∑ H : Ω,
        (μ H).toReal * ((ρ r).toReal *
          (if T.card = t ∧ ∀ x ∈ T, valid H x = true then (Dec m r T).toReal else 0))) =
        ∑ m : M, ∑ r : R, (ρ r).toReal *
          ∑ T : Finset X, (Dec m r T).toReal * innerProb T := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    dsimp only [innerProb]
    by_cases hcard : T.card = t
    · rw [ite_eq_left hcard, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun H _ ↦ ?_
      by_cases hval : ∀ x ∈ T, valid H x = true
      · rw [ite_eq_left ⟨hcard, hval⟩, ite_eq_left hval]
        ring
      · rw [ite_eq_right (fun h ↦ hval h.2), ite_eq_right hval]
        ring
    · rw [ite_eq_right hcard, mul_zero, mul_zero]
      refine Finset.sum_eq_zero fun H _ ↦ ?_
      rw [ite_eq_right (fun h ↦ hcard h.1)]
      ring
  rw [hswap1, hswap2]
  have hm_le : ∀ m : M,
      (∑ r : R, (ρ r).toReal * ∑ T : Finset X, (Dec m r T).toReal * innerProb T) ≤ b := by
    intro m
    have hr_le : ∀ r : R,
        (∑ T : Finset X, (Dec m r T).toReal * innerProb T) ≤ b := by
      intro r
      calc (∑ T : Finset X, (Dec m r T).toReal * innerProb T)
          ≤ ∑ T : Finset X, (Dec m r T).toReal * b := by
            refine Finset.sum_le_sum fun T _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
            dsimp only [innerProb]
            by_cases hcard : T.card = t
            · rw [ite_eq_left hcard]
              exact hfixed T hcard
            · rw [ite_eq_right hcard]
              exact hb_nn
        _ = b := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
    calc (∑ r : R, (ρ r).toReal * ∑ T : Finset X, (Dec m r T).toReal * innerProb T)
        ≤ ∑ r : R, (ρ r).toReal * b :=
          Finset.sum_le_sum fun r _ ↦ mul_le_mul_of_nonneg_left (hr_le r) ENNReal.toReal_nonneg
      _ = b := by rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
  calc (∑ m : M, ∑ r : R, (ρ r).toReal * ∑ T : Finset X, (Dec m r T).toReal * innerProb T)
      ≤ ∑ _m : M, b := Finset.sum_le_sum fun m _ ↦ hm_le m
    _ = (Fintype.card M : ℝ) * b := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **General Subset Incompressibility**: if every `t`-element subset of `X` has `μ`-probability
at most `b` of being valid, then (1) every `(Enc, Dec)` experiment with messages in `M` succeeds
with probability at most `|M| * b`, and (2) for every `ε > 0`, the `μ`-probability that the
encoder-independent upper envelope exceeds `ε` (and hence that *some* encoder succeeds with
probability `> ε` over `R`) is at most `(|M| * b) / ε`. -/
theorem subset_incompressibility_bound {Ω R M X : Type*} [Fintype Ω] [Fintype R] [Fintype M]
    [Fintype X] (μ : PMF Ω) (ρ : PMF R) (valid : Ω → X → Bool) (t : ℕ)
    (Dec : M → R → PMF (Finset X)) {b : ℝ} (hb_nn : 0 ≤ b)
    (hfixed : ∀ T : Finset X, T.card = t →
      (by classical exact
        ∑ H : Ω, if ∀ x ∈ T, valid H x = true then (μ H).toReal else 0) ≤ b) :
    (∀ Enc : Ω → R → PMF M,
      subsetIncompressibilitySuccessProb μ ρ valid t Enc Dec ≤ (Fintype.card M : ℝ) * b) ∧
    (∀ ε : ℝ, 0 < ε →
      (by classical exact
        ∑ H : Ω,
          if ε < subsetIncompressibilityEnvelope ρ valid t Dec H then (μ H).toReal else 0) ≤
        ((Fintype.card M : ℝ) * b) / ε) := by
  classical
  have henv := sum_envelope_le μ ρ valid t Dec hb_nn hfixed
  refine ⟨fun Enc ↦ ?_, fun ε hε ↦ ?_⟩
  · refine (Finset.sum_le_sum fun H _ ↦ mul_le_mul_of_nonneg_left
      (subsetIncompressibilityCondProb_le_envelope ρ valid t Enc Dec H)
      ENNReal.toReal_nonneg).trans henv
  · rw [le_div_iff₀ hε, Finset.sum_mul]
    refine (Finset.sum_le_sum fun H _ ↦ ?_).trans henv
    split_ifs with hgt
    · nlinarith [ENNReal.toReal_nonneg (a := μ H)]
    · have henv_nn : 0 ≤ subsetIncompressibilityEnvelope ρ valid t Dec H := by
        rw [subsetIncompressibilityEnvelope]
        exact Finset.sum_nonneg fun r _ ↦ mul_nonneg ENNReal.toReal_nonneg
          (Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun T _ ↦ by split_ifs <;> positivity)
      nlinarith [ENNReal.toReal_nonneg (a := μ H)]

/-- **Independent-Marking Incompressibility**: under `bernoulliTable α p`, any `s`-bit message
experiment recovering `t` marked elements succeeds with probability at most `2 ^ s * p ^ t`, and
the simultaneous Markov tail over `O ← bernoulliTable α p` is at most `(2 ^ s * p ^ t) / ε`. -/
theorem independent_marking_incompressibility {α R : Type*} [Fintype α] [DecidableEq α]
    [Fintype R] (p : I) (ρ : PMF R) (s t : ℕ)
    (Dec : (Fin s → Bool) → R → PMF (Finset α)) :
    (∀ Enc : (α → Bool) → R → PMF (Fin s → Bool),
      subsetIncompressibilitySuccessProb (bernoulliTable α p) ρ (fun M x ↦ M x) t Enc Dec ≤
        (2 : ℝ) ^ s * (p : ℝ) ^ t) ∧
    (∀ ε : ℝ, 0 < ε →
      (by classical exact
        ∑ M : α → Bool,
          if ε < subsetIncompressibilityEnvelope ρ (fun M x ↦ M x) t Dec M then
            (bernoulliTable α p M).toReal
          else 0) ≤ ((2 : ℝ) ^ s * (p : ℝ) ^ t) / ε) := by
  classical
  have hb_nn : 0 ≤ (p : ℝ) ^ t := pow_nonneg p.property.1 t
  have hfixed : ∀ T : Finset α, T.card = t →
      (∑ M : α → Bool, if ∀ x ∈ T, M x = true then (bernoulliTable α p M).toReal else 0) ≤
        (p : ℝ) ^ t := by
    intro T hT
    have heq :
        (∑ M : α → Bool, if ∀ x ∈ T, M x = true then (bernoulliTable α p M).toReal else 0) =
          setContainedProb (bernoulliTable α p) T := by
      rw [setContainedProb]
      exact fintype_sum_congr _ _ fun M ↦ by split_ifs <;> rfl
    rw [heq, setContainedProb_bernoulliTable, hT]
  have hmain := subset_incompressibility_bound (bernoulliTable α p) ρ (fun M x ↦ M x) t Dec
    hb_nn (fun T hT ↦
      (le_of_eq (fintype_sum_congr _ _ fun M ↦ by split_ifs <;> rfl)).trans (hfixed T hT))
  have hcard : (Fintype.card (Fin s → Bool) : ℝ) = (2 : ℝ) ^ s := by
    simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun Enc ↦ ?_, fun ε hε ↦ ?_⟩
  · simpa only [hcard] using hmain.1 Enc
  · simpa only [hcard] using hmain.2 ε hε

end Incompressibility

/-! ### 3. Containment in an Independent Random Set via Second Moment and Union Amplification -/

section RandomSetContainment

/-- Probability under a Boolean-table distribution `μ` that no subset `T ∈ π.support` has all of
its elements marked `true`. -/
@[expose]
def noSupportContainedProb {α : Type*} [Fintype α]
    (π : PMF (Finset α)) (μ : PMF (α → Bool)) : ℝ :=
  by classical exact
    ∑ M : α → Bool,
      if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then (μ M).toReal else 0

/-- Sum characterization of `noSupportContainedProb`. -/
theorem noSupportContainedProb_eq_sum {α : Type*} [Fintype α]
    (π : PMF (Finset α)) (μ : PMF (α → Bool)) :
    noSupportContainedProb π μ =
      by classical exact
        ∑ M : α → Bool,
          if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then (μ M).toReal else 0 :=
  rfl

private lemma sum_powerset_pow_card {α : Type*} (T : Finset α) (c : ℝ) :
    (∑ U ∈ T.powerset, c ^ U.card) = (1 + c) ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.card_insert_of_notMem ha, pow_succ']
    · rw [Finset.sum_image]
      · have himg : (∑ U ∈ T.powerset, c ^ (insert a U).card) =
            c * ∑ U ∈ T.powerset, c ^ U.card := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun U hU ↦ ?_
          have haU : a ∉ U := fun h ↦ ha (Finset.mem_powerset.mp hU h)
          rw [Finset.card_insert_of_notMem haU, pow_succ']
        rw [himg, ih]
        ring
      · intro U₁ hU₁ U₂ hU₂ heq
        have ha₁ : a ∉ U₁ := fun h ↦ ha (Finset.mem_powerset.mp hU₁ h)
        have ha₂ : a ∉ U₂ := fun h ↦ ha (Finset.mem_powerset.mp hU₂ h)
        simpa only [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using
          congrArg (Finset.erase · a) heq
    · rw [Finset.disjoint_left]
      intro U hU₁ hU₂
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hU₂
      exact ha (Finset.mem_powerset.mp hU₁ (Finset.mem_insert_self a V))

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have hexp_neg : 1 - x ≤ Real.exp (-x) := by
    linarith [Real.add_one_le_exp (-x)]
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hprod : (1 - x) * Real.exp x ≤ 1 := by
    calc (1 - x) * Real.exp x
        ≤ Real.exp (-x) * Real.exp x := mul_le_mul_of_nonneg_right hexp_neg hexp_pos.le
      _ = Real.exp (-x + x) := (Real.exp_add (-x) x).symm
      _ = 1 := by simp
  have hexp_le_two : Real.exp x ≤ 2 := by nlinarith
  have _ := hx0
  nlinarith

/-- **Single-table Second-Moment Containment Bound**: if `π : PMF (Finset α)` is supported on sets
of cardinality at most `K` (`K ≥ 1`) with `Pr_{T ← π}[U ⊆ T] ≤ 2 * δ ^ (2 * |U|)` for all nonempty
`U` of size `≤ K`, and `p₀ : I` satisfies `0 < p₀` and `K * δ ^ 2 / p₀ ≤ 1 / 2`, then under
`M ← bernoulliTable α p₀`, the probability that no `T ∈ supp(π)` is contained in `{x | M x = true}`
is at most `4 * K * δ ^ 2 / p₀`. -/
theorem random_set_containment_second_moment {α : Type*} [Fintype α]
    (π : PMF (Finset α)) {K : ℕ} (hK : 1 ≤ K) {δ : ℝ} (hδ : 0 < δ)
    (p₀ : I) (hp₀_pos : 0 < (p₀ : ℝ))
    (hratio : (K : ℝ) * δ ^ 2 / (p₀ : ℝ) ≤ 1 / 2)
    (hcard : ∀ T ∈ π.support, T.card ≤ K)
    (hcov : ∀ U : Finset α, U.Nonempty → U.card ≤ K →
      (by classical exact
        ∑ T : Finset α, if U ⊆ T then (π T).toReal else 0) ≤ 2 * δ ^ (2 * U.card)) :
    noSupportContainedProb π (bernoulliTable α p₀) ≤
      4 * (K : ℝ) * δ ^ 2 / (p₀ : ℝ) := by
  classical
  have _ := hK
  have _ := hδ
  set δ₀ : ℝ := (p₀ : ℝ)
  have hδ₀_le_one : δ₀ ≤ 1 := p₀.property.2
  have hinv_ge_one : 1 ≤ δ₀⁻¹ := one_le_inv₀ hp₀_pos |>.mpr hδ₀_le_one
  let Z : (α → Bool) → ℝ := fun M ↦
    ∑ T : Finset α, if ∀ x ∈ T, M x = true then (π T).toReal / (δ₀ ^ T.card) else 0
  -- Step 1: First moment `𝔼[Z] = 1`.
  have hEZ : (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * Z M) = 1 := by
    dsimp only [Z]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hterm : ∀ T : Finset α,
        (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal *
          (if ∀ x ∈ T, M x = true then (π T).toReal / (δ₀ ^ T.card) else 0)) =
          (π T).toReal := by
      intro T
      have hpull :
          (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal *
            (if ∀ x ∈ T, M x = true then (π T).toReal / (δ₀ ^ T.card) else 0)) =
            ((π T).toReal / (δ₀ ^ T.card)) * setContainedProb (bernoulliTable α p₀) T := by
        rw [setContainedProb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun M _ ↦ ?_
        by_cases hM : ∀ x ∈ T, M x = true
        · rw [ite_eq_left hM, ite_eq_left hM]; ring
        · rw [ite_eq_right hM, ite_eq_right hM, mul_zero, mul_zero]
      rw [hpull, setContainedProb_bernoulliTable]
      exact div_mul_cancel₀ _ (pow_ne_zero T.card hp₀_pos.ne')
    simp_rw [hterm]
    exact pmf_sum_toReal π
  -- Step 2: Chebyshev bound `noSupportContainedProb ≤ 𝔼[Z^2] - 1`.
  have hfail_le :
      noSupportContainedProb π (bernoulliTable α p₀) ≤
        (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * Z M ^ 2) - 1 := by
    rw [noSupportContainedProb]
    have hpoint : ∀ M : α → Bool,
        (if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then (bernoulliTable α p₀ M).toReal else 0) ≤
          (bernoulliTable α p₀ M).toReal * (Z M - 1) ^ 2 := by
      intro M
      by_cases hfail : ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true)
      · rw [ite_eq_left hfail]
        have hZ0 : Z M = 0 := by
          refine Finset.sum_eq_zero fun T _ ↦ ?_
          by_cases hTM : ∀ x ∈ T, M x = true
          · rw [ite_eq_left hTM]
            by_cases hsupp : T ∈ π.support
            · exact False.elim (hfail T hsupp hTM)
            · have hzero : π T = 0 := by
                rw [PMF.mem_support_iff, not_not] at hsupp
                exact hsupp
              rw [hzero, ENNReal.toReal_zero, zero_div]
          · exact ite_eq_right hTM
        rw [hZ0]
        linarith
      · rw [ite_eq_right hfail]
        exact mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    calc (∑ M : α → Bool,
            if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then
              (bernoulliTable α p₀ M).toReal else 0)
        ≤ ∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * (Z M - 1) ^ 2 :=
          Finset.sum_le_sum fun M _ ↦ hpoint M
      _ = (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * Z M ^ 2) -
            2 * (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * Z M) +
            ∑ M : α → Bool, (bernoulliTable α p₀ M).toReal := by
          have hexp_sq : ∀ M : α → Bool,
              (bernoulliTable α p₀ M).toReal * (Z M - 1) ^ 2 =
                (bernoulliTable α p₀ M).toReal * Z M ^ 2 -
                  2 * ((bernoulliTable α p₀ M).toReal * Z M) +
                  (bernoulliTable α p₀ M).toReal := fun M ↦ by ring
          simp_rw [hexp_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * Z M ^ 2) - 1 := by
          rw [hEZ, pmf_sum_toReal]
          ring
  -- Step 3: Compute `𝔼[Z^2] = ∑ T₁, ∑ T₂, π(T₁) π(T₂) (δ₀⁻¹) ^ |T₁ ∩ T₂|`.
  have hEZ2 :
      (∑ M : α → Bool, (bernoulliTable α p₀ M).toReal * Z M ^ 2) =
        ∑ T₁ : Finset α, ∑ T₂ : Finset α,
          (π T₁).toReal * (π T₂).toReal * (δ₀⁻¹) ^ (T₁ ∩ T₂).card := by
    have hsq : ∀ M : α → Bool,
        (bernoulliTable α p₀ M).toReal * Z M ^ 2 =
          ∑ T₁ : Finset α, ∑ T₂ : Finset α,
            ((π T₁).toReal / δ₀ ^ T₁.card) * ((π T₂).toReal / δ₀ ^ T₂.card) *
              (if ∀ x ∈ T₁ ∪ T₂, M x = true then (bernoulliTable α p₀ M).toReal else 0) := by
      intro M
      dsimp only [Z]
      rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
      have hunion : (∀ x ∈ T₁ ∪ T₂, M x = true) ↔
          (∀ x ∈ T₁, M x = true) ∧ (∀ x ∈ T₂, M x = true) := by
        simp only [Finset.mem_union]
        exact ⟨fun h ↦ ⟨fun x hx ↦ h x (Or.inl hx), fun x hx ↦ h x (Or.inr hx)⟩,
          fun h x hx ↦ hx.elim (h.1 x) (h.2 x)⟩
      by_cases h1 : ∀ x ∈ T₁, M x = true
      · rw [ite_eq_left h1]
        by_cases h2 : ∀ x ∈ T₂, M x = true
        · rw [ite_eq_left h2, ite_eq_left (hunion.mpr ⟨h1, h2⟩)]
          ring
        · rw [ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hunion.mp h).2)]
          ring
      · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hunion.mp h).1)]
        ring
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
    rw [← Finset.mul_sum]
    have hscp :
        (∑ M : α → Bool,
          if ∀ x ∈ T₁ ∪ T₂, M x = true then (bernoulliTable α p₀ M).toReal else 0) =
          setContainedProb (bernoulliTable α p₀) (T₁ ∪ T₂) := by
      rw [setContainedProb]
    rw [hscp, setContainedProb_bernoulliTable]
    have hcards := Finset.card_union_add_card_inter T₁ T₂
    have hpow_prod : δ₀ ^ T₁.card * δ₀ ^ T₂.card =
        δ₀ ^ (T₁ ∪ T₂).card * δ₀ ^ (T₁ ∩ T₂).card := by
      rw [← pow_add, ← pow_add, hcards]
    have hne1 : δ₀ ^ (T₁ ∪ T₂).card ≠ 0 := pow_ne_zero _ hp₀_pos.ne'
    have hne2 : δ₀ ^ (T₁ ∩ T₂).card ≠ 0 := pow_ne_zero _ hp₀_pos.ne'
    rw [inv_pow]
    calc ((π T₁).toReal / δ₀ ^ T₁.card) * ((π T₂).toReal / δ₀ ^ T₂.card) *
            δ₀ ^ (T₁ ∪ T₂).card
        = (π T₁).toReal * (π T₂).toReal * δ₀ ^ (T₁ ∪ T₂).card /
            (δ₀ ^ T₁.card * δ₀ ^ T₂.card) := by ring
      _ = (π T₁).toReal * (π T₂).toReal * δ₀ ^ (T₁ ∪ T₂).card /
            (δ₀ ^ (T₁ ∪ T₂).card * δ₀ ^ (T₁ ∩ T₂).card) := by rw [hpow_prod]
      _ = (π T₁).toReal * (π T₂).toReal * (δ₀ ^ (T₁ ∩ T₂).card)⁻¹ := by
          field_simp [hne1, hne2]
  -- Step 4: Expand `(δ₀⁻¹) ^ |T₁ ∩ T₂|` over subsets `U ⊆ T₁ ∩ T₂` and bound nonempty `U`.
  have hvar_le :
      (∑ T₁ : Finset α, ∑ T₂ : Finset α,
        (π T₁).toReal * (π T₂).toReal * (δ₀⁻¹) ^ (T₁ ∩ T₂).card) - 1 ≤
        4 * (K : ℝ) * δ ^ 2 / δ₀ := by
    let c : ℝ := δ₀⁻¹ - 1
    have hc_nn : 0 ≤ c := sub_nonneg.mpr hinv_ge_one
    have hexpand : ∀ T₁ T₂ : Finset α,
        (δ₀⁻¹) ^ (T₁ ∩ T₂).card =
          1 + ∑ U ∈ T₁.powerset.erase ∅, if U ⊆ T₂ then c ^ U.card else 0 := by
      intro T₁ T₂
      have h1c : 1 + c = δ₀⁻¹ := by dsimp only [c]; ring
      rw [← h1c, ← sum_powerset_pow_card (T₁ ∩ T₂) c]
      have hsub : (T₁ ∩ T₂).powerset = T₁.powerset.filter (fun U ↦ U ⊆ T₂) := by
        ext U
        simp only [Finset.mem_powerset, Finset.subset_inter_iff, Finset.mem_filter]
      rw [hsub, Finset.sum_filter]
      have hempty_mem : (∅ : Finset α) ∈ T₁.powerset := Finset.empty_mem_powerset T₁
      rw [← Finset.add_sum_erase _ _ hempty_mem]
      rw [ite_eq_left (Finset.empty_subset T₂), Finset.card_empty, pow_zero]
    simp_rw [hexpand]
    have hsplit :
        (∑ T₁ : Finset α, ∑ T₂ : Finset α,
          (π T₁).toReal * (π T₂).toReal *
            (1 + ∑ U ∈ T₁.powerset.erase ∅, if U ⊆ T₂ then c ^ U.card else 0)) - 1 =
          ∑ T₁ : Finset α, (π T₁).toReal *
            ∑ U ∈ T₁.powerset.erase ∅, c ^ U.card *
              (∑ T₂ : Finset α, if U ⊆ T₂ then (π T₂).toReal else 0) := by
      have h1 : (∑ T₁ : Finset α, ∑ T₂ : Finset α, (π T₁).toReal * (π T₂).toReal) = 1 := by
        simp_rw [← Finset.mul_sum, pmf_sum_toReal, mul_one,
          pmf_sum_toReal]
      calc (∑ T₁ : Finset α, ∑ T₂ : Finset α,
              (π T₁).toReal * (π T₂).toReal *
                (1 + ∑ U ∈ T₁.powerset.erase ∅, if U ⊆ T₂ then c ^ U.card else 0)) - 1
          = (∑ T₁ : Finset α, ∑ T₂ : Finset α, (π T₁).toReal * (π T₂).toReal) +
              (∑ T₁ : Finset α, ∑ T₂ : Finset α,
                (π T₁).toReal * (π T₂).toReal *
                  (∑ U ∈ T₁.powerset.erase ∅, if U ⊆ T₂ then c ^ U.card else 0)) - 1 := by
            simp_rw [mul_add, mul_one, Finset.sum_add_distrib]
        _ = ∑ T₁ : Finset α, ∑ T₂ : Finset α,
              (π T₁).toReal * (π T₂).toReal *
                (∑ U ∈ T₁.powerset.erase ∅, if U ⊆ T₂ then c ^ U.card else 0) := by
            rw [h1]; ring
        _ = ∑ T₁ : Finset α, (π T₁).toReal *
              ∑ U ∈ T₁.powerset.erase ∅, c ^ U.card *
                (∑ T₂ : Finset α, if U ⊆ T₂ then (π T₂).toReal else 0) := by
            refine Finset.sum_congr rfl fun T₁ _ ↦ ?_
            simp_rw [mul_assoc]
            rw [← Finset.mul_sum]
            congr 1
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun U _ ↦ ?_
            refine Finset.sum_congr rfl fun T₂ _ ↦ ?_
            by_cases hUT : U ⊆ T₂
            · rw [ite_eq_left hUT, ite_eq_left hUT]; ring
            · rw [ite_eq_right hUT, ite_eq_right hUT, mul_zero, mul_zero]
    rw [hsplit]
    have hT₁_bound : ∀ T₁ : Finset α,
        (π T₁).toReal *
          (∑ U ∈ T₁.powerset.erase ∅, c ^ U.card *
            (∑ T₂ : Finset α, if U ⊆ T₂ then (π T₂).toReal else 0)) ≤
          (π T₁).toReal * (4 * (K : ℝ) * δ ^ 2 / δ₀) := by
      intro T₁
      by_cases hsupp : T₁ ∈ π.support
      · refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
        have hTK : T₁.card ≤ K := hcard T₁ hsupp
        calc (∑ U ∈ T₁.powerset.erase ∅, c ^ U.card *
                (∑ T₂ : Finset α, if U ⊆ T₂ then (π T₂).toReal else 0))
            ≤ ∑ U ∈ T₁.powerset.erase ∅, c ^ U.card * (2 * δ ^ (2 * U.card)) := by
              refine Finset.sum_le_sum fun U hU ↦
                mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc_nn _)
              have hne : U.Nonempty :=
                Finset.ne_empty_iff_nonempty.mp (Finset.ne_of_mem_erase hU)
              have hUK : U.card ≤ K :=
                (Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_of_mem_erase hU))).trans
                  hTK
              exact hcov U hne hUK
          _ = 2 * ((∑ U ∈ T₁.powerset, (c * δ ^ 2) ^ U.card) - 1) := by
              have hempty : (∅ : Finset α) ∈ T₁.powerset := Finset.empty_mem_powerset T₁
              rw [← Finset.add_sum_erase _ _ hempty]
              simp only [Finset.card_empty, pow_zero, add_sub_cancel_left, Finset.mul_sum]
              refine Finset.sum_congr rfl fun U _ ↦ ?_
              rw [mul_pow, pow_mul]
              ring
          _ = 2 * ((1 + c * δ ^ 2) ^ T₁.card - 1) := by
              rw [sum_powerset_pow_card]
          _ ≤ 2 * ((1 + δ ^ 2 / δ₀) ^ K - 1) := by
              have hc_le : c * δ ^ 2 ≤ δ ^ 2 / δ₀ := by
                dsimp only [c]
                rw [div_eq_mul_inv, mul_comm (δ ^ 2) δ₀⁻¹]
                nlinarith [sq_nonneg δ]
              have hbase : 1 + c * δ ^ 2 ≤ 1 + δ ^ 2 / δ₀ := by linarith
              have hbase_nn : 0 ≤ 1 + c * δ ^ 2 := by positivity
              have hbase_ge1 : 1 ≤ 1 + δ ^ 2 / δ₀ := by
                have : 0 ≤ δ ^ 2 / δ₀ := by positivity
                linarith
              have hpow1 : (1 + c * δ ^ 2) ^ T₁.card ≤ (1 + δ ^ 2 / δ₀) ^ T₁.card :=
                pow_le_pow_left₀ hbase_nn hbase T₁.card
              have hpow2 : (1 + δ ^ 2 / δ₀) ^ T₁.card ≤ (1 + δ ^ 2 / δ₀) ^ K :=
                pow_le_pow_right₀ hbase_ge1 hTK
              linarith
          _ ≤ 2 * (Real.exp ((K : ℝ) * δ ^ 2 / δ₀) - 1) := by
              have hexp1 : 1 + δ ^ 2 / δ₀ ≤ Real.exp (δ ^ 2 / δ₀) := by
                linarith [Real.add_one_le_exp (δ ^ 2 / δ₀)]
              have hnn : 0 ≤ 1 + δ ^ 2 / δ₀ := by positivity
              have hpow_exp : (1 + δ ^ 2 / δ₀) ^ K ≤ Real.exp ((K : ℝ) * δ ^ 2 / δ₀) := by
                calc (1 + δ ^ 2 / δ₀) ^ K
                    ≤ (Real.exp (δ ^ 2 / δ₀)) ^ K := pow_le_pow_left₀ hnn hexp1 K
                  _ = Real.exp ((K : ℝ) * (δ ^ 2 / δ₀)) :=
                      (Real.exp_natCast_mul K (δ ^ 2 / δ₀)).symm
                  _ = Real.exp ((K : ℝ) * δ ^ 2 / δ₀) := by ring_nf
              linarith
          _ ≤ 4 * (K : ℝ) * δ ^ 2 / δ₀ := by
              have hx0 : 0 ≤ (K : ℝ) * δ ^ 2 / δ₀ := by positivity
              have hexp2 := exp_sub_one_le_two_mul hx0 hratio
              have hring : 4 * (K : ℝ) * δ ^ 2 / δ₀ = 2 * (2 * ((K : ℝ) * δ ^ 2 / δ₀)) := by
                ring
              linarith
      · have hzero : π T₁ = 0 := by
          rw [PMF.mem_support_iff, not_not] at hsupp
          exact hsupp
        rw [hzero, ENNReal.toReal_zero, zero_mul, zero_mul]
    calc (∑ T₁ : Finset α, (π T₁).toReal *
            ∑ U ∈ T₁.powerset.erase ∅, c ^ U.card *
              (∑ T₂ : Finset α, if U ⊆ T₂ then (π T₂).toReal else 0))
        ≤ ∑ T₁ : Finset α, (π T₁).toReal * (4 * (K : ℝ) * δ ^ 2 / δ₀) :=
          Finset.sum_le_sum fun T₁ _ ↦ hT₁_bound T₁
      _ = 4 * (K : ℝ) * δ ^ 2 / δ₀ := by
          rw [← Finset.sum_mul, pmf_sum_toReal, one_mul]
  rw [hEZ2] at hfail_le
  exact hfail_le.trans hvar_le

private def orTables {α : Type*} (s : ℕ) (Ms : Fin s → α → Bool) : α → Bool :=
  fun x ↦ (List.finRange s).any (fun j : Fin s ↦ Ms j x)

private lemma bernoulliTable_or_eq {α : Type*} [Fintype α] (s : ℕ) (p₀ p : I)
    (hp : (p : ℝ) = 1 - (1 - (p₀ : ℝ)) ^ s) :
    (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀)).map (orTables s) =
      bernoulliTable α p := by
  classical
  ext M
  refine (ENNReal.toReal_eq_toReal_iff' (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)).mp ?_
  have hmap_toReal :
      (((pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀)).map
        (orTables s)) M).toReal =
        ∑ Ms : Fin s → α → Bool,
          if orTables s Ms = M then
            (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀) Ms).toReal
          else 0 := by
    have hscore := pmf_sum_map_mul
      (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀)) (orTables s)
      (fun M' ↦ if M' = M then (1 : ℝ) else 0)
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte] at hscore
    exact hscore
  rw [hmap_toReal, bernoulliTable_apply_toReal]
  let e : (Fin s → α → Bool) ≃ (α → Fin s → Bool) := Equiv.piComm _
  rw [← Equiv.sum_comp e.symm]
  let colFactor : α → (Fin s → Bool) → ℝ := fun x col ↦
    if (List.finRange s).any (fun j : Fin s ↦ col j) = M x then
      ∏ j : Fin s, (bernoulliCoin p₀ (col j)).toReal
    else 0
  have hpoint : ∀ cols : α → Fin s → Bool,
      (if orTables s (e.symm cols) = M then
        (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀) (e.symm cols)).toReal
      else 0) = ∏ x : α, colFactor x (cols x) := by
    intro cols
    have hmass :
        (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀) (e.symm cols)).toReal =
          ∏ x : α, ∏ j : Fin s, (bernoulliCoin p₀ (cols x j)).toReal := by
      rw [pmfPi_apply, ENNReal.toReal_prod]
      simp_rw [bernoulliTable_apply_toReal]
      rw [Finset.prod_comm]
      rfl
    by_cases hM : orTables s (e.symm cols) = M
    · rw [ite_eq_left hM, hmass]
      refine Finset.prod_congr rfl fun x _ ↦ ?_
      have hx : (List.finRange s).any (fun j : Fin s ↦ cols x j) = M x :=
        congrFun hM x
      dsimp only [colFactor]
      rw [ite_eq_left hx]
    · rw [ite_eq_right hM]
      have hex : ∃ x : α, (List.finRange s).any (fun j : Fin s ↦ cols x j) ≠ M x := by
        by_contra hall
        push Not at hall
        exact hM (funext hall)
      obtain ⟨x₀, hx₀⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ x₀) ?_
      dsimp only [colFactor]
      rw [ite_eq_right hx₀]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum colFactor]
  refine Finset.prod_congr rfl fun x _ ↦ ?_
  dsimp only [colFactor]
  have hall_false :
      (∑ col : Fin s → Bool,
        if (List.finRange s).any (fun j : Fin s ↦ col j) = false then
          ∏ j : Fin s, (bernoulliCoin p₀ (col j)).toReal
        else 0) = (1 - (p₀ : ℝ)) ^ s := by
    have hsingle : ∀ col : Fin s → Bool,
        (List.finRange s).any (fun j : Fin s ↦ col j) = false ↔ col = fun _ ↦ false := by
      intro col
      simp only [List.any_eq_false, List.mem_finRange, forall_true_left, Bool.not_eq_true]
      exact ⟨funext, fun h j ↦ congrFun h j⟩
    simp_rw [hsingle]
    rw [Finset.sum_ite_eq' Finset.univ (fun _ : Fin s ↦ false)]
    simp only [Finset.mem_univ, ↓reduceIte, bernoulliCoin_apply_toReal,
      Bool.false_eq_true, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsum_all :
      (∑ col : Fin s → Bool,
        ∏ j : Fin s, (bernoulliCoin p₀ (col j)).toReal) = 1 := by
    simp_rw [← bernoulliTable_apply_toReal p₀]
    exact pmf_sum_toReal (bernoulliTable (Fin s) p₀)
  cases hMx : M x
  · rw [hall_false, bernoulliCoin_apply_toReal]
    simp only [Bool.false_eq_true, ↓reduceIte, hp]
    ring
  · have hcomp :
        (∑ col : Fin s → Bool,
          if (List.finRange s).any (fun j : Fin s ↦ col j) = true then
            ∏ j : Fin s, (bernoulliCoin p₀ (col j)).toReal
          else 0) +
        (∑ col : Fin s → Bool,
          if (List.finRange s).any (fun j : Fin s ↦ col j) = false then
            ∏ j : Fin s, (bernoulliCoin p₀ (col j)).toReal
          else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hsum_all]
      refine Finset.sum_congr rfl fun col _ ↦ ?_
      cases (List.finRange s).any (fun j : Fin s ↦ col j) <;> simp
    rw [hall_false] at hcomp
    rw [bernoulliCoin_apply_toReal]
    simp only [↓reduceIte, hp]
    linarith

/-- **Containment in an Independent Marked Set**: let `K ≥ 1` and `p ∈ (0, 1 / (8 K)]`. If
`π : PMF (Finset α)` is supported on subsets of cardinality at most `K` and satisfies
`Pr_{T ← π}[U ⊆ T] ≤ 2 * p ^ (2 * |U|)` for every nonempty `U ⊆ α` of cardinality at most `K`, then
`s = ⌊1 / (8 * K * p)⌋₊ ≥ 1` and under `MARKED ← bernoulliTable α p` the probability that no
`T ∈ supp(π)` is contained in `{x | MARKED x = true}` is at most `(1 / 2) ^ s`. -/
theorem containment_in_independent_marked_set {α : Type*} [Fintype α]
    (π : PMF (Finset α)) {K : ℕ} (hK : 1 ≤ K) (p : I)
    (hp_pos : 0 < (p : ℝ)) (hp_upper : (p : ℝ) ≤ 1 / (8 * (K : ℝ)))
    (hcard : ∀ T ∈ π.support, T.card ≤ K)
    (hcov : ∀ U : Finset α, U.Nonempty → U.card ≤ K →
      (by classical exact
        ∑ T : Finset α, if U ⊆ T then (π T).toReal else 0) ≤ 2 * (p : ℝ) ^ (2 * U.card)) :
    1 ≤ ⌊1 / (8 * (K : ℝ) * (p : ℝ))⌋₊ ∧
      noSupportContainedProb π (bernoulliTable α p) ≤
        (1 / 2 : ℝ) ^ ⌊1 / (8 * (K : ℝ) * (p : ℝ))⌋₊ := by
  classical
  set δ : ℝ := (p : ℝ)
  set s : ℕ := ⌊1 / (8 * (K : ℝ) * δ)⌋₊
  have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have h8Kδ_pos : 0 < 8 * (K : ℝ) * δ := by positivity
  have h8Kδ_le1 : 8 * (K : ℝ) * δ ≤ 1 := by
    have h8K_pos : (0 : ℝ) < 8 * (K : ℝ) := by positivity
    exact (le_div_iff₀' h8K_pos).mp hp_upper
  have hs_ge1_real : ((1 : ℕ) : ℝ) ≤ 1 / (8 * (K : ℝ) * δ) := by
    simpa only [Nat.cast_one] using (one_le_div h8Kδ_pos).mpr h8Kδ_le1
  have hs_ge1 : 1 ≤ s := Nat.le_floor hs_ge1_real
  refine ⟨hs_ge1, ?_⟩
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hs_ge1)
  have hs_le : (s : ℝ) ≤ 1 / (8 * (K : ℝ) * δ) := Nat.floor_le (by positivity)
  have hKsδ : (K : ℝ) * δ * (s : ℝ) ≤ 1 / 8 := by
    have h1 : (s : ℝ) * (8 * (K : ℝ) * δ) ≤ 1 := (le_div_iff₀ h8Kδ_pos).mp hs_le
    linarith
  have hδ_lt1 : δ < 1 := by nlinarith
  let δ₀ : ℝ := 1 - (1 - δ) ^ ((1 : ℝ) / (s : ℝ))
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1mδ_lt1 : 1 - δ < 1 := by linarith
  have hrpow_pos : 0 < (1 - δ) ^ ((1 : ℝ) / (s : ℝ)) := Real.rpow_pos_of_pos h1mδ_pos _
  have hrpow_lt1 : (1 - δ) ^ ((1 : ℝ) / (s : ℝ)) < 1 :=
    Real.rpow_lt_one h1mδ_pos.le h1mδ_lt1 (div_pos one_pos hs_pos)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; linarith
  have hδ₀_le1 : δ₀ ≤ 1 := by dsimp only [δ₀]; linarith
  let p₀ : I := ⟨δ₀, hδ₀_pos.le, hδ₀_le1⟩
  have hp₀_sub : 1 - (p₀ : ℝ) = (1 - δ) ^ ((1 : ℝ) / (s : ℝ)) := by
    change 1 - δ₀ = _
    dsimp only [δ₀]
    ring
  have hp₀_pow : (1 - (p₀ : ℝ)) ^ s = 1 - δ := by
    rw [hp₀_sub, ← Real.rpow_natCast, ← Real.rpow_mul h1mδ_pos.le, one_div_mul_cancel hs_pos.ne',
      Real.rpow_one]
  have hp_union : (p : ℝ) = 1 - (1 - (p₀ : ℝ)) ^ s := by
    rw [hp₀_pow]
    change δ = 1 - (1 - δ)
    ring
  have hδ_le_sδ₀ : δ ≤ (s : ℝ) * δ₀ := by
    have hbern : 1 + (s : ℝ) * (-(δ / (s : ℝ))) ≤ (1 + (-(δ / (s : ℝ)))) ^ s := by
      refine one_add_mul_le_pow ?_ s
      have hdiv_le : δ / (s : ℝ) ≤ 1 := by
        rw [div_le_one hs_pos]
        exact hδ_lt1.le.trans (by exact_mod_cast hs_ge1)
      linarith
    have hcancel : 1 + (s : ℝ) * (-(δ / (s : ℝ))) = 1 - δ := by
      field_simp [hs_pos.ne']
      ring
    rw [hcancel, ← hp₀_pow] at hbern
    have hpow_le : (1 - δ₀) ^ s ≤ (1 - δ / (s : ℝ)) ^ s := by
      simpa only [p₀, sub_eq_add_neg] using hbern
    have h1m_nn : 0 ≤ 1 - δ / (s : ℝ) := by
      have : δ / (s : ℝ) ≤ 1 := (div_le_one hs_pos).mpr (hδ_lt1.le.trans (by exact_mod_cast hs_ge1))
      linarith
    have hbase_le : 1 - δ₀ ≤ 1 - δ / (s : ℝ) :=
      (pow_le_pow_iff_left₀ (by linarith) h1m_nn (by omega)).mp hpow_le
    have hdiv_le : δ / (s : ℝ) ≤ δ₀ := by linarith
    exact (div_le_iff₀' hs_pos).mp hdiv_le
  have hratio_p₀ : (K : ℝ) * δ ^ 2 / (p₀ : ℝ) ≤ 1 / 8 := by
    change (K : ℝ) * δ ^ 2 / δ₀ ≤ 1 / 8
    rw [div_le_iff₀ hδ₀_pos]
    calc (K : ℝ) * δ ^ 2
        = (K : ℝ) * δ * δ := by ring
      _ ≤ (K : ℝ) * δ * ((s : ℝ) * δ₀) :=
          mul_le_mul_of_nonneg_left hδ_le_sδ₀ (by positivity)
      _ = ((K : ℝ) * δ * (s : ℝ)) * δ₀ := by ring
      _ ≤ (1 / 8) * δ₀ := mul_le_mul_of_nonneg_right hKsδ hδ₀_pos.le
  have hsingle_half : noSupportContainedProb π (bernoulliTable α p₀) ≤ 1 / 2 := by
    calc noSupportContainedProb π (bernoulliTable α p₀)
        ≤ 4 * (K : ℝ) * δ ^ 2 / (p₀ : ℝ) :=
          random_set_containment_second_moment π hK hp_pos p₀ hδ₀_pos
            (hratio_p₀.trans (by norm_num)) hcard hcov
      _ = 4 * ((K : ℝ) * δ ^ 2 / (p₀ : ℝ)) := by ring
      _ ≤ 4 * (1 / 8) := by linarith
      _ = 1 / 2 := by norm_num
  have hor := congrArg (noSupportContainedProb π) (bernoulliTable_or_eq s p₀ p hp_union)
  rw [← hor, noSupportContainedProb]
  have hpush :
      (∑ M : α → Bool,
        if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then
          (((pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀)).map
            (orTables s)) M).toReal
        else 0) =
        ∑ Ms : Fin s → α → Bool,
          if ∀ T ∈ π.support, ¬(∀ x ∈ T, orTables s Ms x = true) then
            (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀) Ms).toReal
          else 0 := by
    have hscore := pmf_sum_map_mul
      (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀)) (orTables s)
      (fun M ↦ if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then (1 : ℝ) else 0)
    simpa only [mul_ite, mul_one, mul_zero] using hscore
  rw [hpush]
  have hnn : 0 ≤ noSupportContainedProb π (bernoulliTable α p₀) := by
    rw [noSupportContainedProb]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> positivity
  calc (∑ Ms : Fin s → α → Bool,
          if ∀ T ∈ π.support, ¬(∀ x ∈ T, orTables s Ms x = true) then
            (pmfPi (fun _ : Fin s ↦ bernoulliTable α p₀) Ms).toReal
          else 0)
      ≤ ∑ Ms : Fin s → α → Bool,
          ∏ j : Fin s,
            (if ∀ T ∈ π.support, ¬(∀ x ∈ T, Ms j x = true) then
              (bernoulliTable α p₀ (Ms j)).toReal
            else 0) := by
        refine Finset.sum_le_sum fun Ms _ ↦ ?_
        by_cases hfail_or : ∀ T ∈ π.support, ¬(∀ x ∈ T, orTables s Ms x = true)
        · rw [ite_eq_left hfail_or]
          have hall : ∀ j : Fin s, ∀ T ∈ π.support, ¬(∀ x ∈ T, Ms j x = true) := by
            intro j T hT hTMs
            refine hfail_or T hT fun x hx ↦ ?_
            dsimp only [orTables]
            exact List.any_eq_true.mpr ⟨j, List.mem_finRange j, hTMs x hx⟩
          rw [pmfPi_apply, ENNReal.toReal_prod]
          refine le_of_eq (Finset.prod_congr rfl fun j _ ↦ ?_)
          rw [ite_eq_left (hall j)]
        · rw [ite_eq_right hfail_or]
          exact Finset.prod_nonneg fun j _ ↦ by split_ifs <;> positivity
    _ = ∏ _j : Fin s, noSupportContainedProb π (bernoulliTable α p₀) := by
        let f : Fin s → (α → Bool) → ℝ := fun _ M ↦
          if ∀ T ∈ π.support, ¬(∀ x ∈ T, M x = true) then
            (bernoulliTable α p₀ M).toReal
          else 0
        change (∑ Ms : Fin s → α → Bool, ∏ j : Fin s, f j (Ms j)) = _
        rw [← Fintype.prod_sum f]
        refine Finset.prod_congr rfl fun _ _ ↦ ?_
        rw [noSupportContainedProb]
    _ = (noSupportContainedProb π (bernoulliTable α p₀)) ^ s := by
        simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ (1 / 2 : ℝ) ^ s := pow_le_pow_left₀ hnn hsingle_half s

-- Non-degenerate private witness on a 256-element universe with uniform singleton distribution.
example :
    1 ≤ ⌊1 / (8 * ((1 : ℕ) : ℝ) * ((⟨1 / 16, by norm_num, by norm_num⟩ : I) : ℝ))⌋₊ ∧
      noSupportContainedProb
        ((pmfUniform (Fin 256)).map (fun i ↦ ({i} : Finset (Fin 256))))
        (bernoulliTable (Fin 256) ⟨1 / 16, by norm_num, by norm_num⟩) ≤
        (1 / 2 : ℝ) ^
          ⌊1 / (8 * ((1 : ℕ) : ℝ) * ((⟨1 / 16, by norm_num, by norm_num⟩ : I) : ℝ))⌋₊ := by
  let p : I := ⟨1 / 16, by norm_num, by norm_num⟩
  let π : PMF (Finset (Fin 256)) :=
    (pmfUniform (Fin 256)).map (fun i ↦ ({i} : Finset (Fin 256)))
  refine containment_in_independent_marked_set π (le_refl 1) p (by norm_num [p])
    (by norm_num [p]) ?_ ?_
  · intro T hT
    obtain ⟨i, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hT
    simp
  · intro U hUne hUcard
    have hU1 : U.card = 1 := Nat.le_antisymm hUcard hUne.card_pos
    obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hU1
    have hprob :
        (∑ T : Finset (Fin 256), if ({a} : Finset (Fin 256)) ⊆ T then (π T).toReal else 0) =
          1 / 256 := by
      have hscore := pmf_sum_map_mul
        (pmfUniform (Fin 256))
        (fun i : Fin 256 ↦ ({i} : Finset (Fin 256)))
        (fun T ↦ if ({a} : Finset (Fin 256)) ⊆ T then (1 : ℝ) else 0)
      simp only [mul_ite, mul_one, mul_zero] at hscore
      rw [hscore]
      simp only [Finset.singleton_subset_iff, Finset.mem_singleton, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte, pmfUniform_apply,
        Fintype.card_fin, Nat.cast_ofNat, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
      norm_num
    refine (le_of_eq ((fintype_sum_congr _ _ fun T ↦ by split_ifs <;> rfl).trans hprob)).trans ?_
    simp only [Finset.card_singleton]
    norm_num [p]

end RandomSetContainment

end PaperLib.ProbabilityTheory

end
end
