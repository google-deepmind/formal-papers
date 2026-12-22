/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Finite Product Distributions, Chernoff Bounds, and Truncated Geometric Chains

This module develops finite product probability distributions on `ι → S` over
`_root_.ProbabilityTheory.IsProbDist`, coordinatewise conditioning, independent disjunction and
multiplicative Chernoff tail bounds (both exact Kullback–Leibler rate forms and quadratic forms)
for coordinate indicator sums, and exact marginal and conditional probabilities for truncated
geometric stopping-level distributions on `Fin (T + 2)` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Finite product distributions and coordinatewise conditioning
   (`PaperLib.ProbabilityTheory.piWeight`, `PaperLib.ProbabilityTheory.distProb`,
   `PaperLib.ProbabilityTheory.distExpect`, `PaperLib.ProbabilityTheory.condCoordWeight`)**:
   product weights `∏ i, w i (ω i)` on `ι → S`, event probabilities, expectations, Markov's
   inequality, product-expectation factorization, single-coordinate independence from
   update-invariant events, and coordinatewise conditioning.
2. **Independent disjunction and multiplicative Chernoff bounds**: lower bound `p * #J / 2` on the
   union of independent events when `p * #J ≤ 1`, lower-tail rate and quadratic bounds at
   `(1 - δ) * μ` (including `δ = 1` and `δ = 1 / 2`), and upper-tail rate and quadratic bounds at
   `(1 + δ) * μ` (including `δ ∈ [0, 1]` and `τ ≥ 2 * μ`).
3. **Truncated geometric distributions and nested subset chains
   (`PaperLib.ProbabilityTheory.nestedChainWeight`)**: stopping-level weights on `Fin (T + 2)`
   with initial retention `q` and step retention `p` encoding a nested subset sequence
   `A₀ ⊇ A₁ ⊇ ⋯ ⊇ A_T` (`m < r.1`), together with exact tail, interval, and conditional
   distributions.

## Main declarations

* `PaperLib.ProbabilityTheory.piWeight`, `PaperLib.ProbabilityTheory.piWeight_def`,
  `PaperLib.ProbabilityTheory.isProbDist_piWeight`
* `PaperLib.ProbabilityTheory.distProb`, `PaperLib.ProbabilityTheory.distProb_def`,
  `PaperLib.ProbabilityTheory.distExpect`, `PaperLib.ProbabilityTheory.distExpect_def`
* `PaperLib.ProbabilityTheory.IsProbDist.distProb_nonneg`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_le_one`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_mono`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_not`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_or_le`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_and_ge`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_ge_le_div`
* `PaperLib.ProbabilityTheory.distExpect_prod_piWeight`,
  `PaperLib.ProbabilityTheory.distProb_coord_piWeight`,
  `PaperLib.ProbabilityTheory.distProb_coord_and_inv_piWeight`
* `PaperLib.ProbabilityTheory.condCoordWeight`, `PaperLib.ProbabilityTheory.condCoordWeight_def`,
  `PaperLib.ProbabilityTheory.isProbDist_condCoordWeight`,
  `PaperLib.ProbabilityTheory.distExpect_condCoordWeight_mul`,
  `PaperLib.ProbabilityTheory.distProb_condCoordWeight_mul`
* `PaperLib.ProbabilityTheory.IsProbDist.le_distProb_exists_mem_of_piWeight`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_sum_le_one_sub_mul_of_piWeight_rate`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_sum_le_one_sub_mul_of_piWeight`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_sum_le_half_of_piWeight`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_one_add_mul_le_sum_of_piWeight_rate`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_one_add_mul_le_sum_of_piWeight`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_one_add_mul_le_sum_of_piWeight_div_three`,
  `PaperLib.ProbabilityTheory.IsProbDist.distProb_le_sum_of_piWeight`
* `PaperLib.ProbabilityTheory.nestedChainWeight`,
  `PaperLib.ProbabilityTheory.nestedChainWeight_def`,
  `PaperLib.ProbabilityTheory.nestedChainWeight_zero`,
  `PaperLib.ProbabilityTheory.isProbDist_nestedChainWeight`,
  `PaperLib.ProbabilityTheory.distProb_nestedChainWeight_gt`,
  `PaperLib.ProbabilityTheory.distProb_nestedChainWeight_not_gt`,
  `PaperLib.ProbabilityTheory.distProb_nestedChainWeight_decide`,
  `PaperLib.ProbabilityTheory.distProb_nestedChainWeight_gt_and_not_gt`,
  `PaperLib.ProbabilityTheory.distProb_nestedChainWeight_pair`,
  `PaperLib.ProbabilityTheory.condProb_nestedChainWeight_gt_given_decide`,
  `PaperLib.ProbabilityTheory.condProb_nestedChainWeight_pred_gt_given_pair`,
  `PaperLib.ProbabilityTheory.condProb_nestedChainWeight_not_succ_given_pair`

## References

* S. Boucheron, G. Lugosi, and P. Massart, *Concentration Inequalities: A Nonasymptotic Theory
  of Independence*, Oxford University Press, 2013, doi:10.1093/acprof:oso/9780199535255.001.0001.
* R. Vershynin, *High-Dimensional Probability*, Cambridge University Press, 2018,
  doi:10.1017/9781108231596.
* M. Mitzenmacher and E. Upfal, *Probability and Computing: Randomized Algorithms and
  Probabilistic Analysis*, Cambridge University Press, 2005, doi:10.1017/cbo9780511813603.
* W. Hoeffding, *Probability Inequalities for Sums of Bounded Random Variables*, J. Amer.
  Statist. Assoc. 58 (1963), no. 301, 13–30, doi:10.1080/01621459.1963.10500830.
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics, 1989,
  Cambridge University Press, 1989, doi:10.1017/cbo9781107359949.008.
-/

public section

open scoped Finset

namespace PaperLib.ProbabilityTheory

open _root_.ProbabilityTheory

/-! ### 1. Finite Product Distributions and Coordinatewise Conditioning -/

section ProductDist

attribute [local instance 10] Classical.propDecidable

/-- Product weight `∏ i : ι, w i (ω i)` on a finite configuration space `ι → S`. -/
@[expose] def piWeight {ι S : Type*} [Fintype ι] (w : ι → S → ℝ) (ω : ι → S) : ℝ :=
  ∏ i : ι, w i (ω i)

/-- Definitional expansion of `PaperLib.ProbabilityTheory.piWeight`. -/
theorem piWeight_def {ι S : Type*} [Fintype ι] (w : ι → S → ℝ) (ω : ι → S) :
    piWeight w ω = ∏ i : ι, w i (ω i) := rfl

/-- If each coordinate weight `w i` is a finite probability distribution on `S`, then
`piWeight w` is a finite probability distribution on `ι → S`. -/
theorem isProbDist_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) : IsProbDist (piWeight w) := by
  rw [isProbDist_iff]
  refine ⟨fun ω ↦ Finset.prod_nonneg fun i _ ↦ (hw i).nonneg (ω i), ?_⟩
  simp only [piWeight, ← Fintype.prod_sum, (hw _).sum_eq_one, Finset.prod_const_one]

/-- Finite probability of an event predicate `E : Ω → Prop` under weights `p : Ω → ℝ`. -/
@[expose] noncomputable def distProb {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) : ℝ :=
  ∑ ω : Ω, if E ω then p ω else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.distProb`. -/
theorem distProb_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) :
    distProb p E = ∑ ω : Ω, if E ω then p ω else 0 := rfl

/-- Finite expectation `∑ ω, p ω * X ω` of `X : Ω → ℝ` under weights `p : Ω → ℝ`. -/
@[expose] def distExpect {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) : ℝ :=
  ∑ ω : Ω, p ω * X ω

/-- Definitional expansion of `PaperLib.ProbabilityTheory.distExpect`. -/
theorem distExpect_def {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (X : Ω → ℝ) :
    distExpect p X = ∑ ω : Ω, p ω * X ω := rfl

private lemma distProb_eq_distExpect_ite {Ω : Type*} [Fintype Ω] (p : Ω → ℝ) (E : Ω → Prop) :
    distProb p E = distExpect p (fun ω ↦ if E ω then 1 else 0) := by
  simp only [distProb_def, distExpect_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  split_ifs <;> ring

/-- Event probabilities under a `IsProbDist` are nonnegative. -/
theorem IsProbDist.distProb_nonneg {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (E : Ω → Prop) : 0 ≤ distProb p E := by
  classical
  rw [distProb_def]
  refine Finset.sum_nonneg fun ω _ ↦ ?_
  split_ifs
  · exact hp.nonneg ω
  · exact le_rfl

/-- Event probabilities under a `IsProbDist` are at most `1`. -/
theorem IsProbDist.distProb_le_one {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (E : Ω → Prop) : distProb p E ≤ 1 := by
  classical
  rw [distProb_def, ← hp.sum_eq_one]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  split_ifs
  · exact le_rfl
  · exact hp.nonneg ω

/-- Monotonicity of `distProb` with respect to event implication. -/
theorem IsProbDist.distProb_mono {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {E₁ E₂ : Ω → Prop} (h : ∀ ω, E₁ ω → E₂ ω) : distProb p E₁ ≤ distProb p E₂ := by
  classical
  rw [distProb_def, distProb_def]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h1 : E₁ ω
  · have h2 : E₂ ω := h ω h1
    simp [h1, h2]
  · by_cases h2 : E₂ ω <;> simp [h1, h2, hp.nonneg ω]

/-- Complementary event probability identity `distProb p (¬ E) = 1 - distProb p E`. -/
theorem IsProbDist.distProb_not {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (E : Ω → Prop) : distProb p (fun ω ↦ ¬ E ω) = 1 - distProb p E := by
  classical
  have hsum : distProb p (fun ω ↦ ¬ E ω) + distProb p E = ∑ ω : Ω, p ω := by
    rw [distProb_def, distProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hE : E ω <;> simp [hE]
  linarith [hp.sum_eq_one]

/-- Finite union bound for two events under `IsProbDist`. -/
theorem IsProbDist.distProb_or_le {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (E₁ E₂ : Ω → Prop) :
    distProb p (fun ω ↦ E₁ ω ∨ E₂ ω) ≤ distProb p E₁ + distProb p E₂ := by
  classical
  rw [distProb_def, distProb_def, distProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h1 : E₁ ω <;> by_cases h2 : E₂ ω <;> simp [h1, h2, hp.nonneg ω]

/-- Lower bound `distProb p E₁ + distProb p E₂ - 1 ≤ distProb p (E₁ ∧ E₂)` on event
intersection. -/
theorem IsProbDist.distProb_and_ge {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    (E₁ E₂ : Ω → Prop) :
    distProb p E₁ + distProb p E₂ - 1 ≤ distProb p (fun ω ↦ E₁ ω ∧ E₂ ω) := by
  classical
  have h1 : distProb p E₁ + distProb p E₂ =
      distProb p (fun ω ↦ E₁ ω ∨ E₂ ω) + distProb p (fun ω ↦ E₁ ω ∧ E₂ ω) := by
    simp only [distProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases ha : E₁ ω <;> by_cases hb : E₂ ω <;> simp [ha, hb]
  linarith [IsProbDist.distProb_le_one hp (fun ω ↦ E₁ ω ∨ E₂ ω)]

/-- **Markov's inequality** for nonnegative finite random variables under `IsProbDist`. -/
theorem IsProbDist.distProb_ge_le_div {Ω : Type*} [Fintype Ω] {p : Ω → ℝ} (hp : IsProbDist p)
    {X : Ω → ℝ} (hX : ∀ ω, 0 ≤ X ω) {a : ℝ} (ha : 0 < a) :
    distProb p (fun ω ↦ a ≤ X ω) ≤ distExpect p X / a := by
  classical
  rw [le_div_iff₀ ha, distProb_def, distExpect_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  by_cases h : a ≤ X ω
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left h (hp.nonneg ω)
  · simp only [h, ↓reduceIte, zero_mul]
    exact mul_nonneg (hp.nonneg ω) (hX ω)

/-- Factorization of product expectations over a coordinate subset `J : Finset ι` under
`piWeight w`. -/
theorem distExpect_prod_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι) (f : ι → S → ℝ) :
    distExpect (piWeight w) (fun ω ↦ ∏ i ∈ J, f i (ω i)) =
      ∏ i ∈ J, ∑ s : S, w i s * f i s := by
  let g : ι → S → ℝ := fun i s ↦ if i ∈ J then w i s * f i s else w i s
  have hpoint : ∀ ω : ι → S, piWeight w ω * (∏ i ∈ J, f i (ω i)) = ∏ i : ι, g i (ω i) := by
    intro ω
    have hsplit_w : (∏ i : ι, w i (ω i)) =
        (∏ i ∈ Finset.univ \ J, w i (ω i)) * (∏ i ∈ J, w i (ω i)) :=
      (Finset.prod_sdiff (Finset.subset_univ J)).symm
    have hsplit_g : (∏ i : ι, g i (ω i)) =
        (∏ i ∈ Finset.univ \ J, g i (ω i)) * (∏ i ∈ J, g i (ω i)) :=
      (Finset.prod_sdiff (Finset.subset_univ J)).symm
    have hgJ : (∏ i ∈ J, g i (ω i)) = (∏ i ∈ J, w i (ω i)) * (∏ i ∈ J, f i (ω i)) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i hi ↦ by simp [g, hi]
    have hgJc : (∏ i ∈ Finset.univ \ J, g i (ω i)) = ∏ i ∈ Finset.univ \ J, w i (ω i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
        simp [g, hni]
    rw [piWeight_def, hsplit_w, hsplit_g, hgJ, hgJc]
    ring
  rw [distExpect_def]
  simp_rw [hpoint]
  rw [← Fintype.prod_sum]
  have hsplit_sum : (∏ i : ι, ∑ s : S, g i s) =
      (∏ i ∈ Finset.univ \ J, ∑ s : S, g i s) * (∏ i ∈ J, ∑ s : S, g i s) :=
    (Finset.prod_sdiff (Finset.subset_univ J)).symm
  rw [hsplit_sum]
  have h1 : (∏ i ∈ J, ∑ s : S, g i s) = ∏ i ∈ J, ∑ s : S, w i s * f i s :=
    Finset.prod_congr rfl fun i hi ↦ Finset.sum_congr rfl fun s _ ↦ by simp [g, hi]
  have h2 : (∏ i ∈ Finset.univ \ J, ∑ s : S, g i s) = 1 := by
    apply Finset.prod_eq_one
    intro i hi
    have hni : i ∉ J := (Finset.mem_sdiff.mp hi).2
    have hsum_i : (∑ s : S, g i s) = ∑ s : S, w i s :=
      Finset.sum_congr rfl fun s _ ↦ by simp [g, hni]
    rw [hsum_i, (hw i).sum_eq_one]
  rw [h1, h2, one_mul]

/-- Single-coordinate marginal probability under `piWeight w`. -/
theorem distProb_coord_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (i : ι) (A : S → Prop) :
    distProb (piWeight w) (fun ω ↦ A (ω i)) = distProb (w i) A := by
  have h' : distExpect (piWeight w) (fun ω ↦ if A (ω i) then (1 : ℝ) else 0) =
      ∑ s : S, w i s * if A s then (1 : ℝ) else 0 := by
    simpa only [Finset.prod_singleton] using
      distExpect_prod_piWeight hw {i} (fun _ s ↦ if A s then (1 : ℝ) else 0)
  rw [distProb_eq_distExpect_ite, h', distProb_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  by_cases hAs : A s <;> simp [hAs]

/-- Single-coordinate independence of `A (ω i)` from any event `Q` invariant under updating
coordinate `i`. -/
theorem distProb_coord_and_inv_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ k, IsProbDist (w k)) (i : ι) (A : S → Prop)
    {Q : (ι → S) → Prop} (hinv : ∀ (ω : ι → S) (s : S), Q (Function.update ω i s) ↔ Q ω) :
    distProb (piWeight w) (fun ω ↦ A (ω i) ∧ Q ω) =
      distProb (w i) A * distProb (piWeight w) Q := by
  let e : (S × ({k : ι // k ≠ i} → S)) ≃ (ι → S) := (Equiv.piSplitAt i (fun _ ↦ S)).symm
  have hQ_indep : ∀ (r : {k : ι // k ≠ i} → S) (s₁ s₂ : S), Q (e (s₁, r)) ↔ Q (e (s₂, r)) := by
    intro r s₁ s₂
    have hupd : Function.update (e (s₂, r)) i s₁ = e (s₁, r) := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp [e]
      · simp [e, hki]
    simpa [hupd] using hinv (e (s₂, r)) s₁
  rcases isEmpty_or_nonempty S with hS | hS_ne
  · have : IsEmpty (ι → S) := ⟨fun ω ↦ hS.false (ω i)⟩
    simp [distProb_def]
  obtain ⟨s₀⟩ := hS_ne
  have hprod_split : ∀ (s : S) (r : {k : ι // k ≠ i} → S),
      piWeight w (e (s, r)) = w i s * ∏ k : {k : ι // k ≠ i}, w k.val (r k) := by
    intro s r
    rw [piWeight_def]
    have hsplit : (∏ k : ι, w k (e (s, r) k)) =
        w i (e (s, r) i) * ∏ k ∈ Finset.univ.erase i, w k (e (s, r) k) :=
      (Finset.mul_prod_erase Finset.univ (fun k ↦ w k (e (s, r) k)) (Finset.mem_univ i)).symm
    rw [hsplit]
    have hi_eq : e (s, r) i = s := by simp [e]
    rw [hi_eq]
    congr 1
    let emb : {k : ι // k ≠ i} ≃ {k : ι // k ∈ Finset.univ.erase i} :=
      { toFun := fun k ↦ ⟨k.val, Finset.mem_erase.mpr ⟨k.property, Finset.mem_univ k.val⟩⟩
        invFun := fun k ↦ ⟨k.val, (Finset.mem_erase.mp k.property).1⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Finset.prod_coe_sort (Finset.univ.erase i)]
    refine Fintype.prod_equiv emb.symm _ _ fun k ↦ ?_
    have hk_ne : k.val ≠ i := (Finset.mem_erase.mp k.property).1
    simp [e, emb, hk_ne]
  have hlhs : distProb (piWeight w) (fun ω ↦ A (ω i) ∧ Q ω) =
      distProb (w i) A * ∑ r : {k : ι // k ≠ i} → S,
        if Q (e (s₀, r)) then ∏ k : {k : ι // k ≠ i}, w k.val (r k) else 0 := by
    rw [distProb_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, distProb_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hi_eq : e (s, r) i = s := by simp [e]
    rw [hi_eq, hprod_split]
    have hQr := hQ_indep r s s₀
    by_cases hA : A s <;> by_cases hQ : Q (e (s₀, r)) <;> simp [hA, hQ, hQr]
  have hrhs : distProb (piWeight w) Q =
      ∑ r : {k : ι // k ≠ i} → S,
        if Q (e (s₀, r)) then ∏ k : {k : ι // k ≠ i}, w k.val (r k) else 0 := by
    rw [distProb_def, ← Equiv.sum_comp e, Fintype.sum_prod_type]
    calc (∑ s : S, ∑ r : {k : ι // k ≠ i} → S,
            if Q (e (s, r)) then piWeight w (e (s, r)) else 0)
        = ∑ s : S, w i s * ∑ r : {k : ι // k ≠ i} → S,
            if Q (e (s₀, r)) then ∏ k : {k : ι // k ≠ i}, w k.val (r k) else 0 := by
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hprod_split]
          have hQr := hQ_indep r s s₀
          by_cases hQ : Q (e (s₀, r)) <;> simp [hQ, hQr]
      _ = ∑ r : {k : ι // k ≠ i} → S,
            if Q (e (s₀, r)) then ∏ k : {k : ι // k ≠ i}, w k.val (r k) else 0 := by
          rw [← Finset.sum_mul, (hw i).sum_eq_one, one_mul]
  rw [hlhs, hrhs]

/-- Conditioned single-coordinate probability weight of `p : S → ℝ` given an event
`A : S → Prop`. -/
@[expose] noncomputable def condCoordWeight {S : Type*} [Fintype S] (p : S → ℝ) (A : S → Prop)
    (s : S) : ℝ :=
  if A s then p s / distProb p A else 0

/-- Definitional expansion of `PaperLib.ProbabilityTheory.condCoordWeight`. -/
theorem condCoordWeight_def {S : Type*} [Fintype S] (p : S → ℝ) (A : S → Prop) (s : S) :
    condCoordWeight p A s = if A s then p s / distProb p A else 0 := rfl

/-- Conditioning a `IsProbDist` on an event of positive probability produces a `IsProbDist`. -/
theorem isProbDist_condCoordWeight {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsProbDist p)
    {A : S → Prop} (hpos : 0 < distProb p A) : IsProbDist (condCoordWeight p A) := by
  rw [isProbDist_iff]
  refine ⟨fun s ↦ ?_, ?_⟩
  · rw [condCoordWeight_def]
    split_ifs
    · exact div_nonneg (hp.nonneg s) hpos.le
    · exact le_rfl
  · simp only [condCoordWeight_def]
    have hdiv : (∑ s : S, if A s then p s / distProb p A else 0) =
        (∑ s : S, if A s then p s else 0) / distProb p A := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      split_ifs <;> simp
    rw [hdiv, ← distProb_def, div_self hpos.ne']

/-- Product conditioning identity for expectations: conditioning each coordinate `i` on `A i`
rescales the restricted sum over `{ω | ∀ i, A i (ω i)}` by
`distProb (piWeight w) (fun ω ↦ ∀ i, A i (ω i))`. -/
theorem distExpect_condCoordWeight_mul {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) {A : ι → S → Prop}
    (hpos : ∀ i, 0 < distProb (w i) (A i)) (X : (ι → S) → ℝ) :
    distExpect (piWeight fun i ↦ condCoordWeight (w i) (A i)) X *
        distProb (piWeight w) (fun ω ↦ ∀ i, A i (ω i)) =
      ∑ ω : ι → S, if ∀ i, A i (ω i) then piWeight w ω * X ω else 0 := by
  have hprod_prob : distProb (piWeight w) (fun ω ↦ ∀ i, A i (ω i)) =
      ∏ i : ι, distProb (w i) (A i) := by
    let ind : ι → S → ℝ := fun i s ↦ if A i s then 1 else 0
    have h := distExpect_prod_piWeight hw Finset.univ ind
    have hpt : distProb (piWeight w) (fun ω ↦ ∀ i, A i (ω i)) =
        distExpect (piWeight w) (fun ω ↦ ∏ i : ι, ind i (ω i)) := by
      rw [distProb_def, distExpect_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hall : ∀ i, A i (ω i)
      · rw [ite_eq_left hall]
        have h1 : (∏ i : ι, ind i (ω i)) = 1 :=
          Finset.prod_eq_one fun i _ ↦ ite_eq_left (hall i)
        rw [h1, mul_one]
      · rw [ite_eq_right hall]
        push Not at hall
        obtain ⟨i₀, hi₀⟩ := hall
        have h0 : (∏ i : ι, ind i (ω i)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
        rw [h0, mul_zero]
    rw [hpt, h]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [distProb_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [ind]
    by_cases hAs : A i s <;> simp [hAs]
  rw [hprod_prob, distExpect_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hall : ∀ i, A i (ω i)
  · rw [ite_eq_left hall, piWeight_def, piWeight_def]
    have hpt : (∏ i : ι, condCoordWeight (w i) (A i) (ω i)) =
        (∏ i : ι, w i (ω i)) / (∏ i : ι, distProb (w i) (A i)) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [condCoordWeight_def]
      exact ite_eq_left (hall i)
    rw [hpt]
    have hden_ne : (∏ i : ι, distProb (w i) (A i)) ≠ 0 :=
      (Finset.prod_pos fun i _ ↦ hpos i).ne'
    field_simp [hden_ne]
  · rw [ite_eq_right hall]
    push Not at hall
    obtain ⟨i₀, hi₀⟩ := hall
    have hzero : piWeight (fun i ↦ condCoordWeight (w i) (A i)) ω = 0 := by
      rw [piWeight_def]
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      rw [condCoordWeight_def]
      exact ite_eq_right hi₀
    simp [hzero]

/-- Product conditioning identity for event probabilities. -/
theorem distProb_condCoordWeight_mul {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) {A : ι → S → Prop}
    (hpos : ∀ i, 0 < distProb (w i) (A i)) (E : (ι → S) → Prop) :
    distProb (piWeight fun i ↦ condCoordWeight (w i) (A i)) E *
        distProb (piWeight w) (fun ω ↦ ∀ i, A i (ω i)) =
      distProb (piWeight w) (fun ω ↦ (∀ i, A i (ω i)) ∧ E ω) := by
  rw [distProb_eq_distExpect_ite, distExpect_condCoordWeight_mul hw hpos, distProb_def]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  by_cases hall : ∀ i, A i (ω i) <;> by_cases hE : E ω <;> simp [hall, hE]

end ProductDist

/-! ### 2. Independent Disjunction and Multiplicative Chernoff Bounds -/

section DisjunctionAndChernoff

attribute [local instance 10] Classical.propDecidable

private lemma one_sub_pow_ge_and_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ m : ℕ, 1 - (m : ℝ) * p ≤ (1 - p) ^ m ∧
      (1 - p) ^ m ≤ 1 - (m : ℝ) * p + ((m : ℝ) * ((m : ℝ) - 1) / 2) * p ^ 2
  | 0 => by simp
  | m + 1 => by
    obtain ⟨ih_ge, ih_le⟩ := one_sub_pow_ge_and_le hp0 hp1 m
    have h1mp : 0 ≤ 1 - p := by linarith
    refine ⟨?_, ?_⟩
    · calc 1 - ((m + 1 : ℕ) : ℝ) * p
          = (1 - (m : ℝ) * p) * (1 - p) - (m : ℝ) * p ^ 2 := by push_cast; ring
        _ ≤ (1 - (m : ℝ) * p) * (1 - p) := by
          have : 0 ≤ (m : ℝ) * p ^ 2 := by positivity
          linarith
        _ ≤ (1 - p) ^ m * (1 - p) := mul_le_mul_of_nonneg_right ih_ge h1mp
        _ = (1 - p) ^ (m + 1) := (pow_succ (1 - p) m).symm
    · have hstep1 : -p * (1 - p) ^ m ≤ -p * (1 - (m : ℝ) * p) := by nlinarith
      calc (1 - p) ^ (m + 1)
          = (1 - p) ^ m + (-p * (1 - p) ^ m) := by rw [pow_succ]; ring
        _ ≤ (1 - (m : ℝ) * p + ((m : ℝ) * ((m : ℝ) - 1) / 2) * p ^ 2) +
              (-p * (1 - (m : ℝ) * p)) := add_le_add ih_le hstep1
        _ = 1 - ((m + 1 : ℕ) : ℝ) * p +
              ((((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) - 1) / 2) * p ^ 2) := by
          push_cast
          ring

private lemma prod_le_prod_real {α : Type*} (s : Finset α) {f g : α → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a t)
    have hga : 0 ≤ g a := hfa.trans (hfg a (Finset.mem_insert_self a t))
    have hprod_t : 0 ≤ ∏ i ∈ t, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi))) hprod_t hga

/-- **Independent disjunction lower bound**: for a finite coordinate subset `J : Finset ι` and
coordinate events `A i : S → Prop` each holding with probability at least `p`, where `0 ≤ p` and
`p * #J ≤ 1`, the probability under `piWeight w` that at least one `i ∈ J` satisfies `A i (ω i)`
is at least `p * #J / 2`. -/
theorem IsProbDist.le_distProb_exists_mem_of_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι) (A : ι → S → Prop)
    {p : ℝ} (hp0 : 0 ≤ p) (hpm : p * (#J : ℝ) ≤ 1)
    (hA : ∀ i ∈ J, p ≤ distProb (w i) (A i)) :
    p * (#J : ℝ) / 2 ≤ distProb (piWeight w) (fun ω ↦ ∃ i ∈ J, A i (ω i)) := by
  by_cases hJ : J = ∅
  · subst hJ
    simp only [Finset.card_empty, Nat.cast_zero, mul_zero, zero_div]
    exact IsProbDist.distProb_nonneg (isProbDist_piWeight hw) _
  have hJ_pos : 1 ≤ #J := Finset.card_pos.mpr (Finset.ne_empty_iff_nonempty.mp hJ)
  have hJ_real : (1 : ℝ) ≤ (#J : ℝ) := by exact_mod_cast hJ_pos
  have hp1 : p ≤ 1 := by nlinarith
  have hcompl : distProb (piWeight w) (fun ω ↦ ∃ i ∈ J, A i (ω i)) =
      1 - distProb (piWeight w) (fun ω ↦ ∀ i ∈ J, ¬ A i (ω i)) := by
    have hnot := IsProbDist.distProb_not (isProbDist_piWeight hw) (fun ω ↦ ∀ i ∈ J, ¬ A i (ω i))
    have heq : distProb (piWeight w) (fun ω ↦ ¬ ∀ i ∈ J, ¬ A i (ω i)) =
        distProb (piWeight w) (fun ω ↦ ∃ i ∈ J, A i (ω i)) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hex : ∃ i ∈ J, A i (ω i)
      · have hnotall : ¬ ∀ i ∈ J, ¬ A i (ω i) := by
          obtain ⟨i₀, hi₀, hAi₀⟩ := hex
          exact fun hall ↦ hall i₀ hi₀ hAi₀
        rw [ite_eq_left hnotall, ite_eq_left hex]
      · have hall : ¬ ¬ ∀ i ∈ J, ¬ A i (ω i) :=
          not_not.mpr fun i hi hAi ↦ hex ⟨i, hi, hAi⟩
        rw [ite_eq_right hall, ite_eq_right hex]
    linarith
  have hall : distProb (piWeight w) (fun ω ↦ ∀ i ∈ J, ¬ A i (ω i)) =
      ∏ i ∈ J, (1 - distProb (w i) (A i)) := by
    let ind : ι → S → ℝ := fun i s ↦ if ¬ A i s then 1 else 0
    have hprod_ind : distProb (piWeight w) (fun ω ↦ ∀ i ∈ J, ¬ A i (ω i)) =
        distExpect (piWeight w) (fun ω ↦ ∏ i ∈ J, ind i (ω i)) := by
      rw [distProb_def, distExpect_def]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases h : ∀ i ∈ J, ¬ A i (ω i)
      · rw [ite_eq_left h]
        have h1 : (∏ i ∈ J, ind i (ω i)) = 1 :=
          Finset.prod_eq_one fun i hi ↦ ite_eq_left (h i hi)
        rw [h1, mul_one]
      · rw [ite_eq_right h]
        push Not at h
        obtain ⟨i₀, hi₀, hAi₀⟩ := h
        have h0 : (∏ i ∈ J, ind i (ω i)) = 0 :=
          Finset.prod_eq_zero hi₀ (ite_eq_right (not_not.mpr hAi₀))
        rw [h0, mul_zero]
    rw [hprod_ind, distExpect_prod_piWeight hw J ind]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hnot_i := IsProbDist.distProb_not (hw i) (A i)
    rw [← hnot_i, distProb_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    dsimp [ind]
    by_cases hAs : A i s <;> simp [hAs]
  have hprod_le : (∏ i ∈ J, (1 - distProb (w i) (A i))) ≤ (1 - p) ^ #J := by
    rw [← Finset.prod_const]
    exact prod_le_prod_real J
      (fun i _ ↦ by linarith [IsProbDist.distProb_le_one (hw i) (A i)])
      (fun i hi ↦ by linarith [hA i hi])
  have hquad := (one_sub_pow_ge_and_le hp0 hp1 #J).2
  have hsq : (((#J : ℝ) * ((#J : ℝ) - 1) / 2) * p ^ 2) ≤ p * (#J : ℝ) / 2 := by
    have hpJ_nn : 0 ≤ p * (#J : ℝ) := mul_nonneg hp0 (Nat.cast_nonneg _)
    have h2 : (#J : ℝ) * ((#J : ℝ) - 1) * p ^ 2 ≤ (p * (#J : ℝ)) ^ 2 := by nlinarith
    have h3 : (p * (#J : ℝ)) ^ 2 ≤ p * (#J : ℝ) := by nlinarith
    linarith
  linarith

private lemma mgf_sum_indicator_le {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι) (A : ι → S → Prop) (t : ℝ) :
    distExpect (piWeight w)
        (fun ω ↦ Real.exp (t * ∑ i ∈ J, if A i (ω i) then 1 else 0)) ≤
      Real.exp ((∑ i ∈ J, distProb (w i) (A i)) * (Real.exp t - 1)) := by
  let f : ι → S → ℝ := fun i s ↦ Real.exp (t * if A i s then 1 else 0)
  have hexp_prod : ∀ ω : ι → S,
      Real.exp (t * ∑ i ∈ J, if A i (ω i) then 1 else 0) =
        ∏ i ∈ J, f i (ω i) := by
    intro ω
    rw [Finset.mul_sum, Real.exp_sum]
  simp_rw [hexp_prod]
  rw [distExpect_prod_piWeight hw J f, Finset.sum_mul, Real.exp_sum]
  refine prod_le_prod_real J (fun i _ ↦ ?_) (fun i _ ↦ ?_)
  · refine Finset.sum_nonneg fun s _ ↦ mul_nonneg ((hw i).nonneg s) (Real.exp_pos _).le
  · have hterm : (∑ s : S, w i s * f i s) =
        1 + distProb (w i) (A i) * (Real.exp t - 1) := by
      have h1 := (hw i).sum_eq_one
      rw [distProb_def]
      have hsplit : (∑ s : S, w i s * f i s) =
          (∑ s : S, w i s) + (∑ s : S, if A i s then w i s else 0) * (Real.exp t - 1) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        dsimp [f]
        by_cases hAs : A i s
        · simp [hAs]; ring
        · simp [hAs]
      linarith
    rw [hterm]
    linarith [Real.add_one_le_exp (distProb (w i) (A i) * (Real.exp t - 1))]

private lemma distExpect_sum_indicator {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι) (A : ι → S → Prop) :
    distExpect (piWeight w) (fun ω ↦ ∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0) =
      ∑ i ∈ J, distProb (w i) (A i) := by
  simp only [distExpect_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcoord := distProb_coord_piWeight hw i (A i)
  rw [distProb_eq_distExpect_ite, distExpect_def] at hcoord
  exact hcoord

private lemma one_sub_mul_log_one_sub_add_ge_sq_div_two {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    δ ^ 2 / 2 ≤ (1 - δ) * Real.log (1 - δ) + δ := by
  rcases eq_or_lt_of_le hδ0 with rfl | _
  · simp
  let f : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) + x - x ^ 2 / 2
  have hderiv : ∀ x : ℝ, x < 1 → HasDerivAt f (-Real.log (1 - x) - x) x := by
    intro x hx
    have hne : 1 - x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 : ℝ)).congr_deriv (by ring)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 - u)) ((1 - x)⁻¹ * (-1)) x :=
      (Real.hasDerivAt_log hne).comp x h1
    have hmul : HasDerivAt (fun u : ℝ ↦ (1 - u) * Real.log (1 - u))
        (-Real.log (1 - x) - 1) x :=
      (h1.fun_mul hlog).congr_deriv (by field_simp [hne]; ring)
    have hx2 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) x x :=
      ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
    exact ((hmul.fun_add (hasDerivAt_id x)).fun_sub hx2).congr_deriv (by ring)
  have hm : MonotoneOn f (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
    · refine (((continuousOn_const.sub continuousOn_id).mul ?_).add continuousOn_id).sub
        (by fun_prop)
      exact ContinuousOn.log (continuousOn_const.sub continuousOn_id)
        fun x hx ↦ by linarith [hx.2]
    · intro x hx
      have hlt : x < 1 := by linarith [(interior_subset hx).2]
      exact (hderiv x hlt).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hderiv x (by linarith [hx'.2])).deriv]
      have hlog := Real.log_le_sub_one_of_pos (by linarith [hx'.2] : 0 < 1 - x)
      linarith
  have hle := hm ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp only [f] at hle
  simp only [sub_zero, Real.log_one, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

private lemma one_add_mul_log_one_add_sub_ge {δ : ℝ} (hδ0 : 0 ≤ δ) :
    δ ^ 2 / (2 + δ) ≤ (1 + δ) * Real.log (1 + δ) - δ := by
  rcases eq_or_lt_of_le hδ0 with rfl | _
  · simp
  let g₁ : ℝ → ℝ := fun x ↦ Real.log (1 + x) - (4 * x + x ^ 2) / (2 + x) ^ 2
  have hg₁_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g₁ (1 / (1 + x) - 8 / (2 + x) ^ 3) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have h2x : 2 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + x)) x :=
      ((Real.hasDerivAt_log h1x).comp x h1).congr_deriv (by ring)
    have hnum : HasDerivAt (fun u : ℝ ↦ 4 * u + u ^ 2) (4 + 2 * x) x :=
      (((hasDerivAt_id x).const_mul 4).fun_add (hasDerivAt_pow 2 x)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 + u) 1 x := (hasDerivAt_id x).const_add (2 : ℝ)
    have hden : HasDerivAt (fun u : ℝ ↦ (2 + u) ^ 2) (2 * (2 + x)) x :=
      ((hasDerivAt_pow 2 (2 + x)).comp x h2).congr_deriv (by ring)
    have hrat : HasDerivAt (fun u : ℝ ↦ (4 * u + u ^ 2) / (2 + u) ^ 2)
        (8 / (2 + x) ^ 3) x :=
      (hnum.fun_div hden (pow_ne_zero 2 h2x)).congr_deriv (by field_simp [h2x]; ring)
    exact hlog.fun_sub hrat
  have hg₁_nonneg : ∀ x : ℝ, 0 ≤ x → 0 ≤ g₁ x := by
    intro x hx
    have hm₁ : MonotoneOn g₁ (Set.Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · refine ContinuousOn.sub ?_ ?_
        · exact ContinuousOn.log (continuousOn_const.add continuousOn_id)
            fun u hu ↦ by linarith [hu.1]
        · exact ContinuousOn.div (by fun_prop) (by fun_prop)
            fun u hu ↦ pow_ne_zero 2 (by linarith [hu.1])
      · intro u hu
        exact (hg₁_deriv u (interior_subset hu).1).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hg₁_deriv u hu'.1).deriv]
        have h1u : 1 + u ≠ 0 := by linarith [hu'.1]
        have h2u : 2 + u ≠ 0 := by linarith [hu'.1]
        have hcalc : 1 / (1 + u) - 8 / (2 + u) ^ 3 =
            u * (4 + 6 * u + u ^ 2) / ((1 + u) * (2 + u) ^ 3) := by
          field_simp [h1u, h2u]
          ring
        rw [hcalc]
        have hu_nn : 0 ≤ u := hu'.1
        positivity
    have hle := hm₁ ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    dsimp only [g₁] at hle
    simp only [add_zero, Real.log_one, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, sub_self] at hle
    exact hle
  let g : ℝ → ℝ := fun x ↦ (1 + x) * Real.log (1 + x) - x - x ^ 2 / (2 + x)
  have hg_deriv : ∀ x : ℝ, 0 ≤ x → HasDerivAt g (g₁ x) x := by
    intro x hx
    have h1x : 1 + x ≠ 0 := by linarith
    have h2x : 2 + x ≠ 0 := by linarith
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 + u) 1 x := (hasDerivAt_id x).const_add (1 : ℝ)
    have hlog : HasDerivAt (fun u : ℝ ↦ Real.log (1 + u)) (1 / (1 + x)) x :=
      ((Real.hasDerivAt_log h1x).comp x h1).congr_deriv (by ring)
    have hmul : HasDerivAt (fun u : ℝ ↦ (1 + u) * Real.log (1 + u))
        (Real.log (1 + x) + 1) x :=
      (h1.fun_mul hlog).congr_deriv (by field_simp [h1x])
    have h2 : HasDerivAt (fun u : ℝ ↦ 2 + u) 1 x := (hasDerivAt_id x).const_add (2 : ℝ)
    have hrat : HasDerivAt (fun u : ℝ ↦ u ^ 2 / (2 + u))
        ((4 * x + x ^ 2) / (2 + x) ^ 2) x :=
      ((hasDerivAt_pow 2 x).fun_div h2 h2x).congr_deriv (by field_simp [h2x]; ring)
    exact ((hmul.fun_sub (hasDerivAt_id x)).fun_sub hrat).congr_deriv (by dsimp only [g₁]; ring)
  have hm : MonotoneOn g (Set.Icc 0 δ) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 δ)
    · refine ContinuousOn.sub (ContinuousOn.sub ?_ continuousOn_id) ?_
      · exact (continuousOn_const.add continuousOn_id).mul
          (ContinuousOn.log (continuousOn_const.add continuousOn_id)
            fun u hu ↦ by linarith [hu.1])
      · exact ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu ↦ by linarith [hu.1]
    · intro x hx
      exact (hg_deriv x (interior_subset hx).1).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hg_deriv x hx'.1).deriv]
      exact hg₁_nonneg x hx'.1
  have hle := hm ⟨le_rfl, hδ0⟩ ⟨hδ0, le_rfl⟩ hδ0
  dsimp only [g] at hle
  simp only [add_zero, Real.log_one, mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, zero_div] at hle
  linarith

/-- **Lower-tail Chernoff rate bound**: for independent `[0, 1]` indicator events `A i` (`i ∈ J`)
under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)` and `0 ≤ δ < 1`,
`Pr[X ≤ (1 - δ) * μ] ≤ exp(-μ * ((1 - δ) * log (1 - δ) + δ))`. -/
theorem IsProbDist.distProb_sum_le_one_sub_mul_of_piWeight_rate {ι S : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι)
    (A : ι → S → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    distProb (piWeight w)
        (fun ω ↦ (∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0) ≤
          (1 - δ) * ∑ i ∈ J, distProb (w i) (A i)) ≤
      Real.exp (-(∑ i ∈ J, distProb (w i) (A i)) * ((1 - δ) * Real.log (1 - δ) + δ)) := by
  let μ : ℝ := ∑ i ∈ J, distProb (w i) (A i)
  let X : (ι → S) → ℝ := fun ω ↦ ∑ i ∈ J, if A i (ω i) then 1 else 0
  rcases eq_or_lt_of_le hδ0 with rfl | _
  · simp only [sub_zero, Real.log_one, mul_zero, add_zero, Real.exp_zero]
    exact IsProbDist.distProb_le_one (isProbDist_piWeight hw) _
  have h1mδ_pos : 0 < 1 - δ := by linarith
  have h1mδ_lt1 : 1 - δ < 1 := by linarith
  let t : ℝ := Real.log (1 - δ)
  have ht_neg : t < 0 := Real.log_neg h1mδ_pos h1mδ_lt1
  have hmono : distProb (piWeight w) (fun ω ↦ X ω ≤ (1 - δ) * μ) ≤
      distProb (piWeight w)
        (fun ω ↦ Real.exp (t * ((1 - δ) * μ)) ≤ Real.exp (t * X ω)) := by
    refine IsProbDist.distProb_mono (isProbDist_piWeight hw) fun ω hle ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle ht_neg.le)
  have hmarkov := IsProbDist.distProb_ge_le_div (isProbDist_piWeight hw)
    (X := fun ω ↦ Real.exp (t * X ω)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos (t * ((1 - δ) * μ)))
  have hmgf := mgf_sum_indicator_le hw J A t
  have hexp_t : Real.exp t = 1 - δ := Real.exp_log h1mδ_pos
  rw [hexp_t] at hmgf
  calc distProb (piWeight w) (fun ω ↦ X ω ≤ (1 - δ) * μ)
      ≤ distExpect (piWeight w) (fun ω ↦ Real.exp (t * X ω)) /
          Real.exp (t * ((1 - δ) * μ)) := hmono.trans hmarkov
    _ ≤ Real.exp (μ * (1 - δ - 1)) / Real.exp (t * ((1 - δ) * μ)) :=
      div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (-μ * ((1 - δ) * Real.log (1 - δ) + δ)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp only [t]
      ring

/-- **Lower-tail quadratic Chernoff bound**: for independent `[0, 1]` indicator events `A i`
(`i ∈ J`) under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)` and `0 ≤ δ ≤ 1`,
`Pr[X ≤ (1 - δ) * μ] ≤ exp(-μ * δ ^ 2 / 2)`. -/
theorem IsProbDist.distProb_sum_le_one_sub_mul_of_piWeight {ι S : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι)
    (A : ι → S → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    distProb (piWeight w)
        (fun ω ↦ (∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0) ≤
          (1 - δ) * ∑ i ∈ J, distProb (w i) (A i)) ≤
      Real.exp (-(∑ i ∈ J, distProb (w i) (A i)) * δ ^ 2 / 2) := by
  let μ : ℝ := ∑ i ∈ J, distProb (w i) (A i)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ IsProbDist.distProb_nonneg (hw i) (A i)
  let X : (ι → S) → ℝ := fun ω ↦ ∑ i ∈ J, if A i (ω i) then 1 else 0
  rcases eq_or_lt_of_le hδ1 with rfl | hδ_lt1
  · have hmono : distProb (piWeight w) (fun ω ↦ X ω ≤ (1 - 1) * μ) ≤
        distProb (piWeight w) (fun ω ↦ (1 : ℝ) ≤ Real.exp ((-1 : ℝ) * X ω)) := by
      refine IsProbDist.distProb_mono (isProbDist_piWeight hw) fun ω hle ↦ ?_
      have hle0 : X ω ≤ 0 := by linarith
      have hneg : 0 ≤ (-1 : ℝ) * X ω := by linarith
      simpa using Real.exp_le_exp.mpr hneg
    have hmarkov := IsProbDist.distProb_ge_le_div (isProbDist_piWeight hw)
      (X := fun ω ↦ Real.exp ((-1 : ℝ) * X ω)) (fun _ ↦ (Real.exp_pos _).le) one_pos
    have hmgf := mgf_sum_indicator_le hw J A (-1 : ℝ)
    have hexp_m1 : Real.exp (-1 : ℝ) - 1 ≤ -(1 / 2 : ℝ) := by
      have hgt2 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have hprod : Real.exp (-1 : ℝ) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]
        norm_num
      have hlt_half : Real.exp (-1 : ℝ) < 1 / 2 := by nlinarith [Real.exp_pos (-1 : ℝ)]
      linarith
    have hmgf_bound : Real.exp (μ * (Real.exp (-1 : ℝ) - 1)) ≤ Real.exp (-μ * 1 ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    calc distProb (piWeight w) (fun ω ↦ X ω ≤ (1 - 1) * μ)
        ≤ distExpect (piWeight w) (fun ω ↦ Real.exp ((-1 : ℝ) * X ω)) / 1 := hmono.trans hmarkov
      _ = distExpect (piWeight w) (fun ω ↦ Real.exp ((-1 : ℝ) * X ω)) := div_one _
      _ ≤ Real.exp (-μ * 1 ^ 2 / 2) := hmgf.trans hmgf_bound
  · have hrate := IsProbDist.distProb_sum_le_one_sub_mul_of_piWeight_rate hw J A hδ0 hδ_lt1
    have hineq := one_sub_mul_log_one_sub_add_ge_sq_div_two hδ0 hδ_lt1
    have hexp_le : Real.exp (-μ * ((1 - δ) * Real.log (1 - δ) + δ)) ≤
        Real.exp (-μ * δ ^ 2 / 2) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    exact hrate.trans hexp_le

/-- **Lower-tail Chernoff bound at half the expectation**: for independent `[0, 1]` indicator events
`A i` (`i ∈ J`) under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)`,
`Pr[X ≤ μ / 2] ≤ exp(-μ / 8)`. -/
theorem IsProbDist.distProb_sum_le_half_of_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι)
    (A : ι → S → Prop) :
    distProb (piWeight w)
        (fun ω ↦ (∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0) ≤
          (∑ i ∈ J, distProb (w i) (A i)) / 2) ≤
      Real.exp (-(∑ i ∈ J, distProb (w i) (A i)) / 8) := by
  have h := IsProbDist.distProb_sum_le_one_sub_mul_of_piWeight hw J A (δ := 1 / 2)
    (by norm_num) (by norm_num)
  have hlhs : (1 - (1 / 2 : ℝ)) * ∑ i ∈ J, distProb (w i) (A i) =
      (∑ i ∈ J, distProb (w i) (A i)) / 2 := by ring
  have hrhs : -(∑ i ∈ J, distProb (w i) (A i)) * (1 / 2 : ℝ) ^ 2 / 2 =
      -(∑ i ∈ J, distProb (w i) (A i)) / 8 := by ring
  simpa only [hlhs, hrhs] using h

/-- **Upper-tail Chernoff rate bound**: for independent `[0, 1]` indicator events `A i` (`i ∈ J`)
under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)` and `0 ≤ δ`,
`Pr[(1 + δ) * μ ≤ X] ≤ exp(-μ * ((1 + δ) * log (1 + δ) - δ))`. -/
theorem IsProbDist.distProb_one_add_mul_le_sum_of_piWeight_rate {ι S : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι)
    (A : ι → S → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    distProb (piWeight w)
        (fun ω ↦ (1 + δ) * (∑ i ∈ J, distProb (w i) (A i)) ≤
          (∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0)) ≤
      Real.exp (-(∑ i ∈ J, distProb (w i) (A i)) * ((1 + δ) * Real.log (1 + δ) - δ)) := by
  let μ : ℝ := ∑ i ∈ J, distProb (w i) (A i)
  let X : (ι → S) → ℝ := fun ω ↦ ∑ i ∈ J, if A i (ω i) then 1 else 0
  have h1pδ_pos : 0 < 1 + δ := by linarith
  let t : ℝ := Real.log (1 + δ)
  have ht_nonneg : 0 ≤ t := Real.log_nonneg (by linarith)
  have hmono : distProb (piWeight w) (fun ω ↦ (1 + δ) * μ ≤ X ω) ≤
      distProb (piWeight w)
        (fun ω ↦ Real.exp (t * ((1 + δ) * μ)) ≤ Real.exp (t * X ω)) := by
    refine IsProbDist.distProb_mono (isProbDist_piWeight hw) fun ω hle ↦ ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hle ht_nonneg)
  have hmarkov := IsProbDist.distProb_ge_le_div (isProbDist_piWeight hw)
    (X := fun ω ↦ Real.exp (t * X ω)) (fun _ ↦ (Real.exp_pos _).le)
    (Real.exp_pos (t * ((1 + δ) * μ)))
  have hmgf := mgf_sum_indicator_le hw J A t
  have hexp_t : Real.exp t = 1 + δ := Real.exp_log h1pδ_pos
  rw [hexp_t] at hmgf
  calc distProb (piWeight w) (fun ω ↦ (1 + δ) * μ ≤ X ω)
      ≤ distExpect (piWeight w) (fun ω ↦ Real.exp (t * X ω)) /
          Real.exp (t * ((1 + δ) * μ)) := hmono.trans hmarkov
    _ ≤ Real.exp (μ * (1 + δ - 1)) / Real.exp (t * ((1 + δ) * μ)) :=
      div_le_div_of_nonneg_right hmgf (Real.exp_pos _).le
    _ = Real.exp (-μ * ((1 + δ) * Real.log (1 + δ) - δ)) := by
      rw [← Real.exp_sub]
      congr 1
      dsimp only [t]
      ring

/-- **Upper-tail quadratic Chernoff bound**: for independent `[0, 1]` indicator events `A i`
(`i ∈ J`) under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)` and `0 ≤ δ`,
`Pr[(1 + δ) * μ ≤ X] ≤ exp(-μ * δ ^ 2 / (2 + δ))`. -/
theorem IsProbDist.distProb_one_add_mul_le_sum_of_piWeight {ι S : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι)
    (A : ι → S → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ) :
    distProb (piWeight w)
        (fun ω ↦ (1 + δ) * (∑ i ∈ J, distProb (w i) (A i)) ≤
          (∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0)) ≤
      Real.exp (-(∑ i ∈ J, distProb (w i) (A i)) * δ ^ 2 / (2 + δ)) := by
  let μ : ℝ := ∑ i ∈ J, distProb (w i) (A i)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ IsProbDist.distProb_nonneg (hw i) (A i)
  have hrate := IsProbDist.distProb_one_add_mul_le_sum_of_piWeight_rate hw J A hδ0
  have hineq := one_add_mul_log_one_add_sub_ge hδ0
  have hexp_le : Real.exp (-μ * ((1 + δ) * Real.log (1 + δ) - δ)) ≤
      Real.exp (-μ * δ ^ 2 / (2 + δ)) := by
    apply Real.exp_le_exp.mpr
    have hmul := mul_le_mul_of_nonneg_left hineq hμ_nonneg
    rw [show -μ * ((1 + δ) * Real.log (1 + δ) - δ) =
        -(μ * ((1 + δ) * Real.log (1 + δ) - δ)) by ring,
      show -μ * δ ^ 2 / (2 + δ) = -(μ * (δ ^ 2 / (2 + δ))) by ring, neg_le_neg_iff]
    exact hmul
  exact hrate.trans hexp_le

/-- **Small-deviation upper-tail Chernoff bound**: for independent `[0, 1]` indicator events
`A i` (`i ∈ J`) under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)` and
`0 ≤ δ ≤ 1`, `Pr[(1 + δ) * μ ≤ X] ≤ exp(-μ * δ ^ 2 / 3)`. -/
theorem IsProbDist.distProb_one_add_mul_le_sum_of_piWeight_div_three {ι S : Type*} [Fintype ι]
    [DecidableEq ι] [Fintype S] {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι)
    (A : ι → S → Prop) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    distProb (piWeight w)
        (fun ω ↦ (1 + δ) * (∑ i ∈ J, distProb (w i) (A i)) ≤
          (∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0)) ≤
      Real.exp (-(∑ i ∈ J, distProb (w i) (A i)) * δ ^ 2 / 3) := by
  let μ : ℝ := ∑ i ∈ J, distProb (w i) (A i)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ IsProbDist.distProb_nonneg (hw i) (A i)
  have hquad := IsProbDist.distProb_one_add_mul_le_sum_of_piWeight hw J A hδ0
  have hexp_le : Real.exp (-μ * δ ^ 2 / (2 + δ)) ≤ Real.exp (-μ * δ ^ 2 / 3) := by
    apply Real.exp_le_exp.mpr
    have hnum_nn : 0 ≤ μ * δ ^ 2 := by positivity
    have h2pd_pos : 0 < 2 + δ := by linarith
    have h2pd_le3 : 2 + δ ≤ 3 := by linarith
    have hdiv : μ * δ ^ 2 / 3 ≤ μ * δ ^ 2 / (2 + δ) :=
      div_le_div_of_nonneg_left hnum_nn h2pd_pos h2pd_le3
    rw [show -μ * δ ^ 2 / (2 + δ) = -(μ * δ ^ 2 / (2 + δ)) by ring,
      show -μ * δ ^ 2 / 3 = -(μ * δ ^ 2 / 3) by ring, neg_le_neg_iff]
    exact hdiv
  exact hquad.trans hexp_le

/-- **Upper-tail Chernoff bound for large deviations**: for independent `[0, 1]` indicator events
`A i` (`i ∈ J`) under `piWeight w` with total mean `μ = ∑ i ∈ J, distProb (w i) (A i)` and
threshold `τ ≥ 2 * μ`, `Pr[τ ≤ X] ≤ exp(-τ / 6)`. -/
theorem IsProbDist.distProb_le_sum_of_piWeight {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S]
    {w : ι → S → ℝ} (hw : ∀ i, IsProbDist (w i)) (J : Finset ι) (A : ι → S → Prop)
    {τ : ℝ} (hτ : 2 * (∑ i ∈ J, distProb (w i) (A i)) ≤ τ) :
    distProb (piWeight w)
        (fun ω ↦ τ ≤ ∑ i ∈ J, if A i (ω i) then (1 : ℝ) else 0) ≤
      Real.exp (-τ / 6) := by
  let μ : ℝ := ∑ i ∈ J, distProb (w i) (A i)
  have hμ_nonneg : 0 ≤ μ := Finset.sum_nonneg fun i _ ↦ IsProbDist.distProb_nonneg (hw i) (A i)
  let X : (ι → S) → ℝ := fun ω ↦ ∑ i ∈ J, if A i (ω i) then 1 else 0
  rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
  · have hτ_nonneg : 0 ≤ τ := by linarith
    rcases eq_or_lt_of_le hτ_nonneg with rfl | hτ_pos
    · simpa only [neg_zero, zero_div, Real.exp_zero] using
        IsProbDist.distProb_le_one (isProbDist_piWeight hw) (fun ω ↦ 0 ≤ X ω)
    · have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦
        Finset.sum_nonneg fun i _ ↦ by split_ifs <;> norm_num
      have hmarkov := IsProbDist.distProb_ge_le_div (isProbDist_piWeight hw) hX_nn hτ_pos
      have hexp_eq : distExpect (piWeight w) X = 0 := by
        simpa only [X, μ, ← hμ0] using distExpect_sum_indicator hw J A
      rw [hexp_eq, zero_div] at hmarkov
      exact hmarkov.trans (Real.exp_pos _).le
  · let δ : ℝ := τ / μ - 1
    have hδ_ge1 : 1 ≤ δ := by
      dsimp only [δ]
      rw [le_sub_iff_add_le, le_div_iff₀ hμ_pos]
      linarith
    have hδ0 : 0 ≤ δ := by linarith
    have hquad := IsProbDist.distProb_one_add_mul_le_sum_of_piWeight hw J A hδ0
    have hmul_eq : (1 + δ) * μ = τ := by
      dsimp only [δ]
      field_simp [hμ_pos.ne']
      ring
    have hexp_le : Real.exp (-μ * δ ^ 2 / (2 + δ)) ≤ Real.exp (-τ / 6) := by
      apply Real.exp_le_exp.mpr
      have hdiff : 0 ≤ δ ^ 2 / (2 + δ) - (1 + δ) / 6 := by
        have h2pd_pos : 0 < 2 + δ := by linarith
        have hcalc : δ ^ 2 / (2 + δ) - (1 + δ) / 6 =
            (5 * δ + 2) * (δ - 1) / (6 * (2 + δ)) := by
          field_simp [h2pd_pos.ne']
          ring
        rw [hcalc]
        have hdm1 : 0 ≤ δ - 1 := by linarith
        positivity
      have hmul := mul_le_mul_of_nonneg_left hdiff hμ_pos.le
      have hrw : μ * ((1 + δ) / 6) = τ / 6 := by
        rw [← hmul_eq]
        ring
      have hsub : μ * (δ ^ 2 / (2 + δ) - (1 + δ) / 6) =
          μ * δ ^ 2 / (2 + δ) - μ * ((1 + δ) / 6) := by ring
      rw [hsub, hrw] at hmul
      rw [show -μ * δ ^ 2 / (2 + δ) = -(μ * δ ^ 2 / (2 + δ)) by ring,
        show -τ / 6 = -(τ / 6) by ring]
      linarith
    rw [hmul_eq] at hquad
    exact hquad.trans hexp_le

end DisjunctionAndChernoff

/-! ### 3. Truncated Geometric Distributions and Nested Random Subset Chains -/

section NestedChains

attribute [local instance 10] Classical.propDecidable

/-- Truncated geometric stopping-level weight on `Fin (T + 2)` with initial retention `q` and
step retention `p`: state `0` has weight `1 - q`, state `r` (`1 ≤ r ≤ T`) has weight
`q * p ^ (r - 1) * (1 - p)`, and state `T + 1` has weight `q * p ^ T`. Under the nested event
correspondence `m < r.1` (`0 ≤ m ≤ T`), an outcome `r : Fin (T + 2)` encodes membership in a
nested sequence of subsets `A₀ ⊇ A₁ ⊇ ⋯ ⊇ A_T`. -/
@[expose] noncomputable def nestedChainWeight (T : ℕ) (q p : ℝ) (r : Fin (T + 2)) : ℝ :=
  if r.val = 0 then 1 - q
  else if r.val ≤ T then q * p ^ (r.val - 1) * (1 - p)
  else q * p ^ T

/-- Definitional expansion of `PaperLib.ProbabilityTheory.nestedChainWeight`. -/
theorem nestedChainWeight_def (T : ℕ) (q p : ℝ) (r : Fin (T + 2)) :
    nestedChainWeight T q p r =
      if r.val = 0 then 1 - q
      else if r.val ≤ T then q * p ^ (r.val - 1) * (1 - p)
      else q * p ^ T := rfl

/-- Evaluation of `PaperLib.ProbabilityTheory.nestedChainWeight` at state `0`. -/
@[simp]
theorem nestedChainWeight_zero (T : ℕ) (q p : ℝ) :
    nestedChainWeight T q p 0 = 1 - q := rfl

/-- Exact tail probability `distProb (nestedChainWeight T q p) (fun r ↦ m < r.1) = q * p ^ m`
for all `m ≤ T`. -/
theorem distProb_nestedChainWeight_gt (T : ℕ) (q p : ℝ) {m : ℕ} (hm : m ≤ T) :
    distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ m < r.val) = q * p ^ m := by
  have hind : ∀ k ≤ T,
      distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ T - k < r.val) =
        q * p ^ (T - k) := by
    intro k hk
    induction k with
    | zero =>
      let top : Fin (T + 2) := ⟨T + 1, by omega⟩
      rw [Nat.sub_zero, distProb_def, Finset.sum_eq_single top]
      · have hgt : T < top.val := by dsimp [top]; omega
        have hn0 : top.val ≠ 0 := by dsimp [top]; omega
        have hnle : ¬ top.val ≤ T := by dsimp [top]; omega
        rw [ite_eq_left hgt, nestedChainWeight_def, ite_eq_right hn0, ite_eq_right hnle]
      · intro r _ hr
        have hnot : ¬ T < r.val := fun hlt ↦ hr (Fin.ext (by dsimp [top]; omega))
        exact ite_eq_right hnot
      · intro htop
        exact absurd (Finset.mem_univ top) htop
    | succ k ih =>
      have hk_le : k ≤ T := by omega
      have ihk := ih hk_le
      have hsub_succ : T - k = (T - (k + 1)) + 1 := by omega
      let mid : Fin (T + 2) := ⟨T - k, by omega⟩
      have hsplit_sum :
          distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ T - (k + 1) < r.val) =
            (∑ r : Fin (T + 2), if r = mid then nestedChainWeight T q p mid else 0) +
              distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ T - k < r.val) := by
        rw [distProb_def, distProb_def, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hrmid : r = mid
        · subst hrmid
          have h1 : T - (k + 1) < mid.val := by dsimp [mid]; omega
          have h2 : ¬ T - k < mid.val := by dsimp [mid]; omega
          rw [ite_eq_left h1, ite_eq_left rfl, ite_eq_right h2, add_zero]
        · have hval_ne : r.val ≠ T - k := fun heq ↦ hrmid (Fin.ext heq)
          rw [ite_eq_right hrmid, zero_add]
          by_cases hgt : T - k < r.val
          · have hgt' : T - (k + 1) < r.val := by omega
            rw [ite_eq_left hgt', ite_eq_left hgt]
          · have hnot' : ¬ T - (k + 1) < r.val := by omega
            rw [ite_eq_right hnot', ite_eq_right hgt]
      rw [hsplit_sum, Finset.sum_ite_eq' Finset.univ mid]
      simp only [Finset.mem_univ, ↓reduceIte]
      rw [ihk]
      have hmid_ne0 : mid.val ≠ 0 := by dsimp [mid]; omega
      have hmid_leT : mid.val ≤ T := by dsimp [mid]; omega
      have hmid_sub : mid.val - 1 = T - (k + 1) := by dsimp [mid]; omega
      have hmid_val : nestedChainWeight T q p mid = q * p ^ (T - (k + 1)) * (1 - p) := by
        rw [nestedChainWeight_def, ite_eq_right hmid_ne0, ite_eq_left hmid_leT, hmid_sub]
      rw [hmid_val, hsub_succ, pow_succ]
      ring
  have h := hind (T - m) (by omega)
  have heq : T - (T - m) = m := by omega
  rwa [heq] at h

private lemma sum_nestedChainWeight (T : ℕ) (q p : ℝ) :
    ∑ r : Fin (T + 2), nestedChainWeight T q p r = 1 := by
  let z : Fin (T + 2) := ⟨0, by omega⟩
  have hsum_split :
      ∑ r : Fin (T + 2), nestedChainWeight T q p r =
        (1 - q) + distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ 0 < r.val) := by
    rw [distProb_def, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
    have hz_val : nestedChainWeight T q p z = 1 - q := by
      have hz0 : z.val = 0 := rfl
      rw [nestedChainWeight_def, ite_eq_left hz0]
    rw [hz_val]
    congr 1
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ z)]
    rw [ite_eq_right (by dsimp [z]; omega : ¬ 0 < z.val), zero_add]
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrz : r ≠ z := (Finset.mem_erase.mp hr).1
    have hpos : 0 < r.val := by
      have : r.val ≠ 0 := fun h0 ↦ hrz (Fin.ext h0)
      omega
    exact (ite_eq_left hpos).symm
  rw [hsum_split, distProb_nestedChainWeight_gt T q p (Nat.zero_le T)]
  ring

/-- For `0 ≤ q ≤ 1` and `0 ≤ p ≤ 1`, `nestedChainWeight T q p` is a valid probability
distribution on `Fin (T + 2)`. -/
theorem isProbDist_nestedChainWeight {T : ℕ} {q p : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : IsProbDist (nestedChainWeight T q p) := by
  rw [isProbDist_iff]
  refine ⟨fun r ↦ ?_, sum_nestedChainWeight T q p⟩
  simp only [nestedChainWeight]
  split_ifs
  · linarith
  · have : 0 ≤ 1 - p := by linarith
    positivity
  · positivity

/-- Exact complementary tail probability
`distProb (nestedChainWeight T q p) (fun r ↦ ¬ m < r.1) = 1 - q * p ^ m` for all `m ≤ T`. -/
theorem distProb_nestedChainWeight_not_gt (T : ℕ) (q p : ℝ) {m : ℕ} (hm : m ≤ T) :
    distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ ¬ m < r.val) = 1 - q * p ^ m := by
  have hsum : distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ ¬ m < r.val) +
      distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ m < r.val) =
      ∑ r : Fin (T + 2), nestedChainWeight T q p r := by
    rw [distProb_def, distProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : m < r.val <;> simp [hr]
  rw [sum_nestedChainWeight, distProb_nestedChainWeight_gt T q p hm] at hsum
  linarith

/-- Exact Boolean indicator marginal
`distProb (nestedChainWeight T q p) (fun r ↦ decide (m < r.1) = b)` for all `m ≤ T` and
`b : Bool`. -/
theorem distProb_nestedChainWeight_decide (T : ℕ) (q p : ℝ) {m : ℕ} (hm : m ≤ T) (b : Bool) :
    distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ decide (m < r.val) = b) =
      if b then q * p ^ m else 1 - q * p ^ m := by
  cases b with
  | true =>
    have heq : distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ decide (m < r.val) =
        true) =
        distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ m < r.val) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : m < r.val <;> simp [hr]
    rw [heq, distProb_nestedChainWeight_gt T q p hm]
    rfl
  | false =>
    have heq : distProb (nestedChainWeight T q p)
          (fun r : Fin (T + 2) ↦ decide (m < r.val) = false) =
        distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ ¬ m < r.val) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hr : m < r.val <;> simp [hr]
    rw [heq, distProb_nestedChainWeight_not_gt T q p hm]
    rfl

/-- Exact interval probability
`distProb (nestedChainWeight T q p) (fun r ↦ i < r.1 ∧ ¬ j < r.1) = q * (p ^ i - p ^ j)`
for all `i ≤ j ≤ T`. -/
theorem distProb_nestedChainWeight_gt_and_not_gt (T : ℕ) (q p : ℝ) {i j : ℕ}
    (hij : i ≤ j) (hjT : j ≤ T) :
    distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ i < r.val ∧ ¬ j < r.val) =
      q * (p ^ i - p ^ j) := by
  have hdiff : distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ i < r.val ∧ ¬ j < r.val) +
      distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ j < r.val) =
      distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ i < r.val) := by
    rw [distProb_def, distProb_def, distProb_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hi : i < r.val <;> by_cases hj : j < r.val
    · simp [hi, hj]
    · simp [hi, hj]
    · omega
    · simp [hi, hj]
  rw [distProb_nestedChainWeight_gt T q p hjT,
    distProb_nestedChainWeight_gt T q p (hij.trans hjT)] at hdiff
  linarith

/-- Exact joint two-level fiber probability
`distProb (nestedChainWeight T q p) (fun r ↦ decide (i < r.1) = b₁ ∧ decide (j < r.1) = b₂)`
for all `i ≤ j ≤ T` and `b₁ b₂ : Bool`. -/
theorem distProb_nestedChainWeight_pair (T : ℕ) (q p : ℝ) {i j : ℕ} (hij : i ≤ j) (hjT : j ≤ T)
    (b₁ b₂ : Bool) :
    distProb (nestedChainWeight T q p)
        (fun r : Fin (T + 2) ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = b₂) =
      if b₁ then (if b₂ then q * p ^ j else q * (p ^ i - p ^ j))
      else if b₂ then 0 else 1 - q * p ^ i := by
  cases b₁ <;> cases b₂
  · have heq : distProb (nestedChainWeight T q p)
          (fun r : Fin (T + 2) ↦ decide (i < r.val) = false ∧ decide (j < r.val) = false) =
        distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ ¬ i < r.val) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hi : i < r.val
      · simp [hi]
      · have hj : ¬ j < r.val := by omega
        simp [hi, hj]
    rw [heq, distProb_nestedChainWeight_not_gt T q p (hij.trans hjT)]
    rfl
  · have heq : distProb (nestedChainWeight T q p)
          (fun r : Fin (T + 2) ↦ decide (i < r.val) = false ∧ decide (j < r.val) = true) = 0 := by
      rw [distProb_def]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      by_cases hi : i < r.val
      · simp [hi]
      · have hj : ¬ j < r.val := by omega
        simp [hi, hj]
    rw [heq]
    rfl
  · have heq : distProb (nestedChainWeight T q p)
          (fun r : Fin (T + 2) ↦ decide (i < r.val) = true ∧ decide (j < r.val) = false) =
        distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ i < r.val ∧ ¬ j < r.val) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hi : i < r.val <;> by_cases hj : j < r.val <;> simp [hi, hj]
    rw [heq, distProb_nestedChainWeight_gt_and_not_gt T q p hij hjT]
    rfl
  · have heq : distProb (nestedChainWeight T q p)
          (fun r : Fin (T + 2) ↦ decide (i < r.val) = true ∧ decide (j < r.val) = true) =
        distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ j < r.val) := by
      simp only [distProb_def]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      by_cases hj : j < r.val
      · have hi : i < r.val := by omega
        simp [hi, hj]
      · simp [hj]
    rw [heq, distProb_nestedChainWeight_gt T q p hjT]
    rfl

/-- Exact conditional probability of `i < r.1` given the level-`j` indicator event
`decide (j < r.1) = b` for `i ≤ j ≤ T` whenever the conditioned event has positive probability. -/
theorem condProb_nestedChainWeight_gt_given_decide {T : ℕ} {q p : ℝ} {i j : ℕ} (hij : i ≤ j)
    (hjT : j ≤ T) (b : Bool)
    (hpos : 0 < distProb (nestedChainWeight T q p)
      (fun r : Fin (T + 2) ↦ decide (j < r.val) = b)) :
    distProb (condCoordWeight (nestedChainWeight T q p) (fun r ↦ decide (j < r.val) = b))
        (fun r ↦ i < r.val) =
      if b then 1 else q * (p ^ i - p ^ j) / (1 - q * p ^ j) := by
  cases b with
  | true =>
    have hnum_eq : distProb (condCoordWeight (nestedChainWeight T q p)
          (fun r ↦ decide (j < r.val) = true)) (fun r ↦ i < r.val) =
        distProb (nestedChainWeight T q p) (fun r ↦ decide (j < r.val) = true) /
          distProb (nestedChainWeight T q p) (fun r ↦ decide (j < r.val) = true) := by
      rw [distProb_def]
      conv_rhs => arg 1; rw [distProb_def]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [condCoordWeight_def]
      by_cases hj : j < r.val
      · have hi : i < r.val := by omega
        simp [hi, hj]
      · simp [hj]
    rw [hnum_eq, div_self hpos.ne']
    rfl
  | false =>
    have hZ : distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ decide (j < r.val) =
        false) =
        1 - q * p ^ j := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using
        distProb_nestedChainWeight_decide T q p hjT false
    have hnum_eq : distProb (condCoordWeight (nestedChainWeight T q p)
          (fun r ↦ decide (j < r.val) = false)) (fun r ↦ i < r.val) =
        distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ i < r.val ∧ ¬ j < r.val) /
          distProb (nestedChainWeight T q p) (fun r ↦ decide (j < r.val) = false) := by
      rw [distProb_def]
      conv_rhs => arg 1; rw [distProb_def]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [condCoordWeight_def]
      by_cases hi : i < r.val <;> by_cases hj : j < r.val <;> simp [hi, hj]
    rw [hnum_eq, distProb_nestedChainWeight_gt_and_not_gt T q p hij hjT, hZ]
    rfl

/-- Exact conditional probability of `j - 1 < r.1` given the event `i < r.1 ∧ decide (j < r.1) = b₂`
for `i < j ≤ T` whenever the conditioned event has positive probability. -/
theorem condProb_nestedChainWeight_pred_gt_given_pair {T : ℕ} {q p : ℝ} {i j : ℕ} (hij : i < j)
    (hjT : j ≤ T) (b₂ : Bool)
    (hpos : 0 < distProb (nestedChainWeight T q p)
      (fun r : Fin (T + 2) ↦ i < r.val ∧ decide (j < r.val) = b₂)) :
    distProb (condCoordWeight (nestedChainWeight T q p)
          (fun r ↦ i < r.val ∧ decide (j < r.val) = b₂))
        (fun r ↦ j - 1 < r.val) =
      if b₂ then 1 else ((1 - p) * p ^ (j - i - 1)) / (1 - p ^ (j - i)) := by
  cases b₂ with
  | true =>
    have hnum_eq : distProb (condCoordWeight (nestedChainWeight T q p)
          (fun r ↦ i < r.val ∧ decide (j < r.val) = true)) (fun r ↦ j - 1 < r.val) =
        distProb (nestedChainWeight T q p) (fun r ↦ i < r.val ∧ decide (j < r.val) = true) /
          distProb (nestedChainWeight T q p) (fun r ↦ i < r.val ∧ decide (j < r.val) = true) := by
      rw [distProb_def]
      conv_rhs => arg 1; rw [distProb_def]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp only [condCoordWeight_def]
      by_cases hj : j < r.val
      · have hjm1 : j - 1 < r.val := by omega
        have hi : i < r.val := by omega
        simp [hjm1, hi, hj]
      · simp [hj]
    rw [hnum_eq, div_self hpos.ne']
    rfl
  | false =>
    have hZ_eq : distProb (nestedChainWeight T q p)
          (fun r : Fin (T + 2) ↦ i < r.val ∧ decide (j < r.val) = false) =
        q * (p ^ i - p ^ j) := by
      have heq : distProb (nestedChainWeight T q p)
            (fun r : Fin (T + 2) ↦ i < r.val ∧ decide (j < r.val) = false) =
          distProb (nestedChainWeight T q p) (fun r : Fin (T + 2) ↦ i < r.val ∧ ¬ j < r.val) := by
        simp only [distProb_def]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hi : i < r.val <;> by_cases hj : j < r.val <;> simp [hi, hj]
      rw [heq, distProb_nestedChainWeight_gt_and_not_gt T q p hij.le hjT]
    have hpow_split : p ^ j = p ^ i * p ^ (j - i) := by
      rw [← pow_add, Nat.add_sub_of_le hij.le]
    have hZ_factor : q * (p ^ i - p ^ j) = q * p ^ i * (1 - p ^ (j - i)) := by
      rw [hpow_split]
      ring
    have hZ_ne : q * p ^ i * (1 - p ^ (j - i)) ≠ 0 := by
      rw [← hZ_factor, ← hZ_eq]
      exact hpos.ne'
    have hq_ne : q ≠ 0 := fun hq0 ↦ hZ_ne (by simp [hq0])
    have hpi_ne : p ^ i ≠ 0 := fun hpi0 ↦ hZ_ne (by simp [hpi0])
    have h1mp_ne : 1 - p ^ (j - i) ≠ 0 := fun h10 ↦ hZ_ne (by simp [h10])
    let target : Fin (T + 2) := ⟨j, by omega⟩
    rw [distProb_def, Finset.sum_eq_single target]
    · have h1 : j - 1 < target.val := by dsimp [target]; omega
      have h2 : i < target.val := by dsimp [target]; omega
      have h3 : ¬ j < target.val := by dsimp [target]; omega
      have hj_ne0 : target.val ≠ 0 := by dsimp [target]; omega
      have hj_leT : target.val ≤ T := by dsimp [target]; omega
      have hj_sub : target.val - 1 = j - 1 := rfl
      rw [ite_eq_left h1, condCoordWeight_def,
        ite_eq_left ⟨h2, by simp [h3]⟩,
        nestedChainWeight_def, ite_eq_right hj_ne0, ite_eq_left hj_leT, hj_sub,
        hZ_eq, hZ_factor]
      have hpow_jm1 : p ^ (j - 1) = p ^ i * p ^ (j - i - 1) := by
        rw [← pow_add]
        congr 1
        omega
      rw [hpow_jm1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      field_simp [hq_ne, hpi_ne, h1mp_ne]
    · intro r _ hrt
      have hne_j : r.val ≠ j := fun h ↦ hrt (Fin.ext h)
      by_cases hjm1 : j - 1 < r.val
      · have hj : j < r.val := by omega
        rw [ite_eq_left hjm1, condCoordWeight_def,
          ite_eq_right (fun h ↦ by simp [hj] at h)]
      · exact ite_eq_right hjm1
    · intro hmem
      exact absurd (Finset.mem_univ target) hmem

/-- Exact conditional probability of `¬ (j + 1 < r.1)` given the two-level fiber event
`decide (i < r.1) = b₁ ∧ decide (j < r.1) = b₂` for `i < j < T` whenever the fiber has positive
probability. -/
theorem condProb_nestedChainWeight_not_succ_given_pair {T : ℕ} {q p : ℝ} {i j : ℕ} (hij : i < j)
    (hjT : j < T) {b₁ b₂ : Bool}
    (hpos : 0 < distProb (nestedChainWeight T q p)
      (fun r : Fin (T + 2) ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = b₂)) :
    distProb (condCoordWeight (nestedChainWeight T q p)
          (fun r ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = b₂))
        (fun r ↦ ¬ (j + 1 < r.val)) =
      if b₂ then 1 - p else 1 := by
  cases b₂ with
  | true =>
    cases b₁ with
    | false =>
      have hzero := distProb_nestedChainWeight_pair T q p hij.le hjT.le false true
      simp only [Bool.false_eq_true, ↓reduceIte] at hzero
      linarith
    | true =>
      have hZ_eq : distProb (nestedChainWeight T q p)
            (fun r : Fin (T + 2) ↦ decide (i < r.val) = true ∧ decide (j < r.val) = true) =
          q * p ^ j := by
        simpa only [↓reduceIte] using
          distProb_nestedChainWeight_pair T q p hij.le hjT.le true true
      have hZ_ne : q * p ^ j ≠ 0 := by
        rw [← hZ_eq]
        exact hpos.ne'
      have hq_ne : q ≠ 0 := fun hq0 ↦ hZ_ne (by simp [hq0])
      have hpj_ne : p ^ j ≠ 0 := fun hpj0 ↦ hZ_ne (by simp [hpj0])
      let target : Fin (T + 2) := ⟨j + 1, by omega⟩
      rw [distProb_def, Finset.sum_eq_single target]
      · have h1 : ¬ j + 1 < target.val := by dsimp [target]; omega
        have h2 : i < target.val := by dsimp [target]; omega
        have h3 : j < target.val := by dsimp [target]; omega
        have ht_ne0 : target.val ≠ 0 := by dsimp [target]; omega
        have ht_leT : target.val ≤ T := by dsimp [target]; omega
        have ht_sub : target.val - 1 = j := rfl
        rw [ite_eq_left h1, condCoordWeight_def,
          ite_eq_left ⟨by simp [h2], by simp [h3]⟩,
          nestedChainWeight_def, ite_eq_right ht_ne0, ite_eq_left ht_leT, ht_sub, hZ_eq]
        simp only [↓reduceIte]
        field_simp [hq_ne, hpj_ne]
      · intro r _ hrt
        have hne : r.val ≠ j + 1 := fun h ↦ hrt (Fin.ext h)
        by_cases hjp1 : j + 1 < r.val
        · exact ite_eq_right (not_not.mpr hjp1)
        · have hj : ¬ j < r.val := by omega
          rw [ite_eq_left hjp1, condCoordWeight_def,
            ite_eq_right (fun h ↦ by simp [hj] at h)]
      · intro hmem
        exact absurd (Finset.mem_univ target) hmem
  | false =>
    have hnum_eq : distProb (condCoordWeight (nestedChainWeight T q p)
          (fun r ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = false))
        (fun r ↦ ¬ (j + 1 < r.val)) =
        distProb (nestedChainWeight T q p)
            (fun r ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = false) /
          distProb (nestedChainWeight T q p)
            (fun r ↦ decide (i < r.val) = b₁ ∧ decide (j < r.val) = false) := by
      rw [distProb_def]
      conv_rhs => arg 1; rw [distProb_def]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [condCoordWeight_def]
      by_cases hcond : decide (i < r.val) = b₁ ∧ decide (j < r.val) = false
      · have hj : ¬ j < r.val := by simpa using hcond.2
        have hjp1 : ¬ j + 1 < r.val := by omega
        rw [ite_eq_left hjp1, ite_eq_left hcond, ite_eq_left hcond]
      · rw [ite_eq_right hcond, ite_eq_right hcond, zero_div, ite_self]
    rw [hnum_eq, div_self hpos.ne']
    rfl

end NestedChains

end PaperLib.ProbabilityTheory
