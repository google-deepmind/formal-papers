module

public import PaperLib.Probability.ProbabilityMassFunction.ProductDistribution
public import Mathlib.Order.UpperLower.Basic
public import TauCeti.Order.Lattice.Submodular

/-!
# Lattice Submodularity, Adaptive Selection Policies, and Finite-Product FKG Inequalities

This module develops foundational machinery for discrete join-based diminishing-returns
lattice submodularity, finite-horizon deterministic and randomized adaptive selection policies
under state-dependent costs, and the finite-product FKG inequality on product probability mass
functions:

1. **Extended state vectors and lattice submodularity**: coordinate vectors over `[0; B]`
   represented via `Fin (B + 1)`, scaled unit coordinate vectors `ProbabilityTheory.unitExtVec`,
   join-based coordinatewise diminishing returns `ProbabilityTheory.IsDRSubmodular` (note:
   join-based rather than textbook additive DR-submodularity with coordinatewise concavity),
   equivalence `ProbabilityTheory.isSubmodular_iff_isDRSubmodular` with `TauCeti.IsSubmodular`
   for monotone functions on finite products `[0; B]^I`, and subadditivity
   `ProbabilityTheory.subadditive_of_isSubmodular` for nonnegative lattice-submodular functions.
2. **Realizations, state-dependent costs, adaptive policies, and optimal value attainment**:
   subset-restricted realization profiles `ProbabilityTheory.restrictRealization`, zero-padded
   monotone item costs `ProbabilityTheory.extCost`, inductive adaptive decision trees
   `ProbabilityTheory.AdaptivePolicyFrom` and `ProbabilityTheory.AdaptivePolicy`, construction
   from history-dependent rules `ProbabilityTheory.adaptivePolicyOfStepRule`, deterministic and
   randomized expected utility (`ProbabilityTheory.expectedUtility`,
   `ProbabilityTheory.randExpectedUtility`), fixed-subset expected utility
   `ProbabilityTheory.subsetExpectedUtility`, inner-budget and outer-constraint feasibility
   `ProbabilityTheory.IsFeasiblePolicy`, optimal feasible value `ProbabilityTheory.optPolicyValue`,
   and existence of an optimal feasible deterministic policy
   `ProbabilityTheory.exists_optimal_policy`.
3. **Finite-product FKG inequality**: one-dimensional Chebyshev/FKG inequality
   `ProbabilityTheory.isProbDist_sum_mul_ge_of_antitone` and finite-product FKG inequalities
   `ProbabilityTheory.prodTypeDist_sum_mul_ge_of_antitone` and
   `ProbabilityTheory.prodPMF_sum_mul_ge_of_antitone` for antitone real-valued functions on finite
   products of linearly ordered types.

All results are proved under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.unitExtVec`, `ProbabilityTheory.IsDRSubmodular`,
  `ProbabilityTheory.isSubmodular_iff_isDRSubmodular`,
  `ProbabilityTheory.subadditive_of_isSubmodular`.
* `ProbabilityTheory.restrictRealization`, `ProbabilityTheory.extCost`,
  `ProbabilityTheory.AdaptivePolicyFrom`, `ProbabilityTheory.AdaptivePolicy`,
  `ProbabilityTheory.AdaptivePolicyFrom.selectedSet`, `ProbabilityTheory.StepPolicyRule`,
  `ProbabilityTheory.adaptivePolicyOfStepRule`, `ProbabilityTheory.expectedUtility`,
  `ProbabilityTheory.randExpectedUtility`, `ProbabilityTheory.subsetExpectedUtility`,
  `ProbabilityTheory.IsFeasiblePolicy`, `ProbabilityTheory.optPolicyValue`,
  `ProbabilityTheory.exists_optimal_policy`.
* `ProbabilityTheory.isProbDist_sum_mul_ge_of_antitone`,
  `ProbabilityTheory.prodTypeDist_sum_mul_ge_of_antitone`,
  `ProbabilityTheory.prodPMF_sum_mul_ge_of_antitone`.

## References

* Shaojie Tang, *Constrained Stochastic Submodular Maximization with State-Dependent Costs*,
  arXiv:2111.06037 (2021) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace ProbabilityTheory

/-! ### Extended state vectors and lattice submodularity -/

section LatticeSubmodular

variable {I : Type*} {B : ℕ}

/-- The vector in `[0; B]^I` taking value `s` at coordinate `i` and `0` elsewhere. -/
def unitExtVec [DecidableEq I] (i : I) (s : Fin (B + 1)) : I → Fin (B + 1) :=
  Function.update (fun _ ↦ (0 : Fin (B + 1))) i s

/-- Definitional formula for `ProbabilityTheory.unitExtVec`. -/
lemma unitExtVec_def [DecidableEq I] (i : I) (s : Fin (B + 1)) :
    unitExtVec i s = Function.update (fun _ ↦ (0 : Fin (B + 1))) i s := by
  unfold unitExtVec
  rfl

/-- Evaluating `ProbabilityTheory.unitExtVec i s` at `i` yields `s`. -/
@[simp, grind =]
lemma unitExtVec_self [DecidableEq I] (i : I) (s : Fin (B + 1)) :
    unitExtVec i s i = s := by
  simp [unitExtVec_def]

/-- Evaluating `ProbabilityTheory.unitExtVec i s` at `j ≠ i` yields `0`. -/
@[simp, grind =]
lemma unitExtVec_ne [DecidableEq I] {i j : I} (h : j ≠ i) (s : Fin (B + 1)) :
    unitExtVec i s j = 0 := by
  simp [unitExtVec_def, h]

/-- At level `0`, `ProbabilityTheory.unitExtVec i 0` is identically `0`. -/
@[simp, grind =]
lemma unitExtVec_zero [DecidableEq I] (i : I) :
    unitExtVec i (0 : Fin (B + 1)) = 0 := by
  ext j
  rcases eq_or_ne j i with rfl | hj
  · simp
  · simp [hj]

private lemma fin_sup_val {n : ℕ} (a b : Fin n) : (a ⊔ b).val = max a.val b.val := by
  rcases le_total a b with h | h
  · simp [sup_eq_right.mpr h, Fin.le_def.mp h]
  · simp [sup_eq_left.mpr h, Fin.le_def.mp h]

private lemma fin_inf_val {n : ℕ} (a b : Fin n) : (a ⊓ b).val = min a.val b.val := by
  rcases le_total a b with h | h
  · simp [inf_eq_left.mpr h, Fin.le_def.mp h]
  · simp [inf_eq_right.mpr h, Fin.le_def.mp h]

/-- Join-based coordinatewise diminishing returns on `[0; B]^I`: for all `u ≤ v`, `i : I`, and
`s : Fin (B + 1)`, the marginal gain of joining `unitExtVec i s` at `v` is at most that at `u`.

Note: This is lattice join-based diminishing returns (equivalent to `TauCeti.IsSubmodular` for
monotone functions on finite products, see `isSubmodular_iff_isDRSubmodular`), rather than
textbook additive DR-submodularity on the integer lattice (which uses additive increments and
additionally requires coordinatewise concavity). -/
def IsDRSubmodular [DecidableEq I] (f : (I → Fin (B + 1)) → ℝ) : Prop :=
  ∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ (i : I) (s : Fin (B + 1)),
    f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u

/-- Unfolding formula for `ProbabilityTheory.IsDRSubmodular`. -/
lemma isDRSubmodular_def [DecidableEq I] (f : (I → Fin (B + 1)) → ℝ) :
    IsDRSubmodular f =
      (∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ (i : I) (s : Fin (B + 1)),
        f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u) := by
  unfold IsDRSubmodular
  rfl

/-- Characterization of `ProbabilityTheory.IsDRSubmodular`. -/
lemma isDRSubmodular_iff [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ} :
    IsDRSubmodular f ↔
      ∀ ⦃u v : I → Fin (B + 1)⦄, u ≤ v → ∀ (i : I) (s : Fin (B + 1)),
        f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u := by
  rw [isDRSubmodular_def]

/-- When `u ≤ v` and `u i = v i`, lattice submodularity alone implies diminishing returns at
coordinate `i`. -/
lemma submodular_diminishing_of_eq [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ}
    (hf : TauCeti.IsSubmodular f) {u v : I → Fin (B + 1)} (huv : u ≤ v) {i : I}
    (hi : u i = v i) (s : Fin (B + 1)) :
    f (v ⊔ unitExtVec i s) - f v ≤ f (u ⊔ unitExtVec i s) - f u := by
  have hsup : v ⊔ (u ⊔ unitExtVec i s) = v ⊔ unitExtVec i s := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · simp [hj, max_eq_left (huv j)]
  have hinf : v ⊓ (u ⊔ unitExtVec i s) = u := by
    ext j
    rcases eq_or_ne j i with rfl | hj
    · simp [hi]
    · simp [hj, min_eq_right (huv j)]
  have hsub := hf.apply v (u ⊔ unitExtVec i s)
  rw [hsup, hinf] at hsub
  linarith

/-- Any monotone lattice-submodular function on `[0; B]^I` satisfies coordinatewise diminishing
returns (`ProbabilityTheory.IsDRSubmodular`). -/
lemma isDRSubmodular_of_mono_isSubmodular [DecidableEq I] {f : (I → Fin (B + 1)) → ℝ}
    (hf_mono : Monotone f) (hf_sub : TauCeti.IsSubmodular f) :
    IsDRSubmodular f := by
  intro u v huv i s
  rcases le_total s (v i) with hsv | hvs
  · have hv : v ⊔ unitExtVec i s = v := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp [hsv]
      · simp [hj]
    have hu : u ≤ u ⊔ unitExtVec i s := le_sup_left
    rw [hv, sub_self]
    exact sub_nonneg.mpr (hf_mono hu)
  · have hsup : v ⊔ (u ⊔ unitExtVec i s) = v ⊔ unitExtVec i s := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.sup_apply, fin_sup_val, unitExtVec_self]
        have h1 : (u j).val ≤ (v j).val := huv j
        have h2 : (v j).val ≤ s.val := hvs
        omega
      · simp [hj, max_eq_left (huv j)]
    have hinf : v ⊓ (u ⊔ unitExtVec i s) = u ⊔ unitExtVec i (v i) := by
      ext j
      rcases eq_or_ne j i with rfl | hj
      · simp only [Pi.inf_apply, Pi.sup_apply, fin_inf_val, fin_sup_val, unitExtVec_self]
        rw [max_eq_right (Fin.le_def.mp ((huv j).trans hvs)),
          min_eq_left (Fin.le_def.mp hvs), max_eq_right (Fin.le_def.mp (huv j))]
      · simp [hj, min_eq_right (huv j)]
    have hsub := hf_sub.apply v (u ⊔ unitExtVec i s)
    have hmono : f u ≤ f (u ⊔ unitExtVec i (v i)) := hf_mono le_sup_left
    rw [hsup, hinf] at hsub
    linarith

private def prefixJoin {n : ℕ} (σ : Fin n ≃ I)
    (x y : I → Fin (B + 1)) (k : ℕ) : I → Fin (B + 1) :=
  fun i ↦ if (σ.symm i).val < k then y i else x i

private lemma prefixJoin_zero {n : ℕ} (σ : Fin n ≃ I)
    (x y : I → Fin (B + 1)) : prefixJoin σ x y 0 = x := by
  ext i
  simp [prefixJoin]

private lemma prefixJoin_self {n : ℕ} (σ : Fin n ≃ I)
    (x y : I → Fin (B + 1)) : prefixJoin σ x y n = y := by
  ext i
  simp [prefixJoin, (σ.symm i).isLt]

private lemma prefixJoin_succ [DecidableEq I] {n : ℕ} (σ : Fin n ≃ I)
    {x y : I → Fin (B + 1)} (hxy : x ≤ y) (k : Fin n) :
    prefixJoin σ x y (k.val + 1) =
      prefixJoin σ x y k.val ⊔ unitExtVec (σ k) (y (σ k)) := by
  ext i
  rcases eq_or_ne i (σ k) with rfl | hi
  · simp [prefixJoin, hxy (σ k)]
  · have hne : (σ.symm i).val ≠ k.val := fun h ↦
      hi (σ.symm.injective (Fin.ext (by simpa using h)))
    simp only [prefixJoin, Pi.sup_apply, fin_sup_val, unitExtVec_ne hi]
    rw [apply_ite Fin.val, apply_ite Fin.val]
    have hlt : (σ.symm i).val < k.val + 1 ↔ (σ.symm i).val < k.val := by omega
    simp [hlt]

private lemma prefixJoin_le {n : ℕ} (σ : Fin n ≃ I)
    {x₁ x₂ y₁ y₂ : I → Fin (B + 1)} (hx : x₁ ≤ x₂) (hy : y₁ ≤ y₂) (k : ℕ) :
    prefixJoin σ x₁ y₁ k ≤ prefixJoin σ x₂ y₂ k := by
  intro i
  simp only [prefixJoin]
  split_ifs
  · exact hy i
  · exact hx i

/-- For monotone functions on `[0; B]^I` with finite `I`, lattice submodularity
(`TauCeti.IsSubmodular`) is equivalent to coordinatewise diminishing returns
(`ProbabilityTheory.IsDRSubmodular`). -/
theorem isSubmodular_iff_isDRSubmodular [Finite I] [DecidableEq I]
    {f : (I → Fin (B + 1)) → ℝ} (hf_mono : Monotone f) :
    TauCeti.IsSubmodular f ↔ IsDRSubmodular f := by
  refine ⟨isDRSubmodular_of_mono_isSubmodular hf_mono, fun hdr ↦ ?_⟩
  rw [TauCeti.isSubmodular_def]
  intro a b
  obtain ⟨n, ⟨σ⟩⟩ := Finite.exists_equiv_fin I
  let σ' : Fin n ≃ I := σ.symm
  have hstep : ∀ k : Fin n,
      f (prefixJoin σ' a (a ⊔ b) (k.val + 1)) - f (prefixJoin σ' a (a ⊔ b) k.val) ≤
        f (prefixJoin σ' (a ⊓ b) b (k.val + 1)) - f (prefixJoin σ' (a ⊓ b) b k.val) := by
    intro k
    rw [prefixJoin_succ σ' le_sup_left k, prefixJoin_succ σ' inf_le_right k]
    have hle : prefixJoin σ' (a ⊓ b) b k.val ≤ prefixJoin σ' a (a ⊔ b) k.val :=
      prefixJoin_le σ' inf_le_left le_sup_right k.val
    have hsup_eq : prefixJoin σ' a (a ⊔ b) k.val ⊔ unitExtVec (σ' k) ((a ⊔ b) (σ' k)) =
        prefixJoin σ' a (a ⊔ b) k.val ⊔ unitExtVec (σ' k) (b (σ' k)) := by
      ext i
      rcases eq_or_ne i (σ' k) with rfl | hi
      · have hk : ¬ (σ'.symm (σ' k)).val < k.val := by simp
        simp only [Pi.sup_apply, fin_sup_val, unitExtVec_self, prefixJoin, hk, ↓reduceIte]
        omega
      · simp [hi]
    rw [hsup_eq]
    exact hdr hle (σ' k) (b (σ' k))
  have hsum : ∑ k : Fin n,
      (f (prefixJoin σ' a (a ⊔ b) (k.val + 1)) - f (prefixJoin σ' a (a ⊔ b) k.val)) ≤
      ∑ k : Fin n,
      (f (prefixJoin σ' (a ⊓ b) b (k.val + 1)) - f (prefixJoin σ' (a ⊓ b) b k.val)) :=
    Finset.sum_le_sum fun k _ ↦ hstep k
  have htel1 : ∑ k : Fin n,
      (f (prefixJoin σ' a (a ⊔ b) (k.val + 1)) - f (prefixJoin σ' a (a ⊔ b) k.val)) =
      f (a ⊔ b) - f a := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      f (prefixJoin σ' a (a ⊔ b) (m + 1)) - f (prefixJoin σ' a (a ⊔ b) m)),
      Finset.sum_range_sub (fun m ↦ f (prefixJoin σ' a (a ⊔ b) m)),
      prefixJoin_self, prefixJoin_zero]
  have htel2 : ∑ k : Fin n,
      (f (prefixJoin σ' (a ⊓ b) b (k.val + 1)) - f (prefixJoin σ' (a ⊓ b) b k.val)) =
      f b - f (a ⊓ b) := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦
      f (prefixJoin σ' (a ⊓ b) b (m + 1)) - f (prefixJoin σ' (a ⊓ b) b m)),
      Finset.sum_range_sub (fun m ↦ f (prefixJoin σ' (a ⊓ b) b m)),
      prefixJoin_self, prefixJoin_zero]
  rw [htel1, htel2] at hsum
  linarith

/-- Any nonnegative lattice-submodular function on `[0; B]^I` is subadditive with respect to
pointwise join: `f (u ⊔ v) ≤ f u + f v`. -/
lemma subadditive_of_isSubmodular {f : (I → Fin (B + 1)) → ℝ}
    (hf_nonneg : ∀ w, 0 ≤ f w) (hf_sub : TauCeti.IsSubmodular f)
    (u v : I → Fin (B + 1)) : f (u ⊔ v) ≤ f u + f v := by
  have h := hf_sub.apply u v
  have h0 : 0 ≤ f (u ⊓ v) := hf_nonneg (u ⊓ v)
  linarith

end LatticeSubmodular

/-! ### Realizations, costs, adaptive policies, and optimal policy existence -/

section AdaptivePolicies

variable {I : Type*} {B : ℕ}

/-- Restrict a realization `φ : I → Fin B` to a subset `S : Finset I`, assigning `0` outside `S`
and `(φ i).succ` inside `S`. -/
def restrictRealization [DecidableEq I] (φ : I → Fin B) (S : Finset I) : I → Fin (B + 1) :=
  fun i ↦ if i ∈ S then (φ i).succ else 0

/-- Unfolding formula for `ProbabilityTheory.restrictRealization`. -/
lemma restrictRealization_def [DecidableEq I] (φ : I → Fin B) (S : Finset I) :
    restrictRealization φ S = fun i ↦ if i ∈ S then (φ i).succ else 0 := by
  unfold restrictRealization
  rfl

/-- Evaluation of `ProbabilityTheory.restrictRealization` at an element `i ∈ S`. -/
@[simp, grind =]
lemma restrictRealization_of_mem [DecidableEq I] (φ : I → Fin B) {S : Finset I} {i : I}
    (hi : i ∈ S) : restrictRealization φ S i = (φ i).succ := by
  simp [restrictRealization_def, hi]

/-- Evaluation of `ProbabilityTheory.restrictRealization` at an element `i ∉ S`. -/
@[simp, grind =]
lemma restrictRealization_of_notMem [DecidableEq I] (φ : I → Fin B) {S : Finset I} {i : I}
    (hi : i ∉ S) : restrictRealization φ S i = 0 := by
  simp [restrictRealization_def, hi]

/-- `ProbabilityTheory.restrictRealization φ` is monotone with respect to subset inclusion. -/
lemma restrictRealization_mono [DecidableEq I] (φ : I → Fin B) :
    Monotone (restrictRealization φ) := by
  intro S T hST i
  by_cases hi : i ∈ S
  · rw [restrictRealization_of_mem φ hi, restrictRealization_of_mem φ (hST hi)]
  · rw [restrictRealization_of_notMem φ hi]
    exact Fin.zero_le _

/-- At the empty set, `ProbabilityTheory.restrictRealization φ ∅` is identically `0`. -/
@[simp, grind =]
lemma restrictRealization_empty [DecidableEq I] (φ : I → Fin B) :
    restrictRealization φ ∅ = 0 := by
  ext i
  simp

/-- Extend item costs `c : I → Fin B → ℕ` to `[0; B] = Fin (B + 1)` with zero cost at state
`0`. -/
def extCost (c : I → Fin B → ℕ) (i : I) : Fin (B + 1) → ℕ :=
  Fin.cases 0 (c i)

/-- Unfolding formula for `ProbabilityTheory.extCost`. -/
lemma extCost_def (c : I → Fin B → ℕ) (i : I) :
    extCost c i = Fin.cases 0 (c i) := by
  unfold extCost
  rfl

/-- Extended cost at state `0` is `0`. -/
@[simp, grind =]
lemma extCost_zero (c : I → Fin B → ℕ) (i : I) : extCost c i 0 = 0 := by
  unfold extCost
  rfl

/-- Extended cost at positive state `s.succ` equals `c i s`. -/
@[simp, grind =]
lemma extCost_succ (c : I → Fin B → ℕ) (i : I) (s : Fin B) :
    extCost c i s.succ = c i s := by
  unfold extCost
  rfl

/-- Monotone item costs on `[B]` extend to monotone costs on `[0; B]`. -/
lemma extCost_mono {c : I → Fin B → ℕ} (hc : ∀ i, Monotone (c i)) (i : I) :
    Monotone (extCost c i) := by
  intro a b hab
  cases a using Fin.cases with
  | zero => simp
  | succ a' =>
    cases b using Fin.cases with
    | zero => exact absurd hab (Fin.succ_pos a').not_ge
    | succ b' =>
      simp only [extCost_succ]
      exact hc i (Fin.succ_le_succ_iff.mp hab)

/-- Deterministic adaptive selection policy starting from an already-observed subset
`S : Finset I`. At each step, the policy either stops (`stop`) or selects an unselected item
`i ∉ S`, observes its state in `Fin B`, and continues inductively. -/
inductive AdaptivePolicyFrom (I : Type*) [DecidableEq I] (B : ℕ) : Finset I → Type _
  | stop {S : Finset I} : AdaptivePolicyFrom I B S
  | select {S : Finset I} (i : I) (hi : i ∉ S)
      (next : Fin B → AdaptivePolicyFrom I B (insert i S)) : AdaptivePolicyFrom I B S

/-- A deterministic adaptive policy starting from the empty observation set `∅`. -/
abbrev AdaptivePolicy (I : Type*) [DecidableEq I] (B : ℕ) : Type _ :=
  AdaptivePolicyFrom I B ∅

/-- Set of items selected by a continuation policy `π : AdaptivePolicyFrom I B S` conditional on
realization `φ : I → Fin B`. -/
def AdaptivePolicyFrom.selectedSet [DecidableEq I] {S : Finset I} :
    AdaptivePolicyFrom I B S → (I → Fin B) → Finset I
  | .stop, _ => S
  | .select i _ next, φ => (next (φ i)).selectedSet φ

/-- Unfolding of `ProbabilityTheory.AdaptivePolicyFrom.selectedSet` at `.stop`. -/
@[simp, grind =]
lemma AdaptivePolicyFrom.selectedSet_stop [DecidableEq I] (S : Finset I) (φ : I → Fin B) :
    (AdaptivePolicyFrom.stop (I := I) (B := B) (S := S)).selectedSet φ = S := by
  unfold AdaptivePolicyFrom.selectedSet
  rfl

/-- Unfolding of `ProbabilityTheory.AdaptivePolicyFrom.selectedSet` at `.select`. -/
@[simp, grind =]
lemma AdaptivePolicyFrom.selectedSet_select [DecidableEq I] {S : Finset I} (i : I)
    (hi : i ∉ S) (next : Fin B → AdaptivePolicyFrom I B (insert i S)) (φ : I → Fin B) :
    (AdaptivePolicyFrom.select i hi next).selectedSet φ = (next (φ i)).selectedSet φ := by
  rfl

/-- Every item in the initial set `S` remains in
`(π : AdaptivePolicyFrom I B S).selectedSet φ`. -/
lemma AdaptivePolicyFrom.subset_selectedSet [DecidableEq I] {S : Finset I}
    (π : AdaptivePolicyFrom I B S) (φ : I → Fin B) : S ⊆ π.selectedSet φ := by
  induction π with
  | stop => exact Finset.Subset.rfl
  | select i _ _ ih => exact (Finset.subset_insert i _).trans (ih (φ i))

/-- History-dependent sequential selection rule: given observed set `S` and observed states on
`S`, either stop (`none`) or choose an unselected item `i ∉ S`. -/
abbrev StepPolicyRule (I : Type*) (B : ℕ) : Type _ :=
  (S : Finset I) → (∀ i ∈ S, Fin B) → Option {i : I // i ∉ S}

/-- Auxiliary bounded-depth recursion for `ProbabilityTheory.adaptivePolicyOfStepRule`. -/
def adaptivePolicyOfStepRuleAux [Fintype I] [DecidableEq I]
    (rule : StepPolicyRule I B) :
    (n : ℕ) → (S : Finset I) → Fintype.card I - S.card ≤ n →
      (∀ i ∈ S, Fin B) → AdaptivePolicyFrom I B S
  | 0, S, _, obs =>
    match rule S obs with
    | none => .stop
    | some ⟨i, hi⟩ =>
      False.elim (by
        have hlt : S.card < Fintype.card I :=
          Finset.card_lt_card
            (Finset.ssubset_univ_iff.mpr fun h ↦ hi (h ▸ Finset.mem_univ i))
        omega)
  | n + 1, S, _, obs =>
    match rule S obs with
    | none => .stop
    | some ⟨i, hi⟩ =>
      .select i hi fun s ↦
        adaptivePolicyOfStepRuleAux rule n (insert i S) (by
          rw [Finset.card_insert_of_notMem hi]
          omega) (fun j hj ↦
            if hji : j = i then s
            else obs j ((Finset.mem_insert.mp hj).resolve_left hji))

/-- When a step rule returns `none`, `ProbabilityTheory.adaptivePolicyOfStepRuleAux` stops. -/
lemma adaptivePolicyOfStepRuleAux_none [Fintype I] [DecidableEq I]
    (rule : StepPolicyRule I B) (n : ℕ) (S : Finset I)
    (hn : Fintype.card I - S.card ≤ n) (obs : ∀ i ∈ S, Fin B)
    (hrule : rule S obs = none) :
    adaptivePolicyOfStepRuleAux rule n S hn obs = .stop := by
  cases n <;> simp [adaptivePolicyOfStepRuleAux, hrule]

/-- When a step rule selects `i ∉ S` at positive depth `n + 1`,
`ProbabilityTheory.adaptivePolicyOfStepRuleAux` branches via `.select`. -/
lemma adaptivePolicyOfStepRuleAux_succ_some [Fintype I] [DecidableEq I]
    (rule : StepPolicyRule I B) (n : ℕ) (S : Finset I)
    (hn : Fintype.card I - S.card ≤ n + 1) (obs : ∀ i ∈ S, Fin B)
    {i : I} (hi : i ∉ S) (hrule : rule S obs = some ⟨i, hi⟩) :
    adaptivePolicyOfStepRuleAux rule (n + 1) S hn obs =
      .select i hi fun s ↦
        adaptivePolicyOfStepRuleAux rule n (insert i S) (by
          rw [Finset.card_insert_of_notMem hi]
          omega) (fun j hj ↦
            if hji : j = i then s
            else obs j ((Finset.mem_insert.mp hj).resolve_left hji)) := by
  simp [adaptivePolicyOfStepRuleAux, hrule]

/-- Construct a deterministic adaptive policy from any history-dependent selection rule. -/
def adaptivePolicyOfStepRule [Fintype I] [DecidableEq I] (rule : StepPolicyRule I B) :
    AdaptivePolicy I B :=
  adaptivePolicyOfStepRuleAux rule (Fintype.card I) ∅ (Nat.sub_le _ _)
    (fun _ h ↦ absurd h (Finset.notMem_empty _))

/-- Unfolding formula for `ProbabilityTheory.adaptivePolicyOfStepRule`. -/
lemma adaptivePolicyOfStepRule_def [Fintype I] [DecidableEq I] (rule : StepPolicyRule I B) :
    adaptivePolicyOfStepRule rule =
      adaptivePolicyOfStepRuleAux rule (Fintype.card I) ∅ (Nat.sub_le _ _)
        (fun _ h ↦ absurd h (Finset.notMem_empty _)) := by
  unfold adaptivePolicyOfStepRule
  rfl

/-- Expected utility `E_{Φ ~ p}[f(Φ_{I(π, Φ)})]` of a deterministic adaptive policy `π`. -/
noncomputable def expectedUtility [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (π : AdaptivePolicy I B) : ℝ :=
  ∑ φ : I → Fin B, (prodPMF p φ).toReal * f (restrictRealization φ (π.selectedSet φ))

/-- Unfolding formula for `ProbabilityTheory.expectedUtility`. -/
lemma expectedUtility_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (π : AdaptivePolicy I B) :
    expectedUtility p f π =
      ∑ φ : I → Fin B, (prodPMF p φ).toReal * f (restrictRealization φ (π.selectedSet φ)) := by
  unfold expectedUtility
  rfl

/-- Expected utility of the stopping policy `.stop` is `f 0`. -/
@[simp, grind =]
lemma expectedUtility_stop [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) :
    expectedUtility p f (AdaptivePolicyFrom.stop : AdaptivePolicy I B) = f 0 := by
  rw [expectedUtility_def]
  simp only [AdaptivePolicyFrom.selectedSet_stop, restrictRealization_empty, ← Finset.sum_mul]
  have hsum : ∑ φ : I → Fin B, (prodPMF p φ).toReal = 1 := by
    simp_rw [← PMF.toProbDist_apply, toProbDist_prodPMF]
    exact sum_prodTypeDist fun i ↦ (p i).isProbDist_toProbDist
  rw [hsum, one_mul]

/-- Expected utility of a randomized adaptive policy `μ : PMF (AdaptivePolicy I B)`. -/
noncomputable def randExpectedUtility [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (μ : PMF (AdaptivePolicy I B)) : ℝ :=
  ∑' π : AdaptivePolicy I B, (μ π).toReal * expectedUtility p f π

/-- Unfolding formula for `ProbabilityTheory.randExpectedUtility`. -/
lemma randExpectedUtility_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (μ : PMF (AdaptivePolicy I B)) :
    randExpectedUtility p f μ =
      ∑' π : AdaptivePolicy I B, (μ π).toReal * expectedUtility p f π := by
  unfold randExpectedUtility
  rfl

/-- Expected utility of a pure deterministic policy equals `ProbabilityTheory.expectedUtility`. -/
@[simp, grind =]
lemma randExpectedUtility_pure [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (π : AdaptivePolicy I B) :
    randExpectedUtility p f (PMF.pure π) = expectedUtility p f π := by
  classical
  rw [randExpectedUtility_def, tsum_eq_single π]
  · simp
  · intro π' hπ'
    simp [PMF.pure_apply, hπ']

/-- Expected utility `E_{Φ ~ p}[f(Φ_S)]` of a fixed subset `S : Finset I`. -/
noncomputable def subsetExpectedUtility [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (S : Finset I) : ℝ :=
  ∑ φ : I → Fin B, (prodPMF p φ).toReal * f (restrictRealization φ S)

/-- Unfolding formula for `ProbabilityTheory.subsetExpectedUtility`. -/
lemma subsetExpectedUtility_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) (S : Finset I) :
    subsetExpectedUtility p f S =
      ∑ φ : I → Fin B, (prodPMF p φ).toReal * f (restrictRealization φ S) := by
  unfold subsetExpectedUtility
  rfl

/-- Expected utility of the empty subset `∅` is `f 0`. -/
@[simp, grind =]
lemma subsetExpectedUtility_empty [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ) :
    subsetExpectedUtility p f ∅ = f 0 := by
  rw [subsetExpectedUtility_def]
  simp only [restrictRealization_empty, ← Finset.sum_mul]
  have hsum : ∑ φ : I → Fin B, (prodPMF p φ).toReal = 1 := by
    simp_rw [← PMF.toProbDist_apply, toProbDist_prodPMF]
    exact sum_prodTypeDist fun i ↦ (p i).isProbDist_toProbDist
  rw [hsum, one_mul]

/-- When `f` is nonnegative, `ProbabilityTheory.expectedUtility p f π` is nonnegative. -/
lemma expectedUtility_nonneg [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ} (hf : ∀ u, 0 ≤ f u)
    (π : AdaptivePolicy I B) : 0 ≤ expectedUtility p f π := by
  rw [expectedUtility_def]
  exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (hf _)

/-- Feasibility of a deterministic adaptive policy `π` with respect to inner budget `C` and
downward-closed outer constraint `outerFamily`:
1. Inner constraint: for every realization `φ`, `∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C`.
2. Outer constraint: for every realization `φ`, `π.selectedSet φ ∈ outerFamily`. -/
def IsFeasiblePolicy [DecidableEq I] (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ)
    (C : ℕ) (π : AdaptivePolicy I B) : Prop :=
  (∀ φ : I → Fin B, ∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C) ∧
    (∀ φ : I → Fin B, π.selectedSet φ ∈ outerFamily)

/-- Unfolding formula for `ProbabilityTheory.IsFeasiblePolicy`. -/
lemma isFeasiblePolicy_def [DecidableEq I] (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ)
    (C : ℕ) (π : AdaptivePolicy I B) :
    IsFeasiblePolicy outerFamily c C π =
      ((∀ φ : I → Fin B, ∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C) ∧
        (∀ φ : I → Fin B, π.selectedSet φ ∈ outerFamily)) := by
  unfold IsFeasiblePolicy
  rfl

/-- Characterization of `ProbabilityTheory.IsFeasiblePolicy`. -/
lemma isFeasiblePolicy_iff [DecidableEq I] {outerFamily : Set (Finset I)} {c : I → Fin B → ℕ}
    {C : ℕ} {π : AdaptivePolicy I B} :
    IsFeasiblePolicy outerFamily c C π ↔
      (∀ φ : I → Fin B, ∑ i ∈ π.selectedSet φ, c i (φ i) ≤ C) ∧
        (∀ φ : I → Fin B, π.selectedSet φ ∈ outerFamily) := by
  rw [isFeasiblePolicy_def]

/-- The stopping policy `.stop` is feasible whenever `∅ ∈ outerFamily` (in particular, whenever
`outerFamily` is nonempty and downward-closed). -/
lemma isFeasiblePolicy_stop [DecidableEq I] {outerFamily : Set (Finset I)}
    (hempty : ∅ ∈ outerFamily) (c : I → Fin B → ℕ) (C : ℕ) :
    IsFeasiblePolicy outerFamily c C (AdaptivePolicyFrom.stop : AdaptivePolicy I B) := by
  rw [isFeasiblePolicy_iff]
  exact ⟨fun _ ↦ by simp, fun _ ↦ by simpa using hempty⟩

/-- Optimal expected utility over all feasible deterministic adaptive policies. -/
noncomputable def optPolicyValue [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ) : ℝ :=
  sSup {v : ℝ | ∃ π : AdaptivePolicy I B,
    IsFeasiblePolicy outerFamily c C π ∧ expectedUtility p f π = v}

/-- Unfolding formula for `ProbabilityTheory.optPolicyValue`. -/
lemma optPolicyValue_def [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ) :
    optPolicyValue p f outerFamily c C =
      sSup {v : ℝ | ∃ π : AdaptivePolicy I B,
        IsFeasiblePolicy outerFamily c C π ∧ expectedUtility p f π = v} := by
  unfold optPolicyValue
  rfl

private lemma feasibleValueSet_finite [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ) :
    {v : ℝ | ∃ π : AdaptivePolicy I B,
      IsFeasiblePolicy outerFamily c C π ∧ expectedUtility p f π = v}.Finite := by
  let evalSel : ((I → Fin B) → Finset I) → ℝ := fun sel ↦
    ∑ φ : I → Fin B, (prodPMF p φ).toReal * f (restrictRealization φ (sel φ))
  have hsub : {v : ℝ | ∃ π : AdaptivePolicy I B,
      IsFeasiblePolicy outerFamily c C π ∧ expectedUtility p f π = v} ⊆
      Set.range evalSel := by
    rintro v ⟨π, _, rfl⟩
    exact ⟨π.selectedSet, by rw [expectedUtility_def]⟩
  exact (Set.finite_range evalSel).subset hsub

/-- Every feasible deterministic adaptive policy has expected utility at most
`ProbabilityTheory.optPolicyValue`. -/
lemma expectedUtility_le_optPolicyValue [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    (outerFamily : Set (Finset I)) (c : I → Fin B → ℕ) (C : ℕ)
    {π : AdaptivePolicy I B} (hπ : IsFeasiblePolicy outerFamily c C π) :
    expectedUtility p f π ≤ optPolicyValue p f outerFamily c C := by
  rw [optPolicyValue_def]
  exact le_csSup (feasibleValueSet_finite p f outerFamily c C).bddAbove ⟨π, hπ, rfl⟩

/-- When `outerFamily` is nonempty and downward-closed, there exists an optimal feasible
deterministic adaptive policy `π_opt` attaining `ProbabilityTheory.optPolicyValue`. -/
theorem exists_optimal_policy [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) (f : (I → Fin (B + 1)) → ℝ)
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty) (c : I → Fin B → ℕ) (C : ℕ) :
    ∃ π_opt : AdaptivePolicy I B, IsFeasiblePolicy outerFamily c C π_opt ∧
      expectedUtility p f π_opt = optPolicyValue p f outerFamily c C ∧
      ∀ π : AdaptivePolicy I B, IsFeasiblePolicy outerFamily c C π →
        expectedUtility p f π ≤ expectedUtility p f π_opt := by
  classical
  obtain ⟨S₀, hS₀⟩ := hOuterNE
  have hempty : ∅ ∈ outerFamily := hOuter (Finset.empty_subset S₀) hS₀
  let S_vals : Set ℝ := {v : ℝ | ∃ π : AdaptivePolicy I B,
    IsFeasiblePolicy outerFamily c C π ∧ expectedUtility p f π = v}
  have hne_set : S_vals.Nonempty :=
    ⟨expectedUtility p f .stop, .stop, isFeasiblePolicy_stop hempty c C, rfl⟩
  have hfin : S_vals.Finite := feasibleValueSet_finite p f outerFamily c C
  have hne : hfin.toFinset.Nonempty :=
    ⟨expectedUtility p f .stop,
      hfin.mem_toFinset.mpr ⟨.stop, isFeasiblePolicy_stop hempty c C, rfl⟩⟩
  obtain ⟨v_max, hv_mem, hv_max⟩ := Finset.exists_max_image hfin.toFinset id hne
  obtain ⟨π_opt, hπ_opt, rfl⟩ := hfin.mem_toFinset.mp hv_mem
  have hsup : expectedUtility p f π_opt = optPolicyValue p f outerFamily c C := by
    refine le_antisymm (expectedUtility_le_optPolicyValue p f outerFamily c C hπ_opt) ?_
    rw [optPolicyValue_def]
    exact csSup_le hne_set fun v hv ↦ hv_max v (hfin.mem_toFinset.mpr hv)
  exact ⟨π_opt, hπ_opt, hsup, fun π hπ ↦ hv_max _ (hfin.mem_toFinset.mpr ⟨π, hπ, rfl⟩)⟩

/-- When `f` is nonnegative and `outerFamily` is nonempty and downward-closed,
`ProbabilityTheory.optPolicyValue` is nonnegative. -/
lemma optPolicyValue_nonneg [Fintype I] [DecidableEq I]
    (p : I → PMF (Fin B)) {f : (I → Fin (B + 1)) → ℝ} (hf : ∀ u, 0 ≤ f u)
    {outerFamily : Set (Finset I)} (hOuter : IsLowerSet outerFamily)
    (hOuterNE : outerFamily.Nonempty) (c : I → Fin B → ℕ) (C : ℕ) :
    0 ≤ optPolicyValue p f outerFamily c C := by
  obtain ⟨S₀, hS₀⟩ := hOuterNE
  have hempty : ∅ ∈ outerFamily := hOuter (Finset.empty_subset S₀) hS₀
  exact (expectedUtility_nonneg p hf .stop).trans
    (expectedUtility_le_optPolicyValue p f outerFamily c C (isFeasiblePolicy_stop hempty c C))

end AdaptivePolicies

/-! ### Finite-product FKG inequality -/

section ProductFKG

/-- One-dimensional FKG / Chebyshev inequality: for any finite probability distribution `p` on a
linearly ordered type `β` and two antitone functions `u, v : β → ℝ`,
`E[u] * E[v] ≤ E[u * v]`. -/
lemma isProbDist_sum_mul_ge_of_antitone {β : Type*} [Fintype β] [LinearOrder β]
    {p : β → ℝ} (hp : IsProbDist p) {u v : β → ℝ}
    (hu : Antitone u) (hv : Antitone v) :
    (∑ a : β, p a * u a) * (∑ b : β, p b * v b) ≤ ∑ a : β, p a * (u a * v a) := by
  have hnonneg : 0 ≤ ∑ a : β, ∑ b : β, p a * p b * (u a - u b) * (v a - v b) := by
    refine Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ ?_
    have hpab : 0 ≤ p a * p b := mul_nonneg (hp.nonneg a) (hp.nonneg b)
    have huv : 0 ≤ (u a - u b) * (v a - v b) := by
      rcases le_total a b with hab | hba
      · exact mul_nonneg (sub_nonneg.mpr (hu hab)) (sub_nonneg.mpr (hv hab))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hu hba)) (sub_nonpos.mpr (hv hba))
    simpa [mul_assoc] using mul_nonneg hpab huv
  have hid : (∑ a : β, ∑ b : β, p a * p b * (u a - u b) * (v a - v b)) =
      2 * ((∑ a : β, p a * (u a * v a)) - (∑ a : β, p a * u a) * (∑ b : β, p b * v b)) := by
    have hexp : ∀ a b : β, p a * p b * (u a - u b) * (v a - v b) =
        p a * (u a * v a) * p b - (p a * u a) * (p b * v b) -
          (p a * v a) * (p b * u b) + p a * (p b * (u b * v b)) := fun a b ↦ by ring
    simp only [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum]
    rw [hp.sum_eq_one]
    ring
  rw [hid] at hnonneg
  linarith

private lemma prodTypeDist_sum_mul_ge_of_antitone_aux :
    ∀ (n : ℕ) {I : Type*} [Fintype I] [DecidableEq I], Fintype.card I = n →
      ∀ {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, LinearOrder (α i)]
        {P : ∀ i, α i → ℝ}, (∀ i, IsProbDist (P i)) →
        ∀ {f g : (∀ i, α i) → ℝ}, Antitone f → Antitone g →
          (∑ x : ∀ i, α i, prodTypeDist P x * f x) *
            (∑ x : ∀ i, α i, prodTypeDist P x * g x) ≤
            ∑ x : ∀ i, α i, prodTypeDist P x * (f x * g x)
  | 0, I, _, _, hcard, α, _, _, P, _, f, g, _, _ => by
    have hempty : IsEmpty I := Fintype.card_eq_zero_iff.mp hcard
    have huniq : ∀ x y : ∀ i, α i, x = y := fun x y ↦ funext fun i ↦ hempty.elim i
    let x₀ : ∀ i, α i := fun i ↦ hempty.elim i
    have hprod : prodTypeDist P x₀ = 1 := by
      simp [prodTypeDist_apply]
    have hsum : ∀ h : (∀ i, α i) → ℝ,
        (∑ x : ∀ i, α i, prodTypeDist P x * h x) = h x₀ := by
      intro h
      rw [Finset.sum_eq_single_of_mem x₀ (Finset.mem_univ x₀)]
      · rw [hprod, one_mul]
      · intro x _ hx
        exact absurd (huniq x x₀) hx
    rw [hsum f, hsum g, hsum (fun x ↦ f x * g x)]
  | n + 1, I, _, _, hcard, α, _, _, P, hP, f, g, hf, hg => by
    have hpos : 0 < Fintype.card I := by omega
    obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpos
    have hcard' : Fintype.card {j : I // j ≠ i₀} = n := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      omega
    let α' : {j : I // j ≠ i₀} → Type _ := fun j ↦ α j.val
    let P' : ∀ j : {j : I // j ≠ i₀}, α' j → ℝ := fun j a ↦ P j.val a
    have hP' : ∀ j : {j : I // j ≠ i₀}, IsProbDist (P' j) := fun j ↦ hP j.val
    let F : OtherTypes α i₀ → ℝ := fun xo ↦
      ∑ a : α i₀, P i₀ a * f (extendProfile i₀ a xo)
    let G : OtherTypes α i₀ → ℝ := fun xo ↦
      ∑ a : α i₀, P i₀ a * g (extendProfile i₀ a xo)
    let H : OtherTypes α i₀ → ℝ := fun xo ↦
      ∑ a : α i₀, P i₀ a *
        (f (extendProfile i₀ a xo) * g (extendProfile i₀ a xo))
    have hext_mono_xo : ∀ a : α i₀,
        Monotone (fun xo ↦ extendProfile i₀ a xo) := by
      intro a xo₁ xo₂ hxo j
      rcases eq_or_ne j i₀ with rfl | hj
      · simp
      · simp [hj, hxo ⟨j, hj⟩]
    have hext_mono_a : ∀ xo : OtherTypes α i₀,
        Monotone (fun a ↦ extendProfile i₀ a xo) := by
      intro xo a₁ a₂ ha j
      rcases eq_or_ne j i₀ with rfl | hj
      · simpa using ha
      · simp [hj]
    have hF_anti : Antitone F := fun xo₁ xo₂ hxo ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hf (hext_mono_xo a hxo)) ((hP i₀).nonneg a)
    have hG_anti : Antitone G := fun xo₁ xo₂ hxo ↦ Finset.sum_le_sum fun a _ ↦
      mul_le_mul_of_nonneg_left (hg (hext_mono_xo a hxo)) ((hP i₀).nonneg a)
    have hfg_xo : ∀ xo, F xo * G xo ≤ H xo := fun xo ↦
      isProbDist_sum_mul_ge_of_antitone (hP i₀) (hf.comp_monotone (hext_mono_a xo))
        (hg.comp_monotone (hext_mono_a xo))
    have hrewrite : ∀ h : (∀ i, α i) → ℝ,
        (∑ x : ∀ i, α i, prodTypeDist P x * h x) =
          ∑ xo : OtherTypes α i₀,
            prodTypeDist P' xo *
              ∑ a : α i₀, P i₀ a * h (extendProfile i₀ a xo) := by
      intro h
      rw [sum_typeProfile_eq_sum_otherTypes i₀, Finset.sum_comm]
      refine Finset.sum_congr rfl fun xo _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [prodTypeDist_extendProfile]
      have hother : otherTypeDist P i₀ xo = prodTypeDist P' xo := rfl
      rw [hother]
      ring
    rw [hrewrite f, hrewrite g, hrewrite (fun x ↦ f x * g x)]
    have hIH := prodTypeDist_sum_mul_ge_of_antitone_aux n hcard' hP' hF_anti hG_anti
    refine hIH.trans (Finset.sum_le_sum fun xo _ ↦ ?_)
    exact mul_le_mul_of_nonneg_left (hfg_xo xo)
      (otherTypeDist_nonneg (fun j ↦ (hP j).nonneg) i₀ xo)

/-- **Finite-product FKG inequality** for `ProbabilityTheory.prodTypeDist`: if `P_i` is a finite
probability distribution on a linearly ordered finite type `α_i` for each `i : I`, and
`f, g : (∀ i, α i) → ℝ` are both antitone with respect to the coordinatewise order, then
`E[f] * E[g] ≤ E[f * g]`. -/
theorem prodTypeDist_sum_mul_ge_of_antitone {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, LinearOrder (α i)]
    {P : ∀ i, α i → ℝ} (hP : ∀ i, IsProbDist (P i))
    {f g : (∀ i, α i) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∑ x : ∀ i, α i, prodTypeDist P x * f x) *
      (∑ x : ∀ i, α i, prodTypeDist P x * g x) ≤
      ∑ x : ∀ i, α i, prodTypeDist P x * (f x * g x) :=
  prodTypeDist_sum_mul_ge_of_antitone_aux (Fintype.card I) rfl hP hf hg

/-- **Finite-product FKG inequality** for `ProbabilityTheory.prodPMF`: for independent `PMF`s
`P_i` on linearly ordered finite types `α_i` and antitone functions `f, g : (∀ i, α i) → ℝ`,
`E_{x ~ prodPMF P}[f x] * E_{x ~ prodPMF P}[g x] ≤ E_{x ~ prodPMF P}[f x * g x]`. -/
theorem prodPMF_sum_mul_ge_of_antitone {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, LinearOrder (α i)]
    (P : ∀ i, PMF (α i)) {f g : (∀ i, α i) → ℝ} (hf : Antitone f) (hg : Antitone g) :
    (∑ x : ∀ i, α i, (prodPMF P x).toReal * f x) *
      (∑ x : ∀ i, α i, (prodPMF P x).toReal * g x) ≤
      ∑ x : ∀ i, α i, (prodPMF P x).toReal * (f x * g x) := by
  simp_rw [toReal_prodPMF_apply]
  exact prodTypeDist_sum_mul_ge_of_antitone (fun i ↦ (P i).isProbDist_toProbDist) hf hg

end ProductFKG

end ProbabilityTheory
