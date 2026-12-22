module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted Finite-Product Probability and Symmetric Lovász Local Lemma

This module develops a self-contained real-valued probability calculus on finite dependent product
types `∀ a : α, β a` equipped with independent coordinate mass functions `w : ∀ a : α, β a → ℝ`,
establishing disjoint-support factorization, single-coordinate fiber conditioning, binomial tail
bounds over independent blocks, and the symmetric `4 p (d + 1) ≤ 1` Lovász Local Lemma.

## Main declarations

- `Metric.NaorNeiman.IsProbWeight`: nonnegativity and unit-sum predicate for coordinate weights
  `w : ∀ a : α, β a → ℝ`.
- `Metric.NaorNeiman.weightedPiProb`: product probability of a predicate on `∀ a : α, β a`.
- `Metric.NaorNeiman.weightedPiProb_and_eq_mul_of_disjoint_support`: product factorization for
  predicates depending on `A` and `Aᶜ`.
- `Metric.NaorNeiman.weightedPiProb_and_le_mul_of_update_bound`: single-coordinate conditional
  upper bound via `Function.update`.
- `Metric.NaorNeiman.weightedPiProb_card_filter_ge_le`: `(4 * p₀) ^ D₀` tail bound when at least
  `D₀` of `2 * D₀` independent coordinate blocks fail.
- `Metric.NaorNeiman.exists_forall_not_of_weightedPiProb_localLemma`: symmetric Lovász Local Lemma
  under `4 * p * (d + 1) ≤ 1`.

## References

* Haitz Sáez de Ocáriz Borde, Anastasis Kratsios, Marc T. Law, Xiaowen Dong, Michael Bronstein,
  *Neural Spacetimes for DAG Representation Learning*, arXiv:2408.13885 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators

namespace Metric.NaorNeiman

section BasicProb

/-- Coordinate weight family `w : ∀ a : α, β a → ℝ` defining a product probability distribution on
`∀ a : α, β a`: every weight is nonnegative and each fiber sums to `1`. -/
def IsProbWeight {α : Type*} {β : α → Type*} [∀ a, Fintype (β a)] (w : ∀ a : α, β a → ℝ) : Prop :=
  (∀ a b, 0 ≤ w a b) ∧ ∀ a, ∑ b : β a, w a b = 1

/-- Product weight `∏ a : α, w a (f a)` of a configuration `f : ∀ a : α, β a`. -/
noncomputable def configWeight {α : Type*} [Fintype α] {β : α → Type*}
    (w : ∀ a : α, β a → ℝ) (f : ∀ a : α, β a) : ℝ :=
  ∏ a : α, w a (f a)

/-- Explicit product formula for `configWeight`. -/
lemma configWeight_apply {α : Type*} [Fintype α] {β : α → Type*}
    (w : ∀ a : α, β a → ℝ) (f : ∀ a : α, β a) :
    configWeight w f = ∏ a : α, w a (f a) :=
  rfl

/-- Real-valued product probability of a predicate `P` on `∀ a : α, β a` under `w`. -/
noncomputable def weightedPiProb {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]
    (w : ∀ a : α, β a → ℝ) (P : (∀ a : α, β a) → Prop) : ℝ :=
  by classical exact ∑ f : (∀ a : α, β a), if P f then configWeight w f else 0

section WithFintype

variable {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]

lemma weightedPiProb_eq [DecidableEq α] (w : ∀ a : α, β a → ℝ)
    (P : (∀ a : α, β a) → Prop) [DecidablePred P] :
    weightedPiProb w P = ∑ f : (∀ a : α, β a), if P f then configWeight w f else 0 := by
  unfold weightedPiProb
  convert rfl

lemma configWeight_nonneg {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w) (f : ∀ a : α, β a) :
    0 ≤ configWeight w f :=
  Finset.prod_nonneg fun a _ ↦ hw.1 a (f a)

/-- Total product probability of `True` equals `1`. -/
@[simp]
theorem weightedPiProb_true {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w) :
    weightedPiProb w (fun _ ↦ True) = 1 := by
  classical
  rw [weightedPiProb_eq]
  simp only [↓reduceIte, configWeight]
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one fun a _ ↦ hw.2 a

/-- Product probability of `False` equals `0`. -/
@[simp]
theorem weightedPiProb_false (w : ∀ a : α, β a → ℝ) :
    weightedPiProb w (fun _ ↦ False) = 0 := by
  classical
  rw [weightedPiProb_eq]
  simp

/-- Product probability is nonnegative under nonnegative coordinate weights. -/
theorem weightedPiProb_nonneg {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    (P : (∀ a : α, β a) → Prop) : 0 ≤ weightedPiProb w P := by
  classical
  rw [weightedPiProb_eq]
  refine Finset.sum_nonneg fun f _ ↦ ?_
  split_ifs
  · exact configWeight_nonneg hw f
  · exact le_rfl

/-- Monotonicity of `weightedPiProb` with respect to pointwise implication. -/
theorem weightedPiProb_mono {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    {P Q : (∀ a : α, β a) → Prop} (h : ∀ f, P f → Q f) :
    weightedPiProb w P ≤ weightedPiProb w Q := by
  classical
  rw [weightedPiProb_eq, weightedPiProb_eq]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  by_cases hP : P f
  · simp [hP, h f hP]
  · simp only [hP, ↓reduceIte]
    split_ifs
    · exact configWeight_nonneg hw f
    · exact le_rfl

/-- Equivalence congruence for `weightedPiProb`. -/
theorem weightedPiProb_congr {w : ∀ a : α, β a → ℝ}
    {P Q : (∀ a : α, β a) → Prop} (h : ∀ f, P f ↔ Q f) :
    weightedPiProb w P = weightedPiProb w Q := by
  classical
  rw [weightedPiProb_eq, weightedPiProb_eq]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  simp [h f]

/-- Complement-difference identity `P(¬ P ∧ Q) = P(Q) - P(P ∧ Q)`. -/
theorem weightedPiProb_not_and (w : ∀ a : α, β a → ℝ)
    (P Q : (∀ a : α, β a) → Prop) :
    weightedPiProb w (fun f ↦ ¬ P f ∧ Q f) =
      weightedPiProb w Q - weightedPiProb w (fun f ↦ P f ∧ Q f) := by
  classical
  rw [weightedPiProb_eq, weightedPiProb_eq, weightedPiProb_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  by_cases hP : P f <;> by_cases hQ : Q f <;> simp [hP, hQ]

/-- Binary union bound `P(P ∨ Q) ≤ P(P) + P(Q)`. -/
theorem weightedPiProb_or_le {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    (P Q : (∀ a : α, β a) → Prop) :
    weightedPiProb w (fun f ↦ P f ∨ Q f) ≤ weightedPiProb w P + weightedPiProb w Q := by
  classical
  rw [weightedPiProb_eq, weightedPiProb_eq, weightedPiProb_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun f _ ↦ ?_
  have hcw := configWeight_nonneg hw f
  by_cases hP : P f <;> by_cases hQ : Q f
  · simp [hP, hQ]; linarith
  · simp [hP, hQ]
  · simp [hP, hQ]
  · simp [hP, hQ]

/-- Finite union bound over a `Finset`: `P(∃ i ∈ s, P i) ≤ ∑ i ∈ s, P(P i)`. -/
theorem weightedPiProb_exists_mem_le {ι : Type*} {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    (s : Finset ι) (P : ι → (∀ a : α, β a) → Prop) :
    weightedPiProb w (fun f ↦ ∃ i ∈ s, P i f) ≤ ∑ i ∈ s, weightedPiProb w (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ t hi₀ ih =>
    have hcongr : weightedPiProb w (fun f ↦ ∃ i ∈ insert i₀ t, P i f) =
        weightedPiProb w (fun f ↦ P i₀ f ∨ ∃ i ∈ t, P i f) :=
      weightedPiProb_congr fun f ↦ by simp
    have hor := weightedPiProb_or_le hw (P i₀) (fun f ↦ ∃ i ∈ t, P i f)
    rw [hcongr, Finset.sum_insert hi₀]
    linarith

/-- Pairwise disjoint additivity over a `Finset`: if `P i f` and `P j f` never hold together for
distinct `i, j ∈ s`, then `P(∃ i ∈ s, P i) = ∑ i ∈ s, P(P i)`. -/
theorem weightedPiProb_exists_mem_eq_sum_of_disjoint {ι : Type*} (w : ∀ a : α, β a → ℝ)
    (s : Finset ι) (P : ι → (∀ a : α, β a) → Prop)
    (hdisj : ∀ f, ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i f → ¬ P j f) :
    weightedPiProb w (fun f ↦ ∃ i ∈ s, P i f) = ∑ i ∈ s, weightedPiProb w (P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ t hi₀ ih =>
    have ht_disj : ∀ f, ∀ i ∈ t, ∀ j ∈ t, i ≠ j → P i f → ¬ P j f := fun f i hi j hj hne ↦
      hdisj f i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hne
    rw [Finset.sum_insert hi₀, ← ih ht_disj, weightedPiProb_eq, weightedPiProb_eq,
      weightedPiProb_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    by_cases h0 : P i₀ f
    · have ht_false : ¬ ∃ i ∈ t, P i f := by
        rintro ⟨i, hi, hPi⟩
        exact hdisj f i₀ (Finset.mem_insert_self i₀ t) i (Finset.mem_insert_of_mem hi)
          (fun h ↦ hi₀ (h ▸ hi)) h0 hPi
      simp [h0, ht_false]
    · by_cases ht : ∃ i ∈ t, P i f <;> simp [h0, ht]

/-- Strict positivity of `weightedPiProb w P` implies the existence of a witness `f` with `P f`. -/
theorem exists_of_weightedPiProb_pos {w : ∀ a : α, β a → ℝ} {P : (∀ a : α, β a) → Prop}
    (hpos : 0 < weightedPiProb w P) : ∃ f : ∀ a : α, β a, P f := by
  by_contra hno
  push Not at hno
  have hzero : weightedPiProb w P = 0 := by
    rw [weightedPiProb_congr (Q := fun _ ↦ False) fun f ↦ ⟨fun h ↦ hno f h, False.elim⟩,
      weightedPiProb_false]
  linarith

end WithFintype

end BasicProb

section SplittingAndConditioning

private def splitDepPiEquiv {α : Type*} [DecidableEq α] {β : α → Type*} (A : Finset α) :
    (∀ a : α, β a) ≃ (∀ a : {a : α // a ∈ A}, β a.val) × (∀ a : {a : α // a ∉ A}, β a.val) where
  toFun f := (fun a ↦ f a.val, fun a ↦ f a.val)
  invFun p a := if ha : a ∈ A then p.1 ⟨a, ha⟩ else p.2 ⟨a, ha⟩
  left_inv f := by
    funext a
    by_cases ha : a ∈ A <;> simp [ha]
  right_inv p := by
    rcases p with ⟨p₁, p₂⟩
    apply Prod.ext <;> funext ⟨a, ha⟩ <;> simp [ha]

private lemma configWeight_splitDepPiEquiv_symm {α : Type*} [Fintype α] [DecidableEq α]
    {β : α → Type*} (w : ∀ a : α, β a → ℝ) (A : Finset α)
    (p₁ : ∀ a : {a : α // a ∈ A}, β a.val) (p₂ : ∀ a : {a : α // a ∉ A}, β a.val) :
    configWeight w ((splitDepPiEquiv A).symm (p₁, p₂)) =
      (∏ a : {a : α // a ∈ A}, w a.val (p₁ a)) *
        (∏ a : {a : α // a ∉ A}, w a.val (p₂ a)) := by
  unfold configWeight
  rw [← Finset.prod_sdiff (Finset.subset_univ A), mul_comm]
  congr 1
  · rw [← Finset.prod_coe_sort A]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [splitDepPiEquiv, a.property]
  · rw [Finset.prod_subtype (Finset.univ \ A) (p := fun a ↦ a ∉ A) (fun _ ↦ by simp)
      (fun a ↦ w a ((splitDepPiEquiv A).symm (p₁, p₂) a))]
    refine Finset.prod_congr rfl fun a _ ↦ ?_
    simp [splitDepPiEquiv, a.property]

variable {α : Type*} [Fintype α] {β : α → Type*} [∀ a, Fintype (β a)]

/-- Disjoint-support product factorization: if `P` depends only on `A` and `Q` depends only on
`Aᶜ`, then `weightedPiProb w (P ∧ Q) = weightedPiProb w P * weightedPiProb w Q`. -/
theorem weightedPiProb_and_eq_mul_of_disjoint_support
    {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w) (A : Finset α)
    (P Q : (∀ a : α, β a) → Prop)
    (hP : ∀ f g, (∀ a ∈ A, f a = g a) → (P f ↔ P g))
    (hQ : ∀ f g, (∀ a, a ∉ A → f a = g a) → (Q f ↔ Q g)) :
    weightedPiProb w (fun f ↦ P f ∧ Q f) = weightedPiProb w P * weightedPiProb w Q := by
  classical
  let e := splitDepPiEquiv (β := β) A
  let w₁ : ∀ a : {a : α // a ∈ A}, β a.val → ℝ := fun a b ↦ w a.val b
  let w₂ : ∀ a : {a : α // a ∉ A}, β a.val → ℝ := fun a b ↦ w a.val b
  have hw₁_sum : ∑ p₁ : (∀ a : {a : α // a ∈ A}, β a.val), ∏ a, w₁ a (p₁ a) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ ↦ hw.2 a.val
  have hw₂_sum : ∑ p₂ : (∀ a : {a : α // a ∉ A}, β a.val), ∏ a, w₂ a (p₂ a) = 1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ ↦ hw.2 a.val
  let P₁ : (∀ a : {a : α // a ∈ A}, β a.val) → Prop :=
    fun p₁ ↦ ∃ f : ∀ a, β a, (∀ a : {a // a ∈ A}, f a.val = p₁ a) ∧ P f
  let Q₂ : (∀ a : {a : α // a ∉ A}, β a.val) → Prop :=
    fun p₂ ↦ ∃ f : ∀ a, β a, (∀ a : {a // a ∉ A}, f a.val = p₂ a) ∧ Q f
  have hP_iff : ∀ p₁ p₂, P (e.symm (p₁, p₂)) ↔ P₁ p₁ := by
    intro p₁ p₂
    constructor
    · intro h
      exact ⟨e.symm (p₁, p₂), fun a ↦ by simp [e, splitDepPiEquiv, a.property], h⟩
    · rintro ⟨g, hg, hPg⟩
      refine (hP g _ fun a ha ↦ ?_).mp hPg
      simpa [e, splitDepPiEquiv, ha] using hg ⟨a, ha⟩
  have hQ_iff : ∀ p₁ p₂, Q (e.symm (p₁, p₂)) ↔ Q₂ p₂ := by
    intro p₁ p₂
    constructor
    · intro h
      exact ⟨e.symm (p₁, p₂), fun a ↦ by simp [e, splitDepPiEquiv, a.property], h⟩
    · rintro ⟨g, hg, hQg⟩
      refine (hQ g _ fun a ha ↦ ?_).mp hQg
      simpa [e, splitDepPiEquiv, ha] using hg ⟨a, ha⟩
  have hcalc_PQ : weightedPiProb w (fun f ↦ P f ∧ Q f) =
      (∑ p₁, if P₁ p₁ then ∏ a, w₁ a (p₁ a) else 0) *
        (∑ p₂, if Q₂ p₂ then ∏ a, w₂ a (p₂ a) else 0) := by
    rw [weightedPiProb_eq]
    rw [Fintype.sum_equiv e _ (fun p ↦ if P (e.symm p) ∧ Q (e.symm p) then
      configWeight w (e.symm p) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    rw [hP_iff, hQ_iff, configWeight_splitDepPiEquiv_symm]
    by_cases hp : P₁ p₁ <;> by_cases hq : Q₂ p₂ <;> simp [hp, hq, w₁, w₂]
  have hcalc_P : weightedPiProb w P = ∑ p₁, if P₁ p₁ then ∏ a, w₁ a (p₁ a) else 0 := by
    rw [weightedPiProb_eq]
    rw [Fintype.sum_equiv e _ (fun p ↦ if P (e.symm p) then
      configWeight w (e.symm p) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    have hinner : (∑ p₂ : (∀ a : {a : α // a ∉ A}, β a.val),
        if P (e.symm (p₁, p₂)) then configWeight w (e.symm (p₁, p₂)) else 0) =
        (if P₁ p₁ then ∏ a, w₁ a (p₁ a) else 0) *
          ∑ p₂ : (∀ a : {a : α // a ∉ A}, β a.val), ∏ a, w₂ a (p₂ a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [hP_iff, configWeight_splitDepPiEquiv_symm]
      by_cases hp : P₁ p₁ <;> simp [hp, w₁, w₂]
    rw [hinner, hw₂_sum, mul_one]
  have hcalc_Q : weightedPiProb w Q = ∑ p₂, if Q₂ p₂ then ∏ a, w₂ a (p₂ a) else 0 := by
    rw [weightedPiProb_eq]
    rw [Fintype.sum_equiv e _ (fun p ↦ if Q (e.symm p) then
      configWeight w (e.symm p) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    have hinner : (∑ p₁ : (∀ a : {a : α // a ∈ A}, β a.val),
        if Q (e.symm (p₁, p₂)) then configWeight w (e.symm (p₁, p₂)) else 0) =
        (∑ p₁ : (∀ a : {a : α // a ∈ A}, β a.val), ∏ a, w₁ a (p₁ a)) *
          (if Q₂ p₂ then ∏ a, w₂ a (p₂ a) else 0) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
      rw [hQ_iff, configWeight_splitDepPiEquiv_symm]
      by_cases hq : Q₂ p₂ <;> simp [hq, w₁, w₂]
    rw [hinner, hw₁_sum, one_mul]
  rw [hcalc_PQ, hcalc_P, hcalc_Q]

/-- Single-coordinate marginal identity: if `P f ↔ p (f a₀)`, then `weightedPiProb w P` equals the
1D marginal sum `∑ b : β a₀, if p b then w a₀ b else 0`. -/
theorem weightedPiProb_coord {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    (a₀ : α) (p : β a₀ → Prop) [DecidablePred p] :
    weightedPiProb w (fun f ↦ p (f a₀)) = ∑ b : β a₀, if p b then w a₀ b else 0 := by
  classical
  let e := splitDepPiEquiv (β := β) ({a₀} : Finset α)
  let w₂ : ∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val → ℝ := fun a b ↦ w a.val b
  have hw₂_sum : ∑ p₂ : (∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val), ∏ a, w₂ a (p₂ a) =
    1 := by
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun a _ ↦ hw.2 a.val
  rw [weightedPiProb_eq]
  rw [Fintype.sum_equiv e _ (fun q ↦ if p (e.symm q a₀) then
    configWeight w (e.symm q) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type]
  have heq1 : ∀ p₁ : (∀ a : {a : α // a ∈ ({a₀} : Finset α)}, β a.val),
      (∑ p₂, if p (e.symm (p₁, p₂) a₀) then configWeight w (e.symm (p₁, p₂)) else 0) =
        if p (p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩) then
          w a₀ (p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩) else 0 := by
    intro p₁
    have hprod1 : (∏ a : {a : α // a ∈ ({a₀} : Finset α)}, w a.val (p₁ a)) =
        w a₀ (p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩) := by
      rw [Fintype.prod_unique]
      rfl
    have happly : ∀ p₂, e.symm (p₁, p₂) a₀ = p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩ := fun p₂ ↦ by
      simp [e, splitDepPiEquiv]
    have hsum : (∑ p₂ : (∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val),
        if p (e.symm (p₁, p₂) a₀) then configWeight w (e.symm (p₁, p₂)) else 0) =
        (if p (p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩) then
          w a₀ (p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩) else 0) *
          ∑ p₂ : (∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val), ∏ a, w₂ a (p₂ a) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [happly, configWeight_splitDepPiEquiv_symm, hprod1]
      by_cases hp : p (p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩) <;> simp [hp, w₂]
    rw [hsum, hw₂_sum, mul_one]
  simp_rw [heq1]
  let e₁ : (∀ a : {a : α // a ∈ ({a₀} : Finset α)}, β a.val) ≃ β a₀ :=
    { toFun := fun p₁ ↦ p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩
      invFun := fun b a ↦ (Finset.mem_singleton.mp a.property).symm ▸ b
      left_inv := fun p₁ ↦ by
        funext ⟨a, ha⟩
        rcases Finset.mem_singleton.mp ha with rfl
        rfl
      right_inv := fun _ ↦ rfl }
  exact Fintype.sum_equiv e₁ _ _ fun _ ↦ rfl

/-- Single-coordinate fiber upper bound: if `Q` does not depend on coordinate `a₀` and, for every
`f` satisfying `Q f`, the conditional `a₀`-fiber weight of `P (Function.update f a₀ ·)` is at most
`c`, then `weightedPiProb w (P ∧ Q) ≤ c * weightedPiProb w Q`. -/
theorem weightedPiProb_and_le_mul_of_update_bound [DecidableEq α]
    {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w) (a₀ : α)
    (P Q : (∀ a : α, β a) → Prop) [DecidablePred P] {c : ℝ}
    (hQ : ∀ f b, Q (Function.update f a₀ b) ↔ Q f)
    (hc : ∀ f, Q f → (∑ b : β a₀, if P (Function.update f a₀ b) then w a₀ b else 0) ≤ c) :
    weightedPiProb w (fun f ↦ P f ∧ Q f) ≤ c * weightedPiProb w Q := by
  classical
  let e := splitDepPiEquiv (β := β) ({a₀} : Finset α)
  let e₁ : β a₀ ≃ (∀ a : {a : α // a ∈ ({a₀} : Finset α)}, β a.val) :=
    { toFun := fun b a ↦ (Finset.mem_singleton.mp a.property).symm ▸ b
      invFun := fun p₁ ↦ p₁ ⟨a₀, Finset.mem_singleton_self a₀⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun p₁ ↦ by
        funext ⟨a, ha⟩
        rcases Finset.mem_singleton.mp ha with rfl
        rfl }
  have hprod1 : ∀ b : β a₀,
      (∏ a : {a : α // a ∈ ({a₀} : Finset α)}, w a.val (e₁ b a)) = w a₀ b := fun b ↦ by
    rw [Fintype.prod_unique]
    change w a₀ (e₁ b ⟨a₀, Finset.mem_singleton_self a₀⟩) = w a₀ b
    rfl
  have hupd : ∀ (b₀ b : β a₀) (p₂ : ∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val),
      Function.update (e.symm (e₁ b₀, p₂)) a₀ b = e.symm (e₁ b, p₂) := by
    intro b₀ b p₂
    funext a
    by_cases ha : a = a₀
    · subst ha
      simp [e, e₁, splitDepPiEquiv]
    · simp [Function.update, ha, e, splitDepPiEquiv]
  by_cases hne : Nonempty (β a₀)
  · obtain ⟨b₀⟩ := hne
    have hLHS : weightedPiProb w (fun f ↦ P f ∧ Q f) =
        ∑ p₂ : (∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val),
          (if Q (e.symm (e₁ b₀, p₂)) then
            ∑ b : β a₀, if P (Function.update (e.symm (e₁ b₀, p₂)) a₀ b) then w a₀ b else 0
          else 0) * ∏ a, w a.val (p₂ a) := by
      rw [weightedPiProb_eq]
      rw [Fintype.sum_equiv e _ (fun q ↦ if P (e.symm q) ∧ Q (e.symm q) then
        configWeight w (e.symm q) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Fintype.sum_equiv e₁.symm _ (fun b ↦ if P (e.symm (e₁ b, p₂)) ∧ Q (e.symm (e₁ b, p₂)) then
        configWeight w (e.symm (e₁ b, p₂)) else 0) (fun _ ↦ by simp)]
      have hQ_eq : ∀ b : β a₀, Q (e.symm (e₁ b, p₂)) ↔ Q (e.symm (e₁ b₀, p₂)) := fun b ↦ by
        rw [← hupd b₀ b p₂, hQ]
      by_cases hQp : Q (e.symm (e₁ b₀, p₂))
      · simp only [hQp, ↓reduceIte, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [← hupd b₀ b p₂]
        have hQb : Q (Function.update (e.symm (e₁ b₀, p₂)) a₀ b) := (hQ _ _).mpr hQp
        rw [hupd b₀ b p₂] at hQb ⊢
        rw [configWeight_splitDepPiEquiv_symm, hprod1]
        by_cases hPb : P (e.symm (e₁ b, p₂)) <;> simp [hPb, hQb]
      · simp only [hQp, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hQb : ¬ Q (e.symm (e₁ b, p₂)) := fun h ↦ hQp ((hQ_eq b).mp h)
        simp [hQb]
    have hRHS : weightedPiProb w Q =
        ∑ p₂ : (∀ a : {a : α // a ∉ ({a₀} : Finset α)}, β a.val),
          if Q (e.symm (e₁ b₀, p₂)) then ∏ a, w a.val (p₂ a) else 0 := by
      rw [weightedPiProb_eq]
      rw [Fintype.sum_equiv e _ (fun q ↦ if Q (e.symm q) then
        configWeight w (e.symm q) else 0) (fun _ ↦ by simp), Fintype.sum_prod_type, Finset.sum_comm]
      refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
      rw [Fintype.sum_equiv e₁.symm _ (fun b ↦ if Q (e.symm (e₁ b, p₂)) then
        configWeight w (e.symm (e₁ b, p₂)) else 0) (fun _ ↦ by simp)]
      have hQ_eq : ∀ b : β a₀, Q (e.symm (e₁ b, p₂)) ↔ Q (e.symm (e₁ b₀, p₂)) := fun b ↦ by
        rw [← hupd b₀ b p₂, hQ]
      by_cases hQp : Q (e.symm (e₁ b₀, p₂))
      · simp only [hQp, ↓reduceIte]
        have hsum_w : (∑ b : β a₀, if Q (e.symm (e₁ b, p₂)) then
            configWeight w (e.symm (e₁ b, p₂)) else 0) =
            (∑ b : β a₀, w a₀ b) * ∏ a, w a.val (p₂ a) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          have hQb : Q (e.symm (e₁ b, p₂)) := (hQ_eq b).mpr hQp
          rw [configWeight_splitDepPiEquiv_symm, hprod1]
          simp [hQb]
        rw [hsum_w, hw.2 a₀, one_mul]
      · simp only [hQp, ↓reduceIte]
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have hQb : ¬ Q (e.symm (e₁ b, p₂)) := fun h ↦ hQp ((hQ_eq b).mp h)
        simp [hQb]
    rw [hLHS, hRHS, Finset.mul_sum]
    refine Finset.sum_le_sum fun p₂ _ ↦ ?_
    have hw2_nonneg : 0 ≤ ∏ a : {a : α // a ∉ ({a₀} : Finset α)}, w a.val (p₂ a) :=
      Finset.prod_nonneg fun a _ ↦ hw.1 a.val (p₂ a)
    by_cases hQp : Q (e.symm (e₁ b₀, p₂))
    · simp only [hQp, ↓reduceIte]
      exact mul_le_mul_of_nonneg_right (hc _ hQp) hw2_nonneg
    · simp [hQp]
  · rw [not_nonempty_iff] at hne
    have h0 := hw.2 a₀
    simp at h0

end SplittingAndConditioning

section BinomialBlockBound

/-- Product intersection bound over independent coordinate blocks: if `failBlock k` depends only on
coordinates with first component `k` and has probability at most `p₀ ≥ 0`, then for any `T`, the
probability that `failBlock k` holds for all `k ∈ T` is at most `p₀ ^ T.card`. -/
theorem weightedPiProb_forall_mem_le_pow {γ : Type*} [Fintype γ]
    {D : ℕ} {β : Fin D × γ → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a : Fin D × γ, β a → ℝ} (hw : IsProbWeight w)
    (failBlock : Fin D → (∀ a : Fin D × γ, β a) → Prop)
    (hloc : ∀ k f g, (∀ y : γ, f (k, y) = g (k, y)) → (failBlock k f ↔ failBlock k g))
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hprob : ∀ k, weightedPiProb w (failBlock k) ≤ p₀)
    (T : Finset (Fin D)) :
    weightedPiProb w (fun f ↦ ∀ k ∈ T, failBlock k f) ≤ p₀ ^ T.card := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    rw [Finset.card_empty, pow_zero,
      weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp, weightedPiProb_true hw]
  | @insert k₀ S hk₀ ih =>
    let A : Finset (Fin D × γ) := ({k₀} : Finset (Fin D)) ×ˢ (Finset.univ : Finset γ)
    have hcongr : weightedPiProb w (fun f ↦ ∀ k ∈ insert k₀ S, failBlock k f) =
        weightedPiProb w (fun f ↦ failBlock k₀ f ∧ ∀ k ∈ S, failBlock k f) :=
      weightedPiProb_congr fun f ↦ Finset.forall_mem_insert k₀ S (failBlock · f)
    have hindep := weightedPiProb_and_eq_mul_of_disjoint_support hw A
      (failBlock k₀) (fun f ↦ ∀ k ∈ S, failBlock k f)
      (fun f g hfg ↦ hloc k₀ f g fun y ↦ hfg (k₀, y) (by simp [A]))
      (fun f g hfg ↦ forall₂_congr fun k hk ↦ hloc k f g fun y ↦
        hfg (k, y) (by
          simp only [A, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ, and_true]
          exact fun h ↦ hk₀ (h ▸ hk)))
    rw [hcongr, hindep, Finset.card_insert_of_notMem hk₀, pow_succ']
    exact mul_le_mul (hprob k₀) ih (weightedPiProb_nonneg hw _) hp₀

/-- Large-deviation union bound across `2 * D₀` independent coordinate blocks: if each block fails
with probability at most `p₀ ≥ 0`, then the probability that at least `D₀` blocks fail is at most
`(4 * p₀) ^ D₀`. -/
theorem weightedPiProb_card_filter_ge_le {γ : Type*} [Fintype γ]
    {D₀ : ℕ} {β : Fin (2 * D₀) × γ → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a : Fin (2 * D₀) × γ, β a → ℝ} (hw : IsProbWeight w)
    (failBlock : Fin (2 * D₀) → (∀ a : Fin (2 * D₀) × γ, β a) → Prop)
    [∀ k, DecidablePred (failBlock k)]
    (hloc : ∀ k f g, (∀ y : γ, f (k, y) = g (k, y)) → (failBlock k f ↔ failBlock k g))
    {p₀ : ℝ} (hp₀ : 0 ≤ p₀) (hprob : ∀ k, weightedPiProb w (failBlock k) ≤ p₀) :
    weightedPiProb w (fun f ↦ D₀ ≤ (Finset.univ.filter fun k ↦ failBlock k f).card) ≤
      (4 * p₀) ^ D₀ := by
  let subs : Finset (Finset (Fin (2 * D₀))) :=
    (Finset.univ : Finset (Fin (2 * D₀))).powersetCard D₀
  have himp : ∀ f, D₀ ≤ (Finset.univ.filter fun k ↦ failBlock k f).card →
      ∃ T ∈ subs, ∀ k ∈ T, failBlock k f := by
    intro f hcard
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hcard
    refine ⟨T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hT_card⟩, fun k hk ↦ ?_⟩
    exact (Finset.mem_filter.mp (hT_sub hk)).2
  have hcard_subs : (subs.card : ℝ) ≤ 4 ^ D₀ := by
    have hsub : subs ⊆ (Finset.univ : Finset (Fin (2 * D₀))).powerset := fun T hT ↦
      Finset.mem_powerset.mpr (Finset.mem_powersetCard.mp hT).1
    have hle : subs.card ≤ 2 ^ (2 * D₀) := by
      simpa [Finset.card_powerset, Fintype.card_fin] using Finset.card_le_card hsub
    have hpow : (2 : ℕ) ^ (2 * D₀) = 4 ^ D₀ := by rw [pow_mul]; norm_num
    rw [hpow] at hle
    exact_mod_cast hle
  calc weightedPiProb w (fun f ↦ D₀ ≤ (Finset.univ.filter fun k ↦ failBlock k f).card)
      ≤ weightedPiProb w (fun f ↦ ∃ T ∈ subs, ∀ k ∈ T, failBlock k f) :=
        weightedPiProb_mono hw himp
    _ ≤ ∑ T ∈ subs, weightedPiProb w (fun f ↦ ∀ k ∈ T, failBlock k f) :=
        weightedPiProb_exists_mem_le hw subs _
    _ ≤ ∑ _T ∈ subs, p₀ ^ D₀ := by
        refine Finset.sum_le_sum fun T hT ↦ ?_
        have hTc : T.card = D₀ := (Finset.mem_powersetCard.mp hT).2
        simpa [hTc] using weightedPiProb_forall_mem_le_pow hw failBlock hloc hp₀ hprob T
    _ = (subs.card : ℝ) * p₀ ^ D₀ := by simp
    _ ≤ 4 ^ D₀ * p₀ ^ D₀ := mul_le_mul_of_nonneg_right hcard_subs (pow_nonneg hp₀ D₀)
    _ = (4 * p₀) ^ D₀ := (mul_pow 4 p₀ D₀).symm

end BinomialBlockBound

section SymmetricLocalLemma

private lemma one_sub_pow_ge_one_sub_mul {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1) (d : ℕ) :
    1 - (d : ℝ) * x ≤ (1 - x) ^ d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, Nat.cast_add, Nat.cast_one]
    have h1mx : 0 ≤ 1 - x := by linarith
    have hmul : (1 - (d : ℝ) * x) * (1 - x) ≤ (1 - x) ^ d * (1 - x) :=
      mul_le_mul_of_nonneg_right ih h1mx
    have hexp : (1 - (d : ℝ) * x) * (1 - x) = 1 - ((d : ℝ) + 1) * x + (d : ℝ) * x ^ 2 := by ring
    have hdx2 : 0 ≤ (d : ℝ) * x ^ 2 := by positivity
    linarith

private lemma prod_const_le_prod {I : Type*} (s : Finset I) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {d : ℕ} (hd : s.card ≤ d) : c ^ d ≤ ∏ _j ∈ s, c := by
  rw [Finset.prod_const]
  exact pow_le_pow_of_le_one hc0 hc1 hd

private lemma prod_unit_le_one {I : Type*} (s : Finset I) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    ∏ _j ∈ s, c ≤ 1 := by
  rw [Finset.prod_const]
  exact pow_le_one₀ hc0 hc1

/-- **Symmetric Variable-Model Lovász Local Lemma** (`4 p (d + 1) ≤ 1`):
on a finite product space `∀ a : α, β a` with coordinate probability weights `w`, if each bad event
`bad i` (`i : I`) depends only on `supp i : Finset α`, overlaps in support with at most `d` other
events `j ≠ i`, and satisfies `weightedPiProb w (bad i) ≤ p` where `0 ≤ p` and
`4 * p * (d + 1) ≤ 1`, then there exists `f : ∀ a : α, β a` avoiding all bad events simultaneously
(`∀ i : I, ¬ bad i f`). -/
theorem exists_forall_not_of_weightedPiProb_localLemma {α I : Type*}
    [Fintype α] [DecidableEq α] [Fintype I] [DecidableEq I]
    {β : α → Type*} [∀ a, Fintype (β a)]
    {w : ∀ a : α, β a → ℝ} (hw : IsProbWeight w)
    (supp : I → Finset α)
    (bad : I → (∀ a : α, β a) → Prop)
    {d : ℕ} {p : ℝ}
    (hloc : ∀ i f g, (∀ a ∈ supp i, f a = g a) → (bad i f ↔ bad i g))
    (hdeg : ∀ i : I,
      (Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)).card ≤ d)
    (hp0 : 0 ≤ p)
    (hcrit : 4 * p * ((d : ℝ) + 1) ≤ 1)
    (hprob : ∀ i : I, weightedPiProb w (bad i) ≤ p) :
    ∃ f : ∀ a : α, β a, ∀ i : I, ¬ bad i f := by
  let x : ℝ := 2 * p
  have hx0 : 0 ≤ x := by positivity
  have hx_le_half : x ≤ 1 / 2 := by
    have hd_nonneg : (0 : ℝ) ≤ d := Nat.cast_nonneg d
    nlinarith
  have hx1 : x < 1 := by linarith
  have h1mx_pos : 0 < 1 - x := by linarith
  have h1mx_le_one : 1 - x ≤ 1 := by linarith
  let dep : I → Finset I := fun i ↦
    Finset.univ.filter fun j : I ↦ j ≠ i ∧ ¬ Disjoint (supp i) (supp j)
  have hp_le_lll : ∀ i : I, p ≤ x * ∏ _j ∈ dep i, (1 - x) := by
    intro i
    have hbern : 1 / 2 ≤ (1 - x) ^ d := by
      have h1 := one_sub_pow_ge_one_sub_mul hx0 hx1.le d
      have hdx : (d : ℝ) * x ≤ 1 / 2 := by
        dsimp [x]
        nlinarith
      linarith
    have hprod : (1 - x) ^ d ≤ ∏ _j ∈ dep i, (1 - x) :=
      prod_const_le_prod (dep i) h1mx_pos.le h1mx_le_one (hdeg i)
    have half_le : 1 / 2 ≤ ∏ _j ∈ dep i, (1 - x) := hbern.trans hprod
    calc p = x * (1 / 2) := by ring
      _ ≤ x * ∏ _j ∈ dep i, (1 - x) := mul_le_mul_of_nonneg_left half_le hx0
  let good : Finset I → (∀ a : α, β a) → Prop := fun S f ↦ ∀ j ∈ S, ¬ bad j f
  have hmain : ∀ n : ℕ, ∀ S : Finset I, S.card ≤ n →
      (∀ T ⊆ S, (∏ _j ∈ S \ T, (1 - x)) * weightedPiProb w (good T) ≤
        weightedPiProb w (good S)) ∧
      (∀ i ∉ S, weightedPiProb w (fun f ↦ bad i f ∧ good S f) ≤
        x * weightedPiProb w (good S)) := by
    intro n
    induction n with
    | zero =>
      intro S hScard
      have hSempty : S = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hScard)
      subst hSempty
      refine ⟨fun T hT ↦ ?_, fun i _ ↦ ?_⟩
      · rw [Finset.subset_empty.mp hT]
        simp
      · have hgood_empty : weightedPiProb w (good ∅) = 1 := by
          rw [weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp [good],
            weightedPiProb_true hw]
        have hbad_eq : weightedPiProb w (fun f ↦ bad i f ∧ good ∅ f) =
            weightedPiProb w (bad i) :=
          weightedPiProb_congr fun f ↦ by simp [good]
        rw [hgood_empty, hbad_eq, mul_one]
        have h1 : x * ∏ _j ∈ dep i, (1 - x) ≤ x * 1 :=
          mul_le_mul_of_nonneg_left (prod_unit_le_one (dep i) h1mx_pos.le h1mx_le_one) hx0
        linarith [hprob i, hp_le_lll i]
    | succ n ih =>
      intro S hScard
      rcases S.eq_empty_or_nonempty with rfl | _hSne
      · exact ih ∅ (Nat.zero_le n)
      · have hpart1 : ∀ T ⊆ S, (∏ _j ∈ S \ T, (1 - x)) * weightedPiProb w (good T) ≤
            weightedPiProb w (good S) := by
          intro T hTS
          by_cases hTeq : T = S
          · subst hTeq
            simp
          · have hdiff_ne : (S \ T).Nonempty :=
              Finset.ne_empty_iff_nonempty.mp (Finset.sdiff_eq_empty_iff_subset.not.mpr fun h ↦
                hTeq (Finset.Subset.antisymm hTS h))
            obtain ⟨b, hb⟩ := hdiff_ne
            have hbS : b ∈ S := (Finset.mem_sdiff.mp hb).1
            have hbT : b ∉ T := (Finset.mem_sdiff.mp hb).2
            let S' := S.erase b
            have hS'card : S'.card ≤ n := by
              have hpos : 0 < S.card := Finset.card_pos.mpr ⟨b, hbS⟩
              have hcard : S'.card = S.card - 1 := Finset.card_erase_of_mem hbS
              omega
            have hTS' : T ⊆ S' := fun y hy ↦
              Finset.mem_erase.mpr ⟨fun hyb ↦ hbT (hyb ▸ hy), hTS hy⟩
            have hbS' : b ∉ S' := Finset.notMem_erase b S
            obtain ⟨ih_prod, ih_cond⟩ := ih S' hS'card
            have hgood_S : weightedPiProb w (good S) =
                weightedPiProb w (good S') -
                  weightedPiProb w (fun f ↦ bad b f ∧ good S' f) := by
              have hcongr : weightedPiProb w (good S) =
                  weightedPiProb w (fun f ↦ ¬ bad b f ∧ good S' f) := by
                refine weightedPiProb_congr fun f ↦ ?_
                have hins : insert b S' = S := Finset.insert_erase hbS
                rw [← hins]
                exact Finset.forall_mem_insert b S' (fun j ↦ ¬ bad j f)
              rw [hcongr, weightedPiProb_not_and]
            have hsdiff_eq : S \ T = insert b (S' \ T) := by
              ext y
              simp only [S', Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              constructor
              · rintro ⟨hyS, hyT⟩
                by_cases hyb : y = b
                · exact Or.inl hyb
                · exact Or.inr ⟨⟨hyb, hyS⟩, hyT⟩
              · rintro (rfl | ⟨⟨_, hyS⟩, hyT⟩)
                · exact ⟨hbS, hbT⟩
                · exact ⟨hyS, hyT⟩
            have hbsdiff : b ∉ S' \ T := fun h ↦ hbS' (Finset.mem_sdiff.mp h).1
            rw [hsdiff_eq, Finset.prod_insert hbsdiff, mul_assoc]
            have hstep1 : (1 - x) * weightedPiProb w (good S') ≤ weightedPiProb w (good S) := by
              linarith [hgood_S, ih_cond b hbS']
            exact (mul_le_mul_of_nonneg_left (ih_prod T hTS') h1mx_pos.le).trans hstep1
        refine ⟨hpart1, fun i hiS ↦ ?_⟩
        let S₁ := S ∩ dep i
        let S₂ := S \ dep i
        have hS₂_sub : S₂ ⊆ S := Finset.sdiff_subset
        have hS_sdiff : S \ S₂ = S₁ := by
          ext y
          simp only [S₁, S₂, Finset.mem_sdiff, Finset.mem_inter]
          tauto
        have hS₂_disj : ∀ j ∈ S₂, Disjoint (supp i) (supp j) := by
          intro j hj
          have hjS : j ∈ S := (Finset.mem_sdiff.mp hj).1
          have hjdep : j ∉ dep i := (Finset.mem_sdiff.mp hj).2
          have hjne : j ≠ i := fun h ↦ hiS (h ▸ hjS)
          by_contra hnd
          exact hjdep (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjne, hnd⟩)
        have hnum_le : weightedPiProb w (fun f ↦ bad i f ∧ good S f) ≤
            weightedPiProb w (fun f ↦ bad i f ∧ good S₂ f) :=
          weightedPiProb_mono hw fun f ⟨hb, hg⟩ ↦ ⟨hb, fun j hj ↦ hg j (hS₂_sub hj)⟩
        have hindep : weightedPiProb w (fun f ↦ bad i f ∧ good S₂ f) =
            weightedPiProb w (bad i) * weightedPiProb w (good S₂) :=
          weightedPiProb_and_eq_mul_of_disjoint_support hw (supp i) (bad i) (good S₂)
            (hloc i)
            (fun f g hfg ↦ forall₂_congr fun j hj ↦ not_congr <| hloc j f g fun a ha ↦
              hfg a (Finset.disjoint_right.mp (hS₂_disj j hj) ha))
        have hS₁_sub : S₁ ⊆ dep i := Finset.inter_subset_right
        have hprod_ge : (∏ _j ∈ dep i, (1 - x)) ≤ ∏ _j ∈ S₁, (1 - x) := by
          rw [Finset.prod_const, Finset.prod_const]
          exact pow_le_pow_of_le_one h1mx_pos.le h1mx_le_one (Finset.card_le_card hS₁_sub)
        have hgood_S_ge : (∏ _j ∈ S₁, (1 - x)) * weightedPiProb w (good S₂) ≤
            weightedPiProb w (good S) := by
          simpa [hS_sdiff] using hpart1 S₂ hS₂_sub
        have hgS₂_nonneg : 0 ≤ weightedPiProb w (good S₂) := weightedPiProb_nonneg hw _
        calc weightedPiProb w (fun f ↦ bad i f ∧ good S f)
            ≤ weightedPiProb w (fun f ↦ bad i f ∧ good S₂ f) := hnum_le
          _ = weightedPiProb w (bad i) * weightedPiProb w (good S₂) := hindep
          _ ≤ p * weightedPiProb w (good S₂) :=
              mul_le_mul_of_nonneg_right (hprob i) hgS₂_nonneg
          _ ≤ (x * ∏ _j ∈ dep i, (1 - x)) * weightedPiProb w (good S₂) :=
              mul_le_mul_of_nonneg_right (hp_le_lll i) hgS₂_nonneg
          _ ≤ (x * ∏ _j ∈ S₁, (1 - x)) * weightedPiProb w (good S₂) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod_ge hx0) hgS₂_nonneg
          _ = x * ((∏ _j ∈ S₁, (1 - x)) * weightedPiProb w (good S₂)) := by ring
          _ ≤ x * weightedPiProb w (good S) :=
              mul_le_mul_of_nonneg_left hgood_S_ge hx0
  obtain ⟨hprod_univ, -⟩ := hmain (Fintype.card I) Finset.univ le_rfl
  have hpos_good : 0 < weightedPiProb w (good Finset.univ) := by
    have h1 := hprod_univ ∅ (Finset.empty_subset _)
    have hgood_empty : weightedPiProb w (good ∅) = 1 := by
      rw [weightedPiProb_congr (Q := fun _ ↦ True) fun _ ↦ by simp [good], weightedPiProb_true hw]
    rw [Finset.sdiff_empty, hgood_empty, mul_one] at h1
    have hprod_pos : 0 < ∏ _j ∈ (Finset.univ : Finset I), (1 - x) :=
      Finset.prod_pos fun _ _ ↦ h1mx_pos
    exact hprod_pos.trans_le h1
  obtain ⟨f, hf⟩ := exists_of_weightedPiProb_pos hpos_good
  exact ⟨f, fun i ↦ hf i (Finset.mem_univ i)⟩

end SymmetricLocalLemma

end Metric.NaorNeiman

open Metric.NaorNeiman

namespace PaperLib.Metric.NaorNeiman

/-- Indicator-sum expansion of `weightedPiProb w P`. -/
theorem weightedPiProb_eq_sum_mul {α : Type*} [Fintype α] [DecidableEq α] {β : α → Type*}
    [∀ a, Fintype (β a)] (w : ∀ a : α, β a → ℝ) (P : (∀ a : α, β a) → Prop) [DecidablePred P] :
    weightedPiProb w P =
      ∑ f : (∀ a : α, β a), configWeight w f * (if P f then (1 : ℝ) else 0) := by
  rw [weightedPiProb_eq]; refine Finset.sum_congr rfl fun f _ ↦ ?_; split_ifs <;> simp

end PaperLib.Metric.NaorNeiman
