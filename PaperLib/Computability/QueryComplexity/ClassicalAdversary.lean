module

public import PaperLib.Computability.QueryComplexity.RelationalYao
public import Mathlib.Algebra.Order.Floor.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Partial-Function Query Complexity, Markov Truncation, and the Classical Adversary Bound

This module develops deterministic and randomized decision-tree query complexity for partial
functions $f : S \to O$ on promise domains $S \subseteq (I \to A)$, expected query cost and Markov
depth truncation for zero-error randomized decision trees, surjective range-counting lower bounds,
Aaronson's classical relational adversary lower bound, and a linear randomized lower bound for
$n$-bit Boolean disjunction under standard Lean axioms.

## Main declarations

- `QueryComplexity.partialRel`, `QueryComplexity.detPartialQueryComplexity`,
  `QueryComplexity.randPartialQueryComplexity`: relational encoding and deterministic/randomized
  query complexities of partial functions $f : S \to O$.
- `QueryComplexity.DTree.truncate`, `QueryComplexity.RandDTree.expectedCost`,
  `QueryComplexity.randPartialQueryComplexity_le_of_zeroError_expected`,
  `QueryComplexity.randPartialQueryComplexity_one_third_le_of_zeroError_expected`: truncation,
  expected query cost, and Markov conversion from zero-error expected cost to bounded-error depth.
- `QueryComplexity.DTree.numLeaves_le_pow_depth`,
  `QueryComplexity.DTree.card_image_eval_le_numLeaves`,
  `QueryComplexity.card_le_pow_detPartialQueryComplexity`,
  `QueryComplexity.mul_card_le_pow_randPartialQueryComplexity`: leaf-counting and Yao
  range lower bounds for surjective partial functions.
- `QueryComplexity.craRowSum`, `QueryComplexity.craDiffSum`, `QueryComplexity.craRatio`,
  `QueryComplexity.le_mul_randPartialQueryComplexity_of_cra`,
  `QueryComplexity.cra_div_six_le_randPartialQueryComplexity`: classical relational adversary
  quantities and randomized query lower bounds.
- `QueryComplexity.boolOr`, `QueryComplexity.boolOrWeight`,
  `QueryComplexity.craRatio_boolOrWeight_zero`,
  `QueryComplexity.div_six_le_randPartialQueryComplexity_boolOr`: $n$-bit disjunction benchmark
  witnesses.

## References

* Nikhil S. Mande, Swagato Sanyal, Viktor Zamaraev, *Complexity of learning matchings and half
  graphs via edge queries*, arXiv:2507.03151 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

namespace QueryComplexity

/-! ### Partial-Function Deterministic and Randomized Query Complexity -/

/-- Relational encoding of a partial function $f : S \to O$ on $S \subseteq (I \to A)$. -/
def partialRel {I A O : Type*} (S : Set (I → A)) (f : S → O) : (I → A) → O → Prop :=
  fun x o ↦ ∀ hx : x ∈ S, o = f ⟨x, hx⟩

/-- Definitional unfolding of `QueryComplexity.partialRel`. -/
lemma partialRel_def {I A O : Type*} (S : Set (I → A)) (f : S → O) :
    partialRel S f = fun x o ↦ ∀ hx : x ∈ S, o = f ⟨x, hx⟩ := by rfl

/-- Pointwise characterization of `QueryComplexity.partialRel`. -/
@[simp, grind =]
lemma partialRel_iff {I A O : Type*} (S : Set (I → A)) (f : S → O) (x : I → A) (o : O) :
    partialRel S f x o ↔ ∀ hx : x ∈ S, o = f ⟨x, hx⟩ := by rfl

private lemma partialRel_total {I A O : Type*} [Nonempty O] (S : Set (I → A)) (f : S → O)
    (x : I → A) : ∃ o : O, partialRel S f x o := by
  classical
  exact if hx : x ∈ S then ⟨f ⟨x, hx⟩, fun _ ↦ rfl⟩
    else ⟨Classical.arbitrary O, fun hx' ↦ False.elim (hx hx')⟩

private lemma partialRel_congr_iff {I I' A O O' : Type*} (eI : I ≃ I') (eO : O ≃ O')
    {S : Set (I → A)} {f : S → O} {S' : Set (I' → A)} {f' : S' → O'}
    (hS : ∀ x' : I' → A, x' ∘ eI ∈ S ↔ x' ∈ S')
    (hf : ∀ (x' : I' → A) (hx' : x' ∈ S'), eO (f ⟨x' ∘ eI, (hS x').mpr hx'⟩) = f' ⟨x', hx'⟩)
    (x' : I' → A) (o : O) :
    partialRel S f (x' ∘ eI) o ↔ partialRel S' f' x' (eO o) :=
  ⟨fun h hx' ↦ by rw [partialRel_iff] at h; rw [h ((hS x').mpr hx'), hf x' hx'],
    fun h hx ↦ by
      rw [partialRel_iff] at h
      exact eO.injective ((h ((hS x').mp hx)).trans (hf x' ((hS x').mp hx)).symm)⟩

/-- Deterministic decision-tree query complexity of $f : S \to O$ on $S \subseteq (I \to A)$. -/
noncomputable def detPartialQueryComplexity {I A O : Type*} [Fintype A]
    (S : Set (I → A)) (f : S → O) : ℕ :=
  DTree.relQueryComplexity (partialRel S f)

/-- Definitional unfolding of `QueryComplexity.detPartialQueryComplexity`. -/
lemma detPartialQueryComplexity_def {I A O : Type*} [Fintype A] (S : Set (I → A)) (f : S → O) :
    detPartialQueryComplexity S f = DTree.relQueryComplexity (partialRel S f) := by rfl

/-- Any deterministic tree agreeing with $f$ across $S$ bounds `detPartialQueryComplexity S f`. -/
lemma detPartialQueryComplexity_le_of_computes {I A O : Type*} [Fintype A]
    {S : Set (I → A)} {f : S → O} {T : DTree I A O} (hT : ∀ x : S, T.eval x.val = f x) :
    detPartialQueryComplexity S f ≤ T.depth :=
  DTree.relQueryComplexity_le_of_computesRel fun x hx ↦ hT ⟨x, hx⟩

/-- Existence of an optimal deterministic tree attaining `detPartialQueryComplexity S f`. -/
theorem exists_dtree_detPartialQueryComplexity {I A O : Type*} [Finite I] [Fintype A]
    [Nonempty O] (S : Set (I → A)) (f : S → O) :
    ∃ T : DTree I A O, (∀ x : S, T.eval x.val = f x) ∧ T.depth = detPartialQueryComplexity S f := by
  obtain ⟨T, hT, hd⟩ := DTree.exists_dtree_relQueryComplexity (partialRel_total S f)
  exact ⟨T, fun x ↦ hT x.val x.property, le_antisymm hd (detPartialQueryComplexity_le_of_computes
    fun x ↦ hT x.val x.property)⟩

/-- Monotonicity of `detPartialQueryComplexity` under domain inclusion $S_1 \subseteq S_2$. -/
theorem detPartialQueryComplexity_mono_subset {I A O : Type*} [Finite I] [Fintype A]
    [Nonempty O] {S₁ S₂ : Set (I → A)} (h : S₁ ⊆ S₂) (f : S₂ → O) :
    detPartialQueryComplexity S₁ (fun x ↦ f ⟨x.val, h x.property⟩) ≤
        detPartialQueryComplexity S₂ f := by
  obtain ⟨T, hT, hd⟩ := exists_dtree_detPartialQueryComplexity S₂ f
  exact (detPartialQueryComplexity_le_of_computes fun x ↦ hT ⟨x.val, h x.property⟩).trans_eq hd

/-- Reindexing invariance of `detPartialQueryComplexity` along `eI : I ≃ I'` and `eO : O ≃ O'`. -/
theorem detPartialQueryComplexity_congr {I I' A O O' : Type*} [Fintype A]
    (eI : I ≃ I') (eO : O ≃ O') {S : Set (I → A)} {f : S → O} {S' : Set (I' → A)} {f' : S' → O'}
    (hS : ∀ x' : I' → A, x' ∘ eI ∈ S ↔ x' ∈ S')
    (hf : ∀ (x' : I' → A) (hx' : x' ∈ S'), eO (f ⟨x' ∘ eI, (hS x').mpr hx'⟩) = f' ⟨x', hx'⟩) :
    detPartialQueryComplexity S f = detPartialQueryComplexity S' f' :=
  DTree.relQueryComplexity_congr eI eO (partialRel_congr_iff eI eO hS hf)

/-- $\varepsilon$-error randomized decision-tree query complexity of $f : S \to O$. -/
noncomputable def randPartialQueryComplexity {I A O : Type*} [Fintype A]
    (ε : ℝ) (S : Set (I → A)) (f : S → O) : ℕ :=
  RandDTree.relQueryComplexity ε (partialRel S f)

/-- Definitional unfolding of `QueryComplexity.randPartialQueryComplexity`. -/
lemma randPartialQueryComplexity_def {I A O : Type*} [Fintype A]
    (ε : ℝ) (S : Set (I → A)) (f : S → O) :
    randPartialQueryComplexity ε S f = RandDTree.relQueryComplexity ε (partialRel S f) := by rfl

/-- Upper bound on `randPartialQueryComplexity` from a randomized tree with error at most
$\varepsilon$ across $S$ ($\varepsilon \ge 0$). -/
lemma randPartialQueryComplexity_le_of_error {I A O : Type*} [Fintype A]
    {ε : ℝ} {S : Set (I → A)} {f : S → O} {A_tree : RandDTree I A O}
    (herr : ∀ x : S,
      (A_tree.dist.toOuterMeasure {T : DTree I A O | T.eval x.val ≠ f x}).toReal ≤ ε)
    (hε : 0 ≤ ε) :
    randPartialQueryComplexity ε S f ≤ A_tree.maxDepth := by
  refine RandDTree.relQueryComplexity_le_of_computesRelWithError fun x ↦ ?_
  rw [RandDTree.errorProb_def]
  by_cases hx : x ∈ S
  · have hset : {T : DTree I A O | ¬ partialRel S f x (T.eval x)} =
        {T : DTree I A O | T.eval x ≠ f ⟨x, hx⟩} := by ext T; simp [hx]
    rw [hset]; exact herr ⟨x, hx⟩
  · have hset : {T : DTree I A O | ¬ partialRel S f x (T.eval x)} = ∅ := by ext T; simp [hx]
    rw [hset, PMF.toOuterMeasure_apply]; simp [hε]

/-- Randomized partial query complexity ($\varepsilon \ge 0$) is at most deterministic
complexity. -/
theorem randPartialQueryComplexity_le_det {I A O : Type*} [Finite I] [Fintype A] [Nonempty O]
    {ε : ℝ} (hε : 0 ≤ ε) (S : Set (I → A)) (f : S → O) :
    randPartialQueryComplexity ε S f ≤ detPartialQueryComplexity S f :=
  RandDTree.relQueryComplexity_le_det hε (partialRel_total S f)

/-- Monotonicity of `randPartialQueryComplexity` ($\varepsilon \ge 0$) under
$S_1 \subseteq S_2$. -/
theorem randPartialQueryComplexity_mono_subset {I A O : Type*} [Finite I] [Fintype A]
    [Nonempty O] {ε : ℝ} (hε : 0 ≤ ε) {S₁ S₂ : Set (I → A)} (h : S₁ ⊆ S₂) (f : S₂ → O) :
    randPartialQueryComplexity ε S₁ (fun x ↦ f ⟨x.val, h x.property⟩) ≤
      randPartialQueryComplexity ε S₂ f :=
  le_relQueryComplexity_of_simulation_of_total hε id id (fun _ _ h₂ hx₁ ↦ h₂ (h hx₁))
    (fun i ↦ Or.inl ⟨i, fun _ ↦ rfl⟩) (partialRel_total S₂ f)

/-- Reindexing invariance of `randPartialQueryComplexity` along `eI : I ≃ I'` and
`eO : O ≃ O'`. -/
theorem randPartialQueryComplexity_congr {I I' A O O' : Type*} [Fintype A]
    (eI : I ≃ I') (eO : O ≃ O') (ε : ℝ)
    {S : Set (I → A)} {f : S → O} {S' : Set (I' → A)} {f' : S' → O'}
    (hS : ∀ x' : I' → A, x' ∘ eI ∈ S ↔ x' ∈ S')
    (hf : ∀ (x' : I' → A) (hx' : x' ∈ S'), eO (f ⟨x' ∘ eI, (hS x').mpr hx'⟩) = f' ⟨x', hx'⟩) :
    randPartialQueryComplexity ε S f = randPartialQueryComplexity ε S' f' :=
  RandDTree.relQueryComplexity_congr eI eO ε (partialRel_congr_iff eI eO hS hf)

/-! ### Expected Query Cost of `RandDTree` and Markov Truncation -/

/-- Truncates a deterministic decision tree $T$ to query budget $B \in \mathbb{N}$. -/
def DTree.truncate {I A O : Type*} (o₀ : O) : ℕ → DTree I A O → DTree I A O
  | _, .leaf o => .leaf o
  | 0, .node _ _ => .leaf o₀
  | B + 1, .node i k => .node i fun a ↦ (k a).truncate o₀ B

/-- Definitional unfolding of `QueryComplexity.DTree.truncate`. -/
lemma DTree.truncate_def {I A O : Type*} (o₀ : O) (B : ℕ) (T : DTree I A O) :
    T.truncate o₀ B = match B, T with
      | _, .leaf o => .leaf o
      | 0, .node _ _ => .leaf o₀
      | B + 1, .node i k => .node i fun a ↦ (k a).truncate o₀ B := by
  cases B <;> cases T <;> rfl

/-- Truncating a leaf node at any query budget preserves the leaf unchanged. -/
@[simp, grind =]
lemma DTree.truncate_leaf {I A O : Type*} (o₀ o : O) (B : ℕ) :
    (DTree.leaf o : DTree I A O).truncate o₀ B = .leaf o := by cases B <;> rfl

/-- Truncating an internal query node at budget $0$ yields `DTree.leaf o₀`. -/
@[simp, grind =]
lemma DTree.truncate_zero_node {I A O : Type*} (o₀ : O) (i : I) (k : A → DTree I A O) :
    (DTree.node i k).truncate o₀ 0 = .leaf o₀ := by rfl

/-- Truncating an internal query node at budget $B + 1$ truncates each branch to budget $B$. -/
@[simp, grind =]
lemma DTree.truncate_succ_node {I A O : Type*} (o₀ : O) (B : ℕ) (i : I) (k : A → DTree I A O) :
    (DTree.node i k).truncate o₀ (B + 1) = .node i fun a ↦ (k a).truncate o₀ B := by rfl

/-- The worst-case depth of `T.truncate o₀ B` is at most $B$. -/
lemma DTree.depth_truncate_le {I A O : Type*} [Fintype A] (o₀ : O) (B : ℕ) (T : DTree I A O) :
    (T.truncate o₀ B).depth ≤ B := by
  induction B generalizing T with
  | zero => cases T <;> simp
  | succ B ih =>
    cases T with
    | leaf o => simp
    | node i k =>
      rw [DTree.truncate_succ_node, DTree.depth_node]
      have hsup : (Finset.univ.sup fun a ↦ ((k a).truncate o₀ B).depth) ≤ B :=
        Finset.sup_le fun a _ ↦ ih (k a)
      omega

/-- Truncating $T$ at budget $B \ge \mathrm{cost}(T, x)$ preserves `T.eval x`. -/
lemma DTree.eval_truncate_of_cost_le {I A O : Type*} (o₀ : O) {B : ℕ} {T : DTree I A O}
    {x : I → A} (h : T.cost x ≤ B) :
    (T.truncate o₀ B).eval x = T.eval x := by
  induction T generalizing B with
  | leaf o => simp
  | node i k ih =>
    cases B with
    | zero => rw [DTree.cost_node] at h; omega
    | succ B =>
      rw [DTree.cost_node] at h
      rw [DTree.truncate_succ_node, DTree.eval_node, DTree.eval_node]
      exact ih (x i) (by omega)

/-- Expected path query cost of a randomized decision tree `A_tree` on $x : I \to A$. -/
noncomputable def RandDTree.expectedCost {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (x : I → A) : ℝ :=
  ∑' T : DTree I A O, (A_tree.dist T).toReal * (T.cost x : ℝ)

/-- Definitional unfolding of `QueryComplexity.RandDTree.expectedCost`. -/
lemma RandDTree.expectedCost_def {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (x : I → A) :
    A_tree.expectedCost x = ∑' T : DTree I A O, (A_tree.dist T).toReal * (T.cost x : ℝ) := by rfl

private lemma pmf_toReal_summable {α : Type*} (p : PMF α) : Summable fun a : α ↦ (p a).toReal :=
  ENNReal.summable_toReal p.tsum_coe_ne_top

private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) : (∑' a : α, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq p.apply_ne_top, p.tsum_coe, ENNReal.toReal_one]

private lemma pmf_outerMeasure_toReal_eq_tsum {α : Type*} (p : PMF α) (s : Set α)
    [DecidablePred (· ∈ s)] :
    (p.toOuterMeasure s).toReal = ∑' a : α, (p a).toReal * if a ∈ s then 1 else 0 := by
  rw [PMF.toOuterMeasure_apply, ENNReal.tsum_toReal_eq fun a ↦ ne_of_lt (lt_of_le_of_lt
    (Set.indicator_apply_le fun _ ↦ le_rfl) (p.apply_lt_top a))]
  exact tsum_congr fun a ↦ by by_cases ha : a ∈ s <;> simp [ha]

private lemma dist_toReal_mul_cost_le_maxDepth {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (x : I → A) (T : DTree I A O) :
    (A_tree.dist T).toReal * (T.cost x : ℝ) ≤ (A_tree.dist T).toReal * (A_tree.maxDepth : ℝ) := by
  by_cases hT : T ∈ A_tree.dist.support
  · exact mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr ((T.cost_le_depth x).trans (A_tree.maxDepth_le_iff.mp le_rfl T hT)))
      ENNReal.toReal_nonneg
  · simp [(A_tree.dist.apply_eq_zero_iff T).mpr hT]

/-- Summability of probability-weighted path query costs of `A_tree` on $x$. -/
lemma RandDTree.summable_cost {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (x : I → A) :
    Summable fun T : DTree I A O ↦ (A_tree.dist T).toReal * (T.cost x : ℝ) :=
  Summable.of_nonneg_of_le (fun _ ↦ by positivity) (dist_toReal_mul_cost_le_maxDepth A_tree x)
    ((pmf_toReal_summable A_tree.dist).mul_right (A_tree.maxDepth : ℝ))

/-- Non-negativity of `RandDTree.expectedCost`. -/
lemma RandDTree.expectedCost_nonneg {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (x : I → A) : 0 ≤ A_tree.expectedCost x :=
  tsum_nonneg fun _ ↦ by positivity

/-- Upper bound `A_tree.expectedCost x ≤ A_tree.maxDepth`. -/
lemma RandDTree.expectedCost_le_maxDepth {I A O : Type*} [Fintype A]
    (A_tree : RandDTree I A O) (x : I → A) : A_tree.expectedCost x ≤ A_tree.maxDepth := by
  rw [RandDTree.expectedCost_def]
  refine (Summable.tsum_le_tsum (dist_toReal_mul_cost_le_maxDepth A_tree x)
    (A_tree.summable_cost x)
    ((pmf_toReal_summable A_tree.dist).mul_right (A_tree.maxDepth : ℝ))).trans_eq ?_
  rw [(pmf_toReal_summable A_tree.dist).tsum_mul_right, pmf_tsum_toReal, one_mul]

/-- **Markov Truncation Theorem**: a zero-error randomized tree on $S$ with expected query cost at
most $E \ge 0$ converts to an $\varepsilon$-error tree ($\varepsilon > 0$) of depth at most
$\lfloor E / \varepsilon \rfloor$. -/
theorem randPartialQueryComplexity_le_of_zeroError_expected {I A O : Type*} [Fintype A]
    (o₀ : O) {S : Set (I → A)} {f : S → O} {A_tree : RandDTree I A O} {E : ℝ} (hE : 0 ≤ E)
    (hzero : ∀ x : S, ∀ T ∈ A_tree.dist.support, T.eval x.val = f x)
    (hexp : ∀ x : S, A_tree.expectedCost x.val ≤ E) {ε : ℝ} (hε : 0 < ε) :
    randPartialQueryComplexity ε S f ≤ ⌊E / ε⌋₊ := by
  classical
  let B : ℕ := ⌊E / ε⌋₊
  let trunc : DTree I A O → DTree I A O := DTree.truncate o₀ B
  let B_tree : RandDTree I A O :=
    { dist := A_tree.dist.map trunc
      bddDepth := ⟨B, by
        rintro _ ⟨T', hT', rfl⟩; rw [PMF.support_map] at hT'
        rcases hT' with ⟨T, _, rfl⟩; exact DTree.depth_truncate_le o₀ B T⟩ }
  have hmax : B_tree.maxDepth ≤ B := by
    rw [RandDTree.maxDepth_le_iff]; intro T' hT'
    change T' ∈ (A_tree.dist.map trunc).support at hT'; rw [PMF.support_map] at hT'
    rcases hT' with ⟨T, _, rfl⟩; exact DTree.depth_truncate_le o₀ B T
  refine (randPartialQueryComplexity_le_of_error (A_tree := B_tree) (fun x ↦ ?_) hε.le).trans hmax
  change ((A_tree.dist.map trunc).toOuterMeasure {T' | T'.eval x.val ≠ f x}).toReal ≤ ε
  rw [PMF.toOuterMeasure_map_apply]
  let bad : Set (DTree I A O) := trunc ⁻¹' {T' : DTree I A O | T'.eval x.val ≠ f x}
  change (A_tree.dist.toOuterMeasure bad).toReal ≤ ε
  rw [pmf_outerMeasure_toReal_eq_tsum]
  let p : DTree I A O → ℝ := fun T ↦ (A_tree.dist T).toReal
  let ind : DTree I A O → ℝ := fun T ↦ if T ∈ bad then 1 else 0
  have hind_sum : Summable fun T ↦ p T * ind T :=
    Summable.of_nonneg_of_le (fun T ↦ by dsimp [p, ind]; split_ifs <;> positivity)
      (fun T ↦ by dsimp [p, ind]; split_ifs <;> simp) (pmf_toReal_summable A_tree.dist)
  have hpt : ∀ T : DTree I A O, ((B : ℝ) + 1) * (p T * ind T) ≤ p T * (T.cost x.val : ℝ) := by
    intro T
    by_cases hT : T ∈ A_tree.dist.support
    · by_cases hb : T ∈ bad
      · have hne : (T.truncate o₀ B).eval x.val ≠ T.eval x.val := by rw [hzero x T hT]; exact hb
        have hcost_gt : B + 1 ≤ T.cost x.val := by
          by_contra! hle; exact hne (DTree.eval_truncate_of_cost_le o₀ (by omega))
        have hcast : (B : ℝ) + 1 ≤ (T.cost x.val : ℝ) := by exact_mod_cast hcost_gt
        calc
          ((B : ℝ) + 1) * (p T * ind T) = p T * ((B : ℝ) + 1) := by simp [ind, hb, mul_comm]
          _ ≤ p T * (T.cost x.val : ℝ) := mul_le_mul_of_nonneg_left hcast ENNReal.toReal_nonneg
      · have hind0 : ind T = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hb h)
        rw [hind0, mul_zero, mul_zero]; positivity
    · have hp0 : p T = 0 := by simp [p, (A_tree.dist.apply_eq_zero_iff T).mpr hT]
      simp [hp0]
  have hmarkov : ((B : ℝ) + 1) * (∑' T, p T * ind T) ≤ E := by
    rw [← hind_sum.tsum_mul_left]
    exact (Summable.tsum_le_tsum hpt (hind_sum.mul_left _) (A_tree.summable_cost x.val)).trans
      (by rw [← A_tree.expectedCost_def]; exact hexp x)
  by_contra! hgt
  have hB_gt : E / ε < (B : ℝ) + 1 := Nat.lt_floor_add_one (E / ε)
  have hlt1 : E ≤ (E / ε) * (∑' T, p T * ind T) :=
    (div_mul_cancel₀ E hε.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left hgt.le (div_nonneg hE hε.le))
  have hlt2 : (E / ε) * (∑' T, p T * ind T) < ((B : ℝ) + 1) * (∑' T, p T * ind T) :=
    mul_lt_mul_of_pos_right hB_gt (hε.trans hgt)
  linarith

/-- Specialization of Markov truncation at $\varepsilon = 1/3$: depth at most
$\lfloor 3E \rfloor$. -/
theorem randPartialQueryComplexity_one_third_le_of_zeroError_expected {I A O : Type*} [Fintype A]
    (o₀ : O) {S : Set (I → A)} {f : S → O} {A_tree : RandDTree I A O} {E : ℝ} (hE : 0 ≤ E)
    (hzero : ∀ x : S, ∀ T ∈ A_tree.dist.support, T.eval x.val = f x)
    (hexp : ∀ x : S, A_tree.expectedCost x.val ≤ E) :
    randPartialQueryComplexity (1 / 3) S f ≤ ⌊3 * E⌋₊ := by
  convert randPartialQueryComplexity_le_of_zeroError_expected o₀ hE hzero hexp
    (ε := 1 / 3) (by norm_num) using 2
  ring

/-! ### Surjective Range Counting Lower Bounds -/

/-- Every deterministic decision tree over finite $A$ has at most $|A|^{\mathrm{depth}(T)}$
leaves. -/
lemma DTree.numLeaves_le_pow_depth {I A O : Type*} [Fintype A] (T : DTree I A O) :
    T.numLeaves ≤ Fintype.card A ^ T.depth := by
  induction T with
  | leaf o => simp
  | node i k ih =>
    rw [DTree.numLeaves_node, DTree.depth_node]
    let d : ℕ := Finset.univ.sup fun b ↦ (k b).depth
    calc
      (∑ a : A, (k a).numLeaves) ≤ ∑ _a : A, Fintype.card A ^ d :=
        Finset.sum_le_sum fun a _ ↦ (ih a).trans (Nat.pow_le_pow_right (Fintype.card_pos_iff.mpr
          ⟨a⟩) (Finset.le_sup (f := fun b ↦ (k b).depth) (Finset.mem_univ a)))
      _ = Fintype.card A ^ (1 + d) := by simp [Finset.sum_const, pow_add, pow_one]

/-- `T.eval` takes at most `T.numLeaves` distinct values across any finite set $D'$. -/
lemma DTree.card_image_eval_le_numLeaves {I A O : Type*} [DecidableEq O] [Fintype A]
    (T : DTree I A O) (D' : Finset (I → A)) :
    (D'.image T.eval).card ≤ T.numLeaves := by
  classical
  induction T with
  | leaf o =>
    rw [DTree.numLeaves_leaf]
    refine (Finset.card_le_card fun y hy ↦ ?_).trans_eq (Finset.card_singleton o)
    rcases Finset.mem_image.mp hy with ⟨_, _, rfl⟩; simp
  | node i k ih =>
    rw [DTree.numLeaves_node]
    have hsub : D'.image (DTree.node i k).eval ⊆
        Finset.univ.biUnion fun a : A ↦ D'.image (k a).eval := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      exact Finset.mem_biUnion.mpr ⟨x i, Finset.mem_univ _, Finset.mem_image_of_mem _ hx⟩
    exact ((Finset.card_le_card hsub).trans Finset.card_biUnion_le).trans
      (Finset.sum_le_sum fun a _ ↦ ih a)

/-- **Deterministic Surjective Range Bound**: $|R| \le |A|^{\mathrm{detPartialQueryComplexity}}$
for surjective $f : S \to R$. -/
theorem card_le_pow_detPartialQueryComplexity {I A R : Type*} [Finite I] [Fintype A]
    [Fintype R] [Nonempty R] {S : Set (I → A)} {f : S → R} (hf : Function.Surjective f) :
    Fintype.card R ≤ Fintype.card A ^ detPartialQueryComplexity S f := by
  classical
  obtain ⟨T, hT, hd⟩ := exists_dtree_detPartialQueryComplexity S f
  let g : R → S := fun r ↦ Classical.choose (hf r)
  have hg : ∀ r : R, f (g r) = r := fun r ↦ Classical.choose_spec (hf r)
  let D' : Finset (I → A) := Finset.univ.image fun r : R ↦ (g r).val
  have himg : D'.image T.eval = Finset.univ := by
    ext r; simp only [D', Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    exact ⟨(g r).val, ⟨r, rfl⟩, by rw [hT (g r), hg r]⟩
  calc
    Fintype.card R = (D'.image T.eval).card := by rw [himg, Finset.card_univ]
    _ ≤ T.numLeaves := T.card_image_eval_le_numLeaves D'
    _ ≤ Fintype.card A ^ detPartialQueryComplexity S f := hd ▸ T.numLeaves_le_pow_depth

/-- Boolean specialization of `card_le_pow_detPartialQueryComplexity`. -/
theorem card_le_two_pow_detPartialQueryComplexity {I R : Type*} [Finite I]
    [Fintype R] [Nonempty R] {S : Set (I → Bool)} {f : S → R} (hf : Function.Surjective f) :
    Fintype.card R ≤ 2 ^ detPartialQueryComplexity S f := by
  simpa [Fintype.card_bool] using card_le_pow_detPartialQueryComplexity hf

/-- **Randomized Surjective Range Bound**: $(1 - \varepsilon)|R| \le
|A|^{\mathrm{randPartialQueryComplexity}(\varepsilon, S, f)}$ for surjective $f : S \to R$. -/
theorem mul_card_le_pow_randPartialQueryComplexity {I A R : Type*} [Finite I] [Fintype A]
    [Fintype R] [Nonempty R] {ε : ℝ} (hε : 0 ≤ ε) {S : Set (I → A)} {f : S → R}
    (hf : Function.Surjective f) :
    (1 - ε) * (Fintype.card R : ℝ) ≤
      (Fintype.card A : ℝ) ^ randPartialQueryComplexity ε S f := by
  cases nonempty_fintype I
  classical
  by_cases hA : Nonempty A
  · let d : ℕ := randPartialQueryComplexity ε S f
    by_contra! hlt
    let g : R → S := fun r ↦ Classical.choose (hf r)
    have hg : ∀ r : R, f (g r) = r := fun r ↦ Classical.choose_spec (hf r)
    have hginj : Function.Injective fun r : R ↦ (g r).val := fun r₁ r₂ heq ↦ by
      rw [← hg r₁, ← hg r₂, Subtype.ext heq]
    let D' : Finset (I → A) := Finset.univ.image fun r : R ↦ (g r).val
    have hD'_card : D'.card = Fintype.card R := by
      rw [Finset.card_image_of_injective _ hginj, Finset.card_univ]
    have hR_pos : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr Fintype.card_pos
    let μ : (I → A) → ℝ := fun x ↦ if x ∈ D' then (Fintype.card R : ℝ)⁻¹ else 0
    have hμ : IsProbVec μ := ⟨fun x ↦ by dsimp [μ]; split_ifs <;> positivity, by
      simp only [μ, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, hD'_card,
        nsmul_eq_mul, mul_inv_cancel₀ hR_pos.ne']⟩
    have hk : ∀ T : DTree I A R, T.depth < d + 1 → ε < T.distError μ (partialRel S f) := by
      intro T hTd
      let good : Finset (I → A) := D'.filter fun x ↦ partialRel S f x (T.eval x)
      let bad : Finset (I → A) := D' \ good
      have hgood_inj : Set.InjOn T.eval (good : Set (I → A)) := by
        intro x₁ hx₁ x₂ hx₂ heval
        rcases Finset.mem_filter.mp hx₁ with ⟨hx₁D, hx₁R⟩
        rcases Finset.mem_filter.mp hx₂ with ⟨hx₂D, hx₂R⟩
        rcases Finset.mem_image.mp hx₁D with ⟨r₁, _, rfl⟩
        rcases Finset.mem_image.mp hx₂D with ⟨r₂, _, rfl⟩
        rw [partialRel_iff] at hx₁R hx₂R
        have hr : r₁ = r₂ :=
          ((hx₁R (g r₁).property).trans (hg r₁)).symm.trans (heval.trans ((hx₂R
              (g r₂).property).trans (hg r₂)))
        rw [hr]
      have hgood_le : good.card ≤ Fintype.card A ^ d :=
        (Finset.card_image_of_injOn hgood_inj).symm.trans_le <|
          ((Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ D'))).trans
            (T.card_image_eval_le_numLeaves D')).trans <|
              T.numLeaves_le_pow_depth.trans
                (Nat.pow_le_pow_right (@Fintype.card_pos A _ hA) (Nat.lt_succ_iff.mp hTd))
      have hpart : (bad.card : ℝ) + (good.card : ℝ) = Fintype.card R := by
        exact_mod_cast (Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ D')).trans
          hD'_card
      have hgood_real : (good.card : ℝ) ≤ (Fintype.card A : ℝ) ^ d := by exact_mod_cast hgood_le
      have hdist : T.distError μ (partialRel S f) = (bad.card : ℝ) * (Fintype.card R : ℝ)⁻¹ := by
        rw [DTree.distError_eq_sum_ite]
        have hite : (∑ x : I → A, if partialRel S f x (T.eval x) then 0 else μ x) =
            ∑ x : I → A, if x ∈ bad then (Fintype.card R : ℝ)⁻¹ else 0 := by
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          have hbad : x ∈ bad ↔ x ∈ D' ∧ ¬ partialRel S f x (T.eval x) := by
            simp only [bad, good, Finset.mem_sdiff, Finset.mem_filter]; tauto
          dsimp only [μ]; split_ifs <;> tauto
        rw [hite, ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const, nsmul_eq_mul]
      rw [hdist]
      calc
        ε = ε * (Fintype.card R : ℝ) * (Fintype.card R : ℝ)⁻¹ := by
            rw [mul_assoc, mul_inv_cancel₀ hR_pos.ne', mul_one]
        _ < (bad.card : ℝ) * (Fintype.card R : ℝ)⁻¹ :=
            mul_lt_mul_of_pos_right (by linarith) (inv_pos.mpr hR_pos)
    obtain ⟨T₀, hT₀, _⟩ := DTree.exists_computesRel_of_total (partialRel_total S f)
    have hd_ge : d + 1 ≤ d := by
      dsimp only [d]
      rw [randPartialQueryComplexity_def]
      exact yao_minimax_lower_bound hμ hk
        ⟨RandDTree.ofDTree T₀, RandDTree.computesRelWithError_ofDTree hε hT₀⟩
    omega
  · have hEmptyA : IsEmpty A := not_nonempty_iff.mp hA
    obtain ⟨r₀⟩ := ‹Nonempty R›
    obtain ⟨x₀, _⟩ := hf r₀
    have : IsEmpty I := ⟨fun i ↦ hEmptyA.false (x₀.val i)⟩
    have : Subsingleton R := hf.subsingleton
    have hcardR : Fintype.card R = 1 :=
      Fintype.card_eq_one_iff.mpr ⟨r₀, fun r ↦ Subsingleton.elim r r₀⟩
    have hd0 : randPartialQueryComplexity ε S f = 0 := by
      rw [randPartialQueryComplexity_def]
      exact RandDTree.relQueryComplexity_eq_zero_of_const hε r₀ fun _ _ ↦ Subsingleton.elim _ _
    rw [hcardR, hd0]; norm_num; linarith

/-- Specialization of `mul_card_le_pow_randPartialQueryComplexity` to Boolean queries and
$\varepsilon = 1/3$. -/
theorem two_thirds_mul_card_le_two_pow_randPartialQueryComplexity {I R : Type*} [Finite I]
    [Fintype R] [Nonempty R] {S : Set (I → Bool)} {f : S → R} (hf : Function.Surjective f) :
    (2 / 3 : ℝ) * (Fintype.card R : ℝ) ≤
      (2 : ℝ) ^ randPartialQueryComplexity (1 / 3) S f := by
  have h := mul_card_le_pow_randPartialQueryComplexity (ε := 1 / 3) (by norm_num) hf
  rw [Fintype.card_bool, Nat.cast_ofNat] at h
  linarith

/-! ### Classical Relational Adversary Theorem -/

/-- Row weight sum $\sum_{y \in X} W(x, y)$ of a relational adversary matrix $W$. -/
noncomputable def craRowSum {X : Type*} [Fintype X] (W : X → X → ℝ) (x : X) : ℝ :=
  ∑ y : X, W x y

/-- Definitional unfolding of `QueryComplexity.craRowSum`. -/
lemma craRowSum_def {X : Type*} [Fintype X] (W : X → X → ℝ) :
    craRowSum W = fun x ↦ ∑ y : X, W x y := by rfl

/-- Pointwise unfolding of `QueryComplexity.craRowSum`. -/
@[simp, grind =]
lemma craRowSum_apply {X : Type*} [Fintype X] (W : X → X → ℝ) (x : X) :
    craRowSum W x = ∑ y : X, W x y := by rfl

/-- Coordinate-difference weight sum
$\sum_{y : \mathrm{inp}(x)(i) \ne \mathrm{inp}(y)(i)} W(x, y)$. -/
noncomputable def craDiffSum {I A X : Type*} [Fintype X] (inp : X → I → A)
    (W : X → X → ℝ) (x : X) (i : I) : ℝ := by
  classical exact ∑ y ∈ Finset.univ.filter (fun y : X ↦ inp x i ≠ inp y i), W x y

/-- Definitional unfolding of `QueryComplexity.craDiffSum`. -/
lemma craDiffSum_def {I A X : Type*} [Fintype X] (inp : X → I → A)
    (W : X → X → ℝ) (x : X) (i : I) :
    craDiffSum inp W x i =
      by classical exact ∑ y ∈ Finset.univ.filter (fun y : X ↦ inp x i ≠ inp y i), W x y := by
  rfl

/-- Expression for `QueryComplexity.craDiffSum` with an explicit decidability witness. -/
lemma craDiffSum_eq_sum_filter {I A X : Type*} [Fintype X] (inp : X → I → A)
    (W : X → X → ℝ) (x : X) (i : I) [DecidablePred fun y : X ↦ inp x i ≠ inp y i] :
    craDiffSum inp W x i = ∑ y ∈ Finset.univ.filter (fun y : X ↦ inp x i ≠ inp y i), W x y := by
  rw [craDiffSum_def]; congr 1; ext y; simp

/-- Classical relational adversary ratio $\mathrm{craRowSum}(W, x) /
\mathrm{craDiffSum}(\mathrm{inp}, W, x, i)$. -/
noncomputable def craRatio {I A X : Type*} [Fintype X] (inp : X → I → A)
    (W : X → X → ℝ) (x : X) (i : I) : ℝ :=
  craRowSum W x / craDiffSum inp W x i

/-- Definitional unfolding of `QueryComplexity.craRatio`. -/
lemma craRatio_def {I A X : Type*} [Fintype X] (inp : X → I → A) (W : X → X → ℝ) :
    craRatio inp W = fun x i ↦ craRowSum W x / craDiffSum inp W x i := by rfl

/-- Pointwise unfolding of `QueryComplexity.craRatio`. -/
@[simp, grind =]
lemma craRatio_apply {I A X : Type*} [Fintype X] (inp : X → I → A)
    (W : X → X → ℝ) (x : X) (i : I) :
    craRatio inp W x i = craRowSum W x / craDiffSum inp W x i := by rfl

private lemma exists_mem_queriedSet_inter_of_eval_ne {I A O : Type*} [DecidableEq I]
    (T : DTree I A O) {x y : I → A} (hne : T.eval x ≠ T.eval y) :
    ∃ i ∈ T.queriedSet x ∩ T.queriedSet y, x i ≠ y i := by
  induction T with
  | leaf o => exact False.elim (hne rfl)
  | node i k ih =>
    by_cases hxy : x i = y i
    · rw [DTree.eval_node, DTree.eval_node, ← hxy] at hne
      obtain ⟨j, hj, hjne⟩ := ih (x i) hne
      rcases Finset.mem_inter.mp hj with ⟨hjx, hjy⟩
      refine ⟨j, Finset.mem_inter.mpr ⟨?_, ?_⟩, hjne⟩
      · rw [DTree.queriedSet_node]; exact Finset.mem_insert_of_mem hjx
      · rw [DTree.queriedSet_node, ← hxy]; exact Finset.mem_insert_of_mem hjy
    · exact ⟨i, Finset.mem_inter.mpr ⟨by simp, by simp⟩, hxy⟩

private lemma det_cra_sep_le {I A O : Type*} [Fintype A] [DecidableEq O]
    (S : Set (I → A)) [Fintype S] (W : S → S → ℝ) {M : ℝ} (hM : 0 < M)
    (hnonneg : ∀ x y : S, 0 ≤ W x y) (hsymm : ∀ x y : S, W x y = W y x)
    (hbound : ∀ (x y : S) (i : I), 0 < W x y → x.val i ≠ y.val i →
      M ≤ max (craRatio Subtype.val W x i) (craRatio Subtype.val W y i))
    {d : ℕ} (T : DTree I A O) (hd : T.depth ≤ d) :
    (∑ x : S, ∑ y : S, if T.eval x.val ≠ T.eval y.val then W x y else 0) ≤
      (2 * (d : ℝ) / M) * ∑ x : S, ∑ y : S, W x y := by
  classical
  let G : S → S → I → ℝ :=
    fun x y i ↦ if x.val i ≠ y.val i ∧ M ≤ craRatio Subtype.val W x i then 1 else 0
  have hWG_nn : ∀ (x y : S) (i : I), 0 ≤ W x y * G x y i := fun x y i ↦ by
    dsimp only [G]; split_ifs <;> [linarith [hnonneg x y]; norm_num]
  have hpt : ∀ x y : S, (if T.eval x.val ≠ T.eval y.val then W x y else 0) ≤
      (∑ i ∈ T.queriedSet x.val, W x y * G x y i) +
        (∑ i ∈ T.queriedSet y.val, W y x * G y x i) := by
    intro x y
    have hrhs_nn : 0 ≤ (∑ i ∈ T.queriedSet x.val, W x y * G x y i) +
        (∑ i ∈ T.queriedSet y.val, W y x * G y x i) :=
      add_nonneg (Finset.sum_nonneg fun i _ ↦ hWG_nn x y i)
        (Finset.sum_nonneg fun i _ ↦ hWG_nn y x i)
    split_ifs with heval
    · rcases (hnonneg x y).eq_or_lt with hW0 | hWpos
      · linarith [hW0, hrhs_nn]
      · obtain ⟨i₀, hi₀, hxy₀⟩ := exists_mem_queriedSet_inter_of_eval_ne T heval
        rcases Finset.mem_inter.mp hi₀ with ⟨hi₀x, hi₀y⟩
        rcases le_max_iff.mp (hbound x y i₀ hWpos hxy₀) with hMx | hMy
        · have hGi : G x y i₀ = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hxy₀, hMx⟩)
          have h1 : W x y ≤ ∑ i ∈ T.queriedSet x.val, W x y * G x y i :=
            (by rw [hGi, mul_one] : W x y = W x y * G x y i₀).trans_le
              (Finset.single_le_sum (fun i _ ↦ hWG_nn x y i) hi₀x)
          linarith [Finset.sum_nonneg fun i (_ : i ∈ T.queriedSet y.val) ↦ hWG_nn y x i]
        · have hGi : G y x i₀ = 1 :=
            ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hxy₀.symm, hMy⟩)
          have h2 : W x y ≤ ∑ i ∈ T.queriedSet y.val, W y x * G y x i :=
            (by rw [hsymm x y, hGi, mul_one] : W x y = W y x * G y x i₀).trans_le
              (Finset.single_le_sum (fun i _ ↦ hWG_nn y x i) hi₀y)
          linarith [Finset.sum_nonneg fun i (_ : i ∈ T.queriedSet x.val) ↦ hWG_nn x y i]
    · exact hrhs_nn
  have hrow_i : ∀ (x : S) (i : I), (∑ y : S, W x y * G x y i) ≤ craRowSum W x / M := by
    intro x i
    have hrow_nn : 0 ≤ craRowSum W x / M :=
      div_nonneg (Finset.sum_nonneg fun y _ ↦ hnonneg x y) hM.le
    by_cases hMx : M ≤ craRatio Subtype.val W x i
    · have heq_diff : (∑ y : S, W x y * G x y i) = craDiffSum Subtype.val W x i := by
        rw [craDiffSum_eq_sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        by_cases hne : x.val i ≠ y.val i
        · have hG1 : G x y i = 1 := ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨hne, hMx⟩)
          rw [hG1, mul_one, ite_eq_left_iff.mpr fun h ↦ False.elim (h hne)]
        · have hG0 : G x y i = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hne h.1)
          rw [hG0, mul_zero, ite_eq_right_iff.mpr fun h ↦ False.elim (hne h)]
      rw [heq_diff]
      have hdiff_nn : 0 ≤ craDiffSum Subtype.val W x i := by
        rw [craDiffSum_eq_sum_filter]; exact Finset.sum_nonneg fun y _ ↦ hnonneg x y
      rcases hdiff_nn.eq_or_lt with hd0 | hd_pos
      · linarith [hd0, hrow_nn]
      · rw [craRatio_apply, le_div_iff₀ hd_pos] at hMx
        exact (le_div_iff₀' hM).mpr hMx
    · have hz : (∑ y : S, W x y * G x y i) = 0 := Finset.sum_eq_zero fun y _ ↦ by
        have hG0 : G x y i = 0 := ite_eq_right_iff.mpr fun h ↦ False.elim (hMx h.2)
        rw [hG0, mul_zero]
      rw [hz]; exact hrow_nn
  have hsingle_sum : (∑ x : S, ∑ y : S, ∑ i ∈ T.queriedSet x.val, W x y * G x y i) ≤
      ((d : ℝ) / M) * ∑ x : S, ∑ y : S, W x y := by
    refine (Finset.sum_le_sum fun x _ ↦ ?_).trans_eq (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_comm]
    have hrow_nn : 0 ≤ craRowSum W x / M :=
      div_nonneg (Finset.sum_nonneg fun y _ ↦ hnonneg x y) hM.le
    calc
      (∑ i ∈ T.queriedSet x.val, ∑ y : S, W x y * G x y i)
        ≤ ∑ _i ∈ T.queriedSet x.val, (craRowSum W x / M) := Finset.sum_le_sum fun i _ ↦ hrow_i x i
      _ = ((T.queriedSet x.val).card : ℝ) * (craRowSum W x / M) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (d : ℝ) * (craRowSum W x / M) :=
          mul_le_mul_of_nonneg_right
            (Nat.cast_le.mpr ((T.card_queriedSet_le_depth x.val).trans hd)) hrow_nn
      _ = ((d : ℝ) / M) * ∑ y : S, W x y := by rw [craRowSum_apply]; ring
  calc
    (∑ x : S, ∑ y : S, if T.eval x.val ≠ T.eval y.val then W x y else 0)
      ≤ ∑ x : S, ∑ y : S, ((∑ i ∈ T.queriedSet x.val, W x y * G x y i) +
          (∑ i ∈ T.queriedSet y.val, W y x * G y x i)) :=
        Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hpt x y
    _ = 2 * ∑ x : S, ∑ y : S, ∑ i ∈ T.queriedSet x.val, W x y * G x y i := by
        simp_rw [Finset.sum_add_distrib]
        rw [Finset.sum_comm (s := (Finset.univ : Finset S)) (t := (Finset.univ : Finset S))
          (f := fun x y ↦ ∑ i ∈ T.queriedSet y.val, W y x * G y x i)]
        ring
    _ ≤ 2 * (((d : ℝ) / M) * ∑ x : S, ∑ y : S, W x y) :=
        mul_le_mul_of_nonneg_left hsingle_sum (by norm_num)
    _ = (2 * (d : ℝ) / M) * ∑ x : S, ∑ y : S, W x y := by ring

/-- **Aaronson's Classical Relational Adversary Theorem**: for any symmetric non-negative weight
matrix $W$ on finite $S \subseteq (I \to A)$ vanishing on equal-output pairs with at least one
positive entry and pairwise max-ratio $\ge M > 0$, every $\varepsilon \ge 0$ satisfies
$(1 - 2\varepsilon) M \le 2 \, \mathrm{randPartialQueryComplexity}(\varepsilon, S, f)$. -/
theorem le_mul_randPartialQueryComplexity_of_cra {I A O : Type*}
    [Finite I] [Fintype A] [Nonempty O]
    (S : Set (I → A)) [Fintype S] (f : S → O) (W : S → S → ℝ)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 < M)
    (hnonneg : ∀ x y : S, 0 ≤ W x y) (hsymm : ∀ x y : S, W x y = W y x)
    (hdisj : ∀ x y : S, f x = f y → W x y = 0) (hpos : ∃ x y : S, 0 < W x y)
    (hbound : ∀ (x y : S) (i : I), 0 < W x y → x.val i ≠ y.val i →
      M ≤ max (craRatio Subtype.val W x i) (craRatio Subtype.val W y i)) :
    (1 - 2 * ε) * M ≤ 2 * (randPartialQueryComplexity ε S f : ℝ) := by
  cases nonempty_fintype I
  classical
  let d : ℕ := randPartialQueryComplexity ε S f
  obtain ⟨T₀, hT₀, _⟩ := DTree.exists_computesRel_of_total (partialRel_total S f)
  obtain ⟨A_tree, hA_err, hA_depth⟩ := Nat.sInf_mem
    (s := {k : ℕ | ∃ B : RandDTree I A O,
      B.ComputesRelWithError ε (partialRel S f) ∧ B.maxDepth ≤ k})
    ⟨(RandDTree.ofDTree T₀).maxDepth, RandDTree.ofDTree T₀,
      RandDTree.computesRelWithError_ofDTree hε hT₀, le_rfl⟩
  have hA_le_d : A_tree.maxDepth ≤ d := by
    dsimp only [d]; rwa [randPartialQueryComplexity_def, RandDTree.relQueryComplexity_def]
  let p : DTree I A O → ℝ := fun T ↦ (A_tree.dist T).toReal
  have hp_sum : Summable p := pmf_toReal_summable A_tree.dist
  let W_tot : ℝ := ∑ x : S, ∑ y : S, W x y
  have hW_tot_pos : 0 < W_tot := by
    rcases hpos with ⟨x₀, y₀, hxy₀⟩
    have hx₀ : W x₀ y₀ ≤ ∑ y : S, W x₀ y :=
      Finset.single_le_sum (fun y _ ↦ hnonneg x₀ y) (Finset.mem_univ y₀)
    have htot : (∑ y : S, W x₀ y) ≤ W_tot :=
      Finset.single_le_sum (f := fun x : S ↦ ∑ y : S, W x y)
        (fun x _ ↦ Finset.sum_nonneg fun y _ ↦ hnonneg x y) (Finset.mem_univ x₀)
    linarith
  let sep : DTree I A O → S → S → ℝ := fun T x y ↦ if T.eval x.val ≠ T.eval y.val then W x y else 0
  have hsep_sum : ∀ x y : S, Summable fun T ↦ p T * sep T x y := fun x y ↦
    Summable.of_nonneg_of_le
      (fun T ↦ mul_nonneg ENNReal.toReal_nonneg
        (by dsimp only [sep]; split_ifs; exacts [hnonneg x y, le_rfl]))
      (fun T ↦ mul_le_mul_of_nonneg_left
        (by dsimp only [sep]; split_ifs; exacts [le_rfl, hnonneg x y]) ENNReal.toReal_nonneg)
      (hp_sum.mul_right (W x y))
  have herr_prob_le : ∀ x : S,
      (∑' T : DTree I A O, p T * if T.eval x.val ≠ f x then 1 else 0) ≤ ε := by
    intro x
    have hx_err := hA_err x.val
    rw [RandDTree.errorProb_def] at hx_err
    have hset : {T : DTree I A O | ¬ partialRel S f x.val (T.eval x.val)} =
        {T : DTree I A O | T.eval x.val ≠ f x} := by ext T; simp [x.property]
    rwa [hset, pmf_outerMeasure_toReal_eq_tsum] at hx_err
  have hpair_lb : ∀ x y : S, (1 - 2 * ε) * W x y ≤ ∑' T, p T * sep T x y := by
    intro x y
    rcases (hnonneg x y).eq_or_lt with hW0 | hWpos
    · rw [← hW0, mul_zero]
      exact tsum_nonneg fun T ↦ mul_nonneg ENNReal.toReal_nonneg
        (by dsimp only [sep]; split_ifs; exacts [hnonneg x y, le_rfl])
    · have hfne : f x ≠ f y := fun hfeq ↦ hWpos.ne' (hdisj x y hfeq)
      let eX : DTree I A O → ℝ := fun T ↦ if T.eval x.val ≠ f x then 1 else 0
      let eY : DTree I A O → ℝ := fun T ↦ if T.eval y.val ≠ f y then 1 else 0
      have heX_sum : Summable fun T ↦ p T * eX T :=
        Summable.of_nonneg_of_le (fun T ↦ by dsimp [p, eX]; split_ifs <;> positivity)
          (fun T ↦ by dsimp [p, eX]; split_ifs <;> simp) hp_sum
      have heY_sum : Summable fun T ↦ p T * eY T :=
        Summable.of_nonneg_of_le (fun T ↦ by dsimp [p, eY]; split_ifs <;> positivity)
          (fun T ↦ by dsimp [p, eY]; split_ifs <;> simp) hp_sum
      have hpt_sep : ∀ T : DTree I A O,
          (p T - p T * eX T - p T * eY T) * W x y ≤ p T * sep T x y := by
        intro T
        have h_ind : 1 - eX T - eY T ≤ if T.eval x.val ≠ T.eval y.val then (1 : ℝ) else 0 := by
          dsimp only [eX, eY]
          by_cases hx : T.eval x.val = f x
          · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h hx)]
            by_cases hy : T.eval y.val = f y
            · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h hy)]
              have hev : T.eval x.val ≠ T.eval y.val := by rw [hx, hy]; exact hfne
              rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hev)]; norm_num
            · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hy)]; split_ifs <;> norm_num
          · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hx)]; split_ifs <;> norm_num
        have hmul := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h_ind hWpos.le) (ENNReal.toReal_nonneg : 0 ≤ p T)
        convert hmul using 1
        · ring
        · dsimp [sep]; split_ifs <;> ring
      have hdiff_sum : Summable fun T ↦ (p T - p T * eX T - p T * eY T) * W x y :=
        ((hp_sum.sub heX_sum).sub heY_sum).mul_right (W x y)
      have htsum_eq : (∑' T, (p T - p T * eX T - p T * eY T) * W x y) =
          (1 - (∑' T, p T * eX T) - (∑' T, p T * eY T)) * W x y := by
        rw [((hp_sum.sub heX_sum).sub heY_sum).tsum_mul_right,
          (hp_sum.sub heX_sum).tsum_sub heY_sum, hp_sum.tsum_sub heX_sum, pmf_tsum_toReal]
      calc
        (1 - 2 * ε) * W x y
          ≤ (1 - (∑' T, p T * eX T) - (∑' T, p T * eY T)) * W x y :=
            mul_le_mul_of_nonneg_right (by linarith [herr_prob_le x, herr_prob_le y]) hWpos.le
        _ = ∑' T, (p T - p T * eX T - p T * eY T) * W x y := htsum_eq.symm
        _ ≤ ∑' T, p T * sep T x y := Summable.tsum_le_tsum hpt_sep hdiff_sum (hsep_sum x y)
  have hsum_lb : (1 - 2 * ε) * W_tot ≤ ∑ x : S, ∑ y : S, ∑' T, p T * sep T x y := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun x _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_le_sum fun y _ ↦ hpair_lb x y
  have hsum_comm : (∑ x : S, ∑ y : S, ∑' T, p T * sep T x y) =
      ∑' T, p T * ∑ x : S, ∑ y : S, sep T x y := by
    simp_rw [show ∀ x : S, (∑ y : S, ∑' T, p T * sep T x y) = ∑' T, ∑ y : S, p T * sep T x y from
      fun x ↦ (Summable.tsum_finsetSum fun y _ ↦ hsep_sum x y).symm]
    rw [(Summable.tsum_finsetSum fun x _ ↦ summable_sum fun y _ ↦ hsep_sum x y).symm]
    exact tsum_congr fun T ↦ by simp_rw [← Finset.mul_sum]
  have htot_sum : Summable fun T ↦ p T * ∑ x : S, ∑ y : S, sep T x y := by
    have heq : (fun T ↦ p T * ∑ x : S, ∑ y : S, sep T x y) =
        fun T ↦ ∑ x : S, ∑ y : S, p T * sep T x y := funext fun T ↦ by simp_rw [← Finset.mul_sum]
    rw [heq]; exact summable_sum fun x _ ↦ summable_sum fun y _ ↦ hsep_sum x y
  have hpt_tree : ∀ T : DTree I A O,
      p T * (∑ x : S, ∑ y : S, sep T x y) ≤ p T * ((2 * (d : ℝ) / M) * W_tot) := by
    intro T
    by_cases hT : T ∈ A_tree.dist.support
    · exact mul_le_mul_of_nonneg_left
        (det_cra_sep_le S W hM hnonneg hsymm hbound T ((A_tree.maxDepth_le_iff.mp hA_le_d) T hT))
        ENNReal.toReal_nonneg
    · have hp0 : p T = 0 := by simp [p, (A_tree.dist.apply_eq_zero_iff T).mpr hT]
      simp [hp0]
  have hsum_ub : (∑' T, p T * ∑ x : S, ∑ y : S, sep T x y) ≤ (2 * (d : ℝ) / M) * W_tot := by
    refine (Summable.tsum_le_tsum hpt_tree htot_sum (hp_sum.mul_right _)).trans_eq ?_
    rw [hp_sum.tsum_mul_right, pmf_tsum_toReal, one_mul]
  exact (le_div_iff₀ hM).mp
    (le_of_mul_le_mul_right (hsum_lb.trans (hsum_comm.trans_le hsum_ub)) hW_tot_pos)

/-- Specialization of Aaronson's classical relational adversary bound at $\varepsilon = 1/3$:
$M / 6 \le \mathrm{randPartialQueryComplexity}(1/3, S, f)$. -/
theorem cra_div_six_le_randPartialQueryComplexity {I A O : Type*}
    [Finite I] [Fintype A] [Nonempty O]
    (S : Set (I → A)) [Fintype S] (f : S → O) (W : S → S → ℝ) {M : ℝ} (hM : 0 < M)
    (hnonneg : ∀ x y : S, 0 ≤ W x y) (hsymm : ∀ x y : S, W x y = W y x)
    (hdisj : ∀ x y : S, f x = f y → W x y = 0) (hpos : ∃ x y : S, 0 < W x y)
    (hbound : ∀ (x y : S) (i : I), 0 < W x y → x.val i ≠ y.val i →
      M ≤ max (craRatio Subtype.val W x i) (craRatio Subtype.val W y i)) :
    M / 6 ≤ (randPartialQueryComplexity (1 / 3) S f : ℝ) := by
  linarith [le_mul_randPartialQueryComplexity_of_cra S f W (ε := 1 / 3) (by norm_num) hM
    hnonneg hsymm hdisj hpos hbound]

/-! ### Benchmark Witness: $n$-Bit Boolean Disjunction -/

/-- Boolean disjunction $\mathrm{OR}_n : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to
\mathrm{Bool}$. -/
def boolOr {n : ℕ} (x : Fin n → Bool) : Bool :=
  decide (∃ i : Fin n, x i = true)

/-- Definitional unfolding of `QueryComplexity.boolOr`. -/
lemma boolOr_def {n : ℕ} (x : Fin n → Bool) :
    boolOr x = decide (∃ i : Fin n, x i = true) := by rfl

/-- Characterization of `boolOr x = true`. -/
@[simp, grind =]
lemma boolOr_eq_true_iff {n : ℕ} (x : Fin n → Bool) :
    boolOr x = true ↔ ∃ i : Fin n, x i = true := by
  rw [boolOr_def]; exact decide_eq_true_iff

/-- Characterization of `boolOr x = false`. -/
@[simp, grind =]
lemma boolOr_eq_false_iff {n : ℕ} (x : Fin n → Bool) :
    boolOr x = false ↔ ∀ i : Fin n, x i = false := by
  rw [Bool.eq_false_iff, ne_eq, boolOr_eq_true_iff]; simp

/-- Symmetric $\{0, 1\}$-valued relational adversary weight matrix for $n$-bit disjunction pairing
$0^n$ with each unit-weight vector. -/
noncomputable def boolOrWeight {n : ℕ} (x y : (Set.univ : Set (Fin n → Bool))) : ℝ := by
  classical
  exact if ((∀ k : Fin n, x.val k = false) ∧ ∃ j : Fin n, y.val = fun k ↦ decide (k = j)) ∨
      ((∀ k : Fin n, y.val k = false) ∧ ∃ j : Fin n, x.val = fun k ↦ decide (k = j))
    then 1 else 0

/-- Definitional unfolding of `QueryComplexity.boolOrWeight`. -/
lemma boolOrWeight_def {n : ℕ} (x y : (Set.univ : Set (Fin n → Bool))) :
    boolOrWeight x y = by
      classical
      exact if ((∀ k : Fin n, x.val k = false) ∧ ∃ j : Fin n, y.val = fun k ↦ decide (k = j)) ∨
          ((∀ k : Fin n, y.val k = false) ∧ ∃ j : Fin n, x.val = fun k ↦ decide (k = j))
        then 1 else 0 := by
  rfl

private def boolOrUnit {n : ℕ} (j : Fin n) : (Set.univ : Set (Fin n → Bool)) :=
  ⟨fun k ↦ decide (k = j), trivial⟩

private lemma boolOrUnit_injective {n : ℕ} : Function.Injective (@boolOrUnit n) :=
  fun j₁ j₂ h ↦ by simpa [boolOrUnit] using congr_fun (congr_arg Subtype.val h) j₁

private lemma boolOrWeight_zero_apply {n : ℕ} (y : (Set.univ : Set (Fin n → Bool))) :
    boolOrWeight ⟨fun _ ↦ false, trivial⟩ y =
      by classical exact if y ∈ Finset.univ.image boolOrUnit then 1 else 0 := by
  classical
  rw [boolOrWeight_def]
  have hnot_zero : ¬ ∃ j : Fin n, (fun _ : Fin n ↦ false) = fun k ↦ decide (k = j) := by
    rintro ⟨j, hj⟩; have := congr_fun hj j; simp at this
  have himg : (∃ j : Fin n, y.val = fun k ↦ decide (k = j)) ↔ y ∈ Finset.univ.image boolOrUnit := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, boolOrUnit]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨j, Subtype.ext hj.symm⟩,
      fun ⟨j, hj⟩ ↦ ⟨j, congr_arg Subtype.val hj.symm⟩⟩
  split_ifs with h1 h2 h3
  · rfl
  · rcases h1 with ⟨_, ha⟩ | ⟨_, hb⟩
    · exact False.elim (h2 (himg.mp ha))
    · exact False.elim (hnot_zero hb)
  · exact False.elim (h1 (Or.inl ⟨fun _ ↦ rfl, himg.mpr h3⟩))
  · rfl

/-- At the all-`false` vector $0^n$ and every coordinate $i$, `craRatio` of `boolOrWeight`
is $n$. -/
lemma craRatio_boolOrWeight_zero {n : ℕ} (i : Fin n) :
    craRatio Subtype.val boolOrWeight ⟨fun _ ↦ false, trivial⟩ i = (n : ℝ) := by
  classical
  let z₀ : (Set.univ : Set (Fin n → Bool)) := ⟨fun _ ↦ false, trivial⟩
  have hrow : craRowSum boolOrWeight z₀ = (n : ℝ) := by
    rw [craRowSum_apply, Finset.sum_congr rfl fun y _ ↦ boolOrWeight_zero_apply y,
      ← Finset.sum_filter, Finset.filter_univ_mem, Finset.sum_const,
      Finset.card_image_of_injective _ boolOrUnit_injective, Finset.card_fin, nsmul_eq_mul,
      mul_one]
  have hdiff : craDiffSum Subtype.val boolOrWeight z₀ i = 1 := by
    rw [craDiffSum_eq_sum_filter, Finset.sum_congr rfl fun y _ ↦ boolOrWeight_zero_apply y,
      ← Finset.sum_filter]
    have hfilt : (Finset.univ.filter fun y : (Set.univ : Set (Fin n → Bool)) ↦
        z₀.val i ≠ y.val i).filter (· ∈ Finset.univ.image boolOrUnit) = {boolOrUnit i} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_singleton, z₀]
      refine ⟨?_, ?_⟩
      · rintro ⟨hne, j, rfl⟩
        have hij : i = j := by simpa [boolOrUnit] using hne
        rw [hij]
      · rintro rfl; exact ⟨by simp [boolOrUnit], i, rfl⟩
    rw [hfilt, Finset.sum_singleton]
  rw [craRatio_apply, hrow, hdiff, div_one]

/-- **Linear Randomized Query Lower Bound for $n$-Bit Disjunction**: for $n \ge 1$,
$n / 6 \le \mathrm{randPartialQueryComplexity}(1/3, \mathrm{univ}, \mathrm{OR}_n)$. -/
theorem div_six_le_randPartialQueryComplexity_boolOr {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / 6 ≤
      (randPartialQueryComplexity (1 / 3) (Set.univ : Set (Fin n → Bool))
        (fun x ↦ boolOr x.val) : ℝ) := by
  classical
  let z₀ : (Set.univ : Set (Fin n → Bool)) := ⟨fun _ ↦ false, trivial⟩
  refine cra_div_six_le_randPartialQueryComplexity
    (Set.univ : Set (Fin n → Bool)) (fun x ↦ boolOr x.val) boolOrWeight (M := (n : ℝ))
    (by exact_mod_cast hn) (fun x y ↦ by rw [boolOrWeight_def]; split_ifs <;> norm_num)
    (fun x y ↦ by rw [boolOrWeight_def, boolOrWeight_def]; simp [or_comm]) (fun x y hfeq ↦ ?_)
    ⟨z₀, boolOrUnit ⟨0, hn⟩, ?_⟩ (fun x y i hWpos _ ↦ ?_)
  · rw [boolOrWeight_def]; split_ifs with h
    · exfalso; rcases h with ⟨hx0, j, hyj⟩ | ⟨hy0, j, hxj⟩
      · have hfx : boolOr x.val = false := (boolOr_eq_false_iff x.val).mpr hx0
        have hfy : boolOr y.val = true := (boolOr_eq_true_iff y.val).mpr ⟨j, by simp [hyj]⟩
        rw [hfx, hfy] at hfeq; exact Bool.false_ne_true hfeq
      · have hfy : boolOr y.val = false := (boolOr_eq_false_iff y.val).mpr hy0
        have hfx : boolOr x.val = true := (boolOr_eq_true_iff x.val).mpr ⟨j, by simp [hxj]⟩
        rw [hfx, hfy] at hfeq; exact Bool.false_ne_true hfeq.symm
    · rfl
  · rw [boolOrWeight_zero_apply]; simp [Finset.mem_image]
  · rw [boolOrWeight_def] at hWpos
    split_ifs at hWpos with h
    · rcases h with ⟨hx0, _⟩ | ⟨hy0, _⟩
      · have hx : x = z₀ := Subtype.ext (funext hx0)
        rw [hx, craRatio_boolOrWeight_zero i]; exact le_max_left _ _
      · have hy : y = z₀ := Subtype.ext (funext hy0)
        rw [hy, craRatio_boolOrWeight_zero i]; exact le_max_right _ _
    · linarith

end QueryComplexity

end
