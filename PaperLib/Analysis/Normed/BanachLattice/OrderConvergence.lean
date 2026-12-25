module

public import PaperLib.Algebra.VectorLattice.OrderConvergence
public import PaperLib.Analysis.Normed.BanachLattice.Basic
public import PaperLib.Topology.ContinuousMap.Cocompact.Order
public import Mathlib.MeasureTheory.Function.LpOrder
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Order Convergence and Unbounded Order Convergence in Riesz Spaces

This module develops sequential order convergence (`OrderNull`, `OrderTendsto`) and unbounded
order convergence (`UoTendsto` for sequences and `PaperLib.VectorLattice.UoTendsto` for arbitrary
preordered nets via `PaperLib.Algebra.VectorLattice.OrderConvergence`), together with explicit
bridges between sequential and net convergence and concrete characterizations in classical sequence
and function lattices:

1. **Core definitions and net `uo`-convergence**:
   - `OrderNull x` (`x_n →^o 0`): existence of an antitone sequence `z : ℕ → E` with
     `IsGLB (Set.range z) 0` dominating `|x_n|` eventually for every `k : ℕ`.
   - `OrderTendsto x l` (`x_n →^o l`): `OrderNull (fun n ↦ x n - l)`.
   - `UoTendsto x l` (`x_n →^{uo} l`): `OrderTendsto (fun n ↦ |x n - l| ⊓ u) 0` for every
     `u ≥ 0` in `E`.
   - `PaperLib.VectorLattice.UoTendsto x a` (`x_α →^{uo} a`): net unbounded order convergence
     `PaperLib.VectorLattice.OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0` for every `u ≥ 0`, together
     with the sequential bridges `PaperLib.VectorLattice.orderTendsto_of_seq` and
     `PaperLib.VectorLattice.uoTendsto_of_seq`.
2. **Algebraic, lattice, subsequence, boundedness, and comparison properties**:
   - Limits are unique (`OrderTendsto.unique`, `UoTendsto.unique`,
     `PaperLib.VectorLattice.UoTendsto.unique`); antitone sequences with infimum `0` order-converge
     to `0` (`orderTendsto_of_antitone_isGLB`), and constant sequences/nets converge to their value.
   - Compatibility with negation, addition, subtraction, real scalar multiplication, modulus,
     binary join, binary meet, strictly increasing subsequences, and domination, plus equivalence
     of net `UoTendsto` and `OrderTendsto` on eventually order-bounded directed nets
     (`PaperLib.VectorLattice.uoTendsto_iff_orderTendsto_of_eventually_bdd`).
   - Order-convergent sequences are order-bounded (`OrderTendsto.exists_abs_le`), norm-bounded in
     normed lattices with solid norm (`OrderTendsto.norm_bdd`), and unbounded-order convergent
     (`OrderTendsto.uoTendsto`).
3. **Concrete sequence and function lattice characterizations**:
   - In `ℝ`, sequential order convergence coincides with Euclidean convergence
     (`Real.orderTendsto_iff_tendsto`).
   - In `c₀ = C₀(ℕ, ℝ)`, order convergence implies coordinatewise convergence
     (`ZeroAtInftyContinuousMap.tendsto_apply_of_orderTendsto`) and is equivalent to coordinatewise
     convergence together with order boundedness
     (`ZeroAtInftyContinuousMap.orderTendsto_iff_pointwise_and_orderBdd`).
   - In `X →ᵇ ℝ`, uniform (norm) convergence implies order convergence
     (`BoundedContinuousFunction.orderTendsto_of_tendsto_norm`), and for discrete `X` order
     convergence is equivalent to pointwise convergence together with norm boundedness
     (`BoundedContinuousFunction.tendsto_apply_of_orderTendsto_of_discrete`,
     `BoundedContinuousFunction.orderTendsto_iff_pointwise_and_normBdd`).
   - In `ℓ^p = MeasureTheory.Lp ℝ p Measure.count` (`0 ≤ p ≤ ∞`), order convergence implies
     coordinatewise convergence (`MeasureTheory.Lp.tendsto_apply_of_orderTendsto`).

## Main declarations

- `OrderNull`, `orderNull_iff`, `OrderTendsto`, `orderTendsto_iff_orderNull`, `orderTendsto_iff`
- `UoTendsto`, `uoTendsto_iff`, `uoTendsto_iff_uoNull`
- `PaperLib.VectorLattice.UoTendsto`, `PaperLib.VectorLattice.uoTendsto_def`,
  `PaperLib.VectorLattice.uoTendsto_iff`, `PaperLib.VectorLattice.orderTendsto_of_seq`,
  `PaperLib.VectorLattice.uoTendsto_of_seq`, `PaperLib.VectorLattice.UoTendsto.neg`,
  `PaperLib.VectorLattice.OrderTendsto.uoTendsto`, `PaperLib.VectorLattice.uoTendsto_const`,
  `PaperLib.VectorLattice.UoTendsto.unique`, `PaperLib.VectorLattice.UoTendsto.add`,
  `PaperLib.VectorLattice.UoTendsto.sub`, `PaperLib.VectorLattice.UoTendsto.abs`,
  `PaperLib.VectorLattice.uoTendsto_iff_orderTendsto_of_eventually_bdd`
- `orderTendsto_of_antitone_isGLB`, `orderTendsto_const`, `OrderTendsto.unique`,
  `OrderTendsto.neg`, `OrderTendsto.add`, `OrderTendsto.sub`, `OrderTendsto.smul`,
  `OrderTendsto.abs`, `OrderTendsto.sup`, `OrderTendsto.inf`, `OrderTendsto.comp_strictMono`,
  `orderTendsto_of_abs_sub_le`, `OrderTendsto.exists_abs_le`, `OrderTendsto.norm_bdd`,
  `OrderTendsto.uoTendsto`
- `uoTendsto_const`, `UoTendsto.unique`, `UoTendsto.neg`, `UoTendsto.add`, `UoTendsto.sub`,
  `UoTendsto.comp_strictMono`
- `Real.orderTendsto_iff_tendsto`
- `ZeroAtInftyContinuousMap.tendsto_apply_of_orderTendsto`,
  `ZeroAtInftyContinuousMap.orderTendsto_iff_pointwise_and_orderBdd`
- `BoundedContinuousFunction.orderTendsto_of_tendsto_norm`,
  `BoundedContinuousFunction.tendsto_apply_of_orderTendsto_of_discrete`,
  `BoundedContinuousFunction.orderTendsto_iff_pointwise_and_normBdd`
- `MeasureTheory.Lp.tendsto_apply_of_orderTendsto`

## References

* Tomasz Kania, Jarosław Swaczyna, *Bourgain-uo sequential completeness in vector lattices*,
  arXiv:2512.14949 (2025) (source licensed under CC BY 4.0).
-/

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal ZeroAtInfty

/-! ### Core Definitions: Order Convergence and Unbounded Order Convergence -/

section CoreDefs

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- A sequence `x : ℕ → E` in a lattice-ordered abelian group *order-converges to `0`* (`OrderNull`)
if there exists a decreasing sequence `z : ℕ → E` with greatest lower bound `0` such that for
every `k : ℕ`, `|x n| ≤ z k` holds for all sufficiently large `n`. -/
@[expose] public def OrderNull (x : ℕ → E) : Prop :=
  ∃ z : ℕ → E, Antitone z ∧ IsGLB (range z) 0 ∧
    ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, |x n| ≤ z k

omit [IsOrderedAddMonoid E] in
/-- Defining equivalence for `OrderNull`. -/
@[grind =]
public theorem orderNull_iff (x : ℕ → E) :
    OrderNull x ↔
      ∃ z : ℕ → E, Antitone z ∧ IsGLB (range z) 0 ∧
        ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, |x n| ≤ z k :=
  Iff.rfl

/-- A sequence `x : ℕ → E` *order-converges* to `l : E` if `x n - l` order-converges to `0`. -/
@[expose] public def OrderTendsto (x : ℕ → E) (l : E) : Prop :=
  OrderNull (fun n ↦ x n - l)

omit [IsOrderedAddMonoid E] in
/-- Unfolding `OrderTendsto` in terms of `OrderNull`. -/
@[grind =]
public theorem orderTendsto_iff_orderNull (x : ℕ → E) (l : E) :
    OrderTendsto x l ↔ OrderNull (fun n ↦ x n - l) :=
  Iff.rfl

omit [IsOrderedAddMonoid E] in
/-- Explicit witness characterization of `OrderTendsto`. -/
@[grind =]
public theorem orderTendsto_iff (x : ℕ → E) (l : E) :
    OrderTendsto x l ↔
      ∃ z : ℕ → E, Antitone z ∧ IsGLB (range z) 0 ∧
        ∀ k : ℕ, ∃ N : ℕ, ∀ n ≥ N, |x n - l| ≤ z k :=
  Iff.rfl

/-- A sequence `x : ℕ → E` *unbounded-order converges* (`uo`-converges) to `l : E` if
`|x n - l| ⊓ u` order-converges to `0` for every positive element `u ≥ 0`. -/
@[expose] public def UoTendsto (x : ℕ → E) (l : E) : Prop :=
  ∀ u : E, 0 ≤ u → OrderTendsto (fun n ↦ |x n - l| ⊓ u) 0

omit [IsOrderedAddMonoid E] in
/-- Defining equivalence for `UoTendsto`. -/
@[grind =]
public theorem uoTendsto_iff (x : ℕ → E) (l : E) :
    UoTendsto x l ↔ ∀ u : E, 0 ≤ u → OrderTendsto (fun n ↦ |x n - l| ⊓ u) 0 :=
  Iff.rfl

omit [IsOrderedAddMonoid E] in
/-- Translation equivalence for `UoTendsto`. -/
@[grind =]
public theorem uoTendsto_iff_uoNull (x : ℕ → E) (l : E) :
    UoTendsto x l ↔ UoTendsto (fun n ↦ x n - l) 0 := by
  simp only [uoTendsto_iff, sub_zero]

end CoreDefs

private lemma inf_le_inf_add_inf_of_nonneg {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {c d u : E} (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) :
    (c + d) ⊓ u ≤ (c ⊓ u) + (d ⊓ u) := by
  let _ : DistribLattice E := AddCommGroup.toDistribLattice E
  rw [inf_add, add_inf, add_inf]
  exact le_inf (le_inf inf_le_left (inf_le_right.trans (le_add_of_nonneg_left hc)))
    (le_inf (inf_le_right.trans (le_add_of_nonneg_right hd))
      (inf_le_right.trans (le_add_of_nonneg_right hu)))

/-! ### Unbounded Order Convergence for Nets and Sequential Bridges -/

namespace PaperLib.VectorLattice

section UoConvergence

/-- Unbounded order convergence (`uo`-convergence) of a net `x : Γ → E` to `a` (`x_α →^{uo} a`):
`|x α - a| ⊓ u →^o 0` for every nonnegative `u ∈ E`. -/
@[expose] public def UoTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) : Prop :=
  ∀ ⦃u : E⦄, 0 ≤ u → OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0

/-- Definitional unfolding of `PaperLib.VectorLattice.UoTendsto`. -/
public lemma uoTendsto_def {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) :
    UoTendsto x a = (∀ ⦃u : E⦄, 0 ≤ u → OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0) :=
  rfl

/-- Unfolding characterization of `PaperLib.VectorLattice.UoTendsto`. -/
public lemma uoTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} :
    UoTendsto x a ↔ ∀ ⦃u : E⦄, 0 ≤ u → OrderTendsto (fun α ↦ |x α - a| ⊓ u) 0 :=
  Iff.rfl

/-- Every sequentially order-convergent sequence `x : ℕ → E` order-converges in the net sense
`PaperLib.VectorLattice.OrderTendsto`. -/
public theorem orderTendsto_of_seq {E : Type*} [AddCommGroup E] [Lattice E]
    {x : ℕ → E} {l : E} (hx : _root_.OrderTendsto x l) : OrderTendsto x l := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  refine orderTendsto_iff.mpr ⟨range z, range_nonempty z, ?_, hz_glb, ?_⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    exact ⟨z (max i j), ⟨max i j, rfl⟩,
      hz_anti (le_max_left i j), hz_anti (le_max_right i j)⟩
  · rintro _ ⟨k, rfl⟩
    exact hN k

/-- Every sequentially `uo`-convergent sequence `x : ℕ → E` `uo`-converges in the net sense
`PaperLib.VectorLattice.UoTendsto`. -/
public theorem uoTendsto_of_seq {E : Type*} [AddCommGroup E] [Lattice E]
    {x : ℕ → E} {l : E} (hx : _root_.UoTendsto x l) : UoTendsto x l :=
  fun _ hu ↦ orderTendsto_of_seq (hx _ hu)

section OrderedGroupUo

variable {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]

/-- `UoTendsto` is preserved by negation. -/
public theorem UoTendsto.neg {x : Γ → E} {a : E} (hx : UoTendsto x a) :
    UoTendsto (fun α ↦ -x α) (-a) := fun u hu ↦ by
  have hEq : (fun α ↦ |-x α - -a| ⊓ u) = fun α ↦ |x α - a| ⊓ u := by
    funext α; rw [show -x α - -a = -(x α - a) by abel, abs_neg]
  exact hEq ▸ hx hu

variable [IsOrderedAddMonoid E]

/-- Every order-convergent net is unbounded-order convergent. -/
public theorem OrderTendsto.uoTendsto {x : Γ → E} {a : E} (hx : OrderTendsto x a) :
    UoTendsto x a := by
  intro u hu
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg (le_inf (abs_nonneg (x α - a)) hu)]
  exact inf_le_left.trans (hα₀ α hα)

/-- A constant net on a nonempty preorder `uo`-converges to its value. -/
public theorem uoTendsto_const [Nonempty Γ] (a : E) : UoTendsto (fun _ : Γ ↦ a) a :=
  OrderTendsto.uoTendsto (orderTendsto_const a)

/-- Limits under `UoTendsto` on a directed index set are unique. -/
public theorem UoTendsto.unique [IsDirectedOrder Γ] {x : Γ → E} {a b : E}
    (ha : UoTendsto x a) (hb : UoTendsto x b) : a = b := by
  let u : E := |a - b|
  have hu : 0 ≤ u := abs_nonneg (a - b)
  have hsum : OrderTendsto (fun α ↦ (|x α - a| ⊓ u) + (|x α - b| ⊓ u)) 0 := by
    simpa using (ha hu).add (hb hu)
  obtain ⟨S, _, _, hglb, hbound⟩ := orderTendsto_iff.mp hsum
  have hle_S : ∀ s ∈ S, u ≤ s := fun s hs ↦ by
    obtain ⟨α₀, hα₀⟩ := hbound s hs
    have htri : u ≤ |x α₀ - a| + |x α₀ - b| := by
      calc |a - b| = |(a - x α₀) + (x α₀ - b)| := by abel_nf
        _ ≤ |a - x α₀| + |x α₀ - b| := abs_add_le _ _
        _ = |x α₀ - a| + |x α₀ - b| := by rw [abs_sub_comm]
    have hu_le : u ≤ (|x α₀ - a| ⊓ u) + (|x α₀ - b| ⊓ u) :=
      (le_inf htri le_rfl).trans
        (inf_le_inf_add_inf_of_nonneg (abs_nonneg _) (abs_nonneg _) hu)
    have hnn : 0 ≤ (|x α₀ - a| ⊓ u) + (|x α₀ - b| ⊓ u) :=
      add_nonneg (le_inf (abs_nonneg _) hu) (le_inf (abs_nonneg _) hu)
    exact hu_le.trans (by simpa [sub_zero, abs_of_nonneg hnn] using hα₀ α₀ le_rfl)
  have hu0 : |a - b| ≤ 0 := hglb.2 hle_S
  exact le_antisymm (sub_nonpos.mp ((le_abs_self (a - b)).trans hu0))
    (sub_nonpos.mp (by simpa [neg_sub] using (neg_le_abs (a - b)).trans hu0))

/-- `UoTendsto` is preserved by addition of nets on a directed index set. -/
public theorem UoTendsto.add [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
    (hx : UoTendsto x a) (hy : UoTendsto y b) :
    UoTendsto (fun α ↦ x α + y α) (a + b) := by
  intro u hu
  have hsum : OrderTendsto (fun α ↦ (|x α - a| ⊓ u) + (|y α - b| ⊓ u)) 0 := by
    simpa using (hx hu).add (hy hu)
  have h0 : OrderTendsto (fun _ : Γ ↦ (0 : E)) 0 := by
    obtain ⟨S, ⟨s₀, hs₀⟩, _, _, hbound⟩ := orderTendsto_iff.mp hsum
    obtain ⟨α₀, _⟩ := hbound s₀ hs₀
    let _ : Nonempty Γ := ⟨α₀⟩
    exact orderTendsto_const 0
  refine OrderTendsto.squeeze h0 hsum (fun α ↦ le_inf (abs_nonneg _) hu) fun α ↦ ?_
  have htri : |(x α + y α) - (a + b)| ≤ |x α - a| + |y α - b| := by
    calc |(x α + y α) - (a + b)| = |(x α - a) + (y α - b)| := by abel_nf
      _ ≤ |x α - a| + |y α - b| := abs_add_le _ _
  exact (inf_le_inf_right u htri).trans
    (inf_le_inf_add_inf_of_nonneg (abs_nonneg _) (abs_nonneg _) hu)

/-- `UoTendsto` is preserved by subtraction of nets on a directed index set. -/
public theorem UoTendsto.sub [IsDirectedOrder Γ] {x y : Γ → E} {a b : E}
    (hx : UoTendsto x a) (hy : UoTendsto y b) :
    UoTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- `UoTendsto` is preserved by lattice modulus `|·|`. -/
public theorem UoTendsto.abs {x : Γ → E} {a : E} (hx : UoTendsto x a) :
    UoTendsto (fun α ↦ |x α|) |a| := by
  intro u hu
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp (hx hu)
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα ↦ ?_⟩
  rw [sub_zero, abs_of_nonneg (le_inf (abs_nonneg _) hu)]
  have h1 : |(|x α| - |a|)| ⊓ u ≤ |x α - a| ⊓ u :=
    inf_le_inf_right u (abs_abs_sub_abs_le (x α) a)
  exact h1.trans (by simpa [sub_zero, abs_of_nonneg (le_inf (abs_nonneg _) hu)] using hα₀ α hα)

/-- On an eventually order-bounded directed net (`∃ α₀, ∃ b ≥ 0, ∀ α ≥ α₀, |x α| ≤ b`),
`UoTendsto` and `OrderTendsto` coincide. -/
public theorem uoTendsto_iff_orderTendsto_of_eventually_bdd [IsDirectedOrder Γ] {x : Γ → E} {a : E}
    (hbdd : ∃ α₀ : Γ, ∃ b : E, 0 ≤ b ∧ ∀ α ≥ α₀, |x α| ≤ b) :
    UoTendsto x a ↔ OrderTendsto x a := by
  refine ⟨fun huo ↦ ?_, OrderTendsto.uoTendsto⟩
  obtain ⟨α₀, b, hb, hα₀⟩ := hbdd
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp (huo (add_nonneg hb (abs_nonneg a)))
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₁, hα₁⟩ := hbound s hs
  obtain ⟨γ, hγ₀, hγ₁⟩ := exists_ge_ge α₀ α₁
  refine ⟨γ, fun α hα ↦ ?_⟩
  have hle : |x α - a| ≤ b + |a| := by
    calc |x α - a| = |x α + (-a)| := by rw [sub_eq_add_neg]
      _ ≤ |x α| + |-a| := abs_add_le _ _
      _ = |x α| + |a| := by rw [abs_neg]
      _ ≤ b + |a| := add_le_add_left (hα₀ α (hγ₀.trans hα)) |a|
  have heq : |x α - a| ⊓ (b + |a|) = |x α - a| := inf_eq_left.mpr hle
  have hs_le := hα₁ α (hγ₁.trans hα)
  rwa [sub_zero, heq, abs_of_nonneg (abs_nonneg (x α - a))] at hs_le

end OrderedGroupUo

end UoConvergence

end PaperLib.VectorLattice

/-! ### Algebraic, Lattice, Subsequence, and Comparison Properties -/

section LatticeGroupProperties

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Recursive finite-prefix upper bound `b₀ ⊔ |x 0| ⊔ ⋯ ⊔ |x (m - 1)|` without `OrderBot`. -/
private def seqAbsBound (x : ℕ → E) (b₀ : E) : ℕ → E
  | 0 => b₀
  | m + 1 => seqAbsBound x b₀ m ⊔ |x m|

omit [IsOrderedAddMonoid E] in
private lemma le_seqAbsBound (x : ℕ → E) (b₀ : E) (m : ℕ) : b₀ ≤ seqAbsBound x b₀ m := by
  induction m with
  | zero => exact le_rfl
  | succ m ih => exact ih.trans le_sup_left

omit [IsOrderedAddMonoid E] in
private lemma abs_le_seqAbsBound_of_lt (x : ℕ → E) (b₀ : E) {m n : ℕ} (hn : n < m) :
    |x n| ≤ seqAbsBound x b₀ m := by
  induction m with
  | zero => exact absurd hn (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
    · exact (ih hlt).trans le_sup_left
    · exact le_sup_right

/-- If `z₁, z₂ : ℕ → E` are antitone with infimum `0`, then `k ↦ z₁ k + z₂ k` also has
infimum `0`. -/
private lemma isGLB_range_add_zero {z₁ z₂ : ℕ → E}
    (hz₁_anti : Antitone z₁) (hz₁_glb : IsGLB (range z₁) 0)
    (hz₂_anti : Antitone z₂) (hz₂_glb : IsGLB (range z₂) 0) :
    IsGLB (range fun k ↦ z₁ k + z₂ k) 0 := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact add_nonneg (hz₁_glb.1 ⟨k, rfl⟩) (hz₂_glb.1 ⟨k, rfl⟩)
  · intro w hw
    have hw_le_z₂ : ∀ j : ℕ, w ≤ z₂ j := fun j ↦ by
      have hsub : w - z₂ j ∈ lowerBounds (range z₁) := by
        rintro _ ⟨k, rfl⟩
        rw [sub_le_iff_le_add]
        by_cases hjk : j ≤ k
        · exact (hw ⟨k, rfl⟩).trans (add_le_add le_rfl (hz₂_anti hjk))
        · exact (hw ⟨j, rfl⟩).trans (add_le_add (hz₁_anti (Nat.le_of_not_ge hjk)) le_rfl)
      exact sub_nonpos.mp (hz₁_glb.2 hsub)
    exact hz₂_glb.2 (by rintro _ ⟨j, rfl⟩; exact hw_le_z₂ j)

omit [IsOrderedAddMonoid E] in
private lemma orderTendsto_congr {u v : ℕ → E} {a b : E} (hu : OrderTendsto u a)
    (huv : ∀ n, u n = v n) (hab : a = b) : OrderTendsto v b := by
  have hfun : u = v := funext huv
  subst hfun hab
  exact hu

/-- Every decreasing sequence in `E` with infimum `0` order-converges to `0`. -/
public theorem orderTendsto_of_antitone_isGLB {z : ℕ → E}
    (hz_anti : Antitone z) (hz_glb : IsGLB (range z) 0) : OrderTendsto z 0 := by
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ⟨k, fun n hn ↦ ?_⟩⟩
  dsimp only
  rw [sub_zero, abs_of_nonneg (hz_glb.1 ⟨n, rfl⟩)]
  exact hz_anti hn

/-- Every constant sequence order-converges to its constant value. -/
public theorem orderTendsto_const (l : E) : OrderTendsto (fun _ : ℕ ↦ l) l := by
  refine ⟨fun _ ↦ 0, antitone_const, ?_, fun _ ↦ ⟨0, fun _ _ ↦ by simp⟩⟩
  rw [range_const]
  exact isGLB_singleton

/-- Order limits in a lattice-ordered abelian group are unique. -/
public theorem OrderTendsto.unique {x : ℕ → E} {l₁ l₂ : E}
    (h₁ : OrderTendsto x l₁) (h₂ : OrderTendsto x l₂) : l₁ = l₂ :=
  (PaperLib.VectorLattice.orderTendsto_of_seq h₁).unique
    (PaperLib.VectorLattice.orderTendsto_of_seq h₂)

omit [IsOrderedAddMonoid E] in
/-- Negation preserves order convergence. -/
public theorem OrderTendsto.neg {x : ℕ → E} {l : E} (hx : OrderTendsto x l) :
    OrderTendsto (fun n ↦ -x n) (-l) := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
  obtain ⟨N, h⟩ := hN k
  refine ⟨N, fun n hn ↦ ?_⟩
  dsimp only
  have heq : -x n - -l = -(x n - l) := by abel
  rw [heq, abs_neg]
  exact h n hn

/-- Addition preserves order convergence. -/
public theorem OrderTendsto.add {x y : ℕ → E} {l₁ l₂ : E}
    (hx : OrderTendsto x l₁) (hy : OrderTendsto y l₂) :
    OrderTendsto (fun n ↦ x n + y n) (l₁ + l₂) := by
  obtain ⟨z₁, hz₁_anti, hz₁_glb, hN₁⟩ := hx
  obtain ⟨z₂, hz₂_anti, hz₂_glb, hN₂⟩ := hy
  refine ⟨fun k ↦ z₁ k + z₂ k, hz₁_anti.add hz₂_anti,
    isGLB_range_add_zero hz₁_anti hz₁_glb hz₂_anti hz₂_glb, fun k ↦ ?_⟩
  obtain ⟨N₁, h1⟩ := hN₁ k
  obtain ⟨N₂, h2⟩ := hN₂ k
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  dsimp only
  calc |(x n + y n) - (l₁ + l₂)|
    _ = |(x n - l₁) + (y n - l₂)| := by congr 1; abel
    _ ≤ |x n - l₁| + |y n - l₂| := abs_add_le _ _
    _ ≤ z₁ k + z₂ k := add_le_add (h1 n ((le_max_left _ _).trans hn))
        (h2 n ((le_max_right _ _).trans hn))

/-- Subtraction preserves order convergence. -/
public theorem OrderTendsto.sub {x y : ℕ → E} {l₁ l₂ : E}
    (hx : OrderTendsto x l₁) (hy : OrderTendsto y l₂) :
    OrderTendsto (fun n ↦ x n - y n) (l₁ - l₂) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

omit [IsOrderedAddMonoid E] in
/-- Domination (squeeze) principle for order convergence: if `|x n - l| ≤ y n` for all `n` and
`y` order-converges to `0`, then `x` order-converges to `l`. -/
public theorem orderTendsto_of_abs_sub_le {x y : ℕ → E} {l : E}
    (hxy : ∀ n, |x n - l| ≤ y n) (hy : OrderTendsto y 0) : OrderTendsto x l := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hy
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
  obtain ⟨N, h⟩ := hN k
  refine ⟨N, fun n hn ↦ (hxy n).trans ((le_abs_self (y n)).trans ?_)⟩
  have h1 := h n hn
  dsimp only at h1
  rwa [sub_zero] at h1

omit [IsOrderedAddMonoid E] in
/-- Passing to a strictly increasing subsequence preserves order convergence. -/
public theorem OrderTendsto.comp_strictMono {x : ℕ → E} {l : E}
    (hx : OrderTendsto x l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    OrderTendsto (x ∘ φ) l := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
  obtain ⟨N, h⟩ := hN k
  exact ⟨N, fun n hn ↦ h (φ n) (hn.trans (hφ.id_le n))⟩

private lemma OrderTendsto.abs_sub_null {x : ℕ → E} {l : E} (hx : OrderTendsto x l) :
    OrderTendsto (fun n ↦ |x n - l|) 0 := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
  obtain ⟨N, h⟩ := hN k
  refine ⟨N, fun n hn ↦ ?_⟩
  dsimp only
  rw [sub_zero, abs_abs]
  exact h n hn

/-- Taking absolute values preserves order convergence. -/
public theorem OrderTendsto.abs {x : ℕ → E} {l : E} (hx : OrderTendsto x l) :
    OrderTendsto (fun n ↦ |x n|) |l| :=
  orderTendsto_of_abs_sub_le (fun n ↦ abs_abs_sub_abs_le (x n) l) hx.abs_sub_null

private lemma abs_sup_sub_sup_le (a₁ b₁ a₂ b₂ : E) :
    |(a₁ ⊔ b₁) - (a₂ ⊔ b₂)| ≤ |a₁ - a₂| + |b₁ - b₂| := by
  have hdir (u₁ v₁ u₂ v₂ : E) : (u₁ ⊔ v₁) - (u₂ ⊔ v₂) ≤ |u₁ - u₂| + |v₁ - v₂| := by
    rw [sub_le_iff_le_add]
    refine sup_le ?_ ?_
    · calc u₁
        _ = (u₁ - u₂) + u₂ := by abel
        _ ≤ |u₁ - u₂| + u₂ := add_le_add (le_abs_self _) le_rfl
        _ ≤ (|u₁ - u₂| + |v₁ - v₂|) + (u₂ ⊔ v₂) :=
          add_le_add (le_add_of_nonneg_right (abs_nonneg _)) le_sup_left
    · calc v₁
        _ = (v₁ - v₂) + v₂ := by abel
        _ ≤ |v₁ - v₂| + v₂ := add_le_add (le_abs_self _) le_rfl
        _ ≤ (|u₁ - u₂| + |v₁ - v₂|) + (u₂ ⊔ v₂) :=
          add_le_add (le_add_of_nonneg_left (abs_nonneg _)) le_sup_right
  refine sup_le (hdir a₁ b₁ a₂ b₂) ?_
  rw [neg_sub]
  simpa only [abs_sub_comm a₂ a₁, abs_sub_comm b₂ b₁] using hdir a₂ b₂ a₁ b₁

/-- Binary join preserves order convergence. -/
public theorem OrderTendsto.sup {x y : ℕ → E} {l₁ l₂ : E}
    (hx : OrderTendsto x l₁) (hy : OrderTendsto y l₂) :
    OrderTendsto (fun n ↦ x n ⊔ y n) (l₁ ⊔ l₂) := by
  have hsum : OrderTendsto (fun n ↦ |x n - l₁| + |y n - l₂|) 0 := by
    simpa only [add_zero] using hx.abs_sub_null.add hy.abs_sub_null
  exact orderTendsto_of_abs_sub_le (fun n ↦ abs_sup_sub_sup_le (x n) (y n) l₁ l₂) hsum

/-- Binary meet preserves order convergence. -/
public theorem OrderTendsto.inf {x y : ℕ → E} {l₁ l₂ : E}
    (hx : OrderTendsto x l₁) (hy : OrderTendsto y l₂) :
    OrderTendsto (fun n ↦ x n ⊓ y n) (l₁ ⊓ l₂) :=
  orderTendsto_congr (hx.neg.sup hy.neg).neg
    (fun n ↦ by simp [neg_sup]) (by simp [neg_sup])

/-- Every order-convergent sequence is order-bounded. -/
public theorem OrderTendsto.exists_abs_le {x : ℕ → E} {l : E} (hx : OrderTendsto x l) :
    ∃ y : E, 0 ≤ y ∧ ∀ n, |x n| ≤ y := by
  obtain ⟨z, _, hz_glb, hN⟩ := hx
  obtain ⟨N, htail⟩ := hN 0
  refine ⟨seqAbsBound x (z 0 + |l|) N, ?_, fun n ↦ ?_⟩
  · exact (add_nonneg (hz_glb.1 ⟨0, rfl⟩) (abs_nonneg l)).trans (le_seqAbsBound x _ N)
  · by_cases hn : n < N
    · exact abs_le_seqAbsBound_of_lt x _ hn
    · have htail' : |x n| ≤ z 0 + |l| := by
        calc |x n|
          _ = |(x n - l) + l| := by congr 1; abel
          _ ≤ |x n - l| + |l| := abs_add_le _ _
          _ ≤ z 0 + |l| := add_le_add (htail n (Nat.le_of_not_gt hn)) le_rfl
      exact htail'.trans (le_seqAbsBound x _ N)

/-- Every order-convergent sequence also unbounded-order converges to the same limit. -/
public theorem OrderTendsto.uoTendsto {x : ℕ → E} {l : E} (hx : OrderTendsto x l) :
    UoTendsto x l := by
  intro u hu
  refine orderTendsto_of_abs_sub_le (y := fun n ↦ |x n - l|) (fun n ↦ ?_) hx.abs_sub_null
  rw [sub_zero, abs_of_nonneg (le_inf (abs_nonneg _) hu)]
  exact inf_le_left

/-- Every constant sequence `uo`-converges to its constant value. -/
public theorem uoTendsto_const (l : E) : UoTendsto (fun _ : ℕ ↦ l) l :=
  (orderTendsto_const l).uoTendsto

/-- Unbounded-order limits in a lattice-ordered abelian group are unique. -/
public theorem UoTendsto.unique {x : ℕ → E} {l₁ l₂ : E}
    (h₁ : UoTendsto x l₁) (h₂ : UoTendsto x l₂) : l₁ = l₂ :=
  (PaperLib.VectorLattice.uoTendsto_of_seq h₁).unique
    (PaperLib.VectorLattice.uoTendsto_of_seq h₂)

omit [IsOrderedAddMonoid E] in
/-- Negation preserves unbounded-order convergence. -/
public theorem UoTendsto.neg {x : ℕ → E} {l : E} (hx : UoTendsto x l) :
    UoTendsto (fun n ↦ -x n) (-l) := by
  intro u hu
  have heq : (fun n ↦ |-x n - -l| ⊓ u) = fun n ↦ |x n - l| ⊓ u := by
    ext n
    have hsub : -x n - -l = -(x n - l) := by abel
    rw [hsub, abs_neg]
  rw [heq]
  exact hx u hu

/-- Addition preserves unbounded-order convergence. -/
public theorem UoTendsto.add {x y : ℕ → E} {l₁ l₂ : E}
    (hx : UoTendsto x l₁) (hy : UoTendsto y l₂) :
    UoTendsto (fun n ↦ x n + y n) (l₁ + l₂) := by
  intro u hu
  have hsum : OrderTendsto (fun n ↦ (|x n - l₁| ⊓ u) + (|y n - l₂| ⊓ u)) 0 := by
    simpa only [add_zero] using (hx u hu).add (hy u hu)
  refine orderTendsto_of_abs_sub_le (fun n ↦ ?_) hsum
  rw [sub_zero, abs_of_nonneg (le_inf (abs_nonneg _) hu)]
  have h1 : |(x n + y n) - (l₁ + l₂)| ⊓ u ≤ (|x n - l₁| + |y n - l₂|) ⊓ u := by
    refine inf_le_inf_right u ?_
    have heq : (x n + y n) - (l₁ + l₂) = (x n - l₁) + (y n - l₂) := by abel
    rw [heq]
    exact abs_add_le _ _
  exact h1.trans (inf_le_inf_add_inf_of_nonneg (abs_nonneg _) (abs_nonneg _) hu)

/-- Subtraction preserves unbounded-order convergence. -/
public theorem UoTendsto.sub {x y : ℕ → E} {l₁ l₂ : E}
    (hx : UoTendsto x l₁) (hy : UoTendsto y l₂) :
    UoTendsto (fun n ↦ x n - y n) (l₁ - l₂) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

omit [IsOrderedAddMonoid E] in
/-- Passing to a strictly increasing subsequence preserves unbounded-order convergence. -/
public theorem UoTendsto.comp_strictMono {x : ℕ → E} {l : E}
    (hx : UoTendsto x l) {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    UoTendsto (x ∘ φ) l :=
  fun u hu ↦ (hx u hu).comp_strictMono hφ

end LatticeGroupProperties

/-! ### Scalar Multiplication and Norm Boundedness -/

section RieszAndNormed

/-- Scalar multiplication by a real number preserves order convergence in any ordered real Riesz
space. -/
public theorem OrderTendsto.smul {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [Module ℝ E] [IsOrderedModule ℝ E] {x : ℕ → E} {l : E}
    (hx : OrderTendsto x l) (c : ℝ) :
    OrderTendsto (fun n ↦ c • x n) (c • l) := by
  have hpos_sup : ∀ {a : ℝ} (ha : 0 < a) (u v : E), (a • u) ⊔ (a • v) = a • (u ⊔ v) := by
    intro a ha u v
    refine le_antisymm
      (sup_le (smul_le_smul_of_nonneg_left le_sup_left ha.le)
        (smul_le_smul_of_nonneg_left le_sup_right ha.le)) ?_
    have hinv : u ⊔ v ≤ a⁻¹ • ((a • u) ⊔ (a • v)) := by
      refine sup_le ?_ ?_
      · calc u
          _ = a⁻¹ • (a • u) := (inv_smul_smul₀ ha.ne' u).symm
          _ ≤ a⁻¹ • ((a • u) ⊔ (a • v)) :=
            smul_le_smul_of_nonneg_left le_sup_left (inv_nonneg.mpr ha.le)
      · calc v
          _ = a⁻¹ • (a • v) := (inv_smul_smul₀ ha.ne' v).symm
          _ ≤ a⁻¹ • ((a • u) ⊔ (a • v)) :=
            smul_le_smul_of_nonneg_left le_sup_right (inv_nonneg.mpr ha.le)
    calc a • (u ⊔ v)
      _ ≤ a • (a⁻¹ • ((a • u) ⊔ (a • v))) := smul_le_smul_of_nonneg_left hinv ha.le
      _ = (a • u) ⊔ (a • v) := smul_inv_smul₀ ha.ne' _
  have habs_smul : ∀ (a : ℝ) (v : E), |a • v| = |a| • |v| := by
    intro a v
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha]
      rcases ha.eq_or_lt with rfl | hpos
      · simp
      · change (a • v) ⊔ -(a • v) = a • (v ⊔ -v)
        rw [← smul_neg]
        exact hpos_sup hpos v (-v)
    · have hneg : 0 < -a := neg_pos.mpr (lt_of_not_ge ha)
      rw [abs_of_neg (lt_of_not_ge ha)]
      have h1 : a • v = (-a) • (-v) := by rw [neg_smul, smul_neg, neg_neg]
      rw [h1]
      change ((-a) • (-v)) ⊔ -((-a) • (-v)) = (-a) • (v ⊔ -v)
      rw [← smul_neg, hpos_sup hneg (-v) (-(-v)), neg_neg, sup_comm]
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  refine ⟨fun k ↦ |c| • z k, fun _ _ h ↦ smul_le_smul_of_nonneg_left (hz_anti h) (abs_nonneg c),
    ?_, fun k ↦ ?_⟩
  · by_cases hc : c = 0
    · subst hc
      simp only [abs_zero, zero_smul, range_const]
      exact isGLB_singleton
    · have hc_pos : 0 < |c| := abs_pos.mpr hc
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨k, rfl⟩
        exact smul_nonneg hc_pos.le (hz_glb.1 ⟨k, rfl⟩)
      · have hinv_lb : |c|⁻¹ • w ∈ lowerBounds (range z) := by
          rintro _ ⟨k, rfl⟩
          calc |c|⁻¹ • w
            _ ≤ |c|⁻¹ • (|c| • z k) :=
              smul_le_smul_of_nonneg_left (hw ⟨k, rfl⟩) (inv_nonneg.mpr hc_pos.le)
            _ = z k := inv_smul_smul₀ hc_pos.ne' (z k)
        calc w
          _ = |c| • (|c|⁻¹ • w) := (smul_inv_smul₀ hc_pos.ne' w).symm
          _ ≤ |c| • (0 : E) := smul_le_smul_of_nonneg_left (hz_glb.2 hinv_lb) hc_pos.le
          _ = 0 := smul_zero |c|
  · obtain ⟨N, h⟩ := hN k
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp only
    rw [← smul_sub, habs_smul]
    exact smul_le_smul_of_nonneg_left (h n hn) (abs_nonneg c)

/-- In a normed lattice with solid norm, every order-convergent sequence is norm-bounded. -/
public theorem OrderTendsto.norm_bdd {E : Type*} [NormedAddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] {x : ℕ → E} {l : E}
    (hx : OrderTendsto x l) : BddAbove (range fun n ↦ ‖x n‖) := by
  obtain ⟨y, hy0, hy⟩ := hx.exists_abs_le
  refine ⟨‖y‖, ?_⟩
  rintro _ ⟨n, rfl⟩
  have hle : |x n| ≤ |y| := (hy n).trans_eq (abs_of_nonneg hy0).symm
  exact HasSolidNorm.solid hle

end RieszAndNormed

/-! ### Concrete Sequence and Function Lattice Characterizations -/

section ConcreteSpaces

namespace Real

/-- In `ℝ`, sequential order convergence coincides with standard convergence in the Euclidean
topology. -/
public theorem orderTendsto_iff_tendsto (x : ℕ → ℝ) (l : ℝ) :
    OrderTendsto x l ↔ Tendsto x atTop (𝓝 l) := by
  constructor
  · rintro ⟨z, hz_anti, hz_glb, hN⟩
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hnot_lb : ¬ ε ∈ lowerBounds (range z) := fun hlb ↦ not_lt_of_ge (hz_glb.2 hlb) hε
    simp only [lowerBounds, mem_ofPred_eq, mem_range, forall_exists_index, forall_apply_eq_imp_iff,
      not_forall, not_le] at hnot_lb
    obtain ⟨k, hk⟩ := hnot_lb
    obtain ⟨N, h⟩ := hN k
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    exact (h n hn).trans_lt hk
  · intro hlim
    rw [Metric.tendsto_nhds] at hlim
    let z : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    have hz_anti : Antitone z := fun a b hab ↦
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    have hz_glb : IsGLB (range z) 0 := by
      refine ⟨?_, fun w hw ↦ ?_⟩
      · rintro _ ⟨k, rfl⟩; positivity
      · exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k ↦ hw ⟨k, rfl⟩
    refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
    have hk_pos : (0 : ℝ) < z k := by dsimp [z]; positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim (z k) hk_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    dsimp only
    have h1 := hN n hn
    rw [Real.dist_eq] at h1
    exact h1.le

end Real

namespace ZeroAtInftyContinuousMap

/-- In `c₀ = C₀(ℕ, ℝ)`, order convergence implies coordinatewise convergence. -/
public theorem tendsto_apply_of_orderTendsto {x : ℕ → C₀(ℕ, ℝ)} {l : C₀(ℕ, ℝ)}
    (hx : OrderTendsto x l) (j : ℕ) :
    Tendsto (fun n ↦ x n j) atTop (𝓝 (l j)) := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  rw [← Real.orderTendsto_iff_tendsto]
  refine ⟨fun k ↦ z k j, fun _ _ h ↦ le_def.mp (hz_anti h) j, ⟨?_, fun w hw ↦ ?_⟩, fun k ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact le_def.mp (hz_glb.1 ⟨k, rfl⟩) j
  · by_contra hnot
    have hw_pos : 0 < w := lt_of_not_ge hnot
    have hlb : single j w ∈ lowerBounds (range z) := by
      rintro _ ⟨k, rfl⟩
      refine le_def.mpr fun i ↦ ?_
      rw [single_apply]
      split_ifs with hij
      · subst hij; exact hw ⟨k, rfl⟩
      · exact le_def.mp (hz_glb.1 ⟨k, rfl⟩) i
    have hs_le0 : single j w ≤ 0 := hz_glb.2 hlb
    have hw_le0 : w ≤ 0 := by
      have hj := le_def.mp hs_le0 j
      rw [single_apply, ite_eq_left_iff.mpr fun h ↦ absurd rfl h,
        FunLike.coe_zero, Pi.zero_apply] at hj
      exact hj
    exact not_lt_of_ge hw_le0 hw_pos
  · obtain ⟨N, h⟩ := hN k
    refine ⟨N, fun n hn ↦ ?_⟩
    have hj := le_def.mp (h n hn) j
    simpa only [abs_apply, FunLike.coe_sub, Pi.sub_apply] using hj

/-- In `c₀ = C₀(ℕ, ℝ)`, order convergence is equivalent to coordinatewise convergence together
with order boundedness. -/
public theorem orderTendsto_iff_pointwise_and_orderBdd (x : ℕ → C₀(ℕ, ℝ)) (l : C₀(ℕ, ℝ)) :
    OrderTendsto x l ↔
      (∀ j : ℕ, Tendsto (fun n ↦ x n j) atTop (𝓝 (l j))) ∧
        ∃ y : C₀(ℕ, ℝ), 0 ≤ y ∧ ∀ n, |x n| ≤ y := by
  refine ⟨fun hx ↦ ⟨tendsto_apply_of_orderTendsto hx, hx.exists_abs_le⟩, ?_⟩
  rintro ⟨hpt, y, hy0, hy⟩
  let b : C₀(ℕ, ℝ) := y + |l|
  have hb0 : 0 ≤ b := add_nonneg hy0 (abs_nonneg l)
  have hb_dom : ∀ (n j : ℕ), |x n j - l j| ≤ b j := fun n j ↦ by
    have h1 : |x n j| ≤ y j := by
      simpa only [abs_apply] using le_def.mp (hy n) j
    calc |x n j - l j|
      _ ≤ |x n j| + |l j| := abs_sub _ _
      _ ≤ y j + |l j| := add_le_add h1 le_rfl
      _ = b j := by simp [b, abs_apply]
  let z_fun : ℕ → ℕ → ℝ := fun k j ↦ if j < k then (1 / ((k : ℝ) + 1)) ⊓ b j else b j
  have hz_cof : ∀ k : ℕ, Tendsto (z_fun k) cofinite (𝓝 0) := fun k ↦ by
    refine squeeze_zero (fun j ↦ ?_) (fun j ↦ ?_) b.tendsto_cofinite
    · dsimp [z_fun]
      split_ifs
      · exact le_inf (by positivity) (le_def.mp hb0 j)
      · exact le_def.mp hb0 j
    · dsimp [z_fun]
      split_ifs
      · exact inf_le_right
      · exact le_rfl
  let z : ℕ → C₀(ℕ, ℝ) := fun k ↦ mkOfDiscrete (z_fun k) (hz_cof k)
  have hz_eval : ∀ (k j : ℕ), z k j = z_fun k j := fun k j ↦ by
    dsimp [z]
    rw [coe_mkOfDiscrete]
  have hz_anti : Antitone z := fun k₁ k₂ hk ↦ le_def.mpr fun j ↦ by
    rw [hz_eval, hz_eval]
    dsimp [z_fun]
    split_ifs with h2 h1 h1
    · exact inf_le_inf_right _
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1))
    · exact inf_le_right
    · omega
    · exact le_rfl
  have hz_glb : IsGLB (range z) 0 := by
    refine ⟨?_, fun w hw ↦ le_def.mpr fun j ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩
      refine le_def.mpr fun j ↦ ?_
      rw [FunLike.coe_zero, Pi.zero_apply, hz_eval]
      dsimp [z_fun]
      split_ifs
      · exact le_inf (by positivity) (le_def.mp hb0 j)
      · exact le_def.mp hb0 j
    · have ht : Tendsto (fun m : ℕ ↦ 1 / (((m + j + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (tendsto_add_atTop_nat (j + 1))
      refine ge_of_tendsto' ht fun m ↦ ?_
      have hwm := le_def.mp (hw ⟨m + j + 1, rfl⟩) j
      rw [hz_eval] at hwm
      dsimp [z_fun] at hwm
      rw [ite_eq_left_iff.mpr (by omega)] at hwm
      exact hwm.trans inf_le_left
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
  have hhead : ∀ j < k, ∃ N : ℕ, ∀ n ≥ N, |x n j - l j| ≤ 1 / ((k : ℝ) + 1) := fun j _ ↦ by
    have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hpt j)) _ hk_pos)
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq] at h1
    exact h1.le
  choose N hN using hhead
  let N₀ : ℕ := (Finset.range k).sup fun j ↦ if hj : j < k then N j hj else 0
  refine ⟨N₀, fun n hn ↦ le_def.mpr fun j ↦ ?_⟩
  dsimp only
  rw [abs_apply, FunLike.coe_sub, Pi.sub_apply, hz_eval]
  dsimp [z_fun]
  split_ifs with hj
  · have hNj : N j hj ≤ N₀ := by
      have hmem := Finset.mem_range.mpr hj
      have hle := Finset.le_sup (f := fun i ↦ if hi : i < k then N i hi else 0) hmem
      rw [dite_eq_left_of_eq_true (eq_true hj)] at hle
      exact hle
    exact le_inf (hN j hj n (hNj.trans hn)) (hb_dom n j)
  · exact hb_dom n j

end ZeroAtInftyContinuousMap

namespace BoundedContinuousFunction

/-- In `X →ᵇ ℝ`, convergence in the supremum norm implies order convergence. -/
public theorem orderTendsto_of_tendsto_norm {X : Type*} [TopologicalSpace X]
    {f : ℕ → (X →ᵇ ℝ)} {g : X →ᵇ ℝ} (hf : Tendsto f atTop (𝓝 g)) :
    OrderTendsto f g := by
  rw [Metric.tendsto_nhds] at hf
  let z : ℕ → (X →ᵇ ℝ) := fun k ↦ const X (1 / ((k : ℝ) + 1))
  have hz_anti : Antitone z := fun a b hab x ↦
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
  have hz_glb : IsGLB (range z) 0 := by
    refine ⟨?_, fun w hw x ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩ x
      change (0 : ℝ) ≤ 1 / ((k : ℝ) + 1)
      positivity
    · exact ge_of_tendsto' tendsto_one_div_add_atTop_nhds_zero_nat fun k ↦ hw ⟨k, rfl⟩ x
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ?_⟩
  have hk_pos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hf (1 / ((k : ℝ) + 1)) hk_pos)
  refine ⟨N, fun n hn x ↦ ?_⟩
  change |f n x - g x| ≤ 1 / ((k : ℝ) + 1)
  calc |f n x - g x|
    _ = ‖(f n - g) x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖f n - g‖ := norm_coe_le_norm (f n - g) x
    _ = dist (f n) g := (dist_eq_norm _ _).symm
    _ ≤ 1 / ((k : ℝ) + 1) := (hN n hn).le

/-- On a discrete space `X`, order convergence in `X →ᵇ ℝ` implies pointwise convergence. -/
public theorem tendsto_apply_of_orderTendsto_of_discrete {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] {f : ℕ → (X →ᵇ ℝ)} {g : X →ᵇ ℝ}
    (hf : OrderTendsto f g) (x : X) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  classical
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hf
  rw [← Real.orderTendsto_iff_tendsto]
  refine ⟨fun k ↦ z k x, fun _ _ h ↦ hz_anti h x, ⟨?_, fun w hw ↦ ?_⟩, fun k ↦ ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hz_glb.1 ⟨k, rfl⟩ x
  · by_contra hnot
    have hw_pos : 0 < w := lt_of_not_ge hnot
    let s : X →ᵇ ℝ := mkOfBound ⟨fun y ↦ if y = x then w else 0, continuous_of_discreteTopology⟩
      w fun y₁ y₂ ↦ by
        simp only [ContinuousMap.coe_mk, Real.dist_eq]
        split_ifs <;> simp [abs_of_pos hw_pos, abs_of_neg (neg_lt_zero.mpr hw_pos), hw_pos.le]
    have hlb : s ∈ lowerBounds (range z) := by
      rintro _ ⟨k, rfl⟩ y
      change (if y = x then w else 0) ≤ z k y
      split_ifs with hy
      · subst hy; exact hw ⟨k, rfl⟩
      · exact hz_glb.1 ⟨k, rfl⟩ y
    have hs_le0 : s ≤ 0 := hz_glb.2 hlb
    have hw_le0 : w ≤ 0 := by
      have hx := hs_le0 x
      simpa [s] using hx
    exact not_lt_of_ge hw_le0 hw_pos
  · obtain ⟨N, h⟩ := hN k
    exact ⟨N, fun n hn ↦ h n hn x⟩

/-- On a discrete space `X`, order convergence in `X →ᵇ ℝ` is equivalent to pointwise convergence
together with norm boundedness. -/
public theorem orderTendsto_iff_pointwise_and_normBdd {X : Type*} [TopologicalSpace X]
    [DiscreteTopology X] (f : ℕ → (X →ᵇ ℝ)) (g : X →ᵇ ℝ) :
    OrderTendsto f g ↔
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
        BddAbove (range fun n ↦ ‖f n‖) := by
  refine ⟨fun hf ↦ ⟨tendsto_apply_of_orderTendsto_of_discrete hf, hf.norm_bdd⟩, ?_⟩
  rintro ⟨hpt, C, hC⟩
  let M : ℝ := max C 0 + ‖g‖
  have hdom : ∀ (n : ℕ) (x : X), |f n x - g x| ≤ M := fun n x ↦ by
    have hfn : |f n x| ≤ max C 0 := by
      calc |f n x|
        _ = ‖f n x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖f n‖ := norm_coe_le_norm (f n) x
        _ ≤ C := hC ⟨n, rfl⟩
        _ ≤ max C 0 := le_max_left C 0
    have hgx : |g x| ≤ ‖g‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_coe_le_norm g x
    calc |f n x - g x|
      _ ≤ |f n x| + |g x| := abs_sub _ _
      _ ≤ max C 0 + ‖g‖ := add_le_add hfn hgx
  have hbdd_tail : ∀ (k : ℕ) (x : X), BddAbove (range fun m : ℕ ↦ |f (k + m) x - g x|) :=
    fun k x ↦ ⟨M, by rintro _ ⟨m, rfl⟩; exact hdom (k + m) x⟩
  let z_fun : ℕ → X → ℝ := fun k x ↦ ⨆ m : ℕ, |f (k + m) x - g x|
  have hz_nonneg : ∀ (k : ℕ) (x : X), 0 ≤ z_fun k x := fun k x ↦
    (abs_nonneg _).trans (le_ciSup (hbdd_tail k x) 0)
  have hz_le_M : ∀ (k : ℕ) (x : X), z_fun k x ≤ M := fun k x ↦
    ciSup_le fun m ↦ hdom (k + m) x
  let z : ℕ → (X →ᵇ ℝ) := fun k ↦
    mkOfBound ⟨z_fun k, continuous_of_discreteTopology⟩ (2 * M) fun x₁ x₂ ↦ by
      simp only [ContinuousMap.coe_mk, Real.dist_eq]
      rw [abs_le]
      constructor <;> linarith [hz_nonneg k x₁, hz_nonneg k x₂, hz_le_M k x₁, hz_le_M k x₂]
  have hz_anti : Antitone z := fun k₁ k₂ hk x ↦ by
    change z_fun k₂ x ≤ z_fun k₁ x
    refine ciSup_le fun m ↦ ?_
    have heq : k₂ + m = k₁ + (k₂ - k₁ + m) := by omega
    rw [heq]
    exact le_ciSup (hbdd_tail k₁ x) (k₂ - k₁ + m)
  have hz_glb : IsGLB (range z) 0 := by
    refine ⟨?_, fun w hw x ↦ ?_⟩
    · rintro _ ⟨k, rfl⟩ x
      exact hz_nonneg k x
    · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      change w x ≤ (0 : X →ᵇ ℝ) x + ε
      rw [FunLike.coe_zero, Pi.zero_apply, zero_add]
      obtain ⟨K, hK⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp (hpt x)) ε hε)
      have hwK : w x ≤ z_fun K x := hw ⟨K, rfl⟩ x
      refine hwK.trans (ciSup_le fun m ↦ ?_)
      have h1 := hK (K + m) (Nat.le_add_right K m)
      rw [Real.dist_eq] at h1
      exact h1.le
  refine ⟨z, hz_anti, hz_glb, fun k ↦ ⟨k, fun n hn x ↦ ?_⟩⟩
  change |f n x - g x| ≤ z_fun k x
  have heq : n = k + (n - k) := by omega
  rw [heq]
  exact le_ciSup (hbdd_tail k x) (n - k)

end BoundedContinuousFunction

namespace MeasureTheory.Lp

/-- In sequence `ℓ^p` spaces `MeasureTheory.Lp ℝ p Measure.count` (`0 ≤ p ≤ ∞`), order convergence
implies coordinatewise convergence. -/
public theorem tendsto_apply_of_orderTendsto {p : ℝ≥0∞}
    {x : ℕ → Lp ℝ p (Measure.count : Measure ℕ)}
    {l : Lp ℝ p (Measure.count : Measure ℕ)}
    (hx : OrderTendsto x l) (j : ℕ) :
    Tendsto (fun n ↦ (x n : ℕ → ℝ) j) atTop (𝓝 ((l : ℕ → ℝ) j)) := by
  obtain ⟨z, hz_anti, hz_glb, hN⟩ := hx
  rw [← Real.orderTendsto_iff_tendsto]
  refine ⟨fun k ↦ (z k : ℕ → ℝ) j, fun k₁ k₂ hk ↦ ?_, ⟨?_, fun w hw ↦ ?_⟩, fun k ↦ ?_⟩
  · exact Measure.ae_count_iff.mp
      ((Lp.coeFn_le (f := z k₂) (g := z k₁)).mpr (hz_anti hk)) j
  · rintro _ ⟨k, rfl⟩
    exact Measure.ae_count_iff.mp
      ((Lp.coeFn_nonneg (f := z k)).mpr (hz_glb.1 ⟨k, rfl⟩)) j
  · by_contra hnot
    have hw_pos : 0 < w := lt_of_not_ge hnot
    have hs_mem : MemLp (Set.indicator ({j} : Set ℕ) fun _ : ℕ ↦ w) p
        (Measure.count : Measure ℕ) :=
      memLp_indicator_const p (MeasurableSet.singleton j).nullMeasurableSet w
        (Or.inr (by simp))
    let s : Lp ℝ p (Measure.count : Measure ℕ) := hs_mem.toLp _
    have hs_ae : ∀ i : ℕ, (s : ℕ → ℝ) i = Set.indicator ({j} : Set ℕ) (fun _ : ℕ ↦ w) i :=
      Measure.ae_count_iff.mp hs_mem.coeFn_toLp
    have hlb : s ∈ lowerBounds (range z) := by
      rintro _ ⟨k, rfl⟩
      refine (Lp.coeFn_le (f := s) (g := z k)).mp (Measure.ae_count_iff.mpr fun i ↦ ?_)
      rw [hs_ae i, indicator_apply]
      split_ifs with hij
      · subst hij; exact hw ⟨k, rfl⟩
      · exact Measure.ae_count_iff.mp
          ((Lp.coeFn_nonneg (f := z k)).mpr (hz_glb.1 ⟨k, rfl⟩)) i
    have hs_le0 : s ≤ 0 := hz_glb.2 hlb
    have hw_le0 : w ≤ 0 := by
      have hj := Measure.ae_count_iff.mp ((Lp.coeFn_le (f := s) (g := 0)).mpr hs_le0) j
      have h0 : ((0 : Lp ℝ p (Measure.count : Measure ℕ)) : ℕ → ℝ) j = 0 :=
        Measure.ae_count_iff.mp (Lp.coeFn_zero ℝ p (Measure.count : Measure ℕ)) j
      rw [hs_ae j, indicator_of_mem (mem_singleton j), h0] at hj
      exact hj
    exact not_lt_of_ge hw_le0 hw_pos
  · obtain ⟨N, h⟩ := hN k
    refine ⟨N, fun n hn ↦ ?_⟩
    have hle := Measure.ae_count_iff.mp
      ((Lp.coeFn_le (f := |x n - l|) (g := z k)).mpr (h n hn)) j
    have habs := Measure.ae_count_iff.mp (Lp.coeFn_abs (f := x n - l)) j
    have hsub := Measure.ae_count_iff.mp (Lp.coeFn_sub (f := x n) (g := l)) j
    rw [habs] at hle
    dsimp only at hle ⊢
    rw [hsub, Pi.sub_apply] at hle
    exact hle

end MeasureTheory.Lp

end ConcreteSpaces
