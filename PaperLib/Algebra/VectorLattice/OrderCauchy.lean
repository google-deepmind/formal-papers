/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.VectorLattice.OrderConvergence

/-!
# Very Strong Order Convergence, Order-Cauchy Nets, and Dedekind Completeness

Foundational Riesz-space and ordered-structure theory of very strong order convergence
(`VeryStrongOrderTendsto`), order-Cauchy nets and sequences (`IsOrderCauchy`, `IsSeqOrderCauchy`),
Dedekind completeness (`IsDedekindComplete`), Dedekind $\sigma$-completeness
(`IsDedekindSigmaComplete`), and sequential order completeness (`IsSeqOrderComplete`), proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Very strong order convergence (`PaperLib.VectorLattice.VeryStrongOrderTendsto`)**: global
   domination `|x α - a| ≤ z α` by a decreasing net `z_α ↓ 0`, implications to
   `StrongOrderTendsto` and `OrderTendsto`, unconditional equivalence with `StrongOrderTendsto` on
   `ℕ` (`veryStrongOrderTendsto_nat_iff_strongOrderTendsto`), uniqueness of limits, and closure
   under constants, downward-convergent nets, negation, addition, subtraction, finite sums, and
   scalar multiplication.
2. **Monotone net least upper bounds and order convergence**: every monotone net with least upper
   bound `a` very strongly order-converges to `a` (`VeryStrongOrderTendsto.of_monotone_isLUB`),
   and on any nonempty directed index set a monotone net order-converges to `a` if and only if
   `a` is the least upper bound of its range (`orderTendsto_iff_isLUB_of_monotone`).
3. **Order-Cauchy nets and sequences (`IsOrderCauchy`, `IsSeqOrderCauchy`)**: product-net
   definition via `(x_α - x_{α'}) →^o 0`, single-threshold directed characterization, dominating-net
   criterion (`IsOrderCauchy.of_net`), regulated sequential order-Cauchy condition
   (`IsSeqOrderCauchy`), implication `IsSeqOrderCauchy.isOrderCauchy`, algebraic closure, monotone
   increment domination, eventual and sequential order boundedness, and `ULift` index invariance.
4. **Dedekind completeness, Dedekind $\sigma$-completeness, and sequential order completeness**:
   `Prop`-valued mixins `IsDedekindComplete` (on `PartialOrder`) and `IsDedekindSigmaComplete`
   (on `Preorder`), range-indexed and dual greatest lower bounds, monotone- and antitone-sequence
   characterizations, binary and arbitrary Cartesian products, sequential order completeness
   (`IsSeqOrderComplete`), regulator-preserving completeness under Dedekind $\sigma$-completeness
   (`IsDedekindSigmaComplete.exists_abs_sub_le_of_isSeqOrderCauchy`), and net/sequential
   order-Cauchy completeness theorems.
5. **Non-vacuity and separation witnesses**: positive witnesses on `ℝ`, `ℝ × ℝ`, and `ℕ → ℝ`,
   separation of `StrongOrderTendsto` from `VeryStrongOrderTendsto` on `ℝ → ℝ`, unbounded
   non-order-Cauchy sequence on `ℝ`, and failure of Dedekind ($\sigma$-)completeness and sequential
   order completeness on `ℚ`.

## Main definitions

- `PaperLib.VectorLattice.VeryStrongOrderTendsto`: global indexwise domination `|x α - a| ≤ z α`
  with `TendstoDown z 0`.
- `PaperLib.VectorLattice.IsOrderCauchy`: order convergence to `0` of `(x_α - x_{α'})` on
  `Γ × Γ`.
- `PaperLib.VectorLattice.IsDedekindComplete`: `PartialOrder` mixin requiring least upper bounds
  for nonempty bounded-above subsets.
- `PaperLib.VectorLattice.IsDedekindSigmaComplete`: `Preorder` mixin requiring least upper bounds
  for nonempty countable bounded-above subsets.
- `PaperLib.VectorLattice.IsSeqOrderCauchy`: uniform tail domination `|x m₁ - x m₂| ≤ p n`
  (`n ≤ m₁, m₂`) regulated by `TendstoDown p 0`.
- `PaperLib.VectorLattice.IsSeqOrderComplete`: lattice-ordered abelian group mixin asserting
  that every sequentially order-Cauchy sequence very strongly order-converges.

## Main results

- `PaperLib.VectorLattice.VeryStrongOrderTendsto.strongOrderTendsto`,
  `PaperLib.VectorLattice.VeryStrongOrderTendsto.orderTendsto`,
  `PaperLib.VectorLattice.veryStrongOrderTendsto_nat_iff_strongOrderTendsto`,
  `PaperLib.VectorLattice.VeryStrongOrderTendsto.unique`,
  `PaperLib.VectorLattice.VeryStrongOrderTendsto.finset_sum`
- `PaperLib.VectorLattice.VeryStrongOrderTendsto.of_monotone_isLUB`,
  `PaperLib.VectorLattice.orderTendsto_iff_isLUB_of_monotone`
- `PaperLib.VectorLattice.isOrderCauchy_iff_directed`,
  `PaperLib.VectorLattice.IsOrderCauchy.of_net`,
  `PaperLib.VectorLattice.IsOrderCauchy.of_monotone_sub_le`,
  `PaperLib.VectorLattice.IsOrderCauchy.eventually_bdd`,
  `PaperLib.VectorLattice.IsOrderCauchy.bdd_nat`
- `PaperLib.VectorLattice.IsDedekindSigmaComplete.exists_isLUB_range`,
  `PaperLib.VectorLattice.IsDedekindSigmaComplete.exists_isGLB_countable`,
  `PaperLib.VectorLattice.IsDedekindSigmaComplete.exists_isGLB_range`,
  `PaperLib.VectorLattice.isDedekindSigmaComplete_iff_seq`,
  `PaperLib.VectorLattice.isDedekindSigmaComplete_iff_forall_monotone_bddAbove`,
  `PaperLib.VectorLattice.isDedekindSigmaComplete_iff_forall_antitone_bddBelow`,
  `PaperLib.VectorLattice.instIsDedekindSigmaCompleteProd`,
  `PaperLib.VectorLattice.instIsDedekindSigmaCompletePi`,
  `PaperLib.VectorLattice.IsDedekindComplete.toIsDedekindSigmaComplete`
- `PaperLib.VectorLattice.IsSeqOrderCauchy.isOrderCauchy`,
  `PaperLib.VectorLattice.VeryStrongOrderTendsto.isSeqOrderCauchy`,
  `PaperLib.VectorLattice.IsDedekindSigmaComplete.exists_abs_sub_le_of_isSeqOrderCauchy`,
  `PaperLib.VectorLattice.IsDedekindSigmaComplete.toIsSeqOrderComplete`,
  `PaperLib.VectorLattice.IsOrderCauchy.exists_orderTendsto`,
  `PaperLib.VectorLattice.isOrderCauchy_iff_exists_orderTendsto`,
  `PaperLib.VectorLattice.IsOrderCauchy.exists_orderTendsto_nat`,
  `PaperLib.VectorLattice.isOrderCauchy_nat_iff_exists_orderTendsto`
- `PaperLib.VectorLattice.exists_strongOrderTendsto_not_veryStrongOrderTendsto`,
  `PaperLib.VectorLattice.not_isDedekindSigmaComplete_rat`,
  `PaperLib.VectorLattice.not_isDedekindComplete_rat`,
  `PaperLib.VectorLattice.not_isSeqOrderComplete_rat`

## References

- Y. A. Abramovich and G. Sirotkin, *On Order Convergence of Nets*, Positivity **9** (2005),
  287–292 (`doi:10.1007/s11117-004-7543-x`).
- C. D. Aliprantis and O. Burkinshaw, *Locally Solid Riesz Spaces with Applications to
  Economics*, 2nd ed., Mathematical Surveys and Monographs, Vol. 105, American Mathematical
  Society, Providence, RI, 2003 (`doi:10.1090/surv/105`).
- C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, Dordrecht, 2006
  (`doi:10.1007/978-1-4020-5008-4`).
- G. Birkhoff, *Lattice-Ordered Groups*, Ann. of Math. (2) **43** (1942), 298–331
  (`doi:10.2307/1968871`, `MR6550`).
- P. Meyer-Nieberg, *Banach Lattices*, Universitext, Springer-Verlag, Berlin, 1991
  (`doi:10.1007/978-3-642-76724-1`, `ISBN 3-540-54201-9`, `MR1128093`).
- F. Papangelou, *Order convergence and topological completion of commutative lattice-groups*,
  Math. Ann. **155** (1964), 81–107 (`doi:10.1007/bf01344076`).
- B. Z. Vulikh, *Introduction to the Theory of Partially Ordered Spaces*, Wolters-Noordhoff,
  Groningen, 1967.
- A. C. Zaanen, *Riesz Spaces II*, North-Holland Mathematical Library, Vol. 30, North-Holland,
  Amsterdam, 1983 (`doi:10.1016/s0924-6509(08)x7015-1`).
- A. C. Zaanen, *Introduction to Operator Theory in Riesz Spaces*, Springer-Verlag, Berlin, 1997
  (`doi:10.1007/978-3-642-60637-3`).
* Eduard Emelyanov, *On Levi operators between normed and vector lattices*, arXiv:2506.12578
  (2025) (source licensed under CC BY 4.0).

## Tags

vector lattice, Riesz space, very strong order convergence, order-Cauchy net,
sequential order completeness, Dedekind complete, Dedekind sigma-complete
-/

public section

namespace PaperLib

namespace VectorLattice

private lemma tendstoDown_add_zero_same {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E] {z₁ z₂ : Γ → E}
    (hz₁ : TendstoDown z₁ 0) (hz₂ : TendstoDown z₂ 0) :
    TendstoDown (fun α ↦ z₁ α + z₂ α) 0 := by
  refine (hz₁.add_zero hz₂).comp_monotone_cofinal (φ := fun α : Γ ↦ (α, α))
    (fun _ _ h ↦ ⟨h, h⟩) fun p ↦ ?_
  obtain ⟨γ, h₁, h₂⟩ := exists_ge_ge p.1 p.2
  exact ⟨γ, h₁, h₂⟩

private lemma exists_isGLB_neg_image_of_isLUB {E : Type*} [AddCommGroup E] [Preorder E]
    [AddLeftMono E] [AddRightMono E] {S : Set E} {u : E}
    (hu : IsLUB (Neg.neg '' S) u) : IsGLB S (-u) := by
  refine ⟨fun x hx ↦ ?_, fun w hw ↦ ?_⟩
  · have hux : -x ≤ u := hu.1 ⟨x, hx, rfl⟩
    exact neg_le.mp hux
  · have huw : u ≤ -w := hu.2 (by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg_iff.mpr (hw hx))
    exact le_neg.mp huw

/-! ### Very Strong Order Convergence -/

section VeryStrongOrderTendsto

/-- Very strong order convergence of a net `x : Γ → E` to `a` (`x_α →^{vso} a`): global domination
`|x α - a| ≤ z α` for every `α : Γ` by a same-indexed net `z : Γ → E` with `z_α ↓ 0`. -/
@[expose] def VeryStrongOrderTendsto {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    (x : Γ → E) (a : E) : Prop :=
  ∃ z : Γ → E, TendstoDown z 0 ∧ ∀ α : Γ, |x α - a| ≤ z α

/-- Unfolding characterization of `PaperLib.VectorLattice.VeryStrongOrderTendsto`. -/
@[grind =]
lemma veryStrongOrderTendsto_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} :
    VeryStrongOrderTendsto x a ↔
      ∃ z : Γ → E, TendstoDown z 0 ∧ ∀ α : Γ, |x α - a| ≤ z α := Iff.rfl

/-- Very strong order convergence implies strong order convergence on any nonempty index set. -/
theorem VeryStrongOrderTendsto.strongOrderTendsto {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} (h : VeryStrongOrderTendsto x a) :
    StrongOrderTendsto x a := by
  obtain ⟨z, hz, hbound⟩ := h
  exact strongOrderTendsto_iff.mpr ⟨z, hz, Classical.arbitrary Γ, fun α _ ↦ hbound α⟩

/-- Very strong order convergence implies order convergence on any nonempty directed index set. -/
theorem VeryStrongOrderTendsto.orderTendsto {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E}
    (h : VeryStrongOrderTendsto x a) : OrderTendsto x a :=
  h.strongOrderTendsto.orderTendsto

/-- Unconditional equivalence on sequences: `VeryStrongOrderTendsto x a` holds if and only if
`StrongOrderTendsto x a` holds for `x : ℕ → E`. -/
theorem veryStrongOrderTendsto_nat_iff_strongOrderTendsto {E : Type*} [AddCommGroup E] [Lattice E]
    {x : ℕ → E} {a : E} :
    VeryStrongOrderTendsto x a ↔ StrongOrderTendsto x a := by
  refine ⟨VeryStrongOrderTendsto.strongOrderTendsto, fun ⟨z, hz, n₀, hbound⟩ ↦ ?_⟩
  let M : ℕ → E := Nat.rec (z 0) fun k acc ↦ acc ⊔ |x k - a|
  have hM_mono : Monotone M := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hz0_le : z 0 ≤ M n₀ := hM_mono (Nat.zero_le n₀)
  have hlt_le : ∀ k < n₀, |x k - a| ≤ M n₀ := fun k hk ↦ le_sup_right.trans (hM_mono hk)
  let p : ℕ → E := fun n ↦ if n < n₀ then M n₀ else z n
  refine ⟨p, ⟨fun m n hmn ↦ ?_, ?_, ?_⟩, fun n ↦ ?_⟩
  · by_cases hn : n < n₀
    · have hm : m < n₀ := lt_of_le_of_lt hmn hn
      simp [p, hm, hn]
    · by_cases hm : m < n₀
      · simp only [p, hm, hn, ↓reduceIte]
        exact (hz.antitone (Nat.zero_le n)).trans hz0_le
      · simp only [p, hm, hn, ↓reduceIte]
        exact hz.antitone hmn
  · rintro _ ⟨n, rfl⟩
    by_cases hn : n < n₀
    · simp only [p, hn, ↓reduceIte]
      exact (hz.nonneg 0).trans hz0_le
    · simp only [p, hn, ↓reduceIte]
      exact hz.nonneg n
  · intro w hw
    refine hz.isGLB.2 ?_
    rintro _ ⟨k, rfl⟩
    let m : ℕ := max k n₀
    have hm_ge_n₀ : ¬ m < n₀ := Nat.not_lt.mpr (le_max_right k n₀)
    have hwm : w ≤ z m := by simpa [p, hm_ge_n₀] using hw ⟨m, rfl⟩
    exact hwm.trans (hz.antitone (le_max_left k n₀))
  · by_cases hn : n < n₀
    · simp only [p, hn, ↓reduceIte]
      exact hlt_le n hn
    · simp only [p, hn, ↓reduceIte]
      exact hbound n (Nat.not_lt.mp hn)

/-- Limits for very strong order convergence on a nonempty directed index set are unique. -/
theorem VeryStrongOrderTendsto.unique {Γ E : Type*} [Preorder Γ] [Nonempty Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a b : E}
    (ha : VeryStrongOrderTendsto x a) (hb : VeryStrongOrderTendsto x b) : a = b :=
  ha.orderTendsto.unique hb.orderTendsto

/-- A constant net on a nonempty preorder very strongly order-converges to its value. -/
theorem veryStrongOrderTendsto_const {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [AddCommGroup E] [Lattice E] (a : E) :
    VeryStrongOrderTendsto (fun _ : Γ ↦ a) a := by
  refine ⟨fun _ : Γ ↦ 0, tendstoDown_iff.mpr ⟨fun _ _ _ ↦ le_rfl, ?_⟩, fun _ ↦ ?_⟩
  · have hrange : Set.range (fun _ : Γ ↦ (0 : E)) = {0} := by
      ext y
      simp only [Set.mem_range, Set.mem_singleton_iff]
      exact ⟨fun ⟨_, hy⟩ ↦ hy.symm, fun hy ↦ ⟨Classical.arbitrary Γ, hy.symm⟩⟩
    rw [hrange]
    exact isGLB_singleton
  · rw [sub_self]
    exact sup_le le_rfl (by rw [neg_zero])

/-- Very strong order convergence is preserved by negation. -/
theorem VeryStrongOrderTendsto.neg {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} {a : E} (hx : VeryStrongOrderTendsto x a) :
    VeryStrongOrderTendsto (fun α ↦ -x α) (-a) := by
  obtain ⟨z, hz, hbound⟩ := hx
  refine ⟨z, hz, fun α ↦ ?_⟩
  have hEq : -x α - -a = -(x α - a) := by abel
  rw [hEq, abs_neg]
  exact hbound α

/-- Very strong order convergence is preserved by scalar multiplication on a nonempty index set. -/
theorem VeryStrongOrderTendsto.smul {𝕜 Γ E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [Preorder Γ] [Nonempty Γ] [AddCommGroup E] [Lattice E]
    [Module 𝕜 E] [PosSMulMono 𝕜 E] {x : Γ → E} {a : E} (c : 𝕜)
    (hx : VeryStrongOrderTendsto x a) :
    VeryStrongOrderTendsto (fun α ↦ c • x α) (c • a) := by
  obtain ⟨z, hz, hbound⟩ := hx
  refine ⟨fun α ↦ |c| • z α, hz.smul_zero_of_nonneg (abs_nonneg c), fun α ↦ ?_⟩
  rw [← smul_sub, _root_.VectorLattice.abs_smul]
  exact smul_le_smul_of_nonneg_left (hbound α) (abs_nonneg c)

/-- Very strong order convergence is preserved by addition on a directed index set. -/
theorem VeryStrongOrderTendsto.add {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x y : Γ → E} {a b : E}
    (hx : VeryStrongOrderTendsto x a) (hy : VeryStrongOrderTendsto y b) :
    VeryStrongOrderTendsto (fun α ↦ x α + y α) (a + b) := by
  obtain ⟨z₁, hz₁, hbound₁⟩ := hx
  obtain ⟨z₂, hz₂, hbound₂⟩ := hy
  refine ⟨fun α ↦ z₁ α + z₂ α, tendstoDown_add_zero_same hz₁ hz₂, fun α ↦ ?_⟩
  calc |x α + y α - (a + b)| = |(x α - a) + (y α - b)| := by abel_nf
    _ ≤ |x α - a| + |y α - b| := abs_add_le _ _
    _ ≤ z₁ α + z₂ α := add_le_add (hbound₁ α) (hbound₂ α)

/-- Very strong order convergence is preserved by subtraction on a directed index set. -/
theorem VeryStrongOrderTendsto.sub {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x y : Γ → E} {a b : E}
    (hx : VeryStrongOrderTendsto x a) (hy : VeryStrongOrderTendsto y b) :
    VeryStrongOrderTendsto (fun α ↦ x α - y α) (a - b) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Finite sums preserve very strong order convergence on a nonempty directed index set. -/
theorem VeryStrongOrderTendsto.finset_sum {ι Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    (s : Finset ι) {f : ι → Γ → E} {a : ι → E}
    (hf : ∀ i ∈ s, VeryStrongOrderTendsto (f i) (a i)) :
    VeryStrongOrderTendsto (fun α ↦ ∑ i ∈ s, f i α) (∑ i ∈ s, a i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.sum_empty] using veryStrongOrderTendsto_const (Γ := Γ) (0 : E)
  | @insert i s his ih =>
    simpa only [Finset.sum_insert his] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Any decreasing net `x_α ↓ a` very strongly order-converges to `a` via `z_α = x_α - a`. -/
theorem VeryStrongOrderTendsto.of_tendstoDown {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a : E}
    (h : TendstoDown x a) : VeryStrongOrderTendsto x a := by
  refine ⟨fun α ↦ x α - a, TendstoDown.sub_self.mp h, fun α ↦ ?_⟩
  rw [abs_of_nonneg (sub_nonneg.mpr (h.ge α))]

end VeryStrongOrderTendsto

/-! ### Monotone Suprema and Order Convergence Equivalence -/

section MonotoneIsLUB

/-- Any monotone net `x : Γ → E` whose range has least upper bound `a` very strongly
order-converges to `a`, witnessed by `z_α := a - x_α`. -/
theorem VeryStrongOrderTendsto.of_monotone_isLUB {Γ E : Type*} [Preorder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a : E}
    (hmono : Monotone x) (hlub : IsLUB (Set.range x) a) :
    VeryStrongOrderTendsto x a := by
  refine ⟨fun α ↦ a - x α, tendstoDown_iff.mpr ⟨?_, ?_, ?_⟩, fun α ↦ ?_⟩
  · intro α β hαβ
    exact sub_le_sub_left (hmono hαβ) a
  · rintro _ ⟨α, rfl⟩
    exact sub_nonneg.mpr (hlub.1 ⟨α, rfl⟩)
  · intro w hw
    have hub : a - w ∈ upperBounds (Set.range x) := by
      rintro _ ⟨α, rfl⟩
      exact le_sub_comm.mp (hw ⟨α, rfl⟩)
    calc w = a - (a - w) := by abel
      _ ≤ a - a := sub_le_sub_left (hlub.2 hub) a
      _ = 0 := sub_self a
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hlub.1 ⟨α, rfl⟩))]

/-- A monotone net on a nonempty directed index set whose range has least upper bound `a`
order-converges to `a`. -/
theorem OrderTendsto.of_monotone_isLUB {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : Γ → E} {a : E} (hmono : Monotone x) (hlub : IsLUB (Set.range x) a) :
    OrderTendsto x a :=
  (VeryStrongOrderTendsto.of_monotone_isLUB hmono hlub).orderTendsto

/-- If a monotone net `x : Γ → E` on a directed index set order-converges to `a`, then `a` is the
least upper bound of `Set.range x`. -/
theorem OrderTendsto.isLUB_of_monotone {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a : E}
    (hx : OrderTendsto x a) (hmono : Monotone x) :
    IsLUB (Set.range x) a := by
  obtain ⟨S, _, _, hglb, hbound⟩ := orderTendsto_iff.mp hx
  refine ⟨?_, ?_⟩
  · rintro _ ⟨α₁, rfl⟩
    refine sub_nonpos.mp (hglb.2 fun s hs ↦ ?_)
    obtain ⟨α₀, hα₀⟩ := hbound s hs
    obtain ⟨γ, h₁, h₀⟩ := exists_ge_ge α₁ α₀
    calc x α₁ - a ≤ x γ - a := sub_le_sub_right (hmono h₁) a
      _ ≤ |x γ - a| := le_abs_self _
      _ ≤ s := hα₀ γ h₀
  · intro b hb
    refine sub_nonpos.mp (hglb.2 fun s hs ↦ ?_)
    obtain ⟨α₀, hα₀⟩ := hbound s hs
    calc a - b ≤ a - x α₀ := sub_le_sub_left (hb ⟨α₀, rfl⟩) a
      _ ≤ |a - x α₀| := le_abs_self _
      _ = |x α₀ - a| := abs_sub_comm _ _
      _ ≤ s := hα₀ α₀ le_rfl

/-- On a nonempty directed index set, a monotone net order-converges to `a` if and only if `a` is
the least upper bound of its range. -/
theorem orderTendsto_iff_isLUB_of_monotone {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    {x : Γ → E} {a : E} (hmono : Monotone x) :
    OrderTendsto x a ↔ IsLUB (Set.range x) a :=
  ⟨fun hx ↦ OrderTendsto.isLUB_of_monotone hx hmono, OrderTendsto.of_monotone_isLUB hmono⟩

end MonotoneIsLUB

/-! ### Order-Cauchy Nets and `ULift` Reindexing -/

section IsOrderCauchy

/-- A net `x : Γ → E` is *order-Cauchy* if the product difference net `(x_α - x_{α'})` on `Γ × Γ`
order-converges to `0`. -/
@[expose] def IsOrderCauchy {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    (x : Γ → E) : Prop :=
  OrderTendsto (fun p : Γ × Γ ↦ x p.1 - x p.2) 0

/-- Unfolding characterization of `PaperLib.VectorLattice.IsOrderCauchy`. -/
@[grind =]
lemma isOrderCauchy_iff {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} :
    IsOrderCauchy x ↔ OrderTendsto (fun p : Γ × Γ ↦ x p.1 - x p.2) 0 := Iff.rfl

/-- Single-threshold characterization of order-Cauchy nets on a directed index set. -/
theorem isOrderCauchy_iff_directed {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] {x : Γ → E} :
    IsOrderCauchy x ↔
      ∃ S : Set E, S.Nonempty ∧ DirectedOn (· ≥ ·) S ∧ IsGLB S 0 ∧
        ∀ s ∈ S, ∃ α₀ : Γ, ∀ α ≥ α₀, ∀ α' ≥ α₀, |x α - x α'| ≤ s := by
  rw [isOrderCauchy_iff, orderTendsto_iff]
  refine ⟨fun ⟨S, hne, hdir, hglb, hbound⟩ ↦ ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩,
    fun ⟨S, hne, hdir, hglb, hbound⟩ ↦ ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩⟩
  · obtain ⟨p₀, hp₀⟩ := hbound s hs
    obtain ⟨α₀, h₁, h₂⟩ := exists_ge_ge p₀.1 p₀.2
    refine ⟨α₀, fun α hα α' hα' ↦ ?_⟩
    simpa only [sub_zero] using hp₀ (α, α') ⟨h₁.trans hα, h₂.trans hα'⟩
  · obtain ⟨α₀, hα₀⟩ := hbound s hs
    refine ⟨(α₀, α₀), fun p hp ↦ ?_⟩
    simpa only [sub_zero] using hα₀ p.1 hp.1 p.2 hp.2

/-- Universe-polymorphic dominating-net criterion for `IsOrderCauchy`. -/
theorem IsOrderCauchy.of_net.{u, v, w} {Γ : Type u} {E : Type v} {Λ : Type w}
    [Preorder Γ] [AddCommGroup E] [Lattice E]
    [Preorder Λ] [Nonempty Λ] [IsDirectedOrder Λ]
    {x : Γ → E} (z : Λ → E) (hz : TendstoDown z 0)
    (hbound : ∀ β : Λ, ∃ α₀ : Γ, ∀ α ≥ α₀, ∀ α' ≥ α₀, |x α - x α'| ≤ z β) :
    IsOrderCauchy x := by
  rw [isOrderCauchy_iff]
  refine OrderTendsto.of_net z hz fun β ↦ ?_
  obtain ⟨α₀, hα₀⟩ := hbound β
  refine ⟨(α₀, α₀), fun p hp ↦ ?_⟩
  simpa only [sub_zero] using hα₀ p.1 hp.1 p.2 hp.2

private instance instIsDirectedOrderProd {Γ₁ Γ₂ : Type*} [Preorder Γ₁] [Preorder Γ₂]
    [IsDirectedOrder Γ₁] [IsDirectedOrder Γ₂] : IsDirectedOrder (Γ₁ × Γ₂) :=
  ⟨fun p q ↦ by
    obtain ⟨γ₁, h₁, h₁'⟩ := exists_ge_ge p.1 q.1
    obtain ⟨γ₂, h₂, h₂'⟩ := exists_ge_ge p.2 q.2
    exact ⟨(γ₁, γ₂), ⟨h₁, h₂⟩, ⟨h₁', h₂'⟩⟩⟩

/-- Every order-convergent net on a directed index set is order-Cauchy. -/
theorem OrderTendsto.isOrderCauchy {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E} {a : E}
    (hx : OrderTendsto x a) : IsOrderCauchy x := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := orderTendsto_iff.mp hx
  have hx₁ : OrderTendsto (fun p : Γ × Γ ↦ x p.1) a :=
    orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ by
      obtain ⟨α₀, hα₀⟩ := hbound s hs
      exact ⟨(α₀, α₀), fun p hp ↦ hα₀ p.1 hp.1⟩⟩
  have hx₂ : OrderTendsto (fun p : Γ × Γ ↦ x p.2) a :=
    orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ by
      obtain ⟨α₀, hα₀⟩ := hbound s hs
      exact ⟨(α₀, α₀), fun p hp ↦ hα₀ p.2 hp.2⟩⟩
  simpa only [isOrderCauchy_iff, sub_self] using hx₁.sub hx₂

/-- Every constant net on a nonempty preorder is order-Cauchy. -/
theorem isOrderCauchy_const {Γ E : Type*} [Preorder Γ] [Nonempty Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] (a : E) :
    IsOrderCauchy (fun _ : Γ ↦ a) := by
  simpa only [isOrderCauchy_iff, sub_self] using orderTendsto_const (Γ := Γ × Γ) (0 : E)

/-- The sum of two order-Cauchy nets on a directed index set is order-Cauchy. -/
theorem IsOrderCauchy.add {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x y : Γ → E}
    (hx : IsOrderCauchy x) (hy : IsOrderCauchy y) :
    IsOrderCauchy (fun α ↦ x α + y α) := by
  rw [isOrderCauchy_iff] at hx hy ⊢
  have hsum := hx.add hy
  rw [add_zero] at hsum
  have hEq : (fun p : Γ × Γ ↦ x p.1 + y p.1 - (x p.2 + y p.2)) =
      fun p : Γ × Γ ↦ (x p.1 - x p.2) + (y p.1 - y p.2) := by
    funext p; abel
  rwa [hEq]

/-- The negation of an order-Cauchy net is order-Cauchy. -/
theorem IsOrderCauchy.neg {Γ E : Type*} [Preorder Γ] [AddCommGroup E] [Lattice E]
    {x : Γ → E} (hx : IsOrderCauchy x) :
    IsOrderCauchy (fun α ↦ -x α) := by
  rw [isOrderCauchy_iff] at hx ⊢
  have hneg := hx.neg
  rw [neg_zero] at hneg
  have hEq : (fun p : Γ × Γ ↦ -x p.1 - -x p.2) = fun p : Γ × Γ ↦ -(x p.1 - x p.2) := by
    funext p; abel
  rwa [hEq]

/-- The difference of two order-Cauchy nets on a directed index set is order-Cauchy. -/
theorem IsOrderCauchy.sub {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x y : Γ → E}
    (hx : IsOrderCauchy x) (hy : IsOrderCauchy y) :
    IsOrderCauchy (fun α ↦ x α - y α) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

/-- Scalar multiplication preserves order-Cauchy nets in a vector lattice over an ordered field. -/
theorem IsOrderCauchy.smul {𝕜 Γ E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [Preorder Γ] [AddCommGroup E] [Lattice E] [Module 𝕜 E] [PosSMulMono 𝕜 E]
    {x : Γ → E} (c : 𝕜) (hx : IsOrderCauchy x) :
    IsOrderCauchy (fun α ↦ c • x α) := by
  rw [isOrderCauchy_iff] at hx ⊢
  have hsmul := hx.smul c
  rw [smul_zero] at hsmul
  have hEq : (fun p : Γ × Γ ↦ c • x p.1 - c • x p.2) =
      fun p : Γ × Γ ↦ c • (x p.1 - x p.2) := by
    funext p; exact (smul_sub c (x p.1) (x p.2)).symm
  rwa [hEq]

/-- Domination criterion for monotone increments: if `y` is order-Cauchy on a directed index set
and `0 ≤ x γ - x α ≤ y γ - y α` whenever `α ≤ γ`, then `x` is order-Cauchy. -/
theorem IsOrderCauchy.of_monotone_sub_le {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x y : Γ → E}
    (hy : IsOrderCauchy y)
    (hle : ∀ α γ : Γ, α ≤ γ → 0 ≤ x γ - x α ∧ x γ - x α ≤ y γ - y α) :
    IsOrderCauchy x := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := isOrderCauchy_iff_directed.mp hy
  refine isOrderCauchy_iff_directed.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, fun α hα α' hα' ↦ ?_⟩
  obtain ⟨γ, hαγ, hα'γ⟩ := exists_ge_ge α α'
  have hγ₀ : α₀ ≤ γ := hα.trans hαγ
  have hu0 : 0 ≤ x γ - x α' := (hle α' γ hα'γ).1
  have hu_le : x γ - x α' ≤ s :=
    (hle α' γ hα'γ).2.trans ((le_abs_self _).trans (hα₀ γ hγ₀ α' hα'))
  have hv0 : 0 ≤ x γ - x α := (hle α γ hαγ).1
  have hv_le : x γ - x α ≤ s :=
    (hle α γ hαγ).2.trans ((le_abs_self _).trans (hα₀ γ hγ₀ α hα))
  have hdiff : x α - x α' = (x γ - x α') - (x γ - x α) := by abel
  rw [hdiff]
  exact abs_le'.mpr ⟨(sub_le_self _ hv0).trans hu_le,
    by simpa only [neg_sub] using (sub_le_self _ hu0).trans hv_le⟩

/-- Every order-Cauchy net on a directed index set is eventually order bounded. -/
theorem IsOrderCauchy.eventually_bdd {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E}
    (hx : IsOrderCauchy x) :
    ∃ α₀ : Γ, ∃ u : E, 0 ≤ u ∧ ∀ α ≥ α₀, |x α| ≤ u := by
  obtain ⟨S, ⟨s, hs⟩, _, hglb, hbound⟩ := isOrderCauchy_iff_directed.mp hx
  obtain ⟨α₀, hα₀⟩ := hbound s hs
  refine ⟨α₀, s + |x α₀|, add_nonneg (hglb.1 hs) (abs_nonneg (x α₀)), fun α hα ↦ ?_⟩
  calc |x α| = |(x α - x α₀) + x α₀| := by abel_nf
    _ ≤ |x α - x α₀| + |x α₀| := abs_add_le _ _
    _ ≤ s + |x α₀| := add_le_add_left (hα₀ α hα α₀ le_rfl) |x α₀|

/-- Every order-Cauchy sequence `x : ℕ → E` is globally order bounded. -/
theorem IsOrderCauchy.bdd_nat {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] {x : ℕ → E} (hx : IsOrderCauchy x) :
    ∃ u : E, 0 ≤ u ∧ ∀ n : ℕ, |x n| ≤ u := by
  obtain ⟨N, u₀, hu₀, hN⟩ := hx.eventually_bdd
  let S_fin : Finset ℕ := Finset.range (N + 1)
  have hne : S_fin.Nonempty := ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
  refine ⟨S_fin.sup' hne (fun k ↦ |x k|) ⊔ u₀, hu₀.trans le_sup_right, fun n ↦ ?_⟩
  rcases le_or_gt n N with hn | hn
  · exact (Finset.le_sup' (fun k ↦ |x k|)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans le_sup_left
  · exact (hN n hn.le).trans le_sup_right

/-- Reindexing a net along `ULift.down` preserves and reflects `OrderTendsto`. -/
theorem orderTendsto_ulift_iff.{w, u, v} {Γ : Type u} {E : Type v}
    [Preorder Γ] [AddCommGroup E] [Lattice E] {x : Γ → E} {a : E} :
    OrderTendsto (fun k : ULift.{w} Γ ↦ x k.down) a ↔ OrderTendsto x a := by
  rw [orderTendsto_iff, orderTendsto_iff]
  refine ⟨fun ⟨S, hne, hdir, hglb, hbound⟩ ↦ ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩,
    fun ⟨S, hne, hdir, hglb, hbound⟩ ↦ ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩⟩
  · obtain ⟨k₀, hk₀⟩ := hbound s hs
    exact ⟨k₀.down, fun α hα ↦ hk₀ (ULift.up α) hα⟩
  · obtain ⟨α₀, hα₀⟩ := hbound s hs
    exact ⟨ULift.up α₀, fun k hk ↦ hα₀ k.down hk⟩

/-- Reindexing a net along `ULift.down` preserves and reflects `IsOrderCauchy`. -/
theorem isOrderCauchy_ulift_iff.{w, u, v} {Γ : Type u} {E : Type v}
    [Preorder Γ] [AddCommGroup E] [Lattice E] {x : Γ → E} :
    IsOrderCauchy (fun k : ULift.{w} Γ ↦ x k.down) ↔ IsOrderCauchy x := by
  rw [isOrderCauchy_iff, isOrderCauchy_iff, orderTendsto_iff, orderTendsto_iff]
  refine ⟨fun ⟨S, hne, hdir, hglb, hbound⟩ ↦ ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩,
    fun ⟨S, hne, hdir, hglb, hbound⟩ ↦ ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩⟩
  · obtain ⟨p₀, hp₀⟩ := hbound s hs
    exact ⟨(p₀.1.down, p₀.2.down), fun p hp ↦ hp₀ (ULift.up p.1, ULift.up p.2) hp⟩
  · obtain ⟨p₀, hp₀⟩ := hbound s hs
    exact ⟨(ULift.up p₀.1, ULift.up p₀.2), fun p hp ↦ hp₀ (p.1.down, p.2.down) hp⟩

end IsOrderCauchy

/-! ### Sequential Order-Cauchy Sequences and Sequential Order Completeness -/

section SeqOrderCauchy

/-- A sequence `x : ℕ → E` is *sequentially order-Cauchy* if there exists a regulating sequence
`p : ℕ → E` decreasing to `0` (`TendstoDown p 0`) such that `|x m₁ - x m₂| ≤ p n` whenever
`n ≤ m₁` and `n ≤ m₂`. -/
@[expose] def IsSeqOrderCauchy {E : Type*} [AddCommGroup E] [Lattice E] (x : ℕ → E) : Prop :=
  ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |x m₁ - x m₂| ≤ p n

/-- Unfolding characterization of `PaperLib.VectorLattice.IsSeqOrderCauchy`. -/
@[grind =]
lemma isSeqOrderCauchy_iff {E : Type*} [AddCommGroup E] [Lattice E] {x : ℕ → E} :
    IsSeqOrderCauchy x ↔
      ∃ p : ℕ → E, TendstoDown p 0 ∧ ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |x m₁ - x m₂| ≤ p n :=
  Iff.rfl

/-- Every sequentially order-Cauchy sequence is order-Cauchy as a net on `ℕ`. -/
theorem IsSeqOrderCauchy.isOrderCauchy {E : Type*} [AddCommGroup E] [Lattice E]
    {x : ℕ → E} (hx : IsSeqOrderCauchy x) : IsOrderCauchy x := by
  obtain ⟨p, hp, hbound⟩ := hx
  exact IsOrderCauchy.of_net p hp fun n ↦ ⟨n, fun m₁ hm₁ m₂ hm₂ ↦ hbound n m₁ m₂ hm₁ hm₂⟩

/-- Negation preserves the sequentially order-Cauchy property. -/
theorem IsSeqOrderCauchy.neg {E : Type*} [AddCommGroup E] [Lattice E] {x : ℕ → E}
    (hx : IsSeqOrderCauchy x) : IsSeqOrderCauchy (fun n ↦ -x n) := by
  obtain ⟨p, hp, hbound⟩ := hx
  refine ⟨p, hp, fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  have hEq : -x m₁ - -x m₂ = -(x m₁ - x m₂) := by abel
  rw [hEq, abs_neg]
  exact hbound n m₁ m₂ hm₁ hm₂

/-- Scalar multiplication preserves the sequentially order-Cauchy property in a vector lattice over
an ordered field. -/
theorem IsSeqOrderCauchy.smul {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
    [AddCommGroup E] [Lattice E] [Module 𝕜 E] [PosSMulMono 𝕜 E] {x : ℕ → E} (c : 𝕜)
    (hx : IsSeqOrderCauchy x) : IsSeqOrderCauchy (fun n ↦ c • x n) := by
  obtain ⟨p, hp, hbound⟩ := hx
  refine ⟨fun n ↦ |c| • p n, hp.smul_zero_of_nonneg (abs_nonneg c), fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  rw [← smul_sub, _root_.VectorLattice.abs_smul]
  exact smul_le_smul_of_nonneg_left (hbound n m₁ m₂ hm₁ hm₂) (abs_nonneg c)

section OrderedAddMonoid

variable {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]

/-- Every very strongly order-convergent sequence is sequentially order-Cauchy. -/
theorem VeryStrongOrderTendsto.isSeqOrderCauchy {x : ℕ → E} {a : E}
    (hx : VeryStrongOrderTendsto x a) : IsSeqOrderCauchy x := by
  obtain ⟨p, hp, hbound⟩ := hx
  refine ⟨fun n ↦ p n + p n, tendstoDown_add_zero_same hp hp, fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |x m₁ - x m₂| = |(x m₁ - a) + (a - x m₂)| := by abel_nf
    _ ≤ |x m₁ - a| + |a - x m₂| := abs_add_le _ _
    _ = |x m₁ - a| + |x m₂ - a| := by rw [abs_sub_comm a (x m₂)]
    _ ≤ p m₁ + p m₂ := add_le_add (hbound m₁) (hbound m₂)
    _ ≤ p n + p n := add_le_add (hp.antitone hm₁) (hp.antitone hm₂)

/-- Addition preserves the sequentially order-Cauchy property. -/
theorem IsSeqOrderCauchy.add {x y : ℕ → E} (hx : IsSeqOrderCauchy x) (hy : IsSeqOrderCauchy y) :
    IsSeqOrderCauchy (fun n ↦ x n + y n) := by
  obtain ⟨p, hp, hpx⟩ := hx
  obtain ⟨q, hq, hqy⟩ := hy
  refine ⟨fun n ↦ p n + q n, tendstoDown_add_zero_same hp hq, fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
  calc |(x m₁ + y m₁) - (x m₂ + y m₂)| = |(x m₁ - x m₂) + (y m₁ - y m₂)| := by abel_nf
    _ ≤ |x m₁ - x m₂| + |y m₁ - y m₂| := abs_add_le _ _
    _ ≤ p n + q n := add_le_add (hpx n m₁ m₂ hm₁ hm₂) (hqy n m₁ m₂ hm₁ hm₂)

/-- Subtraction preserves the sequentially order-Cauchy property. -/
theorem IsSeqOrderCauchy.sub {x y : ℕ → E} (hx : IsSeqOrderCauchy x) (hy : IsSeqOrderCauchy y) :
    IsSeqOrderCauchy (fun n ↦ x n - y n) := by
  simpa only [sub_eq_add_neg] using hx.add hy.neg

end OrderedAddMonoid

/-- A lattice-ordered abelian group `E` is *sequentially order complete* if every sequentially
order-Cauchy sequence in `E` very strongly order-converges in `E`. -/
class IsSeqOrderComplete (E : Type*) [AddCommGroup E] [Lattice E] : Prop where
  /-- Every sequentially order-Cauchy sequence in `E` admits a very strong order limit in `E`. -/
  exists_veryStrongOrderTendsto :
    ∀ x : ℕ → E, IsSeqOrderCauchy x → ∃ a : E, VeryStrongOrderTendsto x a

/-- Unfolding characterization of `PaperLib.VectorLattice.IsSeqOrderComplete`. -/
@[grind =]
theorem isSeqOrderComplete_iff {E : Type*} [AddCommGroup E] [Lattice E] :
    IsSeqOrderComplete E ↔
      ∀ x : ℕ → E, IsSeqOrderCauchy x → ∃ a : E, VeryStrongOrderTendsto x a :=
  ⟨fun h ↦ h.exists_veryStrongOrderTendsto, fun h ↦ ⟨h⟩⟩

end SeqOrderCauchy

/-! ### Dedekind Completeness and Dedekind $\sigma$-Completeness -/

section DedekindCompletenessDefs

/-- A partially ordered type `E` is *Dedekind complete* if every nonempty bounded-above subset of
`E` admits a least upper bound in `E`. -/
class IsDedekindComplete (E : Type*) [PartialOrder E] : Prop where
  /-- Every nonempty bounded-above subset of `E` has a least upper bound in `E`. -/
  exists_isLUB : ∀ ⦃S : Set E⦄, S.Nonempty → BddAbove S → ∃ u : E, IsLUB S u

/-- Unfolding characterization of `PaperLib.VectorLattice.IsDedekindComplete`. -/
@[grind =]
theorem isDedekindComplete_iff {E : Type*} [PartialOrder E] :
    IsDedekindComplete E ↔ ∀ ⦃S : Set E⦄, S.Nonempty → BddAbove S → ∃ u : E, IsLUB S u :=
  ⟨fun h ↦ h.exists_isLUB, fun h ↦ ⟨h⟩⟩

/-- In a Dedekind complete ordered abelian group, every nonempty bounded-below subset admits a
greatest lower bound. -/
theorem IsDedekindComplete.exists_isGLB {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [IsDedekindComplete E] {S : Set E}
    (hne : S.Nonempty) (hbdd : BddBelow S) :
    ∃ l : E, IsGLB S l := by
  obtain ⟨b, hb⟩ := hbdd
  have hbdd_neg : BddAbove (Neg.neg '' S) :=
    ⟨-b, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg (hb hx)⟩
  obtain ⟨u, hu⟩ := IsDedekindComplete.exists_isLUB (hne.image _) hbdd_neg
  exact ⟨-u, exists_isGLB_neg_image_of_isLUB hu⟩

/-- Low-priority instance equipping every `ConditionallyCompleteLattice` with
`IsDedekindComplete`. -/
instance (priority := 100) instIsDedekindCompleteOfConditionallyCompleteLattice
    {E : Type*} [ConditionallyCompleteLattice E] : IsDedekindComplete E where
  exists_isLUB _ hne hbdd := ⟨sSup _, isLUB_csSup hne hbdd⟩

/-- Product of two Dedekind complete partial orders is Dedekind complete. -/
instance instIsDedekindCompleteProd {E₁ E₂ : Type*} [PartialOrder E₁] [PartialOrder E₂]
    [IsDedekindComplete E₁] [IsDedekindComplete E₂] :
    IsDedekindComplete (E₁ × E₂) where
  exists_isLUB S hne hbdd := by
    obtain ⟨b, hb⟩ := hbdd
    have hbdd₁ : BddAbove (Prod.fst '' S) :=
      ⟨b.1, by rintro _ ⟨p, hp, rfl⟩; exact (hb hp).1⟩
    have hbdd₂ : BddAbove (Prod.snd '' S) :=
      ⟨b.2, by rintro _ ⟨p, hp, rfl⟩; exact (hb hp).2⟩
    obtain ⟨u₁, hu₁⟩ := IsDedekindComplete.exists_isLUB (hne.image Prod.fst) hbdd₁
    obtain ⟨u₂, hu₂⟩ := IsDedekindComplete.exists_isLUB (hne.image Prod.snd) hbdd₂
    refine ⟨(u₁, u₂), fun p hp ↦ ⟨hu₁.1 ⟨p, hp, rfl⟩, hu₂.1 ⟨p, hp, rfl⟩⟩, fun w hw ↦ ⟨?_, ?_⟩⟩
    · exact hu₁.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hw hp).1)
    · exact hu₂.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hw hp).2)

/-- A preordered type `E` is *Dedekind $\sigma$-complete* if every nonempty countable bounded-above
subset of `E` admits a least upper bound in `E`. -/
class IsDedekindSigmaComplete (E : Type*) [Preorder E] : Prop where
  /-- Every nonempty countable bounded-above subset of `E` has a least upper bound in `E`. -/
  exists_isLUB_countable :
    ∀ ⦃S : Set E⦄, S.Nonempty → S.Countable → BddAbove S → ∃ u : E, IsLUB S u

/-- Unfolding characterization of `PaperLib.VectorLattice.IsDedekindSigmaComplete`. -/
@[grind =]
theorem isDedekindSigmaComplete_iff {E : Type*} [Preorder E] :
    IsDedekindSigmaComplete E ↔
      ∀ ⦃S : Set E⦄, S.Nonempty → S.Countable → BddAbove S → ∃ u : E, IsLUB S u :=
  ⟨fun h ↦ h.exists_isLUB_countable, fun h ↦ ⟨h⟩⟩

/-- In a Dedekind $\sigma$-complete preorder, every bounded-above family indexed by a nonempty
countable type admits a least upper bound of its range. -/
theorem IsDedekindSigmaComplete.exists_isLUB_range {ι : Sort*} {E : Type*}
    [Countable ι] [Nonempty ι] [Preorder E] [IsDedekindSigmaComplete E]
    {f : ι → E} (hbdd : BddAbove (Set.range f)) :
    ∃ u : E, IsLUB (Set.range f) u :=
  IsDedekindSigmaComplete.exists_isLUB_countable
    (Set.range_nonempty f) (Set.countable_range f) hbdd

/-- Sequential characterization of `IsDedekindSigmaComplete`: every bounded-above sequence
`f : ℕ → E` admits a least upper bound of its range. -/
theorem isDedekindSigmaComplete_iff_seq {E : Type*} [Preorder E] :
    IsDedekindSigmaComplete E ↔
      ∀ f : ℕ → E, BddAbove (Set.range f) → ∃ u : E, IsLUB (Set.range f) u := by
  refine ⟨fun h f hbdd ↦
    h.exists_isLUB_countable (Set.range_nonempty f) (Set.countable_range f) hbdd,
    fun hseq ↦ ⟨fun S hne hcnt hbdd ↦ ?_⟩⟩
  obtain ⟨f, rfl⟩ := hcnt.exists_eq_range hne
  exact hseq f hbdd

/-- In a Dedekind $\sigma$-complete ordered abelian group, every nonempty countable bounded-below
subset admits a greatest lower bound. -/
theorem IsDedekindSigmaComplete.exists_isGLB_countable {E : Type*} [AddCommGroup E]
    [Preorder E] [AddLeftMono E] [AddRightMono E] [IsDedekindSigmaComplete E] {S : Set E}
    (hne : S.Nonempty) (hcnt : S.Countable) (hbdd : BddBelow S) :
    ∃ l : E, IsGLB S l := by
  obtain ⟨b, hb⟩ := hbdd
  have hbdd_neg : BddAbove (Neg.neg '' S) :=
    ⟨-b, by rintro _ ⟨x, hx, rfl⟩; exact neg_le_neg_iff.mpr (hb hx)⟩
  obtain ⟨u, hu⟩ :=
    IsDedekindSigmaComplete.exists_isLUB_countable (hne.image _) (hcnt.image _) hbdd_neg
  exact ⟨-u, exists_isGLB_neg_image_of_isLUB hu⟩

/-- In a Dedekind $\sigma$-complete ordered abelian group, every bounded-below family indexed by a
nonempty countable type admits a greatest lower bound of its range. -/
theorem IsDedekindSigmaComplete.exists_isGLB_range {ι : Sort*} {E : Type*}
    [Countable ι] [Nonempty ι] [AddCommGroup E] [Preorder E]
    [AddLeftMono E] [AddRightMono E] [IsDedekindSigmaComplete E]
    {f : ι → E} (hbdd : BddBelow (Set.range f)) :
    ∃ l : E, IsGLB (Set.range f) l :=
  IsDedekindSigmaComplete.exists_isGLB_countable
    (Set.range_nonempty f) (Set.countable_range f) hbdd

/-- A lattice is Dedekind $\sigma$-complete if and only if every monotone sequence that is bounded
above admits a least upper bound of its range. -/
theorem isDedekindSigmaComplete_iff_forall_monotone_bddAbove {E : Type*} [Lattice E] :
    IsDedekindSigmaComplete E ↔
      ∀ x : ℕ → E, Monotone x → BddAbove (Set.range x) → ∃ u : E, IsLUB (Set.range x) u := by
  refine ⟨fun h x _ hbdd ↦ h.exists_isLUB_range hbdd, fun h ↦ ⟨fun S hne hc hbdd ↦ ?_⟩⟩
  obtain ⟨f, rfl⟩ := hc.exists_eq_range hne
  let x : ℕ → E := Nat.rec (f 0) fun n acc ↦ acc ⊔ f (n + 1)
  have hx_mono : Monotone x := monotone_nat_of_le_succ fun _ ↦ le_sup_left
  have hf_le : ∀ n : ℕ, f n ≤ x n := fun n ↦ by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_sup_right
  have hx_ub : ∀ u ∈ upperBounds (Set.range f), ∀ n : ℕ, x n ≤ u := fun u hu n ↦ by
    induction n with
    | zero => exact hu ⟨0, rfl⟩
    | succ n ih => exact sup_le ih (hu ⟨n + 1, rfl⟩)
  obtain ⟨u, hu⟩ := hbdd
  have hbdd_x : BddAbove (Set.range x) := ⟨u, by rintro _ ⟨n, rfl⟩; exact hx_ub u hu n⟩
  obtain ⟨a, ha⟩ := h x hx_mono hbdd_x
  refine ⟨a, ?_, fun w hw ↦ ha.2 ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (hf_le n).trans (ha.1 ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    exact hx_ub w hw n

/-- A lattice-ordered abelian group is Dedekind $\sigma$-complete if and only if every antitone
sequence that is bounded below admits a greatest lower bound of its range. -/
theorem isDedekindSigmaComplete_iff_forall_antitone_bddBelow {E : Type*}
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] :
    IsDedekindSigmaComplete E ↔
      ∀ x : ℕ → E, Antitone x → BddBelow (Set.range x) → ∃ l : E, IsGLB (Set.range x) l := by
  refine ⟨fun h x _ hbdd ↦ h.exists_isGLB_range hbdd, fun h ↦ ?_⟩
  rw [isDedekindSigmaComplete_iff_forall_monotone_bddAbove]
  intro x hx ⟨u, hu⟩
  let y : ℕ → E := fun n ↦ -x n
  have hy_anti : Antitone y := fun _ _ hmn ↦ neg_le_neg (hx hmn)
  have hy_bdd : BddBelow (Set.range y) := ⟨-u, by rintro _ ⟨n, rfl⟩; exact neg_le_neg (hu ⟨n, rfl⟩)⟩
  obtain ⟨a, ha⟩ := h y hy_anti hy_bdd
  refine ⟨-a, ?_, fun w hw ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact le_neg.mp (ha.1 ⟨n, rfl⟩)
  · have hwa : -w ≤ a := ha.2 (by rintro _ ⟨n, rfl⟩; exact neg_le_neg (hw ⟨n, rfl⟩))
    exact neg_le.mp hwa

/-- Every conditionally complete lattice is Dedekind $\sigma$-complete. -/
theorem IsDedekindSigmaComplete.of_conditionallyCompleteLattice (E : Type*)
    [ConditionallyCompleteLattice E] :
    IsDedekindSigmaComplete E :=
  ⟨fun _ hne _ hbdd ↦ ⟨sSup _, isLUB_csSup hne hbdd⟩⟩

/-- Product of two Dedekind $\sigma$-complete preorders is Dedekind $\sigma$-complete. -/
instance instIsDedekindSigmaCompleteProd {E₁ E₂ : Type*} [Preorder E₁] [Preorder E₂]
    [IsDedekindSigmaComplete E₁] [IsDedekindSigmaComplete E₂] :
    IsDedekindSigmaComplete (E₁ × E₂) where
  exists_isLUB_countable S hne hcnt hbdd := by
    obtain ⟨b, hb⟩ := hbdd
    have hbdd₁ : BddAbove (Prod.fst '' S) :=
      ⟨b.1, by rintro _ ⟨p, hp, rfl⟩; exact (hb hp).1⟩
    have hbdd₂ : BddAbove (Prod.snd '' S) :=
      ⟨b.2, by rintro _ ⟨p, hp, rfl⟩; exact (hb hp).2⟩
    obtain ⟨u₁, hu₁⟩ :=
      IsDedekindSigmaComplete.exists_isLUB_countable (hne.image _) (hcnt.image _) hbdd₁
    obtain ⟨u₂, hu₂⟩ :=
      IsDedekindSigmaComplete.exists_isLUB_countable (hne.image _) (hcnt.image _) hbdd₂
    refine ⟨(u₁, u₂), fun p hp ↦ ⟨hu₁.1 ⟨p, hp, rfl⟩, hu₂.1 ⟨p, hp, rfl⟩⟩, fun w hw ↦ ⟨?_, ?_⟩⟩
    · exact hu₁.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hw hp).1)
    · exact hu₂.2 (by rintro _ ⟨p, hp, rfl⟩; exact (hw hp).2)

/-- Arbitrary indexed direct products of Dedekind $\sigma$-complete preorders are Dedekind
$\sigma$-complete. -/
instance instIsDedekindSigmaCompletePi {ι : Type*} {π : ι → Type*}
    [∀ i, Preorder (π i)] [∀ i, IsDedekindSigmaComplete (π i)] :
    IsDedekindSigmaComplete (∀ i, π i) where
  exists_isLUB_countable S hne hcnt hbdd := by
    choose f hf using fun i : ι ↦ IsDedekindSigmaComplete.exists_isLUB_countable
      (hne.image (Function.eval i)) (hcnt.image (Function.eval i)) (bddAbove_pi.mp hbdd i)
    exact ⟨f, isLUB_pi.mpr hf⟩

/-- Every Dedekind complete partial order is Dedekind $\sigma$-complete. -/
instance (priority := 100) IsDedekindComplete.toIsDedekindSigmaComplete
    {E : Type*} [PartialOrder E] [h : IsDedekindComplete E] : IsDedekindSigmaComplete E where
  exists_isLUB_countable _ hne _ hbdd := h.exists_isLUB hne hbdd

end DedekindCompletenessDefs

/-! ### Order-Cauchy Completeness Theorems -/

section TailOscillationHelper

private lemma orderTendsto_of_tail_glb_lub {Γ E : Type*} [Preorder Γ] [IsDirectedOrder Γ]
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] {x : Γ → E}
    (hx : IsOrderCauchy x) (α₀ : Γ) (y z : Γ → E)
    (hy : ∀ α ≥ α₀, IsGLB (x '' Set.Ici α) (y α))
    (hz : ∀ α ≥ α₀, IsLUB (x '' Set.Ici α) (z α))
    {a : E} (ha : IsLUB (y '' Set.Ici α₀) a) :
    OrderTendsto x a := by
  obtain ⟨S, hne, hdir, hglb, hbound⟩ := isOrderCauchy_iff_directed.mp hx
  have hy_le_z : ∀ α₁ ≥ α₀, ∀ α₂ ≥ α₀, y α₁ ≤ z α₂ := fun α₁ h₁ α₂ h₂ ↦ by
    obtain ⟨γ, hγ₁, hγ₂⟩ := exists_ge_ge α₁ α₂
    exact ((hy α₁ h₁).1 ⟨γ, hγ₁, rfl⟩).trans ((hz α₂ h₂).1 ⟨γ, hγ₂, rfl⟩)
  refine orderTendsto_iff.mpr ⟨S, hne, hdir, hglb, fun s hs ↦ ?_⟩
  obtain ⟨α_s, hα_s⟩ := hbound s hs
  obtain ⟨β, hβ₀, hβs⟩ := exists_ge_ge α₀ α_s
  have hzy_le : z β - y β ≤ s := by
    have hz_le : z β ≤ y β + s := (hz β hβ₀).2 <| by
      rintro _ ⟨γ, hγ, rfl⟩
      have hγ_sub : x γ - s ≤ y β := (hy β hβ₀).2 <| by
        rintro _ ⟨γ', hγ', rfl⟩
        have hdiff : x γ - x γ' ≤ s :=
          (le_abs_self _).trans (hα_s γ (hβs.trans hγ) γ' (hβs.trans hγ'))
        exact sub_le_comm.mp hdiff
      exact sub_le_iff_le_add.mp hγ_sub
    exact sub_le_iff_le_add'.mpr hz_le
  have hya : y β ≤ a := ha.1 ⟨β, hβ₀, rfl⟩
  have haz : a ≤ z β := ha.2 <| by
    rintro _ ⟨α, hα, rfl⟩
    exact hy_le_z α hα β hβ₀
  refine ⟨β, fun α hα ↦ ?_⟩
  have hyx : y β ≤ x α := (hy β hβ₀).1 ⟨α, hα, rfl⟩
  have hxz : x α ≤ z β := (hz β hβ₀).1 ⟨α, hα, rfl⟩
  exact abs_le'.mpr
    ⟨(sub_le_sub hxz hya).trans hzy_le,
     by simpa only [neg_sub] using (sub_le_sub haz hyx).trans hzy_le⟩

end TailOscillationHelper

section OrderCauchyCompleteness

/-- In a Dedekind $\sigma$-complete lattice-ordered abelian group, any sequence `x : ℕ → E`
satisfying a uniform Cauchy bound `|x m₁ - x m₂| ≤ p n` (`n ≤ m₁, m₂`) regulated by `p ↓ 0`
admits a limit `a : E` satisfying `|x n - a| ≤ p n` for every `n : ℕ`. -/
theorem IsDedekindSigmaComplete.exists_abs_sub_le_of_isSeqOrderCauchy
    {E : Type*} [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [IsDedekindSigmaComplete E] {x p : ℕ → E} (hp : TendstoDown p 0)
    (hcauchy : ∀ n m₁ m₂ : ℕ, n ≤ m₁ → n ≤ m₂ → |x m₁ - x m₂| ≤ p n) :
    ∃ a : E, ∀ n : ℕ, |x n - a| ≤ p n := by
  let f : ℕ → E := fun m ↦ x m - p m
  have hbdd : BddAbove (Set.range f) := by
    refine ⟨x 0 + p 0, ?_⟩
    rintro _ ⟨m, rfl⟩
    have hm0 : x m - x 0 ≤ p 0 :=
      (le_abs_self (x m - x 0)).trans (hcauchy 0 m 0 (Nat.zero_le m) le_rfl)
    have hxm : x m ≤ x 0 + p 0 := sub_le_iff_le_add'.mp hm0
    exact (sub_le_self (x m) (hp.nonneg m)).trans hxm
  obtain ⟨a, ha⟩ := IsDedekindSigmaComplete.exists_isLUB_range hbdd
  refine ⟨a, fun n ↦ abs_le'.mpr ⟨?_, ?_⟩⟩
  · exact sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp (ha.1 ⟨n, rfl⟩))
  · have hub : x n + p n ∈ upperBounds (Set.range f) := by
      rintro _ ⟨m, rfl⟩
      let k : ℕ := max m n
      have hmk : |x m - x k| ≤ p m := hcauchy m m k le_rfl (le_max_left m n)
      have hkn : |x k - x n| ≤ p n := hcauchy n k n (le_max_right m n) le_rfl
      have h1 : x m - p m ≤ x k :=
        sub_le_iff_le_add.mpr (sub_le_iff_le_add'.mp ((le_abs_self (x m - x k)).trans hmk))
      have h2 : x k ≤ x n + p n :=
        sub_le_iff_le_add'.mp ((le_abs_self (x k - x n)).trans hkn)
      exact h1.trans h2
    have hneg : -(x n - a) = a - x n := by abel
    rw [hneg]
    exact sub_le_iff_le_add'.mpr (ha.2 hub)

/-- Every Dedekind $\sigma$-complete lattice-ordered abelian group is sequentially order
complete. -/
theorem IsDedekindSigmaComplete.toIsSeqOrderComplete (E : Type*)
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [IsDedekindSigmaComplete E] :
    IsSeqOrderComplete E :=
  ⟨fun x ⟨p, hp, hcauchy⟩ ↦
    let ⟨a, ha⟩ :=
      IsDedekindSigmaComplete.exists_abs_sub_le_of_isSeqOrderCauchy (x := x) hp hcauchy
    ⟨a, p, hp, ha⟩⟩

/-- Low-priority instance equipping every Dedekind $\sigma$-complete lattice-ordered abelian group
with `PaperLib.VectorLattice.IsSeqOrderComplete`. -/
instance (priority := 100) instIsSeqOrderCompleteOfIsDedekindSigmaComplete (E : Type*)
    [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [IsDedekindSigmaComplete E] :
    IsSeqOrderComplete E :=
  IsDedekindSigmaComplete.toIsSeqOrderComplete E

/-- **Order-Cauchy completeness (nets)**: in a Dedekind complete lattice-ordered abelian group,
every order-Cauchy net on a directed index set order-converges to some element. -/
theorem IsOrderCauchy.exists_orderTendsto {Γ E : Type*} [Preorder Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [IsDedekindComplete E] {x : Γ → E} (hx : IsOrderCauchy x) :
    ∃ a : E, OrderTendsto x a := by
  classical
  obtain ⟨α₀, u, _, hbdd₀⟩ := hx.eventually_bdd
  have hne_tail : ∀ α : Γ, (x '' Set.Ici α).Nonempty :=
    fun α ↦ (Set.nonempty_Ici (a := α)).image x
  have hbdd_below : ∀ α ≥ α₀, BddBelow (x '' Set.Ici α) := fun α hα ↦
    ⟨-u, by
      rintro _ ⟨γ, hγ, rfl⟩
      exact neg_le.mp ((neg_le_abs _).trans (hbdd₀ γ (hα.trans hγ)))⟩
  have hbdd_above : ∀ α ≥ α₀, BddAbove (x '' Set.Ici α) := fun α hα ↦
    ⟨u, by
      rintro _ ⟨γ, hγ, rfl⟩
      exact (le_abs_self _).trans (hbdd₀ γ (hα.trans hγ))⟩
  let y : Γ → E := fun α ↦
    if hα : α₀ ≤ α then
      (IsDedekindComplete.exists_isGLB (hne_tail α) (hbdd_below α hα)).choose
    else 0
  let z : Γ → E := fun α ↦
    if hα : α₀ ≤ α then
      (IsDedekindComplete.exists_isLUB (hne_tail α) (hbdd_above α hα)).choose
    else 0
  have hy : ∀ α ≥ α₀, IsGLB (x '' Set.Ici α) (y α) := fun α hα ↦ by
    simpa only [y, hα, ↓reduceDIte] using
      (IsDedekindComplete.exists_isGLB (hne_tail α) (hbdd_below α hα)).choose_spec
  have hz : ∀ α ≥ α₀, IsLUB (x '' Set.Ici α) (z α) := fun α hα ↦ by
    simpa only [z, hα, ↓reduceDIte] using
      (IsDedekindComplete.exists_isLUB (hne_tail α) (hbdd_above α hα)).choose_spec
  have hy_bdd : BddAbove (y '' Set.Ici α₀) := ⟨z α₀, by
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨γ, h₁, h₂⟩ := exists_ge_ge α α₀
    exact ((hy α hα).1 ⟨γ, h₁, rfl⟩).trans ((hz α₀ le_rfl).1 ⟨γ, h₂, rfl⟩)⟩
  obtain ⟨a, ha⟩ :=
    IsDedekindComplete.exists_isLUB ((Set.nonempty_Ici (a := α₀)).image y) hy_bdd
  exact ⟨a, orderTendsto_of_tail_glb_lub hx α₀ y z hy hz ha⟩

/-- In a Dedekind complete lattice-ordered abelian group, a net on a directed index set is
order-Cauchy if and only if it order-converges. -/
theorem isOrderCauchy_iff_exists_orderTendsto {Γ E : Type*} [Preorder Γ]
    [IsDirectedOrder Γ] [AddCommGroup E] [Lattice E] [IsOrderedAddMonoid E]
    [IsDedekindComplete E] {x : Γ → E} :
    IsOrderCauchy x ↔ ∃ a : E, OrderTendsto x a :=
  ⟨IsOrderCauchy.exists_orderTendsto, fun ⟨_, ha⟩ ↦ OrderTendsto.isOrderCauchy ha⟩

end OrderCauchyCompleteness

section OrderCauchySigmaCompleteness

/-- **Order-Cauchy sequential completeness**: in a Dedekind $\sigma$-complete lattice-ordered
abelian group, every order-Cauchy sequence `x : ℕ → E` order-converges to some element. -/
theorem IsOrderCauchy.exists_orderTendsto_nat {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [IsDedekindSigmaComplete E] {x : ℕ → E}
    (hx : IsOrderCauchy x) :
    ∃ a : E, OrderTendsto x a := by
  obtain ⟨u, _, hbdd⟩ := hx.bdd_nat
  have hne_tail : ∀ n : ℕ, (x '' Set.Ici n).Nonempty :=
    fun n ↦ (Set.nonempty_Ici (a := n)).image x
  have hcnt_tail : ∀ n : ℕ, (x '' Set.Ici n).Countable := fun n ↦
    (Set.to_countable (Set.Ici n)).image x
  have hbdd_below : ∀ n : ℕ, BddBelow (x '' Set.Ici n) := fun n ↦
    ⟨-u, by rintro _ ⟨m, _, rfl⟩; exact neg_le.mp ((neg_le_abs _).trans (hbdd m))⟩
  have hbdd_above : ∀ n : ℕ, BddAbove (x '' Set.Ici n) := fun n ↦
    ⟨u, by rintro _ ⟨m, _, rfl⟩; exact (le_abs_self _).trans (hbdd m)⟩
  choose y hy using fun n ↦
    IsDedekindSigmaComplete.exists_isGLB_countable (hne_tail n) (hcnt_tail n) (hbdd_below n)
  choose z hz using fun n ↦
    IsDedekindSigmaComplete.exists_isLUB_countable (hne_tail n) (hcnt_tail n) (hbdd_above n)
  have hy_bdd : BddAbove (y '' Set.Ici (0 : ℕ)) := ⟨z 0, by
    rintro _ ⟨n, _, rfl⟩
    exact ((hy n).1 ⟨n, Set.mem_Ici.mpr le_rfl, rfl⟩).trans
      ((hz 0).1 ⟨n, Set.mem_Ici.mpr (Nat.zero_le n), rfl⟩)⟩
  obtain ⟨a, ha⟩ := IsDedekindSigmaComplete.exists_isLUB_countable
    ((Set.nonempty_Ici (a := (0 : ℕ))).image y)
    ((Set.to_countable (Set.Ici (0 : ℕ))).image y) hy_bdd
  exact ⟨a, orderTendsto_of_tail_glb_lub hx 0 y z (fun n _ ↦ hy n) (fun n _ ↦ hz n) ha⟩

/-- In a Dedekind $\sigma$-complete lattice-ordered abelian group, a sequence `x : ℕ → E` is
order-Cauchy if and only if it order-converges. -/
theorem isOrderCauchy_nat_iff_exists_orderTendsto {E : Type*} [AddCommGroup E] [Lattice E]
    [IsOrderedAddMonoid E] [IsDedekindSigmaComplete E] {x : ℕ → E} :
    IsOrderCauchy x ↔ ∃ a : E, OrderTendsto x a :=
  ⟨IsOrderCauchy.exists_orderTendsto_nat, fun ⟨_, ha⟩ ↦ OrderTendsto.isOrderCauchy ha⟩

end OrderCauchySigmaCompleteness

/-! ### Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma inv_succ_antitone_rat : Antitone fun n : ℕ ↦ ((n + 1 : ℕ) : ℚ)⁻¹ := fun _ _ hmn ↦
  (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos _))
    (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1))

private lemma inv_succ_antitone_real : Antitone fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ :=
  fun _ _ hmn ↦
    (inv_le_inv₀ (Nat.cast_pos.mpr (Nat.succ_pos _))
      (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr (Nat.cast_le.mpr (Nat.add_le_add_right hmn 1))

/-- Positive witness: `((n + 1 : ℕ) : ℝ)⁻¹` very strongly order-converges to `0` in `ℝ`. -/
theorem veryStrongOrderTendsto_inv_succ_real :
    VeryStrongOrderTendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) 0 :=
  VeryStrongOrderTendsto.of_tendstoDown tendstoDown_inv_succ_real

/-- Separation witness: `fun t : ℝ ↦ if t < 1 then (1 - t)⁻¹ else (0 : ℝ)` strongly order-converges
to `0` in `ℝ` (being identically `0` for `t ≥ 1`), yet does not very strongly order-converge to `0`
because it is unbounded on `[0, 1)`. -/
theorem exists_strongOrderTendsto_not_veryStrongOrderTendsto :
    ∃ x : ℝ → ℝ, StrongOrderTendsto x 0 ∧ ¬ VeryStrongOrderTendsto x 0 := by
  let x : ℝ → ℝ := fun t ↦ if t < 1 then (1 - t)⁻¹ else 0
  refine ⟨x, ?_, ?_⟩
  · refine strongOrderTendsto_iff.mpr ⟨fun _ ↦ 0, tendstoDown_iff.mpr ⟨fun _ _ _ ↦ le_rfl, ?_⟩,
      1, fun t ht ↦ ?_⟩
    · have hrange : Set.range (fun _ : ℝ ↦ (0 : ℝ)) = {0} := by
        ext y; simp
      rw [hrange]
      exact isGLB_singleton
    · have hnot : ¬ t < 1 := not_lt.mpr ht
      simp [x, hnot]
  · rintro ⟨z, hz, hbound⟩
    let M : ℝ := max (z 0) 1 + 1
    have hM1 : 1 < M := lt_of_le_of_lt (le_max_right (z 0) 1) (lt_add_one _)
    have hM0 : 0 < M := zero_lt_one.trans hM1
    have hMz : z 0 < M := lt_of_le_of_lt (le_max_left (z 0) 1) (lt_add_one _)
    let t : ℝ := 1 - M⁻¹
    have ht0 : 0 ≤ t := sub_nonneg.mpr (inv_le_one_of_one_le₀ hM1.le)
    have ht1 : t < 1 := sub_lt_self 1 (inv_pos.mpr hM0)
    have hxt : x t = M := by
      simp only [x, ht1, ite_true, t, sub_sub_cancel, inv_inv]
    have hle : M ≤ z t := by
      have hb := hbound t
      rwa [hxt, sub_zero, abs_of_pos hM0] at hb
    linarith [hle, hz.antitone ht0, hMz]

/-- Positive witness: `((n + 1 : ℕ) : ℝ)⁻¹` is order-Cauchy in `ℝ`. -/
theorem isOrderCauchy_inv_succ_real :
    IsOrderCauchy (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
  OrderTendsto.isOrderCauchy orderTendsto_inv_succ_real

/-- Negative witness: the unbounded sequence `n ↦ (n : ℝ)` is not order-Cauchy in `ℝ`. -/
theorem not_isOrderCauchy_id_nat_real :
    ¬ IsOrderCauchy (fun n : ℕ ↦ (n : ℝ)) := by
  intro h
  obtain ⟨u, _, hu⟩ := h.bdd_nat
  obtain ⟨n, hn⟩ := exists_nat_gt u
  have h0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hle : (n : ℝ) ≤ u := by simpa [abs_of_nonneg h0] using hu n
  linarith

/-- Positive witness: `ℝ` is Dedekind complete. -/
theorem isDedekindComplete_real : IsDedekindComplete ℝ := inferInstance

/-- Positive witness: `ℝ × ℝ` is Dedekind complete. -/
theorem isDedekindComplete_real_prod : IsDedekindComplete (ℝ × ℝ) := inferInstance

/-- Positive witness: `ℝ` is Dedekind $\sigma$-complete. -/
theorem isDedekindSigmaComplete_real : IsDedekindSigmaComplete ℝ := inferInstance

/-- Positive witness: `ℝ × ℝ` is Dedekind $\sigma$-complete. -/
theorem isDedekindSigmaComplete_real_prod : IsDedekindSigmaComplete (ℝ × ℝ) := inferInstance

/-- Positive witness: the infinite-dimensional function space `ℕ → ℝ` is Dedekind
$\sigma$-complete. -/
theorem isDedekindSigmaComplete_nat_real : IsDedekindSigmaComplete (ℕ → ℝ) := inferInstance

/-- Positive witness: `ℝ` is sequentially order complete. -/
theorem isSeqOrderComplete_real : IsSeqOrderComplete ℝ := inferInstance

/-- Positive witness: `ℝ × ℝ` is sequentially order complete. -/
theorem isSeqOrderComplete_real_prod : IsSeqOrderComplete (ℝ × ℝ) := inferInstance

/-- Positive witness: `ℕ → ℝ` is sequentially order complete. -/
theorem isSeqOrderComplete_nat_real : IsSeqOrderComplete (ℕ → ℝ) := inferInstance

private lemma nat_sq_eq_two_mul_sq {b : ℕ} : ∀ a : ℕ, a * a = 2 * (b * b) → b = 0 := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    intro a hab
    rcases eq_or_ne b 0 with rfl | hb
    · rfl
    · have ha2 : 2 ∣ a := by
        rcases Nat.even_or_odd' a with ⟨k, rfl | rfl⟩
        · exact ⟨k, by ring⟩
        · have hodd : 1 + 4 * k + 4 * (k * k) = 2 * (b * b) := by linear_combination hab
          omega
      obtain ⟨k, rfl⟩ := ha2
      have heven : 4 * (k * k) = 2 * (b * b) := by linear_combination hab
      have hb_eq : b * b = 2 * (k * k) := by omega
      have hkb : k < b := by
        by_contra! hbk
        have hle : b * b ≤ k * k := Nat.mul_le_mul hbk hbk
        have hbb0 : b * b = 0 := by omega
        rcases Nat.mul_eq_zero.mp hbb0 with rfl | rfl <;> exact hb rfl
      have hk0 : k = 0 := ih k hkb b hb_eq
      subst hk0
      have hbb0 : b * b = 0 := by omega
      rcases Nat.mul_eq_zero.mp hbb0 with rfl | rfl <;> rfl

private lemma rat_sq_ne_two (u : ℚ) (hu : 0 < u) : u ^ 2 ≠ 2 := by
  intro hsq
  let a : ℕ := u.num.natAbs
  let b : ℕ := u.den
  have hnum_pos : 0 < u.num := Rat.num_pos.mpr hu
  have ha_int : (a : ℤ) = u.num := Int.natAbs_of_nonneg hnum_pos.le
  have ha_cast : (a : ℚ) = (u.num : ℚ) := by exact_mod_cast ha_int
  have hu_eq : u = (a : ℚ) / (b : ℚ) := by
    rw [ha_cast]
    exact (Rat.num_div_den u).symm
  have hb_ne : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr u.den_nz
  have hq : (a : ℚ) * (a : ℚ) = 2 * ((b : ℚ) * (b : ℚ)) := by
    rw [hu_eq, div_pow] at hsq
    have hmul := (div_eq_iff (pow_ne_zero 2 hb_ne)).mp hsq
    linear_combination hmul
  have hnat : a * a = 2 * (b * b) := by exact_mod_cast hq
  exact u.den_nz (nat_sq_eq_two_mul_sq a hnat)

/-- Negative witness: `ℚ` is not Dedekind $\sigma$-complete, witnessed by the nonempty countable
bounded-above cut `{q : ℚ | 0 < q ∧ q ^ 2 < 2}`. -/
theorem not_isDedekindSigmaComplete_rat : ¬ IsDedekindSigmaComplete ℚ := by
  intro hQ
  let S : Set ℚ := {q : ℚ | 0 < q ∧ q ^ 2 < 2}
  have h1S : (1 : ℚ) ∈ S := ⟨zero_lt_one, by norm_num⟩
  have hne : S.Nonempty := ⟨1, h1S⟩
  have hcnt : S.Countable := Set.to_countable S
  have hbdd : BddAbove S := ⟨2, fun q hq ↦ by nlinarith [hq.1, hq.2]⟩
  obtain ⟨u, hu⟩ := hQ.exists_isLUB_countable hne hcnt hbdd
  have hu1 : (1 : ℚ) ≤ u := hu.1 h1S
  have hu0 : (0 : ℚ) < u := zero_lt_one.trans_le hu1
  rcases lt_trichotomy (u ^ 2) 2 with hlt | heq | hgt
  · let ε : ℚ := min 1 ((2 - u ^ 2) / (2 * u + 2))
    have hden_pos : 0 < 2 * u + 2 := by linarith
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos (sub_pos.mpr hlt) hden_pos)
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_mul : ε * (2 * u + 2) ≤ 2 - u ^ 2 :=
      (le_div_iff₀ hden_pos).mp (min_le_right _ _)
    have hmem : u + ε ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hε_sq : ε ^ 2 ≤ ε := by nlinarith
      nlinarith
    have hle : u + ε ≤ u := hu.1 hmem
    linarith
  · exact rat_sq_ne_two u hu0 heq
  · let ε : ℚ := (u ^ 2 - 2) / (2 * u)
    have hden_pos : 0 < 2 * u := by linarith
    have hε_pos : 0 < ε := div_pos (sub_pos.mpr hgt) hden_pos
    have hmul : 2 * u * ε = u ^ 2 - 2 := by
      dsimp [ε]
      field_simp
    have hub_pos : 0 < u - ε := by nlinarith
    have hub_sq : 2 < (u - ε) ^ 2 := by nlinarith [sq_pos_of_pos hε_pos]
    have hub : u - ε ∈ upperBounds S := fun q hq ↦ by nlinarith [hq.1, hq.2]
    have hle : u ≤ u - ε := hu.2 hub
    linarith

/-- Negative witness: `ℚ` is not Dedekind complete. -/
theorem not_isDedekindComplete_rat : ¬ IsDedekindComplete ℚ :=
  fun h ↦ not_isDedekindSigmaComplete_rat (@IsDedekindComplete.toIsDedekindSigmaComplete ℚ _ h)

/-- Negative witness: `ℚ` is not sequentially order complete. -/
theorem not_isSeqOrderComplete_rat : ¬ IsSeqOrderComplete ℚ := by
  intro h
  have hbtwn : ∀ n : ℕ, ∃ q : ℚ,
      Real.sqrt 2 < (q : ℝ) ∧ (q : ℝ) < Real.sqrt 2 + ((n + 1 : ℕ) : ℝ)⁻¹ := fun n ↦
    exists_rat_btwn (lt_add_of_pos_right (Real.sqrt 2)
      (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n))))
  choose x hx_gt hx_lt using hbtwn
  let p : ℕ → ℚ := fun n ↦ ((n + 1 : ℕ) : ℚ)⁻¹
  have hp : TendstoDown p 0 := by
    refine ⟨inv_succ_antitone_rat, ?_, ?_⟩
    · rintro _ ⟨n, rfl⟩
      exact inv_nonneg.mpr (Nat.cast_nonneg _)
    · intro w hw
      by_contra hw_pos
      have hw' : 0 < w := lt_of_not_ge hw_pos
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (show (0 : ℝ) < (w : ℝ) by exact_mod_cast hw')
      have hle : (w : ℝ) ≤ (p N : ℝ) := by exact_mod_cast hw ⟨N, rfl⟩
      have hp_eq : (p N : ℝ) = ((N + 1 : ℕ) : ℝ)⁻¹ := by push_cast [p]; rfl
      have hlt : ((N + 1 : ℕ) : ℝ)⁻¹ < (w : ℝ) := by simpa [one_div] using hN
      linarith
  have hcauchy : IsSeqOrderCauchy x := by
    refine ⟨p, hp, fun n m₁ m₂ hm₁ hm₂ ↦ ?_⟩
    have hm₁_inv : ((m₁ + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_succ_antitone_real hm₁
    have hm₂_inv : ((m₂ + 1 : ℕ) : ℝ)⁻¹ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ := inv_succ_antitone_real hm₂
    have hreal : |(x m₁ : ℝ) - (x m₂ : ℝ)| ≤ (p n : ℝ) := by
      rw [abs_le]
      have h1 : (x m₁ : ℝ) < Real.sqrt 2 + ((n + 1 : ℕ) : ℝ)⁻¹ := (hx_lt m₁).trans_le (by linarith)
      have h2 : (x m₂ : ℝ) < Real.sqrt 2 + ((n + 1 : ℕ) : ℝ)⁻¹ := (hx_lt m₂).trans_le (by linarith)
      have hp_eq : (p n : ℝ) = ((n + 1 : ℕ) : ℝ)⁻¹ := by push_cast [p]; rfl
      rw [hp_eq]
      constructor <;> linarith [hx_gt m₁, hx_gt m₂]
    exact_mod_cast hreal
  obtain ⟨a, q, hq, hbound⟩ := h.exists_veryStrongOrderTendsto x hcauchy
  have hne : (a : ℝ) ≠ Real.sqrt 2 := by
    intro hsq
    rcases le_or_gt a 0 with ha0 | ha0
    · have ha_le : (a : ℝ) ≤ 0 := by exact_mod_cast ha0
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr zero_lt_two
      linarith
    · have h2 : (a : ℝ) ^ 2 = 2 := by
        rw [hsq]
        exact Real.sq_sqrt zero_le_two
      have h2q : a ^ 2 = 2 := by exact_mod_cast h2
      exact rat_sq_ne_two a ha0 h2q
  have hε_pos : 0 < |(a : ℝ) - Real.sqrt 2| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨δ, hδ_pos, hδ_lt⟩ := exists_rat_btwn (half_pos hε_pos)
  have hN₁ : ∃ N₁ : ℕ, q N₁ < δ := by
    by_contra hno
    push Not at hno
    have hle0 : δ ≤ 0 := hq.isGLB.2 fun _ ⟨k, hk⟩ ↦ hk ▸ hno k
    have hle0_real : (δ : ℝ) ≤ 0 := by exact_mod_cast hle0
    linarith
  obtain ⟨N₁, hqN₁⟩ := hN₁
  obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (half_pos hε_pos)
  let n : ℕ := max N₁ N₂
  have hqn : q n ≤ q N₁ := hq.antitone (le_max_left N₁ N₂)
  have hxn_a : |(x n : ℝ) - (a : ℝ)| < |(a : ℝ) - Real.sqrt 2| / 2 := by
    have hq_real : |(x n : ℝ) - (a : ℝ)| ≤ (q n : ℝ) := by exact_mod_cast hbound n
    have hqn_real : (q n : ℝ) ≤ (q N₁ : ℝ) := by exact_mod_cast hqn
    have hqN₁_real : (q N₁ : ℝ) < (δ : ℝ) := by exact_mod_cast hqN₁
    linarith
  have hxn_sqrt : |(x n : ℝ) - Real.sqrt 2| < |(a : ℝ) - Real.sqrt 2| / 2 := by
    have hn_inv : ((n + 1 : ℕ) : ℝ)⁻¹ ≤ ((N₂ + 1 : ℕ) : ℝ)⁻¹ :=
      inv_succ_antitone_real (le_max_right N₁ N₂)
    rw [abs_of_pos (sub_pos.mpr (hx_gt n))]
    have hN₂' : ((N₂ + 1 : ℕ) : ℝ)⁻¹ < |(a : ℝ) - Real.sqrt 2| / 2 := by
      simpa [one_div] using hN₂
    linarith [hx_lt n]
  have htri : |(a : ℝ) - Real.sqrt 2| ≤ |(a : ℝ) - (x n : ℝ)| + |(x n : ℝ) - Real.sqrt 2| :=
    abs_sub_le (a : ℝ) (x n : ℝ) (Real.sqrt 2)
  rw [abs_sub_comm (a : ℝ) (x n : ℝ)] at htri
  linarith

end Witnesses

end VectorLattice

end PaperLib
