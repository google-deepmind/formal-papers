/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Normed.BanachLattice.LpOrder
public import PaperLib.Analysis.Normed.BanachLattice.OrderedDual

import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Abstract `L`-Spaces, KB-Space Inheritance, and Positive Norming Functionals

This module develops foundational Banach-lattice theory for abstract `L`-spaces (`HasALNorm`) and
positive norming functionals on normed Riesz spaces (`HasSolidNorm`):

1. **Finite-sum norm additivity and monotonicity in `AL`-spaces**:
   - `HasALNorm.norm_sum_eq_sum_norm_of_nonneg`: for nonnegative summands in a `HasALNorm` ordered
     group, `‖∑ i ∈ s, f i‖ = ∑ i ∈ s, ‖f i‖`.
   - `HasALNorm.norm_le_norm_of_nonneg_of_le` and `HasALNorm.norm_sub_eq_sub_of_nonneg_of_le`:
     norm monotonicity and exact norm-difference formula `‖y - x‖ = ‖y‖ - ‖x‖` for `0 ≤ x ≤ y`.
2. **Every complete `AL`-space is a KB-space**:
   - `HasALNorm.isKBSpace`: every complete normed ordered group with an abstract `L`-norm satisfies
     `IsKBSpace`, since norm-bounded increasing sequences in the positive cone have convergent
     norms and hence are norm-Cauchy.
   - `HasALNorm.hasOrderContinuousNorm` and `HasALNorm.isMonotonicallyComplete`: immediate
     consequences for order continuity and monotone completeness.
3. **Positive norming dual functionals**:
   - `HasSolidNorm.exists_pos_dual_norm_eq` (and `HasSolidNorm.exists_pos_dual_norm_one_eq`):
     by Hahn–Banach and the solid dual lattice modulus `|g|`, every `0 ≤ x` in a normed Riesz
     space admits `f : OrderedDual E` with `0 ≤ f`, `‖f‖ ≤ 1` (`‖f‖ = 1` when `x ≠ 0`), and
     `OrderedDual.ofOrderedDual f x = ‖x‖`.
4. **Infinite-dimensional witness on `ℓ¹(ℕ, ℝ)`**:
   - `lp.isKBSpace_nat_one`, `lp.hasOrderContinuousNorm_nat_one`,
     `lp.isMonotonicallyComplete_nat_one`: `lp (fun _ : ℕ ↦ ℝ) 1` is a KB-space with
     order-continuous norm and monotone completeness.

## Main declarations

* `HasALNorm.norm_sum_eq_sum_norm_of_nonneg`
* `HasALNorm.norm_le_norm_of_nonneg_of_le`, `HasALNorm.norm_sub_eq_sub_of_nonneg_of_le`
* `HasALNorm.isKBSpace`, `HasALNorm.hasOrderContinuousNorm`, `HasALNorm.isMonotonicallyComplete`
* `HasSolidNorm.exists_pos_dual_norm_eq`, `HasSolidNorm.exists_pos_dual_norm_one_eq`
* `lp.isKBSpace_nat_one`, `lp.hasOrderContinuousNorm_nat_one`,
  `lp.isMonotonicallyComplete_nat_one`

## References

* Stefano Ciaci, *Locally almost square Banach lattices*, arXiv:2210.13306 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Filter Topology
open scoped ENNReal

namespace HasALNorm

/-! ### 1. Finite Sums and Order-Difference Norms in Abstract `L`-Spaces -/

section ALSum

/-- In an ordered seminormed additive group with an abstract `L`-norm, the norm of a finite sum
of nonnegative elements equals the sum of their norms. -/
theorem norm_sum_eq_sum_norm_of_nonneg {ι E : Type*} [SeminormedAddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [HasALNorm E] (s : Finset ι) (f : ι → E)
    (hf : ∀ i ∈ s, 0 ≤ f i) : ‖∑ i ∈ s, f i‖ = ∑ i ∈ s, ‖f i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.sum_insert has, Finset.sum_insert has]
    have ha : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs : ∀ i ∈ s, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [norm_add_eq_add_of_nonneg ha (Finset.sum_nonneg hs), ih hs]

end ALSum

section OrderDifference

variable {E : Type*} [SeminormedAddCommGroup E] [PartialOrder E] [IsOrderedAddMonoid E]
  [HasALNorm E]

/-- In an ordered seminormed group with an abstract `L`-norm, `0 ≤ x ≤ y` implies
`‖y - x‖ = ‖y‖ - ‖x‖`. -/
theorem norm_sub_eq_sub_of_nonneg_of_le {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖y - x‖ = ‖y‖ - ‖x‖ := by
  have hadd := norm_add_eq_add_of_nonneg hx (sub_nonneg.mpr hxy)
  rw [add_sub_cancel] at hadd
  linarith

/-- In an ordered seminormed group with an abstract `L`-norm, `0 ≤ x ≤ y` implies
`‖x‖ ≤ ‖y‖`. -/
theorem norm_le_norm_of_nonneg_of_le {x y : E} (hx : 0 ≤ x) (hxy : x ≤ y) : ‖x‖ ≤ ‖y‖ := by
  have hsub := norm_sub_eq_sub_of_nonneg_of_le hx hxy
  linarith [norm_nonneg (y - x)]

end OrderDifference

/-! ### 2. Complete Abstract `L`-Spaces Are KB-Spaces -/

section KBInheritance

/-- Every complete ordered normed group with an abstract `L`-norm is a Kantorovich–Banach
(`KB`-) space: every norm-bounded increasing sequence in the positive cone has bounded monotone
real norms, hence is norm-Cauchy via `‖x n - x m‖ = ‖x n‖ - ‖x m‖` (`m ≤ n`), and converges by
completeness. -/
theorem isKBSpace {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [PartialOrder E]
    [IsOrderedAddMonoid E] [HasALNorm E] : IsKBSpace E := by
  refine isKBSpace_of_forall_monotone_norm_bdd fun x hx_mono hx0 hbdd ↦ ?_
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hbdd
  have hnorm_mono : Monotone fun n : ℕ ↦ ‖x n‖ := fun m n hmn ↦
    norm_le_norm_of_nonneg_of_le (hx0 m) (hx_mono hmn)
  have hnorm_bdd : BddAbove (Set.range fun n : ℕ ↦ ‖x n‖) :=
    ⟨C, by rintro _ ⟨n, rfl⟩; exact hC (x n) ⟨n, rfl⟩⟩
  have hnorm_cauchy : CauchySeq fun n : ℕ ↦ ‖x n‖ :=
    (tendsto_atTop_ciSup hnorm_mono hnorm_bdd).cauchySeq
  have hx_cauchy : CauchySeq x := by
    rw [Metric.cauchySeq_iff] at hnorm_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hnorm_cauchy ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hdist : dist (x m) (x n) = dist ‖x m‖ ‖x n‖ := by
      rcases le_total m n with hmn | hnm
      · rw [dist_comm, dist_eq_norm, norm_sub_eq_sub_of_nonneg_of_le (hx0 m) (hx_mono hmn),
          Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hnorm_mono hmn)), neg_sub]
      · rw [dist_eq_norm, norm_sub_eq_sub_of_nonneg_of_le (hx0 n) (hx_mono hnm),
          Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hnorm_mono hnm))]
    exact hdist ▸ hN m hm n hn
  exact CompleteSpace.complete hx_cauchy

/-- Every complete normed lattice-ordered group with a solid norm and an abstract `L`-norm has
order-continuous norm. -/
theorem hasOrderContinuousNorm {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [Lattice E]
    [IsOrderedAddMonoid E] [HasSolidNorm E] [HasALNorm E] : HasOrderContinuousNorm E :=
  have : IsKBSpace E := isKBSpace
  IsKBSpace.hasOrderContinuousNorm

/-- Every complete ordered normed group with order-closed topology and an abstract `L`-norm is
monotonically complete. -/
theorem isMonotonicallyComplete {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    [PartialOrder E] [IsOrderedAddMonoid E] [OrderClosedTopology E] [HasALNorm E] :
    IsMonotonicallyComplete E :=
  have : IsKBSpace E := isKBSpace
  IsKBSpace.isMonotonicallyComplete

end KBInheritance

end HasALNorm

/-! ### 3. Positive Norming Dual Functionals in Normed Riesz Spaces -/

namespace HasSolidNorm

section PositiveNormingFunctional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- **Positive norming functional**: for every nonnegative element `0 ≤ x` of a real normed Riesz
space `E`, there exists a positive continuous linear functional `f : OrderedDual E` with `‖f‖ ≤ 1`
attaining `OrderedDual.ofOrderedDual f x = ‖x‖`. -/
theorem exists_pos_dual_norm_eq {x : E} (hx : 0 ≤ x) :
    ∃ f : OrderedDual E, 0 ≤ f ∧ ‖f‖ ≤ 1 ∧ OrderedDual.ofOrderedDual f x = ‖x‖ := by
  obtain ⟨g, hg_norm, hgx⟩ := exists_dual_vector'' ℝ x
  let φ : OrderedDual E := OrderedDual.toOrderedDual g
  refine ⟨|φ|, abs_nonneg φ, ?_, ?_⟩
  · simpa [φ, norm_abs_eq_norm] using hg_norm
  · refine le_antisymm ?_ ?_
    · calc OrderedDual.ofOrderedDual |φ| x
          ≤ ‖φ‖ * ‖x‖ := OrderedDual.abs_apply_le_norm_mul φ hx
        _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (by simpa [φ] using hg_norm) (norm_nonneg x)
        _ = ‖x‖ := one_mul ‖x‖
    · have hle := OrderedDual.le_iff.mp (le_abs_self φ) x hx
      simpa [φ, hgx] using hle

/-- Unit-norm positive norming functional for any nonzero nonnegative vector `0 ≤ x` (`x ≠ 0`). -/
theorem exists_pos_dual_norm_one_eq {x : E} (hx : 0 ≤ x) (hx0 : x ≠ 0) :
    ∃ f : OrderedDual E, 0 ≤ f ∧ ‖f‖ = 1 ∧ OrderedDual.ofOrderedDual f x = ‖x‖ := by
  obtain ⟨f, hf0, hf1, hfx⟩ := exists_pos_dual_norm_eq hx
  refine ⟨f, hf0, le_antisymm hf1 ?_, hfx⟩
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hle : 1 * ‖x‖ ≤ ‖f‖ * ‖x‖ := by
    calc 1 * ‖x‖ = OrderedDual.ofOrderedDual f x := by rw [one_mul, hfx]
      _ ≤ ‖OrderedDual.ofOrderedDual f x‖ := Real.le_norm_self _
      _ ≤ ‖f‖ * ‖x‖ := (OrderedDual.ofOrderedDual f).le_opNorm x
  exact le_of_mul_le_mul_right hle hxpos

end PositiveNormingFunctional

end HasSolidNorm

/-! ### 4. Concrete Witness on `ℓ¹(ℕ, ℝ)` -/

namespace lp

/-- `ℓ¹(ℕ, ℝ)` is a KB-space (as a complete `AL`-space). -/
theorem isKBSpace_nat_one : IsKBSpace (lp (fun _ : ℕ ↦ ℝ) 1) :=
  HasALNorm.isKBSpace

/-- `ℓ¹(ℕ, ℝ)` has order-continuous norm (as a complete `AL`-space). -/
theorem hasOrderContinuousNorm_nat_one : HasOrderContinuousNorm (lp (fun _ : ℕ ↦ ℝ) 1) :=
  HasALNorm.hasOrderContinuousNorm

/-- `ℓ¹(ℕ, ℝ)` is monotonically complete (as a complete `AL`-space). -/
theorem isMonotonicallyComplete_nat_one : IsMonotonicallyComplete (lp (fun _ : ℕ ↦ ℝ) 1) :=
  HasALNorm.isMonotonicallyComplete

end lp

end
