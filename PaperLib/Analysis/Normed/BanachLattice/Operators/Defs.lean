module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.SolidSeminorm
public import PaperLib.Analysis.Spectral.CollectivelyCompact
public import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic

import TauCeti.Analysis.Normed.Lp.Schur
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic

/-!
# Sequential Space Properties and Individual/Collective Operator Classes on Banach Lattices

This module re-exports `PaperLib.Analysis.Normed.BanachLattice.Operators.SolidSeminorm`
(and transitively `PaperLib.Analysis.Normed.BanachLattice.Operators.OrderContinuousPart`) and
develops:

1. **Sequential Banach space & Banach lattice properties** (`def:blo-defs-space-properties`):
   - `BanachLattice.HasGelfandPhillipsProperty`, `BanachLattice.HasSchurProperty`,
     `BanachLattice.HasDualDisjointWeakStarProperty`, `BanachLattice.HasPositiveSchurProperty`,
     `BanachLattice.HasDualPositiveSchurProperty`, `BanachLattice.HasDualDisjointSchurProperty`,
     `BanachLattice.HasPropertyD`, `BanachLattice.HasPositiveGrothendieckProperty`,
     `BanachLattice.HasDisjointGrothendieckProperty`,
     `BanachLattice.HasWeakStarSeqContinuousLatticeOps`,
     `BanachLattice.HasLimitedOrderIntervals`, `BanachLattice.IsDiscreteElement`,
     `BanachLattice.IsDiscreteBanachLattice`, plus concrete `ℓ¹(α)` Schur bridge and structural
     equivalences.
2. **Individual operator classes** (`def:blo-defs-operator-classes`):
   - `ContinuousLinearMap.IsLimitedOperator`, `ContinuousLinearMap.IsAlmostLimitedOperator`,
     `ContinuousLinearMap.IsPositivelyLimitedOperator`, `ContinuousLinearMap.IsAMCompactOperator`,
     `ContinuousLinearMap.IsSemiCompactOperator`, `ContinuousLinearMap.IsOrderLimitedOperator`,
     `ContinuousLinearMap.IsOrderWeaklyCompactOperator`,
     `ContinuousLinearMap.IsOrderBoundedOperator`, `ContinuousLinearMap.IsRegularOperator`,
     `ContinuousLinearMap.IsLWeaklyCompactOperator`,
     `ContinuousLinearMap.IsMWeaklyCompactOperator`,
     `ContinuousLinearMap.IsAlmostLWeaklyCompactOperator`,
     `ContinuousLinearMap.IsLimitedlyLWeaklyCompactOperator`,
     `ContinuousLinearMap.IsAlmostMWeaklyCompactOperator`,
     `ContinuousLinearMap.IsLimitedlyMWeaklyCompactOperator`,
     `ContinuousLinearMap.IsAlmostDunfordPettisOperator`.
3. **Collective operator-set classes** (`def:blo-defs-collective-classes`):
   - `ContinuousLinearMap.IsCollectivelyLimited` through
     `ContinuousLinearMap.IsCollectivelyAlmostDunfordPettis` and
     `ContinuousLinearMap.IsCollectivelyOrderBounded`, with singleton bridges
     (`isCollectively*_singleton_iff`), monotonicity, union, empty `@[simp]` API, and uniform
     operator-norm boundedness `IsCollectivelyOrderBounded.uniformBounded`.

## Main declarations

- `BanachLattice.HasGelfandPhillipsProperty`, `BanachLattice.HasSchurProperty`,
  `BanachLattice.HasDualDisjointWeakStarProperty`, `BanachLattice.HasPositiveSchurProperty`,
  `BanachLattice.HasDualPositiveSchurProperty`, `BanachLattice.HasDualDisjointSchurProperty`,
  `BanachLattice.HasPropertyD`, `BanachLattice.HasPositiveGrothendieckProperty`,
  `BanachLattice.HasDisjointGrothendieckProperty`,
  `BanachLattice.HasWeakStarSeqContinuousLatticeOps`, `BanachLattice.HasLimitedOrderIntervals`,
  `BanachLattice.IsDiscreteElement`, `BanachLattice.IsDiscreteBanachLattice`
- `ContinuousLinearMap.IsLimitedOperator`, `ContinuousLinearMap.IsAlmostLimitedOperator`,
  `ContinuousLinearMap.IsPositivelyLimitedOperator`, `ContinuousLinearMap.IsAMCompactOperator`,
  `ContinuousLinearMap.IsSemiCompactOperator`, `ContinuousLinearMap.IsOrderLimitedOperator`,
  `ContinuousLinearMap.IsOrderWeaklyCompactOperator`, `ContinuousLinearMap.IsOrderBoundedOperator`,
  `ContinuousLinearMap.IsRegularOperator`, `ContinuousLinearMap.IsLWeaklyCompactOperator`,
  `ContinuousLinearMap.IsMWeaklyCompactOperator`,
  `ContinuousLinearMap.IsAlmostLWeaklyCompactOperator`,
  `ContinuousLinearMap.IsLimitedlyLWeaklyCompactOperator`,
  `ContinuousLinearMap.IsAlmostMWeaklyCompactOperator`,
  `ContinuousLinearMap.IsLimitedlyMWeaklyCompactOperator`,
  `ContinuousLinearMap.IsAlmostDunfordPettisOperator`
- `ContinuousLinearMap.IsCollectivelyLimited`,
  `ContinuousLinearMap.IsCollectivelyAlmostLimited`,
  `ContinuousLinearMap.IsCollectivelyPositivelyLimited`,
  `ContinuousLinearMap.IsCollectivelyAMCompact`,
  `ContinuousLinearMap.IsCollectivelySemiCompact`,
  `ContinuousLinearMap.IsCollectivelyOrderLimited`,
  `ContinuousLinearMap.IsCollectivelyOrderWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyOrderBounded`,
  `ContinuousLinearMap.IsCollectivelyLWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyMWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyAlmostLWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyLimitedlyLWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyAlmostMWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyLimitedlyMWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelyDunfordPettis`,
  `ContinuousLinearMap.IsCollectivelyAlmostDunfordPettis`

## References

* C. D. Aliprantis and O. Burkinshaw, *Positive Operators*, Springer, 2006.
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991.
* P. G. Dodds and D. H. Fremlin, *Compact operators in Banach lattices*, Israel J. Math. (1979).
* L. Drewnowski, *On Banach spaces with the Gelfand-Phillips property*, Math. Z. (1986).
* W. Wnuk, *On the dual positive Schur property in Banach lattices*, Positivity (2012).
* J. X. Chen, Z. L. Chen, and G. X. Ji, *Almost limited sets in Banach lattices*, J. Math. Anal.
  Appl. (2014).
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Sequential Space and Banach Lattice Properties (`def:blo-defs-space-properties`) -/

namespace BanachLattice

section BanachSpaceProperties

/-- A real seminormed space `X` has the *Gelfand–Phillips property* if every limited subset of `X`
is relatively norm-compact (`IsCompact (closure A)`). -/
class HasGelfandPhillipsProperty (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    Prop where
  isCompact_closure_of_isLimitedSet : ∀ ⦃A : Set X⦄, IsLimitedSet A → IsCompact (closure A)

@[simp, grind =]
theorem hasGelfandPhillipsProperty_iff (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasGelfandPhillipsProperty X ↔ ∀ ⦃A : Set X⦄, IsLimitedSet A → IsCompact (closure A) :=
  ⟨fun h ↦ h.isCompact_closure_of_isLimitedSet, fun h ↦ ⟨h⟩⟩

theorem IsLimitedSet.isCompact_closure {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [HasGelfandPhillipsProperty X] {A : Set X} (hA : IsLimitedSet A) : IsCompact (closure A) :=
  HasGelfandPhillipsProperty.isCompact_closure_of_isLimitedSet hA

/-- A real seminormed space `X` has the *Schur property* if every weakly null sequence in `X` is
norm-null. -/
class HasSchurProperty (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] : Prop where
  tendsto_zero_of_tendsto_toWeakSpace : ∀ ⦃x : ℕ → X⦄,
    Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0)

@[simp, grind =]
theorem hasSchurProperty_iff (X : Type*) [SeminormedAddCommGroup X] [NormedSpace ℝ X] :
    HasSchurProperty X ↔ ∀ ⦃x : ℕ → X⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ X (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

/-- Concrete witness: `lp (fun _ : α ↦ ℝ) 1` has the Schur property
(`lp.tendsto_of_tendsto_toWeakSpace_one` from `TauCeti.Analysis.Normed.Lp.Schur`). -/
instance instHasSchurPropertyLpOne (α : Type*) : HasSchurProperty (lp (fun _ : α ↦ ℝ) 1) where
  tendsto_zero_of_tendsto_toWeakSpace _ hx :=
    lp.tendsto_of_tendsto_toWeakSpace_one (y := 0) (by simpa using hx)

end BanachSpaceProperties

section PositiveSchurAndLimitedIntervals

/-- `E` has the *positive Schur property* ($\mathrm{PSP}$) if every weakly null sequence in the
positive cone `E_+` converges to `0` in norm. -/
class HasPositiveSchurProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [LE E] : Prop where
  tendsto_zero_of_nonneg_tendsto_toWeakSpace :
    ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) →
      Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0)

@[simp, grind =]
theorem hasPositiveSchurProperty_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [LE E] : HasPositiveSchurProperty E ↔
      ∀ ⦃x : ℕ → E⦄, (∀ n, 0 ≤ x n) →
        Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) → Tendsto x atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_nonneg_tendsto_toWeakSpace, fun h ↦ ⟨h⟩⟩

instance instHasPositiveSchurPropertyOfSchur {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [LE E] [hS : HasSchurProperty E] : HasPositiveSchurProperty E where
  tendsto_zero_of_nonneg_tendsto_toWeakSpace _ _ hx := hS.tendsto_zero_of_tendsto_toWeakSpace hx

/-- `E` has *limited order intervals* if every order interval `Set.Icc a b ⊆ E` is limited. -/
class HasLimitedOrderIntervals (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] : Prop where
  isLimitedSet_Icc : ∀ a b : E, IsLimitedSet (Set.Icc a b)

@[simp, grind =]
theorem hasLimitedOrderIntervals_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] : HasLimitedOrderIntervals E ↔ ∀ a b : E, IsLimitedSet (Set.Icc a b) :=
  ⟨fun h ↦ h.isLimitedSet_Icc, fun h ↦ ⟨h⟩⟩

/-- `E` has limited order intervals iff every symmetric interval `Set.Icc (-u) u` (`0 ≤ u`) is
limited. -/
theorem hasLimitedOrderIntervals_iff_symm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] :
    HasLimitedOrderIntervals E ↔ ∀ ⦃u : E⦄, 0 ≤ u → IsLimitedSet (Set.Icc (-u) u) := by
  refine ⟨fun h u _ ↦ h.isLimitedSet_Icc (-u) u, fun h ↦ ⟨fun a b ↦ ?_⟩⟩
  let u := |a| ⊔ |b|
  have hu0 : 0 ≤ u := (abs_nonneg a).trans le_sup_left
  refine (h hu0).subset fun x hx ↦ ⟨?_, hx.2.trans ((le_abs_self b).trans le_sup_right)⟩
  exact ((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans hx.1

end PositiveSchurAndLimitedIntervals

section DualPositiveProperties

/-- `E` has the *dual positive Schur property* ($\mathrm{DPSP}$) if every nonnegative weak*-null
sequence in `OrderedDual E` converges to `0` in norm. -/
class HasDualPositiveSchurProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] : Prop where
  tendsto_zero_of_nonneg_isWeakStarNullSeq :
    ∀ ⦃f : ℕ → OrderedDual E⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
      Tendsto f atTop (𝓝 0)

@[simp, grind =]
theorem hasDualPositiveSchurProperty_iff (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] : HasDualPositiveSchurProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        Tendsto f atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_nonneg_isWeakStarNullSeq, fun h ↦ ⟨h⟩⟩

/-- `E` has the *positive Grothendieck property* ($\mathrm{PGP}$) if every nonnegative weak*-null
sequence in `OrderedDual E` is weakly null. -/
class HasPositiveGrothendieckProperty (E : Type*) [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] : Prop where
  isWeakNullSeq_of_nonneg_isWeakStarNullSeq :
    ∀ ⦃f : ℕ → OrderedDual E⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
      OrderedDual.IsWeakNullSeq f

@[simp, grind =]
theorem hasPositiveGrothendieckProperty_iff (E : Type*) [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] : HasPositiveGrothendieckProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakNullSeq f :=
  ⟨fun h ↦ h.isWeakNullSeq_of_nonneg_isWeakStarNullSeq, fun h ↦ ⟨h⟩⟩

end DualPositiveProperties

section DualLatticeProperties

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- `E` has the *dual disjoint weak* property* ($\mathrm{DDw^*P}$, also called the BD property) if
every disjoint norm-bounded sequence in `OrderedDual E` is weak*-null. -/
class HasDualDisjointWeakStarProperty : Prop where
  isWeakStarNullSeq_of_isDisjointSeq_isBounded :
    ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → Bornology.IsBounded (range f) →
      OrderedDual.IsWeakStarNullSeq f

@[simp, grind =]
theorem hasDualDisjointWeakStarProperty_iff :
    HasDualDisjointWeakStarProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → Bornology.IsBounded (range f) →
        OrderedDual.IsWeakStarNullSeq f :=
  ⟨fun h ↦ h.isWeakStarNullSeq_of_isDisjointSeq_isBounded, fun h ↦ ⟨h⟩⟩

/-- `E` has the *dual disjoint Schur property* ($\mathrm{DDSP}$) if every disjoint weak*-null
sequence in `OrderedDual E` converges to `0` in norm. -/
class HasDualDisjointSchurProperty : Prop where
  tendsto_zero_of_isDisjointSeq_isWeakStarNullSeq :
    ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
      Tendsto f atTop (𝓝 0)

@[simp, grind =]
theorem hasDualDisjointSchurProperty_iff :
    HasDualDisjointSchurProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        Tendsto f atTop (𝓝 0) :=
  ⟨fun h ↦ h.tendsto_zero_of_isDisjointSeq_isWeakStarNullSeq, fun h ↦ ⟨h⟩⟩

/-- `E` has the dual disjoint Schur property iff its closed unit ball `Metric.closedBall 0 1` is
almost limited in `E`. -/
theorem hasDualDisjointSchurProperty_iff_isAlmostLimitedSet_closedBall :
    HasDualDisjointSchurProperty E ↔ IsAlmostLimitedSet (Metric.closedBall (0 : E) 1) := by
  rw [hasDualDisjointSchurProperty_iff, isAlmostLimitedSet_iff]
  refine ⟨fun h ↦ ⟨isBounded_closedBall, fun f hd hf ε hε ↦ ?_⟩, fun ⟨_, h⟩ f hd hf ↦ ?_⟩
  · have hnorm : Tendsto (fun n ↦ ‖f n‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (h hd hf)
    filter_upwards [((Metric.tendsto_nhds.mp hnorm) ε hε)] with n hn x hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    exact ((OrderedDual.ofOrderedDual (f n)).le_opNorm x).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hx)).trans
        ((OrderedDual.norm_ofOrderedDual (f n)).trans_le hn.le))
  · rw [tendsto_zero_iff_norm_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [h f hd hf (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), ← OrderedDual.norm_ofOrderedDual]
    refine (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_).trans_lt
      (half_lt_self hε)
    rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
    · obtain rfl : x = 0 := norm_eq_zero.mp hx0
      simp
    · have hxpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx0)
      have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : E) 1 := by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
          inv_mul_cancel₀ hx0]
      have h1 := hn (‖x‖⁻¹ • x) hunit
      rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hxpos),
        inv_mul_le_iff₀ hxpos, mul_comm] at h1
      simpa [Real.norm_eq_abs] using h1

/-- `E` has *property (d)* if for every disjoint weak*-null sequence `f` in `OrderedDual E`, its
modulus sequence `n ↦ |f n|` is also weak*-null. -/
class HasPropertyD : Prop where
  abs_isWeakStarNullSeq :
    ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
      OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|)

@[simp, grind =]
theorem hasPropertyD_iff :
    HasPropertyD E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakStarNullSeq (fun n ↦ |f n|) :=
  ⟨fun h ↦ h.abs_isWeakStarNullSeq, fun h ↦ ⟨h⟩⟩

/-- `E` has the *disjoint Grothendieck property* ($\mathrm{DGP}$) if every disjoint weak*-null
sequence in `OrderedDual E` is weakly null. -/
class HasDisjointGrothendieckProperty : Prop where
  isWeakNullSeq_of_isDisjointSeq_isWeakStarNullSeq :
    ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
      OrderedDual.IsWeakNullSeq f

@[simp, grind =]
theorem hasDisjointGrothendieckProperty_iff :
    HasDisjointGrothendieckProperty E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄, IsDisjointSeq f → OrderedDual.IsWeakStarNullSeq f →
        OrderedDual.IsWeakNullSeq f :=
  ⟨fun h ↦ h.isWeakNullSeq_of_isDisjointSeq_isWeakStarNullSeq, fun h ↦ ⟨h⟩⟩

/-- The dual `OrderedDual E` has *weak*-sequentially continuous lattice operations* if weak*
convergence `f n →[w*] g` implies `|f n| →[w*] |g|`. -/
class HasWeakStarSeqContinuousLatticeOps : Prop where
  abs_isWeakStarTendsto :
    ∀ ⦃f : ℕ → OrderedDual E⦄ ⦃g : OrderedDual E⦄, OrderedDual.IsWeakStarTendsto f g →
      OrderedDual.IsWeakStarTendsto (fun n ↦ |f n|) |g|

@[simp, grind =]
theorem hasWeakStarSeqContinuousLatticeOps_iff :
    HasWeakStarSeqContinuousLatticeOps E ↔
      ∀ ⦃f : ℕ → OrderedDual E⦄ ⦃g : OrderedDual E⦄, OrderedDual.IsWeakStarTendsto f g →
        OrderedDual.IsWeakStarTendsto (fun n ↦ |f n|) |g| :=
  ⟨fun h ↦ h.abs_isWeakStarTendsto, fun h ↦ ⟨h⟩⟩

/-- Weak*-sequentially continuous dual lattice operations imply `HasPropertyD E`. -/
instance instHasPropertyDOfWeakStarSeqContinuousLatticeOps
    [hW : HasWeakStarSeqContinuousLatticeOps E] : HasPropertyD E where
  abs_isWeakStarNullSeq _ _ hf := by
    have h := hW.abs_isWeakStarTendsto (OrderedDual.isWeakStarTendsto_zero_iff.mpr hf)
    rwa [abs_zero, OrderedDual.isWeakStarTendsto_zero_iff] at h

variable {E}

/-- Weak*-sequential continuity of modulus implies weak*-sequential continuity of `⁺` on
`OrderedDual E`. -/
theorem HasWeakStarSeqContinuousLatticeOps.posPart_isWeakStarTendsto
    [hW : HasWeakStarSeqContinuousLatticeOps E]
    {f : ℕ → OrderedDual E} {g : OrderedDual E} (hf : OrderedDual.IsWeakStarTendsto f g) :
    OrderedDual.IsWeakStarTendsto (fun n ↦ (f n)⁺) g⁺ := fun x ↦ by
  have habs := hW.abs_isWeakStarTendsto hf x
  have hfx := hf x
  have hid (h : OrderedDual E) : h⁺ = (2 : ℝ)⁻¹ • (|h| + h) := by
    have h2 : (2 : ℝ) • h⁺ = |h| + h := by
      have ha := (posPart_add_negPart h).symm
      have hs := (posPart_sub_negPart h).symm
      rw [two_smul]
      calc h⁺ + h⁺ = (h⁺ + h⁻) + (h⁺ - h⁻) := by abel
        _ = |h| + h := by rw [← ha, ← hs]
    rw [← h2, inv_smul_smul₀ two_ne_zero]
  simp only [hid, map_smul, map_add, smul_apply, add_apply, smul_eq_mul]
  exact (habs.add hfx).const_mul (2 : ℝ)⁻¹

end DualLatticeProperties

section DiscreteLattice

/-- An element `a ∈ E` is *discrete* (or an *atom*) if `0 < a` and
`Set.Icc 0 a = (· • a) '' Set.Icc (0 : ℝ) 1`. -/
@[expose] def IsDiscreteElement {E : Type*} [Zero E] [Preorder E] [SMul ℝ E] (a : E) : Prop :=
  0 < a ∧ ∀ ⦃x : E⦄, x ∈ Set.Icc 0 a → ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • a

theorem isDiscreteElement_def {E : Type*} [Zero E] [Preorder E] [SMul ℝ E] (a : E) :
    IsDiscreteElement a ↔
      0 < a ∧ ∀ ⦃x : E⦄, x ∈ Set.Icc 0 a → ∃ t ∈ Set.Icc (0 : ℝ) 1, x = t • a := Iff.rfl

@[grind =]
theorem isDiscreteElement_iff_Icc_eq {E : Type*} [AddCommGroup E] [PartialOrder E]
    [IsOrderedAddMonoid E] [Module ℝ E] [PosSMulMono ℝ E] {a : E} :
    IsDiscreteElement a ↔ 0 < a ∧ Set.Icc 0 a = (fun t : ℝ ↦ t • a) '' Set.Icc 0 1 := by
  refine and_congr_right fun ha ↦ ⟨fun h ↦ Subset.antisymm (fun x hx ↦ ?_) ?_, fun h x hx ↦ ?_⟩
  · obtain ⟨t, ht, rfl⟩ := h hx; exact ⟨t, ht, rfl⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨smul_nonneg ht.1 ha.le,
      (smul_le_smul_of_nonneg_right ht.2 ha.le).trans_eq (one_smul _ _)⟩
  · obtain ⟨t, ht, rfl⟩ := h ▸ hx; exact ⟨t, ht, rfl⟩

/-- A Banach lattice `E` is *discrete* (or *atomic*) if every `u > 0` dominates a discrete element
`0 < a ≤ u`. -/
class IsDiscreteBanachLattice (E : Type*) [Zero E] [Preorder E] [SMul ℝ E] : Prop where
  exists_isDiscreteElement_le : ∀ ⦃u : E⦄, 0 < u → ∃ a : E, IsDiscreteElement a ∧ a ≤ u

@[simp, grind =]
theorem isDiscreteBanachLattice_iff (E : Type*) [Zero E] [Preorder E] [SMul ℝ E] :
    IsDiscreteBanachLattice E ↔ ∀ ⦃u : E⦄, 0 < u → ∃ a : E, IsDiscreteElement a ∧ a ≤ u :=
  ⟨fun h ↦ h.exists_isDiscreteElement_le, fun h ↦ ⟨h⟩⟩

end DiscreteLattice

end BanachLattice

/-! ### 2. Individual Operator Classes (`def:blo-defs-operator-classes`) -/

namespace ContinuousLinearMap

open BanachLattice

section BanachToBanach

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `T : X →L[ℝ] Y` is a *limited operator* if `T '' Metric.closedBall 0 1` is limited in `Y`. -/
@[expose] def IsLimitedOperator (T : X →L[ℝ] Y) : Prop :=
  IsLimitedSet ((T : X → Y) '' Metric.closedBall 0 1)

theorem isLimitedOperator_def (T : X →L[ℝ] Y) :
    T.IsLimitedOperator ↔ IsLimitedSet ((T : X → Y) '' Metric.closedBall 0 1) := Iff.rfl

@[grind =]
theorem isLimitedOperator_iff {T : X →L[ℝ] Y} :
    T.IsLimitedOperator ↔ IsLimitedSet ((T : X → Y) '' Metric.closedBall 0 1) := Iff.rfl

@[simp]
theorem isLimitedOperator_zero : (0 : X →L[ℝ] Y).IsLimitedOperator :=
  (isLimitedSet_singleton (0 : Y)).subset (by rintro _ ⟨_, _, rfl⟩; simp)

end BanachToBanach

section PositivelyLimited

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- `T : X →L[ℝ] F` is *positively limited* if `‖T' (f_n)‖ → 0` for every nonnegative weak*-null
sequence `f_n` in `OrderedDual F`. -/
@[expose] def IsPositivelyLimitedOperator (T : X →L[ℝ] F) : Prop :=
  ∀ f : ℕ → OrderedDual F, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
    Tendsto (fun n ↦ ‖(OrderedDual.ofOrderedDual (f n)).comp T‖) atTop (𝓝 0)

@[grind =]
theorem isPositivelyLimitedOperator_iff {T : X →L[ℝ] F} :
    T.IsPositivelyLimitedOperator ↔
      ∀ f : ℕ → OrderedDual F, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        Tendsto (fun n ↦ ‖(OrderedDual.ofOrderedDual (f n)).comp T‖) atTop (𝓝 0) := Iff.rfl

@[simp] theorem isPositivelyLimitedOperator_zero : (0 : X →L[ℝ] F).IsPositivelyLimitedOperator :=
  fun _ _ _ ↦ by simp

end PositivelyLimited

section BanachToLatticeBasic

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- `T : X →L[ℝ] F` is *semi-compact* if `T '' Metric.closedBall 0 1` is almost order bounded in
`F`. -/
@[expose] def IsSemiCompactOperator (T : X →L[ℝ] F) : Prop :=
  IsAlmostOrderBoundedSet ((T : X → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isSemiCompactOperator_iff {T : X →L[ℝ] F} :
    T.IsSemiCompactOperator ↔ IsAlmostOrderBoundedSet ((T : X → F) '' Metric.closedBall 0 1) :=
  Iff.rfl

@[simp] theorem isSemiCompactOperator_zero [IsOrderedAddMonoid F] :
    (0 : X →L[ℝ] F).IsSemiCompactOperator :=
  (isAlmostOrderBoundedSet_Icc (0 : F) 0).subset (by rintro _ ⟨_, _, rfl⟩; simp)

/-- `T : X →L[ℝ] F` is *L-weakly compact* (`T ∈ Lwc(X, F)`) if `T '' Metric.closedBall 0 1` is an
L-weakly compact subset of `F`. -/
@[expose] def IsLWeaklyCompactOperator (T : X →L[ℝ] F) : Prop :=
  IsLWeaklyCompactSet ((T : X → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isLWeaklyCompactOperator_iff {T : X →L[ℝ] F} :
    T.IsLWeaklyCompactOperator ↔ IsLWeaklyCompactSet ((T : X → F) '' Metric.closedBall 0 1) :=
  Iff.rfl

@[simp] theorem isLWeaklyCompactOperator_zero [IsOrderedAddMonoid F] [HasSolidNorm F] :
    (0 : X →L[ℝ] F).IsLWeaklyCompactOperator := by
  rw [isLWeaklyCompactOperator_iff]
  refine ⟨(isBounded_singleton (x := (0 : F))).subset (by rintro _ ⟨_, _, rfl⟩; simp),
    fun d hd _ ↦ tendsto_const_nhds.congr' (Eventually.of_forall fun n ↦ ?_)⟩
  obtain ⟨_, ⟨_, _, rfl⟩, hdy⟩ := hd n
  have h0 : d n = 0 := by
    have : |d n| = 0 := le_antisymm (by simpa using hdy) (abs_nonneg _)
    exact norm_eq_zero.mp ((norm_abs_eq_norm (d n)).symm.trans (by simp [this]))
  simp [h0]

/-- `T : X →L[ℝ] F` is *almost L-weakly compact* (`T ∈ aLwc(X, F)`) if `T '' W` is L-weakly compact
in `F` for every relatively weakly compact subset `W ⊆ X`. -/
@[expose] def IsAlmostLWeaklyCompactOperator (T : X →L[ℝ] F) : Prop :=
  ∀ ⦃W : Set X⦄, IsCompact (closure (toWeakSpace ℝ X '' W)) → IsLWeaklyCompactSet ((T : X → F) '' W)

@[grind =]
theorem isAlmostLWeaklyCompactOperator_iff {T : X →L[ℝ] F} :
    T.IsAlmostLWeaklyCompactOperator ↔
      ∀ ⦃W : Set X⦄, IsCompact (closure (toWeakSpace ℝ X '' W)) →
        IsLWeaklyCompactSet ((T : X → F) '' W) := Iff.rfl

/-- `T : X →L[ℝ] F` is *limitedly L-weakly compact* (`T ∈ l-Lwc(X, F)`) if `T '' A` is L-weakly
compact in `F` for every limited subset `A ⊆ X`. -/
@[expose] def IsLimitedlyLWeaklyCompactOperator (T : X →L[ℝ] F) : Prop :=
  ∀ ⦃A : Set X⦄, IsLimitedSet A → IsLWeaklyCompactSet ((T : X → F) '' A)

@[grind =]
theorem isLimitedlyLWeaklyCompactOperator_iff {T : X →L[ℝ] F} :
    T.IsLimitedlyLWeaklyCompactOperator ↔
      ∀ ⦃A : Set X⦄, IsLimitedSet A → IsLWeaklyCompactSet ((T : X → F) '' A) := Iff.rfl

end BanachToLatticeBasic

section BanachToLatticeOrdered

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F]

theorem IsLWeaklyCompactOperator.isLimitedlyLWeaklyCompactOperator {T : X →L[ℝ] F}
    (hT : T.IsLWeaklyCompactOperator) : T.IsLimitedlyLWeaklyCompactOperator := by
  intro A hA
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA.isBounded
  let R : ℝ := max C 1
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hsub : (T : X → F) '' A ⊆ (R • ·) '' ((T : X → F) '' Metric.closedBall 0 1) := by
    rintro _ ⟨x, hxA, rfl⟩
    refine ⟨T (R⁻¹ • x), ⟨R⁻¹ • x, ?_, rfl⟩, by simp [smul_smul, mul_inv_cancel₀ hR.ne']⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      inv_mul_le_iff₀ hR, mul_one]
    exact (hC x hxA).trans (le_max_left C 1)
  refine IsLWeaklyCompactSet.subset ?_ hsub
  have hbdd_smul : Bornology.IsBounded ((R • ·) '' ((T : X → F) '' Metric.closedBall 0 1)) := by
    obtain ⟨B, hB⟩ := isBounded_iff_forall_norm_le.mp
      (T.lipschitzWith.isBounded_image isBounded_closedBall)
    refine isBounded_iff_forall_norm_le.mpr ⟨R * max B 0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hR]
    exact mul_le_mul_of_nonneg_left ((hB y hy).trans (le_max_left B 0)) hR.le
  refine ⟨hbdd_smul, fun d hd hdisj ↦ ?_⟩
  let d' : ℕ → F := fun n ↦ R⁻¹ • d n
  have hd'_mem (n : ℕ) : d' n ∈ solidHull ((T : X → F) '' Metric.closedBall 0 1) := by
    obtain ⟨_, ⟨z, hz, rfl⟩, hdz⟩ := hd n
    refine ⟨z, hz, ?_⟩
    dsimp [d']; rw [abs_smul_real, abs_of_pos (inv_pos.mpr hR)]
    have hle := smul_le_smul_of_nonneg_left hdz (inv_nonneg.mpr hR.le)
    rwa [abs_smul_real, abs_of_pos hR, inv_smul_smul₀ hR.ne'] at hle
  have hd'_disj : IsDisjointSeq d' := fun m n hmn ↦ by
    dsimp [d']; rw [abs_smul_real, abs_smul_real, abs_of_pos (inv_pos.mpr hR)]
    have hmap := ((OrderIso.smulRight (β := F) (inv_pos.mpr hR)).map_inf |d m| |d n|).symm
    simpa only [OrderIso.smulRight_apply, hdisj hmn, smul_zero] using hmap
  have hlim := hT.2 d' hd'_mem hd'_disj
  have heq (n : ℕ) : ‖d n‖ = R * ‖d' n‖ := by
    dsimp [d']; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR),
      mul_inv_cancel_left₀ hR.ne']
  simpa [heq] using hlim.const_mul R

variable [HasSolidNorm F]

/-- `T : X →L[ℝ] F` is *almost limited* if `T '' Metric.closedBall 0 1` is almost limited in `F`. -/
@[expose] def IsAlmostLimitedOperator (T : X →L[ℝ] F) : Prop :=
  IsAlmostLimitedSet ((T : X → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isAlmostLimitedOperator_iff {T : X →L[ℝ] F} :
    T.IsAlmostLimitedOperator ↔ IsAlmostLimitedSet ((T : X → F) '' Metric.closedBall 0 1) :=
  Iff.rfl

theorem IsLimitedOperator.isAlmostLimitedOperator {T : X →L[ℝ] F} (hT : T.IsLimitedOperator) :
    T.IsAlmostLimitedOperator := hT.isAlmostLimitedSet

@[simp] theorem isAlmostLimitedOperator_zero : (0 : X →L[ℝ] F).IsAlmostLimitedOperator :=
  isLimitedOperator_zero.isAlmostLimitedOperator

end BanachToLatticeOrdered

section PreorderToBanach

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `T : E →L[ℝ] Y` is *AM-compact* if `T '' Set.Icc a b` is relatively norm-compact in `Y` for all
`a b : E`. -/
@[expose] def IsAMCompactOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ a b : E, IsCompact (closure ((T : E → Y) '' Set.Icc a b))

@[grind =]
theorem isAMCompactOperator_iff {T : E →L[ℝ] Y} :
    T.IsAMCompactOperator ↔ ∀ a b : E, IsCompact (closure ((T : E → Y) '' Set.Icc a b)) := Iff.rfl

/-- `T : E →L[ℝ] Y` is *order-limited* if `T '' Set.Icc a b` is limited in `Y` for all `a b : E`. -/
@[expose] def IsOrderLimitedOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ a b : E, IsLimitedSet ((T : E → Y) '' Set.Icc a b)

@[grind =]
theorem isOrderLimitedOperator_iff {T : E →L[ℝ] Y} :
    T.IsOrderLimitedOperator ↔ ∀ a b : E, IsLimitedSet ((T : E → Y) '' Set.Icc a b) := Iff.rfl

/-- `T : E →L[ℝ] Y` is *order-weakly compact* (`T ∈ owc(E, Y)`) if `T '' Set.Icc a b` is relatively
weakly compact in `Y` for all `a b : E`. -/
@[expose] def IsOrderWeaklyCompactOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ a b : E, IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' Set.Icc a b)))

@[grind =]
theorem isOrderWeaklyCompactOperator_iff {T : E →L[ℝ] Y} :
    T.IsOrderWeaklyCompactOperator ↔
      ∀ a b : E, IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' Set.Icc a b))) := Iff.rfl

end PreorderToBanach

section LatticeToBanachSymm

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Symmetric-interval characterization of `IsAMCompactOperator`. -/
theorem isAMCompactOperator_iff_symm {T : E →L[ℝ] Y} :
    T.IsAMCompactOperator ↔
      ∀ ⦃u : E⦄, 0 ≤ u → IsCompact (closure ((T : E → Y) '' Set.Icc (-u) u)) := by
  refine ⟨fun h u _ ↦ h (-u) u, fun h a b ↦ ?_⟩
  let u := |a| ⊔ |b|
  have hu0 : 0 ≤ u := (abs_nonneg a).trans le_sup_left
  have hsub : Set.Icc a b ⊆ Set.Icc (-u) u := fun x hx ↦
    ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans hx.1,
      hx.2.trans ((le_abs_self b).trans le_sup_right)⟩
  exact (h hu0).of_isClosed_subset isClosed_closure (closure_mono (image_mono hsub))

theorem isOrderLimitedOperator_iff_symm {T : E →L[ℝ] Y} :
    T.IsOrderLimitedOperator ↔ ∀ ⦃u : E⦄, 0 ≤ u → IsLimitedSet ((T : E → Y) '' Set.Icc (-u) u) := by
  refine ⟨fun h u _ ↦ h (-u) u, fun h a b ↦ ?_⟩
  let u := |a| ⊔ |b|
  have hu0 : 0 ≤ u := (abs_nonneg a).trans le_sup_left
  refine (h hu0).subset (image_mono fun x hx ↦
    ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans hx.1,
      hx.2.trans ((le_abs_self b).trans le_sup_right)⟩)

theorem isOrderWeaklyCompactOperator_iff_symm {T : E →L[ℝ] Y} :
    T.IsOrderWeaklyCompactOperator ↔
      ∀ ⦃u : E⦄, 0 ≤ u →
        IsCompact (closure (toWeakSpace ℝ Y '' ((T : E → Y) '' Set.Icc (-u) u))) := by
  refine ⟨fun h u _ ↦ h (-u) u, fun h a b ↦ ?_⟩
  let u := |a| ⊔ |b|
  have hu0 : 0 ≤ u := (abs_nonneg a).trans le_sup_left
  exact (h hu0).of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (image_mono fun x hx ↦
      ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans hx.1,
        hx.2.trans ((le_abs_self b).trans le_sup_right)⟩)))

end LatticeToBanachSymm

section DisjointDomainOperators

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `T : E →L[ℝ] Y` is *M-weakly compact* (`T ∈ Mwc(E, Y)`) if `‖T (x n)‖ → 0` for every disjoint
norm-bounded sequence `x` in `E`. -/
@[expose] def IsMWeaklyCompactOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
    Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0)

@[grind =]
theorem isMWeaklyCompactOperator_iff {T : E →L[ℝ] Y} :
    T.IsMWeaklyCompactOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
        Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := Iff.rfl

@[simp] theorem isMWeaklyCompactOperator_zero : (0 : E →L[ℝ] Y).IsMWeaklyCompactOperator :=
  fun _ _ _ ↦ by simp

/-- `T : E →L[ℝ] Y` is *almost M-weakly compact* (`T ∈ aMwc(E, Y)`) if `g_n (T x_n) → 0` for every
disjoint norm-bounded sequence `x_n` in `E` and every weakly convergent sequence `g_n` in
`StrongDual ℝ Y`. -/
@[expose] def IsAlmostMWeaklyCompactOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
    ∀ ⦃g : ℕ → StrongDual ℝ Y⦄ ⦃g₀ : StrongDual ℝ Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) g₀)) →
        Tendsto (fun n ↦ g n (T (x n))) atTop (𝓝 0)

@[grind =]
theorem isAlmostMWeaklyCompactOperator_iff {T : E →L[ℝ] Y} :
    T.IsAlmostMWeaklyCompactOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
        ∀ ⦃g : ℕ → StrongDual ℝ Y⦄ ⦃g₀ : StrongDual ℝ Y⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n)) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) g₀)) →
            Tendsto (fun n ↦ g n (T (x n))) atTop (𝓝 0) := Iff.rfl

/-- `T : E →L[ℝ] Y` is *limitedly M-weakly compact* (`T ∈ l-Mwc(E, Y)`) if `(T (x n))` is weakly
null in `Y` for every disjoint norm-bounded sequence `x` in `E`. -/
@[expose] def IsLimitedlyMWeaklyCompactOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
    Tendsto (fun n ↦ toWeakSpace ℝ Y (T (x n))) atTop (𝓝 0)

@[grind =]
theorem isLimitedlyMWeaklyCompactOperator_iff {T : E →L[ℝ] Y} :
    T.IsLimitedlyMWeaklyCompactOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
        Tendsto (fun n ↦ toWeakSpace ℝ Y (T (x n))) atTop (𝓝 0) := Iff.rfl

theorem IsAlmostMWeaklyCompactOperator.isLimitedlyMWeaklyCompactOperator {T : E →L[ℝ] Y}
    (hT : T.IsAlmostMWeaklyCompactOperator) : T.IsLimitedlyMWeaklyCompactOperator := by
  intro x hx hbdd
  have h0 : (0 : WeakSpace ℝ Y) = toWeakSpace ℝ Y 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro g
  simpa using hT hx hbdd (g := fun _ ↦ g) (g₀ := g) tendsto_const_nhds

theorem IsMWeaklyCompactOperator.isAlmostMWeaklyCompactOperator [CompleteSpace Y] {T : E →L[ℝ] Y}
    (hT : T.IsMWeaklyCompactOperator) : T.IsAlmostMWeaklyCompactOperator := by
  intro x hx hbdd g g₀ hg
  have hg_ws : OrderedDual.IsWeakStarNullSeq
      (fun n ↦ OrderedDual.toOrderedDual (g n - g₀)) :=
    (OrderedDual.isWeakNullSeq_iff_ofOrderedDual.mpr <| by
      have hsub := hg.sub (tendsto_const_nhds (x := toWeakSpace ℝ (StrongDual ℝ Y) g₀))
      simpa [sub_self] using hsub).isWeakStarNullSeq
  obtain ⟨M, _, hM⟩ := hg_ws.exists_norm_le
  refine squeeze_zero_norm (fun n ↦ ?_)
    (by simpa using (hT hx hbdd).const_mul (M + ‖g₀‖))
  rw [Real.norm_eq_abs]
  have hgn : ‖g n‖ ≤ M + ‖g₀‖ := by
    have hdiff : ‖g n - g₀‖ ≤ M := (OrderedDual.norm_toOrderedDual (g n - g₀)).symm.trans_le (hM n)
    calc ‖g n‖ = ‖(g n - g₀) + g₀‖ := by simp
      _ ≤ ‖g n - g₀‖ + ‖g₀‖ := norm_add_le _ _
      _ ≤ M + ‖g₀‖ := add_le_add_left hdiff _
  exact ((g n).le_opNorm (T (x n))).trans (mul_le_mul_of_nonneg_right hgn (norm_nonneg _))

/-- `T : E →L[ℝ] Y` is *almost Dunford–Pettis* if `‖T (x n)‖ → 0` for every disjoint weakly null
sequence `x` in `E`. -/
@[expose] def IsAlmostDunfordPettisOperator (T : E →L[ℝ] Y) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
    Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0)

@[grind =]
theorem isAlmostDunfordPettisOperator_iff {T : E →L[ℝ] Y} :
    T.IsAlmostDunfordPettisOperator ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        Tendsto (fun n ↦ ‖T (x n)‖) atTop (𝓝 0) := Iff.rfl

theorem IsDunfordPettis.isAlmostDunfordPettisOperator {T : E →L[ℝ] Y} (hT : T.IsDunfordPettis) :
    T.IsAlmostDunfordPettisOperator := fun _ _ hx ↦
  tendsto_zero_iff_norm_tendsto_zero.mp (isDunfordPettis_iff_tendsto_zero.mp hT hx)

@[simp] theorem isAlmostDunfordPettisOperator_zero :
    (0 : E →L[ℝ] Y).IsAlmostDunfordPettisOperator := fun _ _ _ ↦ by simp

end DisjointDomainOperators

section OrderBoundedAndRegular

/-- `T : E →L[ℝ] F` is *order-bounded* if `T '' Set.Icc a b` is order-bounded (`BddBelow` and
`BddAbove`) in `F` for all `a b : E`. -/
@[expose]
def IsOrderBoundedOperator {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
    [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] (T : E →L[ℝ] F) : Prop :=
  ∀ a b : E, BddBelow ((T : E → F) '' Set.Icc a b) ∧ BddAbove ((T : E → F) '' Set.Icc a b)

@[grind =]
theorem isOrderBoundedOperator_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] {T : E →L[ℝ] F} :
    T.IsOrderBoundedOperator ↔
      ∀ a b : E, BddBelow ((T : E → F) '' Set.Icc a b) ∧ BddAbove ((T : E → F) '' Set.Icc a b) :=
  Iff.rfl

/-- Symmetric-interval characterization of `IsOrderBoundedOperator`. -/
theorem isOrderBoundedOperator_iff_symm {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    [Lattice F] [IsOrderedAddMonoid F] {T : E →L[ℝ] F} :
    T.IsOrderBoundedOperator ↔
      ∀ ⦃u : E⦄, 0 ≤ u → ∃ v : F, 0 ≤ v ∧ (T : E → F) '' Set.Icc (-u) u ⊆ Set.Icc (-v) v := by
  constructor
  · intro h u _
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := h (-u) u
    let v := |c| ⊔ |d|
    refine ⟨v, (abs_nonneg c).trans le_sup_left, ?_⟩
    rintro y ⟨x, hx, rfl⟩
    have hy_mem : T x ∈ (T : E → F) '' Set.Icc (-u) u := ⟨x, hx, rfl⟩
    exact ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs c))).trans (hc hy_mem),
      (hd hy_mem).trans ((le_abs_self d).trans le_sup_right)⟩
  · intro h a b
    let u := |a| ⊔ |b|
    obtain ⟨v, _, hv⟩ := h ((abs_nonneg a).trans le_sup_left : 0 ≤ u)
    have hsub : (T : E → F) '' Set.Icc a b ⊆ Set.Icc (-v) v :=
      (image_mono (s := Set.Icc a b) (t := Set.Icc (-u) u) fun x hx ↦
        ⟨((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs a))).trans hx.1,
          hx.2.trans ((le_abs_self b).trans le_sup_right)⟩).trans hv
    exact ⟨⟨-v, fun _ hy ↦ (hsub hy).1⟩, ⟨v, fun _ hy ↦ (hsub hy).2⟩⟩

section RegularOperators
variable {E F G : Type*}
  [TopologicalSpace E] [AddCommGroup E] [Preorder E] [Module ℝ E]
  [TopologicalSpace F] [AddCommGroup F] [Preorder F] [IsTopologicalAddGroup F] [Module ℝ F]
  [TopologicalSpace G] [AddCommGroup G] [Preorder G] [Module ℝ G]

/-- `T : E →L[ℝ] F` is *regular* if `T = T₁ - T₂` for two positive continuous linear maps
`T₁ T₂ : E →L[ℝ] F` (`∀ x ≥ 0, 0 ≤ Tᵢ x`). -/
@[expose] def IsRegularOperator (T : E →L[ℝ] F) : Prop :=
  ∃ T₁ T₂ : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧
    T = T₁ - T₂

@[grind =]
theorem isRegularOperator_iff {T : E →L[ℝ] F} :
    T.IsRegularOperator ↔
      ∃ T₁ T₂ : E →L[ℝ] F, (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₁ x) ∧ (∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T₂ x) ∧
        T = T₁ - T₂ := Iff.rfl

/-- Every positive continuous linear operator is regular (`T = T - 0`). -/
theorem IsRegularOperator.of_nonneg {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) :
    T.IsRegularOperator := ⟨T, 0, hT, fun _ _ ↦ le_rfl, (sub_zero T).symm⟩

@[simp]
theorem isRegularOperator_zero : (0 : E →L[ℝ] F).IsRegularOperator :=
  .of_nonneg fun _ _ ↦ le_rfl

/-- The identity continuous linear operator is regular. -/
theorem isRegularOperator_id [IsTopologicalAddGroup E] :
    (ContinuousLinearMap.id ℝ E).IsRegularOperator := .of_nonneg fun _ hx ↦ hx

/-- Negation preserves `ContinuousLinearMap.IsRegularOperator`. -/
theorem IsRegularOperator.neg {T : E →L[ℝ] F} (hT : T.IsRegularOperator) :
    (-T).IsRegularOperator := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ := hT; exact ⟨T₂, T₁, h₂, h₁, neg_sub T₁ T₂⟩

/-- Addition preserves `ContinuousLinearMap.IsRegularOperator`. -/
theorem IsRegularOperator.add [IsOrderedAddMonoid F] {S T : E →L[ℝ] F}
    (hS : S.IsRegularOperator) (hT : T.IsRegularOperator) : (S + T).IsRegularOperator := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hS; obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := hT
  exact ⟨S₁ + T₁, S₂ + T₂, fun _ hx ↦ add_nonneg (hS₁ hx) (hT₁ hx),
    fun _ hx ↦ add_nonneg (hS₂ hx) (hT₂ hx), by abel⟩

/-- Subtraction preserves `ContinuousLinearMap.IsRegularOperator`. -/
theorem IsRegularOperator.sub [IsOrderedAddMonoid F] {S T : E →L[ℝ] F}
    (hS : S.IsRegularOperator) (hT : T.IsRegularOperator) : (S - T).IsRegularOperator :=
  sub_eq_add_neg S T ▸ hS.add hT.neg

/-- Natural-number scalar multiplication preserves `ContinuousLinearMap.IsRegularOperator`. -/
theorem IsRegularOperator.nsmul [IsOrderedAddMonoid F] (n : ℕ) {T : E →L[ℝ] F}
    (hT : T.IsRegularOperator) : (n • T).IsRegularOperator := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ := hT
  exact ⟨n • T₁, n • T₂, fun _ hx ↦ nsmul_nonneg (h₁ hx) n,
    fun _ hx ↦ nsmul_nonneg (h₂ hx) n, smul_sub n T₁ T₂⟩

/-- Integer scalar multiplication preserves `ContinuousLinearMap.IsRegularOperator`. -/
theorem IsRegularOperator.zsmul [IsOrderedAddMonoid F] (z : ℤ) {T : E →L[ℝ] F}
    (hT : T.IsRegularOperator) : (z • T).IsRegularOperator := by
  rcases le_or_gt 0 z with hz | hz
  · lift z to ℕ using hz; simpa only [natCast_zsmul] using hT.nsmul z
  · lift -z to ℕ using (Int.neg_pos_of_neg hz).le with m hm
    rw [show z = -(m : ℤ) by omega, neg_zsmul, natCast_zsmul]; exact (hT.nsmul m).neg

/-- Real scalar multiplication preserves `ContinuousLinearMap.IsRegularOperator`. -/
theorem IsRegularOperator.smul [ContinuousConstSMul ℝ F] [PosSMulMono ℝ F]
    (c : ℝ) {T : E →L[ℝ] F} (hT : T.IsRegularOperator) : (c • T).IsRegularOperator := by
  obtain ⟨T₁, T₂, h₁, h₂, rfl⟩ := hT
  rcases le_total 0 c with hc | hc
  · exact ⟨c • T₁, c • T₂, fun _ hx ↦ smul_nonneg hc (h₁ hx),
      fun _ hx ↦ smul_nonneg hc (h₂ hx), smul_sub c T₁ T₂⟩
  · have hnc : 0 ≤ -c := neg_nonneg.mpr hc
    refine ⟨(-c) • T₂, (-c) • T₁, fun _ hx ↦ smul_nonneg hnc (h₂ hx),
      fun _ hx ↦ smul_nonneg hnc (h₁ hx), ?_⟩
    rw [smul_sub, neg_smul, neg_smul, sub_neg_eq_add, sub_eq_add_neg, add_comm]

/-- Composition of regular continuous linear operators is regular. -/
theorem IsRegularOperator.comp [IsTopologicalAddGroup E] [IsOrderedAddMonoid F]
    {S : E →L[ℝ] F} {T : G →L[ℝ] E} (hS : S.IsRegularOperator) (hT : T.IsRegularOperator) :
    (S.comp T).IsRegularOperator := by
  obtain ⟨S₁, S₂, hS₁, hS₂, rfl⟩ := hS; obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := hT
  refine ⟨S₁.comp T₁ + S₂.comp T₂, S₁.comp T₂ + S₂.comp T₁,
    fun _ hx ↦ add_nonneg (hS₁ (hT₁ hx)) (hS₂ (hT₂ hx)),
    fun _ hx ↦ add_nonneg (hS₁ (hT₂ hx)) (hS₂ (hT₁ hx)), ?_⟩
  ext x; simp only [comp_apply, sub_apply, add_apply, map_sub]; abel
end RegularOperators

/-- Every regular operator between Banach lattices is order-bounded. -/
theorem IsRegularOperator.isOrderBoundedOperator {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [SeminormedAddCommGroup F]
    [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] {T : E →L[ℝ] F}
    (hT : T.IsRegularOperator) : T.IsOrderBoundedOperator := by
  obtain ⟨T₁, T₂, hT₁, hT₂, rfl⟩ := hT
  refine isOrderBoundedOperator_iff_symm.mpr fun u hu ↦ ⟨T₁ u + T₂ u,
    add_nonneg (hT₁ hu) (hT₂ hu), ?_⟩
  rintro _ ⟨x, ⟨hxu₁, hxu₂⟩, rfl⟩
  have h1 : -T₁ u ≤ T₁ x := by
    have := hT₁ (sub_nonneg.mpr hxu₁)
    rw [map_sub, map_neg, sub_neg_eq_add] at this
    exact neg_le_iff_add_nonneg.mpr this
  have h2 : T₁ x ≤ T₁ u := by
    have := hT₁ (sub_nonneg.mpr hxu₂)
    rwa [map_sub, sub_nonneg] at this
  have h3 : -T₂ u ≤ T₂ x := by
    have := hT₂ (sub_nonneg.mpr hxu₁)
    rw [map_sub, map_neg, sub_neg_eq_add] at this
    exact neg_le_iff_add_nonneg.mpr this
  have h4 : T₂ x ≤ T₂ u := by
    have := hT₂ (sub_nonneg.mpr hxu₂)
    rwa [map_sub, sub_nonneg] at this
  refine ⟨?_, ?_⟩
  · rw [neg_add, sub_apply, sub_eq_add_neg]
    exact add_le_add h1 (neg_le_neg h4)
  · rw [sub_apply, sub_eq_add_neg]
    exact add_le_add h2 (neg_le.mp h3)

end OrderBoundedAndRegular

/-! ### 3. Collective Operator-Set Classes (`def:blo-defs-collective-classes`) -/

section CollectiveBanachToBanach

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A set `ℱ ⊆ X →L[ℝ] Y` is *collectively limited* if `⋃ T ∈ ℱ, T '' Metric.closedBall 0 1` is
limited in `Y`. -/
@[expose] def IsCollectivelyLimited (ℱ : Set (X →L[ℝ] Y)) : Prop :=
  IsLimitedSet (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)

@[grind =]
theorem isCollectivelyLimited_iff {ℱ : Set (X →L[ℝ] Y)} :
    IsCollectivelyLimited ℱ ↔ IsLimitedSet (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1) :=
  Iff.rfl

@[simp] theorem isCollectivelyLimited_empty : IsCollectivelyLimited (∅ : Set (X →L[ℝ] Y)) := by
  simp [IsCollectivelyLimited]

@[simp] theorem isCollectivelyLimited_singleton_iff {T : X →L[ℝ] Y} :
    IsCollectivelyLimited {T} ↔ T.IsLimitedOperator := by
  simp [IsCollectivelyLimited, IsLimitedOperator]

theorem IsCollectivelyLimited.mono {ℱ 𝒢 : Set (X →L[ℝ] Y)} (hℱ : IsCollectivelyLimited ℱ)
    (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyLimited 𝒢 :=
  hℱ.subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyLimited.union {ℱ 𝒢 : Set (X →L[ℝ] Y)} (hℱ : IsCollectivelyLimited ℱ)
    (h𝒢 : IsCollectivelyLimited 𝒢) : IsCollectivelyLimited (ℱ ∪ 𝒢) := by
  simpa only [IsCollectivelyLimited, biUnion_union] using IsLimitedSet.union hℱ h𝒢

/-- A set `ℱ ⊆ X →L[ℝ] Y` is *collectively Dunford–Pettis* if `⋃ T ∈ ℱ, T '' Metric.closedBall 0 1`
is a Dunford–Pettis set in `Y`. -/
@[expose] def IsCollectivelyDunfordPettis (ℱ : Set (X →L[ℝ] Y)) : Prop :=
  IsDunfordPettisSet (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)

@[grind =]
theorem isCollectivelyDunfordPettis_iff {ℱ : Set (X →L[ℝ] Y)} :
    IsCollectivelyDunfordPettis ℱ ↔
      IsDunfordPettisSet (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1) := Iff.rfl

@[simp] theorem isCollectivelyDunfordPettis_empty :
    IsCollectivelyDunfordPettis (∅ : Set (X →L[ℝ] Y)) := by
  simp [IsCollectivelyDunfordPettis]

theorem IsCollectivelyDunfordPettis.mono {ℱ 𝒢 : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyDunfordPettis ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyDunfordPettis 𝒢 :=
  hℱ.subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyDunfordPettis.union {ℱ 𝒢 : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyDunfordPettis ℱ) (h𝒢 : IsCollectivelyDunfordPettis 𝒢) :
    IsCollectivelyDunfordPettis (ℱ ∪ 𝒢) := by
  simpa only [IsCollectivelyDunfordPettis, biUnion_union] using IsDunfordPettisSet.union hℱ h𝒢

theorem IsCollectivelyLimited.isCollectivelyDunfordPettis {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyLimited ℱ) : IsCollectivelyDunfordPettis ℱ :=
  hℱ.isDunfordPettisSet

theorem IsCollectivelyCompact.isCollectivelyLimited [CompleteSpace Y] {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyCompact ℱ) : IsCollectivelyLimited ℱ :=
  TotallyBounded.isLimitedSet ((isCollectivelyCompact_iff ℱ).mp hℱ)

end CollectiveBanachToBanach

section CollectivePositivelyLimited

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]

/-- `ℱ ⊆ X →L[ℝ] F` is *collectively positively limited* if it is operator-norm bounded and every
nonnegative weak*-null sequence `f_n` in `OrderedDual F` satisfies
`∀ ε > 0, ∀ᶠ n, ∀ T ∈ ℱ, ‖T' f_n‖ ≤ ε`. -/
@[expose] def IsCollectivelyPositivelyLimited (ℱ : Set (X →L[ℝ] F)) : Prop :=
  Bornology.IsBounded ℱ ∧
    ∀ f : ℕ → OrderedDual F, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
      ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖(OrderedDual.ofOrderedDual (f n)).comp T‖ ≤ ε

@[grind =]
theorem isCollectivelyPositivelyLimited_iff {ℱ : Set (X →L[ℝ] F)} :
    IsCollectivelyPositivelyLimited ℱ ↔ Bornology.IsBounded ℱ ∧
      ∀ f : ℕ → OrderedDual F, (∀ n, 0 ≤ f n) → OrderedDual.IsWeakStarNullSeq f →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖(OrderedDual.ofOrderedDual (f n)).comp T‖ ≤ ε :=
  Iff.rfl

@[simp] theorem isCollectivelyPositivelyLimited_empty :
    IsCollectivelyPositivelyLimited (∅ : Set (X →L[ℝ] F)) :=
  ⟨isBounded_empty, fun _ _ _ _ _ ↦ Eventually.of_forall fun _ _ h ↦ h.elim⟩

@[simp] theorem isCollectivelyPositivelyLimited_singleton_iff {T : X →L[ℝ] F} :
    IsCollectivelyPositivelyLimited {T} ↔ T.IsPositivelyLimitedOperator := by
  rw [isCollectivelyPositivelyLimited_iff, isPositivelyLimitedOperator_iff]
  refine ⟨fun ⟨_, h⟩ f hf0 hf ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    (h f hf0 hf (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_,
    fun h ↦ ⟨isBounded_singleton, fun f hf0 hf ε hε ↦
      ((Metric.tendsto_nhds.mp (h f hf0 hf)) ε hε).mono fun n hn S hS ↦ ?_⟩⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hn T (mem_singleton T)).trans_lt (half_lt_self hε)
  · rw [mem_singleton_iff.mp hS]
    simpa [Real.dist_eq] using hn.le

theorem IsCollectivelyPositivelyLimited.mono {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyPositivelyLimited ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyPositivelyLimited 𝒢 :=
  ⟨hℱ.1.subset hsub, fun f hf0 hf ε hε ↦ (hℱ.2 f hf0 hf ε hε).mono fun _ hn T hT ↦ hn T (hsub hT)⟩

theorem IsCollectivelyPositivelyLimited.union {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyPositivelyLimited ℱ) (h𝒢 : IsCollectivelyPositivelyLimited 𝒢) :
    IsCollectivelyPositivelyLimited (ℱ ∪ 𝒢) :=
  ⟨hℱ.1.union h𝒢.1, fun f hf0 hf ε hε ↦
    ((hℱ.2 f hf0 hf ε hε).and (h𝒢.2 f hf0 hf ε hε)).mono fun _ ⟨h₁, h₂⟩ T hT ↦
      hT.elim (h₁ T) (h₂ T)⟩

end CollectivePositivelyLimited

section CollectiveBanachToLatticeBasic

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]

/-- `ℱ ⊆ X →L[ℝ] F` is *collectively semi-compact* if `⋃ T ∈ ℱ, T(B_X)` is almost order bounded
in `F`. -/
@[expose] def IsCollectivelySemiCompact (ℱ : Set (X →L[ℝ] F)) : Prop :=
  IsAlmostOrderBoundedSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isCollectivelySemiCompact_iff {ℱ : Set (X →L[ℝ] F)} :
    IsCollectivelySemiCompact ℱ ↔
      IsAlmostOrderBoundedSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) := Iff.rfl

@[simp] theorem isCollectivelySemiCompact_empty :
    IsCollectivelySemiCompact (∅ : Set (X →L[ℝ] F)) := by simp [IsCollectivelySemiCompact]

@[simp] theorem isCollectivelySemiCompact_singleton_iff {T : X →L[ℝ] F} :
    IsCollectivelySemiCompact {T} ↔ T.IsSemiCompactOperator := by
  simp [IsCollectivelySemiCompact, IsSemiCompactOperator]

theorem IsCollectivelySemiCompact.mono {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelySemiCompact ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelySemiCompact 𝒢 :=
  hℱ.subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelySemiCompact.union [IsOrderedAddMonoid F] [HasSolidNorm F]
    {ℱ 𝒢 : Set (X →L[ℝ] F)} (hℱ : IsCollectivelySemiCompact ℱ)
    (h𝒢 : IsCollectivelySemiCompact 𝒢) : IsCollectivelySemiCompact (ℱ ∪ 𝒢) := by
  simpa only [IsCollectivelySemiCompact, biUnion_union] using IsAlmostOrderBoundedSet.union hℱ h𝒢

/-- `ℱ ⊆ X →L[ℝ] F` is *collectively L-weakly compact* if `⋃ T ∈ ℱ, T(B_X)` is L-weakly compact
in `F`. -/
@[expose] def IsCollectivelyLWeaklyCompact (ℱ : Set (X →L[ℝ] F)) : Prop :=
  IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isCollectivelyLWeaklyCompact_iff {ℱ : Set (X →L[ℝ] F)} :
    IsCollectivelyLWeaklyCompact ℱ ↔
      IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) := Iff.rfl

@[simp] theorem isCollectivelyLWeaklyCompact_empty :
    IsCollectivelyLWeaklyCompact (∅ : Set (X →L[ℝ] F)) := by simp [IsCollectivelyLWeaklyCompact]

@[simp] theorem isCollectivelyLWeaklyCompact_singleton_iff {T : X →L[ℝ] F} :
    IsCollectivelyLWeaklyCompact {T} ↔ T.IsLWeaklyCompactOperator := by
  simp [IsCollectivelyLWeaklyCompact, IsLWeaklyCompactOperator]

theorem IsCollectivelyLWeaklyCompact.mono {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyLWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyLWeaklyCompact 𝒢 :=
  hℱ.subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyLWeaklyCompact.union [IsOrderedAddMonoid F] {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyLWeaklyCompact ℱ) (h𝒢 : IsCollectivelyLWeaklyCompact 𝒢) :
    IsCollectivelyLWeaklyCompact (ℱ ∪ 𝒢) := by
  simpa only [IsCollectivelyLWeaklyCompact, biUnion_union] using IsLWeaklyCompactSet.union hℱ h𝒢

/-- `ℱ ⊆ X →L[ℝ] F` is *collectively almost L-weakly compact* if `⋃ T ∈ ℱ, T '' W` is L-weakly
compact in `F` for every relatively weakly compact subset `W ⊆ X`. -/
@[expose] def IsCollectivelyAlmostLWeaklyCompact (ℱ : Set (X →L[ℝ] F)) : Prop :=
  ∀ ⦃W : Set X⦄, IsCompact (closure (toWeakSpace ℝ X '' W)) →
    IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' W)

@[grind =]
theorem isCollectivelyAlmostLWeaklyCompact_iff {ℱ : Set (X →L[ℝ] F)} :
    IsCollectivelyAlmostLWeaklyCompact ℱ ↔
      ∀ ⦃W : Set X⦄, IsCompact (closure (toWeakSpace ℝ X '' W)) →
        IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' W) := Iff.rfl

@[simp] theorem isCollectivelyAlmostLWeaklyCompact_empty :
    IsCollectivelyAlmostLWeaklyCompact (∅ : Set (X →L[ℝ] F)) := fun _ _ ↦ by simp

@[simp] theorem isCollectivelyAlmostLWeaklyCompact_singleton_iff {T : X →L[ℝ] F} :
    IsCollectivelyAlmostLWeaklyCompact {T} ↔ T.IsAlmostLWeaklyCompactOperator := by
  simp [IsCollectivelyAlmostLWeaklyCompact, IsAlmostLWeaklyCompactOperator]

theorem IsCollectivelyAlmostLWeaklyCompact.mono {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyAlmostLWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyAlmostLWeaklyCompact 𝒢 := fun _ hW ↦
  (hℱ hW).subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyAlmostLWeaklyCompact.union [IsOrderedAddMonoid F] {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyAlmostLWeaklyCompact ℱ) (h𝒢 : IsCollectivelyAlmostLWeaklyCompact 𝒢) :
    IsCollectivelyAlmostLWeaklyCompact (ℱ ∪ 𝒢) := fun _ hW ↦ by
  simpa only [biUnion_union] using (hℱ hW).union (h𝒢 hW)

/-- `ℱ ⊆ X →L[ℝ] F` is *collectively limitedly L-weakly compact* if `⋃ T ∈ ℱ, T '' A` is L-weakly
compact in `F` for every limited subset `A ⊆ X`. -/
@[expose] def IsCollectivelyLimitedlyLWeaklyCompact (ℱ : Set (X →L[ℝ] F)) : Prop :=
  ∀ ⦃A : Set X⦄, IsLimitedSet A → IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' A)

@[grind =]
theorem isCollectivelyLimitedlyLWeaklyCompact_iff {ℱ : Set (X →L[ℝ] F)} :
    IsCollectivelyLimitedlyLWeaklyCompact ℱ ↔
      ∀ ⦃A : Set X⦄, IsLimitedSet A → IsLWeaklyCompactSet (⋃ T ∈ ℱ, (T : X → F) '' A) := Iff.rfl

@[simp] theorem isCollectivelyLimitedlyLWeaklyCompact_empty :
    IsCollectivelyLimitedlyLWeaklyCompact (∅ : Set (X →L[ℝ] F)) := fun _ _ ↦ by simp

@[simp] theorem isCollectivelyLimitedlyLWeaklyCompact_singleton_iff {T : X →L[ℝ] F} :
    IsCollectivelyLimitedlyLWeaklyCompact {T} ↔ T.IsLimitedlyLWeaklyCompactOperator := by
  simp [IsCollectivelyLimitedlyLWeaklyCompact, IsLimitedlyLWeaklyCompactOperator]

theorem IsCollectivelyLimitedlyLWeaklyCompact.mono {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyLimitedlyLWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyLimitedlyLWeaklyCompact 𝒢 := fun _ hA ↦
  (hℱ hA).subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyLimitedlyLWeaklyCompact.union [IsOrderedAddMonoid F] {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyLimitedlyLWeaklyCompact ℱ)
    (h𝒢 : IsCollectivelyLimitedlyLWeaklyCompact 𝒢) :
    IsCollectivelyLimitedlyLWeaklyCompact (ℱ ∪ 𝒢) := fun _ hA ↦ by
  simpa only [biUnion_union] using (hℱ hA).union (h𝒢 hA)

end CollectiveBanachToLatticeBasic

section CollectiveAlmostLimited

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F]

/-- `ℱ ⊆ X →L[ℝ] F` is *collectively almost limited* if `⋃ T ∈ ℱ, T(B_X)` is almost limited in
`F`. -/
@[expose] def IsCollectivelyAlmostLimited (ℱ : Set (X →L[ℝ] F)) : Prop :=
  IsAlmostLimitedSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1)

@[grind =]
theorem isCollectivelyAlmostLimited_iff {ℱ : Set (X →L[ℝ] F)} :
    IsCollectivelyAlmostLimited ℱ ↔
      IsAlmostLimitedSet (⋃ T ∈ ℱ, (T : X → F) '' Metric.closedBall 0 1) := Iff.rfl

@[simp] theorem isCollectivelyAlmostLimited_empty :
    IsCollectivelyAlmostLimited (∅ : Set (X →L[ℝ] F)) := by simp [IsCollectivelyAlmostLimited]

@[simp] theorem isCollectivelyAlmostLimited_singleton_iff {T : X →L[ℝ] F} :
    IsCollectivelyAlmostLimited {T} ↔ T.IsAlmostLimitedOperator := by
  simp [IsCollectivelyAlmostLimited, IsAlmostLimitedOperator]

theorem IsCollectivelyAlmostLimited.mono {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyAlmostLimited ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyAlmostLimited 𝒢 :=
  hℱ.subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyAlmostLimited.union {ℱ 𝒢 : Set (X →L[ℝ] F)}
    (hℱ : IsCollectivelyAlmostLimited ℱ) (h𝒢 : IsCollectivelyAlmostLimited 𝒢) :
    IsCollectivelyAlmostLimited (ℱ ∪ 𝒢) := by
  simpa only [IsCollectivelyAlmostLimited, biUnion_union] using IsAlmostLimitedSet.union hℱ h𝒢

end CollectiveAlmostLimited

section CollectivePreorderToBanach

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Preorder E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively AM-compact* if `⋃ T ∈ ℱ, T '' Set.Icc a b` is relatively
norm-compact in `Y` for all `a b : E`. -/
@[expose] def IsCollectivelyAMCompact (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ a b : E, IsCompact (closure (⋃ T ∈ ℱ, (T : E → Y) '' Set.Icc a b))

@[grind =]
theorem isCollectivelyAMCompact_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyAMCompact ℱ ↔
      ∀ a b : E, IsCompact (closure (⋃ T ∈ ℱ, (T : E → Y) '' Set.Icc a b)) := Iff.rfl

@[simp] theorem isCollectivelyAMCompact_empty :
    IsCollectivelyAMCompact (∅ : Set (E →L[ℝ] Y)) := fun _ _ ↦ by simp

@[simp] theorem isCollectivelyAMCompact_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyAMCompact {T} ↔ T.IsAMCompactOperator := by
  simp [IsCollectivelyAMCompact, IsAMCompactOperator]

theorem IsCollectivelyAMCompact.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)} (hℱ : IsCollectivelyAMCompact ℱ)
    (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyAMCompact 𝒢 := fun a b ↦
  (hℱ a b).of_isClosed_subset isClosed_closure
    (closure_mono (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩))

theorem IsCollectivelyAMCompact.union {ℱ 𝒢 : Set (E →L[ℝ] Y)} (hℱ : IsCollectivelyAMCompact ℱ)
    (h𝒢 : IsCollectivelyAMCompact 𝒢) : IsCollectivelyAMCompact (ℱ ∪ 𝒢) := fun a b ↦ by
  rw [biUnion_union, closure_union]
  exact (hℱ a b).union (h𝒢 a b)

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively order-limited* if `⋃ T ∈ ℱ, T '' Set.Icc a b` is limited in
`Y` for all `a b : E`. -/
@[expose] def IsCollectivelyOrderLimited (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ a b : E, IsLimitedSet (⋃ T ∈ ℱ, (T : E → Y) '' Set.Icc a b)

@[grind =]
theorem isCollectivelyOrderLimited_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyOrderLimited ℱ ↔
      ∀ a b : E, IsLimitedSet (⋃ T ∈ ℱ, (T : E → Y) '' Set.Icc a b) := Iff.rfl

@[simp] theorem isCollectivelyOrderLimited_empty :
    IsCollectivelyOrderLimited (∅ : Set (E →L[ℝ] Y)) := fun _ _ ↦ by simp

@[simp] theorem isCollectivelyOrderLimited_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyOrderLimited {T} ↔ T.IsOrderLimitedOperator := by
  simp [IsCollectivelyOrderLimited, IsOrderLimitedOperator]

theorem IsCollectivelyOrderLimited.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyOrderLimited ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyOrderLimited 𝒢 :=
  fun a b ↦ (hℱ a b).subset (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)

theorem IsCollectivelyOrderLimited.union {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyOrderLimited ℱ) (h𝒢 : IsCollectivelyOrderLimited 𝒢) :
    IsCollectivelyOrderLimited (ℱ ∪ 𝒢) := fun a b ↦ by
  simpa only [biUnion_union] using (hℱ a b).union (h𝒢 a b)

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively order-weakly compact* if `⋃ T ∈ ℱ, T '' Set.Icc a b` is
relatively weakly compact in `Y` for all `a b : E`. -/
@[expose] def IsCollectivelyOrderWeaklyCompact (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ a b : E, IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ ℱ, (T : E → Y) '' Set.Icc a b)))

@[grind =]
theorem isCollectivelyOrderWeaklyCompact_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyOrderWeaklyCompact ℱ ↔
      ∀ a b : E, IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ ℱ, (T : E → Y) '' Set.Icc a b))) :=
  Iff.rfl

@[simp] theorem isCollectivelyOrderWeaklyCompact_empty :
    IsCollectivelyOrderWeaklyCompact (∅ : Set (E →L[ℝ] Y)) := fun _ _ ↦ by simp

@[simp] theorem isCollectivelyOrderWeaklyCompact_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyOrderWeaklyCompact {T} ↔ T.IsOrderWeaklyCompactOperator := by
  simp [IsCollectivelyOrderWeaklyCompact, IsOrderWeaklyCompactOperator]

theorem IsCollectivelyOrderWeaklyCompact.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyOrderWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyOrderWeaklyCompact 𝒢 := fun a b ↦
  (hℱ a b).of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)))

theorem IsCollectivelyOrderWeaklyCompact.union {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyOrderWeaklyCompact ℱ) (h𝒢 : IsCollectivelyOrderWeaklyCompact 𝒢) :
    IsCollectivelyOrderWeaklyCompact (ℱ ∪ 𝒢) := fun a b ↦ by
  rw [biUnion_union, image_union, closure_union]
  exact (hℱ a b).union (h𝒢 a b)

end CollectivePreorderToBanach

section CollectiveDisjointDomain

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively M-weakly compact* if for every disjoint norm-bounded sequence
`x` in `E`, `∀ ε > 0, ∀ᶠ n, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε`. -/
@[expose] def IsCollectivelyMWeaklyCompact (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε

@[grind =]
theorem isCollectivelyMWeaklyCompact_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyMWeaklyCompact ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε := Iff.rfl

@[simp] theorem isCollectivelyMWeaklyCompact_empty :
    IsCollectivelyMWeaklyCompact (∅ : Set (E →L[ℝ] Y)) :=
  fun _ _ _ _ _ ↦ Eventually.of_forall fun _ _ h ↦ h.elim

@[simp] theorem isCollectivelyMWeaklyCompact_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyMWeaklyCompact {T} ↔ T.IsMWeaklyCompactOperator := by
  rw [isCollectivelyMWeaklyCompact_iff, isMWeaklyCompactOperator_iff]
  refine ⟨fun h x hx hbdd ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    (h hx hbdd (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_,
    fun h x hx hbdd ε hε ↦ ((Metric.tendsto_nhds.mp (h hx hbdd)) ε hε).mono fun n hn S hS ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hn T (mem_singleton T)).trans_lt (half_lt_self hε)
  · rw [mem_singleton_iff.mp hS]; simpa [Real.dist_eq] using hn.le

theorem IsCollectivelyMWeaklyCompact.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyMWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyMWeaklyCompact 𝒢 :=
  fun _ hx hbdd ε hε ↦ (hℱ hx hbdd ε hε).mono fun _ hn T hT ↦ hn T (hsub hT)

theorem IsCollectivelyMWeaklyCompact.union {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyMWeaklyCompact ℱ) (h𝒢 : IsCollectivelyMWeaklyCompact 𝒢) :
    IsCollectivelyMWeaklyCompact (ℱ ∪ 𝒢) :=
  fun _ hx hbdd ε hε ↦ ((hℱ hx hbdd ε hε).and (h𝒢 hx hbdd ε hε)).mono
    fun _ ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively almost M-weakly compact* if for every disjoint norm-bounded
sequence `x` in `E` and every weakly convergent sequence `g` in `StrongDual ℝ Y`,
`∀ ε > 0, ∀ᶠ n, ∀ T ∈ ℱ, |g n (T (x n))| ≤ ε`. -/
@[expose] def IsCollectivelyAlmostMWeaklyCompact (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
    ∀ ⦃g : ℕ → StrongDual ℝ Y⦄ ⦃g₀ : StrongDual ℝ Y⦄,
      Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n)) atTop
        (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) g₀)) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, |g n (T (x n))| ≤ ε

@[grind =]
theorem isCollectivelyAlmostMWeaklyCompact_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyAlmostMWeaklyCompact ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
        ∀ ⦃g : ℕ → StrongDual ℝ Y⦄ ⦃g₀ : StrongDual ℝ Y⦄,
          Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ Y) (g n)) atTop
            (𝓝 (toWeakSpace ℝ (StrongDual ℝ Y) g₀)) →
            ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, |g n (T (x n))| ≤ ε := Iff.rfl

@[simp] theorem isCollectivelyAlmostMWeaklyCompact_empty :
    IsCollectivelyAlmostMWeaklyCompact (∅ : Set (E →L[ℝ] Y)) :=
  fun _ _ _ _ _ _ _ _ ↦ Eventually.of_forall fun _ _ h ↦ h.elim

@[simp] theorem isCollectivelyAlmostMWeaklyCompact_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyAlmostMWeaklyCompact {T} ↔ T.IsAlmostMWeaklyCompactOperator := by
  rw [isCollectivelyAlmostMWeaklyCompact_iff, isAlmostMWeaklyCompactOperator_iff]
  refine ⟨fun h x hx hbdd g g₀ hg ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    (h hx hbdd hg (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_,
    fun h x hx hbdd g g₀ hg ε hε ↦
      ((Metric.tendsto_nhds.mp (h hx hbdd hg)) ε hε).mono fun n hn S hS ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero]
    exact (hn T (mem_singleton T)).trans_lt (half_lt_self hε)
  · rw [mem_singleton_iff.mp hS]; simpa [Real.dist_eq] using hn.le

theorem IsCollectivelyAlmostMWeaklyCompact.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyAlmostMWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyAlmostMWeaklyCompact 𝒢 :=
  fun _ hx hbdd _ _ hg ε hε ↦ (hℱ hx hbdd hg ε hε).mono fun _ hn T hT ↦ hn T (hsub hT)

theorem IsCollectivelyAlmostMWeaklyCompact.union {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyAlmostMWeaklyCompact ℱ) (h𝒢 : IsCollectivelyAlmostMWeaklyCompact 𝒢) :
    IsCollectivelyAlmostMWeaklyCompact (ℱ ∪ 𝒢) :=
  fun _ hx hbdd _ _ hg ε hε ↦ ((hℱ hx hbdd hg ε hε).and (h𝒢 hx hbdd hg ε hε)).mono
    fun _ ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively limitedly M-weakly compact* if for every disjoint norm-bounded
sequence `x` in `E` and every `g : StrongDual ℝ Y`, `∀ ε > 0, ∀ᶠ n, ∀ T ∈ ℱ, |g (T (x n))| ≤ ε`. -/
@[expose] def IsCollectivelyLimitedlyMWeaklyCompact (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
    ∀ g : StrongDual ℝ Y, ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, |g (T (x n))| ≤ ε

@[grind =]
theorem isCollectivelyLimitedlyMWeaklyCompact_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyLimitedlyMWeaklyCompact ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Bornology.IsBounded (range x) →
        ∀ g : StrongDual ℝ Y, ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, |g (T (x n))| ≤ ε := Iff.rfl

@[simp] theorem isCollectivelyLimitedlyMWeaklyCompact_empty :
    IsCollectivelyLimitedlyMWeaklyCompact (∅ : Set (E →L[ℝ] Y)) :=
  fun _ _ _ _ _ _ ↦ Eventually.of_forall fun _ _ h ↦ h.elim

@[simp] theorem isCollectivelyLimitedlyMWeaklyCompact_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyLimitedlyMWeaklyCompact {T} ↔ T.IsLimitedlyMWeaklyCompactOperator := by
  rw [isCollectivelyLimitedlyMWeaklyCompact_iff, isLimitedlyMWeaklyCompactOperator_iff]
  refine ⟨fun h x hx hbdd ↦ ?_, fun h x hx hbdd g ε hε ↦ ?_⟩
  · have h0 : (0 : WeakSpace ℝ Y) = toWeakSpace ℝ Y 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
    intro g
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ (h hx hbdd g (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_
    simpa [Real.dist_eq] using (hn T (mem_singleton T)).trans_lt (half_lt_self hε)
  · have hlim := h hx hbdd
    have h0 : (0 : WeakSpace ℝ Y) = toWeakSpace ℝ Y 0 := rfl
    rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hlim
    refine ((Metric.tendsto_nhds.mp (hlim g)) ε hε).mono fun n hn S hS ↦ ?_
    rw [mem_singleton_iff.mp hS]
    simpa [Real.dist_eq] using hn.le

theorem IsCollectivelyLimitedlyMWeaklyCompact.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyLimitedlyMWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyLimitedlyMWeaklyCompact 𝒢 :=
  fun _ hx hbdd g ε hε ↦ (hℱ hx hbdd g ε hε).mono fun _ hn T hT ↦ hn T (hsub hT)

theorem IsCollectivelyLimitedlyMWeaklyCompact.union {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyLimitedlyMWeaklyCompact ℱ)
    (h𝒢 : IsCollectivelyLimitedlyMWeaklyCompact 𝒢) :
    IsCollectivelyLimitedlyMWeaklyCompact (ℱ ∪ 𝒢) :=
  fun _ hx hbdd g ε hε ↦ ((hℱ hx hbdd g ε hε).and (h𝒢 hx hbdd g ε hε)).mono
    fun _ ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)

/-- `ℱ ⊆ E →L[ℝ] Y` is *collectively almost Dunford–Pettis* if for every disjoint weakly null
sequence `x` in `E`, `∀ ε > 0, ∀ᶠ n, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε`. -/
@[expose] def IsCollectivelyAlmostDunfordPettis (ℱ : Set (E →L[ℝ] Y)) : Prop :=
  ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
    ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε

@[grind =]
theorem isCollectivelyAlmostDunfordPettis_iff {ℱ : Set (E →L[ℝ] Y)} :
    IsCollectivelyAlmostDunfordPettis ℱ ↔
      ∀ ⦃x : ℕ → E⦄, IsDisjointSeq x → Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 0) →
        ∀ ε > 0, ∀ᶠ n in atTop, ∀ T ∈ ℱ, ‖T (x n)‖ ≤ ε := Iff.rfl

@[simp] theorem isCollectivelyAlmostDunfordPettis_empty :
    IsCollectivelyAlmostDunfordPettis (∅ : Set (E →L[ℝ] Y)) :=
  fun _ _ _ _ _ ↦ Eventually.of_forall fun _ _ h ↦ h.elim

@[simp] theorem isCollectivelyAlmostDunfordPettis_singleton_iff {T : E →L[ℝ] Y} :
    IsCollectivelyAlmostDunfordPettis {T} ↔ T.IsAlmostDunfordPettisOperator := by
  rw [isCollectivelyAlmostDunfordPettis_iff, isAlmostDunfordPettisOperator_iff]
  refine ⟨fun h x hx hw ↦ Metric.tendsto_nhds.mpr fun ε hε ↦
    (h hx hw (ε / 2) (half_pos hε)).mono fun n hn ↦ ?_,
    fun h x hx hw ε hε ↦ ((Metric.tendsto_nhds.mp (h hx hw)) ε hε).mono fun n hn S hS ↦ ?_⟩
  · rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    exact (hn T (mem_singleton T)).trans_lt (half_lt_self hε)
  · rw [mem_singleton_iff.mp hS]; simpa [Real.dist_eq] using hn.le

theorem IsCollectivelyAlmostDunfordPettis.mono {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyAlmostDunfordPettis ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyAlmostDunfordPettis 𝒢 :=
  fun _ hx hw ε hε ↦ (hℱ hx hw ε hε).mono fun _ hn T hT ↦ hn T (hsub hT)

theorem IsCollectivelyAlmostDunfordPettis.union {ℱ 𝒢 : Set (E →L[ℝ] Y)}
    (hℱ : IsCollectivelyAlmostDunfordPettis ℱ) (h𝒢 : IsCollectivelyAlmostDunfordPettis 𝒢) :
    IsCollectivelyAlmostDunfordPettis (ℱ ∪ 𝒢) :=
  fun _ hx hw ε hε ↦ ((hℱ hx hw ε hε).and (h𝒢 hx hw ε hε)).mono
    fun _ ⟨h₁, h₂⟩ T hT ↦ hT.elim (h₁ T) (h₂ T)

end CollectiveDisjointDomain

section CollectiveOrderBounded

/-- `ℱ ⊆ E →L[ℝ] F` is *collectively order-bounded* if `⋃ T ∈ ℱ, T '' Set.Icc a b` is order-bounded
(`BddBelow` and `BddAbove`) in `F` for all `a b : E`. -/
@[expose]
def IsCollectivelyOrderBounded {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    (ℱ : Set (E →L[ℝ] F)) : Prop :=
  ∀ a b : E, BddBelow (⋃ T ∈ ℱ, (T : E → F) '' Set.Icc a b) ∧
    BddAbove (⋃ T ∈ ℱ, (T : E → F) '' Set.Icc a b)

@[grind =]
theorem isCollectivelyOrderBounded_iff {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    {ℱ : Set (E →L[ℝ] F)} :
    IsCollectivelyOrderBounded ℱ ↔
      ∀ a b : E, BddBelow (⋃ T ∈ ℱ, (T : E → F) '' Set.Icc a b) ∧
        BddAbove (⋃ T ∈ ℱ, (T : E → F) '' Set.Icc a b) := Iff.rfl

@[simp]
theorem isCollectivelyOrderBounded_empty {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F] :
    IsCollectivelyOrderBounded (∅ : Set (E →L[ℝ] F)) := fun _ _ ↦ by simp

@[simp]
theorem isCollectivelyOrderBounded_singleton_iff {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    {T : E →L[ℝ] F} :
    IsCollectivelyOrderBounded {T} ↔ T.IsOrderBoundedOperator := by
  simp [IsCollectivelyOrderBounded, IsOrderBoundedOperator]

theorem IsCollectivelyOrderBounded.mono {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Preorder E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Preorder F]
    {ℱ 𝒢 : Set (E →L[ℝ] F)} (hℱ : IsCollectivelyOrderBounded ℱ) (hsub : 𝒢 ⊆ ℱ) :
    IsCollectivelyOrderBounded 𝒢 :=
  fun a b ↦ ⟨(hℱ a b).1.mono (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩),
    (hℱ a b).2.mono (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)⟩

theorem IsCollectivelyOrderBounded.union {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F]
    {ℱ 𝒢 : Set (E →L[ℝ] F)} (hℱ : IsCollectivelyOrderBounded ℱ)
    (h𝒢 : IsCollectivelyOrderBounded 𝒢) : IsCollectivelyOrderBounded (ℱ ∪ 𝒢) := fun a b ↦ by
  rw [biUnion_union]
  exact ⟨(hℱ a b).1.union (h𝒢 a b).1, (hℱ a b).2.union (h𝒢 a b).2⟩

/-- Every collectively order-bounded family `ℱ ⊆ E →L[ℝ] F` on a complete Banach lattice `E` is
uniformly operator-norm bounded (`Bornology.IsBounded ℱ`). -/
theorem IsCollectivelyOrderBounded.uniformBounded {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F] [HasSolidNorm F]
    {ℱ : Set (E →L[ℝ] F)} (hℱ : IsCollectivelyOrderBounded ℱ) : Bornology.IsBounded ℱ := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact isBounded_empty
  have hpt (x : E) : ∃ C : ℝ, ∀ T : ℱ, ‖(T : E →L[ℝ] F) x‖ ≤ C := by
    have hpos {u : E} (hu : 0 ≤ u) : ∃ C : ℝ, ∀ T : ℱ, ‖(T : E →L[ℝ] F) u‖ ≤ C := by
      obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := hℱ (-u) u
      let v := |c| ⊔ |d|
      refine ⟨‖v‖, fun T ↦ ?_⟩
      have hmem : (T : E →L[ℝ] F) u ∈ ⋃ S ∈ ℱ, (S : E → F) '' Set.Icc (-u) u :=
        mem_iUnion₂.mpr ⟨T.val, T.property, u, ⟨neg_le_self hu, le_rfl⟩, rfl⟩
      have hle : |(T : E →L[ℝ] F) u| ≤ v := sup_le
        ((hd hmem).trans ((le_abs_self d).trans le_sup_right))
        (neg_le.mpr (((neg_le_neg le_sup_left).trans (neg_le.mp (neg_le_abs c))).trans (hc hmem)))
      exact HasSolidNorm.solid (hle.trans (le_abs_self v))
    obtain ⟨C₁, hC₁⟩ := hpos (posPart_nonneg x)
    obtain ⟨C₂, hC₂⟩ := hpos (negPart_nonneg x)
    refine ⟨C₁ + C₂, fun T ↦ ?_⟩
    have hsplit : (T : E →L[ℝ] F) x = (T : E →L[ℝ] F) x⁺ - (T : E →L[ℝ] F) x⁻ := by
      rw [← map_sub, posPart_sub_negPart]
    exact (hsplit ▸ norm_sub_le _ _).trans (add_le_add (hC₁ T) (hC₂ T))
  have : Nonempty ℱ := hne.to_subtype
  obtain ⟨M, hM⟩ := banach_steinhaus (g := fun T : ℱ ↦ (T : E →L[ℝ] F)) hpt
  exact isBounded_iff_forall_norm_le.mpr ⟨M, fun T hT ↦ hM ⟨T, hT⟩⟩

end CollectiveOrderBounded

end ContinuousLinearMap

end
