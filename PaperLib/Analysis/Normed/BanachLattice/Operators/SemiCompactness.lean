module

public import PaperLib.Analysis.Normed.BanachLattice.Operators.Defs
public import TauCeti.Analysis.Normed.Operator.WeaklyCompact.Basic

import PaperLib.Analysis.Normed.BanachLattice.Operators.Disjointness
import PaperLib.Analysis.Normed.BanachLattice.Operators.Duality
import PaperLib.Analysis.Normed.BanachLattice.Operators.OrderWeaklyCompact
import PaperLib.Analysis.Normed.BanachLattice.WeakCompactness
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Semi-Compactness, Collective Weak Compactness, and Dual-KB Criteria on Banach Lattices

This module develops closure and structural bridges for semi-compact, M-weakly compact,
almost limited, collectively weakly compact, and AM-compact operators on real Banach lattices,
under standard Lean axioms:

1. **Linear closure of almost limited sets, almost limited operators, and M-weakly compact
   operators** (`prop:blo-sc-linear-closure`):
   - `BanachLattice.IsAlmostLimitedSet.add`, `.smul`, `.neg`, `.sub`
   - `ContinuousLinearMap.IsAlmostLimitedOperator.add`, `.smul`, `.neg`, `.sub`
   - `ContinuousLinearMap.IsMWeaklyCompactOperator.add`, `.smul`, `.neg`, `.sub`
2. **Collectively weakly compact operator sets** (`def:blo-sc-cwc`, `prop:blo-sc-cwc`):
   - `ContinuousLinearMap.IsCollectivelyWeaklyCompact`, `isCollectivelyWeaklyCompact_def`,
     `isCollectivelyWeaklyCompact_iff`, `isCollectivelyWeaklyCompact_empty`,
     `isCollectivelyWeaklyCompact_singleton_iff`, `.mono`, `.union`, `.isBounded`,
     `IsCollectivelyCompact.isCollectivelyWeaklyCompact`,
     `IsCollectivelySemiCompact.isCollectivelyWeaklyCompact_of_hasOrderContinuousNorm`.
3. **Semi-compactness, M-weak compactness, almost Dunford–Pettis, and AM-compactness bridges**
   (`thm:blo-sc-bridges`):
   - `IsOrderBoundedOperator.isSemiCompactOperator_of_isMWeaklyCompactOperator`
   - `IsAlmostDunfordPettisOperator.isMWeaklyCompactOperator_of_hasOrderContinuousNorm_orderedDual`
   - `IsOrderBoundedOperator.isSemiCompactOperator_of_isAlmostDunfordPettisOperator`
   - `IsMWeaklyCompactOperator.isCompactOperator_of_isAMCompactOperator`
   - `isOrderWeaklyCompactOperator_of_nonneg_of_hasOrderContinuousNorm`,
     `isAMCompactOperator_of_nonneg_of_hasLimitedOrderIntervals`
   - `abs_dualMap_le_dualMap_of_nonneg`
4. **Collective M-weakly compact solid approximation and the Elbour–Afkir–Sabiri dual-KB
   criterion** (`thm:blo-sc-collective-mwc-eas`):
   - `ContinuousLinearMap.exists_pos_sup_norm_posPart_le_of_isCollectivelyMWeaklyCompact`
   - `BanachLattice.isKBSpace_orderedDual_of_compact_subset_almostMWeaklyCompact`

## Main declarations

- `BanachLattice.IsAlmostLimitedSet.add`, `.smul`, `.neg`, `.sub`
- `ContinuousLinearMap.IsAlmostLimitedOperator.add`, `.smul`, `.neg`, `.sub`
- `ContinuousLinearMap.IsMWeaklyCompactOperator.add`, `.smul`, `.neg`, `.sub`
- `ContinuousLinearMap.IsCollectivelyWeaklyCompact`,
  `ContinuousLinearMap.isCollectivelyWeaklyCompact_def`,
  `ContinuousLinearMap.isCollectivelyWeaklyCompact_iff`,
  `ContinuousLinearMap.isCollectivelyWeaklyCompact_empty`,
  `ContinuousLinearMap.isCollectivelyWeaklyCompact_singleton_iff`,
  `ContinuousLinearMap.IsCollectivelyWeaklyCompact.mono`,
  `ContinuousLinearMap.IsCollectivelyWeaklyCompact.union`,
  `ContinuousLinearMap.IsCollectivelyWeaklyCompact.isBounded`,
  `ContinuousLinearMap.IsCollectivelyCompact.isCollectivelyWeaklyCompact`,
  `ContinuousLinearMap.IsCollectivelySemiCompact`
  `.isCollectivelyWeaklyCompact_of_hasOrderContinuousNorm`
- `ContinuousLinearMap.IsOrderBoundedOperator.isSemiCompactOperator_of_isMWeaklyCompactOperator`,
  `ContinuousLinearMap.IsAlmostDunfordPettisOperator`
  `.isMWeaklyCompactOperator_of_hasOrderContinuousNorm_orderedDual`,
  `ContinuousLinearMap.IsOrderBoundedOperator`
  `.isSemiCompactOperator_of_isAlmostDunfordPettisOperator`,
  `ContinuousLinearMap.IsMWeaklyCompactOperator.isCompactOperator_of_isAMCompactOperator`,
  `ContinuousLinearMap.isOrderWeaklyCompactOperator_of_nonneg_of_hasOrderContinuousNorm`,
  `ContinuousLinearMap.isAMCompactOperator_of_nonneg_of_hasLimitedOrderIntervals`,
  `ContinuousLinearMap.abs_dualMap_le_dualMap_of_nonneg`
- `ContinuousLinearMap.exists_pos_sup_norm_posPart_le_of_isCollectivelyMWeaklyCompact`,
  `BanachLattice.isKBSpace_orderedDual_of_compact_subset_almostMWeaklyCompact`

## References

* Safak Alpay, Svetlana Gorokhova, *On limited and almost limited operators between Banach
  lattices*, arXiv:2402.09123 (2024) (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter Metric Set Topology
open scoped Pointwise

/-! ### 1. Linear Closure of Almost Limited Sets and Operators and M-Weakly Compact Operators -/

namespace BanachLattice

section AlmostLimitedLinearClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]

/-- Pointwise sum of two almost limited sets is almost limited. -/
theorem IsAlmostLimitedSet.add {A B : Set E} (hA : IsAlmostLimitedSet A)
    (hB : IsAlmostLimitedSet B) : IsAlmostLimitedSet (A + B) := by
  refine ⟨hA.1.add hB.1, fun f hd hf ε hε ↦ ?_⟩
  filter_upwards [hA.2 f hd hf (ε / 2) (half_pos hε),
    hB.2 f hd hf (ε / 2) (half_pos hε)] with n ha hb
  rintro _ ⟨a, haA, b, hbB, rfl⟩
  exact (map_add (OrderedDual.ofOrderedDual (f n)) a b ▸ abs_add_le _ _).trans
    (by linarith [ha a haA, hb b hbB])

/-- Scalar multiple of an almost limited set is almost limited. -/
theorem IsAlmostLimitedSet.smul {A : Set E} (hA : IsAlmostLimitedSet A) (c : ℝ) :
    IsAlmostLimitedSet (c • A) := by
  refine ⟨?_, fun f hd hf ε hε ↦ ?_⟩
  · obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hA.1
    refine isBounded_iff_forall_norm_le.mpr ⟨|c| * max C 0, ?_⟩
    rintro _ ⟨a, haA, rfl⟩
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((hC a haA).trans (le_max_left C 0)) (abs_nonneg c)
  · rcases eq_or_ne c 0 with rfl | hc0
    · exact Eventually.of_forall fun n x ⟨a, _, ha⟩ ↦ by
        have hx0 : x = 0 := by simpa using ha.symm
        rw [hx0, map_zero, abs_zero]
        exact hε.le
    · have hcpos : 0 < |c| := abs_pos.mpr hc0
      filter_upwards [hA.2 f hd hf (ε / |c|) (div_pos hε hcpos)] with n hn
      rintro _ ⟨a, haA, rfl⟩
      rw [map_smul, smul_eq_mul, abs_mul]
      exact (mul_le_mul_of_nonneg_left (hn a haA) hcpos.le).trans_eq (mul_div_cancel₀ ε hcpos.ne')

/-- Negation of an almost limited set is almost limited. -/
theorem IsAlmostLimitedSet.neg {A : Set E} (hA : IsAlmostLimitedSet A) :
    IsAlmostLimitedSet (-A) := by
  have hneg : -A = (-1 : ℝ) • A := by
    ext x
    simp
  rw [hneg]
  exact hA.smul (-1)

/-- Pointwise difference of two almost limited sets is almost limited. -/
theorem IsAlmostLimitedSet.sub {A B : Set E} (hA : IsAlmostLimitedSet A)
    (hB : IsAlmostLimitedSet B) : IsAlmostLimitedSet (A - B) := by
  simpa only [sub_eq_add_neg] using hA.add hB.neg

end AlmostLimitedLinearClosure

end BanachLattice

namespace ContinuousLinearMap

open BanachLattice

section AlmostLimitedOpLinearClosure

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F]

/-- The sum of two almost limited operators is almost limited. -/
theorem IsAlmostLimitedOperator.add {S T : X →L[ℝ] F} (hS : S.IsAlmostLimitedOperator)
    (hT : T.IsAlmostLimitedOperator) : (S + T).IsAlmostLimitedOperator := by
  rw [isAlmostLimitedOperator_iff] at hS hT ⊢
  exact (BanachLattice.IsAlmostLimitedSet.add hS hT).subset fun _ ⟨x, hx, hx_eq⟩ ↦
    ⟨S x, ⟨x, hx, rfl⟩, T x, ⟨x, hx, rfl⟩, by rw [← hx_eq, add_apply]⟩

/-- A scalar multiple of an almost limited operator is almost limited. -/
theorem IsAlmostLimitedOperator.smul {T : X →L[ℝ] F} (hT : T.IsAlmostLimitedOperator) (c : ℝ) :
    (c • T).IsAlmostLimitedOperator := by
  rw [isAlmostLimitedOperator_iff] at hT ⊢
  exact (BanachLattice.IsAlmostLimitedSet.smul hT c).subset fun _ ⟨x, hx, hx_eq⟩ ↦
    ⟨T x, ⟨x, hx, rfl⟩, by rw [← hx_eq, smul_apply]⟩

/-- The negative of an almost limited operator is almost limited. -/
theorem IsAlmostLimitedOperator.neg {T : X →L[ℝ] F} (hT : T.IsAlmostLimitedOperator) :
    (-T).IsAlmostLimitedOperator := by
  simpa using hT.smul (-1)

/-- The difference of two almost limited operators is almost limited. -/
theorem IsAlmostLimitedOperator.sub {S T : X →L[ℝ] F} (hS : S.IsAlmostLimitedOperator)
    (hT : T.IsAlmostLimitedOperator) : (S - T).IsAlmostLimitedOperator := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

end AlmostLimitedOpLinearClosure

section MWeaklyCompactOpLinearClosure

variable {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The sum of two M-weakly compact operators is M-weakly compact. -/
theorem IsMWeaklyCompactOperator.add {S T : E →L[ℝ] Y} (hS : S.IsMWeaklyCompactOperator)
    (hT : T.IsMWeaklyCompactOperator) : (S + T).IsMWeaklyCompactOperator :=
  fun _ hx hbdd ↦ squeeze_zero (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_add_le (S _) (T _)) (by simpa using (hS hx hbdd).add (hT hx hbdd))

/-- A scalar multiple of an M-weakly compact operator is M-weakly compact. -/
theorem IsMWeaklyCompactOperator.smul {T : E →L[ℝ] Y} (hT : T.IsMWeaklyCompactOperator) (c : ℝ) :
    (c • T).IsMWeaklyCompactOperator :=
  fun _ hx hbdd ↦ by simpa [norm_smul] using (hT hx hbdd).const_mul ‖c‖

/-- The negative of an M-weakly compact operator is M-weakly compact. -/
theorem IsMWeaklyCompactOperator.neg {T : E →L[ℝ] Y} (hT : T.IsMWeaklyCompactOperator) :
    (-T).IsMWeaklyCompactOperator := by
  simpa using hT.smul (-1)

/-- The difference of two M-weakly compact operators is M-weakly compact. -/
theorem IsMWeaklyCompactOperator.sub {S T : E →L[ℝ] Y} (hS : S.IsMWeaklyCompactOperator)
    (hT : T.IsMWeaklyCompactOperator) : (S - T).IsMWeaklyCompactOperator := by
  simpa only [sub_eq_add_neg] using hS.add hT.neg

end MWeaklyCompactOpLinearClosure

/-! ### 2. Collectively Weakly Compact Operator Families -/

section CollectivelyWeaklyCompact

section Basic

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A set `ℱ ⊆ X →L[ℝ] Y` is *collectively weakly compact* if the pooled unit-ball image
`⋃ T ∈ ℱ, T '' Metric.closedBall 0 1` is relatively weakly compact in `Y`. -/
def IsCollectivelyWeaklyCompact (ℱ : Set (X →L[ℝ] Y)) : Prop :=
  IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)))

/-- Unfolding lemma for `ContinuousLinearMap.IsCollectivelyWeaklyCompact`. -/
theorem isCollectivelyWeaklyCompact_def (ℱ : Set (X →L[ℝ] Y)) :
    IsCollectivelyWeaklyCompact ℱ ↔
      IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1))) :=
  Iff.rfl

/-- Equivalence unfolding `ContinuousLinearMap.IsCollectivelyWeaklyCompact`. -/
@[grind =]
theorem isCollectivelyWeaklyCompact_iff {ℱ : Set (X →L[ℝ] Y)} :
    IsCollectivelyWeaklyCompact ℱ ↔
      IsCompact (closure (toWeakSpace ℝ Y '' (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1))) :=
  Iff.rfl

/-- The empty operator set is collectively weakly compact. -/
@[simp]
theorem isCollectivelyWeaklyCompact_empty :
    IsCollectivelyWeaklyCompact (∅ : Set (X →L[ℝ] Y)) := by
  simp [isCollectivelyWeaklyCompact_def]

/-- Any subset of a collectively weakly compact operator set is collectively weakly compact. -/
theorem IsCollectivelyWeaklyCompact.mono {ℱ 𝒢 : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyWeaklyCompact ℱ) (hsub : 𝒢 ⊆ ℱ) : IsCollectivelyWeaklyCompact 𝒢 := by
  rw [isCollectivelyWeaklyCompact_iff] at hℱ ⊢
  exact hℱ.of_isClosed_subset isClosed_closure
    (closure_mono (image_mono (iUnion₂_mono' fun T hT ↦ ⟨T, hsub hT, Subset.rfl⟩)))

/-- The union of two collectively weakly compact operator sets is collectively weakly compact. -/
theorem IsCollectivelyWeaklyCompact.union {ℱ 𝒢 : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyWeaklyCompact ℱ) (h𝒢 : IsCollectivelyWeaklyCompact 𝒢) :
    IsCollectivelyWeaklyCompact (ℱ ∪ 𝒢) := by
  rw [isCollectivelyWeaklyCompact_iff] at hℱ h𝒢 ⊢
  rw [biUnion_union, image_union, closure_union]
  exact hℱ.union h𝒢

/-- Every collectively weakly compact family of operators is uniformly operator-norm bounded. -/
theorem IsCollectivelyWeaklyCompact.isBounded {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyWeaklyCompact ℱ) : Bornology.IsBounded ℱ := by
  have hAbdd : Bornology.IsBounded (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1) :=
    (isCollectivelyWeaklyCompact_iff.mp hℱ).isBounded_toWeakSpace_preimage.subset fun y hy ↦
      show toWeakSpace ℝ Y y ∈ closure (toWeakSpace ℝ Y '' _) from subset_closure ⟨y, hy, rfl⟩
  obtain ⟨R, hR⟩ := isBounded_iff_forall_norm_le.mp hAbdd
  refine isBounded_iff_forall_norm_le.mpr ⟨max R 0, fun T hT ↦ ?_⟩
  refine T.opNorm_le_bound (le_max_right R 0) fun x ↦ ?_
  rcases eq_or_ne ‖x‖ 0 with hx0 | hx0
  · exact ((T.le_opNorm x).trans_eq (by rw [hx0, mul_zero])).trans
      (mul_nonneg (le_max_right R 0) (norm_nonneg x))
  · have hxpos : 0 < ‖x‖ := (norm_nonneg x).lt_of_ne' hx0
    have hunit : ‖x‖⁻¹ • x ∈ Metric.closedBall (0 : X) 1 := mem_closedBall_zero_iff.mpr <| by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos), inv_mul_cancel₀ hx0]
    have hle : ‖T (‖x‖⁻¹ • x)‖ ≤ max R 0 :=
      (hR _ (mem_biUnion hT ⟨‖x‖⁻¹ • x, hunit, rfl⟩)).trans (le_max_left R 0)
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos),
      inv_mul_le_iff₀ hxpos, mul_comm] at hle
    exact hle

/-- Every collectively compact family of operators into a Banach space is collectively weakly
compact. -/
theorem IsCollectivelyCompact.isCollectivelyWeaklyCompact [CompleteSpace Y] {ℱ : Set (X →L[ℝ] Y)}
    (hℱ : IsCollectivelyCompact ℱ) : IsCollectivelyWeaklyCompact ℱ := by
  rw [isCollectivelyWeaklyCompact_iff]
  have hK : IsCompact (_root_.closure (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)) :=
    ((isCollectivelyCompact_iff ℱ).mp hℱ).closure.isCompact_of_isClosed isClosed_closure
  have hmap : IsCompact (toWeakSpaceCLM ℝ Y ''
      _root_.closure (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1)) :=
    hK.image (toWeakSpaceCLM ℝ Y).continuous
  have hcl : IsCompact (_root_.closure (toWeakSpaceCLM ℝ Y ''
      _root_.closure (⋃ T ∈ ℱ, (T : X → Y) '' Metric.closedBall 0 1))) := hmap.closure
  refine hcl.of_isClosed_subset isClosed_closure (closure_mono fun w hw ↦ ?_)
  obtain ⟨y, hy, rfl⟩ := hw
  exact ⟨y, subset_closure hy, rfl⟩

end Basic

section NormedCodomain

variable {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A singleton `{T}` is collectively weakly compact if and only if `T` is weakly compact. -/
@[simp]
theorem isCollectivelyWeaklyCompact_singleton_iff {T : X →L[ℝ] Y} :
    IsCollectivelyWeaklyCompact {T} ↔ T.IsWeaklyCompact := by
  simp [isCollectivelyWeaklyCompact_def, isWeaklyCompact_def]

end NormedCodomain

section OrderContinuousCodomain

variable {X F : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
  [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F] [CompleteSpace F]

/-- Every collectively semi-compact operator family into a Banach lattice with order-continuous
norm is collectively weakly compact. -/
theorem IsCollectivelySemiCompact.isCollectivelyWeaklyCompact_of_hasOrderContinuousNorm
    {ℱ : Set (X →L[ℝ] F)} (hℱ : IsCollectivelySemiCompact ℱ) :
    IsCollectivelyWeaklyCompact ℱ := by
  rw [isCollectivelyWeaklyCompact_iff]
  refine BanachLattice.isCompact_closure_toWeakSpace_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, _, hAu⟩ := isCollectivelySemiCompact_iff.mp hℱ ε hε
  refine ⟨Set.Icc (-u) u, ?_, hAu⟩
  have hK : IsCompact (toWeakSpace ℝ F '' Set.Icc (-u) u) :=
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm (-u) u
  rwa [hK.isClosed.closure_eq]

end OrderContinuousCodomain

end CollectivelyWeaklyCompact

/-! ### 3. Semi-Compactness, M-Weak Compactness, aDP, and AM-Compactness Bridges -/

section Bridges

private noncomputable def familySolidVal {E Y : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (ℱ : Set (E →L[ℝ] Y)) (x : E) : ℝ :=
  sSup ((fun p : (E →L[ℝ] Y) × E ↦ ‖p.1 p.2‖) '' (ℱ ×ˢ Set.Icc (-|x|) |x|))

private lemma familySolidVal_bddAbove {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E] [SeminormedAddCommGroup Y]
    [NormedSpace ℝ Y] {ℱ : Set (E →L[ℝ] Y)} {K : ℝ} (hK0 : 0 ≤ K) (hK : ∀ T ∈ ℱ, ‖T‖ ≤ K)
    (x : E) :
    BddAbove ((fun p : (E →L[ℝ] Y) × E ↦ ‖p.1 p.2‖) '' (ℱ ×ˢ Set.Icc (-|x|) |x|)) :=
  ⟨K * ‖x‖, by
    rintro _ ⟨⟨T, y⟩, ⟨hT, hy⟩, rfl⟩
    dsimp only
    exact (T.le_opNorm y).trans <| mul_le_mul (hK T hT)
      ((HasSolidNorm.solid ((sup_le hy.2 (neg_le.mp hy.1)).trans (le_abs_self _))).trans_eq
        (norm_abs_eq_norm x)) (norm_nonneg y) hK0⟩

private lemma exists_pos_solidApprox_of_isCollectivelyMWeaklyCompact {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℱ : Set (E →L[ℝ] Y)} (hne : ℱ.Nonempty) (hℱ_bdd : Bornology.IsBounded ℱ)
    (hℱ_mwc : IsCollectivelyMWeaklyCompact ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, 0 ≤ u ∧ ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ T ∈ ℱ,
      ∀ y ∈ Set.Icc (-|(|x| - u)⁺|) |(|x| - u)⁺|, ‖T y‖ ≤ ε := by
  obtain ⟨K₀, hK₀⟩ := isBounded_iff_forall_norm_le.mp hℱ_bdd
  let K : ℝ := max K₀ 0
  have hK0 : 0 ≤ K := le_max_right K₀ 0
  have hK : ∀ T ∈ ℱ, ‖T‖ ≤ K := fun T hT ↦ (hK₀ T hT).trans (le_max_left K₀ 0)
  have hprod_ne : ∀ x : E, (ℱ ×ˢ Set.Icc (-|x|) |x|).Nonempty :=
    fun x ↦ hne.prod ⟨0, neg_nonpos.mpr (abs_nonneg x), abs_nonneg x⟩
  have hρ_sub : ∀ x₁ x₂ : E, familySolidVal ℱ (x₁ + x₂) ≤
      familySolidVal ℱ x₁ + familySolidVal ℱ x₂ := fun x₁ x₂ ↦ by
    dsimp only [familySolidVal]
    refine csSup_le ((hprod_ne _).image _) ?_
    rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩
    dsimp only
    obtain ⟨hy₁_Icc, habs_rem⟩ := BanachLattice.abs_sub_inf_sup_neg (abs_nonneg x₁) y
    let y₁ : E := (y ⊓ |x₁|) ⊔ (-|x₁|)
    let y₂ : E := y - y₁
    have hy_abs : |y| ≤ |x₁| + |x₂| := (sup_le hy.2 (neg_le.mp hy.1)).trans (abs_add_le x₁ x₂)
    have hy₂_abs : |y₂| ≤ |x₂| := by
      dsimp [y₂]; rw [habs_rem]; exact sup_le (sub_le_iff_le_add'.mpr hy_abs) (abs_nonneg x₂)
    have hy₂_Icc : y₂ ∈ Set.Icc (-|x₂|) |x₂| :=
      ⟨neg_le.mp ((neg_le_abs y₂).trans hy₂_abs), (le_abs_self y₂).trans hy₂_abs⟩
    have hsplit : S y = S y₁ + S y₂ := by rw [← map_add]; congr 1; dsimp [y₂]; abel
    exact (hsplit ▸ norm_add_le (S y₁) (S y₂)).trans (add_le_add
      (le_csSup (familySolidVal_bddAbove hK0 hK x₁) ⟨(S, y₁), ⟨hS, hy₁_Icc⟩, rfl⟩)
      (le_csSup (familySolidVal_bddAbove hK0 hK x₂) ⟨(S, y₂), ⟨hS, hy₂_Icc⟩, rfl⟩))
  have hρ_mono : ∀ ⦃x₁ x₂ : E⦄, |x₁| ≤ |x₂| → familySolidVal ℱ x₁ ≤ familySolidVal ℱ x₂ :=
    fun _ x₂ h12 ↦ csSup_le ((hprod_ne _).image _) <| by
      rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩
      exact le_csSup (familySolidVal_bddAbove hK0 hK x₂)
        ⟨(S, y), ⟨hS, ⟨(neg_le_neg h12).trans hy.1, hy.2.trans h12⟩⟩, rfl⟩
  have hρ_cont : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, familySolidVal ℱ x ≤ C * ‖x‖ :=
    ⟨K, hK0, fun x ↦ csSup_le ((hprod_ne _).image _) <| by
      rintro _ ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩
      exact (S.le_opNorm y).trans <| mul_le_mul (hK S hS)
        ((HasSolidNorm.solid ((sup_le hy.2 (neg_le.mp hy.1)).trans (le_abs_self _))).trans_eq
          (norm_abs_eq_norm x)) (norm_nonneg y) hK0⟩
  have hρ_disj : ∀ d : ℕ → E,
      (∀ n, d n ∈ BanachLattice.solidHull (Metric.closedBall (0 : E) 1)) →
      BanachLattice.IsDisjointSeq d →
      Tendsto (fun n ↦ familySolidVal ℱ (d n)) atTop (𝓝 0) := fun d hd hdisj ↦ by
    have hρ0 : ∀ n, 0 ≤ familySolidVal ℱ (d n) := fun n ↦ by
      obtain ⟨S₀, hS₀⟩ := hne
      exact (norm_nonneg (S₀ 0)).trans (le_csSup (familySolidVal_bddAbove hK0 hK (d n))
        ⟨(S₀, 0), ⟨hS₀, neg_nonpos.mpr (abs_nonneg _), abs_nonneg _⟩, rfl⟩)
    rw [Metric.tendsto_nhds]; intro δ hδ
    by_contra hnot; rw [Filter.not_eventually] at hnot
    obtain ⟨sub, hsub_mono, hsub_ge⟩ := extraction_of_frequently_atTop hnot
    have hex_pair : ∀ k, ∃ S ∈ ℱ, ∃ y ∈ Set.Icc (-|d (sub k)|) |d (sub k)|,
        δ / 2 ≤ ‖S y‖ := fun k ↦ by
      have hk := hsub_ge k
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hρ0 (sub k)), not_lt] at hk
      obtain ⟨_, ⟨⟨S, y⟩, ⟨hS, hy⟩, rfl⟩, hy_gt⟩ := exists_lt_of_lt_csSup ((hprod_ne _).image _)
        (lt_of_lt_of_le (half_lt_self hδ) hk)
      exact ⟨S, hS, y, hy, hy_gt.le⟩
    choose S_k hS_k y_k hy_k hge_k using hex_pair
    have hy_disj : BanachLattice.IsDisjointSeq y_k := fun i j hij ↦ le_antisymm
      ((inf_le_inf (sup_le (hy_k i).2 (neg_le.mp (hy_k i).1))
        (sup_le (hy_k j).2 (neg_le.mp (hy_k j).1))).trans_eq (hdisj (hsub_mono.injective.ne hij)))
      (le_inf (abs_nonneg _) (abs_nonneg _))
    have hy_bdd : Bornology.IsBounded (range y_k) := isBounded_iff_forall_norm_le.mpr ⟨1, by
      rintro _ ⟨k, rfl⟩; obtain ⟨a, ha, hda⟩ := hd (sub k)
      exact (HasSolidNorm.solid ((sup_le (hy_k k).2 (neg_le.mp (hy_k k).1)).trans hda)).trans
        (mem_closedBall_zero_iff.mp ha)⟩
    obtain ⟨K₁, hK₁⟩ := eventually_atTop.mp (hℱ_mwc hy_disj hy_bdd (δ / 4) (by positivity))
    linarith [hge_k K₁, hK₁ K₁ le_rfl (S_k K₁) (hS_k K₁)]
  obtain ⟨r, x_fin, _, happrox⟩ := BanachLattice.exists_le_solidSeminorm_sub_posPart
    isBounded_closedBall hρ_sub hρ_mono hρ_cont hρ_disj hε
  let u : E := (4 : ℝ) ^ r • ∑ j : Fin r, |x_fin j|
  refine ⟨u, smul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _), ?_⟩
  intro x hx T hT y hy
  exact (le_csSup (familySolidVal_bddAbove hK0 hK ((|x| - u)⁺))
    ⟨(T, y), ⟨hT, hy⟩, rfl⟩).trans (happrox x hx)

/-- Every order-bounded M-weakly compact operator between real Banach lattices is semi-compact. -/
theorem IsOrderBoundedOperator.isSemiCompactOperator_of_isMWeaklyCompactOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {T : E →L[ℝ] F}
    (hOB : T.IsOrderBoundedOperator) (hMwc : T.IsMWeaklyCompactOperator) :
    T.IsSemiCompactOperator := by
  rw [← isCollectivelySemiCompact_singleton_iff]
  exact IsCollectivelyMWeaklyCompact.isCollectivelySemiCompact
    (isCollectivelyOrderBounded_singleton_iff.mpr hOB)
    (isCollectivelyMWeaklyCompact_singleton_iff.mpr hMwc)

/-- If `OrderedDual E` has order-continuous norm, every almost Dunford–Pettis operator out of `E`
is M-weakly compact. -/
theorem IsAlmostDunfordPettisOperator.isMWeaklyCompactOperator_of_hasOrderContinuousNorm_orderedDual
    {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E]
    [IsOrderedAddMonoid E] [PosSMulMono ℝ E] [HasSolidNorm E]
    [HasOrderContinuousNorm (OrderedDual E)]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y] {T : E →L[ℝ] Y}
    (hT : T.IsAlmostDunfordPettisOperator) : T.IsMWeaklyCompactOperator :=
  fun _ hx_disj hx_bdd ↦ hT hx_disj <|
   PaperLib.BanachLattice.tendsto_toWeakSpace_of_isDisjointSeq_of_hasOrderContinuousNorm_orderedDual
     hx_bdd hx_disj

/-- If `OrderedDual E` has order-continuous norm, every order-bounded almost Dunford–Pettis
operator `T : E →L[ℝ] F` is semi-compact. -/
theorem IsOrderBoundedOperator.isSemiCompactOperator_of_isAlmostDunfordPettisOperator {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [HasOrderContinuousNorm (OrderedDual E)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [HasSolidNorm F] {T : E →L[ℝ] F}
    (hOB : T.IsOrderBoundedOperator) (hADP : T.IsAlmostDunfordPettisOperator) :
    T.IsSemiCompactOperator :=
  hOB.isSemiCompactOperator_of_isMWeaklyCompactOperator
    hADP.isMWeaklyCompactOperator_of_hasOrderContinuousNorm_orderedDual

/-- Every M-weakly compact and AM-compact operator from a real Banach lattice into a real Banach
space is compact. -/
theorem IsMWeaklyCompactOperator.isCompactOperator_of_isAMCompactOperator {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    {T : E →L[ℝ] Y} (hMwc : T.IsMWeaklyCompactOperator) (hAM : T.IsAMCompactOperator) :
    IsCompactOperator T := by
  refine (isCompactOperator_iff_totallyBounded_image_closedBall (T : E →ₗ[ℝ] Y) one_pos).mpr ?_
  refine BanachLattice.totallyBounded_of_forall_subset_add_closedBall fun ε hε ↦ ?_
  obtain ⟨u, hu0, hu_approx⟩ := exists_pos_solidApprox_of_isCollectivelyMWeaklyCompact
    (singleton_nonempty T) isBounded_singleton (isCollectivelyMWeaklyCompact_singleton_iff.mpr hMwc)
    hε
  refine ⟨(T : E → Y) '' Set.Icc (-u) u, (hAM (-u) u).totallyBounded.subset subset_closure, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨hx_u_Icc, hx_rem⟩ := BanachLattice.abs_sub_inf_sup_neg hu0 x
  let x_u : E := (x ⊓ u) ⊔ (-u)
  have habs_eq : |x - x_u| = |(|x| - u)⁺| := by rw [hx_rem, abs_of_nonneg (posPart_nonneg _)]
  have hrem_mem : x - x_u ∈ Set.Icc (-|(|x| - u)⁺|) |(|x| - u)⁺| :=
    ⟨neg_le.mp ((neg_le_abs (x - x_u)).trans_eq habs_eq),
      (le_abs_self (x - x_u)).trans_eq habs_eq⟩
  exact ⟨T x_u, ⟨x_u, hx_u_Icc, rfl⟩, T (x - x_u),
    mem_closedBall_zero_iff.mpr (hu_approx x hx T rfl (x - x_u) hrem_mem),
    show T x_u + T (x - x_u) = T x by rw [← map_add, add_sub_cancel]⟩

/-- Every positive bounded linear operator into a Banach lattice with order-continuous norm is
order-weakly compact. -/
theorem isOrderWeaklyCompactOperator_of_nonneg_of_hasOrderContinuousNorm {E F : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : T.IsOrderWeaklyCompactOperator := by
  rw [isOrderWeaklyCompactOperator_iff_symm]
  intro u _
  have hmono : Monotone T := fun a b hab ↦ by
    have := hT (sub_nonneg.mpr hab)
    rwa [map_sub, sub_nonneg] at this
  have hsub : (T : E → F) '' Set.Icc (-u) u ⊆ Set.Icc (-T u) (T u) := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨(map_neg T u).symm ▸ hmono hx.1, hmono hx.2⟩
  have hK : IsCompact (toWeakSpace ℝ F '' Set.Icc (-T u) (T u)) :=
    isCompact_toWeakSpace_Icc_of_hasOrderContinuousNorm (-T u) (T u)
  exact hK.of_isClosed_subset isClosed_closure (closure_minimal (image_mono hsub) hK.isClosed)

/-- Every positive bounded linear operator from a Banach lattice with limited order intervals into a
Banach lattice with order-continuous norm is AM-compact. -/
theorem isAMCompactOperator_of_nonneg_of_hasLimitedOrderIntervals {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E] [BanachLattice.HasLimitedOrderIntervals E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F] [HasOrderContinuousNorm F] [CompleteSpace F]
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) : T.IsAMCompactOperator :=
  (isOrderWeaklyCompactOperator_of_nonneg_of_hasOrderContinuousNorm
    hT).isAMCompactOperator_of_hasLimitedOrderIntervals

/-- For a positive operator `T : E →L[ℝ] F`, the dual adjoint satisfies
`|OrderedDual.dualMap T ψ| ≤ OrderedDual.dualMap T |ψ|` for all `ψ : OrderedDual F`. -/
theorem abs_dualMap_le_dualMap_of_nonneg {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [Lattice F] [IsOrderedAddMonoid F]
    [PosSMulMono ℝ F] [HasSolidNorm F]
    {T : E →L[ℝ] F} (hT : ∀ ⦃x : E⦄, 0 ≤ x → 0 ≤ T x) (ψ : OrderedDual F) :
    |OrderedDual.dualMap T ψ| ≤ OrderedDual.dualMap T |ψ| :=
  (isOperatorModulus_self_of_nonneg hT).abs_dualMap_le ψ

end Bridges

/-! ### 4. Collective M-Weakly Compact Lattice Approximation and Dual-KB Criterion -/

section CollectiveMwcAndEAS

/-- **Uniform lattice truncation for collectively M-weakly compact families**: if
`ℱ : Set (E →L[ℝ] Y)` is norm-bounded and collectively M-weakly compact on a Banach lattice `E`,
then for every `ε > 0` there exists `u ≥ 0` in `E` such that `‖T ((|x| - u)⁺)‖ ≤ ε` for all
`x ∈ Metric.closedBall 0 1` and all `T ∈ ℱ`. -/
theorem exists_pos_sup_norm_posPart_le_of_isCollectivelyMWeaklyCompact {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {ℱ : Set (E →L[ℝ] Y)} (hℱ_bdd : Bornology.IsBounded ℱ)
    (hℱ_mwc : IsCollectivelyMWeaklyCompact ℱ) {ε : ℝ} (hε : 0 < ε) :
    ∃ u : E, 0 ≤ u ∧ ∀ x ∈ Metric.closedBall (0 : E) 1, ∀ T ∈ ℱ, ‖T ((|x| - u)⁺)‖ ≤ ε := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ _ _ hT ↦ hT.elim⟩
  · obtain ⟨u, hu0, hu_approx⟩ :=
      exists_pos_solidApprox_of_isCollectivelyMWeaklyCompact hne hℱ_bdd hℱ_mwc hε
    refine ⟨u, hu0, fun x hx T hT ↦ hu_approx x hx T hT ((|x| - u)⁺) ?_⟩
    exact ⟨(neg_nonpos.mpr (abs_nonneg _)).trans (posPart_nonneg _), le_abs_self _⟩

end CollectiveMwcAndEAS

end ContinuousLinearMap

namespace BanachLattice

section EASDualKBCriterion

/-- **Elbour–Afkir–Sabiri dual-KB criterion**: if `E` is a real Banach lattice, `Y` is a nontrivial
real normed space, and every compact operator `T : E →L[ℝ] Y` is almost M-weakly compact, then
`OrderedDual E` is a KB-space. -/
theorem isKBSpace_orderedDual_of_compact_subset_almostMWeaklyCompact {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [Lattice E] [IsOrderedAddMonoid E]
    [PosSMulMono ℝ E] [HasSolidNorm E] [CompleteSpace E]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [Nontrivial Y]
    (hcompact : ∀ T : E →L[ℝ] Y, IsCompactOperator T → T.IsAlmostMWeaklyCompactOperator) :
    IsKBSpace (OrderedDual E) := by
  rw [PaperLib.BanachLattice.isKBSpace_orderedDual_iff_forall_isDisjointSeq_tendsto_toWeakSpace]
  intro x hx_bdd hx_disj
  have h0 : (0 : WeakSpace ℝ E) = toWeakSpace ℝ E 0 := rfl
  rw [h0, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  intro f
  simp only [map_zero]
  obtain ⟨y₀, hy₀⟩ := exists_ne (0 : Y)
  have hy₀_norm : ‖y₀‖ ≠ 0 := norm_ne_zero_iff.mpr hy₀
  obtain ⟨g₀, _, hg₀_eval⟩ := exists_dual_vector ℝ y₀ hy₀_norm
  let T : E →L[ℝ] Y := f.smulRight y₀
  have hT_cpt : IsCompactOperator T := by
    refine (isCompactOperator_iff_isCompact_closure_image_closedBall
      (T : E →ₗ[ℝ] Y) zero_lt_one).mpr ?_
    have hK : IsCompact ((fun t : ℝ ↦ t • y₀) '' Metric.closedBall (0 : ℝ) ‖f‖) :=
      (isCompact_closedBall (0 : ℝ) ‖f‖).image (continuous_id.smul continuous_const)
    have hsub : (T : E → Y) '' Metric.closedBall 0 1 ⊆
        (fun t : ℝ ↦ t • y₀) '' Metric.closedBall (0 : ℝ) ‖f‖ := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨f z, mem_closedBall_zero_iff.mpr ?_, rfl⟩
      exact (f.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg f)
        (mem_closedBall_zero_iff.mp hz))
    exact hK.of_isClosed_subset isClosed_closure (closure_minimal hsub hK.isClosed)
  have hT_lim := hcompact T hT_cpt hx_disj hx_bdd (g := fun _ ↦ g₀) (g₀ := g₀) tendsto_const_nhds
  have heval (n : ℕ) : g₀ (T (x n)) = f (x n) * ‖y₀‖ := by
    change g₀ (f (x n) • y₀) = _
    rw [map_smul, smul_eq_mul, hg₀_eval]
    simp
  have hlim_mul : Tendsto (fun n ↦ f (x n) * ‖y₀‖) atTop (𝓝 0) :=
    hT_lim.congr heval
  simpa [hy₀_norm] using hlim_mul.div_const ‖y₀‖

end EASDualKBCriterion

end BanachLattice

end
