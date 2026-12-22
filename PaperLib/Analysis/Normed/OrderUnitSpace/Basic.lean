module

public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.Normed.Lp.ProdLp

import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Order-Unit Spaces and Adjunction Spaces

This module develops the foundational theory of Archimedean order-unit normed spaces
(`PaperLib.OrderUnitSpace.IsOrderUnitSpace`) and the canonical order-unit adjunction space
$\widetilde{X} = \mathbb{R} \oplus_1 X$ (`PaperLib.OrderUnitSpace.AdjunctionSpace`).

Given a real normed partially ordered vector space $V$ with translation-invariant order and
monotone real scalar multiplication, a nonnegative element $e \in V$ is an *order unit* inducing
the order-unit norm (`IsOrderUnitSpace V e`) when for every $v \in V$ and $r \ge 0$,
$$\|v\| \le r \iff -r e \le v \le r e.$$

## Main definitions

- `PaperLib.OrderUnitSpace.IsOrderUnitSpace`: typeclass characterizing real normed ordered vector
  spaces whose norm is the order-unit norm induced by `e`.
- `PaperLib.OrderUnitSpace.unitPos`, `PaperLib.OrderUnitSpace.unitOrderSphere`: the positive unit
  ball $\{u \in V : 0 \le u \le e\}$ and the order unit sphere $\{u \in V : 0 \le u,\ \|u\| = 1,\
  \|e - u\| = 1\}$.
- `PaperLib.OrderUnitSpace.AdjunctionSpace`, `PaperLib.OrderUnitSpace.AdjunctionSpace.unit`,
  `PaperLib.OrderUnitSpace.AdjunctionSpace.toLpₗᵢ`: the order-unit adjunction space
  $\widetilde{X} = \mathbb{R} \oplus_1 X$ equipped with the $\ell^1$ norm
  $\|(r, x)\| = |r| + \|x\|$ and ice-cream cone ordering $(r_1, x_1) \le (r_2, x_2) \iff
  \|x_2 - x_1\| \le r_2 - r_1$.

## Main results

- `PaperLib.OrderUnitSpace.isOrderUnitSpace_iff`,
  `PaperLib.OrderUnitSpace.neg_norm_smul_unit_le`, `PaperLib.OrderUnitSpace.le_norm_smul_unit`,
  `PaperLib.OrderUnitSpace.norm_le_of_nonneg_of_le`,
  `PaperLib.OrderUnitSpace.norm_le_max_of_le_of_le`,
  `PaperLib.OrderUnitSpace.le_zero_of_forall_pos_le_smul`, `PaperLib.OrderUnitSpace.archimedean`,
  `PaperLib.OrderUnitSpace.isClosed_nonneg`, `PaperLib.OrderUnitSpace.orderClosedTopology`,
  `PaperLib.OrderUnitSpace.norm_unit_le_one`, `PaperLib.OrderUnitSpace.norm_unit`,
  `PaperLib.OrderUnitSpace.unit_pos`, `PaperLib.OrderUnitSpace.norm_eq_sInf`: the order-unit norm,
  Archimedean cancellation, cone-closedness, unit normalization, and Minkowski gauge calculus.
- `PaperLib.OrderUnitSpace.mem_unitPos_iff_le`,
  `PaperLib.OrderUnitSpace.unitOrderSphere_subset_unitPos`,
  `PaperLib.OrderUnitSpace.sub_mem_unitOrderSphere`: positive unit ball and order unit sphere
  properties.
- `PaperLib.OrderUnitSpace.instIsOrderUnitSpaceReal`,
  `PaperLib.OrderUnitSpace.instIsOrderUnitSpaceSelfAdjoint`: canonical order-unit space instances
  on `ℝ` and on the self-adjoint part `selfAdjoint A` of a unital C⋆-algebra `A`.
- `PaperLib.OrderUnitSpace.AdjunctionSpace.instIsOrderUnitSpace`,
  `PaperLib.OrderUnitSpace.AdjunctionSpace.instCompleteSpace`: order-unit structure and
  completeness of `AdjunctionSpace X`.

## References

- R. V. Kadison, *A representation theory for commutative topological algebra*, Mem. Amer. Math.
  Soc. **7** (1951), DOI `10.1090/memo/0007`.
- E. M. Alfsen, *Compact Convex Sets and Boundary Integrals*, Springer, 1971,
  DOI `10.1007/978-3-642-65009-3`.
- E. M. Alfsen and F. W. Shultz, *State Spaces of Operator Algebras*, Birkhäuser, 2001,
  DOI `10.1007/978-1-4612-0147-2`.
- E. M. Alfsen and F. W. Shultz, *Geometry of State Spaces of Operator Algebras*, Birkhäuser, 2003,
  DOI `10.1007/978-1-4612-0019-2`.
- K. R. Goodearl, *Partially Ordered Abelian Groups with Interpolation*, Amer. Math. Soc., 2010,
  DOI `10.1090/surv/020`.
* Anil Kumar Karn, *Projections in an order unit space and orthogonality*, arXiv:2410.07623
  (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Metric Set Topology

namespace PaperLib.OrderUnitSpace

/-! ### Order-Unit Spaces and Order-Unit Calculus -/

/-- An *order-unit space* is a real normed partially ordered vector space `(V, ≤)` with
translation-invariant addition and monotone scalar multiplication equipped with a nonnegative order
unit `e : V` whose order interval `[-r • e, r • e]` characterizes the closed ball of radius
`r ≥ 0`. -/
class IsOrderUnitSpace (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) : Prop where
  /-- The order unit `e` is nonnegative. -/
  unit_nonneg : 0 ≤ e
  /-- The closed ball of radius `r ≥ 0` coincides with the order interval `[-r • e, r • e]`. -/
  norm_le_iff : ∀ (v : V) {r : ℝ}, 0 ≤ r → (‖v‖ ≤ r ↔ -(r • e) ≤ v ∧ v ≤ r • e)

/-- Logical equivalence unfolding `IsOrderUnitSpace`. -/
theorem isOrderUnitSpace_iff (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] (e : V) :
    IsOrderUnitSpace V e ↔
      0 ≤ e ∧ ∀ (v : V) {r : ℝ}, 0 ≤ r → (‖v‖ ≤ r ↔ -(r • e) ≤ v ∧ v ≤ r • e) :=
  ⟨fun h ↦ ⟨h.unit_nonneg, h.norm_le_iff⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

section OrderUnitCalculus

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
  [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V} [IsOrderUnitSpace V e]

/-- Lower order-unit bound `-(‖v‖ • e) ≤ v` for any element `v` of an order-unit space. -/
theorem neg_norm_smul_unit_le (v : V) : -(‖v‖ • e) ≤ v :=
  ((IsOrderUnitSpace.norm_le_iff (e := e) v (norm_nonneg v)).mp le_rfl).1

/-- Upper order-unit bound `v ≤ ‖v‖ • e` for any element `v` of an order-unit space. -/
theorem le_norm_smul_unit (v : V) : v ≤ ‖v‖ • e :=
  ((IsOrderUnitSpace.norm_le_iff (e := e) v (norm_nonneg v)).mp le_rfl).2

include e in
/-- Monotonicity of the order-unit norm on the positive cone: `0 ≤ u ≤ v → ‖u‖ ≤ ‖v‖`. -/
theorem norm_le_of_nonneg_of_le {u v : V} (hu : 0 ≤ u) (huv : u ≤ v) : ‖u‖ ≤ ‖v‖ := by
  refine (IsOrderUnitSpace.norm_le_iff (e := e) u (norm_nonneg v)).mpr
    ⟨?_, huv.trans (le_norm_smul_unit v)⟩
  have h0 : 0 ≤ ‖v‖ • e := smul_nonneg (norm_nonneg v) (IsOrderUnitSpace.unit_nonneg (e := e))
  exact (neg_nonpos.mpr h0).trans hu

include e in
/-- Two-sided order interval norm bound: `a ≤ v ≤ b → ‖v‖ ≤ max ‖a‖ ‖b‖`. -/
theorem norm_le_max_of_le_of_le {a v b : V} (hav : a ≤ v) (hvb : v ≤ b) :
    ‖v‖ ≤ max ‖a‖ ‖b‖ := by
  set m : ℝ := max ‖a‖ ‖b‖
  have hm : 0 ≤ m := (norm_nonneg a).trans (le_max_left _ _)
  have he0 : 0 ≤ e := IsOrderUnitSpace.unit_nonneg (e := e)
  refine (IsOrderUnitSpace.norm_le_iff (e := e) v hm).mpr ⟨?_, ?_⟩
  · have ha : ‖a‖ • e ≤ m • e := smul_le_smul_of_nonneg_right (le_max_left _ _) he0
    exact (neg_le_neg ha).trans ((neg_norm_smul_unit_le a).trans hav)
  · have hb : ‖b‖ • e ≤ m • e := smul_le_smul_of_nonneg_right (le_max_right _ _) he0
    exact hvb.trans ((le_norm_smul_unit b).trans hb)

include e in
/-- The positive cone `{v : V | 0 ≤ v}` of an order-unit space is norm-closed. -/
theorem isClosed_nonneg : IsClosed {v : V | 0 ≤ v} := by
  have heq : {v : V | 0 ≤ v} = {v : V | ‖(2 : ℝ) • v - ‖v‖ • e‖ ≤ ‖v‖} := by
    ext v
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq,
      IsOrderUnitSpace.norm_le_iff (e := e) ((2 : ℝ) • v - ‖v‖ • e) (norm_nonneg v)]
    have hupper : (2 : ℝ) • v - ‖v‖ • e ≤ ‖v‖ • e := by
      rw [sub_le_iff_le_add, ← two_smul ℝ (‖v‖ • e)]
      exact smul_le_smul_of_nonneg_left (le_norm_smul_unit v) zero_le_two
    refine ⟨fun hv ↦ ⟨?_, hupper⟩, fun ⟨hlower, _⟩ ↦ ?_⟩
    · rw [← sub_nonneg, sub_neg_eq_add, sub_add_cancel]
      exact smul_nonneg zero_le_two hv
    · rw [← sub_nonneg, sub_neg_eq_add, sub_add_cancel] at hlower
      calc
        0 = (2 : ℝ)⁻¹ • (0 : V) := (smul_zero _).symm
        _ ≤ (2 : ℝ)⁻¹ • ((2 : ℝ) • v) := smul_le_smul_of_nonneg_left hlower (by positivity)
        _ = v := by rw [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  rw [heq]
  have hcont : Continuous (fun v : V ↦ ‖(2 : ℝ) • v - ‖v‖ • e‖) :=
    ((continuous_const_smul (2 : ℝ)).sub (continuous_norm.smul continuous_const)).norm
  exact isClosed_le hcont continuous_norm

include e in
/-- Every order-unit space carries `OrderClosedTopology V`. -/
theorem orderClosedTopology : OrderClosedTopology V :=
  ⟨isClosed_le_of_isClosed_nonneg (isClosed_nonneg (e := e))⟩

/-- Infinitesimal order-unit cancellation: if `v ≤ ε • e` for every `ε > 0`, then `v ≤ 0`. -/
theorem le_zero_of_forall_pos_le_smul {v : V} (hv : ∀ ε : ℝ, 0 < ε → v ≤ ε • e) : v ≤ 0 := by
  have hclosed : OrderClosedTopology V := orderClosedTopology (e := e)
  have hle : ∀ n : ℕ, v ≤ ((n + 1 : ℕ) : ℝ)⁻¹ • e :=
    fun n ↦ hv _ (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos n)))
  have htend : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ • e) atTop (𝓝 (0 : V)) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
    simpa only [zero_smul] using hinv.smul_const e
  exact le_of_tendsto_of_tendsto tendsto_const_nhds htend (Eventually.of_forall hle)

include e in
/-- Archimedean property: if `(n : ℝ) • x ≤ y` for all positive integers `n`, then `x ≤ 0`. -/
theorem archimedean {x y : V} (h : ∀ n : ℕ, 0 < n → (n : ℝ) • x ≤ y) : x ≤ 0 := by
  refine le_zero_of_forall_pos_le_smul (e := e) fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (‖y‖ / ε)
  have hk_pos : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos k)
  have hdiv : ‖y‖ / ε < (k + 1 : ℕ) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact hk.trans (lt_add_one (k : ℝ))
  have hmul : ((k + 1 : ℕ) : ℝ)⁻¹ * ‖y‖ ≤ ε := by
    rw [inv_mul_le_iff₀ hk_pos]
    exact ((div_lt_iff₀ hε).mp hdiv).le
  have hstep : ((k + 1 : ℕ) : ℝ) • x ≤ ‖y‖ • e :=
    (h (k + 1) (Nat.succ_pos k)).trans (le_norm_smul_unit y)
  calc
    x = ((k + 1 : ℕ) : ℝ)⁻¹ • (((k + 1 : ℕ) : ℝ) • x) := by
      rw [smul_smul, inv_mul_cancel₀ hk_pos.ne', one_smul]
    _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ • (‖y‖ • e) :=
      smul_le_smul_of_nonneg_left hstep (inv_nonneg.mpr hk_pos.le)
    _ = (((k + 1 : ℕ) : ℝ)⁻¹ * ‖y‖) • e := smul_smul _ _ _
    _ ≤ ε • e := smul_le_smul_of_nonneg_right hmul (IsOrderUnitSpace.unit_nonneg (e := e))

/-- The order unit `e` satisfies `‖e‖ ≤ 1`. -/
theorem norm_unit_le_one : ‖e‖ ≤ 1 := by
  refine (IsOrderUnitSpace.norm_le_iff (e := e) e zero_le_one).mpr ⟨?_, ?_⟩
  · rw [one_smul]
    have he0 : 0 ≤ e := IsOrderUnitSpace.unit_nonneg (e := e)
    exact (neg_nonpos.mpr he0).trans he0
  · rw [one_smul]

/-- In any nontrivial order-unit space, the order unit `e` has norm `‖e‖ = 1`. -/
theorem norm_unit [Nontrivial V] : ‖e‖ = 1 := by
  refine le_antisymm (norm_unit_le_one (e := e)) ?_
  by_contra! hlt
  have hpos : 0 < 1 - ‖e‖ := sub_pos.mpr hlt
  have hle : (1 - ‖e‖) • e ≤ 0 := by
    rw [sub_smul, one_smul, sub_nonpos]
    exact le_norm_smul_unit e
  have he0 : e ≤ 0 := by
    calc
      e = (1 - ‖e‖)⁻¹ • ((1 - ‖e‖) • e) := by
        rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
      _ ≤ (1 - ‖e‖)⁻¹ • (0 : V) := smul_le_smul_of_nonneg_left hle (inv_nonneg.mpr hpos.le)
      _ = 0 := smul_zero _
  have he_eq : e = 0 := le_antisymm he0 (IsOrderUnitSpace.unit_nonneg (e := e))
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  have hv0 : v = 0 := by
    have h1 := neg_norm_smul_unit_le (e := e) v
    have h2 := le_norm_smul_unit (e := e) v
    rw [he_eq, smul_zero] at h1 h2
    rw [neg_zero] at h1
    exact le_antisymm h2 h1
  exact hv hv0

/-- In any nontrivial order-unit space, the order unit `e` is strictly positive (`0 < e`). -/
theorem unit_pos [Nontrivial V] : 0 < e := by
  refine lt_of_le_of_ne (IsOrderUnitSpace.unit_nonneg (e := e)) ?_
  intro he
  have h1 : ‖e‖ = 1 := norm_unit (e := e)
  rw [← he, norm_zero] at h1
  exact zero_ne_one h1

/-- Minkowski gauge formula: `‖v‖ = sInf {r : ℝ | 0 < r ∧ -(r • e) ≤ v ∧ v ≤ r • e}`. -/
theorem norm_eq_sInf (v : V) : ‖v‖ = sInf {r : ℝ | 0 < r ∧ -(r • e) ≤ v ∧ v ≤ r • e} := by
  let S : Set ℝ := {r : ℝ | 0 < r ∧ -(r • e) ≤ v ∧ v ≤ r • e}
  have hmem_add : ∀ {ε : ℝ}, 0 < ε → ‖v‖ + ε ∈ S := by
    intro ε hε
    have hpos : 0 < ‖v‖ + ε := by positivity [norm_nonneg v]
    obtain ⟨h1, h2⟩ := (IsOrderUnitSpace.norm_le_iff (e := e) v hpos.le).mp (by linarith)
    exact ⟨hpos, h1, h2⟩
  have hS_ne : S.Nonempty := ⟨‖v‖ + 1, hmem_add zero_lt_one⟩
  have hS_lb : ∀ r ∈ S, ‖v‖ ≤ r :=
    fun r ⟨hr, h1, h2⟩ ↦ (IsOrderUnitSpace.norm_le_iff (e := e) v hr.le).mpr ⟨h1, h2⟩
  refine le_antisymm (le_csInf hS_ne hS_lb) ?_
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  exact csInf_le ⟨‖v‖, hS_lb⟩ (hmem_add hε)

end OrderUnitCalculus

/-! ### Positive Unit Ball and Order Unit Sphere -/

/-- The positive unit ball `{u : V | 0 ≤ u ∧ ‖u‖ ≤ 1}` in a normed ordered space. -/
@[expose] def unitPos (V : Type*) [NormedAddCommGroup V] [LE V] : Set V :=
  {u : V | 0 ≤ u ∧ ‖u‖ ≤ 1}

/-- Equational unfolding of `unitPos`. -/
theorem unitPos_def (V : Type*) [NormedAddCommGroup V] [LE V] :
    unitPos V = {u : V | 0 ≤ u ∧ ‖u‖ ≤ 1} := rfl

/-- Membership characterization for `unitPos`. -/
@[simp, grind =]
theorem mem_unitPos_iff {V : Type*} [NormedAddCommGroup V] [LE V] {u : V} :
    u ∈ unitPos V ↔ 0 ≤ u ∧ ‖u‖ ≤ 1 := Iff.rfl

/-- In an order-unit space `(V, e)`, `unitPos V` coincides with the order interval `[0, e]`. -/
theorem mem_unitPos_iff_le {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V} [IsOrderUnitSpace V e] {u : V} :
    u ∈ unitPos V ↔ 0 ≤ u ∧ u ≤ e := by
  rw [mem_unitPos_iff, and_congr_right_iff]
  intro hu
  rw [IsOrderUnitSpace.norm_le_iff (e := e) u zero_le_one, one_smul]
  exact and_iff_right ((neg_nonpos.mpr (IsOrderUnitSpace.unit_nonneg (e := e))).trans hu)

/-- The order unit `e` belongs to `unitPos V`. -/
theorem unit_mem_unitPos {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [PartialOrder V]
    [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V} [IsOrderUnitSpace V e] :
    e ∈ unitPos V :=
  ⟨IsOrderUnitSpace.unit_nonneg (e := e), norm_unit_le_one (e := e)⟩

/-- The order unit sphere `{u : V | 0 ≤ u ∧ ‖u‖ = 1 ∧ ‖e - u‖ = 1}` relative to `e : V`. -/
@[expose] def unitOrderSphere (V : Type*) [NormedAddCommGroup V] [LE V] (e : V) : Set V :=
  {u : V | 0 ≤ u ∧ ‖u‖ = 1 ∧ ‖e - u‖ = 1}

/-- Equational unfolding of `unitOrderSphere`. -/
theorem unitOrderSphere_def (V : Type*) [NormedAddCommGroup V] [LE V] (e : V) :
    unitOrderSphere V e = {u : V | 0 ≤ u ∧ ‖u‖ = 1 ∧ ‖e - u‖ = 1} := rfl

/-- Membership characterization for `unitOrderSphere`. -/
@[grind =]
theorem mem_unitOrderSphere_iff {V : Type*} [NormedAddCommGroup V] [LE V] {e u : V} :
    u ∈ unitOrderSphere V e ↔ 0 ≤ u ∧ ‖u‖ = 1 ∧ ‖e - u‖ = 1 := Iff.rfl

/-- Every element of `unitOrderSphere V e` lies in `unitPos V`. -/
theorem unitOrderSphere_subset_unitPos {V : Type*} [NormedAddCommGroup V] [LE V] {e : V} :
    unitOrderSphere V e ⊆ unitPos V :=
  fun _ hu ↦ ⟨hu.1, hu.2.1.le⟩

/-- Involution symmetry `u ↦ e - u` on `unitOrderSphere V e` in an order-unit space. -/
theorem sub_mem_unitOrderSphere {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V}
    [IsOrderUnitSpace V e] {u : V} (hu : u ∈ unitOrderSphere V e) :
    e - u ∈ unitOrderSphere V e := by
  have hue : u ≤ e := ((mem_unitPos_iff_le (e := e)).mp (unitOrderSphere_subset_unitPos hu)).2
  refine ⟨sub_nonneg.mpr hue, hu.2.2, ?_⟩
  rw [sub_sub_cancel]
  exact hu.2.1

/-- Equivalence form of involution symmetry on `unitOrderSphere V e`. -/
theorem sub_mem_unitOrderSphere_iff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [PartialOrder V] [IsOrderedAddMonoid V] [IsOrderedModule ℝ V] {e : V}
    [IsOrderUnitSpace V e] {u : V} :
    e - u ∈ unitOrderSphere V e ↔ u ∈ unitOrderSphere V e :=
  ⟨fun h ↦ sub_sub_cancel e u ▸ sub_mem_unitOrderSphere h, sub_mem_unitOrderSphere⟩

/-! ### Canonical Instances on `ℝ` and `selfAdjoint A` -/

/-- The real line `ℝ` with order unit `1` is an order-unit space. -/
instance instIsOrderUnitSpaceReal : IsOrderUnitSpace ℝ (1 : ℝ) where
  unit_nonneg := zero_le_one
  norm_le_iff v _ := by rw [Real.norm_eq_abs, abs_le]; simp

/-- Translation-invariant ordered additive monoid structure on `selfAdjoint A`. -/
scoped instance instIsOrderedAddMonoidSelfAdjoint {A : Type*} [NonUnitalRing A]
    [PartialOrder A] [StarRing A] [StarOrderedRing A] : IsOrderedAddMonoid (selfAdjoint A) where
  add_le_add_left (a b : selfAdjoint A) (h : a ≤ b) (c : selfAdjoint A) :=
    show (a : A) + (c : A) ≤ (b : A) + (c : A) from
      _root_.add_le_add_left (show (a : A) ≤ (b : A) from h) (c : A)

/-- Ordered module structure on `selfAdjoint A` over a trivially starred ordered ring `R`. -/
scoped instance instIsOrderedModuleSelfAdjoint {R A : Type*} [Ring R]
    [PartialOrder R] [StarRing R] [StarOrderedRing R] [TrivialStar R] [NonUnitalRing A]
    [PartialOrder A] [StarRing A] [StarOrderedRing A] [Module R A] [StarModule R A]
    [IsScalarTower R A A] [SMulCommClass R A A] : IsOrderedModule R (selfAdjoint A) :=
  IsOrderedModule.of_smul_nonneg fun (r : R) (hr : 0 ≤ r) (x : selfAdjoint A) (hx : 0 ≤ x) ↦ by
    have hrx : (0 : A) ≤ r • (x : A) := smul_nonneg hr (Subtype.coe_le_coe.mpr hx)
    exact Subtype.coe_le_coe.mpr hrx

/-- The self-adjoint part `selfAdjoint A` of a unital C⋆-algebra `A` with order unit `1` is an
order-unit space. -/
instance instIsOrderUnitSpaceSelfAdjoint {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsOrderUnitSpace (selfAdjoint A) (1 : selfAdjoint A) where
  unit_nonneg := Subtype.coe_le_coe.mpr (zero_le_one : (0 : A) ≤ 1)
  norm_le_iff v {r} hr := by
    change ‖(v : A)‖ ≤ r ↔ -(r • (1 : A)) ≤ (v : A) ∧ (v : A) ≤ r • (1 : A)
    rw [← Algebra.algebraMap_eq_smul_one]
    refine ⟨fun hvr ↦ ⟨?_, ?_⟩, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · have h1 := IsSelfAdjoint.neg_algebraMap_norm_le_self (v : A) v.property
      rw [Algebra.algebraMap_eq_smul_one] at h1 ⊢
      have h2 : ‖(v : A)‖ • (1 : A) ≤ r • (1 : A) := smul_le_smul_of_nonneg_right hvr zero_le_one
      exact (neg_le_neg h2).trans h1
    · have h1 := IsSelfAdjoint.le_algebraMap_norm_self (v : A) v.property
      rw [Algebra.algebraMap_eq_smul_one] at h1 ⊢
      exact h1.trans (smul_le_smul_of_nonneg_right hvr zero_le_one)
    · have hmax := IsSelfAdjoint.norm_le_max_of_le_of_le hlo hhi v.property
      rw [Algebra.algebraMap_eq_smul_one] at hmax
      have h1sq : ‖(1 : A)‖ * ‖(1 : A)‖ = ‖(1 : A)‖ := by
        simpa using (CStarRing.norm_star_mul_self (x := (1 : A))).symm
      have h1le : ‖(1 : A)‖ ≤ 1 := by nlinarith [norm_nonneg (1 : A)]
      have hnorm : ‖r • (1 : A)‖ ≤ r := by
        calc
          ‖r • (1 : A)‖ ≤ ‖r‖ * ‖(1 : A)‖ := norm_smul_le r (1 : A)
          _ ≤ r * 1 := by
            rw [Real.norm_of_nonneg hr]
            exact mul_le_mul_of_nonneg_left h1le hr
          _ = r := mul_one r
      rw [norm_neg] at hmax
      exact hmax.trans (max_le hnorm hnorm)

/-! ### Order-Unit Adjunction Space `ℝ ⊕₁ X` -/

/-- The order-unit adjunction space $\widetilde{X} = \mathbb{R} \oplus_1 X$ associated with a real
normed space `X`, equipped with the $\ell^1$ norm $\|(r, x)\| = |r| + \|x\|$ and the ice-cream
cone order $(r_1, x_1) \le (r_2, x_2) \iff \|x_2 - x_1\| \le r_2 - r_1$. -/
@[ext]
structure AdjunctionSpace (X : Type*) where
  /-- The scalar coordinate in `ℝ`. -/
  fst : ℝ
  /-- The vector coordinate in `X`. -/
  snd : X

/-- First projection of `AdjunctionSpace.mk`. -/
@[simp]
theorem AdjunctionSpace.mk_fst {X : Type*} (r : ℝ) (x : X) :
    (⟨r, x⟩ : AdjunctionSpace X).fst = r := rfl

/-- Second projection of `AdjunctionSpace.mk`. -/
@[simp]
theorem AdjunctionSpace.mk_snd {X : Type*} (r : ℝ) (x : X) :
    (⟨r, x⟩ : AdjunctionSpace X).snd = x := rfl

/-- Eta expansion for `AdjunctionSpace`. -/
@[simp]
theorem AdjunctionSpace.eta {X : Type*} (u : AdjunctionSpace X) :
    (⟨u.fst, u.snd⟩ : AdjunctionSpace X) = u := rfl

/-- Additive commutative group structure on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instAddCommGroup {X : Type*} [AddCommGroup X] :
    AddCommGroup (AdjunctionSpace X) where
  zero := ⟨0, 0⟩
  add u v := ⟨u.fst + v.fst, u.snd + v.snd⟩
  neg u := ⟨-u.fst, -u.snd⟩
  sub u v := ⟨u.fst - v.fst, u.snd - v.snd⟩
  nsmul n u := ⟨n • u.fst, n • u.snd⟩
  zsmul z u := ⟨z • u.fst, z • u.snd⟩
  add_assoc u v w := by ext <;> exact add_assoc _ _ _
  zero_add u := by ext <;> exact zero_add _
  add_zero u := by ext <;> exact add_zero _
  nsmul_zero u := by ext <;> exact zero_nsmul _
  nsmul_succ n u := by ext <;> exact succ_nsmul _ _
  sub_eq_add_neg u v := by ext <;> exact sub_eq_add_neg _ _
  zsmul_zero' u := by ext <;> exact zero_zsmul _
  zsmul_succ' n u := by
    ext
    · change ((n + 1 : ℕ) : ℤ) • u.fst = (n : ℤ) • u.fst + u.fst
      rw [natCast_zsmul, succ_nsmul, natCast_zsmul]
    · change ((n + 1 : ℕ) : ℤ) • u.snd = (n : ℤ) • u.snd + u.snd
      rw [natCast_zsmul, succ_nsmul, natCast_zsmul]
  zsmul_neg' n u := by
    ext
    · exact negSucc_zsmul u.fst n
    · change Int.negSucc n • u.snd = -(((n + 1 : ℕ) : ℤ) • u.snd)
      rw [natCast_zsmul]
      exact negSucc_zsmul u.snd n
  neg_add_cancel u := by ext <;> exact neg_add_cancel _
  add_comm u v := by ext <;> exact add_comm _ _

/-- First coordinate of `0` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.zero_fst {X : Type*} [AddCommGroup X] :
    (0 : AdjunctionSpace X).fst = 0 := rfl

/-- Second coordinate of `0` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.zero_snd {X : Type*} [AddCommGroup X] :
    (0 : AdjunctionSpace X).snd = 0 := rfl

/-- First coordinate of `u + v` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.add_fst {X : Type*} [AddCommGroup X] (u v : AdjunctionSpace X) :
    (u + v).fst = u.fst + v.fst := rfl

/-- Second coordinate of `u + v` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.add_snd {X : Type*} [AddCommGroup X] (u v : AdjunctionSpace X) :
    (u + v).snd = u.snd + v.snd := rfl

/-- First coordinate of `-u` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.neg_fst {X : Type*} [AddCommGroup X] (u : AdjunctionSpace X) :
    (-u).fst = -u.fst := rfl

/-- Second coordinate of `-u` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.neg_snd {X : Type*} [AddCommGroup X] (u : AdjunctionSpace X) :
    (-u).snd = -u.snd := rfl

/-- First coordinate of `u - v` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.sub_fst {X : Type*} [AddCommGroup X] (u v : AdjunctionSpace X) :
    (u - v).fst = u.fst - v.fst := rfl

/-- Second coordinate of `u - v` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.sub_snd {X : Type*} [AddCommGroup X] (u v : AdjunctionSpace X) :
    (u - v).snd = u.snd - v.snd := rfl

/-- Real vector space structure on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instModule {X : Type*} [AddCommGroup X] [Module ℝ X] :
    Module ℝ (AdjunctionSpace X) where
  smul c u := ⟨c * u.fst, c • u.snd⟩
  one_smul u := by
    ext
    · exact one_mul _
    · exact one_smul _ _
  mul_smul c d u := by
    ext
    · exact mul_assoc _ _ _
    · exact mul_smul _ _ _
  smul_zero c := by
    ext
    · exact mul_zero _
    · exact smul_zero _
  smul_add c u v := by
    ext
    · exact mul_add _ _ _
    · exact smul_add _ _ _
  add_smul c d u := by
    ext
    · exact add_mul _ _ _
    · exact add_smul _ _ _
  zero_smul u := by
    ext
    · exact zero_mul _
    · exact zero_smul _ _

/-- First coordinate of `c • u` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.smul_fst {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : ℝ) (u : AdjunctionSpace X) : (c • u).fst = c * u.fst := rfl

/-- Second coordinate of `c • u` in `AdjunctionSpace X`. -/
@[simp, grind =]
theorem AdjunctionSpace.smul_snd {X : Type*} [AddCommGroup X] [Module ℝ X]
    (c : ℝ) (u : AdjunctionSpace X) : (c • u).snd = c • u.snd := rfl

/-- The $\ell^1$-sum norm `‖u‖ = |u.fst| + ‖u.snd‖` on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instNorm {X : Type*} [Norm X] : Norm (AdjunctionSpace X) where
  norm u := |u.fst| + ‖u.snd‖

/-- Defining formula `‖u‖ = |u.fst| + ‖u.snd‖` for the norm on `AdjunctionSpace X`. -/
@[grind =]
theorem AdjunctionSpace.norm_def {X : Type*} [Norm X] (u : AdjunctionSpace X) :
    ‖u‖ = |u.fst| + ‖u.snd‖ := rfl

/-- Normed additive commutative group structure on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instNormedAddCommGroup {X : Type*} [NormedAddCommGroup X] :
    NormedAddCommGroup (AdjunctionSpace X) where
  toAddCommGroup := AdjunctionSpace.instAddCommGroup
  toNorm := AdjunctionSpace.instNorm
  dist u v := |u.fst - v.fst| + ‖u.snd - v.snd‖
  dist_self u := by simp
  dist_comm u v := by simp only [abs_sub_comm, norm_sub_rev]
  dist_triangle u v w := by
    have h1 : |u.fst - w.fst| ≤ |u.fst - v.fst| + |v.fst - w.fst| := abs_sub_le _ _ _
    have h2 : ‖u.snd - w.snd‖ ≤ ‖u.snd - v.snd‖ + ‖v.snd - w.snd‖ := by
      simpa only [dist_eq_norm] using dist_triangle u.snd v.snd w.snd
    linarith
  eq_of_dist_eq_zero {u v} h := by
    have h1 : |u.fst - v.fst| = 0 :=
      le_antisymm (by linarith [norm_nonneg (u.snd - v.snd)]) (abs_nonneg _)
    have h2 : ‖u.snd - v.snd‖ = 0 :=
      le_antisymm (by linarith [abs_nonneg (u.fst - v.fst)]) (norm_nonneg _)
    exact AdjunctionSpace.ext (sub_eq_zero.mp (abs_eq_zero.mp h1))
      (sub_eq_zero.mp (norm_eq_zero.mp h2))
  dist_eq u v := by
    rw [AdjunctionSpace.norm_def, AdjunctionSpace.add_fst, AdjunctionSpace.add_snd,
      AdjunctionSpace.neg_fst, AdjunctionSpace.neg_snd, abs_sub_comm, norm_sub_rev,
      sub_eq_add_neg, sub_eq_add_neg, add_comm v.fst (-u.fst), add_comm v.snd (-u.snd)]

/-- Real normed vector space structure on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instNormedSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : NormedSpace ℝ (AdjunctionSpace X) where
  toModule := AdjunctionSpace.instModule
  norm_smul_le c u := by
    rw [AdjunctionSpace.norm_def, AdjunctionSpace.norm_def, AdjunctionSpace.smul_fst,
      AdjunctionSpace.smul_snd, norm_smul, Real.norm_eq_abs, abs_mul, ← mul_add]

/-- Ice-cream cone partial order `u ≤ v ↔ ‖v.snd - u.snd‖ ≤ v.fst - u.fst` on `AdjunctionSpace X`.
-/
instance AdjunctionSpace.instPartialOrder {X : Type*} [NormedAddCommGroup X] :
    PartialOrder (AdjunctionSpace X) where
  le u v := ‖v.snd - u.snd‖ ≤ v.fst - u.fst
  le_refl u := by simp
  le_trans u v w huv hvw := by
    calc
      ‖w.snd - u.snd‖ = ‖(w.snd - v.snd) + (v.snd - u.snd)‖ := by rw [sub_add_sub_cancel]
      _ ≤ ‖w.snd - v.snd‖ + ‖v.snd - u.snd‖ := norm_add_le _ _
      _ ≤ (w.fst - v.fst) + (v.fst - u.fst) := add_le_add hvw huv
      _ = w.fst - u.fst := sub_add_sub_cancel _ _ _
  le_antisymm u v huv hvu := by
    have hrev : ‖v.snd - u.snd‖ ≤ u.fst - v.fst := by simpa only [norm_sub_rev] using hvu
    have hfst : u.fst = v.fst := by linarith [norm_nonneg (v.snd - u.snd)]
    have hnorm0 : ‖v.snd - u.snd‖ = 0 :=
      le_antisymm (by linarith) (norm_nonneg (v.snd - u.snd))
    have hsnd : u.snd = v.snd := (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)).symm
    exact AdjunctionSpace.ext hfst hsnd

/-- Order characterization `u ≤ v ↔ ‖v.snd - u.snd‖ ≤ v.fst - u.fst` on `AdjunctionSpace X`. -/
@[grind =]
theorem AdjunctionSpace.le_def {X : Type*} [NormedAddCommGroup X] {u v : AdjunctionSpace X} :
    u ≤ v ↔ ‖v.snd - u.snd‖ ≤ v.fst - u.fst := Iff.rfl

/-- Nonnegativity characterization `0 ≤ u ↔ ‖u.snd‖ ≤ u.fst` on `AdjunctionSpace X`. -/
@[grind =]
theorem AdjunctionSpace.nonneg_iff {X : Type*} [NormedAddCommGroup X] {u : AdjunctionSpace X} :
    0 ≤ u ↔ ‖u.snd‖ ≤ u.fst := by
  simp [AdjunctionSpace.le_def]

/-- Translation-invariant ordered additive monoid structure on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instIsOrderedAddMonoid {X : Type*} [NormedAddCommGroup X] :
    IsOrderedAddMonoid (AdjunctionSpace X) where
  add_le_add_left u v huv w := by simpa [AdjunctionSpace.le_def] using huv

/-- Ordered real module structure on `AdjunctionSpace X`. -/
instance AdjunctionSpace.instIsOrderedModule {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : IsOrderedModule ℝ (AdjunctionSpace X) :=
  IsOrderedModule.of_smul_nonneg fun c hc u hu ↦ by
    rw [AdjunctionSpace.nonneg_iff] at hu ⊢
    rw [AdjunctionSpace.smul_fst, AdjunctionSpace.smul_snd, norm_smul, Real.norm_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hu hc

/-- The distinguished order unit `(1, 0)` of `AdjunctionSpace X`. -/
@[expose] def AdjunctionSpace.unit {X : Type*} [Zero X] : AdjunctionSpace X := ⟨1, 0⟩

/-- First coordinate of `AdjunctionSpace.unit`. -/
@[simp, grind =]
theorem AdjunctionSpace.unit_fst {X : Type*} [Zero X] :
    (AdjunctionSpace.unit : AdjunctionSpace X).fst = 1 := rfl

/-- Second coordinate of `AdjunctionSpace.unit`. -/
@[simp, grind =]
theorem AdjunctionSpace.unit_snd {X : Type*} [Zero X] :
    (AdjunctionSpace.unit : AdjunctionSpace X).snd = 0 := rfl

/-- Nontriviality of `AdjunctionSpace X` whenever `X` has a zero element. -/
instance AdjunctionSpace.instNontrivial {X : Type*} [Zero X] :
    Nontrivial (AdjunctionSpace X) :=
  ⟨⟨⟨1, 0⟩, ⟨0, 0⟩, fun h ↦ one_ne_zero (congrArg AdjunctionSpace.fst h)⟩⟩

/-- Order-unit space structure on `AdjunctionSpace X` with unit `AdjunctionSpace.unit`. -/
instance AdjunctionSpace.instIsOrderUnitSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] : IsOrderUnitSpace (AdjunctionSpace X) AdjunctionSpace.unit where
  unit_nonneg := by simp [AdjunctionSpace.le_def]
  norm_le_iff u {r} _ := by
    rw [AdjunctionSpace.norm_def, AdjunctionSpace.le_def, AdjunctionSpace.le_def]
    simp only [AdjunctionSpace.neg_fst, AdjunctionSpace.neg_snd, AdjunctionSpace.smul_fst,
      AdjunctionSpace.smul_snd, AdjunctionSpace.unit_fst, AdjunctionSpace.unit_snd, mul_one,
      smul_zero, neg_zero, sub_zero, zero_sub, norm_neg]
    have hsplit : |u.fst| + ‖u.snd‖ ≤ r ↔ |u.fst| ≤ r - ‖u.snd‖ :=
      ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [hsplit, abs_le]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by linarith, by linarith⟩

/-- Linear isometric equivalence between `AdjunctionSpace X` and `WithLp 1 (ℝ × X)`. -/
@[expose] def AdjunctionSpace.toLpₗᵢ {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] :
    AdjunctionSpace X ≃ₗᵢ[ℝ] WithLp 1 (ℝ × X) where
  toFun u := WithLp.toLp 1 (u.fst, u.snd)
  invFun v := ⟨v.fst, v.snd⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change ‖WithLp.toLp 1 (u.fst, u.snd)‖ = ‖u‖
    rw [WithLp.prod_norm_eq_of_L1]
    rfl

/-- Forward evaluation of `AdjunctionSpace.toLpₗᵢ`. -/
@[simp, grind =]
theorem AdjunctionSpace.toLpₗᵢ_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (u : AdjunctionSpace X) :
    AdjunctionSpace.toLpₗᵢ u = WithLp.toLp 1 (u.fst, u.snd) := rfl

/-- Inverse evaluation of `AdjunctionSpace.toLpₗᵢ`. -/
@[simp, grind =]
theorem AdjunctionSpace.toLpₗᵢ_symm_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (v : WithLp 1 (ℝ × X)) :
    (AdjunctionSpace.toLpₗᵢ (X := X)).symm v = ⟨v.fst, v.snd⟩ := rfl

/-- Completeness of `AdjunctionSpace X` whenever `X` is complete. -/
instance AdjunctionSpace.instCompleteSpace {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] : CompleteSpace (AdjunctionSpace X) :=
  (AdjunctionSpace.toLpₗᵢ (X := X)).toIsometryEquiv.completeSpace

end PaperLib.OrderUnitSpace
