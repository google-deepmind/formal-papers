/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Neighborhood Bases of Zero in Topological and Locally Convex Vector Spaces

This file develops balanced-convex neighborhood bases of the origin in real and complex
locally convex vector spaces (without requiring `ComplexOrder`), together with two sharpness
counterexamples: a balanced double cone in $\mathbb{R}^2$ whose interior is not balanced, and the
Hausdorff metrizable non-locally-convex sequence space $\ell^{1/2}_c(\mathbb{K})$ of finitely
supported sequences with the $L^{1/2}$-type metric $d(x, y) = \sum_n \|x_n - y_n\|^{1/2}$.

## Main declarations

- `Balanced.convexHull_real`: the real convex hull of a `𝕜`-balanced set is `𝕜`-balanced for
  `[RCLike 𝕜]` (without `ComplexOrder`).
- `nhds_zero_hasBasis_balanced_convex`: `𝕜`-balanced `ℝ`-convex neighborhoods form a basis of `𝓝 0`
  in any locally convex space over `[RCLike 𝕜]`.
- `nhds_zero_hasBasis_closed_balanced_convex`: closed `𝕜`-balanced `ℝ`-convex neighborhoods form a
  basis of `𝓝 0`.
- `nhds_zero_hasBasis_open_balanced_convex`: open `𝕜`-balanced `ℝ`-convex neighborhoods containing
  `0` form a basis of `𝓝 0`.
- `balanced_doubleCone_not_balanced_interior`: on `EuclideanSpace ℝ (Fin 2)`, the double cone
  $\{v \mid |v_1| \le |v_0|\}$ is balanced while its interior is not balanced, showing the necessity
  of `0 ∈ interior A` in `Balanced.interior`.
- `LpHalfSeq`, `LpHalfSeq.single`, `LpHalfSeq.instMetricSpace`, `LpHalfSeq.dist_eq`,
  `LpHalfSeq.dist_eq_sum_of_subset`, `LpHalfSeq.dist_add_right`, `LpHalfSeq.dist_add_left`,
  `LpHalfSeq.dist_neg_neg`, `LpHalfSeq.dist_eq_dist_sub_zero`, `LpHalfSeq.dist_zero_right`,
  `LpHalfSeq.dist_smul`, `LpHalfSeq.dist_smul_zero`, `LpHalfSeq.dist_single_zero`,
  `LpHalfSeq.instIsTopologicalAddGroup`, `LpHalfSeq.instContinuousSMul`,
  `LpHalfSeq.instContinuousSMulReal`, `LpHalfSeq.not_locallyConvexSpace`: the finitely supported
  sequence space with the $L^{1/2}$-metric is a Hausdorff metrizable topological vector space over
  `[RCLike 𝕜]` that is not locally convex.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise BigOperators

/-! ### Balanced real convex hulls -/

section BalancedProperties

variable {𝕜 E : Type*}

/-- Over `[RCLike 𝕜]`, the `ℝ`-convex hull of a `𝕜`-balanced set is again `𝕜`-balanced. -/
theorem Balanced.convexHull_real [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
    [IsScalarTower ℝ 𝕜 E] {A : Set E} (hA : Balanced 𝕜 A) :
    Balanced 𝕜 (convexHull ℝ A) := by
  intro a ha
  let f : E →ₗ[ℝ] E := (LinearMap.lsmul 𝕜 E a).restrictScalars ℝ
  have hf : ∀ s : Set E, a • s = f '' s := fun _ ↦ rfl
  rw [hf, LinearMap.image_convexHull, ← hf]
  exact convexHull_mono (hA a ha)

end BalancedProperties

/-! ### Balanced convex neighborhood bases of zero over `RCLike` fields -/

section BalancedConvexBases

variable (𝕜 E : Type*) [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [Module ℝ E]
  [IsScalarTower ℝ 𝕜 E] [TopologicalSpace E] [ContinuousSMul 𝕜 E] [LocallyConvexSpace ℝ E]

/-- In a locally convex space over `[RCLike 𝕜]`, `𝕜`-balanced `ℝ`-convex neighborhoods of `0`
form a neighborhood basis of `0`. -/
theorem nhds_zero_hasBasis_balanced_convex :
    (𝓝 (0 : E)).HasBasis (fun s : Set E ↦ s ∈ 𝓝 0 ∧ Balanced 𝕜 s ∧ Convex ℝ s) id :=
  (LocallyConvexSpace.convex_basis_zero ℝ E).to_hasBasis
    (fun s hs ↦ ⟨convexHull ℝ (balancedCore 𝕜 s),
      ⟨Filter.mem_of_superset (balancedCore_mem_nhds_zero hs.1) (subset_convexHull ℝ _),
        (balancedCore.balanced s).convexHull_real, convex_convexHull ℝ _⟩,
      convexHull_min (balancedCore_subset s) hs.2⟩)
    (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.2⟩, Subset.rfl⟩)

variable [IsTopologicalAddGroup E]

/-- In a locally convex topological vector space over `[RCLike 𝕜]`, closed `𝕜`-balanced
`ℝ`-convex neighborhoods of `0` form a neighborhood basis of `0`. -/
theorem nhds_zero_hasBasis_closed_balanced_convex :
    (𝓝 (0 : E)).HasBasis (fun s : Set E ↦ s ∈ 𝓝 0 ∧ IsClosed s ∧ Balanced 𝕜 s ∧ Convex ℝ s) id := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact ((nhds_zero_hasBasis_balanced_convex 𝕜 E).and_isClosed
    (c := Topology.closureOperator E) (closed_nhds_basis 0)
    fun _ _ ht ↦ ⟨ht.1.closure, ht.2.closure⟩).to_hasBasis
      (fun s hs ↦ ⟨s, ⟨hs.1, hs.2.2, hs.2.1.1, hs.2.1.2⟩, Subset.rfl⟩)
      (fun s hs ↦ ⟨s, ⟨hs.1, ⟨hs.2.2.1, hs.2.2.2⟩, hs.2.1⟩, Subset.rfl⟩)

/-- In a locally convex topological vector space over `[RCLike 𝕜]`, open `𝕜`-balanced
`ℝ`-convex sets containing `0` form a neighborhood basis of `0`. -/
theorem nhds_zero_hasBasis_open_balanced_convex :
    (𝓝 (0 : E)).HasBasis
      (fun s : Set E ↦ (0 : E) ∈ s ∧ IsOpen s ∧ Balanced 𝕜 s ∧ Convex ℝ s) id := by
  have : ContinuousSMul ℝ E := IsScalarTower.continuousSMul 𝕜
  exact (nhds_zero_hasBasis_balanced_convex 𝕜 E).to_hasBasis
    (fun s hs ↦ ⟨interior s,
      ⟨mem_interior_iff_mem_nhds.mpr hs.1, isOpen_interior,
        hs.2.1.interior (mem_interior_iff_mem_nhds.mpr hs.1), hs.2.2.interior⟩,
      interior_subset⟩)
    (fun s hs ↦ ⟨s, ⟨hs.2.1.mem_nhds hs.1, hs.2.2.1, hs.2.2.2⟩, Subset.rfl⟩)

end BalancedConvexBases

/-! ### Sharpness counterexample: balanced set with non-balanced interior -/

/-- On `EuclideanSpace ℝ (Fin 2)`, the closed double cone `{v | |v 1| ≤ |v 0|}` is balanced,
whereas its interior is nonempty and omits `0`, hence is not balanced. This shows that the
hypothesis `0 ∈ interior A` in `Balanced.interior` cannot be dropped. -/
theorem balanced_doubleCone_not_balanced_interior :
    Balanced ℝ {v : EuclideanSpace ℝ (Fin 2) | |v 1| ≤ |v 0|} ∧
    ¬ Balanced ℝ (interior {v : EuclideanSpace ℝ (Fin 2) | |v 1| ≤ |v 0|}) := by
  set C : Set (EuclideanSpace ℝ (Fin 2)) := {v | |v 1| ≤ |v 0|}
  refine ⟨?_, ?_⟩
  · intro a _ x hx
    rcases hx with ⟨v, hv, rfl⟩
    change |(a • v) 1| ≤ |(a • v) 0|
    simpa [abs_mul] using mul_le_mul_of_nonneg_left hv (abs_nonneg a)
  · intro hbal
    set U : Set (EuclideanSpace ℝ (Fin 2)) := {v | |v 1| < |v 0|}
    have hU_open : IsOpen U :=
      isOpen_lt (continuous_abs.comp (PiLp.continuous_apply 2 _ 1))
        (continuous_abs.comp (PiLp.continuous_apply 2 _ 0))
    have hUC : U ⊆ C := by
      intro v hv
      exact le_of_lt (Set.mem_ofPred_eq.mp hv)
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    have he₀U : e₀ ∈ U := by
      change |e₀ 1| < |e₀ 0|
      simp [e₀]
    have h0_int : (0 : EuclideanSpace ℝ (Fin 2)) ∈ interior C :=
      hbal.zero_mem ⟨e₀, mem_interior.mpr ⟨U, hUC, hU_open, he₀U⟩⟩
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0_int)
    let w : EuclideanSpace ℝ (Fin 2) := (r / 2) • EuclideanSpace.single 1 1
    have hw_ball : w ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (half_pos hr),
        show ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℝ))‖ = 1 by simp, mul_one]
      linarith
    have hwC : |w 1| ≤ |w 0| := hball hw_ball
    have hw1 : |w 1| = r / 2 := by
      simp [w, abs_of_pos (half_pos hr)]
    have hw0 : |w 0| = 0 := by
      simp [w]
    linarith

/-! ### Non-locally-convex Hausdorff metrizable TVS: `LpHalfSeq` -/

/-- The space of finitely supported sequences `ℕ →₀ 𝕜`, to be equipped with the $L^{1/2}$-type
translation-invariant metric $d(x, y) = \sum_n \|x_n - y_n\|^{1/2}$. -/
@[ext]
structure LpHalfSeq (𝕜 : Type*) [Zero 𝕜] where
  /-- The underlying finitely supported sequence `ℕ →₀ 𝕜`. -/
  toFinsupp : ℕ →₀ 𝕜

namespace LpHalfSeq

section Algebra

variable {R S 𝕜 : Type*}

/-- The zero sequence in `LpHalfSeq 𝕜`. -/
instance instZero [Zero 𝕜] : Zero (LpHalfSeq 𝕜) := ⟨⟨0⟩⟩

/-- Default inhabitant `0` of `LpHalfSeq 𝕜`. -/
instance instInhabited [Zero 𝕜] : Inhabited (LpHalfSeq 𝕜) := ⟨0⟩

/-- Coordinatewise addition on `LpHalfSeq 𝕜`. -/
noncomputable instance instAdd [AddZeroClass 𝕜] : Add (LpHalfSeq 𝕜) :=
  ⟨fun x y ↦ ⟨x.toFinsupp + y.toFinsupp⟩⟩

/-- Coordinatewise negation on `LpHalfSeq 𝕜`. -/
noncomputable instance instNeg [SubNegZeroMonoid 𝕜] : Neg (LpHalfSeq 𝕜) :=
  ⟨fun x ↦ ⟨-x.toFinsupp⟩⟩

/-- Coordinatewise subtraction on `LpHalfSeq 𝕜`. -/
noncomputable instance instSub [SubNegZeroMonoid 𝕜] : Sub (LpHalfSeq 𝕜) :=
  ⟨fun x y ↦ ⟨x.toFinsupp - y.toFinsupp⟩⟩

/-- Coordinatewise scalar multiplication on `LpHalfSeq 𝕜`. -/
noncomputable instance instSMul [Zero 𝕜] [SMulZeroClass R 𝕜] : SMul R (LpHalfSeq 𝕜) :=
  ⟨fun r x ↦ ⟨r • x.toFinsupp⟩⟩

@[simp, grind =]
theorem toFinsupp_zero [Zero 𝕜] : (0 : LpHalfSeq 𝕜).toFinsupp = 0 := rfl

@[simp, grind =]
theorem toFinsupp_add [AddZeroClass 𝕜] (x y : LpHalfSeq 𝕜) :
    (x + y).toFinsupp = x.toFinsupp + y.toFinsupp := rfl

@[simp, grind =]
theorem toFinsupp_neg [SubNegZeroMonoid 𝕜] (x : LpHalfSeq 𝕜) :
    (-x).toFinsupp = -x.toFinsupp := rfl

@[simp, grind =]
theorem toFinsupp_sub [SubNegZeroMonoid 𝕜] (x y : LpHalfSeq 𝕜) :
    (x - y).toFinsupp = x.toFinsupp - y.toFinsupp := rfl

@[simp, grind =]
theorem toFinsupp_smul [Zero 𝕜] [SMulZeroClass R 𝕜] (r : R) (x : LpHalfSeq 𝕜) :
    (r • x).toFinsupp = r • x.toFinsupp := rfl

/-- Additive commutative monoid structure on `LpHalfSeq 𝕜`. -/
noncomputable instance instAddCommMonoid [AddCommMonoid 𝕜] : AddCommMonoid (LpHalfSeq 𝕜) where
  add := (· + ·)
  zero := 0
  nsmul n x := n • x
  add_assoc x y z := by ext n; simp [add_assoc]
  zero_add x := by ext n; simp
  add_zero x := by ext n; simp
  add_comm x y := by ext n; simp [add_comm]
  nsmul_zero x := by ext n; simp
  nsmul_succ n x := by ext n; simp [succ_nsmul]

/-- Additive commutative group structure on `LpHalfSeq 𝕜`. -/
noncomputable instance instAddCommGroup [AddCommGroup 𝕜] : AddCommGroup (LpHalfSeq 𝕜) where
  toAddCommMonoid := instAddCommMonoid
  neg := (- ·)
  sub := (· - ·)
  zsmul n x := n • x
  sub_eq_add_neg x y := by ext n; simp [sub_eq_add_neg]
  zsmul_zero' x := by ext n; simp
  zsmul_succ' n x := by ext n; simp [add_smul]
  zsmul_neg' n x := by
    ext m
    simp only [toFinsupp_smul, toFinsupp_neg, smul_apply, neg_apply,
      Int.negSucc_eq, neg_smul, neg_inj]
    exact_mod_cast (natCast_zsmul (x.toFinsupp m) (n + 1)).symm
  neg_add_cancel x := by ext n; simp

/-- Module structure on `LpHalfSeq 𝕜` for any `R`-module structure on `𝕜`. -/
noncomputable instance instModule [Semiring R] [AddCommMonoid 𝕜] [Module R 𝕜] :
    Module R (LpHalfSeq 𝕜) where
  smul := (· • ·)
  one_smul x := by ext n; simp
  mul_smul r s x := by ext n; simp [mul_smul]
  smul_zero r := by ext n; simp
  smul_add r x y := by ext n; simp [smul_add]
  add_smul r s x := by ext n; simp [add_smul]
  zero_smul x := by ext n; simp

/-- Scalar tower compatibility on `LpHalfSeq 𝕜`. -/
instance instIsScalarTower [Zero 𝕜] [SMulZeroClass R 𝕜] [SMulZeroClass S 𝕜] [SMul R S]
    [IsScalarTower R S 𝕜] : IsScalarTower R S (LpHalfSeq 𝕜) where
  smul_assoc r s x := by ext n; simp [smul_assoc]

/-- Commuting scalar actions on `LpHalfSeq 𝕜`. -/
instance instSMulCommClass [Zero 𝕜] [SMulZeroClass R 𝕜] [SMulZeroClass S 𝕜]
    [SMulCommClass R S 𝕜] : SMulCommClass R S (LpHalfSeq 𝕜) where
  smul_comm r s x := by ext n; simp [smul_comm]

@[simp, grind =]
theorem toFinsupp_sum [AddCommMonoid 𝕜] {ι : Type*} (s : Finset ι) (f : ι → LpHalfSeq 𝕜) :
    (∑ i ∈ s, f i).toFinsupp = ∑ i ∈ s, (f i).toFinsupp := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The sequence supported at a single coordinate `n : ℕ` with value `a : 𝕜`. -/
noncomputable def single [Zero 𝕜] (n : ℕ) (a : 𝕜) : LpHalfSeq 𝕜 :=
  ⟨Finsupp.single n a⟩

@[simp, grind =]
theorem toFinsupp_single [Zero 𝕜] (n : ℕ) (a : 𝕜) :
    (single n a).toFinsupp = Finsupp.single n a := rfl

@[simp, grind =]
theorem single_zero [Zero 𝕜] (n : ℕ) : single n (0 : 𝕜) = 0 := by
  ext m
  simp

/-- Coordinatewise additivity of `LpHalfSeq.single`. -/
theorem single_add [AddZeroClass 𝕜] (n : ℕ) (a b : 𝕜) :
    single n (a + b) = single n a + single n b := by
  ext m
  simp [Finsupp.single_add]

/-- Scalar multiplication on `LpHalfSeq.single`. -/
theorem smul_single [Zero 𝕜] [SMulZeroClass R 𝕜] (r : R) (n : ℕ) (a : 𝕜) :
    r • single n a = single n (r • a) := by
  ext m
  simp [Finsupp.smul_single]

end Algebra

section MetricAndTopology

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b]

private lemma sum_sqrt_norm_sub_eq_of_subset (x y : LpHalfSeq 𝕜) {s : Finset ℕ}
    (hs : (x.toFinsupp - y.toFinsupp).support ⊆ s) :
    ∑ n ∈ (x.toFinsupp - y.toFinsupp).support, Real.sqrt ‖x.toFinsupp n - y.toFinsupp n‖ =
      ∑ n ∈ s, Real.sqrt ‖x.toFinsupp n - y.toFinsupp n‖ := by
  refine Finset.sum_subset hs fun n _ hn ↦ ?_
  rw [Finsupp.notMem_support_iff, sub_apply] at hn
  simp [hn]

/-- The $L^{1/2}$-type translation-invariant metric on `LpHalfSeq 𝕜`, given by
$d(x, y) = \sum_{n \in \mathrm{supp}(x - y)} \|x_n - y_n\|^{1/2}$. -/
noncomputable instance instMetricSpace : MetricSpace (LpHalfSeq 𝕜) where
  dist x y := ∑ n ∈ (x.toFinsupp - y.toFinsupp).support, Real.sqrt ‖x.toFinsupp n - y.toFinsupp n‖
  dist_self x := by simp
  dist_comm x y := by
    let s : Finset ℕ := x.toFinsupp.support ∪ y.toFinsupp.support
    have hxy : (x.toFinsupp - y.toFinsupp).support ⊆ s := Finsupp.support_sub
    have hyx : (y.toFinsupp - x.toFinsupp).support ⊆ s :=
      Finsupp.support_sub.trans (by simp [s, Finset.union_comm])
    rw [sum_sqrt_norm_sub_eq_of_subset x y hxy, sum_sqrt_norm_sub_eq_of_subset y x hyx]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [norm_sub_rev]
  dist_triangle x y z := by
    let s : Finset ℕ := x.toFinsupp.support ∪ y.toFinsupp.support ∪ z.toFinsupp.support
    have hxz : (x.toFinsupp - z.toFinsupp).support ⊆ s :=
      Finsupp.support_sub.trans (Finset.union_subset
        (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right)
    have hxy : (x.toFinsupp - y.toFinsupp).support ⊆ s :=
      Finsupp.support_sub.trans Finset.subset_union_left
    have hyz : (y.toFinsupp - z.toFinsupp).support ⊆ s :=
      Finsupp.support_sub.trans (Finset.union_subset
        (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right)
    rw [sum_sqrt_norm_sub_eq_of_subset x z hxz, sum_sqrt_norm_sub_eq_of_subset x y hxy,
      sum_sqrt_norm_sub_eq_of_subset y z hyz, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    exact (Real.sqrt_le_sqrt (norm_sub_le_norm_sub_add_norm_sub _ _ _)).trans
      (sqrt_add_le (norm_nonneg _) (norm_nonneg _))
  eq_of_dist_eq_zero {x y} h := by
    have hzero : ∀ n ∈ (x.toFinsupp - y.toFinsupp).support,
        Real.sqrt ‖x.toFinsupp n - y.toFinsupp n‖ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ Real.sqrt_nonneg _).mp h
    ext n
    by_contra hne
    have hmem : n ∈ (x.toFinsupp - y.toFinsupp).support := by
      rw [Finsupp.mem_support_iff, sub_apply]
      exact sub_ne_zero.mpr hne
    have hnorm : ‖x.toFinsupp n - y.toFinsupp n‖ = 0 := by
      have := hzero n hmem
      rwa [Real.sqrt_eq_zero (norm_nonneg _)] at this
    exact hne (sub_eq_zero.mp (norm_eq_zero.mp hnorm))

/-- Definitional formula for the $L^{1/2}$-type distance on `LpHalfSeq 𝕜`. -/
@[simp, grind =]
theorem dist_eq (x y : LpHalfSeq 𝕜) :
    dist x y = ∑ n ∈ (x.toFinsupp - y.toFinsupp).support,
      Real.sqrt ‖x.toFinsupp n - y.toFinsupp n‖ := rfl

/-- The distance between `x` and `y` in `LpHalfSeq 𝕜` can be summed over any finite set
containing the support of `x - y`. -/
theorem dist_eq_sum_of_subset (x y : LpHalfSeq 𝕜) {s : Finset ℕ}
    (hs : (x.toFinsupp - y.toFinsupp).support ⊆ s) :
    dist x y = ∑ n ∈ s, Real.sqrt ‖x.toFinsupp n - y.toFinsupp n‖ :=
  sum_sqrt_norm_sub_eq_of_subset x y hs

/-- Right translation invariance of the metric on `LpHalfSeq 𝕜`. -/
theorem dist_add_right (x y z : LpHalfSeq 𝕜) : dist (x + z) (y + z) = dist x y := by
  simp [dist_eq, add_sub_add_right_eq_sub]

/-- Left translation invariance of the metric on `LpHalfSeq 𝕜`. -/
theorem dist_add_left (x y z : LpHalfSeq 𝕜) : dist (x + y) (x + z) = dist y z := by
  rw [add_comm x y, add_comm x z, dist_add_right]

/-- Negation is an isometry on `LpHalfSeq 𝕜`. -/
theorem dist_neg_neg (x y : LpHalfSeq 𝕜) : dist (-x) (-y) = dist x y := by
  rw [← dist_add_right (-x) (-y) (x + y)]
  simp only [neg_add_cancel_left]
  rw [add_comm x y, neg_add_cancel_left, dist_comm]

/-- Distance on `LpHalfSeq 𝕜` is determined by distance from `0` of the difference. -/
theorem dist_eq_dist_sub_zero (x y : LpHalfSeq 𝕜) : dist x y = dist (x - y) 0 := by
  rw [← dist_add_right (x - y) 0 y, sub_add_cancel, zero_add]

/-- Formula for the distance from `0` in `LpHalfSeq 𝕜`. -/
theorem dist_zero_right (x : LpHalfSeq 𝕜) :
    dist x 0 = ∑ n ∈ x.toFinsupp.support, Real.sqrt ‖x.toFinsupp n‖ := by
  simp [dist_eq]

/-- Scaling by `a : 𝕜` multiplies distances in `LpHalfSeq 𝕜` by `Real.sqrt ‖a‖`. -/
theorem dist_smul (a : 𝕜) (x y : LpHalfSeq 𝕜) :
    dist (a • x) (a • y) = Real.sqrt ‖a‖ * dist x y := by
  let s : Finset ℕ := (x.toFinsupp - y.toFinsupp).support
  have hsub : ((a • x).toFinsupp - (a • y).toFinsupp).support ⊆ s := by
    intro n hn
    rw [Finsupp.mem_support_iff, sub_apply, toFinsupp_smul, toFinsupp_smul,
      smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← mul_sub] at hn
    rw [Finsupp.mem_support_iff, sub_apply]
    exact right_ne_zero_of_mul hn
  rw [dist_eq_sum_of_subset (a • x) (a • y) hsub, dist_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [toFinsupp_smul, smul_apply, smul_eq_mul, ← mul_sub, norm_mul,
    Real.sqrt_mul (norm_nonneg a)]

/-- Scaling by `a : 𝕜` multiplies the distance to `0` in `LpHalfSeq 𝕜` by `Real.sqrt ‖a‖`. -/
theorem dist_smul_zero (a : 𝕜) (x : LpHalfSeq 𝕜) :
    dist (a • x) 0 = Real.sqrt ‖a‖ * dist x 0 := by
  simpa using dist_smul a x 0

/-- The distance from `0` of a single-coordinate sequence `single n a` is `Real.sqrt ‖a‖`. -/
theorem dist_single_zero (n : ℕ) (a : 𝕜) : dist (single n a) 0 = Real.sqrt ‖a‖ := by
  rw [dist_eq_sum_of_subset (single n a) 0 (s := {n})]
  · simp
  · intro m hm
    rw [Finsupp.mem_support_iff, sub_apply, toFinsupp_single, toFinsupp_zero,
      zero_apply, sub_zero] at hm
    simp only [Finset.mem_singleton]
    by_contra hmn
    exact hm (Finsupp.single_eq_of_ne hmn)

/-- `LpHalfSeq 𝕜` is a topological additive group under its $L^{1/2}$-type metric. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (LpHalfSeq 𝕜) where
  continuous_add := by
    rw [Metric.continuous_iff]
    intro p ε hε
    refine ⟨ε / 2, half_pos hε, fun q hq ↦ ?_⟩
    have hq1 : dist q.1 p.1 < ε / 2 := (le_max_left _ _).trans_lt hq
    have hq2 : dist q.2 p.2 < ε / 2 := (le_max_right _ _).trans_lt hq
    calc
      dist (q.1 + q.2) (p.1 + p.2)
          ≤ dist (q.1 + q.2) (p.1 + q.2) + dist (p.1 + q.2) (p.1 + p.2) := dist_triangle _ _ _
      _ = dist q.1 p.1 + dist q.2 p.2 := by rw [dist_add_right, dist_add_left]
      _ < ε / 2 + ε / 2 := add_lt_add hq1 hq2
      _ = ε := add_halves ε
  continuous_neg :=
    (Isometry.of_dist_eq fun x y ↦ dist_neg_neg x y).continuous

/-- Scalar multiplication by `𝕜` is jointly continuous on `LpHalfSeq 𝕜`. -/
instance instContinuousSMul : ContinuousSMul 𝕜 (LpHalfSeq 𝕜) where
  continuous_smul := by
    rw [continuous_iff_continuousAt]
    intro p
    rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
    let g : 𝕜 × LpHalfSeq 𝕜 → ℝ := fun q ↦
      Real.sqrt ‖q.1‖ * dist q.2 p.2 + Real.sqrt ‖q.1 - p.1‖ * dist p.2 0
    refine squeeze_zero (g := g) (fun _ ↦ dist_nonneg) (fun q ↦ ?_) ?_
    · calc
        dist (q.1 • q.2) (p.1 • p.2)
            ≤ dist (q.1 • q.2) (q.1 • p.2) + dist (q.1 • p.2) (p.1 • p.2) := dist_triangle _ _ _
        _ = g q := by
          rw [dist_smul, dist_eq_dist_sub_zero (q.1 • p.2) (p.1 • p.2),
            show q.1 • p.2 - p.1 • p.2 = (q.1 - p.1) • p.2 from (sub_smul q.1 p.1 p.2).symm,
            dist_smul_zero]
    · have hcont : Continuous g :=
        ((Real.continuous_sqrt.comp (continuous_norm.comp continuous_fst)).mul
          (continuous_snd.dist continuous_const)).add
        ((Real.continuous_sqrt.comp
          (continuous_norm.comp (continuous_fst.sub continuous_const))).mul
          continuous_const)
      simpa [g] using (hcont.continuousAt (x := p)).tendsto

/-- Real scalar multiplication is jointly continuous on `LpHalfSeq 𝕜` for `[RCLike 𝕜]`. -/
instance instContinuousSMulReal : ContinuousSMul ℝ (LpHalfSeq 𝕜) :=
  IsScalarTower.continuousSMul 𝕜

end MetricAndTopology

/-- For any `[RCLike 𝕜]`, the Hausdorff metrizable topological vector space `LpHalfSeq 𝕜` is not
locally convex: no convex neighborhood of `0` is contained in the unit ball `Metric.ball 0 1`. -/
theorem not_locallyConvexSpace (𝕜 : Type*) [RCLike 𝕜] :
    ¬ LocallyConvexSpace ℝ (LpHalfSeq 𝕜) := by
  intro hlc
  obtain ⟨V, hV_nhds, hV_conv, hV_sub⟩ :=
    (locallyConvexSpace_iff_exists_convex_subset_zero ℝ (LpHalfSeq 𝕜)).mp hlc
      (Metric.ball (0 : LpHalfSeq 𝕜) 1) (Metric.ball_mem_nhds 0 one_pos)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hV_nhds
  let c : 𝕜 := ((ε ^ 2 / 4 : ℝ) : 𝕜)
  have hc_norm : ‖c‖ = ε ^ 2 / 4 := by
    rw [RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
  have hsqrt_c : Real.sqrt ‖c‖ = ε / 2 := by
    rw [hc_norm, show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  let x : ℕ → LpHalfSeq 𝕜 := fun k ↦ c • single k 1
  have hx_mem : ∀ k : ℕ, x k ∈ V := fun k ↦ by
    apply hball
    rw [Metric.mem_ball, dist_smul_zero, dist_single_zero, norm_one, Real.sqrt_one, mul_one,
      hsqrt_c]
    linarith
  let N : ℕ := Nat.ceil ((2 / ε) ^ 2) + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  let S : LpHalfSeq 𝕜 := ∑ k ∈ Finset.range N, x k
  let y : LpHalfSeq 𝕜 := (N : ℝ)⁻¹ • S
  have hy_mem : y ∈ V := by
    have hsum_w : ∑ _k ∈ Finset.range N, (N : ℝ)⁻¹ = 1 := by
      simp [Finset.sum_const, nsmul_eq_mul, hN_real_pos.ne']
    have hconv_mem : ∑ k ∈ Finset.range N, (N : ℝ)⁻¹ • x k ∈ V :=
      hV_conv.sum_mem (fun _ _ ↦ by positivity) hsum_w (fun k _ ↦ hx_mem k)
    simpa only [y, S, Finset.smul_sum] using hconv_mem
  have hy_lt : dist y 0 < 1 := hV_sub hy_mem
  have hS_apply : ∀ n : ℕ, S.toFinsupp n = if n ∈ Finset.range N then c else 0 := by
    intro n
    have hsum_eval : S.toFinsupp n = ∑ k ∈ Finset.range N, (x k).toFinsupp n := by
      rw [toFinsupp_sum]
      exact map_sum (FunLike.evalAddMonoidHom (ℕ →₀ 𝕜) n)
        (fun k ↦ (x k).toFinsupp) (Finset.range N)
    rw [hsum_eval]
    simp [x, Finsupp.single_apply]
  have hS_supp : (S.toFinsupp - (0 : LpHalfSeq 𝕜).toFinsupp).support ⊆ Finset.range N := by
    intro n hn
    rw [Finsupp.mem_support_iff, sub_apply, toFinsupp_zero, zero_apply,
      sub_zero, hS_apply] at hn
    by_contra hnot
    simp [hnot] at hn
  have hS_dist : dist S 0 = (N : ℝ) * (ε / 2) := by
    rw [dist_eq_sum_of_subset S 0 hS_supp]
    have hterm : ∀ n ∈ Finset.range N,
        Real.sqrt ‖S.toFinsupp n - (0 : LpHalfSeq 𝕜).toFinsupp n‖ = ε / 2 := by
      intro n hn
      simp [hS_apply n, hn, hsqrt_c]
    rw [Finset.sum_congr rfl hterm]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hy_eq_k : y = (((N : ℝ)⁻¹ : ℝ) : 𝕜) • S := by
    ext n
    simp [y, RCLike.real_smul_eq_coe_mul]
  have hy_dist : dist y 0 = Real.sqrt (N : ℝ) * (ε / 2) := by
    rw [hy_eq_k, dist_smul_zero, RCLike.norm_ofReal, abs_of_nonneg (by positivity),
      Real.sqrt_inv, hS_dist]
    have hsq : (N : ℝ) = Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) :=
      (Real.mul_self_sqrt hN_real_pos.le).symm
    have hsqrt_ne : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_real_pos).ne'
    calc
      (Real.sqrt (N : ℝ))⁻¹ * ((N : ℝ) * (ε / 2))
          = (Real.sqrt (N : ℝ))⁻¹ * (Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) * (ε / 2)) := by
            rw [← hsq]
      _ = Real.sqrt (N : ℝ) * (ε / 2) := by field_simp [hsqrt_ne]
  have hN_ge : (2 / ε) ^ 2 ≤ (N : ℝ) := by
    have h1 : (2 / ε) ^ 2 ≤ (Nat.ceil ((2 / ε) ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil ((2 / ε) ^ 2) : ℝ) ≤ (N : ℝ) := by simp [N]
    exact h1.trans h2
  have hsqrt_ge : 2 / ε ≤ Real.sqrt (N : ℝ) := by
    calc
      2 / ε = Real.sqrt ((2 / ε) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hN_ge
  have hy_ge : 1 ≤ dist y 0 := by
    rw [hy_dist]
    have hmul : (2 / ε) * (ε / 2) ≤ Real.sqrt (N : ℝ) * (ε / 2) :=
      mul_le_mul_of_nonneg_right hsqrt_ge (by positivity)
    have hone : (2 / ε) * (ε / 2) = 1 := by field_simp [hε.ne']
    linarith
  linarith

end LpHalfSeq
