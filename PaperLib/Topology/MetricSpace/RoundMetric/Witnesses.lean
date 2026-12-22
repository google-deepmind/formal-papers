module

public import PaperLib.Topology.MetricSpace.RoundMetric.LinearMetric
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Topology.UniformSpace.Equiv

/-!
# Separating Linear Metric Space Witnesses: Truncated Real Line and Root-Taxicab Plane

This module constructs and analyzes two canonical real linear metric spaces separating convexity,
ball convexity, strict ball convexity, strict convexity, roundness, and sleekness:
1. **Truncated real line `Metric.TruncatedReal`**: $\mathbb{R}$ equipped with the complete,
   translation-invariant metric $d_{\mathrm{tr}}(x, y) = \min(1, |x - y|)$. It is strictly ball
   convex, yet neither strictly convex, round, nor sleek in its metric (though topologically both
   round and sleek via homeomorphism to $\mathbb{R}$).
2. **Sastry--Naidu root-taxicab plane `Metric.RootTaxicabPlane`**: $\mathbb{R}^2$ equipped with
   $d_{\mathrm{SN}}((x_1, y_1), (x_2, y_2)) = \sqrt{|x_1 - x_2| + |y_1 - y_2|}$. It is complete,
   ball convex, radially strictly monotone on $[0, \infty)$ for every nonzero vector, and hence
   both round and sleek, yet neither strictly convex nor strictly ball convex.

## Main declarations

- `Metric.TruncatedReal`, `Metric.TruncatedReal.linearEquiv`,
  `Metric.truncatedRealUniformEquiv`, `Metric.truncatedRealHomeomorph`,
  `Metric.instCompleteSpaceTruncatedReal`, `Metric.instContinuousSMulTruncatedReal`,
  `Metric.instIsStrictlyBallConvexLinearMetricTruncatedReal`,
  `Metric.not_isStrictlyConvexLinearMetric_truncatedReal`,
  `Metric.not_isRoundMetricSpace_truncatedReal`, `Metric.not_isSleekMetricSpace_truncatedReal`,
  `Metric.instIsRoundSpaceTruncatedReal`, `Metric.instIsSleekSpaceTruncatedReal`.
- `Metric.RootTaxicabPlane`, `Metric.RootTaxicabPlane.linearEquiv`,
  `Metric.rootTaxicabPlaneUniformEquiv`, `Metric.rootTaxicabPlaneHomeomorph`,
  `Metric.instCompleteSpaceRootTaxicabPlane`, `Metric.instContinuousSMulRootTaxicabPlane`,
  `Metric.instIsBallConvexLinearMetricRootTaxicabPlane`,
  `Metric.strictMonoOn_dist_zero_smul_rootTaxicabPlane`,
  `Metric.instIsRoundMetricSpaceRootTaxicabPlane`,
  `Metric.instIsSleekMetricSpaceRootTaxicabPlane`,
  `Metric.not_isStrictlyConvexLinearMetric_rootTaxicabPlane`,
  `Metric.not_isStrictlyBallConvexLinearMetric_rootTaxicabPlane`.

## References

* Jitender Singh, T. D. Narang, *Round and sleek subspaces of linear metric spaces and metric
  spaces*, arXiv:2209.03101 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set

namespace Metric

/-! ### 1. Truncated Real Line -/

/-- The real line $\mathbb{R}$ equipped with the truncated translation-invariant metric
$d_{\mathrm{tr}}(x, y) = \min(1, |x - y|)$. -/
@[ext]
structure TruncatedReal : Type where
  /-- Wrap a real coordinate as a point of `Metric.TruncatedReal`. -/
  ofReal ::
  /-- Underlying real coordinate of a point in `Metric.TruncatedReal`. -/
  toReal : ℝ

namespace TruncatedReal

@[simp] theorem toReal_ofReal (a : ℝ) : (ofReal a).toReal = a := rfl

theorem ofReal_toReal (x : TruncatedReal) : ofReal x.toReal = x := rfl

/-- Additive commutative group structure on `Metric.TruncatedReal` inherited from `ℝ`. -/
instance instAddCommGroup : AddCommGroup TruncatedReal where
  zero := ⟨0⟩
  add x y := ⟨x.toReal + y.toReal⟩
  neg x := ⟨-x.toReal⟩
  sub x y := ⟨x.toReal - y.toReal⟩
  nsmul n x := ⟨n • x.toReal⟩
  zsmul z x := ⟨z • x.toReal⟩
  add_assoc _ _ _ := TruncatedReal.ext (add_assoc _ _ _)
  zero_add _ := TruncatedReal.ext (zero_add _)
  add_zero _ := TruncatedReal.ext (add_zero _)
  nsmul_zero _ := TruncatedReal.ext (zero_nsmul _)
  nsmul_succ _ _ := TruncatedReal.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := TruncatedReal.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := TruncatedReal.ext (zero_zsmul _)
  zsmul_succ' _ _ := TruncatedReal.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := TruncatedReal.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := TruncatedReal.ext (neg_add_cancel _)
  add_comm _ _ := TruncatedReal.ext (add_comm _ _)

@[simp, grind =] theorem toReal_zero : (0 : TruncatedReal).toReal = 0 := rfl

@[simp, grind =] theorem toReal_add (x y : TruncatedReal) :
    (x + y).toReal = x.toReal + y.toReal := rfl

@[simp, grind =] theorem toReal_neg (x : TruncatedReal) : (-x).toReal = -x.toReal := rfl

@[simp, grind =] theorem toReal_sub (x y : TruncatedReal) :
    (x - y).toReal = x.toReal - y.toReal := rfl

/-- Real module structure on `Metric.TruncatedReal` inherited from `ℝ`. -/
instance instModule : Module ℝ TruncatedReal where
  smul r x := ⟨r * x.toReal⟩
  one_smul _ := TruncatedReal.ext (one_mul _)
  mul_smul _ _ _ := TruncatedReal.ext (mul_assoc _ _ _)
  smul_zero _ := TruncatedReal.ext (mul_zero _)
  smul_add _ _ _ := TruncatedReal.ext (mul_add _ _ _)
  add_smul _ _ _ := TruncatedReal.ext (add_mul _ _ _)
  zero_smul _ := TruncatedReal.ext (zero_mul _)

@[simp, grind =]
theorem toReal_smul (r : ℝ) (x : TruncatedReal) : (r • x).toReal = r * x.toReal := rfl

/-- Canonical `ℝ`-linear equivalence between `Metric.TruncatedReal` and `ℝ`. -/
def linearEquiv : TruncatedReal ≃ₗ[ℝ] ℝ where
  toFun := toReal
  invFun := ofReal
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquiv_apply (x : TruncatedReal) : linearEquiv x = x.toReal := rfl

@[simp, grind =] theorem linearEquiv_symm_apply (a : ℝ) : linearEquiv.symm a = ofReal a := rfl

/-- Truncated metric $d_{\mathrm{tr}}(x, y) = \min(1, |x - y|)$ on `Metric.TruncatedReal`. -/
instance instMetricSpace : MetricSpace TruncatedReal where
  dist x y := min 1 |x.toReal - y.toReal|
  dist_self x := by simp
  dist_comm x y := by simp only [abs_sub_comm]
  dist_triangle x y z := by
    have hab := abs_sub_le x.toReal y.toReal z.toReal
    rcases le_total 1 |x.toReal - y.toReal| with h1 | h1 <;>
      rcases le_total 1 |y.toReal - z.toReal| with h2 | h2
    · rw [min_eq_left h1, min_eq_left h2]; linarith [min_le_left 1 |x.toReal - z.toReal|]
    · rw [min_eq_left h1, min_eq_right h2]
      linarith [min_le_left 1 |x.toReal - z.toReal|, abs_nonneg (y.toReal - z.toReal)]
    · rw [min_eq_right h1, min_eq_left h2]
      linarith [min_le_left 1 |x.toReal - z.toReal|, abs_nonneg (x.toReal - y.toReal)]
    · rw [min_eq_right h1, min_eq_right h2]; linarith [min_le_right 1 |x.toReal - z.toReal|]
  eq_of_dist_eq_zero {x y} h := by
    have habs : |x.toReal - y.toReal| = 0 := by
      rcases le_total 1 |x.toReal - y.toReal| with h1 | h1
      · rw [min_eq_left h1] at h; norm_num at h
      · rwa [min_eq_right h1] at h
    exact TruncatedReal.ext (sub_eq_zero.mp (abs_eq_zero.mp habs))

theorem dist_def (x y : TruncatedReal) : dist x y = min 1 |x.toReal - y.toReal| := rfl

@[simp, grind =]
theorem dist_eq (x y : TruncatedReal) : dist x y = min 1 |x.toReal - y.toReal| := rfl

/-- Translation invariance of the metric on `Metric.TruncatedReal`. -/
instance instIsIsometricVAdd : IsIsometricVAdd TruncatedReal TruncatedReal :=
  ⟨fun c ↦ Isometry.of_dist_eq fun x y ↦ by simp [vadd_eq_add]⟩

end TruncatedReal

/-- Uniform equivalence between `Metric.TruncatedReal` and the Euclidean real line `ℝ`. -/
def truncatedRealUniformEquiv : TruncatedReal ≃ᵤ ℝ where
  toFun := TruncatedReal.toReal
  invFun := TruncatedReal.ofReal
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨min (2⁻¹ : ℝ) ε, lt_min (by norm_num) hε, fun {x y} hxy ↦ by
      rw [TruncatedReal.dist_eq] at hxy
      have hlt1 : min 1 |x.toReal - y.toReal| < 1 :=
        hxy.trans_le ((min_le_left _ _).trans (by norm_num))
      have hmin : min 1 |x.toReal - y.toReal| = |x.toReal - y.toReal| :=
        min_eq_right (not_lt.mp fun h ↦ hlt1.not_ge (min_eq_left h.le).ge)
      rw [Real.dist_eq, ← hmin]; exact hxy.trans_le (min_le_right _ _)⟩
  uniformContinuous_invFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ε, hε, fun {a b} hab ↦ by
      rw [TruncatedReal.dist_eq, TruncatedReal.toReal_ofReal, TruncatedReal.toReal_ofReal]
      exact (min_le_right _ _).trans_lt (by simpa only [Real.dist_eq] using hab)⟩

@[simp, grind =] theorem truncatedRealUniformEquiv_apply (x : TruncatedReal) :
    truncatedRealUniformEquiv x = x.toReal := rfl

@[simp, grind =] theorem truncatedRealUniformEquiv_symm_apply (a : ℝ) :
    truncatedRealUniformEquiv.symm a = TruncatedReal.ofReal a := rfl

/-- Homeomorphism between `Metric.TruncatedReal` and the Euclidean real line `ℝ`. -/
def truncatedRealHomeomorph : TruncatedReal ≃ₜ ℝ := truncatedRealUniformEquiv.toHomeomorph

@[simp, grind =] theorem truncatedRealHomeomorph_apply (x : TruncatedReal) :
    truncatedRealHomeomorph x = x.toReal := rfl

@[simp, grind =] theorem truncatedRealHomeomorph_symm_apply (a : ℝ) :
    truncatedRealHomeomorph.symm a = TruncatedReal.ofReal a := rfl

/-- Completeness of `Metric.TruncatedReal`. -/
instance instCompleteSpaceTruncatedReal : CompleteSpace TruncatedReal :=
  truncatedRealUniformEquiv.completeSpace_iff.mpr inferInstance

/-- Joint continuity of scalar multiplication on `Metric.TruncatedReal`. -/
instance instContinuousSMulTruncatedReal : ContinuousSMul ℝ TruncatedReal :=
  ⟨by
    have h : (fun p : ℝ × TruncatedReal ↦ p.1 • p.2) =
        fun p ↦ truncatedRealHomeomorph.symm (p.1 * truncatedRealHomeomorph p.2) := rfl
    rw [h]
    exact truncatedRealHomeomorph.symm.continuous.comp
      (continuous_fst.mul (truncatedRealHomeomorph.continuous.comp continuous_snd))⟩

/-- `Metric.TruncatedReal` is a strictly ball-convex linear metric space. -/
instance instIsStrictlyBallConvexLinearMetricTruncatedReal :
    IsStrictlyBallConvexLinearMetric TruncatedReal := by
  refine isStrictlyBallConvexLinearMetric_iff.mpr fun r hr x y hx hy hxy t ht ↦ ?_
  rcases le_or_gt 1 r with hr1 | hr1
  · rw [eq_univ_of_forall fun z ↦ mem_closedBall.mpr ((min_le_left _ _).trans hr1), interior_univ]
    exact mem_univ _
  · rw [mem_closedBall, TruncatedReal.dist_eq, TruncatedReal.toReal_zero, sub_zero] at hx hy
    have hxa : |x.toReal| ≤ r := by
      rcases le_total 1 |x.toReal| with h | h
      · linarith [min_eq_left h]
      · rwa [min_eq_right h] at hx
    have hya : |y.toReal| ≤ r := by
      rcases le_total 1 |y.toReal| with h | h
      · linarith [min_eq_left h]
      · rwa [min_eq_right h] at hy
    have hne : x.toReal ≠ y.toReal := fun h ↦ hxy (TruncatedReal.ext h)
    have hlt_r : |(1 - t) * x.toReal + t * y.toReal| < r := by
      rw [abs_le] at hxa hya; rw [abs_lt]
      rcases lt_or_gt_of_ne hne with hlt | hgt <;>
        exact ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
    refine ball_subset_interior_closedBall (mem_ball.mpr ?_)
    rw [TruncatedReal.dist_eq, TruncatedReal.toReal_add, TruncatedReal.toReal_smul,
      TruncatedReal.toReal_smul, TruncatedReal.toReal_zero, sub_zero]
    exact (min_le_right _ _).trans_lt hlt_r

/-- `Metric.TruncatedReal` is not a strictly convex linear metric space. -/
theorem not_isStrictlyConvexLinearMetric_truncatedReal :
    ¬ IsStrictlyConvexLinearMetric TruncatedReal := by
  intro hSC
  have hx : TruncatedReal.ofReal 2 ∈ closedBall (0 : TruncatedReal) 1 :=
    mem_closedBall.mpr (min_le_left _ _)
  have hy : TruncatedReal.ofReal 4 ∈ closedBall (0 : TruncatedReal) 1 :=
    mem_closedBall.mpr (min_le_left _ _)
  have hne : TruncatedReal.ofReal 2 ≠ TruncatedReal.ofReal 4 := fun h ↦ by
    have hval := congrArg TruncatedReal.toReal h; norm_num at hval
  have hmid := (isStrictlyConvexLinearMetric_iff.mp hSC) zero_lt_one hx hy hne
  rw [mem_ball, TruncatedReal.dist_eq] at hmid; norm_num at hmid

/-- `Metric.TruncatedReal` is not round in its metric. -/
theorem not_isRoundMetricSpace_truncatedReal : ¬ IsRoundMetricSpace TruncatedReal := fun _ ↦
  not_isStrictlyConvexLinearMetric_truncatedReal
    (isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isRound (X := TruncatedReal))

/-- `Metric.TruncatedReal` is not sleek in its metric. -/
theorem not_isSleekMetricSpace_truncatedReal : ¬ IsSleekMetricSpace TruncatedReal := fun _ ↦
  not_isStrictlyConvexLinearMetric_truncatedReal
    (isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isSleek (X := TruncatedReal))

/-- Topologically, `Metric.TruncatedReal` is a round space (being homeomorphic to `ℝ`). -/
instance instIsRoundSpaceTruncatedReal : TopologicalSpace.IsRoundSpace TruncatedReal :=
  (TopologicalSpace.isRoundSpace_iff_of_homeomorph truncatedRealHomeomorph).mpr inferInstance

/-- Topologically, `Metric.TruncatedReal` is a sleek space (being homeomorphic to `ℝ`). -/
instance instIsSleekSpaceTruncatedReal : TopologicalSpace.IsSleekSpace TruncatedReal :=
  (TopologicalSpace.isSleekSpace_iff_of_homeomorph truncatedRealHomeomorph).mpr inferInstance

/-! ### 2. Sastry--Naidu Root-Taxicab Plane -/

/-- The plane $\mathbb{R}^2$ equipped with the Sastry--Naidu root-taxicab metric
$d_{\mathrm{SN}}((x_1, y_1), (x_2, y_2)) = \sqrt{|x_1 - x_2| + |y_1 - y_2|}$. -/
@[ext]
structure RootTaxicabPlane : Type where
  /-- Wrap a coordinate pair in $\mathbb{R} \times \mathbb{R}$ as a point of
  `Metric.RootTaxicabPlane`. -/
  ofProd ::
  /-- Underlying coordinate pair in $\mathbb{R} \times \mathbb{R}$. -/
  toProd : ℝ × ℝ

namespace RootTaxicabPlane

@[simp] theorem toProd_ofProd (p : ℝ × ℝ) : (ofProd p).toProd = p := rfl

theorem ofProd_toProd (p : RootTaxicabPlane) : ofProd p.toProd = p := rfl

/-- Additive commutative group structure on `Metric.RootTaxicabPlane` inherited from `ℝ × ℝ`. -/
instance instAddCommGroup : AddCommGroup RootTaxicabPlane where
  zero := ⟨0⟩
  add p q := ⟨p.toProd + q.toProd⟩
  neg p := ⟨-p.toProd⟩
  sub p q := ⟨p.toProd - q.toProd⟩
  nsmul n p := ⟨n • p.toProd⟩
  zsmul z p := ⟨z • p.toProd⟩
  add_assoc _ _ _ := RootTaxicabPlane.ext (add_assoc _ _ _)
  zero_add _ := RootTaxicabPlane.ext (zero_add _)
  add_zero _ := RootTaxicabPlane.ext (add_zero _)
  nsmul_zero _ := RootTaxicabPlane.ext (zero_nsmul _)
  nsmul_succ _ _ := RootTaxicabPlane.ext (succ_nsmul _ _)
  sub_eq_add_neg _ _ := RootTaxicabPlane.ext (sub_eq_add_neg _ _)
  zsmul_zero' _ := RootTaxicabPlane.ext (zero_zsmul _)
  zsmul_succ' _ _ := RootTaxicabPlane.ext (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' _ _ := RootTaxicabPlane.ext (SubNegMonoid.zsmul_neg' _ _)
  neg_add_cancel _ := RootTaxicabPlane.ext (neg_add_cancel _)
  add_comm _ _ := RootTaxicabPlane.ext (add_comm _ _)

@[simp, grind =] theorem toProd_zero : (0 : RootTaxicabPlane).toProd = 0 := rfl

@[simp, grind =] theorem toProd_add (p q : RootTaxicabPlane) :
    (p + q).toProd = p.toProd + q.toProd := rfl

@[simp, grind =] theorem toProd_neg (p : RootTaxicabPlane) : (-p).toProd = -p.toProd := rfl

@[simp, grind =] theorem toProd_sub (p q : RootTaxicabPlane) :
    (p - q).toProd = p.toProd - q.toProd := rfl

/-- Real module structure on `Metric.RootTaxicabPlane` inherited from `ℝ × ℝ`. -/
instance instModule : Module ℝ RootTaxicabPlane where
  smul r p := ⟨r • p.toProd⟩
  one_smul _ := RootTaxicabPlane.ext (one_smul _ _)
  mul_smul _ _ _ := RootTaxicabPlane.ext (mul_smul _ _ _)
  smul_zero _ := RootTaxicabPlane.ext (smul_zero _)
  smul_add _ _ _ := RootTaxicabPlane.ext (smul_add _ _ _)
  add_smul _ _ _ := RootTaxicabPlane.ext (add_smul _ _ _)
  zero_smul _ := RootTaxicabPlane.ext (zero_smul _ _)

@[simp, grind =]
theorem toProd_smul (r : ℝ) (p : RootTaxicabPlane) : (r • p).toProd = r • p.toProd := rfl

/-- Canonical `ℝ`-linear equivalence between `Metric.RootTaxicabPlane` and `ℝ × ℝ`. -/
def linearEquiv : RootTaxicabPlane ≃ₗ[ℝ] ℝ × ℝ where
  toFun := toProd
  invFun := ofProd
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem linearEquiv_apply (p : RootTaxicabPlane) : linearEquiv p = p.toProd := rfl

@[simp, grind =]
theorem linearEquiv_symm_apply (p : ℝ × ℝ) : linearEquiv.symm p = ofProd p := rfl

private lemma sqrt_add_le_sqrt_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a + b) ≤ √a + √b := by
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hsq : (√a + √b) ^ 2 = a + 2 * (√a * √b) + b := by
    calc (√a + √b) ^ 2 = √a ^ 2 + 2 * (√a * √b) + √b ^ 2 := by ring
      _ = a + 2 * (√a * √b) + b := by rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  have hprod : 0 ≤ √a * √b := by positivity
  linarith

/-- Root-taxicab metric $d_{\mathrm{SN}}(p, q) = \sqrt{|p_1 - q_1| + |p_2 - q_2|}$ on
`Metric.RootTaxicabPlane`. -/
noncomputable instance instMetricSpace : MetricSpace RootTaxicabPlane where
  dist p q := √(|p.toProd.1 - q.toProd.1| + |p.toProd.2 - q.toProd.2|)
  dist_self p := by simp
  dist_comm p q := by simp only [abs_sub_comm]
  dist_triangle p q r := by
    have h1 := abs_sub_le p.toProd.1 q.toProd.1 r.toProd.1
    have h2 := abs_sub_le p.toProd.2 q.toProd.2 r.toProd.2
    exact (Real.sqrt_le_sqrt (by linarith)).trans
      (sqrt_add_le_sqrt_add_sqrt (by positivity) (by positivity))
  eq_of_dist_eq_zero {p q} h := by
    have hsum : |p.toProd.1 - q.toProd.1| + |p.toProd.2 - q.toProd.2| = 0 :=
      (Real.sqrt_eq_zero (by positivity)).mp h
    have h1 : |p.toProd.1 - q.toProd.1| = 0 :=
      le_antisymm (by linarith [abs_nonneg (p.toProd.2 - q.toProd.2)]) (abs_nonneg _)
    have h2 : |p.toProd.2 - q.toProd.2| = 0 :=
      le_antisymm (by linarith [abs_nonneg (p.toProd.1 - q.toProd.1)]) (abs_nonneg _)
    exact RootTaxicabPlane.ext
      (Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp h1)) (sub_eq_zero.mp (abs_eq_zero.mp h2)))

theorem dist_def (p q : RootTaxicabPlane) :
    dist p q = √(|p.toProd.1 - q.toProd.1| + |p.toProd.2 - q.toProd.2|) := rfl

@[simp, grind =]
theorem dist_eq (p q : RootTaxicabPlane) :
    dist p q = √(|p.toProd.1 - q.toProd.1| + |p.toProd.2 - q.toProd.2|) := rfl

/-- Translation invariance of the metric on `Metric.RootTaxicabPlane`. -/
instance instIsIsometricVAdd : IsIsometricVAdd RootTaxicabPlane RootTaxicabPlane :=
  ⟨fun c ↦ Isometry.of_dist_eq fun p q ↦ by simp [vadd_eq_add]⟩

end RootTaxicabPlane

/-- Uniform equivalence between `Metric.RootTaxicabPlane` and `ℝ × ℝ`. -/
noncomputable def rootTaxicabPlaneUniformEquiv : RootTaxicabPlane ≃ᵤ ℝ × ℝ where
  toFun := RootTaxicabPlane.toProd
  invFun := RootTaxicabPlane.ofProd
  left_inv _ := rfl
  right_inv _ := rfl
  uniformContinuous_toFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨√ε, Real.sqrt_pos_of_pos hε, fun {p q} hpq ↦ by
      rw [RootTaxicabPlane.dist_eq] at hpq
      have hsum := (Real.sqrt_lt_sqrt_iff (by positivity)).mp hpq
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
      exact max_lt (by linarith [abs_nonneg (p.toProd.2 - q.toProd.2)])
        (by linarith [abs_nonneg (p.toProd.1 - q.toProd.1)])⟩
  uniformContinuous_invFun := Metric.uniformContinuous_iff.mpr fun ε hε ↦
    ⟨ε ^ 2 / 2, by positivity, fun {u v} huv ↦ by
      rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq] at huv
      rw [RootTaxicabPlane.dist_eq, RootTaxicabPlane.toProd_ofProd, RootTaxicabPlane.toProd_ofProd]
      exact (Real.sqrt_lt' hε).mpr
        (by linarith [(le_max_left _ _).trans_lt huv, (le_max_right _ _).trans_lt huv])⟩

@[simp, grind =] theorem rootTaxicabPlaneUniformEquiv_apply (p : RootTaxicabPlane) :
    rootTaxicabPlaneUniformEquiv p = p.toProd := rfl

@[simp, grind =] theorem rootTaxicabPlaneUniformEquiv_symm_apply (p : ℝ × ℝ) :
    rootTaxicabPlaneUniformEquiv.symm p = RootTaxicabPlane.ofProd p := rfl

/-- Homeomorphism between `Metric.RootTaxicabPlane` and `ℝ × ℝ`. -/
noncomputable def rootTaxicabPlaneHomeomorph : RootTaxicabPlane ≃ₜ ℝ × ℝ :=
  rootTaxicabPlaneUniformEquiv.toHomeomorph

@[simp, grind =] theorem rootTaxicabPlaneHomeomorph_apply (p : RootTaxicabPlane) :
    rootTaxicabPlaneHomeomorph p = p.toProd := rfl

@[simp, grind =] theorem rootTaxicabPlaneHomeomorph_symm_apply (p : ℝ × ℝ) :
    rootTaxicabPlaneHomeomorph.symm p = RootTaxicabPlane.ofProd p := rfl

/-- Completeness of `Metric.RootTaxicabPlane`. -/
instance instCompleteSpaceRootTaxicabPlane : CompleteSpace RootTaxicabPlane :=
  rootTaxicabPlaneUniformEquiv.completeSpace_iff.mpr inferInstance

/-- Joint continuity of scalar multiplication on `Metric.RootTaxicabPlane`. -/
instance instContinuousSMulRootTaxicabPlane : ContinuousSMul ℝ RootTaxicabPlane :=
  ⟨by
    have h : (fun p : ℝ × RootTaxicabPlane ↦ p.1 • p.2) =
        fun p ↦ rootTaxicabPlaneHomeomorph.symm (p.1 • rootTaxicabPlaneHomeomorph p.2) := rfl
    rw [h]
    exact rootTaxicabPlaneHomeomorph.symm.continuous.comp
      (continuous_fst.smul (rootTaxicabPlaneHomeomorph.continuous.comp continuous_snd))⟩

/-- `Metric.RootTaxicabPlane` is a ball-convex linear metric space. -/
instance instIsBallConvexLinearMetricRootTaxicabPlane :
    IsBallConvexLinearMetric RootTaxicabPlane := by
  refine isBallConvexLinearMetric_iff.mpr fun r hr p q hp hq ↦ ?_
  rw [mem_closedBall, RootTaxicabPlane.dist_eq, RootTaxicabPlane.toProd_zero, Prod.fst_zero,
    Prod.snd_zero, sub_zero, sub_zero] at hp hq ⊢
  refine Real.sqrt_le_iff.mpr ⟨hr.le, ?_⟩
  simp only [RootTaxicabPlane.toProd_smul, RootTaxicabPlane.toProd_add, Prod.smul_fst,
    Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2⁻¹ by norm_num)]
  linarith [(Real.sqrt_le_iff.mp hp).2, (Real.sqrt_le_iff.mp hq).2,
    abs_add_le p.toProd.1 q.toProd.1, abs_add_le p.toProd.2 q.toProd.2]

/-- In `Metric.RootTaxicabPlane`, $t \mapsto d_{\mathrm{SN}}(0, t \cdot v)$ is strictly increasing
on $[0, \infty)$ for every $v \neq 0$. -/
theorem strictMonoOn_dist_zero_smul_rootTaxicabPlane :
    ∀ v : RootTaxicabPlane, v ≠ 0 →
      StrictMonoOn (fun t : ℝ ↦ dist (0 : RootTaxicabPlane) (t • v)) (Ici 0) := by
  intro v hv s hs t ht hst
  have hc_pos : 0 < |v.toProd.1| + |v.toProd.2| := by
    by_contra! hle
    have h1 : |v.toProd.1| = 0 := le_antisymm (by linarith [abs_nonneg v.toProd.2]) (abs_nonneg _)
    have h2 : |v.toProd.2| = 0 := le_antisymm (by linarith [abs_nonneg v.toProd.1]) (abs_nonneg _)
    exact hv (RootTaxicabPlane.ext (Prod.ext (abs_eq_zero.mp h1) (abs_eq_zero.mp h2)))
  have h_eval : ∀ {u : ℝ}, 0 ≤ u →
      dist (0 : RootTaxicabPlane) (u • v) = √(u * (|v.toProd.1| + |v.toProd.2|)) :=
    fun {u} hu ↦ by
      simp only [RootTaxicabPlane.dist_eq, RootTaxicabPlane.toProd_zero,
        RootTaxicabPlane.toProd_smul, Prod.fst_zero, Prod.snd_zero, Prod.smul_fst, Prod.smul_snd,
        smul_eq_mul, zero_sub, abs_neg, abs_mul, abs_of_nonneg hu, mul_add]
  change dist (0 : RootTaxicabPlane) (s • v) < dist (0 : RootTaxicabPlane) (t • v)
  rw [h_eval hs, h_eval ht]
  exact Real.sqrt_lt_sqrt (mul_nonneg hs hc_pos.le) (mul_lt_mul_of_pos_right hst hc_pos)

/-- `Metric.RootTaxicabPlane` is a round metric space. -/
instance instIsRoundMetricSpaceRootTaxicabPlane : IsRoundMetricSpace RootTaxicabPlane := by
  refine isRoundMetricSpace_iff.mpr fun x r hr ↦
    Subset.antisymm closure_ball_subset_closedBall fun y hy ↦ ?_
  by_cases hyx : y = x
  · subst hyx; exact subset_closure (mem_ball_self hr)
  · refine Metric.mem_closure_iff.mpr fun ε hε ↦ ?_
    have hpos : 0 < dist y x := dist_pos.mpr hyx
    let w : RootTaxicabPlane := y - x
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr hyx
    have h0 : dist (0 : RootTaxicabPlane) ((0 : ℝ) • w) < ε := by
      simpa only [zero_smul, dist_self] using hε
    obtain ⟨δ, hδ, hδ_lt⟩ :=
      Metric.isOpen_iff.mp (isOpen_lt (continuous_dist_zero_smul w) continuous_const) 0 h0
    let s : ℝ := min (2⁻¹ : ℝ) (δ / 2)
    have hs_pos : 0 < s := lt_min (by norm_num) (half_pos hδ)
    have hs_lt1 : s < 1 := (min_le_left _ _).trans_lt (by norm_num)
    have hs_ball : s ∈ ball (0 : ℝ) δ := by
      rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs_pos]
      exact (min_le_right _ _).trans_lt (half_lt_self hδ)
    let z : RootTaxicabPlane := s • x + (1 - s) • y
    refine ⟨z, ?_, ?_⟩
    · rw [mem_ball]
      have hzx : z - x = (1 - s) • w := by simp only [z, w, sub_smul, one_smul, smul_sub]; abel
      have hlt : dist (0 : RootTaxicabPlane) ((1 - s) • w) <
          dist (0 : RootTaxicabPlane) ((1 : ℝ) • w) :=
        strictMonoOn_dist_zero_smul_rootTaxicabPlane w hw_ne (show (0 : ℝ) ≤ 1 - s by linarith)
          zero_le_one (by linarith)
      rw [dist_eq_dist_zero_sub, hzx]
      have hy_le : dist (0 : RootTaxicabPlane) ((1 : ℝ) • w) ≤ r := by
        rw [one_smul, ← dist_eq_dist_zero_sub]; exact mem_closedBall.mp hy
      exact hlt.trans_le hy_le
    · have hyz : y - z = s • w := by simp only [z, w, sub_smul, one_smul, smul_sub]; abel
      rw [dist_eq_dist_zero_sub, hyz]
      exact hδ_lt hs_ball

/-- `Metric.RootTaxicabPlane` is a sleek metric space. -/
instance instIsSleekMetricSpaceRootTaxicabPlane : IsSleekMetricSpace RootTaxicabPlane := by
  refine isSleekMetricSpace_iff.mpr fun x r hr ↦
    Subset.antisymm (fun y hy ↦ ?_) ball_subset_interior_closedBall
  by_contra hy_nb
  have hy_cb : dist y x ≤ r := mem_closedBall.mp (interior_subset hy)
  have hy_ge : r ≤ dist y x := not_lt.mp (mem_ball.not.mp hy_nb)
  have hr_eq : dist x y = r := by rw [dist_comm]; exact le_antisymm hy_cb hy_ge
  have hxy : x ≠ y := fun h ↦ hr.ne' (by simpa [h] using hr_eq.symm)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hy)
  have h0 : dist (0 : RootTaxicabPlane) ((0 : ℝ) • (y - x)) < ε := by
    simpa only [zero_smul, dist_self] using hε
  obtain ⟨δ, hδ, hδ_lt⟩ :=
    Metric.isOpen_iff.mp (isOpen_lt (continuous_dist_zero_smul (y - x)) continuous_const) 0 h0
  let t : ℝ := min (2⁻¹ : ℝ) (δ / 2)
  have ht_pos : 0 < t := lt_min (by norm_num) (half_pos hδ)
  have ht_ball : t ∈ ball (0 : ℝ) δ := by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
    exact (min_le_right _ _).trans_lt (half_lt_self hδ)
  let z : RootTaxicabPlane := (1 + t) • y - t • x
  have hzy : z - y = t • (y - x) := by simp only [z, add_smul, one_smul, smul_sub]; abel
  have hzx : z - x = (1 + t) • (y - x) := by simp only [z, add_smul, one_smul, smul_sub]; abel
  have hz_ball : z ∈ ball y ε := by
    rw [mem_ball, dist_eq_dist_zero_sub, hzy]; exact hδ_lt ht_ball
  have hz_cb : dist z x ≤ r := mem_closedBall.mp (hball hz_ball)
  have hlt : dist (0 : RootTaxicabPlane) ((1 : ℝ) • (y - x)) <
      dist (0 : RootTaxicabPlane) ((1 + t) • (y - x)) :=
    strictMonoOn_dist_zero_smul_rootTaxicabPlane (y - x) (sub_ne_zero.mpr hxy.symm)
      zero_le_one (show (0 : ℝ) ≤ 1 + t by linarith) (by linarith)
  rw [one_smul, ← dist_eq_dist_zero_sub, dist_comm, hr_eq, ← hzx, ← dist_eq_dist_zero_sub] at hlt
  exact hlt.not_ge hz_cb

/-- `Metric.RootTaxicabPlane` is not a strictly convex linear metric space. -/
theorem not_isStrictlyConvexLinearMetric_rootTaxicabPlane :
    ¬ IsStrictlyConvexLinearMetric RootTaxicabPlane := by
  intro hSC
  let e₁ : RootTaxicabPlane := RootTaxicabPlane.ofProd (1, 0)
  let e₂ : RootTaxicabPlane := RootTaxicabPlane.ofProd (0, 1)
  have he₁ : e₁ ∈ closedBall (0 : RootTaxicabPlane) 1 := by
    rw [mem_closedBall, RootTaxicabPlane.dist_eq]; simp [e₁]
  have he₂ : e₂ ∈ closedBall (0 : RootTaxicabPlane) 1 := by
    rw [mem_closedBall, RootTaxicabPlane.dist_eq]; simp [e₂]
  have hne : e₁ ≠ e₂ := fun h ↦ by
    have hval := congrArg (fun p ↦ p.toProd.1) h; norm_num [e₁, e₂] at hval
  have hmid := (isStrictlyConvexLinearMetric_iff.mp hSC) zero_lt_one he₁ he₂ hne
  rw [mem_ball, RootTaxicabPlane.dist_eq] at hmid
  simp only [e₁, e₂, RootTaxicabPlane.toProd_smul, RootTaxicabPlane.toProd_add,
    RootTaxicabPlane.toProd_zero, Prod.smul_fst, Prod.smul_snd,
    Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero, smul_eq_mul, sub_zero] at hmid
  norm_num at hmid

/-- `Metric.RootTaxicabPlane` is not a strictly ball-convex linear metric space. -/
theorem not_isStrictlyBallConvexLinearMetric_rootTaxicabPlane :
    ¬ IsStrictlyBallConvexLinearMetric RootTaxicabPlane := fun _ ↦
  not_isStrictlyConvexLinearMetric_rootTaxicabPlane
    (isStrictlyConvexLinearMetric_of_isStrictlyBallConvex_of_isRound (X := RootTaxicabPlane))

end Metric
