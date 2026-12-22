module

public import PaperLib.Topology.BorsukUlam.KuhnParity

/-!
# Antipodal Disks, Non-Constant Borsuk–Ulam, and Dai–Lam Classical Levels

This module develops closed Euclidean unit disks `AntipodalDisk` with their compact Hausdorff
antipodal $\mathbb{Z}/2\mathbb{Z}$-action, proves the unconditional all-dimension non-constant
Borsuk–Ulam theorem (`AntipodalSphere.not_restrictionHitsConstant_self_succ` and
`AntipodalSphere.borsukUlamNonConstantFor_succ`) via collar-cap suspension of putative
nullhomotopies (`AntipodalSphere.extendNullhomotopicSphereFun`), and introduces the Dai–Lam
classical level and colevel invariants in `EReal` (`EquivariantBorsukUlam.classicalLevel` and
`EquivariantBorsukUlam.classicalColevel`, exported at root) together with their threshold
characterizations, functoriality, and exact evaluations on disks, $\mathbb{Z}/2\mathbb{Z}$, and
spheres of every dimension.

## Main declarations

* `AntipodalDisk`, `not_isFixedPointFreeAction_antipodalDisk`, `not_isFreeAction_antipodalDisk`,
  and `restrictionHitsConstant_antipodalDisk`: closed unit disk $D^n \subset \mathbb{R}^n$ with
  compact Hausdorff antipodal $\mathbb{Z}/2\mathbb{Z}$-action fixed at `0`.
* `AntipodalSphere.BorsukUlamNonConstantFor`, `AntipodalSphere.extendNullhomotopicSphereFun`,
  `AntipodalSphere.not_restrictionHitsConstant_self_succ`, and
  `AntipodalSphere.borsukUlamNonConstantFor_succ`: collar-cap suspension of putative nullhomotopies
  and the unconditional non-constant Borsuk–Ulam theorem in all dimensions.
* `EquivariantBorsukUlam.classicalLevel`, `EquivariantBorsukUlam.classicalColevel`,
  `EquivariantBorsukUlam.classicalLevel_antipodalSphere`, and
  `EquivariantBorsukUlam.classicalColevel_antipodalSphere` (all exported at root): Dai–Lam
  classical level and colevel in `EReal`, threshold equivalences, functoriality, and exact
  evaluations on disks, $\mathbb{Z}/2\mathbb{Z}$, and spheres of every dimension.
-/

@[expose] public section

section AntipodalDisk

/-- Closed Euclidean unit disk $D^n \subset \mathbb{R}^n$ equipped with the antipodal
$\mathbb{Z}/2\mathbb{Z}$-action. -/
def AntipodalDisk (n : ℕ) : Type :=
  Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

lemma antipodalDisk_def (n : ℕ) :
    AntipodalDisk n = Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  rfl

namespace AntipodalDisk

variable {n : ℕ}

/-- Subtype topology on `AntipodalDisk n` inherited from `EuclideanSpace ℝ (Fin n)`. -/
instance instTopologicalSpace : TopologicalSpace (AntipodalDisk n) :=
  instTopologicalSpaceSubtype

/-- `AntipodalDisk n` is a Hausdorff (`T2Space`) topological space. -/
instance instT2Space : T2Space (AntipodalDisk n) :=
  instT2SpaceSubtype

/-- `AntipodalDisk n` is compact as the closed unit ball in finite-dimensional Euclidean space. -/
instance instCompactSpace : CompactSpace (AntipodalDisk n) :=
  isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- Coordinatewise extensionality for points of `AntipodalDisk n`. -/
@[ext]
lemma ext {x y : AntipodalDisk n} (h : ∀ i : Fin n, x.val i = y.val i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- The origin `0` of `AntipodalDisk n`. -/
instance instZero : Zero (AntipodalDisk n) :=
  ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩⟩

/-- Every coordinate of `(0 : AntipodalDisk n)` equals `0`. -/
@[simp, grind =]
lemma val_zero_apply (i : Fin n) : (0 : AntipodalDisk n).val i = 0 := rfl

/-- Antipodal scalar action of `Multiplicative (ZMod 2)` on `AntipodalDisk n`. -/
instance instSMul : SMul (Multiplicative (ZMod 2)) (AntipodalDisk n) where
  smul g x := ⟨zmod2Sign g • x.val, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_zmod2Sign, one_mul]
    exact mem_closedBall_zero_iff.mp x.property⟩

/-- Coordinate formula for the antipodal `Multiplicative (ZMod 2)`-action on `AntipodalDisk n`. -/
@[simp, grind =]
lemma val_smul_apply (g : Multiplicative (ZMod 2)) (x : AntipodalDisk n) (i : Fin n) :
    (g • x).val i = zmod2Sign g * x.val i := rfl

/-- Antipodal `MulAction` of `Multiplicative (ZMod 2)` on `AntipodalDisk n`. -/
instance instMulAction : MulAction (Multiplicative (ZMod 2)) (AntipodalDisk n) where
  one_smul x := ext fun i ↦ by simp
  mul_smul g₁ g₂ x := ext fun i ↦ by simp [zmod2Sign_mul, mul_assoc]

/-- Continuity of each scalar multiplication map `x ↦ g • x` on `AntipodalDisk n`. -/
instance instContinuousConstSMul : ContinuousConstSMul (Multiplicative (ZMod 2))
    (AntipodalDisk n) where
  continuous_const_smul g :=
    Continuous.subtype_mk ((continuous_const (y := zmod2Sign g)).smul continuous_subtypeVal) _

/-- Joint continuity of the antipodal `Multiplicative (ZMod 2)`-action on `AntipodalDisk n`. -/
instance instContinuousSMulZMod2 : ContinuousSMul (Multiplicative (ZMod 2)) (AntipodalDisk n) where
  continuous_smul :=
    continuous_prod_of_discrete_left.mpr continuous_const_smul

/-- Every positive-dimensional closed disk `AntipodalDisk (m + 1)` is nontrivial, containing both
`0` and the north pole of $S^m$. -/
instance instNontrivialSucc (m : ℕ) : Nontrivial (AntipodalDisk (m + 1)) :=
  ⟨⟨0, ⟨(AntipodalSphere.northPole m).val,
    Metric.sphere_subset_closedBall (AntipodalSphere.northPole m).property⟩, fun h ↦ by
      have h0 := congrArg (fun x : AntipodalDisk (m + 1) ↦ x.val 0) h
      rw [val_zero_apply] at h0
      simp [AntipodalSphere.northPole_zero] at h0⟩⟩

/-- The antipodal `Multiplicative (ZMod 2)`-action fixes the origin `0 : AntipodalDisk n`. -/
@[simp]
lemma smul_zero (g : Multiplicative (ZMod 2)) : g • (0 : AntipodalDisk n) = 0 :=
  ext fun i ↦ by simp

end AntipodalDisk

/-- The antipodal action of `Multiplicative (ZMod 2)` on `AntipodalDisk n` fixes `0`, so it is not
fixed-point-free. -/
theorem not_isFixedPointFreeAction_antipodalDisk (n : ℕ) :
    ¬ IsFixedPointFreeAction (Multiplicative (ZMod 2)) (AntipodalDisk n) :=
  fun h ↦ let ⟨g, hg⟩ := h 0; hg (AntipodalDisk.smul_zero g)

/-- The antipodal action of `Multiplicative (ZMod 2)` on `AntipodalDisk n` is not free. -/
theorem not_isFreeAction_antipodalDisk (n : ℕ) :
    ¬ IsFreeAction (Multiplicative (ZMod 2)) (AntipodalDisk n) :=
  fun h ↦ not_isFixedPointFreeAction_antipodalDisk n h.isFixedPointFreeAction

/-- Every `Multiplicative (ZMod 2)`-space `X` admits the constant equivariant map to
`AntipodalDisk n` at `0`, so `RestrictionHitsConstant` holds for every subgroup `H`. -/
theorem restrictionHitsConstant_antipodalDisk (X : Type*) [TopologicalSpace X]
    [MulAction (Multiplicative (ZMod 2)) X] (H : Subgroup (Multiplicative (ZMod 2))) (n : ℕ) :
    RestrictionHitsConstant (Multiplicative (ZMod 2)) H X (AntipodalDisk n) :=
  RestrictionHitsConstant.of_fixedPoint H X (y₀ := (0 : AntipodalDisk n)) AntipodalDisk.smul_zero

/-- On the empty sphere `AntipodalSphere 0`, the unique map into `AntipodalSphere 1` hits a
constant homotopy class upon restricting to `⊥`. -/
theorem restrictionHitsConstant_zmod2_empty :
    RestrictionHitsConstant (Multiplicative (ZMod 2))
      (⊥ : Subgroup (Multiplicative (ZMod 2))) (AntipodalSphere 0) (AntipodalSphere 1) := by
  refine ⟨EquivariantHomotopyClasses.mk (EquivariantMap.ofIsEmpty _ _ _), ?_⟩
  have heq : (EquivariantMap.ofIsEmpty (Multiplicative (ZMod 2))
      (AntipodalSphere 0) (AntipodalSphere 1)).restrictSubgroup
        (⊥ : Subgroup (Multiplicative (ZMod 2))) =
      EquivariantMap.constOfFixed (⊥ : Subgroup (Multiplicative (ZMod 2))) (AntipodalSphere 0)
        (AntipodalSphere.northPole 0) (fun h ↦ by rw [Subsingleton.elim h 1, one_smul]) := by
    ext x
    exact isEmptyElim x
  rw [EquivariantHomotopyClasses.restrictSubgroup_mk, heq]
  exact EquivariantHomotopyClasses.isConstantClass_constOfFixed (AntipodalSphere.northPole 0) _

/-- Every sphere `AntipodalSphere n` admits at least its identity equivariant self-map. -/
theorem not_isEmpty_equivariantMap_antipodalSphere_self (n : ℕ) :
    ¬ IsEmpty (EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere n) (AntipodalSphere n)) :=
  fun h ↦ h.false (EquivariantMap.id (Multiplicative (ZMod 2)) (AntipodalSphere n))

end AntipodalDisk

section NonConstantBorsukUlam

open unitInterval

namespace AntipodalSphere

/-- `BorsukUlamNonConstantFor n` holds when `1 ≤ n` and the forgetful restriction map
`[S^{n-1}, S^{n-1}]^{ℤ/2} → [S^{n-1}, S^{n-1}]^{⊥}` does not hit a constant homotopy class. -/
def BorsukUlamNonConstantFor (n : ℕ) : Prop :=
  1 ≤ n ∧ ¬ RestrictionHitsConstant (Multiplicative (ZMod 2))
    (⊥ : Subgroup (Multiplicative (ZMod 2))) (AntipodalSphere n) (AntipodalSphere n)

/-- Unfolding characterization of `AntipodalSphere.BorsukUlamNonConstantFor`. -/
@[simp, grind =]
lemma borsukUlamNonConstantFor_iff (n : ℕ) :
    BorsukUlamNonConstantFor n ↔
      1 ≤ n ∧ ¬ RestrictionHitsConstant (Multiplicative (ZMod 2))
        (⊥ : Subgroup (Multiplicative (ZMod 2))) (AntipodalSphere n) (AntipodalSphere n) :=
  Iff.rfl

/-- At `n = 0`, `AntipodalSphere.BorsukUlamNonConstantFor 0` is false. -/
theorem not_borsukUlamNonConstantFor_zero : ¬ BorsukUlamNonConstantFor 0 := by
  simp

/-- At `n = 1` ($S^0$), no `Multiplicative (ZMod 2)`-equivariant self-map of `AntipodalSphere 1`
is nullhomotopic. -/
theorem borsukUlamNonConstantFor_one : BorsukUlamNonConstantFor 1 :=
  ⟨le_rfl, fun h ↦ not_restrictionHitsConstant_zmod2_self
    ((h.of_equivariantMap_left zmod2EquivariantHomeomorphSphereOne.toEquivariantMap
      ).of_equivariantMap_right zmod2EquivariantHomeomorphSphereOne.symm.toEquivariantMap)⟩

/-- `extendNullhomotopicSphereFun F` suspends a continuous homotopy
`F : C(I × AntipodalSphere (k + 2), AntipodalSphere (k + 2))` along the head coordinate of
`AntipodalSphere (k + 3)` via `realSignToZMod2`, `sphereUnjoinParam`, and `normalizedTail`. -/
noncomputable def extendNullhomotopicSphereFun {k : ℕ}
    (F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2)))
    (y : AntipodalSphere (k + 3)) : AntipodalSphere (k + 2) :=
  let s := realSignToZMod2 (y.val 0)
  s • F (sphereUnjoinParam (y.val 0), s • normalizedTail y)

lemma extendNullhomotopicSphereFun_def {k : ℕ}
    (F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))) :
    extendNullhomotopicSphereFun F = fun y : AntipodalSphere (k + 3) ↦
      realSignToZMod2 (y.val 0) • F (sphereUnjoinParam (y.val 0),
        realSignToZMod2 (y.val 0) • normalizedTail y) := rfl

/-- Pointwise evaluation formula for `AntipodalSphere.extendNullhomotopicSphereFun`. -/
@[simp, grind =]
lemma extendNullhomotopicSphereFun_apply {k : ℕ}
    (F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2)))
    (y : AntipodalSphere (k + 3)) :
    extendNullhomotopicSphereFun F y =
      realSignToZMod2 (y.val 0) • F (sphereUnjoinParam (y.val 0),
        realSignToZMod2 (y.val 0) • normalizedTail y) := rfl

private lemma mul_self_eq_one_zmod2 (u : Multiplicative (ZMod 2)) : u * u = 1 := by
  revert u; decide

/-- On the equatorial collar `|y.1 0| ≤ 1 / 3`, if `F (0, x) = f x` for a
`Multiplicative (ZMod 2)`-equivariant map `f`, then `extendNullhomotopicSphereFun F y` equals
`f (normalizedTail y)`. -/
lemma extendNullhomotopicSphereFun_of_abs_le {k : ℕ}
    {f : EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    {F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    (hF0 : ∀ x, F (0, x) = f x) {y : AntipodalSphere (k + 3)} (hy : |y.val 0| ≤ 1 / 3) :
    extendNullhomotopicSphereFun F y = f (normalizedTail y) := by
  rw [extendNullhomotopicSphereFun_apply, sphereUnjoinParam_eq_zero_of_abs_le hy, hF0,
    f.map_smul, ← mul_smul, mul_self_eq_one_zmod2, one_smul]

/-- On the polar caps `2 / 3 ≤ |y.1 0|`, if `F (1, x) = y₀` for all `x`, then
`extendNullhomotopicSphereFun F y` equals `realSignToZMod2 (y.1 0) • y₀`. -/
lemma extendNullhomotopicSphereFun_of_le_abs {k : ℕ} {y₀ : AntipodalSphere (k + 2)}
    {F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    (hF1 : ∀ x, F (1, x) = y₀) {y : AntipodalSphere (k + 3)} (hy : 2 / 3 ≤ |y.val 0|) :
    extendNullhomotopicSphereFun F y = realSignToZMod2 (y.val 0) • y₀ := by
  rw [extendNullhomotopicSphereFun_apply, sphereUnjoinParam_eq_one_of_le_abs hy, hF1]

/-- `extendNullhomotopicSphereFun F` is continuous at every point `y₀'` of the open upper band
`0 < y₀'.1 0 < 1`. -/
lemma continuousAt_extendNullhomotopicSphereFun_of_pos {k : ℕ}
    (F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2)))
    {y₀' : AntipodalSphere (k + 3)} (h0 : 0 < y₀'.val 0) (h1 : y₀'.val 0 < 1) :
    ContinuousAt (extendNullhomotopicSphereFun F) y₀' := by
  have hopen : IsOpen {y : AntipodalSphere (k + 3) | 0 < y.val 0 ∧ y.val 0 < 1} :=
    (isOpen_lt continuous_const (continuous_head (k + 2))).inter
      (isOpen_lt (continuous_head (k + 2)) continuous_const)
  have hc1 : ContinuousAt (fun y : AntipodalSphere (k + 3) ↦
      F (sphereUnjoinParam (y.val 0), normalizedTail y)) y₀' :=
    F.continuous.continuousAt.comp (((continuous_sphereUnjoinParam.comp
      (continuous_head (k + 2))).continuousAt).prodMk
      (continuousAt_normalizedTail (by rw [abs_of_pos h0]; exact h1)))
  refine hc1.congr_of_eventuallyEq ?_
  filter_upwards [hopen.mem_nhds ⟨h0, h1⟩] with y hy
  rw [extendNullhomotopicSphereFun_apply, realSignToZMod2_of_nonneg hy.1.le, one_smul, one_smul]

/-- When `F` connects a `Multiplicative (ZMod 2)`-equivariant map `f` at `0` to a constant `y₀` at
`1`, `extendNullhomotopicSphereFun F` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma extendNullhomotopicSphereFun_smul {k : ℕ}
    {f : EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    {y₀ : AntipodalSphere (k + 2)}
    {F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    (hF0 : ∀ x, F (0, x) = f x) (hF1 : ∀ x, F (1, x) = y₀)
    (u : Multiplicative (ZMod 2)) (y : AntipodalSphere (k + 3)) :
    extendNullhomotopicSphereFun F (u • y) = u • extendNullhomotopicSphereFun F y := by
  rcases eq_or_ne u 1 with rfl | hu
  · simp
  · rw [eq_ofAdd_one_of_ne_one hu]
    let γ := Multiplicative.ofAdd (1 : ZMod 2)
    have hy0 : (γ • y).val 0 = -y.val 0 := by simp [γ]
    by_cases hmid : |y.val 0| ≤ 1 / 3
    · have hmid' : |(γ • y).val 0| ≤ 1 / 3 := by rw [hy0, abs_neg]; exact hmid
      rw [extendNullhomotopicSphereFun_of_abs_le hF0 hmid',
        extendNullhomotopicSphereFun_of_abs_le hF0 hmid,
        normalizedTail_smul_of_abs_lt_one γ (by linarith), f.map_smul]
    · have hy_ne : y.val 0 ≠ 0 := fun hz ↦ hmid (by simp [hz])
      by_cases hcap : 2 / 3 ≤ |y.val 0|
      · have hcap' : 2 / 3 ≤ |(γ • y).val 0| := by rw [hy0, abs_neg]; exact hcap
        rw [extendNullhomotopicSphereFun_of_le_abs hF1 hcap',
          extendNullhomotopicSphereFun_of_le_abs hF1 hcap, hy0, realSignToZMod2_neg hy_ne, mul_smul]
      · have hlt1 : |y.val 0| < 1 := by
          have := abs_apply_le_one y 0
          rcases lt_or_eq_of_le this with h | h
          · exact h
          · exfalso; exact hcap (by linarith)
        rw [extendNullhomotopicSphereFun_apply, extendNullhomotopicSphereFun_apply,
          hy0, sphereUnjoinParam_neg, realSignToZMod2_neg hy_ne,
          normalizedTail_smul_of_abs_lt_one γ hlt1, mul_smul]
        have hcomm : (γ * realSignToZMod2 (y.val 0)) • (γ • normalizedTail y) =
            realSignToZMod2 (y.val 0) • normalizedTail y := by
          rw [← mul_smul, mul_right_comm, mul_self_eq_one_zmod2, one_mul]
        rw [hcomm]

/-- When `F` connects a `Multiplicative (ZMod 2)`-equivariant map `f` at `0` to a constant `y₀` at
`1`, `extendNullhomotopicSphereFun F` is continuous on `AntipodalSphere (k + 3)`. -/
lemma continuous_extendNullhomotopicSphereFun {k : ℕ}
    {f : EquivariantMap (Multiplicative (ZMod 2))
      (AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    {y₀ : AntipodalSphere (k + 2)}
    {F : ContinuousMap (I × AntipodalSphere (k + 2)) (AntipodalSphere (k + 2))}
    (hF0 : ∀ x, F (0, x) = f x) (hF1 : ∀ x, F (1, x) = y₀) :
    Continuous (extendNullhomotopicSphereFun F) := by
  rw [continuous_iff_continuousAt]
  intro y₀'
  by_cases h1 : |y₀'.val 0| < 1 / 3
  · have hopen : IsOpen {y : AntipodalSphere (k + 3) | |y.val 0| < 1 / 3} :=
      isOpen_lt (continuous_abs.comp (continuous_head (k + 2))) continuous_const
    exact ((f.continuous.continuousAt.comp (continuousAt_normalizedTail
      (by linarith))).congr_of_eventuallyEq (by
        filter_upwards [hopen.mem_nhds h1] with y hy
        exact extendNullhomotopicSphereFun_of_abs_le hF0 hy.le))
  · by_cases h2 : 2 / 3 < |y₀'.val 0|
    · by_cases hpos : 0 ≤ y₀'.val 0
      · have hopen : IsOpen {y : AntipodalSphere (k + 3) | 2 / 3 < y.val 0} :=
          isOpen_lt continuous_const (continuous_head (k + 2))
        have hmem : 2 / 3 < y₀'.val 0 := by rwa [abs_of_nonneg hpos] at h2
        exact continuousAt_const.congr_of_eventuallyEq (by
          filter_upwards [hopen.mem_nhds hmem] with y (hy : 2 / 3 < y.val 0)
          rw [extendNullhomotopicSphereFun_of_le_abs hF1
            (by rw [abs_of_pos (by linarith)]; exact hy.le),
            realSignToZMod2_of_nonneg (by linarith), one_smul])
      · let γ := Multiplicative.ofAdd (1 : ZMod 2)
        have hopen : IsOpen {y : AntipodalSphere (k + 3) | y.val 0 < -(2 / 3)} :=
          isOpen_lt (continuous_head (k + 2)) continuous_const
        have hmem : y₀'.val 0 < -(2 / 3) := by rw [abs_of_neg (not_le.mp hpos)] at h2; linarith
        exact (continuousAt_const (y := γ • y₀)).congr_of_eventuallyEq (by
          filter_upwards [hopen.mem_nhds hmem] with y (hy : y.val 0 < -(2 / 3))
          rw [extendNullhomotopicSphereFun_of_le_abs hF1
            (by rw [abs_of_neg (by linarith)]; linarith),
            realSignToZMod2_of_neg (by linarith)])
    · by_cases hpos : 0 ≤ y₀'.val 0
      · rw [abs_of_nonneg hpos] at h1 h2
        exact continuousAt_extendNullhomotopicSphereFun_of_pos F (by linarith) (by linarith)
      · let γ := Multiplicative.ofAdd (1 : ZMod 2)
        have hneg0 : 0 < (γ • y₀').val 0 := by simp [γ]; linarith [not_le.mp hpos]
        have hneg1 : (γ • y₀').val 0 < 1 := by
          rw [abs_of_neg (not_le.mp hpos)] at h2; simp [γ]; linarith
        have hc := ((continuous_const_smul γ).continuousAt.comp
          ((continuousAt_extendNullhomotopicSphereFun_of_pos F hneg0 hneg1).comp
            (continuous_const_smul γ).continuousAt))
        refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
        simp only [Function.comp_apply]
        rw [extendNullhomotopicSphereFun_smul hF0 hF1 γ y, ← mul_smul,
          mul_self_eq_one_zmod2, one_smul]

/-- For every dimension $m \in \mathbb{N}$, the forgetful restriction
`[S^m, S^m]^{ℤ/2} → [S^m, S^m]^{⊥}` never hits a constant homotopy class. -/
theorem not_restrictionHitsConstant_self_succ (m : ℕ) :
    ¬ RestrictionHitsConstant (Multiplicative (ZMod 2))
      (⊥ : Subgroup (Multiplicative (ZMod 2)))
      (AntipodalSphere (m + 1)) (AntipodalSphere (m + 1)) := by
  rcases m with _ | k
  · exact borsukUlamNonConstantFor_one.2
  · rintro ⟨c, y₀, _, hc⟩
    induction c using EquivariantHomotopyClasses.ind with
    | h f =>
      rw [EquivariantHomotopyClasses.restrictSubgroup_mk,
        EquivariantHomotopyClasses.mk_eq_mk_iff] at hc
      rcases hc with ⟨F⟩
      have hF0 : ∀ x, F.toContinuousMap (0, x) = f x := fun x ↦ F.map_zero_left x
      have hF1 : ∀ x, F.toContinuousMap (1, x) = y₀ := fun x ↦ F.map_one_left x
      exact no_antipodal_map_sphere_succ (k + 2)
        (extendNullhomotopicSphereFun F.toContinuousMap)
        (continuous_extendNullhomotopicSphereFun hF0 hF1)
        (extendNullhomotopicSphereFun_smul hF0 hF1)

/-- For every $m \in \mathbb{N}$, the Borsuk–Ulam non-constancy property
`AntipodalSphere.BorsukUlamNonConstantFor (m + 1)` holds unconditionally. -/
theorem borsukUlamNonConstantFor_succ (m : ℕ) : BorsukUlamNonConstantFor (m + 1) :=
  ⟨Nat.succ_pos m, not_restrictionHitsConstant_self_succ m⟩

end AntipodalSphere

end NonConstantBorsukUlam

section ClassicalLevelAndColevel

namespace EquivariantBorsukUlam

section General

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  [SMul (Multiplicative (ZMod 2)) X] [SMul (Multiplicative (ZMod 2)) Y]

variable (X) in
/-- Set of extended real numbers `(n : EReal)` for positive integers `n ≥ 1` such that
`[X, S^{n-1}]^{ℤ/2}` is nonempty. -/
def classicalLevelSet : Set EReal :=
  { x : EReal | ∃ n : ℕ, 1 ≤ n ∧ x = (n : EReal) ∧
    Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X (AntipodalSphere n)) }

/-- Membership characterization for `EquivariantBorsukUlam.classicalLevelSet`. -/
@[simp, grind =]
lemma mem_classicalLevelSet_iff {x : EReal} :
    x ∈ classicalLevelSet X ↔ ∃ n : ℕ, 1 ≤ n ∧ x = (n : EReal) ∧
      Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) X (AntipodalSphere n)) :=
  Iff.rfl

variable (X) in
/-- Dai–Lam classical level $\mathrm{level}(X) = \inf \mathcal{L}(X)$ of a
$\mathbb{Z}/2\mathbb{Z}$-space `X` in `EReal`. -/
noncomputable def classicalLevel : EReal :=
  sInf (classicalLevelSet X)

variable (X) in
lemma classicalLevel_def : classicalLevel X = sInf (classicalLevelSet X) := rfl

variable (Y) in
/-- Set of extended real numbers `(n : EReal)` for positive integers `n ≥ 1` such that
`[S^{n-1}, Y]^{ℤ/2}` is nonempty. -/
def classicalColevelSet : Set EReal :=
  { x : EReal | ∃ n : ℕ, 1 ≤ n ∧ x = (n : EReal) ∧
    Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) (AntipodalSphere n) Y) }

/-- Membership characterization for `EquivariantBorsukUlam.classicalColevelSet`. -/
@[simp, grind =]
lemma mem_classicalColevelSet_iff {x : EReal} :
    x ∈ classicalColevelSet Y ↔ ∃ n : ℕ, 1 ≤ n ∧ x = (n : EReal) ∧
      Nonempty (EquivariantHomotopyClasses (Multiplicative (ZMod 2)) (AntipodalSphere n) Y) :=
  Iff.rfl

variable (Y) in
/-- Dai–Lam classical colevel $\mathrm{colevel}(Y) = \sup \mathcal{C}(Y)$ of a
$\mathbb{Z}/2\mathbb{Z}$-space `Y` in `EReal`. -/
noncomputable def classicalColevel : EReal :=
  sSup (classicalColevelSet Y)

variable (Y) in
lemma classicalColevel_def : classicalColevel Y = sSup (classicalColevelSet Y) := rfl

variable (X) in
/-- For every $\mathbb{Z}/2\mathbb{Z}$-space `X`, `1 ≤ classicalLevel X`. -/
theorem one_le_classicalLevel : (1 : EReal) ≤ classicalLevel X := by
  refine le_sInf ?_
  rintro x ⟨n, hn, rfl, _⟩
  exact_mod_cast hn

variable (X) in
/-- For `1 ≤ n`, `classicalLevel X ≤ n` if and only if
`EquivariantMap (Multiplicative (ZMod 2)) X (AntipodalSphere n)` is nonempty. -/
theorem classicalLevel_le_natCast_iff {n : ℕ} (hn : 1 ≤ n) :
    classicalLevel X ≤ (n : EReal) ↔
      Nonempty (EquivariantMap (Multiplicative (ZMod 2)) X (AntipodalSphere n)) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ sInf_le ⟨n, hn, rfl, ⟨EquivariantHomotopyClasses.mk f⟩⟩⟩
  have hlt : sInf (classicalLevelSet X) < ((n + 1 : ℕ) : EReal) :=
    lt_of_le_of_lt h (by exact_mod_cast Nat.lt_succ_self n)
  rw [sInf_lt_iff] at hlt
  rcases hlt with ⟨_, ⟨m, _, rfl, ⟨c⟩⟩, hmn⟩
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  exact ⟨(AntipodalSphere.castLe (Nat.le_of_lt_succ (by exact_mod_cast hmn))).comp f⟩

variable (Y) in
/-- For `1 ≤ n`, `n ≤ classicalColevel Y` if and only if
`EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere n) Y` is nonempty. -/
theorem natCast_le_classicalColevel_iff {n : ℕ} (hn : 1 ≤ n) :
    (n : EReal) ≤ classicalColevel Y ↔
      Nonempty (EquivariantMap (Multiplicative (ZMod 2)) (AntipodalSphere n) Y) := by
  refine ⟨fun h ↦ ?_, fun ⟨f⟩ ↦ le_sSup ⟨n, hn, rfl, ⟨EquivariantHomotopyClasses.mk f⟩⟩⟩
  have hlt : ((n - 1 : ℕ) : EReal) < sSup (classicalColevelSet Y) :=
    lt_of_lt_of_le (by exact_mod_cast Nat.sub_lt hn zero_lt_one) h
  rw [lt_sSup_iff] at hlt
  rcases hlt with ⟨_, ⟨m, _, rfl, ⟨c⟩⟩, hnm⟩
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  exact ⟨f.comp (AntipodalSphere.castLe (Nat.le_of_pred_lt (by exact_mod_cast hnm)))⟩

/-- Monotonicity of `EquivariantBorsukUlam.classicalLevel` along a
$\mathbb{Z}/2\mathbb{Z}$-equivariant map `X → Y`. -/
theorem classicalLevel_le_of_equivariantMap
    (f : EquivariantMap (Multiplicative (ZMod 2)) X Y) :
    classicalLevel X ≤ classicalLevel Y :=
  sInf_le_sInf fun _ ⟨n, hn, hx, ⟨c⟩⟩ ↦ ⟨n, hn, hx, ⟨EquivariantHomotopyClasses.precomp f c⟩⟩

/-- Invariance of `EquivariantBorsukUlam.classicalLevel` under mutual
$\mathbb{Z}/2\mathbb{Z}$-equivariant maps. -/
theorem classicalLevel_eq_of_equivariantMap
    (f : EquivariantMap (Multiplicative (ZMod 2)) X Y)
    (g : EquivariantMap (Multiplicative (ZMod 2)) Y X) :
    classicalLevel X = classicalLevel Y :=
  le_antisymm (classicalLevel_le_of_equivariantMap f) (classicalLevel_le_of_equivariantMap g)

/-- Monotonicity of `EquivariantBorsukUlam.classicalColevel` along a
$\mathbb{Z}/2\mathbb{Z}$-equivariant map `X → Y`. -/
theorem classicalColevel_le_of_equivariantMap
    (f : EquivariantMap (Multiplicative (ZMod 2)) X Y) :
    classicalColevel X ≤ classicalColevel Y :=
  sSup_le_sSup fun _ ⟨n, hn, hx, ⟨c⟩⟩ ↦ ⟨n, hn, hx, ⟨EquivariantHomotopyClasses.postcomp f c⟩⟩

/-- Invariance of `EquivariantBorsukUlam.classicalColevel` under mutual
$\mathbb{Z}/2\mathbb{Z}$-equivariant maps. -/
theorem classicalColevel_eq_of_equivariantMap
    (f : EquivariantMap (Multiplicative (ZMod 2)) X Y)
    (g : EquivariantMap (Multiplicative (ZMod 2)) Y X) :
    classicalColevel X = classicalColevel Y :=
  le_antisymm (classicalColevel_le_of_equivariantMap f) (classicalColevel_le_of_equivariantMap g)

variable (X) in
/-- Every empty $\mathbb{Z}/2\mathbb{Z}$-space `X` has `classicalLevel X = 1`. -/
@[simp, grind =]
theorem classicalLevel_of_isEmpty [IsEmpty X] : classicalLevel X = 1 :=
  le_antisymm (Nat.cast_one (R := EReal) ▸ (classicalLevel_le_natCast_iff X le_rfl).mpr
    ⟨EquivariantMap.ofIsEmpty _ _ _⟩) (one_le_classicalLevel X)

variable (X) in
/-- Every empty $\mathbb{Z}/2\mathbb{Z}$-space `X` has `classicalColevel X = ⊥`. -/
@[simp, grind =]
theorem classicalColevel_of_isEmpty [IsEmpty X] : classicalColevel X = ⊥ := by
  rw [classicalColevel, sSup_eq_bot]
  rintro _ ⟨n, hn, rfl, ⟨c⟩⟩
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  exact isEmptyElim (f (Nat.sub_add_cancel hn ▸ AntipodalSphere.northPole (n - 1)))

end General

section Evaluations

/-- If a $\mathbb{Z}/2\mathbb{Z}$-space `Z` with a `MulAction` is not fixed-point-free, then
`classicalLevel Z = ⊤`. -/
theorem classicalLevel_eq_top_of_not_isFixedPointFreeAction {Z : Type*} [TopologicalSpace Z]
    [MulAction (Multiplicative (ZMod 2)) Z]
    (h : ¬ IsFixedPointFreeAction (Multiplicative (ZMod 2)) Z) :
    classicalLevel Z = ⊤ := by
  rw [classicalLevel, sInf_eq_top]
  rintro _ ⟨n, _, rfl, ⟨c⟩⟩
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  exact False.elim (h
    (IsFreeAction.of_equivariantMap f AntipodalSphere.isFreeAction_zmod2).isFixedPointFreeAction)

/-- Every closed Euclidean unit disk `AntipodalDisk n` has infinite classical level `⊤`. -/
@[simp]
theorem classicalLevel_antipodalDisk (n : ℕ) : classicalLevel (AntipodalDisk n) = ⊤ :=
  classicalLevel_eq_top_of_not_isFixedPointFreeAction (not_isFixedPointFreeAction_antipodalDisk n)

/-- Upper bound `classicalLevel (AntipodalSphere (m + 1)) ≤ m + 1` witnessed by the identity map. -/
theorem classicalLevel_antipodalSphere_le (m : ℕ) :
    classicalLevel (AntipodalSphere (m + 1)) ≤ ((m + 1 : ℕ) : EReal) :=
  (classicalLevel_le_natCast_iff (AntipodalSphere (m + 1)) (Nat.succ_pos m)).mpr
    ⟨EquivariantMap.id (Multiplicative (ZMod 2)) (AntipodalSphere (m + 1))⟩

/-- Lower bound `n ≤ classicalColevel (AntipodalSphere n)` for `1 ≤ n` witnessed by the identity
map. -/
theorem le_classicalColevel_antipodalSphere {n : ℕ} (hn : 1 ≤ n) :
    (n : EReal) ≤ classicalColevel (AntipodalSphere n) :=
  le_sSup ⟨n, hn, rfl,
    ⟨EquivariantHomotopyClasses.mk
      (EquivariantMap.id (Multiplicative (ZMod 2)) (AntipodalSphere n))⟩⟩

/-- Bidirectional characterization: `AntipodalSphere.BorsukUlamFor n` holds if and only if
`classicalLevel (AntipodalSphere (n + 1)) = n + 1`. -/
theorem borsukUlamFor_iff_classicalLevel_eq (n : ℕ) :
    AntipodalSphere.BorsukUlamFor n ↔
      classicalLevel (AntipodalSphere (n + 1)) = ((n + 1 : ℕ) : EReal) := by
  refine ⟨fun hbu ↦ le_antisymm (classicalLevel_antipodalSphere_le n) (le_sInf ?_), fun heq ↦ ?_⟩
  · rintro _ ⟨m, _, rfl, ⟨c⟩⟩
    by_contra hlt
    have hmn : m ≤ n := Nat.le_of_lt_succ (by exact_mod_cast not_le.mp hlt)
    obtain ⟨f, _⟩ := Quotient.exists_rep c
    exact hbu.false ((AntipodalSphere.castLe hmn).comp f)
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact AntipodalSphere.borsukUlamFor_zero
    · refine ⟨fun f ↦ ?_⟩
      have hle := (classicalLevel_le_natCast_iff (AntipodalSphere (n + 1)) hn).mpr ⟨f⟩
      rw [heq] at hle
      have := Nat.cast_le.mp hle
      omega

/-- Bidirectional characterization: for `1 ≤ n`, `AntipodalSphere.BorsukUlamFor n` holds if and
only if `classicalColevel (AntipodalSphere n) = n`. -/
theorem borsukUlamFor_iff_classicalColevel_eq {n : ℕ} (hn : 1 ≤ n) :
    AntipodalSphere.BorsukUlamFor n ↔ classicalColevel (AntipodalSphere n) = (n : EReal) := by
  refine ⟨fun hbu ↦ le_antisymm (sSup_le ?_) (le_classicalColevel_antipodalSphere hn),
    fun heq ↦ ⟨fun f ↦ ?_⟩⟩
  · rintro _ ⟨k, _, rfl, ⟨c⟩⟩
    by_contra hlt
    have hnk : n + 1 ≤ k := Nat.succ_le_of_lt (by exact_mod_cast not_le.mp hlt)
    obtain ⟨f, _⟩ := Quotient.exists_rep c
    exact hbu.false (f.comp (AntipodalSphere.castLe hnk))
  · have hle := (natCast_le_classicalColevel_iff (AntipodalSphere n) (Nat.succ_pos n)).mpr ⟨f⟩
    rw [heq] at hle
    have := Nat.cast_le.mp hle
    omega

/-- Unconditional Dai–Lam classical level of the $m$-sphere $S^m = \mathrm{AntipodalSphere}\ (m+1)$
in every dimension: `classicalLevel (AntipodalSphere (m + 1)) = m + 1`. -/
@[simp]
theorem classicalLevel_antipodalSphere (m : ℕ) :
    classicalLevel (AntipodalSphere (m + 1)) = ((m + 1 : ℕ) : EReal) :=
  (borsukUlamFor_iff_classicalLevel_eq m).mp (borsukUlamFor m)

/-- Unconditional Dai–Lam classical colevel of the $m$-sphere
$S^m = \mathrm{AntipodalSphere}\ (m+1)$ in every dimension:
`classicalColevel (AntipodalSphere (m + 1)) = m + 1`. -/
@[simp]
theorem classicalColevel_antipodalSphere (m : ℕ) :
    classicalColevel (AntipodalSphere (m + 1)) = ((m + 1 : ℕ) : EReal) :=
  (borsukUlamFor_iff_classicalColevel_eq (Nat.succ_pos m)).mp (borsukUlamFor (m + 1))

/-- Exact classical level of the $0$-sphere $S^0 = \mathrm{AntipodalSphere}\ 1$:
`classicalLevel (AntipodalSphere 1) = 1`. -/
theorem classicalLevel_antipodalSphere_one : classicalLevel (AntipodalSphere 1) = 1 := by
  simp

/-- Exact classical level of the circle $S^1 = \mathrm{AntipodalSphere}\ 2$:
`classicalLevel (AntipodalSphere 2) = 2`. -/
theorem classicalLevel_antipodalSphere_two : classicalLevel (AntipodalSphere 2) = 2 := by
  simp

/-- Exact classical colevel of the $0$-sphere $S^0 = \mathrm{AntipodalSphere}\ 1$:
`classicalColevel (AntipodalSphere 1) = 1`. -/
theorem classicalColevel_antipodalSphere_one : classicalColevel (AntipodalSphere 1) = 1 := by
  simp

/-- Exact classical level of `Multiplicative (ZMod 2)` acting on itself:
`classicalLevel (Multiplicative (ZMod 2)) = 1`. -/
@[simp, grind =]
theorem classicalLevel_zmod2 : classicalLevel (Multiplicative (ZMod 2)) = 1 :=
  (classicalLevel_eq_of_equivariantMap zmod2EquivariantHomeomorphSphereOne.toEquivariantMap
    zmod2EquivariantHomeomorphSphereOne.symm.toEquivariantMap).trans
    classicalLevel_antipodalSphere_one

/-- Exact classical colevel of `Multiplicative (ZMod 2)` acting on itself:
`classicalColevel (Multiplicative (ZMod 2)) = 1`. -/
@[simp, grind =]
theorem classicalColevel_zmod2 : classicalColevel (Multiplicative (ZMod 2)) = 1 :=
  (classicalColevel_eq_of_equivariantMap zmod2EquivariantHomeomorphSphereOne.toEquivariantMap
    zmod2EquivariantHomeomorphSphereOne.symm.toEquivariantMap).trans
    classicalColevel_antipodalSphere_one

/-- If `RestrictionHitsConstant (Multiplicative (ZMod 2)) ⊥ Z (AntipodalSphere (k + 1))` holds, then
`classicalLevel Z ≤ k + 1`. -/
theorem classicalLevel_le_of_restrictionHitsConstant_sphere {Z : Type*} [TopologicalSpace Z]
    [MulAction (Multiplicative (ZMod 2)) Z] {k : ℕ}
    (h : RestrictionHitsConstant (Multiplicative (ZMod 2))
      (⊥ : Subgroup (Multiplicative (ZMod 2))) Z (AntipodalSphere (k + 1))) :
    classicalLevel Z ≤ ((k + 1 : ℕ) : EReal) := by
  rcases h with ⟨c, _⟩
  obtain ⟨f, _⟩ := Quotient.exists_rep c
  exact (classicalLevel_le_natCast_iff Z (Nat.succ_pos k)).mpr ⟨f⟩

/-- Below `classicalLevel Z`, the forgetful restriction `[Z, S^k]^{ℤ/2} → [Z, S^k]^{⊥}` never hits
a constant homotopy class. -/
theorem not_restrictionHitsConstant_sphere_of_lt_classicalLevel {Z : Type*} [TopologicalSpace Z]
    [MulAction (Multiplicative (ZMod 2)) Z] {k : ℕ}
    (hlt : ((k + 1 : ℕ) : EReal) < classicalLevel Z) :
    ¬ RestrictionHitsConstant (Multiplicative (ZMod 2))
      (⊥ : Subgroup (Multiplicative (ZMod 2))) Z (AntipodalSphere (k + 1)) :=
  fun h ↦ not_le_of_gt hlt (classicalLevel_le_of_restrictionHitsConstant_sphere h)

end Evaluations

end EquivariantBorsukUlam

export EquivariantBorsukUlam (
  classicalLevelSet
  mem_classicalLevelSet_iff
  classicalLevel
  classicalLevel_def
  classicalColevelSet
  mem_classicalColevelSet_iff
  classicalColevel
  classicalColevel_def
  one_le_classicalLevel
  classicalLevel_le_natCast_iff
  natCast_le_classicalColevel_iff
  classicalLevel_le_of_equivariantMap
  classicalLevel_eq_of_equivariantMap
  classicalColevel_le_of_equivariantMap
  classicalColevel_eq_of_equivariantMap
  classicalLevel_of_isEmpty
  classicalColevel_of_isEmpty
  classicalLevel_eq_top_of_not_isFixedPointFreeAction
  classicalLevel_antipodalDisk
  classicalLevel_antipodalSphere_le
  le_classicalColevel_antipodalSphere
  borsukUlamFor_iff_classicalLevel_eq
  borsukUlamFor_iff_classicalColevel_eq
  classicalLevel_antipodalSphere
  classicalColevel_antipodalSphere
  classicalLevel_antipodalSphere_one
  classicalLevel_antipodalSphere_two
  classicalColevel_antipodalSphere_one
  classicalLevel_zmod2
  classicalColevel_zmod2
  classicalLevel_le_of_restrictionHitsConstant_sphere
  not_restrictionHitsConstant_sphere_of_lt_classicalLevel
)

end ClassicalLevelAndColevel
