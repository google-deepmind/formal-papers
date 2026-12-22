module

public import PaperLib.Topology.BorsukUlam.EquivariantHomotopy
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.Normed.Module.Ball.IntUnitsAction

/-!
# Antipodal Spheres and Coordinate Decompositions

This module equips the unit Euclidean sphere $S^{n-1} \subset \mathbb{R}^n$ (`AntipodalSphere`)
with its compact Hausdorff subspace topology and jointly continuous, free, fixed-point-free
antipodal $\mathbb{Z}/2\mathbb{Z}$-action (`Multiplicative (ZMod 2)`), bridges this action to
`TauCeti`'s integer-unit sphere action (`TauCeti.Sphere.instMulActionIntUnitsSphere`), develops the
Euclidean head-and-tail coordinate operations (`AntipodalSphere.euclideanCons`,
`AntipodalSphere.euclideanTail`), and constructs the continuous $\mathbb{Z}/2\mathbb{Z}$-equivariant
sign map on $S^0 \subset \mathbb{R}^1$ (`AntipodalSphere.sphereToZMod2Fun`).

## Main declarations

* `AntipodalSphere`, `AntipodalSphere.instT2SpaceSubtype`,
  `AntipodalSphere.instCompactSpaceSubtype`, `AntipodalSphere.isFreeAction_zmod2`, and
  `AntipodalSphere.isFixedPointFreeAction_zmod2`: the unit sphere $S^{n-1} \subset \mathbb{R}^n$
  with its compact Hausdorff topology and free, fixed-point-free antipodal
  $\mathbb{Z}/2\mathbb{Z}$-action.
* `zmod2MulEquivIntUnits` and `AntipodalSphere.val_smul_eq_intUnits_smul`: multiplicative
  isomorphism `Multiplicative (ZMod 2) ≃* ℤˣ` and comparison with `TauCeti`'s `ℤˣ`-action on
  `Metric.sphere`.
* `AntipodalSphere.euclideanCons`, `AntipodalSphere.euclideanTail`, and
  `AntipodalSphere.sphereToZMod2Fun`: Euclidean head/tail coordinate operations and the
  $\mathbb{Z}/2\mathbb{Z}$-equivariant sign map on $S^0$.

## References

* Jingsi Hou, Guangyan Huang, Sammy Suliman, Haoran Yan, *Lovasz' Conjecture and Other
  Applications of Topological Methods in Discrete Mathematics*, arXiv:2405.05273 (2024) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

section AntipodalSphereBasic

/-- Multiplicative isomorphism between `Multiplicative (ZMod 2)` and the integer units `ℤˣ`,
sending `1` to `1` and the generator `Multiplicative.ofAdd 1` to `-1`. -/
def zmod2MulEquivIntUnits : Multiplicative (ZMod 2) ≃* ℤˣ where
  toFun g := if g = 1 then 1 else -1
  invFun u := if u = 1 then 1 else Multiplicative.ofAdd (1 : ZMod 2)
  left_inv := by decide
  right_inv u := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  map_mul' := by decide

/-- Coercing `zmod2MulEquivIntUnits g` to `ℤ` recovers `SignCharacter.zmod2SignInt g`. -/
@[simp, grind =]
lemma val_zmod2MulEquivIntUnits (g : Multiplicative (ZMod 2)) :
    ((zmod2MulEquivIntUnits g : ℤˣ) : ℤ) = SignCharacter.zmod2SignInt g := by
  revert g
  decide

@[simp, grind =]
lemma zmod2MulEquivIntUnits_one : zmod2MulEquivIntUnits 1 = 1 := rfl

@[simp, grind =]
lemma zmod2MulEquivIntUnits_gen :
    zmod2MulEquivIntUnits (Multiplicative.ofAdd (1 : ZMod 2)) = -1 := rfl

@[simp, grind =]
lemma zmod2MulEquivIntUnits_symm_one : zmod2MulEquivIntUnits.symm 1 = 1 := rfl

@[simp, grind =]
lemma zmod2MulEquivIntUnits_symm_neg_one :
    zmod2MulEquivIntUnits.symm (-1) = Multiplicative.ofAdd (1 : ZMod 2) := rfl

/-- `AntipodalSphere n` is the unit Euclidean sphere $S^{n-1} \subset \mathbb{R}^n$
(`Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`) equipped with the antipodal action of
`Multiplicative (ZMod 2)`. -/
def AntipodalSphere (n : ℕ) : Type :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1

lemma antipodalSphere_def (n : ℕ) :
    AntipodalSphere n = Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
  rfl

namespace AntipodalSphere

export SignCharacter (
  zmod2SignInt
  zmod2SignInt_def
  zmod2SignInt_one
  zmod2SignInt_of_ne_one
  zmod2SignInt_gen
  zmod2SignInt_mul
  zmod2SignInt_sq
  zmod2Sign_def
  zmod2Sign_one
  zmod2Sign_of_ne_one
  zmod2Sign_ne_zero
  realSignToZMod2_def
  realSignToZMod2_of_nonneg
  realSignToZMod2_zero
  realSignToZMod2_of_pos
  realSignToZMod2_of_neg
  realSignToZMod2_neg
  zmod2Sign_realSignToZMod2
  continuousAt_realSignToZMod2
)

variable {n : ℕ}

/-- `AntipodalSphere n` carries the subspace topology induced from `EuclideanSpace ℝ (Fin n)`. -/
instance instTopologicalSpace : TopologicalSpace (AntipodalSphere n) :=
  instTopologicalSpaceSubtype

/-- The unit Euclidean sphere `AntipodalSphere n` is a Hausdorff (`T2Space`) topological space. -/
instance instT2SpaceSubtype : T2Space (AntipodalSphere n) :=
  inferInstanceAs (T2Space (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1))

/-- The unit Euclidean sphere `AntipodalSphere n` is a compact topological space. -/
instance instCompactSpaceSubtype : CompactSpace (AntipodalSphere n) :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1)

/-- `AntipodalSphere n` coerces into the ambient space `EuclideanSpace ℝ (Fin n)`. -/
instance instCoe : CoeOut (AntipodalSphere n) (EuclideanSpace ℝ (Fin n)) where
  coe x := x.val

/-- The canonical inclusion from `AntipodalSphere n` into `EuclideanSpace ℝ (Fin n)` is
continuous. -/
lemma continuous_val : Continuous (fun x : AntipodalSphere n ↦ x.val) :=
  continuous_subtypeVal

/-- Two points of `AntipodalSphere n` are equal if their coordinates in
`EuclideanSpace ℝ (Fin n)` are equal. -/
@[ext]
lemma ext {x y : AntipodalSphere n} (h : ∀ i : Fin n, x.val i = y.val i) : x = y :=
  Subtype.ext (PiLp.ext h)

/-- A vector `v : EuclideanSpace ℝ (Fin n)` belongs to the unit sphere if and only if
`∑ i : Fin n, (v i) ^ 2 = 1`. -/
lemma mem_sphere_iff_sum_sq (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↔ ∑ i : Fin n, (v i) ^ 2 = 1 := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred, one_pow]

/-- Every `x : AntipodalSphere n` has `‖x.1‖ = 1`. -/
@[simp, grind =]
lemma norm_val (x : AntipodalSphere n) : ‖x.val‖ = 1 :=
  mem_sphere_zero_iff_norm.mp x.property

/-- Every `x : AntipodalSphere n` satisfies `∑ i : Fin n, (x.1 i) ^ 2 = 1`. -/
lemma sum_sq_val (x : AntipodalSphere n) : ∑ i : Fin n, (x.val i) ^ 2 = 1 :=
  (mem_sphere_iff_sum_sq x.val).mp x.property

/-- Each coordinate of `x : AntipodalSphere n` satisfies `(x.1 i) ^ 2 ≤ 1`. -/
lemma sq_apply_le_one (x : AntipodalSphere n) (i : Fin n) : (x.val i) ^ 2 ≤ 1 := by
  calc
    (x.val i) ^ 2 ≤ ∑ j : Fin n, (x.val j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x.val j)) (Finset.mem_univ i)
    _ = 1 := sum_sq_val x

/-- Each coordinate of `x : AntipodalSphere n` satisfies `|x.1 i| ≤ 1`. -/
lemma abs_apply_le_one (x : AntipodalSphere n) (i : Fin n) : |x.val i| ≤ 1 :=
  (sq_le_one_iff_abs_le_one (x.val i)).mp (sq_apply_le_one x i)

/-- `Multiplicative (ZMod 2)` acts on `AntipodalSphere n` via multiplication by `zmod2Sign g`. -/
instance instSMul : SMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  smul g x :=
    ⟨zmod2Sign g • x.val, by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_zmod2Sign,
        norm_val, mul_one]⟩

/-- The underlying vector of `g • x` in `EuclideanSpace ℝ (Fin n)` is `zmod2Sign g • x.1`. -/
@[simp, grind =]
lemma val_smul (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) :
    (g • x).val = zmod2Sign g • x.val :=
  rfl

/-- Coordinate `i` of `g • x` on `AntipodalSphere n` equals `zmod2Sign g * x.1 i`. -/
@[simp, grind =]
lemma val_smul_apply (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) (i : Fin n) :
    (g • x).val i = zmod2Sign g * x.val i :=
  rfl

/-- Compatibility between the `Multiplicative (ZMod 2)`-action on `AntipodalSphere n` and
`TauCeti.Sphere`'s `ℤˣ`-action on `Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1`. -/
lemma val_smul_eq_intUnits_smul (g : Multiplicative (ZMod 2)) (x : AntipodalSphere n) :
    (g • x).val =
      (((zmod2MulEquivIntUnits g •
          (⟨x.val, x.property⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)) :
            Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) : EuclideanSpace ℝ (Fin n)) := by
  rw [TauCeti.Sphere.coe_intUnits_smul, val_zmod2MulEquivIntUnits, ← zmod2Sign_def, val_smul]

/-- `Multiplicative (ZMod 2)` forms a `MulAction` on `AntipodalSphere n` via the antipodal sign
action. -/
instance instMulAction : MulAction (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  one_smul x := by
    ext i
    simp
  mul_smul g₁ g₂ x := by
    ext i
    simp [zmod2Sign_mul, mul_assoc]

/-- For each `g : Multiplicative (ZMod 2)`, the antipodal action `fun u ↦ g • u` on
`AntipodalSphere n` is continuous. -/
lemma continuous_const_smul_antipodalSphere (g : Multiplicative (ZMod 2)) :
    Continuous (fun u : AntipodalSphere n ↦ g • u) :=
  Continuous.subtype_mk ((continuous_const (y := zmod2Sign g)).smul continuous_val) _

/-- The antipodal `Multiplicative (ZMod 2)`-action on `AntipodalSphere n` is continuous in the
second variable. -/
instance instContinuousConstSMul :
    ContinuousConstSMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  continuous_const_smul := continuous_const_smul_antipodalSphere

/-- The antipodal `Multiplicative (ZMod 2)`-action on `AntipodalSphere n` is jointly
continuous. -/
instance instContinuousSMulZMod2 :
    ContinuousSMul (Multiplicative (ZMod 2)) (AntipodalSphere n) where
  continuous_smul :=
    continuous_prod_of_discrete_left.mpr continuous_const_smul_antipodalSphere

/-- The antipodal action of `Multiplicative (ZMod 2)` on `AntipodalSphere n` satisfies
`IsFreeAction`. -/
lemma isFreeAction_zmod2 : IsFreeAction (Multiplicative (ZMod 2)) (AntipodalSphere n) := by
  intro g x hgx
  by_contra hg
  have hx : x.val = 0 := by
    ext i
    have hi := congrArg (fun y : AntipodalSphere n ↦ y.val i) hgx
    rw [val_smul_apply, zmod2Sign_of_ne_one hg] at hi
    simp only [PiLp.zero_apply]
    linarith
  exact one_ne_zero ((norm_val x).symm.trans (norm_eq_zero.mpr hx))

/-- The antipodal action of `Multiplicative (ZMod 2)` on `AntipodalSphere n` satisfies
`IsFixedPointFreeAction`. -/
lemma isFixedPointFreeAction_zmod2 :
    IsFixedPointFreeAction (Multiplicative (ZMod 2)) (AntipodalSphere n) :=
  isFreeAction_zmod2.isFixedPointFreeAction

/-- `euclideanCons a u` prepends a head coordinate `a : ℝ` to a vector
`u : EuclideanSpace ℝ (Fin n)` to form a vector in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclideanCons (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  WithLp.toLp 2 (Fin.cons a u.ofLp)

lemma euclideanCons_def (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    euclideanCons a u = WithLp.toLp 2 (Fin.cons a u.ofLp) :=
  rfl

/-- Evaluating `euclideanCons a u` at coordinate `0` returns the head coordinate `a`. -/
@[simp, grind =]
lemma euclideanCons_zero (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    euclideanCons a u 0 = a :=
  rfl

/-- Evaluating `euclideanCons a u` at coordinate `i.succ` returns `u i`. -/
@[simp, grind =]
lemma euclideanCons_succ (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    euclideanCons a u i.succ = u i :=
  rfl

/-- The sum of squares of the coordinates of `euclideanCons a u` equals `a ^ 2` plus the sum of
squares of the coordinates of `u`. -/
lemma sum_sq_euclideanCons (a : ℝ) (u : EuclideanSpace ℝ (Fin n)) :
    ∑ i : Fin (n + 1), (euclideanCons a u i) ^ 2 = a ^ 2 + ∑ i : Fin n, (u i) ^ 2 :=
  Fin.sum_univ_succ fun i ↦ (euclideanCons a u i) ^ 2

/-- If `f` and `g` are continuous, then `fun x ↦ euclideanCons (f x) (g x)` is continuous. -/
lemma continuous_euclideanCons {α : Type*} [TopologicalSpace α] {f : α → ℝ}
    {g : α → EuclideanSpace ℝ (Fin n)} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ euclideanCons (f x) (g x)) := by
  rw [← (EuclideanSpace.equiv (Fin (n + 1)) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro i
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact hf
  · exact (EuclideanSpace.proj j).continuous.comp hg

/-- `euclideanTail y` extracts the tail `(y 1, ..., y n)` of a vector
`y : EuclideanSpace ℝ (Fin (n + 1))`. -/
def euclideanTail (y : EuclideanSpace ℝ (Fin (n + 1))) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i : Fin n ↦ y i.succ)

lemma euclideanTail_def (y : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanTail y = WithLp.toLp 2 (fun i : Fin n ↦ y i.succ) :=
  rfl

/-- Evaluating `euclideanTail y` at coordinate `i` returns `y i.succ`. -/
@[simp, grind =]
lemma euclideanTail_apply (y : EuclideanSpace ℝ (Fin (n + 1))) (i : Fin n) :
    euclideanTail y i = y i.succ :=
  rfl

/-- `euclideanTail` is continuous. -/
lemma continuous_euclideanTail :
    Continuous (euclideanTail : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n)) := by
  rw [← (EuclideanSpace.equiv (Fin n) ℝ).comp_continuous_iff, continuous_pi_iff]
  intro i
  exact (EuclideanSpace.proj i.succ).continuous

/-- `euclideanTail` commutes with real scalar multiplication. -/
@[simp, grind =]
lemma euclideanTail_smul (c : ℝ) (y : EuclideanSpace ℝ (Fin (n + 1))) :
    euclideanTail (c • y) = c • euclideanTail y :=
  rfl

/-- The sum of squares of the coordinates of `y : EuclideanSpace ℝ (Fin (n + 1))` decomposes as
`(y 0) ^ 2` plus the sum of squares of `euclideanTail y`. -/
lemma sum_sq_eq_head_add_tail (y : EuclideanSpace ℝ (Fin (n + 1))) :
    ∑ i : Fin (n + 1), (y i) ^ 2 = (y 0) ^ 2 + ∑ i : Fin n, (euclideanTail y i) ^ 2 :=
  Fin.sum_univ_succ fun i ↦ (y i) ^ 2

/-- Every `y : AntipodalSphere (n + 1)` satisfies `(y.1 0) ^ 2 + ‖euclideanTail y.1‖ ^ 2 = 1`. -/
lemma head_sq_add_norm_tail_sq (y : AntipodalSphere (n + 1)) :
    (y.val 0) ^ 2 + ‖euclideanTail y.val‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, ← sum_sq_eq_head_add_tail, sum_sq_val]

/-- For `y : AntipodalSphere 1`, `(y.1 0) ^ 2 = 1`. -/
lemma sq_head_sphere_one (y : AntipodalSphere 1) : (y.val 0) ^ 2 = 1 := by
  simpa using sum_sq_val y

/-- For `y : AntipodalSphere 1`, the sole coordinate `y.1 0` is nonzero. -/
lemma head_sphere_one_ne_zero (y : AntipodalSphere 1) : y.val 0 ≠ 0 := by
  have h := sq_head_sphere_one y
  rintro h0
  simp [h0] at h

/-- `sphereToZMod2Fun` is the $\mathbb{Z}/2\mathbb{Z}$-equivariant sign map
`AntipodalSphere 1 → Multiplicative (ZMod 2)` on $S^0 \subset \mathbb{R}^1$ sending `y` to
`realSignToZMod2 (y.1 0)`. -/
noncomputable def sphereToZMod2Fun (y : AntipodalSphere 1) : Multiplicative (ZMod 2) :=
  realSignToZMod2 (y.val 0)

lemma sphereToZMod2Fun_def :
    sphereToZMod2Fun = fun y : AntipodalSphere 1 ↦ realSignToZMod2 (y.val 0) :=
  rfl

/-- Evaluating `sphereToZMod2Fun` at `y : AntipodalSphere 1` gives `realSignToZMod2 (y.1 0)`. -/
@[simp, grind =]
lemma sphereToZMod2Fun_apply (y : AntipodalSphere 1) :
    sphereToZMod2Fun y = realSignToZMod2 (y.val 0) :=
  rfl

/-- `sphereToZMod2Fun` is continuous on `AntipodalSphere 1`. -/
lemma continuous_sphereToZMod2Fun : Continuous sphereToZMod2Fun := by
  rw [continuous_iff_continuousAt]
  intro y₀
  have hproj : Continuous (fun y : AntipodalSphere 1 ↦ y.val 0) :=
    (EuclideanSpace.proj 0).continuous.comp continuous_val
  exact ContinuousAt.comp (f := fun y : AntipodalSphere 1 ↦ y.val 0)
    (continuousAt_realSignToZMod2 (head_sphere_one_ne_zero y₀)) hproj.continuousAt

/-- `sphereToZMod2Fun` is `Multiplicative (ZMod 2)`-equivariant. -/
lemma sphereToZMod2Fun_smul (g : Multiplicative (ZMod 2)) (y : AntipodalSphere 1) :
    sphereToZMod2Fun (g • y) = g • sphereToZMod2Fun y :=
  realSignToZMod2_zmod2Sign_mul g (head_sphere_one_ne_zero y)

end AntipodalSphere

end AntipodalSphereBasic
