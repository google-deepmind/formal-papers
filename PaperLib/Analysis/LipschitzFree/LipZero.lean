module

public import Mathlib.Analysis.Normed.Module.HahnBanach
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import PaperLib.Topology.MetricSpace.LipschitzSeminorm

/-!
# Pointed Vector-Valued Lipschitz Spaces

This module formalizes the real Banach space `LipZeroMap M o X` ($\mathrm{Lip}_0(M, X)$) of
Lipschitz mappings $f: M \to X$ from a pointed pseudometric space $(M, o)$ into a real seminormed
space $X$ satisfying $f(o) = 0$, equipped with the optimal Lipschitz seminorm
`Metric.lipschitzSeminorm`.

Because every element vanishes at the distinguished basepoint $o \in M$, `LipZeroMap M o X` is a
seminormed space whenever $X$ is seminormed, a normed space whenever $X$ is normed (even when $M$
is only a pseudometric space), and a complete Banach space whenever $X$ is complete. We also build
continuous point evaluation `LipZeroMap.eval`, post-composition with continuous linear maps and
linear isometries, pre-composition with basepoint-preserving Lipschitz maps, and concrete
non-vacuity witnesses on `ℝ`.

## Main declarations

* `LipZeroMap`, `LipZeroMap.mkOfIsLipschitz`, `LipZeroMap.isLipschitz`, `LipZeroMap.map_basepoint`:
  pointed vector-valued Lipschitz mappings and their `FunLike` coercion API.
* `LipZeroMap.instSeminormedAddCommGroup`, `LipZeroMap.instNormedAddCommGroup`,
  `LipZeroMap.instNormedSpace`, `LipZeroMap.instCompleteSpace`: seminormed, normed, and Banach
  space structures under the optimal Lipschitz norm `‖f‖ = Metric.lipschitzSeminorm f`.
* `LipZeroMap.norm_sub_apply_le`, `LipZeroMap.norm_apply_le`, `LipZeroMap.norm_le_iff`,
  `LipZeroMap.norm_le_one_iff_lipschitzWith`: attainment and order characterizations of the
  pointed Lipschitz norm.
* `LipZeroMap.eval`, `LipZeroMap.norm_eval_le`, `LipZeroMap.norm_eval_eq`: bounded point
  evaluation `f ↦ f x` and its exact operator norm `dist x o`.
* `LipZeroMap.compLeft`, `LipZeroMap.compLeftIsometry`, `LipZeroMap.compRight`: functorial
  post-composition with continuous linear operators / isometries and pre-composition with
  basepoint-preserving Lipschitz maps.
* `LipZeroMap.idReal`, `LipZeroMap.norm_idReal`: concrete non-vacuity witness on `ℝ`.

## Source correspondence

* — `LipZeroMap`, `LipZeroMap.instNormedAddCommGroup`,
  `LipZeroMap.instCompleteSpace`.
* — `LipZeroMap`, `LipZeroMap.mkOfIsLipschitz`, `LipZeroMap.norm_def`,
  `LipZeroMap.instSeminormedAddCommGroup`, `LipZeroMap.instNormedSpace`.
* — `LipZeroMap.norm_sub_apply_le`, `LipZeroMap.norm_apply_le`,
  `LipZeroMap.eval`, `LipZeroMap.norm_eval_le`, `LipZeroMap.norm_eval_eq`,
  `LipZeroMap.instNormedAddCommGroup`, `LipZeroMap.instCompleteSpace`,
  `LipZeroMap.compLeft`, `LipZeroMap.compLeftIsometry`, `LipZeroMap.compRight`.
* — `LipZeroMap.idReal`, `LipZeroMap.norm_idReal`.

## References

* Abraham Rueda Zoca, *A characterisation of $L_1$-preduals in terms of extending Lipschitz
  maps*, arXiv:2104.06738 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Metric Set
open scoped NNReal Topology

universe u v w

/-- The space $\mathrm{Lip}_0(M, X)$ of Lipschitz mappings `f : M → X` from a pointed pseudometric
space `(M, o)` into a real seminormed space `X` satisfying `f o = 0`, equipped with the optimal
Lipschitz seminorm. -/
structure LipZeroMap (M : Type u) [PseudoMetricSpace M] (o : M)
    (X : Type v) [SeminormedAddCommGroup X] [NormedSpace ℝ X] where
  /-- Underlying subtype packaging the function together with its Lipschitz and basepoint proofs. -/
  val : { f : M → X // IsLipschitz f ∧ f o = 0 }

namespace LipZeroMap

section Seminormed

variable {M : Type u} [PseudoMetricSpace M] {o : M}
  {X : Type v} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- `FunLike` coercion sending a pointed Lipschitz map `f : LipZeroMap M o X` to `M → X`. -/
instance instFunLike : FunLike (LipZeroMap M o X) M X where
  coe f := f.val.val
  coe_injective f g h := by
    cases f
    cases g
    congr
    exact Subtype.ext h

@[ext]
theorem ext {f g : LipZeroMap M o X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Construct a `LipZeroMap M o X` from a map `f : M → X`, a proof that `f` is globally Lipschitz,
and a proof that `f o = 0`. -/
def mkOfIsLipschitz (f : M → X) (hf : IsLipschitz f) (h0 : f o = 0) : LipZeroMap M o X :=
  ⟨⟨f, hf, h0⟩⟩

@[simp]
lemma coe_mkOfIsLipschitz (f : M → X) (hf : IsLipschitz f) (h0 : f o = 0) :
    (mkOfIsLipschitz f hf h0 : M → X) = f :=
  rfl

@[simp]
lemma mkOfIsLipschitz_apply (f : M → X) (hf : IsLipschitz f) (h0 : f o = 0) (x : M) :
    mkOfIsLipschitz f hf h0 x = f x :=
  rfl

/-- Construct a `LipZeroMap M o X` from a `LipschitzWith K` certificate and `f o = 0`. -/
def mkOfLipschitzWith (f : M → X) {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f o = 0) :
    LipZeroMap M o X :=
  mkOfIsLipschitz f hf.isLipschitz h0

@[simp]
lemma coe_mkOfLipschitzWith (f : M → X) {K : ℝ≥0} (hf : LipschitzWith K f) (h0 : f o = 0) :
    (mkOfLipschitzWith f hf h0 : M → X) = f :=
  rfl

/-- Every `f : LipZeroMap M o X` is globally Lipschitz. -/
theorem isLipschitz (f : LipZeroMap M o X) : IsLipschitz (f : M → X) :=
  f.val.property.1

/-- Every `f : LipZeroMap M o X` vanishes at the distinguished basepoint `o`. -/
@[simp]
theorem map_basepoint (f : LipZeroMap M o X) : f o = 0 :=
  f.val.property.2

/-- Every `f : LipZeroMap M o X` is continuous. -/
theorem continuous (f : LipZeroMap M o X) : Continuous (f : M → X) :=
  f.isLipschitz.continuous

/-- Zero pointed Lipschitz map. -/
instance instZero : Zero (LipZeroMap M o X) where
  zero := mkOfIsLipschitz 0 isLipschitz_zero rfl

/-- Pointwise addition of pointed Lipschitz maps. -/
instance instAdd : Add (LipZeroMap M o X) where
  add f g := mkOfIsLipschitz (f + g) (f.isLipschitz.add g.isLipschitz) (by simp)

/-- Pointwise negation of pointed Lipschitz maps. -/
instance instNeg : Neg (LipZeroMap M o X) where
  neg f := mkOfIsLipschitz (-f) f.isLipschitz.neg (by simp)

/-- Pointwise subtraction of pointed Lipschitz maps. -/
instance instSub : Sub (LipZeroMap M o X) where
  sub f g := mkOfIsLipschitz (f - g) (f.isLipschitz.sub g.isLipschitz) (by simp)

/-- Real scalar multiplication on pointed Lipschitz maps. -/
instance instSMul : SMul ℝ (LipZeroMap M o X) where
  smul c f := mkOfIsLipschitz (c • (f : M → X)) (f.isLipschitz.smul c) (by simp)

@[simp] lemma coe_zero : ((0 : LipZeroMap M o X) : M → X) = 0 := rfl

@[simp] lemma zero_apply (x : M) : (0 : LipZeroMap M o X) x = 0 := rfl

@[simp] lemma coe_add (f g : LipZeroMap M o X) : ((f + g : LipZeroMap M o X) : M → X) = f + g := rfl

@[simp] lemma add_apply (f g : LipZeroMap M o X) (x : M) : (f + g) x = f x + g x := rfl

@[simp] lemma coe_neg (f : LipZeroMap M o X) : ((-f : LipZeroMap M o X) : M → X) = -f := rfl

@[simp] lemma neg_apply (f : LipZeroMap M o X) (x : M) : (-f) x = -f x := rfl

@[simp] lemma coe_sub (f g : LipZeroMap M o X) : ((f - g : LipZeroMap M o X) : M → X) = f - g := rfl

@[simp] lemma sub_apply (f g : LipZeroMap M o X) (x : M) : (f - g) x = f x - g x := rfl

@[simp] lemma coe_smul (c : ℝ) (f : LipZeroMap M o X) :
    ((c • f : LipZeroMap M o X) : M → X) = c • (f : M → X) := rfl

@[simp] lemma smul_apply (c : ℝ) (f : LipZeroMap M o X) (x : M) : (c • f) x = c • f x := rfl

/-- Additive commutative group structure on `LipZeroMap M o X`. -/
instance instAddCommGroup : AddCommGroup (LipZeroMap M o X) where
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_assoc a b c := by ext x; exact add_assoc (a x) (b x) (c x)
  zero_add a := by ext x; exact zero_add (a x)
  add_zero a := by ext x; exact add_zero (a x)
  neg_add_cancel a := by ext x; exact neg_add_cancel (a x)
  add_comm a b := by ext x; exact add_comm (a x) (b x)
  sub_eq_add_neg a b := by ext x; exact sub_eq_add_neg (a x) (b x)

/-- Real module structure on `LipZeroMap M o X`. -/
instance instModule : Module ℝ (LipZeroMap M o X) where
  one_smul a := by ext x; exact one_smul ℝ (a x)
  mul_smul c d a := by ext x; exact mul_smul c d (a x)
  smul_zero c := by ext x; exact smul_zero c
  smul_add c a b := by ext x; exact smul_add c (a x) (b x)
  add_smul c d a := by ext x; exact add_smul c d (a x)
  zero_smul a := by ext x; exact zero_smul ℝ (a x)

/-- Seminormed additive commutative group structure on `LipZeroMap M o X` with norm equal to
`Metric.lipschitzSeminorm`. -/
noncomputable instance instSeminormedAddCommGroup : SeminormedAddCommGroup (LipZeroMap M o X) :=
  AddGroupSeminorm.toSeminormedAddCommGroup
    { toFun := fun f ↦ lipschitzSeminorm (f : M → X)
      map_zero' := by rw [coe_zero, lipschitzSeminorm_zero]
      add_le' := fun f g ↦ by
        rw [coe_add]
        exact lipschitzSeminorm_add_le f.isLipschitz g.isLipschitz
      neg' := fun f ↦ by rw [coe_neg, lipschitzSeminorm_neg] }

/-- Explicit unfolding of the norm on `LipZeroMap M o X` as `Metric.lipschitzSeminorm`. -/
lemma norm_def (f : LipZeroMap M o X) : ‖f‖ = lipschitzSeminorm (f : M → X) :=
  rfl

/-- Real normed vector space structure on `LipZeroMap M o X`. -/
noncomputable instance instNormedSpace : NormedSpace ℝ (LipZeroMap M o X) where
  norm_smul_le c f := by
    rw [norm_def, norm_def, coe_smul, Real.norm_eq_abs, lipschitzSeminorm_smul]

/-- Optimal Lipschitz bound on differences: `‖f x - f y‖ ≤ ‖f‖ * dist x y` for all `x, y : M`. -/
theorem norm_sub_apply_le (f : LipZeroMap M o X) (x y : M) :
    ‖f x - f y‖ ≤ ‖f‖ * dist x y := by
  rw [← dist_eq_norm, norm_def]
  exact dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Distance form of the optimal Lipschitz bound on `LipZeroMap M o X`. -/
theorem dist_apply_le (f : LipZeroMap M o X) (x y : M) :
    dist (f x) (f y) ≤ ‖f‖ * dist x y := by
  rw [norm_def]
  exact dist_le_lipschitzSeminorm_mul_dist f.isLipschitz x y

/-- Every `f : LipZeroMap M o X` is `LipschitzWith ‖f‖₊`. -/
theorem lipschitzWith_nnnorm (f : LipZeroMap M o X) : LipschitzWith ‖f‖₊ (f : M → X) :=
  LipschitzWith.of_dist_le_mul f.dist_apply_le

/-- Pointwise growth bound relative to the basepoint: `‖f x‖ ≤ ‖f‖ * dist x o`. -/
theorem norm_apply_le (f : LipZeroMap M o X) (x : M) :
    ‖f x‖ ≤ ‖f‖ * dist x o := by
  simpa only [map_basepoint, sub_zero] using f.norm_sub_apply_le x o

/-- Order characterization of the norm on `LipZeroMap M o X`: for `0 ≤ C`, `‖f‖ ≤ C` if and only
if `‖f x - f y‖ ≤ C * dist x y` for all `x, y : M`. -/
theorem norm_le_iff {f : LipZeroMap M o X} {C : ℝ} (hC : 0 ≤ C) :
    ‖f‖ ≤ C ↔ ∀ x y : M, ‖f x - f y‖ ≤ C * dist x y := by
  rw [norm_def, lipschitzSeminorm_le_iff f.isLipschitz hC]
  simp only [dist_eq_norm]

/-- Unit-ball characterization: `‖f‖ ≤ 1` if and only if `f` is `1`-Lipschitz. -/
theorem norm_le_one_iff_lipschitzWith (f : LipZeroMap M o X) :
    ‖f‖ ≤ 1 ↔ LipschitzWith 1 (f : M → X) := by
  rw [norm_le_iff zero_le_one, lipschitzWith_iff_dist_le_mul]
  simp only [NNReal.coe_one, dist_eq_norm]

/-- Continuous linear evaluation `f ↦ f x` on `LipZeroMap M o X` at a point `x : M`. -/
noncomputable def eval (x : M) : LipZeroMap M o X →L[ℝ] X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f x
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (dist x o)
    (fun f ↦ by
      change ‖f x‖ ≤ dist x o * ‖f‖
      rw [mul_comm]
      exact f.norm_apply_le x)

@[simp]
lemma eval_apply (x : M) (f : LipZeroMap M o X) : eval x f = f x :=
  rfl

@[simp]
lemma eval_basepoint : (eval o : LipZeroMap M o X →L[ℝ] X) = 0 := by
  ext f
  simp

/-- The operator norm of point evaluation `eval x` is at most `dist x o`. -/
theorem norm_eval_le (x : M) : ‖(eval x : LipZeroMap M o X →L[ℝ] X)‖ ≤ dist x o :=
  LinearMap.mkContinuous_norm_le _ dist_nonneg _

/-- Distance-difference test function `z ↦ (dist z y - dist o y) • v` in `LipZeroMap M o X`,
attaining difference `dist x y • v` between `x` and `y` with Lipschitz norm at most `‖v‖`. -/
noncomputable def distSubSMul (y : M) (v : X) : LipZeroMap M o X :=
  mkOfIsLipschitz (fun z ↦ (dist z y - dist o y) • v)
    (isLipschitz_iff_exists_real.mpr ⟨‖v‖, norm_nonneg v, fun z₁ z₂ ↦ by
      calc dist ((dist z₁ y - dist o y) • v) ((dist z₂ y - dist o y) • v)
        _ = ‖((dist z₁ y - dist o y) - (dist z₂ y - dist o y)) • v‖ := by
          rw [dist_eq_norm, ← sub_smul]
        _ = |dist z₁ y - dist z₂ y| * ‖v‖ := by
          rw [sub_sub_sub_cancel_right, norm_smul, Real.norm_eq_abs]
        _ ≤ dist z₁ z₂ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (abs_dist_sub_le z₁ z₂ y) (norm_nonneg v)
        _ = ‖v‖ * dist z₁ z₂ := mul_comm _ _⟩)
    (by simp)

@[simp]
lemma distSubSMul_apply (y : M) (v : X) (z : M) :
    (distSubSMul (o := o) y v) z = (dist z y - dist o y) • v :=
  rfl

/-- `distSubSMul y v` has Lipschitz norm at most `‖v‖`. -/
theorem norm_distSubSMul_le (y : M) (v : X) :
    ‖distSubSMul (o := o) y v‖ ≤ ‖v‖ := by
  refine (norm_le_iff (norm_nonneg v)).mpr fun z₁ z₂ ↦ ?_
  calc ‖(distSubSMul (o := o) y v) z₁ - (distSubSMul (o := o) y v) z₂‖
    _ = ‖(dist z₁ y - dist z₂ y) • v‖ := by
      simp only [distSubSMul_apply, ← sub_smul, sub_sub_sub_cancel_right]
    _ = |dist z₁ y - dist z₂ y| * ‖v‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ ≤ dist z₁ z₂ * ‖v‖ :=
      mul_le_mul_of_nonneg_right (abs_dist_sub_le z₁ z₂ y) (norm_nonneg v)
    _ = ‖v‖ * dist z₁ z₂ := mul_comm _ _

/-- Post-composition `f ↦ T ∘ f` with a continuous linear operator `T : X →L[ℝ] Y` as a
continuous linear operator `LipZeroMap M o X →L[ℝ] LipZeroMap M o Y` of norm at most `‖T‖`. -/
noncomputable def compLeft {Y : Type w} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) : LipZeroMap M o X →L[ℝ] LipZeroMap M o Y :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfIsLipschitz (T ∘ f) (T.lipschitzWith.isLipschitz.comp f.isLipschitz)
        (by simp)
      map_add' := fun f g ↦ by ext x; simp
      map_smul' := fun c f ↦ by ext x; simp }
    ‖T‖
    (fun f ↦ by
      refine (norm_le_iff (mul_nonneg (norm_nonneg T) (norm_nonneg f))).mpr fun x y ↦ ?_
      calc ‖T (f x) - T (f y)‖
        _ = ‖T (f x - f y)‖ := by rw [← map_sub]
        _ ≤ ‖T‖ * ‖f x - f y‖ := T.le_opNorm _
        _ ≤ ‖T‖ * (‖f‖ * dist x y) :=
          mul_le_mul_of_nonneg_left (f.norm_sub_apply_le x y) (norm_nonneg T)
        _ = (‖T‖ * ‖f‖) * dist x y := (mul_assoc _ _ _).symm)

@[simp]
lemma compLeft_apply {Y : Type w} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) (f : LipZeroMap M o X) (x : M) :
    compLeft T f x = T (f x) :=
  rfl

/-- Operator norm bound for `LipZeroMap.compLeft`. -/
theorem norm_compLeft_le {Y : Type w} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) : ‖(compLeft T : LipZeroMap M o X →L[ℝ] LipZeroMap M o Y)‖ ≤ ‖T‖ :=
  LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _

/-- Post-composition `f ↦ T ∘ f` with a linear isometry `T : X →ₗᵢ[ℝ] Y` is a linear isometry
`LipZeroMap M o X →ₗᵢ[ℝ] LipZeroMap M o Y`. -/
noncomputable def compLeftIsometry {Y : Type w} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →ₗᵢ[ℝ] Y) : LipZeroMap M o X →ₗᵢ[ℝ] LipZeroMap M o Y where
  toLinearMap := (compLeft T.toContinuousLinearMap).toLinearMap
  norm_map' f := by
    change ‖compLeft T.toContinuousLinearMap f‖ = ‖f‖
    refine le_antisymm ?_ ?_
    · have hop : ‖(compLeft T.toContinuousLinearMap : LipZeroMap M o X →L[ℝ] LipZeroMap M o Y)‖ ≤
          1 :=
        (norm_compLeft_le T.toContinuousLinearMap).trans T.norm_toContinuousLinearMap_le
      calc ‖compLeft T.toContinuousLinearMap f‖
        _ ≤ ‖(compLeft T.toContinuousLinearMap : LipZeroMap M o X →L[ℝ] LipZeroMap M o Y)‖ * ‖f‖ :=
          (compLeft T.toContinuousLinearMap).le_opNorm f
        _ ≤ 1 * ‖f‖ := mul_le_mul_of_nonneg_right hop (norm_nonneg f)
        _ = ‖f‖ := one_mul _
    · refine (norm_le_iff (norm_nonneg _)).mpr fun x y ↦ ?_
      have h := (compLeft T.toContinuousLinearMap f).norm_sub_apply_le x y
      rw [compLeft_apply, compLeft_apply] at h
      change ‖T (f x) - T (f y)‖ ≤ ‖compLeft T.toContinuousLinearMap f‖ * dist x y at h
      rwa [← map_sub, T.norm_map] at h

@[simp]
lemma compLeftIsometry_apply {Y : Type w} [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →ₗᵢ[ℝ] Y) (f : LipZeroMap M o X) (x : M) :
    compLeftIsometry T f x = T (f x) :=
  rfl

/-- Pre-composition `f ↦ f ∘ φ` with a basepoint-preserving Lipschitz map `φ : N → M`
(`φ o' = o`) as a continuous linear operator `LipZeroMap M o X →L[ℝ] LipZeroMap N o' X` of norm
at most `Metric.lipschitzSeminorm φ`. -/
noncomputable def compRight {N : Type w} [PseudoMetricSpace N] {o' : N}
    (φ : N → M) (hφ : IsLipschitz φ) (ho : φ o' = o) :
    LipZeroMap M o X →L[ℝ] LipZeroMap N o' X :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ mkOfIsLipschitz (f ∘ φ) (f.isLipschitz.comp hφ) (by simp [ho])
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (lipschitzSeminorm φ)
    (fun f ↦ by
      change lipschitzSeminorm ((f : M → X) ∘ φ) ≤ lipschitzSeminorm φ * ‖f‖
      rw [mul_comm, norm_def]
      exact lipschitzSeminorm_comp_le f.isLipschitz hφ)

@[simp]
lemma compRight_apply {N : Type w} [PseudoMetricSpace N] {o' : N}
    (φ : N → M) (hφ : IsLipschitz φ) (ho : φ o' = o) (f : LipZeroMap M o X) (x : N) :
    compRight φ hφ ho f x = f (φ x) :=
  rfl

/-- Operator norm bound for `LipZeroMap.compRight`. -/
theorem norm_compRight_le {N : Type w} [PseudoMetricSpace N] {o' : N}
    (φ : N → M) (hφ : IsLipschitz φ) (ho : φ o' = o) :
    ‖(compRight φ hφ ho : LipZeroMap M o X →L[ℝ] LipZeroMap N o' X)‖ ≤ lipschitzSeminorm φ :=
  LinearMap.mkContinuous_norm_le _ (lipschitzSeminorm_nonneg φ) _

end Seminormed

section Normed

variable {M : Type u} [PseudoMetricSpace M] {o : M}
  {X : Type v} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- When `X` is a normed space, `LipZeroMap M o X` is a normed space (even if `M` is only a
pseudometric space), because `‖f x‖ ≤ ‖f‖ * dist x o` forces `f = 0` whenever `‖f‖ = 0`. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (LipZeroMap M o X) where
  dist_eq f g := rfl
  eq_of_dist_eq_zero {f g} h := by
    rw [dist_eq_norm] at h
    ext x
    have hx := (f - g).norm_apply_le x
    rw [h, zero_mul] at hx
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hx)

/-- Exact operator norm of point evaluation `eval x` into a nontrivial real normed space:
`‖eval x‖ = dist x o`. -/
theorem norm_eval_eq [Nontrivial X] (x : M) :
    ‖(eval x : LipZeroMap M o X →L[ℝ] X)‖ = dist x o := by
  refine le_antisymm (norm_eval_le x) ?_
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : X := ‖v‖⁻¹ • v
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
  let g : LipZeroMap M o X := distSubSMul o u
  have hg_le : ‖g‖ ≤ 1 := (norm_distSubSMul_le o u).trans_eq hu
  have hval : ‖eval x g‖ = dist x o := by
    simp only [eval_apply, g, distSubSMul_apply, dist_self, sub_zero, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg dist_nonneg, hu, mul_one]
  calc dist x o
    _ = ‖eval x g‖ := hval.symm
    _ ≤ ‖(eval x : LipZeroMap M o X →L[ℝ] X)‖ * ‖g‖ := (eval x).le_opNorm g
    _ ≤ ‖(eval x : LipZeroMap M o X →L[ℝ] X)‖ * 1 :=
      mul_le_mul_of_nonneg_left hg_le (norm_nonneg _)
    _ = ‖(eval x : LipZeroMap M o X →L[ℝ] X)‖ := mul_one _

/-- When `X` is a Banach space, `LipZeroMap M o X` is complete under the optimal Lipschitz norm. -/
instance instCompleteSpace [CompleteSpace X] : CompleteSpace (LipZeroMap M o X) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have h_pt_cauchy : ∀ x : M, CauchySeq (fun n ↦ u n x) := fun x ↦
    (eval x (o := o) (X := X)).uniformContinuous.comp_cauchySeq hu
  choose lim hlim using fun x ↦ cauchySeq_tendsto_of_complete (h_pt_cauchy x)
  have hlim_o : lim o = 0 :=
    tendsto_nhds_unique (hlim o) (by simpa only [map_basepoint] using tendsto_const_nhds)
  rw [Metric.cauchySeq_iff] at hu
  obtain ⟨N₁, hN₁⟩ := hu 1 zero_lt_one
  have hdiff_bound : ∀ {ε : ℝ} {N : ℕ},
      (∀ m ≥ N, ∀ n ≥ N, dist (u m) (u n) < ε) →
      ∀ n ≥ N, ∀ x y : M, ‖(u n x - lim x) - (u n y - lim y)‖ ≤ ε * dist x y := by
    intro ε N hN n hn x y
    have h_tendsto :
        Tendsto (fun m ↦ ‖(u n x - u m x) - (u n y - u m y)‖) atTop
          (𝓝 ‖(u n x - lim x) - (u n y - lim y)‖) :=
      (((tendsto_const_nhds.sub (hlim x)).sub (tendsto_const_nhds.sub (hlim y))).norm)
    refine le_of_tendsto h_tendsto (eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
    have hmn : ‖u n - u m‖ ≤ ε := by
      rw [← dist_eq_norm]
      exact (hN n hn m hm).le
    have hsub : ‖(u n - u m) x - (u n - u m) y‖ ≤ ‖u n - u m‖ * dist x y :=
      (u n - u m).norm_sub_apply_le x y
    exact hsub.trans (mul_le_mul_of_nonneg_right hmn dist_nonneg)
  have h_sub_lip : IsLipschitz (fun x ↦ u N₁ x - lim x) :=
    isLipschitz_iff_exists_real.mpr ⟨1, zero_le_one, fun x y ↦ by
      rw [dist_eq_norm]
      exact hdiff_bound hN₁ N₁ le_rfl x y⟩
  have hlim_lip : IsLipschitz lim := by
    have heq : lim = (u N₁ : M → X) - (fun x ↦ u N₁ x - lim x) := by
      ext x
      simp [Pi.sub_apply]
    rw [heq]
    exact (u N₁).isLipschitz.sub h_sub_lip
  let g : LipZeroMap M o X := mkOfIsLipschitz lim hlim_lip hlim_o
  refine ⟨g, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  have hle : ‖u n - g‖ ≤ ε / 2 :=
    (norm_le_iff (half_pos hε).le).mpr fun x y ↦ hdiff_bound hN n hn x y
  exact lt_of_le_of_lt hle (half_lt_self hε)

end Normed

section Witnesses

/-- Concrete non-vacuity witness: the identity map `x ↦ x` in `LipZeroMap ℝ 0 ℝ`. -/
noncomputable def idReal : LipZeroMap ℝ (0 : ℝ) ℝ :=
  mkOfIsLipschitz id isLipschitz_id rfl

@[simp]
lemma idReal_apply (x : ℝ) : idReal x = x :=
  rfl

/-- Exact norm witness: `‖idReal‖ = 1` in `LipZeroMap ℝ 0 ℝ`. -/
@[simp]
theorem norm_idReal : ‖idReal‖ = 1 :=
  lipschitzSeminorm_id_eq_one

end Witnesses

end LipZeroMap
