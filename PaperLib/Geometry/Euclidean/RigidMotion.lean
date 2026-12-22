module

public import PaperLib.Geometry.Euclidean.CayleyTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Geometry.Euclidean.Basic

/-!
# Infinitesimal Rigid Motions and Asimow--Roth Framework Rigidity

This module develops the affine classification of infinitesimal rigid motions on arbitrary real
inner product spaces (without a priori continuity or linearity assumptions) and Asimow--Roth
infinitesimal rigidity of bar-joint frameworks, building on
`PaperLib.Geometry.Euclidean.CayleyTransform` for $\mathfrak{so}(n)$ dimension formulas and the
real orthogonal Cayley transform:

* **Infinitesimal rigid motions**: `EuclideanGeometry.IsInfinitesimalRigidMotion` and
  `EuclideanGeometry.infinitesimalRigidMotionSubmodule` on any real inner product space $V$,
  unique affine decomposition $v(x) = A x + b$ with $A$ skew-symmetric $\mathbb{R}$-linear,
  linear isomorphism `EuclideanGeometry.infinitesimalRigidMotionLinearEquiv`, and dimension
  $d(d + 1)/2 = \binom{d + 1}{2}$ on $\mathbb{R}^d$.
* **Asimow--Roth framework rigidity and planar square witnesses**: Fréchet derivative of the pair
  length-squared functional $\frac{1}{2}\|q_i - q_j\|^2$, the rigidity operator
  `EuclideanGeometry.asimowRothRigidityMap`, infinitesimal and trivial flex submodules, complete
  graph rigidity on affinely spanning configurations (handling empty index sets cleanly), the
  three-way kernel/rank dimension equivalence on $\mathbb{R}^d$, and the planar unit square
  showing $C_4$ is flexible while $K_4$ is infinitesimally rigid.

## Main declarations

* `EuclideanGeometry.IsInfinitesimalRigidMotion`,
  `EuclideanGeometry.infinitesimalRigidMotionSubmodule`,
  `EuclideanGeometry.IsSkewSymmetricLinearMap`,
  `EuclideanGeometry.skewSymmetricLinearSubmodule`,
  `EuclideanGeometry.isInfinitesimalRigidMotion_iff_existsUnique`,
  `EuclideanGeometry.infinitesimalRigidMotionLinearEquiv`,
  `EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule`,
  `EuclideanGeometry.finrank_infinitesimalRigidMotionSubmodule_eq_choose`.
* `EuclideanGeometry.asimowRothRigidityMap`, `EuclideanGeometry.infinitesimalFlexSubmodule`,
  `EuclideanGeometry.restrictToConfig`, `EuclideanGeometry.trivialFlexSubmodule`,
  `EuclideanGeometry.IsInfinitesimallyRigid`, `EuclideanGeometry.hasFDerivAt_half_norm_sub_sq`,
  `EuclideanGeometry.isInfinitesimallyRigid_top_of_affineSpan_eq_top`,
  `EuclideanGeometry.finrank_trivialFlexSubmodule_of_affineSpan_eq_top`,
  `EuclideanGeometry.isInfinitesimallyRigid_tfae`.
* `EuclideanGeometry.unitSquareConfig`, `EuclideanGeometry.affineSpan_range_unitSquareConfig`,
  `EuclideanGeometry.not_isInfinitesimallyRigid_cycleGraph_four_unitSquareConfig`,
  `EuclideanGeometry.isInfinitesimallyRigid_top_unitSquareConfig`,
  `EuclideanGeometry.exists_isInfinitesimalRigidMotion_and_not_euclideanFinTwo`.

## References

* John Owen, Bernd Schulze, *Mobility of geometric constraint systems with extrusion symmetry*,
  arXiv:2304.12740 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

/-! ### Infinitesimal rigid motions and Asimow--Roth framework rigidity -/

namespace EuclideanGeometry

section InfinitesimalRigidMotions

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A map $v \colon V \to V$ on a real inner product space (not assumed continuous or linear a
priori) is an infinitesimal rigid motion if $\langle v(x) - v(y), x - y \rangle = 0$ for all
$x, y \in V$. -/
def IsInfinitesimalRigidMotion (v : V → V) : Prop :=
  ∀ x y : V, ⟪v x - v y, x - y⟫_ℝ = 0

/-- Definitional unfolding of `EuclideanGeometry.IsInfinitesimalRigidMotion`. -/
theorem isInfinitesimalRigidMotion_def (v : V → V) :
    IsInfinitesimalRigidMotion v = ∀ x y : V, ⟪v x - v y, x - y⟫_ℝ = 0 := rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsInfinitesimalRigidMotion`. -/
@[simp, grind =]
theorem isInfinitesimalRigidMotion_iff {v : V → V} :
    IsInfinitesimalRigidMotion v ↔ ∀ x y : V, ⟪v x - v y, x - y⟫_ℝ = 0 := Iff.rfl

variable (V) in
/-- The $\mathbb{R}$-submodule $\mathcal{R}(V) \subseteq (V \to V)$ of infinitesimal rigid motions
of a real inner product space $V$. -/
def infinitesimalRigidMotionSubmodule : Submodule ℝ (V → V) where
  carrier := {v : V → V | IsInfinitesimalRigidMotion v}
  zero_mem' x y := by simp
  add_mem' {u v} hu hv x y := by
    have hsub : (u + v) x - (u + v) y = (u x - u y) + (v x - v y) := by
      simp only [Pi.add_apply]; abel
    rw [hsub, inner_add_left, hu x y, hv x y, add_zero]
  smul_mem' c {v} hv x y := by
    have hsub : (c • v) x - (c • v) y = c • (v x - v y) := by simp only [Pi.smul_apply, smul_sub]
    rw [hsub, real_inner_smul_left, hv x y, mul_zero]

variable (V) in
/-- Definitional unfolding of `EuclideanGeometry.infinitesimalRigidMotionSubmodule`. -/
theorem infinitesimalRigidMotionSubmodule_def :
    (infinitesimalRigidMotionSubmodule V : Set (V → V)) =
      {v : V → V | IsInfinitesimalRigidMotion v} := rfl

/-- Membership characterization of `EuclideanGeometry.infinitesimalRigidMotionSubmodule`. -/
@[simp, grind =]
theorem mem_infinitesimalRigidMotionSubmodule_iff {v : V → V} :
    v ∈ infinitesimalRigidMotionSubmodule V ↔ IsInfinitesimalRigidMotion v := Iff.rfl

/-- An $\mathbb{R}$-linear operator $A \colon V \to V$ on a real inner product space is
skew-symmetric if $\langle A x, y \rangle + \langle x, A y \rangle = 0$ for all $x, y \in V$. -/
def IsSkewSymmetricLinearMap (A : V →ₗ[ℝ] V) : Prop :=
  ∀ x y : V, ⟪A x, y⟫_ℝ + ⟪x, A y⟫_ℝ = 0

/-- Definitional unfolding of `EuclideanGeometry.IsSkewSymmetricLinearMap`. -/
theorem isSkewSymmetricLinearMap_def (A : V →ₗ[ℝ] V) :
    IsSkewSymmetricLinearMap A = ∀ x y : V, ⟪A x, y⟫_ℝ + ⟪x, A y⟫_ℝ = 0 := rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsSkewSymmetricLinearMap`. -/
@[simp, grind =]
theorem isSkewSymmetricLinearMap_iff {A : V →ₗ[ℝ] V} :
    IsSkewSymmetricLinearMap A ↔ ∀ x y : V, ⟪A x, y⟫_ℝ + ⟪x, A y⟫_ℝ = 0 := Iff.rfl

/-- Every skew-symmetric linear operator satisfies $\langle A x, x \rangle = 0$ on $V$. -/
theorem IsSkewSymmetricLinearMap.inner_self_eq_zero {A : V →ₗ[ℝ] V}
    (hA : IsSkewSymmetricLinearMap A) (x : V) : ⟪A x, x⟫_ℝ = 0 := by
  have h := hA x x
  rw [real_inner_comm (A x) x] at h
  linarith

variable (V) in
/-- The $\mathbb{R}$-submodule of skew-symmetric linear operators on $V$. -/
def skewSymmetricLinearSubmodule : Submodule ℝ (V →ₗ[ℝ] V) where
  carrier := {A : V →ₗ[ℝ] V | IsSkewSymmetricLinearMap A}
  zero_mem' x y := by simp
  add_mem' {A B} hA hB x y := by
    simp only [LinearMap.add_apply, inner_add_left, inner_add_right]
    linarith [hA x y, hB x y]
  smul_mem' c {A} hA x y := by
    simp only [LinearMap.smul_apply, real_inner_smul_left, real_inner_smul_right]
    linear_combination c * hA x y

variable (V) in
/-- Definitional unfolding of `EuclideanGeometry.skewSymmetricLinearSubmodule`. -/
theorem skewSymmetricLinearSubmodule_def :
    (skewSymmetricLinearSubmodule V : Set (V →ₗ[ℝ] V)) =
      {A : V →ₗ[ℝ] V | IsSkewSymmetricLinearMap A} := rfl

/-- Membership characterization of `EuclideanGeometry.skewSymmetricLinearSubmodule`. -/
@[simp, grind =]
theorem mem_skewSymmetricLinearSubmodule_iff {A : V →ₗ[ℝ] V} :
    A ∈ skewSymmetricLinearSubmodule V ↔ IsSkewSymmetricLinearMap A := Iff.rfl

/-- Any affine map $x \mapsto A x + b$ with $A$ skew-symmetric is an infinitesimal rigid motion. -/
theorem isInfinitesimalRigidMotion_of_skewSymmetric_add_const {A : V →ₗ[ℝ] V}
    (hA : IsSkewSymmetricLinearMap A) (b : V) :
    IsInfinitesimalRigidMotion (fun x ↦ A x + b) := by
  intro x y
  have hsub : (A x + b) - (A y + b) = A (x - y) := by rw [add_sub_add_right_eq_sub, ← map_sub]
  rw [hsub]
  exact hA.inner_self_eq_zero (x - y)

/-- Uniqueness of the skew-symmetric linear part and translation vector of an affine map on $V$. -/
theorem eq_of_skewSymmetric_add_const_eq {A₁ A₂ : V →ₗ[ℝ] V} {b₁ b₂ : V}
    (h : ∀ x : V, A₁ x + b₁ = A₂ x + b₂) : A₁ = A₂ ∧ b₁ = b₂ := by
  have hb : b₁ = b₂ := by simpa using h 0
  refine ⟨LinearMap.ext fun x ↦ ?_, hb⟩
  have hx := h x
  rw [hb] at hx
  exact add_right_cancel hx

/-- Given an infinitesimal rigid motion $v \colon V \to V$, subtracting $v(0)$ produces a
skew-symmetric $\mathbb{R}$-linear operator on $V$ without assuming continuity or linearity a
priori. -/
def linearPartOfInfinitesimalRigidMotion {v : V → V} (hv : IsInfinitesimalRigidMotion v) :
    skewSymmetricLinearSubmodule V := by
  let f : V → V := fun x ↦ v x - v 0
  have hf0 : ∀ x : V, ⟪f x, x⟫_ℝ = 0 := fun x ↦ by simpa [f] using hv x 0
  have hskew : ∀ x y : V, ⟪f x, y⟫_ℝ + ⟪x, f y⟫_ℝ = 0 := fun x y ↦ by
    have hxy : ⟪f x - f y, x - y⟫_ℝ = 0 := by
      have hsub : f x - f y = v x - v y := by simp only [f]; abel
      rw [hsub]
      exact hv x y
    rw [inner_sub_left, inner_sub_right, inner_sub_right, hf0 x, hf0 y] at hxy
    have hcomm : ⟪f y, x⟫_ℝ = ⟪x, f y⟫_ℝ := real_inner_comm x (f y)
    linarith
  refine ⟨{
    toFun := f
    map_add' := fun x y ↦ ?_
    map_smul' := fun t x ↦ ?_ }, fun x y ↦ hskew x y⟩
  · have hz : ∀ z : V, ⟪f (x + y) - (f x + f y), z⟫_ℝ = 0 := fun z ↦ by
      rw [inner_sub_left, inner_add_left]
      have h1 := hskew (x + y) z
      have h2 := hskew x z
      have h3 := hskew y z
      rw [inner_add_left] at h1
      linarith
    have hself := hz (f (x + y) - (f x + f y))
    rw [real_inner_self_eq_norm_sq] at hself
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))
  · have hz : ∀ z : V, ⟪f (t • x) - t • f x, z⟫_ℝ = 0 := fun z ↦ by
      rw [inner_sub_left, real_inner_smul_left]
      have h1 := hskew (t • x) z
      have h2 := hskew x z
      rw [real_inner_smul_left] at h1
      linear_combination h1 - t * h2
    have hself := hz (f (t • x) - t • f x)
    rw [real_inner_self_eq_norm_sq] at hself
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hself))

/-- Evaluation of the skew-symmetric linear part of an infinitesimal rigid motion `v` at `x`. -/
@[simp, grind =]
theorem linearPartOfInfinitesimalRigidMotion_apply {v : V → V}
    (hv : IsInfinitesimalRigidMotion v) (x : V) :
    (linearPartOfInfinitesimalRigidMotion hv : V →ₗ[ℝ] V) x = v x - v 0 := rfl

/-- Classification of infinitesimal rigid motions: a map $v \colon V \to V$ (not assumed continuous
or linear a priori) is an infinitesimal rigid motion if and only if there exists a unique pair
$(A, b) \in \mathfrak{so}(V) \times V$ such that $v(x) = A x + b$ for all $x \in V$. -/
theorem isInfinitesimalRigidMotion_iff_existsUnique {v : V → V} :
    IsInfinitesimalRigidMotion v ↔
      ∃! Ab : skewSymmetricLinearSubmodule V × V, ∀ x : V, v x = Ab.1.val x + Ab.2 := by
  constructor
  · intro hv
    refine ⟨(linearPartOfInfinitesimalRigidMotion hv, v 0), fun x ↦ ?_, ?_⟩
    · simp [sub_add_cancel]
    · rintro ⟨⟨A, hA⟩, b⟩ hAb
      have hEq : ∀ x : V, A x + b =
          (linearPartOfInfinitesimalRigidMotion hv : V →ₗ[ℝ] V) x + v 0 := fun x ↦ by
        rw [← hAb x]; simp [sub_add_cancel]
      obtain ⟨hAeq, hbeq⟩ := eq_of_skewSymmetric_add_const_eq hEq
      exact Prod.ext (Subtype.ext hAeq) hbeq
  · rintro ⟨⟨⟨A, hA⟩, b⟩, hAb, -⟩
    rw [funext hAb]
    exact isInfinitesimalRigidMotion_of_skewSymmetric_add_const hA b

/-- Unpacked existential form of the infinitesimal rigid motion classification. -/
theorem isInfinitesimalRigidMotion_iff_exists_skewSymmetric_add_const {v : V → V} :
    IsInfinitesimalRigidMotion v ↔
      ∃ A : V →ₗ[ℝ] V, IsSkewSymmetricLinearMap A ∧ ∃ b : V, ∀ x : V, v x = A x + b := by
  rw [isInfinitesimalRigidMotion_iff_existsUnique]
  constructor
  · rintro ⟨⟨⟨A, hA⟩, b⟩, hAb, -⟩
    exact ⟨A, hA, b, hAb⟩
  · rintro ⟨A, hA, b, hAb⟩
    refine ⟨(⟨A, hA⟩, b), hAb, fun ⟨⟨A', _⟩, b'⟩ hAb' ↦ ?_⟩
    obtain ⟨hAeq, hbeq⟩ := eq_of_skewSymmetric_add_const_eq fun x ↦ (hAb' x).symm.trans (hAb x)
    exact Prod.ext (Subtype.ext hAeq) hbeq

variable (V) in
/-- Explicit $\mathbb{R}$-linear isomorphism $\mathcal{R}(V) \simeq_{\mathbb{R}}
\mathfrak{so}(V) \times V$ decomposing every infinitesimal rigid motion into its skew-symmetric
linear part and origin translation. -/
def infinitesimalRigidMotionLinearEquiv :
    infinitesimalRigidMotionSubmodule V ≃ₗ[ℝ] skewSymmetricLinearSubmodule V × V where
  toFun v := (linearPartOfInfinitesimalRigidMotion v.property, v.val 0)
  map_add' u v := by
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_)) rfl
    change (u.val x + v.val x) - (u.val 0 + v.val 0) = (u.val x - u.val 0) + (v.val x - v.val 0)
    abel
  map_smul' c v := by
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_)) rfl
    change c • v.val x - c • v.val 0 = c • (v.val x - v.val 0)
    exact (smul_sub c (v.val x) (v.val 0)).symm
  invFun Ab := ⟨fun x ↦ Ab.1.val x + Ab.2,
    isInfinitesimalRigidMotion_of_skewSymmetric_add_const Ab.1.property Ab.2⟩
  left_inv v := Subtype.ext <| funext fun x ↦ sub_add_cancel (v.val x) (v.val 0)
  right_inv Ab := by
    rcases Ab with ⟨⟨A, hA⟩, b⟩
    refine Prod.ext (Subtype.ext (LinearMap.ext fun x ↦ ?_)) ?_
    · change (A x + b) - (A 0 + b) = A x
      simp
    · change A 0 + b = b
      simp

variable (V) in
/-- Definitional unfolding of `EuclideanGeometry.infinitesimalRigidMotionLinearEquiv`. -/
theorem infinitesimalRigidMotionLinearEquiv_def :
    infinitesimalRigidMotionLinearEquiv V =
      { toFun := fun v ↦ (linearPartOfInfinitesimalRigidMotion v.property, v.val 0)
        map_add' := (infinitesimalRigidMotionLinearEquiv V).map_add'
        map_smul' := (infinitesimalRigidMotionLinearEquiv V).map_smul'
        invFun := fun Ab ↦ ⟨fun x ↦ Ab.1.val x + Ab.2,
          isInfinitesimalRigidMotion_of_skewSymmetric_add_const Ab.1.property Ab.2⟩
        left_inv := (infinitesimalRigidMotionLinearEquiv V).left_inv
        right_inv := (infinitesimalRigidMotionLinearEquiv V).right_inv } := rfl

/-- Evaluation of the skew-symmetric linear component of `infinitesimalRigidMotionLinearEquiv`. -/
@[simp, grind =]
theorem infinitesimalRigidMotionLinearEquiv_apply_fst_apply
    (v : infinitesimalRigidMotionSubmodule V) (x : V) :
    ((infinitesimalRigidMotionLinearEquiv V v).1 : V →ₗ[ℝ] V) x = v.val x - v.val 0 := rfl

/-- The translation component of `infinitesimalRigidMotionLinearEquiv V v` is `v 0`. -/
@[simp, grind =]
theorem infinitesimalRigidMotionLinearEquiv_apply_snd
    (v : infinitesimalRigidMotionSubmodule V) :
    (infinitesimalRigidMotionLinearEquiv V v).2 = v.val 0 := rfl

/-- Evaluation of the inverse `(infinitesimalRigidMotionLinearEquiv V).symm (A, b)` at `x`. -/
@[simp, grind =]
theorem infinitesimalRigidMotionLinearEquiv_symm_apply
    (Ab : skewSymmetricLinearSubmodule V × V) (x : V) :
    (((infinitesimalRigidMotionLinearEquiv V).symm Ab :
      infinitesimalRigidMotionSubmodule V) : V → V) x = Ab.1.val x + Ab.2 := rfl

end InfinitesimalRigidMotions

section EuclideanDimension

private lemma span_skew_of_generators {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (A : V →ₗ[ℝ] V) (S : Set V) (hS : Submodule.span ℝ S = ⊤)
    (hgen : ∀ v ∈ S, ∀ w ∈ S, ⟪A v, w⟫_ℝ + ⟪v, A w⟫_ℝ = 0) :
    IsSkewSymmetricLinearMap A := by
  intro x y
  have hx : x ∈ Submodule.span ℝ S := hS ▸ Submodule.mem_top
  refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
    (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by simp only [map_add, inner_add_left]; linarith)
    (fun r v _ ih ↦ by simp only [map_smul, real_inner_smul_left]; linear_combination r * ih) hx
  have hy : y ∈ Submodule.span ℝ S := hS ▸ Submodule.mem_top
  refine Submodule.span_induction (fun w hw ↦ hgen v hv w hw) (by simp)
    (fun w₁ w₂ _ _ jh₁ jh₂ ↦ by simp only [map_add, inner_add_right]; linarith)
    (fun r w _ jh ↦ by simp only [map_smul, real_inner_smul_right]; linear_combination r * jh) hy

/-- A linear operator on `EuclideanSpace ℝ (Fin d)` is skew-symmetric iff its matrix in the
standard orthonormal basis belongs to `skewAdjoint (Matrix (Fin d) (Fin d) ℝ)`. -/
theorem toMatrix_mem_skewAdjoint_iff {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    IsSkewSymmetricLinearMap A ↔
      LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
        (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A ∈
          skewAdjoint (Matrix (Fin d) (Fin d) ℝ) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hM : ∀ i j : Fin d,
      LinearMap.toMatrix b.toBasis b.toBasis A i j = ⟪b i, A (b j)⟫_ℝ := fun i j ↦ by
    simp [b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr,
      EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left]
  rw [Matrix.mem_skewAdjoint_matrix_iff]
  constructor
  · intro hskew
    ext i j
    rw [Matrix.transpose_apply, Matrix.neg_apply, hM j i, hM i j]
    have h := hskew (b j) (b i)
    have hc : ⟪A (b j), b i⟫_ℝ = ⟪b i, A (b j)⟫_ℝ := real_inner_comm (b i) (A (b j))
    linarith
  · intro hmat
    refine span_skew_of_generators A (Set.range b) b.toBasis.span_eq ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hij := congr_fun (congr_fun hmat i) j
    rw [Matrix.transpose_apply, Matrix.neg_apply, hM j i, hM i j] at hij
    have hc : ⟪A (b i), b j⟫_ℝ = ⟪b j, A (b i)⟫_ℝ := real_inner_comm (b j) (A (b i))
    linarith

/-- Standard orthonormal coordinates identify skew-symmetric linear operators on
`EuclideanSpace ℝ (Fin d)` with `skewAdjoint (Matrix (Fin d) (Fin d) ℝ)`. -/
noncomputable def skewSymmetricLinearEquivSkewAdjointMatrix (d : ℕ) :
    skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d)) ≃ₗ[ℝ]
      skewAdjoint (Matrix (Fin d) (Fin d) ℝ) where
  toFun A := ⟨LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis A.val,
        (toMatrix_mem_skewAdjoint_iff A.val).mp A.property⟩
  map_add' A B := Subtype.ext (map_add _ A.val B.val)
  map_smul' c A := Subtype.ext (map_smul _ c A.val)
  invFun M := ⟨Matrix.toLin (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
    (EuclideanSpace.basisFun (Fin d) ℝ).toBasis M.val, by
    refine (toMatrix_mem_skewAdjoint_iff _).mpr ?_
    simp⟩
  left_inv A := Subtype.ext (Matrix.toLin_toMatrix _ _ A.val)
  right_inv M := Subtype.ext (LinearMap.toMatrix_toLin _ _ M.val)

/-- The space of skew-symmetric linear operators on $\mathbb{R}^d$ has dimension $\binom{d}{2}$. -/
theorem finrank_skewSymmetricLinearSubmodule (d : ℕ) :
    Module.finrank ℝ (skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d))) = d.choose 2 := by
  rw [(skewSymmetricLinearEquivSkewAdjointMatrix d).finrank_eq,
    Matrix.finrank_skewAdjoint_matrix_fin_eq_choose]

/-- On $\mathbb{R}^d$, the space $\mathcal{R}(\mathbb{R}^d)$ of infinitesimal rigid motions has
dimension $\binom{d + 1}{2}$. -/
theorem finrank_infinitesimalRigidMotionSubmodule_eq_choose (d : ℕ) :
    Module.finrank ℝ (infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))) =
      (d + 1).choose 2 := by
  have : Module.Free ℝ (skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d))) :=
    Module.Free.of_equiv ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm.trans
      (skewSymmetricLinearEquivSkewAdjointMatrix d).symm)
  have : Module.Finite ℝ (skewSymmetricLinearSubmodule (EuclideanSpace ℝ (Fin d))) :=
    Module.Finite.equiv ((Matrix.skewStrictUpperLinearEquiv (Fin d)).symm.trans
      (skewSymmetricLinearEquivSkewAdjointMatrix d).symm)
  rw [(infinitesimalRigidMotionLinearEquiv (EuclideanSpace ℝ (Fin d))).finrank_eq,
    Module.finrank_prod, finrank_skewSymmetricLinearSubmodule, finrank_euclideanSpace_fin]
  calc d.choose 2 + d = d.choose 1 + d.choose 2 := by rw [Nat.choose_one_right, add_comm]
    _ = (d + 1).choose 2 := (Nat.choose_succ_succ d 1).symm

/-- On $\mathbb{R}^d$, the space $\mathcal{R}(\mathbb{R}^d)$ of infinitesimal rigid motions has
dimension $d(d + 1)/2$. -/
theorem finrank_infinitesimalRigidMotionSubmodule (d : ℕ) :
    Module.finrank ℝ (infinitesimalRigidMotionSubmodule (EuclideanSpace ℝ (Fin d))) =
      d * (d + 1) / 2 := by
  rw [finrank_infinitesimalRigidMotionSubmodule_eq_choose, Nat.choose_two_right,
    Nat.add_sub_cancel, Nat.mul_comm]

end EuclideanDimension

section AsimowRoth

variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The Asimow--Roth rigidity operator $R_{G, p} \colon V^\iota \to \mathbb{R}^{\tilde{E}_G}$
sending a vertex velocity assignment $u \colon \iota \to V$ and directed adjacent pair
$e = (i, j)$ to $\langle p(i) - p(j), u(i) - u(j) \rangle$. -/
def asimowRothRigidityMap (G : SimpleGraph ι) (p : ι → V) :
    (ι → V) →ₗ[ℝ] ({e : ι × ι // G.Adj e.1 e.2} → ℝ) where
  toFun u e := ⟪p e.val.1 - p e.val.2, u e.val.1 - u e.val.2⟫_ℝ
  map_add' u v := by
    ext e
    have hsub : (u e.val.1 + v e.val.1) - (u e.val.2 + v e.val.2) =
        (u e.val.1 - u e.val.2) + (v e.val.1 - v e.val.2) := by abel
    simp only [Pi.add_apply]
    rw [hsub, inner_add_right]
  map_smul' c u := by
    ext e
    simp only [Pi.smul_apply, ← smul_sub, real_inner_smul_right, RingHom.id_apply, smul_eq_mul]

/-- Definitional unfolding of `EuclideanGeometry.asimowRothRigidityMap`. -/
theorem asimowRothRigidityMap_def (G : SimpleGraph ι) (p : ι → V) :
    (asimowRothRigidityMap G p : (ι → V) → ({e : ι × ι // G.Adj e.1 e.2} → ℝ)) =
      fun u e ↦ ⟪p e.val.1 - p e.val.2, u e.val.1 - u e.val.2⟫_ℝ := rfl

/-- Evaluation of `asimowRothRigidityMap G p` on a velocity assignment `u` and directed edge `e`. -/
@[simp, grind =]
theorem asimowRothRigidityMap_apply (G : SimpleGraph ι) (p : ι → V)
    (u : ι → V) (e : {e : ι × ι // G.Adj e.1 e.2}) :
    asimowRothRigidityMap G p u e = ⟪p e.val.1 - p e.val.2, u e.val.1 - u e.val.2⟫_ℝ := rfl

/-- The $\mathbb{R}$-submodule $\ker(R_{G, p}) \subseteq V^\iota$ of infinitesimal flexes of a
bar-joint framework $(G, p)$. -/
def infinitesimalFlexSubmodule (G : SimpleGraph ι) (p : ι → V) : Submodule ℝ (ι → V) :=
  LinearMap.ker (asimowRothRigidityMap G p)

/-- Definitional unfolding of `EuclideanGeometry.infinitesimalFlexSubmodule`. -/
theorem infinitesimalFlexSubmodule_def (G : SimpleGraph ι) (p : ι → V) :
    infinitesimalFlexSubmodule G p = LinearMap.ker (asimowRothRigidityMap G p) := rfl

/-- Membership characterization of `EuclideanGeometry.infinitesimalFlexSubmodule`. -/
@[simp, grind =]
theorem mem_infinitesimalFlexSubmodule_iff {G : SimpleGraph ι} {p : ι → V} {u : ι → V} :
    u ∈ infinitesimalFlexSubmodule G p ↔
      ∀ i j : ι, G.Adj i j → ⟪p i - p j, u i - u j⟫_ℝ = 0 := by
  rw [infinitesimalFlexSubmodule_def, LinearMap.mem_ker, funext_iff]
  exact ⟨fun h i j hij ↦ h ⟨(i, j), hij⟩, fun h ⟨⟨i, j⟩, hij⟩ ↦ h i j hij⟩

/-- Vertex-evaluation linear map $(V \to V) \to_{\mathbb{R}} (\iota \to V)$ restricting an ambient
vector field $v$ to a joint configuration $p$ via $v \mapsto v \circ p$. -/
def restrictToConfig (p : ι → V) : (V → V) →ₗ[ℝ] (ι → V) where
  toFun v := v ∘ p
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Definitional unfolding of `EuclideanGeometry.restrictToConfig`. -/
theorem restrictToConfig_def (p : ι → V) :
    (restrictToConfig p : (V → V) → (ι → V)) = fun v ↦ v ∘ p := rfl

/-- Evaluation of `restrictToConfig p v` at vertex `i`. -/
@[simp, grind =]
theorem restrictToConfig_apply (p : ι → V) (v : V → V) (i : ι) :
    restrictToConfig p v i = v (p i) := rfl

/-- The $\mathbb{R}$-submodule $T_p \subseteq V^\iota$ of trivial infinitesimal flexes induced by
ambient infinitesimal rigid motions via $v \mapsto v \circ p$. -/
def trivialFlexSubmodule (p : ι → V) : Submodule ℝ (ι → V) :=
  (infinitesimalRigidMotionSubmodule V).map (restrictToConfig p)

/-- Definitional unfolding of `EuclideanGeometry.trivialFlexSubmodule`. -/
theorem trivialFlexSubmodule_def (p : ι → V) :
    trivialFlexSubmodule p = (infinitesimalRigidMotionSubmodule V).map (restrictToConfig p) := rfl

/-- Membership characterization of `EuclideanGeometry.trivialFlexSubmodule`. -/
@[simp, grind =]
theorem mem_trivialFlexSubmodule_iff {p : ι → V} {u : ι → V} :
    u ∈ trivialFlexSubmodule p ↔
      ∃ v : V → V, IsInfinitesimalRigidMotion v ∧ v ∘ p = u := Iff.rfl

/-- A bar-joint framework $(G, p)$ in $V$ is infinitesimally rigid if every infinitesimal flex is
trivial: $\ker(R_{G, p}) = T_p$. -/
def IsInfinitesimallyRigid (G : SimpleGraph ι) (p : ι → V) : Prop :=
  LinearMap.ker (asimowRothRigidityMap G p) = trivialFlexSubmodule p

/-- Definitional unfolding of `EuclideanGeometry.IsInfinitesimallyRigid`. -/
theorem isInfinitesimallyRigid_def (G : SimpleGraph ι) (p : ι → V) :
    IsInfinitesimallyRigid G p =
      (LinearMap.ker (asimowRothRigidityMap G p) = trivialFlexSubmodule p) := rfl

/-- Equivalence unfolding of `EuclideanGeometry.IsInfinitesimallyRigid`. -/
@[simp, grind =]
theorem isInfinitesimallyRigid_iff {G : SimpleGraph ι} {p : ι → V} :
    IsInfinitesimallyRigid G p ↔
      LinearMap.ker (asimowRothRigidityMap G p) = trivialFlexSubmodule p := Iff.rfl

/-- Continuous linear map $u \mapsto \langle p(i) - p(j), u(i) - u(j) \rangle$ representing the
Fréchet derivative of $q \mapsto \frac{1}{2}\|q(i) - q(j)\|^2$ at $p$ on $V^\iota$. -/
noncomputable def edgeLengthSqDerivCLM (p : ι → V) (i j : ι) : (ι → V) →L[ℝ] ℝ :=
  (innerSL ℝ (p i - p j)).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) j)

/-- Definitional unfolding of `EuclideanGeometry.edgeLengthSqDerivCLM`. -/
theorem edgeLengthSqDerivCLM_def (p : ι → V) (i j : ι) :
    edgeLengthSqDerivCLM p i j =
      (innerSL ℝ (p i - p j)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) j) := rfl

/-- Evaluation of `edgeLengthSqDerivCLM p i j` on a velocity assignment `u`. -/
@[simp, grind =]
theorem edgeLengthSqDerivCLM_apply (p : ι → V) (i j : ι) (u : ι → V) :
    edgeLengthSqDerivCLM p i j u = ⟪p i - p j, u i - u j⟫_ℝ := rfl

/-- When $\iota$ is finite, the pair functional $q \mapsto \frac{1}{2}\|q(i) - q(j)\|^2$ on
$V^\iota$ has Fréchet derivative $u \mapsto \langle p(i) - p(j), u(i) - u(j) \rangle$ at $p$. -/
theorem hasFDerivAt_half_norm_sub_sq [Finite ι] (p : ι → V) (i j : ι) :
    HasFDerivAt (fun q : ι → V ↦ (1 / 2 : ℝ) * ‖q i - q j‖ ^ 2)
      (edgeLengthSqDerivCLM p i j) p := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hdiff : HasFDerivAt (fun q : ι → V ↦ q i - q j)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i -
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) j) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) i -
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ V) j).hasFDerivAt
  convert hdiff.norm_sq.const_mul (1 / 2 : ℝ) using 1
  ext u
  simp [edgeLengthSqDerivCLM, ContinuousLinearMap.comp_apply]

/-- Every trivial infinitesimal flex lies in the kernel of the Asimow--Roth rigidity operator:
$T_p \subseteq \ker(R_{G, p})$. -/
theorem trivialFlexSubmodule_le_ker_asimowRothRigidityMap (G : SimpleGraph ι) (p : ι → V) :
    trivialFlexSubmodule p ≤ LinearMap.ker (asimowRothRigidityMap G p) := by
  rintro u ⟨v, hv, rfl⟩
  rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff]
  intro i j _
  rw [restrictToConfig_apply, restrictToConfig_apply, real_inner_comm]
  exact hv (p i) (p j)

private lemma inner_sub_base_add {p u : ι → V}
    (hpair : ∀ i j : ι, ⟪p i - p j, u i - u j⟫_ℝ = 0) (i₀ i j : ι) :
    ⟪p i - p i₀, u j - u i₀⟫_ℝ + ⟪p j - p i₀, u i - u i₀⟫_ℝ = 0 := by
  have h1 := hpair i j
  have h2 := hpair i i₀
  have h3 := hpair j i₀
  have hp : p i - p j = (p i - p i₀) - (p j - p i₀) := by abel
  have hu : u i - u j = (u i - u i₀) - (u j - u i₀) := by abel
  have hexp : ⟪p i - p j, u i - u j⟫_ℝ =
      (⟪p i - p i₀, u i - u i₀⟫_ℝ - ⟪p i - p i₀, u j - u i₀⟫_ℝ) -
        (⟪p j - p i₀, u i - u i₀⟫_ℝ - ⟪p j - p i₀, u j - u i₀⟫_ℝ) := by
    rw [hp, hu, inner_sub_left, inner_sub_right (p i - p i₀), inner_sub_right (p j - p i₀)]
  linarith

/-- Whenever the affine span of $p(\iota)$ equals $V$, the complete bar-joint framework
$(K_\iota, p)$ is infinitesimally rigid ($\ker(R_{K_\iota, p}) = T_p$). -/
theorem isInfinitesimallyRigid_top_of_affineSpan_eq_top (p : ι → V)
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    IsInfinitesimallyRigid (⊤ : SimpleGraph ι) p := by
  rw [isInfinitesimallyRigid_iff]
  refine le_antisymm ?_ (trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ p)
  intro u hu
  by_cases hι : IsEmpty ι
  · refine ⟨0, (infinitesimalRigidMotionSubmodule V).zero_mem, ?_⟩
    ext i
    exact (hι.false i).elim
  · rw [not_isEmpty_iff] at hι
    obtain ⟨i₀⟩ := hι
    rw [← infinitesimalFlexSubmodule_def, mem_infinitesimalFlexSubmodule_iff] at hu
    have hpair_all : ∀ i j : ι, ⟪p i - p j, u i - u j⟫_ℝ = 0 := fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · exact hu i j hij
    have hspan : Submodule.span ℝ (Set.range fun j : ι ↦ p j - p i₀) = ⊤ := by
      have hdir := congrArg AffineSubspace.direction hp
      rwa [direction_affineSpan, AffineSubspace.direction_top,
        vectorSpan_range_eq_span_range_vsub_right ℝ p i₀] at hdir
    let f : ι → V := fun i ↦ p i - p i₀
    let g : ι → V := fun i ↦ u i - u i₀
    let Fmap := Finsupp.linearCombination ℝ f
    let Gmap := Finsupp.linearCombination ℝ g
    have hrel : LinearMap.ker Fmap ≤ LinearMap.ker Gmap := by
      intro c hc
      rw [LinearMap.mem_ker] at hc ⊢
      have hinner_zero : ∀ j : ι, ⟪p j - p i₀, Gmap c⟫_ℝ = 0 := by
        intro j
        dsimp only [Gmap]
        rw [Finsupp.linearCombination_apply, Finsupp.sum, inner_sum]
        have hterm : ∀ i ∈ c.support,
            ⟪p j - p i₀, c i • (u i - u i₀)⟫_ℝ = -(c i * ⟪p i - p i₀, u j - u i₀⟫_ℝ) := by
          intro i _
          rw [real_inner_smul_right]
          linear_combination c i * inner_sub_base_add hpair_all i₀ i j
        rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]
        have hsum : ∑ i ∈ c.support, c i * ⟪p i - p i₀, u j - u i₀⟫_ℝ =
            ⟪Fmap c, u j - u i₀⟫_ℝ := by
          dsimp only [Fmap]
          rw [Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [real_inner_smul_left]
        rw [hsum, hc, inner_zero_left, neg_zero]
      have hmem : ∀ w ∈ Submodule.span ℝ (Set.range f), ⟪w, Gmap c⟫_ℝ = 0 := by
        intro w hw
        refine Submodule.span_induction (fun v hv ↦ ?_) (by simp)
          (fun v₁ v₂ _ _ ih₁ ih₂ ↦ by rw [inner_add_left, ih₁, ih₂, add_zero])
          (fun r v _ ih ↦ by rw [real_inner_smul_left, ih, mul_zero]) hw
        obtain ⟨j, rfl⟩ := hv
        exact hinner_zero j
      have hself : ⟪Gmap c, Gmap c⟫_ℝ = 0 := hmem (Gmap c) (hspan ▸ Submodule.mem_top)
      rw [real_inner_self_eq_norm_sq] at hself
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hself)
    have hsurj : Function.Surjective Fmap := by
      rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
      exact hspan
    let e : ((ι →₀ ℝ) ⧸ LinearMap.ker Fmap) ≃ₗ[ℝ] V := Fmap.quotKerEquivOfSurjective hsurj
    let A : V →ₗ[ℝ] V := ((LinearMap.ker Fmap).liftQ Gmap hrel).comp e.symm.toLinearMap
    have hA_apply : ∀ i : ι, A (p i - p i₀) = u i - u i₀ := by
      intro i
      have he : e.symm (p i - p i₀) = Submodule.Quotient.mk (Finsupp.single i 1) :=
        e.symm_apply_eq.mpr (by simp [e, Fmap, f])
      change ((LinearMap.ker Fmap).liftQ Gmap hrel) (e.symm (p i - p i₀)) = u i - u i₀
      rw [he, Submodule.liftQ_apply]
      simp [Gmap, g]
    have hAskew : IsSkewSymmetricLinearMap A := by
      refine span_skew_of_generators A (Set.range f) hspan ?_
      rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
      dsimp only [f]
      rw [hA_apply i, hA_apply j]
      have hc : ⟪u i - u i₀, p j - p i₀⟫_ℝ = ⟪p j - p i₀, u i - u i₀⟫_ℝ :=
        real_inner_comm (p j - p i₀) (u i - u i₀)
      linarith [inner_sub_base_add hpair_all i₀ i j]
    refine ⟨fun x ↦ A x + (u i₀ - A (p i₀)),
      isInfinitesimalRigidMotion_of_skewSymmetric_add_const hAskew _, ?_⟩
    ext i
    have hsub : A (p i) - A (p i₀) = u i - u i₀ := by rw [← map_sub, hA_apply i]
    rw [restrictToConfig_apply]
    calc A (p i) + (u i₀ - A (p i₀))
        = (A (p i) - A (p i₀)) + u i₀ := by abel
      _ = (u i - u i₀) + u i₀ := by rw [hsub]
      _ = u i := sub_add_cancel _ _

/-- When the affine span of $p(\iota)$ equals $V$, vertex evaluation is injective on
$\mathcal{R}(V)$. -/
theorem restrictToConfig_injective_of_affineSpan_eq_top {p : ι → V}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    Function.Injective
      ((restrictToConfig p).domRestrict (infinitesimalRigidMotionSubmodule V)) := by
  refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ Subtype.ext ?_
  obtain ⟨⟨⟨A, hA⟩, b⟩, hAb, -⟩ := isInfinitesimalRigidMotion_iff_existsUnique.mp v.property
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V hp
  have hzero : ∀ i : ι, A (p i) + b = 0 := fun i ↦ by
    simpa [hAb (p i)] using congr_fun hv i
  have hspan : Submodule.span ℝ (Set.range fun j : ι ↦ p j - p i₀) = ⊤ := by
    have hdir := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, AffineSubspace.direction_top,
      vectorSpan_range_eq_span_range_vsub_right ℝ p i₀] at hdir
  have hA0 : ∀ x : V, A x = 0 := by
    intro x
    have hx : x ∈ Submodule.span ℝ (Set.range fun j : ι ↦ p j - p i₀) :=
      hspan ▸ Submodule.mem_top
    refine Submodule.span_induction (fun w hw ↦ ?_) (map_zero A)
      (fun w₁ w₂ _ _ ih₁ ih₂ ↦ by rw [map_add, ih₁, ih₂, add_zero])
      (fun r w _ ih ↦ by rw [map_smul, ih, smul_zero]) hx
    obtain ⟨j, rfl⟩ := hw
    dsimp only
    rw [map_sub, sub_eq_zero]
    calc A (p j) = A (p j) + b - b := (add_sub_cancel_right _ _).symm
      _ = 0 - b := by rw [hzero j]
      _ = A (p i₀) + b - b := by rw [← hzero i₀]
      _ = A (p i₀) := add_sub_cancel_right _ _
  have hb0 : b = 0 := by simpa [hA0 (p i₀)] using hzero i₀
  ext x
  change v.val x = 0
  rw [hAb x]
  change A x + b = 0
  rw [hA0 x, hb0, add_zero]

/-- When the affine span of $p(\iota)$ equals $V$, vertex evaluation gives a linear isomorphism
$\mathcal{R}(V) \simeq_{\mathbb{R}} T_p$. -/
noncomputable def trivialFlexLinearEquivOfAffineSpanEqTop {p : ι → V}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    infinitesimalRigidMotionSubmodule V ≃ₗ[ℝ] trivialFlexSubmodule p :=
  (LinearEquiv.ofInjective
    ((restrictToConfig p).domRestrict (infinitesimalRigidMotionSubmodule V))
    (restrictToConfig_injective_of_affineSpan_eq_top hp)).trans
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict _ _))

end AsimowRoth

section EuclideanAsimowRoth

/-- For an affinely spanning configuration $p \colon \iota \to \mathbb{R}^d$, the space $T_p$ of
trivial infinitesimal flexes has dimension $d(d + 1)/2$. -/
theorem finrank_trivialFlexSubmodule_of_affineSpan_eq_top {ι : Type*} {d : ℕ}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℝ (trivialFlexSubmodule p) = d * (d + 1) / 2 := by
  rw [← (trivialFlexLinearEquivOfAffineSpanEqTop hp).finrank_eq,
    finrank_infinitesimalRigidMotionSubmodule]

/-- First Asimow--Roth dimension criterion on $\mathbb{R}^d$: an affinely spanning finite
framework $(G, p)$ is infinitesimally rigid iff $\dim_{\mathbb{R}} \ker(R_{G, p}) = d(d + 1)/2$. -/
theorem isInfinitesimallyRigid_iff_finrank_ker_eq {ι : Type*} [Finite ι] {d : ℕ}
    (G : SimpleGraph ι) {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    IsInfinitesimallyRigid G p ↔
      Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap G p)) = d * (d + 1) / 2 := by
  let _ : Fintype ι := Fintype.ofFinite ι
  rw [isInfinitesimallyRigid_iff]
  constructor
  · intro h
    rw [h, finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp]
  · intro hdim
    exact (Submodule.eq_of_le_of_finrank_eq
      (trivialFlexSubmodule_le_ker_asimowRothRigidityMap G p)
      ((finrank_trivialFlexSubmodule_of_affineSpan_eq_top hp).trans hdim.symm)).symm

variable {ι : Type*} [Fintype ι] {d : ℕ}

/-- An affinely spanning finite configuration in $\mathbb{R}^d$ has at least $d + 1$ vertices. -/
theorem card_ge_succ_of_affineSpan_eq_top {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    d + 1 ≤ Fintype.card ι := by
  classical
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ _ _ hp
  have hspan : Submodule.span ℝ (Set.range fun j : {x : ι // x ≠ i₀} ↦ p j - p i₀) = ⊤ := by
    have hdir := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, AffineSubspace.direction_top,
      vectorSpan_range_eq_span_range_vsub_right_ne ℝ p i₀] at hdir
  have htop : Module.finrank ℝ ↥(Submodule.span ℝ
      (Set.range fun j : {x : ι // x ≠ i₀} ↦ p j - p i₀)) = d := by
    rw [hspan, finrank_top, finrank_euclideanSpace_fin]
  have hle : d ≤ Fintype.card {x : ι // x ≠ i₀} :=
    htop ▸ finrank_range_le_card (fun j : {x : ι // x ≠ i₀} ↦ p j - p i₀)
  have h1 : Fintype.card {x : ι // x = i₀} = 1 :=
    Fintype.card_eq_one_iff.mpr ⟨⟨i₀, rfl⟩, fun x ↦ Subtype.ext x.property⟩
  have hcompl : Fintype.card {x : ι // x ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, h1]
  have hpos : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  omega

/-- For an affinely spanning finite configuration in $\mathbb{R}^d$, the rigid-motion dimension
$d(d + 1)/2$ never exceeds the ambient configuration-space dimension $|\iota|\,d$. -/
theorem rigidMotionDim_le_configDim_of_affineSpan_eq_top {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) :
    d * (d + 1) / 2 ≤ Fintype.card ι * d := by
  have hn := card_ge_succ_of_affineSpan_eq_top hp
  have hmul : d * (d + 1) ≤ Fintype.card ι * d := by
    calc d * (d + 1) ≤ d * Fintype.card ι := Nat.mul_le_mul_left d hn
      _ = Fintype.card ι * d := Nat.mul_comm d _
  omega

/-- Rank--nullity equivalence between the kernel and image dimensions of $R_{G, p}$ for an
affinely spanning finite configuration in $\mathbb{R}^d$. -/
theorem finrank_ker_eq_iff_finrank_range_eq_of_affineSpan_eq_top (G : SimpleGraph ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap G p)) = d * (d + 1) / 2 ↔
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) =
        Fintype.card ι * d - d * (d + 1) / 2 := by
  have hle := rigidMotionDim_le_configDim_of_affineSpan_eq_top hp
  have hrn : Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) +
      Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap G p)) = Fintype.card ι * d := by
    rw [LinearMap.finrank_range_add_finrank_ker, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, smul_eq_mul, finrank_euclideanSpace_fin]
  omega

/-- Second Asimow--Roth rank criterion on $\mathbb{R}^d$: an affinely spanning finite framework
$(G, p)$ is infinitesimally rigid iff $\mathrm{rank}(R_{G, p}) = |\iota|\,d - d(d + 1)/2$. -/
theorem isInfinitesimallyRigid_iff_finrank_range_eq (G : SimpleGraph ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    IsInfinitesimallyRigid G p ↔
      Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) =
        Fintype.card ι * d - d * (d + 1) / 2 :=
  (isInfinitesimallyRigid_iff_finrank_ker_eq G hp).trans
    (finrank_ker_eq_iff_finrank_range_eq_of_affineSpan_eq_top G hp)

/-- Three-way Asimow--Roth rigidity equivalence for an affinely spanning finite framework
$(G, p)$ in $\mathbb{R}^d$. -/
theorem isInfinitesimallyRigid_tfae (G : SimpleGraph ι)
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    List.TFAE
      [IsInfinitesimallyRigid G p,
       Module.finrank ℝ (LinearMap.ker (asimowRothRigidityMap G p)) = d * (d + 1) / 2,
       Module.finrank ℝ (LinearMap.range (asimowRothRigidityMap G p)) =
         Fintype.card ι * d - d * (d + 1) / 2] := by
  tfae_have 1 ↔ 2 := isInfinitesimallyRigid_iff_finrank_ker_eq G hp
  tfae_have 2 ↔ 3 := finrank_ker_eq_iff_finrank_range_eq_of_affineSpan_eq_top G hp
  tfae_finish

end EuclideanAsimowRoth

section PlanarWitnesses

/-- Ordered planar unit-square vertex configuration $((0, 0), (1, 0), (1, 1), (0, 1))$ in
$\mathbb{R}^2$. -/
noncomputable def unitSquareConfig : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]]

/-- Definitional unfolding of `EuclideanGeometry.unitSquareConfig`. -/
theorem unitSquareConfig_def : unitSquareConfig = ![!₂[0, 0], !₂[1, 0], !₂[1, 1], !₂[0, 1]] := rfl

/-- Evaluation of `unitSquareConfig` at vertex `0`. -/
@[simp, grind =]
theorem unitSquareConfig_zero : unitSquareConfig 0 = !₂[0, 0] := rfl

/-- Evaluation of `unitSquareConfig` at vertex `1`. -/
@[simp, grind =]
theorem unitSquareConfig_one : unitSquareConfig 1 = !₂[1, 0] := rfl

/-- Evaluation of `unitSquareConfig` at vertex `2`. -/
@[simp, grind =]
theorem unitSquareConfig_two : unitSquareConfig 2 = !₂[1, 1] := rfl

/-- Evaluation of `unitSquareConfig` at vertex `3`. -/
@[simp, grind =]
theorem unitSquareConfig_three : unitSquareConfig 3 = !₂[0, 1] := rfl

/-- The planar unit-square configuration $((0, 0), (1, 0), (1, 1), (0, 1))$ affinely spans
$\mathbb{R}^2$. -/
theorem affineSpan_range_unitSquareConfig :
    affineSpan ℝ (Set.range unitSquareConfig) = ⊤ := by
  have hspan : Submodule.span ℝ (Set.range fun j : Fin 4 ↦
      unitSquareConfig j - unitSquareConfig 0) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hv : v = v 0 • (unitSquareConfig 1 - unitSquareConfig 0) +
        v 1 • (unitSquareConfig 3 - unitSquareConfig 0) := by
      ext i
      fin_cases i <;> simp [unitSquareConfig]
    rw [hv]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨3, rfl⟩))
  have h0 : unitSquareConfig 0 ∈ affineSpan ℝ (Set.range unitSquareConfig) :=
    mem_affineSpan ℝ ⟨0, rfl⟩
  refine AffineSubspace.ext_of_direction_eq ?_
    ⟨unitSquareConfig 0, h0, AffineSubspace.mem_top _ _ _⟩
  rw [direction_affineSpan, AffineSubspace.direction_top,
    vectorSpan_range_eq_span_range_vsub_right ℝ unitSquareConfig 0]
  exact hspan

/-- Horizontal shear velocity assignment $((0, 0), (0, 0), (1, 0), (1, 0))$ on the planar unit
square. -/
noncomputable def unitSquareShear : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[0, 0], !₂[0, 0], !₂[1, 0], !₂[1, 0]]

/-- Definitional unfolding of `EuclideanGeometry.unitSquareShear`. -/
theorem unitSquareShear_def : unitSquareShear = ![!₂[0, 0], !₂[0, 0], !₂[1, 0], !₂[1, 0]] := rfl

/-- The $4$-cycle framework $(C_4, p)$ on the unit square in $\mathbb{R}^2$ is not infinitesimally
rigid. -/
theorem not_isInfinitesimallyRigid_cycleGraph_four_unitSquareConfig :
    ¬ IsInfinitesimallyRigid (SimpleGraph.cycleGraph 4) unitSquareConfig := by
  intro hrig
  have hmem_c4 : unitSquareShear ∈
      LinearMap.ker (asimowRothRigidityMap (SimpleGraph.cycleGraph 4) unitSquareConfig) := by
    rw [LinearMap.mem_ker]
    ext ⟨⟨i, j⟩, hadj⟩
    rw [Pi.zero_apply, asimowRothRigidityMap_apply]
    rw [SimpleGraph.cycleGraph_adj'] at hadj
    fin_cases i <;> fin_cases j
    all_goals try (exfalso; revert hadj; decide)
    all_goals simp [unitSquareConfig, unitSquareShear, PiLp.inner_apply, Fin.sum_univ_two]
  have htriv : unitSquareShear ∈ trivialFlexSubmodule unitSquareConfig := by
    rwa [isInfinitesimallyRigid_iff.mp hrig] at hmem_c4
  have hmem_k4 : unitSquareShear ∈
      LinearMap.ker (asimowRothRigidityMap (⊤ : SimpleGraph (Fin 4)) unitSquareConfig) :=
    trivialFlexSubmodule_le_ker_asimowRothRigidityMap ⊤ unitSquareConfig htriv
  have hadj20 : (⊤ : SimpleGraph (Fin 4)).Adj 2 0 := by decide
  have h20 : asimowRothRigidityMap (⊤ : SimpleGraph (Fin 4)) unitSquareConfig unitSquareShear
      ⟨(2, 0), hadj20⟩ = 0 := by
    rw [LinearMap.mem_ker.mp hmem_k4]; rfl
  have hone : asimowRothRigidityMap (⊤ : SimpleGraph (Fin 4)) unitSquareConfig unitSquareShear
      ⟨(2, 0), hadj20⟩ = 1 := by
    simp [asimowRothRigidityMap_apply, unitSquareConfig, unitSquareShear, PiLp.inner_apply,
      Fin.sum_univ_two]
  linarith

/-- The complete $4$-vertex framework $(K_4, p)$ on the unit square in $\mathbb{R}^2$ is
infinitesimally rigid. -/
theorem isInfinitesimallyRigid_top_unitSquareConfig :
    IsInfinitesimallyRigid (⊤ : SimpleGraph (Fin 4)) unitSquareConfig :=
  isInfinitesimallyRigid_top_of_affineSpan_eq_top unitSquareConfig
    affineSpan_range_unitSquareConfig

/-- Infinitesimal counterclockwise rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ on $\mathbb{R}^2$. -/
noncomputable def planarRotationMotion (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  !₂[-x 1, x 0]

/-- Definitional unfolding of `EuclideanGeometry.planarRotationMotion`. -/
theorem planarRotationMotion_def (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMotion x = !₂[-x 1, x 0] := rfl

/-- Zeroth coordinate of `planarRotationMotion x`, equal to `-x 1`. -/
@[simp, grind =]
theorem planarRotationMotion_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMotion x 0 = -x 1 := rfl

/-- First coordinate of `planarRotationMotion x`, equal to `x 0`. -/
@[simp, grind =]
theorem planarRotationMotion_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    planarRotationMotion x 1 = x 0 := rfl

/-- Infinitesimal rotation $(x_0, x_1) \mapsto (-x_1, x_0)$ is a nontrivial infinitesimal rigid
motion of $\mathbb{R}^2$. -/
theorem isInfinitesimalRigidMotion_planarRotationMotion :
    IsInfinitesimalRigidMotion planarRotationMotion := by
  intro x y
  simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply,
    planarRotationMotion_apply_zero, planarRotationMotion_apply_one, RCLike.inner_apply,
    conj_trivial]
  ring

/-- The identity map on $\mathbb{R}^2$ is a radial dilation and not an infinitesimal rigid
motion. -/
theorem not_isInfinitesimalRigidMotion_id :
    ¬ IsInfinitesimalRigidMotion (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
  intro hid
  have h : ⟪(!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0,
      (!₂[1, 0] : EuclideanSpace ℝ (Fin 2)) - 0⟫_ℝ = 0 := hid !₂[1, 0] 0
  rw [sub_zero, inner_self_eq_zero] at h
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
  simp at h0

/-- Nontrivial positive and negative witnesses for `EuclideanGeometry.IsInfinitesimalRigidMotion`
on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_isInfinitesimalRigidMotion_and_not_euclideanFinTwo :
    (∃ v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      v ≠ 0 ∧ IsInfinitesimalRigidMotion v) ∧
      ∃ w : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ¬ IsInfinitesimalRigidMotion w := by
  refine ⟨⟨planarRotationMotion, ?_, isInfinitesimalRigidMotion_planarRotationMotion⟩,
    ⟨id, not_isInfinitesimalRigidMotion_id⟩⟩
  intro h0
  have h := congrArg (fun f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) ↦
    f !₂[1, 0] 1) h0
  simp [planarRotationMotion] at h

end PlanarWitnesses

end EuclideanGeometry
