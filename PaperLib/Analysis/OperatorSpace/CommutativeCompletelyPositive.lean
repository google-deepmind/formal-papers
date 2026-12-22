module

public import PaperLib.Analysis.CStarModelTheory.Bidual
public import PaperLib.Analysis.OperatorSpace.CompletelyPositive
public import Mathlib.Analysis.CStarAlgebra.ContinuousMap
public import Mathlib.Topology.ContinuousMap.ContinuousSqrt
public import Mathlib.Topology.UnitInterval

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import TauCeti.Analysis.CStarAlgebra.CStarMatrix
import TauCeti.Analysis.CStarAlgebra.Matrix.Order
import TauCeti.Analysis.Convex.PartitionOfUnity

/-!
# Paulsen's Complete Positivity Theorems for Commutative $C^*$-Algebras

Complete positivity of positive linear maps whose domain or codomain is a commutative
$C^*$-algebra $C(X, \mathbb{C})$ over a compact topological space $X$, together with sharp
noncommutative counterexamples (Paulsen, *Completely Bounded Maps and Operator Algebras*, 2002,
Chapter 3):

1. **Pointwise Spectral Order and Matrix Identification over $C(X, \mathbb{C})$**: on $C(X, A)$
   for any topological space $X$ and (possibly non-unital) $C^*$-algebra $A$, continuity of the
   positive square root makes the pointwise partial order a `StarOrderedRing` coinciding (when $X$
   is compact) with `CStarAlgebra.spectralOrder`. Moreover, $M_n(C(X, \mathbb{C}))$ is isometrically
   $\star$-isomorphic to $C(X, M_n(\mathbb{C}))$, characterizing matrix positivity pointwise on $X$.
2. **Norm Bounds on Unital $C^*$-Algebras**: every positive $\mathbb{C}$-linear map
   $\varphi: A \to B$ out of a unital $C^*$-algebra $A$ satisfies
   $\|\varphi(a)\| \le \|\varphi(1)\| \|a\|$ on self-adjoint elements and
   $\|\varphi(a)\| \le 2 \|\varphi(1)\| \|a\|$ on general elements.
3. **Paulsen's Theorem 3.9 (Commutative Target)**: every positive $\mathbb{C}$-linear map
   $\varphi: A \to C(X, \mathbb{C})$ from a (possibly non-unital) $C^*$-algebra $A$ into
   $C(X, \mathbb{C})$ ($X$ compact) is completely positive.
4. **Paulsen's Theorem 3.11 (Commutative Domain)**: every positive $\mathbb{C}$-linear map
   $\sigma: C(X, \mathbb{C}) \to B$ from $C(X, \mathbb{C})$ ($X$ compact) into a (possibly
   non-unital) $C^*$-algebra $B$ is completely positive via uniform partition-of-unity
   approximation; unital positive maps ($\sigma(1) = 1$) lift to `CStarAlgebra.UCPMap` and satisfy
   $\|\sigma(f)\| \le \|f\|$.
5. **Sharpness on $M_2(\mathbb{C})$ and Concrete Witnesses**: matrix transposition on
   $M_2(\mathbb{C})$ is a unital positive linear map failing $2$-positivity, contrasted with
   non-degenerate completely positive liftings on $C([0, 1], \mathbb{C})$.

## Main declarations

- `ContinuousMap.nonneg_iff`, `ContinuousMap.starOrderedRing`,
  `ContinuousMap.nonneg_iff_of_starOrderedRing`, `ContinuousMap.cstarMatrixStarAlgEquiv`,
  `ContinuousMap.cstarMatrixLinearIsometryEquiv`, `ContinuousMap.cstarMatrix_nonneg_iff`.
- `PositiveLinearMap.norm_apply_le_of_isSelfAdjoint`, `PositiveLinearMap.norm_apply_le_two_mul`.
- `PositiveLinearMap.map_cstarMatrix_nonneg_of_continuousMap_target`,
  `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapTarget`,
  `PositiveLinearMap.norm_apply_le_of_continuousMap_target`.
- `PositiveLinearMap.map_cstarMatrix_nonneg_of_continuousMap_domain`,
  `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapDomain`,
  `CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap`,
  `PositiveLinearMap.norm_apply_le_of_map_one_continuousMap_domain`,
  `PositiveLinearMap.norm_apply_le_of_continuousMap_domain`.
- `CStarMatrix.transposePositiveLinearMap`,
  `CStarMatrix.not_completelyPositive_transpose_fin_two`,
  `CStarMatrix.exists_ucpMap_continuousMap_unitInterval_fin_two`.

Vern Paulsen,
*Completely Bounded Maps and Operator Algebras*, Cambridge University Press, 2002, Theorems 3.9
and 3.11:
- complete positivity of positive maps into or out of $C(X, \mathbb{C})$.
- `ContinuousMap.nonneg_iff`,
  `ContinuousMap.starOrderedRing`, `ContinuousMap.nonneg_iff_of_starOrderedRing`,
  `ContinuousMap.cstarMatrixStarAlgEquiv`, `ContinuousMap.cstarMatrixLinearIsometryEquiv`,
  `ContinuousMap.cstarMatrix_nonneg_iff`.
- `PositiveLinearMap.norm_apply_le_of_isSelfAdjoint`,
  `PositiveLinearMap.norm_apply_le_two_mul`.
-
  `PositiveLinearMap.map_cstarMatrix_nonneg_of_continuousMap_target`,
  `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapTarget`,
  `PositiveLinearMap.norm_apply_le_of_continuousMap_target`.
-
  `PositiveLinearMap.map_cstarMatrix_nonneg_of_continuousMap_domain`,
  `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapDomain`,
  `CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap`,
  `PositiveLinearMap.norm_apply_le_of_map_one_continuousMap_domain`,
  `PositiveLinearMap.norm_apply_le_of_continuousMap_domain`.
- `CStarMatrix.transposePositiveLinearMap`,
  `CStarMatrix.not_exists_completelyPositiveMap_transposePositiveLinearMap`,
  `CStarMatrix.not_completelyPositive_transpose_fin_two`,
  `CStarMatrix.exists_ucpMap_continuousMap_unitInterval_fin_two`.

## References

* Tirthankar Bhattacharyya, Sushil Singla, *Sequences of operator algebras converging to odd
  spheres in the quantum Gromov-Hausdorff distance*, arXiv:2211.04321 (2022) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open scoped CStarAlgebra ComplexOrder

/-! ### 1. Pointwise spectral order on `C(X, A)` and matrix algebra over `C(X, ℂ)` -/

namespace ContinuousMap

section PointwiseOrder

/-- A continuous map `F : C(X, A)` into a partially ordered topological space with `0` is
nonnegative in the pointwise order if and only if `0 ≤ F x` for every `x : X`. -/
theorem nonneg_iff {X A : Type*} [TopologicalSpace X] [TopologicalSpace A]
    [PartialOrder A] [Zero A] {F : C(X, A)} : 0 ≤ F ↔ ∀ x : X, 0 ≤ F x :=
  ContinuousMap.le_def

/-- For any topological space `X` and (possibly non-unital) $C^*$-algebra `A`, the pointwise
partial order on `C(X, A)` is a `StarOrderedRing`. -/
theorem starOrderedRing (X A : Type*) [TopologicalSpace X] [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] : StarOrderedRing C(X, A) := by
  refine StarOrderedRing.of_le_iff fun F G ↦ ⟨fun h ↦ ?_, ?_⟩
  · have hsub : ∀ x : X, 0 ≤ (G - F) x := fun x ↦ sub_nonneg.mpr (h x)
    let P : C(X, A) := ⟨fun x ↦ CFC.sqrt ((G - F) x),
      CFC.continuousOn_sqrt.comp_continuous (G - F).continuous hsub⟩
    refine ⟨P, ?_⟩
    ext x
    have hp_star : star (P x) = P x := (CFC.sqrt_nonneg ((G - F) x)).isSelfAdjoint.star_eq
    have hp_sq : P x * P x = (G - F) x := CFC.sqrt_mul_sqrt_self ((G - F) x) (hsub x)
    change G x = F x + star (P x) * P x
    rw [hp_star, hp_sq, sub_apply, add_sub_cancel]
  · rintro ⟨P, rfl⟩ x
    exact le_add_of_nonneg_right (star_mul_self_nonneg (P x))

/-- Pointwise nonnegativity characterization on `C(X, A)` (`X` compact) for any `PartialOrder`
making `C(X, A)` a `StarOrderedRing` (such as `CStarAlgebra.spectralOrder C(X, A)`). -/
theorem nonneg_iff_of_starOrderedRing {X A : Type*} [TopologicalSpace X] [CompactSpace X]
    [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    [o : PartialOrder C(X, A)] [s : StarOrderedRing C(X, A)] {F : C(X, A)} :
    0 ≤ F ↔ ∀ x : X, 0 ≤ F x := by
  have hspec : CStarAlgebra.spectralOrder C(X, A) = ContinuousMap.partialOrder :=
    (CStarAlgebra.partialOrder_eq_spectralOrder (A := C(X, A))
      (po := ContinuousMap.partialOrder) (sor := starOrderedRing X A)).symm
  have ho : o = ContinuousMap.partialOrder :=
    (CStarAlgebra.partialOrder_eq_spectralOrder (A := C(X, A)) (po := o) (sor := s)).trans hspec
  subst ho
  exact nonneg_iff

end PointwiseOrder

section MatrixEquiv

/-- Canonical $\star$-algebra isomorphism $M_n(C(X, \mathbb{C})) \simeq_{\star}
C(X, M_n(\mathbb{C}))$ evaluating a matrix of continuous complex-valued functions pointwise at each
$x \in X$. -/
def cstarMatrixStarAlgEquiv (X : Type*) [TopologicalSpace X] (n : Type*) [Fintype n] :
    CStarMatrix n n C(X, ℂ) ≃⋆ₐ[ℂ] C(X, CStarMatrix n n ℂ) where
  toFun M := ⟨fun x ↦ CStarMatrix.ofMatrix (Matrix.of fun i j ↦ M i j x),
    continuous_pi fun i ↦ continuous_pi fun j ↦ (M i j).continuous⟩
  invFun F := CStarMatrix.ofMatrix (Matrix.of fun i j ↦
    ⟨fun x ↦ F x i j, (continuous_apply j).comp ((continuous_apply i).comp F.continuous)⟩)
  left_inv M := by ext i j x; rfl
  right_inv F := by ext x i j; rfl
  map_mul' M N := by
    ext x i j
    change (∑ k : n, M i k * N k j) x = ∑ k : n, M i k x * N k j x
    simp
  map_add' M N := by ext x i j; rfl
  map_smul' c M := by ext x i j; rfl
  map_star' M := by ext x i j; rfl

/-- Pointwise matrix evaluation of `ContinuousMap.cstarMatrixStarAlgEquiv`. -/
@[simp, grind =] theorem cstarMatrixStarAlgEquiv_apply {X n : Type*} [TopologicalSpace X]
    [Fintype n] (M : CStarMatrix n n C(X, ℂ)) (x : X) :
    cstarMatrixStarAlgEquiv X n M x = CStarMatrix.ofMatrix (Matrix.of fun i j ↦ M i j x) := by rfl

/-- Entrywise evaluation of `ContinuousMap.cstarMatrixStarAlgEquiv`. -/
@[simp, grind =] theorem cstarMatrixStarAlgEquiv_apply_apply {X n : Type*} [TopologicalSpace X]
    [Fintype n] (M : CStarMatrix n n C(X, ℂ)) (x : X) (i j : n) :
    cstarMatrixStarAlgEquiv X n M x i j = M i j x := by rfl

/-- Entrywise evaluation of `(ContinuousMap.cstarMatrixStarAlgEquiv X n).symm`. -/
@[simp, grind =] theorem cstarMatrixStarAlgEquiv_symm_apply {X n : Type*} [TopologicalSpace X]
    [Fintype n] (F : C(X, CStarMatrix n n ℂ)) (i j : n) (x : X) :
    (cstarMatrixStarAlgEquiv X n).symm F i j x = F x i j := by rfl

/-- `ContinuousMap.cstarMatrixStarAlgEquiv` preserves the identity matrix. -/
@[simp] theorem cstarMatrixStarAlgEquiv_one {X n : Type*} [TopologicalSpace X] [Fintype n]
    [DecidableEq n] : cstarMatrixStarAlgEquiv X n 1 = 1 :=
  map_one (cstarMatrixStarAlgEquiv X n)

section Compact
variable {X n : Type*} [TopologicalSpace X] [CompactSpace X] [Fintype n]

/-- `ContinuousMap.cstarMatrixStarAlgEquiv` is isometric on $C^*$-matrix norms when `X` is
compact. -/
@[simp] theorem norm_cstarMatrixStarAlgEquiv (M : CStarMatrix n n C(X, ℂ)) :
    ‖cstarMatrixStarAlgEquiv X n M‖ = ‖M‖ :=
  StarAlgEquiv.norm_map (cstarMatrixStarAlgEquiv X n) M

/-- `(ContinuousMap.cstarMatrixStarAlgEquiv X n).symm` is isometric when `X` is compact. -/
@[simp] theorem norm_cstarMatrixStarAlgEquiv_symm (F : C(X, CStarMatrix n n ℂ)) :
    ‖(cstarMatrixStarAlgEquiv X n).symm F‖ = ‖F‖ :=
  StarAlgEquiv.norm_map (cstarMatrixStarAlgEquiv X n).symm F

variable (X n) in
/-- Isometric $\mathbb{C}$-linear equivalence $M_n(C(X, \mathbb{C})) \simeq_{\ell_i}
C(X, M_n(\mathbb{C}))$ induced by `ContinuousMap.cstarMatrixStarAlgEquiv`. -/
def cstarMatrixLinearIsometryEquiv : CStarMatrix n n C(X, ℂ) ≃ₗᵢ[ℂ] C(X, CStarMatrix n n ℂ) where
  toFun := cstarMatrixStarAlgEquiv X n
  invFun := (cstarMatrixStarAlgEquiv X n).symm
  left_inv := (cstarMatrixStarAlgEquiv X n).left_inv
  right_inv := (cstarMatrixStarAlgEquiv X n).right_inv
  map_add' := map_add (cstarMatrixStarAlgEquiv X n)
  map_smul' := map_smul (cstarMatrixStarAlgEquiv X n)
  norm_map' := norm_cstarMatrixStarAlgEquiv

/-- Underlying equivalence of `ContinuousMap.cstarMatrixLinearIsometryEquiv`. -/
theorem cstarMatrixLinearIsometryEquiv_def :
    (cstarMatrixLinearIsometryEquiv X n).toEquiv = (cstarMatrixStarAlgEquiv X n).toEquiv := by rfl

/-- Forward evaluation of `ContinuousMap.cstarMatrixLinearIsometryEquiv` agrees with
`ContinuousMap.cstarMatrixStarAlgEquiv`. -/
@[simp, grind =] theorem cstarMatrixLinearIsometryEquiv_apply (M : CStarMatrix n n C(X, ℂ)) :
    cstarMatrixLinearIsometryEquiv X n M = cstarMatrixStarAlgEquiv X n M := by rfl

/-- Inverse evaluation of `ContinuousMap.cstarMatrixLinearIsometryEquiv` agrees with
`(ContinuousMap.cstarMatrixStarAlgEquiv X n).symm`. -/
@[simp, grind =] theorem cstarMatrixLinearIsometryEquiv_symm_apply (F : C(X, CStarMatrix n n ℂ)) :
    (cstarMatrixLinearIsometryEquiv X n).symm F = (cstarMatrixStarAlgEquiv X n).symm F := by rfl

/-- **Pointwise Matrix Positivity over $C(X, \mathbb{C})$**: for a compact space `X` and finite
index type `n`, a matrix `M : CStarMatrix n n C(X, ℂ)` is positive in the $C^*$-algebra order if
and only if `cstarMatrixStarAlgEquiv X n M x` is positive in `CStarMatrix n n ℂ` for every
`x : X`. -/
theorem cstarMatrix_nonneg_iff {M : CStarMatrix n n C(X, ℂ)} :
    0 ≤ M ↔ ∀ x : X, 0 ≤ cstarMatrixStarAlgEquiv X n M x := by
  let e := cstarMatrixStarAlgEquiv X n
  refine ⟨fun hM x ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    have hmul : e (star S * S) x = star (e S x) * e S x := by rw [map_mul, map_star]; rfl
    rw [hmul]
    exact star_mul_self_nonneg (e S x)
  · let P : C(X, CStarMatrix n n ℂ) :=
      ⟨fun x ↦ CFC.sqrt (e M x), CFC.continuousOn_sqrt.comp_continuous (e M).continuous hx⟩
    have hP : e M = star P * P := by
      ext x i j
      have hp_star : star (P x) = P x := (CFC.sqrt_nonneg (e M x)).isSelfAdjoint.star_eq
      have hp_sq : P x * P x = e M x := CFC.sqrt_mul_sqrt_self (e M x) (hx x)
      change (e M x) i j = (star (P x) * P x) i j
      rw [hp_star, hp_sq]
    have hM_eq : M = star (e.symm P) * e.symm P := by
      calc M = e.symm (e M) := (e.symm_apply_apply M).symm
        _ = e.symm (star P * P) := by rw [hP]
        _ = star (e.symm P) * e.symm P := by rw [map_mul, map_star]
    rw [hM_eq]
    exact star_mul_self_nonneg (e.symm P)

end Compact
end MatrixEquiv
end ContinuousMap

/-! ### 2. Automatic continuity and norm bounds for positive linear maps -/

namespace PositiveLinearMap

section UnitalNormBounds
variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- For a positive $\mathbb{C}$-linear map $\varphi : A \to B$ from a unital $C^*$-algebra $A$ into
a (possibly non-unital) $C^*$-algebra $B$ and any self-adjoint element $a \in A$,
$\|\varphi(a)\| \le \|\varphi(1)\| \|a\|$. -/
theorem norm_apply_le_of_isSelfAdjoint (φ : A →ₚ[ℂ] B) {a : A} (ha : IsSelfAdjoint a) :
    ‖φ a‖ ≤ ‖φ 1‖ * ‖a‖ := by
  have hlo_A : -(‖a‖ • (1 : A)) ≤ a := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact ha.neg_algebraMap_norm_le_self a
  have hhi_A : a ≤ ‖a‖ • (1 : A) := by
    rw [← Algebra.algebraMap_eq_smul_one]; exact ha.le_algebraMap_norm_self
  have hsmul : φ (‖a‖ • (1 : A)) = ‖a‖ • φ 1 := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  have hlo_B : -(‖a‖ • φ 1) ≤ φ a := by
    have h := OrderHomClass.mono φ hlo_A; rwa [map_neg, hsmul] at h
  have hhi_B : φ a ≤ ‖a‖ • φ 1 := by
    have h := OrderHomClass.mono φ hhi_A; rwa [hsmul] at h
  calc ‖φ a‖ ≤ max ‖-(‖a‖ • φ 1)‖ ‖‖a‖ • φ 1‖ :=
        (ha.map φ).norm_le_max_of_le_of_le hlo_B hhi_B
    _ = ‖‖a‖ • φ 1‖ := by rw [norm_neg, max_self]
    _ = ‖φ 1‖ * ‖a‖ := by rw [norm_smul, Real.norm_of_nonneg (norm_nonneg a), mul_comm]

/-- Cartesian-decomposition norm bound for any positive $\mathbb{C}$-linear map $\varphi : A \to B$
from a unital $C^*$-algebra $A$ into a (possibly non-unital) $C^*$-algebra $B$:
$\|\varphi(a)\| \le 2 \|\varphi(1)\| \|a\|$ for all $a \in A$. -/
theorem norm_apply_le_two_mul (φ : A →ₚ[ℂ] B) (a : A) : ‖φ a‖ ≤ 2 * ‖φ 1‖ * ‖a‖ := by
  have hdecomp : φ a = φ (realPart a : A) + Complex.I • φ (imaginaryPart a : A) := by
    conv_lhs => rw [← realPart_add_I_smul_imaginaryPart a]
    rw [map_add, map_smul]
  have hre : ‖φ (realPart a : A)‖ ≤ ‖φ 1‖ * ‖a‖ :=
    (φ.norm_apply_le_of_isSelfAdjoint (realPart a).prop).trans
      (mul_le_mul_of_nonneg_left (realPart.norm_le a) (norm_nonneg (φ 1)))
  have him : ‖φ (imaginaryPart a : A)‖ ≤ ‖φ 1‖ * ‖a‖ :=
    (φ.norm_apply_le_of_isSelfAdjoint (imaginaryPart a).prop).trans
      (mul_le_mul_of_nonneg_left (imaginaryPart.norm_le a) (norm_nonneg (φ 1)))
  rw [hdecomp]
  calc ‖φ (realPart a : A) + Complex.I • φ (imaginaryPart a : A)‖
      ≤ ‖φ (realPart a : A)‖ + ‖Complex.I • φ (imaginaryPart a : A)‖ := norm_add_le _ _
    _ = ‖φ (realPart a : A)‖ + ‖φ (imaginaryPart a : A)‖ := by
        rw [norm_smul, Complex.norm_I, one_mul]
    _ ≤ ‖φ 1‖ * ‖a‖ + ‖φ 1‖ * ‖a‖ := add_le_add hre him
    _ = 2 * ‖φ 1‖ * ‖a‖ := by ring

end UnitalNormBounds

/-! ### 3. Paulsen's Theorem 3.9: positive maps into `C(X, ℂ)` are completely positive -/

section ContinuousMapTarget
variable {A X : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [TopologicalSpace X] [CompactSpace X]

/-- **Paulsen's Theorem 3.9** (matrix amplification form): for any (possibly non-unital)
$C^*$-algebra $A$, compact space $X$, finite index type $n$, and positive $\mathbb{C}$-linear map
$\varphi : A \to C(X, \mathbb{C})$, the matrix amplification $M \mapsto M.\mathrm{map}(\varphi)$
preserves positivity on $M_n(A)$. -/
theorem map_cstarMatrix_nonneg_of_continuousMap_target {n : Type*} [Fintype n]
    (φ : A →ₚ[ℂ] C(X, ℂ)) {M : CStarMatrix n n A} (hM : 0 ≤ M) : 0 ≤ M.map φ := by
  obtain ⟨S, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
  rw [ContinuousMap.cstarMatrix_nonneg_iff]
  intro x
  rw [CStarMatrix.nonneg_iff_forall_sum_nonneg]
  intro v
  let y : n → A := fun r ↦ ∑ q : n, v q • S r q
  have hy_nonneg : 0 ≤ ∑ r : n, star (y r) * y r :=
    Finset.sum_nonneg fun r _ ↦ star_mul_self_nonneg (y r)
  have hsum_eq :
      ∑ r : n, star (y r) * y r = ∑ p : n, ∑ q : n, (star (v p) * v q) • (star S * S) p q := by
    simp_rw [y, star_sum, star_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.smul_sum]
  have hval :
      φ (∑ r : n, star (y r) * y r) x =
        ∑ p : n, ∑ q : n, star (v p) * (ContinuousMap.cstarMatrixStarAlgEquiv X n
          ((star S * S).map φ) x p q) * v q := by
    rw [hsum_eq, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [map_smul, smul_apply, smul_eq_mul,
      ContinuousMap.cstarMatrixStarAlgEquiv_apply_apply, CStarMatrix.map_apply]
    ring
  rw [← hval]
  exact (ContinuousMap.nonneg_iff.mp (φ.map_nonneg hy_nonneg)) x

/-- **Paulsen's Theorem 3.9**: every positive $\mathbb{C}$-linear map
$\varphi : A \to C(X, \mathbb{C})$ from a (possibly non-unital) $C^*$-algebra $A$ into the
commutative $C^*$-algebra $C(X, \mathbb{C})$ on a compact space $X$ lifts to a bundled
`CompletelyPositiveMap` `A →CP C(X, ℂ)`. -/
def toCompletelyPositiveMapOfContinuousMapTarget (φ : A →ₚ[ℂ] C(X, ℂ)) : A →CP C(X, ℂ) where
  toLinearMap := φ.toLinearMap
  map_cstarMatrix_nonneg' _ _ hM := φ.map_cstarMatrix_nonneg_of_continuousMap_target hM

/-- Underlying linear map of `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapTarget`. -/
theorem toCompletelyPositiveMapOfContinuousMapTarget_def (φ : A →ₚ[ℂ] C(X, ℂ)) :
    φ.toCompletelyPositiveMapOfContinuousMapTarget.toLinearMap = φ.toLinearMap := by rfl

/-- Pointwise evaluation of `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapTarget`. -/
@[simp, grind =]
theorem toCompletelyPositiveMapOfContinuousMapTarget_apply (φ : A →ₚ[ℂ] C(X, ℂ)) (a : A) :
    φ.toCompletelyPositiveMapOfContinuousMapTarget a = φ a := by rfl

end ContinuousMapTarget

/-- Every positive $\mathbb{C}$-linear map $\varphi : A \to C(X, \mathbb{C})$ out of a unital
$C^*$-algebra $A$ satisfies the sharp norm bound $\|\varphi(a)\| \le \|\varphi(1)\| \|a\|$ on all
elements $a \in A$ (eliminating the factor of $2$ in `norm_apply_le_two_mul`). -/
theorem norm_apply_le_of_continuousMap_target {A X : Type*}
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A] [TopologicalSpace X] [CompactSpace X]
    (φ : A →ₚ[ℂ] C(X, ℂ)) (a : A) : ‖φ a‖ ≤ ‖φ 1‖ * ‖a‖ :=
  φ.toCompletelyPositiveMapOfContinuousMapTarget.norm_apply_le a

/-! ### 4. Paulsen's Theorem 3.11: positive maps from `C(X, ℂ)` are completely positive -/

section ContinuousMapDomain
variable {X B : Type*} [TopologicalSpace X] [CompactSpace X]
  [NonUnitalCStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

private lemma exists_cstarMatrix_approx_nonneg {n : Type*} [Fintype n]
    (σ : C(X, ℂ) →ₚ[ℂ] B) {M : CStarMatrix n n C(X, ℂ)} (hM : 0 ≤ M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ N : CStarMatrix n n C(X, ℂ), ‖M - N‖ ≤ δ ∧ 0 ≤ N.map σ := by
  let e := ContinuousMap.cstarMatrixStarAlgEquiv X n
  let F : C(X, CStarMatrix n n ℂ) := e M
  have hF_nonneg : ∀ x : X, 0 ≤ F x := ContinuousMap.cstarMatrix_nonneg_iff.mp hM
  obtain ⟨s, ρ, hρ⟩ := F.exists_partitionOfUnity_dist_finsum_smul_le hδ
  let ψ : s → C(X, ℂ) := fun i ↦ ⟨fun x ↦ (ρ i x : ℂ), by fun_prop⟩
  have hψ_nonneg : ∀ i : s, 0 ≤ ψ i := fun i ↦
    ContinuousMap.nonneg_iff.mpr fun x ↦ Complex.zero_le_real.mpr (ρ.nonneg i x)
  let N : CStarMatrix n n C(X, ℂ) :=
    ∑ i : s, CStarMatrix.ofMatrix (Matrix.of fun p q : n ↦ F (i : X) p q • ψ i)
  have heN : ∀ x : X, e N x = ∑ᶠ i : s, ρ i x • F (i : X) := fun x ↦ by
    rw [finsum_eq_sum_of_fintype]
    ext p q; simp [e, N, ψ, CStarMatrix.sum_apply, Complex.real_smul, mul_comm]
  have hnorm : ‖M - N‖ ≤ δ := by
    rw [← ContinuousMap.norm_cstarMatrixStarAlgEquiv (M - N), map_sub]
    refine (ContinuousMap.norm_le _ hδ.le).mpr fun x ↦ ?_
    change ‖F x - e N x‖ ≤ δ
    rw [heN x, norm_sub_rev, ← dist_eq_norm]
    exact hρ x
  have hmap : N.map σ =
      ∑ i : s, CStarMatrix.ofMatrix (Matrix.of fun p q : n ↦ F (i : X) p q • σ (ψ i)) := by
    ext p q; simp [N, CStarMatrix.sum_apply]
  have hN_pos : 0 ≤ N.map σ := by
    rw [hmap]
    exact Finset.sum_nonneg fun i _ ↦
      CStarMatrix.ofMatrix_smul_nonneg (hF_nonneg (i : X)) (σ.map_nonneg (hψ_nonneg i))
  exact ⟨N, hnorm, hN_pos⟩

/-- **Paulsen's Theorem 3.11** (matrix amplification form): for any compact topological space $X$,
(possibly non-unital) $C^*$-algebra $B$, finite index type $n$, and positive $\mathbb{C}$-linear
map $\sigma : C(X, \mathbb{C}) \to B$, the matrix amplification $M \mapsto M.\mathrm{map}(\sigma)$
preserves positivity on $M_n(C(X, \mathbb{C}))$. -/
theorem map_cstarMatrix_nonneg_of_continuousMap_domain {n : Type*} [Fintype n]
    (σ : C(X, ℂ) →ₚ[ℂ] B) {M : CStarMatrix n n C(X, ℂ)} (hM : 0 ≤ M) : 0 ≤ M.map σ := by
  let P : Set (CStarMatrix n n C(X, ℂ)) :=
    (fun N : CStarMatrix n n C(X, ℂ) ↦ N.map σ) ⁻¹' {K : CStarMatrix n n B | 0 ≤ K}
  have hcont : Continuous (fun N : CStarMatrix n n C(X, ℂ) ↦ N.map σ) :=
    continuous_pi fun p ↦ continuous_pi fun q ↦
      (map_continuous σ).comp ((continuous_apply q).comp (continuous_apply p))
  have hP_closed : IsClosed P := CStarAlgebra.isClosed_nonneg.preimage hcont
  suffices hmem : M ∈ closure P by rwa [hP_closed.closure_eq] at hmem
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨N, hdist, hN⟩ := exists_cstarMatrix_approx_nonneg σ hM (half_pos hε)
  refine ⟨N, hN, ?_⟩
  rw [dist_eq_norm]
  exact hdist.trans_lt (half_lt_self hε)

/-- **Paulsen's Theorem 3.11**: every positive $\mathbb{C}$-linear map
$\sigma : C(X, \mathbb{C}) \to B$ from the commutative $C^*$-algebra $C(X, \mathbb{C})$ on a
compact space $X$ into a (possibly non-unital) $C^*$-algebra $B$ lifts to a bundled
`CompletelyPositiveMap` `C(X, ℂ) →CP B`. -/
def toCompletelyPositiveMapOfContinuousMapDomain (σ : C(X, ℂ) →ₚ[ℂ] B) : C(X, ℂ) →CP B where
  toLinearMap := σ.toLinearMap
  map_cstarMatrix_nonneg' _ _ hM := σ.map_cstarMatrix_nonneg_of_continuousMap_domain hM

/-- Underlying linear map of `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapDomain`. -/
theorem toCompletelyPositiveMapOfContinuousMapDomain_def (σ : C(X, ℂ) →ₚ[ℂ] B) :
    σ.toCompletelyPositiveMapOfContinuousMapDomain.toLinearMap = σ.toLinearMap := by rfl

/-- Pointwise evaluation of `PositiveLinearMap.toCompletelyPositiveMapOfContinuousMapDomain`. -/
@[simp, grind =]
theorem toCompletelyPositiveMapOfContinuousMapDomain_apply (σ : C(X, ℂ) →ₚ[ℂ] B) (f : C(X, ℂ)) :
    σ.toCompletelyPositiveMapOfContinuousMapDomain f = σ f := by rfl

end ContinuousMapDomain

end PositiveLinearMap

namespace CStarAlgebra.UCPMap

/-- Construct a `CStarAlgebra.UCPMap C(X, ℂ) B` from any unital positive $\mathbb{C}$-linear map
`σ : C(X, ℂ) →ₚ[ℂ] B` (`σ 1 = 1`) via Paulsen's Theorem 3.11. -/
def ofPositiveLinearMapContinuousMap {X B : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (σ : C(X, ℂ) →ₚ[ℂ] B) (h1 : σ 1 = 1) : UCPMap C(X, ℂ) B :=
  UCPMap.ofCompletelyPositiveMap σ.toCompletelyPositiveMapOfContinuousMapDomain h1

/-- Underlying linear map of `CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap`. -/
theorem ofPositiveLinearMapContinuousMap_def {X B : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (σ : C(X, ℂ) →ₚ[ℂ] B) (h1 : σ 1 = 1) :
    (ofPositiveLinearMapContinuousMap σ h1).toLinearMap = σ.toLinearMap := by rfl

/-- Pointwise evaluation of `CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap`. -/
@[simp, grind =]
theorem ofPositiveLinearMapContinuousMap_apply {X B : Type*} [TopologicalSpace X] [CompactSpace X]
    [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    (σ : C(X, ℂ) →ₚ[ℂ] B) (h1 : σ 1 = 1) (f : C(X, ℂ)) :
    ofPositiveLinearMapContinuousMap σ h1 f = σ f := by rfl

end CStarAlgebra.UCPMap

namespace PositiveLinearMap

section UnitalContinuousMapDomain
variable {X B : Type*} [TopologicalSpace X] [CompactSpace X]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]

/-- Every unital positive $\mathbb{C}$-linear map $\sigma : C(X, \mathbb{C}) \to B$
($\sigma(1) = 1$) into a unital $C^*$-algebra $B$ is contractive: $\|\sigma(f)\| \le \|f\|$ for all
$f \in C(X, \mathbb{C})$. -/
theorem norm_apply_le_of_map_one_continuousMap_domain (σ : C(X, ℂ) →ₚ[ℂ] B) (h1 : σ 1 = 1)
    (f : C(X, ℂ)) : ‖σ f‖ ≤ ‖f‖ :=
  (CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap σ h1).norm_apply_le f

/-- Every positive $\mathbb{C}$-linear map $\sigma : C(X, \mathbb{C}) \to B$ into a unital
$C^*$-algebra $B$ satisfies the sharp norm bound $\|\sigma(f)\| \le \|\sigma(1)\| \|f\|$ for all
$f \in C(X, \mathbb{C})$. -/
theorem norm_apply_le_of_continuousMap_domain (σ : C(X, ℂ) →ₚ[ℂ] B) (f : C(X, ℂ)) :
    ‖σ f‖ ≤ ‖σ 1‖ * ‖f‖ :=
  σ.toCompletelyPositiveMapOfContinuousMapDomain.norm_apply_le f

end UnitalContinuousMapDomain

end PositiveLinearMap

/-! ### 5. Sharpness counterexample on `M₂(ℂ)` and non-degenerate commutative witnesses -/

namespace CStarMatrix

/-- Matrix transposition $M \mapsto M^{\mathsf{T}}$ on `CStarMatrix n n ℂ` bundled as a
`PositiveLinearMap`. -/
def transposePositiveLinearMap (n : Type*) [Fintype n] :
    CStarMatrix n n ℂ →ₚ[ℂ] CStarMatrix n n ℂ :=
  PositiveLinearMap.mk₀ (transposeLinearMap n) fun _ hM ↦ (transpose_nonneg_iff _).mpr hM

/-- Underlying linear map of `CStarMatrix.transposePositiveLinearMap`. -/
theorem transposePositiveLinearMap_def (n : Type*) [Fintype n] :
    (transposePositiveLinearMap n).toLinearMap = transposeLinearMap n := by rfl

/-- Evaluating `CStarMatrix.transposePositiveLinearMap n` on $M$ yields $M^{\mathsf{T}}$. -/
@[simp, grind =]
theorem transposePositiveLinearMap_apply {n : Type*} [Fintype n] (M : CStarMatrix n n ℂ) :
    transposePositiveLinearMap n M = M.transpose := by rfl

/-- `CStarMatrix.transposePositiveLinearMap` preserves the identity matrix. -/
theorem transposePositiveLinearMap_one {n : Type*} [Fintype n] [DecidableEq n] :
    transposePositiveLinearMap n 1 = 1 :=
  transposeLinearMap_one

/-- For any nontrivial finite index type `n`, the positive linear map
`CStarMatrix.transposePositiveLinearMap n` does not lift to a `CompletelyPositiveMap`. -/
theorem not_exists_completelyPositiveMap_transposePositiveLinearMap {n : Type*}
    [Fintype n] [Nontrivial n] :
    ¬ ∃ φ : CStarMatrix n n ℂ →CP CStarMatrix n n ℂ,
      ∀ M : CStarMatrix n n ℂ, φ M = transposePositiveLinearMap n M := by
  rintro ⟨φ, hφ⟩
  exact not_exists_completelyPositiveMap_transposeLinearMap (n := n)
    ⟨φ, LinearMap.ext fun M ↦ hφ M⟩

/-- **Sharpness of Commutativity in Paulsen's Theorems 3.9 and 3.11**: on the noncommutative
unital $C^*$-algebra $M_2(\mathbb{C})$, matrix transposition is a unital positive
$\mathbb{C}$-linear map (`1.transpose = 1` and `0 ≤ M → 0 ≤ M.transpose`) that fails
$2$-positivity (its action on the positive $2 \times 2$ universal Choi matrix is not positive) and
therefore admits no `CompletelyPositiveMap` lifting. -/
theorem not_completelyPositive_transpose_fin_two :
    transposePositiveLinearMap (Fin 2) 1 = 1 ∧
      (∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ,
        0 ≤ M → 0 ≤ transposePositiveLinearMap (Fin 2) M) ∧
      (∃ M : CStarMatrix (Fin 2) (Fin 2) (CStarMatrix (Fin 2) (Fin 2) ℂ),
        0 ≤ M ∧ ¬ 0 ≤ M.map (transposePositiveLinearMap (Fin 2))) ∧
      ¬ ∃ φ : CStarMatrix (Fin 2) (Fin 2) ℂ →CP CStarMatrix (Fin 2) (Fin 2) ℂ,
        ∀ M : CStarMatrix (Fin 2) (Fin 2) ℂ, φ M = M.transpose := by
  refine ⟨transposePositiveLinearMap_one,
    fun M hM ↦ (transposePositiveLinearMap (Fin 2)).map_nonneg hM, ?_,
    not_exists_completelyPositiveMap_transposePositiveLinearMap (n := Fin 2)⟩
  obtain ⟨M, hM, hnot⟩ := exists_nonneg_not_map_transposeLinearMap_fin_two_nonneg
  exact ⟨M, hM, hnot⟩

/-- Concrete non-degenerate intended-domain witness for Paulsen's Theorem 3.11: the unital positive
linear map $\sigma : C([0, 1], \mathbb{C}) \to M_2(\mathbb{C})$ sending $f \mapsto
\mathrm{diag}(f(0), f(1))$ lifts to a unital completely positive map separating non-constant
continuous functions. -/
theorem exists_ucpMap_continuousMap_unitInterval_fin_two :
    ∃ Φ : CStarAlgebra.UCPMap C(unitInterval, ℂ) (CStarMatrix (Fin 2) (Fin 2) ℂ),
      (∀ f : C(unitInterval, ℂ), Φ f = twoByTwo (f (0 : unitInterval)) 0 0 (f (1 : unitInterval))) ∧
        ∃ f : C(unitInterval, ℂ), Φ f 0 0 ≠ Φ f 1 1 := by
  let σ₀ : C(unitInterval, ℂ) →ₗ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    { toFun f := twoByTwo (f (0 : unitInterval)) 0 0 (f (1 : unitInterval))
      map_add' f g := by simp
      map_smul' c f := by simp }
  let σ : C(unitInterval, ℂ) →ₚ[ℂ] CStarMatrix (Fin 2) (Fin 2) ℂ :=
    PositiveLinearMap.mk₀ σ₀ fun f hf ↦ by
      have hf' := ContinuousMap.nonneg_iff.mp hf
      exact nonneg_twoByTwo_diag_iff.mpr ⟨hf' (0 : unitInterval), hf' (1 : unitInterval)⟩
  have h1 : σ 1 = 1 := by change twoByTwo (1 : ℂ) 0 0 1 = 1; exact twoByTwo_one
  refine ⟨CStarAlgebra.UCPMap.ofPositiveLinearMapContinuousMap σ h1, fun _ ↦ rfl, ?_⟩
  let f : C(unitInterval, ℂ) := ⟨fun t ↦ (t.val : ℂ), by fun_prop⟩
  refine ⟨f, ?_⟩
  change twoByTwo (0 : ℂ) 0 0 1 0 0 ≠ twoByTwo (0 : ℂ) 0 0 1 1 1
  simp

end CStarMatrix

end
