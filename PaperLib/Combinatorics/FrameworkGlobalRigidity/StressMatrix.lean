module

public import PaperLib.Combinatorics.FrameworkGlobalRigidity.Congruence
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.Algebra.Order.Star.Real

/-!
# Equilibrium Stresses, Stress Matrices, and Connelly's Sufficiency Theorem

Symmetric graph-supported stresses, vector equilibrium stresses, stress matrices, positive
semidefinite quadratic stress energy identities, affine-functional kernel rank bounds, rigid edge
directions (absence of a conic at infinity), Connelly's positive-semidefinite stress matrix
sufficiency theorems for affine realizations and universal global rigidity across arbitrary real
inner product spaces, and the Cauchy--Connelly planar $K_4$ stress certificate.

## Main declarations

* `EuclideanGeometry.IsFrameworkStress`, `EuclideanGeometry.frameworkStressSubmodule`,
  `EuclideanGeometry.IsEquilibriumStress`, `EuclideanGeometry.equilibriumStressSubmodule`,
  `EuclideanGeometry.stressMatrix`, `EuclideanGeometry.stressMatrixLinearMap`.
* `EuclideanGeometry.sum_stressMatrix_smul`, `EuclideanGeometry.isEquilibriumStress_tfae`,
  `EuclideanGeometry.dotProduct_stressMatrix_mulVec`,
  `EuclideanGeometry.sum_inner_stressMatrix_smul`, `EuclideanGeometry.stressAffineEvalMap`,
  `EuclideanGeometry.range_stressAffineEvalMap_le_ker_stressMatrix`,
  `EuclideanGeometry.rank_stressMatrix_le_card_sub_succ`.
* `EuclideanGeometry.HasRigidEdgeDirections`,
  `EuclideanGeometry.exists_affine_eq_of_posSemidef_stressMatrix`,
  `EuclideanGeometry.isGloballyRigidIn_of_posSemidef_stressMatrix`,
  `EuclideanGeometry.isGloballyRigid_of_posSemidef_stressMatrix`,
  `EuclideanGeometry.unitSquareCauchyStress`,
  `EuclideanGeometry.exists_unitSquare_equilibriumStress_witness`.

## References

* John Owen, Bernd Schulze, *Mobility of geometric constraint systems with extrusion symmetry*,
  arXiv:2304.12740 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped EuclideanGeometry InnerProductSpace Matrix

namespace EuclideanGeometry

/-! ### Symmetric graph stresses, equilibrium stresses, and stress matrices -/

section StressDefs
variable {ι : Type*}

/-- A kernel $\omega \colon \iota \to \iota \to \mathbb{R}$ is a symmetric $G$-supported stress on
a simple graph $G$ if $\omega(i, j) = \omega(j, i)$ for all $i, j \in \iota$ and
$\omega(i, j) = 0$ whenever $\{i, j\}$ is not an edge of $G$. -/
def IsFrameworkStress (G : SimpleGraph ι) (ω : ι → ι → ℝ) : Prop :=
  (∀ i j : ι, ω i j = ω j i) ∧ ∀ i j : ι, ¬ G.Adj i j → ω i j = 0

/-- Definitional unfolding of `EuclideanGeometry.IsFrameworkStress`. -/
theorem isFrameworkStress_def (G : SimpleGraph ι) (ω : ι → ι → ℝ) :
    IsFrameworkStress G ω =
      ((∀ i j : ι, ω i j = ω j i) ∧ ∀ i j : ι, ¬ G.Adj i j → ω i j = 0) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsFrameworkStress`. -/
@[grind =] theorem isFrameworkStress_iff {G : SimpleGraph ι} {ω : ι → ι → ℝ} :
    IsFrameworkStress G ω ↔
      (∀ i j : ι, ω i j = ω j i) ∧ ∀ i j : ι, ¬ G.Adj i j → ω i j = 0 := Iff.rfl

/-- Symmetry of a graph stress $\omega(i, j) = \omega(j, i)$. -/
theorem IsFrameworkStress.symm {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) (i j : ι) : ω i j = ω j i := hω.1 i j

/-- A graph stress vanishes on non-adjacent vertex pairs. -/
theorem IsFrameworkStress.eq_zero_of_not_adj {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) {i j : ι} (hij : ¬ G.Adj i j) : ω i j = 0 := hω.2 i j hij

/-- Every graph stress vanishes along the diagonal because simple graphs are loopless. -/
theorem IsFrameworkStress.diag_eq_zero {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) (i : ι) : ω i i = 0 := hω.eq_zero_of_not_adj (G.loopless.irrefl i)

/-- The zero kernel is a symmetric $G$-supported stress on every simple graph $G$. -/
@[simp] theorem isFrameworkStress_zero (G : SimpleGraph ι) :
    IsFrameworkStress G (0 : ι → ι → ℝ) := ⟨fun _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩

/-- Monotonicity of graph-supported stresses along spanning subgraphs $G \le H$. -/
theorem IsFrameworkStress.mono {G H : SimpleGraph ι} (hle : G ≤ H) {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) : IsFrameworkStress H ω :=
  ⟨hω.1, fun i j hij ↦ hω.2 i j fun hadj ↦ hij (hle hadj)⟩

/-- The $\mathbb{R}$-submodule of symmetric $G$-supported stresses in
$\mathbb{R}^{\iota \times \iota}$. -/
def frameworkStressSubmodule (G : SimpleGraph ι) : Submodule ℝ (ι → ι → ℝ) where
  carrier := {ω : ι → ι → ℝ | IsFrameworkStress G ω}
  zero_mem' := isFrameworkStress_zero G
  add_mem' {ω₁ ω₂} h₁ h₂ :=
    ⟨fun i j ↦ by simp only [Pi.add_apply, h₁.symm i j, h₂.symm i j],
      fun i j hij ↦ by simp only [Pi.add_apply, h₁.eq_zero_of_not_adj hij,
        h₂.eq_zero_of_not_adj hij, add_zero]⟩
  smul_mem' c {ω} hω :=
    ⟨fun i j ↦ by simp only [Pi.smul_apply, hω.symm i j],
      fun i j hij ↦ by simp only [Pi.smul_apply, hω.eq_zero_of_not_adj hij, smul_zero]⟩

/-- Definitional unfolding of `EuclideanGeometry.frameworkStressSubmodule`. -/
theorem frameworkStressSubmodule_def (G : SimpleGraph ι) :
    (frameworkStressSubmodule G : Set (ι → ι → ℝ)) =
      {ω : ι → ι → ℝ | IsFrameworkStress G ω} := rfl

/-- Membership characterization for `EuclideanGeometry.frameworkStressSubmodule`. -/
@[simp, grind =] theorem mem_frameworkStressSubmodule_iff {G : SimpleGraph ι} {ω : ι → ι → ℝ} :
    ω ∈ frameworkStressSubmodule G ↔ IsFrameworkStress G ω := Iff.rfl
end StressDefs

section EquilibriumDefs
variable {ι V : Type*} [Fintype ι] [AddCommGroup V] [Module ℝ V]

/-- A kernel $\omega \colon \iota \to \iota \to \mathbb{R}$ is an equilibrium stress (self-stress)
of a finite framework $(G, p)$ in a real vector space $V$ if $\omega$ is a stress on $G$ and
$\sum_{j \in \iota} \omega(i, j)(p(i) - p(j)) = 0$ at every vertex $i \in \iota$. -/
def IsEquilibriumStress (G : SimpleGraph ι) (p : ι → V) (ω : ι → ι → ℝ) : Prop :=
  IsFrameworkStress G ω ∧ ∀ i : ι, ∑ j : ι, ω i j • (p i - p j) = 0

/-- Definitional unfolding of `EuclideanGeometry.IsEquilibriumStress`. -/
theorem isEquilibriumStress_def (G : SimpleGraph ι) (p : ι → V) (ω : ι → ι → ℝ) :
    IsEquilibriumStress G p ω =
      (IsFrameworkStress G ω ∧ ∀ i : ι, ∑ j : ι, ω i j • (p i - p j) = 0) := rfl

/-- Unfolding characterization of `EuclideanGeometry.IsEquilibriumStress`. -/
@[grind =] theorem isEquilibriumStress_iff {G : SimpleGraph ι} {p : ι → V} {ω : ι → ι → ℝ} :
    IsEquilibriumStress G p ω ↔
      IsFrameworkStress G ω ∧ ∀ i : ι, ∑ j : ι, ω i j • (p i - p j) = 0 := Iff.rfl

/-- Every equilibrium stress of $(G, p)$ is a symmetric $G$-supported stress. -/
theorem IsEquilibriumStress.isFrameworkStress {G : SimpleGraph ι} {p : ι → V} {ω : ι → ι → ℝ}
    (hω : IsEquilibriumStress G p ω) : IsFrameworkStress G ω := hω.1

/-- Vector equilibrium balance $\sum_{j \in \iota} \omega(i, j)(p(i) - p(j)) = 0$ at vertex $i$. -/
theorem IsEquilibriumStress.sum_smul_sub_eq_zero {G : SimpleGraph ι} {p : ι → V} {ω : ι → ι → ℝ}
    (hω : IsEquilibriumStress G p ω) (i : ι) : ∑ j : ι, ω i j • (p i - p j) = 0 := hω.2 i

/-- The zero kernel is an equilibrium stress of every finite framework $(G, p)$. -/
@[simp] theorem isEquilibriumStress_zero (G : SimpleGraph ι) (p : ι → V) :
    IsEquilibriumStress G p (0 : ι → ι → ℝ) := ⟨isFrameworkStress_zero G, fun _ ↦ by simp⟩

/-- Monotonicity of equilibrium stresses along spanning subgraphs $G \le H$. -/
theorem IsEquilibriumStress.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω) : IsEquilibriumStress H p ω :=
  ⟨hω.1.mono hle, hω.2⟩

/-- The $\mathbb{R}$-submodule $\mathcal{S}(G, p) \subseteq \mathbb{R}^{\iota \times \iota}$ of
equilibrium stresses of $(G, p)$. -/
def equilibriumStressSubmodule (G : SimpleGraph ι) (p : ι → V) : Submodule ℝ (ι → ι → ℝ) where
  carrier := {ω : ι → ι → ℝ | IsEquilibriumStress G p ω}
  zero_mem' := isEquilibriumStress_zero G p
  add_mem' {ω₁ ω₂} h₁ h₂ :=
    ⟨(frameworkStressSubmodule G).add_mem h₁.1 h₂.1, fun i ↦ by
      simp_rw [Pi.add_apply, add_smul]
      rw [Finset.sum_add_distrib, h₁.2 i, h₂.2 i, add_zero]⟩
  smul_mem' c {ω} hω :=
    ⟨(frameworkStressSubmodule G).smul_mem c hω.1, fun i ↦ by
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
      rw [hω.2 i, smul_zero]⟩

/-- Definitional unfolding of `EuclideanGeometry.equilibriumStressSubmodule`. -/
theorem equilibriumStressSubmodule_def (G : SimpleGraph ι) (p : ι → V) :
    (equilibriumStressSubmodule G p : Set (ι → ι → ℝ)) =
      {ω : ι → ι → ℝ | IsEquilibriumStress G p ω} := rfl

/-- Membership characterization for `EuclideanGeometry.equilibriumStressSubmodule`. -/
@[simp, grind =] theorem mem_equilibriumStressSubmodule_iff {G : SimpleGraph ι} {p : ι → V}
    {ω : ι → ι → ℝ} : ω ∈ equilibriumStressSubmodule G p ↔ IsEquilibriumStress G p ω := Iff.rfl
end EquilibriumDefs

section StressMatrixDefs
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The stress matrix $\Omega(\omega) \in M_\iota(\mathbb{R})$ associated to a kernel
$\omega \colon \iota \to \iota \to \mathbb{R}$, with diagonal entries
$\Omega(\omega)_{i, i} = \sum_{k \in \iota \setminus \{i\}} \omega(i, k)$ and off-diagonal entries
$\Omega(\omega)_{i, j} = -\omega(i, j)$ ($i \ne j$). -/
def stressMatrix (ω : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, ω i k else -ω i j

/-- Definitional unfolding of `EuclideanGeometry.stressMatrix`. -/
theorem stressMatrix_def (ω : ι → ι → ℝ) :
    stressMatrix ω =
      Matrix.of fun i j ↦ if i = j then ∑ k ∈ Finset.univ.erase i, ω i k else -ω i j := rfl

/-- Diagonal entry formula for `EuclideanGeometry.stressMatrix`. -/
@[simp, grind =] theorem stressMatrix_apply_diag (ω : ι → ι → ℝ) (i : ι) :
    stressMatrix ω i i = ∑ k ∈ Finset.univ.erase i, ω i k := by simp [stressMatrix]

/-- When $\omega(i, i) = 0$, the diagonal entry $\Omega(\omega)_{i, i}$ equals the full row sum
$\sum_{k \in \iota} \omega(i, k)$. -/
theorem stressMatrix_apply_diag_of_diag_zero {ω : ι → ι → ℝ} {i : ι} (hii : ω i i = 0) :
    stressMatrix ω i i = ∑ k : ι, ω i k := by
  rw [stressMatrix_apply_diag, ← Finset.add_sum_erase Finset.univ (fun k ↦ ω i k)
    (Finset.mem_univ i), hii, zero_add]

/-- Off-diagonal entry formula for `EuclideanGeometry.stressMatrix`. -/
@[simp, grind =] theorem stressMatrix_apply_of_ne (ω : ι → ι → ℝ) {i j : ι} (hij : i ≠ j) :
    stressMatrix ω i j = -ω i j := by simp [stressMatrix, hij]

/-- The stress matrix of the zero kernel is zero. -/
@[simp] theorem stressMatrix_zero : stressMatrix (0 : ι → ι → ℝ) = 0 := by
  ext i j; by_cases hij : i = j <;> [subst hij; skip] <;> simp [*]

/-- Additivity of `EuclideanGeometry.stressMatrix`. -/
@[simp] theorem stressMatrix_add (ω₁ ω₂ : ι → ι → ℝ) :
    stressMatrix (ω₁ + ω₂) = stressMatrix ω₁ + stressMatrix ω₂ := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Finset.sum_add_distrib]
  · simp only [Matrix.add_apply, stressMatrix_apply_of_ne _ hij, Pi.add_apply]; ring

/-- Scalar homogeneity of `EuclideanGeometry.stressMatrix`. -/
@[simp] theorem stressMatrix_smul (c : ℝ) (ω : ι → ι → ℝ) :
    stressMatrix (c • ω) = c • stressMatrix ω := by
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [stressMatrix_apply_diag, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply,
      ← Finset.mul_sum]
  · simp [hij]

/-- Negation compatibility of `EuclideanGeometry.stressMatrix`. -/
@[simp] theorem stressMatrix_neg (ω : ι → ι → ℝ) :
    stressMatrix (-ω) = -stressMatrix ω := by simpa using stressMatrix_smul (-1 : ℝ) ω

variable (ι) in
/-- The $\mathbb{R}$-linear map $\omega \mapsto \Omega(\omega)$ sending kernels on $\iota$ to
their stress matrices. -/
def stressMatrixLinearMap : (ι → ι → ℝ) →ₗ[ℝ] Matrix ι ι ℝ where
  toFun := stressMatrix
  map_add' := stressMatrix_add
  map_smul' c ω := by simp

variable (ι) in
/-- Definitional unfolding of `EuclideanGeometry.stressMatrixLinearMap`. -/
theorem stressMatrixLinearMap_def :
    (stressMatrixLinearMap ι : (ι → ι → ℝ) → Matrix ι ι ℝ) = stressMatrix := rfl

/-- Evaluation of `EuclideanGeometry.stressMatrixLinearMap` recovers `stressMatrix`. -/
@[simp, grind =] theorem stressMatrixLinearMap_apply (ω : ι → ι → ℝ) :
    stressMatrixLinearMap ι ω = stressMatrix ω := rfl
end StressMatrixDefs

/-! ### Stress matrix identities, quadratic energy form, and kernel rank bound -/

section StressMatrixIdentities
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- For any symmetric kernel $\omega$, the stress matrix $\Omega(\omega)$ is symmetric. -/
theorem isSymm_stressMatrix_of_symm {ω : ι → ι → ℝ} (hsym : ∀ i j : ι, ω i j = ω j i) :
    (stressMatrix ω).IsSymm := by
  ext i j; rw [Matrix.transpose_apply]
  by_cases hij : i = j
  · subst hij; rfl
  · rw [stressMatrix_apply_of_ne ω hij, stressMatrix_apply_of_ne ω (Ne.symm hij), hsym j i]

/-- For any symmetric kernel $\omega$, the real stress matrix $\Omega(\omega)$ is Hermitian. -/
theorem isHermitian_stressMatrix_of_symm {ω : ι → ι → ℝ} (hsym : ∀ i j : ι, ω i j = ω j i) :
    (stressMatrix ω).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_stressMatrix_of_symm hsym)

/-- The stress matrix of any graph stress is symmetric. -/
theorem IsFrameworkStress.isSymm_stressMatrix {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) : (stressMatrix ω).IsSymm := isSymm_stressMatrix_of_symm hω.symm

/-- The stress matrix of any graph stress is Hermitian. -/
theorem IsFrameworkStress.isHermitian_stressMatrix {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) : (stressMatrix ω).IsHermitian :=
  isHermitian_stressMatrix_of_symm hω.symm

/-- Every row sum of a stress matrix $\Omega(\omega)$ vanishes. -/
@[simp] theorem sum_stressMatrix_row (ω : ι → ι → ℝ) (i : ι) :
    ∑ j : ι, stressMatrix ω i j = 0 := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ stressMatrix ω i j) (Finset.mem_univ i),
    stressMatrix_apply_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, stressMatrix ω i j =
      -∑ j ∈ Finset.univ.erase i, ω i j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦
      stressMatrix_apply_of_ne ω (Finset.ne_of_mem_erase hj).symm
  rw [hoff, add_neg_cancel]

/-- Every constant scalar vector lies in $\ker(\Omega(\omega))$. -/
@[simp] theorem stressMatrix_mulVec_const (ω : ι → ι → ℝ) (c : ℝ) :
    stressMatrix ω *ᵥ Function.const ι c = 0 := by
  ext i; simp [Matrix.mulVec, dotProduct, ← Finset.sum_mul]

/-- Vector equilibrium rewrite: for any zero-diagonal kernel $\omega$ and configuration
$q \colon \iota \to V$ in a real module, $\sum_j \Omega(\omega)_{i, j}\,q(j) =
\sum_j \omega(i, j)(q(i) - q(j))$. -/
theorem sum_stressMatrix_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {ω : ι → ι → ℝ} (hdiag : ∀ i : ι, ω i i = 0) (q : ι → V) (i : ι) :
    ∑ j : ι, stressMatrix ω i j • q j = ∑ j : ι, ω i j • (q i - q j) := by
  rw [← Finset.add_sum_erase Finset.univ (fun j ↦ stressMatrix ω i j • q j) (Finset.mem_univ i),
    stressMatrix_apply_diag]
  have hoff : ∑ j ∈ Finset.univ.erase i, stressMatrix ω i j • q j =
      -∑ j ∈ Finset.univ.erase i, ω i j • q j := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j hj ↦ by
      rw [stressMatrix_apply_of_ne ω (Finset.ne_of_mem_erase hj).symm, neg_smul]
  have hrhs : ∑ j : ι, ω i j • (q i - q j) =
      ∑ j ∈ Finset.univ.erase i, ω i j • (q i - q j) := by
    rw [← Finset.add_sum_erase Finset.univ (fun j ↦ ω i j • (q i - q j)) (Finset.mem_univ i),
      hdiag i, zero_smul, zero_add]
  rw [hoff, hrhs, Finset.sum_smul]
  simp_rw [smul_sub]
  rw [Finset.sum_sub_distrib, sub_eq_add_neg]

/-- Vector equilibrium rewrite specialized to a graph stress $\omega$. -/
theorem IsFrameworkStress.sum_stressMatrix_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {G : SimpleGraph ι} {ω : ι → ι → ℝ} (hω : IsFrameworkStress G ω) (q : ι → V) (i : ι) :
    ∑ j : ι, stressMatrix ω i j • q j = ∑ j : ι, ω i j • (q i - q j) :=
  EuclideanGeometry.sum_stressMatrix_smul hω.diag_eq_zero q i

/-- Scalar quadratic stress energy identity for any symmetric zero-diagonal kernel $\omega$:
$x^\top \Omega(\omega)\,x = \frac{1}{2}\sum_{i, j} \omega(i, j)(x_i - x_j)^2$. -/
theorem dotProduct_stressMatrix_mulVec {ω : ι → ι → ℝ}
    (hsym : ∀ i j : ι, ω i j = ω j i) (hdiag : ∀ i : ι, ω i i = 0) (x : ι → ℝ) :
    x ⬝ᵥ (stressMatrix ω *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ω i j * (x i - x j) ^ 2 := by
  have hrow : ∀ i : ι, (stressMatrix ω *ᵥ x) i = ∑ j : ι, ω i j * (x i - x j) := fun i ↦ by
    simpa [Matrix.mulVec, dotProduct, smul_eq_mul] using sum_stressMatrix_smul hdiag x i
  have hlhs : x ⬝ᵥ (stressMatrix ω *ᵥ x) =
      ∑ i : ι, ∑ j : ι, ω i j * (x i * (x i - x j)) := by
    simp only [dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hrow i, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : ∑ i : ι, ∑ j : ι, ω i j * (x i * (x i - x j)) =
      ∑ i : ι, ∑ j : ι, ω i j * (-(x j * (x i - x j))) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i]; ring
  have hdouble : 2 * (x ⬝ᵥ (stressMatrix ω *ᵥ x)) =
      ∑ i : ι, ∑ j : ι, ω i j * (x i - x j) ^ 2 := by
    calc 2 * (x ⬝ᵥ (stressMatrix ω *ᵥ x))
        = ∑ i : ι, ∑ j : ι, ω i j * (x i * (x i - x j)) +
            ∑ i : ι, ∑ j : ι, ω i j * (-(x j * (x i - x j))) := by
              rw [two_mul, hlhs]; congr 1
      _ = ∑ i : ι, ∑ j : ι, ω i j * (x i - x j) ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
  linarith

/-- Scalar quadratic stress energy identity specialized to a graph stress $\omega$. -/
theorem IsFrameworkStress.dotProduct_stressMatrix_mulVec {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) (x : ι → ℝ) :
    x ⬝ᵥ (stressMatrix ω *ᵥ x) =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ω i j * (x i - x j) ^ 2 :=
  EuclideanGeometry.dotProduct_stressMatrix_mulVec hω.symm hω.diag_eq_zero x
end StressMatrixIdentities

section InnerProductStressIdentities
variable {ι V : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Vector quadratic stress energy identity for any symmetric zero-diagonal kernel $\omega$ in a
real inner product space $V$:
$\sum_i \langle q(i), \sum_j \Omega(\omega)_{i, j}\,q(j) \rangle =
\frac{1}{2}\sum_{i, j} \omega(i, j)\|q(i) - q(j)\|^2$. -/
theorem sum_inner_stressMatrix_smul {ω : ι → ι → ℝ}
    (hsym : ∀ i j : ι, ω i j = ω j i) (hdiag : ∀ i : ι, ω i i = 0) (q : ι → V) :
    ∑ i : ι, ⟪q i, ∑ j : ι, stressMatrix ω i j • q j⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ω i j * ‖q i - q j‖ ^ 2 := by
  have hlhs : ∑ i : ι, ⟪q i, ∑ j : ι, stressMatrix ω i j • q j⟫_ℝ =
      ∑ i : ι, ∑ j : ι, ω i j * ⟪q i, q i - q j⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [sum_stressMatrix_smul hdiag q i, inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ real_inner_smul_right _ _ _
  have hswap : ∑ i : ι, ∑ j : ι, ω i j * ⟪q i, q i - q j⟫_ℝ =
      ∑ i : ι, ∑ j : ι, ω i j * (-⟪q j, q i - q j⟫_ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsym j i, show q j - q i = -(q i - q j) by abel, inner_neg_right, mul_neg]
  have hdouble : 2 * ∑ i : ι, ⟪q i, ∑ j : ι, stressMatrix ω i j • q j⟫_ℝ =
      ∑ i : ι, ∑ j : ι, ω i j * ‖q i - q j‖ ^ 2 := by
    calc 2 * ∑ i : ι, ⟪q i, ∑ j : ι, stressMatrix ω i j • q j⟫_ℝ
        = ∑ i : ι, ∑ j : ι, ω i j * ⟪q i, q i - q j⟫_ℝ +
            ∑ i : ι, ∑ j : ι, ω i j * (-⟪q j, q i - q j⟫_ℝ) := by
              rw [two_mul, hlhs]; congr 1
      _ = ∑ i : ι, ∑ j : ι, ω i j * ‖q i - q j‖ ^ 2 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← mul_add, ← sub_eq_add_neg, ← inner_sub_left, real_inner_self_eq_norm_sq]
  linarith

/-- Vector quadratic stress energy identity specialized to a graph stress $\omega$. -/
theorem IsFrameworkStress.sum_inner_stressMatrix_smul {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) (q : ι → V) :
    ∑ i : ι, ⟪q i, ∑ j : ι, stressMatrix ω i j • q j⟫_ℝ =
      (1 / 2 : ℝ) * ∑ i : ι, ∑ j : ι, ω i j * ‖q i - q j‖ ^ 2 :=
  EuclideanGeometry.sum_inner_stressMatrix_smul hω.symm hω.diag_eq_zero q

/-- For a graph stress $\omega$, equilibrium at $(G, p)$ is equivalent to
$\sum_j \Omega(\omega)_{i, j}\,p(j) = 0$ for all $i \in \iota$. -/
theorem IsFrameworkStress.isEquilibriumStress_iff_sum_stressMatrix_smul
    {G : SimpleGraph ι} {ω : ι → ι → ℝ} (hω : IsFrameworkStress G ω) {p : ι → V} :
    IsEquilibriumStress G p ω ↔ ∀ i : ι, ∑ j : ι, stressMatrix ω i j • p j = 0 := by
  rw [isEquilibriumStress_iff, and_iff_right hω]
  exact forall_congr' fun i ↦ by rw [hω.sum_stressMatrix_smul p i]

/-- For a graph stress $\omega$, equilibrium at $(G, p)$ holds iff for every linear functional
$\ell \colon V \to \mathbb{R}$, the vector $\ell \circ p$ lies in $\ker(\Omega(\omega))$. -/
theorem IsFrameworkStress.isEquilibriumStress_iff_dual_mulVec_eq_zero
    {G : SimpleGraph ι} {ω : ι → ι → ℝ} (hω : IsFrameworkStress G ω) {p : ι → V} :
    IsEquilibriumStress G p ω ↔ ∀ ℓ : V →ₗ[ℝ] ℝ, stressMatrix ω *ᵥ (ℓ ∘ p) = 0 := by
  rw [hω.isEquilibriumStress_iff_sum_stressMatrix_smul]
  refine ⟨fun h ℓ ↦ ?_, fun h i ↦ ?_⟩
  · ext i
    have hi := congrArg ℓ (h i)
    rw [map_sum, map_zero] at hi
    simpa [Matrix.mulVec, dotProduct, Function.comp_apply] using hi
  · let w : V := ∑ j : ι, stressMatrix ω i j • p j
    let ℓ : V →ₗ[ℝ] ℝ := (innerSL ℝ w).toLinearMap
    have hnorm : ⟪w, w⟫_ℝ = 0 := by
      calc ⟪w, w⟫_ℝ = ∑ j : ι, stressMatrix ω i j * ⟪w, p j⟫_ℝ := by
              rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_right _ _ _
        _ = (stressMatrix ω *ᵥ (ℓ ∘ p)) i := by
              simp [ℓ, Matrix.mulVec, dotProduct, Function.comp_apply]
        _ = 0 := congr_fun (h ℓ) i
    exact inner_self_eq_zero.mp hnorm
end InnerProductStressIdentities

section VirtualWorkEquilibrium
variable {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Symmetrized virtual-work identity pairing any graph stress $\omega$ with an arbitrary vertex
velocity assignment $u \colon \iota \to V$. -/
theorem IsFrameworkStress.sum_inner_sub_eq_two_mul_sum_inner
    {G : SimpleGraph ι} {ω : ι → ι → ℝ} (hω : IsFrameworkStress G ω) (p u : ι → V) :
    ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i - u j⟫_ℝ =
      2 * ∑ i : ι, ⟪u i, ∑ j : ι, ω i j • (p i - p j)⟫_ℝ := by
  have hrhs : ∑ i : ι, ⟪u i, ∑ j : ι, ω i j • (p i - p j)⟫_ℝ =
      ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i⟫_ℝ := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [real_inner_smul_right, real_inner_comm (u i)]
  have hswap : ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i⟫_ℝ =
      ∑ i : ι, ∑ j : ι, ω i j * (-⟪p i - p j, u j⟫_ℝ) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hω.symm j i, show p j - p i = -(p i - p j) by abel, inner_neg_left, mul_neg]
  calc ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i - u j⟫_ℝ
      = ∑ i : ι, ∑ j : ι, (ω i j * ⟪p i - p j, u i⟫_ℝ + ω i j * (-⟪p i - p j, u j⟫_ℝ)) :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            rw [inner_sub_right]; ring
    _ = ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i⟫_ℝ +
          ∑ i : ι, ∑ j : ι, ω i j * (-⟪p i - p j, u j⟫_ℝ) := by
          simp_rw [Finset.sum_add_distrib]
    _ = 2 * ∑ i : ι, ⟪u i, ∑ j : ι, ω i j • (p i - p j)⟫_ℝ := by
          rw [← hswap, ← two_mul, hrhs]

/-- Virtual-work / cokernel characterization: a graph stress $\omega$ is in equilibrium at $(G, p)$
iff $\sum_{i, j} \omega(i, j)\langle p(i) - p(j), u(i) - u(j) \rangle = 0$ for all
$u \in V^\iota$. -/
theorem IsFrameworkStress.isEquilibriumStress_iff_sum_inner_sub_eq_zero
    {G : SimpleGraph ι} {ω : ι → ι → ℝ} (hω : IsFrameworkStress G ω) {p : ι → V} :
    IsEquilibriumStress G p ω ↔
      ∀ u : ι → V, ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i - u j⟫_ℝ = 0 := by
  classical
  rw [isEquilibriumStress_iff, and_iff_right hω]
  refine ⟨fun h u ↦ ?_, fun h i ↦ ?_⟩
  · rw [hω.sum_inner_sub_eq_two_mul_sum_inner]; simp [h]
  · let w : V := ∑ j : ι, ω i j • (p i - p j)
    let u : ι → V := Pi.single i w
    have hu := h u
    rw [hω.sum_inner_sub_eq_two_mul_sum_inner] at hu
    have hsingle : ∑ k : ι, ⟪u k, ∑ j : ι, ω k j • (p k - p j)⟫_ℝ = ⟪w, w⟫_ℝ := by
      rw [Finset.sum_eq_single i]
      · simp [u, w]
      · intro k _ hki; simp [u, Pi.single_eq_of_ne hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hsingle] at hu
    exact inner_self_eq_zero.mp (by linarith : ⟪w, w⟫_ℝ = 0)

/-- Duality pairing between a graph stress $\omega$ and `asimowRothRigidityMap G p` over directed
edges of $G$. -/
theorem IsFrameworkStress.sum_edge_asimowRothRigidityMap_eq
    {G : SimpleGraph ι} [DecidableRel G.Adj] {ω : ι → ι → ℝ} (hω : IsFrameworkStress G ω)
    (p u : ι → V) :
    ∑ e : {e : ι × ι // G.Adj e.1 e.2}, ω e.val.1 e.val.2 * asimowRothRigidityMap G p u e =
      ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i - u j⟫_ℝ := by
  have hsub : ∑ e ∈ Finset.univ.filter (fun e : ι × ι ↦ G.Adj e.1 e.2),
      ω e.1 e.2 * ⟪p e.1 - p e.2, u e.1 - u e.2⟫_ℝ =
      ∑ e : {e : ι × ι // G.Adj e.1 e.2},
        ω e.val.1 e.val.2 * ⟪p e.val.1 - p e.val.2, u e.val.1 - u e.val.2⟫_ℝ :=
    Finset.sum_subtype _ (fun _ ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))) _
  simp only [asimowRothRigidityMap_apply]
  rw [← hsub, Finset.sum_filter]
  calc ∑ e : ι × ι, (if G.Adj e.1 e.2 then ω e.1 e.2 * ⟪p e.1 - p e.2, u e.1 - u e.2⟫_ℝ else 0)
      = ∑ e : ι × ι, ω e.1 e.2 * ⟪p e.1 - p e.2, u e.1 - u e.2⟫_ℝ :=
          Finset.sum_congr rfl fun e _ ↦ by
            by_cases hij : G.Adj e.1 e.2 <;> simp [hij, hω.eq_zero_of_not_adj]
    _ = ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i - u j⟫_ℝ := Fintype.sum_prod_type' fun i j ↦
          ω i j * ⟪p i - p j, u i - u j⟫_ℝ

/-- Four-way characterization of equilibrium stresses: for a stress $\omega$ on $G$ and
configuration $p \colon \iota \to V$, vector equilibrium, stress-matrix balance, vanishing on all
linear functionals $\ell \circ p$, and orthogonality to all virtual displacements $u \in V^\iota$
are equivalent. -/
theorem isEquilibriumStress_tfae [DecidableEq ι] {G : SimpleGraph ι} {ω : ι → ι → ℝ}
    (hω : IsFrameworkStress G ω) (p : ι → V) :
    List.TFAE
      [IsEquilibriumStress G p ω,
       ∀ i : ι, ∑ j : ι, stressMatrix ω i j • p j = 0,
       ∀ ℓ : V →ₗ[ℝ] ℝ, stressMatrix ω *ᵥ (ℓ ∘ p) = 0,
       ∀ u : ι → V, ∑ i : ι, ∑ j : ι, ω i j * ⟪p i - p j, u i - u j⟫_ℝ = 0] := by
  tfae_have 1 ↔ 2 := hω.isEquilibriumStress_iff_sum_stressMatrix_smul
  tfae_have 1 ↔ 3 := hω.isEquilibriumStress_iff_dual_mulVec_eq_zero
  tfae_have 1 ↔ 4 := hω.isEquilibriumStress_iff_sum_inner_sub_eq_zero
  tfae_finish
end VirtualWorkEquilibrium

section AffineEvaluationAndRank

/-- The affine evaluation $\mathbb{R}$-linear map
$A_p \colon \mathrm{Hom}_{\mathbb{R}}(V, \mathbb{R}) \times \mathbb{R} \to \mathbb{R}^\iota$
sending $(\ell, c)$ to $i \mapsto \ell(p(i)) + c$. -/
def stressAffineEvalMap {ι V : Type*} [AddCommMonoid V] [Module ℝ V] (p : ι → V) :
    ((V →ₗ[ℝ] ℝ) × ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun φ i := φ.1 (p i) + φ.2
  map_add' φ ψ := by
    ext i
    change (φ.1 + ψ.1) (p i) + (φ.2 + ψ.2) = (φ.1 (p i) + φ.2) + (ψ.1 (p i) + ψ.2)
    rw [LinearMap.add_apply]; ring
  map_smul' r φ := by
    ext i
    change (r • φ.1) (p i) + r * φ.2 = r * (φ.1 (p i) + φ.2)
    rw [LinearMap.smul_apply, smul_eq_mul]; ring

/-- Definitional unfolding of `EuclideanGeometry.stressAffineEvalMap`. -/
theorem stressAffineEvalMap_def {ι V : Type*} [AddCommMonoid V] [Module ℝ V] (p : ι → V) :
    (stressAffineEvalMap p : ((V →ₗ[ℝ] ℝ) × ℝ) → (ι → ℝ)) =
      fun φ i ↦ φ.1 (p i) + φ.2 := rfl

/-- Pointwise evaluation formula for `EuclideanGeometry.stressAffineEvalMap`. -/
@[simp, grind =] theorem stressAffineEvalMap_apply {ι V : Type*} [AddCommMonoid V] [Module ℝ V]
    (p : ι → V) (φ : (V →ₗ[ℝ] ℝ) × ℝ) (i : ι) :
    stressAffineEvalMap p φ i = φ.1 (p i) + φ.2 := rfl

/-- For any equilibrium stress $\omega$ of $(G, p)$ in a real module $V$, the image of the affine
evaluation map $A_p$ lies in $\ker(\Omega(\omega))$. -/
theorem range_stressAffineEvalMap_le_ker_stressMatrix {ι V : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module ℝ V] {G : SimpleGraph ι} {p : ι → V} {ω : ι → ι → ℝ}
    (hω : IsEquilibriumStress G p ω) :
    LinearMap.range (stressAffineEvalMap p) ≤
      LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) := by
  rintro x ⟨⟨ℓ, c⟩, rfl⟩
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  have hsplit : stressAffineEvalMap p (ℓ, c) = (ℓ ∘ p) + Function.const ι c :=
    funext fun _ ↦ rfl
  have hlin : stressMatrix ω *ᵥ (ℓ ∘ p) = 0 := by
    ext i
    have hi := congrArg ℓ (hω.sum_smul_sub_eq_zero i)
    rw [← hω.1.sum_stressMatrix_smul p i, map_sum, map_zero] at hi
    simpa [Matrix.mulVec, dotProduct, Function.comp_apply] using hi
  rw [hsplit, Matrix.mulVec_add, hlin, stressMatrix_mulVec_const, add_zero]

/-- When $\mathrm{aff}(p(\iota)) = V$, the affine evaluation map $A_p$ is injective. -/
theorem stressAffineEvalMap_injective_of_affineSpan_eq_top {ι V : Type*}
    [AddCommGroup V] [Module ℝ V] {p : ι → V} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    Function.Injective (stressAffineEvalMap p) := by
  refine (injective_iff_map_eq_zero _).mpr fun ⟨ℓ, c⟩ h0 ↦ ?_
  obtain ⟨_, ⟨i₀, rfl⟩⟩ := AffineSubspace.nonempty_of_affineSpan_eq_top ℝ V V hp
  have hspan : Submodule.span ℝ (Set.range fun i : ι ↦ p i - p i₀) = ⊤ := by
    have hd := congrArg AffineSubspace.direction hp
    rwa [direction_affineSpan, vectorSpan_range_eq_span_range_vsub_right ℝ p i₀,
      AffineSubspace.direction_top] at hd
  have hi : ∀ i : ι, ℓ (p i) + c = 0 := fun i ↦ congr_fun h0 i
  have hℓ0 : ℓ = 0 := by
    ext v
    refine Submodule.span_induction (fun u hu ↦ ?_) (by simp)
      (fun _ _ _ _ ih₁ ih₂ ↦ by simp only [map_add, ih₁, ih₂])
      (fun r _ _ ih ↦ by simp only [map_smul, ih, smul_eq_mul])
      (hspan ▸ Submodule.mem_top : v ∈ _)
    obtain ⟨i, rfl⟩ := hu
    change ℓ (p i - p i₀) = 0
    rw [map_sub]; linarith [hi i, hi i₀]
  have hc0 : c = 0 := by simpa [hℓ0] using hi i₀
  exact Prod.ext hℓ0 hc0

/-- For an affinely spanning configuration $p \colon \iota \to \mathbb{R}^d$, the image of $A_p$
has dimension $d + 1$. -/
theorem finrank_range_stressAffineEvalMap_of_affineSpan_eq_top {ι : Type*} {d : ℕ}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤) :
    Module.finrank ℝ (LinearMap.range (stressAffineEvalMap p)) = d + 1 := by
  have hdual : Module.finrank ℝ (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) = d :=
    (Subspace.dual_finrank_eq (K := ℝ) (V := EuclideanSpace ℝ (Fin d))).trans
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := d))
  rw [LinearMap.finrank_range_of_inj (stressAffineEvalMap_injective_of_affineSpan_eq_top hp),
    Module.finrank_prod, hdual, Module.finrank_self]

/-- Kernel dimension lower bound $d + 1 \le \dim_{\mathbb{R}} \ker(\Omega(\omega))$ for any
equilibrium stress of an affinely spanning finite configuration in $\mathbb{R}^d$. -/
theorem succ_le_finrank_ker_stressMatrix_of_affineSpan_eq_top {ι : Type*} [Fintype ι]
    [DecidableEq ι] {d : ℕ} {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω) :
    d + 1 ≤ Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) := by
  rw [← finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp]
  exact Submodule.finrank_mono (range_stressAffineEvalMap_le_ker_stressMatrix hω)

/-- Stress matrix rank upper bound $\mathrm{rank}(\Omega(\omega)) \le |\iota| - (d + 1)$ for any
equilibrium stress of an affinely spanning finite configuration in $\mathbb{R}^d$. -/
theorem rank_stressMatrix_le_card_sub_succ {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ}
    {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω) :
    (stressMatrix ω).rank ≤ Fintype.card ι - (d + 1) := by
  have hker := succ_le_finrank_ker_stressMatrix_of_affineSpan_eq_top hp hω
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) =
      Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  omega

/-- An equilibrium stress matrix of an affinely spanning configuration in $\mathbb{R}^d$ achieves
maximal rank $|\iota| - (d + 1)$ only when $\ker(\Omega(\omega)) = \mathrm{im}(A_p)$. -/
theorem ker_stressMatrix_eq_range_stressAffineEvalMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {d : ℕ} {G : SimpleGraph ι} {p : ι → EuclideanSpace ℝ (Fin d)}
    (hp : affineSpan ℝ (Set.range p) = ⊤) {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hrank : (stressMatrix ω).rank = Fintype.card ι - (d + 1)) :
    LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) =
      LinearMap.range (stressAffineEvalMap p) := by
  have hcard : d + 1 ≤ Fintype.card ι := card_ge_succ_of_affineSpan_eq_top hp
  have hrn : (stressMatrix ω).rank +
      Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) =
      Fintype.card ι := by
    rw [← Matrix.finrank_range_mulVecLin]
    simpa [Module.finrank_fintype_fun_eq_card] using
      LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin (stressMatrix ω))
  have hdim_ker : Module.finrank ℝ (LinearMap.ker (Matrix.mulVecLin (stressMatrix ω))) = d + 1 := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq
    (range_stressAffineEvalMap_le_ker_stressMatrix hω)
    ((finrank_range_stressAffineEvalMap_of_affineSpan_eq_top hp).trans hdim_ker.symm)).symm
end AffineEvaluationAndRank

/-! ### Rigid edge directions and Connelly's PSD stress matrix sufficiency theorem -/

section RigidEdgeDirections
variable {ι V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A framework $(G, p)$ in a real inner product space $V$ has rigid edge directions (its edge
directions do not lie on a conic at infinity) if every symmetric linear operator $S \colon V \to V$
satisfying $\langle p(i) - p(j), S(p(i) - p(j)) \rangle = 0$ on edges of $G$ satisfies
$\langle p(i) - p(j), S(p(i) - p(j)) \rangle = 0$ on all vertex pairs. -/
def HasRigidEdgeDirections (G : SimpleGraph ι) (p : ι → V) : Prop :=
  ∀ S : V →ₗ[ℝ] V, S.IsSymmetric →
    (∀ ⦃i j : ι⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0) →
      ∀ i j : ι, ⟪p i - p j, S (p i - p j)⟫_ℝ = 0

/-- Definitional unfolding of `EuclideanGeometry.HasRigidEdgeDirections`. -/
theorem hasRigidEdgeDirections_def (G : SimpleGraph ι) (p : ι → V) :
    HasRigidEdgeDirections G p =
      (∀ S : V →ₗ[ℝ] V, S.IsSymmetric →
        (∀ ⦃i j : ι⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0) →
          ∀ i j : ι, ⟪p i - p j, S (p i - p j)⟫_ℝ = 0) := rfl

/-- Unfolding characterization of `EuclideanGeometry.HasRigidEdgeDirections`. -/
@[grind =] theorem hasRigidEdgeDirections_iff {G : SimpleGraph ι} {p : ι → V} :
    HasRigidEdgeDirections G p ↔
      ∀ S : V →ₗ[ℝ] V, S.IsSymmetric →
        (∀ ⦃i j : ι⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0) →
          ∀ i j : ι, ⟪p i - p j, S (p i - p j)⟫_ℝ = 0 := Iff.rfl

/-- Every complete framework $(K_\iota, p)$ has rigid edge directions. -/
@[simp] theorem hasRigidEdgeDirections_top (p : ι → V) :
    HasRigidEdgeDirections (⊤ : SimpleGraph ι) p := fun _ _ hadj i j ↦ by
  by_cases hij : i = j
  · subst hij; simp
  · exact hadj hij

/-- Monotonicity of rigid edge directions along spanning subgraphs $G \le H$. -/
theorem HasRigidEdgeDirections.mono {G H : SimpleGraph ι} (hle : G ≤ H) {p : ι → V}
    (h : HasRigidEdgeDirections G p) : HasRigidEdgeDirections H p :=
  fun S hS hadj ↦ h S hS fun _ _ hij ↦ hadj (hle hij)

/-- Operator-vanishing criterion for rigid edge directions: if every symmetric operator $S$ whose
quadratic form vanishes on edge directions of $(G, p)$ is identically zero, then $(G, p)$ has
rigid edge directions. -/
theorem hasRigidEdgeDirections_of_eq_zero {G : SimpleGraph ι} {p : ι → V}
    (h : ∀ S : V →ₗ[ℝ] V, S.IsSymmetric →
      (∀ ⦃i j : ι⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0) → S = 0) :
    HasRigidEdgeDirections G p := fun S hS hadj i j ↦ by rw [h S hS hadj]; simp
end RigidEdgeDirections

section ConnellyTheorem

private lemma exists_orthonormal_ker_decomp {ι W : Type*} [Fintype ι]
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (q : ι → W)
    (hq : ∑ i : ι, ⟪q i, ∑ j : ι, A i j • q j⟫_ℝ = 0) :
    ∃ (m : ℕ) (e : Fin m → W) (y : Fin m → ι → ℝ),
      (∀ r : Fin m, A *ᵥ y r = 0) ∧ ∀ i : ι, q i = ∑ r : Fin m, y r i • e r := by
  let W₀ : Submodule ℝ W := Submodule.span ℝ (Set.range q)
  have _ : FiniteDimensional ℝ W₀ := FiniteDimensional.span_of_finite ℝ (Set.finite_range q)
  let m : ℕ := Module.finrank ℝ W₀
  let b : OrthonormalBasis (Fin m) ℝ W₀ := stdOrthonormalBasis ℝ W₀
  let q₀ : ι → W₀ := fun i ↦ ⟨q i, Submodule.subset_span (Set.mem_range_self i)⟩
  let y : Fin m → ι → ℝ := fun r i ↦ (b.repr (q₀ i)).ofLp r
  have hqi : ∀ i : ι, q i = ∑ r : Fin m, y r i • (b r : W) := fun i ↦ by
    simpa [q₀, y, Submodule.coe_sum, Submodule.coe_smul] using
      congrArg Subtype.val (b.sum_repr (q₀ i)).symm
  have hinner : ∑ i : ι, ⟪q i, ∑ j : ι, A i j • q j⟫_ℝ =
      ∑ r : Fin m, y r ⬝ᵥ (A *ᵥ y r) := by
    have hq₀ : ∑ i : ι, ⟪q i, ∑ j : ι, A i j • q j⟫_ℝ =
        ∑ i : ι, ∑ j : ι, A i j * ⟪q₀ i, q₀ j⟫_ℝ :=
      Finset.sum_congr rfl fun i _ ↦ by
        rw [inner_sum]; exact Finset.sum_congr rfl fun _ _ ↦ real_inner_smul_right _ _ _
    have hparseval : ∀ i j : ι, ⟪q₀ i, q₀ j⟫_ℝ = ∑ r : Fin m, y r i * y r j := fun i j ↦ by
      rw [← b.repr.inner_map_map (q₀ i) (q₀ j), PiLp.inner_apply]
      exact Finset.sum_congr rfl fun r _ ↦ by
        simp only [y, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [hq₀]
    simp_rw [hparseval, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ j : ι, ∑ i : ι, ∑ r : Fin m, A i j * (y r i * y r j)
        = ∑ i : ι, ∑ r : Fin m, ∑ j : ι, A i j * (y r i * y r j) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ r : Fin m, ∑ i : ι, ∑ j : ι, A i j * (y r i * y r j) := Finset.sum_comm
      _ = ∑ r : Fin m, y r ⬝ᵥ (A *ᵥ y r) := Finset.sum_congr rfl fun r _ ↦ by
            simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hnonneg : ∀ r ∈ Finset.univ, 0 ≤ y r ⬝ᵥ (A *ᵥ y r) := fun r _ ↦ by
    simpa using hA.dotProduct_mulVec_nonneg (y r)
  have hall_zero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp (hinner.symm.trans hq)
  exact ⟨m, fun r ↦ (b r : W), y, fun r ↦
    hA.dotProduct_mulVec_zero_iff.mp (by simpa using hall_zero r (Finset.mem_univ r)), hqi⟩

private lemma exists_symmetric_pullback_diff {d : ℕ} {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] W) :
    ∃ S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d),
      S.IsSymmetric ∧ ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪x, S y⟫_ℝ = ⟪M x, M y⟫_ℝ - ⟪x, y⟫_ℝ := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  let S : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
    { toFun := fun y ↦ ∑ r : Fin d, (⟪M (b r), M y⟫_ℝ - ⟪b r, y⟫_ℝ) • b r
      map_add' := fun y₁ y₂ ↦ by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [← add_smul]; congr 1; simp only [map_add, inner_add_right]; ring
      map_smul' := fun c y ↦ by
        simp only [map_smul, real_inner_smul_right, RingHom.id_apply, ← mul_sub, mul_smul,
          Finset.smul_sum] }
  have hxy : ∀ x y : EuclideanSpace ℝ (Fin d), ⟪x, S y⟫_ℝ = ⟪M x, M y⟫_ℝ - ⟪x, y⟫_ℝ := fun x y ↦ by
    have hx : x = ∑ r : Fin d, (b.repr x).ofLp r • b r := (b.sum_repr x).symm
    have hMx : M x = ∑ r : Fin d, (b.repr x).ofLp r • M (b r) := by
      conv_lhs => rw [hx]
      rw [map_sum]; exact Finset.sum_congr rfl fun r _ ↦ map_smul M _ _
    have hlhs : ⟪x, S y⟫_ℝ = ∑ r : Fin d, (b.repr x).ofLp r * (⟪M (b r), M y⟫_ℝ - ⟪b r, y⟫_ℝ) := by
      dsimp only [S, LinearMap.coe_mk, AddHom.coe_mk]
      rw [inner_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [real_inner_smul_right, b.repr_apply_apply, real_inner_comm (b r) x, mul_comm]
    rw [hlhs]
    conv_rhs => rw [hMx]
    conv_rhs => enter [2]; rw [hx]
    simp only [sum_inner, real_inner_smul_left, ← Finset.sum_sub_distrib, mul_sub]
  refine ⟨S, fun x y ↦ ?_, hxy⟩
  rw [real_inner_comm y (S x), hxy y x, hxy x y, real_inner_comm (M x) (M y), real_inner_comm x y]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Connelly's affine realization theorem: if an affinely spanning finite configuration
$p \colon \iota \to \mathbb{R}^d$ admits an equilibrium stress $\omega$ whose stress matrix
$\Omega(\omega)$ is positive semidefinite of maximal rank $|\iota| - (d + 1)$, then every
$G$-equivalent configuration $q \colon \iota \to W$ in any real inner product space $W$ is an
affine image $q(i) = M(p(i)) + t$ of $p$. -/
theorem exists_affine_eq_of_posSemidef_stressMatrix {W : Type*}
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : ℕ} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤)
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank = Fintype.card ι - (d + 1))
    {q : ι → W} (hpq : AreFrameworkEquivalent G p q) :
    ∃ (M : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] W) (t : W), ∀ i : ι, q i = M (p i) + t := by
  have hker_eq := ker_stressMatrix_eq_range_stressAffineEvalMap hp hω hrank
  have henergy_p : ∑ i : ι, ⟪p i, ∑ j : ι, stressMatrix ω i j • p j⟫_ℝ = 0 := by
    simp [hω.1.isEquilibriumStress_iff_sum_stressMatrix_smul.mp hω]
  have hsum_eq : ∑ i : ι, ∑ j : ι, ω i j * ‖q i - q j‖ ^ 2 =
      ∑ i : ι, ∑ j : ι, ω i j * ‖p i - p j‖ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
      by_cases hij : G.Adj i j
      · rw [hpq hij]
      · rw [hω.1.eq_zero_of_not_adj hij, zero_mul, zero_mul]
  have henergy_q : ∑ i : ι, ⟪q i, ∑ j : ι, stressMatrix ω i j • q j⟫_ℝ = 0 := by
    rw [hω.1.sum_inner_stressMatrix_smul q, hsum_eq, ← hω.1.sum_inner_stressMatrix_smul p,
      henergy_p]
  obtain ⟨m, e, y, hy_ker, hq_sum⟩ := exists_orthonormal_ker_decomp hpsd q henergy_q
  have hy_aff : ∀ r : Fin m, ∃ φ : (EuclideanSpace ℝ (Fin d) →ₗ[ℝ] ℝ) × ℝ,
      stressAffineEvalMap p φ = y r := fun r ↦ by
    have hmem : y r ∈ LinearMap.ker (Matrix.mulVecLin (stressMatrix ω)) := hy_ker r
    rwa [hker_eq] at hmem
  choose φ hφ using hy_aff
  refine ⟨∑ r : Fin m, LinearMap.smulRight (φ r).1 (e r), ∑ r : Fin m, (φ r).2 • e r, fun i ↦ ?_⟩
  rw [hq_sum i, LinearMap.sum_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hr_i := congr_fun (hφ r) i
  rw [stressAffineEvalMap_apply] at hr_i
  rw [LinearMap.smulRight_apply, ← add_smul, hr_i]

/-- Connelly's universal global rigidity theorem: if an affinely spanning finite configuration
$p \colon \iota \to \mathbb{R}^d$ has rigid edge directions and admits an equilibrium stress
$\omega$ whose stress matrix $\Omega(\omega)$ is positive semidefinite of maximal rank
$|\iota| - (d + 1)$, then $(G, p)$ is globally rigid in every real inner product space $W$. -/
theorem isGloballyRigidIn_of_posSemidef_stressMatrix (W : Type*)
    [NormedAddCommGroup W] [InnerProductSpace ℝ W] {d : ℕ} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤)
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank = Fintype.card ι - (d + 1))
    (hdir : HasRigidEdgeDirections G p) :
    IsGloballyRigidIn W G p := by
  intro q hpq
  obtain ⟨M, t, hqM⟩ := exists_affine_eq_of_posSemidef_stressMatrix hp hω hpsd hrank hpq
  obtain ⟨S, hS_symm, hS_eq⟩ := exists_symmetric_pullback_diff M
  have hdiff : ∀ i j : ι, ⟪p i - p j, S (p i - p j)⟫_ℝ =
      ‖q i - q j‖ ^ 2 - ‖p i - p j‖ ^ 2 := fun i j ↦ by
    have hqsub : q i - q j = M (p i - p j) := by
      rw [hqM i, hqM j, add_sub_add_right_eq_sub, ← map_sub]
    rw [hS_eq, ← hqsub, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  have hadj : ∀ ⦃i j : ι⦄, G.Adj i j → ⟪p i - p j, S (p i - p j)⟫_ℝ = 0 := fun i j hij ↦ by
    rw [hdiff i j, hpq hij, sub_self]
  have hall := hdir S hS_symm hadj
  exact areFrameworkCongruent_iff_norm_sub_sq_eq.mpr fun i j ↦ by linarith [hall i j, hdiff i j]

/-- Connelly's global rigidity theorem in $\mathbb{R}^d$: specialization of
`isGloballyRigidIn_of_posSemidef_stressMatrix` to $W = \mathbb{R}^d$. -/
theorem isGloballyRigid_of_posSemidef_stressMatrix {d : ℕ} {G : SimpleGraph ι}
    {p : ι → EuclideanSpace ℝ (Fin d)} (hp : affineSpan ℝ (Set.range p) = ⊤)
    {ω : ι → ι → ℝ} (hω : IsEquilibriumStress G p ω)
    (hpsd : (stressMatrix ω).PosSemidef)
    (hrank : (stressMatrix ω).rank = Fintype.card ι - (d + 1))
    (hdir : HasRigidEdgeDirections G p) :
    IsGloballyRigid G p :=
  isGloballyRigidIn_of_posSemidef_stressMatrix (EuclideanSpace ℝ (Fin d)) hp hω hpsd hrank hdir
end ConnellyTheorem

/-! ### Cauchy--Connelly planar $K_4$ stress certificate and non-vacuity witnesses -/

section PlanarWitnesses

/-- The Cauchy--Connelly stress $\omega \colon \mathrm{Fin}\,4 \to \mathrm{Fin}\,4 \to \mathbb{R}$
on the planar unit square $K_4$, assigning $+1$ to the four perimeter edges of $C_4$, $-1$ to the
two diagonals $\{0, 2\}$ and $\{1, 3\}$, and $0$ along the diagonal $i = j$. -/
def unitSquareCauchyStress : Fin 4 → Fin 4 → ℝ :=
  fun i j ↦
    if i = j then 0
    else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
    else 1

/-- Definitional unfolding of `EuclideanGeometry.unitSquareCauchyStress`. -/
theorem unitSquareCauchyStress_def (i j : Fin 4) :
    unitSquareCauchyStress i j =
      if i = j then 0
      else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1
      else 1 := rfl

/-- Diagonal entries of `EuclideanGeometry.unitSquareCauchyStress` vanish. -/
@[simp] theorem unitSquareCauchyStress_diag (i : Fin 4) :
    unitSquareCauchyStress i i = 0 := by simp [unitSquareCauchyStress]

/-- `unitSquareCauchyStress` is a symmetric stress on $K_4$. -/
theorem isFrameworkStress_unitSquareCauchyStress :
    IsFrameworkStress (⊤ : SimpleGraph (Fin 4)) unitSquareCauchyStress := by
  refine ⟨fun i j ↦ ?_, fun i j hij ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [unitSquareCauchyStress]
  · by_cases h : i = j
    · subst h; simp
    · exact (hij h).elim

/-- On the planar unit square $p = ((0, 0), (1, 0), (1, 1), (0, 1))$, `unitSquareCauchyStress` is
an equilibrium stress of $(K_4, p)$. -/
theorem isEquilibriumStress_unitSquareCauchyStress :
    IsEquilibriumStress (⊤ : SimpleGraph (Fin 4)) unitSquareConfig unitSquareCauchyStress := by
  refine ⟨isFrameworkStress_unitSquareCauchyStress, fun i ↦ ?_⟩
  ext r
  fin_cases i <;> fin_cases r <;>
    simp [unitSquareCauchyStress, Fin.sum_univ_four, unitSquareConfig_zero, unitSquareConfig_one,
      unitSquareConfig_two, unitSquareConfig_three]

/-- Rank-one outer-product factorization $\Omega(\omega) = v v^\top$ with
$v = (1, -1, 1, -1)^\top$ for the Cauchy--Connelly stress on the unit square. -/
theorem stressMatrix_unitSquareCauchyStress_eq_vecMulVec :
    stressMatrix unitSquareCauchyStress = Matrix.vecMulVec ![1, -1, 1, -1] ![1, -1, 1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [stressMatrix, unitSquareCauchyStress, Matrix.vecMulVec_apply, Fin.sum_univ_four]

/-- The stress matrix of `unitSquareCauchyStress` is positive semidefinite. -/
theorem posSemidef_stressMatrix_unitSquareCauchyStress :
    (stressMatrix unitSquareCauchyStress).PosSemidef := by
  rw [stressMatrix_unitSquareCauchyStress_eq_vecMulVec]
  simpa using Matrix.posSemidef_vecMulVec_self_star (![1, -1, 1, -1] : Fin 4 → ℝ)

/-- The stress matrix of `unitSquareCauchyStress` achieves maximal rank $4 - (2 + 1) = 1$. -/
theorem rank_stressMatrix_unitSquareCauchyStress :
    (stressMatrix unitSquareCauchyStress).rank = 1 := by
  have hle : (stressMatrix unitSquareCauchyStress).rank ≤ 1 := by
    rw [stressMatrix_unitSquareCauchyStress_eq_vecMulVec]
    exact Matrix.rank_vecMulVec_le _ _
  have hpos : 0 < (stressMatrix unitSquareCauchyStress).rank := by
    by_contra h0
    have hr0 : LinearMap.range (stressMatrix unitSquareCauchyStress).mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp
        ((Matrix.finrank_range_mulVecLin _).trans (Nat.eq_zero_of_not_pos h0))
    have hmem : (stressMatrix unitSquareCauchyStress).mulVecLin ![1, 0, 0, 0] ∈
        (⊥ : Submodule ℝ (Fin 4 → ℝ)) := hr0 ▸ LinearMap.mem_range_self _ _
    have hval := congr_fun (Submodule.mem_bot ℝ |>.mp hmem) 0
    rw [Matrix.mulVecLin_apply, stressMatrix_unitSquareCauchyStress_eq_vecMulVec] at hval
    simp [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Fin.sum_univ_four] at hval
  omega

/-- Reversing the sign of `unitSquareCauchyStress` destroys positive semidefiniteness of its stress
matrix ($\Omega(-\omega)_{0, 0} = -1 < 0$). -/
theorem not_posSemidef_stressMatrix_neg_unitSquareCauchyStress :
    ¬ (stressMatrix (-unitSquareCauchyStress)).PosSemidef := by
  intro hpsd
  have h00 : 0 ≤ stressMatrix (-unitSquareCauchyStress) 0 0 := hpsd.diag_nonneg
  rw [stressMatrix_neg, Matrix.neg_apply, stressMatrix_unitSquareCauchyStress_eq_vecMulVec] at h00
  simp only [Matrix.vecMulVec_apply, Matrix.cons_val_zero] at h00
  norm_num at h00

/-- `unitSquareCauchyStress` is not supported on $C_4$, since it assigns $-1 \ne 0$ to the
non-adjacent diagonal pair $\{0, 2\}$. -/
theorem not_isFrameworkStress_cycleGraph_unitSquareCauchyStress :
    ¬ IsFrameworkStress (SimpleGraph.cycleGraph 4) unitSquareCauchyStress := by
  intro h
  have hnotadj : ¬ (SimpleGraph.cycleGraph 4).Adj 0 2 := by decide
  have h02 := h.eq_zero_of_not_adj hnotadj
  simp [unitSquareCauchyStress] at h02

/-- `unitSquareCauchyStress` is not supported on $C_4$ (hence not an equilibrium stress of
$(C_4, p)$), since it assigns $-1 \ne 0$ to the diagonal $\{0, 2\}$. -/
theorem not_isEquilibriumStress_cycleGraph_unitSquareCauchyStress :
    ¬ IsEquilibriumStress (SimpleGraph.cycleGraph 4) unitSquareConfig unitSquareCauchyStress :=
  fun h ↦ not_isFrameworkStress_cycleGraph_unitSquareCauchyStress h.1

/-- On the planar unit square, the $4$-cycle $(C_4, p)$ fails `HasRigidEdgeDirections` because
horizontal and vertical edge directions lie on the degenerate conic $x_0 x_1 = 0$. -/
theorem not_hasRigidEdgeDirections_cycleGraph_four_unitSquareConfig :
    ¬ HasRigidEdgeDirections (SimpleGraph.cycleGraph 4) unitSquareConfig := by
  intro hrig
  let S : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x ↦ !₂[x 1, x 0]
      map_add' := fun x y ↦ by ext r; fin_cases r <;> simp
      map_smul' := fun c x ↦ by ext r; fin_cases r <;> simp }
  have hS_symm : S.IsSymmetric := fun x y ↦ by
    simp only [S, LinearMap.coe_mk, AddHom.coe_mk, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hadj : ∀ ⦃i j : Fin 4⦄, (SimpleGraph.cycleGraph 4).Adj i j →
      ⟪unitSquareConfig i - unitSquareConfig j,
        S (unitSquareConfig i - unitSquareConfig j)⟫_ℝ = 0 := by
    intro i j hij; rw [SimpleGraph.cycleGraph_adj'] at hij
    fin_cases i <;> fin_cases j <;> (try (exfalso; revert hij; decide)) <;>
      simp [S, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, unitSquareConfig_zero,
        unitSquareConfig_one, unitSquareConfig_two, unitSquareConfig_three,
        PiLp.inner_apply, Fin.sum_univ_two]
  have h02 := hrig S hS_symm hadj 0 2
  simp [S, unitSquareConfig_zero, unitSquareConfig_two, PiLp.inner_apply, Fin.sum_univ_two] at h02

/-- Combined non-vacuity and separation witness for equilibrium stresses, positive-semidefinite
stress matrices, and rigid edge directions on the planar unit square in $\mathbb{R}^2$. -/
theorem exists_unitSquare_equilibriumStress_witness :
    ∃ (p : Fin 4 → EuclideanSpace ℝ (Fin 2)) (ω : Fin 4 → Fin 4 → ℝ),
      affineSpan ℝ (Set.range p) = ⊤ ∧
      ω ≠ 0 ∧
      IsEquilibriumStress (⊤ : SimpleGraph (Fin 4)) p ω ∧
      (stressMatrix ω).PosSemidef ∧
      (stressMatrix ω).rank = Fintype.card (Fin 4) - (2 + 1) ∧
      ¬ (stressMatrix (-ω)).PosSemidef ∧
      HasRigidEdgeDirections (⊤ : SimpleGraph (Fin 4)) p ∧
      ¬ HasRigidEdgeDirections (SimpleGraph.cycleGraph 4) p ∧
      ¬ IsEquilibriumStress (SimpleGraph.cycleGraph 4) p ω := by
  refine ⟨unitSquareConfig, unitSquareCauchyStress, affineSpan_range_unitSquareConfig, ?_,
    isEquilibriumStress_unitSquareCauchyStress, posSemidef_stressMatrix_unitSquareCauchyStress,
    by simpa using rank_stressMatrix_unitSquareCauchyStress,
    not_posSemidef_stressMatrix_neg_unitSquareCauchyStress,
    hasRigidEdgeDirections_top unitSquareConfig,
    not_hasRigidEdgeDirections_cycleGraph_four_unitSquareConfig,
    not_isEquilibriumStress_cycleGraph_unitSquareCauchyStress⟩
  intro h0
  have h01 := congr_fun (congr_fun h0 0) 1
  simp [unitSquareCauchyStress] at h01
end PlanarWitnesses

end EuclideanGeometry
