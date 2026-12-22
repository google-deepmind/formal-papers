module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Geometry.Manifold.Diffeomorph
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.Topology.Algebra.Group.Matrix
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Manifold.Instances.Projectivization
public import TauCeti.Geometry.Manifold.Projectivization.Map
public import TauCeti.Geometry.Manifold.PullbackGroupoid

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Analytic Manifold Structure on the Projective General Linear Group

This module constructs the canonical real and complex analytic manifold structure on the
projective general linear group $\mathrm{PGL}_{n+1}(\mathbb{K}) = \mathrm{GL}_{n+1}(\mathbb{K})
/ Z(\mathrm{GL}_{n+1}(\mathbb{K}))$ for an `RCLike` field $\mathbb{K}$ (`ℝ` or `ℂ`) and any
$n \in \mathbb{N}$, via its canonical open topological embedding into projective space
$\mathbb{P}(\mathbb{K}^{n^2 + 2n + 1})$.

Matrix-valued smoothness statements use the $L^\infty$ operator norm on matrices; enable
`open scoped Matrix.Norms.Operator` and `attribute [local instance] Matrix.linftyOpTopologicalSpace`
when applying `contMDiff_mk`. The topology, Hausdorff, charted-space, and manifold instances on
`PGL(Fin (n + 1), 𝕜)` are registered as `scoped instance`s in `Matrix.ProjGenLinGroup`; enable
them via `open scoped Matrix.ProjGenLinGroup`.

## Main declarations

* `Matrix.ProjGenLinGroup.blockMat`, `Matrix.ProjGenLinGroup.blockMat_mul`,
  `Matrix.ProjGenLinGroup.det_blockMat_one`, `Matrix.ProjGenLinGroup.blockMat_mulVec`:
  $(1 + n) \times (1 + n)$ block matrix construction, multiplication, Schur-complement determinant,
  and matrix-vector action.
* `Matrix.ProjGenLinGroup.blockRestEquiv`, `Matrix.ProjGenLinGroup.matFlattenEquiv`:
  linear equivalences flattening $(n + 1) \times (n + 1)$ matrices onto $\mathbb{K}^{n^2+2n+1}$
  with coordinate $0$ equal to the $(0, 0)$ entry.
* `Matrix.ProjGenLinGroup.instTopologicalSpaceManifold`,
  `Matrix.ProjGenLinGroup.isOpenQuotientMap_mk`,
  `Matrix.ProjGenLinGroup.toProjectivization`,
  `Matrix.ProjGenLinGroup.range_toProjectivization`,
  `Matrix.ProjGenLinGroup.isOpen_range_toProjectivization`,
  `Matrix.ProjGenLinGroup.isOpenEmbedding_toProjectivization`,
  `Matrix.ProjGenLinGroup.instT2SpaceOfRCLike`:
  quotient topology, open embedding into projective space, and Hausdorff separation.
* `Matrix.ProjGenLinGroup.instChartedSpace`, `Matrix.ProjGenLinGroup.instIsManifold`,
  `Matrix.ProjGenLinGroup.toProjectivizationDiffeomorph`,
  `Matrix.ProjGenLinGroup.contMDiff_toProjectivization`,
  `Matrix.ProjGenLinGroup.contMDiffAt_iff_comp_toProjectivization`,
  `Matrix.ProjGenLinGroup.contMDiff_iff_comp_toProjectivization`,
  `Matrix.ProjGenLinGroup.contDiff_blockRestEquiv`,
  `Matrix.ProjGenLinGroup.contDiff_blockRestEquiv_symm`,
  `Matrix.ProjGenLinGroup.contMDiff_mk`:
  canonical $C^r$ (including analytic $r = \omega$) manifold structure on
  `PGL(Fin (n + 1), 𝕜)`.

## References

* Florent Balacheff, Gil Solanes, Kroum Tzanev, *Projective transformations of convex bodies and
  volume product*, arXiv:2303.17794 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix MatrixGroups

namespace Matrix.ProjGenLinGroup

/-! ### 1. Block matrices and matrix-flattening equivalences -/

section BlockMatrix

variable {n : ℕ} {R : Type*}

/-- Construct an `(n + 1) × (n + 1)` block matrix with top-left scalar `a`, bottom-right `n × n`
block `M`, bottom-left column `x`, and top-right row `ξ`. -/
def blockMat (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j ↦ Fin.cases (Fin.cases a ξ j) (fun i' ↦ Fin.cases (x i') (M i') j) i

/-- Unfolding formula for `blockMat`. -/
theorem blockMat_def (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    blockMat a M x ξ =
      Matrix.of fun i j ↦ Fin.cases (Fin.cases a ξ j) (fun i' ↦ Fin.cases (x i') (M i') j) i := by
  rfl

@[simp, grind =]
theorem blockMat_zero_zero (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    blockMat a M x ξ 0 0 = a := by rfl

@[simp, grind =]
theorem blockMat_zero_succ (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) (j : Fin n) :
    blockMat a M x ξ 0 j.succ = ξ j := by rfl

@[simp, grind =]
theorem blockMat_succ_zero (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) (i : Fin n) :
    blockMat a M x ξ i.succ 0 = x i := by rfl

@[simp, grind =]
theorem blockMat_succ_succ (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R)
    (i j : Fin n) :
    blockMat a M x ξ i.succ j.succ = M i j := by rfl

/-- Every `(n + 1) × (n + 1)` matrix decomposes uniquely into its four blocks via `blockMat`. -/
theorem eq_blockMat (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    A = blockMat (A 0 0) (Matrix.of fun i j ↦ A i.succ j.succ)
      (fun i ↦ A i.succ 0) (fun j ↦ A 0 j.succ) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

/-- Equality of block matrices is equivalent to equality of all four blocks. -/
theorem blockMat_eq_iff {a a' : R} {M M' : Matrix (Fin n) (Fin n) R} {x x' ξ ξ' : Fin n → R} :
    blockMat a M x ξ = blockMat a' M' x' ξ' ↔ a = a' ∧ M = M' ∧ x = x' ∧ ξ = ξ' := by
  refine ⟨fun h ↦ ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simpa using congrFun (congrFun h 0) 0
  · ext i j; simpa using congrFun (congrFun h i.succ) j.succ
  · ext i; simpa using congrFun (congrFun h i.succ) 0
  · ext j; simpa using congrFun (congrFun h 0) j.succ
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

@[simp, grind =]
theorem blockMat_zero [Zero R] :
    blockMat (0 : R) (0 : Matrix (Fin n) (Fin n) R) 0 0 = 0 := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

@[simp, grind =]
theorem blockMat_add [Add R] (a b : R) (M N : Matrix (Fin n) (Fin n) R) (x y ξ η : Fin n → R) :
    blockMat a M x ξ + blockMat b N y η = blockMat (a + b) (M + N) (x + y) (ξ + η) := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

@[simp, grind =]
theorem blockMat_smul {S : Type*} [SMul S R] (c : S) (a : R)
    (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    c • blockMat a M x ξ = blockMat (c • a) (c • M) (c • x) (c • ξ) := by
  ext i j; refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp

@[simp, grind =]
theorem blockMat_one_one_zero_zero [Zero R] [One R] :
    blockMat (1 : R) (1 : Matrix (Fin n) (Fin n) R) 0 0 = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Ne.symm (Fin.succ_ne_zero j')]
  · simp [Fin.succ_ne_zero]
  · simp [Matrix.one_apply, Fin.succ_inj]

/-- Block multiplication formula for `(1 + n) × (1 + n)` block matrices. -/
theorem blockMat_mul [CommSemiring R] (a b : R) (M N : Matrix (Fin n) (Fin n) R)
    (x ξ y η : Fin n → R) :
    blockMat a M x ξ * blockMat b N y η =
      blockMat (a * b + dotProduct ξ y) (Matrix.vecMulVec x η + M * N)
        (b • x + M *ᵥ y) (a • η + ξ ᵥ* N) := by
  ext i j
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMul, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mulVec, dotProduct, mul_comm]
  · simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.vecMulVec_apply]

/-- Action of a block matrix on a vector `Fin.cons b y` by matrix-vector multiplication. -/
theorem blockMat_mulVec [CommSemiring R] (a : R) (M : Matrix (Fin n) (Fin n) R)
    (x ξ : Fin n → R) (b : R) (y : Fin n → R) :
    blockMat a M x ξ *ᵥ Fin.cons b y =
      Fin.cons (a * b + dotProduct ξ y) (b • x + M *ᵥ y) := by
  ext i
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, mul_comm]

/-- Multiplying a matrix on the left by a rank-one outer product `vecMulVec y η` gives
`vecMulVec (N *ᵥ y) η`. -/
theorem mul_vecMulVec [CommSemiring R] (N : Matrix (Fin n) (Fin n) R) (y η : Fin n → R) :
    N * Matrix.vecMulVec y η = Matrix.vecMulVec (N *ᵥ y) η := by
  ext i j
  simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Finset.sum_mul, mul_assoc]

/-- Schur-complement determinant formula for a block matrix with top-left entry `1`:
`det (blockMat 1 M x ξ) = det (M - vecMulVec x ξ)`. -/
theorem det_blockMat_one [CommRing R] (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    (blockMat 1 M x ξ).det = (M - Matrix.vecMulVec x ξ).det := by
  let e : Unit ⊕ Fin n ≃ Fin (n + 1) :=
    { toFun := Sum.elim (fun _ ↦ 0) Fin.succ
      invFun := Fin.cases (Sum.inl ()) Sum.inr
      left_inv := fun u ↦ by cases u <;> rfl
      right_inv := fun i ↦ Fin.cases rfl (fun _ ↦ rfl) i }
  have hsub : (blockMat 1 M x ξ).submatrix e e =
      Matrix.fromBlocks (1 : Matrix Unit Unit R) (Matrix.of fun _ j ↦ ξ j)
        (Matrix.of fun i _ ↦ x i) M := by
    ext i j; cases i <;> cases j <;> simp [e]
  have hprod : (Matrix.of fun (i : Fin n) (_ : Unit) ↦ x i) *
      (Matrix.of fun (_ : Unit) (j : Fin n) ↦ ξ j) = Matrix.vecMulVec x ξ := by
    ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
  rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_fromBlocks_one₁₁, hprod]

end BlockMatrix

section Flattening

private def restIndexEquiv (n : ℕ) : (Fin n × Fin n) ⊕ (Fin n ⊕ Fin n) ≃ Fin (n * n + 2 * n) :=
  ((finProdFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv).trans (finCongr (by omega))

/-- Linear equivalence flattening the non-`(0, 0)` blocks `(M, x, ξ)` of an `(n + 1) × (n + 1)`
matrix into a coordinate vector of length `n * n + 2 * n`. -/
def blockRestEquiv (n : ℕ) (R : Type*) [CommSemiring R] :
    (Matrix (Fin n) (Fin n) R × (Fin n → R) × (Fin n → R)) ≃ₗ[R]
      (Fin (n * n + 2 * n) → R) where
  toFun p k :=
    match (restIndexEquiv n).symm k with
    | Sum.inl ij => p.1 ij.1 ij.2
    | Sum.inr (Sum.inl i) => p.2.1 i
    | Sum.inr (Sum.inr j) => p.2.2 j
  invFun v :=
    (Matrix.of fun i j ↦ v (restIndexEquiv n (Sum.inl (i, j))),
      fun i ↦ v (restIndexEquiv n (Sum.inr (Sum.inl i))),
      fun j ↦ v (restIndexEquiv n (Sum.inr (Sum.inr j))))
  map_add' p q := by
    ext k; simp only [Pi.add_apply]
    cases (restIndexEquiv n).symm k with
    | inl ij => rfl
    | inr s => cases s <;> rfl
  map_smul' c p := by
    ext k; simp only [RingHom.id_apply, Pi.smul_apply]
    cases (restIndexEquiv n).symm k with
    | inl ij => rfl
    | inr s => cases s <;> rfl
  left_inv p := by
    rcases p with ⟨M, x, ξ⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp
  right_inv v := by
    ext k; dsimp only
    cases h : (restIndexEquiv n).symm k with
    | inl ij =>
      have hk : restIndexEquiv n (Sum.inl ij) = k := by
        simpa [h] using (restIndexEquiv n).apply_symm_apply k
      simp [hk]
    | inr s =>
      cases s with
      | inl i =>
        have hk : restIndexEquiv n (Sum.inr (Sum.inl i)) = k := by
          simpa [h] using (restIndexEquiv n).apply_symm_apply k
        simp [hk]
      | inr j =>
        have hk : restIndexEquiv n (Sum.inr (Sum.inr j)) = k := by
          simpa [h] using (restIndexEquiv n).apply_symm_apply k
        simp [hk]

/-- Linear equivalence flattening `(n + 1) × (n + 1)` matrices onto `Fin (n * n + 2 * n + 1) → R`
so that coordinate `0` is the `(0, 0)` entry and the remaining coordinates are given by
`blockRestEquiv`. -/
def matFlattenEquiv (n : ℕ) (R : Type*) [CommSemiring R] :
    Matrix (Fin (n + 1)) (Fin (n + 1)) R ≃ₗ[R] (Fin (n * n + 2 * n + 1) → R) where
  toFun A :=
    Fin.cons (A 0 0) (blockRestEquiv n R
      (Matrix.of fun i j ↦ A i.succ j.succ, fun i ↦ A i.succ 0, fun j ↦ A 0 j.succ))
  invFun v :=
    let r := (blockRestEquiv n R).symm (Fin.tail v)
    blockMat (v 0) r.1 r.2.1 r.2.2
  map_add' A B := by
    ext k
    refine Fin.cases (by simp) (fun k' ↦ ?_) k
    simp only [Fin.cons_succ, Pi.add_apply]
    have h : (Matrix.of fun (i j : Fin n) ↦ (A + B) i.succ j.succ,
        fun (i : Fin n) ↦ (A + B) i.succ 0, fun (j : Fin n) ↦ (A + B) 0 j.succ) =
        (Matrix.of fun (i j : Fin n) ↦ A i.succ j.succ,
          fun (i : Fin n) ↦ A i.succ 0, fun (j : Fin n) ↦ A 0 j.succ) +
        (Matrix.of fun (i j : Fin n) ↦ B i.succ j.succ,
          fun (i : Fin n) ↦ B i.succ 0, fun (j : Fin n) ↦ B 0 j.succ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp
    rw [h, map_add, Pi.add_apply]
  map_smul' c A := by
    ext k
    refine Fin.cases (by simp) (fun k' ↦ ?_) k
    simp only [Fin.cons_succ, RingHom.id_apply, Pi.smul_apply]
    have h : (Matrix.of fun (i j : Fin n) ↦ (c • A) i.succ j.succ,
        fun (i : Fin n) ↦ (c • A) i.succ 0, fun (j : Fin n) ↦ (c • A) 0 j.succ) =
        c • (Matrix.of fun (i j : Fin n) ↦ A i.succ j.succ,
          fun (i : Fin n) ↦ A i.succ 0, fun (j : Fin n) ↦ A 0 j.succ) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp
    rw [h, map_smul, Pi.smul_apply]
  left_inv A := by
    dsimp only
    rw [Fin.cons_zero, Fin.tail_cons, LinearEquiv.symm_apply_apply]
    exact (eq_blockMat A).symm
  right_inv v := by
    ext k
    refine Fin.cases (by simp) (fun k' ↦ ?_) k
    simp only [Fin.cons_succ]
    have htri : (Matrix.of fun (i j : Fin n) ↦
          (blockMat (v 0) ((blockRestEquiv n R).symm (Fin.tail v)).1
            ((blockRestEquiv n R).symm (Fin.tail v)).2.1
            ((blockRestEquiv n R).symm (Fin.tail v)).2.2) i.succ j.succ,
        fun (i : Fin n) ↦ (blockMat (v 0) ((blockRestEquiv n R).symm (Fin.tail v)).1
            ((blockRestEquiv n R).symm (Fin.tail v)).2.1
            ((blockRestEquiv n R).symm (Fin.tail v)).2.2) i.succ 0,
        fun (j : Fin n) ↦ (blockMat (v 0) ((blockRestEquiv n R).symm (Fin.tail v)).1
            ((blockRestEquiv n R).symm (Fin.tail v)).2.1
            ((blockRestEquiv n R).symm (Fin.tail v)).2.2) 0 j.succ) =
        (blockRestEquiv n R).symm (Fin.tail v) := by
      refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> ext <;> simp
    rw [htri, LinearEquiv.apply_symm_apply]
    rfl

@[simp, grind =]
theorem matFlattenEquiv_apply_zero {n : ℕ} {R : Type*} [CommSemiring R]
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
    matFlattenEquiv n R A 0 = A 0 0 := by rfl

/-- Applying `matFlattenEquiv` to a block matrix prepends the top-left scalar to the flattened
remaining blocks. -/
@[simp, grind =]
theorem matFlattenEquiv_blockMat {n : ℕ} {R : Type*} [CommSemiring R]
    (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) :
    matFlattenEquiv n R (blockMat a M x ξ) = Fin.cons a (blockRestEquiv n R (M, x, ξ)) := by rfl

@[simp, grind =]
theorem matFlattenEquiv_blockMat_succ {n : ℕ} {R : Type*} [CommSemiring R]
    (a : R) (M : Matrix (Fin n) (Fin n) R) (x ξ : Fin n → R) (k : Fin (n * n + 2 * n)) :
    matFlattenEquiv n R (blockMat a M x ξ) k.succ = blockRestEquiv n R (M, x, ξ) k := by rfl

/-- Applying the inverse of `matFlattenEquiv` to `Fin.cons a v` reconstructs the corresponding
block matrix. -/
theorem matFlattenEquiv_symm_cons {n : ℕ} {R : Type*} [CommSemiring R]
    (a : R) (v : Fin (n * n + 2 * n) → R) :
    (matFlattenEquiv n R).symm (Fin.cons a v) =
      blockMat a ((blockRestEquiv n R).symm v).1
        ((blockRestEquiv n R).symm v).2.1 ((blockRestEquiv n R).symm v).2.2 := by
  apply (matFlattenEquiv n R).injective; simp

end Flattening

/-! ### 2. Quotient topology and canonical open embedding `toProjectivization` -/

section Topology

/-- Quotient topology on `PGL(m, R)` inherited from `GL m R ⧸ Subgroup.center (GL m R)`.
Agrees definitionally with the quotient of `GL m R` equipped with `Matrix.linftyOpTopologicalSpace`
via `Matrix.linftyOpTopologicalSpace_eq`. -/
scoped instance instTopologicalSpaceManifold {m R : Type*} [Fintype m] [DecidableEq m]
    [CommRing R] [TopologicalSpace R] : TopologicalSpace PGL(m, R) :=
  QuotientGroup.instTopologicalSpace (Subgroup.center (GL m R))

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The flattened coordinate vector of any element of `GL (Fin (n + 1)) 𝕜` is nonzero. -/
theorem matFlattenEquiv_gl_ne_zero (g : GL (Fin (n + 1)) 𝕜) :
    matFlattenEquiv n 𝕜 g.val ≠ 0 := by
  intro h
  have hg0 : g.val = 0 := (matFlattenEquiv n 𝕜).injective (by simp [h])
  have h1 : (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = 0 := by
    calc (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) = g.val * g⁻¹.val := by simp
      _ = 0 := by simp [hg0]
  exact one_ne_zero (congrFun (congrFun h1 0) 0)

/-- The canonical embedding `PGL(Fin (n + 1), 𝕜) → ℙ 𝕜 (Fin (n * n + 2 * n + 1) → 𝕜)` sending
the projective class of an invertible matrix `g` to the line of `matFlattenEquiv n 𝕜 g.1`. -/
noncomputable def toProjectivization :
    PGL(Fin (n + 1), 𝕜) → ℙ 𝕜 (Fin (n * n + 2 * n + 1) → 𝕜) :=
  Quotient.lift
    (fun g : GL (Fin (n + 1)) 𝕜 ↦
      Projectivization.mk 𝕜 (matFlattenEquiv n 𝕜 g.val) (matFlattenEquiv_gl_ne_zero g))
    (fun g₁ g₂ h ↦ by
      obtain ⟨u, hu⟩ := mk_eq_mk_iff.mp (Quotient.sound h)
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨u⁻¹, ?_⟩
      have hval : u⁻¹.val • g₂.val = g₁.val := by
        rw [← hu, Units.val_mul, GeneralLinearGroup.coe_scalar]
        ext i j; simp [Matrix.scalar_apply, mul_comm]
      rw [Units.smul_def, ← map_smul, hval])

/-- Evaluation of `toProjectivization` on the class of a matrix in `GL (Fin (n + 1)) 𝕜`. -/
@[simp]
theorem toProjectivization_mk (g : GL (Fin (n + 1)) 𝕜) :
    toProjectivization (mk g) =
      Projectivization.mk 𝕜 (matFlattenEquiv n 𝕜 g.val) (matFlattenEquiv_gl_ne_zero g) := by rfl

/-- `toProjectivization` is injective: two invertible matrices span the same line iff they
differ by a nonzero scalar matrix. -/
theorem toProjectivization_injective :
    Function.Injective (toProjectivization (n := n) (𝕜 := 𝕜)) := by
  intro x₁ x₂ h
  induction x₁ using induction_on with | mk g₁ =>
  induction x₂ using induction_on with | mk g₂ =>
  rw [toProjectivization_mk, toProjectivization_mk, Projectivization.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  rw [Units.smul_def, ← map_smul] at hu
  have hmat : u.val • g₂.val = g₁.val := (matFlattenEquiv n 𝕜).injective hu
  rw [mk_eq_mk_iff]
  refine ⟨u⁻¹, Units.ext ?_⟩
  rw [Units.val_mul, GeneralLinearGroup.coe_scalar, ← hmat]
  ext i j; simp [Matrix.scalar_apply, mul_comm]

/-- Nonvanishing of the determinant of the matrix reconstructed from `Projectivization.mk 𝕜 v hv`
depends only on `v`. -/
theorem det_symm_matFlattenEquiv_rep_mk_ne_zero_iff
    {v : Fin (n * n + 2 * n + 1) → 𝕜} (hv : v ≠ 0) :
    ((matFlattenEquiv n 𝕜).symm (Projectivization.mk 𝕜 v hv).rep).det ≠ 0 ↔
      ((matFlattenEquiv n 𝕜).symm v).det ≠ 0 := by
  obtain ⟨u, hu⟩ := Projectivization.exists_smul_eq_mk_rep 𝕜 v hv
  rw [← hu, Units.smul_def, map_smul, Matrix.det_smul, Fintype.card_fin]
  exact mul_ne_zero_iff_left (pow_ne_zero _ u.ne_zero)

/-- The image of `toProjectivization` is precisely the locus of projective lines whose
corresponding `(n + 1) × (n + 1)` matrix has nonzero determinant. -/
theorem range_toProjectivization :
    Set.range (toProjectivization (n := n) (𝕜 := 𝕜)) =
      {p | ((matFlattenEquiv n 𝕜).symm p.rep).det ≠ 0} := by
  ext p
  induction p using Projectivization.ind with | h v hv =>
  rw [Set.mem_range, Set.mem_ofPred_eq, det_symm_matFlattenEquiv_rep_mk_ne_zero_iff hv]
  constructor
  · rintro ⟨x, hx⟩
    induction x using induction_on with | mk g =>
    rw [toProjectivization_mk, Projectivization.mk_eq_mk_iff] at hx
    obtain ⟨u, hu⟩ := hx
    have hmat : u.val • (matFlattenEquiv n 𝕜).symm v = g.val :=
      (matFlattenEquiv n 𝕜).injective (by simpa [Units.smul_def, map_smul] using hu)
    have hdet : (u.val ^ (n + 1)) * ((matFlattenEquiv n 𝕜).symm v).det = g.val.det := by
      simpa [Matrix.det_smul, Fintype.card_fin] using congrArg Matrix.det hmat
    intro h0; rw [h0, mul_zero] at hdet; exact g.det_ne_zero hdet.symm
  · intro hdet
    let g : GL (Fin (n + 1)) 𝕜 :=
      Matrix.GeneralLinearGroup.mkOfDetNeZero ((matFlattenEquiv n 𝕜).symm v) hdet
    refine ⟨mk g, ?_⟩
    rw [toProjectivization_mk]
    exact (Projectivization.mk_eq_mk_iff 𝕜 _ _ _ _).mpr ⟨1, by simp [g]⟩

private theorem continuous_matFlattenEquiv : Continuous (matFlattenEquiv n 𝕜) := by
  refine continuous_pi fun k ↦ Fin.cases ?_ (fun k' ↦ ?_) k
  · change Continuous fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 ↦ A 0 0
    exact (continuous_apply 0).comp (continuous_apply 0)
  · change Continuous fun A : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 ↦
      blockRestEquiv n 𝕜
        (Matrix.of fun i j ↦ A i.succ j.succ, fun i ↦ A i.succ 0, fun j ↦ A 0 j.succ) k'
    dsimp only [blockRestEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    cases (restIndexEquiv n).symm k' with
    | inl ij => exact (continuous_apply ij.2.succ).comp (continuous_apply ij.1.succ)
    | inr s =>
      cases s with
      | inl i => exact (continuous_apply 0).comp (continuous_apply i.succ)
      | inr j => exact (continuous_apply j.succ).comp (continuous_apply 0)

private theorem continuous_matFlattenEquiv_symm : Continuous (matFlattenEquiv n 𝕜).symm := by
  refine continuous_matrix fun i j ↦ ?_
  refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
  · change Continuous fun v : Fin (n * n + 2 * n + 1) → 𝕜 ↦ v 0
    exact continuous_apply 0
  · change Continuous fun v : Fin (n * n + 2 * n + 1) → 𝕜 ↦
      Fin.tail v (restIndexEquiv n (Sum.inr (Sum.inr j')))
    exact continuous_apply _
  · change Continuous fun v : Fin (n * n + 2 * n + 1) → 𝕜 ↦
      Fin.tail v (restIndexEquiv n (Sum.inr (Sum.inl i')))
    exact continuous_apply _
  · change Continuous fun v : Fin (n * n + 2 * n + 1) → 𝕜 ↦
      Fin.tail v (restIndexEquiv n (Sum.inl (i', j')))
    exact continuous_apply _

private def matFlattenHomeomorph :
    Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 ≃ₜ (Fin (n * n + 2 * n + 1) → 𝕜) where
  toEquiv := (matFlattenEquiv n 𝕜).toEquiv
  continuous_toFun := continuous_matFlattenEquiv
  continuous_invFun := continuous_matFlattenEquiv_symm

/-- The image of `toProjectivization` is an open subset of projective space. -/
theorem isOpen_range_toProjectivization :
    IsOpen (Set.range (toProjectivization (n := n) (𝕜 := 𝕜))) := by
  rw [range_toProjectivization, ← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have hpre : Projectivization.mk' 𝕜 ⁻¹' {p | ((matFlattenEquiv n 𝕜).symm p.rep).det ≠ 0} =
      {v : {v : Fin (n * n + 2 * n + 1) → 𝕜 // v ≠ 0} |
        ((matFlattenEquiv n 𝕜).symm v.val).det ≠ 0} := by
    ext v
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, Projectivization.mk'_eq_mk]
    exact det_symm_matFlattenEquiv_rep_mk_ne_zero_iff v.property
  rw [hpre]
  exact isOpen_compl_singleton.preimage
    ((continuous_matFlattenEquiv_symm.comp continuous_subtypeVal).matrix_det)

/-- The canonical projection `GL (Fin (n + 1)) 𝕜 → PGL(Fin (n + 1), 𝕜)` is an open quotient
map. -/
theorem isOpenQuotientMap_mk :
    IsOpenQuotientMap (mk : GL (Fin (n + 1)) 𝕜 → PGL(Fin (n + 1), 𝕜)) :=
  QuotientGroup.isOpenQuotientMap_mk

/-- `toProjectivization` is continuous with respect to the quotient topology on
`PGL(Fin (n + 1), 𝕜)`. -/
@[fun_prop]
theorem continuous_toProjectivization :
    Continuous (toProjectivization (n := n) (𝕜 := 𝕜)) := by
  rw [isOpenQuotientMap_mk.isQuotientMap.continuous_iff]
  exact (Projectivization.continuous_mk
    (continuous_matFlattenEquiv.comp Units.continuous_val)
    matFlattenEquiv_gl_ne_zero).congr fun g ↦ (toProjectivization_mk g).symm

/-- `toProjectivization` is an open map onto projective space. -/
theorem isOpenMap_toProjectivization :
    IsOpenMap (toProjectivization (n := n) (𝕜 := 𝕜)) := by
  intro U hU
  rw [← Projectivization.isQuotientMap_mk'.isOpen_preimage]
  have hpre : Projectivization.mk' 𝕜 ⁻¹' (toProjectivization '' U) =
      Subtype.val ⁻¹' ((matFlattenHomeomorph (n := n) (𝕜 := 𝕜)) ''
        (Units.val '' (mk ⁻¹' U))) := by
    ext ⟨v, hv⟩
    simp only [Set.mem_preimage, Set.mem_image, Projectivization.mk'_eq_mk]
    constructor
    · rintro ⟨x, hxU, hx⟩
      induction x using induction_on with | mk g =>
      rw [toProjectivization_mk, Projectivization.mk_eq_mk_iff] at hx
      obtain ⟨u, hu⟩ := hx
      let g' : GL (Fin (n + 1)) 𝕜 := g * GeneralLinearGroup.scalar (Fin (n + 1)) u⁻¹
      have hg' : mk g' = mk g := by simp [g']
      have hg'v : matFlattenEquiv n 𝕜 g'.val = v := by
        have hval : g'.val = u⁻¹.val • g.val := by
          simp only [g', Units.val_mul, GeneralLinearGroup.coe_scalar]
          ext i j; simp [Matrix.scalar_apply, mul_comm]
        rw [hval, map_smul, ← hu, Units.smul_def, Units.val_inv_eq_inv_val,
          inv_smul_smul₀ u.ne_zero]
      exact ⟨g'.val, ⟨g', by rwa [hg'], rfl⟩, hg'v⟩
    · rintro ⟨A, ⟨g, hgU, rfl⟩, hgv⟩
      refine ⟨mk g, hgU, ?_⟩
      rw [toProjectivization_mk]
      have hgv' : matFlattenEquiv n 𝕜 g.val = v := hgv
      exact (Projectivization.mk_eq_mk_iff 𝕜 _ _ _ _).mpr ⟨1, by simp [hgv']⟩
  rw [hpre]
  have hopen_gl : IsOpen (mk ⁻¹' U) := hU.preimage isOpenQuotientMap_mk.continuous
  have hopen_val : IsOpen (Units.val '' (mk ⁻¹' U)) := by
    let _ := Matrix.linftyOpNormedRing (n := Fin (n + 1)) (α := 𝕜)
    have _ : CompleteSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜) :=
      Matrix.linftyOpCompleteSpace
    exact Units.isOpenEmbedding_val.isOpenMap _ hopen_gl
  exact ((matFlattenHomeomorph (n := n) (𝕜 := 𝕜)).isOpenMap _ hopen_val).preimage
    continuous_subtypeVal

/-- `toProjectivization` is an open topological embedding of `PGL(Fin (n + 1), 𝕜)` into
`ℙ 𝕜 (Fin (n * n + 2 * n + 1) → 𝕜)`. -/
theorem isOpenEmbedding_toProjectivization :
    Topology.IsOpenEmbedding (toProjectivization (n := n) (𝕜 := 𝕜)) :=
  .of_continuous_injective_isOpenMap continuous_toProjectivization
    toProjectivization_injective isOpenMap_toProjectivization

/-- Hausdorff separation on `PGL(Fin (n + 1), 𝕜)` over an `RCLike` field, inherited from the
open embedding into projective space. -/
scoped instance instT2SpaceOfRCLike : T2Space PGL(Fin (n + 1), 𝕜) :=
  isOpenEmbedding_toProjectivization.isEmbedding.t2Space

end Topology

/-! ### 3. Canonical analytic manifold structure on `PGL(Fin (n + 1), 𝕜)` -/

section Manifold

/-- The open subset of projective space cut out by nonvanishing determinant, equal to the range
of `toProjectivization`. -/
@[expose]
noncomputable def rangeToProjectivizationOpen (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.Opens (ℙ 𝕜 (Fin (n * n + 2 * n + 1) → 𝕜)) :=
  ⟨Set.range (toProjectivization (n := n) (𝕜 := 𝕜)), isOpen_range_toProjectivization⟩

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- The canonical homeomorphism between `PGL(Fin (n + 1), 𝕜)` and the open subset
`rangeToProjectivizationOpen n 𝕜` of projective space. -/
@[expose]
noncomputable def toProjectivizationHomeomorph :
    PGL(Fin (n + 1), 𝕜) ≃ₜ rangeToProjectivizationOpen n 𝕜 :=
  isOpenEmbedding_toProjectivization.toIsEmbedding.toHomeomorph

@[simp]
theorem coe_toProjectivizationHomeomorph (x : PGL(Fin (n + 1), 𝕜)) :
    (toProjectivizationHomeomorph x : ℙ 𝕜 (Fin (n * n + 2 * n + 1) → 𝕜)) =
      toProjectivization x := by rfl

/-- Canonical charted-space structure on `PGL(Fin (n + 1), 𝕜)` modelled on
`Fin (n * n + 2 * n) → 𝕜`, pulled back from the open determinant-nonvanishing subset of
projective space along `toProjectivizationHomeomorph`. -/
noncomputable scoped instance instChartedSpace :
    ChartedSpace (Fin (n * n + 2 * n) → 𝕜) PGL(Fin (n + 1), 𝕜) :=
  (toProjectivizationHomeomorph (n := n) (𝕜 := 𝕜)).pullbackChartedSpace

/-- Canonical `C^r` (including analytic `r = ω`) manifold structure on `PGL(Fin (n + 1), 𝕜)`
modelled on `𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜)`. -/
scoped instance instIsManifold (r : ℕ∞ω) :
    IsManifold 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r PGL(Fin (n + 1), 𝕜) :=
  (toProjectivizationHomeomorph (n := n) (𝕜 := 𝕜)).pullback_isManifold
    𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r

/-- The canonical `C^r` diffeomorphism between `PGL(Fin (n + 1), 𝕜)` and the open submanifold
`rangeToProjectivizationOpen n 𝕜` of projective space. -/
noncomputable def toProjectivizationDiffeomorph (r : ℕ∞ω) :
    PGL(Fin (n + 1), 𝕜)
      ≃ₘ^r⟮𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜), 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜)⟯
      rangeToProjectivizationOpen n 𝕜 :=
  (toProjectivizationHomeomorph (n := n) (𝕜 := 𝕜)).pullbackDiffeomorph
    𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r

@[simp]
theorem coe_toProjectivizationDiffeomorph (r : ℕ∞ω) (x : PGL(Fin (n + 1), 𝕜)) :
    (toProjectivizationDiffeomorph (n := n) (𝕜 := 𝕜) r x :
      ℙ 𝕜 (Fin (n * n + 2 * n + 1) → 𝕜)) = toProjectivization x := by
  rw [toProjectivizationDiffeomorph, Homeomorph.coe_pullbackDiffeomorph]; rfl

/-- The open embedding `toProjectivization : PGL(Fin (n + 1), 𝕜) → ℙ 𝕜 _` is `C^r` for every
regularity `r`, including `r = ω`. -/
theorem contMDiff_toProjectivization (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r
      (toProjectivization (n := n) (𝕜 := 𝕜)) := by
  have h : toProjectivization (n := n) (𝕜 := 𝕜) =
      Subtype.val ∘ toProjectivizationDiffeomorph (n := n) (𝕜 := 𝕜) r := by
    ext x; exact (coe_toProjectivizationDiffeomorph r x).symm
  rw [h]
  exact contMDiff_subtypeVal.comp (toProjectivizationDiffeomorph r).contMDiff

/-- A map into `PGL(Fin (n + 1), 𝕜)` is `C^r` at a point iff its composition with
`toProjectivization` is `C^r` at that point. -/
theorem contMDiffAt_iff_comp_toProjectivization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {r : ℕ∞ω} {f : M → PGL(Fin (n + 1), 𝕜)} {x : M} :
    ContMDiffAt I 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r f x ↔
      ContMDiffAt I 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r (toProjectivization ∘ f) x := by
  refine ⟨fun hf ↦ (contMDiff_toProjectivization r).contMDiffAt.comp x hf, fun hcomp ↦ ?_⟩
  let φ := toProjectivizationDiffeomorph (n := n) (𝕜 := 𝕜) r
  have hval : Subtype.val ∘ (φ ∘ f) = toProjectivization ∘ f := by
    ext y; exact coe_toProjectivizationDiffeomorph r (f y)
  have hφf : ContMDiffAt I 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r (φ ∘ f) x :=
    (TauCeti.ContMDiffAt.subtypeVal_comp_iff (rangeToProjectivizationOpen n 𝕜) (φ ∘ f) x).mp
      (hval ▸ hcomp)
  have hinv : φ.symm ∘ (φ ∘ f) = f := by ext y; exact φ.left_inv (f y)
  rw [← hinv]
  exact φ.symm.contMDiff.contMDiffAt.comp x hφf

/-- A map into `PGL(Fin (n + 1), 𝕜)` is globally `C^r` iff its composition with
`toProjectivization` is globally `C^r`. -/
theorem contMDiff_iff_comp_toProjectivization
    {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {r : ℕ∞ω} {f : M → PGL(Fin (n + 1), 𝕜)} :
    ContMDiff I 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r f ↔
      ContMDiff I 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r (toProjectivization ∘ f) :=
  forall_congr' fun _ ↦ contMDiffAt_iff_comp_toProjectivization

end Manifold

/-! ### 4. Smoothness of the quotient projection `mk` -/

section SmoothMk

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

private theorem contDiff_matFlattenEquiv (r : ℕ∞ω) : ContDiff 𝕜 r (matFlattenEquiv n 𝕜) :=
  (ContinuousLinearMap.mk (matFlattenEquiv n 𝕜).toLinearMap continuous_matFlattenEquiv).contDiff

/-- The block-flattening linear equivalence `blockRestEquiv n 𝕜` is `C^r` (including analytic
`r = ω`). -/
theorem contDiff_blockRestEquiv (r : ℕ∞ω) : ContDiff 𝕜 r (blockRestEquiv n 𝕜) := by
  have hcont : Continuous (blockRestEquiv n 𝕜) := by
    refine continuous_pi fun k ↦ ?_
    dsimp only [blockRestEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
    cases (restIndexEquiv n).symm k with
    | inl ij => exact (continuous_apply ij.2).comp ((continuous_apply ij.1).comp continuous_fst)
    | inr s =>
      cases s with
      | inl i => exact (continuous_apply i).comp (continuous_fst.comp continuous_snd)
      | inr j => exact (continuous_apply j).comp (continuous_snd.comp continuous_snd)
  exact (ContinuousLinearMap.mk (blockRestEquiv n 𝕜).toLinearMap hcont).contDiff

/-- The inverse of `blockRestEquiv n 𝕜` is `C^r` (including analytic `r = ω`). -/
theorem contDiff_blockRestEquiv_symm (r : ℕ∞ω) : ContDiff 𝕜 r (blockRestEquiv n 𝕜).symm := by
  have hcont : Continuous (blockRestEquiv n 𝕜).symm :=
    Continuous.prodMk (continuous_matrix fun _ _ ↦ continuous_apply _)
      (Continuous.prodMk (continuous_pi fun _ ↦ continuous_apply _)
        (continuous_pi fun _ ↦ continuous_apply _))
  exact (ContinuousLinearMap.mk (blockRestEquiv n 𝕜).symm.toLinearMap hcont).contDiff

/-- The canonical quotient projection `GL (Fin (n + 1)) 𝕜 → PGL(Fin (n + 1), 𝕜)` is `C^r` for
every regularity `r`, including analytic `r = ω`. -/
theorem contMDiff_mk (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r
      (mk : GL (Fin (n + 1)) 𝕜 → PGL(Fin (n + 1), 𝕜)) := by
  rw [contMDiff_iff_comp_toProjectivization]
  intro g₀
  obtain ⟨i, hi⟩ : ∃ i, matFlattenEquiv n 𝕜 g₀.val i ≠ 0 :=
    Function.ne_iff.mp (matFlattenEquiv_gl_ne_zero g₀)
  let F : Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜 → Fin (n * n + 2 * n) → 𝕜 :=
    fun A k ↦ matFlattenEquiv n 𝕜 A (i.succAbove k) / matFlattenEquiv n 𝕜 A i
  have hF : ContDiffAt 𝕜 r F g₀.val := contDiffAt_pi.mpr fun k ↦
    (contDiff_pi.mp (contDiff_matFlattenEquiv r) (i.succAbove k)).contDiffAt.div
      (contDiff_pi.mp (contDiff_matFlattenEquiv r) i).contDiffAt hi
  have hchart : ContMDiffAt 𝓘(𝕜, Matrix (Fin (n + 1)) (Fin (n + 1)) 𝕜)
      𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r
      (fun g : GL (Fin (n + 1)) 𝕜 ↦ (Projectivization.affineChart i).symm (F g.val)) g₀ :=
    (Projectivization.contMDiff_affineChart_symm i r).contMDiffAt.comp g₀
      (hF.contMDiffAt.comp g₀ (Units.contMDiff_val g₀))
  have hopen : IsOpen {g : GL (Fin (n + 1)) 𝕜 | matFlattenEquiv n 𝕜 g.val i ≠ 0} :=
    isOpen_compl_singleton.preimage
      (((continuous_apply i).comp continuous_matFlattenEquiv).comp Units.continuous_val)
  refine hchart.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (hopen.mem_nhds hi) fun g hg ↦ ?_)
  have hmem : toProjectivization (mk g) ∈ (Projectivization.affineChart (K := 𝕜) i).source := by
    rw [Projectivization.affineChart_source, toProjectivization_mk,
      Projectivization.mk_mem_affineOpen_iff]
    exact hg
  have hleft := (Projectivization.affineChart (K := 𝕜) i).left_inv hmem
  simpa only [Function.comp_apply, toProjectivization_mk, Projectivization.affineChart_mk, F]
    using hleft.symm

end SmoothMk

end Matrix.ProjGenLinGroup
