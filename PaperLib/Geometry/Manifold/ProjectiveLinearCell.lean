module

public import PaperLib.Geometry.Manifold.ProjectiveLinearGroup
public import Mathlib.LinearAlgebra.Projectivization.Action

import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Geometry.Manifold.ContMDiff.Subtype

/-!
# Top-Left Affine Cell and Global Block Diffeomorphism of `PGL`

This module constructs the global $C^r$ (including analytic $r = \omega$) diffeomorphism
identifying the top-left affine cell $\{[g] \in \mathrm{PGL}_{n+1}(\mathbb{K}) \mid g_{00} \ne 0\}$
with $\mathrm{GL}_n(\mathbb{K}) \times \mathbb{K}^n \times \mathbb{K}^n$ via three elementary
block factors, together with its projective action formula on the $0$-th affine chart of
$\mathbb{P}(\mathbb{K}^{n+1})$.

Matrix-valued smoothness statements use the $L^\infty$ operator norm on matrices; enable
`open scoped Matrix.Norms.Operator` and `attribute [local instance] Matrix.linftyOpTopologicalSpace`
when applying `projBlockParamDiffeomorph`.

## Main declarations

* `Matrix.ProjGenLinGroup.blockDiagGL`, `Matrix.ProjGenLinGroup.lowerUnipotentGL`,
  `Matrix.ProjGenLinGroup.upperUnipotentGL`:
  elementary invertible block matrices in $\mathrm{GL}_{n+1}(R)$.
* `Matrix.ProjGenLinGroup.topLeftNeZeroSet`, `Matrix.ProjGenLinGroup.topLeftNeZeroOpen`,
  `Matrix.ProjGenLinGroup.projBlockParam`, `Matrix.ProjGenLinGroup.projBlockParam_eq_mul_three`,
  `Matrix.ProjGenLinGroup.range_projBlockParam`,
  `Matrix.ProjGenLinGroup.projBlockParamDiffeomorph`,
  `Matrix.ProjGenLinGroup.mk_smul_affineChart_zero_symm`:
  the top-left affine cell, three-factor block parameterization, global $C^r$ diffeomorphism,
  and affine action formula.
* `Matrix.ProjGenLinGroup.exists_nontrivial_witness_pgl2_real`:
  concrete non-vacuity witness on $\mathrm{PGL}_2(\mathbb{R})$.

## References

* Florent Balacheff, Gil Solanes, Kroum Tzanev, *Projective transformations of convex bodies and
  volume product*, arXiv:2303.17794 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Matrix Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold Matrix MatrixGroups
open scoped Matrix.ProjGenLinGroup

namespace Matrix.ProjGenLinGroup

/-! ### 5. Top-left affine cell and three-factor block parameterization -/

section ElementaryBlocks

variable {n : ℕ} {R : Type*}

/-- Block-diagonal lift of `N ∈ GL (Fin n) R` to `GL (Fin (n + 1)) R` as `blockMat 1 N 0 0`. -/
def blockDiagGL [CommSemiring R] (N : GL (Fin n) R) : GL (Fin (n + 1)) R where
  val := blockMat 1 N.val 0 0
  inv := blockMat 1 N⁻¹.val 0 0
  val_inv := by simp [blockMat_mul]
  inv_val := by simp [blockMat_mul]

@[simp, grind =]
theorem val_blockDiagGL [CommSemiring R] (N : GL (Fin n) R) :
    (blockDiagGL N).val = blockMat 1 N.val 0 0 := by rfl

@[simp]
theorem blockDiagGL_one [CommSemiring R] : blockDiagGL (1 : GL (Fin n) R) = 1 := by
  ext i j; simp [blockDiagGL]

/-- Lower-unipotent block matrix `blockMat 1 1 y 0` as an element of `GL (Fin (n + 1)) R`. -/
def lowerUnipotentGL [CommRing R] (y : Fin n → R) : GL (Fin (n + 1)) R where
  val := blockMat 1 1 y 0
  inv := blockMat 1 1 (-y) 0
  val_inv := by simp [blockMat_mul]
  inv_val := by simp [blockMat_mul]

@[simp, grind =]
theorem val_lowerUnipotentGL [CommRing R] (y : Fin n → R) :
    (lowerUnipotentGL y).val = blockMat 1 1 y 0 := by rfl

@[simp]
theorem lowerUnipotentGL_zero [CommRing R] : lowerUnipotentGL (0 : Fin n → R) = 1 := by
  ext i j; simp [lowerUnipotentGL]

/-- Upper-unipotent block matrix `blockMat 1 1 0 η` as an element of `GL (Fin (n + 1)) R`. -/
def upperUnipotentGL [CommRing R] (η : Fin n → R) : GL (Fin (n + 1)) R where
  val := blockMat 1 1 0 η
  inv := blockMat 1 1 0 (-η)
  val_inv := by simp [blockMat_mul]
  inv_val := by simp [blockMat_mul]

@[simp, grind =]
theorem val_upperUnipotentGL [CommRing R] (η : Fin n → R) :
    (upperUnipotentGL η).val = blockMat 1 1 0 η := by rfl

@[simp]
theorem upperUnipotentGL_zero [CommRing R] : upperUnipotentGL (0 : Fin n → R) = 1 := by
  ext i j; simp [upperUnipotentGL]

/-- Explicit matrix formula for the three-factor product
`blockDiagGL N * lowerUnipotentGL y * upperUnipotentGL η`. -/
theorem val_blockDiagGL_mul_lowerUnipotentGL_mul_upperUnipotentGL [CommRing R]
    (N : GL (Fin n) R) (y η : Fin n → R) :
    (blockDiagGL N * lowerUnipotentGL y * upperUnipotentGL η).val =
      blockMat 1 (N.val * (1 + Matrix.vecMulVec y η)) (N.val *ᵥ y) η := by
  simp only [Units.val_mul, val_blockDiagGL, val_lowerUnipotentGL, val_upperUnipotentGL,
    blockMat_mul]
  rw [blockMat_eq_iff]
  refine ⟨by simp, ?_, by simp, by simp⟩
  simp [Matrix.mul_add, mul_vecMulVec, add_comm]

end ElementaryBlocks

section AffineCell

/-- The top-left affine cell `{[g] ∈ PGL(Fin (n + 1), 𝕜) | g 0 0 ≠ 0}`, realized as the
preimage of `Projectivization.affineOpen 0` under `toProjectivization`. -/
noncomputable def topLeftNeZeroSet (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] : Set PGL(Fin (n + 1), 𝕜) :=
  toProjectivization ⁻¹' Projectivization.affineOpen 0

/-- Unfolding formula for `topLeftNeZeroSet`. -/
theorem topLeftNeZeroSet_def (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    topLeftNeZeroSet n 𝕜 = toProjectivization ⁻¹' Projectivization.affineOpen 0 := by rfl

/-- The top-left affine cell `topLeftNeZeroSet n 𝕜` is open in `PGL(Fin (n + 1), 𝕜)`. -/
theorem isOpen_topLeftNeZeroSet {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] :
    IsOpen (topLeftNeZeroSet n 𝕜) :=
  (Projectivization.isOpen_affineOpen 0).preimage continuous_toProjectivization

/-- The top-left affine cell `topLeftNeZeroSet n 𝕜` bundled as an open subset of
`PGL(Fin (n + 1), 𝕜)`. -/
@[expose]
noncomputable def topLeftNeZeroOpen (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] :
    TopologicalSpace.Opens PGL(Fin (n + 1), 𝕜) :=
  ⟨topLeftNeZeroSet n 𝕜, isOpen_topLeftNeZeroSet⟩

/-- Three-factor block parameterization of the top-left affine cell of `PGL(Fin (n + 1), 𝕜)`,
sending `(N, y, η)` to `[blockDiagGL N] * [lowerUnipotentGL y] * [upperUnipotentGL η]`. -/
def projBlockParam (n : ℕ) (𝕜 : Type*) [RCLike 𝕜]
    (p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) : PGL(Fin (n + 1), 𝕜) :=
  mk (blockDiagGL p.1 * lowerUnipotentGL p.2.1 * upperUnipotentGL p.2.2)

variable {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]

/-- A class `mk g` belongs to `topLeftNeZeroSet n 𝕜` iff its top-left entry `g.1 0 0` is
nonzero. -/
@[simp, grind =]
theorem mk_mem_topLeftNeZeroSet_iff (g : GL (Fin (n + 1)) 𝕜) :
    mk g ∈ topLeftNeZeroSet n 𝕜 ↔ g.val 0 0 ≠ 0 := by
  rw [topLeftNeZeroSet_def, Set.mem_preimage, toProjectivization_mk,
    Projectivization.mk_mem_affineOpen_iff, matFlattenEquiv_apply_zero]

/-- The identity element of `PGL(Fin (n + 1), 𝕜)` belongs to `topLeftNeZeroSet n 𝕜`. -/
@[simp]
theorem one_mem_topLeftNeZeroSet : (1 : PGL(Fin (n + 1), 𝕜)) ∈ topLeftNeZeroSet n 𝕜 := by
  rw [← mk_one, mk_mem_topLeftNeZeroSet_iff]; simp

/-- Unfolding formula for `projBlockParam`. -/
theorem projBlockParam_def (p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) :
    projBlockParam n 𝕜 p =
      mk (blockDiagGL p.1 * lowerUnipotentGL p.2.1 * upperUnipotentGL p.2.2) := by rfl

/-- `projBlockParam` factors as the product of the three elementary block classes. -/
theorem projBlockParam_eq_mul_three (N : GL (Fin n) 𝕜) (y η : Fin n → 𝕜) :
    projBlockParam n 𝕜 (N, y, η) =
      mk (blockDiagGL N) * mk (lowerUnipotentGL y) * mk (upperUnipotentGL η) := by
  simp [projBlockParam_def]

/-- Evaluating `projBlockParam` at `(1, 0, 0)` yields the identity in `PGL(Fin (n + 1), 𝕜)`. -/
@[simp]
theorem projBlockParam_one_zero_zero : projBlockParam n 𝕜 (1, 0, 0) = 1 := by
  simp [projBlockParam_eq_mul_three]

/-- Every value of `projBlockParam` lies in the top-left affine cell `topLeftNeZeroSet n 𝕜`. -/
theorem projBlockParam_mem_topLeftNeZeroSet
    (p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) :
    projBlockParam n 𝕜 p ∈ topLeftNeZeroSet n 𝕜 := by
  rw [projBlockParam_def, mk_mem_topLeftNeZeroSet_iff,
    val_blockDiagGL_mul_lowerUnipotentGL_mul_upperUnipotentGL, blockMat_zero_zero]
  exact one_ne_zero

/-- Explicit formula for `toProjectivization (projBlockParam n 𝕜 (N, y, η))` in the `0`-th
affine chart of projective space. -/
theorem toProjectivization_projBlockParam (N : GL (Fin n) 𝕜) (y η : Fin n → 𝕜) :
    toProjectivization (projBlockParam n 𝕜 (N, y, η)) =
      (Projectivization.affineChart 0).symm
        (blockRestEquiv n 𝕜 (N.val * (1 + Matrix.vecMulVec y η), N.val *ᵥ y, η)) := by
  rw [projBlockParam_def, toProjectivization_mk, Projectivization.affineChart_symm_apply]
  refine (Projectivization.mk_eq_mk_iff 𝕜 _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul, val_blockDiagGL_mul_lowerUnipotentGL_mul_upperUnipotentGL,
    matFlattenEquiv_blockMat, Fin.insertNth_zero']

/-- `projBlockParam n 𝕜` is injective. -/
theorem projBlockParam_injective : Function.Injective (projBlockParam n 𝕜) := by
  rintro ⟨N₁, y₁, η₁⟩ ⟨N₂, y₂, η₂⟩ h
  have hproj := congrArg (fun q ↦ Projectivization.affineChart 0 (toProjectivization q)) h
  rw [toProjectivization_projBlockParam, toProjectivization_projBlockParam,
    (Projectivization.affineChart 0).right_inv (by simp),
    (Projectivization.affineChart 0).right_inv (by simp)] at hproj
  have htri := (blockRestEquiv n 𝕜).injective hproj
  have hM : N₁.val * (1 + Matrix.vecMulVec y₁ η₁) = N₂.val * (1 + Matrix.vecMulVec y₂ η₂) :=
    congrArg Prod.fst htri
  have hx : N₁.val *ᵥ y₁ = N₂.val *ᵥ y₂ := congrArg (Prod.fst ∘ Prod.snd) htri
  have hη : η₁ = η₂ := congrArg (Prod.snd ∘ Prod.snd) htri
  have hN1 : N₁.val = N₂.val := by
    have hM' : N₁.val + Matrix.vecMulVec (N₁.val *ᵥ y₁) η₁ =
        N₂.val + Matrix.vecMulVec (N₂.val *ᵥ y₂) η₂ := by
      simpa [Matrix.mul_add, mul_vecMulVec] using hM
    rw [hx, hη] at hM'
    exact add_right_cancel hM'
  have hN : N₁ = N₂ := Units.ext hN1
  have hy : y₁ = y₂ := by
    calc y₁ = N₁⁻¹.val *ᵥ (N₁.val *ᵥ y₁) := by simp [Matrix.mulVec_mulVec]
      _ = N₁⁻¹.val *ᵥ (N₁.val *ᵥ y₂) := by rw [hx, hN1]
      _ = y₂ := by simp [Matrix.mulVec_mulVec]
  simp [hN, hy, hη]

/-- The image of `projBlockParam n 𝕜` is precisely the top-left affine cell
`topLeftNeZeroSet n 𝕜`. -/
theorem range_projBlockParam : Set.range (projBlockParam n 𝕜) = topLeftNeZeroSet n 𝕜 := by
  ext q
  refine ⟨fun ⟨p, hp⟩ ↦ hp ▸ projBlockParam_mem_topLeftNeZeroSet p, fun hq ↦ ?_⟩
  induction q using induction_on with | mk g =>
  have hg0 : g.val 0 0 ≠ 0 := (mk_mem_topLeftNeZeroSet_iff g).mp hq
  let u : 𝕜ˣ := Units.mk0 (g.val 0 0)⁻¹ (inv_ne_zero hg0)
  let g' : GL (Fin (n + 1)) 𝕜 := g * GeneralLinearGroup.scalar (Fin (n + 1)) u
  have hg'0 : g'.val 0 0 = 1 := by
    simp [g', u, Units.val_mul, GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      mul_inv_cancel₀ hg0]
  let M : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j ↦ g'.val i.succ j.succ
  let x : Fin n → 𝕜 := fun i ↦ g'.val i.succ 0
  let ξ : Fin n → 𝕜 := fun j ↦ g'.val 0 j.succ
  have hg'_block : g'.val = blockMat 1 M x ξ := by simpa [hg'0, M, x, ξ] using eq_blockMat g'.val
  have hdet : (M - Matrix.vecMulVec x ξ).det ≠ 0 := by
    rw [← det_blockMat_one, ← hg'_block]; exact g'.det_ne_zero
  let N : GL (Fin n) 𝕜 := GeneralLinearGroup.mkOfDetNeZero (M - Matrix.vecMulVec x ξ) hdet
  let y : Fin n → 𝕜 := N⁻¹.val *ᵥ x
  refine ⟨(N, y, ξ), ?_⟩
  have hmk : mk g' = mk g := by simp [g']
  rw [← hmk, projBlockParam_def]
  congr 1; apply Units.ext
  rw [val_blockDiagGL_mul_lowerUnipotentGL_mul_upperUnipotentGL, hg'_block, blockMat_eq_iff]
  have hNy : N.val *ᵥ y = x := by simp [y, Matrix.mulVec_mulVec]
  refine ⟨rfl, ?_, hNy, rfl⟩
  rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, hNy]; simp [N]

/-- The image vector `Fin.cons (1 + dotProduct ξ y) (x + M *ᵥ y)` of `(1, y)` under an
invertible block matrix `blockMat 1 M x ξ` is nonzero. -/
theorem cons_one_add_dotProduct_ne_zero {g : GL (Fin (n + 1)) 𝕜}
    {M : Matrix (Fin n) (Fin n) 𝕜} {x ξ : Fin n → 𝕜}
    (hg : g.val = blockMat 1 M x ξ) (y : Fin n → 𝕜) :
    Fin.cons (α := fun _ ↦ 𝕜) (1 + dotProduct ξ y) (x + M *ᵥ y) ≠ 0 := by
  have hcons : Fin.cons (α := fun _ ↦ 𝕜) (1 : 𝕜) y ≠ 0 := fun h ↦ one_ne_zero (congrFun h 0)
  have hmv : g.val *ᵥ Fin.cons (α := fun _ ↦ 𝕜) 1 y =
      Fin.cons (α := fun _ ↦ 𝕜) (1 + dotProduct ξ y) (x + M *ᵥ y) := by
    rw [hg, blockMat_mulVec, one_mul, one_smul]
  rw [← hmv]
  intro h0
  exact hcons (calc Fin.cons (α := fun _ ↦ 𝕜) (1 : 𝕜) y
      = g⁻¹.val *ᵥ (g.val *ᵥ Fin.cons (α := fun _ ↦ 𝕜) 1 y) := by simp [Matrix.mulVec_mulVec]
    _ = 0 := by rw [h0, Matrix.mulVec_zero])

/-- Action of `mk g` on an affine point `(Projectivization.affineChart 0).symm y` when
`g.1 = blockMat 1 M x ξ`. -/
theorem mk_smul_affineChart_zero_symm {g : GL (Fin (n + 1)) 𝕜}
    {M : Matrix (Fin n) (Fin n) 𝕜} {x ξ : Fin n → 𝕜}
    (hg : g.val = blockMat 1 M x ξ) (y : Fin n → 𝕜) :
    mk g • (Projectivization.affineChart 0).symm y =
      Projectivization.mk 𝕜 (Fin.cons (α := fun _ ↦ 𝕜) (1 + dotProduct ξ y) (x + M *ᵥ y))
        (cons_one_add_dotProduct_ne_zero hg y) := by
  rw [Projectivization.affineChart_symm_apply, Projectivization.PGL.mk_smul_mk]
  refine (Projectivization.mk_eq_mk_iff 𝕜 _ _ _ _).mpr ⟨1, ?_⟩
  rw [one_smul]
  change Fin.cons (α := fun _ ↦ 𝕜) (1 + dotProduct ξ y) (x + M *ᵥ y) =
    g.val *ᵥ Fin.insertNth (α := fun _ ↦ 𝕜) 0 1 y
  rw [Fin.insertNth_zero', hg, blockMat_mulVec, one_mul, one_smul]

end AffineCell

/-! ### 6. Global smooth diffeomorphism `projBlockParamDiffeomorph` -/

section BlockDiffeomorph

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

private theorem contDiff_matrix_entry {n : ℕ} {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] (r : ℕ∞ω) {f : E → Matrix (Fin n) (Fin n) 𝕜}
    (hf : ∀ i j, ContDiff 𝕜 r fun x ↦ f x i j) : ContDiff 𝕜 r f := by
  let e : Matrix (Fin n) (Fin n) 𝕜 ≃ₗ[𝕜] (Fin n → Fin n → 𝕜) := LinearEquiv.refl 𝕜 _
  have hcont_inv : Continuous (e.symm : (Fin n → Fin n → 𝕜) → Matrix (Fin n) (Fin n) 𝕜) :=
    continuous_matrix fun i j ↦ (continuous_apply j).comp (continuous_apply i)
  exact (ContinuousLinearMap.mk e.symm.toLinearMap hcont_inv).contDiff.comp
    (contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ hf i j)

private theorem contDiff_matrix_eval {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (i j : Fin n) (r : ℕ∞ω) :
    ContDiff 𝕜 r (fun A : Matrix (Fin n) (Fin n) 𝕜 ↦ A i j) :=
  (ContinuousLinearMap.mk
    { toFun := fun A : Matrix (Fin n) (Fin n) 𝕜 ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    ((continuous_apply j).comp (continuous_apply i))).contDiff

private theorem contDiff_vecMulVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℕ∞ω) :
    ContDiff 𝕜 r (fun p : (Fin n → 𝕜) × (Fin n → 𝕜) ↦ Matrix.vecMulVec p.1 p.2) :=
  contDiff_matrix_entry r fun i j ↦ by
    have h1 : ContDiff 𝕜 r (fun p : (Fin n → 𝕜) × (Fin n → 𝕜) ↦ p.1 i) :=
      (contDiff_apply 𝕜 (fun _ : Fin n ↦ 𝕜) i).comp contDiff_fst
    have h2 : ContDiff 𝕜 r (fun p : (Fin n → 𝕜) × (Fin n → 𝕜) ↦ p.2 j) :=
      (contDiff_apply 𝕜 (fun _ : Fin n ↦ 𝕜) j).comp contDiff_snd
    simpa [Matrix.vecMulVec_apply] using h1.mul h2

private theorem contDiff_mulVec {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℕ∞ω) :
    ContDiff 𝕜 r (fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ p.1 *ᵥ p.2) :=
  contDiff_pi.mpr fun i ↦ by
    simp only [Matrix.mulVec, dotProduct]
    refine ContDiff.sum fun j _ ↦ ?_
    have h1 : ContDiff 𝕜 r (fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ p.1 i j) :=
      (contDiff_matrix_eval i j r).comp contDiff_fst
    have h2 : ContDiff 𝕜 r (fun p : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) ↦ p.2 j) :=
      (contDiff_apply 𝕜 (fun _ : Fin n ↦ 𝕜) j).comp contDiff_snd
    exact h1.mul h2

private noncomputable def invBlockParam {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (q : topLeftNeZeroOpen n 𝕜) : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) :=
  let v := Projectivization.affineChart 0 (toProjectivization q.val)
  let t := (blockRestEquiv n 𝕜).symm v
  have hmem : toProjectivization q.val ∈ (Projectivization.affineChart (K := 𝕜) 0).source := by
    rw [Projectivization.affineChart_source]; exact q.property
  have hv : toProjectivization q.val =
      Projectivization.mk 𝕜 (matFlattenEquiv n 𝕜 (blockMat 1 t.1 t.2.1 t.2.2))
        (by rw [matFlattenEquiv_blockMat]; intro h; exact one_ne_zero (congrFun h 0)) := by
    rw [← (Projectivization.affineChart (K := 𝕜) 0).left_inv hmem,
      Projectivization.affineChart_symm_apply]
    refine (Projectivization.mk_eq_mk_iff 𝕜 _ _ _ _).mpr ⟨1, ?_⟩
    rw [one_smul, matFlattenEquiv_blockMat, Fin.insertNth_zero']
    have ht : blockRestEquiv n 𝕜 (t.1, t.2.1, t.2.2) = v := by simp [t]
    rw [ht]
  have hdet : (t.1 - Matrix.vecMulVec t.2.1 t.2.2).det ≠ 0 := by
    have hrange : toProjectivization q.val ∈ Set.range (toProjectivization (n := n) (𝕜 := 𝕜)) :=
      ⟨q.val, rfl⟩
    rw [range_toProjectivization, Set.mem_ofPred_eq, hv,
      det_symm_matFlattenEquiv_rep_mk_ne_zero_iff, LinearEquiv.symm_apply_apply,
      det_blockMat_one] at hrange
    exact hrange
  let N : GL (Fin n) 𝕜 :=
    GeneralLinearGroup.mkOfDetNeZero (t.1 - Matrix.vecMulVec t.2.1 t.2.2) hdet
  (N, N⁻¹.val *ᵥ t.2.1, t.2.2)

private theorem invBlockParam_left_inv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) :
    invBlockParam ⟨projBlockParam n 𝕜 p, projBlockParam_mem_topLeftNeZeroSet p⟩ = p := by
  rcases p with ⟨N, y, η⟩
  dsimp only [invBlockParam]
  have hv : Projectivization.affineChart 0
      (toProjectivization (projBlockParam n 𝕜 (N, y, η))) =
      blockRestEquiv n 𝕜 (N.val * (1 + Matrix.vecMulVec y η), N.val *ᵥ y, η) := by
    rw [toProjectivization_projBlockParam, (Projectivization.affineChart 0).right_inv (by simp)]
  have ht : (blockRestEquiv n 𝕜).symm
      (Projectivization.affineChart 0 (toProjectivization (projBlockParam n 𝕜 (N, y, η)))) =
      (N.val * (1 + Matrix.vecMulVec y η), N.val *ᵥ y, η) := by
    rw [hv, LinearEquiv.symm_apply_apply]
  have hN : ∀ hdet, GeneralLinearGroup.mkOfDetNeZero
      (((blockRestEquiv n 𝕜).symm (Projectivization.affineChart 0
        (toProjectivization (projBlockParam n 𝕜 (N, y, η))))).1 -
        Matrix.vecMulVec
          ((blockRestEquiv n 𝕜).symm (Projectivization.affineChart 0
            (toProjectivization (projBlockParam n 𝕜 (N, y, η))))).2.1
          ((blockRestEquiv n 𝕜).symm (Projectivization.affineChart 0
            (toProjectivization (projBlockParam n 𝕜 (N, y, η))))).2.2) hdet = N := by
    intro hdet; apply Units.ext
    simp only [GeneralLinearGroup.val_mkOfDetNeZero, ht]
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, add_sub_cancel_right]
  refine Prod.ext (hN _) (Prod.ext ?_ ?_)
  · rw [hN _]; simp [ht, Matrix.mulVec_mulVec]
  · simp [ht]

private theorem invBlockParam_right_inv {n : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (q : topLeftNeZeroOpen n 𝕜) :
    (⟨projBlockParam n 𝕜 (invBlockParam q),
      projBlockParam_mem_topLeftNeZeroSet (invBlockParam q)⟩ : topLeftNeZeroOpen n 𝕜) = q := by
  apply Subtype.ext; apply toProjectivization_injective
  dsimp only [invBlockParam]
  set v := Projectivization.affineChart 0 (toProjectivization q.val)
  set t := (blockRestEquiv n 𝕜).symm v
  rw [toProjectivization_projBlockParam]
  have hmul : ∀ hdet,
      (GeneralLinearGroup.mkOfDetNeZero (t.1 - Matrix.vecMulVec t.2.1 t.2.2) hdet :
        GL (Fin n) 𝕜).val *ᵥ
      ((GeneralLinearGroup.mkOfDetNeZero (t.1 - Matrix.vecMulVec t.2.1 t.2.2) hdet :
        GL (Fin n) 𝕜)⁻¹.val *ᵥ t.2.1) = t.2.1 := fun hdet ↦ by
    let N' : GL (Fin n) 𝕜 :=
      GeneralLinearGroup.mkOfDetNeZero (t.1 - Matrix.vecMulVec t.2.1 t.2.2) hdet
    change N'.val *ᵥ (N'⁻¹.val *ᵥ t.2.1) = t.2.1; simp [Matrix.mulVec_mulVec]
  have hM : ∀ hdet,
      (GeneralLinearGroup.mkOfDetNeZero (t.1 - Matrix.vecMulVec t.2.1 t.2.2) hdet :
        GL (Fin n) 𝕜).val *
        (1 + Matrix.vecMulVec
          ((GeneralLinearGroup.mkOfDetNeZero (t.1 - Matrix.vecMulVec t.2.1 t.2.2) hdet :
            GL (Fin n) 𝕜)⁻¹.val *ᵥ t.2.1) t.2.2) = t.1 := fun hdet ↦ by
    rw [Matrix.mul_add, Matrix.mul_one, mul_vecMulVec, hmul hdet]; simp
  rw [hM _, hmul _]
  have ht : blockRestEquiv n 𝕜 (t.1, t.2.1, t.2.2) = v := by simp [t]
  rw [ht]
  exact (Projectivization.affineChart 0).left_inv
    (by rw [Projectivization.affineChart_source]; exact q.property)

private theorem contMDiff_projBlockParam_toOpen {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℕ∞ω) :
    ContMDiff
      (𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜)))
      𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r
      (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦
        (⟨projBlockParam n 𝕜 p, projBlockParam_mem_topLeftNeZeroSet p⟩ :
          topLeftNeZeroOpen n 𝕜)) := by
  rw [← TauCeti.ContMDiff.subtypeVal_comp_iff (topLeftNeZeroOpen n 𝕜)]
  rw [contMDiff_iff_comp_toProjectivization]
  have hcomp : (toProjectivization (n := n) (𝕜 := 𝕜)) ∘ projBlockParam n 𝕜 =
      (Projectivization.affineChart 0).symm ∘
        (fun q : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦
          blockRestEquiv n 𝕜 (q.1 * (1 + Matrix.vecMulVec q.2.1 q.2.2), q.1 *ᵥ q.2.1, q.2.2)) ∘
        (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦ (p.1.val, p.2.1, p.2.2)) := by
    ext ⟨N, y, η⟩; exact toProjectivization_projBlockParam N y η
  change ContMDiff _ _ _ (toProjectivization ∘ projBlockParam n 𝕜)
  rw [hcomp]
  have hval : ContMDiff
      (𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜)))
      𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) r
      (fun p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦ (p.1.val, p.2.1, p.2.2)) :=
    (Units.contMDiff_val.comp contMDiff_fst).prodMk_space
      ((contMDiff_fst.comp contMDiff_snd).prodMk_space (contMDiff_snd.comp contMDiff_snd))
  have hpoly : ContDiff 𝕜 r
      (fun q : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦
        blockRestEquiv n 𝕜 (q.1 * (1 + Matrix.vecMulVec q.2.1 q.2.2), q.1 *ᵥ q.2.1, q.2.2)) := by
    refine (contDiff_blockRestEquiv r).comp ?_
    have hM : ContDiff 𝕜 r
        (fun q : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦
          q.1 * (1 + Matrix.vecMulVec q.2.1 q.2.2)) :=
      contDiff_fst.mul (contDiff_const.add ((contDiff_vecMulVec r).comp
        ((contDiff_fst.comp contDiff_snd).prodMk (contDiff_snd.comp contDiff_snd))))
    have hx : ContDiff 𝕜 r
        (fun q : Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜) ↦ q.1 *ᵥ q.2.1) :=
      (contDiff_mulVec r).comp (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd))
    exact hM.prodMk (hx.prodMk (contDiff_snd.comp contDiff_snd))
  exact (Projectivization.contMDiff_affineChart_symm 0 r).comp (hpoly.contMDiff.comp hval)

private theorem contMDiff_invBlockParam {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℕ∞ω) :
    ContMDiff 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜)
      (𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜))) r
      (invBlockParam (n := n) (𝕜 := 𝕜)) := by
  have hchart : ContMDiff 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) r
      (fun q : topLeftNeZeroOpen n 𝕜 ↦ Projectivization.affineChart 0 (toProjectivization q.val)) :=
    (Projectivization.contMDiffOn_affineChart 0 r).comp_contMDiff
      ((contMDiff_toProjectivization r).comp contMDiff_subtypeVal) (fun q ↦ q.property)
  have htriple : ContMDiff 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜)
      𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) r
      (fun q : topLeftNeZeroOpen n 𝕜 ↦
        (blockRestEquiv n 𝕜).symm (Projectivization.affineChart 0 (toProjectivization q.val))) :=
    (contDiff_blockRestEquiv_symm r).contMDiff.comp hchart
  have hM := contDiff_fst.contMDiff.comp htriple
  have hx := (contDiff_fst.comp contDiff_snd).contMDiff.comp htriple
  have hξ := (contDiff_snd.comp contDiff_snd).contMDiff.comp htriple
  have hN : ContMDiff 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) 𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜) r
      (fun q : topLeftNeZeroOpen n 𝕜 ↦ (invBlockParam q).1) := by
    apply ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val
    exact hM.sub ((contDiff_vecMulVec r).contMDiff.comp (hx.prodMk_space hξ))
  have hy : ContMDiff 𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜) 𝓘(𝕜, Fin n → 𝕜) r
      (fun q : topLeftNeZeroOpen n 𝕜 ↦ (invBlockParam q).2.1) :=
    (contDiff_mulVec r).contMDiff.comp ((Units.contMDiff_val.comp hN.inv).prodMk_space hx)
  exact hN.prodMk (hy.prodMk hξ)

/-- The canonical global `C^r` (including analytic `r = ω`) diffeomorphism between
`GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)` and the top-left affine open submanifold
`topLeftNeZeroOpen n 𝕜` of `PGL(Fin (n + 1), 𝕜)`, whose forward map is `projBlockParam n 𝕜`. -/
noncomputable def projBlockParamDiffeomorph (n : ℕ) (𝕜 : Type*) [RCLike 𝕜] (r : ℕ∞ω) :
    (GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜))
      ≃ₘ^r⟮𝓘(𝕜, Matrix (Fin n) (Fin n) 𝕜).prod (𝓘(𝕜, Fin n → 𝕜).prod 𝓘(𝕜, Fin n → 𝕜)),
        𝓘(𝕜, Fin (n * n + 2 * n) → 𝕜)⟯
      topLeftNeZeroOpen n 𝕜 where
  toFun p := ⟨projBlockParam n 𝕜 p, projBlockParam_mem_topLeftNeZeroSet p⟩
  invFun := invBlockParam
  left_inv := invBlockParam_left_inv
  right_inv := invBlockParam_right_inv
  contMDiff_toFun := contMDiff_projBlockParam_toOpen r
  contMDiff_invFun := contMDiff_invBlockParam r

/-- The forward coercion of `projBlockParamDiffeomorph` into `PGL(Fin (n + 1), 𝕜)` is
`projBlockParam`. -/
@[simp]
theorem coe_projBlockParamDiffeomorph {n : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : ℕ∞ω)
    (p : GL (Fin n) 𝕜 × (Fin n → 𝕜) × (Fin n → 𝕜)) :
    (projBlockParamDiffeomorph n 𝕜 r p : PGL(Fin (n + 1), 𝕜)) = projBlockParam n 𝕜 p := by rfl

end BlockDiffeomorph

/-! ### 7. Concrete non-vacuity witness on `PGL(Fin 2, ℝ)` -/

section Witness

open scoped Matrix.Norms.Operator
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- Non-vacuity witness on `PGL(Fin 2, ℝ)`: `PGL(Fin 2, ℝ)` is a Hausdorff real analytic
$3$-manifold, and `projBlockParamDiffeomorph 1 ℝ ω` maps a nontrivial block triple `(N, y, η)`
to a non-identity element of the top-left affine cell whose inverse recovers `(N, y, η)`. -/
theorem exists_nontrivial_witness_pgl2_real :
    ∃ p : GL (Fin 1) ℝ × (Fin 1 → ℝ) × (Fin 1 → ℝ),
      projBlockParam 1 ℝ p ∈ topLeftNeZeroSet 1 ℝ ∧
      projBlockParam 1 ℝ p ≠ 1 ∧
      (projBlockParamDiffeomorph 1 ℝ ω).symm (projBlockParamDiffeomorph 1 ℝ ω p) = p := by
  let N₀ : GL (Fin 1) ℝ := GeneralLinearGroup.scalar (Fin 1) (Units.mk0 (2 : ℝ) two_ne_zero)
  let y₀ : Fin 1 → ℝ := fun _ ↦ 3
  let η₀ : Fin 1 → ℝ := fun _ ↦ 5
  refine ⟨(N₀, y₀, η₀), projBlockParam_mem_topLeftNeZeroSet _, ?_,
    (projBlockParamDiffeomorph 1 ℝ ω).left_inv _⟩
  intro h1
  have h1' : projBlockParam 1 ℝ (N₀, y₀, η₀) = projBlockParam 1 ℝ (1, 0, 0) := by simpa using h1
  have hη : η₀ = 0 := congrArg (Prod.snd ∘ Prod.snd) (projBlockParam_injective h1')
  have h50 : (5 : ℝ) = 0 := congrFun hη 0
  norm_num at h50

end Witness

end Matrix.ProjGenLinGroup
