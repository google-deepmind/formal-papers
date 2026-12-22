module

public import PaperLib.Geometry.Manifold.FrameVolume
public import TauCeti.Geometry.Manifold.Orientation.Basic
public import TauCeti.Geometry.Manifold.Orientation.TopForm

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Oriented Galilean Manifolds, Homogeneous Galilei Group, and Canonical Volume Tensors

This module formalizes oriented `(1 + n)`-dimensional Galilean differential geometry:

1. **Homogeneous Galilei group `Gal(n)`** (`DifferentialGeometry.IsGalileanGroupMatrix` and
   `DifferentialGeometry.galileiGroup`): block-triangular `(n + 1) × (n + 1)` matrices preserving
   the clock covector and spatial Euclidean metric with spatial block in `SO(n)`.
2. **Oriented Galilean manifolds `(M, ξ, h, o)`** (`DifferentialGeometry.GalileanManifold` and
   `DifferentialGeometry.IsGalileanAdaptedBasisAt`): manifolds equipped with a nowhere-vanishing
   smooth clock `1`-form `ξ` and a smooth symmetric type-`(2, 0)` spatial cometric `h` with
   `h(ξ, ·) = 0`, admitting positively oriented adapted frames `(e₀, e₁, …, eₙ)` (`e⁰ = ξ`,
   `h(eᵃ, eᵇ) = diag(0, Iₙ)`), together with construction from a positive-semidefinite cometric
   (`DifferentialGeometry.GalileanManifold.ofPosSemidef`).
3. **Canonical volume form, dual top form, top polyvector, and `kTensor`**: frame-invariance across
   right-handed adapted frames, smoothness of `volumeForm : SmoothForm I M ℝ (n + 1)`,
   compatibility with `Manifold.Orientation.ofTopForm`, and the rank-`1` tensor field
   `k = ξ ⊗ ξ`.

All results are proved under standard Lean axioms.

## References

* Marián Fecko, *Galilean and Carrollian Hodge star operators*, arXiv:2206.09788 (2022) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace DifferentialGeometry

open Bundle Module Set TauCeti
open scoped ContDiff Manifold Matrix Topology exteriorPower

section GalileiGroup

variable {n : ℕ}

/-- A `(n + 1) × (n + 1)` real matrix `A` belongs to the homogeneous Galilei group `Gal(n)` if
`A 0 0 = 1`, `A 0 (j + 1) = 0`, and its spatial block `R_{ij} = A_{i+1, j+1}` lies in `SO(n)`. -/
@[expose] def IsGalileanGroupMatrix (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Prop :=
  A 0 0 = 1 ∧ (∀ j : Fin n, A 0 j.succ = 0) ∧
    (let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ A i.succ j.succ
     R * Rᵀ = 1 ∧ R.det = 1)

private lemma det_upperBlock_eq (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (h00 : A 0 0 = 1) (h0j : ∀ j : Fin n, A 0 j.succ = 0) :
    A.det = (Matrix.of fun i j : Fin n ↦ A i.succ j.succ).det := by
  rw [Matrix.det_succ_row_zero, Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [h00]; rfl
  · intro j _ hj0; obtain ⟨k, rfl⟩ := Fin.exists_succ_eq.mpr hj0; simp [h0j k]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Every homogeneous Galilei group matrix has unit determinant (`det A = 1`). -/
theorem isGalileanGroupMatrix_det {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsGalileanGroupMatrix A) : A.det = 1 := by
  rcases hA with ⟨h00, h0j, _, hRdet⟩; rw [det_upperBlock_eq A h00 h0j]; exact hRdet

/-- The identity matrix lies in `Gal(n)`. -/
theorem isGalileanGroupMatrix_one :
    IsGalileanGroupMatrix (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := by
  let R : Matrix (Fin n) (Fin n) ℝ := fun i j ↦
    (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) i.succ j.succ
  have hsub : R = 1 := by ext i j; simp [R, Matrix.one_apply, Fin.succ_inj]
  refine ⟨by simp, fun j ↦ by simp [(Fin.succ_ne_zero j).symm], ?_⟩
  change R * Rᵀ = 1 ∧ R.det = 1
  rw [hsub, Matrix.transpose_one, Matrix.mul_one, Matrix.det_one]; exact ⟨rfl, rfl⟩

/-- `Gal(n)` is closed under matrix multiplication. -/
theorem isGalileanGroupMatrix_mul {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsGalileanGroupMatrix A) (hB : IsGalileanGroupMatrix B) :
    IsGalileanGroupMatrix (A * B) := by
  rcases hA with ⟨hA00, hA0j, hARRT, hARdet⟩; rcases hB with ⟨hB00, hB0j, hBRRT, hBRdet⟩
  let RA : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ A i.succ j.succ
  let RB : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ B i.succ j.succ
  let RAB : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ (A * B) i.succ j.succ
  have hRAB : RAB = RA * RB := by
    ext i j; simp only [RAB, RA, RB, Matrix.mul_apply]
    rw [Fin.sum_univ_succ, hB0j j, mul_zero, zero_add]; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.mul_apply, Fin.sum_univ_succ, hA00, hB00, one_mul]; simp [hA0j]
  · intro j; rw [Matrix.mul_apply, Fin.sum_univ_succ, hB0j j, mul_zero, zero_add]; simp [hA0j]
  · change RAB * RABᵀ = 1 ∧ RAB.det = 1
    rw [hRAB, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc RA RB RBᵀ,
      hBRRT, Matrix.mul_one, hARRT, Matrix.det_mul, hARdet, hBRdet, mul_one]; exact ⟨rfl, rfl⟩

/-- `Gal(n)` is closed under matrix inversion. -/
theorem isGalileanGroupMatrix_inv {A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hA : IsGalileanGroupMatrix A) : IsGalileanGroupMatrix A⁻¹ := by
  have hAAinv : A * A⁻¹ = 1 :=
    Matrix.mul_nonsing_inv A (by rw [isGalileanGroupMatrix_det hA]; exact isUnit_one)
  rcases hA with ⟨hA00, hA0j, hARRT, hARdet⟩
  have h00 : A⁻¹ 0 0 = 1 := by
    have h := congrFun (congrFun hAAinv 0) 0
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_eq, hA00, one_mul] at h
    simpa [hA0j] using h
  have h0j (j : Fin n) : A⁻¹ 0 j.succ = 0 := by
    have h := congrFun (congrFun hAAinv 0) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm,
      hA00, one_mul] at h; simpa [hA0j] using h
  let RA : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ A i.succ j.succ
  let RB : Matrix (Fin n) (Fin n) ℝ := fun i j ↦ A⁻¹ i.succ j.succ
  have hRARB : RA * RB = 1 := by
    ext i j; have h := congrFun (congrFun hAAinv i.succ) j.succ
    rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, h0j j, mul_zero, zero_add] at h
    simp only [Fin.succ_inj] at h; rw [Matrix.mul_apply, Matrix.one_apply]; exact h
  have hRAunit : IsUnit RA.det := by rw [show RA.det = 1 from hARdet]; exact isUnit_one
  have hRAinv : RA⁻¹ = RAᵀ := Matrix.inv_eq_right_inv hARRT
  have hRB_eq : RB = RAᵀ := by
    rw [← Matrix.one_mul RB, ← Matrix.nonsing_inv_mul RA hRAunit, hRAinv, Matrix.mul_assoc, hRARB,
      Matrix.mul_one]
  refine ⟨h00, h0j, ?_⟩; change RB * RBᵀ = 1 ∧ RB.det = 1
  rw [hRB_eq, Matrix.transpose_transpose, Matrix.det_transpose, hARdet, ← hRAinv,
    Matrix.nonsing_inv_mul RA hRAunit]; exact ⟨rfl, rfl⟩

/-- The homogeneous Galilei group `Gal(n)` as a subgroup of `GL (Fin (n + 1)) ℝ`. -/
def galileiGroup (n : ℕ) : Subgroup (GL (Fin (n + 1)) ℝ) where
  carrier := {g | IsGalileanGroupMatrix g.val}
  mul_mem' ha hb := isGalileanGroupMatrix_mul ha hb
  one_mem' := isGalileanGroupMatrix_one
  inv_mem' {g} hg := by
    have hmul : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    change IsGalileanGroupMatrix (g⁻¹).val
    rw [(Matrix.inv_eq_right_inv hmul).symm]; exact isGalileanGroupMatrix_inv hg

/-- Membership in `galileiGroup n` is characterized by `IsGalileanGroupMatrix`. -/
@[simp]
theorem mem_galileiGroup_iff (g : GL (Fin (n + 1)) ℝ) :
    g ∈ galileiGroup n ↔ IsGalileanGroupMatrix g.val := Iff.rfl

end GalileiGroup

section CovectorHelpers

private def covectorOfOneForm {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (α : V [⋀^Fin 1]→L[ℝ] ℝ) : V →L[ℝ] ℝ :=
  (ContinuousAlternatingMap.ofSubsingleton ℝ V ℝ (0 : Fin 1)).symm α

private lemma covectorOfOneForm_apply {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (α : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) :
    covectorOfOneForm α v = α ![v] := by
  rw [covectorOfOneForm, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    Matrix.vec_single_eq_const]

private lemma xi_apply_eq_repr_zero {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] (α : V [⋀^Fin 1]→L[ℝ] ℝ) (g : Basis (Fin (n + 1)) ℝ V)
    (hg : ∀ a : Fin (n + 1), α ![g a] = if a = 0 then 1 else 0) (v : V) :
    α ![v] = g.repr v 0 := by
  conv_lhs => rw [← g.sum_repr v, ← covectorOfOneForm_apply, map_sum]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [covectorOfOneForm_apply, hg 0]
  · intro b _ hb0; simp [covectorOfOneForm_apply, hg b, hb0]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

private def SpatialCotangent (S : Type*) := S

private def clmLinearEquiv (V : Type*) [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] :
    (V →L[ℝ] ℝ) ≃ₗ[ℝ] (V →ₗ[ℝ] ℝ) :=
  { toFun := ContinuousLinearMap.toLinearMap, invFun := LinearMap.toContinuousLinearMap,
    left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
    map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

end CovectorHelpers

section GalileanManifoldDef

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E]

/-- A basis `e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)` is adapted to the oriented Galilean
structure `(ξ, h, o)` at `x` if it is positively oriented (`e.orientation = o.orientationAt x`),
`e⁰ = ξ_x`, and `h_x(eᵃ, eᵇ) = diag(0, Iₙ)`. -/
@[expose] def IsGalileanAdaptedBasisAt {I : ModelWithCorners ℝ E H} {M : Type*}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (xi : SmoothForm I M ℝ 1)
    (h : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (o : Manifold.Orientation I M (Fin (n + 1))) (x : M)
    (e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) : Prop :=
  e.orientation = o.orientationAt x ∧
    (∀ a : Fin (n + 1), xi.val x ![e a] = if a = 0 then 1 else 0) ∧
    (∀ a b : Fin (n + 1),
      h x (ManifoldFrame.continuousDualBasis e a) (ManifoldFrame.continuousDualBasis e b) =
        if a = b ∧ a ≠ 0 then 1 else 0)

/-- An oriented `(1 + n)`-dimensional Galilean manifold `(M, ξ, h, o)`:
- `xi` is an everywhere non-zero clock `1`-form,
- `h` is a smooth symmetric type-`(2, 0)` spatial cometric tensor field satisfying `h(ξ, ·) = 0`,
- every tangent space admits a positively oriented adapted basis `(e₀, e₁, …, eₙ)`. -/
structure GalileanManifold (I : ModelWithCorners ℝ E H) (M : Type*)
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
    (o : Manifold.Orientation I M (Fin (n + 1))) where
  /-- The nowhere-vanishing clock `1`-form `ξ`. -/
  xi : SmoothForm I M ℝ 1
  /-- `ξ` vanishes nowhere on `M`. -/
  xi_ne_zero : ∀ x : M, xi.val x ≠ 0
  /-- The spatial symmetric type-`(2, 0)` tensor field `h` on cotangent spaces. -/
  h : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ
  /-- Symmetry of `h`. -/
  h_symm : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ), h x α β = h x β α
  /-- Smoothness of `h` in local tangent trivializations. -/
  h_smooth : ∀ (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)),
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
        (Classical.propDecidable _)
        (fun hy ↦ h y (ManifoldFrame.continuousDualBasis
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
          (ManifoldFrame.continuousDualBasis
            ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
        (fun _ ↦ 0)) x₀
  /-- Degeneracy along the clock one-form: `h(ξ, ·) = 0`. -/
  h_ker_xi : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
    h x ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
      (xi.val x)) α = 0
  /-- Existence of a right-handed adapted frame at every point of `M`. -/
  exists_adaptedBasis : ∀ x : M,
    ∃ e : Basis (Fin (n + 1)) ℝ (TangentSpace I x), IsGalileanAdaptedBasisAt xi h o x e

variable {M : Type*} {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma adapted_dual_bilinear_sum {n : ℕ} {V : Type*}
    [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
    (B : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (g : Basis (Fin (n + 1)) ℝ V)
    (hg : ∀ a b : Fin (n + 1),
      B (ManifoldFrame.continuousDualBasis g a) (ManifoldFrame.continuousDualBasis g b) =
        if a = b ∧ a ≠ 0 then 1 else 0)
    (c₁ c₂ : Fin (n + 1) → ℝ) :
    B (∑ r, c₁ r • ManifoldFrame.continuousDualBasis g r)
        (∑ s, c₂ s • ManifoldFrame.continuousDualBasis g s) =
      ∑ k : Fin n, c₁ k.succ * c₂ k.succ := by
  simp only [map_sum, sum_apply, map_smul, smul_apply, smul_eq_mul, hg, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hrow (r : Fin (n + 1)) :
      (∑ s : Fin (n + 1), c₂ s * (c₁ r * (if r = s ∧ r ≠ 0 then (1 : ℝ) else 0))) =
        c₁ r * (c₂ r * (if r ≠ 0 then (1 : ℝ) else 0)) := by
    rw [Finset.sum_eq_single r]
    · by_cases hr : r = 0 <;> simp [hr, mul_comm]
    · intro s _ hrs; simp [Ne.symm hrs]
    · intro hr; exact absurd (Finset.mem_univ r) hr
  simp_rw [hrow]; rw [Fin.sum_univ_succ]; simp [Fin.succ_ne_zero]

/-- Between any two bases `e` and `eHat` at `x` with `e` Galilean-adapted, `eHat` is
Galilean-adapted if and only if the change-of-basis matrix `e.toMatrix eHat` lies in the
homogeneous Galilei group `Gal(n)`. -/
theorem isGalileanAdaptedBasisAt_iff_changeOfBasis {n : ℕ} {xi : SmoothForm I M ℝ 1}
    {h : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ}
    {o : Manifold.Orientation I M (Fin (n + 1))} {x : M}
    {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt xi h o x e)
    (eHat : Basis (Fin (n + 1)) ℝ (TangentSpace I x)) :
    IsGalileanAdaptedBasisAt xi h o x eHat ↔ IsGalileanGroupMatrix (e.toMatrix eHat) := by
  let Amat := e.toMatrix eHat; let Bmat := eHat.toMatrix e
  have hBA : Bmat * Amat = 1 := eHat.toMatrix_mul_toMatrix_flip e
  have hxi_eval (a : Fin (n + 1)) : xi.val x ![eHat a] = Amat 0 a :=
    xi_apply_eq_repr_zero (xi.val x) e he.2.1 (eHat a)
  have hh_eval (a b : Fin (n + 1)) :
      h x (ManifoldFrame.continuousDualBasis eHat a) (ManifoldFrame.continuousDualBasis eHat b) =
        ∑ k : Fin n, Bmat a k.succ * Bmat b k.succ := by
    rw [ManifoldFrame.continuousDualBasis_changeOfBasis e eHat a,
      ManifoldFrame.continuousDualBasis_changeOfBasis e eHat b]
    exact adapted_dual_bilinear_sum (h x) e he.2.2 _ _
  let Rmat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Amat i.succ j.succ
  let Smat : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ Bmat i.succ j.succ
  constructor
  · rintro ⟨hor, hxi', hh'⟩
    have h00 : Amat 0 0 = 1 := by simpa [hxi_eval 0] using hxi' 0
    have h0j (j : Fin n) : Amat 0 j.succ = 0 := by simpa [hxi_eval j.succ] using hxi' j.succ
    have hSST : Smat * Smatᵀ = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have hij := hh' i.succ j.succ; rw [hh_eval] at hij; simpa [Smat, Fin.succ_inj] using hij
    have hSunit : IsUnit Smat.det := isUnit_iff_ne_zero.mpr fun hS0 ↦ by
      have hdet1 : (Smat * Smatᵀ).det = 1 := by rw [hSST, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose, hS0, zero_mul] at hdet1; exact zero_ne_one hdet1
    have hSR : Smat * Rmat = 1 := by
      ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
      have h := congrFun (congrFun hBA i.succ) j.succ
      rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply, h0j j, mul_zero, zero_add] at h
      simpa [Smat, Rmat, Fin.succ_inj] using h
    have hST_S : Smatᵀ * Smat = 1 := by
      rw [← Matrix.inv_eq_right_inv hSST, Matrix.nonsing_inv_mul Smat hSunit]
    have hRinv : Rmat = Smatᵀ := by
      rw [← Matrix.one_mul Rmat, ← hST_S, Matrix.mul_assoc, hSR, Matrix.mul_one]
    have hRRT : Rmat * Rmatᵀ = 1 := by rw [hRinv, Matrix.transpose_transpose]; exact hST_S
    have hRdet_sq : Rmat.det ^ 2 = 1 := by
      have h : Rmat.det * Rmatᵀ.det = 1 := by rw [← Matrix.det_mul, hRRT, Matrix.det_one]
      simpa [sq] using h
    have hdet_pos : 0 < Rmat.det := by
      have hpos := (e.orientation_eq_iff_det_pos eHat).mp (he.1.trans hor.symm)
      rw [e.det_apply] at hpos; change 0 < Amat.det at hpos
      rwa [det_upperBlock_eq Amat h00 h0j] at hpos
    exact ⟨h00, h0j, hRRT, (sq_eq_one_iff.mp hRdet_sq).resolve_right fun hm1 ↦ by linarith⟩
  · intro hA
    have hdetA : Amat.det = 1 := isGalileanGroupMatrix_det hA
    rcases hA with ⟨h00, h0j, hRRT, hRdet⟩
    change Rmat * Rmatᵀ = 1 at hRRT; change Rmat.det = 1 at hRdet
    have hor : eHat.orientation = o.orientationAt x := by
      rw [← he.1, Eq.comm, e.orientation_eq_iff_det_pos eHat]
      change 0 < Amat.det; rw [hdetA]; exact zero_lt_one
    have hxi' (a : Fin (n + 1)) : xi.val x ![eHat a] = if a = 0 then 1 else 0 := by
      rw [hxi_eval]; exact Fin.cases (by simpa using h00) (fun j ↦ by simpa using h0j j) a
    have hB0k (k : Fin n) : Bmat 0 k.succ = 0 := by
      have hvec : Matrix.vecMul (fun l ↦ Bmat 0 l.succ) Rmat = 0 := by
        ext j; have h := congrFun (congrFun hBA 0) j.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply_ne (Fin.succ_ne_zero j).symm]
          at h; dsimp only [Amat] at h; rw [h0j j, mul_zero, zero_add] at h; exact h
      have h1 := congrArg (fun w ↦ Matrix.vecMul w Rmatᵀ) hvec
      rw [Matrix.vecMul_vecMul, hRRT, Matrix.vecMul_one, Matrix.zero_vecMul] at h1
      exact congrFun h1 k
    have hS_eq_RT : Smat = Rmatᵀ := by
      have hSR : Smat * Rmat = 1 := by
        ext i j; rw [Matrix.mul_apply, Matrix.one_apply]
        have h := congrFun (congrFun hBA i.succ) j.succ
        rw [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply] at h
        dsimp only [Amat] at h; rw [h0j j, mul_zero, zero_add] at h
        simpa [Smat, Rmat, Fin.succ_inj] using h
      rw [← Matrix.mul_one Smat, ← hRRT, ← Matrix.mul_assoc, hSR, Matrix.one_mul]
    have hRTR : Rmatᵀ * Rmat = 1 := by
      rw [← Matrix.inv_eq_right_inv hRRT,
        Matrix.nonsing_inv_mul Rmat (by rw [hRdet]; exact isUnit_one)]
    refine ⟨hor, hxi', fun a b ↦ ?_⟩; rw [hh_eval]
    refine Fin.cases (Fin.cases (by simp [hB0k]) (fun _ ↦ by simp [hB0k]))
      (fun i ↦ Fin.cases (by simp [hB0k]) fun j ↦ ?_) a b
    have hij := congrFun (congrFun hRTR i) j; rw [Matrix.mul_apply, Matrix.one_apply] at hij
    have hB_eq (r c : Fin n) : Bmat r.succ c.succ = Rmat c r :=
      congrFun (congrFun hS_eq_RT r) c
    simp only [Matrix.transpose_apply] at hij; simp_rw [hB_eq]
    by_cases hij_eq : i = j
    · subst hij_eq; simpa [Fin.succ_ne_zero] using hij
    · simp only [Fin.succ_inj, hij_eq, false_and, ↓reduceIte] at hij ⊢; exact hij

/-- In any Galilean-adapted basis `(e₀, e₁, …, eₙ)`, the spatial cometric has components
`h(eᵃ, eᵇ) = diag(0, Iₙ)`. -/
theorem GalileanManifold.h_adapted {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
    (G : GalileanManifold I M o) {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) (a b : Fin (n + 1)) :
    G.h x (ManifoldFrame.continuousDualBasis e a) (ManifoldFrame.continuousDualBasis e b) =
      if a = b ∧ a ≠ 0 then 1 else 0 :=
  he.2.2 a b

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma spatial_cotangent_orthonormal {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {m : ℕ}
    (hfinV : Module.finrank ℝ V = m + 1 + 1)
    (B : (V →L[ℝ] ℝ) →L[ℝ] (V →L[ℝ] ℝ) →L[ℝ] ℝ) (B_symm : ∀ α β, B α β = B β α)
    (e₀ : V) (α₀ : V →L[ℝ] ℝ) (hα₀ : α₀ e₀ = 1)
    (hB_pos : ∀ α : V →L[ℝ] ℝ, α e₀ = 0 → α ≠ 0 → 0 < B α α) :
    ∃ η : Fin (m + 1) → (V →L[ℝ] ℝ),
      (∀ i, η i e₀ = 0) ∧ (∀ i j, B (η i) (η j) = if i = j then 1 else 0) := by
  let ev₀ : (V →L[ℝ] ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun α ↦ α e₀, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let S : Submodule ℝ (V →L[ℝ] ℝ) := LinearMap.ker ev₀
  have hS_pos : ∀ α : S, α ≠ 0 → 0 < B α.val α.val := fun α hα ↦
    hB_pos α.val α.property fun h0 ↦ hα (Subtype.ext h0)
  have hfinDual : Module.finrank ℝ (V →L[ℝ] ℝ) = m + 1 + 1 := by
    rw [(clmLinearEquiv V).finrank_eq, Module.finrank_linearMap_self, hfinV]
  have hfinS : Module.finrank ℝ S = m + 1 := by
    have hrange : LinearMap.range ev₀ = ⊤ := eq_top_iff.mpr fun r _ ↦ ⟨r • α₀, by
      change (r • α₀) e₀ = r; rw [smul_apply, smul_eq_mul, hα₀, mul_one]⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker ev₀
    rw [hrange, finrank_top, hfinDual] at hrk
    change Module.finrank ℝ ℝ + Module.finrank ℝ S = m + 1 + 1 at hrk
    rw [Module.finrank_self] at hrk; omega
  let instAdd : AddCommGroup (SpatialCotangent S) := inferInstanceAs (AddCommGroup S)
  let instMod : Module ℝ (SpatialCotangent S) := inferInstanceAs (Module ℝ S)
  let core : @InnerProductSpace.Core ℝ (SpatialCotangent S) _ instAdd instMod :=
    { inner := fun α β ↦ B α.val β.val
      conj_inner_symm := fun α β ↦ by simp [B_symm α.val β.val]
      re_inner_nonneg := fun α ↦ by
        by_cases hα : α = 0
        · subst hα; change 0 ≤ B (0 : V →L[ℝ] ℝ) 0; simp
        · exact (hS_pos α hα).le
      add_left := fun α β γ ↦ by
        change B (α.val + β.val) γ.val = B α.val γ.val + B β.val γ.val; rw [map_add, add_apply]
      smul_left := fun α β r ↦ by
        change B (r • α.val) β.val = r * B α.val β.val; rw [map_smul, smul_apply, smul_eq_mul]
      definite := fun α hα ↦ by by_contra hne; exact (hS_pos α hne).ne' hα }
  let instNorm : NormedAddCommGroup (SpatialCotangent S) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (SpatialCotangent S) _ instAdd instMod core
  let instInner : @InnerProductSpace ℝ (SpatialCotangent S) _ instNorm.toSeminormedAddCommGroup :=
    @InnerProductSpace.ofCore ℝ (SpatialCotangent S) _ instAdd instMod core.toCore
  let toSub : @LinearEquiv ℝ ℝ _ _ (RingHom.id ℝ) (RingHom.id ℝ) _ _ (SpatialCotangent S) S
      instNorm.toAddCommMonoid inferInstance instInner.toModule inferInstance :=
    { toFun := fun α ↦ α, invFun := fun α ↦ α, left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hfinS' : @Module.finrank ℝ (SpatialCotangent S) _
      instNorm.toAddCommMonoid instInner.toModule = m + 1 := toSub.finrank_eq.trans hfinS
  let instFin : @FiniteDimensional ℝ (SpatialCotangent S) _
      instNorm.toAddCommGroup instInner.toModule := toSub.symm.finiteDimensional
  let ob : OrthonormalBasis (Fin (m + 1)) ℝ (SpatialCotangent S) :=
    (@stdOrthonormalBasis ℝ _ (SpatialCotangent S) instNorm instInner instFin).reindex
      (finCongr hfinS')
  refine ⟨fun i ↦ (ob i : S).val, fun i ↦ (ob i : S).property, fun i j ↦ ?_⟩
  exact @orthonormal_iff_ite ℝ (SpatialCotangent S) _
    instNorm.toSeminormedAddCommGroup instInner (Fin (m + 1)) _ ob |>.mp ob.orthonormal i j

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private lemma orient_basis_or_flip {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] {m : ℕ} (hfinV : Module.finrank ℝ V = m + 1 + 1)
    (eRaw : Basis (Fin (m + 1 + 1)) ℝ V) (orTarget : _root_.Orientation ℝ V (Fin (m + 1 + 1))) :
    ∃ (ε : ℝ) (e : Basis (Fin (m + 1 + 1)) ℝ V), ε * ε = 1 ∧ e.orientation = orTarget ∧
      (∀ a, e a = (if a = Fin.succ 0 then ε else 1) • eRaw a) ∧
      (∀ a v, e.repr v a = (if a = Fin.succ 0 then ε else 1) * eRaw.repr v a) := by
  classical
  let ε : ℝ := if eRaw.orientation = orTarget then 1 else -1
  have hε_ne : ε ≠ 0 := by dsimp only [ε]; split_ifs <;> norm_num
  have hε_sq : ε * ε = 1 := by dsimp only [ε]; split_ifs <;> norm_num
  let u : Fin (m + 1 + 1) → ℝˣ := fun a ↦ if a = Fin.succ 0 then Units.mk0 ε hε_ne else 1
  let e : Basis (Fin (m + 1 + 1)) ℝ V := eRaw.unitsSMul u
  have he_apply (a) : e a = (if a = Fin.succ 0 then ε else 1) • eRaw a := by
    dsimp only [e, u]; rw [Basis.unitsSMul_apply]; split_ifs <;> rfl
  have hrepr (a v) : e.repr v a = (if a = Fin.succ 0 then ε else 1) * eRaw.repr v a := by
    dsimp only [e, u]; rw [Basis.repr_unitsSMul]
    split_ifs <;> simp [Units.smul_def, Units.val_inv_eq_inv_val, inv_eq_of_mul_eq_one_right hε_sq]
  have hor : e.orientation = orTarget := by
    have hmat_det : (eRaw.toMatrix e).det = ε := by
      have hdiag : eRaw.toMatrix e =
          Matrix.diagonal (fun a : Fin (m + 1 + 1) ↦ if a = Fin.succ 0 then ε else 1) := by
        ext i j; rw [Basis.toMatrix_apply, he_apply j, map_smul, smul_apply, smul_eq_mul,
          Basis.repr_self, Matrix.diagonal_apply]
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij, Finsupp.single_eq_of_ne hij]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_eq_single (Fin.succ 0)]
      · simp
      · intro b _ hb; exact ite_eq_right_iff.mpr fun h ↦ absurd h hb
      · intro h0; exact absurd (Finset.mem_univ (Fin.succ 0)) h0
    by_cases hsame : eRaw.orientation = orTarget
    · have hε1 : ε = 1 := ite_eq_left_iff.mpr fun h ↦ absurd hsame h
      exact ((eRaw.orientation_eq_iff_det_pos e).mpr
        (by rw [eRaw.det_apply, hmat_det, hε1]; exact zero_lt_one)).symm.trans hsame
    · have hεm1 : ε = -1 := ite_eq_right_iff.mpr fun h ↦ absurd h hsame
      have hne : eRaw.orientation ≠ e.orientation := fun heq ↦ by
        rw [eRaw.orientation_eq_iff_det_pos e, eRaw.det_apply, hmat_det,
          hεm1] at heq; norm_num at heq
      rcases Orientation.eq_or_eq_neg eRaw.orientation orTarget
        (by rw [Nat.card_fin, hfinV]) with h1 | h2
      · exact absurd h1 hsame
      · exact (Orientation.eq_or_eq_neg e.orientation orTarget
          (by rw [Nat.card_fin, hfinV])).resolve_right (fun h4 ↦ hne (h2.trans h4.symm))
  exact ⟨ε, e, hε_sq, hor, he_apply, hrepr⟩

private lemma exists_adaptedBasis_ofPosSemidef {m : ℕ}
    (o : Manifold.Orientation I M (Fin (m + 1 + 1)))
    (xi : SmoothForm I M ℝ 1) (xi_ne_zero : ∀ x : M, xi.val x ≠ 0)
    (h : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (h_symm : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ), h x α β = h x β α)
    (h_ker_xi : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ), h x (covectorOfOneForm (xi.val x)) α = 0)
    (h_pos : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
      ¬ (∀ v : TangentSpace I x, xi.val x ![v] = 0 → α v = 0) → 0 < h x α α) (x : M) :
    ∃ e : Basis (Fin (m + 1 + 1)) ℝ (TangentSpace I x), IsGalileanAdaptedBasisAt xi h o x e := by
  let V := TangentSpace I x
  have hfinV : Module.finrank ℝ V = m + 1 + 1 := by
    have heq : Module.finrank ℝ V = Module.finrank ℝ E :=
      ((trivializationAt E (TangentSpace I) x).continuousLinearEquivAt ℝ x
        (FiberBundle.mem_baseSet_trivializationAt' x)).toLinearEquiv.finrank_eq
    exact heq.trans (o.card_eq.symm.trans (Fintype.card_fin (m + 1 + 1)))
  have hxi_cov_ne : covectorOfOneForm (xi.val x) ≠ 0 := fun h0 ↦ xi_ne_zero x <| by
    ext w; rw [show w = ![w 0] from funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl,
      ← covectorOfOneForm_apply]; exact DFunLike.congr_fun h0 (w 0)
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : V, covectorOfOneForm (xi.val x) w₀ ≠ 0 := by
    by_contra! hall; exact hxi_cov_ne (ContinuousLinearMap.ext hall)
  let e₀ : V := (covectorOfOneForm (xi.val x) w₀)⁻¹ • w₀
  have he₀ : covectorOfOneForm (xi.val x) e₀ = 1 := by
    rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw₀]
  have he₀' : xi.val x ![e₀] = 1 := by rwa [← covectorOfOneForm_apply]
  have hS_pos : ∀ α : V →L[ℝ] ℝ, α e₀ = 0 → α ≠ 0 → 0 < h x α α := fun α hαe₀ hα ↦
    h_pos x α fun hall ↦ hα (ContinuousLinearMap.ext fun v ↦ by
      have hker : xi.val x ![v - xi.val x ![v] • e₀] = 0 := by
        rw [← covectorOfOneForm_apply, map_sub, map_smul, smul_eq_mul,
          covectorOfOneForm_apply, covectorOfOneForm_apply, he₀', mul_one, sub_self]
      have h0 := hall (v - xi.val x ![v] • e₀) hker
      rwa [map_sub, map_smul, smul_eq_mul, hαe₀, mul_zero, sub_zero] at h0)
  obtain ⟨η, hη_ker, hη_ortho⟩ :=
    spatial_cotangent_orthonormal hfinV (h x) (h_symm x) e₀
      (covectorOfOneForm (xi.val x)) he₀ hS_pos
  let θ : Fin (m + 1 + 1) → (V →L[ℝ] ℝ) := Fin.cases (covectorOfOneForm (xi.val x)) η
  have hθ_li : LinearIndependent ℝ θ := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hc0 : c 0 = 0 := by
      have hev := DFunLike.congr_fun hc e₀; rw [Fin.sum_univ_succ] at hev
      simp only [θ, Fin.cases_zero, Fin.cases_succ, add_apply, smul_apply, smul_eq_mul, he₀,
        mul_one, zero_apply] at hev
      have hrest : (∑ i : Fin (m + 1), c i.succ • η i) e₀ = 0 := by
        simp only [sum_apply, smul_apply, smul_eq_mul]
        exact Finset.sum_eq_zero fun i _ ↦ by rw [hη_ker i, mul_zero]
      linarith
    have hrest : ∑ i : Fin (m + 1), c i.succ • η i = 0 := by
      ext v; have hev := DFunLike.congr_fun hc v
      rw [Fin.sum_univ_succ, hc0, zero_smul, zero_add] at hev; simpa [θ] using hev
    have hci (i : Fin (m + 1)) : c i.succ = 0 := by
      have hi := congrArg (fun φ ↦ h x (η i) φ) hrest
      rw [map_sum, map_zero] at hi; simp_rw [map_smul, smul_eq_mul, hη_ortho] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji; simp [Ne.symm hji]
      · intro hi_mem; exact absurd (Finset.mem_univ i) hi_mem
    exact fun a ↦ Fin.cases hc0 hci a
  have hfinDual : Module.finrank ℝ (V →L[ℝ] ℝ) = Fintype.card (Fin (m + 1 + 1)) := by
    rw [(clmLinearEquiv V).finrank_eq, Module.finrank_linearMap_self, hfinV, Fintype.card_fin]
  let θB : Basis (Fin (m + 1 + 1)) ℝ (V →L[ℝ] ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hθ_li hfinDual.symm
  let evalEquiv : V ≃ₗ[ℝ] ((V →L[ℝ] ℝ) →ₗ[ℝ] ℝ) :=
    (Module.evalEquiv ℝ V).trans (LinearEquiv.congrLeft ℝ ℝ (clmLinearEquiv V).symm)
  let eRaw : Basis (Fin (m + 1 + 1)) ℝ V := θB.dualBasis.map evalEquiv.symm
  have hθB (c) : θB c = θ c := by dsimp only [θB]; rw [coe_basisOfLinearIndependentOfCardEqFinrank]
  have hpair (a b) : θB a (eRaw b) = if a = b then 1 else 0 := by
    have h1 : evalEquiv (eRaw b) (θB a) = θB.dualBasis b (θB a) := by
      dsimp only [eRaw]; rw [Basis.map_apply, evalEquiv.apply_symm_apply]
    change θB a (eRaw b) = _ at h1; rw [h1, Basis.dualBasis_apply_self]
  have hdual_eq (a) : ManifoldFrame.continuousDualBasis eRaw a = θB a := by
    ext v; conv_rhs => rw [← eRaw.sum_repr v, map_sum]
    rw [ManifoldFrame.continuousDualBasis_apply, Finset.sum_eq_single a]
    · simp [hpair a a]
    · intro b _ hba; simp [hpair a b, Ne.symm hba]
    · intro ha; exact absurd (Finset.mem_univ a) ha
  obtain ⟨ε, e, hε_sq, hor, he_apply, hrepr⟩ := orient_basis_or_flip hfinV eRaw (o.orientationAt x)
  have hdual_e (a) :
      ManifoldFrame.continuousDualBasis e a = (if a = Fin.succ 0 then ε else 1) • θB a := by
    ext v; rw [ManifoldFrame.continuousDualBasis_apply, smul_apply, smul_eq_mul,
      ← hdual_eq a, ManifoldFrame.continuousDualBasis_apply, hrepr a v]
  refine ⟨e, hor, ?_, ?_⟩
  · intro a; rw [he_apply a, ← covectorOfOneForm_apply, map_smul, smul_eq_mul,
      show covectorOfOneForm (xi.val x) = θB 0 from by rw [hθB]; rfl, hpair 0 a]
    by_cases ha0 : a = 0
    · subst ha0; simp
    · rcases ne_or_eq a (Fin.succ 0) with h1 | h2 <;> simp [Ne.symm ha0, *]
  · intro a b; rw [hdual_e a, hdual_e b]
    simp only [map_smul, smul_apply, smul_eq_mul, hθB]
    refine Fin.cases ?_ (fun i ↦ ?_) a <;> refine Fin.cases ?_ (fun j ↦ ?_) b
    · simp [θ, h_ker_xi x]
    · simp [θ, h_ker_xi x]
    · rw [h_symm x]; simp [θ, h_ker_xi x]
    · simp only [θ, Fin.cases_succ, Fin.succ_inj]; rw [hη_ortho i j]
      by_cases hi0 : i = 0
      · subst hi0; by_cases hj0 : j = 0 <;> simp [hj0, eq_comm, hε_sq]
      · by_cases hj0 : j = 0 <;> simp [hi0, hj0]

/-- Construct an oriented Galilean manifold `(M, ξ, h, o)` of dimension `1 + (m + 1)` from a
nowhere-vanishing smooth clock `1`-form `ξ` and a smooth symmetric type-`(2, 0)` tensor field `h`
with `h(ξ, ·) = 0` that is positive definite on cotangent vectors not proportional to `ξ`. -/
def GalileanManifold.ofPosSemidef {m : ℕ}
    (o : Manifold.Orientation I M (Fin (m + 1 + 1)))
    (xi : SmoothForm I M ℝ 1) (xi_ne_zero : ∀ x : M, xi.val x ≠ 0)
    (h : ∀ x : M, (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] (TangentSpace I x →L[ℝ] ℝ) →L[ℝ] ℝ)
    (h_symm : ∀ (x : M) (α β : TangentSpace I x →L[ℝ] ℝ), h x α β = h x β α)
    (h_smooth : ∀ (x₀ : M) (b : Basis (Fin (m + 1 + 1)) ℝ E) (i j : Fin (m + 1 + 1)),
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
          (Classical.propDecidable _)
          (fun hy ↦ h y (ManifoldFrame.continuousDualBasis
              ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) i)
            (ManifoldFrame.continuousDualBasis
              ((trivializationAt E (TangentSpace I) x₀).basisAt b hy) j))
          (fun _ ↦ 0)) x₀)
    (h_ker_xi : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
      h x ((ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)).symm
        (xi.val x)) α = 0)
    (h_pos : ∀ (x : M) (α : TangentSpace I x →L[ℝ] ℝ),
      ¬ (∀ v : TangentSpace I x, xi.val x ![v] = 0 → α v = 0) → 0 < h x α α) :
    GalileanManifold I M o where
  xi := xi; xi_ne_zero := xi_ne_zero; h := h; h_symm := h_symm; h_smooth := h_smooth
  h_ker_xi := h_ker_xi
  exists_adaptedBasis := exists_adaptedBasis_ofPosSemidef o xi xi_ne_zero h h_symm h_ker_xi h_pos

end GalileanManifoldDef

namespace GalileanManifold

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [FiniteDimensional ℝ E] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {o : Manifold.Orientation I M (Fin (n + 1))}
  (G : GalileanManifold I M o)

/-- The canonical top-degree alternating form `ω_x = e⁰ ∧ e¹ ∧ ⋯ ∧ eⁿ` at `x ∈ M`, defined via any
right-handed adapted basis `e` at `x`. -/
def volumeFormAt (x : M) : TangentSpace I x [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ManifoldFrame.volumeForm (G.exists_adaptedBasis x).choose

/-- `volumeFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem volumeFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    G.volumeFormAt x = ManifoldFrame.volumeForm e := by
  have hA := (isGalileanAdaptedBasisAt_iff_changeOfBasis
    (G.exists_adaptedBasis x).choose_spec e).mp he
  rw [volumeFormAt, ManifoldFrame.volumeForm_changeOfBasis _ e, isGalileanGroupMatrix_det hA,
    inv_one, one_smul]

/-- `volumeFormAt` vanishes nowhere on `M`. -/
theorem volumeFormAt_ne_zero (x : M) : G.volumeFormAt x ≠ 0 := ManifoldFrame.volumeForm_ne_zero _

/-- The canonical dual top-degree alternating form representing the top polyvector
`ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` at `x ∈ M`. -/
def dualTopFormAt (x : M) : (TangentSpace I x →L[ℝ] ℝ) [⋀^Fin (n + 1)]→L[ℝ] ℝ :=
  ManifoldFrame.dualTopForm (G.exists_adaptedBasis x).choose

/-- `dualTopFormAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem dualTopFormAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    G.dualTopFormAt x = ManifoldFrame.dualTopForm e := by
  have hA := (isGalileanAdaptedBasisAt_iff_changeOfBasis
    (G.exists_adaptedBasis x).choose_spec e).mp he
  rw [dualTopFormAt, ManifoldFrame.dualTopForm_changeOfBasis _ e, isGalileanGroupMatrix_det hA,
    one_smul]

/-- The canonical top-degree polyvector `ω̃_x = e₀ ∧ e₁ ∧ ⋯ ∧ eⁿ` in `⋀[ℝ]^{n+1} T_x M`. -/
def topPolyvectorAt (x : M) : ⋀[ℝ]^(n + 1) (TangentSpace I x) :=
  ManifoldFrame.topPolyvector (G.exists_adaptedBasis x).choose

/-- `topPolyvectorAt` is independent of the choice of right-handed adapted basis at `x`. -/
theorem topPolyvectorAt_eq_of_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) :
    G.topPolyvectorAt x = ManifoldFrame.topPolyvector e := by
  have hA := (isGalileanAdaptedBasisAt_iff_changeOfBasis
    (G.exists_adaptedBasis x).choose_spec e).mp he
  rw [topPolyvectorAt, ManifoldFrame.topPolyvector_changeOfBasis _ e, isGalileanGroupMatrix_det hA,
    one_smul]

private lemma volumeFormAt_adjugate_sq_eq {x₀ y : M} {b : Basis (Fin (n + 1)) ℝ E}
    (hy : y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet) (a₀ : Fin (n + 1)) :
    let e₀ := trivializationAt E (TangentSpace I) x₀
    let Hmat : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.of fun i j ↦
        G.h y (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) i)
          (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) j)
    Hmat.adjugate a₀ a₀ * (G.volumeFormAt y (e₀.basisAt b hy)) ^ 2 =
      (G.xi.val y ![e₀.basisAt b hy a₀]) ^ 2 := by
  intro e₀ Hmat
  let fy := e₀.basisAt b hy; let gy := (G.exists_adaptedBasis y).choose
  have hgy : IsGalileanAdaptedBasisAt G.xi G.h o y gy := (G.exists_adaptedBasis y).choose_spec
  let Cmat := fy.toMatrix gy; let Amat := gy.toMatrix fy
  have hCA : Cmat * Amat = 1 := fy.toMatrix_mul_toMatrix_flip gy
  have hCunit : IsUnit Cmat.det := by rw [← fy.det_apply]; exact fy.isUnit_det gy
  have hφy : G.volumeFormAt y (e₀.basisAt b hy) = Amat.det := by
    rw [G.volumeFormAt_eq_of_adapted hgy, ManifoldFrame.volumeForm_apply]
  have huy : G.xi.val y ![e₀.basisAt b hy a₀] = Amat 0 a₀ :=
    xi_apply_eq_repr_zero (G.xi.val y) gy hgy.2.1 (fy a₀)
  let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.diagonal fun a : Fin (n + 1) ↦ if a = 0 then 0 else 1
  have hHmat : Hmat = Cmat * D * Cmatᵀ := by
    ext i j; change G.h y (ManifoldFrame.continuousDualBasis fy i)
      (ManifoldFrame.continuousDualBasis fy j) = (Cmat * D * Cmatᵀ) i j
    rw [ManifoldFrame.continuousDualBasis_changeOfBasis gy fy i,
      ManifoldFrame.continuousDualBasis_changeOfBasis gy fy j,
      adapted_dual_bilinear_sum (G.h y) gy hgy.2.2 (fun r ↦ Cmat i r) (fun s ↦ Cmat j s)]
    symm; rw [Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [D, Matrix.mul_diagonal, Matrix.transpose_apply, ↓reduceIte, zero_mul, zero_add,
      Fin.succ_ne_zero, one_mul, mul_comm]
  have hCA_det : Cmat.det * Amat.det = 1 := by rw [← Matrix.det_mul, hCA, Matrix.det_one]
  rw [show Hmat.adjugate a₀ a₀ = (Cmat.det) ^ 2 * (Amat 0 a₀) ^ 2 by
      rw [hHmat]; simpa [Matrix.inv_eq_right_inv hCA] using
        ManifoldFrame.adjugate_diag_entry_eq Cmat hCunit a₀, hφy, huy]
  nlinarith [sq_nonneg (Cmat.det * Amat.det), sq_nonneg (Amat 0 a₀),
    show Cmat.det ^ 2 * Amat 0 a₀ ^ 2 * Amat.det ^ 2 = (Cmat.det * Amat.det) ^ 2 * Amat 0 a₀ ^ 2
      from by ring, show (Cmat.det * Amat.det) ^ 2 = 1 from by rw [hCA_det, one_pow]]

/-- Smoothness of the canonical Galilean top-degree form `volumeFormAt`. -/
theorem isSmoothForm_volumeFormAt : IsSmoothForm I ∞ G.volumeFormAt := by
  classical
  rw [isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply]
  intro x₀ v
  let e₀ := trivializationAt E (TangentSpace I) x₀
  let b := Module.finBasisOfFinrankEq ℝ E (o.card_eq.symm.trans (Fintype.card_fin (n + 1)))
  let c : ℝ := (Matrix.of fun i j : Fin (n + 1) ↦ b.repr (v j) i).det
  let φ : M → ℝ := fun y ↦ if hy : y ∈ e₀.baseSet then G.volumeFormAt y (e₀.basisAt b hy) else 0
  have heq_ev : (fun y ↦ G.volumeFormAt y (e₀.symmL ℝ y ∘ v)) =ᶠ[𝓝 x₀] fun y ↦ c * φ y := by
    filter_upwards [e₀.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀)]
      with y hy
    have hbas (j) : e₀.symmL ℝ y (v j) = ∑ i, b.repr (v j) i • (e₀.basisAt b hy i) := by
      conv_lhs => rw [← b.sum_repr (v j)]
      rw [map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, TauCeti.Manifold.basisAt_apply]
    have hev := AlternatingMap.congr_fun
      (AlternatingMap.eq_smul_basis_det (e₀.basisAt b hy) (G.volumeFormAt y).toAlternatingMap)
      (e₀.symmL ℝ y ∘ v)
    change G.volumeFormAt y (e₀.symmL ℝ y ∘ v) =
      (G.volumeFormAt y (e₀.basisAt b hy)) * (e₀.basisAt b hy).det (e₀.symmL ℝ y ∘ v) at hev
    rw [hev, Basis.det_apply, show φ y = G.volumeFormAt y (e₀.basisAt b hy) from
      dite_eq_left_of_eq_true (eq_true hy), mul_comm]
    congr 2; ext i j; simp only [Matrix.of_apply]
    rw [Basis.toMatrix_apply, Function.comp_apply, hbas j]
    exact congrFun (Basis.repr_sum_self (e₀.basisAt b hy) (fun k ↦ b.repr (v j) k)) i
  suffices hφ : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x₀ from
    (contMDiffAt_const.mul hφ).congr_of_eventuallyEq heq_ev
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  let f₀ := e₀.basisAt b hx₀
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : Fin (n + 1), G.xi.val x₀ ![f₀ a₀] ≠ 0 := by
    by_contra! hzero; apply G.xi_ne_zero x₀; ext w
    rw [show w = ![w 0] from funext fun i ↦ by rw [Subsingleton.elim i 0]; rfl]
    change G.xi.val x₀ ![w 0] = 0; rw [← covectorOfOneForm_apply, ← f₀.sum_repr (w 0), map_sum]
    exact Finset.sum_eq_zero fun a _ ↦ by
      rw [map_smul, smul_eq_mul, covectorOfOneForm_apply, hzero a, mul_zero]
  let u : M → ℝ := fun y ↦ if hy : y ∈ e₀.baseSet then G.xi.val y ![e₀.basisAt b hy a₀] else 0
  let Hmat : M → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := fun y ↦ Matrix.of fun i j ↦
    if hy : y ∈ e₀.baseSet then G.h y (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) i)
      (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) j) else 0
  let adjEntry : M → ℝ := fun y ↦ (Hmat y).adjugate a₀ a₀
  have hu_smooth : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x₀ := by
    refine ((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
      G.xi.isSmoothForm) x₀ (fun _ ↦ b a₀)).congr_of_eventuallyEq ?_
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
    rw [show u y = G.xi.val y ![e₀.basisAt b hy a₀] from dite_eq_left_of_eq_true (eq_true hy)]
    exact congrArg (G.xi.val y) (funext fun k ↦ by
      fin_cases k; exact TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) a₀)
  have h_sq_on (y : M) (hy : y ∈ e₀.baseSet) : adjEntry y * (φ y) ^ 2 = (u y) ^ 2 := by
    have hHmat_eq : Hmat y = Matrix.of fun i j ↦
        G.h y (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) i)
          (ManifoldFrame.continuousDualBasis (e₀.basisAt b hy) j) := by ext i j; simp [Hmat, hy]
    dsimp only [adjEntry]
    rw [hHmat_eq, show φ y = G.volumeFormAt y (e₀.basisAt b hy) from
        dite_eq_left_of_eq_true (eq_true hy),
      show u y = G.xi.val y ![e₀.basisAt b hy a₀] from dite_eq_left_of_eq_true (eq_true hy)]
    exact G.volumeFormAt_adjugate_sq_eq hy a₀
  have hu₀ : u x₀ ≠ 0 := by
    rwa [show u x₀ = G.xi.val x₀ ![f₀ a₀] from dite_eq_left_of_eq_true (eq_true hx₀)]
  have hadj₀ : 0 < adjEntry x₀ := by
    have hsq0 := h_sq_on x₀ hx₀
    have hφ0_ne : φ x₀ ≠ 0 :=
      fun h0 ↦ by rw [h0] at hsq0; norm_num at hsq0; exact (sq_pos_of_ne_zero hu₀).ne hsq0
    nlinarith [sq_pos_of_ne_zero hφ0_ne, sq_pos_of_ne_zero hu₀]
  have hpos_iff (z : M) (hz : z ∈ e₀.baseSet) :
      0 < φ z ↔ e₀.mapOrientation (Fin (n + 1)) hz (o.orientationAt z) = b.orientation := by
    let gz := (G.exists_adaptedBasis z).choose; have hgz := (G.exists_adaptedBasis z).choose_spec
    have hφz : φ z = (gz.toMatrix (e₀.basisAt b hz)).det := by
      rw [show φ z = G.volumeFormAt z (e₀.basisAt b hz) from dite_eq_left_of_eq_true (eq_true hz),
        G.volumeFormAt_eq_of_adapted hgz, ManifoldFrame.volumeForm_apply]
    rw [hφz, ← gz.det_apply, ← gz.orientation_eq_iff_det_pos (e₀.basisAt b hz), hgz.1]
    dsimp only [Trivialization.basisAt]; rw [← e₀.mapOrientation_eq_orientation_iff hz]
  have hsign_ev : ∀ᶠ y in 𝓝 x₀, (0 < φ y ↔ 0 < φ x₀) := by
    have hmap_ev := o.toVectorBundleOrientation.eventually_mapOrientation_eq o.card_eq e₀ hx₀
    filter_upwards [e₀.open_baseSet.mem_nhds hx₀, hmap_ev] with y hy hmapy
    have hmapy' := hmapy hy; simp only [Manifold.Orientation.toVectorBundleOrientation_apply]
      at hmapy'; rw [hpos_iff y hy, hpos_iff x₀ hx₀, hmapy']
  exact ManifoldFrame.contMDiffAt_of_sq_eq_div hu_smooth
    (ManifoldFrame.contMDiffAt_adjugate_diag (fun i j ↦ G.h_smooth x₀ b i j) a₀) hu₀ hadj₀
    (by filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy; exact h_sq_on y hy) hsign_ev

/-- The canonical global volume `(n + 1)`-form `ω` of the oriented Galilean manifold
`(M, ξ, h, o)`. -/
def volumeForm : SmoothForm I M ℝ (n + 1) :=
  ⟨G.volumeFormAt, G.isSmoothForm_volumeFormAt.mem_smoothBundleForms⟩

@[simp]
theorem coe_volumeForm : (G.volumeForm : RoughForm I M ℝ (n + 1)) = G.volumeFormAt := by
  simp [volumeForm]

/-- The orientation induced by the nowhere-vanishing canonical Galilean volume form `ω` agrees
with `o`. -/
theorem orientation_ofTopForm_volumeForm :
    Manifold.Orientation.ofTopForm (o.card_eq.symm.trans (Fintype.card_fin (n + 1)))
      G.volumeFormAt (G.isSmoothForm_volumeFormAt.of_le (by simp))
      G.volumeFormAt_ne_zero = o := by
  ext x; let gx := (G.exists_adaptedBasis x).choose
  have hgx : IsGalileanAdaptedBasisAt G.xi G.h o x gx := (G.exists_adaptedBasis x).choose_spec
  rw [← hgx.1, Eq.comm, Manifold.Orientation.orientation_eq_orientationAt_ofTopForm_iff,
    G.volumeFormAt_eq_of_adapted hgx, ManifoldFrame.volumeForm_apply_self]; exact zero_lt_one

/-- The derived canonical type-`(0, 2)` tensor field `k := ξ ⊗ ξ` on a Galilean manifold. -/
def kTensor (x : M) (v w : TangentSpace I x) : ℝ := G.xi.val x ![v] * G.xi.val x ![w]

/-- In any Galilean-adapted basis `(e₀, e₁, …, eₙ)`, `k(eₐ, e_b) = diag(1, 0, …, 0)`. -/
theorem kTensor_adapted {x : M} {e : Basis (Fin (n + 1)) ℝ (TangentSpace I x)}
    (he : IsGalileanAdaptedBasisAt G.xi G.h o x e) (a b : Fin (n + 1)) :
    G.kTensor x (e a) (e b) = if a = 0 ∧ b = 0 then 1 else 0 := by
  simp only [kTensor, he.2.1]; by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb]

/-- Smoothness of the canonical type-`(0, 2)` tensor field `k = ξ ⊗ ξ` in local tangent
trivializations. -/
theorem kTensor_smooth (x₀ : M) (b : Basis (Fin (n + 1)) ℝ E) (i j : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ @dite ℝ (y ∈ (trivializationAt E (TangentSpace I) x₀).baseSet)
      (Classical.propDecidable _)
      (fun hy ↦ G.kTensor y ((trivializationAt E (TangentSpace I) x₀).basisAt b hy i)
        ((trivializationAt E (TangentSpace I) x₀).basisAt b hy j)) (fun _ ↦ 0)) x₀ := by
  let e₀ := trivializationAt E (TangentSpace I) x₀
  have hx₀ : x₀ ∈ e₀.baseSet := FiberBundle.mem_baseSet_trivializationAt' x₀
  have hcomp (r : Fin (n + 1)) :
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ G.xi.val y ![e₀.symmL ℝ y (b r)]) x₀ :=
    ((isSmoothForm_iff_forall_contMDiffAt_trivializationAt_apply.mp
      G.xi.isSmoothForm) x₀ (fun _ ↦ b r)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦
        congrArg (G.xi.val y) (funext fun k ↦ by fin_cases k; rfl))
  refine ((hcomp i).mul (hcomp j)).congr_of_eventuallyEq ?_
  filter_upwards [e₀.open_baseSet.mem_nhds hx₀] with y hy
  rw [dite_eq_left_of_eq_true (eq_true hy)]
  change G.xi.val y ![e₀.basisAt b hy i] * G.xi.val y ![e₀.basisAt b hy j] =
    G.xi.val y ![e₀.symmL ℝ y (b i)] * G.xi.val y ![e₀.symmL ℝ y (b j)]
  rw [TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) i,
    TauCeti.Manifold.basisAt_apply (e := e₀) (b := b) (hx := hy) j]

end GalileanManifold

end DifferentialGeometry
