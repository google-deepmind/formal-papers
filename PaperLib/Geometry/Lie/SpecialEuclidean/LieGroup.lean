module

public import PaperLib.Geometry.Lie.SpecialEuclidean.LieAlgebra
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Subgroup.Embedded

import PaperLib.Geometry.Lie.SpecialEuclidean.Topology
import TauCeti.Geometry.Lie.Subgroup.Differential
import TauCeti.Geometry.Lie.Subgroup.Units
import TauCeti.Geometry.Manifold.Algebra.LieGroup

/-!
# Lie Group Structure, Lie Algebra Identification, and Adjoint Action on `SE(n)`

This module equips `Matrix.specialEuclideanSubgroup n` with its embedded real Lie group structure
from Cartan's closed-subgroup theorem (`TauCeti.Lie.EmbeddedLieSubgroupData.ofIsClosed`),
identifies its abstract Lie algebras `LeftInvariantDerivation` and `GroupLieAlgebra` with
`LieAlgebra.SpecialEuclidean.se n`, and computes the group adjoint representation
$\mathrm{Ad}_{(Q, v)}(A, w) = (Q A Q^\top,\; Q w - (Q A Q^\top) v)$ in homogeneous coordinates
and through `TauCeti.Lie.Ad` / `TauCeti.Lie.adjointContinuousLinearMap`.

## Main declarations

* `Matrix.specialEuclideanModel`,
  `Matrix.specialEuclideanModelEquivSE`,
  `Matrix.specialEuclideanEmbeddedLieSubgroupData`,
  `Matrix.instChartedSpaceSpecialEuclideanSubgroup`,
  `Matrix.instLieGroupSpecialEuclideanSubgroup`.
* `Matrix.unitsLieAlgebraLieEquiv_symm_mem_specialEuclidean_iff`,
  `Matrix.lieSubalgebraOfSpecialEuclideanLieEquiv`,
  `Matrix.specialEuclideanLieEquiv`,
  `Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv`,
  `Matrix.coe_specialEuclideanLieExp`,
  `Matrix.coe_specialEuclideanLieExp_symm`.
* `Matrix.affineHomogeneousMatrix_mul_affineLieMatrix_mul_inv`,
  `LieAlgebra.SpecialEuclidean.seAd`,
  `Matrix.specialEuclideanLieEquiv_Ad`,
  `Matrix.specialEuclideanSubgroupLieAlgebraLieEquiv_adjointContinuousLinearMap`.

## References

* A. Sanand Amita Dilip, Chirayu D. Athalye, *Structural Controllability of Bilinear Systems on
  $\mathbb{SE(n)}$*, arXiv:2310.00589 (2023) (source licensed under CC BY 4.0).
-/

public section

open Matrix Manifold PaperLib
open scoped ContDiff Manifold Matrix

noncomputable section

namespace Matrix

open PaperLib.Matrix

section AdjointMatrix

variable {n : ℕ}

/-- Conjugation formula in homogeneous matrix coordinates:
$\begin{bmatrix} Q & v \\ 0 & 1 \end{bmatrix} \begin{bmatrix} A & w \\ 0 & 0 \end{bmatrix}
\begin{bmatrix} Q^\top & -Q^\top v \\ 0 & 1 \end{bmatrix}
= \begin{bmatrix} Q A Q^\top & Q w - (Q A Q^\top) v \\ 0 & 0 \end{bmatrix}$
for `Q ∈ orthogonalGroup (Fin n) ℝ`. -/
theorem affineHomogeneousMatrix_mul_affineLieMatrix_mul_inv (Q : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    affineHomogeneousMatrix Q v * affineLieMatrix A w *
        affineHomogeneousMatrix Qᵀ (-(Qᵀ *ᵥ v)) =
      affineLieMatrix (Q * A * Qᵀ) (Q *ᵥ w - (Q * A * Qᵀ) *ᵥ v) := by
  have hmul₁ : affineHomogeneousMatrix Q v * affineLieMatrix A w =
      affineLieMatrix (Q * A) (Q *ᵥ w) := by
    ext i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases <;>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mulVec, dotProduct]
  rw [hmul₁]
  ext i j
  cases i using Fin.lastCases with
  | last =>
    cases j using Fin.lastCases <;> simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      simp only [affineLieMatrix_castSucc_last, Matrix.mul_apply, Fin.sum_univ_castSucc,
        affineLieMatrix_castSucc_castSucc, affineHomogeneousMatrix_castSucc_last,
        affineHomogeneousMatrix_last_last, Pi.neg_apply, Pi.sub_apply]
      have hterm : ∑ k : Fin n, (∑ j : Fin n, Q i j * A j k) * -((Qᵀ *ᵥ v) k) =
          -(((Q * A * Qᵀ) *ᵥ v) i) := by
        simp only [mul_neg, Finset.sum_neg_distrib, mulVec, dotProduct, Matrix.mul_apply,
          Matrix.transpose_apply]
        congr 1
        calc
          ∑ k : Fin n, (∑ k₁ : Fin n, Q i k₁ * A k₁ k) * ∑ x : Fin n, Q x k * v x
              = ∑ k : Fin n, ∑ x : Fin n,
                  (∑ k₁ : Fin n, Q i k₁ * A k₁ k) * (Q x k * v x) := by
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [Finset.mul_sum]
          _ = ∑ x : Fin n, ∑ k : Fin n,
                ((∑ k₁ : Fin n, Q i k₁ * A k₁ k) * Q x k) * v x := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
                ring
          _ = ∑ x : Fin n, (∑ k : Fin n, (∑ k₁ : Fin n, Q i k₁ * A k₁ k) * Q x k) * v x := by
                refine Finset.sum_congr rfl fun x _ ↦ ?_
                rw [← Finset.sum_mul]
      rw [hterm, mul_one, neg_add_eq_sub]
    | cast j =>
      simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- Conjugation by an element of `Matrix.specialEuclideanSubgroup n` in
`Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ` on a `affineLieMatrix`. -/
theorem specialEuclidean_conj_affineLieMatrix (g : specialEuclideanSubgroup n)
    (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ) :
    ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * affineLieMatrix A w *
        (((g⁻¹ : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineLieMatrix ((seRot g : Matrix (Fin n) (Fin n) ℝ) * A *
          (seRot g : Matrix (Fin n) (Fin n) ℝ)ᵀ)
        ((seRot g : Matrix (Fin n) (Fin n) ℝ) *ᵥ w -
          ((seRot g : Matrix (Fin n) (Fin n) ℝ) * A *
            (seRot g : Matrix (Fin n) (Fin n) ℝ)ᵀ) *ᵥ seTrans g) := by
  rw [coe_specialEuclideanSubgroup_eq, coe_specialEuclideanSubgroup_inv]
  exact affineHomogeneousMatrix_mul_affineLieMatrix_mul_inv (seRot g).val (seTrans g) A w

end AdjointMatrix

end Matrix

namespace LieAlgebra.SpecialEuclidean

open PaperLib.Matrix PaperLib.LieAlgebra.SpecialEuclidean

attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ}

/-- The adjoint action of `g ∈ SE(n)` on the Lie algebra `se n`, acting by conjugation in
`Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ`. -/
@[expose]
def seAd (g : Matrix.specialEuclideanSubgroup n) : se n ≃ₗ⁅ℝ⁆ se n where
  toFun X :=
    ⟨((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), by
      obtain ⟨A, hA, w, hX⟩ := (mem_se_iff_exists X.val).mp X.property
      rw [hX, Matrix.specialEuclidean_conj_affineLieMatrix]
      refine affineLieMatrix_mem_se ?_ _
      have hQ := (Matrix.seRot g).property.1
      rw [LieAlgebra.Orthogonal.mem_so] at hA ⊢
      simp [Matrix.mul_assoc, hA]⟩
  invFun X :=
    ⟨(((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
        ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ), by
      obtain ⟨A, hA, w, hX⟩ := (mem_se_iff_exists X.val).mp X.property
      have hconj := Matrix.specialEuclidean_conj_affineLieMatrix g⁻¹ A w
      rw [inv_inv] at hconj
      rw [hX, hconj]
      refine affineLieMatrix_mem_se ?_ _
      rw [LieAlgebra.Orthogonal.mem_so] at hA ⊢
      simp [Matrix.mul_assoc, hA]⟩
  left_inv X := by
    apply Subtype.ext
    have hmul : (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      rw [← Units.val_mul]
      change ((g⁻¹ * g : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ).val = 1
      simp
    have hmul' : ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      rw [← Units.val_mul]
      change ((g * g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ).val = 1
      simp
    change (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
          (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
            Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *
        ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = X.val
    simp only [Matrix.mul_assoc, hmul, Matrix.mul_one]
    rw [← Matrix.mul_assoc, hmul, Matrix.one_mul]
  right_inv X := by
    apply Subtype.ext
    have hmul' : ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      rw [← Units.val_mul]
      change ((g * g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ).val = 1
      simp
    change ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
          ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = X.val
    simp only [Matrix.mul_assoc, hmul', Matrix.mul_one]
    rw [← Matrix.mul_assoc, hmul', Matrix.one_mul]
  map_add' X Y := by
    apply Subtype.ext
    change _ * (X.val + Y.val) * _ =
      ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) +
      ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * Y.val *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by
    apply Subtype.ext
    change _ * (c • X.val) * _ =
      c • (((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
    rw [Matrix.mul_smul, Matrix.smul_mul]
  map_lie' {X Y} := by
    apply Subtype.ext
    have hmul : (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
        ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = 1 := by
      rw [← Units.val_mul]
      change ((g⁻¹ * g : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ).val = 1
      simp
    let G : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := (g : GL (Fin (n + 1)) ℝ)
    let Ginv : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      ((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ)
    change G * (X.val * Y.val - Y.val * X.val) * Ginv =
      (G * X.val * Ginv) * (G * Y.val * Ginv) - (G * Y.val * Ginv) * (G * X.val * Ginv)
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    congr 1
    · rw [← Matrix.mul_assoc Ginv G, hmul, Matrix.one_mul]
    · rw [← Matrix.mul_assoc Ginv G, hmul, Matrix.one_mul]

@[simp]
theorem coe_seAd_apply (g : Matrix.specialEuclideanSubgroup n) (X : se n) :
    (seAd g X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      ((g : GL (Fin (n + 1)) ℝ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) * X.val *
        (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
  rfl

/-- Explicit block formula for `seAd (seMk Q v)` on `affineLieMatrix A w`:
$\mathrm{Ad}_{(Q, v)}(A, w) = (Q A Q^\top,\; Q w - (Q A Q^\top) v)$. -/
theorem coe_seAd_seMk_affineLieMatrix (Q : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    (v : Fin n → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A ∈ LieAlgebra.Orthogonal.so (Fin n) ℝ)
    (w : Fin n → ℝ) :
    (seAd (seMk Q v) ⟨affineLieMatrix A w, affineLieMatrix_mem_se hA w⟩ :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      affineLieMatrix (Q.val * A * Q.valᵀ) (Q.val *ᵥ w - (Q.val * A * Q.valᵀ) *ᵥ v) := by
  rw [coe_seAd_apply, Matrix.specialEuclidean_conj_affineLieMatrix]
  simp

@[simp]
theorem seAd_one : seAd (1 : Matrix.specialEuclideanSubgroup n) = LieEquiv.refl := by
  ext X i j
  rw [coe_seAd_apply]
  simp

@[simp]
theorem seAd_mul (g h : Matrix.specialEuclideanSubgroup n) :
    seAd (g * h) = (seAd h).trans (seAd g) := by
  ext X i j
  simp only [coe_seAd_apply, LieEquiv.trans_apply, _root_.mul_inv_rev]
  have hmul : ((g * h : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ).val =
      (g : GL (Fin (n + 1)) ℝ).val * (h : GL (Fin (n + 1)) ℝ).val := rfl
  have hinv : (((h⁻¹ * g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
      Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      (((h⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) *
      (((g⁻¹ : Matrix.specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := rfl
  rw [hmul, hinv]
  simp only [Matrix.mul_assoc]

@[simp]
theorem seAd_inv (g : Matrix.specialEuclideanSubgroup n) :
    seAd g⁻¹ = (seAd g).symm := by
  apply LieEquiv.ext
  intro X
  apply (seAd g).injective
  calc
    (seAd g) (seAd g⁻¹ X) = (seAd g⁻¹).trans (seAd g) X := rfl
    _ = seAd (g * g⁻¹) X := by rw [← seAd_mul]
    _ = X := by simp
    _ = (seAd g) ((seAd g).symm X) := (LieEquiv.apply_symm_apply _ _).symm

end LieAlgebra.SpecialEuclidean

namespace Matrix

open PaperLib.Matrix

section Model

/-- Canonical Euclidean model vector space $\mathbb{R}^{n(n+1)/2}$ for the smooth Lie group
structure on `Matrix.specialEuclideanSubgroup n`. -/
abbrev specialEuclideanModel (n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin (n * (n + 1) / 2))

/-- Canonical linear equivalence between `Matrix.specialEuclideanModel n` and
`LieAlgebra.SpecialEuclidean.se n`. -/
def specialEuclideanModelEquivSE (n : ℕ) :
    specialEuclideanModel n ≃ₗ[ℝ] LieAlgebra.SpecialEuclidean.se n :=
  LinearEquiv.ofFinrankEq (specialEuclideanModel n) (LieAlgebra.SpecialEuclidean.se n)
    (by rw [finrank_euclideanSpace_fin, LieAlgebra.SpecialEuclidean.finrank_se])

end Model

section ModelTransfer

private structure ModelCopy (K : Type*) where
  val : K

private instance instTopologicalSpaceModelCopy {K : Type*} [TopologicalSpace K] :
    TopologicalSpace (ModelCopy K) :=
  TopologicalSpace.induced ModelCopy.val inferInstance

private instance instOneModelCopy {K : Type*} [One K] : One (ModelCopy K) := ⟨⟨1⟩⟩

private instance instMulModelCopy {K : Type*} [Mul K] : Mul (ModelCopy K) :=
  ⟨fun a b ↦ ⟨a.val * b.val⟩⟩

private instance instInvModelCopy {K : Type*} [Inv K] : Inv (ModelCopy K) := ⟨fun a ↦ ⟨a.val⁻¹⟩⟩

private instance instDivModelCopy {K : Type*} [Div K] : Div (ModelCopy K) :=
  ⟨fun a b ↦ ⟨a.val / b.val⟩⟩

private instance instNPowModelCopy {K : Type*} [Pow K ℕ] : Pow (ModelCopy K) ℕ :=
  ⟨fun a k ↦ ⟨a.val ^ k⟩⟩

private instance instZPowModelCopy {K : Type*} [Pow K ℤ] : Pow (ModelCopy K) ℤ :=
  ⟨fun a k ↦ ⟨a.val ^ k⟩⟩

private instance instGroupModelCopy {K : Type*} [Group K] : Group (ModelCopy K) :=
  Function.Injective.group ModelCopy.val
    (fun a b h ↦ by cases a; cases b; cases h; rfl)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private def modelCopyEquiv {K : Type*} [TopologicalSpace K] [Group K] :
    ModelCopy K ≃ₜ* K where
  toFun := ModelCopy.val
  invFun := ModelCopy.mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr continuous_id

@[instance_reducible]
private def transferChartedSpace {K E₁ E₂ : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (c₁ : ChartedSpace E₁ K) (eL : E₁ ≃L[ℝ] E₂) : ChartedSpace E₂ K where
  atlas := (fun φ ↦ φ.transHomeomorph eL.toHomeomorph) '' c₁.atlas
  chartAt := fun x ↦ (c₁.chartAt x).transHomeomorph eL.toHomeomorph
  mem_chart_source := fun x ↦ by
    simp only [OpenPartialHomeomorph.transHomeomorph_source]
    exact c₁.mem_chart_source x
  chart_mem_atlas := fun x ↦ ⟨c₁.chartAt x, c₁.chart_mem_atlas x, rfl⟩

private lemma transfer_hasGroupoid {K E₁ E₂ : Type*} [TopologicalSpace K]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (c₁ : ChartedSpace E₁ K) (hc₁ : @HasGroupoid E₁ _ K _ c₁ (contDiffGroupoid ∞ 𝓘(ℝ, E₁)))
    (eL : E₁ ≃L[ℝ] E₂) :
    @HasGroupoid E₂ _ K _ (transferChartedSpace c₁ eL) (contDiffGroupoid ∞ 𝓘(ℝ, E₂)) := by
  let _ : ChartedSpace E₂ K := transferChartedSpace c₁ eL
  refine hasGroupoid_of_pregroupoid (contDiffPregroupoid ∞ 𝓘(ℝ, E₂)) ?_
  rintro φ ψ ⟨φ₀, hφ₀, rfl⟩ ⟨ψ₀, hψ₀, rfl⟩
  have hd₁ : ContDiffOn ℝ ∞ (φ₀.symm ≫ₕ ψ₀) (φ₀.symm ≫ₕ ψ₀).source := by
    have hcomp := (hc₁.compatible hφ₀ hψ₀).1
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
      id_eq] using hcomp
  have hsrc : ((φ₀.transHomeomorph eL.toHomeomorph).symm ≫ₕ
      ψ₀.transHomeomorph eL.toHomeomorph).source = eL.symm ⁻¹' (φ₀.symm ≫ₕ ψ₀).source := by
    ext z
    simp only [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      OpenPartialHomeomorph.transHomeomorph_target, OpenPartialHomeomorph.transHomeomorph_source,
      OpenPartialHomeomorph.transHomeomorph_symm_apply, Set.mem_preimage, Set.mem_inter_iff,
      Function.comp_apply]
    rfl
  have hcomp : ContDiffOn ℝ ∞
      (fun z : E₂ ↦ eL (ψ₀ (φ₀.symm (eL.symm z))))
      (eL.symm ⁻¹' (φ₀.symm ≫ₕ ψ₀).source) :=
    eL.contDiff.contDiffOn.comp (hd₁.comp_continuousLinearMap eL.symm.toContinuousLinearMap)
      (fun _ _ ↦ Set.mem_univ _)
  simp only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
    Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
    id_eq, hsrc]
  exact hcomp.congr fun z _ ↦ by
    simp only [OpenPartialHomeomorph.trans_apply, OpenPartialHomeomorph.transHomeomorph_apply,
      OpenPartialHomeomorph.transHomeomorph_symm_apply, Function.comp_apply]
    rfl

private lemma contMDiff_modelCopy_val {K E₁ E₂ : Type*} [TopologicalSpace K] [Group K]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (c₁ : ChartedSpace E₁ K) (hc₁ : @HasGroupoid E₁ _ K _ c₁ (contDiffGroupoid ∞ 𝓘(ℝ, E₁)))
    (eL : E₁ ≃L[ℝ] E₂) :
    let _ : ChartedSpace E₁ (ModelCopy K) :=
      let _ := c₁
      (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
    let _ : ChartedSpace E₂ K := transferChartedSpace c₁ eL
    ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ (ModelCopy.val : ModelCopy K → K) := by
  have hgpCopy :
      let _ : ChartedSpace E₁ (ModelCopy K) :=
        let _ := c₁
        (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
      HasGroupoid (ModelCopy K) (contDiffGroupoid ∞ 𝓘(ℝ, E₁)) := by
    let _ := c₁
    have _ : HasGroupoid K (contDiffGroupoid ∞ 𝓘(ℝ, E₁)) := hc₁
    exact (modelCopyEquiv (K := K)).toHomeomorph.pullback_hasGroupoid
      (contDiffGroupoid ∞ 𝓘(ℝ, E₁))
  let _ : ChartedSpace E₁ (ModelCopy K) :=
    let _ := c₁
    (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
  have _ : IsManifold 𝓘(ℝ, E₁) ∞ (ModelCopy K) := { toHasGroupoid := hgpCopy }
  let _ : ChartedSpace E₂ K := transferChartedSpace c₁ eL
  have _ : IsManifold 𝓘(ℝ, E₂) ∞ K := { toHasGroupoid := transfer_hasGroupoid c₁ hc₁ eL }
  dsimp only
  rw [contMDiff_iff]
  refine ⟨continuous_induced_dom, fun x y ↦ ?_⟩
  have hcompat : ContDiffOn ℝ ∞ ((c₁.chartAt x.val).symm ≫ₕ c₁.chartAt y)
      ((c₁.chartAt x.val).symm ≫ₕ c₁.chartAt y).source := by
    have hcomp := (hc₁.compatible (c₁.chart_mem_atlas x.val) (c₁.chart_mem_atlas y)).1
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
      id_eq] using hcomp
  have hsrc : (extChartAt 𝓘(ℝ, E₁) x).target ∩ (extChartAt 𝓘(ℝ, E₁) x).symm ⁻¹'
      ModelCopy.val ⁻¹' (extChartAt 𝓘(ℝ, E₂) y).source =
      ((c₁.chartAt x.val).symm ≫ₕ c₁.chartAt y).source := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, mfld_simps]
    rfl
  rw [hsrc]
  refine (eL.contDiff.contDiffOn.comp hcompat (fun _ _ ↦ Set.mem_univ _)).congr fun z _ ↦ ?_
  simp only [Function.comp_apply, mfld_simps]
  rfl

private lemma contMDiff_modelCopy_mk {K E₁ E₂ : Type*} [TopologicalSpace K] [Group K]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (c₁ : ChartedSpace E₁ K) (hc₁ : @HasGroupoid E₁ _ K _ c₁ (contDiffGroupoid ∞ 𝓘(ℝ, E₁)))
    (eL : E₁ ≃L[ℝ] E₂) :
    let _ : ChartedSpace E₁ (ModelCopy K) :=
      let _ := c₁
      (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
    let _ : ChartedSpace E₂ K := transferChartedSpace c₁ eL
    ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ∞ (ModelCopy.mk : K → ModelCopy K) := by
  have hgpCopy :
      let _ : ChartedSpace E₁ (ModelCopy K) :=
        let _ := c₁
        (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
      HasGroupoid (ModelCopy K) (contDiffGroupoid ∞ 𝓘(ℝ, E₁)) := by
    let _ := c₁
    have _ : HasGroupoid K (contDiffGroupoid ∞ 𝓘(ℝ, E₁)) := hc₁
    exact (modelCopyEquiv (K := K)).toHomeomorph.pullback_hasGroupoid
      (contDiffGroupoid ∞ 𝓘(ℝ, E₁))
  let _ : ChartedSpace E₁ (ModelCopy K) :=
    let _ := c₁
    (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
  have _ : IsManifold 𝓘(ℝ, E₁) ∞ (ModelCopy K) := { toHasGroupoid := hgpCopy }
  let _ : ChartedSpace E₂ K := transferChartedSpace c₁ eL
  have _ : IsManifold 𝓘(ℝ, E₂) ∞ K := { toHasGroupoid := transfer_hasGroupoid c₁ hc₁ eL }
  dsimp only
  rw [contMDiff_iff]
  refine ⟨continuous_induced_rng.mpr continuous_id, fun x y ↦ ?_⟩
  have hcompat : ContDiffOn ℝ ∞ ((c₁.chartAt x).symm ≫ₕ c₁.chartAt y.val)
      ((c₁.chartAt x).symm ≫ₕ c₁.chartAt y.val).source := by
    have hcomp := (hc₁.compatible (c₁.chart_mem_atlas x) (c₁.chart_mem_atlas y.val)).1
    simpa only [contDiffPregroupoid, modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm,
      Function.id_comp, Function.comp_id, Set.preimage_id_eq, Set.range_id, Set.inter_univ,
      id_eq] using hcomp
  have hsrc : (extChartAt 𝓘(ℝ, E₂) x).target ∩ (extChartAt 𝓘(ℝ, E₂) x).symm ⁻¹'
      ModelCopy.mk ⁻¹' (extChartAt 𝓘(ℝ, E₁) y).source =
      eL.symm ⁻¹' ((c₁.chartAt x).symm ≫ₕ c₁.chartAt y.val).source := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_preimage, mfld_simps]
    rfl
  rw [hsrc]
  refine (hcompat.comp_continuousLinearMap eL.symm.toContinuousLinearMap).congr fun z _ ↦ ?_
  simp only [Function.comp_apply, mfld_simps]
  rfl

private lemma modelCopy_subtypeVal_immersion {E H G E₁ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] {K : Subgroup G}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (d : TauCeti.Lie.EmbeddedLieSubgroupData I K E₁) :
    let _ : ChartedSpace E₁ (ModelCopy K) :=
      let _ := d.chartedSpace
      (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
    ContMDiff 𝓘(ℝ, E₁) I ∞ (fun k : ModelCopy K ↦ (k.val : G)) ∧
      ∀ k : ModelCopy K, IsDiffImmersionAt 𝓘(ℝ, E₁) I (fun x : ModelCopy K ↦ (x.val : G)) k := by
  let _ := d.chartedSpace
  let _ := d.lieGroup
  let _ : ChartedSpace E₁ (ModelCopy K) :=
    (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
  let φ := (modelCopyEquiv (K := K)).toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, E₁) ∞
  have hφ : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (ModelCopy.val : ModelCopy K → K) := by
    have h := φ.contMDiff
    rw [Homeomorph.coe_pullbackDiffeomorph] at h
    exact h
  have hφ_symm : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ∞ (ModelCopy.mk : K → ModelCopy K) := by
    have h := φ.symm.contMDiff
    rw [Homeomorph.coe_pullbackDiffeomorph_symm] at h
    exact h
  refine ⟨d.contMDiff_subtypeVal.comp hφ, fun k ↦ ?_⟩
  rw [isDiffImmersionAt_iff]
  obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp (d.isDiffImmersionAt_subtypeVal k.val)
  have hm_val : MDifferentiableAt 𝓘(ℝ, E₁) I (fun x : K ↦ (x : G)) k.val :=
    d.contMDiff_subtypeVal.mdifferentiableAt (by simp)
  have hm_copy : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.val k :=
    hφ.mdifferentiableAt (by simp)
  have hm_inv : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.mk k.val :=
    hφ_symm.mdifferentiableAt (by simp)
  have hid : (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.mk k.val).comp
      (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.val k) =
      ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E₁) k) := by
    rw [← mfderiv_comp k hm_inv hm_copy]
    exact mfderiv_id (I := 𝓘(ℝ, E₁)) (x := k)
  have hcomp : mfderiv 𝓘(ℝ, E₁) I (fun x : ModelCopy K ↦ (x.val : G)) k =
      (mfderiv 𝓘(ℝ, E₁) I (fun x : K ↦ (x : G)) k.val).comp
        (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.val k) :=
    mfderiv_comp k hm_val hm_copy
  refine ⟨(mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.mk k.val).comp L, fun v ↦ ?_⟩
  rw [hcomp]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
  rw [hL ((mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₁) ModelCopy.val k) v)]
  exact congrArg (fun M : _ →L[ℝ] _ ↦ M v) hid

private def transferEmbeddedLieSubgroupData {E H G E₁ E₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] {K : Subgroup G}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (d : TauCeti.Lie.EmbeddedLieSubgroupData I K E₁) (eL : E₁ ≃L[ℝ] E₂) :
    TauCeti.Lie.EmbeddedLieSubgroupData I K E₂ := by
  let c₁ := d.chartedSpace
  let lg₁ := d.lieGroup
  let c₂ : ChartedSpace E₂ K := transferChartedSpace c₁ eL
  have hc₁ : @HasGroupoid E₁ _ K _ c₁ (contDiffGroupoid ∞ 𝓘(ℝ, E₁)) :=
    let _ := c₁; let _ := lg₁; inferInstance
  have hc₂ : @HasGroupoid E₂ _ K _ c₂ (contDiffGroupoid ∞ 𝓘(ℝ, E₂)) :=
    transfer_hasGroupoid c₁ hc₁ eL
  let _ : ChartedSpace E₁ (ModelCopy K) :=
    let _ := c₁; (modelCopyEquiv (K := K)).toHomeomorph.pullbackChartedSpace
  have lgK₁ : LieGroup 𝓘(ℝ, E₁) ∞ (ModelCopy K) :=
    let _ := c₁; let _ := lg₁; (modelCopyEquiv (K := K)).lieGroup_pullbackChartedSpace
  have hval_imm := modelCopy_subtypeVal_immersion d
  let _ : ChartedSpace E₂ K := c₂
  have h12 : ContMDiff 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ∞ (ModelCopy.val : ModelCopy K → K) :=
    contMDiff_modelCopy_val c₁ hc₁ eL
  have h21 : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ∞ (ModelCopy.mk : K → ModelCopy K) :=
    contMDiff_modelCopy_mk c₁ hc₁ eL
  have _ : IsManifold 𝓘(ℝ, E₂) ∞ K := { toHasGroupoid := hc₂ }
  have hmul : ContMDiff (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) 𝓘(ℝ, E₂) ∞ (fun p : K × K ↦ p.1 * p.2) := by
    have hmulK : ContMDiff (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₁)) 𝓘(ℝ, E₁) ∞
        (fun p : ModelCopy K × ModelCopy K ↦ p.1 * p.2) := ContMDiffMul.contMDiff_mul
    have hprod : ContMDiff (𝓘(ℝ, E₂).prod 𝓘(ℝ, E₂)) (𝓘(ℝ, E₁).prod 𝓘(ℝ, E₁)) ∞
        (fun p : K × K ↦ (ModelCopy.mk p.1, ModelCopy.mk p.2)) :=
      (h21.comp contMDiff_fst).prodMk (h21.comp contMDiff_snd)
    exact h12.comp (hmulK.comp hprod)
  have hinv : ContMDiff 𝓘(ℝ, E₂) 𝓘(ℝ, E₂) ∞ (Inv.inv : K → K) :=
    (h12.comp (contMDiff_inv 𝓘(ℝ, E₁) ∞)).comp h21
  let lg₂ : LieGroup 𝓘(ℝ, E₂) ∞ K :=
    { toContMDiffMul := { contMDiff_mul := hmul }
      contMDiff_inv := hinv }
  have hsub : ContMDiff 𝓘(ℝ, E₂) I ∞ (fun k : K ↦ (k : G)) := hval_imm.1.comp h21
  have himm : ∀ k : K, IsDiffImmersionAt 𝓘(ℝ, E₂) I (fun x : K ↦ (x : G)) k := fun k ↦ by
    rw [isDiffImmersionAt_iff]
    obtain ⟨L, hL⟩ := isDiffImmersionAt_iff.mp (hval_imm.2 (ModelCopy.mk k))
    have hm_valK : MDifferentiableAt 𝓘(ℝ, E₁) I (fun x : ModelCopy K ↦ (x.val : G))
        (ModelCopy.mk k) :=
      hval_imm.1.mdifferentiableAt (by simp)
    have hm12 : MDifferentiableAt 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ModelCopy.val (ModelCopy.mk k) :=
      h12.mdifferentiableAt (by simp)
    have hm21 : MDifferentiableAt 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ModelCopy.mk k :=
      h21.mdifferentiableAt (by simp)
    have hid : (mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ModelCopy.val (ModelCopy.mk k)).comp
        (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ModelCopy.mk k) =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, E₂) k) := by
      rw [← mfderiv_comp k hm12 hm21]
      exact mfderiv_id (I := 𝓘(ℝ, E₂)) (x := k)
    have hcomp : mfderiv 𝓘(ℝ, E₂) I (fun x : K ↦ (x : G)) k =
        (mfderiv 𝓘(ℝ, E₁) I (fun x : ModelCopy K ↦ (x.val : G)) (ModelCopy.mk k)).comp
          (mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ModelCopy.mk k) :=
      mfderiv_comp k hm_valK hm21
    refine ⟨(mfderiv 𝓘(ℝ, E₁) 𝓘(ℝ, E₂) ModelCopy.val (ModelCopy.mk k)).comp L, fun v ↦ ?_⟩
    rw [hcomp]
    simp only [ContinuousLinearMap.coe_comp, Function.comp_apply]
    rw [hL ((mfderiv 𝓘(ℝ, E₂) 𝓘(ℝ, E₁) ModelCopy.mk k) v)]
    exact congrArg (fun M : _ →L[ℝ] _ ↦ M v) hid
  exact { chartedSpace := c₂
          lieGroup := lg₂
          contMDiff_subtypeVal := hsub
          isDiffImmersionAt_subtypeVal := himm }

private def toContinuousLinearEquivOfFinDim {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] (e : E₁ ≃ₗ[ℝ] E₂) : E₁ ≃L[ℝ] E₂ :=
  e.toContinuousLinearEquiv

end ModelTransfer

section LieMapAd

attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

private theorem lieMap_Ad {E H G E' H' G' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
    {I' : ModelWithCorners ℝ E' H'}
    [TopologicalSpace G'] [ChartedSpace H' G'] [Group G'] [FiniteDimensional ℝ E']
    [LieGroup I' ∞ G']
    (φ : ContMDiffMonoidMorphism I I' ∞ G G') (g : G) (X : LeftInvariantDerivation I G) :
    lieMap φ (TauCeti.Lie.Ad g X) = TauCeti.Lie.Ad (φ g) (lieMap φ X) := by
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  let eG' := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I') (G := G')
    (ContMDiffMul.isInteriorPoint (I := I') (n := ∞) (by simp) (1 : G'))
  apply eG'.injective
  have hL : eG' (lieMap φ (TauCeti.Lie.Ad g X)) =
      φ.toMonoidHom.groupLieAlgebraMap I I' (eG (TauCeti.Lie.Ad g X)) := by
    rw [leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap, MonoidHom.groupLieAlgebraMap_apply]
    rfl
  have hL2 : φ.toMonoidHom.groupLieAlgebraMap I I' (eG (TauCeti.Lie.Ad g X)) =
      TauCeti.Lie.adjointContinuousLinearMap (φ g)
        (φ.toMonoidHom.groupLieAlgebraMap I I' (eG X)) := by
    rw [TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, TauCeti.Lie.tangentAd_apply,
      MonoidHom.groupLieAlgebraMap_adjointContinuousLinearMap]
    rfl
  have hR : eG' (TauCeti.Lie.Ad (φ g) (lieMap φ X)) =
      TauCeti.Lie.adjointContinuousLinearMap (φ g)
        (φ.toMonoidHom.groupLieAlgebraMap I I' (eG X)) := by
    rw [TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, TauCeti.Lie.tangentAd_apply,
      leftInvariantDerivationLieEquivGroupLieAlgebra_lieMap, MonoidHom.groupLieAlgebraMap_apply]
    rfl
  exact hL.trans (hL2.trans hR.symm)

private theorem Ad_leftInvariantDerivationLieEquivGroupLieAlgebra_symm {E H G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace G] [ChartedSpace H G] [Group G] [FiniteDimensional ℝ E] [LieGroup I ∞ G]
    (h₁ : I.IsInteriorPoint (1 : G)) (g : G) (ξ : GroupLieAlgebra I G) :
    TauCeti.Lie.Ad g ((leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁).symm
        ξ) =
      (leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G) h₁).symm
        (TauCeti.Lie.adjointContinuousLinearMap g ξ) := by
  have h1 : h₁ = ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G) := rfl
  subst h1
  let eG := leftInvariantDerivationLieEquivGroupLieAlgebra (I := I) (G := G)
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))
  apply eG.injective
  change eG (TauCeti.Lie.Ad g (eG.symm ξ)) =
    eG (eG.symm (TauCeti.Lie.adjointContinuousLinearMap g ξ))
  rw [TauCeti.Lie.leftInvariantDerivationLieEquivGroupLieAlgebra_Ad, LieEquiv.apply_symm_apply,
    LieEquiv.apply_symm_apply, TauCeti.Lie.tangentAd_apply]

end LieMapAd

section LinftyOpEmbedded

open TauCeti.Lie
open scoped Matrix.Norms.Operator

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable {n : ℕ}

/-- In the canonical matrix coordinates of `Lie(GL_{n+1}(ℝ))`, a matrix belongs to
`lieSubalgebraOfSubgroup (Matrix.specialEuclideanSubgroup n)` if and only if it belongs to
`LieAlgebra.SpecialEuclidean.se n`. -/
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_specialEuclidean_iff
    (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).symm X ∈
        lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
          (specialEuclideanSubgroup n) ↔
      X ∈ LieAlgebra.SpecialEuclidean.se n := by
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff
    (isClosed_specialEuclideanSubgroup_linftyOp n)]
  exact forall_expUnit_smul_mem_specialEuclideanSubgroup_iff_mem_se X

variable (n)

/-- Canonical Lie algebra isomorphism between `lieSubalgebraOfSubgroup` of `SE(n)` and
`LieAlgebra.SpecialEuclidean.se n`. -/
@[expose]
def lieSubalgebraOfSpecialEuclideanLieEquiv :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
        (specialEuclideanSubgroup n) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se n where
  toFun X :=
    ⟨unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) X.val, by
      rw [← unitsLieAlgebraLieEquiv_symm_mem_specialEuclidean_iff, LieEquiv.symm_apply_apply]
      exact X.property⟩
  invFun X :=
    ⟨(unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).symm X.val,
      (unitsLieAlgebraLieEquiv_symm_mem_specialEuclidean_iff X.val).mpr X.property⟩
  left_inv X := Subtype.ext
    ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).symm_apply_apply X.val)
  right_inv X := Subtype.ext
    ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).apply_symm_apply X.val)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)
  map_lie' {x y} := Subtype.ext
    ((unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).map_lie x.val y.val)

@[simp]
theorem coe_lieSubalgebraOfSpecialEuclideanLieEquiv_apply
    (X : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (specialEuclideanSubgroup n)) :
    (lieSubalgebraOfSpecialEuclideanLieEquiv n X :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) X.val :=
  rfl

@[simp]
theorem coe_lieSubalgebraOfSpecialEuclideanLieEquiv_symm_apply
    (X : LieAlgebra.SpecialEuclidean.se n) :
    ((lieSubalgebraOfSpecialEuclideanLieEquiv n).symm X :
        LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
          (GL (Fin (n + 1)) ℝ)) =
      (unitsLieAlgebraLieEquiv (R := Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)).symm X.val :=
  rfl

private def lieSubalgebraModelEquiv (n : ℕ) :
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (specialEuclideanSubgroup n)).toSubmodule ≃L[ℝ] specialEuclideanModel n :=
  toContinuousLinearEquivOfFinDim
    ((lieSubalgebraOfSpecialEuclideanLieEquiv n).toLinearEquiv.trans
      (specialEuclideanModelEquivSE n).symm)

/-- The embedded Lie subgroup data for `Matrix.specialEuclideanSubgroup n` inside
`GL (Fin (n + 1)) ℝ`, provided by Cartan's closed-subgroup theorem and transported to
`Matrix.specialEuclideanModel n`. -/
def specialEuclideanEmbeddedLieSubgroupData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
      (specialEuclideanSubgroup n) (specialEuclideanModel n) :=
  transferEmbeddedLieSubgroupData
    (EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
      (G := GL (Fin (n + 1)) ℝ) (K := specialEuclideanSubgroup n)
      (isClosed_specialEuclideanSubgroup_linftyOp n))
    (lieSubalgebraModelEquiv n)

private def linftyLieEquiv :
    let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
    let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
    LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se n :=
  let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
  let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
  (specialEuclideanEmbeddedLieSubgroupData n).lieEquivLieSubalgebraOfSubgroup.trans
    (lieSubalgebraOfSpecialEuclideanLieEquiv n)

private theorem coe_linftyLieExp
    (X : let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
         let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
         LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n))
    (t : ℝ) :
    let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
    let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
    (((lieExp (t • X) : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      NormedSpace.exp (t • (linftyLieEquiv n X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
  let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
  let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
  simpa only [EmbeddedLieSubgroupData.subtypeVal_apply, linftyLieEquiv, LieEquiv.trans_apply,
    coe_lieSubalgebraOfSpecialEuclideanLieEquiv_apply,
    EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply,
    unitsLieAlgebraLieEquiv_apply] using
    (specialEuclideanEmbeddedLieSubgroupData n).coe_lieExp_smul X t

private theorem linftyLieEquiv_Ad (g : specialEuclideanSubgroup n)
    (X : let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
         let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
         LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n)) :
    let _ := (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace
    let _ := (specialEuclideanEmbeddedLieSubgroupData n).lieGroup
    linftyLieEquiv n (Ad g X) = LieAlgebra.SpecialEuclidean.seAd g (linftyLieEquiv n X) := by
  let d := specialEuclideanEmbeddedLieSubgroupData n
  let _ := d.chartedSpace
  let _ := d.lieGroup
  have h2 : d.lieMapSubtypeVal (Ad g X) =
      Ad (g : GL (Fin (n + 1)) ℝ) (d.lieMapSubtypeVal X) := by
    simpa only [EmbeddedLieSubgroupData.lieMapSubtypeVal_apply,
      EmbeddedLieSubgroupData.subtypeVal_apply] using lieMap_Ad d.subtypeVal g X
  apply Subtype.ext
  change ((lieSubalgebraOfSpecialEuclideanLieEquiv n)
    (d.lieEquivLieSubalgebraOfSubgroup (Ad g X)) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = _
  rw [coe_lieSubalgebraOfSpecialEuclideanLieEquiv_apply,
    EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply, h2,
    unitsLieAlgebraLieEquiv_apply, unitsLieAlgebraEquiv_Ad,
    LieAlgebra.SpecialEuclidean.coe_seAd_apply]
  simp only [d, linftyLieEquiv, LieEquiv.trans_apply,
    coe_lieSubalgebraOfSpecialEuclideanLieEquiv_apply,
    EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply, unitsLieAlgebraLieEquiv_apply,
    Subgroup.coe_inv]

end LinftyOpEmbedded

section StandardLieGroup

open TauCeti.Lie

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] ContMDiffMul.boundarylessManifold
attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

variable (n : ℕ)

/-- Smooth manifold chart structure on `Matrix.specialEuclideanSubgroup n` in the canonical
subspace topology. -/
instance instChartedSpaceSpecialEuclideanSubgroup :
    ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n) :=
  (congrArg (fun t : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ↦
      let _ := t; (inferInstance : TopologicalSpace (specialEuclideanSubgroup n)))
    (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ)).rec
    (motive := fun t _ ↦
      let _ := t
      ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n))
    (by
      let _ := Matrix.linftyOpTopologicalSpace (Fin (n + 1)) (Fin (n + 1)) ℝ
      open scoped Matrix.Norms.Operator in
      exact (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace)

/-- The real Lie group structure on `Matrix.specialEuclideanSubgroup n` in the canonical subspace
topology. -/
instance instLieGroupSpecialEuclideanSubgroup :
    LieGroup 𝓘(ℝ, specialEuclideanModel n) ∞ (specialEuclideanSubgroup n) :=
  (congrArg (fun t : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ↦
      let _ := t; (inferInstance : TopologicalSpace (specialEuclideanSubgroup n)))
    (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ)).rec
    (motive := fun t h ↦
      let _ := t
      let _ : ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n) :=
        h.rec (motive := fun s _ ↦
          let _ := s
          ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n))
          (by
            let _ := Matrix.linftyOpTopologicalSpace (Fin (n + 1)) (Fin (n + 1)) ℝ
            open scoped Matrix.Norms.Operator in
            exact (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace)
      LieGroup 𝓘(ℝ, specialEuclideanModel n) ∞ (specialEuclideanSubgroup n))
    (by
      let _ := Matrix.linftyOpTopologicalSpace (Fin (n + 1)) (Fin (n + 1)) ℝ
      open scoped Matrix.Norms.Operator in
      exact (specialEuclideanEmbeddedLieSubgroupData n).lieGroup)

private structure SECharts (n : ℕ) where
  top : TopologicalSpace (specialEuclideanSubgroup n)
  charted : let _ := top; ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n)
  lieGroup :
    let _ := top; let _ := charted
    LieGroup 𝓘(ℝ, specialEuclideanModel n) ∞ (specialEuclideanSubgroup n)

private def linftySECharts : SECharts n :=
  let _ := Matrix.linftyOpTopologicalSpace (Fin (n + 1)) (Fin (n + 1)) ℝ
  open scoped Matrix.Norms.Operator in
  ⟨inferInstance, (specialEuclideanEmbeddedLieSubgroupData n).chartedSpace,
    (specialEuclideanEmbeddedLieSubgroupData n).lieGroup⟩

private abbrev stdSECharts : SECharts n :=
  ⟨inferInstance, instChartedSpaceSpecialEuclideanSubgroup n,
    instLieGroupSpecialEuclideanSubgroup n⟩

private lemma heq_rec {α : Type*} {P : α → Sort*} {a b : α} (h : a = b) (x : P a) :
    HEq x (h.rec (motive := fun s _ ↦ P s) x) := by
  cases h; rfl

private lemma seCharts_eq
    {t₀ t₁ : TopologicalSpace (specialEuclideanSubgroup n)} (ht : t₀ = t₁)
    {c₀ : let _ := t₀; ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n)}
    {c₁ : let _ := t₁; ChartedSpace (specialEuclideanModel n) (specialEuclideanSubgroup n)}
    (hc : HEq c₀ c₁)
    {lg₀ :
      let _ := t₀; let _ := c₀
      LieGroup 𝓘(ℝ, specialEuclideanModel n) ∞ (specialEuclideanSubgroup n)}
    {lg₁ :
      let _ := t₁; let _ := c₁
      LieGroup 𝓘(ℝ, specialEuclideanModel n) ∞ (specialEuclideanSubgroup n)} :
    (⟨t₀, c₀, lg₀⟩ : SECharts n) = ⟨t₁, c₁, lg₁⟩ := by
  cases ht
  cases eq_of_heq hc
  rfl

private lemma linftySECharts_eq_stdSECharts : linftySECharts n = stdSECharts n := by
  let ht := congrArg (fun t : TopologicalSpace (Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) ↦
      let _ := t; (inferInstance : TopologicalSpace (specialEuclideanSubgroup n)))
    (Matrix.linftyOpTopologicalSpace_eq (Fin (n + 1)) (Fin (n + 1)) ℝ)
  unfold linftySECharts stdSECharts instChartedSpaceSpecialEuclideanSubgroup
  exact seCharts_eq n ht (heq_rec ht _)

private structure SELiePackage (n : ℕ) (S : SECharts n) where
  lieEquiv :
    let _ := S.top; let _ := S.charted; let _ := S.lieGroup
    LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se n
  coe_lieExp :
    let _ := S.top; let _ := S.charted; let _ := S.lieGroup
    ∀ [T2Space (specialEuclideanSubgroup n)]
      (X : LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n))
      (t : ℝ),
      (((lieExp (t • X) : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
          Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
        NormedSpace.exp (t • (lieEquiv X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ))
  lieEquiv_Ad :
    let _ := S.top; let _ := S.charted; let _ := S.lieGroup
    ∀ (g : specialEuclideanSubgroup n)
      (X : LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n)),
      lieEquiv (Ad g X) = LieAlgebra.SpecialEuclidean.seAd g (lieEquiv X)

private def linftySELiePackage : SELiePackage n (linftySECharts n) := by
  let _ := Matrix.linftyOpTopologicalSpace (Fin (n + 1)) (Fin (n + 1)) ℝ
  open scoped Matrix.Norms.Operator in
  exact
    { lieEquiv := linftyLieEquiv n
      coe_lieExp := fun X t ↦ coe_linftyLieExp n X t
      lieEquiv_Ad := fun g X ↦ linftyLieEquiv_Ad n g X }

private def stdSELiePackage : SELiePackage n (stdSECharts n) :=
  (linftySECharts_eq_stdSECharts n).rec (linftySELiePackage n)

/-- Canonical Lie algebra isomorphism from left-invariant derivations on
`Matrix.specialEuclideanSubgroup n` to `LieAlgebra.SpecialEuclidean.se n`. -/
def specialEuclideanLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se n :=
  (stdSELiePackage n).lieEquiv

/-- Canonical Lie algebra isomorphism from `GroupLieAlgebra` of `Matrix.specialEuclideanSubgroup n`
to `LieAlgebra.SpecialEuclidean.se n`. -/
def specialEuclideanSubgroupLieAlgebraLieEquiv :
    GroupLieAlgebra 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n) ≃ₗ⁅ℝ⁆
      LieAlgebra.SpecialEuclidean.se n :=
  (leftInvariantDerivationLieEquivGroupLieAlgebra (I := 𝓘(ℝ, specialEuclideanModel n))
    (G := specialEuclideanSubgroup n)
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, specialEuclideanModel n)) (n := ∞) (by simp)
      (1 : specialEuclideanSubgroup n))).symm.trans
    (specialEuclideanLieEquiv n)

section Exp

open scoped Matrix.Norms.Operator

attribute [local instance] NormedAddCommGroup.toSeminormedAddCommGroup

/-- The abstract Lie-group exponential on `Matrix.specialEuclideanSubgroup n` agrees with the
Banach-algebra matrix exponential under `specialEuclideanLieEquiv n`. -/
theorem coe_specialEuclideanLieExp
    (X : LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n))
    (t : ℝ) :
    (((lieExp (t • X) : specialEuclideanSubgroup n) : GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      NormedSpace.exp (t • (specialEuclideanLieEquiv n X :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) :=
  (stdSELiePackage n).coe_lieExp X t

/-- Evaluating the Lie-group exponential on `(specialEuclideanLieEquiv n).symm X` matches the
matrix exponential of `t • X`. -/
theorem coe_specialEuclideanLieExp_symm
    (X : LieAlgebra.SpecialEuclidean.se n) (t : ℝ) :
    (((lieExp (t • (specialEuclideanLieEquiv n).symm X) : specialEuclideanSubgroup n) :
        GL (Fin (n + 1)) ℝ) :
        Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) =
      NormedSpace.exp (t • (X : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)) := by
  simpa only [LieEquiv.apply_symm_apply] using
    coe_specialEuclideanLieExp n ((specialEuclideanLieEquiv n).symm X) t

end Exp

/-- Compatibility between the Lie-group derivation adjoint `TauCeti.Lie.Ad` and the explicit
matrix/block adjoint `LieAlgebra.SpecialEuclidean.seAd`. -/
@[simp]
theorem specialEuclideanLieEquiv_Ad (g : specialEuclideanSubgroup n)
    (X : LeftInvariantDerivation 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n)) :
    specialEuclideanLieEquiv n (Ad g X) =
      LieAlgebra.SpecialEuclidean.seAd g (specialEuclideanLieEquiv n X) :=
  (stdSELiePackage n).lieEquiv_Ad g X

/-- Compatibility between the tangent adjoint `TauCeti.Lie.adjointContinuousLinearMap` and
`LieAlgebra.SpecialEuclidean.seAd`. -/
theorem specialEuclideanSubgroupLieAlgebraLieEquiv_adjointContinuousLinearMap
    (g : specialEuclideanSubgroup n)
    (ξ : GroupLieAlgebra 𝓘(ℝ, specialEuclideanModel n) (specialEuclideanSubgroup n)) :
    specialEuclideanSubgroupLieAlgebraLieEquiv n (adjointContinuousLinearMap g ξ) =
      LieAlgebra.SpecialEuclidean.seAd g (specialEuclideanSubgroupLieAlgebraLieEquiv n ξ) := by
  have hAd := Ad_leftInvariantDerivationLieEquivGroupLieAlgebra_symm
    (I := 𝓘(ℝ, specialEuclideanModel n)) (G := specialEuclideanSubgroup n)
    (ContMDiffMul.isInteriorPoint (I := 𝓘(ℝ, specialEuclideanModel n)) (n := ∞) (by simp)
      (1 : specialEuclideanSubgroup n)) g ξ
  simpa only [specialEuclideanSubgroupLieAlgebraLieEquiv, LieEquiv.trans_apply,
    specialEuclideanLieEquiv_Ad] using congrArg (specialEuclideanLieEquiv n) hAd.symm

end StandardLieGroup

end Matrix


