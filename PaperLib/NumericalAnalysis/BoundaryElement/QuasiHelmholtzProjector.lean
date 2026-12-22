module

public import PaperLib.NumericalAnalysis.BoundaryElement.ProjectionRescaling
public import PaperLib.NumericalAnalysis.BoundaryElement.SurfaceMeshExt
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Discrete Helmholtz Basis Matrices and Quasi-Helmholtz Projectors

This module constructs the full-column-rank reduced incidence matrices, the invertible primal and
dual discrete Helmholtz basis transformations, and the real and complex Moore–Penrose
quasi-Helmholtz projectors on any universe-polymorphic `BoundaryElement.ClosedOrientableSurfaceMesh`
under standard Lean axioms:

1. **Column-reduced incidence bases**: deleting any single reference face `f₀` from
   `faceEdgeMatrix` (or reference vertex `v₀` from `vertexEdgeMatrix`) produces a full-column-rank
   matrix `reducedFaceEdgeMatrix f₀` of rank `|F| - 1` (respectively `reducedVertexEdgeMatrix v₀`
   of rank `|V| - 1`) with the exact same column space.
2. **Primal and dual discrete Helmholtz transformations**: concatenating `reducedFaceEdgeMatrix f₀`,
   any basis matrix `harmonicBasisMatrix bH` of `quasiHarmonicSubspace`, and
   `reducedVertexEdgeMatrix v₀` yields invertible primal and dual basis matrices
   `helmholtzBasisMatrix` (`D = [Σ H Λ]`) and `dualHelmholtzBasisMatrix` (`D̃ = [Λ H Σ]`), together
   with bundled linear equivalences and two-sided matrix inverses `helmholtzBasisInv` and
   `dualHelmholtzBasisInv`.
3. **Real and complex quasi-Helmholtz projectors**: the star projector
   `starProjector = Σ̃ (Σ̃ᵀ Σ̃)^+ Σ̃ᵀ` and complementary solenoidal projector
   `solenoidalProjector = 1 - starProjector` (together with their complexifications
   `starProjectorComplex` and `solenoidalProjectorComplex`) are nontrivial (`≠ 0`), mutually
   orthogonal Hermitian idempotents that block-diagonalize exactly in the primal discrete Helmholtz
   basis `D` and have Euclidean rescaling condition number `max ‖α‖ ‖α‖⁻¹` for every `α ≠ 0`.

## Main declarations

- `BoundaryElement.ClosedOrientableSurfaceMesh.reducedFaceEdgeMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.reducedVertexEdgeMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.rank_reducedFaceEdgeMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.rank_reducedVertexEdgeMatrix`.
- `BoundaryElement.ClosedOrientableSurfaceMesh.HelmholtzIdx`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.DualHelmholtzIdx`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.harmonicBasisMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.helmholtzBasisMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.helmholtzBasisLinEquiv`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.helmholtzBasisInv`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.dualHelmholtzBasisMatrix`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.dualHelmholtzBasisLinEquiv`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.dualHelmholtzBasisInv`.
- `BoundaryElement.ClosedOrientableSurfaceMesh.starProjector`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.solenoidalProjector`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.starProjector_ne_zero`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.solenoidalProjector_ne_zero`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.helmholtzBasisInv_mul_starProjector_mul`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.helmholtzBasisInv_mul_solenoidalProjector_mul`.
- `BoundaryElement.ClosedOrientableSurfaceMesh.starProjectorComplex`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.solenoidalProjectorComplex`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.starProjectorComplex_ne_zero`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.solenoidalProjectorComplex_ne_zero`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.l2CondNumber_projRescaling_starProjectorComplex_eq`,
  `BoundaryElement.ClosedOrientableSurfaceMesh.l2CondNumber_projRescaling_solenoidalComplex_eq`.

## References

* Chien V. Le, Kristof Cools, *Suppressing Low-Frequency Cancellation Errors in Far-Field
  Computation with the MFIE, Müller, and Multitrace Müller Integral Equations*, arXiv:2608.08314
  (2026) (source licensed under CC BY 4.0).
-/

public section

namespace BoundaryElement

open Matrix

universe uV uE uF

namespace ClosedOrientableSurfaceMesh

variable (M : ClosedOrientableSurfaceMesh.{uV, uE, uF})

/-! ### Column-reduced full-rank incidence matrices -/

private lemma submatrix_compl_mulVec {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix M.E α ℝ) (a₀ : α) (c : {a : α // a ≠ a₀} → ℝ) :
    A.submatrix id Subtype.val *ᵥ c = A *ᵥ (fun a ↦ if h : a = a₀ then 0 else c ⟨a, h⟩) := by
  ext e
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
  have hsum :
      ∑ a : α, A e a * (if h : a = a₀ then (0 : ℝ) else c ⟨a, h⟩) =
        ∑ a ∈ Finset.univ.filter (fun a : α ↦ a ≠ a₀),
          A e a * (if h : a = a₀ then (0 : ℝ) else c ⟨a, h⟩) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    by_cases ha : a = a₀ <;> simp [ha]
  rw [hsum]
  refine Finset.sum_nbij Subtype.val
      (fun a _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.property⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun a ha ↦ ⟨⟨a, (Finset.mem_filter.mp ha).2⟩, Finset.mem_univ _, rfl⟩)
    fun a _ ↦ by simp [a.property]

private lemma submatrix_compl_mulVec_injective {α : Type*} [Fintype α] [DecidableEq α]
    (A : Matrix M.E α ℝ)
    (hker : LinearMap.ker A.mulVecLin = Submodule.span ℝ {Function.const α (1 : ℝ)}) (a₀ : α) :
    Function.Injective (A.submatrix id (Subtype.val : {a : α // a ≠ a₀} → α)).mulVec := by
  intro c₁ c₂ h
  have hsub : A.submatrix id Subtype.val *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  let g : α → ℝ := fun a ↦ if ha : a = a₀ then 0 else (c₁ - c₂) ⟨a, ha⟩
  have hgker : g ∈ LinearMap.ker A.mulVecLin := by
    rw [LinearMap.mem_ker, mulVecLin_apply, ← M.submatrix_compl_mulVec A a₀]
    exact hsub
  rw [hker, Submodule.mem_span_singleton] at hgker
  obtain ⟨β, hβ⟩ := hgker
  have hβ0 : β = 0 := by
    have h0 := congrFun hβ a₀
    simpa only [g, ↓reduceDIte, Pi.smul_apply, Function.const_apply, smul_eq_mul, mul_one] using h0
  subst hβ0
  ext a
  have ha := congrFun hβ a.val
  simp only [g, a.property, ↓reduceDIte, zero_smul, Pi.zero_apply, Pi.sub_apply] at ha
  exact sub_eq_zero.mp ha.symm

/-- The reduced face-edge basis matrix `Σ : Matrix M.E {f : M.F // f ≠ f₀} ℝ`, obtained by
deleting the column indexed by `f₀` from `faceEdgeMatrix`. -/
def reducedFaceEdgeMatrix (f₀ : M.F) : Matrix M.E {f : M.F // f ≠ f₀} ℝ :=
  M.faceEdgeMatrix.submatrix id Subtype.val

/-- Definitional unfolding of `reducedFaceEdgeMatrix`. -/
theorem reducedFaceEdgeMatrix_def (f₀ : M.F) :
    M.reducedFaceEdgeMatrix f₀ = M.faceEdgeMatrix.submatrix id Subtype.val := by rfl

@[simp, grind =] theorem reducedFaceEdgeMatrix_apply (f₀ : M.F) (e : M.E)
    (f : {f : M.F // f ≠ f₀}) :
    M.reducedFaceEdgeMatrix f₀ e f = M.faceEdgeMatrix e f.val := by rfl

/-- `reducedFaceEdgeMatrix f₀` has injective `mulVec` action (full column rank). -/
theorem reducedFaceEdgeMatrix_mulVec_injective (f₀ : M.F) :
    Function.Injective (M.reducedFaceEdgeMatrix f₀).mulVec :=
  M.submatrix_compl_mulVec_injective M.faceEdgeMatrix M.ker_faceEdgeMatrix_eq_span_const f₀

private lemma rank_eq_card_of_mulVec_injective {α : Type*} [Fintype α]
    (A : Matrix M.E α ℝ) (hinj : Function.Injective A.mulVec) :
    A.rank = Fintype.card α := by
  rw [← A.finrank_range_mulVecLin, (LinearEquiv.ofInjective A.mulVecLin hinj).finrank_eq.symm,
    Module.finrank_pi]

/-- `reducedFaceEdgeMatrix f₀` has full column rank `|F| - 1`. -/
@[simp] theorem rank_reducedFaceEdgeMatrix (f₀ : M.F) :
    (M.reducedFaceEdgeMatrix f₀).rank = Fintype.card M.F - 1 := by
  rw [M.rank_eq_card_of_mulVec_injective _ (M.reducedFaceEdgeMatrix_mulVec_injective f₀),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- `reducedFaceEdgeMatrix f₀` has the exact same column space as `faceEdgeMatrix`. -/
theorem range_reducedFaceEdgeMatrix (f₀ : M.F) :
    LinearMap.range (M.reducedFaceEdgeMatrix f₀).mulVecLin =
      LinearMap.range M.faceEdgeMatrix.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, mulVecLin_apply]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, (M.submatrix_compl_mulVec M.faceEdgeMatrix f₀ c).symm.trans hc⟩, ?_⟩
  rintro ⟨x, rfl⟩
  refine ⟨fun f ↦ x f.val - x f₀, ?_⟩
  rw [reducedFaceEdgeMatrix_def, M.submatrix_compl_mulVec]
  ext e
  have heq : (fun f ↦ if h : f = f₀ then 0 else x f - x f₀) = fun f ↦ x f - x f₀ := by
    ext f; split_ifs with hf <;> simp [hf]
  rw [heq, faceEdgeMatrix_mulVec, faceEdgeMatrix_mulVec]
  ring

/-- The reduced vertex-edge basis matrix `Λ : Matrix M.E {v : M.V // v ≠ v₀} ℝ`, obtained by
deleting the column indexed by `v₀` from `vertexEdgeMatrix`. -/
def reducedVertexEdgeMatrix (v₀ : M.V) : Matrix M.E {v : M.V // v ≠ v₀} ℝ :=
  M.vertexEdgeMatrix.submatrix id Subtype.val

/-- Definitional unfolding of `reducedVertexEdgeMatrix`. -/
theorem reducedVertexEdgeMatrix_def (v₀ : M.V) :
    M.reducedVertexEdgeMatrix v₀ = M.vertexEdgeMatrix.submatrix id Subtype.val := by rfl

@[simp, grind =] theorem reducedVertexEdgeMatrix_apply (v₀ : M.V) (e : M.E)
    (v : {v : M.V // v ≠ v₀}) :
    M.reducedVertexEdgeMatrix v₀ e v = M.vertexEdgeMatrix e v.val := by rfl

/-- `reducedVertexEdgeMatrix v₀` has injective `mulVec` action (full column rank). -/
theorem reducedVertexEdgeMatrix_mulVec_injective (v₀ : M.V) :
    Function.Injective (M.reducedVertexEdgeMatrix v₀).mulVec :=
  M.submatrix_compl_mulVec_injective M.vertexEdgeMatrix M.ker_vertexEdgeMatrix_eq_span_const v₀

/-- `reducedVertexEdgeMatrix v₀` has full column rank `|V| - 1`. -/
@[simp] theorem rank_reducedVertexEdgeMatrix (v₀ : M.V) :
    (M.reducedVertexEdgeMatrix v₀).rank = Fintype.card M.V - 1 := by
  rw [M.rank_eq_card_of_mulVec_injective _ (M.reducedVertexEdgeMatrix_mulVec_injective v₀),
    Fintype.card_subtype_compl, Fintype.card_subtype_eq]

/-- `reducedVertexEdgeMatrix v₀` has the exact same column space as `vertexEdgeMatrix`. -/
theorem range_reducedVertexEdgeMatrix (v₀ : M.V) :
    LinearMap.range (M.reducedVertexEdgeMatrix v₀).mulVecLin =
      LinearMap.range M.vertexEdgeMatrix.mulVecLin := by
  ext y
  simp only [LinearMap.mem_range, mulVecLin_apply]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨_, (M.submatrix_compl_mulVec M.vertexEdgeMatrix v₀ c).symm.trans hc⟩, ?_⟩
  rintro ⟨x, rfl⟩
  refine ⟨fun v ↦ x v.val - x v₀, ?_⟩
  rw [reducedVertexEdgeMatrix_def, M.submatrix_compl_mulVec]
  ext e
  have heq : (fun v ↦ if h : v = v₀ then 0 else x v - x v₀) = fun v ↦ x v - x v₀ := by
    ext v; split_ifs with hv <;> simp [hv]
  rw [heq, vertexEdgeMatrix_mulVec, vertexEdgeMatrix_mulVec]
  ring

/-! ### Discrete Helmholtz basis matrices and linear equivalences -/

/-- Column index type for the primal discrete Helmholtz transformation matrix `D = [Σ H Λ]`. -/
abbrev HelmholtzIdx (f₀ : M.F) (v₀ : M.V) : Type (max uF uV) :=
  {f : M.F // f ≠ f₀} ⊕
    (Fin (Module.finrank ℝ M.quasiHarmonicSubspace) ⊕ {v : M.V // v ≠ v₀})

/-- Column index type for the dual discrete Helmholtz transformation matrix `D̃ = [Λ H Σ]`. -/
abbrev DualHelmholtzIdx (f₀ : M.F) (v₀ : M.V) : Type (max uV uF) :=
  {v : M.V // v ≠ v₀} ⊕
    (Fin (Module.finrank ℝ M.quasiHarmonicSubspace) ⊕ {f : M.F // f ≠ f₀})

/-- Cardinality of `HelmholtzIdx` equals `|E|`. -/
theorem card_helmholtzIdx (f₀ : M.F) (v₀ : M.V) :
    Fintype.card (M.HelmholtzIdx f₀ v₀) = Fintype.card M.E := by
  simp only [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fin]
  have he := M.finrank_quasiHarmonicSubspace_add
  have hF : 1 ≤ Fintype.card M.F := Fintype.card_pos
  have hV : 1 ≤ Fintype.card M.V := Fintype.card_pos
  omega

/-- Cardinality of `DualHelmholtzIdx` equals `|E|`. -/
theorem card_dualHelmholtzIdx (f₀ : M.F) (v₀ : M.V) :
    Fintype.card (M.DualHelmholtzIdx f₀ v₀) = Fintype.card M.E := by
  simp only [Fintype.card_sum, Fintype.card_subtype_compl, Fintype.card_subtype_eq,
    Fintype.card_fin]
  have he := M.finrank_quasiHarmonicSubspace_add
  have hF : 1 ≤ Fintype.card M.F := Fintype.card_pos
  have hV : 1 ≤ Fintype.card M.V := Fintype.card_pos
  omega

/-- The matrix `H : Matrix M.E (Fin (dim W^H)) ℝ` whose columns are the basis vectors `bH` of
`M.quasiHarmonicSubspace`. -/
noncomputable def harmonicBasisMatrix
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ :=
  Matrix.of fun e k ↦ (bH k : EuclideanSpace ℝ M.E).ofLp e

/-- Definitional unfolding of `harmonicBasisMatrix`. -/
theorem harmonicBasisMatrix_def
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.harmonicBasisMatrix bH = Matrix.of fun e k ↦ (bH k : EuclideanSpace ℝ M.E).ofLp e := by rfl

@[simp, grind =] theorem harmonicBasisMatrix_apply
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (k : Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) :
    M.harmonicBasisMatrix bH e k = (bH k : EuclideanSpace ℝ M.E).ofLp e := by rfl

/-- Action of `harmonicBasisMatrix bH` on a coefficient vector `c`. -/
theorem harmonicBasisMatrix_mulVec
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (c : Fin (Module.finrank ℝ M.quasiHarmonicSubspace) → ℝ) :
    M.harmonicBasisMatrix bH *ᵥ c =
      (∑ k, c k • (bH k : EuclideanSpace ℝ M.E)).ofLp := by
  ext e
  simp only [Matrix.mulVec, dotProduct, harmonicBasisMatrix_apply, WithLp.ofLp_sum,
    Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- `harmonicBasisMatrix bH` has injective `mulVec` action. -/
theorem harmonicBasisMatrix_mulVec_injective
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Function.Injective (M.harmonicBasisMatrix bH).mulVec := by
  intro c₁ c₂ h
  have hsub : M.harmonicBasisMatrix bH *ᵥ (c₁ - c₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
  rw [harmonicBasisMatrix_mulVec] at hsub
  have hsum : (∑ k, (c₁ - c₂) k • bH k) = 0 := by
    apply Subtype.ext
    apply WithLp.ofLp_injective 2
    simpa only [Submodule.coe_sum, SetLike.val_smul, Submodule.coe_zero, WithLp.ofLp_zero] using
      hsub
  have hlin := Fintype.linearIndependent_iff.mp bH.linearIndependent
  ext k
  exact sub_eq_zero.mp (hlin (c₁ - c₂) hsum k)

/-- `Σ̃ᵀ * H = 0` for every basis `bH` of `quasiHarmonicSubspace`. -/
@[simp] theorem faceEdgeMatrix_transpose_mul_harmonicBasisMatrix
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.faceEdgeMatrixᵀ * M.harmonicBasisMatrix bH = 0 := by
  ext f k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hkf := congrFun (M.mem_quasiHarmonicSubspace_iff.mp (bH k).property).1 f
  simpa only [Matrix.mulVec, dotProduct, transpose_apply, harmonicBasisMatrix_apply,
    Pi.zero_apply] using hkf

/-- `Λ̃ᵀ * H = 0` for every basis `bH` of `quasiHarmonicSubspace`. -/
@[simp] theorem vertexEdgeMatrix_transpose_mul_harmonicBasisMatrix
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.vertexEdgeMatrixᵀ * M.harmonicBasisMatrix bH = 0 := by
  ext v k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hkv := congrFun (M.mem_quasiHarmonicSubspace_iff.mp (bH k).property).2 v
  simpa only [Matrix.mulVec, dotProduct, transpose_apply, harmonicBasisMatrix_apply,
    Pi.zero_apply] using hkv

/-- The primal discrete Helmholtz basis matrix
`D = [Σ H Λ] : Matrix M.E (M.HelmholtzIdx f₀ v₀) ℝ`. -/
noncomputable def helmholtzBasisMatrix (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E (M.HelmholtzIdx f₀ v₀) ℝ :=
  Matrix.fromCols (M.reducedFaceEdgeMatrix f₀)
    (Matrix.fromCols (M.harmonicBasisMatrix bH) (M.reducedVertexEdgeMatrix v₀))

/-- Definitional unfolding of `helmholtzBasisMatrix`. -/
theorem helmholtzBasisMatrix_def (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisMatrix f₀ v₀ bH =
      Matrix.fromCols (M.reducedFaceEdgeMatrix f₀)
        (Matrix.fromCols (M.harmonicBasisMatrix bH) (M.reducedVertexEdgeMatrix v₀)) := by rfl

@[simp, grind =] theorem helmholtzBasisMatrix_apply_inl (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (f : {f : M.F // f ≠ f₀}) :
    M.helmholtzBasisMatrix f₀ v₀ bH e (Sum.inl f) = M.faceEdgeMatrix e f.val := by rfl

@[simp, grind =] theorem helmholtzBasisMatrix_apply_inr_inl (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (k : Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) :
    M.helmholtzBasisMatrix f₀ v₀ bH e (Sum.inr (Sum.inl k)) =
      (bH k : EuclideanSpace ℝ M.E).ofLp e := by rfl

@[simp, grind =] theorem helmholtzBasisMatrix_apply_inr_inr (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (v : {v : M.V // v ≠ v₀}) :
    M.helmholtzBasisMatrix f₀ v₀ bH e (Sum.inr (Sum.inr v)) = M.vertexEdgeMatrix e v.val := by rfl

/-- Action of `helmholtzBasisMatrix` on a block vector `x`. -/
theorem helmholtzBasisMatrix_mulVec (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (x : M.HelmholtzIdx f₀ v₀ → ℝ) :
    M.helmholtzBasisMatrix f₀ v₀ bH *ᵥ x =
      M.reducedFaceEdgeMatrix f₀ *ᵥ (x ∘ Sum.inl) +
        M.harmonicBasisMatrix bH *ᵥ (x ∘ Sum.inr ∘ Sum.inl) +
        M.reducedVertexEdgeMatrix v₀ *ᵥ (x ∘ Sum.inr ∘ Sum.inr) := by
  ext e
  simp only [helmholtzBasisMatrix, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Pi.add_apply, Function.comp_apply]
  ring

/-- The primal discrete Helmholtz basis matrix `D = [Σ H Λ]` has injective `mulVec` action. -/
theorem helmholtzBasisMatrix_mulVec_injective (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Function.Injective (M.helmholtzBasisMatrix f₀ v₀ bH).mulVec := by
  intro x₁ x₂ h
  have hsub : M.helmholtzBasisMatrix f₀ v₀ bH *ᵥ (x₁ - x₂) = 0 := by
    rw [Matrix.mulVec_sub, h, sub_self]
  let y := x₁ - x₂
  let vS : EuclideanSpace ℝ M.E := WithLp.toLp 2 (M.reducedFaceEdgeMatrix f₀ *ᵥ (y ∘ Sum.inl))
  let vH : EuclideanSpace ℝ M.E :=
    WithLp.toLp 2 (M.harmonicBasisMatrix bH *ᵥ (y ∘ Sum.inr ∘ Sum.inl))
  let vL : EuclideanSpace ℝ M.E :=
    WithLp.toLp 2 (M.reducedVertexEdgeMatrix v₀ *ᵥ (y ∘ Sum.inr ∘ Sum.inr))
  have hvS : vS ∈ M.starSubspace := by
    rw [M.starSubspace_def, ← M.range_reducedFaceEdgeMatrix f₀]
    exact ⟨_, ⟨y ∘ Sum.inl, rfl⟩, rfl⟩
  have hvH : vH ∈ M.quasiHarmonicSubspace := by
    change WithLp.toLp 2 (M.harmonicBasisMatrix bH *ᵥ _) ∈ M.quasiHarmonicSubspace
    rw [harmonicBasisMatrix_mulVec, WithLp.toLp_ofLp]
    exact Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ (bH k).property
  have hvL : vL ∈ M.localLoopSubspace := by
    rw [M.localLoopSubspace_def, ← M.range_reducedVertexEdgeMatrix v₀]
    exact ⟨_, ⟨y ∘ Sum.inr ∘ Sum.inr, rfl⟩, rfl⟩
  have hsum0 : vS + vH + vL = 0 := by
    apply WithLp.ofLp_injective 2
    simpa only [vS, vH, vL, WithLp.ofLp_add, WithLp.ofLp_toLp, WithLp.ofLp_zero,
      ← helmholtzBasisMatrix_mulVec] using hsub
  have hvS0 : vS = 0 := by
    have h1 : inner ℝ vS (vS + vH + vL) = 0 := by rw [hsum0, inner_zero_right]
    have h2 : inner ℝ vS vH = 0 := M.starSubspace_ortho_quasiHarmonicSubspace hvS hvH
    have h3 : inner ℝ vS vL = 0 := M.starSubspace_orthogonal_localLoopSubspace hvS hvL
    rw [inner_add_right, inner_add_right, h2, h3, add_zero, add_zero] at h1
    exact inner_self_eq_zero.mp h1
  have hvH0 : vH = 0 := by
    have h1 : inner ℝ vH (vS + vH + vL) = 0 := by rw [hsum0, inner_zero_right]
    have h2 : inner ℝ vH vS = 0 := by
      rw [real_inner_comm]; exact M.starSubspace_ortho_quasiHarmonicSubspace hvS hvH
    have h3 : inner ℝ vH vL = 0 := by
      rw [real_inner_comm]; exact M.localLoopSubspace_ortho_quasiHarmonicSubspace hvL hvH
    rw [inner_add_right, inner_add_right, h2, h3, zero_add, add_zero] at h1
    exact inner_self_eq_zero.mp h1
  have hvL0 : vL = 0 := by simpa only [hvS0, hvH0, zero_add] using hsum0
  have hyS : y ∘ Sum.inl = 0 := M.reducedFaceEdgeMatrix_mulVec_injective f₀
    ((congrArg WithLp.ofLp hvS0).trans (Matrix.mulVec_zero _).symm)
  have hyH : y ∘ Sum.inr ∘ Sum.inl = 0 := M.harmonicBasisMatrix_mulVec_injective bH
    ((congrArg WithLp.ofLp hvH0).trans (Matrix.mulVec_zero _).symm)
  have hyL : y ∘ Sum.inr ∘ Sum.inr = 0 := M.reducedVertexEdgeMatrix_mulVec_injective v₀
    ((congrArg WithLp.ofLp hvL0).trans (Matrix.mulVec_zero _).symm)
  ext idx
  rcases idx with f | (k | v)
  · exact sub_eq_zero.mp (congrFun hyS f)
  · exact sub_eq_zero.mp (congrFun hyH k)
  · exact sub_eq_zero.mp (congrFun hyL v)

/-- The primal discrete Helmholtz basis matrix `D = [Σ H Λ]` is bijective as a linear map. -/
theorem helmholtzBasisMatrix_mulVecLin_bijective (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Function.Bijective (M.helmholtzBasisMatrix f₀ v₀ bH).mulVecLin := by
  have hinj : Function.Injective (M.helmholtzBasisMatrix f₀ v₀ bH).mulVecLin :=
    M.helmholtzBasisMatrix_mulVec_injective f₀ v₀ bH
  have hdim : Module.finrank ℝ (M.HelmholtzIdx f₀ v₀ → ℝ) = Module.finrank ℝ (M.E → ℝ) := by
    rw [Module.finrank_pi, Module.finrank_pi, M.card_helmholtzIdx f₀ v₀]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

/-- The bundled linear equivalence `(M.HelmholtzIdx f₀ v₀ → ℝ) ≃ₗ[ℝ] (M.E → ℝ)` induced by the
primal discrete Helmholtz basis matrix `D = [Σ H Λ]`. -/
noncomputable def helmholtzBasisLinEquiv (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (M.HelmholtzIdx f₀ v₀ → ℝ) ≃ₗ[ℝ] (M.E → ℝ) :=
  LinearEquiv.ofBijective (M.helmholtzBasisMatrix f₀ v₀ bH).mulVecLin
    (M.helmholtzBasisMatrix_mulVecLin_bijective f₀ v₀ bH)

/-- Definitional unfolding of `helmholtzBasisLinEquiv`. -/
theorem helmholtzBasisLinEquiv_def (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisLinEquiv f₀ v₀ bH =
      LinearEquiv.ofBijective (M.helmholtzBasisMatrix f₀ v₀ bH).mulVecLin
        (M.helmholtzBasisMatrix_mulVecLin_bijective f₀ v₀ bH) := by rfl

@[simp, grind =] theorem helmholtzBasisLinEquiv_apply (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (x : M.HelmholtzIdx f₀ v₀ → ℝ) :
    M.helmholtzBasisLinEquiv f₀ v₀ bH x = M.helmholtzBasisMatrix f₀ v₀ bH *ᵥ x := by rfl

/-- The matrix inverse `D⁻¹ : Matrix (M.HelmholtzIdx f₀ v₀) M.E ℝ` of `D = [Σ H Λ]`. -/
noncomputable def helmholtzBasisInv (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.HelmholtzIdx f₀ v₀) M.E ℝ :=
  LinearMap.toMatrix' (M.helmholtzBasisLinEquiv f₀ v₀ bH).symm.toLinearMap

/-- Definitional unfolding of `helmholtzBasisInv`. -/
theorem helmholtzBasisInv_def (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisInv f₀ v₀ bH =
      LinearMap.toMatrix' (M.helmholtzBasisLinEquiv f₀ v₀ bH).symm.toLinearMap := by rfl

/-- Right-inverse identity `D * D⁻¹ = 1` for the primal discrete Helmholtz basis matrix. -/
@[simp] theorem helmholtzBasisMatrix_mul_inv (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisMatrix f₀ v₀ bH * M.helmholtzBasisInv f₀ v₀ bH = 1 := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
    helmholtzBasisInv_def, ← Matrix.mulVecLin_apply (LinearMap.toMatrix' _),
    LinearMap.mulVecLin_toMatrix']
  exact (M.helmholtzBasisLinEquiv f₀ v₀ bH).apply_symm_apply x

/-- Left-inverse identity `D⁻¹ * D = 1` for the primal discrete Helmholtz basis matrix. -/
@[simp] theorem helmholtzBasisInv_mul_matrix (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisInv f₀ v₀ bH * M.helmholtzBasisMatrix f₀ v₀ bH = 1 := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
    helmholtzBasisInv_def, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  exact (M.helmholtzBasisLinEquiv f₀ v₀ bH).symm_apply_apply x

/-- The dual discrete Helmholtz basis matrix
`D̃ = [Λ H Σ] : Matrix M.E (M.DualHelmholtzIdx f₀ v₀) ℝ`, obtained by reversing the star and
local-loop column blocks. -/
noncomputable def dualHelmholtzBasisMatrix (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix M.E (M.DualHelmholtzIdx f₀ v₀) ℝ :=
  Matrix.fromCols (M.reducedVertexEdgeMatrix v₀)
    (Matrix.fromCols (M.harmonicBasisMatrix bH) (M.reducedFaceEdgeMatrix f₀))

/-- Definitional unfolding of `dualHelmholtzBasisMatrix`. -/
theorem dualHelmholtzBasisMatrix_def (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.dualHelmholtzBasisMatrix f₀ v₀ bH =
      Matrix.fromCols (M.reducedVertexEdgeMatrix v₀)
        (Matrix.fromCols (M.harmonicBasisMatrix bH) (M.reducedFaceEdgeMatrix f₀)) := by rfl

@[simp, grind =] theorem dualHelmholtzBasisMatrix_apply_inl (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (v : {v : M.V // v ≠ v₀}) :
    M.dualHelmholtzBasisMatrix f₀ v₀ bH e (Sum.inl v) = M.vertexEdgeMatrix e v.val := by rfl

@[simp, grind =] theorem dualHelmholtzBasisMatrix_apply_inr_inl (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (k : Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) :
    M.dualHelmholtzBasisMatrix f₀ v₀ bH e (Sum.inr (Sum.inl k)) =
      (bH k : EuclideanSpace ℝ M.E).ofLp e := by rfl

@[simp, grind =] theorem dualHelmholtzBasisMatrix_apply_inr_inr (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (e : M.E) (f : {f : M.F // f ≠ f₀}) :
    M.dualHelmholtzBasisMatrix f₀ v₀ bH e (Sum.inr (Sum.inr f)) = M.faceEdgeMatrix e f.val := by rfl

private def dualHelmholtzSwapEquiv (f₀ : M.F) (v₀ : M.V) :
    M.DualHelmholtzIdx f₀ v₀ ≃ M.HelmholtzIdx f₀ v₀ where
  toFun
    | Sum.inl v => Sum.inr (Sum.inr v)
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl k)
    | Sum.inr (Sum.inr f) => Sum.inl f
  invFun
    | Sum.inl f => Sum.inr (Sum.inr f)
    | Sum.inr (Sum.inl k) => Sum.inr (Sum.inl k)
    | Sum.inr (Sum.inr v) => Sum.inl v
  left_inv x := by rcases x with v | (k | f) <;> rfl
  right_inv x := by rcases x with f | (k | v) <;> rfl

/-- The dual discrete Helmholtz basis matrix `D̃ = [Λ H Σ]` is bijective as a linear map. -/
theorem dualHelmholtzBasisMatrix_mulVecLin_bijective (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Function.Bijective (M.dualHelmholtzBasisMatrix f₀ v₀ bH).mulVecLin := by
  let e := M.dualHelmholtzSwapEquiv f₀ v₀
  have hcomp :
      (M.dualHelmholtzBasisMatrix f₀ v₀ bH).mulVecLin =
        (M.helmholtzBasisMatrix f₀ v₀ bH).mulVecLin.comp
          (LinearEquiv.funCongrLeft ℝ ℝ e.symm).toLinearMap := by
    refine LinearMap.ext fun x ↦ funext fun edge ↦ ?_
    have h1 : ∀ f, (LinearEquiv.funCongrLeft ℝ ℝ e.symm) x (Sum.inl f) =
        x (Sum.inr (Sum.inr f)) := fun _ ↦ rfl
    have h2 : ∀ k, (LinearEquiv.funCongrLeft ℝ ℝ e.symm) x (Sum.inr (Sum.inl k)) =
        x (Sum.inr (Sum.inl k)) := fun _ ↦ rfl
    have h3 : ∀ v, (LinearEquiv.funCongrLeft ℝ ℝ e.symm) x (Sum.inr (Sum.inr v)) =
        x (Sum.inl v) := fun _ ↦ rfl
    simp only [mulVecLin_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Matrix.mulVec,
      dotProduct, dualHelmholtzBasisMatrix, helmholtzBasisMatrix, Fintype.sum_sum_type,
      Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, h1, h2, h3]
    ring
  rw [hcomp]
  exact (M.helmholtzBasisMatrix_mulVecLin_bijective f₀ v₀ bH).comp
    (LinearEquiv.funCongrLeft ℝ ℝ e.symm).bijective

/-- The bundled linear equivalence `(M.DualHelmholtzIdx f₀ v₀ → ℝ) ≃ₗ[ℝ] (M.E → ℝ)` induced by the
dual discrete Helmholtz basis matrix `D̃ = [Λ H Σ]`. -/
noncomputable def dualHelmholtzBasisLinEquiv (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    (M.DualHelmholtzIdx f₀ v₀ → ℝ) ≃ₗ[ℝ] (M.E → ℝ) :=
  LinearEquiv.ofBijective (M.dualHelmholtzBasisMatrix f₀ v₀ bH).mulVecLin
    (M.dualHelmholtzBasisMatrix_mulVecLin_bijective f₀ v₀ bH)

/-- Definitional unfolding of `dualHelmholtzBasisLinEquiv`. -/
theorem dualHelmholtzBasisLinEquiv_def (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.dualHelmholtzBasisLinEquiv f₀ v₀ bH =
      LinearEquiv.ofBijective (M.dualHelmholtzBasisMatrix f₀ v₀ bH).mulVecLin
        (M.dualHelmholtzBasisMatrix_mulVecLin_bijective f₀ v₀ bH) := by rfl

@[simp, grind =] theorem dualHelmholtzBasisLinEquiv_apply (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace)
    (x : M.DualHelmholtzIdx f₀ v₀ → ℝ) :
    M.dualHelmholtzBasisLinEquiv f₀ v₀ bH x = M.dualHelmholtzBasisMatrix f₀ v₀ bH *ᵥ x := by rfl

/-- The matrix inverse `D̃⁻¹ : Matrix (M.DualHelmholtzIdx f₀ v₀) M.E ℝ` of `D̃ = [Λ H Σ]`. -/
noncomputable def dualHelmholtzBasisInv (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    Matrix (M.DualHelmholtzIdx f₀ v₀) M.E ℝ :=
  LinearMap.toMatrix' (M.dualHelmholtzBasisLinEquiv f₀ v₀ bH).symm.toLinearMap

/-- Definitional unfolding of `dualHelmholtzBasisInv`. -/
theorem dualHelmholtzBasisInv_def (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.dualHelmholtzBasisInv f₀ v₀ bH =
      LinearMap.toMatrix' (M.dualHelmholtzBasisLinEquiv f₀ v₀ bH).symm.toLinearMap := by rfl

/-- Right-inverse identity `D̃ * D̃⁻¹ = 1` for the dual discrete Helmholtz basis matrix. -/
@[simp] theorem dualHelmholtzBasisMatrix_mul_inv (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.dualHelmholtzBasisMatrix f₀ v₀ bH * M.dualHelmholtzBasisInv f₀ v₀ bH = 1 := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
    dualHelmholtzBasisInv_def, ← Matrix.mulVecLin_apply (LinearMap.toMatrix' _),
    LinearMap.mulVecLin_toMatrix']
  exact (M.dualHelmholtzBasisLinEquiv f₀ v₀ bH).apply_symm_apply x

/-- Left-inverse identity `D̃⁻¹ * D̃ = 1` for the dual discrete Helmholtz basis matrix. -/
@[simp] theorem dualHelmholtzBasisInv_mul_matrix (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.dualHelmholtzBasisInv f₀ v₀ bH * M.dualHelmholtzBasisMatrix f₀ v₀ bH = 1 := by
  refine Matrix.mulVecLin_injective (LinearMap.ext fun x ↦ ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← Matrix.mulVec_mulVec, Matrix.one_mulVec,
    dualHelmholtzBasisInv_def, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  exact (M.dualHelmholtzBasisLinEquiv f₀ v₀ bH).symm_apply_apply x

/-! ### Real and complex quasi-Helmholtz projectors and exact block diagonalization -/

/-- The non-solenoidal (star) quasi-Helmholtz projector
`P^Σ = Σ̃ (Σ̃ᵀ Σ̃)^+ Σ̃ᵀ : Matrix M.E M.E ℝ`. -/
noncomputable def starProjector : Matrix M.E M.E ℝ :=
  M.faceEdgeMatrix * (M.faceEdgeMatrixᵀ * M.faceEdgeMatrix).pinv * M.faceEdgeMatrixᵀ

/-- Definitional unfolding of `starProjector`. -/
theorem starProjector_def :
    M.starProjector =
      M.faceEdgeMatrix * (M.faceEdgeMatrixᵀ * M.faceEdgeMatrix).pinv * M.faceEdgeMatrixᵀ := by rfl

/-- The solenoidal quasi-Helmholtz projector `P^{ΛH} = I - P^Σ : Matrix M.E M.E ℝ`. -/
noncomputable def solenoidalProjector : Matrix M.E M.E ℝ :=
  1 - M.starProjector

/-- Definitional unfolding of `solenoidalProjector`. -/
theorem solenoidalProjector_def :
    M.solenoidalProjector = 1 - M.starProjector := by rfl

/-- Identification of `starProjector` with `BoundaryElement.normalProj M.faceEdgeMatrix`. -/
theorem starProjector_eq_normalProj :
    M.starProjector = normalProj M.faceEdgeMatrix := by
  rw [starProjector_def, normalProj_def,
    Matrix.conjTranspose_eq_transpose_of_trivial M.faceEdgeMatrix]

/-- Identification of `solenoidalProjector` with
`BoundaryElement.normalProjCompl M.faceEdgeMatrix`. -/
theorem solenoidalProjector_eq_normalProjCompl :
    M.solenoidalProjector = normalProjCompl M.faceEdgeMatrix := by
  rw [solenoidalProjector_def, normalProjCompl_def, starProjector_eq_normalProj]

/-- The star projector coincides with the Moore–Penrose range projector `Σ̃ * Σ̃^+`. -/
theorem starProjector_eq_mul_pinv :
    M.starProjector = M.faceEdgeMatrix * M.faceEdgeMatrix.pinv := by
  rw [starProjector_eq_normalProj, normalProj_eq_mul_pinv]

/-- The star projector is idempotent: `P^Σ * P^Σ = P^Σ`. -/
@[simp, grind =] theorem starProjector_mul_self :
    M.starProjector * M.starProjector = M.starProjector := by
  rw [starProjector_eq_normalProj, normalProj_mul_self]

/-- The star projector is symmetric: `(P^Σ)ᵀ = P^Σ`. -/
@[simp] theorem starProjector_transpose : M.starProjectorᵀ = M.starProjector := by
  rw [starProjector_eq_mul_pinv]
  have h := (Matrix.isHermitian_mul_pinv M.faceEdgeMatrix).eq
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The star projector is Hermitian over `ℝ`. -/
theorem isHermitian_starProjector : M.starProjector.IsHermitian := by
  rw [starProjector_eq_normalProj]
  exact isHermitian_normalProj M.faceEdgeMatrix

/-- The solenoidal projector is idempotent: `P^{ΛH} * P^{ΛH} = P^{ΛH}`. -/
@[simp, grind =] theorem solenoidalProjector_mul_self :
    M.solenoidalProjector * M.solenoidalProjector = M.solenoidalProjector := by
  rw [solenoidalProjector_eq_normalProjCompl, normalProjCompl_mul_self]

/-- The solenoidal projector is symmetric: `(P^{ΛH})ᵀ = P^{ΛH}`. -/
@[simp] theorem solenoidalProjector_transpose : M.solenoidalProjectorᵀ = M.solenoidalProjector := by
  rw [solenoidalProjector_def, transpose_sub, transpose_one, starProjector_transpose]

/-- The solenoidal projector is Hermitian over `ℝ`. -/
theorem isHermitian_solenoidalProjector : M.solenoidalProjector.IsHermitian := by
  rw [solenoidalProjector_eq_normalProjCompl]
  exact isHermitian_normalProjCompl M.faceEdgeMatrix

/-- Mutual orthogonality of the quasi-Helmholtz projectors: `P^Σ * P^{ΛH} = 0`. -/
@[simp, grind =] theorem starProjector_mul_solenoidalProjector :
    M.starProjector * M.solenoidalProjector = 0 := by
  rw [solenoidalProjector_def, Matrix.mul_sub, Matrix.mul_one, starProjector_mul_self, sub_self]

/-- Mutual orthogonality of the quasi-Helmholtz projectors: `P^{ΛH} * P^Σ = 0`. -/
@[simp, grind =] theorem solenoidalProjector_mul_starProjector :
    M.solenoidalProjector * M.starProjector = 0 := by
  rw [solenoidalProjector_def, Matrix.sub_mul, Matrix.one_mul, starProjector_mul_self, sub_self]

/-- Partition of unity: `P^Σ + P^{ΛH} = 1`. -/
@[simp, grind =] theorem starProjector_add_solenoidalProjector :
    M.starProjector + M.solenoidalProjector = 1 := by
  rw [solenoidalProjector_def, add_sub_cancel]

/-- Commuted partition of unity: `P^{ΛH} + P^Σ = 1`. -/
@[simp, grind =] theorem solenoidalProjector_add_starProjector :
    M.solenoidalProjector + M.starProjector = 1 := by
  rw [solenoidalProjector_def, sub_add_cancel]

/-- Complement identity `1 - P^Σ = P^{ΛH}`. -/
theorem one_sub_starProjector : 1 - M.starProjector = M.solenoidalProjector :=
  M.solenoidalProjector_def.symm

/-- Complement identity `1 - P^{ΛH} = P^Σ`. -/
theorem one_sub_solenoidalProjector : 1 - M.solenoidalProjector = M.starProjector := by
  rw [solenoidalProjector_def, sub_sub_cancel]

/-- The star projector fixes `faceEdgeMatrix`: `P^Σ * Σ̃ = Σ̃`. -/
@[simp, grind =] theorem starProjector_mul_faceEdgeMatrix :
    M.starProjector * M.faceEdgeMatrix = M.faceEdgeMatrix := by
  rw [starProjector_eq_mul_pinv, Matrix.mul_pinv_mul_self]

@[simp, grind =] theorem starProjector_mul_reducedFaceEdgeMatrix (f₀ : M.F) :
    M.starProjector * M.reducedFaceEdgeMatrix f₀ = M.reducedFaceEdgeMatrix f₀ := by
  ext e f
  have h := congrFun (congrFun M.starProjector_mul_faceEdgeMatrix e) f.val
  simpa only [Matrix.mul_apply, reducedFaceEdgeMatrix_apply] using h

/-- The star projector annihilates `vertexEdgeMatrix`: `P^Σ * Λ̃ = 0`. -/
@[simp, grind =] theorem starProjector_mul_vertexEdgeMatrix :
    M.starProjector * M.vertexEdgeMatrix = 0 := by
  rw [starProjector_def, Matrix.mul_assoc, Matrix.mul_assoc,
    M.faceEdgeMatrix_transpose_mul_vertexEdgeMatrix, Matrix.mul_zero, Matrix.mul_zero]

@[simp, grind =] theorem starProjector_mul_reducedVertexEdgeMatrix (v₀ : M.V) :
    M.starProjector * M.reducedVertexEdgeMatrix v₀ = 0 := by
  ext e v
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have h := congrFun (congrFun M.starProjector_mul_vertexEdgeMatrix e) v.val
  simpa only [Matrix.mul_apply, reducedVertexEdgeMatrix_apply, Matrix.zero_apply] using h

/-- The star projector annihilates every quasi-harmonic basis matrix `H`: `P^Σ * H = 0`. -/
@[simp, grind =] theorem starProjector_mul_harmonicBasisMatrix
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.starProjector * M.harmonicBasisMatrix bH = 0 := by
  rw [starProjector_def, Matrix.mul_assoc, Matrix.mul_assoc,
    M.faceEdgeMatrix_transpose_mul_harmonicBasisMatrix bH, Matrix.mul_zero, Matrix.mul_zero]

/-- The range of `starProjector` in `EuclideanSpace ℝ M.E` is `starSubspace`. -/
theorem range_starProjector :
    Submodule.map (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm.toLinearMap
      (LinearMap.range M.starProjector.mulVecLin) = M.starSubspace := by
  rw [M.starSubspace_def, starProjector_eq_normalProj, range_mulVecLin_normalProj]

/-- The range of `solenoidalProjector` in `EuclideanSpace ℝ M.E` is
`quasiHarmonicSubspace ⊔ localLoopSubspace`. -/
theorem range_solenoidalProjector :
    Submodule.map (WithLp.linearEquiv 2 ℝ (M.E → ℝ)).symm.toLinearMap
      (LinearMap.range M.solenoidalProjector.mulVecLin) =
      M.quasiHarmonicSubspace ⊔ M.localLoopSubspace := by
  rw [← M.starSubspace_orthogonal_eq]
  ext x
  simp only [Submodule.mem_map, LinearMap.mem_range, mulVecLin_apply, LinearEquiv.coe_toLinearMap,
    WithLp.linearEquiv_symm_apply]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    rw [M.mem_starSubspace_orthogonal_iff]
    change M.faceEdgeMatrixᵀ *ᵥ (M.solenoidalProjector *ᵥ z) = 0
    rw [Matrix.mulVec_mulVec]
    have h0 : M.faceEdgeMatrixᵀ * M.solenoidalProjector = 0 := by
      have h := congrArg Matrix.transpose (by
        calc M.solenoidalProjector * M.faceEdgeMatrix
            = (1 - M.starProjector) * M.faceEdgeMatrix := by rw [M.solenoidalProjector_def]
          _ = 0 := by
              rw [Matrix.sub_mul, Matrix.one_mul, starProjector_mul_faceEdgeMatrix, sub_self])
      simpa only [transpose_mul, solenoidalProjector_transpose, transpose_zero] using h
    rw [h0, Matrix.zero_mulVec]
  · intro hx
    refine ⟨x.ofLp, ⟨x.ofLp, ?_⟩, WithLp.toLp_ofLp 2 x⟩
    have hpx : M.starProjector *ᵥ x.ofLp = 0 := by
      rw [starProjector_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        M.mem_starSubspace_orthogonal_iff.mp hx, Matrix.mulVec_zero, Matrix.mulVec_zero]
    rw [solenoidalProjector_def, Matrix.sub_mulVec, Matrix.one_mulVec, hpx, sub_zero]

/-- On every closed orientable surface mesh, `starProjector ≠ 0` because `|F| ≥ 2` implies
`dim starSubspace = |F| - 1 ≥ 1`. -/
theorem starProjector_ne_zero : M.starProjector ≠ 0 := by
  intro h0
  have hrange := M.range_starProjector
  rw [h0, Matrix.mulVecLin_zero, LinearMap.range_zero, Submodule.map_bot] at hrange
  have hdim : Module.finrank ℝ M.starSubspace = 0 := by
    rw [← hrange, finrank_bot]
  rw [M.finrank_starSubspace] at hdim
  have hF := M.card_faces_ge_two
  omega

/-- On every closed orientable surface mesh, `solenoidalProjector ≠ 0` because `|V| ≥ 2` implies
`dim localLoopSubspace = |V| - 1 ≥ 1`. -/
theorem solenoidalProjector_ne_zero : M.solenoidalProjector ≠ 0 := by
  intro h0
  have hrange := M.range_solenoidalProjector
  rw [h0, Matrix.mulVecLin_zero, LinearMap.range_zero, Submodule.map_bot] at hrange
  have hbot : M.localLoopSubspace = ⊥ :=
    le_bot_iff.mp (le_sup_right.trans_eq hrange.symm)
  have hdim : Module.finrank ℝ M.localLoopSubspace = 0 := by
    rw [hbot, finrank_bot]
  rw [M.finrank_localLoopSubspace] at hdim
  have hV := M.card_vertices_ge_two
  omega

/-- Exact block diagonalization of the star projector in the discrete Helmholtz basis `D`:
`D⁻¹ * P^Σ * D = diag(I_{N_f - 1}, 0, 0)`. -/
theorem helmholtzBasisInv_mul_starProjector_mul (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisInv f₀ v₀ bH * M.starProjector * M.helmholtzBasisMatrix f₀ v₀ bH =
      Matrix.fromBlocks (1 : Matrix {f : M.F // f ≠ f₀} {f : M.F // f ≠ f₀} ℝ) 0 0 0 := by
  have hPD :
      M.starProjector * M.helmholtzBasisMatrix f₀ v₀ bH =
        M.helmholtzBasisMatrix f₀ v₀ bH *
          Matrix.fromBlocks (1 : Matrix {f : M.F // f ≠ f₀} {f : M.F // f ≠ f₀} ℝ) 0 0 0 := by
    ext e idx
    rcases idx with f | (k | v)
    · have h1 := congrFun (congrFun (M.starProjector_mul_reducedFaceEdgeMatrix f₀) e) f
      simpa only [helmholtzBasisMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₂₁, Matrix.one_apply, Matrix.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero, mul_ite, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] using h1
    · have h2 := congrFun (congrFun (M.starProjector_mul_harmonicBasisMatrix bH) e) k
      simpa only [helmholtzBasisMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero] using h2
    · have h3 := congrFun (congrFun (M.starProjector_mul_reducedVertexEdgeMatrix v₀) e) v
      simpa only [helmholtzBasisMatrix, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero,
        add_zero] using h3
  calc M.helmholtzBasisInv f₀ v₀ bH * M.starProjector * M.helmholtzBasisMatrix f₀ v₀ bH
      = M.helmholtzBasisInv f₀ v₀ bH * (M.starProjector * M.helmholtzBasisMatrix f₀ v₀ bH) :=
          Matrix.mul_assoc _ _ _
    _ = (M.helmholtzBasisInv f₀ v₀ bH * M.helmholtzBasisMatrix f₀ v₀ bH) *
          Matrix.fromBlocks 1 0 0 0 := by rw [hPD, ← Matrix.mul_assoc]
    _ = Matrix.fromBlocks 1 0 0 0 := by rw [M.helmholtzBasisInv_mul_matrix, Matrix.one_mul]

/-- Exact block diagonalization of the solenoidal projector in the discrete Helmholtz basis `D`:
`D⁻¹ * P^{ΛH} * D = diag(0, I_{dim W^H}, I_{N_v - 1})`. -/
theorem helmholtzBasisInv_mul_solenoidalProjector_mul (f₀ : M.F) (v₀ : M.V)
    (bH : Module.Basis (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ
      M.quasiHarmonicSubspace) :
    M.helmholtzBasisInv f₀ v₀ bH * M.solenoidalProjector * M.helmholtzBasisMatrix f₀ v₀ bH =
      Matrix.fromBlocks (0 : Matrix {f : M.F // f ≠ f₀} {f : M.F // f ≠ f₀} ℝ) 0 0
        (Matrix.fromBlocks
          (1 : Matrix (Fin (Module.finrank ℝ M.quasiHarmonicSubspace))
            (Fin (Module.finrank ℝ M.quasiHarmonicSubspace)) ℝ)
          0 0
          (1 : Matrix {v : M.V // v ≠ v₀} {v : M.V // v ≠ v₀} ℝ)) := by
  calc M.helmholtzBasisInv f₀ v₀ bH * M.solenoidalProjector * M.helmholtzBasisMatrix f₀ v₀ bH
      = M.helmholtzBasisInv f₀ v₀ bH * (1 - M.starProjector) *
          M.helmholtzBasisMatrix f₀ v₀ bH := by rw [M.solenoidalProjector_def]
    _ = M.helmholtzBasisInv f₀ v₀ bH * M.helmholtzBasisMatrix f₀ v₀ bH -
          M.helmholtzBasisInv f₀ v₀ bH * M.starProjector * M.helmholtzBasisMatrix f₀ v₀ bH := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul]
    _ = (1 : Matrix (M.HelmholtzIdx f₀ v₀) (M.HelmholtzIdx f₀ v₀) ℝ) -
          Matrix.fromBlocks 1 0 0 0 := by
          rw [M.helmholtzBasisInv_mul_matrix, M.helmholtzBasisInv_mul_starProjector_mul]
    _ = Matrix.fromBlocks 0 0 0 (Matrix.fromBlocks 1 0 0 1) := by
          ext (i₁ | (i₂ | i₃)) (j₁ | (j₂ | j₃)) <;>
            simp [Matrix.fromBlocks, Matrix.one_apply]

/-! ### Complexified quasi-Helmholtz projectors and rescaling conditioning -/

/-- Complexified non-solenoidal (star) quasi-Helmholtz projector
`P_ℂ^Σ : Matrix M.E M.E ℂ`, obtained by entrywise coercion of `M.starProjector` to `ℂ`. -/
noncomputable def starProjectorComplex : Matrix M.E M.E ℂ :=
  M.starProjector.map Complex.ofReal

/-- Definitional unfolding of `starProjectorComplex`. -/
theorem starProjectorComplex_def :
    M.starProjectorComplex = M.starProjector.map Complex.ofReal := by rfl

@[simp, grind =] theorem starProjectorComplex_apply (e₁ e₂ : M.E) :
    M.starProjectorComplex e₁ e₂ = (M.starProjector e₁ e₂ : ℂ) := by rfl

/-- Complexified solenoidal quasi-Helmholtz projector `P_ℂ^{ΛH} : Matrix M.E M.E ℂ`, obtained by
entrywise coercion of `M.solenoidalProjector` to `ℂ`. -/
noncomputable def solenoidalProjectorComplex : Matrix M.E M.E ℂ :=
  M.solenoidalProjector.map Complex.ofReal

/-- Definitional unfolding of `solenoidalProjectorComplex`. -/
theorem solenoidalProjectorComplex_def :
    M.solenoidalProjectorComplex = M.solenoidalProjector.map Complex.ofReal := by rfl

@[simp, grind =] theorem solenoidalProjectorComplex_apply (e₁ e₂ : M.E) :
    M.solenoidalProjectorComplex e₁ e₂ = (M.solenoidalProjector e₁ e₂ : ℂ) := by rfl

private lemma starProjectorComplex_eq_mapMatrix :
    M.starProjectorComplex = Complex.ofRealHom.mapMatrix M.starProjector := by rfl

private lemma solenoidalProjectorComplex_eq_mapMatrix :
    M.solenoidalProjectorComplex = Complex.ofRealHom.mapMatrix M.solenoidalProjector := by rfl

/-- Complement relation `P_ℂ^{ΛH} = 1 - P_ℂ^Σ`. -/
theorem solenoidalProjectorComplex_eq_one_sub :
    M.solenoidalProjectorComplex = 1 - M.starProjectorComplex := by
  rw [solenoidalProjectorComplex_eq_mapMatrix, starProjectorComplex_eq_mapMatrix,
    solenoidalProjector_def, map_sub, map_one]

/-- Complement relation `1 - P_ℂ^Σ = P_ℂ^{ΛH}`. -/
theorem one_sub_starProjectorComplex :
    1 - M.starProjectorComplex = M.solenoidalProjectorComplex :=
  M.solenoidalProjectorComplex_eq_one_sub.symm

/-- Complement relation `1 - P_ℂ^{ΛH} = P_ℂ^Σ`. -/
theorem one_sub_solenoidalProjectorComplex :
    1 - M.solenoidalProjectorComplex = M.starProjectorComplex := by
  rw [solenoidalProjectorComplex_eq_one_sub, sub_sub_cancel]

/-- The complexified star projector is Hermitian. -/
@[simp] theorem isHermitian_starProjectorComplex : M.starProjectorComplex.IsHermitian := by
  ext e₁ e₂
  simp only [conjTranspose_apply, starProjectorComplex_apply, RCLike.star_def,
    Complex.conj_ofReal]
  exact congrArg Complex.ofReal (congrFun (congrFun M.starProjector_transpose e₁) e₂)

/-- The complexified solenoidal projector is Hermitian. -/
@[simp] theorem isHermitian_solenoidalProjectorComplex :
    M.solenoidalProjectorComplex.IsHermitian := by
  rw [solenoidalProjectorComplex_eq_one_sub]
  exact Matrix.isHermitian_one.sub M.isHermitian_starProjectorComplex

/-- The complexified star projector is idempotent. -/
@[simp, grind =] theorem starProjectorComplex_mul_self :
    M.starProjectorComplex * M.starProjectorComplex = M.starProjectorComplex := by
  rw [starProjectorComplex_eq_mapMatrix, ← map_mul, M.starProjector_mul_self]

/-- The complexified solenoidal projector is idempotent. -/
@[simp, grind =] theorem solenoidalProjectorComplex_mul_self :
    M.solenoidalProjectorComplex * M.solenoidalProjectorComplex = M.solenoidalProjectorComplex := by
  rw [solenoidalProjectorComplex_eq_mapMatrix, ← map_mul, M.solenoidalProjector_mul_self]

/-- Mutual orthogonality `P_ℂ^Σ * P_ℂ^{ΛH} = 0`. -/
@[simp, grind =] theorem starProjectorComplex_mul_solenoidalProjectorComplex :
    M.starProjectorComplex * M.solenoidalProjectorComplex = 0 := by
  rw [starProjectorComplex_eq_mapMatrix, solenoidalProjectorComplex_eq_mapMatrix, ← map_mul,
    M.starProjector_mul_solenoidalProjector, map_zero]

/-- Mutual orthogonality `P_ℂ^{ΛH} * P_ℂ^Σ = 0`. -/
@[simp, grind =] theorem solenoidalProjectorComplex_mul_starProjectorComplex :
    M.solenoidalProjectorComplex * M.starProjectorComplex = 0 := by
  rw [starProjectorComplex_eq_mapMatrix, solenoidalProjectorComplex_eq_mapMatrix, ← map_mul,
    M.solenoidalProjector_mul_starProjector, map_zero]

/-- Partition of unity `P_ℂ^Σ + P_ℂ^{ΛH} = 1`. -/
@[simp, grind =] theorem starProjectorComplex_add_solenoidalProjectorComplex :
    M.starProjectorComplex + M.solenoidalProjectorComplex = 1 := by
  rw [solenoidalProjectorComplex_eq_one_sub, add_sub_cancel]

/-- Commuted partition of unity `P_ℂ^{ΛH} + P_ℂ^Σ = 1`. -/
@[simp, grind =] theorem solenoidalProjectorComplex_add_starProjectorComplex :
    M.solenoidalProjectorComplex + M.starProjectorComplex = 1 := by
  rw [solenoidalProjectorComplex_eq_one_sub, sub_add_cancel]

/-- On every closed orientable surface mesh, `starProjectorComplex ≠ 0`. -/
theorem starProjectorComplex_ne_zero : M.starProjectorComplex ≠ 0 := by
  intro h0
  refine M.starProjector_ne_zero ?_
  ext e₁ e₂
  exact Complex.ofReal_eq_zero.mp (congrFun (congrFun h0 e₁) e₂)

/-- On every closed orientable surface mesh, `solenoidalProjectorComplex ≠ 0`. -/
theorem solenoidalProjectorComplex_ne_zero : M.solenoidalProjectorComplex ≠ 0 := by
  intro h0
  refine M.solenoidalProjector_ne_zero ?_
  ext e₁ e₂
  exact Complex.ofReal_eq_zero.mp (congrFun (congrFun h0 e₁) e₂)

/-- Exact Euclidean condition number of `projRescaling M.starProjectorComplex α` for any nonzero
complex scalar `α ≠ 0`. -/
theorem l2CondNumber_projRescaling_starProjectorComplex_eq {α : ℂ} (hα : α ≠ 0) :
    (projRescaling M.starProjectorComplex α).l2CondNumber = max ‖α‖ ‖α‖⁻¹ :=
  l2CondNumber_projRescaling_eq M.isHermitian_starProjectorComplex M.starProjectorComplex_mul_self
    M.starProjectorComplex_ne_zero
    (by rw [M.one_sub_starProjectorComplex]; exact M.solenoidalProjectorComplex_ne_zero) hα

/-- Exact Euclidean condition number of `projRescaling M.solenoidalProjectorComplex α` for any
nonzero complex scalar `α ≠ 0`. -/
theorem l2CondNumber_projRescaling_solenoidalComplex_eq {α : ℂ} (hα : α ≠ 0) :
    (projRescaling M.solenoidalProjectorComplex α).l2CondNumber = max ‖α‖ ‖α‖⁻¹ :=
  l2CondNumber_projRescaling_eq M.isHermitian_solenoidalProjectorComplex
    M.solenoidalProjectorComplex_mul_self M.solenoidalProjectorComplex_ne_zero
    (by rw [M.one_sub_solenoidalProjectorComplex]; exact M.starProjectorComplex_ne_zero) hα

end ClosedOrientableSurfaceMesh

end BoundaryElement
