module

public import PaperLib.AlgebraicGeometry.FlagVarieties.CompleteFlag
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Geometry.Manifold.ContMDiff.Atlas
public import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Trace
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Smooth Partial Flag Manifolds and Block-Graph Coordinate Charts

This module constructs the smooth real partial flag manifold `Manifold.RealFlagManifold p q` of
nested linear subspaces `E₀ ≤ ⋯ ≤ E_{d-1} ≤ EuclideanSpace ℝ (Fin p)` with prescribed dimension
profile `q : Fin d → ℕ`, under standard Lean axioms.

Following Fulton (1997, Chapter 9) and Ye, Wong, and Lim (2022, Section 2):
1. Each point `F : Manifold.RealFlagManifold p q` carries its nested subspace chain `F.subspace`,
   orthogonal projection operators `F.starProjection`, and cumulative `p × p` orthogonal
   projection matrices `F.projectorMatrix`, together with orthonormal-frame constructors and
   adapted orthogonal-frame existence.
2. The induced cumulative-projector topology embeds `Manifold.RealFlagManifold p q` as the
   closed bounded algebraic locus `Manifold.RealFlagManifold.projectorLocus p q`, yielding
   `T2Space`, `SecondCountableTopology`, and `CompactSpace` instances.
3. Indexing coordinate tiers by `Manifold.flagTier q` defines the strictly-block-lower-triangular
   model space `Manifold.FlagModel p q`, permuted coordinate-graph parametrizations `flagGraph`,
   and rational projector chart-readout maps `readFlagChart`, equipping
   `Manifold.RealFlagManifold p q` with `ChartedSpace` and real-analytic (`ω`, hence `C^k` for
   all `k : ℕ∞ω`) `IsManifold` instances and proving the universal smoothness characterization
   `Manifold.RealFlagManifold.contMDiff_iff_forall_projectorMatrix`.

## Main declarations

* `Manifold.RealFlagManifold`, `Manifold.RealFlagManifold.toPartialFlag`,
  `Manifold.RealFlagManifold.subspace`, `Manifold.RealFlagManifold.starProjection`,
  `Manifold.RealFlagManifold.projectorMatrix`, `Manifold.RealFlagManifold.ofOrthonormalMatrix`,
  `Manifold.RealFlagManifold.nonempty_iff`, `Manifold.RealFlagManifold.exists_orthonormalMatrix`.
* `Manifold.RealFlagManifold.projectorLocus`,
  `Manifold.RealFlagManifold.range_projectorMatrix_eq_projectorLocus`,
  `Manifold.RealFlagManifold.isClosedEmbedding_projectorMatrix`,
  `Manifold.RealFlagManifold.instT2Space`,
  `Manifold.RealFlagManifold.instSecondCountableTopology`,
  `Manifold.RealFlagManifold.instCompactSpace`.
* `Manifold.flagTier`, `Manifold.lt_apply_iff_flagTier_le`, `Manifold.FlagModel`,
  `Manifold.RealFlagManifold.model`, `Manifold.RealFlagManifold.flagGraph`,
  `Manifold.RealFlagManifold.flagChartOpen`, `Manifold.RealFlagManifold.readFlagMatrix`,
  `Manifold.RealFlagManifold.readFlagChart`, `Manifold.RealFlagManifold.exists_flagChartOpen`,
  `Manifold.RealFlagManifold.flagChart`.
* `Manifold.RealFlagManifold.instChartedSpace`, `Manifold.RealFlagManifold.instIsManifold`,
  `Manifold.RealFlagManifold.contMDiff_projectorMatrix`,
  `Manifold.RealFlagManifold.contMDiff_iff_forall_projectorMatrix`.

## References

* Dian Jin, Jeremy Coulson, *Online Subspace Learning on Flag Manifolds for System
  Identification*, arXiv:2511.06416 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ContDiff InnerProductSpace Manifold Matrix Matrix.Norms.Operator
  RealInnerProductSpace Topology

namespace Manifold

/-- The smooth real partial flag manifold $\mathrm{Fl}(q_0, \dots, q_{d-1}; \mathbb{R}^p)$ of
nested subspaces $E_0 \le \dots \le E_{d-1} \le \mathbb{R}^p$ with $\dim_{\mathbb{R}} E_j = q_j$,
realized on `EuclideanSpace ℝ (Fin p)`. -/
@[ext]
structure RealFlagManifold (p : ℕ) {d : ℕ} (q : Fin d → ℕ) : Type where
  /-- The underlying algebraic partial flag in `EuclideanSpace ℝ (Fin p)`. -/
  val : Module.PartialFlag ℝ q (EuclideanSpace ℝ (Fin p))

/-- Tier index of coordinate `i : Fin p` relative to profile `q : Fin d → ℕ`, counting steps
`j : Fin d` with `q j ≤ i.1`. -/
def flagTier {p d : ℕ} (q : Fin d → ℕ) (i : Fin p) : ℕ :=
  (Finset.univ.filter fun j : Fin d ↦ q j ≤ i.val).card

theorem flagTier_def {p d : ℕ} (q : Fin d → ℕ) (i : Fin p) :
    flagTier q i = (Finset.univ.filter fun j : Fin d ↦ q j ≤ i.val).card := by rfl

/-- Every coordinate tier `flagTier q i` is at most `d`. -/
theorem flagTier_le {p d : ℕ} (q : Fin d → ℕ) (i : Fin p) : flagTier q i ≤ d := by
  rw [flagTier_def]; exact (Finset.card_filter_le _ _).trans_eq (Finset.card_fin d)

/-- `flagTier q` is monotone in the coordinate index `i : Fin p`. -/
theorem flagTier_mono {p d : ℕ} (q : Fin d → ℕ) {i l : Fin p} (hil : i ≤ l) :
    flagTier q i ≤ flagTier q l := by
  rw [flagTier_def, flagTier_def]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact hj.trans hil

/-- For monotone `q`, `i.1 < q j` holds if and only if `flagTier q i ≤ j.1`. -/
theorem lt_apply_iff_flagTier_le {p d : ℕ} {q : Fin d → ℕ} (hq : Monotone q)
    {i : Fin p} {j : Fin d} :
    i.val < q j ↔ flagTier q i ≤ j.val := by
  rw [flagTier_def]
  constructor
  · intro hi
    have hsub : (Finset.univ.filter fun k : Fin d ↦ q k ≤ i.val) ⊆ Finset.Iio j := by
      intro k hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
      rw [Finset.mem_Iio]
      by_contra hkj
      exact not_le_of_gt hi ((hq (not_lt.mp hkj)).trans hk)
    exact (Finset.card_le_card hsub).trans_eq (Fin.card_Iio j)
  · contrapose!
    intro hji
    have hsub : Finset.Iic j ⊆ Finset.univ.filter fun k : Fin d ↦ q k ≤ i.val := by
      intro k hk
      simp only [Finset.mem_Iic] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hq hk).trans hji
    exact (Fin.card_Iic j).symm.trans_le (Finset.card_le_card hsub)

/-- The strictly-block-lower-triangular coordinate model subspace for `RealFlagManifold p q`. -/
def FlagModel (p : ℕ) {d : ℕ} (q : Fin d → ℕ) : Submodule ℝ (Matrix (Fin p) (Fin p) ℝ) where
  carrier := { A | ∀ i l : Fin p, flagTier q i ≤ flagTier q l → A i l = 0 }
  add_mem' hA hB i l hil := by simp [hA i l hil, hB i l hil]
  zero_mem' _ _ _ := rfl
  smul_mem' _ _ hA i l hil := by simp [hA i l hil]

@[simp, grind =]
theorem mem_flagModel_iff {p d : ℕ} {q : Fin d → ℕ} {A : Matrix (Fin p) (Fin p) ℝ} :
    A ∈ FlagModel p q ↔ ∀ i l : Fin p, flagTier q i ≤ flagTier q l → A i l = 0 := by rfl

namespace RealFlagManifold

noncomputable section

/-- Local operator-norm topological space instance on real matrices for chart construction. -/
local instance instFlagMatrixLinftyOpTop (m n : Type*) [Fintype m] [Fintype n] :
    TopologicalSpace (Matrix m n ℝ) :=
  Matrix.linftyOpTopologicalSpace m n ℝ

/-- Local seminormed group coercion from normed group for manifold model spaces. -/
local instance instFlagNormedToSeminormed {E : Type*} [NormedAddCommGroup E] :
    SeminormedAddCommGroup E :=
  NormedAddCommGroup.toSeminormedAddCommGroup

/-! ### 1. Carrier, Cumulative Projectors, and Orthonormal Frames -/

section Carrier

variable {p d : ℕ} {q : Fin d → ℕ}

private lemma ofLp_toEuclideanLin {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (M.toEuclideanLin x).ofLp = M *ᵥ x.ofLp := rfl

private lemma toEuclideanLin_mul {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ) :
    (A * B).toEuclideanLin = A.toEuclideanLin ∘ₗ B.toEuclideanLin := by
  ext x a; change ((A * B) *ᵥ x.ofLp) a = (A *ᵥ (B *ᵥ x.ofLp)) a; rw [Matrix.mulVec_mulVec]

/-- Canonical equivalence between `RealFlagManifold p q` and algebraic partial flags in
`EuclideanSpace ℝ (Fin p)`. -/
def toPartialFlag (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    RealFlagManifold p q ≃ Module.PartialFlag ℝ q (EuclideanSpace ℝ (Fin p)) :=
  ⟨RealFlagManifold.val, RealFlagManifold.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem toPartialFlag_def (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    toPartialFlag p q = ⟨RealFlagManifold.val, RealFlagManifold.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩ :=
  by rfl

@[simp] theorem toPartialFlag_apply (F : RealFlagManifold p q) : toPartialFlag p q F = F.val :=
  by rfl

@[simp] theorem toPartialFlag_symm_apply (E : Module.PartialFlag ℝ q (EuclideanSpace ℝ (Fin p))) :
    (toPartialFlag p q).symm E = ⟨E⟩ := by rfl

/-- The `j`-th subspace `E_j ≤ EuclideanSpace ℝ (Fin p)` of a partial flag `F`. -/
def subspace (F : RealFlagManifold p q) (j : Fin d) :
    Submodule ℝ (EuclideanSpace ℝ (Fin p)) := F.val.subspace j

theorem subspace_def (F : RealFlagManifold p q) (j : Fin d) : F.subspace j = F.val.subspace j :=
  by rfl

@[simp] theorem mk_subspace (E : Module.PartialFlag ℝ q (EuclideanSpace ℝ (Fin p))) (j : Fin d) :
    (⟨E⟩ : RealFlagManifold p q).subspace j = E.subspace j := by rfl

/-- Monotonicity `E_i ≤ E_j` (`i ≤ j`) of the subspaces of `F`. -/
theorem subspace_mono (F : RealFlagManifold p q) : Monotone F.subspace := F.val.mono

/-- Exact dimension `finrank ℝ (F.subspace j) = q j`. -/
@[simp] theorem finrank_subspace (F : RealFlagManifold p q) (j : Fin d) :
    Module.finrank ℝ (F.subspace j) = q j := F.val.finrank_subspace j

/-- Two points of `RealFlagManifold p q` are equal iff all their subspaces coincide. -/
theorem ext_subspace {F₁ F₂ : RealFlagManifold p q}
    (h : ∀ j : Fin d, F₁.subspace j = F₂.subspace j) : F₁ = F₂ := by
  ext1; exact Module.PartialFlag.ext (funext h)

/-- The dimension profile of any point in `RealFlagManifold p q` is monotone. -/
theorem monotone_profile (F : RealFlagManifold p q) : Monotone q := fun i j hij ↦ by
  rw [← F.finrank_subspace i, ← F.finrank_subspace j]
  exact Submodule.finrank_mono (F.subspace_mono hij)

/-- Every subspace dimension `q j` of a point in `RealFlagManifold p q` is at most `p`. -/
theorem le_ambient (F : RealFlagManifold p q) (j : Fin d) : q j ≤ p := by
  rw [← F.finrank_subspace j]
  simpa [finrank_euclideanSpace_fin] using Submodule.finrank_le (F.subspace j)

/-- Orthogonal projection operator onto `F.subspace j` in `EuclideanSpace ℝ (Fin p)`. -/
def starProjection (F : RealFlagManifold p q) (j : Fin d) :
    EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) := (F.subspace j).starProjection

theorem starProjection_def (F : RealFlagManifold p q) (j : Fin d) :
    F.starProjection j = (F.subspace j).starProjection := by rfl

@[simp] theorem range_starProjection (F : RealFlagManifold p q) (j : Fin d) :
    LinearMap.range (F.starProjection j).toLinearMap = F.subspace j := by
  rw [starProjection_def]; exact (F.subspace j).range_starProjection

@[simp] theorem ker_starProjection (F : RealFlagManifold p q) (j : Fin d) :
    LinearMap.ker (F.starProjection j).toLinearMap = (F.subspace j)ᗮ := by
  rw [starProjection_def]; exact (F.subspace j).ker_starProjection

/-- The `p × p` orthogonal projection matrix representing `F.starProjection j` in the standard
orthonormal basis of `EuclideanSpace ℝ (Fin p)`. -/
def projectorMatrix (F : RealFlagManifold p q) (j : Fin d) : Matrix (Fin p) (Fin p) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm (F.starProjection j)

theorem projectorMatrix_def (F : RealFlagManifold p q) (j : Fin d) :
    F.projectorMatrix j =
      (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).symm (F.starProjection j) := by rfl

@[simp] theorem toEuclideanCLM_projectorMatrix (F : RealFlagManifold p q) (j : Fin d) :
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) (F.projectorMatrix j) = F.starProjection j := by
  rw [projectorMatrix_def]; exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).apply_symm_apply _

@[simp] theorem toEuclideanLin_projectorMatrix (F : RealFlagManifold p q) (j : Fin d) :
    Matrix.toEuclideanLin (F.projectorMatrix j) = (F.starProjection j).toLinearMap := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin (n := Fin p) (𝕜 := ℝ),
    toEuclideanCLM_projectorMatrix]

/-- Entrywise inner-product formula for `F.projectorMatrix j` in the standard orthonormal basis
`EuclideanSpace.single a 1`. -/
theorem projectorMatrix_apply (F : RealFlagManifold p q) (j : Fin d) (a b : Fin p) :
    F.projectorMatrix j a b =
      ⟪EuclideanSpace.single a (1 : ℝ),
        F.starProjection j (EuclideanSpace.single b (1 : ℝ))⟫ := by
  have hlin : (F.starProjection j (EuclideanSpace.single b 1)).ofLp a =
      F.projectorMatrix j a b := by
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin p) ↦ v.ofLp a)
      (congrFun (congrArg DFunLike.coe (toEuclideanLin_projectorMatrix F j))
        (EuclideanSpace.single b 1))
    rw [ofLp_toEuclideanLin] at h
    simpa [Matrix.mulVec, dotProduct, EuclideanSpace.single] using h.symm
  rw [← hlin, EuclideanSpace.inner_single_left]; simp

/-- Every `F.projectorMatrix j` is symmetric. -/
theorem projectorMatrix_isSymm (F : RealFlagManifold p q) (j : Fin d) :
    (F.projectorMatrix j).IsSymm := by
  change (F.projectorMatrix j)ᵀ = F.projectorMatrix j
  have hstar : star (F.projectorMatrix j) = F.projectorMatrix j := by
    rw [projectorMatrix_def, ← map_star, starProjection_def,
      (isSelfAdjoint_starProjection (F.subspace j)).star_eq]
  simpa [Matrix.star_eq_conjTranspose] using hstar

@[simp]
theorem projectorMatrix_transpose (F : RealFlagManifold p q) (j : Fin d) :
    (F.projectorMatrix j)ᵀ = F.projectorMatrix j :=
  F.projectorMatrix_isSymm j

/-- Every `F.projectorMatrix j` is idempotent. -/
@[simp]
theorem projectorMatrix_mul_self (F : RealFlagManifold p q) (j : Fin d) :
    F.projectorMatrix j * F.projectorMatrix j = F.projectorMatrix j := by
  rw [projectorMatrix_def, ← map_mul]; congr 1
  rw [starProjection_def]; exact (F.subspace j).isIdempotentElem_starProjection

/-- Cumulative nesting absorption `P_i P_j = P_i` for `i ≤ j`. -/
theorem projectorMatrix_mul_of_le (F : RealFlagManifold p q) {i j : Fin d} (hij : i ≤ j) :
    F.projectorMatrix i * F.projectorMatrix j = F.projectorMatrix i := by
  rw [projectorMatrix_def, projectorMatrix_def, ← map_mul]; congr 1
  ext x : 1
  have hx : x - F.starProjection j x ∈ LinearMap.ker (F.starProjection i).toLinearMap := by
    rw [ker_starProjection, starProjection_def]
    exact Submodule.orthogonal_le (F.subspace_mono hij)
      (Submodule.sub_starProjection_mem_orthogonal x)
  have hzero : F.starProjection i (x - F.starProjection j x) = 0 := hx
  rw [map_sub, sub_eq_zero] at hzero; exact hzero.symm

/-- Reverse nesting absorption `P_j P_i = P_i` for `i ≤ j`. -/
theorem projectorMatrix_mul_of_ge (F : RealFlagManifold p q) {i j : Fin d} (hij : i ≤ j) :
    F.projectorMatrix j * F.projectorMatrix i = F.projectorMatrix i := by
  have h := congrArg Matrix.transpose (F.projectorMatrix_mul_of_le hij)
  simpa [Matrix.transpose_mul] using h

/-- The trace of `F.projectorMatrix j` equals `(q j : ℝ)`. -/
@[simp]
theorem projectorMatrix_trace (F : RealFlagManifold p q) (j : Fin d) :
    (F.projectorMatrix j).trace = (q j : ℝ) := by
  let b := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
  have hmat : LinearMap.toMatrix b b (F.starProjection j).toLinearMap = F.projectorMatrix j := by
    apply (Matrix.toLin b b).injective
    rw [Matrix.toLin_toMatrix, ← Matrix.toEuclideanLin_eq_toLin_orthonormal,
      toEuclideanLin_projectorMatrix]
  rw [← hmat, ← LinearMap.trace_eq_matrix_trace ℝ b]
  have hidem : IsIdempotentElem (F.starProjection j).toLinearMap := by
    rw [starProjection_def]
    exact ContinuousLinearMap.IsIdempotentElem.toLinearMap
      (F.subspace j).isIdempotentElem_starProjection
  rw [(LinearMap.IsIdempotentElem.isProj_range _ hidem).trace, range_starProjection,
    finrank_subspace]

/-- The cumulative projector tuple `F ↦ F.projectorMatrix` is injective. -/
theorem projectorMatrix_injective :
    Function.Injective (RealFlagManifold.projectorMatrix (p := p) (q := q)) := by
  intro F₁ F₂ h; apply ext_subspace; intro j
  rw [← F₁.range_starProjection j, ← F₂.range_starProjection j,
    ← F₁.toEuclideanLin_projectorMatrix j, ← F₂.toEuclideanLin_projectorMatrix j, congrFun h j]

private lemma starProjection_range_eq_of_isSymm_idempotent
    {P : Matrix (Fin p) (Fin p) ℝ} (hsym : P.IsSymm) (hidem : P * P = P) :
    (LinearMap.range P.toEuclideanLin).starProjection =
      Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P := by
  set L : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
    Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P
  have hidemL : IsIdempotentElem L := by change L * L = L; rw [← map_mul, hidem]
  have hsaL : IsSelfAdjoint L := by
    change star L = L
    rw [← map_star, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hsym.eq]
  obtain ⟨_, hP⟩ := isStarProjection_iff_eq_starProjection_range.mp ⟨hidemL, hsaL⟩
  have hrange : LinearMap.range L.toLinearMap = LinearMap.range P.toEuclideanLin :=
    congrArg LinearMap.range (Matrix.coe_toEuclideanCLM_eq_toEuclideanLin P)
  rw [hP]; congr 1

private lemma range_toEuclideanLin_eq_span_cols {k : ℕ} (M : Matrix (Fin p) (Fin k) ℝ) :
    LinearMap.range M.toEuclideanLin =
      Submodule.span ℝ (Set.range fun l : Fin k ↦ WithLp.toLp 2 (fun i ↦ M i l)) := by
  ext y; rw [LinearMap.mem_range, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨x.ofLp, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨WithLp.toLp 2 c, ?_⟩⟩
  · rw [← hx]; ext i; simp [Matrix.mulVec, dotProduct, mul_comm]
  · rw [← hc]; ext i; simp [Matrix.mulVec, dotProduct, mul_comm]

private lemma submatrix_castLE_orthonormal {r k : ℕ} {U : Matrix (Fin p) (Fin r) ℝ}
    (hU : Uᵀ * U = 1) (hk : k ≤ r) :
    (U.submatrix id (Fin.castLE hk))ᵀ * U.submatrix id (Fin.castLE hk) = 1 := by
  ext a b
  have h := congrFun (congrFun hU (Fin.castLE hk a)) (Fin.castLE hk b)
  simpa [Matrix.mul_apply, Matrix.one_apply, Fin.castLE_inj] using h

/-- Constructs a partial flag in `RealFlagManifold p q` from a `p × r` matrix `U` with orthonormal
columns (`Uᵀ * U = 1`) by taking the span of the first `q j` columns at step `j`. -/
def ofOrthonormalMatrix {r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) :
    RealFlagManifold p q :=
  ⟨{ subspace := fun j ↦
       LinearMap.range (U.submatrix id (Fin.castLE (hq_le j))).toEuclideanLin
     finiteDimensional := inferInstance
     mono := fun i j hij ↦ by
       let J : Matrix (Fin (q j)) (Fin (q i)) ℝ :=
         (1 : Matrix (Fin (q j)) (Fin (q j)) ℝ).submatrix id (Fin.castLE (hq_mono hij))
       have hfac : U.submatrix id (Fin.castLE (hq_le i)) =
           U.submatrix id (Fin.castLE (hq_le j)) * J := by
         ext a l; simp [J, Matrix.mul_apply, Matrix.one_apply]
       rintro _ ⟨x, rfl⟩; refine ⟨J.toEuclideanLin x, ?_⟩
       rw [hfac, toEuclideanLin_mul, LinearMap.comp_apply]
     finrank_subspace := fun j ↦ by
       set Uj := U.submatrix id (Fin.castLE (hq_le j))
       have hUj : Ujᵀ * Uj = 1 := submatrix_castLE_orthonormal hU (hq_le j)
       have hinj : Function.Injective Uj.toEuclideanLin := fun x y hxy ↦ by
         have h1 : (Ujᵀ * Uj).toEuclideanLin x = (Ujᵀ * Uj).toEuclideanLin y := by
           rw [toEuclideanLin_mul, LinearMap.comp_apply, LinearMap.comp_apply, hxy]
         simpa [hUj] using h1
       rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin] }⟩

@[simp]
theorem ofOrthonormalMatrix_subspace {r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) (j : Fin d) :
    (ofOrthonormalMatrix U hU hq_mono hq_le).subspace j =
      LinearMap.range (U.submatrix id (Fin.castLE (hq_le j))).toEuclideanLin := by rfl

/-- Column-span description of `(ofOrthonormalMatrix U hU hq_mono hq_le).subspace j`. -/
theorem ofOrthonormalMatrix_subspace_eq_span {r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) (j : Fin d) :
    (ofOrthonormalMatrix U hU hq_mono hq_le).subspace j =
      Submodule.span ℝ
        (Set.range fun l : Fin (q j) ↦ WithLp.toLp 2 (fun i ↦ U i (Fin.castLE (hq_le j) l))) := by
  rw [ofOrthonormalMatrix_subspace]; exact range_toEuclideanLin_eq_span_cols _

/-- The `j`-th projector matrix of `ofOrthonormalMatrix U hU hq_mono hq_le` is `U_j U_jᵀ`. -/
@[simp]
theorem projectorMatrix_ofOrthonormalMatrix {r : ℕ} (U : Matrix (Fin p) (Fin r) ℝ)
    (hU : Uᵀ * U = 1) (hq_mono : Monotone q) (hq_le : ∀ j : Fin d, q j ≤ r) (j : Fin d) :
    (ofOrthonormalMatrix U hU hq_mono hq_le).projectorMatrix j =
      U.submatrix id (Fin.castLE (hq_le j)) * (U.submatrix id (Fin.castLE (hq_le j)))ᵀ := by
  set Uj := U.submatrix id (Fin.castLE (hq_le j))
  have hUj : Ujᵀ * Uj = 1 := submatrix_castLE_orthonormal hU (hq_le j)
  let P := Uj * Ujᵀ
  have hPsym : P.IsSymm := by simp [P, Matrix.IsSymm, Matrix.transpose_mul]
  have hPidem : P * P = P := by
    calc (Uj * Ujᵀ) * (Uj * Ujᵀ) = Uj * (Ujᵀ * Uj) * Ujᵀ := by simp [Matrix.mul_assoc]
      _ = P := by simp [P, hUj]
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range Uj.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; refine ⟨Ujᵀ.toEuclideanLin x, ?_⟩
      change (Uj.toEuclideanLin ∘ₗ Ujᵀ.toEuclideanLin) x = P.toEuclideanLin x
      rw [← toEuclideanLin_mul]
    · rintro _ ⟨x, rfl⟩; refine ⟨Uj.toEuclideanLin x, ?_⟩
      have : (Uj * (Ujᵀ * Uj)).toEuclideanLin x = Uj.toEuclideanLin x := by simp [hUj]
      simpa [P, toEuclideanLin_mul, Matrix.mul_assoc] using this
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_projectorMatrix, starProjection_def, ofOrthonormalMatrix_subspace]
  change _ = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P
  rw [← starProjection_range_eq_of_isSymm_idempotent hPsym hPidem]; congr 1; exact hrange.symm

/-- `RealFlagManifold p q` is nonempty if and only if `q` is monotone and bounded by `p`. -/
theorem nonempty_iff :
    Nonempty (RealFlagManifold p q) ↔ Monotone q ∧ ∀ j : Fin d, q j ≤ p :=
  ⟨fun ⟨F⟩ ↦ ⟨F.monotone_profile, F.le_ambient⟩,
    fun ⟨hm, hle⟩ ↦ ⟨ofOrthonormalMatrix (1 : Matrix (Fin p) (Fin p) ℝ) (by simp) hm hle⟩⟩

private lemma exists_adapted_orthonormal
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] :
    ∀ {m : ℕ} (E : Fin m → Submodule ℝ V), Monotone E →
      ∃ v : Fin (Module.finrank ℝ V) → V, Orthonormal ℝ v ∧
        ∀ (j : Fin m) (hj : Module.finrank ℝ (E j) ≤ Module.finrank ℝ V),
          E j = Submodule.span ℝ (Set.range fun l : Fin (Module.finrank ℝ (E j)) ↦
            v (Fin.castLE hj l))
  | 0, _, _ =>
      ⟨stdOrthonormalBasis ℝ V, (stdOrthonormalBasis ℝ V).orthonormal, fun j ↦ Fin.elim0 j⟩
  | m + 1, E, hE => by
      let W : Submodule ℝ V := E (Fin.last m)
      let E' : Fin m → Submodule ℝ W := fun j ↦ (E j.castSucc).comap W.subtype
      have hle_W (j : Fin m) : E j.castSucc ≤ W := hE (Fin.le_last j.castSucc)
      have hmap_E' (j : Fin m) : (E' j).map W.subtype = E j.castSucc := by
        simpa [E', Submodule.map_comap_eq] using inf_eq_right.mpr (hle_W j)
      have hfin_E' (j : Fin m) : Module.finrank ℝ (E' j) = Module.finrank ℝ (E j.castSucc) := by
        rw [← hmap_E' j, Submodule.finrank_map_subtype_eq]
      have hmono_E' : Monotone E' := fun i j hij _ hx ↦
        hE (Fin.castSucc_le_castSucc_iff.mpr hij) hx
      obtain ⟨vW, hvW_orth, hbW⟩ := exists_adapted_orthonormal E' hmono_E'
      let bPerp := stdOrthonormalBasis ℝ ↥Wᗮ
      have hsum : Module.finrank ℝ W + Module.finrank ℝ ↥Wᗮ = Module.finrank ℝ V :=
        Submodule.finrank_add_finrank_orthogonal W
      let v0 : Fin (Module.finrank ℝ W + Module.finrank ℝ ↥Wᗮ) → V :=
        Fin.addCases (fun i ↦ (vW i : V)) (fun i ↦ (bPerp i : V))
      have hv0 : Orthonormal ℝ v0 := by
        rw [orthonormal_iff_ite]; intro a b
        refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_) a <;>
          refine Fin.addCases (fun l ↦ ?_) (fun l ↦ ?_) b
        · simpa [v0, Fin.castAdd_inj] using orthonormal_iff_ite.mp hvW_orth i l
        · have hne : Fin.castAdd (Module.finrank ℝ ↥Wᗮ) i ≠
              Fin.natAdd (Module.finrank ℝ W) l := fun heq ↦ by
            have hval := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := i.isLt; omega
          simp [v0, hne, Submodule.inner_right_of_mem_orthogonal (vW i).property (bPerp l).property]
        · have hne : Fin.natAdd (Module.finrank ℝ W) i ≠
              Fin.castAdd (Module.finrank ℝ ↥Wᗮ) l := fun heq ↦ by
            have hval := congrArg Fin.val heq
            simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := l.isLt; omega
          simp [v0, hne, Submodule.inner_left_of_mem_orthogonal (vW l).property (bPerp i).property]
        · simpa [v0, Fin.natAdd_inj] using orthonormal_iff_ite.mp bPerp.orthonormal i l
      let v : Fin (Module.finrank ℝ V) → V := v0 ∘ Fin.cast hsum.symm
      have hv : Orthonormal ℝ v := hv0.comp _ (Fin.cast_injective _)
      refine ⟨v, hv, Fin.lastCases (fun hj ↦ ?_) (fun j₀ hj ↦ ?_)⟩
      · refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
        · rw [Submodule.span_le]; rintro _ ⟨l, rfl⟩
          have hcast : Fin.cast hsum.symm (Fin.castLE hj l) = Fin.castAdd _ l := by ext; rfl
          simp [v, v0, hcast]
        · have hli : LinearIndependent ℝ
              (fun l : Fin (Module.finrank ℝ W) ↦ v (Fin.castLE hj l)) :=
            hv.linearIndependent.comp _ (Fin.castLE_injective hj)
          rw [finrank_span_eq_card hli, Fintype.card_fin]
      · have hjW : Module.finrank ℝ (E' j₀) ≤ Module.finrank ℝ W := Submodule.finrank_le (E' j₀)
        have hspanW := congrArg (Submodule.map W.subtype) (hbW j₀ hjW)
        rw [hmap_E' j₀, Submodule.map_span, ← Set.range_comp] at hspanW
        refine hspanW.trans (congrArg (Submodule.span ℝ) ?_)
        ext x; simp only [Set.mem_range, Function.comp_apply]
        refine ⟨fun ⟨l, hl⟩ ↦ ⟨Fin.cast (hfin_E' j₀) l, ?_⟩,
          fun ⟨l, hl⟩ ↦ ⟨Fin.cast (hfin_E' j₀).symm l, ?_⟩⟩
        · rw [← hl]
          have hcast : Fin.cast hsum.symm (Fin.castLE hj (Fin.cast (hfin_E' j₀) l)) =
              Fin.castAdd _ (Fin.castLE hjW l) := by ext; rfl
          simp [v, v0, hcast]
        · rw [← hl]
          have hcast : Fin.cast hsum.symm (Fin.castLE hj l) =
              Fin.castAdd _ (Fin.castLE hjW (Fin.cast (hfin_E' j₀).symm l)) := by ext; rfl
          simp [v, v0, hcast]

/-- Every partial flag `F : RealFlagManifold p q` admits an adapted orthogonal matrix
`U : Matrix (Fin p) (Fin p) ℝ` (`Uᵀ * U = 1`) whose leading `q j` columns span `F.subspace j`
and express `F.projectorMatrix j = U_j U_jᵀ`. -/
theorem exists_orthonormalMatrix (F : RealFlagManifold p q) :
    ∃ (U : Matrix (Fin p) (Fin p) ℝ) (hU : Uᵀ * U = 1),
      ofOrthonormalMatrix U hU F.monotone_profile F.le_ambient = F ∧
      ∀ j : Fin d,
        F.subspace j =
          LinearMap.range (U.submatrix id (Fin.castLE (F.le_ambient j))).toEuclideanLin ∧
        F.projectorMatrix j =
          U.submatrix id (Fin.castLE (F.le_ambient j)) *
            (U.submatrix id (Fin.castLE (F.le_ambient j)))ᵀ := by
  obtain ⟨v, hv, hb⟩ := exists_adapted_orthonormal F.subspace F.subspace_mono
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) = p := finrank_euclideanSpace_fin
  let U : Matrix (Fin p) (Fin p) ℝ := fun i l ↦ (v (Fin.cast hdim.symm l)).ofLp i
  have hU : Uᵀ * U = 1 := by
    ext l₁ l₂
    have horth := orthonormal_iff_ite.mp hv (Fin.cast hdim.symm l₁) (Fin.cast hdim.symm l₂)
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    change ∑ i : Fin p, U i l₁ * U i l₂ = (1 : Matrix (Fin p) (Fin p) ℝ) l₁ l₂
    simpa [U, Matrix.one_apply, dotProduct, mul_comm, Fin.ext_iff] using horth
  have hF : ofOrthonormalMatrix U hU F.monotone_profile F.le_ambient = F := by
    apply ext_subspace; intro j; rw [ofOrthonormalMatrix_subspace_eq_span]
    have hj : Module.finrank ℝ (F.subspace j) ≤
        Module.finrank ℝ (EuclideanSpace ℝ (Fin p)) := Submodule.finrank_le _
    rw [hb j hj]; congr 1; ext x; simp only [Set.mem_range]
    refine ⟨fun ⟨l, hl⟩ ↦ ⟨Fin.cast (F.finrank_subspace j).symm l, ?_⟩,
      fun ⟨l, hl⟩ ↦ ⟨Fin.cast (F.finrank_subspace j) l, ?_⟩⟩
    · rw [← hl]; ext i
      have hidx : Fin.castLE hj (Fin.cast (F.finrank_subspace j).symm l) =
          Fin.cast hdim.symm (Fin.castLE (F.le_ambient j) l) := by ext; rfl
      simp [U, hidx]
    · rw [← hl]; ext i
      have hidx : Fin.cast hdim.symm (Fin.castLE (F.le_ambient j)
          (Fin.cast (F.finrank_subspace j) l)) = Fin.castLE hj l := by ext; rfl
      simp [U, hidx]
  exact ⟨U, hU, hF, fun j ↦ ⟨by rw [← hF, ofOrthonormalMatrix_subspace],
    by rw [← hF, projectorMatrix_ofOrthonormalMatrix]⟩⟩

end Carrier

/-! ### 2. Topology, Projector Locus, and Compactness -/

section Topology

variable {p d : ℕ} {q : Fin d → ℕ}

/-- Topology on `RealFlagManifold p q` induced by the cumulative orthogonal projector map
`RealFlagManifold.projectorMatrix`. -/
instance instTopologicalSpace : TopologicalSpace (RealFlagManifold p q) :=
  TopologicalSpace.induced RealFlagManifold.projectorMatrix inferInstance

/-- Continuity of the cumulative projector tuple `RealFlagManifold.projectorMatrix`. -/
@[fun_prop] theorem continuous_projectorMatrix :
    Continuous (RealFlagManifold.projectorMatrix (p := p) (q := q)) := continuous_induced_dom

/-- Continuity of each `j`-th orthogonal projector matrix `F ↦ F.projectorMatrix j`. -/
@[fun_prop] theorem continuous_projectorMatrix_apply (j : Fin d) :
    Continuous (fun F : RealFlagManifold p q ↦ F.projectorMatrix j) :=
  (continuous_apply j).comp continuous_projectorMatrix

/-- The closed bounded algebraic locus of cumulative orthogonal projector tuples of profile `q`
in `Fin d → Matrix (Fin p) (Fin p) ℝ`. -/
def projectorLocus (p : ℕ) {d : ℕ} (q : Fin d → ℕ) : Set (Fin d → Matrix (Fin p) (Fin p) ℝ) :=
  { P | (∀ j : Fin d, (P j).IsSymm ∧ P j * P j = P j ∧ (P j).trace = (q j : ℝ)) ∧
    ∀ i j : Fin d, i ≤ j → P i * P j = P i }

theorem projectorLocus_def (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    projectorLocus p q =
      { P | (∀ j : Fin d, (P j).IsSymm ∧ P j * P j = P j ∧ (P j).trace = (q j : ℝ)) ∧
        ∀ i j : Fin d, i ≤ j → P i * P j = P i } := by rfl

@[simp, grind =] theorem mem_projectorLocus_iff {P : Fin d → Matrix (Fin p) (Fin p) ℝ} :
    P ∈ projectorLocus p q ↔
      (∀ j : Fin d, (P j).IsSymm ∧ P j * P j = P j ∧ (P j).trace = (q j : ℝ)) ∧
        ∀ i j : Fin d, i ≤ j → P i * P j = P i := by rfl

/-- Every `F.projectorMatrix` lies in `projectorLocus p q`. -/
theorem projectorMatrix_mem_projectorLocus (F : RealFlagManifold p q) :
    F.projectorMatrix ∈ projectorLocus p q :=
  ⟨fun j ↦ ⟨F.projectorMatrix_isSymm j, F.projectorMatrix_mul_self j, F.projectorMatrix_trace j⟩,
    fun _ _ hij ↦ F.projectorMatrix_mul_of_le hij⟩

/-- The image of `RealFlagManifold.projectorMatrix` is `projectorLocus p q`. -/
theorem range_projectorMatrix_eq_projectorLocus :
    Set.range (RealFlagManifold.projectorMatrix (p := p) (q := q)) = projectorLocus p q := by
  ext P; simp only [Set.mem_range, mem_projectorLocus_iff]
  refine ⟨fun ⟨F, hF⟩ ↦ hF ▸ F.projectorMatrix_mem_projectorLocus, ?_⟩
  rintro ⟨hdiag, hnest⟩
  let E : Fin d → Submodule ℝ (EuclideanSpace ℝ (Fin p)) :=
    fun j ↦ LinearMap.range (P j).toEuclideanLin
  have hmono : Monotone E := fun i j hij ↦ by
    have hmul : P j * P i = P i := by
      have ht := congrArg Matrix.transpose (hnest i j hij)
      simpa [Matrix.transpose_mul, (hdiag i).1.eq, (hdiag j).1.eq] using ht
    rintro _ ⟨x, rfl⟩; refine ⟨(P i).toEuclideanLin x, ?_⟩
    simpa [toEuclideanLin_mul] using
      congrFun (congrArg DFunLike.coe (congrArg Matrix.toEuclideanLin hmul)) x
  have hfin : ∀ j : Fin d, Module.finrank ℝ (E j) = q j := fun j ↦ by
    have hidem : IsIdempotentElem (P j).toEuclideanLin := by
      change (P j).toEuclideanLin ∘ₗ (P j).toEuclideanLin = (P j).toEuclideanLin
      rw [← toEuclideanLin_mul, (hdiag j).2.1]
    have htr := (LinearMap.IsIdempotentElem.isProj_range _ hidem).trace
    let b := (EuclideanSpace.basisFun (Fin p) ℝ).toBasis
    have hmat : LinearMap.toMatrix b b (P j).toEuclideanLin = P j := by
      apply (Matrix.toLin b b).injective
      rw [Matrix.toLin_toMatrix, ← Matrix.toEuclideanLin_eq_toLin_orthonormal]
    rw [LinearMap.trace_eq_matrix_trace ℝ b, hmat, (hdiag j).2.2] at htr
    exact Nat.cast_injective htr.symm
  refine ⟨⟨⟨E, inferInstance, hmono, hfin⟩⟩, funext fun j ↦ ?_⟩
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_projectorMatrix, starProjection_def, mk_subspace]
  exact starProjection_range_eq_of_isSymm_idempotent (hdiag j).1 (hdiag j).2.1

/-- `projectorLocus p q` is closed in `Fin d → Matrix (Fin p) (Fin p) ℝ`. -/
theorem isClosed_projectorLocus : IsClosed (projectorLocus p q) := by
  have heq : projectorLocus p q =
      (⋂ j : Fin d, {P | (P j)ᵀ = P j} ∩ {P | P j * P j = P j} ∩
          {P | (P j).trace = (q j : ℝ)}) ∩
        (⋂ (i : Fin d) (j : Fin d) (_ : i ≤ j), {P | P i * P j = P i}) := by
    ext P; simp only [mem_projectorLocus_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Matrix.IsSymm, and_assoc]
  rw [heq]; refine IsClosed.inter (isClosed_iInter fun j ↦ ?_)
    (isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ ?_)
  · exact IsClosed.inter (IsClosed.inter
      (isClosed_eq ((continuous_apply j).matrix_transpose) (continuous_apply j))
      (isClosed_eq ((continuous_apply j).mul (continuous_apply j)) (continuous_apply j)))
      (isClosed_eq ((continuous_apply j).matrix_trace) continuous_const)
  · exact isClosed_eq ((continuous_apply i).mul (continuous_apply j)) (continuous_apply i)

/-- `projectorLocus p q` is compact in `Fin d → Matrix (Fin p) (Fin p) ℝ`. -/
theorem isCompact_projectorLocus : IsCompact (projectorLocus p q) := by
  let e : (Fin d → Matrix (Fin p) (Fin p) ℝ) ≃L[ℝ] (Fin d → Fin p → Fin p → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.piCongrRight fun _ ↦ (Matrix.ofLinearEquiv ℝ).symm)
  let K : Set (Fin d → Fin p → Fin p → ℝ) := Metric.closedBall 0 (∑ j : Fin d, (q j : ℝ))
  have hK : IsCompact (e.symm '' K) := (isCompact_closedBall _ _).image e.symm.continuous
  refine hK.of_isClosed_subset isClosed_projectorLocus fun P hP ↦ ⟨e P, ?_, e.symm_apply_apply P⟩
  have hsum_nn : 0 ≤ ∑ j : Fin d, (q j : ℝ) := Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hsum_nn]
  intro j; rw [pi_norm_le_iff_of_nonneg hsum_nn]; intro a
  rw [pi_norm_le_iff_of_nonneg hsum_nn]; intro b
  obtain ⟨hdiag, _⟩ := mem_projectorLocus_iff.mp hP
  have hrow (c : Fin p) : ∑ k : Fin p, (P j c k) ^ 2 = P j c c := by
    simpa [Matrix.mul_apply, sq, (hdiag j).1.apply c] using congrFun (congrFun (hdiag j).2.1 c) c
  have hdiag_nn (c : Fin p) : 0 ≤ P j c c := by
    rw [← hrow c]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hdiag_le : P j a a ≤ (q j : ℝ) := by
    rw [← (hdiag j).2.2, Matrix.trace]
    exact Finset.single_le_sum (fun c _ ↦ hdiag_nn c) (Finset.mem_univ a)
  have hsq_le : (P j a b) ^ 2 ≤ P j a a := by
    rw [← hrow a]; exact Finset.single_le_sum (fun k _ ↦ sq_nonneg (P j a k)) (Finset.mem_univ b)
  have hqj_le : (q j : ℝ) ≤ ∑ i : Fin d, (q i : ℝ) :=
    Finset.single_le_sum (fun i _ ↦ Nat.cast_nonneg (q i)) (Finset.mem_univ j)
  have hle_q : (P j a b) ^ 2 ≤ ((q j : ℝ)) ^ 2 := by
    have hq_ge : (q j : ℝ) ≤ (q j : ℝ) ^ 2 := by
      rcases Nat.eq_zero_or_pos (q j) with h0 | hpos
      · simp [h0]
      · have h1 : (1 : ℝ) ≤ (q j : ℝ) := by exact_mod_cast hpos
        nlinarith
    exact (hsq_le.trans hdiag_le).trans hq_ge
  simpa [e, Real.norm_eq_abs] using
    (abs_le.mpr (abs_le_of_sq_le_sq' hle_q (Nat.cast_nonneg _))).trans hqj_le

/-- `RealFlagManifold.projectorMatrix` is a closed topological embedding into
`Fin d → Matrix (Fin p) (Fin p) ℝ`. -/
theorem isClosedEmbedding_projectorMatrix :
    Topology.IsClosedEmbedding (RealFlagManifold.projectorMatrix (p := p) (q := q)) :=
  ⟨⟨⟨rfl⟩, projectorMatrix_injective⟩,
    range_projectorMatrix_eq_projectorLocus.symm ▸ isClosed_projectorLocus⟩

/-- `RealFlagManifold p q` is Hausdorff. -/
instance instT2Space : T2Space (RealFlagManifold p q) :=
  isClosedEmbedding_projectorMatrix.isEmbedding.t2Space

/-- `RealFlagManifold p q` is second-countable. -/
instance instSecondCountableTopology : SecondCountableTopology (RealFlagManifold p q) := by
  let e : (Fin d → Matrix (Fin p) (Fin p) ℝ) ≃L[ℝ] (Fin d → Fin p → Fin p → ℝ) :=
    LinearEquiv.toContinuousLinearEquiv
      (LinearEquiv.piCongrRight fun _ ↦ (Matrix.ofLinearEquiv ℝ).symm)
  exact (e.toHomeomorph.isEmbedding.comp
    isClosedEmbedding_projectorMatrix.isEmbedding).secondCountableTopology

/-- `RealFlagManifold p q` is compact. -/
instance instCompactSpace : CompactSpace (RealFlagManifold p q) := by
  rw [← isCompact_univ_iff]
  refine isClosedEmbedding_projectorMatrix.isEmbedding.isCompact_iff.mpr ?_
  rw [Set.image_univ, range_projectorMatrix_eq_projectorLocus]; exact isCompact_projectorLocus

end Topology

/-! ### 3. Strictly-Block-Lower-Triangular Graph Atlas and Smooth Manifold Structure -/

section SmoothAtlas

/-- Model with corners `𝓘(ℝ, ↥(FlagModel p q))` for `RealFlagManifold p q`. -/
abbrev model (p : ℕ) {d : ℕ} (q : Fin d → ℕ) :
    ModelWithCorners ℝ ↥(FlagModel p q) ↥(FlagModel p q) :=
  𝓘(ℝ, ↥(FlagModel p q))

variable {p d : ℕ} {q : Fin d → ℕ}

private lemma contDiff_linear {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {k : ℕ∞ω}
    (L : E₁ →ₗ[ℝ] E₂) : ContDiff ℝ k L :=
  L.toContinuousLinearMap.contDiff

private lemma contDiffAt_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {k : ℕ∞ω}
    {f : E → Matrix l m ℝ} {g : E → Matrix m n ℝ} {x : E}
    (hf : ContDiffAt ℝ k f x) (hg : ContDiffAt ℝ k g x) :
    ContDiffAt ℝ k (fun y ↦ f y * g y) x := by
  let ofPi : (l → n → ℝ) →ₗ[ℝ] Matrix l n ℝ := (Matrix.ofLinearEquiv ℝ).toLinearMap
  let ev₁ (i : l) (r : m) : Matrix l m ℝ →ₗ[ℝ] ℝ :=
    { toFun M := M i r, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let ev₂ (r : m) (j : n) : Matrix m n ℝ →ₗ[ℝ] ℝ :=
    { toFun M := M r j, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have heq : (fun y ↦ f y * g y) = fun y ↦ ofPi fun i j ↦ ∑ r : m, f y i r * g y r j := by
    funext y; ext i j; rfl
  rw [heq]
  refine (contDiff_linear ofPi).contDiffAt.comp x (contDiffAt_pi.2 fun i ↦
    contDiffAt_pi.2 fun j ↦ ContDiffAt.sum fun r _ ↦ ?_)
  exact ((contDiff_linear (ev₁ i r)).contDiffAt.comp x hf).mul
    ((contDiff_linear (ev₂ r j)).contDiffAt.comp x hg)

private lemma contDiff_matrix_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {k : ℕ∞ω}
    {f : E → Matrix l m ℝ} {g : E → Matrix m n ℝ}
    (hf : ContDiff ℝ k f) (hg : ContDiff ℝ k g) :
    ContDiff ℝ k (fun y ↦ f y * g y) :=
  contDiff_iff_contDiffAt.2 fun _ ↦ contDiffAt_matrix_mul hf.contDiffAt hg.contDiffAt

private lemma contDiff_adjugate {n : ℕ} {k : ℕ∞ω} :
    ContDiff ℝ k (Matrix.adjugate : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) := by
  let toMat : (Fin n → Fin n → ℝ) →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
    (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hentry (i j : Fin n) :
      ContDiff ℝ k (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.adjugate i j) := by
    simp only [Matrix.adjugate_apply]
    let updL : Matrix (Fin n) (Fin n) ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      { toFun M := M.updateRow j 0
        map_add' _ _ := by ext a b; by_cases ha : a = j <;> simp [Matrix.updateRow_apply, ha]
        map_smul' _ _ := by ext a b; by_cases ha : a = j <;> simp [Matrix.updateRow_apply, ha] }
    have heq : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ M.updateRow j (Pi.single i 1)) =
        fun M ↦ updL M + (0 : Matrix (Fin n) (Fin n) ℝ).updateRow j (Pi.single i 1) := by
      funext M; ext a b; by_cases ha : a = j <;> simp [updL, Matrix.updateRow_apply, ha]
    exact Matrix.contDiff_det.comp (heq ▸ (contDiff_linear updL).add contDiff_const)
  exact (contDiff_linear toMat).comp (contDiff_pi.2 fun i ↦ contDiff_pi.2 fun j ↦ hentry i j)

private lemma contDiffAt_matrix_inv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {k : ℕ∞ω} {g : E → Matrix (Fin n) (Fin n) ℝ} {x : E}
    (hg : ContDiffAt ℝ k g x) (hdet : (g x).det ≠ 0) :
    ContDiffAt ℝ k (fun y ↦ (g y)⁻¹) x := by
  have heq : (fun y ↦ (g y)⁻¹) = fun y ↦ ((g y).det)⁻¹ • (g y).adjugate := by
    funext y; rw [Matrix.inv_def, Ring.inverse_eq_inv']
  rw [heq]
  exact ((contDiffAt_inv ℝ hdet).comp x (Matrix.contDiff_det.contDiffAt.comp x hg)).smul
    (contDiff_adjugate.contDiffAt.comp x hg)

private lemma flagModel_apply_of_le (A : FlagModel p q) {i l : Fin p} (hil : i ≤ l) :
    A.val i l = 0 :=
  A.property i l (flagTier_mono q hil)

private lemma det_one_add_submatrix_castLE (A : FlagModel p q) {m : ℕ} (hm : m ≤ p) :
    ((1 + A.val).submatrix (Fin.castLE hm) (Fin.castLE hm)).det = 1 := by
  set B := (1 + A.val).submatrix (Fin.castLE hm) (Fin.castLE hm)
  have hlow : B.IsLowerTriangular := fun i l hil ↦ by
    have hlt : Fin.castLE hm i < Fin.castLE hm l := hil
    dsimp only [B, Matrix.submatrix_apply, Matrix.add_apply]
    rw [Matrix.one_apply_ne (ne_of_lt hlt), zero_add, flagModel_apply_of_le A (le_of_lt hlt)]
  rw [Matrix.det_of_isLowerTriangular B hlow]
  exact Finset.prod_eq_one fun i _ ↦ by simp [B, flagModel_apply_of_le A le_rfl]

private def flagFrameBlock (hqp : ∀ j : Fin d, q j ≤ p) (σ : Equiv.Perm (Fin p))
    (A : FlagModel p q) (j : Fin d) : Matrix (Fin p) (Fin (q j)) ℝ :=
  (1 + A.val).submatrix σ.symm (Fin.castLE (hqp j))

private lemma injective_mulVec_flagFrameBlock (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) (j : Fin d) :
    Function.Injective (flagFrameBlock hqp σ A j).mulVec := by
  set B := (1 + A.val).submatrix (Fin.castLE (hqp j)) (Fin.castLE (hqp j))
  have hBdet : IsUnit B.det := by rw [det_one_add_submatrix_castLE A (hqp j)]; exact isUnit_one
  have hBinj : Function.Injective B.mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det B).mpr hBdet)
  intro u v huv; apply hBinj; ext m
  simpa [B, flagFrameBlock, Matrix.mulVec, dotProduct] using
    congrFun huv (σ (Fin.castLE (hqp j) m))

private lemma isUnit_det_gram_flagFrameBlock (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) (j : Fin d) :
    IsUnit ((flagFrameBlock hqp σ A j)ᵀ * flagFrameBlock hqp σ A j).det := by
  set N := flagFrameBlock hqp σ A j
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro u v huv
  have h0 : (Nᵀ * N) *ᵥ (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
  have hdot : (N *ᵥ (u - v)) ⬝ᵥ (N *ᵥ (u - v)) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, h0,
      zero_dotProduct]
  exact injective_mulVec_flagFrameBlock hqp σ A j
    (sub_eq_zero.mp (by rw [← Matrix.mulVec_sub]; exact dotProduct_self_eq_zero.mp hdot))

/-- Permuted strictly-block-lower-triangular coordinate-graph parametrization
`FlagModel p q → RealFlagManifold p q` sending `A` to the nested column spans of
`(1 + A.1).submatrix σ.symm id`. -/
def flagGraph (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) : RealFlagManifold p q :=
  ⟨{ subspace := fun j ↦ LinearMap.range (flagFrameBlock hqp σ A j).toEuclideanLin
     finiteDimensional := inferInstance
     mono := fun i j hij ↦ by
       let J : Matrix (Fin (q j)) (Fin (q i)) ℝ :=
         (1 : Matrix (Fin (q j)) (Fin (q j)) ℝ).submatrix id (Fin.castLE (hq hij))
       have hfac : flagFrameBlock hqp σ A i = flagFrameBlock hqp σ A j * J := by
         ext a l; simp [flagFrameBlock, J, Matrix.mul_apply, Matrix.one_apply]
       rintro _ ⟨x, rfl⟩; refine ⟨J.toEuclideanLin x, ?_⟩
       rw [hfac, toEuclideanLin_mul, LinearMap.comp_apply]
     finrank_subspace := fun j ↦ by
       have hinj : Function.Injective (flagFrameBlock hqp σ A j).toEuclideanLin := fun x y hxy ↦
         WithLp.ofLp_injective 2
           (injective_mulVec_flagFrameBlock hqp σ A j (congrArg WithLp.ofLp hxy))
       rw [LinearMap.finrank_range_of_inj hinj, finrank_euclideanSpace_fin] }⟩

@[simp] theorem flagGraph_subspace (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) (j : Fin d) :
    (flagGraph hq hqp σ A).subspace j =
      LinearMap.range ((1 + A.val).submatrix σ.symm (Fin.castLE (hqp j))).toEuclideanLin := by rfl

/-- Explicit Gram-inverse formula `N_j (N_jᵀ N_j)⁻¹ N_jᵀ` for the `j`-th orthogonal projector
matrix of `flagGraph hq hqp σ A`. -/
theorem projectorMatrix_flagGraph (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) (j : Fin d) :
    (flagGraph hq hqp σ A).projectorMatrix j =
      (1 + A.val).submatrix σ.symm (Fin.castLE (hqp j)) *
        (((1 + A.val).submatrix σ.symm (Fin.castLE (hqp j)))ᵀ *
          (1 + A.val).submatrix σ.symm (Fin.castLE (hqp j)))⁻¹ *
        ((1 + A.val).submatrix σ.symm (Fin.castLE (hqp j)))ᵀ := by
  set N := flagFrameBlock hqp σ A j
  set G := Nᵀ * N
  have hGdet : IsUnit G.det := isUnit_det_gram_flagFrameBlock hqp σ A j
  have hGinvsym : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv]; simp [G]
  let P := N * G⁻¹ * Nᵀ
  have hPsym : P.IsSymm := by simp [P, Matrix.IsSymm, Matrix.mul_assoc, hGinvsym]
  have hPidem : P * P = P := by
    calc (N * G⁻¹ * Nᵀ) * (N * G⁻¹ * Nᵀ)
        = N * (G⁻¹ * G) * G⁻¹ * Nᵀ := by simp [G, Matrix.mul_assoc]
      _ = P := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
  have hrange : LinearMap.range P.toEuclideanLin = LinearMap.range N.toEuclideanLin := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩; refine ⟨(G⁻¹ * Nᵀ).toEuclideanLin x, ?_⟩
      change (N.toEuclideanLin ∘ₗ (G⁻¹ * Nᵀ).toEuclideanLin) x = P.toEuclideanLin x
      rw [← toEuclideanLin_mul, ← Matrix.mul_assoc]
    · rintro _ ⟨x, rfl⟩; refine ⟨N.toEuclideanLin x, ?_⟩
      have hPN : P * N = N := by
        calc N * G⁻¹ * Nᵀ * N = N * (G⁻¹ * G) := by simp [G, Matrix.mul_assoc]
          _ = N := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
      simpa [toEuclideanLin_mul] using
        congrFun (congrArg DFunLike.coe (congrArg Matrix.toEuclideanLin hPN)) x
  apply EquivLike.injective (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ))
  rw [toEuclideanCLM_projectorMatrix, starProjection_def, flagGraph_subspace]
  change _ = Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ) P
  rw [← starProjection_range_eq_of_isSymm_idempotent hPsym hPidem]; congr 1; exact hrange.symm

/-- Real-analytic (`ContDiff ℝ k` for every `k : ℕ∞ω`) dependence of
`A ↦ (flagGraph hq hqp σ A).projectorMatrix j` on `A : FlagModel p q`. -/
theorem contDiff_projectorMatrix_flagGraph (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) {k : ℕ∞ω} (j : Fin d) :
    ContDiff ℝ k (fun A : FlagModel p q ↦ (flagGraph hq hqp σ A).projectorMatrix j) := by
  have heq : (fun A : FlagModel p q ↦ (flagGraph hq hqp σ A).projectorMatrix j) =
      fun A ↦ flagFrameBlock hqp σ A j *
        ((flagFrameBlock hqp σ A j)ᵀ * flagFrameBlock hqp σ A j)⁻¹ *
        (flagFrameBlock hqp σ A j)ᵀ :=
    funext fun A ↦ projectorMatrix_flagGraph hq hqp σ A j
  rw [heq]
  let subLin : FlagModel p q →ₗ[ℝ] Matrix (Fin p) (Fin (q j)) ℝ :=
    { toFun A := A.val.submatrix σ.symm (Fin.castLE (hqp j))
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hN : ContDiff ℝ k (fun A : FlagModel p q ↦ flagFrameBlock hqp σ A j) := by
    have hN_eq : (fun A : FlagModel p q ↦ flagFrameBlock hqp σ A j) =
        fun A ↦ (1 : Matrix (Fin p) (Fin p) ℝ).submatrix σ.symm (Fin.castLE (hqp j)) +
          subLin A := by funext A; ext a l; rfl
    rw [hN_eq]; exact contDiff_const.add (contDiff_linear subLin)
  let trLin : Matrix (Fin p) (Fin (q j)) ℝ →ₗ[ℝ] Matrix (Fin (q j)) (Fin p) ℝ :=
    Matrix.transposeLinearEquiv (Fin p) (Fin (q j)) ℝ ℝ
  have hNt : ContDiff ℝ k (fun A : FlagModel p q ↦ (flagFrameBlock hqp σ A j)ᵀ) :=
    (contDiff_linear trLin).comp hN
  have hG := contDiff_matrix_mul hNt hN
  have hGinv : ContDiff ℝ k
      (fun A : FlagModel p q ↦ ((flagFrameBlock hqp σ A j)ᵀ * flagFrameBlock hqp σ A j)⁻¹) :=
    contDiff_iff_contDiffAt.2 fun A ↦
      contDiffAt_matrix_inv hG.contDiffAt (isUnit_det_gram_flagFrameBlock hqp σ A j).ne_zero
  exact contDiff_matrix_mul (contDiff_matrix_mul hN hGinv) hNt

/-- Continuity of the coordinate-graph parametrization `flagGraph hq hqp σ`. -/
@[fun_prop]
theorem continuous_flagGraph (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) : Continuous (flagGraph hq hqp σ) := by
  rw [continuous_induced_rng]
  exact continuous_pi fun j ↦ (contDiff_projectorMatrix_flagGraph hq hqp σ (k := ω) j).continuous

/-- Open locus of projector tuples in `Fin d → Matrix (Fin p) (Fin p) ℝ` whose permuted leading
`q j × q j` principal blocks are nonsingular for every `j : Fin d`. -/
def flagChartOpen (p : ℕ) {d : ℕ} (q : Fin d → ℕ) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) : Set (Fin d → Matrix (Fin p) (Fin p) ℝ) :=
  { P | ∀ j : Fin d,
    ((P j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j))).det ≠ 0 }

theorem flagChartOpen_def (p : ℕ) {d : ℕ} (q : Fin d → ℕ) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) :
    flagChartOpen p q hqp σ =
      { P | ∀ j : Fin d,
        ((P j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j))).det ≠ 0 } := by rfl

@[simp, grind =]
theorem mem_flagChartOpen_iff {hqp : ∀ j : Fin d, q j ≤ p} {σ : Equiv.Perm (Fin p)}
    {P : Fin d → Matrix (Fin p) (Fin p) ℝ} :
    P ∈ flagChartOpen p q hqp σ ↔
      ∀ j : Fin d,
        ((P j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j))).det ≠ 0 := by rfl

/-- `flagChartOpen p q hqp σ` is open in `Fin d → Matrix (Fin p) (Fin p) ℝ`. -/
theorem isOpen_flagChartOpen (p : ℕ) {d : ℕ} (q : Fin d → ℕ) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) : IsOpen (flagChartOpen p q hqp σ) := by
  have heq : flagChartOpen p q hqp σ =
      ⋂ j : Fin d, { P |
        ((P j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j))).det ≠ 0 } := by
    ext P; simp [mem_flagChartOpen_iff]
  rw [heq]; refine isOpen_iInter_of_finite fun j ↦ ?_
  let subL : Matrix (Fin p) (Fin p) ℝ →ₗ[ℝ] Matrix (Fin (q j)) (Fin (q j)) ℝ :=
    { toFun M := M.submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j))
      map_add' _ _ := rfl, map_smul' _ _ := rfl }
  exact isOpen_compl_singleton.preimage (Matrix.contDiff_det (r := ω).continuous.comp
    ((contDiff_linear (k := ω) subL).continuous.comp (continuous_apply j)))

/-- Rational matrix readout extracting the strictly-block-lower-triangular coordinate matrix from
a cumulative projector tuple `P` along permutation `σ`. -/
def readFlagMatrix (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p) (σ : Equiv.Perm (Fin p))
    (P : Fin d → Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  fun i l ↦
    if flagTier q i ≤ flagTier q l then 0
    else if hl : flagTier q l < d then
      let j : Fin d := ⟨flagTier q l, hl⟩
      let l' : Fin (q j) := ⟨l.val, (lt_apply_iff_flagTier_le hq).mpr le_rfl⟩
      ((P j).submatrix σ (σ ∘ Fin.castLE (hqp j)) *
        ((P j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)))⁻¹) i l'
    else 0

theorem readFlagMatrix_def (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (P : Fin d → Matrix (Fin p) (Fin p) ℝ) (i l : Fin p) :
    readFlagMatrix hq hqp σ P i l =
      if flagTier q i ≤ flagTier q l then 0
      else if hl : flagTier q l < d then
        let j : Fin d := ⟨flagTier q l, hl⟩
        let l' : Fin (q j) := ⟨l.val, (lt_apply_iff_flagTier_le hq).mpr le_rfl⟩
        ((P j).submatrix σ (σ ∘ Fin.castLE (hqp j)) *
          ((P j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)))⁻¹) i l'
      else 0 := by rfl

/-- `readFlagMatrix hq hqp σ P` belongs to `FlagModel p q` for every `P`. -/
theorem readFlagMatrix_mem_flagModel (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (P : Fin d → Matrix (Fin p) (Fin p) ℝ) :
    readFlagMatrix hq hqp σ P ∈ FlagModel p q := fun i l hil ↦ by
  rw [readFlagMatrix_def, ite_eq_left_iff.mpr fun h ↦ absurd hil h]

/-- Rational coordinate-chart readout `Fin d → Matrix (Fin p) (Fin p) ℝ → FlagModel p q`. -/
def readFlagChart (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p) (σ : Equiv.Perm (Fin p))
    (P : Fin d → Matrix (Fin p) (Fin p) ℝ) : FlagModel p q :=
  ⟨readFlagMatrix hq hqp σ P, readFlagMatrix_mem_flagModel hq hqp σ P⟩

@[simp]
theorem coe_readFlagChart (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (P : Fin d → Matrix (Fin p) (Fin p) ℝ) :
    (readFlagChart hq hqp σ P : Matrix (Fin p) (Fin p) ℝ) = readFlagMatrix hq hqp σ P := by rfl

private lemma contDiffAt_readFlagChart (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) {k : ℕ∞ω} {P : Fin d → Matrix (Fin p) (Fin p) ℝ}
    (hP : P ∈ flagChartOpen p q hqp σ) : ContDiffAt ℝ k (readFlagChart hq hqp σ) P := by
  let proj : (Fin p → Fin p → ℝ) →ₗ[ℝ] FlagModel p q :=
    { toFun M := ⟨Matrix.of fun i l ↦ if flagTier q i ≤ flagTier q l then 0 else M i l,
        fun i l hil ↦ by simp [hil]⟩
      map_add' M₁ M₂ := by
        ext i l; simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply]
        split_ifs <;> simp
      map_smul' c M := by
        ext i l; simp only [SetLike.val_smul, Matrix.smul_apply, Matrix.of_apply, Pi.smul_apply,
          RingHom.id_apply]; split_ifs <;> simp }
  have hproj_eq :
      readFlagChart hq hqp σ = fun Q ↦ proj (fun i l ↦ readFlagMatrix hq hqp σ Q i l) := by
    funext Q; ext i l
    change readFlagMatrix hq hqp σ Q i l =
      if flagTier q i ≤ flagTier q l then 0 else readFlagMatrix hq hqp σ Q i l
    split_ifs with hil
    · exact readFlagMatrix_mem_flagModel hq hqp σ Q i l hil
    · rfl
  rw [hproj_eq]; refine (contDiff_linear (k := k) proj).contDiffAt.comp P ?_
  rw [contDiffAt_pi]; intro i; rw [contDiffAt_pi]; intro l
  have hentry : (fun Q ↦ readFlagMatrix hq hqp σ Q i l) =
      if flagTier q i ≤ flagTier q l then fun _ ↦ 0
      else if hl : flagTier q l < d then
        let j : Fin d := ⟨flagTier q l, hl⟩
        let l' : Fin (q j) := ⟨l.val, (lt_apply_iff_flagTier_le hq).mpr le_rfl⟩
        fun Q ↦ ((Q j).submatrix σ (σ ∘ Fin.castLE (hqp j)) *
          ((Q j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)))⁻¹) i l'
      else fun _ ↦ 0 := by funext Q; rw [readFlagMatrix_def]; split_ifs <;> rfl
  rw [hentry]; split_ifs with hil hl
  · exact contDiffAt_const
  · set j : Fin d := ⟨flagTier q l, hl⟩
    set l' : Fin (q j) := ⟨l.val, (lt_apply_iff_flagTier_le hq).mpr le_rfl⟩
    let subM : (Fin d → Matrix (Fin p) (Fin p) ℝ) →ₗ[ℝ] Matrix (Fin p) (Fin (q j)) ℝ :=
      { toFun Q := (Q j).submatrix σ (σ ∘ Fin.castLE (hqp j)), map_add' _ _ := rfl,
        map_smul' _ _ := rfl }
    let subG : (Fin d → Matrix (Fin p) (Fin p) ℝ) →ₗ[ℝ] Matrix (Fin (q j)) (Fin (q j)) ℝ :=
      { toFun Q := (Q j).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)),
        map_add' _ _ := rfl, map_smul' _ _ := rfl }
    let evalIL : Matrix (Fin p) (Fin (q j)) ℝ →ₗ[ℝ] ℝ :=
      { toFun X := X i l', map_add' _ _ := rfl, map_smul' _ _ := rfl }
    exact (contDiff_linear evalIL).contDiffAt.comp P (contDiffAt_matrix_mul
      (contDiff_linear subM).contDiffAt
      (contDiffAt_matrix_inv (contDiff_linear subG).contDiffAt (hP j)))
  · exact contDiffAt_const

/-- `readFlagChart hq hqp σ` is real-analytic (`ContDiffOn ℝ k` for every `k : ℕ∞ω`) on
`flagChartOpen p q hqp σ`. -/
theorem contDiffOn_readFlagChart (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) {k : ℕ∞ω} :
    ContDiffOn ℝ k (readFlagChart hq hqp σ) (flagChartOpen p q hqp σ) :=
  fun _ hP ↦ (contDiffAt_readFlagChart hq hqp σ hP).contDiffWithinAt

/-- Every coordinate-graph point `flagGraph hq hqp σ A` has projector tuple in
`flagChartOpen p q hqp σ`. -/
theorem projectorMatrix_flagGraph_mem_flagChartOpen (hq : Monotone q)
    (hqp : ∀ j : Fin d, q j ≤ p) (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) :
    (flagGraph hq hqp σ A).projectorMatrix ∈ flagChartOpen p q hqp σ := by
  intro j; rw [projectorMatrix_flagGraph hq hqp σ A j]
  set N := flagFrameBlock hqp σ A j; set G := Nᵀ * N
  set B := (1 + A.val).submatrix (Fin.castLE (hqp j)) (Fin.castLE (hqp j))
  have hsub : (N * G⁻¹ * Nᵀ).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)) =
      B * G⁻¹ * Bᵀ := by
    ext a b; simp [N, B, flagFrameBlock, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
  change ((N * G⁻¹ * Nᵀ).submatrix (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j))).det ≠ 0
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_one_add_submatrix_castLE A (hqp j)]
  have hGunit : IsUnit G :=
    (Matrix.isUnit_iff_isUnit_det G).mpr (isUnit_det_gram_flagFrameBlock hqp σ A j)
  simpa using ((Matrix.isUnit_iff_isUnit_det _).mp
    (Matrix.isUnit_nonsing_inv_iff.mpr hGunit)).ne_zero

/-- Exact left-inverse identity
`readFlagChart hq hqp σ ((flagGraph hq hqp σ A).projectorMatrix) = A`. -/
@[simp] theorem readFlagChart_projectorMatrix_flagGraph (hq : Monotone q)
    (hqp : ∀ j : Fin d, q j ≤ p) (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) :
    readFlagChart hq hqp σ ((flagGraph hq hqp σ A).projectorMatrix) = A := by
  ext i l; rw [coe_readFlagChart, readFlagMatrix_def]
  split_ifs with hil hl
  · exact (A.property i l hil).symm
  · dsimp only
    set j : Fin d := ⟨flagTier q l, hl⟩
    set l' : Fin (q j) := ⟨l.val, (lt_apply_iff_flagTier_le hq).mpr le_rfl⟩
    set N := flagFrameBlock hqp σ A j; set G := Nᵀ * N
    set K := (1 + A.val).submatrix id (Fin.castLE (hqp j))
    set B := (1 + A.val).submatrix (Fin.castLE (hqp j)) (Fin.castLE (hqp j))
    have hPj : (flagGraph hq hqp σ A).projectorMatrix j = N * G⁻¹ * Nᵀ :=
      projectorMatrix_flagGraph hq hqp σ A j
    have hM : ((flagGraph hq hqp σ A).projectorMatrix j).submatrix σ (σ ∘ Fin.castLE (hqp j)) =
        K * G⁻¹ * Bᵀ := by
      rw [hPj]; ext a b
      simp [N, K, B, flagFrameBlock, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    have hGblock : ((flagGraph hq hqp σ A).projectorMatrix j).submatrix
        (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)) = B * G⁻¹ * Bᵀ := by
      rw [hPj]; ext a b; simp [N, B, flagFrameBlock, Matrix.mul_apply, Finset.sum_mul, mul_assoc]
    have hBdet : IsUnit B.det := by rw [det_one_add_submatrix_castLE A (hqp j)]; exact isUnit_one
    have hBt_det : IsUnit Bᵀ.det := by simpa using hBdet
    have hGdet : IsUnit G.det := isUnit_det_gram_flagFrameBlock hqp σ A j
    have hR : (B * G⁻¹ * Bᵀ) * ((Bᵀ)⁻¹ * G * B⁻¹) = 1 := by
      calc (B * G⁻¹ * Bᵀ) * ((Bᵀ)⁻¹ * G * B⁻¹)
          = B * G⁻¹ * (Bᵀ * (Bᵀ)⁻¹) * G * B⁻¹ := by simp [Matrix.mul_assoc]
        _ = B * (G⁻¹ * G) * B⁻¹ := by
            rw [Matrix.mul_nonsing_inv Bᵀ hBt_det, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = 1 := by
            rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one, Matrix.mul_nonsing_inv B hBdet]
    have hMG : (K * G⁻¹ * Bᵀ) * (B * G⁻¹ * Bᵀ)⁻¹ = K * B⁻¹ := by
      rw [Matrix.inv_eq_right_inv hR]
      calc (K * G⁻¹ * Bᵀ) * ((Bᵀ)⁻¹ * G * B⁻¹)
          = K * G⁻¹ * (Bᵀ * (Bᵀ)⁻¹) * G * B⁻¹ := by simp [Matrix.mul_assoc]
        _ = K * (G⁻¹ * G) * B⁻¹ := by
            rw [Matrix.mul_nonsing_inv Bᵀ hBt_det, Matrix.mul_one]; simp [Matrix.mul_assoc]
        _ = K * B⁻¹ := by rw [Matrix.nonsing_inv_mul G hGdet, Matrix.mul_one]
    have hl_cast : Fin.castLE (hqp j) l' = l := by ext; rfl
    have hBcol : B *ᵥ Pi.single l' 1 = Pi.single l' 1 := by
      ext m; have hAml :=
          A.property (Fin.castLE (hqp j) m) l ((lt_apply_iff_flagTier_le hq).mp m.isLt)
      simp [B, Matrix.mulVec, dotProduct, hl_cast, hAml, Matrix.one_apply,
        Fin.castLE_inj, Pi.single_apply]
    have hBinv_col : B⁻¹ *ᵥ Pi.single l' 1 = Pi.single l' 1 := by
      calc B⁻¹ *ᵥ Pi.single l' 1 = (B⁻¹ * B) *ᵥ Pi.single l' 1 := by
            rw [← Matrix.mulVec_mulVec, hBcol]
        _ = Pi.single l' 1 := by rw [Matrix.nonsing_inv_mul B hBdet, Matrix.one_mulVec]
    have hKB_entry : (K * B⁻¹) i l' = (1 + A.val) i l := by
      have h1 : (K * B⁻¹) i l' = ((K * B⁻¹) *ᵥ Pi.single l' 1) i := by
        simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [h1, ← Matrix.mulVec_mulVec, hBinv_col]
      simp only [K, Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.submatrix_apply, id_eq, hl_cast]
    rw [hM, hGblock, hMG, hKB_entry, Matrix.add_apply,
      Matrix.one_apply_ne (fun heq : i = l ↦ hil (heq ▸ le_rfl)), zero_add]
  · exact False.elim (hl ((lt_of_not_ge hil).trans_le (flagTier_le q i)))

/-- `flagGraph hq hqp σ` is injective. -/
theorem flagGraph_injective (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) : Function.Injective (flagGraph hq hqp σ) := fun A₁ A₂ h ↦ by
  rw [← readFlagChart_projectorMatrix_flagGraph hq hqp σ A₁,
    ← readFlagChart_projectorMatrix_flagGraph hq hqp σ A₂, h]

/-- Exact right-inverse identity
`flagGraph hq hqp σ (readFlagChart hq hqp σ F.projectorMatrix) = F` whenever
`F.projectorMatrix ∈ flagChartOpen p q hqp σ`. -/
theorem flagGraph_readFlagChart (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) {F : RealFlagManifold p q}
    (hF : F.projectorMatrix ∈ flagChartOpen p q hqp σ) :
    flagGraph hq hqp σ (readFlagChart hq hqp σ F.projectorMatrix) = F := by
  obtain ⟨U, hU, _, hUsub⟩ := exists_orthonormalMatrix F
  set A := readFlagChart hq hqp σ F.projectorMatrix
  apply ext_subspace; intro k
  refine Submodule.eq_of_le_of_finrank_eq ?_ (by simp)
  rw [flagGraph_subspace, range_toEuclideanLin_eq_span_cols, Submodule.span_le]
  rintro _ ⟨l₀, rfl⟩
  set l : Fin p := Fin.castLE (hqp k) l₀
  have htier_le : flagTier q l ≤ k.val := (lt_apply_iff_flagTier_le hq).mp l₀.isLt
  have hl_lt_d : flagTier q l < d := htier_le.trans_lt k.isLt
  set j : Fin d := ⟨flagTier q l, hl_lt_d⟩; have hjk : j ≤ k := htier_le
  set l' : Fin (q j) := ⟨l.val, (lt_apply_iff_flagTier_le hq).mpr le_rfl⟩
  set Uj := U.submatrix id (Fin.castLE (hqp j)); set Wj := Uj.submatrix σ id
  set Cj := Uj.submatrix (σ ∘ Fin.castLE (hqp j)) id
  have hPj : F.projectorMatrix j = Uj * Ujᵀ := (hUsub j).2
  have hMj : (F.projectorMatrix j).submatrix σ (σ ∘ Fin.castLE (hqp j)) = Wj * Cjᵀ := by
    rw [hPj]; ext a b; simp [Uj, Wj, Cj, Matrix.mul_apply]
  have hGj : (F.projectorMatrix j).submatrix
      (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)) = Cj * Cjᵀ := by
    rw [hPj]; ext a b; simp [Uj, Cj, Matrix.mul_apply]
  have hCj_det : IsUnit Cj.det := by
    have hdet_ne : (Cj * Cjᵀ).det ≠ 0 := by rw [← hGj]; exact hF j
    rw [Matrix.det_mul, Matrix.det_transpose] at hdet_ne
    exact (mul_ne_zero_iff.mp hdet_ne).1.isUnit
  have hCjt_det : IsUnit Cjᵀ.det := by simpa using hCj_det
  have hGj_inv : (Cj * Cjᵀ)⁻¹ = (Cjᵀ)⁻¹ * Cj⁻¹ := Matrix.inv_eq_right_inv <| by
    calc (Cj * Cjᵀ) * ((Cjᵀ)⁻¹ * Cj⁻¹) = Cj * (Cjᵀ * (Cjᵀ)⁻¹) * Cj⁻¹ := by simp [Matrix.mul_assoc]
      _ = 1 := by
          rw [Matrix.mul_nonsing_inv Cjᵀ hCjt_det, Matrix.mul_one,
            Matrix.mul_nonsing_inv Cj hCj_det]
  have hMG : (Wj * Cjᵀ) * (Cj * Cjᵀ)⁻¹ = Wj * Cj⁻¹ := by
    rw [hGj_inv]
    calc (Wj * Cjᵀ) * ((Cjᵀ)⁻¹ * Cj⁻¹) = Wj * (Cjᵀ * (Cjᵀ)⁻¹) * Cj⁻¹ := by simp [Matrix.mul_assoc]
      _ = Wj * Cj⁻¹ := by rw [Matrix.mul_nonsing_inv Cjᵀ hCjt_det, Matrix.mul_one]
  have hcol (i : Fin p) : (1 + A.val) i l = (Wj * Cj⁻¹) i l' := by
    by_cases hil : flagTier q i ≤ flagTier q l
    · let m : Fin (q j) := ⟨i.val, (lt_apply_iff_flagTier_le hq).mpr hil⟩
      have hm_eq : Fin.castLE (hqp j) m = i := by ext; rfl
      have hl_eq : Fin.castLE (hqp j) l' = l := by ext; rfl
      have hWC_top : (Wj * Cj⁻¹) (Fin.castLE (hqp j) m) l' =
          (1 : Matrix (Fin (q j)) (Fin (q j)) ℝ) m l' := by
        have hsub_eq : (Wj * Cj⁻¹).submatrix (Fin.castLE (hqp j)) id = Cj * Cj⁻¹ := by
          ext a b; simp [Wj, Cj, Matrix.mul_apply]
        simpa [Matrix.mul_nonsing_inv Cj hCj_det] using congrFun (congrFun hsub_eq m) l'
      rw [Matrix.add_apply, A.property i l hil, add_zero, ← hm_eq, hWC_top, ← hl_eq]
      simp [Matrix.one_apply, Fin.castLE_inj]
    · have hread : A.val i l =
          ((F.projectorMatrix j).submatrix σ (σ ∘ Fin.castLE (hqp j)) *
            ((F.projectorMatrix j).submatrix
              (σ ∘ Fin.castLE (hqp j)) (σ ∘ Fin.castLE (hqp j)))⁻¹) i l' := by
        change readFlagMatrix hq hqp σ F.projectorMatrix i l = _
        rw [readFlagMatrix_def]; split_ifs; rfl
      rw [Matrix.add_apply, Matrix.one_apply_ne (fun heq : i = l ↦ hil (heq ▸ le_rfl)),
        zero_add, hread, hMj, hGj, hMG]
  refine F.subspace_mono hjk ?_; rw [(hUsub j).1]
  refine ⟨WithLp.toLp 2 (Cj⁻¹ *ᵥ Pi.single l' 1), ?_⟩; ext r; rw [ofLp_toEuclideanLin]
  change (Uj *ᵥ (Cj⁻¹ *ᵥ Pi.single l' 1)) r = (1 + A.val) (σ.symm r) l
  rw [hcol (σ.symm r), Matrix.mulVec_mulVec]
  simp [Wj, Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply]

private lemma exists_perm_principal_det_ne_zero {U : Matrix (Fin p) (Fin p) ℝ}
    (hU : U.det ≠ 0) :
    ∀ (k : ℕ) (hk : k ≤ p),
      ∃ σ : Equiv.Perm (Fin p),
        ∀ (m : ℕ) (hm : m ≤ k),
          (U.submatrix (σ ∘ Fin.castLE (hm.trans hk)) (Fin.castLE (hm.trans hk))).det ≠ 0
  | 0, _ => ⟨Equiv.refl _, fun m hm ↦ by obtain rfl := Nat.eq_zero_of_le_zero hm; simp⟩
  | k + 1, hk1 => by
      have hk : k ≤ p := Nat.le_of_succ_le hk1
      obtain ⟨σ, hσ⟩ := exists_perm_principal_det_ne_zero hU k hk
      set V := U.submatrix σ id
      have hVdet : V.det ≠ 0 := by
        rw [Matrix.det_permute σ U]
        exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hU
      have hVinj : Function.Injective V.mulVec :=
        Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det V).mpr hVdet.isUnit)
      set Ak : Matrix (Fin k) (Fin k) ℝ := V.submatrix (Fin.castLE hk) (Fin.castLE hk)
      have hAk_det : IsUnit Ak.det := (hσ k le_rfl).isUnit
      let c : Fin k → ℝ := fun i ↦ V (Fin.castLE hk i) ⟨k, hk1⟩
      let u : Fin k → ℝ := Ak⁻¹ *ᵥ c
      have hAku : Ak *ᵥ u = c := by
        simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Ak hAk_det]
      let e_k : Fin p → ℝ := Pi.single ⟨k, hk1⟩ 1
      let z : Fin p → ℝ := fun l ↦ (if hl : l.val < k then u ⟨l.val, hl⟩ else 0) - e_k l
      have hz_ne : z ≠ 0 := fun hz ↦ by have := congrFun hz ⟨k, hk1⟩; simp [z, e_k] at this
      have hVz_ne : V *ᵥ z ≠ 0 := fun h0 ↦ hz_ne (hVinj (h0.trans (Matrix.mulVec_zero V).symm))
      obtain ⟨r, hr⟩ : ∃ r : Fin p, (V *ᵥ z) r ≠ 0 := by simpa using Function.ne_iff.mp hVz_ne
      have hVz_formula (x : Fin p) :
          (V *ᵥ z) x = (∑ j : Fin k, V x (Fin.castLE hk j) * u j) - V x ⟨k, hk1⟩ := by
        simp only [z, e_k, Matrix.mulVec, dotProduct, mul_sub, Finset.sum_sub_distrib]
        congr 1
        · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hk)))]
          · rw [Finset.sum_image (fun _ _ _ _ h ↦ Fin.castLE_injective hk h)]
            exact Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt]
          · intro l _ hl
            have hnot : ¬ l.val < k := fun hlt ↦
              hl (Finset.mem_image.mpr ⟨⟨l.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
            simp [hnot]
        · simp [Pi.single_apply]
      have hk_le_r : k ≤ r.val := by
        by_contra hlt; push Not at hlt
        let i₀ : Fin k := ⟨r.val, hlt⟩
        have hi₀ : Fin.castLE hk i₀ = r := by ext; rfl
        apply hr; rw [← hi₀, hVz_formula]
        simpa [Ak, c, Matrix.mulVec, dotProduct] using sub_eq_zero.mpr (congrFun hAku i₀)
      let τ : Equiv.Perm (Fin p) := Equiv.swap ⟨k, hk1⟩ r
      have hτ_fix {x : Fin p} (hx : x.val < k) : τ x = x :=
        Equiv.swap_apply_of_ne_of_ne (fun heq ↦ (ne_of_lt hx) (congrArg Fin.val heq))
          (fun heq ↦ not_le_of_gt hx (hk_le_r.trans_eq (congrArg Fin.val heq).symm))
      refine ⟨σ * τ, fun m hm ↦ ?_⟩
      rcases Nat.of_le_succ hm with hmk | rfl
      · have hsub_eq : U.submatrix ((σ * τ) ∘ Fin.castLE (hm.trans hk1))
              (Fin.castLE (hm.trans hk1)) =
            U.submatrix (σ ∘ Fin.castLE (hmk.trans hk)) (Fin.castLE (hmk.trans hk)) := by
          ext a b; change U (σ (τ (Fin.castLE (hm.trans hk1) a))) _ = _
          rw [hτ_fix (a.isLt.trans_le hmk)]; rfl
        rw [hsub_eq]; exact hσ m hmk
      · set B : Matrix (Fin (k + 1)) (Fin (k + 1)) ℝ :=
          U.submatrix ((σ * τ) ∘ Fin.castLE hk1) (Fin.castLE hk1)
        suffices hinj : Function.Injective B.mulVec from
          ((Matrix.isUnit_iff_isUnit_det B).mp
            (Matrix.mulVec_injective_iff_isUnit.mp hinj)).ne_zero
        intro y₁ y₂ hy; rw [← sub_eq_zero]; set y := y₁ - y₂
        have hBy : B *ᵥ y = 0 := by simp [y, Matrix.mulVec_sub, hy]
        have hcast_cs (j : Fin k) : Fin.castLE hk1 j.castSucc = Fin.castLE hk j := by ext; rfl
        have hcast_last : Fin.castLE hk1 (Fin.last k) = ⟨k, hk1⟩ := by ext; rfl
        have hrow_top (i₀ : Fin k) :
            (Ak *ᵥ fun j ↦ y j.castSucc) i₀ + c i₀ * y (Fin.last k) = 0 := by
          have h0 := congrFun hBy i₀.castSucc
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h0
          have hfix_i : τ (Fin.castLE hk i₀) = Fin.castLE hk i₀ := hτ_fix i₀.isLt
          simpa [B, V, Ak, c, Matrix.mulVec, dotProduct, hcast_cs, hcast_last, hfix_i] using h0
        have hy_top : (fun j : Fin k ↦ y j.castSucc) = -(y (Fin.last k)) • u := by
          have hsum0 : Ak *ᵥ ((fun j ↦ y j.castSucc) + y (Fin.last k) • u) = 0 := by
            ext i₀; rw [Matrix.mulVec_add, Matrix.mulVec_smul, hAku]
            simpa [mul_comm] using hrow_top i₀
          rw [neg_smul]; apply eq_neg_of_add_eq_zero_left
          calc (fun j ↦ y j.castSucc) + y (Fin.last k) • u
              = (Ak⁻¹ * Ak) *ᵥ ((fun j ↦ y j.castSucc) + y (Fin.last k) • u) := by
                  rw [Matrix.nonsing_inv_mul Ak hAk_det, Matrix.one_mulVec]
            _ = Ak⁻¹ *ᵥ (Ak *ᵥ ((fun j ↦ y j.castSucc) + y (Fin.last k) • u)) := by
                  rw [Matrix.mulVec_mulVec]
            _ = 0 := by simp [hsum0]
        have hy_last : y (Fin.last k) = 0 := by
          have h0 := congrFun hBy (Fin.last k)
          rw [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc] at h0
          have hτ_k : τ ⟨k, hk1⟩ = r := Equiv.swap_apply_left ⟨k, hk1⟩ r
          have hlast_eq : (∑ j : Fin k, V r (Fin.castLE hk j) * y j.castSucc) +
              V r ⟨k, hk1⟩ * y (Fin.last k) = 0 := by
            simpa [B, V, hcast_cs, hcast_last, hτ_k] using h0
          have htop_val (j : Fin k) : y j.castSucc = -y (Fin.last k) * u j := congrFun hy_top j
          simp only [htop_val] at hlast_eq
          have hsub : -y (Fin.last k) * (V *ᵥ z) r = 0 := by
            rw [hVz_formula r]
            calc -y (Fin.last k) * ((∑ j : Fin k, V r (Fin.castLE hk j) * u j) - V r ⟨k, hk1⟩)
                = (∑ j : Fin k, V r (Fin.castLE hk j) * (-y (Fin.last k) * u j)) +
                    V r ⟨k, hk1⟩ * y (Fin.last k) := by
                  rw [mul_sub, Finset.mul_sum]
                  have hs : (∑ j : Fin k, -y (Fin.last k) * (V r (Fin.castLE hk j) * u j)) =
                      ∑ j : Fin k, V r (Fin.castLE hk j) * (-y (Fin.last k) * u j) :=
                    Finset.sum_congr rfl fun j _ ↦ by ring
                  rw [hs]; ring
              _ = 0 := hlast_eq
          exact (mul_eq_zero.mp hsub).elim neg_eq_zero.mp fun hVz0 ↦ absurd hVz0 hr
        ext idx; refine Fin.lastCases hy_last (fun j ↦ ?_) idx
        simp [congrFun hy_top j, hy_last]

/-- Every point `F : RealFlagManifold p q` belongs to `flagChartOpen p q F.le_ambient σ` for
some coordinate permutation `σ : Equiv.Perm (Fin p)`. -/
theorem exists_flagChartOpen (F : RealFlagManifold p q) :
    ∃ σ : Equiv.Perm (Fin p), F.projectorMatrix ∈ flagChartOpen p q F.le_ambient σ := by
  obtain ⟨U, hU, _, hUsub⟩ := exists_orthonormalMatrix F
  have hUdet : U.det ≠ 0 := fun h0 ↦ by
    have hd := congrArg Matrix.det hU
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, h0, zero_mul] at hd
    exact zero_ne_one hd
  obtain ⟨σ, hσ⟩ := exists_perm_principal_det_ne_zero hUdet p le_rfl
  refine ⟨σ, fun j ↦ ?_⟩
  rw [(hUsub j).2]
  set Cj := U.submatrix (σ ∘ Fin.castLE (F.le_ambient j)) (Fin.castLE (F.le_ambient j))
  have hsub : (U.submatrix id (Fin.castLE (F.le_ambient j)) *
        (U.submatrix id (Fin.castLE (F.le_ambient j)))ᵀ).submatrix
        (σ ∘ Fin.castLE (F.le_ambient j)) (σ ∘ Fin.castLE (F.le_ambient j)) = Cj * Cjᵀ := by
    ext a b; simp [Cj, Matrix.mul_apply]
  rw [hsub, Matrix.det_mul, Matrix.det_transpose]
  exact mul_ne_zero (hσ (q j) (F.le_ambient j)) (hσ (q j) (F.le_ambient j))

/-- Coordinate-graph `OpenPartialHomeomorph` on `RealFlagManifold p q` indexed by a permutation
`σ : Equiv.Perm (Fin p)`. -/
def flagChart (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p) (σ : Equiv.Perm (Fin p)) :
    OpenPartialHomeomorph (RealFlagManifold p q) ↥(FlagModel p q) where
  toFun F := readFlagChart hq hqp σ F.projectorMatrix
  invFun := flagGraph hq hqp σ
  source := RealFlagManifold.projectorMatrix ⁻¹' flagChartOpen p q hqp σ
  target := Set.univ
  map_source' _ _ := Set.mem_univ _
  map_target' A _ := projectorMatrix_flagGraph_mem_flagChartOpen hq hqp σ A
  left_inv' _ hF := flagGraph_readFlagChart hq hqp σ hF
  right_inv' A _ := readFlagChart_projectorMatrix_flagGraph hq hqp σ A
  open_source := (isOpen_flagChartOpen p q hqp σ).preimage continuous_projectorMatrix
  open_target := isOpen_univ
  continuousOn_toFun :=
    (contDiffOn_readFlagChart hq hqp σ (k := ω)).continuousOn.comp
      continuous_projectorMatrix.continuousOn fun _ h ↦ h
  continuousOn_invFun := (continuous_flagGraph hq hqp σ).continuousOn

@[simp] theorem flagChart_source (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) :
    (flagChart hq hqp σ).source =
      RealFlagManifold.projectorMatrix ⁻¹' flagChartOpen p q hqp σ := by rfl

@[simp] theorem flagChart_target (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) : (flagChart hq hqp σ).target = Set.univ := by rfl

@[simp] theorem flagChart_apply (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (F : RealFlagManifold p q) :
    flagChart hq hqp σ F = readFlagChart hq hqp σ F.projectorMatrix := by rfl

@[simp] theorem flagChart_symm_apply (hq : Monotone q) (hqp : ∀ j : Fin d, q j ≤ p)
    (σ : Equiv.Perm (Fin p)) (A : FlagModel p q) :
    (flagChart hq hqp σ).symm A = flagGraph hq hqp σ A := by rfl

/-- Coordinate-graph `ChartedSpace` structure on `RealFlagManifold p q` modelled on
`↥(FlagModel p q)`. -/
instance instChartedSpace : ChartedSpace ↥(FlagModel p q) (RealFlagManifold p q) where
  atlas :=
    if h : Monotone q ∧ ∀ j : Fin d, q j ≤ p then Set.range (flagChart h.1 h.2) else ∅
  chartAt F :=
    if h : Monotone q ∧ ∀ j : Fin d, q j ≤ p then
      flagChart h.1 h.2 (exists_flagChartOpen F).choose
    else False.elim (h ⟨F.monotone_profile, F.le_ambient⟩)
  mem_chart_source F := by
    split_ifs with h
    · exact (exists_flagChartOpen F).choose_spec
    · exact False.elim (h ⟨F.monotone_profile, F.le_ambient⟩)
  chart_mem_atlas F := by
    split_ifs with h
    · exact ⟨(exists_flagChartOpen F).choose, rfl⟩
    · exact False.elim (h ⟨F.monotone_profile, F.le_ambient⟩)

private lemma chartAt_eq_flagChart (F : RealFlagManifold p q) :
    chartAt ↥(FlagModel p q) F =
      flagChart F.monotone_profile F.le_ambient (exists_flagChartOpen F).choose := by
  change (if h : Monotone q ∧ ∀ j : Fin d, q j ≤ p then
    flagChart h.1 h.2 (exists_flagChartOpen F).choose
    else False.elim (h ⟨F.monotone_profile, F.le_ambient⟩)) = _
  split_ifs with h
  · rfl
  · exact False.elim (h ⟨F.monotone_profile, F.le_ambient⟩)

private lemma isManifold_analytic :
    IsManifold (model p q) ω (RealFlagManifold p q) := by
  apply isManifold_of_contDiffOn (model p q) ω (RealFlagManifold p q)
  intro e e' he he'
  change e ∈ (if h : Monotone q ∧ ∀ j : Fin d, q j ≤ p then
    Set.range (flagChart h.1 h.2) else ∅) at he
  change e' ∈ (if h : Monotone q ∧ ∀ j : Fin d, q j ≤ p then
    Set.range (flagChart h.1 h.2) else ∅) at he'
  split_ifs at he he' with h
  · rcases he with ⟨σ, rfl⟩; rcases he' with ⟨τ, rfl⟩
    intro A hA
    have hmem : (flagGraph h.1 h.2 σ A).projectorMatrix ∈ flagChartOpen p q h.2 τ := hA.1.2
    have hP_smooth : ContDiff ℝ ω
        (fun B : FlagModel p q ↦ (flagGraph h.1 h.2 σ B).projectorMatrix) :=
      contDiff_pi.mpr fun j ↦ contDiff_projectorMatrix_flagGraph h.1 h.2 σ j
    exact ((contDiffAt_readFlagChart h.1 h.2 τ hmem).comp A
      hP_smooth.contDiffAt).contDiffWithinAt
  · exact False.elim he

/-- `RealFlagManifold p q` is a smooth and real-analytic boundaryless manifold for every
regularity order `k : ℕ∞ω`. -/
instance instIsManifold (k : ℕ∞ω) : IsManifold (model p q) k (RealFlagManifold p q) :=
  have _ : IsManifold (model p q) ω (RealFlagManifold p q) := isManifold_analytic
  IsManifold.of_le (I := model p q) (M := RealFlagManifold p q) (le_top : k ≤ ω)

/-- Every cumulative projector matrix map `F ↦ F.projectorMatrix j` is `ContMDiff` for all
`k : ℕ∞ω`. -/
theorem contMDiff_projectorMatrix {k : ℕ∞ω} (j : Fin d) :
    ContMDiff (model p q) 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) k
      (fun F : RealFlagManifold p q ↦ F.projectorMatrix j) := by
  intro F
  rw [contMDiffAt_iff]
  refine ⟨(continuous_projectorMatrix_apply j).continuousAt, ?_⟩
  set σ := (exists_flagChartOpen F).choose
  have hext :
      (extChartAt 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) (F.projectorMatrix j) ∘
          (fun G : RealFlagManifold p q ↦ G.projectorMatrix j) ∘
          (extChartAt (model p q) F).symm) =
        fun A : FlagModel p q ↦
          (flagGraph F.monotone_profile F.le_ambient σ A).projectorMatrix j := by
    funext A; simp [σ, chartAt_eq_flagChart F]
  rw [hext]
  exact (contDiff_projectorMatrix_flagGraph F.monotone_profile F.le_ambient σ
    j).contDiffAt.contDiffWithinAt

/-- Universal smoothness characterization of `RealFlagManifold p q`: a map
`f : M → RealFlagManifold p q` from any charted space `(M, J)` is `ContMDiff` of order `k` if and
only if each cumulative projector matrix `x ↦ (f x).projectorMatrix j` (`j : Fin d`) is
`ContMDiff` of order `k`. -/
theorem contMDiff_iff_forall_projectorMatrix {EM : Type*} [NormedAddCommGroup EM]
    [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM] {J : ModelWithCorners ℝ EM HM}
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] {k : ℕ∞ω}
    {f : M → RealFlagManifold p q} :
    ContMDiff J (model p q) k f ↔
      ∀ j : Fin d, ContMDiff J 𝓘(ℝ, Matrix (Fin p) (Fin p) ℝ) k
        (fun x ↦ (f x).projectorMatrix j) := by
  refine ⟨fun hf j ↦ (contMDiff_projectorMatrix j).comp hf, fun hf x ↦ ?_⟩
  have hP : ContMDiff J 𝓘(ℝ, Fin d → Matrix (Fin p) (Fin p) ℝ) k
      (fun y ↦ (f y).projectorMatrix) :=
    contMDiff_pi_module_iff.mpr hf
  have hcont : Continuous f :=
    isClosedEmbedding_projectorMatrix.isInducing.continuous_iff.mpr hP.continuous
  set F₀ := f x
  set σ := (exists_flagChartOpen F₀).choose
  have hmem : F₀ ∈ (flagChart F₀.monotone_profile F₀.le_ambient σ).source :=
    (exists_flagChartOpen F₀).choose_spec
  have hopen : IsOpen (f ⁻¹' (flagChart F₀.monotone_profile F₀.le_ambient σ).source) :=
    (flagChart F₀.monotone_profile F₀.le_ambient σ).open_source.preimage hcont
  have hsymm_smooth :
      ContMDiff (model p q) (model p q) k
        (flagChart F₀.monotone_profile F₀.le_ambient σ).symm := by
    rw [← contMDiffOn_univ, ← flagChart_target F₀.monotone_profile F₀.le_ambient σ,
      ← chartAt_eq_flagChart F₀]
    exact contMDiffOn_chart_symm (I := model p q) (x := F₀)
  have hread_smooth :
      ContMDiffAt J (model p q) k
        (fun y ↦ readFlagChart F₀.monotone_profile F₀.le_ambient σ ((f y).projectorMatrix)) x :=
    (contDiffAt_readFlagChart F₀.monotone_profile F₀.le_ambient σ hmem).contMDiffAt.comp x (hP x)
  have hcomp_smooth :
      ContMDiffAt J (model p q) k
        (fun y ↦ (flagChart F₀.monotone_profile F₀.le_ambient σ).symm
          (readFlagChart F₀.monotone_profile F₀.le_ambient σ ((f y).projectorMatrix))) x :=
    hsymm_smooth.contMDiffAt.comp x hread_smooth
  have hev : (fun y ↦ (flagChart F₀.monotone_profile F₀.le_ambient σ).symm
      (readFlagChart F₀.monotone_profile F₀.le_ambient σ ((f y).projectorMatrix))) =ᶠ[𝓝 x] f := by
    filter_upwards [hopen.mem_nhds hmem] with y hy
    exact flagGraph_readFlagChart F₀.monotone_profile F₀.le_ambient σ hy
  exact hcomp_smooth.congr_of_eventuallyEq hev.symm

end SmoothAtlas

end

end RealFlagManifold

end Manifold
