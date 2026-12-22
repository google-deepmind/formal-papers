module

public import PaperLib.Analysis.InnerProductSpace.ComplexGarding

/-!
# Complex Sesquilinear Inf--Sup Stability, Schatz Absorption, and Quasi-Optimal Galerkin Bounds

This module develops the `[RCLike 𝕜]` (unifying `ℝ` and `ℂ`) inf--sup stability, isomorphism,
Babuška--Céa / Xu--Zikatanov quasi-optimality, Schatz Gårding-absorption, and abstract Sobolev-scale
convergence theory for physics/PDE-order bounded sesquilinear forms `A : V →L[𝕜] V →L⋆[𝕜] 𝕜`
(linear in the first slot, conjugate-linear in the second):

1. **Sesquilinear subspace restriction and inf--sup stability**: `conjDualRestrict`, `sesqRestrict`,
   `SatisfiesSesqInfSupWith`, `SatisfiesSubspaceInfSupWith`, `IsSesqAdjointNondegenerate`, closed
   unit-ball supremum characterization, and norm identification with `rieszOpOfSesq A`.
2. **Complex / `RCLike` Babuška--Lax--Milgram isomorphism**: equivalence between invertibility of
   `rieszOpOfSesq A` and inf--sup stability plus adjoint nondegeneracy (`sesqInfSupEquiv`,
   `existsUnique_forall_sesq_eq_of_infSup`), and automatic adjoint nondegeneracy in finite-dim
   subspaces (`galerkinEquivOfInfSup`, `existsUnique_galerkin_of_infSup`,
   `galerkinProjectorOfInfSup`).
3. **Babuška--Céa and Xu--Zikatanov quasi-optimality**: universal `(1 + M / γ)` pointwise and
   `Metric.infDist` error bounds from Galerkin orthogonality and discrete inf--sup stability, and
   the sharp Hilbert-space `M / γ` Xu--Zikatanov bound via Kato's idempotent norm inequality
   `‖x - P x‖ ≤ ‖P‖ * ‖x‖`.
4. **Schatz Gårding absorption and asymptotic discrete inf--sup**: direct absorption on subspaces,
   Schatz duality/compact-error absorption (`2 * M / C₀` and general `M / ((1 - θ) * C₀)` bounds),
   the canonical adjoint solution operator `sesqAdjointSolOp`, and Schatz's discrete inf--sup
   theorem from continuous Gårding--Fredholm invertibility plus adjoint approximability.
5. **Abstract Sobolev-scale convergence and complex separation witnesses**: seminorm-scale error
   propagation, asymptotic Schatz convergence over a mesh threshold `0 < h ≤ h₀`, and nontrivial
   indefinite positive and rank-one degenerate negative witnesses on `EuclideanSpace ℂ (Fin 2)`.

## Main declarations

* `ContinuousLinearMap.conjDualRestrict`, `ContinuousLinearMap.sesqRestrict`,
  `ContinuousLinearMap.SatisfiesSesqInfSupWith`, `ContinuousLinearMap.SatisfiesSubspaceInfSupWith`,
  `ContinuousLinearMap.IsSesqAdjointNondegenerate`, `ContinuousLinearMap.norm_rieszOpOfSesq_apply`,
  `ContinuousLinearMap.satisfiesSesqInfSupWith_iff_rieszOpOfSesq`.
* `ContinuousLinearMap.isInvertible_rieszOpOfSesq_iff`, `ContinuousLinearMap.sesqInfSupEquiv`,
  `ContinuousLinearMap.existsUnique_forall_sesq_eq_of_infSup`,
  `ContinuousLinearMap.isSesqAdjointNondegenerate_sesqRestrict_of_finiteDimensional`,
  `ContinuousLinearMap.galerkinEquivOfInfSup`,
  `ContinuousLinearMap.existsUnique_galerkin_of_infSup`,
  `ContinuousLinearMap.galerkinProjectorOfInfSup`.
* `ContinuousLinearMap.norm_sub_apply_le_norm_mul_of_isIdempotent`,
  `ContinuousLinearMap.norm_sub_le_one_add_div_mul_norm_sub_of_bound`,
  `ContinuousLinearMap.norm_sub_le_one_add_div_mul_norm_sub`,
  `ContinuousLinearMap.norm_sub_le_one_add_div_mul_infDist_of_bound`,
  `ContinuousLinearMap.norm_sub_le_one_add_div_mul_infDist`,
  `ContinuousLinearMap.norm_sub_le_div_mul_norm_sub_of_op`.
* `ContinuousLinearMap.satisfiesSesqInfSupWith_sesqRestrict_of_garding_absorption`,
  `ContinuousLinearMap.norm_sub_le_of_garding_duality`,
  `ContinuousLinearMap.norm_sub_le_two_mul_div_of_garding_duality`,
  `ContinuousLinearMap.norm_sub_le_infDist_of_garding_duality`,
  `ContinuousLinearMap.sesqAdjointSolOp`,
  `ContinuousLinearMap.satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_approx`.
* `ContinuousLinearMap.scale_error_le_of_quasiOptimal`,
  `ContinuousLinearMap.scale_error_le_of_quasiOptimal_inf`,
  `ContinuousLinearMap.scale_error_le_of_quasiOptimal_le_threshold`,
  `ContinuousLinearMap.norm_sub_le_rpow_of_garding_mesh_threshold`.
* `ContinuousLinearMap.indefiniteComplexSesqWitness`,
  `ContinuousLinearMap.degenerateComplexSesqWitness`,
  `ContinuousLinearMap.indefiniteComplexSesqWitness_satisfiesSesqInfSupWith`,
  `ContinuousLinearMap.not_isCoercive_indefiniteComplexSesqWitness`,
  `ContinuousLinearMap.exists_complex_galerkin_quasiOptimal_witness`,
  `ContinuousLinearMap.not_satisfiesSesqInfSupWith_degenerateComplexSesqWitness`.
-/

@[expose] public section

noncomputable section

open Module
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### 1. Sesquilinear Subspace Restriction and `RCLike` Inf--Sup Stability -/

section SesqBasic

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- Continuous linear restriction of conjugate-linear functionals `V →L⋆[𝕜] 𝕜` to `W ≤ V`. -/
def conjDualRestrict (W : Submodule 𝕜 V) : (V →L⋆[𝕜] 𝕜) →L[𝕜] (W →L⋆[𝕜] 𝕜) :=
  (compSL W V 𝕜 (RingHom.id 𝕜) (starRingEnd 𝕜)).flip W.subtypeL

lemma conjDualRestrict_def (W : Submodule 𝕜 V) :
    conjDualRestrict W = (compSL W V 𝕜 (RingHom.id 𝕜) (starRingEnd 𝕜)).flip W.subtypeL := rfl

@[simp, grind =]
lemma conjDualRestrict_apply (W : Submodule 𝕜 V) (φ : V →L⋆[𝕜] 𝕜) (v : W) :
    conjDualRestrict W φ v = φ v := rfl

/-- Restriction to a subspace does not increase the operator norm of a conjugate-linear
functional. -/
theorem norm_conjDualRestrict_apply_le (W : Submodule 𝕜 V) (φ : V →L⋆[𝕜] 𝕜) :
    ‖conjDualRestrict W φ‖ ≤ ‖φ‖ :=
  opNorm_le_bound _ (norm_nonneg φ) fun v ↦ φ.le_opNorm v

/-- Restriction of a bounded physics/PDE-order sesquilinear form `A : V →L[𝕜] V →L⋆[𝕜] 𝕜` to a
submodule `W ≤ V` in both arguments. -/
def sesqRestrict (W : Submodule 𝕜 V) (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) : W →L[𝕜] W →L⋆[𝕜] 𝕜 :=
  (conjDualRestrict W).comp (A.comp W.subtypeL)

lemma sesqRestrict_def (W : Submodule 𝕜 V) (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) :
    sesqRestrict W A = (conjDualRestrict W).comp (A.comp W.subtypeL) := rfl

@[simp, grind =]
lemma sesqRestrict_apply (W : Submodule 𝕜 V) (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (u v : W) :
    sesqRestrict W A u v = A u v := rfl

/-- The operator norm of a restricted sesquilinear form is bounded by that of the ambient form. -/
theorem norm_sesqRestrict_le (W : Submodule 𝕜 V) (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) :
    ‖sesqRestrict W A‖ ≤ ‖A‖ :=
  opNorm_le_bound _ (norm_nonneg A) fun u ↦
    (norm_conjDualRestrict_apply_le W (A u)).trans (A.le_opNorm u)

/-- A bounded physics/PDE-order sesquilinear form `A : V →L[𝕜] V →L⋆[𝕜] 𝕜` satisfies the trial
inf--sup condition with constant `γ` if `0 < γ` and `γ * ‖u‖ ≤ ‖A u‖` for every `u : V`. -/
def SatisfiesSesqInfSupWith (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (γ : ℝ) : Prop :=
  0 < γ ∧ ∀ u : V, γ * ‖u‖ ≤ ‖A u‖

lemma satisfiesSesqInfSupWith_def (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (γ : ℝ) :
    A.SatisfiesSesqInfSupWith γ = (0 < γ ∧ ∀ u : V, γ * ‖u‖ ≤ ‖A u‖) := rfl

@[simp, grind =]
lemma satisfiesSesqInfSupWith_iff {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ} :
    A.SatisfiesSesqInfSupWith γ ↔ 0 < γ ∧ ∀ u : V, γ * ‖u‖ ≤ ‖A u‖ := Iff.rfl

lemma SatisfiesSesqInfSupWith.pos {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hA : A.SatisfiesSesqInfSupWith γ) : 0 < γ := hA.1

lemma SatisfiesSesqInfSupWith.mul_norm_le {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hA : A.SatisfiesSesqInfSupWith γ) (u : V) : γ * ‖u‖ ≤ ‖A u‖ := hA.2 u

/-- Monotonicity of `SatisfiesSesqInfSupWith` with respect to smaller positive constants. -/
lemma SatisfiesSesqInfSupWith.mono {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ₁ γ₂ : ℝ}
    (hA : A.SatisfiesSesqInfSupWith γ₂) (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    A.SatisfiesSesqInfSupWith γ₁ :=
  ⟨hγ₁, fun u ↦ (mul_le_mul_of_nonneg_right hle (norm_nonneg u)).trans (hA.2 u)⟩

/-- **A Priori Stability Bound**: any solution `u` of `∀ v, A u v = φ v` under
`A.SatisfiesSesqInfSupWith γ` satisfies `γ * ‖u‖ ≤ ‖φ‖`. -/
theorem mul_norm_le_norm_of_forall_sesq_eq {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) {φ : V →L⋆[𝕜] 𝕜} {u : V} (hu : ∀ v : V, A u v = φ v) :
    γ * ‖u‖ ≤ ‖φ‖ := by
  have hAu : A u = φ := by ext v; exact hu v
  rw [← hAu]; exact hγ.mul_norm_le u

/-- Subspace inf--sup condition for a bounded physics/PDE-order sesquilinear form `A` restricted to
a submodule `W ≤ V`. -/
def SatisfiesSubspaceInfSupWith (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (W : Submodule 𝕜 V) (γ : ℝ) : Prop :=
  (sesqRestrict W A).SatisfiesSesqInfSupWith γ

lemma satisfiesSubspaceInfSupWith_def (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (W : Submodule 𝕜 V) (γ : ℝ) :
    A.SatisfiesSubspaceInfSupWith W γ = (sesqRestrict W A).SatisfiesSesqInfSupWith γ := rfl

@[simp, grind =]
lemma satisfiesSubspaceInfSupWith_iff {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {W : Submodule 𝕜 V} {γ : ℝ} :
    A.SatisfiesSubspaceInfSupWith W γ ↔
      0 < γ ∧ ∀ u : W, γ * ‖(u : V)‖ ≤ ‖sesqRestrict W A u‖ := Iff.rfl

lemma satisfiesSubspaceInfSupWith_iff_sesqRestrict {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {W : Submodule 𝕜 V}
    {γ : ℝ} :
    A.SatisfiesSubspaceInfSupWith W γ ↔ (sesqRestrict W A).SatisfiesSesqInfSupWith γ := Iff.rfl

lemma SatisfiesSubspaceInfSupWith.mono {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {W : Submodule 𝕜 V} {γ₁ γ₂ : ℝ}
    (hA : A.SatisfiesSubspaceInfSupWith W γ₂) (hγ₁ : 0 < γ₁) (hle : γ₁ ≤ γ₂) :
    A.SatisfiesSubspaceInfSupWith W γ₁ :=
  SatisfiesSesqInfSupWith.mono hA hγ₁ hle

/-- Adjoint nondegeneracy (right-separating property) for `A : V →L[𝕜] V →L⋆[𝕜] 𝕜`:
any `v : V` satisfying `A u v = 0` for all `u : V` must vanish. -/
def IsSesqAdjointNondegenerate (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) : Prop :=
  ∀ v : V, (∀ u : V, A u v = 0) → v = 0

lemma isSesqAdjointNondegenerate_def (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) :
    A.IsSesqAdjointNondegenerate = (∀ v : V, (∀ u : V, A u v = 0) → v = 0) := rfl

@[simp, grind =]
lemma isSesqAdjointNondegenerate_iff {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} :
    A.IsSesqAdjointNondegenerate ↔ ∀ v : V, (∀ u : V, A u v = 0) → v = 0 := Iff.rfl

/-- Adjoint nondegeneracy of `A` is equivalent to triviality of the kernel of `A.flip`. -/
theorem isSesqAdjointNondegenerate_iff_ker_flip_eq_bot {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} :
    A.IsSesqAdjointNondegenerate ↔ A.flip.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]
  refine ⟨fun h v hv ↦ h v fun u ↦ ?_, fun h v hv ↦ h v ?_⟩
  · have hv' : A.flip v = 0 := hv; simpa using congr($hv' u)
  · rw [LinearMap.mem_ker]; ext u; exact hv u

end SesqBasic

section SesqNormed

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]

/-- For a bounded sesquilinear form `A : V →L[𝕜] V →L⋆[𝕜] 𝕜` on a normed space `V`, the dual norm
`‖A u‖` equals the supremum of `‖A u v‖` over the closed unit ball of `V`. -/
theorem norm_sesq_apply_eq_sSup_closedBall (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (u : V) :
    ‖A u‖ = sSup ((fun v : V ↦ ‖A u v‖) '' Metric.closedBall 0 1) :=
  (A u).sSup_unitClosedBall_eq_norm.symm

/-- Characterization of `SatisfiesSesqInfSupWith` via the supremum over the closed unit ball. -/
theorem satisfiesSesqInfSupWith_iff_sSup_closedBall {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ} :
    A.SatisfiesSesqInfSupWith γ ↔
      0 < γ ∧ ∀ u : V, γ * ‖u‖ ≤ sSup ((fun v : V ↦ ‖A u v‖) '' Metric.closedBall 0 1) := by
  simp_rw [satisfiesSesqInfSupWith_iff, norm_sesq_apply_eq_sSup_closedBall]

lemma SatisfiesSesqInfSupWith.ker_eq_bot {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hA : A.SatisfiesSesqInfSupWith γ) : A.ker = ⊥ := by
  rw [Submodule.eq_bot_iff]; intro u hu
  have h0 : γ * ‖u‖ ≤ 0 := by have hau : A u = 0 := hu; simpa [hau] using hA.mul_norm_le u
  exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right h0 hA.pos) (norm_nonneg u))

lemma SatisfiesSesqInfSupWith.injective {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hA : A.SatisfiesSesqInfSupWith γ) : Function.Injective A := by
  change Function.Injective A.toLinearMap; rw [← LinearMap.ker_eq_bot]; exact hA.ker_eq_bot

end SesqNormed

/-! ### 2. Complex / `RCLike` Babuška--Lax--Milgram Isomorphism Theorem -/

section ComplexBabuskaIsomorphism

/-- Linear isometric equivalence `(V →L⋆[𝕜] 𝕜) ≃ₗᵢ[𝕜] V` sending a continuous conjugate-linear
functional `φ` to its Riesz representative `conjDualRep φ` (`⟪v, conjDualRep φ⟫_𝕜 = φ v`). -/
def conjDualRepEquiv (𝕜 V : Type*) [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
    [CompleteSpace V] : (V →L⋆[𝕜] 𝕜) ≃ₗᵢ[𝕜] V where
  toFun := conjDualRep
  map_add' φ ψ := ext_inner_left 𝕜 fun v ↦ by
    rw [inner_conjDualRep, inner_add_right, inner_conjDualRep, inner_conjDualRep, add_apply]
  map_smul' c φ := ext_inner_left 𝕜 fun v ↦ by
    rw [inner_conjDualRep, inner_smul_right, inner_conjDualRep, RingHom.id_apply, smul_apply,
      smul_eq_mul]
  invFun f := (starL 𝕜 : 𝕜 ≃L⋆[𝕜] 𝕜).toContinuousLinearMap.comp (InnerProductSpace.toDual 𝕜 V f)
  left_inv φ := by
    ext v; change starRingEnd 𝕜 ⟪conjDualRep φ, v⟫_𝕜 = φ v; rw [inner_conj_symm, inner_conjDualRep]
  right_inv f := ext_inner_left 𝕜 fun v ↦ by
    rw [inner_conjDualRep]; change starRingEnd 𝕜 ⟪f, v⟫_𝕜 = ⟪v, f⟫_𝕜; exact inner_conj_symm v f
  norm_map' := norm_conjDualRep

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V]

@[simp, grind =]
lemma conjDualRepEquiv_apply (φ : V →L⋆[𝕜] 𝕜) : conjDualRepEquiv 𝕜 V φ = conjDualRep φ := rfl

@[simp, grind =]
lemma conjDualRepEquiv_symm_apply (f v : V) : (conjDualRepEquiv 𝕜 V).symm f v = ⟪v, f⟫_𝕜 := by
  change starRingEnd 𝕜 ⟪f, v⟫_𝕜 = ⟪v, f⟫_𝕜; exact inner_conj_symm v f

/-- The Riesz representation of `A u` via `rieszOpOfSesq` equals `conjDualRep (A u)`. -/
theorem rieszOpOfSesq_apply_eq_conjDualRep (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (u : V) :
    rieszOpOfSesq A u = conjDualRep (A u) :=
  (unique_rieszOpOfSesq A fun v ↦ inner_conjDualRep (A u) v).symm

/-- The norm of `rieszOpOfSesq A u` equals the dual norm `‖A u‖`. -/
@[simp]
theorem norm_rieszOpOfSesq_apply (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (u : V) :
    ‖rieszOpOfSesq A u‖ = ‖A u‖ := by
  rw [rieszOpOfSesq_apply_eq_conjDualRep, norm_conjDualRep]

/-- Equivalence between `SatisfiesSesqInfSupWith` and the corresponding lower bound for the Riesz
operator `rieszOpOfSesq A`. -/
theorem satisfiesSesqInfSupWith_iff_rieszOpOfSesq {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ} :
    A.SatisfiesSesqInfSupWith γ ↔ 0 < γ ∧ ∀ u : V, γ * ‖u‖ ≤ ‖rieszOpOfSesq A u‖ := by
  simp_rw [satisfiesSesqInfSupWith_iff, norm_rieszOpOfSesq_apply]

/-- Surjectivity of `rieszOpOfSesq A` from sesquilinear inf--sup stability and adjoint
nondegeneracy on a Hilbert space over `[RCLike 𝕜]`. -/
lemma SatisfiesSesqInfSupWith.range_rieszOpOfSesq_eq_top {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) :
    (rieszOpOfSesq A).range = ⊤ := by
  let T : V →L[𝕜] V := rieszOpOfSesq A
  have hanti : AntilipschitzWith γ⁻¹.toNNReal T := T.antilipschitz_of_bound fun u ↦ by
    rw [Real.coe_toNNReal', max_eq_left (inv_nonneg.mpr hγ.pos.le),
      le_inv_mul_iff₀ hγ.pos, norm_rieszOpOfSesq_apply]
    exact hγ.mul_norm_le u
  have : CompleteSpace T.range := (hanti.isClosed_range T.uniformContinuous).completeSpace_coe
  have horth : T.rangeᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro v hv; refine hnd v fun u ↦ ?_
    rw [← inner_rieszOpOfSesq_apply, ← inner_conj_symm]
    have h0 : ⟪T u, v⟫_𝕜 = 0 := (Submodule.mem_orthogonal T.range v).mp hv (T u) ⟨u, rfl⟩
    rw [h0, map_zero]
  rw [← T.range.orthogonal_orthogonal, horth, Submodule.bot_orthogonal_eq_top]

/-- **Complex / `RCLike` Babuška--Lax--Milgram / Nečas--Babuška Isomorphism Theorem.** For a
bounded physics/PDE-order sesquilinear form `A : V →L[𝕜] V →L⋆[𝕜] 𝕜` on a Hilbert space `V`, its
Riesz operator `rieszOpOfSesq A` is invertible if and only if `A` satisfies the trial inf--sup
condition for some `γ > 0` and is adjoint-nondegenerate. -/
theorem isInvertible_rieszOpOfSesq_iff {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} :
    (rieszOpOfSesq A).IsInvertible ↔
      (∃ γ : ℝ, A.SatisfiesSesqInfSupWith γ) ∧ A.IsSesqAdjointNondegenerate := by
  let T : V →L[𝕜] V := rieszOpOfSesq A
  refine ⟨fun hinv ↦ ⟨?_, ?_⟩, fun ⟨⟨γ, hγ⟩, hnd⟩ ↦ ?_⟩
  · by_cases hzero : ‖T.inverse‖ = 0
    · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
      have hu0 : ‖u‖ = 0 := le_antisymm (by
        calc ‖u‖ = ‖T.inverse (T u)‖ := by rw [hinv.inverse_apply_self]
          _ ≤ ‖T.inverse‖ * ‖T u‖ := T.inverse.le_opNorm (T u)
          _ = 0 := by rw [hzero, zero_mul]) (norm_nonneg u)
      simp [hu0]
    · have hpos : 0 < ‖T.inverse‖ := lt_of_le_of_ne (norm_nonneg T.inverse) (Ne.symm hzero)
      refine ⟨‖T.inverse‖⁻¹, inv_pos.mpr hpos, fun u ↦ ?_⟩
      rw [inv_mul_le_iff₀ hpos, ← norm_rieszOpOfSesq_apply]
      exact (by rw [hinv.inverse_apply_self] : ‖u‖ = ‖T.inverse (T u)‖).trans_le
        (T.inverse.le_opNorm (T u))
  · intro v hv; obtain ⟨u, hu⟩ := hinv.surjective v
    exact inner_self_eq_zero.mp <| by
      calc ⟪v, v⟫_𝕜 = ⟪v, T u⟫_𝕜 := by rw [hu]
        _ = A u v := inner_rieszOpOfSesq_apply A u v
        _ = 0 := hv u
  · exact ⟨ContinuousLinearEquiv.ofBijective T
      (by rw [ker_rieszOpOfSesq]; exact hγ.ker_eq_bot) (hγ.range_rieszOpOfSesq_eq_top hnd), rfl⟩

/-- **Complex / `RCLike` Babuška--Lax--Milgram Equivalence.** Under trial inf--sup stability and
adjoint nondegeneracy, `rieszOpOfSesq A` upgrades to a continuous linear equivalence `V ≃L[𝕜] V`. -/
def sesqInfSupEquiv (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) : V ≃L[𝕜] V :=
  ContinuousLinearEquiv.ofBijective (rieszOpOfSesq A)
    (by rw [ker_rieszOpOfSesq]; exact hγ.ker_eq_bot) (hγ.range_rieszOpOfSesq_eq_top hnd)

lemma sesqInfSupEquiv_def (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) :
    A.sesqInfSupEquiv hγ hnd =
      ContinuousLinearEquiv.ofBijective (rieszOpOfSesq A)
        (by rw [ker_rieszOpOfSesq]; exact hγ.ker_eq_bot) (hγ.range_rieszOpOfSesq_eq_top hnd) := rfl

@[simp, grind =]
lemma toContinuousLinearMap_sesqInfSupEquiv (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) :
    (A.sesqInfSupEquiv hγ hnd : V →L[𝕜] V) = rieszOpOfSesq A := rfl

@[simp, grind =]
lemma sesqInfSupEquiv_apply (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) (u : V) :
    A.sesqInfSupEquiv hγ hnd u = rieszOpOfSesq A u := rfl

@[simp, grind =]
lemma apply_sesqInfSupEquiv_symm (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) (f v : V) :
    A ((A.sesqInfSupEquiv hγ hnd).symm f) v = ⟪v, f⟫_𝕜 := by
  rw [← inner_rieszOpOfSesq_apply, ← sesqInfSupEquiv_apply A hγ hnd,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Uniqueness characterization of the variational solution via `sesqInfSupEquiv.symm`. -/
theorem eq_sesqInfSupEquiv_symm_conjDualRep {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate)
    {φ : V →L⋆[𝕜] 𝕜} {u : V} (hu : ∀ v : V, A u v = φ v) :
    u = (A.sesqInfSupEquiv hγ hnd).symm (conjDualRep φ) := by
  apply (A.sesqInfSupEquiv hγ hnd).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, sesqInfSupEquiv_apply]
  exact ext_inner_left 𝕜 fun v ↦ by rw [inner_rieszOpOfSesq_apply, inner_conjDualRep, hu v]

/-- **Complex / `RCLike` Babuška--Lax--Milgram Existence and Uniqueness.** Under trial inf--sup
stability and adjoint nondegeneracy, for every continuous conjugate-linear functional
`φ : V →L⋆[𝕜] 𝕜` there exists a unique `u : V` such that `A u v = φ v` for all `v : V`. -/
theorem existsUnique_forall_sesq_eq_of_infSup {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) (φ : V →L⋆[𝕜] 𝕜) :
    ∃! u : V, ∀ v : V, A u v = φ v :=
  ⟨(A.sesqInfSupEquiv hγ hnd).symm (conjDualRep φ),
    fun v ↦ by rw [apply_sesqInfSupEquiv_symm, inner_conjDualRep],
    fun _ hu ↦ eq_sesqInfSupEquiv_symm_conjDualRep hγ hnd hu⟩

/-- Divided a priori bound on `sesqInfSupEquiv.symm`: `‖e.symm f‖ ≤ ‖f‖ / γ`. -/
theorem norm_sesqInfSupEquiv_symm_apply_le (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) (f : V) :
    ‖(A.sesqInfSupEquiv hγ hnd).symm f‖ ≤ ‖f‖ / γ := by
  rw [le_div_iff₀ hγ.pos, mul_comm]
  calc γ * ‖(A.sesqInfSupEquiv hγ hnd).symm f‖
      ≤ ‖rieszOpOfSesq A ((A.sesqInfSupEquiv hγ hnd).symm f)‖ := by
        rw [norm_rieszOpOfSesq_apply]; exact hγ.mul_norm_le _
    _ = ‖f‖ := by rw [← sesqInfSupEquiv_apply A hγ hnd, ContinuousLinearEquiv.apply_symm_apply]

/-- Operator-norm bound `‖(A.sesqInfSupEquiv hγ hnd).symm‖ ≤ γ⁻¹` on the inverse isomorphism. -/
theorem norm_sesqInfSupEquiv_symm_le (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) (hnd : A.IsSesqAdjointNondegenerate) :
    ‖(A.sesqInfSupEquiv hγ hnd).symm.toContinuousLinearMap‖ ≤ γ⁻¹ :=
  opNorm_le_bound _ (inv_nonneg.mpr hγ.pos.le) fun f ↦
    (A.norm_sesqInfSupEquiv_symm_apply_le hγ hnd f).trans_eq (inv_mul_eq_div _ _).symm

end ComplexBabuskaIsomorphism

/-! ### 3. Finite-Dimensional Automatic Adjoint Nondegeneracy and Galerkin Projector -/

section FiniteDimGalerkin

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- On a finite-dimensional inner-product space over `[RCLike 𝕜]`, the trial inf--sup condition
automatically implies adjoint nondegeneracy. -/
theorem SatisfiesSesqInfSupWith.isSesqAdjointNondegenerate_of_finiteDimensional
    [FiniteDimensional 𝕜 V] {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {γ : ℝ}
    (hγ : A.SatisfiesSesqInfSupWith γ) : A.IsSesqAdjointNondegenerate := by
  have : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  let T : V →L[𝕜] V := rieszOpOfSesq A
  have hinj : Function.Injective T.toLinearMap := by
    rw [← LinearMap.ker_eq_bot]; exact (ker_rieszOpOfSesq A).trans hγ.ker_eq_bot
  intro v hv
  obtain ⟨u, hu⟩ := LinearMap.injective_iff_surjective.mp hinj v
  exact inner_self_eq_zero.mp <| by
    calc ⟪v, v⟫_𝕜 = ⟪v, T u⟫_𝕜 := by rw [← hu]; rfl
      _ = A u v := inner_rieszOpOfSesq_apply A u v
      _ = 0 := hv u

/-- On any finite-dimensional subspace `W ≤ V`, discrete inf--sup stability of `sesqRestrict W A`
automatically implies adjoint nondegeneracy on `W`. -/
theorem isSesqAdjointNondegenerate_sesqRestrict_of_finiteDimensional
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} (W : Submodule 𝕜 V) [FiniteDimensional 𝕜 W] {γ : ℝ}
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) :
    (sesqRestrict W A).IsSesqAdjointNondegenerate :=
  hγ.isSesqAdjointNondegenerate_of_finiteDimensional

section SubspaceProj

variable (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (W : Submodule 𝕜 V) [FiniteDimensional 𝕜 W] {γ : ℝ}

/-- **Finite-Dimensional Discrete Galerkin Equivalence.** Upgrades the discrete Riesz operator on
a finite-dimensional inf--sup stable subspace `W ≤ V` to `W ≃L[𝕜] W`. -/
def galerkinEquivOfInfSup (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) : W ≃L[𝕜] W :=
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  (sesqRestrict W A).sesqInfSupEquiv hγ
    (isSesqAdjointNondegenerate_sesqRestrict_of_finiteDimensional W hγ)

lemma galerkinEquivOfInfSup_def (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) :
    A.galerkinEquivOfInfSup W hγ =
      let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
      (sesqRestrict W A).sesqInfSupEquiv hγ
        (isSesqAdjointNondegenerate_sesqRestrict_of_finiteDimensional W hγ) := rfl

@[grind =]
lemma inner_galerkinEquivOfInfSup_apply (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    (u v : W) : ⟪v, A.galerkinEquivOfInfSup W hγ u⟫_𝕜 = A u v := by
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  rw [galerkinEquivOfInfSup_def, sesqInfSupEquiv_apply, inner_rieszOpOfSesq_apply,
    sesqRestrict_apply]

@[simp, grind =]
lemma apply_galerkinEquivOfInfSup_symm (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    (f v : W) : A ((A.galerkinEquivOfInfSup W hγ).symm f) v = ⟪v, f⟫_𝕜 := by
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  exact (sesqRestrict W A).apply_sesqInfSupEquiv_symm hγ
    (isSesqAdjointNondegenerate_sesqRestrict_of_finiteDimensional W hγ) f v

/-- **Existence and Uniqueness of Finite-Dimensional Discrete Galerkin Solutions.** Under discrete
inf--sup stability on `W ≤ V`, every `φ : V →L⋆[𝕜] 𝕜` admits a unique `u_h ∈ W` with
`∀ v_h ∈ W, A u_h v_h = φ v_h`. -/
theorem existsUnique_galerkin_of_infSup (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    (φ : V →L⋆[𝕜] 𝕜) : ∃! u_h : V, u_h ∈ W ∧ ∀ v_h ∈ W, A u_h v_h = φ v_h := by
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  obtain ⟨uW, huW, huniq⟩ := existsUnique_forall_sesq_eq_of_infSup hγ
    (isSesqAdjointNondegenerate_sesqRestrict_of_finiteDimensional W hγ) (conjDualRestrict W φ)
  refine ⟨uW.val, ⟨uW.property, fun v_h hv_h ↦ huW ⟨v_h, hv_h⟩⟩, fun y ⟨hyW, hy⟩ ↦ ?_⟩
  exact congrArg Subtype.val (huniq ⟨y, hyW⟩ fun v ↦ hy v.val v.property)

/-- **Finite-Dimensional Galerkin Projection Operator.** Maps `u : V` to the unique `u_h ∈ W`
satisfying `A u_h v_h = A u v_h` for all `v_h ∈ W`. -/
def galerkinProjectorOfInfSup (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) : V →L[𝕜] V :=
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  W.subtypeL.comp <|
    (A.galerkinEquivOfInfSup W hγ).symm.toContinuousLinearMap.comp <|
      (conjDualRepEquiv 𝕜 W).toContinuousLinearEquiv.toContinuousLinearMap.comp <|
        (conjDualRestrict W).comp A

lemma galerkinProjectorOfInfSup_def (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) :
    A.galerkinProjectorOfInfSup W hγ =
      let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
      W.subtypeL.comp
        ((A.galerkinEquivOfInfSup W hγ).symm.toContinuousLinearMap.comp
          ((conjDualRepEquiv 𝕜 W).toContinuousLinearEquiv.toContinuousLinearMap.comp
            ((conjDualRestrict W).comp A))) := rfl

@[simp]
lemma galerkinProjectorOfInfSup_mem (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) (u : V) :
    A.galerkinProjectorOfInfSup W hγ u ∈ W := Subtype.prop _

@[simp]
theorem apply_galerkinProjectorOfInfSup_eq (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    (u : V) {v_h : V} (hv_h : v_h ∈ W) :
    A (A.galerkinProjectorOfInfSup W hγ u) v_h = A u v_h := by
  let : CompleteSpace W := FiniteDimensional.completeSpace 𝕜 W
  change A ((A.galerkinEquivOfInfSup W hγ).symm
      (conjDualRepEquiv 𝕜 W (conjDualRestrict W (A u)))) (⟨v_h, hv_h⟩ : W) = A u v_h
  rw [apply_galerkinEquivOfInfSup_symm, conjDualRepEquiv_apply, inner_conjDualRep,
    conjDualRestrict_apply]

/-- Galerkin orthogonality: `A (u - P_h u) v_h = 0` for all `v_h ∈ W`. -/
theorem apply_sub_galerkinProjectorOfInfSup_eq_zero
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) (u : V) {v_h : V} (hv_h : v_h ∈ W) :
    A (u - A.galerkinProjectorOfInfSup W hγ u) v_h = 0 := by
  rw [map_sub, sub_apply, apply_galerkinProjectorOfInfSup_eq A W hγ u hv_h, sub_self]

/-- Uniqueness characterization of `galerkinProjectorOfInfSup`. -/
theorem eq_galerkinProjectorOfInfSup (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A u_h v_h = A u v_h) :
    u_h = A.galerkinProjectorOfInfSup W hγ u := by
  have hdiff : sesqRestrict W A ⟨u_h - A.galerkinProjectorOfInfSup W hγ u,
      W.sub_mem hu_h (A.galerkinProjectorOfInfSup_mem W hγ u)⟩ = 0 := by
    ext v
    rw [sesqRestrict_apply, zero_apply, map_sub, sub_apply, hgal v.val v.property,
      apply_galerkinProjectorOfInfSup_eq A W hγ u v.property, sub_self]
  exact sub_eq_zero.mp (congrArg Subtype.val (hγ.injective (hdiff.trans (map_zero _).symm)))

@[simp]
theorem galerkinProjectorOfInfSup_eq_self (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {w_h : V} (hw_h : w_h ∈ W) : A.galerkinProjectorOfInfSup W hγ w_h = w_h :=
  (A.eq_galerkinProjectorOfInfSup W hγ hw_h fun _ _ ↦ rfl).symm

/-- Idempotence of the Galerkin projector: `P_h (P_h u) = P_h u`. -/
theorem galerkinProjectorOfInfSup_idem (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) (u : V) :
    A.galerkinProjectorOfInfSup W hγ (A.galerkinProjectorOfInfSup W hγ u) =
      A.galerkinProjectorOfInfSup W hγ u :=
  A.galerkinProjectorOfInfSup_eq_self W hγ (A.galerkinProjectorOfInfSup_mem W hγ u)

/-- Stability bound `‖P_h z‖ ≤ (M / γ) * ‖z‖` under an explicit continuity constant `M ≥ 0`. -/
theorem norm_galerkinProjectorOfInfSup_le_of_bound {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) (z : V) :
    ‖A.galerkinProjectorOfInfSup W hγ z‖ ≤ (M / γ) * ‖z‖ := by
  let p : W := ⟨A.galerkinProjectorOfInfSup W hγ z, A.galerkinProjectorOfInfSup_mem W hγ z⟩
  have h2 : ‖sesqRestrict W A p‖ ≤ M * ‖z‖ :=
    opNorm_le_bound _ (mul_nonneg hM (norm_nonneg z)) fun v ↦ by
      rw [sesqRestrict_apply, apply_galerkinProjectorOfInfSup_eq A W hγ z v.property]
      exact hM_bound z v.val
  rw [div_mul_eq_mul_div, le_div_iff₀' hγ.pos]
  exact (hγ.mul_norm_le p).trans h2

/-- Operator-norm bound `‖P_h‖ ≤ M / γ` under an explicit continuity constant `M ≥ 0`. -/
theorem opNorm_galerkinProjectorOfInfSup_le_of_bound {M : ℝ} (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ) :
    ‖A.galerkinProjectorOfInfSup W hγ‖ ≤ M / γ :=
  opNorm_le_bound _ (div_nonneg hM hγ.pos.le)
    (A.norm_galerkinProjectorOfInfSup_le_of_bound W hM hM_bound hγ)

end SubspaceProj

end FiniteDimGalerkin

/-! ### 4. Babuška--Céa and Xu--Zikatanov Quasi-Optimality -/

section QuasiOptimality

section UniversalBound

variable {𝕜 V : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {W : Submodule 𝕜 V} {γ M : ℝ}

/-- **Babuška--Céa Quasi-Optimality** (with explicit continuity bound `M ≥ 0`): if `u_h ∈ W` is
Galerkin-orthogonal to `W` (`∀ v_h ∈ W, A (u - u_h) v_h = 0`) and `sesqRestrict W A` satisfies
discrete inf--sup stability with constant `γ > 0`, then
`‖u - u_h‖ ≤ (1 + M / γ) * ‖u - w_h‖` for every `w_h ∈ W`. -/
theorem norm_sub_le_one_add_div_mul_norm_sub_of_bound (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    {w_h : V} (hw_h : w_h ∈ W) : ‖u - u_h‖ ≤ (1 + M / γ) * ‖u - w_h‖ := by
  let d : W := ⟨u_h - w_h, W.sub_mem hu_h hw_h⟩
  have hbound : ‖sesqRestrict W A d‖ ≤ M * ‖u - w_h‖ := by
    refine opNorm_le_bound _ (mul_nonneg hM (norm_nonneg (u - w_h))) fun v ↦ ?_
    have heq : A (u_h - w_h) v.val = A (u - w_h) v.val := by
      rw [(by abel : u_h - w_h =
          (u - w_h) - (u - u_h)), map_sub, sub_apply, hgal v.val v.property, sub_zero]
    rw [sesqRestrict_apply, heq]; exact hM_bound (u - w_h) v.val
  have hd : ‖u_h - w_h‖ ≤ (M / γ) * ‖u - w_h‖ := by
    rw [div_mul_eq_mul_div, le_div_iff₀' hγ.pos]; exact (hγ.mul_norm_le d).trans hbound
  have hdecomp : u - u_h = (u - w_h) - (u_h - w_h) := by abel
  calc ‖u - u_h‖ = ‖(u - w_h) - (u_h - w_h)‖ := by rw [hdecomp]
    _ ≤ ‖u - w_h‖ + ‖u_h - w_h‖ := norm_sub_le _ _
    _ ≤ ‖u - w_h‖ + (M / γ) * ‖u - w_h‖ := by linarith
    _ = (1 + M / γ) * ‖u - w_h‖ := by ring

/-- **Babuška--Céa Quasi-Optimality** (operator-norm form `M = ‖A‖`):
`‖u - u_h‖ ≤ (1 + ‖A‖ / γ) * ‖u - w_h‖` for every `w_h ∈ W`. -/
theorem norm_sub_le_one_add_div_mul_norm_sub
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    {w_h : V} (hw_h : w_h ∈ W) : ‖u - u_h‖ ≤ (1 + ‖A‖ / γ) * ‖u - w_h‖ :=
  norm_sub_le_one_add_div_mul_norm_sub_of_bound (norm_nonneg A) (fun x y ↦ A.le_opNorm₂ x y)
    hγ hu_h hgal hw_h

/-- **Babuška--Céa Best-Approximation Distance Bound** (with explicit continuity bound `M ≥ 0`):
`‖u - u_h‖ ≤ (1 + M / γ) * Metric.infDist u (W : Set V)`. -/
theorem norm_sub_le_one_add_div_mul_infDist_of_bound (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0) :
    ‖u - u_h‖ ≤ (1 + M / γ) * Metric.infDist u (W : Set V) := by
  have hC : 0 < 1 + M / γ := by have : 0 ≤ M / γ := div_nonneg hM hγ.pos.le; linarith
  rw [← div_le_iff₀' hC]
  refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun w_h hw_h ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hC]
  exact norm_sub_le_one_add_div_mul_norm_sub_of_bound hM hM_bound hγ hu_h hgal hw_h

/-- **Babuška--Céa Best-Approximation Distance Bound** (`M = ‖A‖`):
`‖u - u_h‖ ≤ (1 + ‖A‖ / γ) * Metric.infDist u (W : Set V)`. -/
theorem norm_sub_le_one_add_div_mul_infDist
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0) :
    ‖u - u_h‖ ≤ (1 + ‖A‖ / γ) * Metric.infDist u (W : Set V) :=
  norm_sub_le_one_add_div_mul_infDist_of_bound (norm_nonneg A) (fun x y ↦ A.le_opNorm₂ x y)
    hγ hu_h hgal

end UniversalBound

section XuZikatanov

variable {𝕜 V : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- **Kato / Xu--Zikatanov Hilbert-Space Idempotent Norm Bound.** For any nonzero bounded
idempotent operator `P : V →L[𝕜] V` (`P ∘ P = P`, `P ≠ 0`) on an `[RCLike 𝕜]` inner-product space
`V`, every `x : V` satisfies `‖x - P x‖ ≤ ‖P‖ * ‖x‖`. -/
theorem norm_sub_apply_le_norm_mul_of_isIdempotent {P : V →L[𝕜] V}
    (hidem : ∀ v : V, P (P v) = P v) (hP0 : P ≠ 0) (x : V) :
    ‖x - P x‖ ≤ ‖P‖ * ‖x‖ := by
  have hPge1 : 1 ≤ ‖P‖ := by
    by_contra hlt; push Not at hlt; apply hP0; ext v
    have h1 : ‖P v‖ ≤ ‖P‖ * ‖P v‖ := by simpa only [hidem v] using P.le_opNorm (P v)
    exact norm_eq_zero.mp (by nlinarith [norm_nonneg (P v)])
  set y : V := x - P x
  set z : V := P x
  by_cases hy : y = 0
  · rw [hy, norm_zero]; exact mul_nonneg (norm_nonneg P) (norm_nonneg x)
  · have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hPy : P y = 0 := by simp [y, map_sub, hidem x]
    set c : 𝕜 := ⟪y, z⟫_𝕜 / ((‖y‖ : 𝕜) ^ 2)
    set z_perp : V := z - c • y
    have horth : ⟪y, z_perp⟫_𝕜 = 0 := by
      have hy2_ne : ((‖y‖ : 𝕜) ^ 2) ≠ 0 := pow_ne_zero 2 (RCLike.ofReal_ne_zero.mpr hypos.ne')
      rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K,
        div_mul_cancel₀ _ hy2_ne, sub_self]
    have hPz_perp : P z_perp = z := by simp [z_perp, z, map_sub, map_smul, hidem x, hPy]
    have hz_pyth : ‖z‖ ^ 2 = ‖c‖ ^ 2 * ‖y‖ ^ 2 + ‖z_perp‖ ^ 2 := by
      have hcy : ⟪c • y, z_perp⟫_𝕜 = 0 := by rw [inner_smul_left, horth, mul_zero]
      rw [(by simp [z_perp] : z = c • y + z_perp), norm_add_sq (𝕜 := 𝕜), hcy, map_zero, mul_zero,
        add_zero, norm_smul, mul_pow]
    have hx_pyth : ‖x‖ ^ 2 = ‖(1 : 𝕜) + c‖ ^ 2 * ‖y‖ ^ 2 + ‖z_perp‖ ^ 2 := by
      have h1cy : ⟪((1 : 𝕜) + c) • y, z_perp⟫_𝕜 = 0 := by rw [inner_smul_left, horth, mul_zero]
      rw [(by simp [y, z, z_perp, add_smul] : x = ((1 : 𝕜) + c) • y + z_perp),
        norm_add_sq (𝕜 := 𝕜), h1cy, map_zero, mul_zero, add_zero, norm_smul, mul_pow]
    have hPbound : ‖z‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖z_perp‖ ^ 2 := by
      have h := P.le_opNorm z_perp; rw [hPz_perp] at h
      simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg z) h 2
    have hcs : ‖c‖ ^ 2 * ‖y‖ ^ 2 ≤ (‖P‖ ^ 2 - 1) * ‖z_perp‖ ^ 2 := by linarith
    have hc_sq : ‖c‖ ^ 2 = RCLike.re c ^ 2 + RCLike.im c ^ 2 := by
      rw [RCLike.norm_sq_eq_def, sq, sq]
    have h1c_sq : ‖(1 : 𝕜) + c‖ ^ 2 = (1 + RCLike.re c) ^ 2 + RCLike.im c ^ 2 := by
      rw [RCLike.norm_sq_eq_def, map_add, map_add, RCLike.one_re, RCLike.one_im, zero_add, sq, sq]
    have hsq_goal : ‖y‖ ^ 2 ≤ ‖P‖ ^ 2 * ‖x‖ ^ 2 := by
      by_cases hPeq : ‖P‖ = 1
      · have hc0 : ‖c‖ ^ 2 * ‖y‖ ^ 2 ≤ 0 := by rw [hPeq] at hcs; norm_num at hcs; linarith
        have hc_zero : c = 0 := norm_eq_zero.mp (by
          have : ‖c‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_left hc0 (sq_pos_of_pos hypos)
          nlinarith [norm_nonneg c])
        rw [hPeq, one_pow, one_mul, hx_pyth, hc_zero, add_zero, norm_one, one_pow, one_mul]
        linarith [sq_nonneg ‖z_perp‖]
      · have hlam : 0 < ‖P‖ ^ 2 - 1 := by
          have : 1 < ‖P‖ := lt_of_le_of_ne hPge1 (Ne.symm hPeq); nlinarith
        have hkey : 0 ≤ (‖P‖ ^ 2 - 1) * (‖P‖ ^ 2 * ‖x‖ ^ 2 - ‖y‖ ^ 2) := by
          have hsq_nn : 0 ≤ ((‖P‖ ^ 2 - 1 + ‖P‖ ^ 2 * RCLike.re c) ^ 2 +
              (‖P‖ ^ 2 * RCLike.im c) ^ 2) * ‖y‖ ^ 2 := by positivity
          rw [hx_pyth, h1c_sq]; rw [hc_sq] at hcs
          nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg ‖P‖), hsq_nn]
        linarith [nonneg_of_mul_nonneg_right hkey hlam]
    have hmul : ‖y‖ ^ 2 ≤ (‖P‖ * ‖x‖) ^ 2 := by rw [mul_pow]; exact hsq_goal
    have hrhs_nn : 0 ≤ ‖P‖ * ‖x‖ := mul_nonneg (norm_nonneg P) (norm_nonneg x)
    nlinarith [norm_nonneg y, hrhs_nn, sq_nonneg (‖y‖ - ‖P‖ * ‖x‖)]

/-- **Xu--Zikatanov Sharp `M / γ` Quasi-Optimality Bound.** On a nontrivial finite-dimensional
subspace `W ≠ ⊥` of an `[RCLike 𝕜]` inner-product space `V`, any `u_h ∈ W` satisfying Galerkin
orthogonality `∀ v_h ∈ W, A (u - u_h) v_h = 0` under discrete inf--sup stability with constant
`γ > 0` satisfies the sharp bound `‖u - u_h‖ ≤ (M / γ) * ‖u - w_h‖` for all `w_h ∈ W`. -/
theorem norm_sub_le_div_mul_norm_sub_of_op {A : V →L[𝕜] V →L⋆[𝕜] 𝕜}
    {W : Submodule 𝕜 V} [FiniteDimensional 𝕜 W] (hW : W ≠ ⊥) {γ M : ℝ}
    (hM : 0 ≤ M) (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    {w_h : V} (hw_h : w_h ∈ W) : ‖u - u_h‖ ≤ (M / γ) * ‖u - w_h‖ := by
  let P := A.galerkinProjectorOfInfSup W hγ
  have hu_h_eq : u_h = P u :=
    A.eq_galerkinProjectorOfInfSup W hγ hu_h fun v_h hv_h ↦ by
      have h0 := hgal v_h hv_h; rw [map_sub, sub_apply, sub_eq_zero] at h0; exact h0.symm
  have hP0 : P ≠ 0 := by
    intro hzero; apply hW; rw [Submodule.eq_bot_iff]; intro w hw
    have hwP : P w = w := A.galerkinProjectorOfInfSup_eq_self W hγ hw
    rw [hzero, zero_apply] at hwP; exact hwP.symm
  have hdecomp : u - u_h = (u - w_h) - P (u - w_h) := by
    rw [hu_h_eq, map_sub, A.galerkinProjectorOfInfSup_eq_self W hγ hw_h]; abel
  calc ‖u - u_h‖ = ‖(u - w_h) - P (u - w_h)‖ := by rw [hdecomp]
    _ ≤ ‖P‖ * ‖u - w_h‖ :=
        norm_sub_apply_le_norm_mul_of_isIdempotent
          (A.galerkinProjectorOfInfSup_idem W hγ) hP0 (u - w_h)
    _ ≤ (M / γ) * ‖u - w_h‖ :=
        mul_le_mul_of_nonneg_right
          (A.opNorm_galerkinProjectorOfInfSup_le_of_bound W hM hM_bound hγ)
          (norm_nonneg (u - w_h))

/-- **Xu--Zikatanov Sharp `M / γ` Best-Approximation Distance Bound**:
`‖u - u_h‖ ≤ (M / γ) * Metric.infDist u (W : Set V)` whenever `W ≠ ⊥`. -/
theorem norm_sub_le_div_mul_infDist_of_op {A : V →L[𝕜] V →L⋆[𝕜] 𝕜}
    {W : Submodule 𝕜 V} [FiniteDimensional 𝕜 W] (hW : W ≠ ⊥) {γ M : ℝ}
    (hM : 0 ≤ M) (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hγ : (sesqRestrict W A).SatisfiesSesqInfSupWith γ)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0) :
    ‖u - u_h‖ ≤ (M / γ) * Metric.infDist u (W : Set V) := by
  have hMpos : 0 < M / γ := by
    obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
    have h2 : ‖sesqRestrict W A ⟨w, hwW⟩‖ ≤ M * ‖w‖ :=
      opNorm_le_bound _ (mul_nonneg hM (norm_nonneg w)) fun v ↦ hM_bound w v.val
    have hγM : γ ≤ M := le_of_mul_le_mul_right ((hγ.mul_norm_le ⟨w, hwW⟩).trans h2)
      (norm_pos_iff.mpr (by simpa using hw0 : (⟨w, hwW⟩ : W) ≠ 0))
    exact div_pos (lt_of_lt_of_le hγ.pos hγM) hγ.pos
  rw [← div_le_iff₀' hMpos]
  refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun w_h hw_h ↦ ?_
  rw [dist_eq_norm, div_le_iff₀' hMpos]
  exact norm_sub_le_div_mul_norm_sub_of_op hW hM hM_bound hγ hu_h hgal hw_h

end XuZikatanov

end QuasiOptimality

/-! ### 5. Schatz Gårding-Absorption and Asymptotic Discrete Inf--Sup Stability -/

section Schatz

section AbsorptionAndDuality

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [NormedSpace 𝕜 H]
  {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {W : Submodule 𝕜 V} {C₀ β θ M : ℝ}

/-- **Schatz Subspace Absorption Lemma.** Under Gårding's inequality
`C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2` (`0 < C₀`), if on `W ≤ V` the lower-order term
is absorbed as `β * ‖J w‖ ^ 2 ≤ θ * C₀ * ‖w‖ ^ 2` with `θ < 1`, then `sesqRestrict W A` satisfies
discrete inf--sup stability with constant `(1 - θ) * C₀ > 0`. -/
theorem satisfiesSesqInfSupWith_sesqRestrict_of_garding_absorption
    (hC₀ : 0 < C₀) (hθ : θ < 1)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (habs : ∀ w ∈ W, β * ‖J w‖ ^ 2 ≤ θ * C₀ * ‖w‖ ^ 2) :
    (sesqRestrict W A).SatisfiesSesqInfSupWith ((1 - θ) * C₀) := by
  refine ⟨mul_pos (sub_pos.mpr hθ) hC₀, fun u ↦ ?_⟩
  have hcoer : (1 - θ) * C₀ * ‖u‖ ^ 2 ≤ RCLike.re (A u.val u.val) := by
    have h1 := hA u.val; have h2 :=
        habs u.val u.property; rw [Submodule.norm_coe] at h1 h2; nlinarith
  have hre : RCLike.re (A u.val u.val) ≤ ‖sesqRestrict W A u‖ * ‖u‖ :=
    (le_abs_self _).trans <| (RCLike.abs_re_le_norm (A u.val u.val)).trans <|
      (sesqRestrict W A u).le_opNorm u
  by_cases hu : ‖u‖ = 0
  · rw [hu, mul_zero]; exact norm_nonneg _
  · exact le_of_mul_le_mul_right (by nlinarith [hcoer.trans hre])
      (lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu))

/-- **Schatz Duality / Compact-Error Absorption Quasi-Optimality.** Under Gårding's inequality
`C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2` (`0 < C₀`), if `u_h ∈ W` is Galerkin-orthogonal
to `W` and `β * ‖J (u - u_h)‖ ^ 2 ≤ θ * C₀ * ‖u - u_h‖ ^ 2` (`θ < 1`), then for every `w_h ∈ W`,
`‖u - u_h‖ ≤ (M / ((1 - θ) * C₀)) * ‖u - w_h‖`. -/
theorem norm_sub_le_of_garding_duality (hC₀ : 0 < C₀) (hθ : θ < 1) (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    (habs : β * ‖J (u - u_h)‖ ^ 2 ≤ θ * C₀ * ‖u - u_h‖ ^ 2)
    {w_h : V} (hw_h : w_h ∈ W) : ‖u - u_h‖ ≤ (M / ((1 - θ) * C₀)) * ‖u - w_h‖ := by
  have hpos : 0 < (1 - θ) * C₀ := mul_pos (sub_pos.mpr hθ) hC₀
  set e : V := u - u_h
  have h1 : (1 - θ) * C₀ * ‖e‖ ^ 2 ≤ RCLike.re (A e e) := by have hAe := hA e; nlinarith
  have hAe_eq : A e e = A e (u - w_h) := by
    have hdecomp : e = (u - w_h) + (w_h - u_h) := by simp [e]
    calc A e e = A e ((u - w_h) + (w_h - u_h)) := by rw [← hdecomp]
      _ = A e (u - w_h) + A e (w_h - u_h) := map_add (A e) _ _
      _ = A e (u - w_h) := by rw [hgal (w_h - u_h) (W.sub_mem hw_h hu_h), add_zero]
  have h2 : (1 - θ) * C₀ * ‖e‖ ^ 2 ≤ M * ‖e‖ * ‖u - w_h‖ :=
    h1.trans <| (by rw [hAe_eq] : RCLike.re (A e e) ≤ RCLike.re (A e (u - w_h))).trans <|
      (le_abs_self _).trans <| (RCLike.abs_re_le_norm _).trans (hM_bound e (u - w_h))
  by_cases he : ‖e‖ = 0
  · rw [he]; exact mul_nonneg (div_nonneg hM hpos.le) (norm_nonneg _)
  · rw [div_mul_eq_mul_div, le_div_iff₀' hpos]
    exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg e) (Ne.symm he))

/-- **Schatz Half-Absorption Corollary (`θ = 1 / 2`)**: if
`β * ‖J (u - u_h)‖ ^ 2 ≤ (C₀ / 2) * ‖u - u_h‖ ^ 2`, then
`‖u - u_h‖ ≤ (2 * M / C₀) * ‖u - w_h‖` for every `w_h ∈ W`. -/
theorem norm_sub_le_two_mul_div_of_garding_duality (hC₀ : 0 < C₀) (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    (habs : β * ‖J (u - u_h)‖ ^ 2 ≤ (C₀ / 2) * ‖u - u_h‖ ^ 2)
    {w_h : V} (hw_h : w_h ∈ W) : ‖u - u_h‖ ≤ (2 * M / C₀) * ‖u - w_h‖ := by
  have h := norm_sub_le_of_garding_duality hC₀ (by norm_num : (1 / 2 : ℝ) < 1) hM hM_bound hA
    hu_h hgal (by simpa only [one_div, inv_mul_eq_div] using habs) hw_h
  rwa [(by field_simp; ring : M / ((1 - 1 / 2 : ℝ) * C₀) = 2 * M / C₀)] at h

/-- **Schatz Duality Best-Approximation Distance Bound**:
`‖u - u_h‖ ≤ (M / ((1 - θ) * C₀)) * Metric.infDist u (W : Set V)`. -/
theorem norm_sub_le_infDist_of_garding_duality (hC₀ : 0 < C₀) (hθ : θ < 1) (hM : 0 ≤ M)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    {u u_h : V} (hu_h : u_h ∈ W) (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    (habs : β * ‖J (u - u_h)‖ ^ 2 ≤ θ * C₀ * ‖u - u_h‖ ^ 2) :
    ‖u - u_h‖ ≤ (M / ((1 - θ) * C₀)) * Metric.infDist u (W : Set V) := by
  have hpos : 0 < (1 - θ) * C₀ := mul_pos (sub_pos.mpr hθ) hC₀
  by_cases hM0 : M = 0
  · have hle := norm_sub_le_of_garding_duality hC₀ hθ hM hM_bound hA hu_h hgal habs W.zero_mem
    rw [hM0, zero_div, zero_mul] at hle ⊢; exact hle
  · have hC : 0 < M / ((1 - θ) * C₀) := div_pos (lt_of_le_of_ne hM (Ne.symm hM0)) hpos
    rw [← div_le_iff₀' hC]
    refine (Metric.le_infDist ⟨0, W.zero_mem⟩).mpr fun w_h hw_h ↦ ?_
    rw [dist_eq_norm, div_le_iff₀' hC]
    exact norm_sub_le_of_garding_duality hC₀ hθ hM hM_bound hA hu_h hgal habs hw_h

end AbsorptionAndDuality

section SchatzAbstractAdjoint

variable {𝕜 V H : Type*} [RCLike 𝕜] [SeminormedAddCommGroup V] [NormedSpace 𝕜 V]
  [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Schatz Discrete Inf--Sup Theorem (Abstract Adjoint Operator Form).** Given a Gårding form `A`
with `β ≥ 0`, continuity bound `M ≥ 0`, and an adjoint solution operator `S* : H →L[𝕜] V`
satisfying `A v (S* g) = ⟪g, J v⟫_𝕜`, if `W ≤ V` approximates `S* (J z)` for every `z ∈ W` with
error `η ≥ 0` satisfying `M * β * η < C₀`, then `sesqRestrict W A` satisfies discrete inf--sup
stability with explicit positive constant `(C₀ - M * β * η) / (1 + β * (‖S*‖ * ‖J‖ + η))`. -/
theorem satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_op
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {Sstar : H →L[𝕜] V} {W : Submodule 𝕜 V}
    {C₀ β M η : ℝ} (hβ : 0 ≤ β) (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hSstar : ∀ g : H, ∀ v : V, A v (Sstar g) = ⟪g, J v⟫_𝕜)
    (happrox : ∀ z ∈ W, ∃ w_h ∈ W, ‖Sstar (J z) - w_h‖ ≤ η * ‖z‖)
    (hsmall : M * β * η < C₀) :
    (sesqRestrict W A).SatisfiesSesqInfSupWith
      ((C₀ - M * β * η) / (1 + β * (‖Sstar‖ * ‖J‖ + η))) := by
  set denom : ℝ := 1 + β * (‖Sstar‖ * ‖J‖ + η)
  have hdenom_pos : 0 < denom := by
    have : 0 ≤ β * (‖Sstar‖ * ‖J‖ + η) := by positivity
    linarith
  refine ⟨div_pos (sub_pos.mpr hsmall) hdenom_pos, fun u ↦ ?_⟩
  by_cases hu0 : ‖u‖ = 0
  · rw [hu0, mul_zero]; exact norm_nonneg _
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu0)
    obtain ⟨w_h, hw_h, hdist⟩ := happrox u.val u.property
    set z : V := Sstar (J u.val)
    set v_h : W := ⟨u.val + (β : 𝕜) • w_h, W.add_mem u.property (W.smul_mem (β : 𝕜) hw_h)⟩
    have hA_uz : RCLike.re (A u.val (u.val + (β : 𝕜) • z)) =
        RCLike.re (A u.val u.val) + β * ‖J u.val‖ ^ 2 := by
      rw [map_add, map_smulₛₗ, RCLike.conj_ofReal, smul_eq_mul, hSstar (J u.val) u.val,
        map_add, RCLike.re_ofReal_mul, inner_self_eq_norm_sq]
    have hre_lower : (C₀ - M * β * η) * ‖u.val‖ ^ 2 ≤ RCLike.re (A u.val v_h.val) := by
      have hv_decomp : v_h.val = (u.val + (β : 𝕜) • z) - (β : 𝕜) • (z - w_h) := by
        simp only [v_h, smul_sub]; abel
      have hA_vh : A u.val v_h.val =
          A u.val (u.val + (β : 𝕜) • z) - (β : 𝕜) * A u.val (z - w_h) := by
        rw [hv_decomp, map_sub, map_smulₛₗ, RCLike.conj_ofReal, smul_eq_mul]
      have hrem : RCLike.re ((β : 𝕜) * A u.val (z - w_h)) ≤ M * β * η * ‖u.val‖ ^ 2 := by
        rw [RCLike.re_ofReal_mul]
        calc β * RCLike.re (A u.val (z - w_h))
            ≤ β * ‖A u.val (z - w_h)‖ :=
              mul_le_mul_of_nonneg_left ((le_abs_self _).trans (RCLike.abs_re_le_norm _)) hβ
          _ ≤ β * (M * ‖u.val‖ * ‖z - w_h‖) :=
              mul_le_mul_of_nonneg_left (hM_bound u.val (z - w_h)) hβ
          _ ≤ β * (M * ‖u.val‖ * (η * ‖u.val‖)) := by gcongr
          _ = M * β * η * ‖u.val‖ ^ 2 := by ring
      rw [hA_vh, map_sub, hA_uz]; have hAu := hA u.val; nlinarith
    have hv_norm : ‖v_h‖ ≤ denom * ‖u.val‖ := by
      have hz_norm : ‖z‖ ≤ ‖Sstar‖ * ‖J‖ * ‖u.val‖ :=
        (Sstar.le_opNorm (J u.val)).trans <|
          (mul_le_mul_of_nonneg_left (J.le_opNorm u.val) (norm_nonneg Sstar)).trans_eq
            (mul_assoc _ _ _).symm
      have hw_norm : ‖w_h‖ ≤ (‖Sstar‖ * ‖J‖ + η) * ‖u.val‖ := by
        have htri : ‖w_h‖ ≤ ‖z‖ + ‖z - w_h‖ := by
          simpa [sub_sub_cancel] using norm_sub_le z (z - w_h)
        nlinarith
      have hβw : ‖(β : 𝕜) • w_h‖ ≤ β * ((‖Sstar‖ * ‖J‖ + η) * ‖u.val‖) := by
        rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg hβ]
        exact mul_le_mul_of_nonneg_left hw_norm hβ
      have hadd : ‖v_h‖ ≤ ‖u.val‖ + ‖(β : 𝕜) • w_h‖ := norm_add_le _ _
      have : ‖u.val‖ + β * ((‖Sstar‖ * ‖J‖ + η) * ‖u.val‖) = denom * ‖u.val‖ := by
        simp only [denom]; ring
      linarith
    have hupper : RCLike.re (A u.val v_h.val) ≤ ‖sesqRestrict W A u‖ * (denom * ‖u.val‖) :=
      (le_abs_self _).trans <| (RCLike.abs_re_le_norm _).trans <|
        ((sesqRestrict W A u).le_opNorm v_h).trans <|
          mul_le_mul_of_nonneg_left hv_norm (norm_nonneg _)
    have hunorm : ‖u.val‖ = ‖u‖ := rfl
    rw [hunorm] at hre_lower hupper
    have hcancel : (C₀ - M * β * η) * ‖u‖ ≤ ‖sesqRestrict W A u‖ * denom :=
      le_of_mul_le_mul_right (by nlinarith [hre_lower.trans hupper]) hupos
    rw [div_mul_eq_mul_div, div_le_iff₀ hdenom_pos]; exact hcancel

end SchatzAbstractAdjoint

section SchatzDiscreteInfSup

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- Invertibility of `rieszOpOfSesq A` for a physics/PDE-order Gårding form with compact `J` and
trivial kernel. -/
theorem isInvertible_rieszOpOfSesq_of_garding
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {C₀ β : ℝ}
    (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0) :
    (rieszOpOfSesq A).IsInvertible :=
  (InnerProductSpace.isFredholm_rieszOpOfSesq_of_garding hJ hC₀ hA).isInvertible_of_index_eq_zero
    (InnerProductSpace.index_rieszOpOfSesq_eq_zero_of_garding hJ hC₀ hA) <| .inl <| by
      rw [ker_rieszOpOfSesq]
      exact (Submodule.eq_bot_iff _).mpr fun u hu ↦ hker u fun v ↦ by
        rw [LinearMap.mem_ker, coe_coe] at hu; rw [hu, zero_apply]

/-- The canonical adjoint solution operator `S* : H →L[𝕜] V` of `A : V →L[𝕜] V →L⋆[𝕜] 𝕜` with
respect to `J : V →L[𝕜] H`, characterized by `A v (sesqAdjointSolOp A J g) = ⟪g, J v⟫_𝕜` whenever
`rieszOpOfSesq A` is invertible. -/
def sesqAdjointSolOp (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (J : V →L[𝕜] H) : H →L[𝕜] V :=
  (rieszOpOfSesq A).inverse.adjoint.comp <|
    (InnerProductSpace.toDual 𝕜 V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (toSesqForm J)

lemma sesqAdjointSolOp_def (A : V →L[𝕜] V →L⋆[𝕜] 𝕜) (J : V →L[𝕜] H) :
    sesqAdjointSolOp A J =
      (rieszOpOfSesq A).inverse.adjoint.comp
        ((InnerProductSpace.toDual 𝕜 V).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
          (toSesqForm J)) := rfl

/-- Defining variational identity of `sesqAdjointSolOp` whenever `rieszOpOfSesq A` is invertible. -/
theorem apply_sesqAdjointSolOp_of_isInvertible {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} (J : V →L[𝕜] H)
    (hinv : (rieszOpOfSesq A).IsInvertible) (g : H) (v : V) :
    A v (sesqAdjointSolOp A J g) = ⟪g, J v⟫_𝕜 := by
  rw [← inner_rieszOpOfSesq_apply, sesqAdjointSolOp_def, comp_apply, adjoint_inner_left,
    hinv.inverse_apply_self]
  change ⟪(InnerProductSpace.toDual 𝕜 V).symm (toSesqForm J g), v⟫_𝕜 = ⟪g, J v⟫_𝕜
  rw [InnerProductSpace.toDual_symm_apply, toSesqForm_apply_coe, comp_apply, innerSL_apply_apply]

/-- Defining variational identity of `sesqAdjointSolOp` under Gårding--Fredholm hypotheses. -/
theorem apply_sesqAdjointSolOp_of_garding {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {C₀ β : ℝ}
    (hJ : IsCompactOperator J) (hC₀ : 0 < C₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0) (g : H) (v : V) :
    A v (sesqAdjointSolOp A J g) = ⟪g, J v⟫_𝕜 :=
  apply_sesqAdjointSolOp_of_isInvertible J
    (isInvertible_rieszOpOfSesq_of_garding hJ hC₀ hA hker) g v

/-- **Schatz Discrete Inf--Sup Theorem from Gårding--Fredholm Invertibility and Adjoint
Approximability** (with explicit continuity constant `M ≥ 0`). -/
theorem satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_approx_of_bound
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {W : Submodule 𝕜 V}
    {C₀ β M η : ℝ} (hJ : IsCompactOperator J) (hC₀ : 0 < C₀) (hβ : 0 ≤ β)
    (hM : 0 ≤ M) (hη : 0 ≤ η)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0)
    (happrox : ∀ z ∈ W, ∃ w_h ∈ W, ‖sesqAdjointSolOp A J (J z) - w_h‖ ≤ η * ‖z‖)
    (hsmall : M * β * η < C₀) :
    (sesqRestrict W A).SatisfiesSesqInfSupWith
      ((C₀ - M * β * η) / (1 + β * (‖sesqAdjointSolOp A J‖ * ‖J‖ + η))) :=
  satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_op hβ hM hη hM_bound hA
    (apply_sesqAdjointSolOp_of_garding hJ hC₀ hA hker) happrox hsmall

/-- **Schatz Discrete Inf--Sup Theorem from Gårding--Fredholm Invertibility and Adjoint
Approximability** (operator-norm form `M = ‖A‖`): if `A` satisfies Gårding's inequality with
compact `J` and trivial kernel, and `W ≤ V` approximates `sesqAdjointSolOp A J (J z)` with error
`η ≥ 0` satisfying `‖A‖ * β * η < C₀`, then `sesqRestrict W A` satisfies discrete inf--sup stability
with explicit positive constant. -/
theorem satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_approx
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {W : Submodule 𝕜 V}
    {C₀ β η : ℝ} (hJ : IsCompactOperator J) (hC₀ : 0 < C₀) (hβ : 0 ≤ β) (hη : 0 ≤ η)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0)
    (happrox : ∀ z ∈ W, ∃ w_h ∈ W, ‖sesqAdjointSolOp A J (J z) - w_h‖ ≤ η * ‖z‖)
    (hsmall : ‖A‖ * β * η < C₀) :
    (sesqRestrict W A).SatisfiesSesqInfSupWith
      ((C₀ - ‖A‖ * β * η) / (1 + β * (‖sesqAdjointSolOp A J‖ * ‖J‖ + η))) :=
  satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_approx_of_bound hJ hC₀ hβ
    (norm_nonneg A) hη (fun x y ↦ A.le_opNorm₂ x y) hA hker happrox hsmall

/-- **Aubin--Nitsche / Schatz Compact-Norm Error Estimate**: if `u - u_h` is Galerkin-orthogonal to
`W` and `sesqAdjointSolOp A J (J (u - u_h))` is approximated in `W` within `η_J * ‖J (u - u_h)‖`,
then `‖J (u - u_h)‖ ≤ M * η_J * ‖u - u_h‖`. -/
theorem norm_map_sub_le_of_garding_adjoint_approx
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {W : Submodule 𝕜 V}
    {C₀ β M η_J : ℝ} (hJ : IsCompactOperator J) (hC₀ : 0 < C₀) (hM : 0 ≤ M) (hη : 0 ≤ η_J)
    (hM_bound : ∀ x y : V, ‖A x y‖ ≤ M * ‖x‖ * ‖y‖)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0)
    {u u_h : V} (hgal : ∀ v_h ∈ W, A (u - u_h) v_h = 0)
    (happrox : ∃ w_h ∈ W, ‖sesqAdjointSolOp A J (J (u - u_h)) - w_h‖ ≤ η_J * ‖J (u - u_h)‖) :
    ‖J (u - u_h)‖ ≤ M * η_J * ‖u - u_h‖ := by
  set e : V := u - u_h
  by_cases hJe : ‖J e‖ = 0
  · rw [hJe]; exact mul_nonneg (mul_nonneg hM hη) (norm_nonneg e)
  · obtain ⟨w_h, hw_h, hdist⟩ := happrox
    set ψ : V := sesqAdjointSolOp A J (J e)
    have hsq : ‖J e‖ ^ 2 ≤ M * ‖e‖ * (η_J * ‖J e‖) := by
      calc ‖J e‖ ^ 2 = ‖((‖J e‖ : 𝕜) ^ 2)‖ := by
            rw [norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
        _ = ‖⟪J e, J e⟫_𝕜‖ := by rw [inner_self_eq_norm_sq_to_K]
        _ = ‖A e ψ‖ := by rw [apply_sesqAdjointSolOp_of_garding hJ hC₀ hA hker]
        _ = ‖A e (ψ - w_h)‖ := by rw [map_sub (A e), hgal w_h hw_h, sub_zero]
        _ ≤ M * ‖e‖ * ‖ψ - w_h‖ := hM_bound e (ψ - w_h)
        _ ≤ M * ‖e‖ * (η_J * ‖J e‖) :=
            mul_le_mul_of_nonneg_left hdist (mul_nonneg hM (norm_nonneg e))
    exact le_of_mul_le_mul_right (by nlinarith) (lt_of_le_of_ne (norm_nonneg (J e)) (Ne.symm hJe))

end SchatzDiscreteInfSup

end Schatz

/-! ### 6. Abstract Sobolev-Scale Convergence Bounds -/

section SobolevScale

section ScaleGeneral

variable {𝕜 V : Type*} [RCLike 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- **Abstract Sobolev-Scale Convergence Propagation.** Given a seminorm family `N : ℝ → V → ℝ`,
quasi-optimality `N t (u - u_h) ≤ C_q * N t (u - w_h)` for all `w_h ∈ W` (`0 ≤ C_q`), and an
order-`(s - t)` approximation witness `N t (u - w_h) ≤ C_a * h ^ (s - t) * N s u`, deduce
`N t (u - u_h) ≤ (C_q * C_a) * h ^ (s - t) * N s u`. -/
theorem scale_error_le_of_quasiOptimal
    {N : ℝ → V → ℝ} {W : Submodule 𝕜 V} {u u_h : V} {C_q C_a h t s : ℝ} (hCq : 0 ≤ C_q)
    (hqo : ∀ w_h ∈ W, N t (u - u_h) ≤ C_q * N t (u - w_h))
    (happrox : ∃ w_h ∈ W, N t (u - w_h) ≤ C_a * h ^ (s - t) * N s u) :
    N t (u - u_h) ≤ (C_q * C_a) * h ^ (s - t) * N s u := by
  obtain ⟨w_h, hw_h, haw⟩ := happrox
  calc N t (u - u_h) ≤ C_q * N t (u - w_h) := hqo w_h hw_h
    _ ≤ C_q * (C_a * h ^ (s - t) * N s u) := mul_le_mul_of_nonneg_left haw hCq
    _ = (C_q * C_a) * h ^ (s - t) * N s u := by ring

/-- **Abstract Sobolev-Scale Convergence from Infimum Quasi-Optimality.** If `N t` is nonnegative
and `N t (u - u_h) ≤ C_q * sInf ((fun w_h ↦ N t (u - w_h)) '' (W : Set V))`, then an order-`(s - t)`
approximation witness in `W` yields `N t (u - u_h) ≤ (C_q * C_a) * h ^ (s - t) * N s u`. -/
theorem scale_error_le_of_quasiOptimal_inf
    {N : ℝ → V → ℝ} {W : Submodule 𝕜 V} {u u_h : V} {C_q C_a h t s : ℝ}
    (hCq : 0 ≤ C_q) (hN_nn : ∀ x : V, 0 ≤ N t x)
    (hqo : N t (u - u_h) ≤ C_q * sInf ((fun w_h ↦ N t (u - w_h)) '' (W : Set V)))
    (happrox : ∃ w_h ∈ W, N t (u - w_h) ≤ C_a * h ^ (s - t) * N s u) :
    N t (u - u_h) ≤ (C_q * C_a) * h ^ (s - t) * N s u := by
  have hbdd : BddBelow ((fun w_h ↦ N t (u - w_h)) '' (W : Set V)) :=
    ⟨0, by rintro _ ⟨w_h, -, rfl⟩; exact hN_nn (u - w_h)⟩
  refine scale_error_le_of_quasiOptimal hCq (fun w_h hw_h ↦ ?_) happrox
  exact hqo.trans (mul_le_mul_of_nonneg_left (csInf_le hbdd ⟨w_h, hw_h, rfl⟩) hCq)

/-- **Monotone Mesh-Threshold Sobolev-Scale Bound.** Under `0 < h ≤ h₀` and `t ≤ s`, combining
quasi-optimality with an order-`(s - t)` approximation bound gives both the sharp `h ^ (s - t)`
rate and the uniform threshold estimate `N t (u - u_h) ≤ (C_q * C_a) * h₀ ^ (s - t) * N s u`. -/
theorem scale_error_le_of_quasiOptimal_le_threshold
    {N : ℝ → V → ℝ} {W : Submodule 𝕜 V} {u u_h : V} {C_q C_a h h₀ t s : ℝ}
    (hCq : 0 ≤ C_q) (hCa : 0 ≤ C_a) (hNs : 0 ≤ N s u)
    (hh : 0 < h) (hh₀ : h ≤ h₀) (hts : t ≤ s)
    (hqo : ∀ w_h ∈ W, N t (u - u_h) ≤ C_q * N t (u - w_h))
    (happrox : ∃ w_h ∈ W, N t (u - w_h) ≤ C_a * h ^ (s - t) * N s u) :
    N t (u - u_h) ≤ (C_q * C_a) * h ^ (s - t) * N s u ∧
      N t (u - u_h) ≤ (C_q * C_a) * h₀ ^ (s - t) * N s u := by
  have hrate := scale_error_le_of_quasiOptimal hCq hqo happrox
  have hrpow : h ^ (s - t) ≤ h₀ ^ (s - t) := Real.rpow_le_rpow hh.le hh₀ (sub_nonneg.mpr hts)
  exact ⟨hrate, hrate.trans <|
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow (mul_nonneg hCq hCa)) hNs⟩

end ScaleGeneral

section ScaleGardingThreshold

variable {𝕜 V H : Type*} [RCLike 𝕜] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]
  [CompleteSpace V] [SeminormedAddCommGroup H] [InnerProductSpace 𝕜 H]

/-- **Asymptotic Schatz--Sobolev-Scale Convergence Theorem.** For a physics/PDE-order Gårding form
`A` with compact `J` and trivial kernel, consider a mesh-indexed family `W : ℝ → Submodule 𝕜 V`
with `O(h ^ σ)` adjoint approximability (`σ > 0`) and `O(h ^ (s - t))` primal approximability on a
seminorm scale `N : ℝ → V → ℝ`. Below the threshold `0 < h ≤ h₀` where
`‖A‖ * β * C_adj * h₀ ^ σ ≤ C₀ / 2`, the discrete form satisfies uniform inf--sup stability with
constant `γ₀ > 0`, and every Galerkin solution `u_h ∈ W h` satisfies
`‖u - u_h‖ ≤ ((1 + ‖A‖ / γ₀) * C_a) * h ^ (s - t) * N s u`. -/
theorem norm_sub_le_rpow_of_garding_mesh_threshold
    {A : V →L[𝕜] V →L⋆[𝕜] 𝕜} {J : V →L[𝕜] H} {W : ℝ → Submodule 𝕜 V} {N : ℝ → V → ℝ}
    {C₀ β C_adj σ C_a h₀ h t s : ℝ}
    (hJ : IsCompactOperator J) (hC₀ : 0 < C₀) (hβ : 0 ≤ β)
    (hC_adj : 0 ≤ C_adj) (hσ : 0 < σ) (hh : 0 < h) (hh₀ : h ≤ h₀)
    (hA : ∀ w : V, C₀ * ‖w‖ ^ 2 ≤ RCLike.re (A w w) + β * ‖J w‖ ^ 2)
    (hker : ∀ u : V, (∀ v : V, A u v = 0) → u = 0)
    (hthresh : ‖A‖ * β * (C_adj * h₀ ^ σ) ≤ C₀ / 2)
    (hadj : ∀ z ∈ W h, ∃ w_h ∈ W h,
      ‖sesqAdjointSolOp A J (J z) - w_h‖ ≤ (C_adj * h ^ σ) * ‖z‖)
    {u u_h : V} (hu_h : u_h ∈ W h) (hgal : ∀ v_h ∈ W h, A (u - u_h) v_h = 0)
    (happrox : ∃ w_h ∈ W h, ‖u - w_h‖ ≤ C_a * h ^ (s - t) * N s u) :
    let γ₀ : ℝ := (C₀ / 2) / (1 + β * (‖sesqAdjointSolOp A J‖ * ‖J‖ + C_adj * h₀ ^ σ))
    (sesqRestrict (W h) A).SatisfiesSesqInfSupWith γ₀ ∧
      ‖u - u_h‖ ≤ ((1 + ‖A‖ / γ₀) * C_a) * h ^ (s - t) * N s u := by
  intro γ₀
  set Sstar := sesqAdjointSolOp A J
  set η_h : ℝ := C_adj * h ^ σ
  set η₀ : ℝ := C_adj * h₀ ^ σ
  have hηh_nn : 0 ≤ η_h := mul_nonneg hC_adj (Real.rpow_nonneg hh.le σ)
  have hη_le : η_h ≤ η₀ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hh.le hh₀ hσ.le) hC_adj
  have hAη_le : ‖A‖ * β * η_h ≤ ‖A‖ * β * η₀ :=
    mul_le_mul_of_nonneg_left hη_le (mul_nonneg (norm_nonneg A) hβ)
  have hsmall : ‖A‖ * β * η_h < C₀ := by linarith
  have hinf_h := satisfiesSesqInfSupWith_sesqRestrict_of_garding_and_adjoint_approx
    hJ hC₀ hβ hηh_nn hA hker hadj hsmall
  have hdenom0_pos : 0 < 1 + β * (‖Sstar‖ * ‖J‖ + η₀) := by
    have : 0 ≤ β * (‖Sstar‖ * ‖J‖ + η₀) :=
      mul_nonneg hβ (add_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (hηh_nn.trans hη_le))
    linarith
  have hdenomh_pos : 0 < 1 + β * (‖Sstar‖ * ‖J‖ + η_h) := by
    have : 0 ≤ β * (‖Sstar‖ * ‖J‖ + η_h) := by positivity
    linarith
  have hγ₀_pos : 0 < γ₀ := div_pos (half_pos hC₀) hdenom0_pos
  have hinf₀ : (sesqRestrict (W h) A).SatisfiesSesqInfSupWith γ₀ := hinf_h.mono hγ₀_pos <|
    (div_le_div_of_nonneg_right (by linarith) hdenom0_pos.le).trans <|
      div_le_div_of_nonneg_left (sub_nonneg.mpr hsmall.le) hdenomh_pos (by nlinarith)
  refine ⟨hinf₀, ?_⟩
  have hCq_nn : 0 ≤ 1 + ‖A‖ / γ₀ := by
    have : 0 ≤ ‖A‖ / γ₀ := div_nonneg (norm_nonneg A) hγ₀_pos.le; linarith
  obtain ⟨w_h, hw_h, haw⟩ := happrox
  calc ‖u - u_h‖ ≤ (1 + ‖A‖ / γ₀) * ‖u - w_h‖ :=
        norm_sub_le_one_add_div_mul_norm_sub hinf₀ hu_h hgal hw_h
    _ ≤ (1 + ‖A‖ / γ₀) * (C_a * h ^ (s - t) * N s u) := mul_le_mul_of_nonneg_left haw hCq_nn
    _ = ((1 + ‖A‖ / γ₀) * C_a) * h ^ (s - t) * N s u := by ring

end ScaleGardingThreshold

end SobolevScale

/-! ### 7. Nontrivial Complex Separation and Non-Vacuity Witnesses -/

section ComplexWitnesses

private lemma norm_sq_euclidean_fin2 (u : EuclideanSpace ℂ (Fin 2)) :
    ‖u‖ ^ 2 = ‖u 0‖ ^ 2 + ‖u 1‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]

private lemma norm_single_one_fin2 :
    ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ = 1 := by
  have hsq : ‖(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ ^ 2 = 1 := by
    rw [norm_sq_euclidean_fin2]; simp
  nlinarith [norm_nonneg (EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2)),
    sq_nonneg (‖(EuclideanSpace.single (1 : Fin 2) (1 : ℂ) : EuclideanSpace ℂ (Fin 2))‖ - 1)]

/-- Indefinite complex sesquilinear form `(u, v) ↦ u 0 * conj (v 0) - u 1 * conj (v 1)` on the
nontrivial complex Hilbert space `EuclideanSpace ℂ (Fin 2)`. -/
def indefiniteComplexSesqWitness :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
        (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2))) -
    (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
      ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
        (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)))

lemma indefiniteComplexSesqWitness_def :
    indefiniteComplexSesqWitness =
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
          ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
            (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2))) -
        (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight
          ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
            (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2))) := rfl

@[simp, grind =]
lemma indefiniteComplexSesqWitness_apply (u v : EuclideanSpace ℂ (Fin 2)) :
    indefiniteComplexSesqWitness u v = u 0 * star (v 0) - u 1 * star (v 1) := by
  simp [indefiniteComplexSesqWitness_def]

/-- Positive witness: `indefiniteComplexSesqWitness` satisfies `SatisfiesSesqInfSupWith 1` on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem indefiniteComplexSesqWitness_satisfiesSesqInfSupWith :
    indefiniteComplexSesqWitness.SatisfiesSesqInfSupWith 1 := by
  refine ⟨zero_lt_one, fun u ↦ ?_⟩
  rw [one_mul]
  let v : EuclideanSpace ℂ (Fin 2) :=
    EuclideanSpace.single 0 (u 0) - EuclideanSpace.single 1 (u 1)
  have hv0 : v 0 = u 0 := by simp [v]
  have hv1 : v 1 = -u 1 := by simp [v]
  have hv_norm : ‖v‖ = ‖u‖ := by
    have hsq : ‖v‖ ^ 2 = ‖u‖ ^ 2 := by
      rw [norm_sq_euclidean_fin2, norm_sq_euclidean_fin2, hv0, hv1, norm_neg]
    nlinarith [norm_nonneg u, norm_nonneg v, sq_nonneg (‖v‖ - ‖u‖)]
  have huv : indefiniteComplexSesqWitness u v = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [indefiniteComplexSesqWitness_apply, hv0, hv1, star_neg, mul_neg, sub_neg_eq_add,
      norm_sq_euclidean_fin2]
    have h0 : u 0 * star (u 0) = ((‖u 0‖ : ℂ) ^ 2) := by
      simpa [mul_comm, Complex.ofReal_pow] using (RCLike.conj_mul (u 0))
    have h1 : u 1 * star (u 1) = ((‖u 1‖ : ℂ) ^ 2) := by
      simpa [mul_comm, Complex.ofReal_pow] using (RCLike.conj_mul (u 1))
    push_cast; rw [h0, h1]
  by_cases hu : ‖u‖ = 0
  · rw [hu]; exact norm_nonneg _
  · have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg u) (Ne.symm hu)
    have hbound : ‖u‖ ^ 2 ≤ ‖indefiniteComplexSesqWitness u‖ * ‖u‖ := by
      calc ‖u‖ ^ 2 = ‖((‖u‖ ^ 2 : ℝ) : ℂ)‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        _ = ‖indefiniteComplexSesqWitness u v‖ := by rw [huv]
        _ ≤ ‖indefiniteComplexSesqWitness u‖ * ‖v‖ :=
            (indefiniteComplexSesqWitness u).le_opNorm v
        _ = ‖indefiniteComplexSesqWitness u‖ * ‖u‖ := by rw [hv_norm]
    nlinarith

/-- Positive witness: `indefiniteComplexSesqWitness` is adjoint-nondegenerate on
`EuclideanSpace ℂ (Fin 2)`. -/
theorem indefiniteComplexSesqWitness_isSesqAdjointNondegenerate :
    indefiniteComplexSesqWitness.IsSesqAdjointNondegenerate :=
  SatisfiesSesqInfSupWith.isSesqAdjointNondegenerate_of_finiteDimensional
    indefiniteComplexSesqWitness_satisfiesSesqInfSupWith

/-- Strict separation witness: `indefiniteComplexSesqWitness` is inf--sup stable yet NOT
coercive. -/
theorem not_isCoercive_indefiniteComplexSesqWitness :
    ¬ ∃ c : ℝ, 0 < c ∧ ∀ u : EuclideanSpace ℂ (Fin 2),
      c * ‖u‖ ^ 2 ≤ RCLike.re (indefiniteComplexSesqWitness u u) := by
  rintro ⟨c, hc, hle⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have h1 := hle e₁
  have hdiag : RCLike.re (indefiniteComplexSesqWitness e₁ e₁) = -1 := by simp [e₁]
  rw [norm_single_one_fin2, one_pow, mul_one, hdiag] at h1; linarith

/-- Active Galerkin quasi-optimality witness on `EuclideanSpace ℂ (Fin 2)`: restricting
`indefiniteComplexSesqWitness` to `W = ℂ ∙ e₀` yields discrete inf--sup constant `1`, maps
`u = e₀ + i • e₁` to `P_h u = e₀`, and achieves exact best-approximation error `‖u - P_h u‖ = 1`
within the Babuška--Céa bound. -/
theorem exists_complex_galerkin_quasiOptimal_witness :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
    let W : Submodule ℂ (EuclideanSpace ℂ (Fin 2)) := ℂ ∙ e₀
    let u : EuclideanSpace ℂ (Fin 2) := e₀ + Complex.I • e₁
    ∃ hγ : (sesqRestrict W indefiniteComplexSesqWitness).SatisfiesSesqInfSupWith 1,
      indefiniteComplexSesqWitness.galerkinProjectorOfInfSup W hγ u = e₀ ∧
        ‖u - indefiniteComplexSesqWitness.galerkinProjectorOfInfSup W hγ u‖ = 1 ∧
        ‖u - indefiniteComplexSesqWitness.galerkinProjectorOfInfSup W hγ u‖ ≤
          (1 + ‖indefiniteComplexSesqWitness‖ / 1) * Metric.infDist u (W : Set _) := by
  intro e₀ e₁ W u
  have hγ : (sesqRestrict W indefiniteComplexSesqWitness).SatisfiesSesqInfSupWith 1 := by
    refine ⟨zero_lt_one, fun w ↦ ?_⟩
    rw [one_mul]; rcases Submodule.mem_span_singleton.mp w.property with ⟨c, hc⟩
    have hw0 : w.val 0 = c := by
      simpa [e₀] using (congrFun (congrArg WithLp.ofLp hc) (0 : Fin 2)).symm
    have hw1 : w.val 1 = 0 := by
      simpa [e₀] using (congrFun (congrArg WithLp.ofLp hc) (1 : Fin 2)).symm
    have hwnorm : ‖w‖ = ‖c‖ := by
      have hsq : ‖w‖ ^ 2 = ‖c‖ ^ 2 := by
        change ‖w.val‖ ^ 2 = ‖c‖ ^ 2
        rw [norm_sq_euclidean_fin2, hw0, hw1, norm_zero, zero_pow two_ne_zero, add_zero]
      nlinarith [norm_nonneg w, norm_nonneg c, sq_nonneg (‖w‖ - ‖c‖)]
    have hdiag : sesqRestrict W indefiniteComplexSesqWitness w w = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [sesqRestrict_apply, indefiniteComplexSesqWitness_apply, hw0, hw1, star_zero, mul_zero,
        sub_zero]
      simpa [mul_comm] using (RCLike.conj_mul c)
    by_cases hc0 : ‖c‖ = 0
    · rw [hwnorm, hc0]; exact norm_nonneg _
    · have hcpos : 0 < ‖c‖ := lt_of_le_of_ne (norm_nonneg c) (Ne.symm hc0)
      have hbound : ‖c‖ ^ 2 ≤ ‖sesqRestrict W indefiniteComplexSesqWitness w‖ * ‖c‖ := by
        calc ‖c‖ ^ 2 = ‖((‖c‖ ^ 2 : ℝ) : ℂ)‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          _ = ‖sesqRestrict W indefiniteComplexSesqWitness w w‖ := by rw [hdiag]
          _ ≤ ‖sesqRestrict W indefiniteComplexSesqWitness w‖ * ‖w‖ :=
              (sesqRestrict W indefiniteComplexSesqWitness w).le_opNorm w
          _ = ‖sesqRestrict W indefiniteComplexSesqWitness w‖ * ‖c‖ := by rw [hwnorm]
      rw [hwnorm]; nlinarith
  have hproj : indefiniteComplexSesqWitness.galerkinProjectorOfInfSup W hγ u = e₀ := by
    symm
    refine indefiniteComplexSesqWitness.eq_galerkinProjectorOfInfSup W hγ
      (Submodule.subset_span rfl) fun v_h hv_h ↦ ?_
    rcases Submodule.mem_span_singleton.mp hv_h with ⟨d, rfl⟩; simp [u, e₀, e₁]
  have herr : ‖u - indefiniteComplexSesqWitness.galerkinProjectorOfInfSup W hγ u‖ = 1 := by
    rw [hproj, (by simp [u] : u - e₀ = Complex.I • e₁), norm_smul, Complex.norm_I, one_mul,
      norm_single_one_fin2]
  exact ⟨hγ, hproj, herr, norm_sub_le_one_add_div_mul_infDist hγ
    (indefiniteComplexSesqWitness.galerkinProjectorOfInfSup_mem W hγ u)
    fun _ hv_h ↦ indefiniteComplexSesqWitness.apply_sub_galerkinProjectorOfInfSup_eq_zero
      W hγ u hv_h⟩

/-- Degenerate rank-one complex sesquilinear form `(u, v) ↦ u 0 * conj (v 0)` on
`EuclideanSpace ℂ (Fin 2)`. -/
def degenerateComplexSesqWitness :
    EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) →L⋆[ℂ] ℂ :=
  (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
    ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)))

lemma degenerateComplexSesqWitness_def :
    degenerateComplexSesqWitness =
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight
        ((starL ℂ : ℂ ≃L⋆[ℂ] ℂ).toContinuousLinearMap.comp
          (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2))) := rfl

@[simp, grind =]
lemma degenerateComplexSesqWitness_apply (u v : EuclideanSpace ℂ (Fin 2)) :
    degenerateComplexSesqWitness u v = u 0 * star (v 0) := by
  simp [degenerateComplexSesqWitness_def]

/-- Negative witness: `degenerateComplexSesqWitness` fails `SatisfiesSesqInfSupWith γ` for every
`γ : ℝ` on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_satisfiesSesqInfSupWith_degenerateComplexSesqWitness (γ : ℝ) :
    ¬ degenerateComplexSesqWitness.SatisfiesSesqInfSupWith γ := by
  rintro ⟨hγ, hle⟩
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have hAe₁ : degenerateComplexSesqWitness e₁ = 0 := by ext v; simp [e₁]
  have h0 := hle e₁; rw [norm_single_one_fin2, hAe₁, norm_zero, mul_one] at h0; linarith

/-- Negative witness for sesquilinear adjoint nondegeneracy on `EuclideanSpace ℂ (Fin 2)`. -/
theorem not_isSesqAdjointNondegenerate_degenerateComplexSesqWitness :
    ¬ degenerateComplexSesqWitness.IsSesqAdjointNondegenerate := by
  intro hnd
  let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
  have he₁zero : e₁ = 0 := hnd e₁ fun u ↦ by simp [e₁]
  exact one_ne_zero (by simpa [e₁] using congr($he₁zero 1) : (1 : ℂ) = 0)

end ComplexWitnesses

end ContinuousLinearMap

end
