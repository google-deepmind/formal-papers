/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import PaperLib.Algebra.Lie.Unitary
public import TauCeti.Algebra.Lie.Symplectic.Basic
public import TauCeti.Analysis.Matrix.Frobenius

/-!
# Quadratic Matrix Lie Groups, Lie Algebras, and Frobenius Coadjoint Pairings

Real Frobenius inner products, orthogonal projections onto real matrix Lie subalgebras, projected
coadjoint actions, conjugate-transpose closure predicates, and quadratic matrix Lie groups
$G_J = \{g \in \mathrm{GL}_n(\mathbb{K}) \mid g^\dagger J g = J\}$ together with their Lie
subalgebras $\mathfrak{g}_J = \{\xi \in \mathfrak{gl}_n(\mathbb{K}) \mid
J \xi + \xi^\dagger J = 0\}$ over $\mathbb{K} \in \{\mathbb{R}, \mathbb{C}\}$.

## Main declarations

* **Frobenius inner product & coadjoint projection**: `Matrix.frobeniusRealInner_eq_trace`,
  `Matrix.frobeniusRealInner_mul_left`, `Matrix.frobeniusRealInner_mul_right`,
  `Matrix.frobeniusRealInner_conjTranspose`, `Matrix.frobeniusRealInner_lie_left`,
  `Matrix.frobeniusRealInner_ad_conj`, `Matrix.frobeniusProj`, `Matrix.frobeniusProj_mem`,
  `Matrix.frobeniusProj_eq_self_iff`, `Matrix.frobeniusProj_zero`,
  `Matrix.frobeniusProj_frobeniusProj`, `Matrix.frobeniusRealInner_frobeniusProj_left`,
  `Matrix.frobeniusRealInner_sub_frobeniusProj_eq_zero`, `Matrix.frobeniusProj_eq_iff`,
  `Matrix.frobeniusProj_add`, `Matrix.frobeniusProj_smul`, `Matrix.coadjointStarProj`,
  `Matrix.frobeniusRealInner_lie_eq_coadjointStarProj`, `Matrix.IsConjTransposeClosed`,
  `Matrix.coadjointStarProj_eq_lie_of_isConjTransposeClosed`, `Matrix.isConjTransposeClosed_top`,
  `Matrix.isConjTransposeClosed_sl`, `Matrix.isConjTransposeClosed_u`,
  `Matrix.isConjTransposeClosed_su`, `Matrix.isConjTransposeClosed_so`,
  `Matrix.isConjTransposeClosed_sp`.
* **Quadratic groups & Lie algebras**: `Matrix.quadraticSubgroup`,
  `Matrix.quadraticLieSubalgebra`, `Matrix.quadraticSubgroup_zero_eq_top`,
  `Matrix.isUnit_of_conjTranspose_mul_J_mul_eq`,
  `Matrix.mem_quadraticSubgroup_one_iff_unitaryGroup`,
  `Matrix.mem_quadraticSubgroup_one_iff_orthogonalGroup`,
  `Matrix.mem_quadraticSubgroup_J_iff_symplecticGroup`,
  `Matrix.quadraticLieSubalgebra_zero_eq_top`, `Matrix.mem_quadraticLieSubalgebra_one_iff_so`,
  `Matrix.mem_quadraticLieSubalgebra_one_iff_u`, `Matrix.mem_quadraticLieSubalgebra_J_iff_sp`,
  `Matrix.mem_quadraticLieSubalgebra_ad_conj`,
  `Matrix.mul_inv_add_inv_conjTranspose_of_mem_quadraticLieSubalgebra`,
  `Matrix.exists_not_isConjTransposeClosed_quadraticLieSubalgebra`.

## References

* Clauson Carvalho da Silva, Christian Lessig, *Variational symplectic diagonally implicit
  Runge-Kutta methods for isospectral systems*, arXiv:2112.13721 (2022) (source licensed under
  CC BY 4.0).
-/

open scoped Matrix Matrix.Norms.Frobenius

public section

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

private lemma conjTranspose_real_smul {n 𝕜 : Type*} [RCLike 𝕜] (r : ℝ) (A : Matrix n n 𝕜) :
    (r • A)ᴴ = r • Aᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply]
  exact star_smul r (A j i)

/-! ### Real Frobenius Inner Product, Adjoint Identities, and Coadjoint Projection -/

section FrobeniusPairing

variable {n 𝕜 : Type*} [Fintype n] [RCLike 𝕜]

/-- For matrices over `𝕜` (`ℝ` or `ℂ`) with the Frobenius inner product, the real inner product
equals `RCLike.re (Aᴴ * B).trace`. -/
theorem frobeniusRealInner_eq_trace (A B : Matrix n n 𝕜) :
    inner ℝ A B = RCLike.re (Aᴴ * B).trace := by
  have h1 := real_inner_eq_re_inner 𝕜 (E := 𝕜)
  rw [Matrix.frobenius_inner_def]
  simp_rw [h1, RCLike.inner_apply']
  simp only [map_sum, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, RCLike.star_def]
  exact Finset.sum_comm

/-- Left multiplication by `P` moves to `Pᴴ` in the second argument under the real Frobenius
inner product. -/
theorem frobeniusRealInner_mul_left (P A B : Matrix n n 𝕜) :
    inner ℝ (P * A) B = inner ℝ A (Pᴴ * B) := by
  rw [frobeniusRealInner_eq_trace, frobeniusRealInner_eq_trace, conjTranspose_mul,
    Matrix.mul_assoc]

/-- Right multiplication by `P` moves to `Pᴴ` in the second argument under the real Frobenius
inner product. -/
theorem frobeniusRealInner_mul_right (P A B : Matrix n n 𝕜) :
    inner ℝ (A * P) B = inner ℝ A (B * Pᴴ) := by
  rw [frobeniusRealInner_eq_trace, frobeniusRealInner_eq_trace, conjTranspose_mul,
    Matrix.mul_assoc, trace_mul_comm Pᴴ (Aᴴ * B), ← Matrix.mul_assoc]

/-- Taking conjugate transposes in both arguments preserves the real Frobenius inner product. -/
theorem frobeniusRealInner_conjTranspose (A B : Matrix n n 𝕜) :
    inner ℝ Aᴴ Bᴴ = inner ℝ A B := by
  rw [frobeniusRealInner_eq_trace, conjTranspose_conjTranspose, trace_mul_comm A Bᴴ,
    ← frobeniusRealInner_eq_trace, real_inner_comm]

/-- Infinitesimal adjoint-coadjoint identity under the real Frobenius inner product:
`⟪[ξ, η], μ⟫_ℝ = ⟪η, [ξᴴ, μ]⟫_ℝ`. -/
theorem frobeniusRealInner_lie_left (ξ η μ : Matrix n n 𝕜) :
    inner ℝ ⁅ξ, η⁆ μ = inner ℝ η ⁅ξᴴ, μ⁆ := by
  have hbr : ∀ X Y : Matrix n n 𝕜, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
  rw [hbr, hbr, inner_sub_left, inner_sub_right, frobeniusRealInner_mul_left,
    frobeniusRealInner_mul_right]

end FrobeniusPairing

section FrobeniusCoadjoint

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Matrix conjugation adjoint identity under the real Frobenius inner product:
`⟪P * η * P⁻¹, μ⟫_ℝ = ⟪η, Pᴴ * μ * (Pᴴ)⁻¹⟫_ℝ`. -/
theorem frobeniusRealInner_ad_conj (P η μ : Matrix n n 𝕜) :
    inner ℝ (P * η * P⁻¹) μ = inner ℝ η (Pᴴ * μ * (Pᴴ)⁻¹) := by
  have hPinv : (P⁻¹)ᴴ = (Pᴴ)⁻¹ := conjTranspose_nonsing_inv P
  rw [frobeniusRealInner_mul_right, ← hPinv, frobeniusRealInner_mul_left, Matrix.mul_assoc]

omit [DecidableEq n] in
private lemma frob_smul_eq (r : ℝ) (A : Matrix n n 𝕜) :
    @HSMul.hSMul ℝ (Matrix n n 𝕜) (Matrix n n 𝕜)
      (@instHSMul ℝ (Matrix n n 𝕜)
        ((Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)).toNormedSpace.toModule.toSMul))
      r A = r • A :=
  rfl

private noncomputable def toFrob (g : LieSubalgebra ℝ (Matrix n n 𝕜)) :
    @Submodule ℝ (Matrix n n 𝕜) _
      Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)).toNormedSpace.toModule :=
  @Submodule.mk ℝ (Matrix n n 𝕜) _
    Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)).toNormedSpace.toModule
    (@AddSubmonoid.mk (Matrix n n 𝕜)
      (@AddMonoid.toAddZeroClass _ Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid.toAddMonoid)
      (@AddSubsemigroup.mk (Matrix n n 𝕜)
        Matrix.frobeniusNormedAddCommGroup.toAddCommMonoid.toAdd
        (g : Set (Matrix n n 𝕜)) (fun ha hb ↦ g.add_mem ha hb))
      g.zero_mem)
    (fun c {x} hx ↦ by
      have hxs : @HSMul.hSMul ℝ (Matrix n n 𝕜) (Matrix n n 𝕜)
          (@instHSMul ℝ (Matrix n n 𝕜)
            ((Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)).toNormedSpace.toModule.toSMul))
          c x ∈ g := by rw [frob_smul_eq]; exact g.smul_mem c hx
      exact hxs)

private lemma hasOrthProj_toFrob (g : LieSubalgebra ℝ (Matrix n n 𝕜)) :
    @Submodule.HasOrthogonalProjection ℝ (Matrix n n 𝕜) _
      Matrix.frobeniusNormedAddCommGroup
      (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)) (toFrob g) := by
  have hcomp : let _ := Matrix.frobeniusNormedAddCommGroup (m := n) (n := n) (α := 𝕜)
      CompleteSpace ↥(toFrob g) := by
    have _ : NormedAddCommGroup (Matrix n n 𝕜) := Matrix.frobeniusNormedAddCommGroup
    have _ : NormedSpace ℝ (Matrix n n 𝕜) := Matrix.frobeniusNormedSpace
    have _ : CompleteSpace (Matrix n n 𝕜) := FiniteDimensional.completeSpace ℝ (Matrix n n 𝕜)
    exact (Submodule.isClosed_of_finiteDimensional g.toSubmodule).isComplete.completeSpace_coe
  exact @Submodule.HasOrthogonalProjection.ofCompleteSpace ℝ (Matrix n n 𝕜) _
    Matrix.frobeniusNormedAddCommGroup
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)) (toFrob g) hcomp

/-- Orthogonal projection `Π_g : M_n(𝕜) → g` onto a real matrix Lie subalgebra `g` with respect
to the real Frobenius inner product. -/
noncomputable def frobeniusProj (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (A : Matrix n n 𝕜) :
    Matrix n n 𝕜 :=
  @Submodule.starProjection ℝ (Matrix n n 𝕜) _ Matrix.frobeniusNormedAddCommGroup
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)) (toFrob g) (hasOrthProj_toFrob g) A

/-- `Matrix.frobeniusProj g A` always lies in `g`. -/
@[simp]
theorem frobeniusProj_mem (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (A : Matrix n n 𝕜) :
    frobeniusProj g A ∈ g :=
  @Submodule.starProjection_apply_mem ℝ (Matrix n n 𝕜) _ Matrix.frobeniusNormedAddCommGroup
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)) (toFrob g) (hasOrthProj_toFrob g) A

/-- `Matrix.frobeniusProj g A = A` if and only if `A ∈ g`. -/
@[simp]
theorem frobeniusProj_eq_self_iff (g : LieSubalgebra ℝ (Matrix n n 𝕜)) {A : Matrix n n 𝕜} :
    frobeniusProj g A = A ↔ A ∈ g :=
  @Submodule.starProjection_eq_self_iff ℝ (Matrix n n 𝕜) _ Matrix.frobeniusNormedAddCommGroup
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)) (toFrob g) (hasOrthProj_toFrob g) A

/-- Orthogonal projection of the zero matrix vanishes. -/
@[simp]
theorem frobeniusProj_zero (g : LieSubalgebra ℝ (Matrix n n 𝕜)) :
    frobeniusProj g (0 : Matrix n n 𝕜) = 0 :=
  (frobeniusProj_eq_self_iff g).mpr g.zero_mem

/-- `Matrix.frobeniusProj g` is idempotent. -/
@[simp]
theorem frobeniusProj_frobeniusProj (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (A : Matrix n n 𝕜) :
    frobeniusProj g (frobeniusProj g A) = frobeniusProj g A :=
  (frobeniusProj_eq_self_iff g).mpr (frobeniusProj_mem g A)

/-- Self-adjointness of `Matrix.frobeniusProj` under the real Frobenius inner product. -/
theorem frobeniusRealInner_frobeniusProj_left (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    (A B : Matrix n n 𝕜) :
    inner ℝ (frobeniusProj g A) B = inner ℝ A (frobeniusProj g B) :=
  @Submodule.inner_starProjection_left_eq_right ℝ (Matrix n n 𝕜) _
    Matrix.frobeniusNormedAddCommGroup
    (Matrix.frobeniusInnerProductSpace (𝕜 := ℝ) (E := 𝕜)) (toFrob g) (hasOrthProj_toFrob g) A B

/-- Orthogonality of the residual `frobeniusProj g μ - μ` against every `η ∈ g`. -/
theorem frobeniusRealInner_sub_frobeniusProj_eq_zero (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    {η : Matrix n n 𝕜} (hη : η ∈ g) (μ : Matrix n n 𝕜) :
    inner ℝ η (frobeniusProj g μ - μ) = 0 := by
  rw [inner_sub_right, ← frobeniusRealInner_frobeniusProj_left,
    (frobeniusProj_eq_self_iff g).mpr hη, sub_self]

/-- Uniqueness characterization of `Matrix.frobeniusProj g A`. -/
theorem frobeniusProj_eq_iff (g : LieSubalgebra ℝ (Matrix n n 𝕜)) {A y : Matrix n n 𝕜} :
    frobeniusProj g A = y ↔ y ∈ g ∧ ∀ η ∈ g, inner ℝ η (y - A) = 0 := by
  constructor
  · rintro rfl
    exact ⟨frobeniusProj_mem g A, fun η hη ↦ frobeniusRealInner_sub_frobeniusProj_eq_zero g hη A⟩
  · rintro ⟨hy, horth⟩
    have hz : frobeniusProj g A - y ∈ g := g.sub_mem (frobeniusProj_mem g A) hy
    have h0 : inner ℝ (frobeniusProj g A - y) (frobeniusProj g A - y) = 0 := by
      have h1 := frobeniusRealInner_sub_frobeniusProj_eq_zero g hz A
      have h2 := horth (frobeniusProj g A - y) hz
      have hdiff : inner ℝ (frobeniusProj g A - y) (frobeniusProj g A - A) -
          inner ℝ (frobeniusProj g A - y) (y - A) = 0 := by rw [h1, h2, sub_zero]
      rw [← inner_sub_right] at hdiff
      simpa only [sub_sub_sub_cancel_right] using hdiff
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

/-- Additivity of `Matrix.frobeniusProj`. -/
theorem frobeniusProj_add (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (A B : Matrix n n 𝕜) :
    frobeniusProj g (A + B) = frobeniusProj g A + frobeniusProj g B := by
  refine (frobeniusProj_eq_iff g).mpr
    ⟨g.add_mem (frobeniusProj_mem g A) (frobeniusProj_mem g B), fun η hη ↦ ?_⟩
  have heq : frobeniusProj g A + frobeniusProj g B - (A + B) =
      (frobeniusProj g A - A) + (frobeniusProj g B - B) := by abel
  rw [heq, inner_add_right, frobeniusRealInner_sub_frobeniusProj_eq_zero g hη A,
    frobeniusRealInner_sub_frobeniusProj_eq_zero g hη B, add_zero]

/-- Real scalar homogeneity of `Matrix.frobeniusProj`. -/
theorem frobeniusProj_smul (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (r : ℝ) (A : Matrix n n 𝕜) :
    frobeniusProj g (r • A) = r • frobeniusProj g A := by
  refine (frobeniusProj_eq_iff g).mpr ⟨g.smul_mem r (frobeniusProj_mem g A), fun η hη ↦ ?_⟩
  have heq : r • frobeniusProj g A - r • A = r • (frobeniusProj g A - A) := (smul_sub _ _ _).symm
  have hsmul : inner ℝ η (r • (frobeniusProj g A - A)) =
      r * inner ℝ η (frobeniusProj g A - A) := by
    rw [frobeniusRealInner_eq_trace, frobeniusRealInner_eq_trace, Matrix.mul_smul,
      Matrix.trace_smul]
    simp [RCLike.smul_re]
  rw [heq, hsmul, frobeniusRealInner_sub_frobeniusProj_eq_zero g hη A, mul_zero]

end FrobeniusCoadjoint

end Matrix

end

@[expose] public section

namespace Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section CoadjointProj

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- Projection-defined infinitesimal coadjoint operator `ad*_ξ(μ) = Π_g([ξᴴ, μ])` on a real Lie
subalgebra `g` of matrices with respect to the Frobenius inner product. -/
noncomputable def coadjointStarProj (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    (ξ μ : Matrix n n 𝕜) : Matrix n n 𝕜 :=
  frobeniusProj g ⁅ξᴴ, μ⁆

/-- Definitional unfolding of `Matrix.coadjointStarProj`. -/
theorem coadjointStarProj_def (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (ξ μ : Matrix n n 𝕜) :
    coadjointStarProj g ξ μ = frobeniusProj g ⁅ξᴴ, μ⁆ := rfl

/-- The projected coadjoint action always lands in `g`. -/
@[simp]
theorem coadjointStarProj_mem (g : LieSubalgebra ℝ (Matrix n n 𝕜)) (ξ μ : Matrix n n 𝕜) :
    coadjointStarProj g ξ μ ∈ g :=
  frobeniusProj_mem g ⁅ξᴴ, μ⁆

/-- For any `η ∈ g`, `⟪[ξ, η], μ⟫_ℝ = ⟪η, ad*_ξ(μ)⟫_ℝ`. -/
theorem frobeniusRealInner_lie_eq_coadjointStarProj (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    (ξ : Matrix n n 𝕜) {η : Matrix n n 𝕜} (hη : η ∈ g) (μ : Matrix n n 𝕜) :
    inner ℝ ⁅ξ, η⁆ μ = inner ℝ η (coadjointStarProj g ξ μ) := by
  rw [frobeniusRealInner_lie_left, coadjointStarProj_def, ← frobeniusRealInner_frobeniusProj_left,
    (frobeniusProj_eq_self_iff g).mpr hη]

end CoadjointProj

section ConjTransposeClosed

/-- Predicate asserting that a matrix subset/subalgebra is closed under conjugate transpose
(`X ∈ S → Xᴴ ∈ S`). -/
def IsConjTransposeClosed {n 𝕜 : Type*} [Star 𝕜] (S : Set (Matrix n n 𝕜)) : Prop :=
  ∀ ⦃X : Matrix n n 𝕜⦄, X ∈ S → Xᴴ ∈ S

/-- Definitional unfolding of `Matrix.IsConjTransposeClosed`. -/
theorem isConjTransposeClosed_def {n 𝕜 : Type*} [Star 𝕜] (S : Set (Matrix n n 𝕜)) :
    IsConjTransposeClosed S = (∀ ⦃X : Matrix n n 𝕜⦄, X ∈ S → Xᴴ ∈ S) := rfl

/-- Characterization of `Matrix.IsConjTransposeClosed`. -/
@[simp, grind =]
theorem isConjTransposeClosed_iff {n 𝕜 : Type*} [Star 𝕜] (S : Set (Matrix n n 𝕜)) :
    IsConjTransposeClosed S ↔ ∀ ⦃X : Matrix n n 𝕜⦄, X ∈ S → Xᴴ ∈ S := Iff.rfl

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- On any `†`-closed Lie subalgebra `g`, `[ξᴴ, μ] ∈ g` and `coadjointStarProj g ξ μ = [ξᴴ, μ]`.
-/
theorem coadjointStarProj_eq_lie_of_isConjTransposeClosed (g : LieSubalgebra ℝ (Matrix n n 𝕜))
    (hg : IsConjTransposeClosed (g : Set (Matrix n n 𝕜))) {ξ μ : Matrix n n 𝕜}
    (hξ : ξ ∈ g) (hμ : μ ∈ g) :
    ⁅ξᴴ, μ⁆ ∈ g ∧ coadjointStarProj g ξ μ = ⁅ξᴴ, μ⁆ := by
  have hmem : ⁅ξᴴ, μ⁆ ∈ g := g.lie_mem (hg hξ) hμ
  exact ⟨hmem, by rw [coadjointStarProj_def, (frobeniusProj_eq_self_iff g).mpr hmem]⟩

/-- `⊤ = gl(n, 𝕜)` is closed under conjugate transpose. -/
theorem isConjTransposeClosed_top :
    IsConjTransposeClosed ((⊤ : LieSubalgebra ℝ (Matrix n n 𝕜)) : Set (Matrix n n 𝕜)) :=
  fun _ _ ↦ trivial

/-- `sl(n, 𝕜)` is closed under conjugate transpose. -/
theorem isConjTransposeClosed_sl :
    IsConjTransposeClosed
      ((LieAlgebra.SpecialLinear.sl n 𝕜 : LieSubalgebra 𝕜 (Matrix n n 𝕜)) :
        Set (Matrix n n 𝕜)) := by
  intro X hX
  rw [SetLike.mem_coe] at hX ⊢
  change Xᴴ.trace = 0
  have htr : X.trace = 0 := hX
  rw [trace_conjTranspose, htr, star_zero]

/-- `u(n)` is closed under conjugate transpose. -/
theorem isConjTransposeClosed_u :
    IsConjTransposeClosed ((LieAlgebra.Unitary.u n : LieSubalgebra ℝ (Matrix n n ℂ)) :
      Set (Matrix n n ℂ)) := by
  intro X hX
  rw [SetLike.mem_coe, LieAlgebra.Unitary.mem_u] at hX ⊢
  rw [conjTranspose_conjTranspose, hX, neg_neg]

/-- `su(n)` is closed under conjugate transpose. -/
theorem isConjTransposeClosed_su :
    IsConjTransposeClosed ((LieAlgebra.Unitary.su n : LieSubalgebra ℝ (Matrix n n ℂ)) :
      Set (Matrix n n ℂ)) := by
  intro X hX
  rw [SetLike.mem_coe, LieAlgebra.Unitary.mem_su] at hX ⊢
  exact ⟨by rw [conjTranspose_conjTranspose, hX.1, neg_neg],
    by rw [trace_conjTranspose, hX.2, star_zero]⟩

/-- `so(n, ℝ)` is closed under conjugate transpose. -/
theorem isConjTransposeClosed_so :
    IsConjTransposeClosed ((LieAlgebra.Orthogonal.so n ℝ : LieSubalgebra ℝ (Matrix n n ℝ)) :
      Set (Matrix n n ℝ)) := by
  intro X hX
  rw [SetLike.mem_coe, LieAlgebra.Orthogonal.mem_so] at hX ⊢
  rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose, hX, neg_neg]

/-- `sp(l, ℝ)` is closed under conjugate transpose (`transpose`). -/
theorem isConjTransposeClosed_sp {l : Type*} [Fintype l] [DecidableEq l] :
    IsConjTransposeClosed
      ((LieAlgebra.Symplectic.sp l ℝ : LieSubalgebra ℝ (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :
        Set (Matrix (l ⊕ l) (l ⊕ l) ℝ)) :=
  fun _ hX ↦ LieAlgebra.Symplectic.conjTranspose_mem_sp hX

end ConjTransposeClosed

/-! ### Quadratic Matrix Lie Groups and Lie Algebras -/

section QuadraticGroups

variable {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]

/-- When `J` is invertible, any matrix `G` satisfying `Gᴴ * J * G = J` is a unit. -/
theorem isUnit_of_conjTranspose_mul_J_mul_eq {J G : Matrix n n 𝕜} (hJ : IsUnit J)
    (hG : Gᴴ * J * G = J) : IsUnit G := by
  have hJd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have hdet : star G.det * J.det * G.det = J.det := by
    rw [← det_conjTranspose, ← det_mul, ← det_mul, hG]
  have hmul : (star G.det * G.det) * J.det = 1 * J.det := by
    calc (star G.det * G.det) * J.det = star G.det * J.det * G.det := by ring
      _ = J.det := hdet
      _ = 1 * J.det := (one_mul J.det).symm
  have hunit : star G.det * G.det = 1 := hJd.mul_right_cancel hmul
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    ⟨⟨G.det, star G.det, by rw [mul_comm, hunit], hunit⟩, rfl⟩

/-- The quadratic matrix Lie group `G_J = {g ∈ GL_n(𝕜) | gᴴ * J * g = J}` associated to a
bilinear/Hermitian form matrix `J`. -/
def quadraticSubgroup (J : Matrix n n 𝕜) : Subgroup (GL n 𝕜) where
  carrier := {g : GL n 𝕜 | (g : Matrix n n 𝕜)ᴴ * J * (g : Matrix n n 𝕜) = J}
  mul_mem' {a b} ha hb := by
    change ((a * b : GL n 𝕜) : Matrix n n 𝕜)ᴴ * J * ((a * b : GL n 𝕜) : Matrix n n 𝕜) = J
    have ha' : (a : Matrix n n 𝕜)ᴴ * J * (a : Matrix n n 𝕜) = J := ha
    have hb' : (b : Matrix n n 𝕜)ᴴ * J * (b : Matrix n n 𝕜) = J := hb
    rw [Units.val_mul, conjTranspose_mul]
    calc ((b : Matrix n n 𝕜)ᴴ * (a : Matrix n n 𝕜)ᴴ) * J * ((a : Matrix n n 𝕜) * (b : Matrix n n 𝕜))
        = (b : Matrix n n 𝕜)ᴴ * ((a : Matrix n n 𝕜)ᴴ * J * (a : Matrix n n 𝕜)) *
            (b : Matrix n n 𝕜) := by simp only [Matrix.mul_assoc]
      _ = J := by rw [ha', hb']
  one_mem' := by simp
  inv_mem' {g} hg := by
    change ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ * J * ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜) = J
    have hg' : (g : Matrix n n 𝕜)ᴴ * J * (g : Matrix n n 𝕜) = J := hg
    have hmul : ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ * (g : Matrix n n 𝕜)ᴴ = 1 := by
      rw [← conjTranspose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, conjTranspose_one]
    calc ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ * J * ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)
        = ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ * ((g : Matrix n n 𝕜)ᴴ * J * (g : Matrix n n 𝕜)) *
            ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜) := by rw [hg']
      _ = (((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)ᴴ * (g : Matrix n n 𝕜)ᴴ) * J *
            ((g : Matrix n n 𝕜) * ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)) := by
          simp only [Matrix.mul_assoc]
      _ = J := by
          rw [hmul, Matrix.one_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]

/-- Definitional unfolding of `Matrix.quadraticSubgroup`. -/
theorem quadraticSubgroup_def (J : Matrix n n 𝕜) :
    (quadraticSubgroup J : Set (GL n 𝕜)) =
      {g : GL n 𝕜 | (g : Matrix n n 𝕜)ᴴ * J * (g : Matrix n n 𝕜) = J} := rfl

/-- Membership characterization for `Matrix.quadraticSubgroup J`. -/
@[simp, grind =]
theorem mem_quadraticSubgroup {J : Matrix n n 𝕜} {g : GL n 𝕜} :
    g ∈ quadraticSubgroup J ↔ (g : Matrix n n 𝕜)ᴴ * J * (g : Matrix n n 𝕜) = J := Iff.rfl

/-- For `J = 0`, `quadraticSubgroup 0` is all of `GL_n(𝕜)`. -/
@[simp]
theorem quadraticSubgroup_zero_eq_top : quadraticSubgroup (0 : Matrix n n 𝕜) = ⊤ := by
  ext g; simp

/-- For `J = 1`, `quadraticSubgroup 1` coincides with the unitary group `U(n, 𝕜)`. -/
theorem mem_quadraticSubgroup_one_iff_unitaryGroup {g : GL n 𝕜} :
    g ∈ quadraticSubgroup (1 : Matrix n n 𝕜) ↔ (g : Matrix n n 𝕜) ∈ unitaryGroup n 𝕜 := by
  rw [mem_quadraticSubgroup, Matrix.mul_one, mem_unitaryGroup_iff']
  rfl

/-- Over `ℝ` with `J = 1`, `quadraticSubgroup 1` coincides with the orthogonal group `O(n)`. -/
theorem mem_quadraticSubgroup_one_iff_orthogonalGroup {g : GL n ℝ} :
    g ∈ quadraticSubgroup (1 : Matrix n n ℝ) ↔ (g : Matrix n n ℝ) ∈ orthogonalGroup n ℝ := by
  rw [mem_quadraticSubgroup_one_iff_unitaryGroup, orthogonalGroup]

/-- Over `ℝ` with `J = Matrix.J l ℝ`, `quadraticSubgroup J` coincides with `Sp(2l, ℝ)`. -/
theorem mem_quadraticSubgroup_J_iff_symplecticGroup {l : Type*} [Fintype l] [DecidableEq l]
    {g : GL (l ⊕ l) ℝ} :
    g ∈ quadraticSubgroup (Matrix.J l ℝ) ↔
      (g : Matrix (l ⊕ l) (l ⊕ l) ℝ) ∈ Matrix.symplecticGroup l ℝ := by
  rw [mem_quadraticSubgroup, conjTranspose_eq_transpose_of_trivial]
  exact ⟨fun h ↦ by simpa [Matrix.transpose_transpose] using
      SymplecticGroup.transpose_mem (l := l) (R := ℝ) (SymplecticGroup.mem_iff.mpr h),
    fun h ↦ SymplecticGroup.mem_iff.mp (SymplecticGroup.transpose_mem (l := l) (R := ℝ) h)⟩

/-- The quadratic Lie subalgebra `g_J = {ξ : Matrix n n 𝕜 | J * ξ + ξᴴ * J = 0}` inside
`gl_n(𝕜)` (with real scalar multiplication so `ξᴴ` stays `ℝ`-linear even when `𝕜 = ℂ`). -/
def quadraticLieSubalgebra (J : Matrix n n 𝕜) : LieSubalgebra ℝ (Matrix n n 𝕜) where
  carrier := {ξ : Matrix n n 𝕜 | J * ξ + ξᴴ * J = 0}
  zero_mem' := by simp
  add_mem' {A B} hA hB := by
    change J * (A + B) + (A + B)ᴴ * J = 0
    have hA' : J * A + Aᴴ * J = 0 := hA
    have hB' : J * B + Bᴴ * J = 0 := hB
    rw [Matrix.mul_add, conjTranspose_add, Matrix.add_mul]
    calc J * A + J * B + (Aᴴ * J + Bᴴ * J) = (J * A + Aᴴ * J) + (J * B + Bᴴ * J) := by abel
      _ = 0 := by rw [hA', hB', add_zero]
  smul_mem' r {A} hA := by
    change J * (r • A) + (r • A)ᴴ * J = 0
    have hA' : J * A + Aᴴ * J = 0 := hA
    rw [Matrix.mul_smul, conjTranspose_real_smul, Matrix.smul_mul, ← smul_add, hA', smul_zero]
  lie_mem' {A B} hA hB := by
    change J * ⁅A, B⁆ + ⁅A, B⁆ᴴ * J = 0
    have hbr : ∀ X Y : Matrix n n 𝕜, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
    have hA' : J * A = -(Aᴴ * J) := eq_neg_of_add_eq_zero_left hA
    have hB' : J * B = -(Bᴴ * J) := eq_neg_of_add_eq_zero_left hB
    have hAB : J * (A * B) = Aᴴ * Bᴴ * J := calc
      J * (A * B) = (J * A) * B := (Matrix.mul_assoc J A B).symm
      _ = -(Aᴴ * (J * B)) := by rw [hA', Matrix.neg_mul, Matrix.mul_assoc]
      _ = Aᴴ * Bᴴ * J := by rw [hB', Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    have hBA : J * (B * A) = Bᴴ * Aᴴ * J := calc
      J * (B * A) = (J * B) * A := (Matrix.mul_assoc J B A).symm
      _ = -(Bᴴ * (J * A)) := by rw [hB', Matrix.neg_mul, Matrix.mul_assoc]
      _ = Bᴴ * Aᴴ * J := by rw [hA', Matrix.mul_neg, neg_neg, Matrix.mul_assoc]
    rw [hbr, conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, Matrix.mul_sub,
      Matrix.sub_mul, hAB, hBA]
    abel

/-- Definitional unfolding of `Matrix.quadraticLieSubalgebra`. -/
theorem quadraticLieSubalgebra_def (J : Matrix n n 𝕜) :
    (quadraticLieSubalgebra J : Set (Matrix n n 𝕜)) =
      {ξ : Matrix n n 𝕜 | J * ξ + ξᴴ * J = 0} := rfl

/-- Membership characterization for `Matrix.quadraticLieSubalgebra J`. -/
@[simp, grind =]
theorem mem_quadraticLieSubalgebra {J ξ : Matrix n n 𝕜} :
    ξ ∈ quadraticLieSubalgebra J ↔ J * ξ + ξᴴ * J = 0 := Iff.rfl

/-- For `J = 0`, `quadraticLieSubalgebra 0 = ⊤`. -/
@[simp]
theorem quadraticLieSubalgebra_zero_eq_top : quadraticLieSubalgebra (0 : Matrix n n 𝕜) = ⊤ := by
  ext ξ; simp

/-- Over `ℝ` with `J = 1`, `quadraticLieSubalgebra 1` coincides with `so(n, ℝ)`. -/
theorem mem_quadraticLieSubalgebra_one_iff_so {ξ : Matrix n n ℝ} :
    ξ ∈ quadraticLieSubalgebra (1 : Matrix n n ℝ) ↔ ξ ∈ LieAlgebra.Orthogonal.so n ℝ := by
  rw [mem_quadraticLieSubalgebra, Matrix.one_mul, Matrix.mul_one,
    conjTranspose_eq_transpose_of_trivial, LieAlgebra.Orthogonal.mem_so, add_eq_zero_iff_eq_neg']

/-- Over `ℂ` with `J = 1`, `quadraticLieSubalgebra 1` coincides with `u(n)`. -/
theorem mem_quadraticLieSubalgebra_one_iff_u {ξ : Matrix n n ℂ} :
    ξ ∈ quadraticLieSubalgebra (1 : Matrix n n ℂ) ↔ ξ ∈ LieAlgebra.Unitary.u n := by
  rw [mem_quadraticLieSubalgebra, Matrix.one_mul, Matrix.mul_one, LieAlgebra.Unitary.mem_u,
    add_eq_zero_iff_eq_neg']

/-- Over `ℝ` with `J = Matrix.J l ℝ`, `quadraticLieSubalgebra J` coincides with `sp(l, ℝ)`. -/
theorem mem_quadraticLieSubalgebra_J_iff_sp {l : Type*} [Fintype l] [DecidableEq l]
    {ξ : Matrix (l ⊕ l) (l ⊕ l) ℝ} :
    ξ ∈ quadraticLieSubalgebra (Matrix.J l ℝ) ↔ ξ ∈ LieAlgebra.Symplectic.sp l ℝ := by
  rw [mem_quadraticLieSubalgebra, conjTranspose_eq_transpose_of_trivial,
    LieAlgebra.Symplectic.mem_sp, add_eq_zero_iff_neg_eq, eq_comm]

/-- When `J` is invertible and `ξ ∈ g_J`, `ξ * J⁻¹ + J⁻¹ * ξᴴ = 0`. -/
theorem mul_inv_add_inv_conjTranspose_of_mem_quadraticLieSubalgebra {J ξ : Matrix n n 𝕜}
    (hJ : IsUnit J) (hξ : ξ ∈ quadraticLieSubalgebra J) :
    ξ * J⁻¹ + J⁻¹ * ξᴴ = 0 := by
  have hJd : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det _).mp hJ
  have h0 := mem_quadraticLieSubalgebra.mp hξ
  calc ξ * J⁻¹ + J⁻¹ * ξᴴ
      = (J⁻¹ * J) * ξ * J⁻¹ + J⁻¹ * ξᴴ * (J * J⁻¹) := by
        rw [nonsing_inv_mul _ hJd, Matrix.one_mul, mul_nonsing_inv _ hJd, Matrix.mul_one]
    _ = J⁻¹ * (J * ξ + ξᴴ * J) * J⁻¹ := by
        simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
    _ = 0 := by rw [h0, Matrix.mul_zero, Matrix.zero_mul]

/-- The adjoint action of `g ∈ G_J` preserves `g_J`: `g * ξ * g⁻¹ ∈ g_J`. -/
theorem mem_quadraticLieSubalgebra_ad_conj {J : Matrix n n 𝕜} {g : GL n 𝕜}
    (hg : g ∈ quadraticSubgroup J) {ξ : Matrix n n 𝕜} (hξ : ξ ∈ quadraticLieSubalgebra J) :
    (g : Matrix n n 𝕜) * ξ * ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜) ∈ quadraticLieSubalgebra J := by
  rw [mem_quadraticLieSubalgebra] at hξ ⊢
  set G : Matrix n n 𝕜 := (g : Matrix n n 𝕜)
  set Ginv : Matrix n n 𝕜 := ((g⁻¹ : GL n 𝕜) : Matrix n n 𝕜)
  have hGGinv : G * Ginv = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hGconj : Ginvᴴ * J = J * G := by
    calc Ginvᴴ * J = Ginvᴴ * (Gᴴ * J * G) := by rw [mem_quadraticSubgroup.mp hg]
      _ = (G * Ginv)ᴴ * (J * G) := by rw [conjTranspose_mul]; simp only [Matrix.mul_assoc]
      _ = J * G := by rw [hGGinv, conjTranspose_one, Matrix.one_mul]
  have hJinv : J * Ginv = Gᴴ * J := by
    calc J * Ginv = (Gᴴ * J * G) * Ginv := by rw [mem_quadraticSubgroup.mp hg]
      _ = (Gᴴ * J) * (G * Ginv) := by simp only [Matrix.mul_assoc]
      _ = Gᴴ * J := by rw [hGGinv, Matrix.mul_one]
  rw [conjTranspose_mul, conjTranspose_mul]
  calc J * (G * ξ * Ginv) + Ginvᴴ * (ξᴴ * Gᴴ) * J
      = (J * G) * ξ * Ginv + Ginvᴴ * ξᴴ * (Gᴴ * J) := by simp only [Matrix.mul_assoc]
    _ = (Ginvᴴ * J) * ξ * Ginv + Ginvᴴ * ξᴴ * (J * Ginv) := by rw [hGconj, hJinv]
    _ = Ginvᴴ * (J * ξ + ξᴴ * J) * Ginv := by noncomm_ring
    _ = 0 := by rw [hξ, Matrix.mul_zero, Matrix.zero_mul]

/-- Sharpness witness: the quadratic Lie subalgebra `g_J` for `J = diag(1, 4, 1)` is isomorphic to
the simple compact Lie algebra `so(3)` (hence reductive), yet is NOT closed under transpose and
satisfies `⁅ξᴴ, μ⁆ ∉ g_J`. -/
theorem exists_not_isConjTransposeClosed_quadraticLieSubalgebra :
    ∃ (J ξ μ : Matrix (Fin 3) (Fin 3) ℝ),
      ¬ IsConjTransposeClosed ((quadraticLieSubalgebra J : LieSubalgebra ℝ _) :
          Set (Matrix (Fin 3) (Fin 3) ℝ)) ∧
        ξ ∈ quadraticLieSubalgebra J ∧ μ ∈ quadraticLieSubalgebra J ∧
        ⁅ξᴴ, μ⁆ ∉ quadraticLieSubalgebra J := by
  let J : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i = j then (if i.val = 1 then 4 else 1) else 0
  let ξ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.val = 0 ∧ j.val = 1 then 4 else if i.val = 1 ∧ j.val = 0 then -1 else 0
  let μ : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦ if i.val = 1 ∧ j.val = 2 then 1 else if i.val = 2 ∧ j.val = 1 then -4 else 0
  have hξ : ξ ∈ quadraticLieSubalgebra J := by
    rw [mem_quadraticLieSubalgebra]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Function.swap, J, ξ]
  have hμ : μ ∈ quadraticLieSubalgebra J := by
    rw [mem_quadraticLieSubalgebra]; ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_three, Function.swap, J, μ]
  have hnot_lie : ⁅ξᴴ, μ⁆ ∉ quadraticLieSubalgebra J := by
    rw [mem_quadraticLieSubalgebra]
    intro h0
    have h02 := congrFun (congrFun h0 0) 2
    have hbr : ∀ X Y : Matrix (Fin 3) (Fin 3) ℝ, ⁅X, Y⁆ = X * Y - Y * X := fun _ _ ↦ rfl
    simp only [Matrix.add_apply, hbr, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_three, J, ξ, μ] at h02
    norm_num at h02
  have hnot_ct : ¬ IsConjTransposeClosed
      ((quadraticLieSubalgebra J : LieSubalgebra ℝ _) : Set (Matrix (Fin 3) (Fin 3) ℝ)) := by
    intro hct
    have h1 := hct hξ
    rw [SetLike.mem_coe, mem_quadraticLieSubalgebra] at h1
    have h01 := congrFun (congrFun h1 0) 1
    simp only [Matrix.add_apply, Matrix.mul_apply, conjTranspose_conjTranspose,
      conjTranspose_apply, Fin.sum_univ_three, J, ξ] at h01
    norm_num at h01
  exact ⟨J, ξ, μ, hnot_ct, hξ, hμ, hnot_lie⟩

end QuadraticGroups

end Matrix

end
