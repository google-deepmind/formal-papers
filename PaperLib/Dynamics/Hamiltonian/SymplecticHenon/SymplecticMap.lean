module

public import PaperLib.Algebra.OptimalFactorizationsSymplectic.SymplecticStiefel
public import PaperLib.Dynamics.Hamiltonian.CanonicalTransform
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.Basic

import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Geometry.Symplectic.Standard.Compatible
import TauCeti.Geometry.Symplectic.SymplecticTransport
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Canonical Euclidean Phase Space, Jacobians, and Symplectic Maps

Canonical Euclidean phase-space calculus on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`, the Poisson matrix
`poissonMatrix n = Metaplectic.stdSymplecticMatrix (Fin n) = -Matrix.J (Fin n) ℝ`, isometric block
coordinates `phasePair`/`phaseQ`/`phaseP`, Euclidean Jacobian matrices `euclidJacobian`, symplectic
immersions and symplectomorphisms (`IsSymplecticMapOn`, `IsSymplecticMap`) bridged to
`Dynamics.IsCanonicalMapOn`/`Dynamics.IsCanonicalMap`, and the canonical `TauCeti.SymplecticForm`
instance on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`.

## Main declarations

- `Dynamics.poissonMatrix`, `Dynamics.phasePair`, `Dynamics.phaseQ`, `Dynamics.phaseP`,
  `Dynamics.phaseSplitLIE`: canonical Poisson matrix `-Matrix.J (Fin n) ℝ =
  Matrix.fromBlocks 0 1 (-1) 0` and isometric block coordinates identifying
  `WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` with
  `EuclideanSpace ℝ (Fin n ⊕ Fin n)`.
- `Dynamics.euclidJacobian`, `Dynamics.isSymm_euclidJacobian_gradient`: Euclidean Jacobian matrices
  and symmetry of Euclidean Hessians of `C²` potentials.
- `Dynamics.IsSymplecticMapOn`, `Dynamics.IsSymplecticMap`, `Dynamics.canonicalSymplecticForm`,
  `Dynamics.hamiltonianVectorField_canonicalSymplecticForm`,
  `Dynamics.isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv`,
  `Dynamics.isSymplecticMapOn_iff_isCanonicalMapOn`,
  `Dynamics.isSymplecticMap_iff_isCanonicalMap`: symplectic maps between Euclidean phase spaces,
  bridges to `Dynamics.IsCanonicalMapOn`/`Dynamics.IsCanonicalMap`, and the canonical
  `TauCeti.SymplecticForm` on `EuclideanSpace ℝ (Fin n ⊕ Fin n)`.

## References

* Yongsheng Chen, Wei Guo, Qi Tang, Xinghui Zhong, *Reduced-order modeling of Hamiltonian
  dynamics based on symplectic neural networks*, arXiv:2508.11911 (2025) (source licensed under
  CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Function InnerProductSpace Matrix Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Canonical Poisson matrix -/

section PoissonMatrix

/-- The canonical `(Fin n ⊕ Fin n) × (Fin n ⊕ Fin n)` real Poisson matrix
`poissonMatrix n = -Matrix.J (Fin n) ℝ = Matrix.fromBlocks 0 1 (-1) 0`. -/
def poissonMatrix (n : ℕ) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
  -Matrix.J (Fin n) ℝ

theorem poissonMatrix_def (n : ℕ) : poissonMatrix n = -Matrix.J (Fin n) ℝ := by rfl

theorem poissonMatrix_eq_stdSymplecticMatrix (n : ℕ) :
    poissonMatrix n = Metaplectic.stdSymplecticMatrix (Fin n) :=
  (Metaplectic.stdSymplecticMatrix_def (Fin n)).symm

/-- Block-matrix expansion `poissonMatrix n = Matrix.fromBlocks 0 1 (-1) 0`. -/
theorem poissonMatrix_eq_fromBlocks (n : ℕ) : poissonMatrix n = Matrix.fromBlocks 0 1 (-1) 0 := by
  simp [poissonMatrix_def, Matrix.J, Matrix.fromBlocks_neg]

@[simp, grind =]
theorem poissonMatrix_transpose (n : ℕ) : (poissonMatrix n)ᵀ = -poissonMatrix n := by
  rw [poissonMatrix_def, Matrix.transpose_neg, Matrix.J_transpose, neg_neg]

@[simp, grind =]
theorem poissonMatrix_mul_self (n : ℕ) : poissonMatrix n * poissonMatrix n = -1 := by
  rw [poissonMatrix_def, neg_mul_neg, Matrix.J_squared]

theorem poissonMatrix_mul_transpose (n : ℕ) : poissonMatrix n * (poissonMatrix n)ᵀ = 1 := by
  rw [poissonMatrix_transpose, Matrix.mul_neg, poissonMatrix_mul_self, neg_neg]

theorem transpose_mul_poissonMatrix (n : ℕ) : (poissonMatrix n)ᵀ * poissonMatrix n = 1 := by
  rw [poissonMatrix_transpose, Matrix.neg_mul, poissonMatrix_mul_self, neg_neg]

@[simp] theorem det_poissonMatrix (n : ℕ) : (poissonMatrix n).det = 1 := by
  have hcard : Fintype.card (Fin n ⊕ Fin n) = 2 * n := by simp [two_mul]
  rw [poissonMatrix_def, Matrix.det_neg, hcard, pow_mul, neg_one_sq, one_pow, one_mul, Matrix.det_J]

@[simp] theorem isUnit_poissonMatrix (n : ℕ) : IsUnit (poissonMatrix n) :=
  ⟨⟨poissonMatrix n, -poissonMatrix n,
    by rw [Matrix.mul_neg, poissonMatrix_mul_self, neg_neg],
    by rw [Matrix.neg_mul, poissonMatrix_mul_self, neg_neg]⟩, rfl⟩

/-- Characterization of `Matrix.symplecticGroup (Fin n) ℝ` via `poissonMatrix n`. -/
theorem mem_symplecticGroup_iff_poissonMatrix {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    S ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ Sᵀ * poissonMatrix n * S = poissonMatrix n :=
  SymplecticGroup.mem_iff_transpose_mul_neg_J_mul

/-- Dual characterization of `Matrix.symplecticGroup (Fin n) ℝ` via `poissonMatrix n`. -/
theorem mem_symplecticGroup_iff_mul_poissonMatrix_mul_transpose {n : ℕ}
    {S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} :
    S ∈ Matrix.symplecticGroup (Fin n) ℝ ↔ S * poissonMatrix n * Sᵀ = poissonMatrix n :=
  SymplecticGroup.mem_iff_mul_neg_J_mul_transpose

/-- Characterization of `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ` via `poissonMatrix`. -/
theorem mem_symplecticStiefelSet_iff_poissonMatrix {k n : ℕ}
    {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ} :
    U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ ↔
      Uᵀ * poissonMatrix n * U = poissonMatrix k :=
  Matrix.transpose_mul_neg_J_mul_eq_neg_J_iff_mem_symplecticStiefelSet.symm

end PoissonMatrix

/-! ### Phase-space block coordinates -/

section PhaseCoordinates

variable {n : ℕ}

/-- Assemble position `q` and momentum `p` in `EuclideanSpace ℝ (Fin n)` into a phase-space vector
`(q, p)` in `EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
def phasePair (q p : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  WithLp.toLp 2 (Sum.elim q.ofLp p.ofLp)

theorem phasePair_def (q p : EuclideanSpace ℝ (Fin n)) :
    phasePair q p = WithLp.toLp 2 (Sum.elim q.ofLp p.ofLp) := by rfl

private lemma norm_sq_inl_add_inr (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖(WithLp.toLp 2 (z.ofLp ∘ Sum.inl) : EuclideanSpace ℝ (Fin n))‖ ^ 2 +
      ‖(WithLp.toLp 2 (z.ofLp ∘ Sum.inr) : EuclideanSpace ℝ (Fin n))‖ ^ 2 = ‖z‖ ^ 2 := by
  simp only [PiLp.norm_sq_eq_of_L2, Fintype.sum_sum_type, Function.comp_apply]

/-- Continuous linear projection onto the first (`q`) block of
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def phaseQ : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Sum.inl)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1 fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_sq_inl_add_inr z]
      exact le_add_of_nonneg_right (sq_nonneg _)

/-- Continuous linear projection onto the second (`p`) block of
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def phaseP : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun z ↦ WithLp.toLp 2 (z.ofLp ∘ Sum.inr)
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1 fun z ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← norm_sq_inl_add_inr z]
      exact le_add_of_nonneg_left (sq_nonneg _)

theorem phaseQ_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseQ z = WithLp.toLp 2 (z.ofLp ∘ Sum.inl) := by rfl

theorem phaseP_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phaseP z = WithLp.toLp 2 (z.ofLp ∘ Sum.inr) := by rfl

@[simp, grind =] theorem phaseQ_phasePair (q p : EuclideanSpace ℝ (Fin n)) :
    phaseQ (phasePair q p) = q := by ext i; rfl

@[simp, grind =] theorem phaseP_phasePair (q p : EuclideanSpace ℝ (Fin n)) :
    phaseP (phasePair q p) = p := by ext i; rfl

@[simp, grind =] theorem phasePair_phaseQ_phaseP (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    phasePair (phaseQ z) (phaseP z) = z := by ext (i | i) <;> rfl

@[simp, grind =] theorem phasePair_zero_zero : phasePair (0 : EuclideanSpace ℝ (Fin n)) 0 = 0 := by
  ext (i | i) <;> rfl

@[grind =] theorem phaseQ_zero : phaseQ (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 0 :=
  map_zero phaseQ

@[grind =] theorem phaseP_zero : phaseP (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n)) = 0 :=
  map_zero phaseP

@[simp, grind =] theorem phasePair_add (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    phasePair q₁ p₁ + phasePair q₂ p₂ = phasePair (q₁ + q₂) (p₁ + p₂) := by ext (i | i) <;> rfl

@[simp, grind =] theorem phasePair_sub (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    phasePair q₁ p₁ - phasePair q₂ p₂ = phasePair (q₁ - q₂) (p₁ - p₂) := by ext (i | i) <;> rfl

@[simp, grind =] theorem phasePair_neg (q p : EuclideanSpace ℝ (Fin n)) :
    -phasePair q p = phasePair (-q) (-p) := by ext (i | i) <;> rfl

@[simp, grind =] theorem phasePair_smul (c : ℝ) (q p : EuclideanSpace ℝ (Fin n)) :
    c • phasePair q p = phasePair (c • q) (c • p) := by ext (i | i) <;> rfl

@[simp, grind =] theorem phasePair_inj {q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)} :
    phasePair q₁ p₁ = phasePair q₂ p₂ ↔ q₁ = q₂ ∧ p₁ = p₂ :=
  ⟨fun h ↦ ⟨by simpa using congrArg phaseQ h, by simpa using congrArg phaseP h⟩,
    fun ⟨hq, hp⟩ ↦ by rw [hq, hp]⟩

@[simp, grind =] theorem inner_phasePair (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    ⟪phasePair q₁ p₁, phasePair q₂ p₂⟫_ℝ = ⟪q₁, q₂⟫_ℝ + ⟪p₁, p₂⟫_ℝ := by
  simp [phasePair, PiLp.inner_apply, Fintype.sum_sum_type]

theorem inner_eq_phaseQ_add_phaseP (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪u, v⟫_ℝ = ⟪phaseQ u, phaseQ v⟫_ℝ + ⟪phaseP u, phaseP v⟫_ℝ := by
  conv_lhs => rw [← phasePair_phaseQ_phaseP u, ← phasePair_phaseQ_phaseP v]
  exact inner_phasePair _ _ _ _

theorem norm_sq_phasePair (q p : EuclideanSpace ℝ (Fin n)) :
    ‖phasePair q p‖ ^ 2 = ‖q‖ ^ 2 + ‖p‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, inner_phasePair]

theorem norm_sq_eq_phaseQ_add_phaseP (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖z‖ ^ 2 = ‖phaseQ z‖ ^ 2 + ‖phaseP z‖ ^ 2 := by
  conv_lhs => rw [← phasePair_phaseQ_phaseP z]; exact norm_sq_phasePair _ _

theorem norm_phaseQ_le (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ‖phaseQ z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_phaseQ_add_phaseP]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_phaseP_le (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : ‖phaseP z‖ ≤ ‖z‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_eq_phaseQ_add_phaseP]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_phasePair_le (q p : EuclideanSpace ℝ (Fin n)) : ‖phasePair q p‖ ≤ ‖q‖ + ‖p‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), norm_sq_phasePair]
  nlinarith [norm_nonneg q, norm_nonneg p]

@[simp] theorem norm_phasePair_zero_left (p : EuclideanSpace ℝ (Fin n)) :
    ‖phasePair 0 p‖ = ‖p‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_phasePair, norm_zero]; ring

@[simp] theorem norm_phasePair_zero_right (q : EuclideanSpace ℝ (Fin n)) :
    ‖phasePair q 0‖ = ‖q‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_phasePair, norm_zero]; ring

/-- Canonical linear isometry equivalence identifying
`WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))` with
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`. -/
noncomputable def phaseSplitLIE (n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin n ⊕ Fin n) where
  toFun w := phasePair w.ofLp.1 w.ofLp.2
  invFun z := WithLp.toLp 2 (phaseQ z, phaseP z)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp
  left_inv _ := WithLp.ofLp_injective 2 (Prod.ext (phaseQ_phasePair _ _) (phaseP_phasePair _ _))
  right_inv := phasePair_phaseQ_phaseP
  norm_map' w := by
    change ‖phasePair w.ofLp.1 w.ofLp.2‖ = ‖w‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_phasePair,
      WithLp.prod_norm_sq_eq_of_L2]; rfl

@[simp, grind =] theorem phaseSplitLIE_apply
    (w : WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) :
    phaseSplitLIE n w = phasePair w.ofLp.1 w.ofLp.2 := by rfl

@[simp, grind =] theorem phaseSplitLIE_symm_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (phaseSplitLIE n).symm z = WithLp.toLp 2 (phaseQ z, phaseP z) := by rfl

/-- Continuous linear inclusion `q ↦ phasePair q 0` of position into phase space. -/
noncomputable def phaseInl : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun q ↦ phasePair q 0, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp } 1 fun _ ↦ by simp

/-- Continuous linear inclusion `p ↦ phasePair 0 p` of momentum into phase space. -/
noncomputable def phaseInr : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n ⊕ Fin n) :=
  LinearMap.mkContinuous
    { toFun := fun p ↦ phasePair 0 p, map_add' := fun _ _ ↦ by simp,
      map_smul' := fun _ _ ↦ by simp } 1 fun _ ↦ by simp

@[simp, grind =] theorem phaseInl_apply (q : EuclideanSpace ℝ (Fin n)) :
    phaseInl q = phasePair q 0 := by rfl

@[simp, grind =] theorem phaseInr_apply (p : EuclideanSpace ℝ (Fin n)) :
    phaseInr p = phasePair 0 p := by rfl

/-- Assembling `phasePair (f x) (g x)` preserves `C^m` smoothness. -/
theorem contDiff_phasePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun x ↦ phasePair (f x) (g x)) := by
  have heq : (fun x ↦ phasePair (f x) (g x)) = fun x ↦ phaseInl (f x) + phaseInr (g x) := by
    ext x; simp
  rw [heq]; exact (phaseInl.contDiff.comp hf).add (phaseInr.contDiff.comp hg)

/-- Fréchet derivative rule for `x ↦ phasePair (f x) (g x)`. -/
theorem hasFDerivAt_phasePair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → EuclideanSpace ℝ (Fin n)} {f' g' : E →L[ℝ] EuclideanSpace ℝ (Fin n)} {x : E}
    (hf : HasFDerivAt f f' x) (hg : HasFDerivAt g g' x) :
    HasFDerivAt (fun y ↦ phasePair (f y) (g y)) (phaseInl.comp f' + phaseInr.comp g') x := by
  have heq : (fun y ↦ phasePair (f y) (g y)) = fun y ↦ phaseInl (f y) + phaseInr (g y) := by
    ext y; simp
  rw [heq]; exact (phaseInl.hasFDerivAt.comp x hf).add (phaseInr.hasFDerivAt.comp x hg)

/-- Block matrix action on `phasePair q p`. -/
theorem toEuclideanLin_fromBlocks_phasePair {m : ℕ} (A B C D : Matrix (Fin m) (Fin n) ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (Matrix.fromBlocks A B C D) (phasePair q p) =
      phasePair (Matrix.toEuclideanLin A q + Matrix.toEuclideanLin B p)
        (Matrix.toEuclideanLin C q + Matrix.toEuclideanLin D p) := by
  ext (i | i) <;> simp [phasePair, Matrix.toLpLin_apply, Matrix.fromBlocks_mulVec]

@[simp, grind =] theorem toEuclideanLin_poissonMatrix_phasePair (q p : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (poissonMatrix n) (phasePair q p) = phasePair p (-q) := by
  rw [poissonMatrix_eq_fromBlocks, toEuclideanLin_fromBlocks_phasePair]; simp

theorem toEuclideanLin_poissonMatrix_apply (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Matrix.toEuclideanLin (poissonMatrix n) z = phasePair (phaseP z) (-phaseQ z) := by
  conv_lhs => rw [← phasePair_phaseQ_phaseP z]; exact toEuclideanLin_poissonMatrix_phasePair _ _

@[simp] theorem norm_toEuclideanLin_poissonMatrix (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ‖Matrix.toEuclideanLin (poissonMatrix n) z‖ = ‖z‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), toEuclideanLin_poissonMatrix_apply,
    norm_sq_phasePair, norm_neg, norm_sq_eq_phaseQ_add_phaseP, add_comm]

private lemma inner_toEuclideanLin_poissonMatrix_map (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪Matrix.toEuclideanLin (poissonMatrix n) u, Matrix.toEuclideanLin (poissonMatrix n) v⟫_ℝ =
      ⟪u, v⟫_ℝ := by
  rw [toEuclideanLin_poissonMatrix_apply u, toEuclideanLin_poissonMatrix_apply v, inner_phasePair,
    inner_neg_left, inner_neg_right, neg_neg, inner_eq_phaseQ_add_phaseP, add_comm]

@[simp, grind =]
theorem inner_toEuclideanLin_poissonMatrix_self (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪z, Matrix.toEuclideanLin (poissonMatrix n) z⟫_ℝ = 0 := by
  conv_lhs => rw [← phasePair_phaseQ_phaseP z]
  rw [toEuclideanLin_poissonMatrix_phasePair, inner_phasePair, inner_neg_right, real_inner_comm]
  exact add_neg_cancel _

/-- Coordinate expansion of the symplectic pairing `⟪u, J_{2n} v⟫ = ⟪q₁, p₂⟫ - ⟪p₁, q₂⟫`. -/
theorem inner_toEuclideanLin_poissonMatrix (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    ⟪u, Matrix.toEuclideanLin (poissonMatrix n) v⟫_ℝ =
      ⟪phaseQ u, phaseP v⟫_ℝ - ⟪phaseP u, phaseQ v⟫_ℝ := by
  conv_lhs => rw [← phasePair_phaseQ_phaseP u, ← phasePair_phaseQ_phaseP v]
  rw [toEuclideanLin_poissonMatrix_phasePair, inner_phasePair, inner_neg_right, sub_eq_add_neg]

end PhaseCoordinates

/-! ### Euclidean Jacobian matrices -/

section EuclidJacobian

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι]

/-- The Euclidean Jacobian matrix of `Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ` at `z`,
representing `(fderiv ℝ Φ z).toLinearMap` in the standard orthonormal bases. -/
noncomputable def euclidJacobian (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) : Matrix κ ι ℝ :=
  Matrix.toEuclideanLin.symm (fderiv ℝ Φ z).toLinearMap

theorem euclidJacobian_def (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) :
    euclidJacobian Φ z = Matrix.toEuclideanLin.symm (fderiv ℝ Φ z).toLinearMap := by rfl

@[simp, grind =]
theorem toEuclideanLin_euclidJacobian (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (euclidJacobian Φ z) = (fderiv ℝ Φ z).toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

theorem toEuclideanLin_euclidJacobian_apply
    (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ) (z v : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin (euclidJacobian Φ z) v = fderiv ℝ Φ z v := by
  rw [toEuclideanLin_euclidJacobian]; rfl

theorem euclidJacobian_apply (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (z : EuclideanSpace ℝ ι) (i : κ) (j : ι) :
    euclidJacobian Φ z i j = (fderiv ℝ Φ z (EuclideanSpace.single j 1)).ofLp i := by
  have h := congrArg (fun u : EuclideanSpace ℝ κ ↦ u.ofLp i)
    (toEuclideanLin_euclidJacobian_apply Φ z (EuclideanSpace.single j 1))
  rw [Matrix.toLpLin_apply] at h
  simpa [EuclideanSpace.single, PiLp.toLp_single, mulVec_single] using h

@[simp, grind =] theorem euclidJacobian_id (z : EuclideanSpace ℝ ι) :
    euclidJacobian (id : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) z = 1 :=
  Matrix.toEuclideanLin.injective (by simp)

@[simp] theorem euclidJacobian_fun_id (z : EuclideanSpace ℝ ι) :
    euclidJacobian (fun x : EuclideanSpace ℝ ι ↦ x) z = 1 := euclidJacobian_id z

@[simp] theorem euclidJacobian_const (c : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ ι) :
    euclidJacobian (fun _ ↦ c) z = 0 :=
  Matrix.toEuclideanLin.injective (by simp)

@[simp]
theorem euclidJacobian_add_const [Finite κ] (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (c : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ ι) :
    euclidJacobian (fun x ↦ Φ x + c) z = euclidJacobian Φ z := by
  have _ := Fintype.ofFinite κ; rw [euclidJacobian_def, euclidJacobian_def, fderiv_add_const]

@[simp]
theorem euclidJacobian_sub_const [Finite κ] (Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ)
    (c : EuclideanSpace ℝ κ) (z : EuclideanSpace ℝ ι) :
    euclidJacobian (fun x ↦ Φ x - c) z = euclidJacobian Φ z := by
  have _ := Fintype.ofFinite κ; rw [euclidJacobian_def, euclidJacobian_def, fderiv_sub_const]

/-- Chain rule for `euclidJacobian` at points of differentiability. -/
theorem euclidJacobian_comp [Fintype κ] [DecidableEq κ] [Finite μ]
    {Ψ : EuclideanSpace ℝ κ → EuclideanSpace ℝ μ}
    {Φ : EuclideanSpace ℝ ι → EuclideanSpace ℝ κ} {z : EuclideanSpace ℝ ι}
    (hΨ : DifferentiableAt ℝ Ψ (Φ z)) (hΦ : DifferentiableAt ℝ Φ z) :
    euclidJacobian (Ψ ∘ Φ) z = euclidJacobian Ψ (Φ z) * euclidJacobian Φ z := by
  have _ := Fintype.ofFinite μ
  rw [euclidJacobian_def, fderiv_comp z hΨ hΦ, ContinuousLinearMap.toLinearMap_comp,
    Matrix.toLpLin_symm_comp 2 2 2]; rfl

@[simp, grind =]
theorem euclidJacobian_toEuclideanLin [Finite κ] (A : Matrix κ ι ℝ) (z : EuclideanSpace ℝ ι) :
    euclidJacobian (fun x ↦ Matrix.toEuclideanLin A x) z = A := by
  have _ := Fintype.ofFinite κ
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ κ :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have hL : (fun x ↦ Matrix.toEuclideanLin A x) = L := rfl
  rw [euclidJacobian_def, hL, L.fderiv]; exact Matrix.toEuclideanLin.symm_apply_apply A

end EuclidJacobian

section BlockEuclidJacobian

private lemma fderiv_comp_phaseQ_phaseP {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (phaseQ z, phaseP z)) :
    fderiv ℝ (fun w ↦ F (phaseQ w) (phaseP w)) z =
      (fderiv ℝ (fun q ↦ F q (phaseP z)) (phaseQ z)).comp phaseQ +
        (fderiv ℝ (fun p ↦ F (phaseQ z) p) (phaseP z)).comp phaseP := by
  set L := fderiv ℝ (Function.uncurry F) (phaseQ z, phaseP z)
  have hL : HasFDerivAt (Function.uncurry F) L (phaseQ z, phaseP z) := hF.hasFDerivAt
  have hidq : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) ↦ q)
      (ContinuousLinearMap.id ℝ _) (phaseQ z) := hasFDerivAt_id (phaseQ z)
  have hidp : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin n) ↦ p)
      (ContinuousLinearMap.id ℝ _) (phaseP z) := hasFDerivAt_id (phaseP z)
  have hq := (hL.comp (phaseQ z) (hidq.prodMk (hasFDerivAt_const (phaseP z) (phaseQ z)))).fderiv
  have hp := (hL.comp (phaseP z) ((hasFDerivAt_const (phaseQ z) (phaseP z)).prodMk hidp)).fderiv
  have hw := (hL.comp z (phaseQ.hasFDerivAt.prodMk phaseP.hasFDerivAt)).fderiv
  change fderiv ℝ (Function.uncurry F ∘ fun w ↦ (phaseQ w, phaseP w)) z =
    (fderiv ℝ (Function.uncurry F ∘ fun q ↦ (q, phaseP z)) (phaseQ z)).comp phaseQ +
      (fderiv ℝ (Function.uncurry F ∘ fun p ↦ (phaseQ z, p)) (phaseP z)).comp phaseP
  rw [hw, hq, hp]
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hv : (phaseQ v, phaseP v) = (phaseQ v, 0) + (0, phaseP v) := by simp
  change L (phaseQ v, phaseP v) = L (phaseQ v, 0) + L (0, phaseP v); rw [hv, map_add]

/-- Block formula for the Euclidean Jacobian of
`w ↦ phasePair (F (phaseQ w) (phaseP w)) (G (phaseQ w) (phaseP w))`. -/
theorem euclidJacobian_phasePair {n : ℕ}
    {F G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hF : DifferentiableAt ℝ (Function.uncurry F) (phaseQ z, phaseP z))
    (hG : DifferentiableAt ℝ (Function.uncurry G) (phaseQ z, phaseP z)) :
    euclidJacobian (fun w ↦ phasePair (F (phaseQ w) (phaseP w)) (G (phaseQ w) (phaseP w))) z =
      Matrix.fromBlocks
        (euclidJacobian (fun q ↦ F q (phaseP z)) (phaseQ z))
        (euclidJacobian (fun p ↦ F (phaseQ z) p) (phaseP z))
        (euclidJacobian (fun q ↦ G q (phaseP z)) (phaseQ z))
        (euclidJacobian (fun p ↦ G (phaseQ z) p) (phaseP z)) := by
  have hdF : DifferentiableAt ℝ (fun w ↦ F (phaseQ w) (phaseP w)) z :=
    hF.comp (f := fun w ↦ (phaseQ w, phaseP w)) z
      (phaseQ.differentiableAt.prodMk phaseP.differentiableAt)
  have hdG : DifferentiableAt ℝ (fun w ↦ G (phaseQ w) (phaseP w)) z :=
    hG.comp (f := fun w ↦ (phaseQ w, phaseP w)) z
      (phaseQ.differentiableAt.prodMk phaseP.differentiableAt)
  have hpair := (hasFDerivAt_phasePair hdF.hasFDerivAt hdG.hasFDerivAt).fderiv
  apply Matrix.toEuclideanLin.injective
  ext v
  conv_lhs => rw [← phasePair_phaseQ_phaseP v]
  conv_rhs => rw [← phasePair_phaseQ_phaseP v]
  rw [toEuclideanLin_euclidJacobian_apply, hpair, toEuclideanLin_fromBlocks_phasePair]
  simp [fderiv_comp_phaseQ_phaseP hF, fderiv_comp_phaseQ_phaseP hG]

end BlockEuclidJacobian

/-! ### Symplectic maps and canonical `TauCeti.SymplecticForm` -/

section SymplecticMaps

variable {k m n : ℕ}

/-- A map `Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)` is symplectic
on `U` if at every `z ∈ U` it is differentiable and its Euclidean Jacobian satisfies
`(euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k`. -/
def IsSymplecticMapOn (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (U : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))) : Prop :=
  ∀ z ∈ U, DifferentiableAt ℝ Φ z ∧
    (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k

/-- A map `Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)` is globally
symplectic if at every `z` it is differentiable and its Euclidean Jacobian satisfies
`(euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k`. -/
def IsSymplecticMap
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) : Prop :=
  ∀ z, DifferentiableAt ℝ Φ z ∧
    (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k

section SymplecticMapAPI

variable {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
  {U : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))}

theorem isSymplecticMapOn_def
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (U : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))) : IsSymplecticMapOn Φ U =
      (∀ z ∈ U, DifferentiableAt ℝ Φ z ∧
        (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k) := by rfl

theorem isSymplecticMap_def
    (Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) : IsSymplecticMap Φ =
      (∀ z, DifferentiableAt ℝ Φ z ∧
        (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k) := by rfl

@[simp, grind =] theorem isSymplecticMapOn_iff :
    IsSymplecticMapOn Φ U ↔ ∀ z ∈ U, DifferentiableAt ℝ Φ z ∧
      (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k := Iff.rfl

@[simp, grind =] theorem isSymplecticMap_iff :
    IsSymplecticMap Φ ↔ ∀ z, DifferentiableAt ℝ Φ z ∧
      (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k := Iff.rfl

theorem IsSymplecticMap.differentiable (hΦ : IsSymplecticMap Φ) : Differentiable ℝ Φ :=
  fun z ↦ (hΦ z).1

theorem IsSymplecticMap.isSymplecticMapOn (hΦ : IsSymplecticMap Φ)
    (U : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))) : IsSymplecticMapOn Φ U := fun z _ ↦ hΦ z

theorem isSymplecticMapOn_univ_iff : IsSymplecticMapOn Φ Set.univ ↔ IsSymplecticMap Φ := by simp

theorem IsSymplecticMap.add_const (hΦ : IsSymplecticMap Φ)
    (c : EuclideanSpace ℝ (Fin n ⊕ Fin n)) : IsSymplecticMap (fun z ↦ Φ z + c) :=
  fun z ↦ ⟨(hΦ z).1.add (differentiableAt_const c), by simp [(hΦ z).2]⟩

/-- Any map whose Euclidean Jacobian at `z` satisfies the symplectic immersion identity has
injective Fréchet derivative at `z`. -/
theorem injective_fderiv_of_isSymplecticMapAt {z : EuclideanSpace ℝ (Fin k ⊕ Fin k)}
    (hz : (euclidJacobian Φ z)ᵀ * poissonMatrix n * euclidJacobian Φ z = poissonMatrix k) :
    Function.Injective (fderiv ℝ Φ z) := by
  have hinj := Matrix.mulVec_injective_of_mem_symplecticStiefelSet
    (mem_symplecticStiefelSet_iff_poissonMatrix.mpr hz)
  intro u v huv
  have hlin : Matrix.toEuclideanLin (euclidJacobian Φ z) u =
      Matrix.toEuclideanLin (euclidJacobian Φ z) v := by
    rwa [toEuclideanLin_euclidJacobian_apply, toEuclideanLin_euclidJacobian_apply]
  exact WithLp.ofLp_injective 2 (hinj (congrArg WithLp.ofLp hlin))

end SymplecticMapAPI

theorem IsSymplecticMap.id :
    IsSymplecticMap
      (_root_.id : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  fun _ ↦ ⟨differentiableAt_id, by simp⟩

theorem IsSymplecticMapOn.comp
    {Ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    {U : Set (EuclideanSpace ℝ (Fin k ⊕ Fin k))} {V : Set (EuclideanSpace ℝ (Fin m ⊕ Fin m))}
    (hΨ : IsSymplecticMapOn Ψ V) (hΦ : IsSymplecticMapOn Φ U) (hmaps : MapsTo Φ U V) :
    IsSymplecticMapOn (Ψ ∘ Φ) U := by
  intro z hz
  have hΦz := hΦ z hz; have hΨz := hΨ (Φ z) (hmaps hz)
  refine ⟨hΨz.1.comp z hΦz.1, ?_⟩
  rw [euclidJacobian_comp hΨz.1 hΦz.1, Matrix.transpose_mul]
  calc (euclidJacobian Φ z)ᵀ * (euclidJacobian Ψ (Φ z))ᵀ * poissonMatrix n *
        (euclidJacobian Ψ (Φ z) * euclidJacobian Φ z)
      = (euclidJacobian Φ z)ᵀ *
          ((euclidJacobian Ψ (Φ z))ᵀ * poissonMatrix n * euclidJacobian Ψ (Φ z)) *
          euclidJacobian Φ z := by simp only [Matrix.mul_assoc]
    _ = poissonMatrix k := by rw [hΨz.2, hΦz.2]

theorem IsSymplecticMap.comp
    {Ψ : EuclideanSpace ℝ (Fin m ⊕ Fin m) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin m ⊕ Fin m)}
    (hΨ : IsSymplecticMap Ψ) (hΦ : IsSymplecticMap Φ) : IsSymplecticMap (Ψ ∘ Φ) :=
  isSymplecticMapOn_univ_iff.mp
    ((hΨ.isSymplecticMapOn Set.univ).comp (hΦ.isSymplecticMapOn Set.univ) (mapsTo_univ _ _))

/-- A linear map `z ↦ Matrix.toEuclideanLin U z` is symplectic if and only if `U` belongs to the
symplectic Stiefel space `Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ`. -/
theorem isSymplecticMap_toEuclideanLin_iff {U : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ} :
    IsSymplecticMap (fun z ↦ Matrix.toEuclideanLin U z) ↔
      U ∈ Matrix.symplecticStiefelSet (Fin k) (Fin n) ℝ := by
  let L := (Matrix.toEuclideanLin U).toContinuousLinearMap
  rw [isSymplecticMap_iff, mem_symplecticStiefelSet_iff_poissonMatrix]
  exact ⟨fun h ↦ by simpa using (h 0).2, fun h _ ↦ ⟨L.differentiableAt, by simpa using h⟩⟩

/-- Every equidimensional symplectic map has Jacobian determinant `1` at every point. -/
theorem det_euclidJacobian_eq_one_of_isSymplecticMap
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ : IsSymplecticMap Φ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (euclidJacobian Φ z).det = 1 :=
  SymplecticGroup.det_eq_one (mem_symplecticGroup_iff_poissonMatrix.mpr (hΦ z).2)

/-- The canonical symplectic form `ω₀(u, v) = ⟪u, J_{2n} v⟫` on
`EuclideanSpace ℝ (Fin n ⊕ Fin n)`, transported from `TauCeti.stdSymplecticForm`. -/
noncomputable def canonicalSymplecticForm (n : ℕ) :
    TauCeti.SymplecticForm (EuclideanSpace ℝ (Fin n ⊕ Fin n)) :=
  (TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).transport
    (Metaplectic.phaseSpaceEquiv (Fin n)).symm.toLinearEquiv

theorem canonicalSymplecticForm_eq_stdSymplecticForm
    (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n u v =
      TauCeti.stdSymplecticForm
        (Metaplectic.phaseSpaceEquiv (Fin n) u)
        (Metaplectic.phaseSpaceEquiv (Fin n) v) := by
  change ((TauCeti.stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).transport
    (Metaplectic.phaseSpaceEquiv (Fin n)).symm.toLinearEquiv) u v = _
  rw [TauCeti.SymplecticForm.transport_apply]
  rfl

private lemma phaseSpacePos_eq_phaseQ {n : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Metaplectic.phaseSpacePos z = phaseQ z := by
  ext i; simp [phaseQ_apply]

private lemma phaseSpaceFreq_eq_phaseP {n : ℕ} (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    Metaplectic.phaseSpaceFreq z = phaseP z := by
  ext i; simp [phaseP_apply]

theorem canonicalSymplecticForm_eq_inner_phaseQ_phaseP
    (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n u v = ⟪phaseQ u, phaseP v⟫_ℝ - ⟪phaseP u, phaseQ v⟫_ℝ := by
  rw [canonicalSymplecticForm_eq_stdSymplecticForm, TauCeti.stdSymplecticForm_apply]
  simp [Metaplectic.phaseSpaceEquiv_apply, phaseSpacePos_eq_phaseQ, phaseSpaceFreq_eq_phaseP]

@[simp, grind =]
theorem canonicalSymplecticForm_apply (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n u v = ⟪u, Matrix.toEuclideanLin (poissonMatrix n) v⟫_ℝ := by
  rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP, inner_toEuclideanLin_poissonMatrix]

theorem canonicalSymplecticForm_eq_dotProduct (u v : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    canonicalSymplecticForm n u v = u.ofLp ⬝ᵥ (poissonMatrix n *ᵥ v.ofLp) := by
  rw [canonicalSymplecticForm_apply, PiLp.inner_apply]
  simp [dotProduct, Matrix.toLpLin_apply, mul_comm]

@[grind =]
theorem canonicalSymplecticForm_phasePair (q₁ p₁ q₂ p₂ : EuclideanSpace ℝ (Fin n)) :
    canonicalSymplecticForm n (phasePair q₁ p₁) (phasePair q₂ p₂) = ⟪q₁, p₂⟫_ℝ - ⟪p₁, q₂⟫_ℝ := by
  rw [canonicalSymplecticForm_eq_inner_phaseQ_phaseP, phaseQ_phasePair, phaseP_phasePair,
    phaseQ_phasePair, phaseP_phasePair]

/-- The Hamiltonian vector field of any `H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ` with respect to
`canonicalSymplecticForm n` is `J_{2n} ∇H(z)` everywhere (including at points of
nondifferentiability, where both sides vanish by Mathlib's `fderiv`/`gradient` convention). -/
theorem hamiltonianVectorField_canonicalSymplecticForm
    (H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    (canonicalSymplecticForm n).hamiltonianVectorField H z =
      Matrix.toEuclideanLin (poissonMatrix n) (gradient H z) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [canonicalSymplecticForm_apply, inner_toEuclideanLin_poissonMatrix_map]
  exact congrArg (fun L : EuclideanSpace ℝ (Fin n ⊕ Fin n) →L[ℝ] ℝ ↦ L v)
    (toDual_gradient (𝕜 := ℝ) (f := H) (x := z))

theorem hamiltonianVectorField_canonicalSymplecticForm_of_differentiableAt
    {H : EuclideanSpace ℝ (Fin n ⊕ Fin n) → ℝ} {z : EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hH : DifferentiableAt ℝ H z) :
    (canonicalSymplecticForm n).hamiltonianVectorField H z =
      Matrix.toEuclideanLin (poissonMatrix n) (gradient H z) := by
  rw [eq_comm, TauCeti.SymplecticForm.eq_hamiltonianVectorField_iff]
  intro v
  rw [canonicalSymplecticForm_apply, inner_toEuclideanLin_poissonMatrix_map,
    hH.hasGradientAt.hasFDerivAt.fderiv]; rfl

private lemma forall_canonicalSymplecticForm_toEuclideanLin_iff
    (A : Matrix (Fin n ⊕ Fin n) (Fin k ⊕ Fin k) ℝ) :
    (∀ u v : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      canonicalSymplecticForm n (Matrix.toEuclideanLin A u) (Matrix.toEuclideanLin A v) =
        canonicalSymplecticForm k u v) ↔
      Aᵀ * poissonMatrix n * A = poissonMatrix k := by
  have hquad : ∀ u v : EuclideanSpace ℝ (Fin k ⊕ Fin k),
      (A *ᵥ u.ofLp) ⬝ᵥ (poissonMatrix n *ᵥ (A *ᵥ v.ofLp)) =
        u.ofLp ⬝ᵥ ((Aᵀ * poissonMatrix n * A) *ᵥ v.ofLp) := fun u v ↦ by
    calc (A *ᵥ u.ofLp) ⬝ᵥ (poissonMatrix n *ᵥ (A *ᵥ v.ofLp))
        = ((poissonMatrix n *ᵥ (A *ᵥ v.ofLp)) ᵥ* A) ⬝ᵥ u.ofLp := by
          rw [dotProduct_comm, dotProduct_mulVec]
      _ = u.ofLp ⬝ᵥ ((Aᵀ * poissonMatrix n * A) *ᵥ v.ofLp) := by
          rw [← mulVec_transpose, dotProduct_comm, mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
  refine ⟨fun h ↦ Matrix.ext fun i j ↦ ?_, fun h u v ↦ ?_⟩
  · have hij := h (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
    rw [canonicalSymplecticForm_eq_dotProduct, canonicalSymplecticForm_eq_dotProduct] at hij
    change (A *ᵥ (EuclideanSpace.single i (1 : ℝ)).ofLp) ⬝ᵥ
      (poissonMatrix n *ᵥ (A *ᵥ (EuclideanSpace.single j (1 : ℝ)).ofLp)) = _ at hij
    rw [hquad] at hij
    simpa [EuclideanSpace.single, PiLp.toLp_single, mulVec_single] using hij
  · rw [canonicalSymplecticForm_eq_dotProduct, canonicalSymplecticForm_eq_dotProduct]
    change (A *ᵥ u.ofLp) ⬝ᵥ (poissonMatrix n *ᵥ (A *ᵥ v.ofLp)) = _
    rw [hquad, h]

/-- Pullback characterization of global symplectic maps via `canonicalSymplecticForm`. -/
theorem isSymplecticMap_iff_forall_canonicalSymplecticForm_fderiv
    {Φ : EuclideanSpace ℝ (Fin k ⊕ Fin k) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    (hΦ : Differentiable ℝ Φ) :
    IsSymplecticMap Φ ↔
      ∀ z u v, canonicalSymplecticForm n (fderiv ℝ Φ z u) (fderiv ℝ Φ z v) =
        canonicalSymplecticForm k u v := by
  rw [isSymplecticMap_iff]
  refine ⟨fun h z u v ↦ ?_, fun h z ↦ ⟨hΦ z, ?_⟩⟩
  · rw [← toEuclideanLin_euclidJacobian_apply, ← toEuclideanLin_euclidJacobian_apply]
    exact (forall_canonicalSymplecticForm_toEuclideanLin_iff _).mpr (h z).2 u v
  · refine (forall_canonicalSymplecticForm_toEuclideanLin_iff _).mp fun u v ↦ ?_
    rw [toEuclideanLin_euclidJacobian_apply, toEuclideanLin_euclidJacobian_apply]
    exact h z u v

private lemma differentiableAt_conj_phaseSpaceEquiv_iff {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    DifferentiableAt ℝ
        (fun w ↦ Metaplectic.phaseSpaceEquiv (Fin n)
          (Φ ((Metaplectic.phaseSpaceEquiv (Fin n)).symm w)))
        (Metaplectic.phaseSpaceEquiv (Fin n) z) ↔
      DifferentiableAt ℝ Φ z := by
  let e := Metaplectic.phaseSpaceEquiv (Fin n)
  let φ := fun w ↦ e (Φ (e.symm w))
  constructor
  · intro h
    have hcomp : DifferentiableAt ℝ (fun y ↦ e.symm (φ (e y))) z :=
      (e.symm.differentiableAt (x := φ (e z))).comp z (h.comp z e.differentiableAt)
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only [φ]
    rw [e.symm_apply_apply, e.symm_apply_apply]
  · intro h
    have h' : DifferentiableAt ℝ Φ (e.symm (e z)) := by rwa [e.symm_apply_apply]
    exact (e.differentiableAt (x := Φ (e.symm (e z)))).comp (e z)
      (h'.comp (e z) e.symm.differentiableAt)

/-- Identification of `Dynamics.euclidJacobian` with `Dynamics.phaseJacobian` under
`Metaplectic.phaseSpaceEquiv (Fin n)`. -/
theorem euclidJacobian_eq_phaseJacobian {n : ℕ}
    (Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (z : EuclideanSpace ℝ (Fin n ⊕ Fin n)) :
    euclidJacobian Φ z =
      phaseJacobian
        (fun w ↦ Metaplectic.phaseSpaceEquiv (Fin n)
          (Φ ((Metaplectic.phaseSpaceEquiv (Fin n)).symm w)))
        (Metaplectic.phaseSpaceEquiv (Fin n) z) := by
  let e := Metaplectic.phaseSpaceEquiv (Fin n)
  let φ := fun w ↦ e (Φ (e.symm w))
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_euclidJacobian]
  change (fderiv ℝ Φ z).toLinearMap =
    (Matrix.toEuclideanCLM (𝕜 := ℝ) (phaseJacobian φ (e z))).toLinearMap
  rw [toEuclideanCLM_phaseJacobian]
  refine LinearMap.ext fun v ↦ ?_
  change fderiv ℝ Φ z v = e.symm (fderiv ℝ φ (e z) (e v))
  by_cases hΦ : DifferentiableAt ℝ Φ z
  · have hΦ' : DifferentiableAt ℝ Φ (e.symm (e z)) := by rwa [e.symm_apply_apply]
    have h1 : HasFDerivAt (Φ ∘ e.symm)
        ((fderiv ℝ Φ (e.symm (e z))).comp e.symm.toContinuousLinearMap) (e z) :=
      hΦ'.hasFDerivAt.comp (e z) e.symm.hasFDerivAt
    have hf : fderiv ℝ φ (e z) =
        e.toContinuousLinearMap.comp
          ((fderiv ℝ Φ (e.symm (e z))).comp e.symm.toContinuousLinearMap) :=
      (e.hasFDerivAt.comp (e z) h1).fderiv
    rw [hf]
    simp [e]
  · have hφ : ¬ DifferentiableAt ℝ φ (e z) :=
      (differentiableAt_conj_phaseSpaceEquiv_iff Φ z).not.mpr hΦ
    rw [fderiv_zero_of_not_differentiableAt hΦ, fderiv_zero_of_not_differentiableAt hφ]
    simp

/-- Identification of `Dynamics.phaseJacobian` with `Dynamics.euclidJacobian` under
`Metaplectic.phaseSpaceEquiv (Fin n)`. -/
theorem phaseJacobian_eq_euclidJacobian {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))
    (w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    phaseJacobian φ w =
      euclidJacobian
        (fun z ↦ (Metaplectic.phaseSpaceEquiv (Fin n)).symm
          (φ (Metaplectic.phaseSpaceEquiv (Fin n) z)))
        ((Metaplectic.phaseSpaceEquiv (Fin n)).symm w) := by
  let e := Metaplectic.phaseSpaceEquiv (Fin n)
  let Φ := fun z ↦ e.symm (φ (e z))
  have hconj : (fun x ↦ e (Φ (e.symm x))) = φ := funext fun x ↦ by
    dsimp only [Φ]
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have heq := (euclidJacobian_eq_phaseJacobian Φ (e.symm w)).symm
  change phaseJacobian (fun x ↦ e (Φ (e.symm x))) (e (e.symm w)) =
    euclidJacobian Φ (e.symm w) at heq
  rw [hconj, e.apply_symm_apply] at heq
  exact heq

/-- Bridge from equidimensional `Dynamics.IsSymplecticMapOn` to `Dynamics.IsCanonicalMapOn`. -/
theorem isSymplecticMapOn_iff_isCanonicalMapOn {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n ⊕ Fin n))} :
    IsSymplecticMapOn Φ U ↔
      IsCanonicalMapOn
        (fun w ↦ Metaplectic.phaseSpaceEquiv (Fin n)
          (Φ ((Metaplectic.phaseSpaceEquiv (Fin n)).symm w)))
        ((Metaplectic.phaseSpaceEquiv (Fin n)).symm ⁻¹' U) := by
  let e := Metaplectic.phaseSpaceEquiv (Fin n)
  let φ := fun w ↦ e (Φ (e.symm w))
  rw [isSymplecticMapOn_iff, isCanonicalMapOn_iff_jacobian_transpose_mul_J_mul]
  constructor
  · intro h
    refine ⟨fun w hw ↦ ?_, fun w hw ↦ ?_⟩
    · have hΦ := (h (e.symm w) hw).1
      have hd := (differentiableAt_conj_phaseSpaceEquiv_iff Φ (e.symm w)).mpr hΦ
      rwa [e.apply_symm_apply] at hd
    · have heq := (euclidJacobian_eq_phaseJacobian Φ (e.symm w)).symm
      change phaseJacobian φ (e (e.symm w)) = euclidJacobian Φ (e.symm w) at heq
      rw [e.apply_symm_apply] at heq
      change (phaseJacobian φ w)ᵀ * Metaplectic.stdSymplecticMatrix (Fin n) *
          phaseJacobian φ w =
        Metaplectic.stdSymplecticMatrix (Fin n)
      rw [heq, ← poissonMatrix_eq_stdSymplecticMatrix]
      exact (h (e.symm w) hw).2
  · intro ⟨hd, hJ⟩ z hz
    have hmem : e z ∈ e.symm ⁻¹' U := by
      change e.symm (e z) ∈ U
      rwa [e.symm_apply_apply]
    refine ⟨(differentiableAt_conj_phaseSpaceEquiv_iff Φ z).mp (hd (e z) hmem), ?_⟩
    rw [euclidJacobian_eq_phaseJacobian Φ z, poissonMatrix_eq_stdSymplecticMatrix]
    exact hJ (e z) hmem

/-- Bridge from equidimensional `Dynamics.IsSymplecticMap` to `Dynamics.IsCanonicalMap`. -/
theorem isSymplecticMap_iff_isCanonicalMap {n : ℕ}
    {Φ : EuclideanSpace ℝ (Fin n ⊕ Fin n) → EuclideanSpace ℝ (Fin n ⊕ Fin n)} :
    IsSymplecticMap Φ ↔
      IsCanonicalMap
        (fun w ↦ Metaplectic.phaseSpaceEquiv (Fin n)
          (Φ ((Metaplectic.phaseSpaceEquiv (Fin n)).symm w))) := by
  rw [← isSymplecticMapOn_univ_iff, isSymplecticMapOn_iff_isCanonicalMapOn, preimage_univ,
    isCanonicalMapOn_univ]

/-- Bridge from `Dynamics.IsCanonicalMapOn` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
to `Dynamics.IsSymplecticMapOn`. -/
theorem isCanonicalMapOn_iff_isSymplecticMapOn {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    {U : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))} :
    IsCanonicalMapOn φ U ↔
      IsSymplecticMapOn
        (fun z ↦ (Metaplectic.phaseSpaceEquiv (Fin n)).symm
          (φ (Metaplectic.phaseSpaceEquiv (Fin n) z)))
        (Metaplectic.phaseSpaceEquiv (Fin n) ⁻¹' U) := by
  let e := Metaplectic.phaseSpaceEquiv (Fin n)
  let Φ := fun z ↦ e.symm (φ (e z))
  have hconj : (fun w ↦ e (Φ (e.symm w))) = φ := funext fun w ↦ by
    dsimp only [Φ]
    rw [e.apply_symm_apply, e.apply_symm_apply]
  have hset : e.symm ⁻¹' (e ⁻¹' U) = U := by
    ext w
    simp only [mem_preimage]
    rw [e.apply_symm_apply]
  rw [isSymplecticMapOn_iff_isCanonicalMapOn]
  change IsCanonicalMapOn φ U ↔
    IsCanonicalMapOn (fun w ↦ e (Φ (e.symm w))) (e.symm ⁻¹' (e ⁻¹' U))
  rw [hconj, hset]

/-- Bridge from `Dynamics.IsCanonicalMap` on `EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)`
to `Dynamics.IsSymplecticMap`. -/
theorem isCanonicalMap_iff_isSymplecticMap {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} :
    IsCanonicalMap φ ↔
      IsSymplecticMap
        (fun z ↦ (Metaplectic.phaseSpaceEquiv (Fin n)).symm
          (φ (Metaplectic.phaseSpaceEquiv (Fin n) z))) := by
  rw [← isCanonicalMapOn_univ, isCanonicalMapOn_iff_isSymplecticMapOn, preimage_univ,
    isSymplecticMapOn_univ_iff]

end SymplecticMaps

end Dynamics
