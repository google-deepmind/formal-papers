module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Measurable Unit Eigenvectors and Simple-Eigenspace Uniqueness for Real Symmetric Matrices

For finite-dimensional real matrices indexed by `[Fintype n] [DecidableEq n]`, this module
constructs a canonical Borel-measurable unit eigenvector selector on the Euclidean unit sphere
under standard Lean axioms without invoking choice on matrices, and proves simple-eigenspace
uniqueness up to sign `±1` and orthonormality across ascending eigenvalue indices:

1. **Ascending symmetrized eigenvalues**: `Matrix.symmEigenvalueInc` extends
   `Matrix.IsHermitian.eigenvaluesInc` continuously and Borel-measurably to ambient matrices
   `A : Matrix n n ℝ` via `(2 : ℝ)⁻¹ • (A + Aᵀ)`.
2. **Adjugate spectral projector**: `Matrix.symmAdjugateProjector` forms
   `adjugate (symmEigenvalueInc A i • 1 - (2 : ℝ)⁻¹ • (A + Aᵀ))`, which is continuous,
   Borel-measurable, symmetric, annihilates `A - λᵢ(A) • 1` on symmetric matrices, and is nonzero
   whenever `A` has simple spectrum.
3. **Borel-measurable unit eigenvector selector**: `Matrix.symmUnitEigenvector` normalizes the
   first nonzero column of `symmAdjugateProjector A i` along `(Fintype.equivFin n).symm` via
   `Matrix.firstNonzeroUnitVec`, yielding an orthonormal eigenbasis, `±1` sphere uniqueness, and
   Parseval coordinate identities, witnessed on `Matrix.symmFinTwoWitness`.

## Main declarations

- `Matrix.symmEigenvalueInc`: continuous and Borel-measurable ascending symmetrized eigenvalues on
  `Matrix n n ℝ`, extending `Matrix.IsHermitian.eigenvaluesInc`.
- `Matrix.symmAdjugateProjector`: continuous, Borel-measurable symmetric adjugate projector
  annihilating `A - λᵢ(A) • 1`, with simple-spectrum strict-monotonicity equivalences and
  nonvanishing columns.
- `Matrix.firstNonzeroUnitVec`, `Matrix.symmUnitEigenvector`: choice-free Borel-measurable unit
  eigenvector selector on `Metric.sphere (0 : EuclideanSpace ℝ n) 1`, with 1D spanning, `±1`
  unit-sphere uniqueness, orthonormality, and Parseval coordinate square-sum identities.
- `Matrix.symmFinTwoWitness`: concrete non-diagonal `2 × 2` symmetric matrix with simple spectrum
  `{3 / 10, 7 / 10}` witnessing the selector.

## References

* Raphael Ducatez, *Random centers of localization for random operators*, arXiv:2406.07035
  (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped InnerProductSpace Matrix

namespace Matrix

/-! ### 1. Symmetrization and Continuous/Measurable Ascending Eigenvalues -/

section SymmPart

private lemma isHermitian_of_isSymm {α n : Type*} [Star α] [TrivialStar α] {A : Matrix n n α}
    (hA : A.IsSymm) : A.IsHermitian := isHermitian_iff_isSymm.mpr hA

variable {n : Type*}

private noncomputable def symmPart (A : Matrix n n ℝ) : Matrix n n ℝ := (2 : ℝ)⁻¹ • (A + Aᵀ)

private lemma symmPart_apply (A : Matrix n n ℝ) (x y : n) :
    symmPart A x y = (2 : ℝ)⁻¹ * (A x y + A y x) := rfl

private lemma isSymm_symmPart (A : Matrix n n ℝ) : (symmPart A).IsSymm := by
  ext x y; simp only [transpose_apply, symmPart_apply, add_comm]

private lemma symmPart_eq {A : Matrix n n ℝ} (hA : A.IsSymm) : symmPart A = A := by
  ext x y; rw [symmPart_apply, hA.apply x y]; ring

@[fun_prop]
private lemma continuous_symmPart : Continuous (symmPart (n := n)) := by
  unfold symmPart; fun_prop

@[fun_prop]
private lemma measurable_symmPart : Measurable (symmPart (n := n)) :=
  Measurable.of_eval_matrix _ fun x y ↦
    ((Matrix.measurable_apply (i := x) (j := y)).add
      (Matrix.measurable_apply (i := y) (j := x))).const_mul _

end SymmPart

section SymmEigenvalueInc

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Ascending eigenvalues of `(2 : ℝ)⁻¹ • (A + Aᵀ)`, extending `Matrix.IsHermitian.eigenvaluesInc`
continuously and Borel-measurably to arbitrary ambient real matrices `A : Matrix n n ℝ`. -/
noncomputable def symmEigenvalueInc (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) : ℝ :=
  (isHermitian_of_isSymm (isSymm_symmPart A)).eigenvaluesInc i

/-- Definitional characterization of `Matrix.symmEigenvalueInc` on `(2 : ℝ)⁻¹ • (A + Aᵀ)`. -/
theorem symmEigenvalueInc_def (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    symmEigenvalueInc A i =
      (isHermitian_iff_isSymm.mpr ((isSymm_add_transpose_self A).smul (2 : ℝ)⁻¹)).eigenvaluesInc
        i := by rfl

/-- On a real symmetric matrix `A`, `symmEigenvalueInc A i` agrees with
`(isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i`. -/
@[simp, grind =]
theorem IsSymm.symmEigenvalueInc_eq {A : Matrix n n ℝ} (hA : A.IsSymm)
    (i : Fin (Fintype.card n)) :
    symmEigenvalueInc A i = (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i :=
  congrFun (IsHermitian.eigenvaluesInc_congr (symmPart_eq hA)
    (isHermitian_of_isSymm (isSymm_symmPart A)) (isHermitian_iff_isSymm.mpr hA)) i

/-- The ascending eigenvalue list `Matrix.symmEigenvalueInc A` is monotone (nondecreasing). -/
theorem symmEigenvalueInc_mono (A : Matrix n n ℝ) : Monotone (symmEigenvalueInc A) :=
  (isHermitian_of_isSymm (isSymm_symmPart A)).eigenvaluesInc_mono

/-- Each ascending eigenvalue `A ↦ symmEigenvalueInc A i` is continuous on `Matrix n n ℝ`. -/
@[fun_prop]
theorem continuous_symmEigenvalueInc (i : Fin (Fintype.card n)) :
    Continuous (fun A : Matrix n n ℝ ↦ symmEigenvalueInc A i) := by
  have heq : (fun A : Matrix n n ℝ ↦ symmEigenvalueInc A i) =
      (fun v : Fin (Fintype.card n) → ℝ ↦ v i.rev) ∘
        (fun M : {M : Matrix n n ℝ // M.IsHermitian} ↦ M.property.eigenvalues₀) ∘
        (fun A : Matrix n n ℝ ↦ ⟨symmPart A, isHermitian_of_isSymm (isSymm_symmPart A)⟩) := rfl
  rw [heq]
  exact (continuous_apply i.rev).comp ((continuous_eigenvalues₀ (n := n) (𝕜 := ℝ)).comp
    (continuous_symmPart.subtype_mk fun A ↦ isHermitian_of_isSymm (isSymm_symmPart A)))

/-- Each ascending eigenvalue `A ↦ symmEigenvalueInc A i` is Borel-measurable. -/
@[fun_prop]
theorem measurable_symmEigenvalueInc (i : Fin (Fintype.card n)) :
    Measurable (fun A : Matrix n n ℝ ↦ symmEigenvalueInc A i) :=
  (continuous_symmEigenvalueInc i).measurable

end SymmEigenvalueInc

/-! ### 2. Adjugate Spectral Projector for Simple Eigenvalues -/

section SymmAdjugateProjector

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The adjugate spectral projector `adjugate (symmEigenvalueInc A i • 1 - (2 : ℝ)⁻¹ • (A + Aᵀ))`
associated with the `i`-th ascending symmetrized eigenvalue of `A`. -/
noncomputable def symmAdjugateProjector (A : Matrix n n ℝ)
    (i : Fin (Fintype.card n)) : Matrix n n ℝ :=
  Matrix.adjugate (symmEigenvalueInc A i • (1 : Matrix n n ℝ) - symmPart A)

/-- Definitional unfolding of `Matrix.symmAdjugateProjector`. -/
theorem symmAdjugateProjector_def (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    symmAdjugateProjector A i = Matrix.adjugate
      (symmEigenvalueInc A i • (1 : Matrix n n ℝ) - (2 : ℝ)⁻¹ • (A + Aᵀ)) := by rfl

/-- On a symmetric matrix `A`, `symmAdjugateProjector A i` reduces to
`adjugate ((isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • 1 - A)`. -/
theorem IsSymm.symmAdjugateProjector_eq {A : Matrix n n ℝ} (hA : A.IsSymm)
    (i : Fin (Fintype.card n)) :
    symmAdjugateProjector A i =
      Matrix.adjugate
        ((isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • (1 : Matrix n n ℝ) - A) := by
  change Matrix.adjugate (symmEigenvalueInc A i • (1 : Matrix n n ℝ) - symmPart A) = _
  rw [hA.symmEigenvalueInc_eq, symmPart_eq hA]

/-- `A ↦ symmAdjugateProjector A i` is continuous on `Matrix n n ℝ`. -/
@[fun_prop]
theorem continuous_symmAdjugateProjector (i : Fin (Fintype.card n)) :
    Continuous (fun A : Matrix n n ℝ ↦ symmAdjugateProjector A i) := by
  unfold symmAdjugateProjector; fun_prop

/-- `A ↦ symmAdjugateProjector A i` is Borel-measurable on `Matrix n n ℝ`. -/
@[fun_prop]
theorem measurable_symmAdjugateProjector (i : Fin (Fintype.card n)) :
    Measurable (fun A : Matrix n n ℝ ↦ symmAdjugateProjector A i) :=
  (continuous_symmAdjugateProjector i).measurable

/-- `Matrix.symmAdjugateProjector A i` is always symmetric. -/
theorem isSymm_symmAdjugateProjector (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    (symmAdjugateProjector A i).IsSymm :=
  ((isSymm_one.smul (symmEigenvalueInc A i)).sub (isSymm_symmPart A)).adjugate

/-- For any symmetric matrix `A`, `(A - λᵢ(A) • 1) * symmAdjugateProjector A i = 0`. -/
theorem IsSymm.sub_eigenvaluesInc_mul_symmAdjugateProjector {A : Matrix n n ℝ} (hA : A.IsSymm)
    (i : Fin (Fintype.card n)) :
    (A - (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • (1 : Matrix n n ℝ)) *
      symmAdjugateProjector A i = 0 := by
  let hH := isHermitian_iff_isSymm.mpr hA
  set μ : ℝ := hH.eigenvaluesInc i
  set B : Matrix n n ℝ := μ • (1 : Matrix n n ℝ) - A
  have hmem : μ ∈ spectrum ℝ A := by
    let j₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
    have hj₀ : hH.eigenvalues j₀ = μ := by
      rw [hH.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def]
    exact hj₀ ▸ hH.eigenvalues_mem_spectrum_real j₀
  have hnotunit : ¬ IsUnit B := by
    simpa only [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, B] using hmem
  have hdet : B.det = 0 := by
    rwa [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not] at hnotunit
  rw [hA.symmAdjugateProjector_eq i, show A - μ • (1 : Matrix n n ℝ) = -B from (neg_sub _ _).symm,
    Matrix.neg_mul, Matrix.mul_adjugate, hdet, zero_smul, neg_zero]

/-- Every column of `symmAdjugateProjector A i` satisfies the eigenvalue equation for `λᵢ(A)` on a
symmetric matrix `A`. -/
theorem IsSymm.mulVec_symmAdjugateProjector_col {A : Matrix n n ℝ} (hA : A.IsSymm)
    (i : Fin (Fintype.card n)) (x : n) :
    A *ᵥ (fun y ↦ symmAdjugateProjector A i y x) =
      (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i •
        (fun y ↦ symmAdjugateProjector A i y x) := by
  have hcol : (fun y ↦ symmAdjugateProjector A i y x) =
      symmAdjugateProjector A i *ᵥ Pi.single x (1 : ℝ) := by
    ext y; simp only [mulVec_single_one, col_apply]
  have hzero : (A - (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • (1 : Matrix n n ℝ)) *ᵥ
      (symmAdjugateProjector A i *ᵥ Pi.single x (1 : ℝ)) = 0 := by
    rw [mulVec_mulVec, hA.sub_eigenvaluesInc_mul_symmAdjugateProjector i, zero_mulVec]
  rw [hcol]; rwa [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero] at hzero

/-- For a Hermitian matrix `A`, injectivity of `hA.eigenvalues` is equivalent to strict
monotonicity of its ascending eigenvalue enumeration `hA.eigenvaluesInc`. -/
theorem IsHermitian.injective_eigenvalues_iff_strictMono_eigenvaluesInc {𝕜 : Type*} [RCLike 𝕜]
    {A : Matrix n n 𝕜} (hA : A.IsHermitian) :
    Function.Injective hA.eigenvalues ↔ StrictMono hA.eigenvaluesInc := by
  let e : Fin (Fintype.card n) ≃ n := (Fin.revPerm : Equiv.Perm _).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have hcomp : hA.eigenvalues ∘ e = hA.eigenvaluesInc := funext fun i ↦ by
    simp only [e, Function.comp_apply, Equiv.trans_apply, Fin.revPerm_apply,
      hA.eigenvalues_apply_equivOfCardEq, IsHermitian.eigenvaluesInc_def]
  exact (by rw [← hcomp, e.injective_comp] : _ ↔ Function.Injective hA.eigenvaluesInc).trans
    ⟨fun h ↦ hA.eigenvaluesInc_mono.strictMono_of_injective h, fun h ↦ h.injective⟩

/-- For a real symmetric matrix `A`, injectivity of `(isHermitian_iff_isSymm.mpr hA).eigenvalues`
is equivalent to strict monotonicity of `(isHermitian_iff_isSymm.mpr hA).eigenvaluesInc`. -/
theorem IsSymm.injective_eigenvalues_iff_strictMono_eigenvaluesInc {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues ↔
      StrictMono (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc :=
  (isHermitian_iff_isSymm.mpr hA).injective_eigenvalues_iff_strictMono_eigenvaluesInc

/-- For a real symmetric matrix `A`, injectivity of `(isHermitian_iff_isSymm.mpr hA).eigenvalues`
is equivalent to strict monotonicity of `symmEigenvalueInc A`. -/
theorem IsSymm.injective_eigenvalues_iff_strictMono_symmEigenvalueInc {A : Matrix n n ℝ}
    (hA : A.IsSymm) :
    Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues ↔
      StrictMono (symmEigenvalueInc A) := by
  rw [hA.injective_eigenvalues_iff_strictMono_eigenvaluesInc,
    show symmEigenvalueInc A = (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc from
      funext (hA.symmEigenvalueInc_eq)]

/-- For any symmetric matrix `A`, the adjugate projector `symmAdjugateProjector A i` equals the
eigenvalue-gap product `∏ j ≠ j₀, (λᵢ(A) - λⱼ(A))` times the rank-one outer product
`vecMulVec u u` of the corresponding spectral eigenbasis vector `u`. -/
theorem IsSymm.symmAdjugateProjector_eq_prod_smul {A : Matrix n n ℝ} (hA : A.IsSymm)
    (i : Fin (Fintype.card n)) :
    symmAdjugateProjector A i =
      (∏ j ∈ Finset.univ.erase
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev),
        ((isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i -
          (isHermitian_iff_isSymm.mpr hA).eigenvalues j)) •
        vecMulVec
          ((isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev))
          ((isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
            (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev)) := by
  let hH := isHermitian_iff_isSymm.mpr hA
  set μ : ℝ := hH.eigenvaluesInc i
  set B : Matrix n n ℝ := μ • (1 : Matrix n n ℝ) - A
  let U := hH.eigenvectorUnitary
  let d : n → ℝ := fun j ↦ μ - hH.eigenvalues j
  have hU_mul : (U : Matrix n n ℝ) * star (U : Matrix n n ℝ) = 1 := by
    simpa only [Unitary.coe_star] using (Unitary.coe_mul_star_self U)
  have hstar_mul : star (U : Matrix n n ℝ) * (U : Matrix n n ℝ) = 1 := by
    simpa only [Unitary.coe_star] using (Unitary.coe_star_mul_self U)
  have hdiag : (star (U : Matrix n n ℝ)) * B * (U : Matrix n n ℝ) = diagonal d := by
    have hspec := hH.conjStarAlgAut_star_eigenvectorUnitary
    have hmap : Unitary.conjStarAlgAut ℝ (Matrix n n ℝ) (star U) B = diagonal d := by
      rw [map_sub, map_smul, map_one, hspec]
      ext a b; by_cases hab : a = b <;> simp [hab, d]
    simpa only [Unitary.conjStarAlgAut_apply, star_star, Unitary.coe_star] using hmap
  have hB_eq : B = (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) := by
    calc B = 1 * B * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
      _ = ((U : Matrix n n ℝ) * star (U : Matrix n n ℝ)) * B *
            ((U : Matrix n n ℝ) * star (U : Matrix n n ℝ)) := by rw [hU_mul]
      _ = (U : Matrix n n ℝ) * ((star (U : Matrix n n ℝ)) * B * (U : Matrix n n ℝ)) *
            star (U : Matrix n n ℝ) := by simp only [Matrix.mul_assoc]
      _ = (U : Matrix n n ℝ) * diagonal d * star (U : Matrix n n ℝ) := by rw [hdiag]
  have hstar_eq_t : star (U : Matrix n n ℝ) = (U : Matrix n n ℝ)ᵀ := by ext a b; simp
  have hdet_sq : (U : Matrix n n ℝ).det * (U : Matrix n n ℝ).det = 1 := by
    have h1 := congrArg Matrix.det hU_mul
    rw [Matrix.det_mul, hstar_eq_t, Matrix.det_transpose, Matrix.det_one] at h1
    exact h1
  have hU_adj : (U : Matrix n n ℝ).adjugate =
      (U : Matrix n n ℝ).det • star (U : Matrix n n ℝ) := by
    calc (U : Matrix n n ℝ).adjugate
        = (U : Matrix n n ℝ).adjugate * ((U : Matrix n n ℝ) * star (U : Matrix n n ℝ)) := by
          rw [hU_mul, Matrix.mul_one]
      _ = ((U : Matrix n n ℝ).adjugate * (U : Matrix n n ℝ)) * star (U : Matrix n n ℝ) := by
          rw [Matrix.mul_assoc]
      _ = ((U : Matrix n n ℝ).det • (1 : Matrix n n ℝ)) * star (U : Matrix n n ℝ) := by
          rw [Matrix.adjugate_mul]
      _ = (U : Matrix n n ℝ).det • star (U : Matrix n n ℝ) := by
          rw [Matrix.smul_mul, Matrix.one_mul]
  have hstar_adj : (star (U : Matrix n n ℝ)).adjugate =
      (U : Matrix n n ℝ).det • (U : Matrix n n ℝ) := by
    calc (star (U : Matrix n n ℝ)).adjugate
        = ((U : Matrix n n ℝ) * star (U : Matrix n n ℝ)) *
            (star (U : Matrix n n ℝ)).adjugate := by rw [hU_mul, Matrix.one_mul]
      _ = (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ) * (star (U : Matrix n n ℝ)).adjugate) := by
          rw [Matrix.mul_assoc]
      _ = (U : Matrix n n ℝ) * ((star (U : Matrix n n ℝ)).det • (1 : Matrix n n ℝ)) := by
          rw [Matrix.mul_adjugate]
      _ = (U : Matrix n n ℝ).det • (U : Matrix n n ℝ) := by
          rw [hstar_eq_t, Matrix.det_transpose, Matrix.mul_smul, Matrix.mul_one]
  let j₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
  have hj₀ : hH.eigenvalues j₀ = μ := by
    rw [hH.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def]
  have hd0 : d j₀ = 0 := sub_eq_zero.mpr hj₀.symm
  set c : ℝ := ∏ j ∈ Finset.univ.erase j₀, d j
  have hadj_diag : (diagonal d).adjugate = Matrix.single j₀ j₀ c := by
    rw [Matrix.adjugate_diagonal]
    ext a b; by_cases hab : a = b
    · subst hab; by_cases ha : a = j₀
      · subst ha; simp [c]
      · simp only [diagonal_apply_eq, Matrix.single_apply, Ne.symm ha, false_and, ↓reduceIte]
        exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm ha, Finset.mem_univ j₀⟩) hd0
    · simp only [diagonal_apply_ne _ hab, Matrix.single_apply]
      split_ifs with h
      · exact (hab (h.1.symm.trans h.2)).elim
      · rfl
  have hBadj :
      B.adjugate = (U : Matrix n n ℝ) * Matrix.single j₀ j₀ c * star (U : Matrix n n ℝ) := by
    calc B.adjugate
        = (star (U : Matrix n n ℝ)).adjugate *
            ((U : Matrix n n ℝ) * diagonal d).adjugate := by
          rw [hB_eq, Matrix.adjugate_mul_distrib]
      _ = ((U : Matrix n n ℝ).det • (U : Matrix n n ℝ)) *
            ((diagonal d).adjugate * ((U : Matrix n n ℝ).det • star (U : Matrix n n ℝ))) := by
          rw [hstar_adj, Matrix.adjugate_mul_distrib, hU_adj]
      _ = ((U : Matrix n n ℝ).det * (U : Matrix n n ℝ).det) •
            ((U : Matrix n n ℝ) * (diagonal d).adjugate * star (U : Matrix n n ℝ)) := by
          simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
      _ = (U : Matrix n n ℝ) * Matrix.single j₀ j₀ c * star (U : Matrix n n ℝ) := by
          rw [hdet_sq, one_smul, hadj_diag]
  rw [hA.symmAdjugateProjector_eq i]
  change B.adjugate = _
  rw [hBadj]
  ext a b
  have hUa : (U : Matrix n n ℝ) a j₀ = (hH.eigenvectorBasis j₀).ofLp a :=
    hH.eigenvectorUnitary_apply a j₀
  have hUb : (U : Matrix n n ℝ) b j₀ = (hH.eigenvectorBasis j₀).ofLp b :=
    hH.eigenvectorUnitary_apply b j₀
  simp only [Matrix.mul_apply, Matrix.single_apply, hstar_eq_t, Matrix.transpose_apply,
    Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply]
  rw [Finset.sum_eq_single j₀ (fun y _ hy ↦ by simp [Ne.symm hy])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [and_true, mul_ite, mul_zero, hUb]
  rw [Finset.sum_eq_single j₀ (fun x _ hx ↦ by simp [hx.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp only [↓reduceIte, hUa]
  dsimp only [j₀]
  ring

/-- When `A` is symmetric with simple eigenvalues, `symmAdjugateProjector A i` is nonzero. -/
theorem IsSymm.symmAdjugateProjector_ne_zero {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    (i : Fin (Fintype.card n)) :
    symmAdjugateProjector A i ≠ 0 := by
  rw [hA.symmAdjugateProjector_eq_prod_smul i]
  let hH := isHermitian_iff_isSymm.mpr hA
  let j₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
  have hj₀ : hH.eigenvalues j₀ = hH.eigenvaluesInc i := by
    rw [hH.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def]
  have hc_ne : (∏ j ∈ Finset.univ.erase j₀, (hH.eigenvaluesInc i - hH.eigenvalues j)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr fun heq ↦ ?_
    exact (Finset.mem_erase.mp hj).1 (hsimple (hj₀.trans heq).symm)
  have hu_ne : (⇑(hH.eigenvectorBasis j₀) : n → ℝ) ≠ 0 := fun h0 ↦ by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 j₀
    have hzero : hH.eigenvectorBasis j₀ = 0 := by ext k; exact congrFun h0 k
    rw [hzero, norm_zero] at hnorm; norm_num at hnorm
  exact smul_ne_zero hc_ne (Matrix.vecMulVec_ne_zero hu_ne hu_ne)

/-- When `A` is symmetric with simple eigenvalues, `symmAdjugateProjector A i` has at least one
nonzero column. -/
theorem IsSymm.exists_symmAdjugateProjector_col_ne_zero {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    (i : Fin (Fintype.card n)) :
    ∃ x : n, (fun y ↦ symmAdjugateProjector A i y x) ≠ 0 := by
  by_contra! hall
  exact hA.symmAdjugateProjector_ne_zero hsimple i
    (Matrix.ext fun y x ↦ congrFun (hall x) y)

end SymmAdjugateProjector

/-! ### 3. Borel-Measurable Unit Eigenvector Selector and 1D Eigenspace Uniqueness -/

section FirstNonzeroUnitVec

variable {n : Type*} [Fintype n]

/-- Finite `ite` recursion selecting and normalizing the first nonzero vector in a tuple
`c : Fin k → EuclideanSpace ℝ n`, falling back to `u₀` when all entries vanish. -/
noncomputable def firstNonzeroUnitVec (u₀ : EuclideanSpace ℝ n) :
    {k : ℕ} → (Fin k → EuclideanSpace ℝ n) → EuclideanSpace ℝ n
  | 0, _ => u₀
  | _ + 1, c =>
    if c 0 = 0 then firstNonzeroUnitVec u₀ (fun j ↦ c j.succ)
    else ‖c 0‖⁻¹ • c 0

/-- Base case of `Matrix.firstNonzeroUnitVec` on an empty tuple `Fin 0 → EuclideanSpace ℝ n`. -/
@[simp, grind =]
theorem firstNonzeroUnitVec_zero (u₀ : EuclideanSpace ℝ n) (c : Fin 0 → EuclideanSpace ℝ n) :
    firstNonzeroUnitVec u₀ c = u₀ := by rfl

/-- Step equation for `Matrix.firstNonzeroUnitVec` on `Fin (k + 1) → EuclideanSpace ℝ n`. -/
@[simp, grind =]
theorem firstNonzeroUnitVec_succ (u₀ : EuclideanSpace ℝ n) {k : ℕ}
    (c : Fin (k + 1) → EuclideanSpace ℝ n) :
    firstNonzeroUnitVec u₀ c =
      if c 0 = 0 then firstNonzeroUnitVec u₀ (fun j ↦ c j.succ)
      else ‖c 0‖⁻¹ • c 0 := by rfl

private lemma norm_firstNonzeroUnitVec {u₀ : EuclideanSpace ℝ n} (hu₀ : ‖u₀‖ = 1) :
    ∀ {k : ℕ} (c : Fin k → EuclideanSpace ℝ n), ‖firstNonzeroUnitVec u₀ c‖ = 1
  | 0, _ => hu₀
  | _ + 1, c => by
    rw [firstNonzeroUnitVec_succ]
    split_ifs with hc0
    · exact norm_firstNonzeroUnitVec hu₀ (fun j ↦ c j.succ)
    · rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc0)]

private lemma measurable_firstNonzeroUnitVec {α : Type*} [MeasurableSpace α]
    (u₀ : EuclideanSpace ℝ n) :
    ∀ {k : ℕ} {c : α → Fin k → EuclideanSpace ℝ n},
      (∀ j : Fin k, Measurable (fun a ↦ c a j)) →
      Measurable (fun a ↦ firstNonzeroUnitVec u₀ (c a))
  | 0, _, _ => measurable_const
  | _ + 1, c, hc => by
    have heq : (fun a ↦ firstNonzeroUnitVec u₀ (c a)) =
        fun a ↦ if c a 0 = 0 then firstNonzeroUnitVec u₀ (fun j ↦ c a j.succ)
          else ‖c a 0‖⁻¹ • c a 0 :=
      funext fun a ↦ firstNonzeroUnitVec_succ u₀ (c a)
    rw [heq]
    refine Measurable.ite ((hc 0) (measurableSet_singleton 0))
      (measurable_firstNonzeroUnitVec u₀ (fun j ↦ hc j.succ)) ?_
    exact continuous_smul.measurable.comp
      (((continuous_norm.measurable.comp (hc 0)).inv).prodMk (hc 0))

private lemma exists_eq_smul_firstNonzeroUnitVec (u₀ : EuclideanSpace ℝ n) :
    ∀ {k : ℕ} {c : Fin k → EuclideanSpace ℝ n}, (∃ j : Fin k, c j ≠ 0) →
      ∃ j : Fin k, c j ≠ 0 ∧ firstNonzeroUnitVec u₀ c = ‖c j‖⁻¹ • c j
  | 0, _, ⟨j, _⟩ => Fin.elim0 j
  | _ + 1, c, hex => by
    rw [firstNonzeroUnitVec_succ]
    by_cases hc0 : c 0 = 0
    · simp only [hc0, ↓reduceIte]
      obtain ⟨j, hj⟩ := hex
      have hsucc : ∃ j' : Fin _, c j'.succ ≠ 0 :=
        Fin.cases (fun h0 ↦ (h0 hc0).elim) (fun j' hj' ↦ ⟨j', hj'⟩) j hj
      obtain ⟨j', hj'0, hj'eq⟩ := exists_eq_smul_firstNonzeroUnitVec u₀ hsucc
      exact ⟨j'.succ, hj'0, hj'eq⟩
    · simp only [hc0, ↓reduceIte]
      exact ⟨0, hc0, rfl⟩

end FirstNonzeroUnitVec

section SimpleEigenspaceBasis

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma eq_inner_eigenvectorBasis_smul {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    {i : Fin (Fintype.card n)} {w : EuclideanSpace ℝ n}
    (hw : A *ᵥ w.ofLp = (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • w.ofLp) :
    w = ⟪(isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev), w⟫_ℝ •
      (isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev) := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let b := hH.eigenvectorBasis
  let j₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
  set μ : ℝ := hH.eigenvaluesInc i
  have hj₀ : hH.eigenvalues j₀ = μ := by
    rw [hH.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def]
  have hsymm_op : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hAw : A.toEuclideanLin w = μ • w := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using hw
  have horth : ∀ j : n, j ≠ j₀ → ⟪b j, w⟫_ℝ = 0 := fun j hj ↦ by
    have hAbj : A.toEuclideanLin (b j) = hH.eigenvalues j • b j := by
      apply WithLp.ofLp_injective 2
      simpa only [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
        hH.mulVec_eigenvectorBasis j
    have heq_inner : hH.eigenvalues j * ⟪b j, w⟫_ℝ = μ * ⟪b j, w⟫_ℝ := by
      calc hH.eigenvalues j * ⟪b j, w⟫_ℝ
          = ⟪hH.eigenvalues j • b j, w⟫_ℝ := (real_inner_smul_left _ _ _).symm
        _ = ⟪A.toEuclideanLin (b j), w⟫_ℝ := by rw [hAbj]
        _ = ⟪b j, A.toEuclideanLin w⟫_ℝ := hsymm_op (b j) w
        _ = ⟪b j, μ • w⟫_ℝ := by rw [hAw]
        _ = μ * ⟪b j, w⟫_ℝ := real_inner_smul_right _ _ _
    have hsub : (hH.eigenvalues j - μ) * ⟪b j, w⟫_ℝ = 0 := by linarith
    have hne : hH.eigenvalues j - μ ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hj (hsimple (h.trans hj₀.symm))
    exact (mul_eq_zero.mp hsub).resolve_left hne
  conv_lhs => rw [← b.sum_repr' w]
  exact Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [horth j hj, zero_smul])
    (fun hmem ↦ (hmem (Finset.mem_univ j₀)).elim)

end SimpleEigenspaceBasis

section SymmUnitEigenvector

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]

/-- Canonical Borel-measurable unit eigenvector selector on the Euclidean unit sphere for the
`i`-th ascending symmetrized eigenvalue of `A`, normalizing the first nonzero column of
`symmAdjugateProjector A i` along `(Fintype.equivFin n).symm` via `firstNonzeroUnitVec`. -/
noncomputable def symmUnitEigenvector (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    Metric.sphere (0 : EuclideanSpace ℝ n) 1 :=
  ⟨firstNonzeroUnitVec
      (EuclideanSpace.single ((Fintype.equivFin n).symm ⟨0, Fintype.card_pos⟩) (1 : ℝ))
      (fun k ↦ WithLp.toLp 2 (fun y ↦ symmAdjugateProjector A i y ((Fintype.equivFin n).symm k))),
    mem_sphere_zero_iff_norm.mpr <| norm_firstNonzeroUnitVec (by simp) _⟩

/-- Definitional unfolding of the Euclidean vector underlying `Matrix.symmUnitEigenvector`. -/
theorem symmUnitEigenvector_def (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    (symmUnitEigenvector A i : EuclideanSpace ℝ n) =
      firstNonzeroUnitVec
        (EuclideanSpace.single ((Fintype.equivFin n).symm ⟨0, Fintype.card_pos⟩) (1 : ℝ))
        (fun k ↦
          WithLp.toLp 2 (fun y ↦ symmAdjugateProjector A i y ((Fintype.equivFin n).symm k))) := by
  rfl

/-- `A ↦ symmUnitEigenvector A i` is Borel-measurable from `Matrix n n ℝ` into the Euclidean unit
sphere `Metric.sphere (0 : EuclideanSpace ℝ n) 1`. -/
@[fun_prop]
theorem measurable_symmUnitEigenvector (i : Fin (Fintype.card n)) :
    Measurable (fun A : Matrix n n ℝ ↦ symmUnitEigenvector A i) := by
  refine Measurable.subtype_mk (measurable_firstNonzeroUnitVec _ fun k ↦ ?_)
  exact ((PiLp.continuous_toLp 2 _).comp <| continuous_pi fun y ↦
    (continuous_symmAdjugateProjector i).matrix_elem y ((Fintype.equivFin n).symm k)).measurable

/-- The squared coordinates of `symmUnitEigenvector A i` sum to `1` over `x : n`. -/
theorem sum_sq_symmUnitEigenvector (A : Matrix n n ℝ) (i : Fin (Fintype.card n)) :
    ∑ x : n, ((symmUnitEigenvector A i : EuclideanSpace ℝ n) x) ^ 2 = 1 := by
  have hnorm : ‖(symmUnitEigenvector A i : EuclideanSpace ℝ n)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (symmUnitEigenvector A i).property
  have hsq : ‖(symmUnitEigenvector A i : EuclideanSpace ℝ n)‖ ^ 2 = 1 := by rw [hnorm, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simpa only [Real.norm_eq_abs, sq_abs] using hsq

/-- When `A` is symmetric with simple eigenvalues, `symmUnitEigenvector A i` satisfies the
eigenvalue equation `A *ᵥ φ = λᵢ(A) • φ` for the `i`-th ascending eigenvalue. -/
theorem IsSymm.mulVec_symmUnitEigenvector {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    (i : Fin (Fintype.card n)) :
    A *ᵥ (symmUnitEigenvector A i : EuclideanSpace ℝ n).ofLp =
      (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i •
        (symmUnitEigenvector A i : EuclideanSpace ℝ n).ofLp := by
  let e : Fin (Fintype.card n) ≃ n := (Fintype.equivFin n).symm
  let c : Fin (Fintype.card n) → EuclideanSpace ℝ n :=
    fun k ↦ WithLp.toLp 2 (fun y ↦ symmAdjugateProjector A i y (e k))
  obtain ⟨x, hx⟩ := hA.exists_symmAdjugateProjector_col_ne_zero hsimple i
  have hex : ∃ k : Fin (Fintype.card n), c k ≠ 0 := by
    refine ⟨e.symm x, fun h0 ↦ hx ?_⟩
    simpa only [c, e.apply_symm_apply, WithLp.toLp_eq_zero] using h0
  obtain ⟨k, _, hkeq⟩ := exists_eq_smul_firstNonzeroUnitVec
    (EuclideanSpace.single (e ⟨0, Fintype.card_pos⟩) (1 : ℝ)) hex
  have hofLp : (symmUnitEigenvector A i : EuclideanSpace ℝ n).ofLp =
      ‖c k‖⁻¹ • (fun y ↦ symmAdjugateProjector A i y (e k)) := by
    change (firstNonzeroUnitVec _ c).ofLp = _; rw [hkeq, WithLp.ofLp_smul, WithLp.ofLp_toLp]
  rw [hofLp, mulVec_smul, hA.mulVec_symmAdjugateProjector_col i (e k), smul_comm]

/-- **1D simple-eigenspace spanning**: if `A` is symmetric with simple eigenvalues and
`A *ᵥ v = λᵢ(A) • v`, then `WithLp.toLp 2 v` is a real scalar multiple of
`symmUnitEigenvector A i`. -/
theorem IsSymm.exists_eq_smul_symmUnitEigenvector {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    {i : Fin (Fintype.card n)} {v : n → ℝ}
    (hv : A *ᵥ v = (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • v) :
    ∃ c : ℝ, WithLp.toLp 2 v = c • (symmUnitEigenvector A i : EuclideanSpace ℝ n) := by
  let j₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
  let b₀ : EuclideanSpace ℝ n := (isHermitian_iff_isSymm.mpr hA).eigenvectorBasis j₀
  set α : ℝ := ⟪b₀, (symmUnitEigenvector A i : EuclideanSpace ℝ n)⟫_ℝ
  set β : ℝ := ⟪b₀, WithLp.toLp 2 v⟫_ℝ
  have hu : (symmUnitEigenvector A i : EuclideanSpace ℝ n) = α • b₀ :=
    eq_inner_eigenvectorBasis_smul hA hsimple (hA.mulVec_symmUnitEigenvector hsimple i)
  have hv' : WithLp.toLp 2 v = β • b₀ := eq_inner_eigenvectorBasis_smul hA hsimple hv
  have hnorm_u : ‖(symmUnitEigenvector A i : EuclideanSpace ℝ n)‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (symmUnitEigenvector A i).property
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hu; rw [hu, norm_zero] at hnorm_u; norm_num at hnorm_u
  exact ⟨β * α⁻¹, by rw [hv', hu, smul_smul, mul_assoc, inv_mul_cancel₀ hα_ne, mul_one]⟩

/-- **Unit-sphere simple-eigenspace uniqueness up to `±1`**: for a symmetric matrix `A` with
simple eigenvalues and any `u` on the Euclidean unit sphere, `A *ᵥ u = λᵢ(A) • u` holds iff
`u = symmUnitEigenvector A i` or `u = -symmUnitEigenvector A i`. -/
theorem IsSymm.mulVec_unitSphere_eq_smul_iff {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    (i : Fin (Fintype.card n)) (u : Metric.sphere (0 : EuclideanSpace ℝ n) 1) :
    A *ᵥ (u : EuclideanSpace ℝ n).ofLp =
        (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i • (u : EuclideanSpace ℝ n).ofLp ↔
      u = symmUnitEigenvector A i ∨ u = -symmUnitEigenvector A i := by
  refine ⟨fun hu ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨c, hc⟩ := hA.exists_eq_smul_symmUnitEigenvector hsimple hu
    have hnorm_u : ‖(u : EuclideanSpace ℝ n)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    have hnorm_s : ‖(symmUnitEigenvector A i : EuclideanSpace ℝ n)‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (symmUnitEigenvector A i).property
    have habs : |c| = 1 := by
      have h1 : ‖(u : EuclideanSpace ℝ n)‖ =
          ‖c • (symmUnitEigenvector A i : EuclideanSpace ℝ n)‖ :=
        congrArg norm (by simpa only [WithLp.toLp_ofLp] using hc)
      rwa [hnorm_u, norm_smul, Real.norm_eq_abs, hnorm_s, mul_one, eq_comm] at h1
    rcases abs_eq (by positivity : (0 : ℝ) ≤ 1) |>.mp habs with rfl | rfl
    · exact Or.inl (Subtype.ext (by simpa only [WithLp.toLp_ofLp, one_smul] using hc))
    · refine Or.inr (Subtype.ext ?_)
      rw [coe_neg_sphere]; simpa only [WithLp.toLp_ofLp, neg_one_smul] using hc
  · rcases h with rfl | rfl
    · exact hA.mulVec_symmUnitEigenvector hsimple i
    · rw [coe_neg_sphere, WithLp.ofLp_neg, mulVec_neg,
        hA.mulVec_symmUnitEigenvector hsimple i, smul_neg]

private lemma symmUnitEigenvector_eq_or_neg_eigenvectorBasis {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues)
    (i : Fin (Fintype.card n)) :
    (symmUnitEigenvector A i : EuclideanSpace ℝ n) =
        (isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev) ∨
      (symmUnitEigenvector A i : EuclideanSpace ℝ n) =
        -(isHermitian_iff_isSymm.mpr hA).eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev) := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let j₀ : n := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)) i.rev
  let b : Metric.sphere (0 : EuclideanSpace ℝ n) 1 :=
    ⟨hH.eigenvectorBasis j₀, mem_sphere_zero_iff_norm.mpr (hH.eigenvectorBasis.orthonormal.1 j₀)⟩
  have hb_eig : A *ᵥ (b : EuclideanSpace ℝ n).ofLp =
      hH.eigenvaluesInc i • (b : EuclideanSpace ℝ n).ofLp := by
    have hj₀ : hH.eigenvalues j₀ = hH.eigenvaluesInc i := by
      rw [hH.eigenvalues_apply_equivOfCardEq, ← IsHermitian.eigenvaluesInc_def]
    simpa only [b, hj₀] using hH.mulVec_eigenvectorBasis j₀
  rcases (hA.mulVec_unitSphere_eq_smul_iff hsimple i b).mp hb_eig with hpos | hneg
  · exact Or.inl (congrArg Subtype.val hpos).symm
  · right
    have hval : hH.eigenvectorBasis j₀ = -(symmUnitEigenvector A i : EuclideanSpace ℝ n) := by
      simpa only [b, coe_neg_sphere] using congrArg Subtype.val hneg
    exact neg_eq_iff_eq_neg.mp hval.symm

/-- When `A` is symmetric with simple eigenvalues, the unit eigenvectors `symmUnitEigenvector A i`
form an orthonormal family across `i : Fin (Fintype.card n)`. -/
theorem IsSymm.orthonormal_symmUnitEigenvector {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues) :
    Orthonormal ℝ (fun i : Fin (Fintype.card n) ↦
      (symmUnitEigenvector A i : EuclideanSpace ℝ n)) := by
  let hH := isHermitian_iff_isSymm.mpr hA
  refine ⟨fun i ↦ mem_sphere_zero_iff_norm.mp
      (symmUnitEigenvector A i).property, fun {i j} hij ↦ ?_⟩
  let e : Fin (Fintype.card n) ≃ n := (Fin.revPerm : Equiv.Perm _).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have horth_b : ⟪hH.eigenvectorBasis (e i), hH.eigenvectorBasis (e j)⟫_ℝ = 0 :=
    hH.eigenvectorBasis.orthonormal.2 (e.injective.ne hij)
  rcases symmUnitEigenvector_eq_or_neg_eigenvectorBasis hA hsimple i with hi | hi <;>
    rcases symmUnitEigenvector_eq_or_neg_eigenvectorBasis hA hsimple j with hj | hj <;>
    simpa only [e, Equiv.trans_apply, Fin.revPerm_apply, hi, hj, inner_neg_left, inner_neg_right,
      neg_neg, neg_eq_zero] using horth_b

/-- **Parseval coordinate identity**: when `A` is symmetric with simple eigenvalues, for every
coordinate `x : n`, the squared `x`-entries of `symmUnitEigenvector A i` sum to `1` across all
eigenvalue indices `i : Fin (Fintype.card n)`. -/
theorem IsSymm.sum_sq_symmUnitEigenvector_coord {A : Matrix n n ℝ} (hA : A.IsSymm)
    (hsimple : Function.Injective (isHermitian_iff_isSymm.mpr hA).eigenvalues) (x : n) :
    ∑ i : Fin (Fintype.card n), ((symmUnitEigenvector A i : EuclideanSpace ℝ n) x) ^ 2 = 1 := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let e : Fin (Fintype.card n) ≃ n := (Fin.revPerm : Equiv.Perm _).trans
    (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n)))
  have hterm : ∀ i : Fin (Fintype.card n),
      ((symmUnitEigenvector A i : EuclideanSpace ℝ n) x) ^ 2 =
        (hH.eigenvectorBasis (e i) x) ^ 2 := fun i ↦ by
    rcases symmUnitEigenvector_eq_or_neg_eigenvectorBasis hA hsimple i with hi | hi <;>
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, hi, PiLp.neg_apply, neg_sq]
  simp_rw [hterm]
  rw [Equiv.sum_comp e fun j ↦ (hH.eigenvectorBasis j x) ^ 2]
  let δx : EuclideanSpace ℝ n := EuclideanSpace.single x (1 : ℝ)
  have hinner : ∀ j : n, (hH.eigenvectorBasis j x) ^ 2 =
      ‖⟪hH.eigenvectorBasis j, δx⟫_ℝ‖ ^ 2 := fun j ↦ by
    rw [show ⟪hH.eigenvectorBasis j, δx⟫_ℝ = hH.eigenvectorBasis j x by
      simp [δx, EuclideanSpace.inner_single_right], Real.norm_eq_abs, sq_abs]
  simp_rw [hinner]
  rw [hH.eigenvectorBasis.sum_sq_norm_inner_right δx]; simp [δx]

end SymmUnitEigenvector

/-! ### 4. Concrete Non-Diagonal `Fin 2` Witness -/

section FinTwoWitness

/-- Concrete non-diagonal real symmetric `2 × 2` witness matrix
`![![1 / 2, 1 / 5], ![1 / 5, 1 / 2]]` with simple eigenvalues `3 / 10` and `7 / 10`. -/
noncomputable def symmFinTwoWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![(1 / 2 : ℝ), 1 / 5], ![1 / 5, 1 / 2]]

/-- Definitional unfolding of `Matrix.symmFinTwoWitness`. -/
theorem symmFinTwoWitness_def :
    symmFinTwoWitness = Matrix.of ![![(1 / 2 : ℝ), 1 / 5], ![1 / 5, 1 / 2]] := by rfl

/-- `Matrix.symmFinTwoWitness` has nonzero off-diagonal entry `1 / 5`. -/
theorem symmFinTwoWitness_zero_one_ne_zero : symmFinTwoWitness 0 1 ≠ 0 := by
  simp [symmFinTwoWitness_def]

/-- `Matrix.symmFinTwoWitness` is symmetric. -/
theorem isSymm_symmFinTwoWitness : symmFinTwoWitness.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmFinTwoWitness_def]

private lemma exists_eigenvaluesInc_eq_of_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) {v : n → ℝ} (hv0 : v ≠ 0) {μ : ℝ}
    (hv : A *ᵥ v = μ • v) :
    ∃ i : Fin (Fintype.card n), (isHermitian_iff_isSymm.mpr hA).eigenvaluesInc i = μ := by
  let hH := isHermitian_iff_isSymm.mpr hA
  let b := hH.eigenvectorBasis
  let w : EuclideanSpace ℝ n := WithLp.toLp 2 v
  have hw0 : w ≠ 0 := by simpa only [w, ne_eq, WithLp.toLp_eq_zero] using hv0
  have hex_j : ∃ j : n, ⟪b j, w⟫_ℝ ≠ 0 := by
    by_contra! hall
    have hw_sum := b.sum_repr' w
    simp only [hall, zero_smul, Finset.sum_const_zero] at hw_sum
    exact hw0 hw_sum.symm
  obtain ⟨j, hj⟩ := hex_j
  have hsymm_op : A.toEuclideanLin.IsSymmetric := isSymmetric_toEuclideanLin_iff.mpr hH
  have hAw : A.toEuclideanLin w = μ • w := by
    apply WithLp.ofLp_injective 2
    simpa only [w, toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using hv
  have hAbj : A.toEuclideanLin (b j) = hH.eigenvalues j • b j := by
    apply WithLp.ofLp_injective 2
    simpa only [toLpLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
      hH.mulVec_eigenvectorBasis j
  have heq_inner : hH.eigenvalues j * ⟪b j, w⟫_ℝ = μ * ⟪b j, w⟫_ℝ := by
    calc hH.eigenvalues j * ⟪b j, w⟫_ℝ
        = ⟪hH.eigenvalues j • b j, w⟫_ℝ := (real_inner_smul_left _ _ _).symm
      _ = ⟪A.toEuclideanLin (b j), w⟫_ℝ := by rw [hAbj]
      _ = ⟪b j, A.toEuclideanLin w⟫_ℝ := hsymm_op (b j) w
      _ = ⟪b j, μ • w⟫_ℝ := by rw [hAw]
      _ = μ * ⟪b j, w⟫_ℝ := real_inner_smul_right _ _ _
  have hval : hH.eigenvalues j = μ := mul_right_cancel₀ hj heq_inner
  let k : Fin (Fintype.card n) :=
    ((Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))).symm j).rev
  refine ⟨k, ?_⟩
  rw [IsHermitian.eigenvaluesInc_def, ← hH.eigenvalues_apply_equivOfCardEq]
  simpa only [k, Fin.rev_rev, Equiv.apply_symm_apply] using hval

private lemma exists_symmFinTwoWitness_eigenvaluesInc :
    (∃ i₀, (isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness).eigenvaluesInc i₀ = 3 / 10) ∧
    (∃ i₁, (isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness).eigenvaluesInc i₁ = 7 / 10) := by
  have hv0 : (![(1 : ℝ), -1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hv : symmFinTwoWitness *ᵥ ![(1 : ℝ), -1] = (3 / 10 : ℝ) • ![(1 : ℝ), -1] := by
    ext k; fin_cases k <;> simp [symmFinTwoWitness_def, mulVec, dotProduct] <;> norm_num
  have hw0 : (![(1 : ℝ), 1] : Fin 2 → ℝ) ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0; norm_num at h0
  have hw : symmFinTwoWitness *ᵥ ![(1 : ℝ), 1] = (7 / 10 : ℝ) • ![(1 : ℝ), 1] := by
    ext k; fin_cases k <;> simp [symmFinTwoWitness_def, mulVec, dotProduct] <;> norm_num
  exact ⟨exists_eigenvaluesInc_eq_of_mulVec isSymm_symmFinTwoWitness hv0 hv,
    exists_eigenvaluesInc_eq_of_mulVec isSymm_symmFinTwoWitness hw0 hw⟩

/-- The smaller eigenvalue of `Matrix.symmFinTwoWitness` is `3 / 10`. -/
theorem eigenvaluesInc_symmFinTwoWitness_zero :
    (isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness).eigenvaluesInc 0 = 3 / 10 := by
  obtain ⟨⟨i₀, hi₀⟩, ⟨i₁, hi₁⟩⟩ := exists_symmFinTwoWitness_eigenvaluesInc
  have hmono := (isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness).eigenvaluesInc_mono
  have hi₀_eq : i₀ = 0 := by
    fin_cases i₀
    · rfl
    · have hle := hmono (Fin.le_def.mpr (Nat.le_of_lt_succ i₁.isLt) : i₁ ≤ ⟨1, by decide⟩)
      linarith
  exact hi₀_eq ▸ hi₀

/-- The larger eigenvalue of `Matrix.symmFinTwoWitness` is `7 / 10`. -/
theorem eigenvaluesInc_symmFinTwoWitness_one :
    (isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness).eigenvaluesInc 1 = 7 / 10 := by
  let hH := isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness
  obtain ⟨_, ⟨i₁, hi₁⟩⟩ := exists_symmFinTwoWitness_eigenvaluesInc
  have h0 : hH.eigenvaluesInc 0 = 3 / 10 := eigenvaluesInc_symmFinTwoWitness_zero
  have hi₁_eq : i₁ = 1 := by
    fin_cases i₁
    · change hH.eigenvaluesInc 0 = 7 / 10 at hi₁; linarith
    · rfl
  exact hi₁_eq ▸ hi₁

/-- `Matrix.symmFinTwoWitness` has simple (injective) eigenvalues. -/
theorem injective_eigenvalues_symmFinTwoWitness :
    Function.Injective (isHermitian_iff_isSymm.mpr isSymm_symmFinTwoWitness).eigenvalues := by
  rw [isSymm_symmFinTwoWitness.injective_eigenvalues_iff_strictMono_eigenvaluesInc]
  intro a b hab
  have ha : a = 0 := by fin_cases a <;> [rfl; (fin_cases b <;> simp at hab)]
  have hb : b = 1 := by subst ha; fin_cases b <;> [simp at hab; rfl]
  subst ha hb
  rw [eigenvaluesInc_symmFinTwoWitness_zero, eigenvaluesInc_symmFinTwoWitness_one]; norm_num

/-- Exact adjugate projector of `Matrix.symmFinTwoWitness` at its smaller eigenvalue `3 / 10`. -/
theorem symmAdjugateProjector_symmFinTwoWitness_zero :
    symmAdjugateProjector symmFinTwoWitness 0 =
      Matrix.of ![![(-1 / 5 : ℝ), 1 / 5], ![1 / 5, -1 / 5]] := by
  rw [isSymm_symmFinTwoWitness.symmAdjugateProjector_eq 0,
    eigenvaluesInc_symmFinTwoWitness_zero, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmFinTwoWitness_def] <;> norm_num

/-- Exact adjugate projector of `Matrix.symmFinTwoWitness` at its larger eigenvalue `7 / 10`. -/
theorem symmAdjugateProjector_symmFinTwoWitness_one :
    symmAdjugateProjector symmFinTwoWitness 1 =
      Matrix.of ![![(1 / 5 : ℝ), 1 / 5], ![1 / 5, 1 / 5]] := by
  rw [isSymm_symmFinTwoWitness.symmAdjugateProjector_eq 1,
    eigenvaluesInc_symmFinTwoWitness_one, Matrix.adjugate_fin_two]
  ext i j; fin_cases i <;> fin_cases j <;> simp [symmFinTwoWitness_def] <;> norm_num

/-- Canonical unit eigenvector of `Matrix.symmFinTwoWitness` at eigenvalue `3 / 10` equals
`±(Real.sqrt 2)⁻¹ • (-1, 1)` (with `+` when the fixed enumeration starts at `0`, `-` at `1`). -/
theorem symmUnitEigenvector_symmFinTwoWitness_zero :
    (symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)) =
        (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-1, 1] ∨
      (symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)) =
        -((Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![-1, 1]) := by
  let j : Fin 2 := (Fintype.equivFin (Fin 2)).symm ⟨0, Fintype.card_pos⟩
  have hj01 : j = 0 ∨ j = 1 := by
    rcases j with ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun y ↦
      symmAdjugateProjector symmFinTwoWitness 0 y ((Fintype.equivFin (Fin 2)).symm k))
  let c0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun y ↦ symmAdjugateProjector symmFinTwoWitness 0 y j)
  have hc0_eq : c 0 = c0 := rfl
  have hc0_ne : c0 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    rcases hj01 with hj | hj <;>
      simp [c0, hj, symmAdjugateProjector_symmFinTwoWitness_zero] at hv
  have hdef : (symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)) =
      firstNonzeroUnitVec
        (EuclideanSpace.single ((Fintype.equivFin (Fin 2)).symm ⟨0, Fintype.card_pos⟩) 1) c :=
    symmUnitEigenvector_def symmFinTwoWitness 0
  have hvec : (symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)) =
      ‖c0‖⁻¹ • c0 := by
    rw [hdef, firstNonzeroUnitVec_succ, hc0_eq]; split_ifs with h
    · exact (hc0_ne h).elim
    · rfl
  have hnorm_sq : ‖c0‖ ^ 2 = 2 / 25 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    rcases hj01 with hj | hj <;>
      simp [c0, hj, symmAdjugateProjector_symmFinTwoWitness_zero] <;> norm_num
  have hnorm : ‖c0‖ = Real.sqrt 2 / 5 := by
    have hsqrt := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt
  rw [hvec, hnorm]
  rcases hj01 with hj | hj
  · left
    ext y; fin_cases y <;>
      simp [c0, hj, symmAdjugateProjector_symmFinTwoWitness_zero] <;> ring
  · right
    ext y; fin_cases y <;>
      simp [c0, hj, symmAdjugateProjector_symmFinTwoWitness_zero] <;> ring

/-- Canonical unit eigenvector of `Matrix.symmFinTwoWitness` at eigenvalue `7 / 10` equals
`(Real.sqrt 2)⁻¹ • (1, 1)` independently of the underlying coordinate enumeration. -/
theorem symmUnitEigenvector_symmFinTwoWitness_one :
    (symmUnitEigenvector symmFinTwoWitness 1 : EuclideanSpace ℝ (Fin 2)) =
      (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 1] := by
  let j : Fin 2 := (Fintype.equivFin (Fin 2)).symm ⟨0, Fintype.card_pos⟩
  have hj01 : j = 0 ∨ j = 1 := by
    rcases j with ⟨_ | _ | k, hk⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · omega
  let c : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
    WithLp.toLp 2 (fun y ↦
      symmAdjugateProjector symmFinTwoWitness 1 y ((Fintype.equivFin (Fin 2)).symm k))
  let c0 : EuclideanSpace ℝ (Fin 2) :=
    WithLp.toLp 2 (fun y ↦ symmAdjugateProjector symmFinTwoWitness 1 y j)
  have hc0_0 : c 0 = c0 := rfl
  have hc0_eq : c0 = WithLp.toLp 2 ![1 / 5, 1 / 5] := by
    ext y; rcases hj01 with hj | hj <;> fin_cases y <;>
      simp [c0, hj, symmAdjugateProjector_symmFinTwoWitness_one]
  have hc0_ne : c0 ≠ 0 := fun h0 ↦ by
    have hv := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 0) h0
    simp [hc0_eq] at hv
  have hdef : (symmUnitEigenvector symmFinTwoWitness 1 : EuclideanSpace ℝ (Fin 2)) =
      firstNonzeroUnitVec
        (EuclideanSpace.single ((Fintype.equivFin (Fin 2)).symm ⟨0, Fintype.card_pos⟩) 1) c :=
    symmUnitEigenvector_def symmFinTwoWitness 1
  have hvec : (symmUnitEigenvector symmFinTwoWitness 1 : EuclideanSpace ℝ (Fin 2)) =
      ‖c0‖⁻¹ • c0 := by
    rw [hdef, firstNonzeroUnitVec_succ, hc0_0]; split_ifs with h
    · exact (hc0_ne h).elim
    · rfl
  have hnorm_sq : ‖c0‖ ^ 2 = 2 / 25 := by
    rw [hc0_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp; norm_num
  have hnorm : ‖c0‖ = Real.sqrt 2 / 5 := by
    have hsqrt := congrArg Real.sqrt hnorm_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by positivity),
      show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at hsqrt
    exact hsqrt
  rw [hvec, hnorm]; ext y; fin_cases y <;> simp [hc0_eq] <;> ring

/-- `symmUnitEigenvector symmFinTwoWitness 0` is a unit eigenvector of `symmFinTwoWitness` with
eigenvalue `3 / 10`. -/
theorem mulVec_symmUnitEigenvector_symmFinTwoWitness_zero :
    symmFinTwoWitness *ᵥ
        (symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)).ofLp =
      (3 / 10 : ℝ) •
        (symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)).ofLp := by
  simpa only [eigenvaluesInc_symmFinTwoWitness_zero] using
    isSymm_symmFinTwoWitness.mulVec_symmUnitEigenvector
      injective_eigenvalues_symmFinTwoWitness 0

/-- `symmUnitEigenvector symmFinTwoWitness 1` is a unit eigenvector of `symmFinTwoWitness` with
eigenvalue `7 / 10`. -/
theorem mulVec_symmUnitEigenvector_symmFinTwoWitness_one :
    symmFinTwoWitness *ᵥ
        (symmUnitEigenvector symmFinTwoWitness 1 : EuclideanSpace ℝ (Fin 2)).ofLp =
      (7 / 10 : ℝ) •
        (symmUnitEigenvector symmFinTwoWitness 1 : EuclideanSpace ℝ (Fin 2)).ofLp := by
  simpa only [eigenvaluesInc_symmFinTwoWitness_one] using
    isSymm_symmFinTwoWitness.mulVec_symmUnitEigenvector
      injective_eigenvalues_symmFinTwoWitness 1

/-- Coordinate Parseval identity for `Matrix.symmFinTwoWitness`: at both sites `x ∈ Fin 2`, the
squared coordinates of the two unit eigenvectors sum to `1`. -/
theorem sum_sq_symmUnitEigenvector_symmFinTwoWitness (x : Fin 2) :
    ((symmUnitEigenvector symmFinTwoWitness 0 : EuclideanSpace ℝ (Fin 2)) x) ^ 2 +
      ((symmUnitEigenvector symmFinTwoWitness 1 : EuclideanSpace ℝ (Fin 2)) x) ^ 2 = 1 := by
  have hsum := isSymm_symmFinTwoWitness.sum_sq_symmUnitEigenvector_coord
    injective_eigenvalues_symmFinTwoWitness x
  change ∑ i : Fin 2,
      ((symmUnitEigenvector symmFinTwoWitness i : EuclideanSpace ℝ (Fin 2)) x) ^ 2 = 1 at hsum
  rwa [Fin.sum_univ_two] at hsum

end FinTwoWitness

end Matrix
