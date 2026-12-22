module

public import PaperLib.Analysis.InnerProductSpace.RankOneUnitaryGenerator.Defs
public import PaperLib.LinearAlgebra.QuantumInformation.TangentLieAlgebra
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Lie.Subalgebra
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Finite-Dimensional Lie Algebra Basis for Rank-One Unitary Generators

Establishes the real Lie algebra isomorphism between anti-Hermitian continuous linear operators
on a finite-dimensional complex inner product space and
`QuantumInformation.skewHermitianLieSubalgebra`, constructs an explicit `n ^ 2`-element real basis
of elementary rank-one difference generators `unitaryGenerator`, and proves that these generators
span `unitaryLieSubmodule H`.

## Main declarations

- `InnerProductSpace.unitaryLieSubalgebraEquivSkewHermitian`: Lie algebra isomorphism
  `unitaryLieSubalgebra H ≃ₗ⁅ℝ⁆ QuantumInformation.skewHermitianLieSubalgebra n`.
- `InnerProductSpace.unitaryLieBasis`: explicit `Fin n × Fin n` basis of `unitaryLieSubmodule H`
  consisting of elementary generators `unitaryGenerator`.
- `InnerProductSpace.finrank_unitaryLieSubmodule`: `finrank ℝ (unitaryLieSubmodule H) = dim H ^ 2`.
- `InnerProductSpace.span_unitaryGenerator_eq_top`: elementary generators span
  `unitaryLieSubmodule H`.

## Formalization notes

None.

## References

* Peter T. J. Bradshaw, Marcus Gouveia, Jonte R. Hance, *How to unitarily map between any two
  pure states with a single closed-form exponential*, arXiv:2604.16285 (2026) (source licensed
  under CC BY 4.0).
-/

public section

namespace InnerProductSpace

open scoped ComplexConjugate Matrix

section FiniteDimLieAlgebra

/-- Scoped Lie ring structure on square complex matrices via the matrix commutator. -/
scoped instance instLieRingMatrix (m : Type*) [Fintype m] [DecidableEq m] :
    LieRing (Matrix m m ℂ) :=
  LieRing.ofAssociativeRing

/-- Scoped real Lie algebra structure on square complex matrices. -/
noncomputable scoped instance instLieAlgebraMatrix (m : Type*) [Fintype m] [DecidableEq m] :
    LieAlgebra ℝ (Matrix m m ℂ) :=
  LieAlgebra.ofAssociativeAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private noncomputable def clmToMatrixLieEquiv {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ H) :
    (H →L[ℂ] H) ≃ₗ⁅ℝ⁆ Matrix (Fin n) (Fin n) ℂ :=
  let : FiniteDimensional ℂ H := e.toBasis.finiteDimensional_of_finite
  { toFun := fun T ↦ LinearMap.toMatrixOrthonormal e T.toLinearMap
    invFun := fun A ↦ ((LinearMap.toMatrixOrthonormal e).symm A).toContinuousLinearMap
    map_add' := fun _ _ ↦ by simp only [ContinuousLinearMap.toLinearMap_add, map_add]
    map_smul' := fun r T ↦ by
      have hsmul : (r • T).toLinearMap = (r : ℂ) • T.toLinearMap := by ext x; simp
      rw [hsmul, map_smul, RingHom.id_apply]; ext i j; simp
    map_lie' := fun {T₁ T₂} ↦ by
      have hcomp : ∀ S T : H →L[ℂ] H,
          (S.comp T).toLinearMap = S.toLinearMap * T.toLinearMap := fun _ _ ↦ rfl
      rw [coe_unitaryLieSubalgebra_bracket, ContinuousLinearMap.toLinearMap_sub,
        hcomp T₁ T₂, hcomp T₂ T₁, map_sub, map_mul, map_mul,
        LieRing.of_associative_ring_bracket]
    left_inv := fun T ↦ by ext x; simp
    right_inv := fun A ↦ by simp }

private lemma isAntiHermitian_iff_conjTranspose_toMatrixOrthonormal {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) (T : H →L[ℂ] H) :
    IsAntiHermitian T ↔ (clmToMatrixLieEquiv e T)ᴴ = -clmToMatrixLieEquiv e T := by
  let : FiniteDimensional ℂ H := e.toBasis.finiteDimensional_of_finite
  have hentry : ∀ i j : Fin n, clmToMatrixLieEquiv e T i j = ⟪e i, T (e j)⟫_ℂ := fun i j ↦
    LinearMap.toMatrixOrthonormal_apply_apply e T.toLinearMap i j
  rw [isAntiHermitian_def]
  constructor
  · intro hT; ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, hentry, Complex.star_def,
      inner_conj_symm, hT (e i) (e j)]
  · intro hM x y
    have hbasis : ∀ i j : Fin n, ⟪T (e i), e j⟫_ℂ = -⟪e i, T (e j)⟫_ℂ := fun i j ↦ by
      have hij := congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M i j) hM
      simpa only [Matrix.conjTranspose_apply, Matrix.neg_apply, hentry, Complex.star_def,
        inner_conj_symm] using hij
    rw [← e.sum_repr x, ← e.sum_repr y]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      hbasis, mul_neg, Finset.sum_neg_distrib]

/-- Real Lie algebra isomorphism between anti-Hermitian operators on `H` and skew-Hermitian
`n × n` complex matrices with respect to an orthonormal basis `e`. -/
noncomputable def unitaryLieSubalgebraEquivSkewHermitian {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) :
    unitaryLieSubalgebra H ≃ₗ⁅ℝ⁆ QuantumInformation.skewHermitianLieSubalgebra n :=
  LieEquiv.ofSubalgebras (unitaryLieSubalgebra H) (QuantumInformation.skewHermitianLieSubalgebra n)
    (clmToMatrixLieEquiv e) <| by
    ext A
    simp only [LieSubalgebra.mem_map_submodule, Submodule.mem_map_equiv,
      LieSubalgebra.mem_toSubmodule, mem_unitaryLieSubalgebra_iff,
      QuantumInformation.mem_skewHermitianLieSubalgebra_iff]
    change IsAntiHermitian ((clmToMatrixLieEquiv e).symm A) ↔ Aᴴ = -A
    rw [isAntiHermitian_iff_conjTranspose_toMatrixOrthonormal e,
      (clmToMatrixLieEquiv e).apply_symm_apply]

/-- Matrix entries under `unitaryLieSubalgebraEquivSkewHermitian e`. -/
@[simp]
theorem unitaryLieSubalgebraEquivSkewHermitian_apply {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) (T : unitaryLieSubalgebra H) (i j : Fin n) :
    ((unitaryLieSubalgebraEquivSkewHermitian e T : Matrix (Fin n) (Fin n) ℂ) i j) =
      ⟪e i, (T : H →L[ℂ] H) (e j)⟫_ℂ := by
  let : FiniteDimensional ℂ H := e.toBasis.finiteDimensional_of_finite
  change (clmToMatrixLieEquiv e (T : H →L[ℂ] H)) i j = ⟪e i, (T : H →L[ℂ] H) (e j)⟫_ℂ
  exact LinearMap.toMatrixOrthonormal_apply_apply e (T : H →L[ℂ] H).toLinearMap i j

private noncomputable def skewHermitianEquivFun (n : ℕ) :
    QuantumInformation.skewHermitianLieSubalgebra n ≃ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun A p :=
    if p.1 < p.2 then (A.val p.1 p.2).re
    else if p.2 < p.1 then -(A.val p.1 p.2).im
    else -(A.val p.1 p.1).im / 2
  invFun f :=
    ⟨Matrix.of fun r s ↦
        if r < s then (f (r, s) : ℂ) - Complex.I * (f (s, r) : ℂ)
        else if s < r then -(f (s, r) : ℂ) - Complex.I * (f (r, s) : ℂ)
        else -2 * Complex.I * (f (r, r) : ℂ), by
      rw [QuantumInformation.mem_skewHermitianLieSubalgebra_iff]
      ext r s
      simp only [Matrix.conjTranspose_apply, Matrix.neg_apply, Matrix.of_apply,
        Complex.star_def]
      rcases lt_trichotomy r s with hrs | rfl | hsr
      · have hnot : ¬ (s < r) := hrs.asymm
        simp only [hrs, hnot, ↓reduceIte, map_sub, map_mul, map_neg, Complex.conj_ofReal,
          Complex.conj_I]
        ring
      · simp only [lt_irrefl, ↓reduceIte, map_mul, map_neg, map_ofNat, Complex.conj_I,
          Complex.conj_ofReal]
        ring
      · have hnot : ¬ (r < s) := hsr.asymm
        simp only [hsr, hnot, ↓reduceIte, map_sub, map_mul, Complex.conj_ofReal,
          Complex.conj_I]
        ring⟩
  map_add' A B := by
    ext ⟨j, k⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · simp [hjk]
    · simp only [lt_irrefl, ↓reduceIte, AddMemClass.coe_add, Matrix.add_apply, Complex.add_im,
        Pi.add_apply]
      ring
    · have hnot : ¬ (j < k) := hkj.asymm
      simp [hkj, hnot]
      ring
  map_smul' c A := by
    ext ⟨j, k⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · simp [hjk, Complex.real_smul]
    · simp only [lt_irrefl, ↓reduceIte, RingHom.id_apply, SetLike.val_smul, Matrix.smul_apply,
        Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        add_zero, Pi.smul_apply, smul_eq_mul]
      ring
    · have hnot : ¬ (j < k) := hkj.asymm
      simp [hkj, hnot, Complex.real_smul]
  left_inv A := by
    ext r s
    have hA : A.valᴴ = -A.val := QuantumInformation.mem_skewHermitianLieSubalgebra_iff.mp A.property
    have hsr : starRingEnd ℂ (A.val s r) = -A.val r s :=
      congrArg (fun M : Matrix (Fin n) (Fin n) ℂ ↦ M r s) hA
    have hre : (A.val s r).re = -(A.val r s).re := by
      have := congrArg Complex.re hsr
      simpa using this
    have him : (A.val s r).im = (A.val r s).im := by
      have := congrArg Complex.im hsr
      simp only [Complex.conj_im, Complex.neg_im, neg_inj] at this
      exact this
    rcases lt_trichotomy r s with hrs | rfl | hrs
    · have hnot : ¬ (s < r) := hrs.asymm
      apply Complex.ext
      · simp [hrs, hnot]
      · simp [hrs, hnot, him]
    · have hrr : (A.val r r).re = 0 := by linarith
      apply Complex.ext
      · simp [hrr]
      · simp
        ring
    · have hnot : ¬ (r < s) := hrs.asymm
      apply Complex.ext
      · simp [hrs, hnot, hre]
      · simp [hrs, hnot]
  right_inv f := by
    ext ⟨j, k⟩
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · simp [hjk]
    · simp
    · have hnot : ¬ (j < k) := hkj.asymm
      simp [hkj, hnot]

private noncomputable def skewHermitianBasis (n : ℕ) :
    Module.Basis (Fin n × Fin n) ℝ (QuantumInformation.skewHermitianLieSubalgebra n) :=
  Module.Basis.ofEquivFun (skewHermitianEquivFun n)

private noncomputable def unitaryLieSubmoduleEquivSkewHermitian {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) :
    unitaryLieSubmodule H ≃ₗ[ℝ] QuantumInformation.skewHermitianLieSubalgebra n :=
  have hsub : unitaryLieSubmodule H = (unitaryLieSubalgebra H).toSubmodule := by
    ext T
    simp
  (LinearEquiv.ofEq _ _ hsub).trans (unitaryLieSubalgebraEquivSkewHermitian e).toLinearEquiv

/-- Explicit `ℝ`-basis of `unitaryLieSubmodule H` indexed by `Fin n × Fin n`, where every basis
vector is an elementary unitary generator `t(a; b)`. -/
noncomputable def unitaryLieBasis {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ H) :
    Module.Basis (Fin n × Fin n) ℝ (unitaryLieSubmodule H) :=
  (skewHermitianBasis n).map (unitaryLieSubmoduleEquivSkewHermitian e).symm

@[simp]
theorem unitaryLieBasis_apply {n : ℕ} (e : OrthonormalBasis (Fin n) ℂ H) (p : Fin n × Fin n) :
    (unitaryLieBasis e p : H →L[ℂ] H) =
      if p.1 < p.2 then unitaryGenerator (e p.2) (e p.1)
      else if p.2 < p.1 then unitaryGenerator (Complex.I • e p.1) (e p.2)
      else unitaryGenerator (Complex.I • e p.1) (e p.1) := by
  let : FiniteDimensional ℂ H := e.toBasis.finiteDimensional_of_finite
  obtain ⟨j, k⟩ := p
  dsimp only
  have hinj : Function.Injective (fun T : H →L[ℂ] H ↦
      LinearMap.toMatrixOrthonormal e T.toLinearMap) := by
    intro S T hST
    have hlin : S.toLinearMap = T.toLinearMap := (LinearMap.toMatrixOrthonormal e).injective hST
    ext x
    exact congrArg (fun f : H →ₗ[ℂ] H ↦ f x) hlin
  refine hinj ?_
  dsimp only
  have hbasisMat : LinearMap.toMatrixOrthonormal e
      ((unitaryLieBasis e (j, k) : unitaryLieSubmodule H) : H →L[ℂ] H).toLinearMap =
      ((skewHermitianBasis n (j, k) : QuantumInformation.skewHermitianLieSubalgebra n) :
        Matrix (Fin n) (Fin n) ℂ) := by
    change clmToMatrixLieEquiv e
        ((unitaryLieSubmoduleEquivSkewHermitian e).symm (skewHermitianBasis n (j, k)) :
          H →L[ℂ] H) = _
    have hcompat : ∀ x : unitaryLieSubmodule H,
        (unitaryLieSubmoduleEquivSkewHermitian e x : Matrix (Fin n) (Fin n) ℂ) =
          clmToMatrixLieEquiv e (x : H →L[ℂ] H) := fun _ ↦ rfl
    have := hcompat ((unitaryLieSubmoduleEquivSkewHermitian e).symm (skewHermitianBasis n (j, k)))
    simpa using this.symm
  rw [hbasisMat, skewHermitianBasis, Module.Basis.coe_ofEquivFun]
  dsimp only
  ext r s
  have hgen (a b : H) :
      (LinearMap.toMatrixOrthonormal e (unitaryGenerator a b).toLinearMap) r s =
        ⟪a, e s⟫_ℂ * ⟪e r, b⟫_ℂ - ⟪b, e s⟫_ℂ * ⟪e r, a⟫_ℂ := by
    rw [LinearMap.toMatrixOrthonormal_apply_apply]
    change ⟪e r, unitaryGenerator a b (e s)⟫_ℂ = _
    simp only [unitaryGenerator_apply, inner_sub_right, inner_smul_right]
  simp only [skewHermitianEquivFun, LinearEquiv.coe_symm_mk, Matrix.of_apply]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · simp only [hjk, ↓reduceIte]
    rw [hgen (e k) (e j)]
    by_cases h1 : r = j ∧ s = k
    · rcases h1 with ⟨hr, hs⟩
      rw [hr, hs]
      have hne : (k, j) ≠ (j, k) := fun h ↦ hjk.ne' (Prod.mk.inj h).1
      simp [hjk, hne, hjk.ne, e.inner_eq_ite]
    · by_cases h2 : r = k ∧ s = j
      · rcases h2 with ⟨hr, hs⟩
        rw [hr, hs]
        have hnot : ¬ (k < j) := hjk.asymm
        have hne : (k, j) ≠ (j, k) := fun h ↦ hjk.ne' (Prod.mk.inj h).1
        simp [hjk, hnot, hne, hjk.ne.symm, e.inner_eq_ite]
      · have hl1 : ⟪e k, e s⟫_ℂ * ⟪e r, e j⟫_ℂ = 0 := by
          by_cases hks : k = s
          · have hrj : r ≠ j := fun hr ↦ h1 ⟨hr, hks.symm⟩
            simp [e.inner_eq_ite, hrj]
          · simp [e.inner_eq_ite, hks]
        have hl2 : ⟪e j, e s⟫_ℂ * ⟪e r, e k⟫_ℂ = 0 := by
          by_cases hjs : j = s
          · have hrk : r ≠ k := fun hr ↦ h2 ⟨hr, hjs.symm⟩
            simp [e.inner_eq_ite, hrk]
          · simp [e.inner_eq_ite, hjs]
        have hne1 : (r, s) ≠ (j, k) := fun h ↦ h1 (Prod.mk.inj h)
        have hne2 : (s, r) ≠ (j, k) :=
          fun h ↦ h2 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
        by_cases hrs : r < s
        · simp [hrs, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, hl1, hl2]
        · by_cases hsr : s < r
          · simp [hrs, hsr, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, hl1, hl2]
          · have heq : r = s := le_antisymm (not_lt.mp hsr) (not_lt.mp hrs)
            rw [← heq] at hne1
            simp [hrs, hsr, Pi.single_eq_of_ne hne1, hl1, hl2]
  · simp only [lt_irrefl, ↓reduceIte]
    rw [hgen (Complex.I • e j) (e j)]
    by_cases h1 : r = j ∧ s = j
    · rcases h1 with ⟨hr, hs⟩
      rw [hr, hs]
      simp [inner_smul_left, inner_smul_right, Complex.conj_I]
      ring
    · have hlhs : ⟪Complex.I • e j, e s⟫_ℂ * ⟪e r, e j⟫_ℂ -
          ⟪e j, e s⟫_ℂ * ⟪e r, Complex.I • e j⟫_ℂ = 0 := by
        by_cases hrj : r = j
        · have hsj : s ≠ j := fun hs ↦ h1 ⟨hrj, hs⟩
          simp [inner_smul_left, inner_smul_right, e.inner_eq_ite, hsj.symm]
        · simp [inner_smul_left, inner_smul_right, e.inner_eq_ite, hrj]
      have hne1 : (r, s) ≠ (j, j) := fun h ↦ h1 (Prod.mk.inj h)
      have hne2 : (s, r) ≠ (j, j) :=
        fun h ↦ h1 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
      by_cases hrs : r < s
      · simp [hrs, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, hlhs]
      · by_cases hsr : s < r
        · simp [hrs, hsr, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, hlhs]
        · have heq : r = s := le_antisymm (not_lt.mp hsr) (not_lt.mp hrs)
          rw [← heq] at hne1
          simp [hrs, hsr, Pi.single_eq_of_ne hne1, hlhs]
  · have hnot : ¬ (j < k) := hkj.asymm
    simp only [hkj, hnot, ↓reduceIte]
    rw [hgen (Complex.I • e j) (e k)]
    by_cases h1 : r = k ∧ s = j
    · rcases h1 with ⟨hr, hs⟩
      rw [hr, hs]
      have hne : (k, j) ≠ (j, k) := fun h ↦ hkj.ne (Prod.mk.inj h).1
      simp [hkj, hne, hkj.ne, inner_smul_left, inner_smul_right, Complex.conj_I, e.inner_eq_ite]
    · by_cases h2 : r = j ∧ s = k
      · rcases h2 with ⟨hr, hs⟩
        rw [hr, hs]
        have hne : (k, j) ≠ (j, k) := fun h ↦ hkj.ne (Prod.mk.inj h).1
        simp [hkj, hnot, hne, hkj.ne.symm, inner_smul_left, inner_smul_right,
          Complex.conj_I, e.inner_eq_ite]
      · have hl1 : ⟪Complex.I • e j, e s⟫_ℂ * ⟪e r, e k⟫_ℂ = 0 := by
          by_cases hjs : j = s
          · have hrk : r ≠ k := fun hr ↦ h1 ⟨hr, hjs.symm⟩
            simp [inner_smul_left, e.inner_eq_ite, hrk]
          · simp [inner_smul_left, e.inner_eq_ite, hjs]
        have hl2 : ⟪e k, e s⟫_ℂ * ⟪e r, Complex.I • e j⟫_ℂ = 0 := by
          by_cases hks : k = s
          · have hrj : r ≠ j := fun hr ↦ h2 ⟨hr, hks.symm⟩
            simp [inner_smul_right, e.inner_eq_ite, hrj]
          · simp [inner_smul_right, e.inner_eq_ite, hks]
        have hne1 : (r, s) ≠ (j, k) := fun h ↦ h2 (Prod.mk.inj h)
        have hne2 : (s, r) ≠ (j, k) :=
          fun h ↦ h1 ⟨(Prod.mk.inj h).2, (Prod.mk.inj h).1⟩
        by_cases hrs : r < s
        · simp [hrs, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, hl1, hl2]
        · by_cases hsr : s < r
          · simp [hrs, hsr, Pi.single_eq_of_ne hne1, Pi.single_eq_of_ne hne2, hl1, hl2]
          · have heq : r = s := le_antisymm (not_lt.mp hsr) (not_lt.mp hrs)
            rw [← heq] at hne1
            simp [hrs, hsr, Pi.single_eq_of_ne hne1, hl1, hl2]

/-- Every basis vector of `unitaryLieBasis e` is literally an elementary unitary generator
`t(a; b)`. -/
theorem exists_unitaryGenerator_eq_unitaryLieBasis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) (p : Fin n × Fin n) :
    ∃ a b : H, (unitaryLieBasis e p : H →L[ℂ] H) = unitaryGenerator a b := by
  rw [unitaryLieBasis_apply]
  split_ifs
  · exact ⟨e p.2, e p.1, rfl⟩
  · exact ⟨Complex.I • e p.1, e p.2, rfl⟩
  · exact ⟨Complex.I • e p.1, e p.1, rfl⟩

/-- The real dimension of the Lie algebra of anti-Hermitian operators on an `n`-dimensional
complex inner product space is `n ^ 2`. -/
theorem finrank_unitaryLieSubmodule_of_orthonormalBasis {n : ℕ}
    (e : OrthonormalBasis (Fin n) ℂ H) :
    Module.finrank ℝ (unitaryLieSubmodule H) = n ^ 2 := by
  rw [Module.finrank_eq_card_basis (unitaryLieBasis e), Fintype.card_prod, Fintype.card_fin, sq]

/-- On a finite-dimensional complex inner product space, the real dimension of the Lie algebra
of anti-Hermitian operators equals `(finrank ℂ H) ^ 2`. -/
theorem finrank_unitaryLieSubmodule [FiniteDimensional ℂ H] :
    Module.finrank ℝ (unitaryLieSubmodule H) = Module.finrank ℂ H ^ 2 :=
  finrank_unitaryLieSubmodule_of_orthonormalBasis (stdOrthonormalBasis ℂ H)

/-- In finite dimensions, the elementary unitary generators `t(a; b)` span the entire real Lie
algebra of anti-Hermitian operators. -/
theorem span_unitaryGenerator_eq_top [FiniteDimensional ℂ H] :
    Submodule.span ℝ
        { T : unitaryLieSubmodule H | ∃ a b : H, (T : H →L[ℂ] H) = unitaryGenerator a b } =
      ⊤ := by
  refine eq_top_iff.mpr ?_
  let b := unitaryLieBasis (stdOrthonormalBasis ℂ H)
  rw [← b.span_eq]
  refine Submodule.span_mono ?_
  rintro T ⟨p, rfl⟩
  exact exists_unitaryGenerator_eq_unitaryLieBasis (stdOrthonormalBasis ℂ H) p

end FiniteDimLieAlgebra


end InnerProductSpace
