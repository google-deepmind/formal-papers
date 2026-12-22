module

public import PaperLib.Analysis.OperatorAlgebras.OperatorSpace.ArvesonExtension
public import PaperLib.Optimization.Conic.HermitianSemidefinite
public import PaperLib.Optimization.Conic.ProperCone
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import TauCeti.Analysis.CStarAlgebra.Matrix.Order

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.CStarAlgebra.CStarMatrix

/-!
# Abstract Operator Systems, Free Spectrahedra, and Coordinate Realizations

This module provides the core algebraic, topological, and coordinate foundations for abstract
operator systems (`OperatorSystemOrder`), concrete Hilbert-space realizations (`IsRealization`),
free spectrahedra, free numerical ranges, coordinate equivalences on `EuclideanSpace ℂ (Fin d)`,
and the kernel-splitting unital normalization theorem.

## Main declarations

- `Matrix.hermOneContinuousLinearEquiv`, `Matrix.hermCongr`, `Matrix.hermBlockDiag`,
  `Matrix.blockInjLeft`, `Matrix.blockInjRight`, `Matrix.blockProjLeft`, `Matrix.blockProjRight`:
  Hermitian matrix star-spaces, congruence maps $A \mapsto W^* A W$, and block-diagonal direct sums.
- `OperatorSystemOrder`, `OperatorSystemOrder.levelOneCone`, `OperatorSystemOrder.IsRealization`:
  abstract operator systems, partial order by levelwise cone inclusion, block-diagonal closure,
  level-one proper cones, and concrete Hilbert-space realizations.
- `OperatorSystemOrder.IsFreeSpectrahedron`, `OperatorSystemOrder.IsFreeNumericalRange`,
  `OperatorSystemOrder.isFreeSpectrahedron_iff_exists_finiteDimensional`,
  `OperatorSystemOrder.IsFreeNumericalRange.exists_single_generator`:
  free spectrahedra, free numerical ranges, and single-generator block-diagonal reduction.
- `OperatorSystemOrder.euclideanSelfAdjointEquiv`, `OperatorSystemOrder.coordHermMatrixEquiv`,
  `OperatorSystemOrder.coordHermFrobeniusEquiv`, `Matrix.spectrahedralCone`,
  `ProperCone.spectrahedralCone`, `Matrix.freeSpectrahedralSet`, `Matrix.congruenceConeSet`,
  `Matrix.euclidJointNumericalRange`, `Matrix.mulVec_eq_zero_of_mem_interior_spectrahedralCone`,
  `Matrix.exists_unital_reduction_of_mem_interior_spectrahedralCone`:
  coordinate equivalences, classical and free LMI sets, congruence cones, and kernel splitting.

## References

* Martin Berger, Tom Drescher, Tim Netzer, *Classifying linear matrix inequalities via abstract
  operator systems*, arXiv:2301.11054 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open scoped CStarAlgebra ComplexOrder ENNReal InnerProductSpace Kronecker Matrix Topology

/-! ### Topological `⋆`-Module Instances on `selfAdjoint`, `WithLp`, and `PiLp` -/

namespace OperatorSystemOrder

/-- Continuous scalar multiplication on `selfAdjoint A` inherited from `A`. -/
scoped instance instContinuousSMulSelfAdjoint {R A : Type*} [TopologicalSpace R]
    [TopologicalSpace A] [Star R] [TrivialStar R] [AddGroup A] [StarAddMonoid A] [SMul R A]
    [StarModule R A] [ContinuousSMul R A] : ContinuousSMul R (selfAdjoint A) :=
  ⟨(continuous_fst.smul (continuous_subtypeVal.comp continuous_snd)).subtype_mk _⟩

/-- Pointwise `Star` structure on `WithLp p V` inherited from `V`. -/
scoped instance instStarWithLp {p : ℝ≥0∞} {V : Type*} [Star V] : Star (WithLp p V) :=
  ⟨fun x ↦ WithLp.toLp p (star x.ofLp)⟩

@[scoped simp, scoped grind =] lemma withLp_ofLp_star {p : ℝ≥0∞} {V : Type*} [Star V]
    (x : WithLp p V) : (star x).ofLp = star x.ofLp := rfl

@[scoped simp, scoped grind =] lemma withLp_toLp_star {p : ℝ≥0∞} {V : Type*} [Star V]
    (x : V) : WithLp.toLp p (star x) = star (WithLp.toLp p x) := rfl

/-- `InvolutiveStar` structure on `WithLp p V` inherited from `V`. -/
scoped instance instInvolutiveStarWithLp {p : ℝ≥0∞} {V : Type*} [InvolutiveStar V] :
    InvolutiveStar (WithLp p V) := ⟨fun x ↦ (WithLp.ext_iff p).mpr (star_star x.ofLp)⟩

/-- `StarAddMonoid` structure on `WithLp p V` inherited from `V`. -/
scoped instance instStarAddMonoidWithLp {p : ℝ≥0∞} {V : Type*} [AddCommGroup V]
    [StarAddMonoid V] : StarAddMonoid (WithLp p V) :=
  ⟨fun x y ↦ (WithLp.ext_iff p).mpr (star_add x.ofLp y.ofLp)⟩

/-- `StarModule` structure on `WithLp p V` inherited from `V`. -/
scoped instance instStarModuleWithLp {p : ℝ≥0∞} {K V : Type*} [Star K] [Star V] [SMul K V]
    [StarModule K V] : StarModule K (WithLp p V) :=
  ⟨fun r x ↦ (WithLp.ext_iff p).mpr (star_smul r x.ofLp)⟩

/-- Continuity of `star` on `PiLp p β` when `ι` is finite and each fiber has continuous `star`. -/
scoped instance instContinuousStarPiLp {p : ℝ≥0∞} {ι : Type*} [Finite ι] {β : ι → Type*}
    [∀ i, SeminormedAddCommGroup (β i)] [∀ i, Star (β i)]
    [∀ i, ContinuousStar (β i)] : ContinuousStar (PiLp p β) where
  continuous_star := by
    let _ := Fintype.ofFinite ι
    exact (PiLp.continuous_toLp p β).comp <|
      continuous_pi fun i ↦ continuous_star.comp (PiLp.continuous_apply p β i)

/-- At matrix level `0`, `selfAdjoint (Matrix (Fin 0) (Fin 0) V)` is a subsingleton. -/
scoped instance instSubsingletonSelfAdjointFinZero {V : Type*} [AddCommGroup V]
    [StarAddMonoid V] : Subsingleton (selfAdjoint (Matrix (Fin 0) (Fin 0) V)) :=
  ⟨fun _ _ ↦ Subtype.ext <| Matrix.ext fun i ↦ i.elim0⟩

end OperatorSystemOrder

open scoped OperatorSystemOrder

/-! ### Matrix Star-Spaces, Congruence, and Block-Diagonal Sums -/

namespace Matrix

section HermBasic
variable {V : Type*} [AddCommGroup V] [StarAddMonoid V]

/-- Entrywise conjugate-symmetry `star (A i j) = A j i` of a self-adjoint matrix over `V`. -/
theorem star_apply_of_selfAdjoint {s : ℕ} (A : selfAdjoint (Matrix (Fin s) (Fin s) V))
    (i j : Fin s) : star ((A : Matrix (Fin s) (Fin s) V) i j) =
      (A : Matrix (Fin s) (Fin s) V) j i := by
  simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using
    congrFun (congrFun A.prop.star_eq j) i

/-- Block-diagonal direct sum $A \oplus B$ of self-adjoint matrices of sizes `s` and `t`. -/
def hermBlockDiag {s t : ℕ} (A : selfAdjoint (Matrix (Fin s) (Fin s) V))
    (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) :
    selfAdjoint (Matrix (Fin (s + t)) (Fin (s + t)) V) :=
  ⟨(Matrix.fromBlocks (A : Matrix (Fin s) (Fin s) V) 0 0
      (B : Matrix (Fin t) (Fin t) V)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm, by
    change ((Matrix.fromBlocks (A : Matrix (Fin s) (Fin s) V) 0 0
      (B : Matrix (Fin t) (Fin t) V)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm)ᴴ = _
    rw [Matrix.conjTranspose_submatrix, Matrix.fromBlocks_conjTranspose]
    simp [show (A : Matrix (Fin s) (Fin s) V)ᴴ = A from A.prop.star_eq,
      show (B : Matrix (Fin t) (Fin t) V)ᴴ = B from B.prop.star_eq]⟩

lemma hermBlockDiag_def {s t : ℕ} (A : selfAdjoint (Matrix (Fin s) (Fin s) V))
    (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) :
    (hermBlockDiag A B : Matrix (Fin (s + t)) (Fin (s + t)) V) =
      (Matrix.fromBlocks (A : Matrix (Fin s) (Fin s) V) 0 0
        (B : Matrix (Fin t) (Fin t) V)).submatrix finSumFinEquiv.symm finSumFinEquiv.symm := rfl
@[simp, grind =] lemma hermBlockDiag_castAdd_castAdd {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V))
    (i₁ i₂ : Fin s) : (hermBlockDiag A B : Matrix (Fin (s + t)) (Fin (s + t)) V)
      (Fin.castAdd t i₁) (Fin.castAdd t i₂) = (A : Matrix (Fin s) (Fin s) V) i₁ i₂ := by
  simp [hermBlockDiag_def, ← finSumFinEquiv_apply_left]
@[simp, grind =] lemma hermBlockDiag_castAdd_natAdd {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V))
    (i : Fin s) (j : Fin t) : (hermBlockDiag A B : Matrix (Fin (s + t)) (Fin (s + t)) V)
      (Fin.castAdd t i) (Fin.natAdd s j) = 0 := by
  simp [hermBlockDiag_def, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
@[simp, grind =] lemma hermBlockDiag_natAdd_castAdd {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V))
    (j : Fin t) (i : Fin s) : (hermBlockDiag A B : Matrix (Fin (s + t)) (Fin (s + t)) V)
      (Fin.natAdd s j) (Fin.castAdd t i) = 0 := by
  simp [hermBlockDiag_def, ← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
@[simp, grind =] lemma hermBlockDiag_natAdd_natAdd {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V))
    (j₁ j₂ : Fin t) : (hermBlockDiag A B : Matrix (Fin (s + t)) (Fin (s + t)) V)
      (Fin.natAdd s j₁) (Fin.natAdd s j₂) = (B : Matrix (Fin t) (Fin t) V) j₁ j₂ := by
  simp [hermBlockDiag_def, ← finSumFinEquiv_apply_right]

end HermBasic

section BlockMatrices

/-- Left block injection matrix $\iota_1 \in M_{s \times (s + t)}(\mathbb{C})$. -/
def blockInjLeft (s t : ℕ) : Matrix (Fin s) (Fin (s + t)) ℂ :=
  Matrix.of fun i k ↦ if Fin.castAdd t i = k then 1 else 0
/-- Right block injection matrix $\iota_2 \in M_{t \times (s + t)}(\mathbb{C})$. -/
def blockInjRight (s t : ℕ) : Matrix (Fin t) (Fin (s + t)) ℂ :=
  Matrix.of fun j k ↦ if Fin.natAdd s j = k then 1 else 0
/-- Left block extraction matrix $\pi_1 \in M_{(s + t) \times s}(\mathbb{C})$. -/
def blockProjLeft (s t : ℕ) : Matrix (Fin (s + t)) (Fin s) ℂ := (blockInjLeft s t)ᴴ
/-- Right block extraction matrix $\pi_2 \in M_{(s + t) \times t}(\mathbb{C})$. -/
def blockProjRight (s t : ℕ) : Matrix (Fin (s + t)) (Fin t) ℂ := (blockInjRight s t)ᴴ

lemma blockInjLeft_def (s t : ℕ) :
    blockInjLeft s t = Matrix.of fun i k ↦ if Fin.castAdd t i = k then 1 else 0 := rfl
lemma blockInjRight_def (s t : ℕ) :
    blockInjRight s t = Matrix.of fun j k ↦ if Fin.natAdd s j = k then 1 else 0 := rfl
lemma blockProjLeft_def (s t : ℕ) : blockProjLeft s t = (blockInjLeft s t)ᴴ := rfl
lemma blockProjRight_def (s t : ℕ) : blockProjRight s t = (blockInjRight s t)ᴴ := rfl

private lemma castAdd_ne_natAdd {s t : ℕ} (i : Fin s) (j : Fin t) :
    Fin.castAdd t i ≠ Fin.natAdd s j := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  exact finSumFinEquiv.injective.ne Sum.inl_ne_inr

@[simp] lemma blockInjLeft_mul_blockProjLeft (s t : ℕ) :
    blockInjLeft s t * blockProjLeft s t = 1 := by
  ext i₁ i₂; simp only [blockProjLeft_def, blockInjLeft_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.castAdd t i₁)]
  · by_cases h : i₁ = i₂; · subst h; simp
    · simp [h, Ne.symm h]
  · intro _ _ hk; simp [hk.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

@[simp] lemma blockInjRight_mul_blockProjLeft (s t : ℕ) :
    blockInjRight s t * blockProjLeft s t = 0 := by
  ext j i; simp only [blockProjLeft_def, blockInjLeft_def, blockInjRight_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : Fin.natAdd s j = k; · subst hk; simp [castAdd_ne_natAdd i j]
  · simp [hk]

@[simp] lemma blockInjLeft_mul_blockProjRight (s t : ℕ) :
    blockInjLeft s t * blockProjRight s t = 0 := by
  ext i j; simp only [blockProjRight_def, blockInjLeft_def, blockInjRight_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  by_cases hk : Fin.castAdd t i = k; · subst hk; simp [(castAdd_ne_natAdd i j).symm]
  · simp [hk]

@[simp] lemma blockInjRight_mul_blockProjRight (s t : ℕ) :
    blockInjRight s t * blockProjRight s t = 1 := by
  ext j₁ j₂; simp only [blockProjRight_def, blockInjRight_def, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (Fin.natAdd s j₁)]
  · by_cases h : j₁ = j₂; · subst h; simp
    · simp [h, Ne.symm h]
  · intro _ _ hk; simp [hk.symm]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end BlockMatrices

section SumIndicator
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]

private lemma sum_indicator_hermCongr {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (M : Matrix (Fin m) (Fin m) V) (a₁ a₂ : Fin m) :
    (∑ i : Fin m, ∑ j : Fin m,
      (star (if f i = f a₁ then (1 : ℂ) else 0) * if f j = f a₂ then 1 else 0) • M i j) =
      M a₁ a₂ := by
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]; · simp
    · intro _ _ hj; simp [hf.ne hj]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  · intro _ _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hf.ne hi]
  · intro h; exact False.elim (h (Finset.mem_univ _))

end SumIndicator

section HermCongr
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [StarAddMonoid V] [StarModule ℂ V]

/-- Canonical continuous `ℝ`-linear equivalence identifying `1 × 1` self-adjoint matrices over `V`
with `selfAdjoint V`. -/
def hermOneContinuousLinearEquiv :
    selfAdjoint (Matrix (Fin 1) (Fin 1) V) ≃L[ℝ] selfAdjoint V where
  toFun A := ⟨(A : Matrix (Fin 1) (Fin 1) V) 0 0, star_apply_of_selfAdjoint A 0 0⟩
  invFun v := ⟨Matrix.of fun _ _ ↦ (v : V), by
    ext i j; fin_cases i; fin_cases j
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply] using
      v.prop.star_eq⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv A := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  continuous_toFun := by
    let hval : Continuous (fun A : selfAdjoint (Matrix (Fin 1) (Fin 1) V) ↦
        (A : Matrix (Fin 1) (Fin 1) V)) := continuous_subtypeVal
    exact (hval.matrix_elem 0 0).subtype_mk _
  continuous_invFun := by
    let hval : Continuous (fun v : selfAdjoint V ↦ (v : V)) := continuous_subtypeVal
    exact (continuous_matrix fun _ _ ↦ hval).subtype_mk _

lemma hermOneContinuousLinearEquiv_def (A : selfAdjoint (Matrix (Fin 1) (Fin 1) V)) :
    (hermOneContinuousLinearEquiv A : V) = (A : Matrix (Fin 1) (Fin 1) V) 0 0 := rfl
@[simp, grind =] lemma coe_hermOneContinuousLinearEquiv_apply
    (A : selfAdjoint (Matrix (Fin 1) (Fin 1) V)) :
    (hermOneContinuousLinearEquiv A : V) = (A : Matrix (Fin 1) (Fin 1) V) 0 0 := rfl
@[simp, grind =] lemma coe_hermOneContinuousLinearEquiv_symm_apply
    (v : selfAdjoint V) (i j : Fin 1) :
    (hermOneContinuousLinearEquiv.symm v : Matrix (Fin 1) (Fin 1) V) i j = (v : V) := rfl

/-- Matrix congruence $A \mapsto W^* A W$ as a continuous `ℝ`-linear map from `s × s` self-adjoint
matrices over `V` to `t × t` self-adjoint matrices over `V`. -/
def hermCongr {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℂ) :
    selfAdjoint (Matrix (Fin s) (Fin s) V) →L[ℝ] selfAdjoint (Matrix (Fin t) (Fin t) V) where
  toFun A := ⟨Matrix.of fun p q ↦
      ∑ i : Fin s, ∑ j : Fin s, (star (W i p) * W j q) • (A : Matrix (Fin s) (Fin s) V) i j, by
    ext p q; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
      star_sum, star_smul, star_mul, star_star, star_apply_of_selfAdjoint]
    rw [Finset.sum_comm]⟩
  map_add' _ _ := by
    ext p q; simp only [AddSubgroup.coe_add, Matrix.add_apply, Matrix.of_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' r A := by
    ext p q
    change (∑ i : Fin s, ∑ j : Fin s, (star (W i p) * W j q) • (r • (A : Matrix _ _ V) i j)) =
      r • ∑ i : Fin s, ∑ j : Fin s, (star (W i p) * W j q) • (A : Matrix _ _ V) i j
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hr : ∀ v : V, r • v = (r : ℂ) • v := fun v ↦ (Complex.coe_smul r v).symm
    rw [hr, hr, smul_smul, smul_smul, mul_comm]
  cont := by
    let hval : Continuous (fun A : selfAdjoint (Matrix (Fin s) (Fin s) V) ↦
        (A : Matrix (Fin s) (Fin s) V)) := continuous_subtypeVal
    refine Continuous.subtype_mk (continuous_matrix fun p q ↦
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (hval.matrix_elem i j).const_smul (star (W i p) * W j q)) _

lemma hermCongr_def {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℂ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    (hermCongr W A : Matrix (Fin t) (Fin t) V) = Matrix.of fun p q ↦
      ∑ i : Fin s, ∑ j : Fin s, (star (W i p) * W j q) • (A : Matrix (Fin s) (Fin s) V) i j := rfl
@[simp, grind =] lemma hermCongr_apply {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℂ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (p q : Fin t) :
    (hermCongr W A : Matrix (Fin t) (Fin t) V) p q =
      ∑ i : Fin s, ∑ j : Fin s, (star (W i p) * W j q) • (A : Matrix (Fin s) (Fin s) V) i j := rfl

/-- Congruence by the identity matrix acts as the identity map on `selfAdjoint (Matrix _ _ V)`. -/
@[simp] theorem hermCongr_one {s : ℕ} :
    hermCongr (1 : Matrix (Fin s) (Fin s) ℂ) =
      ContinuousLinearMap.id ℝ (selfAdjoint (Matrix (Fin s) (Fin s) V)) := by
  ext A p q; simp only [hermCongr_apply, Matrix.one_apply, ContinuousLinearMap.id_apply]
  rw [Finset.sum_eq_single p]
  · rw [Finset.sum_eq_single q]; · simp
    · intro _ _ hj; simp [hj]
    · intro hq; exact False.elim (hq (Finset.mem_univ q))
  · intro _ _ hi; exact Finset.sum_eq_zero fun _ _ ↦ by simp [hi]
  · intro hp; exact False.elim (hp (Finset.mem_univ p))

/-- Congruence by the zero matrix vanishes identically. -/
@[simp] theorem hermCongr_zero {s t : ℕ} :
    hermCongr (0 : Matrix (Fin s) (Fin t) ℂ) =
      (0 : selfAdjoint (Matrix (Fin s) (Fin s) V) →L[ℝ]
        selfAdjoint (Matrix (Fin t) (Fin t) V)) := by ext A p q; simp

/-- Functorial composition law for `Matrix.hermCongr`: applying `W₁` then `W₂` equals applying
`W₁ * W₂`. -/
theorem hermCongr_comp {s t u : ℕ} (W₁ : Matrix (Fin s) (Fin t) ℂ)
    (W₂ : Matrix (Fin t) (Fin u) ℂ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) :
    hermCongr W₂ (hermCongr W₁ A) = hermCongr (W₁ * W₂) A := by
  ext p q; simp only [hermCongr_apply]
  have hL : (∑ k : Fin t, ∑ l : Fin t, (star (W₂ k p) * W₂ l q) •
      ∑ i : Fin s, ∑ j : Fin s, (star (W₁ i k) * W₁ j l) • (A : Matrix (Fin s) (Fin s) V) i j) =
      ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin t, ∑ l : Fin t,
        ((star (W₂ k p) * W₂ l q) * (star (W₁ i k) * W₁ j l)) •
          (A : Matrix (Fin s) (Fin s) V) i j := by
    simp_rw [Finset.smul_sum, smul_smul]
    calc (∑ k : Fin t, ∑ l : Fin t, ∑ i : Fin s, ∑ j : Fin s,
            ((star (W₂ k p) * W₂ l q) * (star (W₁ i k) * W₁ j l)) •
              (A : Matrix (Fin s) (Fin s) V) i j)
        = ∑ k : Fin t, ∑ i : Fin s, ∑ l : Fin t, ∑ j : Fin s,
            ((star (W₂ k p) * W₂ l q) * (star (W₁ i k) * W₁ j l)) •
              (A : Matrix (Fin s) (Fin s) V) i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin s, ∑ k : Fin t, ∑ l : Fin t, ∑ j : Fin s,
            ((star (W₂ k p) * W₂ l q) * (star (W₁ i k) * W₁ j l)) •
              (A : Matrix (Fin s) (Fin s) V) i j := Finset.sum_comm
      _ = ∑ i : Fin s, ∑ k : Fin t, ∑ j : Fin s, ∑ l : Fin t,
            ((star (W₂ k p) * W₂ l q) * (star (W₁ i k) * W₁ j l)) •
              (A : Matrix (Fin s) (Fin s) V) i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i : Fin s, ∑ j : Fin s, ∑ k : Fin t, ∑ l : Fin t,
            ((star (W₂ k p) * W₂ l q) * (star (W₁ i k) * W₁ j l)) •
              (A : Matrix (Fin s) (Fin s) V) i j :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hL]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_apply, Matrix.mul_apply, star_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum, Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ ↦ by simp only [star_mul]; congr 1; ring

/-- Continuous linear map composition form of `Matrix.hermCongr_comp`. -/
theorem hermCongr_comp_clm {s t u : ℕ} (W₁ : Matrix (Fin s) (Fin t) ℂ)
    (W₂ : Matrix (Fin t) (Fin u) ℂ) :
    (hermCongr (V := V) W₂).comp (hermCongr (V := V) W₁) = hermCongr (V := V) (W₁ * W₂) :=
  ContinuousLinearMap.ext (hermCongr_comp W₁ W₂)

/-- On scalar complex matrices (`V = ℂ`), `Matrix.hermCongr W A` equals `Wᴴ * A * W`. -/
@[simp] theorem coe_hermCongr_complex {s t : ℕ} (W : Matrix (Fin s) (Fin t) ℂ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) ℂ)) :
    (hermCongr W A : Matrix (Fin t) (Fin t) ℂ) = Wᴴ * (A : Matrix (Fin s) (Fin s) ℂ) * W := by
  ext p q; simp only [hermCongr_apply, smul_eq_mul, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Decomposition of `Matrix.hermBlockDiag A B` as the sum of congruences along `blockInjLeft` and
`blockInjRight`. -/
theorem hermBlockDiag_eq_hermCongr_add {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) :
    hermBlockDiag A B = hermCongr (blockInjLeft s t) A + hermCongr (blockInjRight s t) B := by
  ext k₁ k₂
  obtain ⟨i₁ | j₁, rfl⟩ := finSumFinEquiv.surjective k₁ <;>
    obtain ⟨i₂ | j₂, rfl⟩ := finSumFinEquiv.surjective k₂
  · simp only [finSumFinEquiv_apply_left, hermBlockDiag_castAdd_castAdd, AddSubgroup.coe_add,
      Matrix.add_apply, hermCongr_apply, blockInjLeft_def, blockInjRight_def, Matrix.of_apply]
    rw [sum_indicator_hermCongr (Fin.castAdd_injective s t), Finset.sum_eq_zero fun j _ ↦
      Finset.sum_eq_zero fun _ _ ↦ by simp [(castAdd_ne_natAdd i₁ j).symm], add_zero]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      hermBlockDiag_castAdd_natAdd, AddSubgroup.coe_add, Matrix.add_apply, hermCongr_apply,
      blockInjLeft_def, blockInjRight_def, Matrix.of_apply]
    rw [Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun i _ ↦ by simp [castAdd_ne_natAdd i j₂],
      Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun _ _ ↦
        by simp [(castAdd_ne_natAdd i₁ j).symm], add_zero]
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      hermBlockDiag_natAdd_castAdd, AddSubgroup.coe_add, Matrix.add_apply, hermCongr_apply,
      blockInjLeft_def, blockInjRight_def, Matrix.of_apply]
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [castAdd_ne_natAdd i j₁],
      Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun j _ ↦
        by simp [(castAdd_ne_natAdd i₂ j).symm], add_zero]
  · simp only [finSumFinEquiv_apply_right, hermBlockDiag_natAdd_natAdd, AddSubgroup.coe_add,
      Matrix.add_apply, hermCongr_apply, blockInjLeft_def, blockInjRight_def, Matrix.of_apply]
    rw [Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [castAdd_ne_natAdd i j₁],
      sum_indicator_hermCongr (Fin.natAdd_injective t s), zero_add]

/-- Congruence extraction of the top-left block `A` from `Matrix.hermBlockDiag A B`. -/
@[simp] theorem hermCongr_blockProjLeft_hermBlockDiag {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) :
    hermCongr (blockProjLeft s t) (hermBlockDiag A B) = A := by
  rw [hermBlockDiag_eq_hermCongr_add, map_add, hermCongr_comp, hermCongr_comp,
    blockInjLeft_mul_blockProjLeft, blockInjRight_mul_blockProjLeft, hermCongr_one, hermCongr_zero,
    ContinuousLinearMap.id_apply, zero_apply, add_zero]

/-- Congruence extraction of the bottom-right block `B` from `Matrix.hermBlockDiag A B`. -/
@[simp] theorem hermCongr_blockProjRight_hermBlockDiag {s t : ℕ}
    (A : selfAdjoint (Matrix (Fin s) (Fin s) V)) (B : selfAdjoint (Matrix (Fin t) (Fin t) V)) :
    hermCongr (blockProjRight s t) (hermBlockDiag A B) = B := by
  rw [hermBlockDiag_eq_hermCongr_add, map_add, hermCongr_comp, hermCongr_comp,
    blockInjLeft_mul_blockProjRight, blockInjRight_mul_blockProjRight, hermCongr_zero,
    hermCongr_one, zero_apply, ContinuousLinearMap.id_apply, zero_add]

end HermCongr
end Matrix

/-! ### Abstract Operator Systems and Concrete Realizations -/

/-- An abstract operator system on a complex `⋆`-module `V`, consisting of a family of regular
proper convex cones `cone s ⊆ selfAdjoint (Matrix (Fin s) (Fin s) V)` invariant under arbitrary
rectangular complex matrix congruences $A \mapsto W^* A W$. -/
@[ext]
structure OperatorSystemOrder (V : Type*) [NormedAddCommGroup V] [NormedSpace ℂ V]
    [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V] where
  /-- The proper cone of positive elements at matrix level `s`. -/
  cone : ∀ s : ℕ, ProperCone ℝ (selfAdjoint (Matrix (Fin s) (Fin s) V))
  /-- Every level cone `cone s` is regular (salient and solid). -/
  isRegular' : ∀ s : ℕ, (cone s).IsRegular
  /-- Level cones are closed under matrix congruence `Matrix.hermCongr W`. -/
  hermCongr_mem' : ∀ {s t : ℕ} {A : selfAdjoint (Matrix (Fin s) (Fin s) V)},
    A ∈ cone s → ∀ (W : Matrix (Fin s) (Fin t) ℂ), Matrix.hermCongr W A ∈ cone t

namespace OperatorSystemOrder

section Subsingleton
/-- In a subsingleton real topological module, the total cone `⊤` is regular. -/
theorem isRegular_top_of_subsingleton {E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [Module ℝ E] [Subsingleton E] : (⊤ : ProperCone ℝ E).IsRegular :=
  ⟨fun _ _ _ ↦ Subsingleton.elim _ _, ProperCone.isSolid_top⟩
end Subsingleton

section BlockBridge
/-- Bridge from `CStarMatrix.ofMatrix` positivity to block-operator positivity on
`PiLp 2 (fun _ : Fin s ↦ H)` via `PaperLib.CStarMatrix.blockCLMStarAlgEquiv`. -/
theorem ofMatrix_map_nonneg_iff_blockCLM {V H : Type*} [AddCommGroup V] [Module ℂ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {s : ℕ}
    (φ : V →ₗ[ℂ] (H →L[ℂ] H)) (A : Matrix (Fin s) (Fin s) V) :
    0 ≤ CStarMatrix.ofMatrix (A.map φ) ↔
      0 ≤ PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H) (Fin s)
        (CStarMatrix.ofMatrix (A.map φ)) := by
  let e := PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H) (Fin s)
  rw [← map_zero e]
  exact (NonUnitalStarAlgHom.map_le_map_iff e.toNonUnitalStarAlgHom e.injective).symm
end BlockBridge

section General
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [StarAddMonoid V] [StarModule ℂ V] [ContinuousStar V]

/-- Every level cone `C.cone s` of `C : OperatorSystemOrder V` is regular. -/
theorem isRegular (C : OperatorSystemOrder V) (s : ℕ) : (C.cone s).IsRegular := C.isRegular' s
/-- Every level cone `C.cone s` of `C : OperatorSystemOrder V` is salient. -/
theorem isSalient (C : OperatorSystemOrder V) (s : ℕ) : (C.cone s).IsSalient :=
  (C.isRegular s).isSalient
/-- Every level cone `C.cone s` of `C : OperatorSystemOrder V` is solid. -/
theorem isSolid (C : OperatorSystemOrder V) (s : ℕ) : (C.cone s).IsSolid := (C.isRegular s).isSolid
/-- Congruence invariance of `C : OperatorSystemOrder V`. -/
theorem hermCongr_mem (C : OperatorSystemOrder V) {s t : ℕ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) V)} (hA : A ∈ C.cone s)
    (W : Matrix (Fin s) (Fin t) ℂ) : Matrix.hermCongr W A ∈ C.cone t := C.hermCongr_mem' hA W

/-- At matrix level `0`, `C.cone 0` is uniquely forced to equal `⊤`. -/
@[simp] theorem cone_zero (C : OperatorSystemOrder V) : C.cone 0 = ⊤ := by
  ext A; simp only [ClosedSubmodule.mem_top, iff_true]
  rw [Subsingleton.elim A 0]; exact (C.cone 0).zero_mem

/-- Two abstract operator systems agree if their cones agree at all levels `s ≥ 1`. -/
theorem ext_of_one_le {C₁ C₂ : OperatorSystemOrder V}
    (h : ∀ s ≥ 1, C₁.cone s = C₂.cone s) : C₁ = C₂ := by
  ext s : 2; rcases Nat.eq_zero_or_pos s with rfl | hs; · rw [cone_zero, cone_zero]
  · exact h s hs

/-- Levelwise cone-inclusion partial order on `OperatorSystemOrder V`. -/
instance instPartialOrder : PartialOrder (OperatorSystemOrder V) where
  le C₁ C₂ := ∀ s : ℕ, C₁.cone s ≤ C₂.cone s
  le_refl _ _ := le_rfl
  le_trans _ _ _ h₁₂ h₂₃ s := (h₁₂ s).trans (h₂₃ s)
  le_antisymm _ _ h₁₂ h₂₁ := OperatorSystemOrder.ext <| funext fun s ↦ le_antisymm (h₁₂ s) (h₂₁ s)

lemma le_def {C₁ C₂ : OperatorSystemOrder V} :
    (C₁ ≤ C₂) = ∀ s : ℕ, C₁.cone s ≤ C₂.cone s := rfl
@[grind =] lemma le_iff {C₁ C₂ : OperatorSystemOrder V} :
    C₁ ≤ C₂ ↔ ∀ s : ℕ, C₁.cone s ≤ C₂.cone s := .rfl

/-- Inclusion of abstract operator systems is completely determined by levels `s ≥ 1`. -/
theorem le_iff_forall_one_le {C₁ C₂ : OperatorSystemOrder V} :
    C₁ ≤ C₂ ↔ ∀ s ≥ 1, C₁.cone s ≤ C₂.cone s := by
  refine ⟨fun h s _ ↦ h s, fun h s ↦ ?_⟩
  rcases Nat.eq_zero_or_pos s with rfl | hs; · rw [cone_zero, cone_zero]
  · exact h s hs

/-- Abstract operator systems are closed under block-diagonal direct sums. -/
theorem hermBlockDiag_mem (C : OperatorSystemOrder V) {s t : ℕ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) V)} {B : selfAdjoint (Matrix (Fin t) (Fin t) V)}
    (hA : A ∈ C.cone s) (hB : B ∈ C.cone t) : Matrix.hermBlockDiag A B ∈ C.cone (s + t) := by
  rw [Matrix.hermBlockDiag_eq_hermCongr_add]
  exact (C.cone (s + t)).add_mem (C.hermCongr_mem hA _) (C.hermCongr_mem hB _)

/-- Exact characterization of block-diagonal membership in an abstract operator system. -/
@[simp] theorem hermBlockDiag_mem_iff (C : OperatorSystemOrder V) {s t : ℕ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) V)} {B : selfAdjoint (Matrix (Fin t) (Fin t) V)} :
    Matrix.hermBlockDiag A B ∈ C.cone (s + t) ↔ A ∈ C.cone s ∧ B ∈ C.cone t :=
  ⟨fun h ↦ ⟨by simpa using C.hermCongr_mem h (Matrix.blockProjLeft s t),
      by simpa using C.hermCongr_mem h (Matrix.blockProjRight s t)⟩,
    fun ⟨hA, hB⟩ ↦ C.hermBlockDiag_mem hA hB⟩

/-- The level-1 proper cone of `C : OperatorSystemOrder V` inside `selfAdjoint V`. -/
def levelOneCone (C : OperatorSystemOrder V) : ProperCone ℝ (selfAdjoint V) :=
  (C.cone 1).comap Matrix.hermOneContinuousLinearEquiv.symm.toContinuousLinearMap

lemma levelOneCone_def (C : OperatorSystemOrder V) :
    C.levelOneCone =
      (C.cone 1).comap Matrix.hermOneContinuousLinearEquiv.symm.toContinuousLinearMap := rfl
@[simp, grind =] lemma mem_levelOneCone_iff (C : OperatorSystemOrder V) {u : selfAdjoint V} :
    u ∈ C.levelOneCone ↔ Matrix.hermOneContinuousLinearEquiv.symm u ∈ C.cone 1 := .rfl
lemma hermOneContinuousLinearEquiv_mem_levelOneCone_iff (C : OperatorSystemOrder V)
    {A : selfAdjoint (Matrix (Fin 1) (Fin 1) V)} :
    Matrix.hermOneContinuousLinearEquiv A ∈ C.levelOneCone ↔ A ∈ C.cone 1 := by
  rw [mem_levelOneCone_iff, ContinuousLinearEquiv.symm_apply_apply]

/-- Interior membership in `C.levelOneCone` corresponds to interior membership in `C.cone 1`. -/
theorem mem_interior_levelOneCone_iff (C : OperatorSystemOrder V) {u : selfAdjoint V} :
    u ∈ interior (C.levelOneCone : Set (selfAdjoint V)) ↔
      Matrix.hermOneContinuousLinearEquiv.symm u ∈
        interior (C.cone 1 : Set (selfAdjoint (Matrix (Fin 1) (Fin 1) V))) := by
  let e := Matrix.hermOneContinuousLinearEquiv (V := V).symm.toHomeomorph
  change u ∈ interior (e ⁻¹' (C.cone 1 : Set _)) ↔ e u ∈ interior (C.cone 1 : Set _)
  rw [← e.preimage_interior, Set.mem_preimage]

/-- The level-1 cone `C.levelOneCone` of any abstract operator system is regular. -/
theorem isRegular_levelOneCone (C : OperatorSystemOrder V) : C.levelOneCone.IsRegular := by
  refine ⟨(C.isSalient 1).comap_of_injective Matrix.hermOneContinuousLinearEquiv.symm.injective, ?_⟩
  obtain ⟨A, hA⟩ := C.isSolid 1
  refine ⟨Matrix.hermOneContinuousLinearEquiv A, ?_⟩
  rwa [mem_interior_levelOneCone_iff, ContinuousLinearEquiv.symm_apply_apply]

/-- A concrete Hilbert-space realization of `C : OperatorSystemOrder V` with order unit `u` on a
complex Hilbert space `H`. -/
def IsRealization (C : OperatorSystemOrder V) (u : selfAdjoint V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : V →ₗ[ℂ] (H →L[ℂ] H)) : Prop :=
  (∀ v : V, φ (star v) = star (φ v)) ∧ u ∈ interior (C.levelOneCone : Set (selfAdjoint V)) ∧
    φ (u : V) = ContinuousLinearMap.id ℂ H ∧
    ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)),
      A ∈ C.cone s ↔ 0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ)

lemma isRealization_def (C : OperatorSystemOrder V) (u : selfAdjoint V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : V →ₗ[ℂ] (H →L[ℂ] H)) : C.IsRealization u φ =
      ((∀ v : V, φ (star v) = star (φ v)) ∧ u ∈ interior (C.levelOneCone : Set (selfAdjoint V)) ∧
        φ (u : V) = ContinuousLinearMap.id ℂ H ∧
        ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)),
          A ∈ C.cone s ↔ 0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ)) := rfl
@[simp, grind =] lemma isRealization_iff (C : OperatorSystemOrder V) (u : selfAdjoint V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : V →ₗ[ℂ] (H →L[ℂ] H)) : C.IsRealization u φ ↔
      (∀ v : V, φ (star v) = star (φ v)) ∧ u ∈ interior (C.levelOneCone : Set (selfAdjoint V)) ∧
        φ (u : V) = ContinuousLinearMap.id ℂ H ∧
        ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)),
          A ∈ C.cone s ↔ 0 ≤ CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ) := .rfl

/-- Characterization of `OperatorSystemOrder.IsRealization` via positivity of the block operator
`PaperLib.CStarMatrix.blockCLMStarAlgEquiv` on `PiLp 2 (fun _ : Fin s ↦ H)`. -/
theorem isRealization_iff_blockCLM (C : OperatorSystemOrder V) (u : selfAdjoint V)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (φ : V →ₗ[ℂ] (H →L[ℂ] H)) :
    C.IsRealization u φ ↔
      (∀ v : V, φ (star v) = star (φ v)) ∧ u ∈ interior (C.levelOneCone : Set (selfAdjoint V)) ∧
        φ (u : V) = ContinuousLinearMap.id ℂ H ∧
        ∀ (s : ℕ) (A : selfAdjoint (Matrix (Fin s) (Fin s) V)),
          A ∈ C.cone s ↔ 0 ≤ PaperLib.CStarMatrix.blockCLMStarAlgEquiv (H := H) (Fin s)
            (CStarMatrix.ofMatrix ((A : Matrix (Fin s) (Fin s) V).map φ)) := by
  rw [isRealization_iff]
  simp_rw [ofMatrix_map_nonneg_iff_blockCLM φ]

/-! ### Free Spectrahedra and Free Numerical Ranges -/

/-- Transport of `OperatorSystemOrder.IsRealization` along a `ℂ`-linear isometric equivalence of
Hilbert spaces. -/
theorem IsRealization.congr_linearIsometryEquiv {C : OperatorSystemOrder V} {u : selfAdjoint V}
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    {φ : V →ₗ[ℂ] (H →L[ℂ] H)} (hφ : C.IsRealization u φ) (U : H ≃ₗᵢ[ℂ] H') :
    C.IsRealization u
      { toFun := fun v ↦ U.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((φ v).comp U.symm.toContinuousLinearEquiv.toContinuousLinearMap)
        map_add' := fun _ _ ↦ by ext x; simp [map_add]
        map_smul' := fun _ _ ↦ by ext x; simp [map_smul] } := by
  rcases hφ with ⟨hstar, hu, hunital, hcone⟩
  refine ⟨fun v ↦ ?_, hu, ?_, fun s A ↦ ?_⟩
  · rw [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.eq_adjoint_iff]
    intro x y
    simp only [ContinuousLinearMap.comp_apply]
    have h1 : ⟪U (φ (star v) (U.symm x)), y⟫_ℂ = ⟪φ (star v) (U.symm x), U.symm y⟫_ℂ := by
      rw [← U.inner_map_map, U.apply_symm_apply]
    have h2 : ⟪x, U (φ v (U.symm y))⟫_ℂ = ⟪U.symm x, φ v (U.symm y)⟫_ℂ := by
      rw [← U.inner_map_map, U.apply_symm_apply]
    change ⟪U (φ (star v) (U.symm x)), y⟫_ℂ = ⟪x, U (φ v (U.symm y))⟫_ℂ
    rw [h1, h2, hstar v, ContinuousLinearMap.star_eq_adjoint,
      ContinuousLinearMap.adjoint_inner_left]
  · ext x; simp [hunital]
  · rw [hcone s A, PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM,
      PaperLib.CStarMatrix.clm_nonneg_iff_blockCLM]
    exact ⟨fun h ξ' ↦ by simpa [← U.inner_map_map] using h (WithLp.toLp 2 fun p ↦ U.symm (ξ' p)),
      fun h ξ ↦ by simpa [U.symm_apply_apply] using h (WithLp.toLp 2 fun p ↦ U (ξ p))⟩

/-- An abstract operator system `C` is a *free spectrahedron* if it admits a concrete realization
on a finite-dimensional Euclidean space `EuclideanSpace ℂ (Fin r)`. -/
def IsFreeSpectrahedron (C : OperatorSystemOrder V) : Prop :=
  ∃ (u : selfAdjoint V) (r : ℕ)
    (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))), C.IsRealization u φ
lemma isFreeSpectrahedron_def (C : OperatorSystemOrder V) :
    C.IsFreeSpectrahedron = ∃ (u : selfAdjoint V) (r : ℕ)
      (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))),
      C.IsRealization u φ := rfl
@[simp, grind =] lemma isFreeSpectrahedron_iff (C : OperatorSystemOrder V) :
    C.IsFreeSpectrahedron ↔ ∃ (u : selfAdjoint V) (r : ℕ)
      (φ : V →ₗ[ℂ] (EuclideanSpace ℂ (Fin r) →L[ℂ] EuclideanSpace ℂ (Fin r))),
      C.IsRealization u φ := .rfl

/-- Any concrete realization on a finite-dimensional complex Hilbert space `H` witnesses
`OperatorSystemOrder.IsFreeSpectrahedron`. -/
theorem IsRealization.isFreeSpectrahedron {C : OperatorSystemOrder V} {u : selfAdjoint V}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]
    {φ : V →ₗ[ℂ] (H →L[ℂ] H)}
    (hφ : have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H; C.IsRealization u φ) :
    C.IsFreeSpectrahedron := by
  have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H
  exact ⟨u, Module.finrank ℂ H, _, hφ.congr_linearIsometryEquiv (stdOrthonormalBasis ℂ H).repr⟩

/-- Equivalence of `OperatorSystemOrder.IsFreeSpectrahedron` with realizability on an arbitrary
finite-dimensional complex Hilbert space. -/
theorem isFreeSpectrahedron_iff_exists_finiteDimensional (C : OperatorSystemOrder V) :
    C.IsFreeSpectrahedron ↔
      ∃ (u : selfAdjoint V) (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H)
        (_ : FiniteDimensional ℂ H) (φ : V →ₗ[ℂ] (H →L[ℂ] H)),
        have : CompleteSpace H := FiniteDimensional.completeSpace ℂ H; C.IsRealization u φ :=
  ⟨fun ⟨u, r, φ, hφ⟩ ↦ ⟨u, EuclideanSpace ℂ (Fin r), inferInstance, inferInstance, inferInstance,
      φ, hφ⟩, fun ⟨_, _, _, _, _, _, hφ⟩ ↦ hφ.isFreeSpectrahedron⟩

/-- An abstract operator system `C` is a *free numerical range* if it is finitely generated as an
abstract operator system. -/
def IsFreeNumericalRange (C : OperatorSystemOrder V) : Prop :=
  ∃ (k : ℕ) (s : Fin k → ℕ) (M : ∀ j, selfAdjoint (Matrix (Fin (s j)) (Fin (s j)) V)),
    (∀ j, M j ∈ C.cone (s j)) ∧ ∀ D : OperatorSystemOrder V, (∀ j, M j ∈ D.cone (s j)) → C ≤ D
lemma isFreeNumericalRange_def (C : OperatorSystemOrder V) :
    C.IsFreeNumericalRange =
      ∃ (k : ℕ) (s : Fin k → ℕ) (M : ∀ j, selfAdjoint (Matrix (Fin (s j)) (Fin (s j)) V)),
        (∀ j, M j ∈ C.cone (s j)) ∧
          ∀ D : OperatorSystemOrder V, (∀ j, M j ∈ D.cone (s j)) → C ≤ D := rfl
@[simp, grind =] lemma isFreeNumericalRange_iff (C : OperatorSystemOrder V) :
    C.IsFreeNumericalRange ↔
      ∃ (k : ℕ) (s : Fin k → ℕ) (M : ∀ j, selfAdjoint (Matrix (Fin (s j)) (Fin (s j)) V)),
        (∀ j, M j ∈ C.cone (s j)) ∧
          ∀ D : OperatorSystemOrder V, (∀ j, M j ∈ D.cone (s j)) → C ≤ D := .rfl

private lemma exists_blockDiag_tuple :
    ∀ (k : ℕ) (s : Fin k → ℕ) (M : ∀ j, selfAdjoint (Matrix (Fin (s j)) (Fin (s j)) V)),
      ∃ (r : ℕ) (_ : 1 ≤ r) (M₀ : selfAdjoint (Matrix (Fin r) (Fin r) V)),
        ∀ E : OperatorSystemOrder V, M₀ ∈ E.cone r ↔ ∀ j, M j ∈ E.cone (s j)
  | 0, _, _ => ⟨1, le_rfl, 0, fun E ↦ ⟨fun _ j ↦ j.elim0, fun _ ↦ (E.cone 1).zero_mem⟩⟩
  | k + 1, s, M => by
    obtain ⟨r', hr', M', hM'⟩ := exists_blockDiag_tuple k (fun j ↦ s j.succ) (fun j ↦ M j.succ)
    refine ⟨s 0 + r', by omega, Matrix.hermBlockDiag (M 0) M', fun E ↦ ?_⟩
    rw [E.hermBlockDiag_mem_iff, hM' E, Fin.forall_fin_succ]

/-- **Single-generator reduction**: every free numerical range is generated as an abstract operator
system by a single positive element `M₀ ∈ C.cone r` at some level `r ≥ 1`. -/
theorem IsFreeNumericalRange.exists_single_generator {C : OperatorSystemOrder V}
    (hC : C.IsFreeNumericalRange) :
    ∃ (r : ℕ), 1 ≤ r ∧ ∃ M₀ ∈ C.cone r, ∀ D : OperatorSystemOrder V, M₀ ∈ D.cone r → C ≤ D := by
  obtain ⟨k, s, M, hMC, hmin⟩ := hC
  obtain ⟨r, hr, M₀, hiff⟩ := exists_blockDiag_tuple k s M
  exact ⟨r, hr, M₀, (hiff C).mpr hMC, fun D hMD ↦ hmin D ((hiff D).mp hMD)⟩

/-- Characterization of `OperatorSystemOrder.IsFreeNumericalRange` by a single generator at level
`r ≥ 1`. -/
theorem isFreeNumericalRange_iff_exists_single_generator (C : OperatorSystemOrder V) :
    C.IsFreeNumericalRange ↔
      ∃ (r : ℕ), 1 ≤ r ∧ ∃ M₀ ∈ C.cone r, ∀ D : OperatorSystemOrder V, M₀ ∈ D.cone r → C ≤ D :=
  ⟨IsFreeNumericalRange.exists_single_generator, fun ⟨r, _, M₀, hM₀, hmin⟩ ↦
    ⟨1, fun _ ↦ r, fun _ ↦ M₀, fun _ ↦ hM₀, fun D hD ↦ hmin D (hD 0)⟩⟩

end General

/-! ### Coordinate Specialization on `EuclideanSpace ℂ (Fin d)` -/

/-- Canonical continuous `ℝ`-linear equivalence between `selfAdjoint (EuclideanSpace ℂ (Fin d))`
and `EuclideanSpace ℝ (Fin d)`. -/
def euclideanSelfAdjointEquiv (d : ℕ) :
    selfAdjoint (EuclideanSpace ℂ (Fin d)) ≃L[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := WithLp.toLp 2 fun i ↦ ((x : EuclideanSpace ℂ (Fin d)).ofLp i).re
  invFun a := ⟨WithLp.toLp 2 fun i ↦ (a.ofLp i : ℂ), by apply (WithLp.ext_iff 2).mpr; ext i; simp⟩
  map_add' _ _ := by apply (WithLp.ext_iff 2).mpr; ext i; simp
  map_smul' r x := by
    apply (WithLp.ext_iff 2).mpr; ext i
    change ((r • (x : EuclideanSpace ℂ (Fin d))).ofLp i).re =
      r * ((x : EuclideanSpace ℂ (Fin d)).ofLp i).re
    simp [Complex.real_smul]
  left_inv x := by
    apply Subtype.ext; apply (WithLp.ext_iff 2).mpr; ext i
    exact Complex.ext rfl (Complex.conj_eq_iff_im.mp
      (congrFun (congrArg WithLp.ofLp x.prop.star_eq) i)).symm
  right_inv _ := by apply (WithLp.ext_iff 2).mpr; ext i; simp
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦
    Complex.continuous_re.comp ((PiLp.continuous_apply 2 _ i).comp continuous_subtypeVal)
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp <|
    continuous_pi fun i ↦ Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ i)) _

lemma euclideanSelfAdjointEquiv_def (d : ℕ) (x : selfAdjoint (EuclideanSpace ℂ (Fin d))) :
    euclideanSelfAdjointEquiv d x =
      WithLp.toLp 2 fun i ↦ ((x : EuclideanSpace ℂ (Fin d)).ofLp i).re := rfl
@[simp, grind =] lemma euclideanSelfAdjointEquiv_apply (d : ℕ)
    (x : selfAdjoint (EuclideanSpace ℂ (Fin d))) (i : Fin d) :
    (euclideanSelfAdjointEquiv d x).ofLp i = ((x : EuclideanSpace ℂ (Fin d)).ofLp i).re := rfl
@[simp, grind =] lemma coe_euclideanSelfAdjointEquiv_symm_apply (d : ℕ)
    (a : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    ((euclideanSelfAdjointEquiv d).symm a : EuclideanSpace ℂ (Fin d)).ofLp i = (a.ofLp i : ℂ) := rfl

/-- Canonical continuous `ℝ`-linear equivalence decomposing an `s × s` self-adjoint matrix over
`EuclideanSpace ℂ (Fin d)` into a `d`-tuple of `s × s` complex Hermitian matrices. -/
def coordHermMatrixEquiv (d s : ℕ) :
    selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) ≃L[ℝ]
      (Fin d → selfAdjoint (Matrix (Fin s) (Fin s) ℂ)) where
  toFun A i := ⟨Matrix.of fun p q ↦
      ((A : Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) p q).ofLp i, by
    ext p q; simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply]
    exact congrFun (congrArg WithLp.ofLp (Matrix.star_apply_of_selfAdjoint A q p)) i⟩
  invFun F := ⟨Matrix.of fun p q ↦ WithLp.toLp 2 fun i ↦ (F i : Matrix (Fin s) (Fin s) ℂ) p q, by
    ext p q i
    simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Matrix.of_apply,
      withLp_ofLp_star, WithLp.ofLp_toLp, Pi.star_apply]
    exact Matrix.star_apply_of_selfAdjoint (F i) q p⟩
  map_add' _ _ := by ext i p q; rfl
  map_smul' r A := by
    ext i p q
    change ((r • (A : Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) p q).ofLp i) =
      r • (((A : Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) p q).ofLp i); rfl
  left_inv A := by ext p q i; rfl
  right_inv F := by ext i p q; rfl
  continuous_toFun := by
    let hval : Continuous (fun A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) ↦
        (A : Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) := continuous_subtypeVal
    exact continuous_pi fun i ↦ Continuous.subtype_mk
      (continuous_matrix fun p q ↦ (PiLp.continuous_apply 2 _ i).comp (hval.matrix_elem p q)) _
  continuous_invFun := by
    let hval (i : Fin d) : Continuous (fun F : Fin d → selfAdjoint (Matrix (Fin s) (Fin s) ℂ) ↦
        (F i : Matrix (Fin s) (Fin s) ℂ)) :=
      continuous_subtypeVal.comp (continuous_apply i)
    exact Continuous.subtype_mk (continuous_matrix fun p q ↦
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ (hval i).matrix_elem p q)) _

lemma coordHermMatrixEquiv_def (d s : ℕ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) (i : Fin d) :
    (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) =
      Matrix.of fun p q ↦ ((A : Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) p q).ofLp i :=
  rfl
@[simp, grind =] lemma coordHermMatrixEquiv_apply (d s : ℕ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))
    (i : Fin d) (p q : Fin s) :
    (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) p q =
      ((A : Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) p q).ofLp i := rfl
@[simp, grind =] lemma coe_coordHermMatrixEquiv_symm_apply (d s : ℕ)
    (F : Fin d → selfAdjoint (Matrix (Fin s) (Fin s) ℂ)) (p q : Fin s) (i : Fin d) :
    (((coordHermMatrixEquiv d s).symm F :
        Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) p q).ofLp i =
      (F i : Matrix (Fin s) (Fin s) ℂ) p q := rfl

/-- `coordHermMatrixEquiv` intertwines `Matrix.hermCongr` coordinatewise with complex matrix
congruence `Wᴴ * · * W`. -/
@[simp] theorem coordHermMatrixEquiv_hermCongr {d s t : ℕ} (W : Matrix (Fin s) (Fin t) ℂ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) (i : Fin d) :
    coordHermMatrixEquiv d t (Matrix.hermCongr W A) i =
      Matrix.hermCongr W (coordHermMatrixEquiv d s A i) := by
  ext p q
  change ((Matrix.hermCongr W A : Matrix _ _ (EuclideanSpace ℂ (Fin d))) p q).ofLp i =
    (Matrix.hermCongr W (coordHermMatrixEquiv d s A i) : Matrix (Fin t) (Fin t) ℂ) p q
  rw [Matrix.hermCongr_apply, Matrix.hermCongr_apply]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    coordHermMatrixEquiv_apply]

/-- At level `s = 1`, `coordHermMatrixEquiv d 1` agrees entrywise with `euclideanSelfAdjointEquiv`
composed with `Matrix.hermOneContinuousLinearEquiv`. -/
theorem coordHermMatrixEquiv_one_apply {d : ℕ}
    (A : selfAdjoint (Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))))
    (i : Fin d) (p q : Fin 1) :
    (coordHermMatrixEquiv d 1 A i : Matrix (Fin 1) (Fin 1) ℂ) p q =
      ((euclideanSelfAdjointEquiv d (Matrix.hermOneContinuousLinearEquiv A)).ofLp i : ℂ) := by
  fin_cases p; fin_cases q
  simp only [coordHermMatrixEquiv_apply, euclideanSelfAdjointEquiv_apply]
  change ((A : Matrix (Fin 1) (Fin 1) (EuclideanSpace ℂ (Fin d))) 0 0).ofLp i = _
  exact Complex.ext rfl (Complex.conj_eq_iff_im.mp
    (congrFun (congrArg WithLp.ofLp (Matrix.star_apply_of_selfAdjoint A 0 0)) i))

/-- Continuous `ℝ`-linear equivalence between `s × s` self-adjoint matrices over
`EuclideanSpace ℂ (Fin d)` and `PiLp 2 (fun _ : Fin d ↦ Matrix.HermFrobenius (Fin s))`. -/
def coordHermFrobeniusEquiv (d s : ℕ) :
    selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) ≃L[ℝ]
      PiLp 2 (fun _ : Fin d ↦ Matrix.HermFrobenius (Fin s)) where
  toFun A := WithLp.toLp 2 fun i ↦
    Matrix.HermFrobenius.ofIsHermitian (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ)
      (Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d s A i).prop)
  invFun X := (coordHermMatrixEquiv d s).symm fun i ↦
    ⟨(X i).toMatrix, Matrix.isHermitian_iff_isSelfAdjoint.mp (X i).isHermitian_toMatrix⟩
  map_add' A B := by
    apply (WithLp.ext_iff 2).mpr; ext i : 1
    apply Matrix.HermFrobenius.toMatrix_injective
    simp only [WithLp.ofLp_add, Pi.add_apply, map_add, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
      AddSubgroup.coe_add]
  map_smul' r A := by
    apply (WithLp.ext_iff 2).mpr; ext i : 1
    apply Matrix.HermFrobenius.toMatrix_injective
    simp only [RingHom.id_apply, WithLp.ofLp_smul, Pi.smul_apply, map_smul,
      Matrix.HermFrobenius.toMatrix_ofIsHermitian]; rfl
  left_inv A := by
    apply (coordHermMatrixEquiv d s).injective; ext i p q
    change ((coordHermMatrixEquiv d s ((coordHermMatrixEquiv d s).symm fun j ↦
      ⟨(Matrix.HermFrobenius.ofIsHermitian (coordHermMatrixEquiv d s A j : Matrix (Fin s) (Fin s) ℂ)
        (Matrix.isHermitian_iff_isSelfAdjoint.mpr (coordHermMatrixEquiv d s A j).prop)).toMatrix,
        _⟩) i : Matrix (Fin s) (Fin s) ℂ) p q) =
      (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) p q
    rw [ContinuousLinearEquiv.apply_symm_apply]
    simp
  right_inv X := by
    apply (WithLp.ext_iff 2).mpr; ext i : 1
    apply Matrix.HermFrobenius.toMatrix_injective
    let F : Fin d → selfAdjoint (Matrix (Fin s) (Fin s) ℂ) := fun j ↦
      ⟨(X j).toMatrix, Matrix.isHermitian_iff_isSelfAdjoint.mp (X j).isHermitian_toMatrix⟩
    change (coordHermMatrixEquiv d s ((coordHermMatrixEquiv d s).symm F) i :
        Matrix (Fin s) (Fin s) ℂ) = (X i).toMatrix
    rw [ContinuousLinearEquiv.apply_symm_apply]
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp <| continuous_pi fun i ↦ by
    have hind : Topology.IsInducing (Matrix.HermFrobenius.toMatrix (n := Fin s)) := ⟨rfl⟩
    rw [hind.continuous_iff]
    exact continuous_subtypeVal.comp
      ((continuous_apply i).comp (coordHermMatrixEquiv d s).continuous)
  continuous_invFun := (coordHermMatrixEquiv d s).symm.continuous.comp <|
    continuous_pi fun i ↦ Continuous.subtype_mk
      (Matrix.HermFrobenius.continuous_toMatrix.comp (PiLp.continuous_apply 2 _ i)) _

@[simp] lemma toMatrix_coordHermFrobeniusEquiv (d s : ℕ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) (i : Fin d) :
    (coordHermFrobeniusEquiv d s A i).toMatrix =
      (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) := rfl
@[simp] lemma coordHermMatrixEquiv_coordHermFrobeniusEquiv_symm (d s : ℕ)
    (X : PiLp 2 (fun _ : Fin d ↦ Matrix.HermFrobenius (Fin s))) (i : Fin d) :
    (coordHermMatrixEquiv d s ((coordHermFrobeniusEquiv d s).symm X) i : Matrix (Fin s) (Fin s) ℂ) =
      (X i).toMatrix := by
  change (coordHermMatrixEquiv d s ((coordHermMatrixEquiv d s).symm fun j ↦
    ⟨(X j).toMatrix, Matrix.isHermitian_iff_isSelfAdjoint.mp (X j).isHermitian_toMatrix⟩) i :
      Matrix (Fin s) (Fin s) ℂ) = (X i).toMatrix
  rw [ContinuousLinearEquiv.apply_symm_apply]

end OperatorSystemOrder

open OperatorSystemOrder

namespace Matrix

/-- Classical homogeneous spectrahedral cone $\{a \in \mathbb{R}^d : \sum_i a_i M_i \succeq 0\}$. -/
def spectrahedralCone {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    Set (EuclideanSpace ℝ (Fin d)) := {a | (∑ i : Fin d, (a i : ℂ) • M i).PosSemidef}
lemma spectrahedralCone_def {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    spectrahedralCone M = {a | (∑ i : Fin d, (a i : ℂ) • M i).PosSemidef} := rfl
@[simp, grind =] lemma mem_spectrahedralCone_iff {d r : ℕ} {M : Fin d → Matrix (Fin r) (Fin r) ℂ}
    {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ spectrahedralCone M ↔ (∑ i : Fin d, (a i : ℂ) • M i).PosSemidef := .rfl

/-- Matrix-level linear matrix inequality set at level `s` for `M`. -/
def freeSpectrahedralSet {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :=
  {A | (∑ i : Fin d, Matrix.kroneckerMap (· * ·)
    (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) (M i)).PosSemidef}
lemma freeSpectrahedralSet_def {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    freeSpectrahedralSet M s = {A | (∑ i : Fin d, Matrix.kroneckerMap (· * ·)
      (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) (M i)).PosSemidef} := rfl
@[simp, grind =] lemma mem_freeSpectrahedralSet_iff {d r s : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ freeSpectrahedralSet M s ↔
      (∑ i : Fin d, Matrix.kroneckerMap (· * ·)
        (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) (M i)).PosSemidef := .rfl

/-- Matrix-level congruence cone set at level `s` generated by `M`. -/
def congruenceConeSet {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :=
  {A | ∃ (m : ℕ) (W : Fin m → Matrix (Fin r) (Fin s) ℂ),
    ∀ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) =
      ∑ j : Fin m, (W j)ᴴ * M i * W j}
lemma congruenceConeSet_def {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (s : ℕ) :
    congruenceConeSet M s = {A | ∃ (m : ℕ) (W : Fin m → Matrix (Fin r) (Fin s) ℂ),
      ∀ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) =
        ∑ j : Fin m, (W j)ᴴ * M i * W j} := rfl
@[simp, grind =] lemma mem_congruenceConeSet_iff {d r s : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ congruenceConeSet M s ↔ ∃ (m : ℕ) (W : Fin m → Matrix (Fin r) (Fin s) ℂ),
      ∀ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) =
        ∑ j : Fin m, (W j)ᴴ * M i * W j := .rfl

/-- Joint numerical range $\{(v^* M_1 v, \dots, v^* M_d v) \in \mathbb{R}^d : \|v\|_2 = 1\}$. -/
def euclidJointNumericalRange {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {a | ∃ v : EuclideanSpace ℂ (Fin r), ‖v‖ = 1 ∧
    ∀ i : Fin d, a i = (star v.ofLp ⬝ᵥ (M i *ᵥ v.ofLp)).re}
lemma euclidJointNumericalRange_def {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) :
    euclidJointNumericalRange M = {a | ∃ v : EuclideanSpace ℂ (Fin r), ‖v‖ = 1 ∧
      ∀ i : Fin d, a i = (star v.ofLp ⬝ᵥ (M i *ᵥ v.ofLp)).re} := rfl
@[simp, grind =] lemma mem_euclidJointNumericalRange_iff {d r : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ euclidJointNumericalRange M ↔ ∃ v : EuclideanSpace ℂ (Fin r), ‖v‖ = 1 ∧
      ∀ i : Fin d, a i = (star v.ofLp ⬝ᵥ (M i *ᵥ v.ofLp)).re := .rfl

/-- Continuous `ℝ`-linear map evaluating $\sum_i a_i M_i$ inside `Matrix.HermFrobenius (Fin r)`. -/
def lmiHermCLM {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ) (hM : ∀ i, (M i).IsHermitian) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] Matrix.HermFrobenius (Fin r) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun a ↦ ∑ i : Fin d, a i • Matrix.HermFrobenius.ofIsHermitian (M i) (hM i)
      map_add' := fun _ _ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.smul_sum, smul_smul] }

@[simp] lemma toMatrix_lmiHermCLM {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (a : EuclideanSpace ℝ (Fin d)) :
    (lmiHermCLM M hM a).toMatrix = ∑ i : Fin d, (a i : ℂ) • M i := by
  simp only [lmiHermCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    map_sum, map_smul, Matrix.HermFrobenius.toMatrix_ofIsHermitian]
  exact Finset.sum_congr rfl fun i _ ↦ by ext k l; simp [Complex.real_smul]

/-- Continuous `ℝ`-linear map evaluating $\sum_i A_i \otimes M_i$ inside
`Matrix.HermFrobenius (Fin s × Fin r)`. -/
def freeLmiHermCLM {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (s : ℕ) :
    selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))) →L[ℝ]
      Matrix.HermFrobenius (Fin s × Fin r) :=
  (LinearMap.toContinuousLinearMap
    { toFun := fun X : PiLp 2 (fun _ : Fin d ↦ Matrix.HermFrobenius (Fin s)) ↦
        Matrix.HermFrobenius.ofIsHermitian (∑ i : Fin d, (X i).toMatrix ⊗ₖ M i) (by
          rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          ext ⟨p₁, k₁⟩ ⟨p₂, k₂⟩
          simp only [Matrix.conjTranspose_apply, Matrix.kronecker_apply, star_mul]
          have hp : star ((X i).toMatrix p₂ p₁) = (X i).toMatrix p₁ p₂ := by
            simpa [Matrix.conjTranspose_apply] using
              congrFun (congrFun (X i).isHermitian_toMatrix p₁) p₂
          have hk : star (M i k₂ k₁) = M i k₁ k₂ := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun (hM i) k₁) k₂
          rw [hp, hk, mul_comm])
      map_add' := fun _ _ ↦ by
        ext ⟨p₁, k₁⟩ ⟨p₂, k₂⟩; simp [Matrix.sum_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := fun c X ↦ by
        ext ⟨p₁, k₁⟩ ⟨p₂, k₂⟩
        simp only [RingHom.id_apply, Matrix.HermFrobenius.toMatrix_ofIsHermitian,
          WithLp.ofLp_smul, Pi.smul_apply, map_smul, Matrix.sum_apply, Matrix.kronecker_apply,
          Matrix.smul_apply, Complex.real_smul, Finset.mul_sum, mul_assoc] }).comp
    (coordHermFrobeniusEquiv d s).toContinuousLinearMap

@[simp] lemma toMatrix_freeLmiHermCLM {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (s : ℕ)
    (A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :
    (freeLmiHermCLM M hM s A).toMatrix =
      ∑ i : Fin d, (coordHermMatrixEquiv d s A i : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ M i := by
  change (∑ i : Fin d, ((coordHermFrobeniusEquiv d s A i).toMatrix) ⊗ₖ M i) = _
  simp_rw [toMatrix_coordHermFrobeniusEquiv]

end Matrix

namespace ProperCone

/-- Classical spectrahedral cone bundled as a `ProperCone ℝ (EuclideanSpace ℝ (Fin d))`. -/
def spectrahedralCone {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) : ProperCone ℝ (EuclideanSpace ℝ (Fin d)) :=
  (ProperCone.hermPsdCone (Fin r)).comap (Matrix.lmiHermCLM M hM)
lemma spectrahedralCone_def {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) :
    spectrahedralCone M hM = (ProperCone.hermPsdCone (Fin r)).comap (Matrix.lmiHermCLM M hM) := rfl
@[simp] theorem coe_spectrahedralCone {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) :
    (spectrahedralCone M hM : Set (EuclideanSpace ℝ (Fin d))) = Matrix.spectrahedralCone M := by
  ext a; simp [spectrahedralCone_def]
@[simp, grind =] lemma mem_spectrahedralCone_iff {d r : ℕ} {M : Fin d → Matrix (Fin r) (Fin r) ℂ}
    {hM : ∀ i, (M i).IsHermitian} {a : EuclideanSpace ℝ (Fin d)} :
    a ∈ spectrahedralCone M hM ↔ (∑ i : Fin d, (a i : ℂ) • M i).PosSemidef := by
  rw [← SetLike.mem_coe, coe_spectrahedralCone, Matrix.mem_spectrahedralCone_iff]

/-- Matrix-level free spectrahedral proper cone at level `s` when every `M i` is Hermitian. -/
def freeSpectrahedralCone {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (s : ℕ) :
    ProperCone ℝ (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))) :=
  (ProperCone.hermPsdCone (Fin s × Fin r)).comap (Matrix.freeLmiHermCLM M hM s)
@[simp] theorem coe_freeSpectrahedralCone {d r : ℕ} (M : Fin d → Matrix (Fin r) (Fin r) ℂ)
    (hM : ∀ i, (M i).IsHermitian) (s : ℕ) :
    (freeSpectrahedralCone M hM s :
        Set (selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d))))) =
      Matrix.freeSpectrahedralSet M s :=
  Set.ext fun A ↦ by
    change A ∈ freeSpectrahedralCone M hM s ↔ A ∈ Matrix.freeSpectrahedralSet M s
    simp [freeSpectrahedralCone]
@[simp, grind =] lemma mem_freeSpectrahedralCone_iff {d r s : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ} {hM : ∀ i, (M i).IsHermitian}
    {A : selfAdjoint (Matrix (Fin s) (Fin s) (EuclideanSpace ℂ (Fin d)))} :
    A ∈ freeSpectrahedralCone M hM s ↔ A ∈ Matrix.freeSpectrahedralSet M s := by
  rw [← SetLike.mem_coe, coe_freeSpectrahedralCone]

end ProperCone

namespace Matrix

/-- Rectangular matrix-sum distributivity `A * ∑ f = ∑ (A * f)`. -/
lemma rect_mul_sum {l m n ι : Type*} [Fintype m] (s : Finset ι) (A : Matrix l m ℂ)
    (f : ι → Matrix m n ℂ) : A * (∑ i ∈ s, f i) = ∑ i ∈ s, A * f i := by
  ext p q; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.mul_sum]; exact Finset.sum_comm

/-- Rectangular matrix-sum distributivity `(∑ f) * B = ∑ (f * B)`. -/
lemma rect_sum_mul {l m n ι : Type*} [Fintype m] (s : Finset ι) (f : ι → Matrix l m ℂ)
    (B : Matrix m n ℂ) : (∑ i ∈ s, f i) * B = ∑ i ∈ s, f i * B := by
  ext p q; simp only [Matrix.mul_apply, Matrix.sum_apply, Finset.sum_mul]; exact Finset.sum_comm

/-- **Kernel-annihilation lemma**: if `u` lies in the interior of `ProperCone.spectrahedralCone M`,
then every vector `v ∈ ker (∑ i, u_i M_i)` is annihilated by each individual matrix `M i`. -/
theorem mulVec_eq_zero_of_mem_interior_spectrahedralCone {d r : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ} (hM : ∀ i, (M i).IsHermitian)
    {u : EuclideanSpace ℝ (Fin d)} (hu : u ∈ interior (ProperCone.spectrahedralCone M hM : Set _))
    {v : Fin r → ℂ} (hv : (∑ j : Fin d, (u j : ℂ) • M j) *ᵥ v = 0) (i : Fin d) :
    M i *ᵥ v = 0 := by
  rw [ProperCone.coe_spectrahedralCone] at hu
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hu)
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  let e_i : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i 1
  have hnorm_e : ‖δ • e_i‖ < ε := by
    rw [norm_smul, Real.norm_of_nonneg hδ.le, PiLp.norm_single, norm_one, mul_one]
    exact half_lt_self hε
  have h_plus : (∑ j : Fin d, ((u + δ • e_i) j : ℂ) • M j).PosSemidef :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm_e)
  have h_minus : (∑ j : Fin d, ((u - δ • e_i) j : ℂ) • M j).PosSemidef :=
    hball (by simpa [Metric.mem_ball, dist_eq_norm] using hnorm_e)
  have h_single : (∑ j : Fin d, ((δ • e_i) j : ℂ) • M j) = (δ : ℂ) • M i := by
    rw [Finset.sum_eq_single i]; · simp [e_i]
    · intro j _ hj; simp [e_i, hj]
    · intro hi; exact False.elim (hi (Finset.mem_univ i))
  have h_eval_plus : (∑ j : Fin d, ((u + δ • e_i) j : ℂ) • M j) =
      (∑ j : Fin d, (u j : ℂ) • M j) + (δ : ℂ) • M i := by
    simp only [WithLp.ofLp_add, Pi.add_apply, Complex.ofReal_add, add_smul, Finset.sum_add_distrib]
    exact congrArg _ h_single
  have h_eval_minus : (∑ j : Fin d, ((u - δ • e_i) j : ℂ) • M j) =
      (∑ j : Fin d, (u j : ℂ) • M j) - (δ : ℂ) • M i := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, Complex.ofReal_sub, sub_smul, Finset.sum_sub_distrib]
    exact congrArg _ h_single
  rw [h_eval_plus] at h_plus; rw [h_eval_minus] at h_minus
  have hq_plus := h_plus.dotProduct_mulVec_nonneg v
  have hq_minus := h_minus.dotProduct_mulVec_nonneg v
  rw [Matrix.add_mulVec, hv, zero_add] at hq_plus
  rw [Matrix.sub_mulVec, hv, zero_sub, dotProduct_neg] at hq_minus
  have hq_zero : star v ⬝ᵥ (((∑ j : Fin d, (u j : ℂ) • M j) + (δ : ℂ) • M i) *ᵥ v) = 0 := by
    rw [Matrix.add_mulVec, hv, zero_add]; exact le_antisymm (neg_nonneg.mp hq_minus) hq_plus
  have hsum_zero := h_plus.dotProduct_mulVec_zero_iff.mp hq_zero
  rw [Matrix.add_mulVec, hv, zero_add, Matrix.smul_mulVec] at hsum_zero
  exact (smul_eq_zero.mp hsum_zero).resolve_left (Complex.ofReal_ne_zero.mpr hδ.ne')

private lemma kroneckerMap_sum_conjTranspose_intertwine {d s r₁ r₂ : ℕ}
    (A : Fin d → Matrix (Fin s) (Fin s) ℂ) (M : Fin d → Matrix (Fin r₁) (Fin r₁) ℂ)
    (C : Matrix (Fin r₁) (Fin r₂) ℂ) :
    (∑ i : Fin d, Matrix.kroneckerMap (· * ·) (A i) (Cᴴ * M i * C)) =
      (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) ℂ) C)ᴴ *
        (∑ i : Fin d, Matrix.kroneckerMap (· * ·) (A i) (M i)) *
        Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin s) (Fin s) ℂ) C := by
  change (∑ i : Fin d, A i ⊗ₖ (Cᴴ * M i * C)) =
    ((1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ C)ᴴ * (∑ i : Fin d, A i ⊗ₖ M i) *
      ((1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ C)
  have hct : ((1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ C)ᴴ = (1 : Matrix (Fin s) (Fin s) ℂ) ⊗ₖ Cᴴ := by
    ext ⟨p₁, k₁⟩ ⟨p₂, k₂⟩; by_cases hp : p₁ = p₂
    · subst hp; simp [Matrix.conjTranspose_apply]
    · simp [hp, Ne.symm hp, Matrix.conjTranspose_apply]
  rw [hct, rect_mul_sum, rect_sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]

private lemma exists_unital_intertwiners {d r : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ} (hM : ∀ i, (M i).IsHermitian)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ interior (ProperCone.spectrahedralCone M hM : Set _)) :
    ∃ (r' : ℕ) (M' : Fin d → Matrix (Fin r') (Fin r') ℂ)
      (C₁ : Matrix (Fin r) (Fin r') ℂ) (C₂ : Matrix (Fin r') (Fin r) ℂ),
      (∀ i, (M' i).IsHermitian) ∧ (∑ i : Fin d, (u i : ℂ) • M' i = 1) ∧
      (∀ i, M' i = C₁ᴴ * M i * C₁) ∧ (∀ i, M i = C₂ᴴ * M' i * C₂) := by
  classical
  open scoped MatrixOrder in
  let P₀ : Matrix (Fin r) (Fin r) ℂ := ∑ i : Fin d, (u i : ℂ) • M i
  have hP₀_psd : P₀.PosSemidef := ProperCone.mem_spectrahedralCone_iff.mp (interior_subset hu)
  let K : Submodule ℂ (EuclideanSpace ℂ (Fin r)) := LinearMap.ker (Matrix.toEuclideanLin P₀)
  let r' : ℕ := Module.finrank ℂ Kᗮ
  let b := stdOrthonormalBasis ℂ Kᗮ
  let Vm : Matrix (Fin r) (Fin r') ℂ :=
    Matrix.of fun k j ↦ ((b j : EuclideanSpace ℂ (Fin r)).ofLp k)
  have hVV_id : Vmᴴ * Vm = 1 := by
    ext j₁ j₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Vm, Matrix.of_apply, Matrix.one_apply]
    have hinner : (∑ x : Fin r, star ((b j₁ : EuclideanSpace ℂ (Fin r)).ofLp x) *
        (b j₂ : EuclideanSpace ℂ (Fin r)).ofLp x) =
        ⟪(b j₁ : EuclideanSpace ℂ (Fin r)), (b j₂ : EuclideanSpace ℂ (Fin r))⟫_ℂ := by
      simp [PiLp.inner_apply, mul_comm]
    rw [hinner]
    exact (Submodule.coe_inner Kᗮ (b j₁) (b j₂)).symm.trans
      (orthonormal_iff_ite.mp b.orthonormal j₁ j₂)
  have hVV_proj (x : Fin r → ℂ) :
      Vm *ᵥ (Vmᴴ *ᵥ x) = (Kᗮ.starProjection (WithLp.toLp 2 x)).ofLp := by
    have hexp : Kᗮ.starProjection (WithLp.toLp 2 x) =
        ∑ j : Fin r', ⟪(b j : EuclideanSpace ℂ (Fin r)), WithLp.toLp 2 x⟫_ℂ •
          (b j : EuclideanSpace ℂ (Fin r)) := by
      rw [Submodule.starProjection_apply, b.orthogonalProjectionOnto_apply_eq_sum,
        Submodule.coe_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ rfl
    rw [hexp]; ext k
    simp only [Matrix.mulVec, dotProduct, Vm, Matrix.of_apply, Matrix.conjTranspose_apply,
      WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
      PiLp.inner_apply, RCLike.inner_apply, starRingEnd_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_comm]; congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hM_ker_orth (i : Fin d) (x : Fin r → ℂ) : (M i * (Vm * Vmᴴ)) *ᵥ x = M i *ᵥ x := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have hdecomp :=
      Submodule.starProjection_add_starProjection_orthogonal (K := K) (WithLp.toLp 2 x)
    let x₀ := (K.starProjection (WithLp.toLp 2 x)).ofLp
    have hx₀_ker : P₀ *ᵥ x₀ = 0 :=
      congrArg WithLp.ofLp (Submodule.starProjection_apply_mem K (WithLp.toLp 2 x))
    have hMx₀ : M i *ᵥ x₀ = 0 := mulVec_eq_zero_of_mem_interior_spectrahedralCone hM hu hx₀_ker i
    have hx_eq : x = x₀ + Vm *ᵥ (Vmᴴ *ᵥ x) := by
      rw [hVV_proj]; exact (congrArg WithLp.ofLp hdecomp).symm
    conv_rhs => rw [hx_eq, Matrix.mulVec_add, hMx₀, zero_add]
  have hMQ (i : Fin d) : M i * (Vm * Vmᴴ) = M i :=
    Matrix.ext fun k l ↦ by
      simpa [Matrix.mulVec_single_one] using congrFun (hM_ker_orth i (Pi.single l 1)) k
  have hQM (i : Fin d) : (Vm * Vmᴴ) * M i = M i := by
    have hct := congrArg Matrix.conjTranspose (hMQ i)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      (hM i).eq] at hct
  let N : Fin d → Matrix (Fin r') (Fin r') ℂ := fun i ↦ Vmᴴ * M i * Vm
  have hM_compress (i : Fin d) : Vm * N i * Vmᴴ = M i := by
    dsimp only [N]
    calc Vm * (Vmᴴ * M i * Vm) * Vmᴴ = ((Vm * Vmᴴ) * M i) * (Vm * Vmᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = M i := by rw [hQM i, hMQ i]
  let P₁ : Matrix (Fin r') (Fin r') ℂ := Vmᴴ * P₀ * Vm
  have hP₁_sum : ∑ i : Fin d, (u i : ℂ) • N i = P₁ := by
    dsimp only [N, P₁, P₀]; rw [rect_mul_sum, rect_sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Matrix.mul_smul, Matrix.smul_mul]
  have hP₁_psd : P₁.PosSemidef := hP₀_psd.conjTranspose_mul_mul_same Vm
  have hP₁_pd : P₁.PosDef := hP₁_psd.posDef_iff_mulVec_injective.mpr fun z₁ z₂ hz ↦ by
    have hz0 : P₁ *ᵥ (z₁ - z₂) = 0 := by rw [Matrix.mulVec_sub, hz, sub_self]
    have hq0 : star (Vm *ᵥ (z₁ - z₂)) ⬝ᵥ (P₀ *ᵥ (Vm *ᵥ (z₁ - z₂))) = 0 := by
      have h1 : star (z₁ - z₂) ⬝ᵥ (P₁ *ᵥ (z₁ - z₂)) = 0 := by rw [hz0, dotProduct_zero]
      simpa only [P₁, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_conjTranspose,
        star_star] using h1
    have hker : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) ∈ K := by
      change WithLp.toLp 2 (P₀ *ᵥ (Vm *ᵥ (z₁ - z₂))) = 0
      rw [hP₀_psd.dotProduct_mulVec_zero_iff.mp hq0]; rfl
    have horth : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) ∈ Kᗮ := by
      have hspan : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) =
          ∑ j : Fin r', (z₁ - z₂) j • (b j : EuclideanSpace ℂ (Fin r)) := by
        apply (WithLp.ext_iff 2).mpr; ext k; simp [Matrix.mulVec, dotProduct, Vm, mul_comm]
      rw [hspan]; exact Submodule.sum_mem Kᗮ fun j _ ↦ Kᗮ.smul_mem ((z₁ - z₂) j) (b j).prop
    have hmem_bot : WithLp.toLp 2 (Vm *ᵥ (z₁ - z₂)) ∈
        (⊥ : Submodule ℂ (EuclideanSpace ℂ (Fin r))) :=
      K.inf_orthogonal_eq_bot ▸ Submodule.mem_inf.mpr ⟨hker, horth⟩
    have hv0 : Vm *ᵥ (z₁ - z₂) = 0 := congrArg WithLp.ofLp ((Submodule.mem_bot ℂ).mp hmem_bot)
    have hz_diff : z₁ - z₂ = 0 := by
      calc z₁ - z₂ = (Vmᴴ * Vm) *ᵥ (z₁ - z₂) := by rw [hVV_id, Matrix.one_mulVec]
        _ = Vmᴴ *ᵥ (Vm *ᵥ (z₁ - z₂)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hv0, Matrix.mulVec_zero]
    exact sub_eq_zero.mp hz_diff
  let R : Matrix (Fin r') (Fin r') ℂ := CFC.sqrt P₁
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg P₁)
  have hRR : R * R = P₁ := CFC.sqrt_mul_sqrt_self P₁ hP₁_psd.nonneg
  have hR_pd : R.PosDef := hR_psd.posDef_iff_mulVec_injective.mpr fun x y hxy ↦
    hP₁_pd.mulVec_injective <| by rw [← hRR, ← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_mulVec]
  let S : Matrix (Fin r') (Fin r') ℂ := R⁻¹
  have hR_herm : R.IsHermitian := hR_psd.isHermitian
  have hS_herm : S.IsHermitian := hR_pd.inv.isHermitian
  have hR_det : IsUnit R.det := (Matrix.isUnit_iff_isUnit_det R).mp hR_pd.isUnit
  have hRS : R * S = 1 := Matrix.mul_nonsing_inv R hR_det
  have hSR : S * R = 1 := Matrix.nonsing_inv_mul R hR_det
  let C₁ : Matrix (Fin r) (Fin r') ℂ := Vm * S
  let C₂ : Matrix (Fin r') (Fin r) ℂ := R * Vmᴴ
  let M' : Fin d → Matrix (Fin r') (Fin r') ℂ := fun i ↦ C₁ᴴ * M i * C₁
  have hM'_herm (i : Fin d) : (M' i).IsHermitian := isHermitian_conjTranspose_mul_mul C₁ (hM i)
  have hM'_unital : ∑ i : Fin d, (u i : ℂ) • M' i = 1 := by
    have hsum : ∑ i : Fin d, (u i : ℂ) • M' i = S * P₁ * S := by
      rw [← hP₁_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [M', C₁, N, Matrix.conjTranspose_mul, hS_herm.eq, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_assoc]
    rw [hsum, ← hRR]
    calc S * (R * R) * S = (S * R) * (R * S) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hSR, hRS, Matrix.mul_one]
  have hM_intertwine (i : Fin d) : M i = C₂ᴴ * M' i * C₂ := by
    symm
    simp only [C₂, M', C₁, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hR_herm.eq, hS_herm.eq]
    calc (Vm * R) * (S * Vmᴴ * M i * (Vm * S)) * (R * Vmᴴ)
        = Vm * (R * S) * (Vmᴴ * M i * Vm) * (S * R) * Vmᴴ := by simp only [Matrix.mul_assoc]
      _ = Vm * N i * Vmᴴ := by rw [hRS, hSR, Matrix.mul_one, Matrix.mul_one]
      _ = M i := hM_compress i
  exact ⟨r', M', C₁, C₂, hM'_herm, hM'_unital, fun _ ↦ rfl, hM_intertwine⟩

/-- **Kernel-splitting and unital normalization theorem**: compressing `(M i)` onto the orthogonal
complement of `ker (∑ i, u_i M_i)` and conjugating by `(P₁)^{-1/2}` yields a unital Hermitian tuple
`M'` defining the exact same classical spectrahedral cone, free spectrahedral sets, and congruence
cones at all matrix levels `s`. -/
theorem exists_unital_reduction_of_mem_interior_spectrahedralCone {d r : ℕ}
    {M : Fin d → Matrix (Fin r) (Fin r) ℂ} (hM : ∀ i, (M i).IsHermitian)
    {u : EuclideanSpace ℝ (Fin d)}
    (hu : u ∈ interior (ProperCone.spectrahedralCone M hM : Set _)) :
    ∃ (r' : ℕ) (M' : Fin d → Matrix (Fin r') (Fin r') ℂ)
      (C₁ : Matrix (Fin r) (Fin r') ℂ) (C₂ : Matrix (Fin r') (Fin r) ℂ),
      (∀ i, (M' i).IsHermitian) ∧ (∑ i : Fin d, (u i : ℂ) • M' i = 1) ∧
      (∀ i, M' i = C₁ᴴ * M i * C₁) ∧ (∀ i, M i = C₂ᴴ * M' i * C₂) ∧
      spectrahedralCone M' = spectrahedralCone M ∧
      (∀ s, freeSpectrahedralSet M' s = freeSpectrahedralSet M s) ∧
      (∀ s, congruenceConeSet M' s = congruenceConeSet M s) := by
  obtain ⟨r', M', C₁, C₂, hM'_herm, hM'_unital, hM'_eq, hM_eq⟩ :=
    exists_unital_intertwiners hM hu
  refine ⟨r', M', C₁, C₂, hM'_herm, hM'_unital, hM'_eq, hM_eq, ?_, ?_, ?_⟩
  · ext a; simp only [mem_spectrahedralCone_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · have hc := h.conjTranspose_mul_mul_same C₂
      rw [rect_mul_sum, rect_sum_mul] at hc
      simpa only [Matrix.mul_smul, Matrix.smul_mul, ← hM_eq] using hc
    · have hc := h.conjTranspose_mul_mul_same C₁
      rw [rect_mul_sum, rect_sum_mul] at hc
      simpa only [Matrix.mul_smul, Matrix.smul_mul, ← hM'_eq] using hc
  · intro s; ext A; rw [mem_freeSpectrahedralSet_iff, mem_freeSpectrahedralSet_iff]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simp_rw [hM_eq]; rw [kroneckerMap_sum_conjTranspose_intertwine]
      exact h.conjTranspose_mul_mul_same _
    · simp_rw [hM'_eq]; rw [kroneckerMap_sum_conjTranspose_intertwine]
      exact h.conjTranspose_mul_mul_same _
  · intro s; ext A; simp only [mem_congruenceConeSet_iff]
    refine ⟨fun ⟨m, W, hW⟩ ↦ ⟨m, fun j ↦ C₁ * W j, fun i ↦ ?_⟩,
      fun ⟨m, W, hW⟩ ↦ ⟨m, fun j ↦ C₂ * W j, fun i ↦ ?_⟩⟩
    · rw [hW i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM'_eq i]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    · rw [hW i]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hM_eq i]; simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

end Matrix

/-! ### Carathéodory Closedness, Salience, and Hilbert-Span Solidity Helpers -/

namespace OperatorSystemOrder

section CompactConicHull

private lemma clusterPt_eq_of_tendsto_t2 {α β : Type*} [TopologicalSpace β] [T2Space β]
    {l : Filter α} {f : α → β} {c z : β}
    (hcl : ClusterPt c (Filter.map f l)) (ht : Filter.Tendsto f l (𝓝 z)) : c = z :=
  tendsto_nhds_unique' hcl (Filter.tendsto_id.mono_left inf_le_left)
    ((show Filter.Tendsto id (Filter.map f l) (𝓝 z) from ht).mono_left inf_le_right)

/-- Carathéodory bounded conic representation over a compact positive slice `S₀`. -/
lemma caratheodory_bounded_conic_rep {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {S₀ : Set F} (hSne : S₀.Nonempty) (φ : F →L[ℝ] ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hpos : ∀ x ∈ S₀, δ ≤ φ x) {z : F}
    (hz : ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → F),
      (∀ j, 0 ≤ c j) ∧ (∀ j, x j ∈ S₀) ∧ z = ∑ j : Fin m, c j • x j) :
    ∃ (c : Fin (Module.finrank ℝ F + 1) → ℝ) (x : Fin (Module.finrank ℝ F + 1) → F),
      (∀ k, 0 ≤ c k) ∧ (∀ k, c k ≤ φ z / δ) ∧ (∀ k, x k ∈ S₀) ∧ z = ∑ k, c k • x k := by
  classical
  let N := Module.finrank ℝ F + 1
  obtain ⟨x₀, hx₀⟩ := hSne
  obtain ⟨m, c₀, y₀, hc₀, hy₀, rfl⟩ := hz
  let Csum : ℝ := ∑ j : Fin m, c₀ j
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun j _ ↦ hc₀ j : 0 ≤ Csum) with hC0 | hCpos
  · have hc_zero : ∀ j : Fin m, c₀ j = 0 := fun j ↦
      (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦ hc₀ j').mp hC0.symm j (Finset.mem_univ j)
    have hz0 : (∑ j : Fin m, c₀ j • y₀ j) = 0 := by simp [hc_zero]
    exact ⟨0, fun _ ↦ x₀, fun _ ↦ le_rfl, fun _ ↦ by simp [hz0], fun _ ↦ hx₀, by simp [hz0]⟩
  · have hmem_ch : Csum⁻¹ • (∑ j : Fin m, c₀ j • y₀ j) ∈ convexHull ℝ S₀ := by
      rw [Finset.smul_sum]; simp_rw [smul_smul]
      exact (convex_convexHull ℝ S₀).sum_mem
        (fun j _ ↦ mul_nonneg (inv_nonneg.mpr hCpos.le) (hc₀ j))
        (by rw [← Finset.mul_sum, inv_mul_cancel₀ hCpos.ne'])
        (fun j _ ↦ subset_convexHull ℝ S₀ (hy₀ j))
    obtain ⟨ι, hι, y, w, hy_sub, h_aff, hw_pos, _, hy_eq⟩ :=
      eq_pos_convex_span_of_mem_convexHull hmem_ch
    let _ : Fintype ι := hι
    have hcard : Fintype.card ι ≤ N :=
      h_aff.card_le_finrank_succ.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
    let emb : ι ↪ Fin N := (Fintype.equivFin ι).toEmbedding.trans (Fin.castLEEmb hcard)
    let c' : Fin N → ℝ := fun k ↦ if h : ∃ i : ι, emb i = k then Csum * w h.choose else 0
    let y' : Fin N → F := fun k ↦ if h : ∃ i : ι, emb i = k then y h.choose else x₀
    have hc'_nonneg : ∀ k : Fin N, 0 ≤ c' k := fun k ↦ by
      dsimp only [c']; split_ifs with h
      · exact mul_nonneg hCpos.le (hw_pos h.choose).le
      · exact le_rfl
    have hy'_mem : ∀ k : Fin N, y' k ∈ S₀ := fun k ↦ by
      dsimp only [y']; split_ifs with h
      · exact hy_sub (Set.mem_range_self h.choose)
      · exact hx₀
    have hsum_eq : (∑ k : Fin N, c' k • y' k) = ∑ j : Fin m, c₀ j • y₀ j := by
      have himg : (∑ k : Fin N, c' k • y' k) = ∑ k ∈ Finset.univ.map emb, c' k • y' k := by
        symm; refine Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ ?_
        have hnot : ¬ ∃ i : ι, emb i = k := by simpa [Finset.mem_map] using hk
        simp [c', hnot]
      rw [himg, Finset.sum_map]
      have hterm (i : ι) : c' (emb i) • y' (emb i) = (Csum * w i) • y i := by
        have hex : ∃ i' : ι, emb i' = emb i := ⟨i, rfl⟩
        have hc_eq : c' (emb i) = Csum * w hex.choose := by
          dsimp only [c']; split_ifs; rfl
        have hy_eq' : y' (emb i) = y hex.choose := by
          dsimp only [y']; split_ifs; rfl
        rw [hc_eq, hy_eq', emb.injective hex.choose_spec]
      simp_rw [hterm, mul_smul, ← Finset.smul_sum, hy_eq]
      rw [smul_inv_smul₀ hCpos.ne']
    have hc'_le : ∀ k : Fin N, c' k ≤ φ (∑ j : Fin m, c₀ j • y₀ j) / δ := fun k ↦ by
      rw [← hsum_eq, map_sum, le_div_iff₀ hδ]
      calc c' k * δ ≤ c' k * φ (y' k) :=
            mul_le_mul_of_nonneg_left (hpos (y' k) (hy'_mem k)) (hc'_nonneg k)
        _ = φ (c' k • y' k) := by rw [map_smul, smul_eq_mul]
        _ ≤ ∑ k' : Fin N, φ (c' k' • y' k') :=
            Finset.single_le_sum (f := fun k' : Fin N ↦ φ (c' k' • y' k'))
              (fun k' _ ↦ by
                rw [map_smul, smul_eq_mul]
                exact mul_nonneg (hc'_nonneg k') (hδ.le.trans (hpos _ (hy'_mem k'))))
              (Finset.mem_univ k)
    exact ⟨c', y', hc'_nonneg, hc'_le, hy'_mem, hsum_eq.symm⟩

/-- Closed conic hull of a compact set `S₀` separated from `0` by `φ x ≥ δ > 0`. -/
def properConeOfCompactPosSlice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] (S₀ : Set F) (hS₀ : IsCompact S₀) (φ : F →L[ℝ] ℝ) {δ : ℝ}
    (hδ : 0 < δ) (hpos : ∀ x ∈ S₀, δ ≤ φ x) : ProperCone ℝ F where
  carrier := {z | ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → F),
    (∀ j, 0 ≤ c j) ∧ (∀ j, x j ∈ S₀) ∧ z = ∑ j : Fin m, c j • x j}
  zero_mem' := ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
  add_mem' := by
    rintro z₁ z₂ ⟨m₁, c₁, x₁, hc₁, hx₁, rfl⟩ ⟨m₂, c₂, x₂, hc₂, hx₂, rfl⟩
    refine ⟨m₁ + m₂, Fin.addCases (motive := fun _ ↦ ℝ) c₁ c₂,
      Fin.addCases (motive := fun _ ↦ F) x₁ x₂, ?_, ?_, ?_⟩
    · intro k; refine Fin.addCases (motive := fun k ↦
        0 ≤ Fin.addCases (motive := fun _ ↦ ℝ) c₁ c₂ k)
        (fun i ↦ by simp [hc₁ i]) (fun j ↦ by simp [hc₂ j]) k
    · intro k; refine Fin.addCases (motive := fun k ↦
        Fin.addCases (motive := fun _ ↦ F) x₁ x₂ k ∈ S₀)
        (fun i ↦ by simp [hx₁ i]) (fun j ↦ by simp [hx₂ j]) k
    · rw [Fin.sum_univ_add]; simp [Fin.addCases_left, Fin.addCases_right]
  smul_mem' := by
    rintro ⟨r, hr⟩ z ⟨m, c, x, hc, hx, rfl⟩
    refine ⟨m, fun j ↦ r * c j, x, fun j ↦ mul_nonneg hr (hc j), hx, ?_⟩
    change r • (∑ j : Fin m, c j • x j) = _
    rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun j _ ↦ smul_smul r (c j) (x j)
  isClosed' := by
    rcases S₀.eq_empty_or_nonempty with rfl | hSne
    · have h0 : {z : F | ∃ (m : ℕ) (c : Fin m → ℝ) (x : Fin m → F),
          (∀ j, 0 ≤ c j) ∧ (∀ j, x j ∈ (∅ : Set F)) ∧ z = ∑ j : Fin m, c j • x j} = {0} := by
        ext z; simp only [Set.mem_empty_iff_false, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        refine ⟨fun ⟨m, _, _, _, hx, hz⟩ ↦ ?_, fun hz ↦ ?_⟩
        · rcases m with _ | m; · simpa using hz
          · exact False.elim (hx 0)
        · subst hz; exact ⟨0, Fin.elim0, Fin.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, by simp⟩
      rw [h0]; exact isClosed_singleton
    · refine IsSeqClosed.isClosed fun u z hu hlim ↦ ?_
      let N := Module.finrank ℝ F + 1
      choose cseq yseq hc_nonneg hc_le hy_mem hu_eq using fun n ↦
        caratheodory_bounded_conic_rep hSne φ hδ hpos (hu n)
      let B : ℝ := max (φ z / δ + 1) 0
      have h_ev : ∀ᶠ n in Filter.atTop, φ (u n) / δ < φ z / δ + 1 :=
        ((φ.continuous.tendsto z).comp hlim |>.div_const δ).eventually
          (gt_mem_nhds (lt_add_one (φ z / δ)))
      let Kprod : Set ((Fin N → ℝ) × (Fin N → F)) :=
        (Set.univ.pi fun _ : Fin N ↦ Set.Icc (0 : ℝ) B) ×ˢ (Set.univ.pi fun _ : Fin N ↦ S₀)
      have hK_cpct : IsCompact Kprod :=
        (isCompact_univ_pi fun _ ↦ isCompact_Icc).prod (isCompact_univ_pi fun _ ↦ hS₀)
      let seq : ℕ → (Fin N → ℝ) × (Fin N → F) := fun n ↦ (cseq n, yseq n)
      have hle_prin : Filter.map seq Filter.atTop ≤ Filter.principal Kprod :=
        Filter.le_principal_iff.mpr <| Filter.mem_map.mpr <| h_ev.mono fun n hn ↦
          ⟨fun k _ ↦ ⟨hc_nonneg n k, (hc_le n k).trans (hn.le.trans (le_max_left _ _))⟩,
            fun k _ ↦ hy_mem n k⟩
      obtain ⟨⟨c_lim, y_lim⟩, hmem_K, hcl⟩ := hK_cpct.exists_clusterPt hle_prin
      let evalMap : (Fin N → ℝ) × (Fin N → F) → F := fun p ↦ ∑ k : Fin N, p.1 k • p.2 k
      have hcont_eval : Continuous evalMap := continuous_finsetSum Finset.univ fun k _ ↦
        ((continuous_apply k).comp continuous_fst).smul ((continuous_apply k).comp continuous_snd)
      have hcl_eval : ClusterPt (evalMap (c_lim, y_lim))
          (Filter.map (evalMap ∘ seq) Filter.atTop) := by
        have h := hcl.map hcont_eval.continuousAt Filter.tendsto_map; rwa [Filter.map_map] at h
      have hz_eq : evalMap (c_lim, y_lim) = z :=
        clusterPt_eq_of_tendsto_t2 hcl_eval (hlim.congr fun n ↦ hu_eq n)
      exact ⟨N, c_lim, y_lim, fun k ↦ (hmem_K.1 k trivial).1, fun k ↦ hmem_K.2 k trivial,
        hz_eq.symm⟩

/-- Salience of `properConeOfCompactPosSlice`. -/
lemma isSalient_properConeOfCompactPosSlice {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] (S₀ : Set F) (hS₀ : IsCompact S₀)
    (φ : F →L[ℝ] ℝ) {δ : ℝ} (hδ : 0 < δ) (hpos : ∀ x ∈ S₀, δ ≤ φ x) :
    (properConeOfCompactPosSlice S₀ hS₀ φ hδ hpos).IsSalient := by
  have hφ_nonneg : ∀ w ∈ properConeOfCompactPosSlice S₀ hS₀ φ hδ hpos, 0 ≤ φ w := by
    rintro w ⟨m, c, x, hc, hx, rfl⟩; rw [map_sum]
    exact Finset.sum_nonneg fun j _ ↦ by
      rw [map_smul, smul_eq_mul]; exact mul_nonneg (hc j) (hδ.le.trans (hpos (x j) (hx j)))
  intro z hz hnz
  have hφ0 : φ z = 0 := le_antisymm
    (by have h := hφ_nonneg (-z) hnz; rwa [map_neg, neg_nonneg] at h) (hφ_nonneg z hz)
  obtain ⟨m, c, x, hc, hx, rfl⟩ := hz
  have hterm_zero : ∀ j : Fin m, c j = 0 := fun j ↦ by
    have hsum0 : (∑ j' : Fin m, c j' * φ (x j')) = 0 := by
      simpa [map_sum, map_smul, smul_eq_mul] using hφ0
    have hj0 := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ ↦
      mul_nonneg (hc j') (hδ.le.trans (hpos (x j') (hx j')))).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hj0).resolve_right (lt_of_lt_of_le hδ (hpos (x j) (hx j))).ne'
  simp [hterm_zero]

/-- Solidity criterion in a finite-dimensional real Hilbert space via zero orthogonal complement. -/
lemma isSolid_of_forall_inner_eq_zero {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] {K : ProperCone ℝ F}
    (horth : ∀ Y : F, (∀ X ∈ K, inner ℝ X Y = 0) → Y = 0) : K.IsSolid := by
  have h0 : (0 : F) ∈ affineSpan ℝ (K : Set F) := subset_affineSpan ℝ (K : Set F) K.zero_mem
  rw [ProperCone.isSolid_iff, K.convex.interior_nonempty_iff_affineSpan_eq_top,
    affineSpan_eq_span_of_zero_mem h0]
  by_contra htop
  let W : Submodule ℝ F := Submodule.span ℝ (K : Set F)
  have hW : Wᗮ ≠ ⊥ := by
    rw [ne_eq, Submodule.orthogonal_eq_bot_iff]
    exact fun hsp ↦ htop (by rw [show Submodule.span ℝ (K : Set F) = W from rfl, hsp]; rfl)
  obtain ⟨Y, hYW, hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
  exact hY0 <| horth Y fun X hX ↦ by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal' W Y).mp hYW X (Submodule.subset_span hX)

/-- Vanishing of a Hermitian matrix all of whose quadratic forms have zero real part. -/
lemma eq_zero_of_forall_hermitian_quad_re_zero {s : ℕ} {X : Matrix (Fin s) (Fin s) ℂ}
    (hX : X.IsHermitian) (hq : ∀ v : Fin s → ℂ, (star v ⬝ᵥ (X *ᵥ v)).re = 0) : X = 0 := by
  have hqC (v : Fin s → ℂ) : star v ⬝ᵥ (X *ᵥ v) = 0 :=
    Complex.ext (hq v) ((Complex.im_eq_zero_iff_isSelfAdjoint _).mpr
      (hX.star_dotProduct_mulVec_comm v v))
  have hp : Matrix.HermFrobenius.ofIsHermitian X hX ∈ ProperCone.hermPsdCone (Fin s) :=
    ProperCone.mem_hermPsdCone_iff.mpr <|
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX fun v ↦ by
        change 0 ≤ star v ⬝ᵥ (X *ᵥ v); rw [hqC v]
  have hn : -Matrix.HermFrobenius.ofIsHermitian X hX ∈ ProperCone.hermPsdCone (Fin s) :=
    ProperCone.mem_hermPsdCone_iff.mpr <|
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hX.neg fun v ↦ by
        change 0 ≤ star v ⬝ᵥ ((-X) *ᵥ v); rw [Matrix.neg_mulVec, dotProduct_neg, hqC v, neg_zero]
  exact Matrix.HermFrobenius.toMatrix_eq_zero_iff.mpr
    (ProperCone.isSalient_hermPsdCone (Fin s) hp hn)

end CompactConicHull

end OperatorSystemOrder

end
