module

public import Mathlib.Algebra.CharZero.Infinite
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Defs
public import PaperLib.Algebra.Lie.Frobenius.Basic
public import PaperLib.LinearAlgebra.Alternating.PencilPolyKernel
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Derivation.PDeriv
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Homogeneous
public import TauCeti.LinearAlgebra.SymmetricAlgebra.Lie.Module

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.SymplecticGroup
import PaperLib.LinearAlgebra.Alternating.SkewPencilKernel
import PaperLib.LinearAlgebra.SymmetricAlgebra.JacobianCriterion
import TauCeti.LinearAlgebra.SymmetricAlgebra.Evaluation

/-!
# Jordan–Kronecker Invariants and Bolsinov–Zhang Criteria for Lie Algebras

This module develops the Jordan–Kronecker theory of finite-dimensional Lie algebras over a field
`K`, connecting the coadjoint pencil `(x.kirillovForm, a.kirillovForm)` on `L` with
symmetric-algebra coadjoint invariants in `TauCeti.SymmetricAlgebra.lieInvariants K L L`.
All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `PaperLib.LieAlgebra.differentialAt`: coordinate-free differential `dP(F) ∈ L` of a symmetric
  polynomial `P ∈ SymmetricAlgebra K L` at `F : Dual K L`.
* `PaperLib.LieAlgebra.HasJordanKroneckerInvariants`: generic Jordan–Kronecker invariant profile
  of a Lie algebra over an infinite field `K`.
* `PaperLib.LieAlgebra.IsKroneckerType`: Kronecker-type property of a Lie algebra over an infinite
  field `K`.
* `PaperLib.LieAlgebra.polyPencilEval`, `PaperLib.LieAlgebra.invariantPolyChain`: affine pencil
  evaluation and polynomial pencil kernel chains extracted from symmetric invariants.

## Main results

* `PaperLib.LieAlgebra.differentialAt_mem_ker_kirillovForm`,
  `PaperLib.LieAlgebra.exists_zariski_open_isIndexFunctional`,
  `PaperLib.LieAlgebra.card_le_index_of_algebraicIndependent_lieInvariants`: Kirillov-kernel
  containment, Zariski-open index locus, and Rosenlicht-type invariant bound.
* `PaperLib.LieAlgebra.HasJordanKroneckerInvariants.card_kroneckerSizes_eq_index`,
  `PaperLib.LieAlgebra.HasJordanKroneckerInvariants.sum_eq_finrank`,
  `PaperLib.LieAlgebra.HasJordanKroneckerInvariants.kroneckerSizes_unique`,
  `PaperLib.LieAlgebra.not_isKroneckerType_of_forall_exists_functionalIndex_gt_index`: basic
  structural properties, uniqueness, and singular-line obstruction.
* `PaperLib.LieAlgebra.isPencilPolyKernel_invariantPolyChain`,
  `PaperLib.LieAlgebra.hasJordanKroneckerInvariants_of_isKroneckerType_of_algebraicIndependent`,
  `PaperLib.LieAlgebra.hasJordanKroneckerInvariants_replicate_of_isKroneckerType`: Bolsinov–Zhang
  degree-determination theorem for Kronecker-type Lie algebras.

## References

* A. V. Bolsinov and P. Zhang, *Jordan–Kronecker invariants of finite-dimensional Lie algebras*,
  Transform. Groups **21** (2016), no. 1, 51–86. DOI: 10.1007/s00031-015-9353-6.
* P. Tauvel and R. W. T. Yu, *Sur l'indice de certaines algèbres de Lie*, Ann. Inst. Fourier
  **54** (2004), no. 6, 1793–1810. DOI: 10.5802/aif.2066.
* J. Dixmier, *Enveloping Algebras*, Graduate Studies in Mathematics **11**, AMS, 1996.
  DOI: 10.1090/gsm/011.
* I. K. Kozlov, *A note on Jordan-Kronecker invariants of semi-direct sums of sl(n) with a
  commutative ideal*, arXiv:2409.04454 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.LieAlgebra

open _root_.LieAlgebra
open Module (Dual finrank)
open LinearMap (BilinForm)
open TauCeti.SymmetricAlgebra (homogeneousSubmodule lieInvariants lieModuleDerivation)
open scoped Matrix

private lemma lift_det_matrix {K L ι : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    [Fintype ι] [DecidableEq ι] (F : Dual K L) (M : Matrix ι ι (SymmetricAlgebra K L)) :
    SymmetricAlgebra.lift F M.det =
      (Matrix.of fun i j ↦ SymmetricAlgebra.lift F (M i j)).det := by
  rw [AlgHom.map_det]; congr 1

/-! ### 1. Differential at a Functional, Kirillov Kernel, and Invariant Bound -/

section DifferentialAndBound

/-- Coordinate-free differential `dP(F) ∈ L` of a polynomial `P ∈ SymmetricAlgebra K L` at
`F : Dual K L`, defined via canonical reflexivity `(Module.evalEquiv K L).symm`. -/
noncomputable def differentialAt {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (F : Dual K L) (P : SymmetricAlgebra K L) : L :=
  (Module.evalEquiv K L).symm
    { toFun := fun η ↦ SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv η P)
      map_add' := fun η₁ η₂ ↦ by simp
      map_smul' := fun c η ↦ by simp }

/-- Pairing a linear functional `η` with `differentialAt F P` evaluates `pderiv η P` at `F`. -/
@[simp, grind =] theorem apply_differentialAt {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (F : Dual K L) (P : SymmetricAlgebra K L)
    (η : Dual K L) :
    η (differentialAt F P) = SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv η P) := by
  simp [differentialAt]

/-- Additivity of `differentialAt F` in the polynomial argument. -/
theorem differentialAt_add {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (F : Dual K L) (P Q : SymmetricAlgebra K L) :
    differentialAt F (P + Q) = differentialAt F P + differentialAt F Q := by
  apply (Module.evalEquiv K L).injective; ext η; simp

/-- Scalar homogeneity of `differentialAt F` in the polynomial argument. -/
theorem differentialAt_smul {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (F : Dual K L) (c : K) (P : SymmetricAlgebra K L) :
    differentialAt F (c • P) = c • differentialAt F P := by
  apply (Module.evalEquiv K L).injective; ext η; simp [Algebra.smul_def]

/-- The differential of `0` at any functional vanishes. -/
@[simp] theorem differentialAt_zero {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (F : Dual K L) : differentialAt F 0 = 0 := by
  apply (Module.evalEquiv K L).injective; ext η; simp

/-- The differential of a linear generator `ι x` at any functional is `x`. -/
@[simp] theorem differentialAt_ι {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (F : Dual K L) (x : L) :
    differentialAt F (SymmetricAlgebra.ι K L x) = x := by
  apply (Module.evalEquiv K L).injective; ext η; simp

/-- Evaluating the adjoint Lie derivation `ad(u)(P)` at `F` equals evaluating the directional
derivative of `P` along `F.kirillovForm u` at `F`. -/
theorem lift_lieModuleDerivation_eq_lift_pderiv_kirillovForm {R L : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] (F : Dual R L) (u : L) (P : SymmetricAlgebra R L) :
    SymmetricAlgebra.lift F (lieModuleDerivation R L L u P) =
      SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv (F.kirillovForm u) P) := by
  induction P using SymmetricAlgebra.induction with
  | algebraMap r => simp
  | ι x => simp [Dual.kirillovForm_apply]
  | mul a b ha hb => simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, ha, hb]
  | add a b ha hb => simp [ha, hb]

/-- The differential at `F` of any coadjoint invariant `P ∈ lieInvariants K L L` lies in
`LinearMap.ker F.kirillovForm`. -/
theorem differentialAt_mem_ker_kirillovForm {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [FiniteDimensional K L] {F : Dual K L} {P : SymmetricAlgebra K L}
    (hP : P ∈ lieInvariants K L L) :
    differentialAt F P ∈ LinearMap.ker F.kirillovForm := by
  rw [LinearMap.mem_ker]; ext u
  rw [LinearMap.zero_apply, Dual.kirillovForm_swap, apply_differentialAt,
    ← lift_lieModuleDerivation_eq_lift_pderiv_kirillovForm,
    (TauCeti.SymmetricAlgebra.mem_lieInvariants.mp hP) u, map_zero, neg_zero]

/-- If the evaluated Jacobian matrix `(lift F (pderiv (φ j) (f i)))` has nonzero determinant,
then the differentials `differentialAt F (f i)` are `K`-linearly independent in `L`. -/
theorem linearIndependent_differentialAt_of_lift_pderiv_det_ne_zero {K L ι : Type*} [Field K]
    [AddCommGroup L] [Module K L] [FiniteDimensional K L] [Fintype ι] [DecidableEq ι]
    {F : Dual K L} {φ : ι → Dual K L} {f : ι → SymmetricAlgebra K L}
    (hdet : (Matrix.of fun i j ↦
      SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv (φ j) (f i))).det ≠ 0) :
    LinearIndependent K (fun i ↦ differentialAt F (f i)) := by
  let ev : L →ₗ[K] (ι → K) :=
    { toFun := fun x j ↦ φ j x, map_add' := fun x y ↦ by ext j; simp
      map_smul' := fun c x ↦ by ext j; simp }
  have hli := SymmetricAlgebra.linearIndependent_eval_pderiv_of_lift_det_ne_zero hdet
  have hcomp : ev ∘ (fun i ↦ differentialAt F (f i)) =
      fun i j ↦ SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv (φ j) (f i)) := by
    ext i j; simp [ev]
  exact LinearIndependent.of_comp ev (hcomp.symm ▸ hli)

/-- There exists a nonzero polynomial `G : SymmetricAlgebra K L` whose nonvanishing locus
consists exclusively of index functionals (`IsIndexFunctional F`). -/
theorem exists_zariski_open_isIndexFunctional (K L : Type*) [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] :
    ∃ G : SymmetricAlgebra K L, G ≠ 0 ∧
      ∀ F : Dual K L, SymmetricAlgebra.lift F G ≠ 0 → IsIndexFunctional F := by
  obtain ⟨F₀, hF₀⟩ := exists_functionalIndex_eq_index (K := K) (L := L)
  obtain ⟨m, _, x, y, _, _, _, hdim, hxy, hxx, hyy⟩ := exists_darboux_decomposition F₀
  let u : Fin m ⊕ Fin m → L := Sum.elim y x
  let G : SymmetricAlgebra K L := (Matrix.of fun p q ↦ SymmetricAlgebra.ι K L ⁅u p, u q⁆).det
  have hJ : (Matrix.of fun p q ↦ F₀ ⁅u p, u q⁆) = Matrix.J (Fin m) K := by
    ext p q; rcases p with i | i <;> rcases q with j | j
    · simp [u, hyy i j, Matrix.J, Matrix.fromBlocks]
    · have hskew : F₀ ⁅y i, x j⁆ = -F₀ ⁅x j, y i⁆ := by rw [← lie_skew, map_neg]
      simp [u, hskew, hxy j i, Matrix.J, Matrix.fromBlocks, Matrix.one_apply, eq_comm]
    · simp [u, hxy i j, Matrix.J, Matrix.fromBlocks, Matrix.one_apply]
    · simp [u, hxx i j, Matrix.J, Matrix.fromBlocks]
  have hG₀ : SymmetricAlgebra.lift F₀ G ≠ 0 := by
    rw [lift_det_matrix]; simp only [Matrix.of_apply, SymmetricAlgebra.lift_ι_apply]
    rw [show (Matrix.of fun p q ↦ F₀ ⁅u p, u q⁆) = Matrix.J (Fin m) K from hJ]
    intro h0; have h1 := Matrix.J_det_mul_J_det (Fin m) K; rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  refine ⟨G, fun h0 ↦ hG₀ (by rw [h0, map_zero]), fun F hFG ↦ ?_⟩
  have hGF : SymmetricAlgebra.lift F G = (Matrix.of fun p q ↦ F ⁅u p, u q⁆).det := by
    simp only [G, lift_det_matrix, Matrix.of_apply, SymmetricAlgebra.lift_ι_apply]
  have hunit : IsUnit (Matrix.of fun p q ↦ F ⁅u p, u q⁆).det :=
    isUnit_iff_ne_zero.mpr (hGF ▸ hFG)
  have hle := card_add_functionalIndex_le_of_isUnit_gram_det F u hunit
  have hcard : Fintype.card (Fin m ⊕ Fin m) = 2 * m := by
    rw [Fintype.card_sum, Fintype.card_fin]; omega
  have hidx := index_le_functionalIndex F
  rw [isIndexFunctional_def]; omega

/-- If `f` is a family of coadjoint invariants whose Jacobian matrix at `F` has nonzero
determinant, then `Fintype.card ι ≤ functionalIndex F`. -/
theorem card_le_functionalIndex_of_lift_pderiv_det_ne_zero {K L ι : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι] [DecidableEq ι]
    {F : Dual K L} {φ : ι → Dual K L} {f : ι → SymmetricAlgebra K L}
    (hinv : ∀ i, f i ∈ lieInvariants K L L)
    (hdet : (Matrix.of fun i j ↦
      SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv (φ j) (f i))).det ≠ 0) :
    Fintype.card ι ≤ functionalIndex F := by
  have hli := linearIndependent_differentialAt_of_lift_pderiv_det_ne_zero hdet
  let v : ι → LinearMap.ker F.kirillovForm :=
    fun i ↦ ⟨differentialAt F (f i), differentialAt_mem_ker_kirillovForm (hinv i)⟩
  have hli_ker : LinearIndependent K v :=
    LinearIndependent.of_comp (LinearMap.ker F.kirillovForm).subtype hli
  rw [functionalIndex_def]; exact hli_ker.fintype_card_le_finrank

/-- Over an infinite field `K`, if a family of coadjoint invariants has nonzero symbolic Jacobian
determinant `(pderiv (φ j) (f i)).det`, then `Fintype.card ι ≤ index K L`. -/
theorem card_le_index_of_pderiv_det_ne_zero {K L ι : Type*} [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι] [DecidableEq ι]
    {φ : ι → Dual K L} {f : ι → SymmetricAlgebra K L}
    (hinv : ∀ i, f i ∈ lieInvariants K L L)
    (hdet : (Matrix.of fun i j ↦ SymmetricAlgebra.pderiv (φ j) (f i)).det ≠ 0) :
    Fintype.card ι ≤ index K L := by
  obtain ⟨G, hG, hG_idx⟩ := exists_zariski_open_isIndexFunctional (K := K) (L := L)
  obtain ⟨F, hF⟩ := SymmetricAlgebra.exists_lift_ne_zero_of_ne_zero
    (SymmetricAlgebra.mul_ne_zero hG hdet)
  rw [map_mul, mul_ne_zero_iff] at hF
  have hF_idx : functionalIndex F = index K L := (isIndexFunctional_def F).mp (hG_idx F hF.1)
  have hF_det : (Matrix.of fun i j ↦
      SymmetricAlgebra.lift F (SymmetricAlgebra.pderiv (φ j) (f i))).det ≠ 0 := by
    simpa only [lift_det_matrix, Matrix.of_apply] using hF.2
  exact hF_idx ▸ card_le_functionalIndex_of_lift_pderiv_det_ne_zero hinv hF_det

/-- **Rosenlicht-type invariant bound**: over a field `K` of characteristic zero, any finite
`K`-algebraically independent family of coadjoint invariants in `SymmetricAlgebra K L` has
cardinality at most `index K L`. -/
theorem card_le_index_of_algebraicIndependent_lieInvariants {K L ι : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L] [Fintype ι]
    {f : ι → SymmetricAlgebra K L} (hindep : AlgebraicIndependent K f)
    (hinv : ∀ i, f i ∈ lieInvariants K L L) :
    Fintype.card ι ≤ index K L := by
  classical
  obtain ⟨φ, hφ⟩ :=
    SymmetricAlgebra.exists_pderiv_matrix_det_ne_zero_of_algebraicIndependent hindep
  exact card_le_index_of_pderiv_det_ne_zero hinv hφ

end DifferentialAndBound

/-! ### 2. Jordan–Kronecker Invariants of a Lie Algebra -/

section LieJordanKronecker

private lemma kirillovForm_add {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
    (x y : Dual R L) : (x + y).kirillovForm = x.kirillovForm + y.kirillovForm := by
  ext u v; simp [Dual.kirillovForm_apply]

private lemma lift_coprod_map_inl {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    (x a : Dual K L) (P : SymmetricAlgebra K L) :
    SymmetricAlgebra.lift (x.coprod a) (SymmetricAlgebra.map K (LinearMap.inl K L L) P) =
      SymmetricAlgebra.lift x P :=
  AlgHom.congr_fun (show (SymmetricAlgebra.lift (x.coprod a)).comp
    (SymmetricAlgebra.map K (LinearMap.inl K L L)) = SymmetricAlgebra.lift x from
      SymmetricAlgebra.algHom_ext (LinearMap.ext fun v ↦ by simp)) P

private lemma map_inl_ne_zero {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    {P : SymmetricAlgebra K L} (hP : P ≠ 0) :
    SymmetricAlgebra.map K (LinearMap.inl K L L) P ≠ 0 :=
  fun h0 ↦ hP ((SymmetricAlgebra.map_injective_of_leftInverse K
    (LinearMap.inl K L L) (LinearMap.fst K L L) fun _ ↦ rfl) (h0.trans (map_zero _).symm))

private lemma exists_coprod_lift_ne_zero {K L : Type*} [Field K] [Infinite K]
    [AddCommGroup L] [Module K L] [Module.Free K L] {P : SymmetricAlgebra K (L × L)}
    (hP : P ≠ 0) : ∃ x a : Dual K L, SymmetricAlgebra.lift (x.coprod a) P ≠ 0 := by
  obtain ⟨F, hF⟩ := SymmetricAlgebra.exists_lift_ne_zero_of_ne_zero hP
  obtain ⟨⟨x, a⟩, hxa⟩ := (Module.dualProdDualEquivDual K L L).surjective F
  rw [Module.dualProdDualEquivDual_apply] at hxa; exact ⟨x, a, hxa ▸ hF⟩

private def skewPencilEquiv_kirillovForm_comp {K L L' : Type*} [CommRing K] [LieRing L]
    [LieAlgebra K L] [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L') (x' a' : Dual K L') :
    BilinForm.SkewPencilEquiv x'.kirillovForm a'.kirillovForm
      (Dual.kirillovForm (x'.comp (e : L →ₗ[K] L')))
      (Dual.kirillovForm (a'.comp (e : L →ₗ[K] L'))) where
  toLinearEquiv := e.symm.toLinearEquiv
  map_first' u' v' := by simp [Dual.kirillovForm_apply, e.map_lie]
  map_second' u' v' := by simp [Dual.kirillovForm_apply, e.map_lie]

private lemma transport_zariski_blocks {K L L' : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (e : L ≃ₗ⁅K⁆ L')
    {P : List (BilinForm.SkewPencilBlock K) → Prop}
    (h : ∃ Q : SymmetricAlgebra K (L × L), Q ≠ 0 ∧ ∀ x a : Dual K L,
      SymmetricAlgebra.lift (x.coprod a) Q ≠ 0 →
        ∃ blocks : List (BilinForm.SkewPencilBlock K), P blocks ∧
          Nonempty (BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
            (BilinForm.canonicalPencilA blocks) (BilinForm.canonicalPencilB blocks))) :
    ∃ Q : SymmetricAlgebra K (L' × L'), Q ≠ 0 ∧ ∀ x' a' : Dual K L',
      SymmetricAlgebra.lift (x'.coprod a') Q ≠ 0 →
        ∃ blocks : List (BilinForm.SkewPencilBlock K), P blocks ∧
          Nonempty (BilinForm.SkewPencilEquiv x'.kirillovForm a'.kirillovForm
            (BilinForm.canonicalPencilA blocks) (BilinForm.canonicalPencilB blocks)) := by
  obtain ⟨Q, hQ, hQ_spec⟩ := h
  let f : L × L →ₗ[K] L' × L' :=
    { toFun := fun p ↦ (e p.1, e p.2), map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  let g : L' × L' →ₗ[K] L × L :=
    { toFun := fun p ↦ (e.symm p.1, e.symm p.2), map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  have hinj : Function.Injective (SymmetricAlgebra.map K f) :=
    SymmetricAlgebra.map_injective_of_leftInverse K f g fun p ↦ by ext <;> simp [f, g]
  refine ⟨SymmetricAlgebra.map K f Q, fun h0 ↦ hQ (hinj (h0.trans (map_zero _).symm)),
    fun x' a' hx'a' ↦ ?_⟩
  let x : Dual K L := x'.comp (e : L →ₗ[K] L'); let a : Dual K L := a'.comp (e : L →ₗ[K] L')
  have hcomp : (SymmetricAlgebra.lift (x'.coprod a')).comp (SymmetricAlgebra.map K f) =
      SymmetricAlgebra.lift (x.coprod a) := by
    apply SymmetricAlgebra.algHom_ext; ext p <;> simp [f, x, a]
  obtain ⟨blocks, hp, ⟨hEq⟩⟩ := hQ_spec x a (by rwa [← AlgHom.congr_fun hcomp Q])
  exact ⟨blocks, hp, ⟨(skewPencilEquiv_kirillovForm_comp e x' a').trans hEq⟩⟩

/-- Generic Jordan–Kronecker invariant profile of a Lie algebra `L` over an infinite field `K`:
there exists a nonzero polynomial `Q ∈ SymmetricAlgebra K (L × L)` such that for every pair
`(x, a)` in the nonvanishing locus of `Q`, the coadjoint pencil `(x.kirillovForm, a.kirillovForm)`
is simultaneously equivalent to canonical blocks with invariants `inv`. -/
@[nolint unusedArguments]
def HasJordanKroneckerInvariants (K L : Type*) [Field K] [Infinite K] [LieRing L] [LieAlgebra K L]
    (inv : BilinForm.JordanKroneckerInvariants) : Prop :=
  ∃ Q : SymmetricAlgebra K (L × L), Q ≠ 0 ∧ ∀ x a : Dual K L,
    SymmetricAlgebra.lift (x.coprod a) Q ≠ 0 →
      ∃ blocks : List (BilinForm.SkewPencilBlock K),
        BilinForm.jordanKroneckerInvariantsOfBlocks blocks = inv ∧
        Nonempty (BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
          (BilinForm.canonicalPencilA blocks) (BilinForm.canonicalPencilB blocks))

/-- Definitional unfolding of `PaperLib.LieAlgebra.HasJordanKroneckerInvariants`. -/
theorem hasJordanKroneckerInvariants_def (K L : Type*) [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] (inv : BilinForm.JordanKroneckerInvariants) :
    HasJordanKroneckerInvariants K L inv ↔
      ∃ Q : SymmetricAlgebra K (L × L), Q ≠ 0 ∧ ∀ x a : Dual K L,
        SymmetricAlgebra.lift (x.coprod a) Q ≠ 0 →
          ∃ blocks : List (BilinForm.SkewPencilBlock K),
            BilinForm.jordanKroneckerInvariantsOfBlocks blocks = inv ∧
            Nonempty (BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
              (BilinForm.canonicalPencilA blocks) (BilinForm.canonicalPencilB blocks)) :=
  Iff.rfl

/-- A Lie algebra `L` over an infinite field `K` is of **Kronecker type** if on a nonempty
Zariski-open subset of pairs `(x, a) ∈ Dual K L × Dual K L` the coadjoint pencil
`(x.kirillovForm, a.kirillovForm)` decomposes purely into Kronecker blocks. -/
@[nolint unusedArguments]
def IsKroneckerType (K L : Type*) [Field K] [Infinite K] [LieRing L] [LieAlgebra K L] : Prop :=
  ∃ Q : SymmetricAlgebra K (L × L), Q ≠ 0 ∧ ∀ x a : Dual K L,
    SymmetricAlgebra.lift (x.coprod a) Q ≠ 0 →
      ∃ blocks : List (BilinForm.SkewPencilBlock K),
        (∀ b ∈ blocks, b.IsKronecker) ∧
        Nonempty (BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
          (BilinForm.canonicalPencilA blocks) (BilinForm.canonicalPencilB blocks))

/-- Definitional unfolding of `PaperLib.LieAlgebra.IsKroneckerType`. -/
theorem isKroneckerType_def (K L : Type*) [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] :
    IsKroneckerType K L ↔
      ∃ Q : SymmetricAlgebra K (L × L), Q ≠ 0 ∧ ∀ x a : Dual K L,
        SymmetricAlgebra.lift (x.coprod a) Q ≠ 0 →
          ∃ blocks : List (BilinForm.SkewPencilBlock K),
            (∀ b ∈ blocks, b.IsKronecker) ∧
            Nonempty (BilinForm.SkewPencilEquiv x.kirillovForm a.kirillovForm
              (BilinForm.canonicalPencilA blocks) (BilinForm.canonicalPencilB blocks)) :=
  Iff.rfl

/-- A Lie algebra having generic Jordan–Kronecker invariants with vanishing Jordan–Segre multiset
is of Kronecker type. -/
theorem HasJordanKroneckerInvariants.isKroneckerType_of_jordanSegre_eq_zero {K L : Type*}
    [Field K] [Infinite K] [LieRing L] [LieAlgebra K L]
    {inv : BilinForm.JordanKroneckerInvariants}
    (h : HasJordanKroneckerInvariants K L inv) (hseg : inv.jordanSegre = 0) :
    IsKroneckerType K L := by
  obtain ⟨Q, hQ, hQ_spec⟩ := h; refine ⟨Q, hQ, fun x a hxa ↦ ?_⟩
  obtain ⟨blocks, hinv, he⟩ := hQ_spec x a hxa
  exact ⟨blocks, (BilinForm.jordanSegre_eq_zero_iff blocks).mp (by rw [hinv, hseg]), he⟩

/-- Over an infinite field `K`, the number of generic Kronecker blocks equals `index K L`. -/
theorem HasJordanKroneckerInvariants.card_kroneckerSizes_eq_index {K L : Type*} [Field K]
    [Infinite K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {inv : BilinForm.JordanKroneckerInvariants} (h : HasJordanKroneckerInvariants K L inv) :
    inv.kroneckerSizes.card = index K L := by
  obtain ⟨Q, hQ, hQ_spec⟩ := h
  obtain ⟨G, hG, hG_idx⟩ := exists_zariski_open_isIndexFunctional (K := K) (L := L)
  obtain ⟨x, a, hxa⟩ := exists_coprod_lift_ne_zero
    (SymmetricAlgebra.mul_ne_zero hQ (map_inl_ne_zero hG))
  simp only [map_mul, lift_coprod_map_inl, mul_ne_zero_iff] at hxa
  obtain ⟨blocks, hblocks, ⟨e⟩⟩ := hQ_spec x a hxa.1
  have hx_idx : functionalIndex x = index K L := (isIndexFunctional_def x).mp (hG_idx x hxa.2)
  refine le_antisymm ?_ ?_
  · have hle := BilinForm.card_kroneckerSizes_le_finrank_ker blocks (1 : K) 0
    have heq := e.finrank_ker_linearComb_eq (1 : K) 0
    rw [one_smul, zero_smul, add_zero, ← functionalIndex_def, hx_idx] at heq
    rw [← hblocks]; exact hle.trans_eq heq.symm
  · obtain ⟨lam, hlam⟩ := BilinForm.exists_finrank_ker_eq_card_kroneckerSizes blocks
    have heq := e.finrank_ker_linearComb_eq (1 : K) lam
    rw [one_smul, one_smul, ← Dual.kirillovForm_smul, ← kirillovForm_add,
      ← functionalIndex_def, hlam, hblocks] at heq
    exact (index_le_functionalIndex (x + lam • a)).trans_eq heq

/-- Over an infinite field `K`, the sum of all Kronecker and Jordan block sizes equals
`Module.finrank K L`. -/
theorem HasJordanKroneckerInvariants.sum_eq_finrank {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {inv : BilinForm.JordanKroneckerInvariants} (h : HasJordanKroneckerInvariants K L inv) :
    inv.kroneckerSizes.sum + (inv.jordanSegre.bind id).sum = finrank K L := by
  obtain ⟨Q, hQ, hQ_spec⟩ := h
  obtain ⟨x, a, hxa⟩ := exists_coprod_lift_ne_zero hQ
  obtain ⟨blocks, hblocks, ⟨e⟩⟩ := hQ_spec x a hxa
  rw [← hblocks, BilinForm.sum_kroneckerSizes_add_sum_jordanSegre,
    ← BilinForm.finrank_skewPencilCarrier, ← e.toLinearEquiv.finrank_eq]

/-- Over an infinite field `K`, the multiset of generic Kronecker block sizes is uniquely
determined. -/
theorem HasJordanKroneckerInvariants.kroneckerSizes_unique {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {inv₁ inv₂ : BilinForm.JordanKroneckerInvariants}
    (h₁ : HasJordanKroneckerInvariants K L inv₁)
    (h₂ : HasJordanKroneckerInvariants K L inv₂) :
    inv₁.kroneckerSizes = inv₂.kroneckerSizes := by
  obtain ⟨Q₁, hQ₁, hQ₁_spec⟩ := h₁
  obtain ⟨Q₂, hQ₂, hQ₂_spec⟩ := h₂
  obtain ⟨x, a, hxa⟩ := exists_coprod_lift_ne_zero (SymmetricAlgebra.mul_ne_zero hQ₁ hQ₂)
  rw [map_mul, mul_ne_zero_iff] at hxa
  obtain ⟨blocks₁, hblocks₁, ⟨e₁⟩⟩ := hQ₁_spec x a hxa.1
  obtain ⟨blocks₂, hblocks₂, ⟨e₂⟩⟩ := hQ₂_spec x a hxa.2
  rw [← hblocks₁, ← hblocks₂]
  exact BilinForm.kroneckerSizes_eq_of_skewPencilEquiv ⟨e₁.symm.trans e₂⟩

/-- Over an infinite field `K`, two generic Kronecker-type Jordan–Kronecker invariant profiles
of `L` are equal. -/
theorem HasJordanKroneckerInvariants.eq_of_jordanSegre_eq_zero {K L : Type*} [Field K]
    [Infinite K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {inv₁ inv₂ : BilinForm.JordanKroneckerInvariants}
    (h₁ : HasJordanKroneckerInvariants K L inv₁)
    (h₂ : HasJordanKroneckerInvariants K L inv₂)
    (hs₁ : inv₁.jordanSegre = 0) (hs₂ : inv₂.jordanSegre = 0) : inv₁ = inv₂ :=
  BilinForm.JordanKroneckerInvariants.ext (h₁.kroneckerSizes_unique h₂) (hs₁.trans hs₂.symm)

/-- Invariance of `HasJordanKroneckerInvariants` under `e : L ≃ₗ⁅K⁆ L'`. -/
theorem HasJordanKroneckerInvariants.congr {K L L' : Type*} [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [LieRing L'] [LieAlgebra K L']
    {inv : BilinForm.JordanKroneckerInvariants}
    (h : HasJordanKroneckerInvariants K L inv) (e : L ≃ₗ⁅K⁆ L') :
    HasJordanKroneckerInvariants K L' inv := transport_zariski_blocks e h

/-- Invariance of `IsKroneckerType` under `e : L ≃ₗ⁅K⁆ L'`. -/
theorem IsKroneckerType.congr {K L L' : Type*} [Field K] [Infinite K] [LieRing L] [LieAlgebra K L]
    [LieRing L'] [LieAlgebra K L'] (h : IsKroneckerType K L) (e : L ≃ₗ⁅K⁆ L') :
    IsKroneckerType K L' := transport_zariski_blocks e h

/-- **Singular-line obstruction to Kronecker type**: over an infinite field `K`, if every pair
`(x, a)` admits a nonzero linear combination `p.1 • x + p.2 • a` with functional index strictly
larger than `index K L`, then `L` is not of Kronecker type. -/
theorem not_isKroneckerType_of_forall_exists_functionalIndex_gt_index {K L : Type*} [Field K]
    [Infinite K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    (hdrop : ∀ x a : Dual K L,
      ∃ p : K × K, p ≠ 0 ∧ index K L < functionalIndex (p.1 • x + p.2 • a)) :
    ¬ IsKroneckerType K L := by
  rintro ⟨Q, hQ, hQ_spec⟩
  obtain ⟨G, hG, hG_idx⟩ := exists_zariski_open_isIndexFunctional (K := K) (L := L)
  obtain ⟨x, a, hxa⟩ := exists_coprod_lift_ne_zero
    (SymmetricAlgebra.mul_ne_zero hQ (map_inl_ne_zero hG))
  simp only [map_mul, lift_coprod_map_inl, mul_ne_zero_iff] at hxa
  obtain ⟨blocks, hkron, ⟨e⟩⟩ := hQ_spec x a hxa.1
  have hx_idx : functionalIndex x = index K L := (isIndexFunctional_def x).mp (hG_idx x hxa.2)
  have hlen : blocks.length = index K L := by
    have h1 := BilinForm.finrank_ker_linearComb_eq_of_skewPencilEquiv_all_isKronecker
      hkron e (μ := (1 : K)) (lam := 0) (by simp)
    rw [one_smul, zero_smul, add_zero, ← functionalIndex_def, hx_idx] at h1; exact h1.symm
  obtain ⟨p, hp, hlt⟩ := hdrop x a
  have hp_eq := BilinForm.finrank_ker_linearComb_eq_of_skewPencilEquiv_all_isKronecker hkron e hp
  have hcomb :
      p.1 • x.kirillovForm + p.2 • a.kirillovForm = (p.1 • x + p.2 • a).kirillovForm := by
    rw [kirillovForm_add, Dual.kirillovForm_smul, Dual.kirillovForm_smul]
  rw [hcomb, ← functionalIndex_def, hlen] at hp_eq; omega

end LieJordanKronecker

/-! ### 3. Polynomial Pencil Kernel Chains and Bolsinov–Zhang Theorem 9 -/

section BolsinovZhang

/-- The `Polynomial K`-valued linear evaluation `v ↦ C (x v) + C (a v) * X` representing the
affine line `x + λ a` in `Dual K L`. -/
@[expose] noncomputable def polyPencilEval {K L : Type*} [CommRing K] [AddCommGroup L]
    [Module K L] (x a : Dual K L) : L →ₗ[K] Polynomial K where
  toFun v := Polynomial.C (x v) + Polynomial.C (a v) * Polynomial.X
  map_add' u v := by simp only [map_add]; ring
  map_smul' c u := by
    simp only [map_smul, smul_eq_mul, RingHom.id_apply, map_mul, Polynomial.smul_eq_C_mul]; ring

/-- Evaluating `polyPencilEval x a` at `u : L` returns `C (x u) + C (a u) * X`. -/
@[simp, grind =] theorem polyPencilEval_apply {K L : Type*} [CommRing K] [AddCommGroup L]
    [Module K L] (x a : Dual K L) (u : L) :
    polyPencilEval x a u = Polynomial.C (x u) + Polynomial.C (a u) * Polynomial.X := rfl

private lemma eval_lift_polyPencilEval {K L : Type*} [CommRing K] [AddCommGroup L] [Module K L]
    (x a : Dual K L) (t : K) (q : SymmetricAlgebra K L) :
    (SymmetricAlgebra.lift (polyPencilEval x a) q).eval t =
      SymmetricAlgebra.lift (x + t • a) q := by
  have hcomp : (Polynomial.aeval t).comp (SymmetricAlgebra.lift (polyPencilEval x a)) =
      SymmetricAlgebra.lift (x + t • a) := by
    apply SymmetricAlgebra.algHom_ext; ext v
    change Polynomial.aeval t (SymmetricAlgebra.lift (polyPencilEval x a)
        (SymmetricAlgebra.ι K L v)) = _
    simp [polyPencilEval_apply]; ring
  simpa only [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp q

private lemma coeff_lift_polyPencilEval_eq_zero {K L : Type*} [CommRing K] [AddCommGroup L]
    [Module K L] (x a : Dual K L) {m : ℕ} {q : SymmetricAlgebra K L}
    (hq : q ∈ homogeneousSubmodule K L m) :
    ∀ n, m < n → (SymmetricAlgebra.lift (polyPencilEval x a) q).coeff n = 0 := by
  induction hq using Submodule.pow_induction_on_left' with
  | algebraMap r => intro n hn; simp [Polynomial.coeff_C_of_ne_zero hn.ne']
  | add p₁ p₂ k _ _ ih₁ ih₂ => intro n hn; simp [ih₁ n hn, ih₂ n hn]
  | mem_mul y hy k p hp ih =>
    obtain ⟨v, rfl⟩ := hy; intro n hn
    have hmul : SymmetricAlgebra.lift (polyPencilEval x a) (SymmetricAlgebra.ι K L v * p) =
        Polynomial.C (x v) * SymmetricAlgebra.lift (polyPencilEval x a) p +
          Polynomial.C (a v) * (Polynomial.X * SymmetricAlgebra.lift (polyPencilEval x a) p) := by
      rw [map_mul, SymmetricAlgebra.lift_ι_apply, polyPencilEval_apply]; ring
    rw [hmul, Polynomial.coeff_add, Polynomial.coeff_C_mul, ih n (by omega), mul_zero, zero_add]
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_mul, ih m' (by omega), mul_zero]

private lemma eval_eq_sum_range_of_coeff_eq_zero {K : Type*} [Semiring K] (p : Polynomial K)
    {N : ℕ} (hN : 0 < N) (hcoeff : ∀ n, N ≤ n → p.coeff n = 0) (t : K) :
    p.eval t = ∑ n ∈ Finset.range N, p.coeff n * t ^ n := by
  have hdeg : p.natDegree < N := by
    by_cases hp : p = 0
    · simpa [hp] using hN
    · by_contra! hle; exact Polynomial.leadingCoeff_ne_zero.mpr hp (hcoeff p.natDegree hle)
  exact Polynomial.eval_eq_sum_range' hdeg t

/-- Polynomial pencil kernel chain `n ↦ cₙ ∈ L` extracted from the coefficients of `dP(x + λ a)`
via canonical reflexivity `(Module.evalEquiv K L).symm`. -/
noncomputable def invariantPolyChain {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (x a : Dual K L) (P : SymmetricAlgebra K L) (n : ℕ) : L :=
  (Module.evalEquiv K L).symm
    { toFun := fun η ↦
        (SymmetricAlgebra.lift (polyPencilEval x a) (SymmetricAlgebra.pderiv η P)).coeff n
      map_add' := fun η₁ η₂ ↦ by simp
      map_smul' := fun c η ↦ by simp }

/-- Pairing `η : Dual K L` with `invariantPolyChain x a P n` extracts the `n`-th coefficient of
`lift (polyPencilEval x a) (pderiv η P)`. -/
@[simp, grind =] theorem apply_invariantPolyChain {K L : Type*} [Field K] [AddCommGroup L]
    [Module K L] [FiniteDimensional K L] (x a : Dual K L) (P : SymmetricAlgebra K L)
    (n : ℕ) (η : Dual K L) :
    η (invariantPolyChain x a P n) =
      (SymmetricAlgebra.lift (polyPencilEval x a) (SymmetricAlgebra.pderiv η P)).coeff n := by
  simp [invariantPolyChain]

/-- The constant term of `invariantPolyChain x a P` is `differentialAt x P`. -/
@[simp] theorem invariantPolyChain_zero {K L : Type*} [Field K] [AddCommGroup L] [Module K L]
    [FiniteDimensional K L] (x a : Dual K L) (P : SymmetricAlgebra K L) :
    invariantPolyChain x a P 0 = differentialAt x P := by
  apply (Module.evalEquiv K L).injective; ext η
  simp [Polynomial.coeff_zero_eq_eval_zero, eval_lift_polyPencilEval]

/-- Over an infinite field `K`, for every homogeneous coadjoint invariant `P` of degree `d ≥ 1`,
`invariantPolyChain x a P` is a polynomial pencil kernel chain of degree bound `d - 1` for
`(x.kirillovForm, a.kirillovForm)`. -/
theorem isPencilPolyKernel_invariantPolyChain {K L : Type*} [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [FiniteDimensional K L] (x a : Dual K L) {d : ℕ} (hd : 1 ≤ d)
    {P : SymmetricAlgebra K L} (hinv : P ∈ lieInvariants K L L)
    (hhom : P ∈ homogeneousSubmodule K L d) :
    BilinForm.IsPencilPolyKernel x.kirillovForm a.kirillovForm (d - 1)
      (invariantPolyChain x a P) := by
  let c := invariantPolyChain x a P
  have hc_deg (n : ℕ) (hn : d - 1 < n) : c n = 0 := by
    apply (Module.evalEquiv K L).injective; ext η
    simpa [c] using coeff_lift_polyPencilEval_eq_zero x a
      (SymmetricAlgebra.pderiv_mem_homogeneousSubmodule η hhom) n hn
  have hsum_eval (t : K) :
      ∑ n ∈ Finset.range (d + 1), t ^ n • c n = differentialAt (x + t • a) P := by
    apply (Module.evalEquiv K L).injective; ext η
    simp only [Module.evalEquiv_apply, Module.Dual.eval_apply, map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, apply_invariantPolyChain,
      apply_differentialAt, c]
    rw [← eval_lift_polyPencilEval x a t, eval_eq_sum_range_of_coeff_eq_zero _ (Nat.succ_pos d)
      (fun n hn ↦ coeff_lift_polyPencilEval_eq_zero x a
        (SymmetricAlgebra.pderiv_mem_homogeneousSubmodule η hhom) n (by omega)) t]
    exact Finset.sum_congr rfl fun n _ ↦ mul_comm _ _
  have hpoly_zero (u : L) :
      (∑ n ∈ Finset.range (d + 1), Polynomial.monomial n ((x.kirillovForm (c n)) u)) +
        Polynomial.X *
          ∑ n ∈ Finset.range (d + 1), Polynomial.monomial n ((a.kirillovForm (c n)) u) = 0 := by
    apply Polynomial.funext; intro t
    have hev (f : ℕ → K) : (∑ n ∈ Finset.range (d + 1), Polynomial.monomial n (f n)).eval t =
        ∑ n ∈ Finset.range (d + 1), f n * t ^ n := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Polynomial.coe_evalRingHom, Polynomial.eval_monomial]
    have hlhs : (∑ n ∈ Finset.range (d + 1), (x.kirillovForm (c n)) u * t ^ n) +
        t * (∑ n ∈ Finset.range (d + 1), (a.kirillovForm (c n)) u * t ^ n) =
        ((x + t • a).kirillovForm (∑ n ∈ Finset.range (d + 1), t ^ n • c n)) u := by
      simp only [kirillovForm_add, Dual.kirillovForm_smul, LinearMap.add_apply,
        LinearMap.smul_apply, smul_eq_mul, map_sum, map_smul, LinearMap.sum_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun n _ ↦ by ring
    rw [Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      hev, hev, hlhs, hsum_eval t]
    exact LinearMap.congr_fun
      (LinearMap.mem_ker.mp (differentialAt_mem_ker_kirillovForm (F := x + t • a) hinv)) u
  have hsum_coeff (f : ℕ → K) (m : ℕ) :
      (∑ n ∈ Finset.range (d + 1), Polynomial.monomial n (f n)).coeff m =
        if m < d + 1 then f m else 0 := by
    change (Polynomial.lcoeff K m) (∑ n ∈ Finset.range (d + 1), Polynomial.monomial n (f n)) = _
    rw [map_sum]; simp [Finsupp.single_apply]
  rw [BilinForm.isPencilPolyKernel_iff]
  refine ⟨hc_deg, LinearMap.ext fun u ↦ ?_, fun n ↦ LinearMap.ext fun u ↦ ?_⟩
  · have hc0 := congrArg (fun p : Polynomial K ↦ p.coeff 0) (hpoly_zero u)
    rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_mul_zero, add_zero,
      hsum_coeff _ 0] at hc0
    simp only [Nat.succ_pos d, ↓reduceIte] at hc0; exact hc0
  · by_cases hn : n < d
    · have hcn := congrArg (fun p : Polynomial K ↦ p.coeff (n + 1)) (hpoly_zero u)
      rw [Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_X_mul,
        hsum_coeff _ (n + 1), hsum_coeff _ n] at hcn
      simp only [show n + 1 < d + 1 by omega, show n < d + 1 by omega, ↓reduceIte] at hcn
      exact hcn
    · change (x.kirillovForm (c (n + 1))) u + (a.kirillovForm (c n)) u = 0
      rw [hc_deg n (by omega), hc_deg (n + 1) (by omega), map_zero, map_zero,
        LinearMap.zero_apply, add_zero]

/-- **Bolsinov–Zhang Theorem 9 (and Remark 6)**: over a characteristic-zero field `K`, if a
finite-dimensional Lie algebra `L` is of Kronecker type and admits `q = index K L` algebraically
independent homogeneous coadjoint invariants `f j` of degrees `deg j ≥ 1` satisfying
`2 * ∑ j, deg j ≤ finrank K L + index K L`, then `L` has generic Jordan–Kronecker invariants
consisting solely of Kronecker blocks of sizes `2 * deg j - 1`. -/
theorem hasJordanKroneckerInvariants_of_isKroneckerType_of_algebraicIndependent {K L : Type*}
    [Field K] [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {q : ℕ} (hq : q = index K L) {deg : Fin q → ℕ} (hdeg : ∀ j, 1 ≤ deg j)
    {f : Fin q → SymmetricAlgebra K L} (hKron : IsKroneckerType K L)
    (hindep : AlgebraicIndependent K f) (hinv : ∀ j, f j ∈ lieInvariants K L L)
    (hhom : ∀ j, f j ∈ homogeneousSubmodule K L (deg j))
    (hsum : 2 * ∑ j : Fin q, deg j ≤ finrank K L + index K L) :
    HasJordanKroneckerInvariants K L
      ⟨Multiset.ofList (List.ofFn fun j : Fin q ↦ 2 * deg j - 1), 0⟩ := by
  classical
  obtain ⟨Q₁, hQ₁, hQ₁_spec⟩ := hKron
  obtain ⟨G, hG, hG_idx⟩ := exists_zariski_open_isIndexFunctional (K := K) (L := L)
  obtain ⟨φ, hD⟩ :=
    SymmetricAlgebra.exists_pderiv_matrix_det_ne_zero_of_algebraicIndependent hindep
  let D : SymmetricAlgebra K L := (Matrix.of fun i j ↦ SymmetricAlgebra.pderiv (φ j) (f i)).det
  let Q : SymmetricAlgebra K (L × L) := Q₁ * SymmetricAlgebra.map K (LinearMap.inl K L L) (G * D)
  have hQ : Q ≠ 0 := SymmetricAlgebra.mul_ne_zero hQ₁
    (map_inl_ne_zero (SymmetricAlgebra.mul_ne_zero hG hD))
  refine ⟨Q, hQ, fun x a hxa ↦ ?_⟩
  simp only [Q, map_mul, lift_coprod_map_inl, mul_ne_zero_iff] at hxa
  obtain ⟨blocks, hblocks_kron, ⟨e⟩⟩ := hQ₁_spec x a hxa.1
  have hx_idx : functionalIndex x = index K L := (isIndexFunctional_def x).mp (hG_idx x hxa.2.1)
  have hq_len : q = blocks.length := by
    have h1 := BilinForm.finrank_ker_linearComb_eq_of_skewPencilEquiv_all_isKronecker
      hblocks_kron e (μ := (1 : K)) (lam := 0) (by simp)
    rw [one_smul, zero_smul, add_zero, ← functionalIndex_def, hx_idx, ← hq] at h1; exact h1
  have hdet_x : (Matrix.of fun i j ↦
      SymmetricAlgebra.lift x (SymmetricAlgebra.pderiv (φ j) (f i))).det ≠ 0 := by
    simpa only [D, lift_det_matrix, Matrix.of_apply] using hxa.2.2
  have hli : LinearIndependent K (fun j : Fin q ↦ invariantPolyChain x a (f j) 0) := by
    simpa only [invariantPolyChain_zero] using
      linearIndependent_differentialAt_of_lift_pderiv_det_ne_zero hdet_x
  have hc (j : Fin q) : BilinForm.IsPencilPolyKernel x.kirillovForm a.kirillovForm (deg j - 1)
      (invariantPolyChain x a (f j)) :=
    isPencilPolyKernel_invariantPolyChain x a (hdeg j) (hinv j) (hhom j)
  have hdim : ∑ j : Fin q, (2 * (deg j - 1) + 1) ≤ finrank K L := by
    have hadd : (∑ j : Fin q, (2 * (deg j - 1) + 1)) + ∑ _j : Fin q, 1 =
        2 * ∑ j : Fin q, deg j := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by have := hdeg j; omega
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] at hadd; omega
  have hkron := BilinForm.kroneckerSizes_eq_of_isPencilPolyKernel_finrank_eq
    hblocks_kron e hq_len hc hli hdim
  have hdeg_eq : (fun j : Fin q ↦ 2 * (deg j - 1) + 1) = fun j : Fin q ↦ 2 * deg j - 1 :=
    funext fun j ↦ by have := hdeg j; omega
  exact ⟨blocks, BilinForm.JordanKroneckerInvariants.ext (by rw [hkron, hdeg_eq])
    ((BilinForm.jordanSegre_eq_zero_iff blocks).mpr hblocks_kron), ⟨e⟩⟩

/-- Equal-degree specialization of Bolsinov–Zhang Theorem 9: if `q = index K L` algebraically
independent homogeneous coadjoint invariants all have degree `d ≥ 1` and
`2 * (q * d) ≤ finrank K L + index K L`, then `L` has `q` Kronecker blocks of size `2 * d - 1`. -/
theorem hasJordanKroneckerInvariants_replicate_of_isKroneckerType {K L : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
    {q d : ℕ} (hq : q = index K L) (hd : 1 ≤ d) {f : Fin q → SymmetricAlgebra K L}
    (hKron : IsKroneckerType K L) (hindep : AlgebraicIndependent K f)
    (hinv : ∀ j, f j ∈ lieInvariants K L L) (hhom : ∀ j, f j ∈ homogeneousSubmodule K L d)
    (hsum : 2 * (q * d) ≤ finrank K L + index K L) :
    HasJordanKroneckerInvariants K L ⟨Multiset.replicate q (2 * d - 1), 0⟩ := by
  have hres := hasJordanKroneckerInvariants_of_isKroneckerType_of_algebraicIndependent
    hq (fun _ ↦ hd) hKron hindep hinv hhom (by simpa [Finset.sum_const, smul_eq_mul] using hsum)
  simpa [List.ofFn_const, Multiset.coe_replicate] using hres

end BolsinovZhang

/-! ### 4. Concrete Benchmark Witnesses -/

section Witnesses

/-- Every finite-dimensional abelian Lie algebra over an infinite field `K` has Jordan–Kronecker
invariants consisting of `finrank K L` Kronecker blocks of size `1`. -/
theorem hasJordanKroneckerInvariants_of_isLieAbelian {K L : Type*} [Field K] [Infinite K]
    [LieRing L] [LieAlgebra K L] [IsLieAbelian L] [FiniteDimensional K L] :
    HasJordanKroneckerInvariants K L ⟨Multiset.replicate (finrank K L) 1, 0⟩ := by
  let blocks : List (BilinForm.SkewPencilBlock K) := List.replicate (finrank K L) (.kronecker 0)
  have hbi (i : Fin blocks.length) : blocks[i] = .kronecker 0 := by simp [blocks]
  have hpq (i : Fin blocks.length) (p q : Fin blocks[i].dim) : p = q := by
    have hdim : blocks[i].dim = 1 := by rw [hbi i]; simp
    exact Fin.ext (by omega)
  have hzero (M : ∀ i : Fin blocks.length, Matrix (Fin blocks[i].dim) (Fin blocks[i].dim) K)
      (hM : ∀ i p, M i p p = 0) (u v : BilinForm.SkewPencilCarrier K blocks) :
      ∑ i : Fin blocks.length, dotProduct (u i) (M i *ᵥ v i) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have h0 : M i = 0 := by ext p q; rw [hpq i p q, hM i q]; rfl
      rw [h0, Matrix.zero_mulVec, dotProduct_zero]
  have hA : BilinForm.canonicalPencilA blocks = 0 := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    simpa [BilinForm.canonicalPencilA_apply] using
      hzero (fun i ↦ blocks[i].matA) (fun i p ↦ BilinForm.SkewPencilBlock.matA_diag_zero _ _) u v
  have hB : BilinForm.canonicalPencilB blocks = 0 := by
    refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
    simpa [BilinForm.canonicalPencilB_apply] using
      hzero (fun i ↦ blocks[i].matB) (fun i p ↦ BilinForm.SkewPencilBlock.matB_diag_zero _ _) u v
  let Φ : L ≃ₗ[K] BilinForm.SkewPencilCarrier K blocks :=
    LinearEquiv.ofFinrankEq L _ (by rw [BilinForm.finrank_skewPencilCarrier]; simp [blocks])
  refine ⟨1, one_ne_zero, fun x a _ ↦ ⟨blocks, by simp [blocks], ⟨?_⟩⟩⟩
  exact
    { toLinearEquiv := Φ
      map_first' := fun u v ↦ by rw [hA, kirillovForm_eq_zero_of_isLieAbelian]; simp
      map_second' := fun u v ↦ by rw [hB, kirillovForm_eq_zero_of_isLieAbelian]; simp }

/-- Every finite-dimensional abelian Lie algebra over an infinite field `K` is of Kronecker type. -/
theorem isKroneckerType_of_isLieAbelian {K L : Type*} [Field K] [Infinite K] [LieRing L]
    [LieAlgebra K L] [IsLieAbelian L] [FiniteDimensional K L] : IsKroneckerType K L :=
  HasJordanKroneckerInvariants.isKroneckerType_of_jordanSegre_eq_zero
    (hasJordanKroneckerInvariants_of_isLieAbelian (K := K) (L := L)) rfl

open TauCeti.LieAlgebra (AffineLine)

/-- **Negative Kronecker-type witness**: the `2`-dimensional nonabelian Lie algebra `AffineLine K`
over an infinite field `K` is not of Kronecker type. -/
theorem not_isKroneckerType_affineLine (K : Type*) [Field K] [Infinite K] :
    ¬ IsKroneckerType K (AffineLine K) := by
  classical
  apply not_isKroneckerType_of_forall_exists_functionalIndex_gt_index; intro x a
  let tx : K := x (AffineLine.translation K); let ta : K := a (AffineLine.translation K)
  let p : K × K := if tx = 0 ∧ ta = 0 then (1, 0) else (ta, -tx)
  refine ⟨p, ?_, ?_⟩
  · by_cases h : tx = 0 ∧ ta = 0
    · simp [p, h]
    · simp only [p, h, ↓reduceIte, ne_eq, Prod.mk_eq_zero, neg_eq_zero, not_and]
      exact fun hta htx ↦ h ⟨htx, hta⟩
  · have htr : (p.1 • x + p.2 • a) (AffineLine.translation K) = 0 := by
      (by_cases h : tx = 0 ∧ ta = 0 <;> simp [p, h, tx, ta]); ring
    have hkir : (p.1 • x + p.2 • a).kirillovForm = 0 := by
      refine LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ ?_
      have hbr : ⁅u, v⁆ = (u.1 * v.2 - u.2 * v.1) • AffineLine.translation K := by ext <;> simp
      simp [Dual.kirillovForm_apply, hbr, htr]
    rw [index_affineLine, functionalIndex_def, hkir, LinearMap.ker_zero, finrank_top]
    change 0 < finrank K (K × K); rw [Module.finrank_prod, Module.finrank_self]; omega

end Witnesses

end PaperLib.LieAlgebra
