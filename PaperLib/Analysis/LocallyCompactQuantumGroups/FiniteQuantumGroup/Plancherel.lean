module

public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.HaarDensity
public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive.Decomposition

import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Simple
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Transport
import TauCeti.Algebra.Coalgebra.Comodule.MatrixCoefficient.Trivial
import TauCeti.Algebra.Coalgebra.Comodule.Unitarization
import TauCeti.Algebra.Coalgebra.Comodule.Unitary.Subcomodule
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Peter--Weyl Theory, Schur Orthogonality, Characters, and Plancherel Formula

Following Woronowicz, Van Daele, and Diaconis--Shahshahani, this module develops the finite
quantum group Peter--Weyl and Fourier--Plancherel theory on finite-dimensional unital complex
$C^*$-Hopf algebras:

1. **Linear reductivity and canonical irreducible index**: every finite-dimensional complex
   $C^*$-Hopf algebra $A$ is linearly reductive (`CStarHopfAlgebra.isLinearlyReductive`) via Haar
   unitarization (`TauCeti.Comodule.exists_basis_coefficientMatrix_mem_unitary`). The subtype
   `CStarHopfAlgebra.Irreducible A` of simple matrix-coefficient submodules of $A$ is finite, and
   each $\alpha \in \mathrm{Irr}(A)$ has positive dimension `CStarHopfAlgebra.irrepDim` ($d_\alpha
   \ge 1$, $\sum_\alpha d_\alpha^2 = \dim_{\mathbb{C}} A$) and a unitary coefficient matrix
   `CStarHopfAlgebra.irrepMatrix` spanning $\alpha$.
2. **Trivial irreducible representation**: `CStarHopfAlgebra.trivialIrreducible A` realizes the
   unit line $\mathbb{C} 1_A$ inside `Irreducible A` with `irrepDim = 1` and `irrepMatrix = 1`.
3. **Schur orthogonality and Peter--Weyl orthonormal basis**: Haar invariance and Schur's lemma
   over $\mathbb{C}$ yield $\pi((u^\alpha_{i,j})^* u^\beta_{r,s}) = \delta_{\alpha,\beta}
   \delta_{i,r}\delta_{j,s} d_\alpha^{-1}$ (`CStarHopfAlgebra.haarState_star_irrepMatrix_mul`),
   making $\{\sqrt{d_\alpha}\,u^\alpha_{i,j}\}$ an `OrthonormalBasis` of $L^2(A, \pi)$
   (`CStarHopfAlgebra.peterWeylOrthonormalBasis`).
4. **Characters, central character subspace, quantum Fourier transform, and Plancherel**:
   `CStarHopfAlgebra.irrepChar` forms an orthonormal basis of `CStarHopfAlgebra.centralAlgebra A`,
   while `WeakDual.fourierTransform` turns functional convolution into matrix multiplication
   (`WeakDual.fourierTransform_conv`), satisfies the Plancherel identity
   (`WeakDual.plancherel_rieszDensity`) and the Diaconis--Shahshahani random-walk $L^2$-identity
   (`WeakDual.re_haarState_star_rieszDensity_convPow_sub_one`), and diagonalizes central character
   densities (`WeakDual.fourierTransform_of_rieszDensity_eq_sum_irrepChar`).

## Main declarations

* `CStarHopfAlgebra.isCompletelyReducible_comodule`, `CStarHopfAlgebra.isLinearlyReductive`,
  `CStarHopfAlgebra.Irreducible`, `CStarHopfAlgebra.isInternal_irreducible`,
  `CStarHopfAlgebra.instFiniteIrreducible`, `CStarHopfAlgebra.instFintypeIrreducible`,
  `CStarHopfAlgebra.irrepDim`, `CStarHopfAlgebra.irrepDim_pos`, `CStarHopfAlgebra.one_le_irrepDim`,
  `CStarHopfAlgebra.irrepDim_sq`, `CStarHopfAlgebra.sum_irrepDim_sq`,
  `CStarHopfAlgebra.irrepMatrix`, `CStarHopfAlgebra.irrepMatrix_mem_unitary`,
  `CStarHopfAlgebra.comul_irrepMatrix`, `CStarHopfAlgebra.counit_irrepMatrix`,
  `CStarHopfAlgebra.antipode_irrepMatrix`, `CStarHopfAlgebra.span_range_irrepMatrix`.
* `CStarHopfAlgebra.trivialIrreducible`, `CStarHopfAlgebra.irrepDim_trivialIrreducible`,
  `CStarHopfAlgebra.irrepMatrix_trivialIrreducible`.
* `CStarHopfAlgebra.haarState_star_irrepMatrix_mul_of_ne`,
  `CStarHopfAlgebra.haarState_star_irrepMatrix_mul_self`,
  `CStarHopfAlgebra.haarState_star_irrepMatrix_mul`,
  `CStarHopfAlgebra.haarState_irrepMatrix`, `CStarHopfAlgebra.peterWeylOrthonormalBasis`,
  `CStarHopfAlgebra.peterWeylBasis`, `CStarHopfAlgebra.eq_sum_irrepMatrix`.
* `CStarHopfAlgebra.irrepChar`, `CStarHopfAlgebra.irrepChar_trivialIrreducible`,
  `CStarHopfAlgebra.counit_irrepChar`, `CStarHopfAlgebra.haarState_star_irrepChar_mul_irrepChar`,
  `CStarHopfAlgebra.haarState_irrepChar`, `CStarHopfAlgebra.linearIndependent_irrepChar`,
  `CStarHopfAlgebra.centralAlgebra`, `CStarHopfAlgebra.irrepCharBasis`.
* `WeakDual.fourierTransform`, `WeakDual.fourierTransform_counitState`,
  `WeakDual.fourierTransform_haarState`, `WeakDual.fourierTransform_trivialIrreducible`,
  `WeakDual.fourierTransform_conv`, `WeakDual.fourierTransform_convPow`,
  `WeakDual.rieszDensity_eq_sum_fourierTransform`,
  `WeakDual.haarState_star_rieszDensity_mul_rieszDensity`, `WeakDual.plancherel_rieszDensity`,
  `WeakDual.re_haarState_star_rieszDensity_convPow_sub_one`,
  `WeakDual.fourierTransform_of_rieszDensity_eq_sum_irrepChar`,
  `WeakDual.re_haarState_star_rieszDensity_convPow_sub_one_of_central`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Coalgebra HopfAlgebra Matrix TauCeti WithConv
open scoped CStarAlgebra ComplexOrder DirectSum InnerProductSpace Matrix TensorProduct

universe u w

/-! ### 1. Linear Reductivity, `Irreducible A`, and Unitary Irreducible Matrix Coefficients -/

namespace CStarHopfAlgebra

section ComoduleHelpers
variable {A : Type u} [CStarHopfAlgebra A]

private lemma coefficientMatrix_transport {V W ι : Type*} [AddCommGroup V] [Module ℂ V]
    [Comodule ℂ A V] [AddCommGroup W] [Module ℂ W] (b : Module.Basis ι ℂ V)
    (c : Module.Basis ι ℂ W) (e : V ≃ₗ[ℂ] W) (he : ∀ i : ι, e (b i) = c i) :
    let _ : Comodule ℂ A W := Comodule.Transport e
    Comodule.coefficientMatrix (C := A) c = Comodule.coefficientMatrix (C := A) b := by
  let _ : Comodule ℂ A W := Comodule.Transport e
  ext i j
  rw [Comodule.coefficientMatrix_apply, Comodule.coefficientMatrix_apply]
  have hcj : c j = Comodule.transportToHom (R := ℂ) (C := A) e (b j) := by
    rw [Comodule.transportToHom_apply, he]
  have hcoord :
      (c.coord i).comp (Comodule.transportToHom (R := ℂ) (C := A) e).toLinearMap = b.coord i :=
    b.ext fun k ↦ by
      classical
      rw [Comodule.transportToHom_toLinearMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
          he k,
        Module.Basis.coord_apply, Module.Basis.coord_apply, c.repr_self_apply, b.repr_self_apply]
  rw [hcj, Comodule.matrixCoefficient_map, hcoord]

variable (A) in
private lemma finite_of_isSimpleOrder_subcomodule {M : Type*} [AddCommMonoid M] [Module ℂ M]
    [Comodule ℂ A M] [IsSimpleOrder (Subcomodule ℂ A M)] : Module.Finite ℂ M := by
  have hatom : IsAtom (⊤ : Subcomodule ℂ A M) :=
    ⟨top_ne_bot, fun W hW ↦ (eq_bot_or_eq_top W).resolve_right hW.ne⟩
  have _ : Module.Finite ℂ (⊤ : Subcomodule ℂ A M) := Subcomodule.finite_of_isAtom hatom
  exact Module.Finite.of_surjective (⊤ : Subcomodule ℂ A M).subtype.toLinearMap
    fun m ↦ ⟨⟨m, Subcomodule.mem_top m⟩, by simp⟩

variable (A) in
private lemma nontrivial_of_isSimpleOrder_subcomodule {M : Type*} [AddCommMonoid M] [Module ℂ M]
    [Comodule ℂ A M] [IsSimpleOrder (Subcomodule ℂ A M)] : Nontrivial M := by
  rcases subsingleton_or_nontrivial M with _ | hnt
  · exact False.elim (bot_ne_top (α := Subcomodule ℂ A M) (by ext m; simp [Subsingleton.elim m 0]))
  · exact hnt

private lemma span_range_uncurry_coefficientMatrix {M ι : Type*} [AddCommGroup M] [Module ℂ M]
    [Comodule ℂ A M] [Finite ι] (b : Module.Basis ι ℂ M) :
    Submodule.span ℂ
        (Set.range (Function.uncurry fun i j ↦ Comodule.coefficientMatrix (C := A) b i j)) =
      Comodule.matrixCoefficientSubmodule (R := ℂ) (C := A) (M := M) := by
  classical
  cases nonempty_fintype ι
  refine le_antisymm ?_ (Comodule.matrixCoefficientSubmodule_le fun φ m ↦ ?_)
  · rw [Submodule.span_le]
    rintro _ ⟨⟨i, j⟩, rfl⟩
    dsimp only [Function.uncurry]; rw [Comodule.coefficientMatrix_apply]
    exact Comodule.matrixCoefficient_mem_submodule (R := ℂ) (C := A) (b.coord i) (b j)
  · have hφ : φ = ∑ i : ι, φ (b i) • b.coord i := b.ext fun k ↦ by
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, Module.Basis.coord_apply,
        Module.Basis.repr_self_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    have hlin : Comodule.matrixCoefficient (R := ℂ) (C := A) φ m =
        ∑ i : ι, ∑ j : ι, (φ (b i) * b.repr m j) •
          Comodule.coefficientMatrix (C := A) b i j := by
      let B := Comodule.matrixCoefficientBilinear (R := ℂ) (C := A) (M := M)
      change B φ m = _
      conv_lhs => rw [hφ]
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      conv_lhs => rw [← b.sum_repr m]
      rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [map_smul, smul_smul, Comodule.matrixCoefficientBilinear_apply_apply,
          ← Comodule.coefficientMatrix_apply]
    rw [hlin]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨(i, j), rfl⟩)
end ComoduleHelpers

section IrreducibleGeneral
variable (A : Type u) [CStarHopfAlgebra A]

/-- The canonical index type $\mathrm{Irr}(A)$ of isomorphism classes of finite-dimensional simple
right $A$-comodules, realized as the subtype of simple matrix-coefficient submodules of $A$
(`TauCeti.Comodule.simpleCoefficientSubmodules ℂ A`). -/
@[expose] def Irreducible : Type u := Comodule.simpleCoefficientSubmodules ℂ A

/-- Classical decidable equality on `CStarHopfAlgebra.Irreducible A`. -/
instance instDecidableEqIrreducible : DecidableEq (Irreducible A) := Classical.decEq _

variable {A}

/-- Every simple matrix-coefficient subspace $\alpha \in \mathrm{Irr}(A)$ is nonzero. -/
theorem val_irreducible_ne_bot (α : Irreducible A) : α.val ≠ ⊥ := fun h ↦
  Comodule.bot_notMem_simpleCoefficientSubmodules (h ▸ α.property)

private lemma exists_simple_comodule_irrep (α : Irreducible A) :
    ∃ M : ComoduleCat.{0, u, u} ℂ A, IsSimpleOrder (Subcomodule ℂ A M) ∧
      α.val = Comodule.matrixCoefficientSubmodule (R := ℂ) (C := A) (M := M) :=
  Comodule.mem_simpleCoefficientSubmodules.mp α.property

private def irrepComodule (α : Irreducible A) : ComoduleCat.{0, u, u} ℂ A :=
  Classical.choose (exists_simple_comodule_irrep α)

private instance instIsSimpleOrderIrrepComodule (α : Irreducible A) :
    IsSimpleOrder (Subcomodule ℂ A (irrepComodule α)) :=
  (Classical.choose_spec (exists_simple_comodule_irrep α)).1

private lemma matrixCoefficientSubmodule_irrepComodule (α : Irreducible A) :
    Comodule.matrixCoefficientSubmodule (R := ℂ) (C := A) (M := irrepComodule α) = α.val :=
  (Classical.choose_spec (exists_simple_comodule_irrep α)).2.symm

private instance instModuleFiniteIrrepComodule (α : Irreducible A) :
    Module.Finite ℂ (irrepComodule α) := finite_of_isSimpleOrder_subcomodule A

private instance instNontrivialIrrepComodule (α : Irreducible A) :
    Nontrivial (irrepComodule α) := nontrivial_of_isSimpleOrder_subcomodule A

/-- The positive vector-space dimension $d_\alpha = \dim_{\mathbb{C}} M_\alpha \ge 1$ of the simple
right $A$-comodule class $\alpha \in \mathrm{Irr}(A)$. -/
def irrepDim (α : Irreducible A) : ℕ := Module.finrank ℂ (irrepComodule α)

/-- Every irreducible comodule class $\alpha \in \mathrm{Irr}(A)$ has strictly positive dimension
$0 < d_\alpha$. -/
theorem irrepDim_pos (α : Irreducible A) : 0 < irrepDim α := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  let _ : Module.Free ℂ (irrepComodule α) := Module.Free.of_divisionRing ℂ (irrepComodule α)
  exact Module.finrank_pos

/-- Lower bound $1 \le d_\alpha$ on `CStarHopfAlgebra.irrepDim`. -/
theorem one_le_irrepDim (α : Irreducible A) : 1 ≤ irrepDim α :=
  Nat.succ_le_of_lt (irrepDim_pos α)

/-- `CStarHopfAlgebra.irrepDim α` is nonzero for every $\alpha \in \mathrm{Irr}(A)$. -/
instance instNeZeroIrrepDim (α : Irreducible A) : NeZero (irrepDim α) := ⟨(irrepDim_pos α).ne'⟩

@[simp] theorem irrepDim_ne_zero (α : Irreducible A) : irrepDim α ≠ 0 := (irrepDim_pos α).ne'

/-- Burnside's theorem identifies $\dim_{\mathbb{C}} \alpha = d_\alpha^2$ for every
$\alpha \in \mathrm{Irr}(A)$. -/
theorem irrepDim_sq (α : Irreducible A) : irrepDim α ^ 2 = Module.finrank ℂ α.val := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  have hfin := Comodule.finrank_matrixCoefficientSubcoalgebra
    (k := ℂ) (C := A) (M := irrepComodule α)
  rw [Comodule.matrixCoefficientSubcoalgebra_toSubmodule,
    matrixCoefficientSubmodule_irrepComodule] at hfin
  exact hfin.symm

/-- Every simple coefficient subspace $\alpha \in \mathrm{Irr}(A)$ is finite-dimensional over
$\mathbb{C}$. -/
instance instFiniteDimensionalIrreducibleVal (α : Irreducible A) : FiniteDimensional ℂ α.val := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  let _ : Module.Projective ℂ (irrepComodule α) :=
    Module.Projective.of_basis (Module.Free.chooseBasis ℂ (irrepComodule α))
  rw [← matrixCoefficientSubmodule_irrepComodule α]
  infer_instance

/-- Canonical characterization of `irrepDim α` as the dimension of any simple right $A$-comodule
whose matrix coefficients span $\alpha$. -/
theorem irrepDim_eq_finrank_of_matrixCoefficientSubmodule {M : Type*} [AddCommGroup M]
    [Module ℂ M] [Comodule ℂ A M] [IsSimpleOrder (Subcomodule ℂ A M)] {α : Irreducible A}
    (hα : Comodule.matrixCoefficientSubmodule (R := ℂ) (C := A) (M := M) = α.val) :
    irrepDim α = Module.finrank ℂ M := by
  have _ : Module.Finite ℂ M := finite_of_isSimpleOrder_subcomodule A
  have hsq : Module.finrank ℂ α.val = Module.finrank ℂ M ^ 2 := by
    rw [← hα, ← Comodule.matrixCoefficientSubcoalgebra_toSubmodule]
    exact Comodule.finrank_matrixCoefficientSubcoalgebra (k := ℂ) (C := A) (M := M)
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) ((irrepDim_sq α).trans hsq)
end IrreducibleGeneral

section LinearReductivityAndUnitaryIrreps
variable {A : Type u} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma toLinearMap_haarState_ne_zero :
    (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ) ≠ 0 := fun h0 ↦
  one_ne_zero (α := ℂ) ((haarState_one (A := A)).symm.trans (LinearMap.congr_fun h0 1))

private lemma isLinearlyReductive_zero : TauCeti.Coalgebra.IsLinearlyReductive.{0, u, 0} ℂ A := by
  refine TauCeti.Coalgebra.IsLinearlyReductive.of_forall_isCompletelyReducible ℂ ?_
  intro V _ _ _ _
  let _ : AddCommGroup V := Module.addCommMonoidToAddCommGroup ℂ
  let _ : Module.Free ℂ V := Module.Free.of_divisionRing ℂ V
  let n := Module.finrank ℂ V
  let b₀ : Module.Basis (Fin n) ℂ V := Module.finBasis ℂ V
  obtain ⟨b, hb⟩ := Comodule.exists_basis_coefficientMatrix_mem_unitary
    (isRightInvariantIntegral_haarState (A := A)) (toLinearMap_haarState_ne_zero (A := A))
    (fun a ↦ isPositive_haarState _ (star_mul_self_nonneg a)) b₀
  let bE : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)) :=
    EuclideanSpace.basisFun (Fin n) ℂ
  let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n) := b.equiv bE.toBasis (Equiv.refl (Fin n))
  let _ : Comodule ℂ A (EuclideanSpace ℂ (Fin n)) := Comodule.Transport e
  have hcoeff := coefficientMatrix_transport (A := A) b bE.toBasis e (fun i ↦ by simp [e])
  have hU : Comodule.IsUnitary ℂ A (EuclideanSpace ℂ (Fin n)) :=
    bE.isUnitary_comodule_iff.mpr (hcoeff ▸ hb)
  exact (Comodule.isCompletelyReducible_transport_iff ℂ e).mp hU.isCompletelyReducible

/-- **Complete reducibility of comodules**: every right comodule (in any universe) over a
finite-dimensional complex $C^*$-Hopf algebra is completely reducible. -/
theorem isCompletelyReducible_comodule (V : Type w) [AddCommMonoid V] [Module ℂ V]
    [Comodule ℂ A V] : Comodule.IsCompletelyReducible ℂ A V :=
  (isLinearlyReductive_zero (A := A)).isCompletelyReducible

/-- **Linear reductivity of finite quantum groups**: every finite-dimensional complex $C^*$-Hopf
algebra is linearly reductive as a $\mathbb{C}$-coalgebra. -/
theorem isLinearlyReductive : TauCeti.Coalgebra.IsLinearlyReductive.{0, u, w} ℂ A := by
  refine TauCeti.Coalgebra.IsLinearlyReductive.of_forall_isCompletelyReducible ℂ ?_
  intro V _ _ _ _
  exact isCompletelyReducible_comodule V

/-- **Algebraic Peter--Weyl internal direct sum**: $A$ is the internal direct sum of its simple
matrix-coefficient subspaces $\alpha \in \mathrm{Irr}(A)$. -/
theorem isInternal_irreducible :
    DirectSum.IsInternal (fun α : Irreducible A ↦ (α.val : Submodule ℂ A)) := by
  apply DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
  · exact (sSupIndep_iff _).mp Comodule.sSupIndep_simpleCoefficientSubmodules
  · change ⨆ P : Comodule.simpleCoefficientSubmodules ℂ A, (P.val : Submodule ℂ A) = ⊤
    rw [← sSup_eq_iSup',
      (isLinearlyReductive_zero (A := A)).sSup_simpleCoefficientSubmodules_eq_top]

/-- The set of irreducible comodule classes $\mathrm{Irr}(A)$ of a finite-dimensional complex
$C^*$-Hopf algebra is finite. -/
instance instFiniteIrreducible : Finite (Irreducible A) := by
  have hex : ∀ α : Irreducible A, ∃ x : A, x ∈ α.val ∧ x ≠ 0 :=
    fun α ↦ (Submodule.ne_bot_iff α.val).mp (val_irreducible_ne_bot α)
  let v : Irreducible A → A := fun α ↦ Classical.choose (hex α)
  have hv_mem : ∀ α : Irreducible A, v α ∈ α.val := fun α ↦ (Classical.choose_spec (hex α)).1
  have hv_ne : ∀ α : Irreducible A, v α ≠ 0 := fun α ↦ (Classical.choose_spec (hex α)).2
  have hind : iSupIndep (fun α : Irreducible A ↦ (α.val : Submodule ℂ A)) :=
    (sSupIndep_iff _).mp Comodule.sSupIndep_simpleCoefficientSubmodules
  exact LinearIndependent.finite (hind.linearIndependent _ hv_mem hv_ne)

/-- Noncomputable `Fintype` structure on `CStarHopfAlgebra.Irreducible A` in finite dimension. -/
instance instFintypeIrreducible : Fintype (Irreducible A) := Fintype.ofFinite (Irreducible A)

/-- **Peter--Weyl dimension formula**: $\sum_{\alpha \in \mathrm{Irr}(A)} d_\alpha^2 =
\dim_{\mathbb{C}} A$. -/
theorem sum_irrepDim_sq : ∑ α : Irreducible A, irrepDim α ^ 2 = Module.finrank ℂ A := by
  let eDS : (⨁ α : Irreducible A, α.val) ≃ₗ[ℂ] A :=
    LinearEquiv.ofBijective (DirectSum.coeLinearMap fun α : Irreducible A ↦ α.val)
      isInternal_irreducible
  rw [← eDS.finrank_eq, Module.finrank_directSum]
  exact Finset.sum_congr rfl fun α _ ↦ irrepDim_sq α

private lemma exists_unitary_irrepBasis (α : Irreducible A) :
    let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
    ∃ b : Module.Basis (Fin (irrepDim α)) ℂ (irrepComodule α),
      Comodule.coefficientMatrix (C := A) b ∈
        unitary (Matrix (Fin (irrepDim α)) (Fin (irrepDim α)) A) := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  let _ : Module.Free ℂ (irrepComodule α) := Module.Free.of_divisionRing ℂ (irrepComodule α)
  exact Comodule.exists_basis_coefficientMatrix_mem_unitary
    (isRightInvariantIntegral_haarState (A := A)) (toLinearMap_haarState_ne_zero (A := A))
    (fun a ↦ isPositive_haarState _ (star_mul_self_nonneg a))
    (Module.finBasis ℂ (irrepComodule α))

private def irrepBasis (α : Irreducible A) :
    Module.Basis (Fin (irrepDim α)) ℂ (irrepComodule α) := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  exact Classical.choose (exists_unitary_irrepBasis α)

/-- Chosen unitary matrix of coefficients $u^\alpha = (u^\alpha_{i,j})_{i,j} \in
\mathrm{M}_{d_\alpha}(A)$ for the simple comodule class $\alpha \in \mathrm{Irr}(A)$. -/
def irrepMatrix (α : Irreducible A) : Matrix (Fin (irrepDim α)) (Fin (irrepDim α)) A :=
  Comodule.coefficientMatrix (C := A) (irrepBasis α)

/-- Unitarity $u^\alpha \in U_{d_\alpha}(A)$ of `CStarHopfAlgebra.irrepMatrix α`. -/
theorem irrepMatrix_mem_unitary (α : Irreducible A) :
    irrepMatrix α ∈ unitary (Matrix (Fin (irrepDim α)) (Fin (irrepDim α)) A) := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  exact Classical.choose_spec (exists_unitary_irrepBasis α)

@[simp, grind =] theorem conjTranspose_irrepMatrix_mul_self (α : Irreducible A) :
    (irrepMatrix α)ᴴ * irrepMatrix α = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp (irrepMatrix_mem_unitary α)).1

@[simp, grind =] theorem irrepMatrix_mul_conjTranspose_self (α : Irreducible A) :
    irrepMatrix α * (irrepMatrix α)ᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using (Unitary.mem_iff.mp (irrepMatrix_mem_unitary α)).2

/-- Column-orthonormality $\sum_k (u^\alpha_{k,i})^* u^\alpha_{k,j} = \delta_{i,j} 1_A$. -/
theorem sum_star_irrepMatrix_mul_self (α : Irreducible A) (i j : Fin (irrepDim α)) :
    ∑ k : Fin (irrepDim α), star (irrepMatrix α k i) * irrepMatrix α k j =
      if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun (conjTranspose_irrepMatrix_mul_self α) i) j

/-- Row-orthonormality $\sum_k u^\alpha_{i,k} (u^\alpha_{j,k})^* = \delta_{i,j} 1_A$. -/
theorem sum_irrepMatrix_mul_star_self (α : Irreducible A) (i j : Fin (irrepDim α)) :
    ∑ k : Fin (irrepDim α), irrepMatrix α i k * star (irrepMatrix α j k) =
      if i = j then 1 else 0 := by
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
    congrFun (congrFun (irrepMatrix_mul_conjTranspose_self α) i) j

/-- Coproduct law $\Delta(u^\alpha_{i,j}) = \sum_r u^\alpha_{i,r} \otimes u^\alpha_{r,j}$ for
`irrepMatrix α`. -/
theorem comul_irrepMatrix (α : Irreducible A) (i j : Fin (irrepDim α)) :
    Coalgebra.comul (R := ℂ) (irrepMatrix α i j) =
      ∑ r : Fin (irrepDim α), irrepMatrix α i r ⊗ₜ[ℂ] irrepMatrix α r j :=
  Comodule.comul_coefficientMatrix_eq_sum (irrepBasis α) i j

@[simp, grind =] theorem counit_irrepMatrix (α : Irreducible A) (i j : Fin (irrepDim α)) :
    Coalgebra.counit (R := ℂ) (irrepMatrix α i j) = if i = j then 1 else 0 :=
  Comodule.counit_coefficientMatrix (irrepBasis α) i j

/-- Antipode law $S(u^\alpha_{i,j}) = (u^\alpha_{j,i})^*$ for `irrepMatrix α`. -/
@[simp, grind =] theorem antipode_irrepMatrix (α : Irreducible A) (i j : Fin (irrepDim α)) :
    HopfAlgebra.antipode ℂ (irrepMatrix α i j) = star (irrepMatrix α j i) := by
  have hS : (irrepMatrix α).map (HopfAlgebra.antipode ℂ) = (irrepMatrix α)ᴴ :=
    left_inv_eq_right_inv (Comodule.map_antipode_mul_coefficientMatrix (irrepBasis α))
      (irrepMatrix_mul_conjTranspose_self α)
  simpa only [Matrix.map_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hS i) j

/-- Every entry $u^\alpha_{i,j}$ belongs to the simple coefficient subspace $\alpha$. -/
theorem irrepMatrix_mem (α : Irreducible A) (i j : Fin (irrepDim α)) :
    irrepMatrix α i j ∈ α.val := by
  rw [← matrixCoefficientSubmodule_irrepComodule α, irrepMatrix, Comodule.coefficientMatrix_apply]
  exact Comodule.matrixCoefficient_mem_submodule (R := ℂ) (C := A) _ _

/-- The $d_\alpha^2$ entries of `irrepMatrix α` span the simple coefficient subspace $\alpha$. -/
theorem span_range_irrepMatrix (α : Irreducible A) :
    Submodule.span ℂ (Set.range (Function.uncurry (irrepMatrix α))) = α.val := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  exact (span_range_uncurry_coefficientMatrix (irrepBasis α)).trans
    (matrixCoefficientSubmodule_irrepComodule α)

/-- All entries $\{u^\alpha_{i,j} : \alpha \in \mathrm{Irr}(A),\,1 \le i, j \le d_\alpha\}$
linearly span $A$. -/
theorem span_irrepMatrix_eq_top :
    Submodule.span ℂ
        (Set.range fun s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α) ↦
          irrepMatrix s.1 s.2.1 s.2.2) = ⊤ := by
  have htop : ⨆ α : Irreducible A, (α.val : Submodule ℂ A) = ⊤ := by
    change ⨆ x : Comodule.simpleCoefficientSubmodules ℂ A, (x.val : Submodule ℂ A) = ⊤
    rw [← sSup_eq_iSup']
    exact (isLinearlyReductive_zero (A := A)).sSup_simpleCoefficientSubmodules_eq_top
  rw [eq_top_iff, ← htop]
  refine iSup_le fun α ↦ ?_
  rw [← span_range_irrepMatrix α, Submodule.span_le]
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact Submodule.subset_span ⟨⟨α, i, j⟩, rfl⟩
end LinearReductivityAndUnitaryIrreps

/-! ### 2. The Trivial Irreducible Representation -/

section TrivialIrreducible
variable (A : Type u) [CStarHopfAlgebra A]

/-- The unit subspace $\mathbb{C} 1_A = \mathrm{ran}(\mathrm{algebraMap}_{\mathbb{C}, A})$ belongs
to `TauCeti.Comodule.simpleCoefficientSubmodules ℂ A`. -/
theorem range_algebraLinearMap_mem_simpleCoefficientSubmodules :
    LinearMap.range (Algebra.linearMap ℂ A) ∈ Comodule.simpleCoefficientSubmodules ℂ A := by
  let _ : Comodule ℂ A ℂ := Comodule.trivial
  have hnt : Nontrivial (Subcomodule ℂ A ℂ) :=
    ⟨⟨⊥, ⊤, fun h ↦ one_ne_zero (α := ℂ)
      (Subcomodule.mem_bot.mp (h ▸ Subcomodule.mem_top (1 : ℂ)))⟩⟩
  have hsimpleC : IsSimpleOrder (Subcomodule ℂ A ℂ) :=
    { toNontrivial := hnt
      eq_bot_or_eq_top := fun W ↦ (eq_bot_or_eq_top W.toSubmodule).imp
        Subcomodule.toSubmodule_eq_bot.mp Subcomodule.toSubmodule_eq_top.mp }
  let e : ℂ ≃ₗ[ℂ] ULift.{u} ℂ := (ULift.moduleEquiv : ULift.{u} ℂ ≃ₗ[ℂ] ℂ).symm
  let _ : Comodule ℂ A (ULift.{u} ℂ) := Comodule.Transport e
  have hsimpleU : IsSimpleOrder (Subcomodule ℂ A (ULift.{u} ℂ)) :=
    (Subcomodule.transportOrderIso (C := A) e).isSimpleOrder_iff.mp hsimpleC
  have hsub : LinearMap.range (Algebra.linearMap ℂ A) =
      Comodule.matrixCoefficientSubmodule (R := ℂ) (C := A) (M := ULift.{u} ℂ) := by
    rw [Comodule.matrixCoefficientSubmodule_transport e,
      Comodule.trivial_rankOne_matrixCoefficientSubmodule_eq_span_singleton_one]
    ext x
    simp only [LinearMap.mem_range, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one,
      Submodule.mem_span_singleton]
  exact Comodule.mem_simpleCoefficientSubmodules.mpr
    ⟨ComoduleCat.of ℂ A (ULift.{u} ℂ), hsimpleU, hsub⟩

/-- The **trivial irreducible comodule class** $\mathbf{1} \in \mathrm{Irr}(A)$, whose simple
coefficient subspace is $\mathbb{C} 1_A = \mathrm{ran}(\mathrm{algebraMap}_{\mathbb{C}, A})$. -/
@[expose] def trivialIrreducible : Irreducible A :=
  ⟨LinearMap.range (Algebra.linearMap ℂ A),
    range_algebraLinearMap_mem_simpleCoefficientSubmodules A⟩

/-- Definitional unfolding of `CStarHopfAlgebra.trivialIrreducible`. -/
theorem trivialIrreducible_def :
    trivialIrreducible A = ⟨LinearMap.range (Algebra.linearMap ℂ A),
      range_algebraLinearMap_mem_simpleCoefficientSubmodules A⟩ := rfl

@[simp, grind =] theorem val_trivialIrreducible :
    (trivialIrreducible A).val = LinearMap.range (Algebra.linearMap ℂ A) := rfl

/-- The underlying subspace of `trivialIrreducible A` equals $\mathbb{C} 1_A$. -/
theorem val_trivialIrreducible_eq_span_one :
    (trivialIrreducible A).val = Submodule.span ℂ ({1} : Set A) := by
  ext x
  simp only [val_trivialIrreducible, LinearMap.mem_range, Algebra.linearMap_apply,
    Algebra.algebraMap_eq_smul_one, Submodule.mem_span_singleton]

/-- `CStarHopfAlgebra.Irreducible A` is always nonempty, witnessed by `trivialIrreducible A`. -/
instance instNonemptyIrreducible : Nonempty (Irreducible A) := ⟨trivialIrreducible A⟩

/-- The trivial irreducible representation has dimension $1$. -/
@[simp, grind =] theorem irrepDim_trivialIrreducible : irrepDim (trivialIrreducible A) = 1 := by
  have hsq : irrepDim (trivialIrreducible A) ^ 2 = 1 ^ 2 := by
    rw [irrepDim_sq, val_trivialIrreducible_eq_span_one,
      finrank_span_singleton (one_ne_zero : (1 : A) ≠ 0), one_pow]
  exact Nat.pow_left_injective (by decide : 2 ≠ 0) hsq

/-- `Fin (irrepDim (trivialIrreducible A))` is a subsingleton. -/
instance instSubsingletonFinIrrepDimTrivial :
    Subsingleton (Fin (irrepDim (trivialIrreducible A))) :=
  ⟨fun i j ↦ Fin.ext <| by
    have hi : i.val < 1 := irrepDim_trivialIrreducible (A := A) ▸ i.isLt
    have hj : j.val < 1 := irrepDim_trivialIrreducible (A := A) ▸ j.isLt
    omega⟩

variable {A} [PartialOrder A] [StarOrderedRing A] [FiniteDimensional ℂ A]

/-- Every entry of `irrepMatrix (trivialIrreducible A)` equals $1_A$. -/
theorem irrepMatrix_trivialIrreducible (i j : Fin (irrepDim (trivialIrreducible A))) :
    irrepMatrix (trivialIrreducible A) i j = 1 := by
  have hij : i = j := Subsingleton.elim i j
  have hmem : irrepMatrix (trivialIrreducible A) i j ∈ Submodule.span ℂ ({1} : Set A) :=
    val_trivialIrreducible_eq_span_one A ▸ irrepMatrix_mem (trivialIrreducible A) i j
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hmem
  have hc1 : c = 1 := by
    simpa only [map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, counit_irrepMatrix, hij,
      ↓reduceIte] using congrArg (Coalgebra.counit (R := ℂ)) hc
  rw [← hc, hc1, one_smul]

/-- Whenever $\dim_{\mathbb{C}} A > 1$, $A$ admits a non-trivial irreducible representation
$\alpha \neq \mathbf{1}$. -/
theorem exists_irreducible_ne_trivialIrreducible (h : 1 < Module.finrank ℂ A) :
    ∃ α : Irreducible A, α ≠ trivialIrreducible A := by
  by_contra! hall
  have huniv : (Finset.univ : Finset (Irreducible A)) = {trivialIrreducible A} := by
    ext α; simp [hall α]
  have hrank := sum_irrepDim_sq (A := A)
  rw [huniv, Finset.sum_singleton, irrepDim_trivialIrreducible, one_pow] at hrank
  omega
end TrivialIrreducible

/-! ### 3. Schur Orthogonality and Peter--Weyl Orthonormal Basis -/

section SchurOrthogonality
variable {A : Type u} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private def schurIntertwinerMatrix (α β : Irreducible A) (j : Fin (irrepDim α))
    (s : Fin (irrepDim β)) : Matrix (Fin (irrepDim α)) (Fin (irrepDim β)) ℂ :=
  Matrix.of fun p q ↦ haarState A (irrepMatrix α p j * star (irrepMatrix β q s))

private lemma irrepMatrix_mul_schurIntertwinerMatrix (α β : Irreducible A)
    (j : Fin (irrepDim α)) (s : Fin (irrepDim β)) :
    irrepMatrix α * (schurIntertwinerMatrix α β j s).map (algebraMap ℂ A) =
      (schurIntertwinerMatrix α β j s).map (algebraMap ℂ A) * irrepMatrix β := by
  let E := schurIntertwinerMatrix α β j s
  let Ef := E.map (algebraMap ℂ A)
  have hinv : irrepMatrix α * Ef * (irrepMatrix β)ᴴ = Ef := by
    ext p q
    let ra : Coalgebra.Repr ℂ (irrepMatrix α p j) (Fin (irrepDim α)) :=
      ⟨Finset.univ, fun k ↦ irrepMatrix α p k, fun k ↦ irrepMatrix α k j,
        (comul_irrepMatrix α p j).symm⟩
    have hrb_star : Coalgebra.comul (R := ℂ) (star (irrepMatrix β q s)) =
        ∑ l : Fin (irrepDim β), star (irrepMatrix β q l) ⊗ₜ[ℂ] star (irrepMatrix β l s) := by
      rw [TauCeti.StarCoalgebra.comul_star, comul_irrepMatrix, star_sum]
      exact Finset.sum_congr rfl fun l _ ↦ TensorProduct.star_tmul _ _
    let rbStar : Coalgebra.Repr ℂ (star (irrepMatrix β q s)) (Fin (irrepDim β)) :=
      ⟨Finset.univ, fun l ↦ star (irrepMatrix β q l), fun l ↦ star (irrepMatrix β l s),
        hrb_star.symm⟩
    calc
      (irrepMatrix α * Ef * (irrepMatrix β)ᴴ) p q
        = ∑ k : Fin (irrepDim α), ∑ l : Fin (irrepDim β),
            E k l • (irrepMatrix α p k * star (irrepMatrix β q l)) := by
          simp only [Ef, Matrix.mul_apply, Matrix.map_apply, Matrix.conjTranspose_apply,
            Finset.sum_mul, Algebra.algebraMap_eq_smul_one, mul_smul_comm, smul_mul_assoc, mul_one]
          exact Finset.sum_comm
      _ = haarState A (irrepMatrix α p j * star (irrepMatrix β q s)) • (1 : A) :=
          (isLeftInvariantIntegral_haarState (A := A)).sum_sum_mul ra rbStar
      _ = Ef p q := by
          simp only [Ef, E, schurIntertwinerMatrix, Matrix.map_apply, Matrix.of_apply,
            Algebra.algebraMap_eq_smul_one]
  calc
    irrepMatrix α * Ef
      = irrepMatrix α * Ef * ((irrepMatrix β)ᴴ * irrepMatrix β) := by
        rw [conjTranspose_irrepMatrix_mul_self, Matrix.mul_one]
    _ = (irrepMatrix α * Ef * (irrepMatrix β)ᴴ) * irrepMatrix β := by simp only [Matrix.mul_assoc]
    _ = Ef * irrepMatrix β := by rw [hinv]

private def schurIntertwinerHom (α β : Irreducible A) (j : Fin (irrepDim α))
    (s : Fin (irrepDim β)) : Comodule.Hom ℂ A (irrepComodule β) (irrepComodule α) := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup (irrepComodule β) := Module.addCommMonoidToAddCommGroup ℂ
  let f : irrepComodule β →ₗ[ℂ] irrepComodule α :=
    Matrix.toLin (irrepBasis β) (irrepBasis α) (schurIntertwinerMatrix α β j s)
  refine ⟨f, ((irrepBasis β).map_coact_iff_coefficientMatrix (irrepBasis α) f).mpr ?_⟩
  rw [LinearMap.toMatrix_toLin]
  exact irrepMatrix_mul_schurIntertwinerMatrix α β j s

/-- **Schur orthogonality across distinct irreducibles** (right-star order): for
$\alpha \neq \beta$, $\pi(u^\alpha_{i,j} (u^\beta_{r,s})^*) = 0$. -/
theorem haarState_irrepMatrix_mul_star_of_ne {α β : Irreducible A} (h : α ≠ β)
    (i j : Fin (irrepDim α)) (r s : Fin (irrepDim β)) :
    haarState A (irrepMatrix α i j * star (irrepMatrix β r s)) = 0 := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  let _ : AddCommGroup (irrepComodule β) := Module.addCommMonoidToAddCommGroup ℂ
  let F := schurIntertwinerHom α β j s
  have hF0 : F = 0 := by
    by_contra hF_ne
    have hsub := Comodule.matrixCoefficientSubmodule_eq_of_ne_zero hF_ne
    rw [matrixCoefficientSubmodule_irrepComodule β,
      matrixCoefficientSubmodule_irrepComodule α] at hsub
    exact h (Subtype.ext hsub.symm)
  have hE0 : schurIntertwinerMatrix α β j s = 0 := by
    have hlin0 : F.toLinearMap = 0 := congrArg Comodule.Hom.toLinearMap hF0
    simpa only [F, schurIntertwinerHom, LinearMap.toMatrix_toLin, map_zero] using
      congrArg (LinearMap.toMatrix (irrepBasis β) (irrepBasis α)) hlin0
  exact congrFun (congrFun hE0 i) r

/-- **Schur orthogonality across distinct irreducibles**: for $\alpha \neq \beta \in
\mathrm{Irr}(A)$, $\pi((u^\alpha_{i,j})^* u^\beta_{r,s}) = 0$. -/
theorem haarState_star_irrepMatrix_mul_of_ne {α β : Irreducible A} (h : α ≠ β)
    (i j : Fin (irrepDim α)) (r s : Fin (irrepDim β)) :
    haarState A (star (irrepMatrix α i j) * irrepMatrix β r s) = 0 :=
  (haarState_mul_comm _ _).trans (haarState_irrepMatrix_mul_star_of_ne h.symm r s i j)

/-- **Schur orthogonality within a single irreducible** (right-star order):
$\pi(u^\alpha_{i,j} (u^\alpha_{r,s})^*) = \delta_{i,r}\delta_{j,s} d_\alpha^{-1}$. -/
@[simp, grind =]
theorem haarState_irrepMatrix_mul_star_self (α : Irreducible A) (i j r s : Fin (irrepDim α)) :
    haarState A (irrepMatrix α i j * star (irrepMatrix α r s)) =
      if i = r ∧ j = s then (irrepDim α : ℂ)⁻¹ else 0 := by
  let _ : AddCommGroup (irrepComodule α) := Module.addCommMonoidToAddCommGroup ℂ
  let _ : Module (WithConv (A →ₗ[ℂ] ℂ)) (irrepComodule α) := Comodule.convolutionModule
  have _ : IsSimpleModule (WithConv (A →ₗ[ℂ] ℂ)) (irrepComodule α) :=
    Comodule.isSimpleModule_convolution_iff.mpr inferInstance
  have _ : FiniteDimensional ℂ (irrepComodule α) := inferInstance
  let F := schurIntertwinerHom α α j s
  let c : ℂ := endAlgEquivSelfOfIsSimpleModule (k := ℂ) F.toConvolutionLinearMap
  have hF_smul : F.toLinearMap = c • LinearMap.id := LinearMap.ext fun m ↦ by
    simpa only [Comodule.Hom.coe_toLinearMap, Comodule.Hom.toConvolutionLinearMap_apply,
      LinearMap.smul_apply, LinearMap.id_apply] using
      (endAlgEquivSelfOfIsSimpleModule_smul (k := ℂ) F.toConvolutionLinearMap m).symm
  have hE : schurIntertwinerMatrix α α j s =
      c • (1 : Matrix (Fin (irrepDim α)) (Fin (irrepDim α)) ℂ) := by
    simpa only [F, schurIntertwinerHom, LinearMap.toMatrix_toLin, map_smul, LinearMap.toMatrix_id]
      using congrArg (LinearMap.toMatrix (irrepBasis α) (irrepBasis α)) hF_smul
  have htr_lhs : ∑ p : Fin (irrepDim α), schurIntertwinerMatrix α α j s p p =
      if j = s then 1 else 0 := by
    calc
      ∑ p : Fin (irrepDim α), schurIntertwinerMatrix α α j s p p
        = haarState A (∑ p : Fin (irrepDim α), star (irrepMatrix α p s) * irrepMatrix α p j) :=
          (Finset.sum_congr rfl fun p _ ↦ haarState_mul_comm _ _).trans (map_sum _ _ _).symm
      _ = if j = s then 1 else 0 := by
          rw [sum_star_irrepMatrix_mul_self α s j]
          by_cases hjs : j = s <;> simp [hjs, eq_comm]
  have htr_rhs : ∑ p : Fin (irrepDim α), schurIntertwinerMatrix α α j s p p =
      (irrepDim α : ℂ) * c := by
    rw [hE]
    simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul, mul_one,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_ne : (irrepDim α : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (irrepDim_ne_zero α)
  have hc_val : c = if j = s then (irrepDim α : ℂ)⁻¹ else 0 := by
    refine mul_left_cancel₀ hd_ne ?_
    rw [← htr_rhs, htr_lhs]
    by_cases hjs : j = s <;> simp [hjs]
  have hentry := congrFun (congrFun hE i) r
  rw [schurIntertwinerMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, hc_val,
    smul_eq_mul] at hentry
  rw [hentry]
  by_cases hir : i = r <;> by_cases hjs : j = s <;> simp [hir, hjs]

/-- **Schur orthogonality within a single irreducible**:
$\pi((u^\alpha_{i,j})^* u^\alpha_{r,s}) = \delta_{i,r}\delta_{j,s} d_\alpha^{-1}$. -/
@[simp, grind =]
theorem haarState_star_irrepMatrix_mul_self (α : Irreducible A) (i j r s : Fin (irrepDim α)) :
    haarState A (star (irrepMatrix α i j) * irrepMatrix α r s) =
      if i = r ∧ j = s then (irrepDim α : ℂ)⁻¹ else 0 := by
  rw [haarState_mul_comm, haarState_irrepMatrix_mul_star_self]
  by_cases hir : i = r <;> by_cases hjs : j = s <;> simp [hir, hjs, eq_comm]

/-- **Combined Schur orthogonality formula** across arbitrary $\alpha, \beta \in \mathrm{Irr}(A)$:
$\pi((u^\alpha_{i,j})^* u^\beta_{r,s}) = \delta_{\alpha,\beta}\delta_{i,r}\delta_{j,s}
d_\alpha^{-1}$. -/
theorem haarState_star_irrepMatrix_mul (α β : Irreducible A)
    (i j : Fin (irrepDim α)) (r s : Fin (irrepDim β)) :
    haarState A (star (irrepMatrix α i j) * irrepMatrix β r s) =
      if h : α = β then
        if Fin.cast (congrArg irrepDim h) i = r ∧ Fin.cast (congrArg irrepDim h) j = s then
          (irrepDim α : ℂ)⁻¹
        else 0
      else 0 := by
  by_cases h : α = β
  · subst h; simp
  · rw [haarState_star_irrepMatrix_mul_of_ne h]; simp [h]

/-- Haar integral of a single irreducible matrix coefficient:
$\pi(u^\alpha_{i,j}) = 1$ if $\alpha = \mathbf{1}$, and $0$ otherwise. -/
theorem haarState_irrepMatrix (α : Irreducible A) (i j : Fin (irrepDim α)) :
    haarState A (irrepMatrix α i j) = if α = trivialIrreducible A then 1 else 0 := by
  by_cases h : α = trivialIrreducible A
  · subst h; simp [irrepMatrix_trivialIrreducible]
  · simp only [h, ↓reduceIte]
    let i₀ : Fin (irrepDim (trivialIrreducible A)) := ⟨0, irrepDim_pos (trivialIrreducible A)⟩
    have h1 : irrepMatrix α i j =
        star (irrepMatrix (trivialIrreducible A) i₀ i₀) * irrepMatrix α i j := by
      rw [irrepMatrix_trivialIrreducible, star_one, one_mul]
    rw [h1]
    exact haarState_star_irrepMatrix_mul_of_ne (Ne.symm h) i₀ i₀ i j

/-- Haar integral of the adjoint of a single irreducible matrix coefficient. -/
theorem haarState_star_irrepMatrix (α : Irreducible A) (i j : Fin (irrepDim α)) :
    haarState A (star (irrepMatrix α i j)) = if α = trivialIrreducible A then 1 else 0 := by
  rw [isPositive_haarState.map_star, haarState_irrepMatrix]
  by_cases h : α = trivialIrreducible A <;> simp [h]

private def peterWeylVec (s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) : A :=
  (Real.sqrt (irrepDim s.1) : ℂ) • irrepMatrix s.1 s.2.1 s.2.2

private lemma haarState_star_peterWeylVec_mul
    (s t : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) :
    haarState A (star (peterWeylVec s) * peterWeylVec t) = if s = t then 1 else 0 := by
  rcases s with ⟨α, i, j⟩; rcases t with ⟨β, r, q⟩
  dsimp only [peterWeylVec]
  rw [star_smul, smul_mul_smul_comm, map_smul, smul_eq_mul, Complex.star_def, Complex.conj_ofReal]
  by_cases hαβ : α = β
  · subst hαβ
    rw [haarState_star_irrepMatrix_mul_self]
    by_cases hij : i = r ∧ j = q
    · rcases hij with ⟨rfl, rfl⟩
      simp only [and_self, ↓reduceIte]
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg (irrepDim α)),
        Complex.ofReal_natCast, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (irrepDim_ne_zero α))]
    · have hne : (⟨α, i, j⟩ : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) ≠
          ⟨α, r, q⟩ := fun heq ↦ by
        injection heq with _ hp
        exact hij ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      simp [hij, hne]
  · have hne : (⟨α, i, j⟩ : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) ≠
        ⟨β, r, q⟩ := fun heq ↦ hαβ (congrArg Sigma.fst heq)
    rw [haarState_star_irrepMatrix_mul_of_ne hαβ, mul_zero]
    simp [hne]

private lemma linearIndependent_peterWeylVec : LinearIndependent ℂ (peterWeylVec (A := A)) := by
  rw [linearIndependent_iff']
  intro S g hg s hs
  have hpair := congrArg (fun x ↦ haarState A (star (peterWeylVec s) * x)) hg
  rw [mul_zero, map_zero, Finset.mul_sum, map_sum] at hpair
  simpa only [mul_smul_comm, map_smul, smul_eq_mul, haarState_star_peterWeylVec_mul, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, hs, ↓reduceIte] using hpair

private lemma orthonormal_peterWeylVec :
    let e := CStarAlgebra.toFaithfulStateL2 (haarState A) haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp isFaithful_haarState)
    Orthonormal ℂ
      (fun s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α) ↦ e (peterWeylVec s)) := by
  intro e
  rw [orthonormal_iff_ite]
  intro s t; dsimp only [e]
  rw [CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2,
    CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2]
  exact haarState_star_peterWeylVec_mul s t

private lemma card_peterWeylIndex :
    Fintype.card (Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) =
      Module.finrank ℂ A := by
  rw [Fintype.card_sigma, ← sum_irrepDim_sq]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [Fintype.card_prod, Fintype.card_fin, sq]

private instance instNonemptyPeterWeylIndex :
    Nonempty (Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) :=
  let i₀ : Fin (irrepDim (trivialIrreducible A)) := ⟨0, irrepDim_pos (trivialIrreducible A)⟩
  ⟨⟨trivialIrreducible A, i₀, i₀⟩⟩

variable (A) in
/-- **Peter--Weyl $\mathbb{C}$-basis** of $A$, indexed by $(\alpha, i, j)$ with vectors
$\sqrt{d_\alpha}\,u^\alpha_{i,j}$. -/
def peterWeylBasis :
    Module.Basis (Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) ℂ A :=
  basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_peterWeylVec (A := A)) (card_peterWeylIndex (A := A))

private lemma peterWeylBasis_eq_peterWeylVec
    (s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) :
    peterWeylBasis A s = peterWeylVec s := by
  rw [peterWeylBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

@[simp, grind =] theorem peterWeylBasis_apply
    (s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) :
    peterWeylBasis A s = (Real.sqrt (irrepDim s.1) : ℂ) • irrepMatrix s.1 s.2.1 s.2.2 :=
  peterWeylBasis_eq_peterWeylVec s

variable (A) in
/-- **Peter--Weyl `OrthonormalBasis`** of the GNS Hilbert space $L^2(A, \pi)$
(`CStarAlgebra.FaithfulStateL2` of `haarState A`) formed by the normalized matrix coefficients
$\sqrt{d_\alpha}\,u^\alpha_{i,j}$. -/
def peterWeylOrthonormalBasis :
    OrthonormalBasis (Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) ℂ
      (CStarAlgebra.FaithfulStateL2 (haarState A) haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp isFaithful_haarState)) := by
  let e := CStarAlgebra.toFaithfulStateL2 (haarState A) haarState_mem_stateSpace
    (WeakDual.isFaithful_iff.mp isFaithful_haarState)
  refine ((peterWeylBasis A).map e).toOrthonormalBasis ?_
  have heq : ⇑((peterWeylBasis A).map e) =
      fun s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α) ↦ e (peterWeylVec s) := by
    ext s; rw [Module.Basis.map_apply, peterWeylBasis_eq_peterWeylVec]
  exact heq ▸ orthonormal_peterWeylVec (A := A)

@[simp, grind =] theorem peterWeylOrthonormalBasis_apply
    (s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) :
    peterWeylOrthonormalBasis A s =
      CStarAlgebra.toFaithfulStateL2 (haarState A) haarState_mem_stateSpace
        (WeakDual.isFaithful_iff.mp isFaithful_haarState)
        ((Real.sqrt (irrepDim s.1) : ℂ) • irrepMatrix s.1 s.2.1 s.2.2) := by
  rw [peterWeylOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis, Module.Basis.map_apply,
    peterWeylBasis_apply]

private lemma repr_peterWeylBasis (a : A)
    (s : Σ α : Irreducible A, Fin (irrepDim α) × Fin (irrepDim α)) :
    (peterWeylBasis A).repr a s =
      (Real.sqrt (irrepDim s.1) : ℂ) * haarState A (star (irrepMatrix s.1 s.2.1 s.2.2) * a) := by
  have hpair := congrArg (fun x ↦ haarState A (star (peterWeylVec s) * x))
    ((peterWeylBasis A).sum_repr a)
  have hlhs : haarState A (star (peterWeylVec s) *
        ∑ t, (peterWeylBasis A).repr a t • peterWeylBasis A t) =
      (peterWeylBasis A).repr a s := by
    rw [Finset.mul_sum, map_sum]
    simp only [peterWeylBasis_eq_peterWeylVec, mul_smul_comm, map_smul, smul_eq_mul,
      haarState_star_peterWeylVec_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte]
  rw [← hlhs, hpair, peterWeylVec, star_smul, smul_mul_assoc, map_smul, smul_eq_mul,
    Complex.star_def, Complex.conj_ofReal]

/-- **Peter--Weyl expansion** of any element $a \in A$ in irreducible unitary matrix
coefficients:
$a = \sum_{\alpha \in \mathrm{Irr}(A)} \sum_{i, j} d_\alpha \pi((u^\alpha_{i,j})^* a)
u^\alpha_{i,j}$. -/
theorem eq_sum_irrepMatrix (a : A) :
    a = ∑ α : Irreducible A, ∑ i : Fin (irrepDim α), ∑ j : Fin (irrepDim α),
      ((irrepDim α : ℂ) * haarState A (star (irrepMatrix α i j) * a)) • irrepMatrix α i j := by
  conv_lhs => rw [← (peterWeylBasis A).sum_repr a]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [repr_peterWeylBasis, peterWeylBasis_apply, smul_smul, mul_right_comm, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (Nat.cast_nonneg (irrepDim α)), Complex.ofReal_natCast]

/-- **Peter--Weyl Parseval inner-product formula** on $L^2(A, \pi)$. -/
theorem haarState_star_mul_eq_sum_irrepMatrix (a b : A) :
    haarState A (star a * b) =
      ∑ α : Irreducible A, (irrepDim α : ℂ) *
        ∑ i : Fin (irrepDim α), ∑ j : Fin (irrepDim α),
          star (haarState A (star (irrepMatrix α i j) * a)) *
            haarState A (star (irrepMatrix α i j) * b) := by
  conv_lhs => rw [eq_sum_irrepMatrix b]
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hstar_a : haarState A (star a * irrepMatrix α i j) =
      star (haarState A (star (irrepMatrix α i j) * a)) := by
    rw [← isPositive_haarState.map_star, star_mul, star_star]
  rw [mul_smul_comm, map_smul, smul_eq_mul, hstar_a]; ring
end SchurOrthogonality

/-! ### 4. Irreducible Characters and the Central Character Subspace -/

section Characters
variable {A : Type u} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The **character** $\chi_\alpha \coloneqq \sum_{i=1}^{d_\alpha} u^\alpha_{i,i} \in A$ of an
irreducible comodule class $\alpha \in \mathrm{Irr}(A)$. -/
@[expose] def irrepChar (α : Irreducible A) : A := ∑ i : Fin (irrepDim α), irrepMatrix α i i

/-- Definitional unfolding of `CStarHopfAlgebra.irrepChar`. -/
theorem irrepChar_def (α : Irreducible A) :
    irrepChar α = ∑ i : Fin (irrepDim α), irrepMatrix α i i := rfl

/-- The character of `trivialIrreducible A` equals $1_A$. -/
@[simp, grind =] theorem irrepChar_trivialIrreducible : irrepChar (trivialIrreducible A) = 1 := by
  rw [irrepChar_def]
  exact (Finset.sum_congr rfl fun i _ ↦ irrepMatrix_trivialIrreducible i i).trans
    (by simp [irrepDim_trivialIrreducible])

/-- Counit evaluation $\varepsilon(\chi_\alpha) = d_\alpha$ of an irreducible character. -/
@[simp, grind =] theorem counit_irrepChar (α : Irreducible A) :
    Coalgebra.counit (R := ℂ) (irrepChar α) = irrepDim α := by
  rw [irrepChar_def, map_sum]; simp [counit_irrepMatrix]

/-- Antipode action $S(\chi_\alpha) = \chi_\alpha^*$ on an irreducible character. -/
@[simp, grind =] theorem antipode_irrepChar (α : Irreducible A) :
    HopfAlgebra.antipode ℂ (irrepChar α) = star (irrepChar α) := by
  rw [irrepChar_def, map_sum, star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ antipode_irrepMatrix α i i

/-- Cocentral coproduct expansion $\Delta(\chi_\alpha) = \sum_{i,j} u^\alpha_{i,j} \otimes
u^\alpha_{j,i}$ of `irrepChar α`. -/
theorem comul_irrepChar (α : Irreducible A) :
    Coalgebra.comul (R := ℂ) (irrepChar α) =
      ∑ i : Fin (irrepDim α), ∑ j : Fin (irrepDim α),
        irrepMatrix α i j ⊗ₜ[ℂ] irrepMatrix α j i :=
  (map_sum _ _ _).trans (Finset.sum_congr rfl fun i _ ↦ comul_irrepMatrix α i i)

/-- Every irreducible character $\chi_\alpha$ belongs to its coefficient subspace $\alpha$. -/
theorem irrepChar_mem (α : Irreducible A) : irrepChar α ∈ α.val :=
  Submodule.sum_mem _ fun i _ ↦ irrepMatrix_mem α i i

/-- **Orthonormality of irreducible characters**:
$\pi(\chi_\alpha^* \chi_\beta) = \delta_{\alpha,\beta}$. -/
@[simp, grind =]
theorem haarState_star_irrepChar_mul_irrepChar (α β : Irreducible A) :
    haarState A (star (irrepChar α) * irrepChar β) = if α = β then 1 else 0 := by
  rw [irrepChar_def, irrepChar_def, star_sum, Finset.sum_mul, map_sum]
  by_cases h : α = β
  · subst h
    simp only [↓reduceIte]
    have hrow : ∀ i : Fin (irrepDim α),
        haarState A (∑ r : Fin (irrepDim α), star (irrepMatrix α i i) * irrepMatrix α r r) =
          (irrepDim α : ℂ)⁻¹ := fun i ↦ by
      rw [map_sum]
      refine (Finset.sum_congr rfl (g := fun r ↦ if i = r then (irrepDim α : ℂ)⁻¹ else 0)
        fun r _ ↦ ?_).trans (by simp)
      rw [haarState_star_irrepMatrix_mul_self]
      by_cases hir : i = r <;> simp [hir]
    simp_rw [Finset.mul_sum, hrow]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (irrepDim_ne_zero α))]
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    exact Finset.sum_eq_zero fun r _ ↦ haarState_star_irrepMatrix_mul_of_ne h i i r r

/-- Haar integral $\pi(\chi_\alpha) = \delta_{\alpha, \mathbf{1}}$ of an irreducible character. -/
@[simp, grind =] theorem haarState_irrepChar (α : Irreducible A) :
    haarState A (irrepChar α) = if α = trivialIrreducible A then 1 else 0 := by
  have h1 : irrepChar α = star (irrepChar (trivialIrreducible A)) * irrepChar α := by
    rw [irrepChar_trivialIrreducible, star_one, one_mul]
  rw [h1, haarState_star_irrepChar_mul_irrepChar]
  by_cases h : α = trivialIrreducible A <;> simp [h, eq_comm]

/-- Linear independence of the family of irreducible characters
`irrepChar : Irreducible A → A`. -/
theorem linearIndependent_irrepChar : LinearIndependent ℂ (irrepChar (A := A)) := by
  rw [linearIndependent_iff']
  intro S g hg α hα
  have hpair := congrArg (fun x ↦ haarState A (star (irrepChar α) * x)) hg
  rw [mul_zero, map_zero, Finset.mul_sum, map_sum] at hpair
  simpa only [mul_smul_comm, map_smul, smul_eq_mul, haarState_star_irrepChar_mul_irrepChar,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, hα, ↓reduceIte] using hpair

variable (A) in
/-- The **central character subspace** $A_0 \coloneqq \mathrm{span}_{\mathbb{C}}\{\chi_\alpha :
\alpha \in \mathrm{Irr}(A)\} \le A$ spanned by all irreducible characters. -/
@[expose] def centralAlgebra : Submodule ℂ A :=
  Submodule.span ℂ (Set.range (irrepChar (A := A)))

variable (A) in
/-- Definitional unfolding of `CStarHopfAlgebra.centralAlgebra`. -/
theorem centralAlgebra_def :
    centralAlgebra A = Submodule.span ℂ (Set.range (irrepChar (A := A))) := rfl

/-- Every irreducible character belongs to `centralAlgebra A`. -/
theorem irrepChar_mem_centralAlgebra (α : Irreducible A) : irrepChar α ∈ centralAlgebra A :=
  Submodule.subset_span ⟨α, rfl⟩

/-- The algebra unit $1_A$ belongs to `centralAlgebra A`. -/
theorem one_mem_centralAlgebra : (1 : A) ∈ centralAlgebra A :=
  irrepChar_trivialIrreducible (A := A) ▸ irrepChar_mem_centralAlgebra (trivialIrreducible A)

variable (A) in
/-- Canonical $\mathbb{C}$-basis of `centralAlgebra A` indexed by `Irreducible A`, mapping
$\alpha \mapsto \chi_\alpha$. -/
@[expose] def irrepCharBasis : Module.Basis (Irreducible A) ℂ (centralAlgebra A) :=
  Module.Basis.span (linearIndependent_irrepChar (A := A))

variable (A) in
/-- Definitional unfolding of `CStarHopfAlgebra.irrepCharBasis`. -/
theorem irrepCharBasis_def :
    irrepCharBasis A = Module.Basis.span (linearIndependent_irrepChar (A := A)) := rfl

@[simp, grind =] theorem coe_irrepCharBasis_apply (α : Irreducible A) :
    ((irrepCharBasis A α : centralAlgebra A) : A) = irrepChar α :=
  Module.Basis.coe_span_apply (linearIndependent_irrepChar (A := A)) α

/-- The dimension of `centralAlgebra A` equals $|\mathrm{Irr}(A)|$. -/
theorem finrank_centralAlgebra :
    Module.finrank ℂ (centralAlgebra A) = Fintype.card (Irreducible A) :=
  Module.finrank_eq_card_basis (irrepCharBasis A)
end Characters
end CStarHopfAlgebra

/-! ### 5. Quantum Fourier Transform, Plancherel Formula, and Random-Walk $L^2$-Identities -/

namespace WeakDual
section FourierPlancherel
variable {A : Type u} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The **quantum Fourier transform**
$\widehat{\varphi}(\alpha) \in \mathrm{M}_{d_\alpha}(\mathbb{C})$ of a linear functional
$\varphi \in \mathrm{WeakDual}\ \mathbb{C}\ A$ at $\alpha \in \mathrm{Irr}(A)$, with entries
$(\widehat{\varphi}(\alpha))_{i,j} \coloneqq \varphi((u^\alpha_{i,j})^*)$. -/
@[expose] def fourierTransform (φ : WeakDual ℂ A) (α : CStarHopfAlgebra.Irreducible A) :
    Matrix (Fin (CStarHopfAlgebra.irrepDim α)) (Fin (CStarHopfAlgebra.irrepDim α)) ℂ :=
  Matrix.of fun i j ↦ φ (star (CStarHopfAlgebra.irrepMatrix α i j))

/-- Definitional unfolding of `WeakDual.fourierTransform`. -/
theorem fourierTransform_def (φ : WeakDual ℂ A) (α : CStarHopfAlgebra.Irreducible A) :
    φ.fourierTransform α =
      Matrix.of fun i j ↦ φ (star (CStarHopfAlgebra.irrepMatrix α i j)) := rfl

@[simp, grind =] theorem fourierTransform_apply (φ : WeakDual ℂ A)
    (α : CStarHopfAlgebra.Irreducible A) (i j : Fin (CStarHopfAlgebra.irrepDim α)) :
    φ.fourierTransform α i j = φ (star (CStarHopfAlgebra.irrepMatrix α i j)) := rfl

@[simp, grind =] theorem fourierTransform_zero (α : CStarHopfAlgebra.Irreducible A) :
    (0 : WeakDual ℂ A).fourierTransform α = 0 := by ext i j; rfl

/-- Additivity of `WeakDual.fourierTransform`. -/
theorem fourierTransform_add (φ ψ : WeakDual ℂ A) (α : CStarHopfAlgebra.Irreducible A) :
    (φ + ψ).fourierTransform α = φ.fourierTransform α + ψ.fourierTransform α := by ext i j; rfl

/-- Subtraction compatibility of `WeakDual.fourierTransform`. -/
theorem fourierTransform_sub (φ ψ : WeakDual ℂ A) (α : CStarHopfAlgebra.Irreducible A) :
    (φ - ψ).fourierTransform α = φ.fourierTransform α - ψ.fourierTransform α := by ext i j; rfl

/-- Scalar homogeneity of `WeakDual.fourierTransform`. -/
theorem fourierTransform_smul (c : ℂ) (φ : WeakDual ℂ A) (α : CStarHopfAlgebra.Irreducible A) :
    (c • φ).fourierTransform α = c • φ.fourierTransform α := by ext i j; rfl

/-- Expressing the Fourier entries via the Riesz density:
$(\widehat{\varphi}(\alpha))_{i,j} = \pi((u^\alpha_{i,j})^* f_\varphi)$. -/
theorem fourierTransform_apply_eq_haarState_rieszDensity (φ : WeakDual ℂ A)
    (α : CStarHopfAlgebra.Irreducible A) (i j : Fin (CStarHopfAlgebra.irrepDim α)) :
    φ.fourierTransform α i j =
      CStarHopfAlgebra.haarState A
        (star (CStarHopfAlgebra.irrepMatrix α i j) * φ.rieszDensity) :=
  (CStarHopfAlgebra.haarState_mul_rieszDensity φ (star (CStarHopfAlgebra.irrepMatrix α i j))).symm

/-- For any Hermitian functional $\varphi$, pulling back along the antipode conjugates-transposes
the Fourier transform: $\widehat{\varphi \circ S}(\alpha) = \widehat{\varphi}(\alpha)^*$. -/
theorem fourierTransform_antipodePullback_of_map_star {φ : WeakDual ℂ A}
    (hφ : ∀ a : A, φ (star a) = star (φ a)) (α : CStarHopfAlgebra.Irreducible A) :
    φ.antipodePullback.fourierTransform α = (φ.fourierTransform α)ᴴ := by
  ext i j
  rw [fourierTransform_apply, antipodePullback_apply, CStarHopfAlgebra.antipode_star,
    CStarHopfAlgebra.antipode_irrepMatrix, star_star, Matrix.conjTranspose_apply,
    fourierTransform_apply, hφ, star_star]

/-- The quantum Fourier transform of the counit state $\varepsilon$ is the identity matrix at
every irreducible $\alpha \in \mathrm{Irr}(A)$. -/
theorem fourierTransform_counitState (α : CStarHopfAlgebra.Irreducible A) :
    (CStarHopfAlgebra.counitState A).fourierTransform α = 1 := by
  ext i j
  rw [fourierTransform_apply, CStarHopfAlgebra.counitState_apply,
    TauCeti.StarCoalgebra.counit_star, CStarHopfAlgebra.counit_irrepMatrix, Matrix.one_apply]
  by_cases hij : i = j <;> simp [hij]

/-- The quantum Fourier transform of the Haar state $\pi$ equals $I_1$ at
`trivialIrreducible A` and $0$ at every non-trivial $\alpha \in \mathrm{Irr}(A)$. -/
theorem fourierTransform_haarState (α : CStarHopfAlgebra.Irreducible A) :
    (CStarHopfAlgebra.haarState A).fourierTransform α =
      if α = CStarHopfAlgebra.trivialIrreducible A then 1 else 0 := by
  ext i j
  rw [fourierTransform_apply, CStarHopfAlgebra.haarState_star_irrepMatrix]
  by_cases h : α = CStarHopfAlgebra.trivialIrreducible A
  · subst h; simp [Subsingleton.elim i j, Matrix.one_apply]
  · simp [h]

/-- At the trivial irreducible representation,
$\widehat{\varphi}(\mathbf{1}) = \varphi(1_A) I_1$. -/
theorem fourierTransform_trivialIrreducible (φ : WeakDual ℂ A) :
    φ.fourierTransform (CStarHopfAlgebra.trivialIrreducible A) = φ 1 • 1 := by
  ext i j
  rw [fourierTransform_apply, CStarHopfAlgebra.irrepMatrix_trivialIrreducible, star_one,
    Subsingleton.elim i j]
  simp

/-- **Convolution-to-product theorem**: the quantum Fourier transform converts functional
convolution into matrix multiplication,
$\widehat{\mu \star \nu}(\alpha) = \widehat{\mu}(\alpha)\widehat{\nu}(\alpha)$. -/
theorem fourierTransform_conv (μ ν : WeakDual ℂ A) (α : CStarHopfAlgebra.Irreducible A) :
    (μ.conv ν).fourierTransform α = μ.fourierTransform α * ν.fourierTransform α := by
  ext i j
  have hcomul : Coalgebra.comul (R := ℂ) (star (CStarHopfAlgebra.irrepMatrix α i j)) =
      ∑ r : Fin (CStarHopfAlgebra.irrepDim α),
        star (CStarHopfAlgebra.irrepMatrix α i r) ⊗ₜ[ℂ]
          star (CStarHopfAlgebra.irrepMatrix α r j) := by
    rw [TauCeti.StarCoalgebra.comul_star, CStarHopfAlgebra.comul_irrepMatrix, star_sum]
    exact Finset.sum_congr rfl fun r _ ↦ TensorProduct.star_tmul _ _
  let rep : Coalgebra.Repr ℂ (star (CStarHopfAlgebra.irrepMatrix α i j))
      (Fin (CStarHopfAlgebra.irrepDim α)) :=
    ⟨Finset.univ, fun r ↦ star (CStarHopfAlgebra.irrepMatrix α i r),
      fun r ↦ star (CStarHopfAlgebra.irrepMatrix α r j), hcomul.symm⟩
  rw [fourierTransform_apply, conv_apply_repr μ ν rep, Matrix.mul_apply]; rfl

/-- Iterated convolution powers transform into matrix powers:
$\widehat{\nu^{\star k}}(\alpha) = \widehat{\nu}(\alpha)^k$. -/
@[simp, grind =] theorem fourierTransform_convPow (ν : WeakDual ℂ A) (k : ℕ)
    (α : CStarHopfAlgebra.Irreducible A) :
    (ν.convPow k).fourierTransform α = (ν.fourierTransform α) ^ k := by
  induction k with
  | zero => rw [convPow_zero, fourierTransform_counitState, pow_zero]
  | succ k ih => rw [convPow_succ, fourierTransform_conv, ih, pow_succ']

/-- **Fourier inversion for Riesz densities**:
$f_\varphi = \sum_{\alpha \in \mathrm{Irr}(A)} \sum_{i,j}
d_\alpha (\widehat{\varphi}(\alpha))_{i,j} u^\alpha_{i,j}$. -/
theorem rieszDensity_eq_sum_fourierTransform (φ : WeakDual ℂ A) :
    φ.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A,
        ∑ i : Fin (CStarHopfAlgebra.irrepDim α), ∑ j : Fin (CStarHopfAlgebra.irrepDim α),
          ((CStarHopfAlgebra.irrepDim α : ℂ) * φ.fourierTransform α i j) •
            CStarHopfAlgebra.irrepMatrix α i j := by
  conv_lhs => rw [CStarHopfAlgebra.eq_sum_irrepMatrix φ.rieszDensity]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  rw [CStarHopfAlgebra.haarState_mul_rieszDensity, fourierTransform_apply]

/-- **Injectivity of the quantum Fourier transform**: a functional $\varphi \in
\mathrm{WeakDual}\ \mathbb{C}\ A$ is uniquely determined by its Fourier matrices
$(\widehat{\varphi}(\alpha))_{\alpha \in \mathrm{Irr}(A)}$. -/
theorem fourierTransform_injective :
    Function.Injective (fun φ : WeakDual ℂ A ↦ φ.fourierTransform) := by
  intro φ ψ h
  apply rieszDensity_injective
  rw [rieszDensity_eq_sum_fourierTransform φ, rieszDensity_eq_sum_fourierTransform ψ]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun i _ ↦
    Finset.sum_congr rfl fun j _ ↦ ?_
  have hα : φ.fourierTransform α = ψ.fourierTransform α := congrFun h α
  rw [hα]

/-- **Polarized quantum Plancherel formula** (complex form):
$\pi(f_\varphi^* f_\psi) = \sum_{\alpha \in \mathrm{Irr}(A)} d_\alpha
\mathrm{Tr}(\widehat{\varphi}(\alpha)^* \widehat{\psi}(\alpha))$. -/
theorem haarState_star_rieszDensity_mul_rieszDensity (φ ψ : WeakDual ℂ A) :
    CStarHopfAlgebra.haarState A (star φ.rieszDensity * ψ.rieszDensity) =
      ∑ α : CStarHopfAlgebra.Irreducible A,
        (CStarHopfAlgebra.irrepDim α : ℂ) *
          Matrix.trace ((φ.fourierTransform α)ᴴ * ψ.fourierTransform α) := by
  rw [CStarHopfAlgebra.haarState_star_mul_eq_sum_irrepMatrix]
  refine Finset.sum_congr rfl fun α _ ↦ congrArg ((CStarHopfAlgebra.irrepDim α : ℂ) * ·) ?_
  calc
    ∑ i : Fin (CStarHopfAlgebra.irrepDim α), ∑ j : Fin (CStarHopfAlgebra.irrepDim α),
        star (CStarHopfAlgebra.haarState A
          (star (CStarHopfAlgebra.irrepMatrix α i j) * φ.rieszDensity)) *
          CStarHopfAlgebra.haarState A
            (star (CStarHopfAlgebra.irrepMatrix α i j) * ψ.rieszDensity)
      = ∑ j : Fin (CStarHopfAlgebra.irrepDim α), ∑ i : Fin (CStarHopfAlgebra.irrepDim α),
          star (φ.fourierTransform α i j) * ψ.fourierTransform α i j := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by
          rw [CStarHopfAlgebra.haarState_mul_rieszDensity,
            CStarHopfAlgebra.haarState_mul_rieszDensity, fourierTransform_apply,
            fourierTransform_apply]
    _ = Matrix.trace ((φ.fourierTransform α)ᴴ * ψ.fourierTransform α) := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]

/-- **Quantum Plancherel formula** (complex form):
$\pi(f_\varphi^* f_\varphi) = \sum_{\alpha \in \mathrm{Irr}(A)} d_\alpha
\mathrm{Tr}(\widehat{\varphi}(\alpha)^* \widehat{\varphi}(\alpha))$. -/
theorem haarState_star_rieszDensity_mul_self (φ : WeakDual ℂ A) :
    CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity) =
      ∑ α : CStarHopfAlgebra.Irreducible A,
        (CStarHopfAlgebra.irrepDim α : ℂ) *
          Matrix.trace ((φ.fourierTransform α)ᴴ * φ.fourierTransform α) :=
  haarState_star_rieszDensity_mul_rieszDensity φ φ

/-- **Quantum Plancherel formula**:
$\mathrm{Re}\,\pi(f_\varphi^* f_\varphi) = \sum_{\alpha \in \mathrm{Irr}(A)} d_\alpha\,
\mathrm{Re}\,\mathrm{Tr}(\widehat{\varphi}(\alpha)^* \widehat{\varphi}(\alpha))$. -/
theorem plancherel_rieszDensity (φ : WeakDual ℂ A) :
    (CStarHopfAlgebra.haarState A (star φ.rieszDensity * φ.rieszDensity)).re =
      ∑ α : CStarHopfAlgebra.Irreducible A,
        (CStarHopfAlgebra.irrepDim α : ℝ) *
          (Matrix.trace ((φ.fourierTransform α)ᴴ * φ.fourierTransform α)).re := by
  rw [haarState_star_rieszDensity_mul_self, Complex.re_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul]

/-- **Diaconis--Shahshahani $L^2(\pi)$-identity for quantum random walks**: for any state
$\nu \in S(A)$ and step count $k \in \mathbb{N}$,
$\mathrm{Re}\,\pi((f_{\nu^{\star k}} - 1_A)^*(f_{\nu^{\star k}} - 1_A)) =
\sum_{\alpha \neq \mathbf{1}} d_\alpha\,\mathrm{Re}\,\mathrm{Tr}((\widehat{\nu}(\alpha)^*)^k
\widehat{\nu}(\alpha)^k)$. -/
theorem re_haarState_star_rieszDensity_convPow_sub_one {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (k : ℕ) :
    (CStarHopfAlgebra.haarState A
      (star ((ν.convPow k).rieszDensity - 1) * ((ν.convPow k).rieszDensity - 1))).re =
      ∑ α ∈ Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A),
        (CStarHopfAlgebra.irrepDim α : ℝ) *
          (Matrix.trace (((ν.fourierTransform α)ᴴ) ^ k * (ν.fourierTransform α) ^ k)).re := by
  let φ := ν.convPow k - CStarHopfAlgebra.haarState A
  have hdens : φ.rieszDensity = (ν.convPow k).rieszDensity - 1 := by
    rw [rieszDensity_sub, rieszDensity_haarState]
  rw [← hdens, plancherel_rieszDensity φ,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (CStarHopfAlgebra.trivialIrreducible A))]
  have htriv0 : φ.fourierTransform (CStarHopfAlgebra.trivialIrreducible A) = 0 := by
    have h1 : φ 1 = 0 := by
      change (ν.convPow k) 1 - CStarHopfAlgebra.haarState A 1 = 0
      rw [TauCeti.map_one_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k),
        CStarHopfAlgebra.haarState_one, sub_self]
    rw [fourierTransform_trivialIrreducible, h1, zero_smul]
  rw [htriv0, Matrix.conjTranspose_zero, Matrix.zero_mul, Matrix.trace_zero, Complex.zero_re,
    mul_zero, zero_add]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hne : α ≠ CStarHopfAlgebra.trivialIrreducible A := Finset.ne_of_mem_erase hα
  have hφα : φ.fourierTransform α = (ν.fourierTransform α) ^ k := by
    rw [fourierTransform_sub, fourierTransform_convPow, fourierTransform_haarState]; simp [hne]
  have hconj : ((ν.fourierTransform α) ^ k)ᴴ = ((ν.fourierTransform α)ᴴ) ^ k := by
    rw [← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose, star_pow]
  rw [hφα, hconj]

/-- **Quantum Diaconis--Shahshahani upper bound lemma**: for any state $\nu \in S(A)$ and
$k \in \mathbb{N}$,
$\|\nu^{\star k} - \pi\|_{\mathrm{TV}}^2 \le \frac{1}{4} \sum_{\alpha \neq \mathbf{1}}
d_\alpha\,\mathrm{Re}\,\mathrm{Tr}((\widehat{\nu}(\alpha)^*)^k \widehat{\nu}(\alpha)^k)$. -/
theorem tvNorm_convPow_sub_haarState_sq_le {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (k : ℕ) :
    (ν.convPow k - CStarHopfAlgebra.haarState A).tvNorm ^ 2 ≤
      (1 / 4 : ℝ) * ∑ α ∈ Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A),
        (CStarHopfAlgebra.irrepDim α : ℝ) *
          (Matrix.trace (((ν.fourierTransform α)ᴴ) ^ k * (ν.fourierTransform α) ^ k)).re := by
  let f : A := (ν.convPow k).rieszDensity - 1
  have htv := tvNorm_sub_of_mem_stateSpace (ν.convPow_mem_stateSpace hν k)
    CStarHopfAlgebra.haarState_mem_stateSpace
  rw [rieszDensity_haarState] at htv
  have hcs := CStarHopfAlgebra.isPositive_haarState.norm_map_star_mul_sq_le 1
    (CStarHopfAlgebra.absElem f)
  rw [star_one, one_mul, mul_one, CStarHopfAlgebra.haarState_one, Complex.one_re, one_mul,
    CStarHopfAlgebra.haarState_absElem, Complex.norm_real,
    Real.norm_of_nonneg (CStarHopfAlgebra.l1Norm_nonneg f), CStarHopfAlgebra.star_absElem,
    CStarHopfAlgebra.absElem_mul_self] at hcs
  rw [htv, show (ν.convPow k).rieszDensity - 1 = f from rfl,
    ← re_haarState_star_rieszDensity_convPow_sub_one hν k]
  nlinarith

/-- **Central character Fourier scalarity**: if $f_\varphi = \sum_{\alpha \in \mathrm{Irr}(A)}
c_\alpha \chi_\alpha$, then $\widehat{\varphi}(\alpha) = d_\alpha^{-1} c_\alpha I_{d_\alpha}$
for every $\alpha \in \mathrm{Irr}(A)$. -/
theorem fourierTransform_of_rieszDensity_eq_sum_irrepChar {φ : WeakDual ℂ A}
    {c : CStarHopfAlgebra.Irreducible A → ℂ}
    (hφ : φ.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, c α • CStarHopfAlgebra.irrepChar α)
    (α : CStarHopfAlgebra.Irreducible A) :
    φ.fourierTransform α = ((CStarHopfAlgebra.irrepDim α : ℂ)⁻¹ * c α) • 1 := by
  ext i j
  rw [fourierTransform_apply_eq_haarState_rieszDensity, hφ, Finset.mul_sum, map_sum,
    Finset.sum_eq_single α]
  · rw [mul_smul_comm, map_smul, smul_eq_mul, CStarHopfAlgebra.irrepChar_def, Finset.mul_sum,
      map_sum]
    have hdiag : ∑ r : Fin (CStarHopfAlgebra.irrepDim α),
          CStarHopfAlgebra.haarState A
            (star (CStarHopfAlgebra.irrepMatrix α i j) * CStarHopfAlgebra.irrepMatrix α r r) =
        if i = j then (CStarHopfAlgebra.irrepDim α : ℂ)⁻¹ else 0 := by
      by_cases hij : i = j
      · subst hij
        refine (Finset.sum_congr rfl
          (g := fun r ↦ if i = r then (CStarHopfAlgebra.irrepDim α : ℂ)⁻¹ else 0)
          fun r _ ↦ ?_).trans (by simp)
        rw [CStarHopfAlgebra.haarState_star_irrepMatrix_mul_self]
        by_cases hir : i = r <;> simp [hir]
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [CStarHopfAlgebra.haarState_star_irrepMatrix_mul_self]
        have hnot : ¬(i = r ∧ j = r) := by rintro ⟨rfl, rfl⟩; exact hij rfl
        simp [hnot]
    rw [hdiag, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases hij : i = j <;> simp [hij, mul_comm]
  · intro β _ hβα
    rw [mul_smul_comm, map_smul, smul_eq_mul, CStarHopfAlgebra.irrepChar_def, Finset.mul_sum,
      map_sum, Finset.sum_eq_zero fun r _ ↦
        CStarHopfAlgebra.haarState_star_irrepMatrix_mul_of_ne hβα.symm i j r r, mul_zero]
  · exact fun hα ↦ False.elim (hα (Finset.mem_univ α))

/-- For any state $\nu \in S(A)$ whose Riesz density expands in irreducible characters as
$f_\nu = \sum_\alpha c_\alpha \chi_\alpha$, the trivial-character coefficient satisfies
$c_{\mathbf{1}} = 1$. -/
theorem coeff_trivialIrreducible_eq_one_of_mem_stateSpace {ν : WeakDual ℂ A}
    {c : CStarHopfAlgebra.Irreducible A → ℂ} (hν : ν ∈ TauCeti.stateSpace A)
    (hc : ν.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, c α • CStarHopfAlgebra.irrepChar α) :
    c (CStarHopfAlgebra.trivialIrreducible A) = 1 := by
  have h1 : CStarHopfAlgebra.haarState A ν.rieszDensity = 1 := by
    rw [CStarHopfAlgebra.haarState_rieszDensity, TauCeti.map_one_of_mem_stateSpace hν]
  rw [hc, map_sum] at h1
  simpa only [map_smul, CStarHopfAlgebra.haarState_irrepChar, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] using h1

/-- **Central-character Diaconis--Shahshahani $L^2(\pi)$-formula**: for any state $\nu \in S(A)$
with central-character Riesz density $f_\nu = \sum_{\alpha \in \mathrm{Irr}(A)} c_\alpha
\chi_\alpha$ and any $k \in \mathbb{N}$,
$\mathrm{Re}\,\pi((f_{\nu^{\star k}} - 1_A)^*(f_{\nu^{\star k}} - 1_A)) =
\sum_{\alpha \neq \mathbf{1}} d_\alpha^2 (\|c_\alpha\| / d_\alpha)^{2k}$. -/
theorem re_haarState_star_rieszDensity_convPow_sub_one_of_central {ν : WeakDual ℂ A}
    {c : CStarHopfAlgebra.Irreducible A → ℂ} (hν : ν ∈ TauCeti.stateSpace A)
    (hc : ν.rieszDensity =
      ∑ α : CStarHopfAlgebra.Irreducible A, c α • CStarHopfAlgebra.irrepChar α)
    (k : ℕ) :
    (CStarHopfAlgebra.haarState A
      (star ((ν.convPow k).rieszDensity - 1) * ((ν.convPow k).rieszDensity - 1))).re =
      ∑ α ∈ Finset.univ.erase (CStarHopfAlgebra.trivialIrreducible A),
        (CStarHopfAlgebra.irrepDim α : ℝ) ^ 2 *
          (‖c α‖ / (CStarHopfAlgebra.irrepDim α : ℝ)) ^ (2 * k) := by
  rw [re_haarState_star_rieszDensity_convPow_sub_one hν k]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  let z : ℂ := (CStarHopfAlgebra.irrepDim α : ℂ)⁻¹ * c α
  have hft : ν.fourierTransform α = z • (1 : Matrix (Fin (CStarHopfAlgebra.irrepDim α))
      (Fin (CStarHopfAlgebra.irrepDim α)) ℂ) :=
    fourierTransform_of_rieszDensity_eq_sum_irrepChar hc α
  have hmat : ((ν.fourierTransform α)ᴴ) ^ k * (ν.fourierTransform α) ^ k =
      ((‖z‖ ^ (2 * k) : ℝ) : ℂ) • (1 : Matrix (Fin (CStarHopfAlgebra.irrepDim α))
        (Fin (CStarHopfAlgebra.irrepDim α)) ℂ) := by
    rw [hft, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, smul_pow, one_pow, smul_pow,
      one_pow, smul_mul_smul_comm, mul_one, ← mul_pow, Complex.star_def, Complex.conj_mul',
      ← pow_mul, ← Complex.ofReal_pow]
  have hnorm_z : ‖z‖ = ‖c α‖ / (CStarHopfAlgebra.irrepDim α : ℝ) := by
    dsimp only [z]; rw [norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm]
  rw [hmat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, hnorm_z]
  ring
end FourierPlancherel
end WeakDual

/-! ### 6. Concrete Witnesses on $\mathbb{C}$ -/

namespace CStarHopfAlgebra

/-- On the $1$-dimensional $C^*$-Hopf algebra $\mathbb{C}$, `trivialIrreducible ℂ` is the unique
irreducible representation. -/
instance instUniqueIrreducibleComplex : Unique (Irreducible ℂ) where
  default := trivialIrreducible ℂ
  uniq α := by
    by_contra hne
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ
      ({α, trivialIrreducible ℂ} : Finset (Irreducible ℂ)))
      (f := fun β : Irreducible ℂ ↦ irrepDim β ^ 2) (fun _ _ _ ↦ Nat.zero_le _)
    rw [Finset.sum_pair hne, irrepDim_trivialIrreducible, sum_irrepDim_sq,
      Module.finrank_self] at hle
    have hpos : 1 ≤ irrepDim α ^ 2 := by nlinarith [one_le_irrepDim α]
    omega

/-- On $\mathbb{C}$, the central character subspace equals $\top$. -/
@[simp, grind =] theorem centralAlgebra_complex : centralAlgebra ℂ = ⊤ := by
  rw [eq_top_iff]; intro z _
  have hz : z = z • irrepChar (trivialIrreducible ℂ) := by
    rw [irrepChar_trivialIrreducible, smul_eq_mul, mul_one]
  exact hz ▸ Submodule.smul_mem _ z (irrepChar_mem_centralAlgebra (trivialIrreducible ℂ))

end CStarHopfAlgebra

end
end
