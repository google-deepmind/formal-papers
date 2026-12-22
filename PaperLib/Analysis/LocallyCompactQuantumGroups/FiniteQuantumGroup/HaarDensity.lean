module

public import PaperLib.Analysis.CStarAlgebra.MarkovErgodic.SchwarzSpectrum
public import PaperLib.Analysis.LocallyCompactQuantumGroups.FiniteQuantumGroup.Basic

import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs
import TauCeti.Algebra.HopfAlgebra.Antipode
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Projection

/-!
# Riesz Densities, Van Daele Density Convolution, and Total-Variation Contraction

Following Van Daele, Woronowicz, Simeng Wang, and Freslon, this module develops the noncommutative
Riesz density calculus, Hilbert-space adjointness of Markov slice operators, Van Daele's modified
density convolution, and $L^1(\pi)$--total-variation contraction on finite-dimensional unital
complex $C^*$-Hopf algebras:

1. **Antipode $C^*$-order isometry and Schwarz property of Markov slices**: for any state
   $\nu \in S(A)$, `CStarHopfAlgebra.markovSlice` is a unital Schwarz map
   (`CStarHopfAlgebra.isSchwarzMap_markovSlice`), while on finite-dimensional $A$ the involutive
   $*$-anti-automorphism $S$ preserves the positive cone (`CStarHopfAlgebra.antipode_nonneg_iff`)
   and the $C^*$-norm (`CStarHopfAlgebra.norm_antipode`).
2. **Riesz densities relative to the Haar state**: `CStarHopfAlgebra.rieszDensityEquiv` and
   `WeakDual.rieszDensity` identify $\mathrm{WeakDual}\ \mathbb{C}\ A \simeq_{\mathbb{C}} A$ via
   $\varphi(a) = \pi(a f_\varphi) = \pi(f_\varphi a)$, matching Hermitian functionals with
   self-adjoint densities, positive functionals with $A_+$, states with unit-integral positive
   densities, and antipode pullbacks with $S(f_\varphi)$.
3. **$L^2(\pi)$-adjointness of Markov slices and Van Daele density convolution**: strong invariance
   and traciality yield $\pi(T_\mu(a) b) = \pi(a T_{\mu \circ S}(b))$
   (`CStarHopfAlgebra.haarState_markovSlice_mul`) and $(T_\nu)^\dagger = T_{\nu \circ S}$ on
   $L^2(A, \pi)$ (`CStarHopfAlgebra.haarState_star_markovSlice_mul`,
   `CStarHopfAlgebra.adjoint_markovSlice_faithfulStateL2`). Van Daele's density convolution
   `CStarHopfAlgebra.densityConv` satisfies $f_\nu \mathbin{\tilde{\star}} g = T_{\nu \circ S}(g)$
   and $f_{\mu \star \nu} = f_\mu \mathbin{\tilde{\star}} f_\nu$ (`WeakDual.rieszDensity_conv`).
4. **Noncommutative $L^1(\pi)$-norm and total-variation contraction**: `CStarHopfAlgebra.absElem`,
   `CStarHopfAlgebra.l1Norm`, `WeakDual.tvNorm`, and `WeakDual.projDist` satisfy
   $\|\varphi\|_{\mathrm{TV}} = \frac{1}{2}\|f_\varphi\|_1$ for Hermitian $\varphi$ and
   $d_{\mathrm{proj}}(\mu, \nu) = \|\mu - \nu\|_{\mathrm{TV}} = \frac{1}{2}\|f_\mu - f_\nu\|_1$
   for states $\mu, \nu \in S(A)$, together with Markov convolution contraction in total variation
   and $L^1(\pi)$ (`WeakDual.tvNorm_conv_sub_le`,
   `CStarHopfAlgebra.l1Norm_densityConv_le_of_isSelfAdjoint`).

## Main declarations

* `CStarHopfAlgebra.isSchwarzMap_markovSlice`, `CStarHopfAlgebra.antipode_nonneg`,
  `CStarHopfAlgebra.antipode_nonneg_iff`, `CStarHopfAlgebra.norm_antipode`.
* `CStarHopfAlgebra.densityFunctional`, `CStarHopfAlgebra.rieszDensityEquiv`,
  `WeakDual.rieszDensity`, `CStarHopfAlgebra.haarState_mul_rieszDensity`,
  `CStarHopfAlgebra.haarState_rieszDensity_mul`, `WeakDual.existsUnique_rieszDensity`,
  `WeakDual.rieszDensity_haarState`, `WeakDual.rieszDensity_counitState`,
  `WeakDual.forall_map_star_iff_isSelfAdjoint_rieszDensity`,
  `WeakDual.isPositive_iff_rieszDensity_nonneg`, `WeakDual.mem_stateSpace_iff_rieszDensity`,
  `WeakDual.rieszDensity_antipodePullback`.
* `CStarHopfAlgebra.haarState_markovSlice_mul`, `CStarHopfAlgebra.haarState_star_markovSlice_mul`,
  `CStarHopfAlgebra.adjoint_markovSlice_faithfulStateL2`, `CStarHopfAlgebra.densityConv`,
  `CStarHopfAlgebra.densityConv_rieszDensity_eq_markovSlice_antipodePullback`,
  `CStarHopfAlgebra.markovSlice_eq_densityConv_antipode_rieszDensity`,
  `WeakDual.rieszDensity_conv`, `CStarHopfAlgebra.densityConv_assoc`.
* `CStarHopfAlgebra.absElem`, `CStarHopfAlgebra.l1Norm`,
  `WeakDual.nonempty_image_norm_closedBall`, `WeakDual.bddAbove_image_norm_closedBall`,
  `WeakDual.tvNorm`, `WeakDual.tvNorm_eq_half_norm_toStrongDual`, `WeakDual.tvNorm_nonneg`,
  `WeakDual.tvNorm_sub_comm`, `WeakDual.tvNorm_smul`, `WeakDual.tvNorm_add_le`,
  `WeakDual.norm_apply_le_two_mul_tvNorm_of_norm_le_one`,
  `WeakDual.nonempty_image_sub_isStarProjection`, `WeakDual.bddAbove_image_sub_isStarProjection`,
  `WeakDual.projDist`, `WeakDual.projDist_nonneg`, `WeakDual.projDist_comm`,
  `WeakDual.norm_sub_apply_le_projDist`, `WeakDual.projDist_triangle`,
  `WeakDual.projDist_le_tvNorm_sub_of_apply_one_eq`,
  `WeakDual.tvNorm_eq_half_l1Norm_rieszDensity`,
  `WeakDual.projDist_eq_tvNorm_sub_of_mem_stateSpace`,
  `WeakDual.projDist_eq_half_l1Norm_rieszDensity_sub_of_mem_stateSpace`,
  `WeakDual.tvNorm_conv_sub_le`, `CStarHopfAlgebra.l1Norm_densityConv_le_of_isSelfAdjoint`.

## References

* J. P. McCarthy, *The Ergodic Theorem for Random Walks on Finite Quantum Groups*,
  arXiv:2004.01234 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Coalgebra HopfAlgebra Metric Set
open scoped CStarAlgebra ComplexOrder InnerProductSpace NNReal TensorProduct

/-! ### 1. Schwarz Property of Markov Slices and Antipode $C^*$-Order Isometry -/

namespace CStarHopfAlgebra
section MarkovSliceGeneral
variable {A : Type*} [CStarHopfAlgebra A]

/-- Every Hermitian functional $\nu$ yields a $*$-preserving Markov slice operator $T_\nu$. -/
theorem markovSlice_star_of_map_star {ν : WeakDual ℂ A}
    (hν : ∀ x : A, ν (star x) = star (ν x)) (a : A) :
    markovSlice ν (star a) = star (markovSlice ν a) := by
  let r := ℛ ℂ a
  rw [markovSlice_apply_repr ν r.star, markovSlice_apply_repr ν r, Coalgebra.Repr.star_index,
    star_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [Coalgebra.Repr.star_left, Coalgebra.Repr.star_right, hν, star_smul]

section StarOrdered
variable [PartialOrder A] [StarOrderedRing A]

/-- For every state $\nu \in S(A)$, the Markov slice `markovSlice ν` is a unital Schwarz map. -/
theorem isSchwarzMap_markovSlice {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A) :
    (markovSlice ν).IsSchwarzMap :=
  (markovSliceCP ν hν).isSchwarzMap_toLinearMap (markovSliceCP_one ν hν)
end StarOrdered
end MarkovSliceGeneral

section AntipodeCStar
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- On a finite-dimensional complex $C^*$-Hopf algebra, the antipode preserves positivity:
$0 \le a \implies 0 \le S(a)$. -/
theorem antipode_nonneg {a : A} (ha : 0 ≤ a) : 0 ≤ HopfAlgebra.antipode ℂ a := by
  obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  rw [HopfAlgebra.antipode_mul_antidistrib, antipode_star]
  simpa only [star_star] using star_mul_self_nonneg (star (HopfAlgebra.antipode ℂ b))

theorem antipode_nonneg_iff {a : A} : 0 ≤ HopfAlgebra.antipode ℂ a ↔ 0 ≤ a :=
  ⟨fun h ↦ antipode_antipode a ▸ antipode_nonneg h, antipode_nonneg⟩

/-- Monotonicity of the antipode with respect to the spectral order on $A$. -/
theorem antipode_mono {a b : A} (hab : a ≤ b) :
    HopfAlgebra.antipode ℂ a ≤ HopfAlgebra.antipode ℂ b := by
  rw [← sub_nonneg, ← map_sub]; exact antipode_nonneg (sub_nonneg.mpr hab)

theorem antipode_le_iff {a b : A} :
    HopfAlgebra.antipode ℂ a ≤ HopfAlgebra.antipode ℂ b ↔ a ≤ b :=
  ⟨fun h ↦ by simpa only [antipode_antipode] using antipode_mono h, antipode_mono⟩

theorem isSelfAdjoint_antipode_iff {a : A} :
    IsSelfAdjoint (HopfAlgebra.antipode ℂ a) ↔ IsSelfAdjoint a := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [IsSelfAdjoint, ← antipode_antipode a, ← antipode_star, h.star_eq, antipode_antipode]
  · rw [IsSelfAdjoint, ← antipode_star, h.star_eq]

theorem isStarProjection_antipode_iff {p : A} :
    IsStarProjection (HopfAlgebra.antipode ℂ p) ↔ IsStarProjection p := by
  refine ⟨fun hp ↦ ⟨?_, isSelfAdjoint_antipode_iff.mp hp.isSelfAdjoint⟩,
    fun hp ↦ ⟨?_, isSelfAdjoint_antipode_iff.mpr hp.isSelfAdjoint⟩⟩
  · rw [IsIdempotentElem, ← antipode_antipode (p * p), HopfAlgebra.antipode_mul_antidistrib,
      hp.isIdempotentElem.eq, antipode_antipode]
  · rw [IsIdempotentElem, ← HopfAlgebra.antipode_mul_antidistrib, hp.isIdempotentElem.eq]

/-- On a finite-dimensional complex $C^*$-Hopf algebra, the antipode is a $C^*$-norm isometry:
$\|S(a)\| = \|a\|$ for all $a \in A$. -/
theorem norm_antipode (a : A) : ‖HopfAlgebra.antipode ℂ a‖ = ‖a‖ := by
  have hle : ∀ x : A, ‖HopfAlgebra.antipode ℂ x‖ ≤ ‖x‖ := fun x ↦ by
    let y : A := x * star x
    have hy_nn : 0 ≤ y := by simpa only [y, star_star] using star_mul_self_nonneg (star x)
    have hy_le : y ≤ algebraMap ℝ A ‖y‖ := hy_nn.isSelfAdjoint.le_algebraMap_norm_self
    have halg : algebraMap ℝ A ‖y‖ = (‖y‖ : ℂ) • (1 : A) := by
      rw [Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul]
    have hSy_eq : HopfAlgebra.antipode ℂ y =
        star (HopfAlgebra.antipode ℂ x) * HopfAlgebra.antipode ℂ x := by
      dsimp only [y]; rw [HopfAlgebra.antipode_mul_antidistrib, antipode_star]
    have hSy_le : star (HopfAlgebra.antipode ℂ x) * HopfAlgebra.antipode ℂ x ≤
        algebraMap ℝ A ‖y‖ := by
      simpa only [hSy_eq, halg, map_smul, HopfAlgebra.antipode_one] using antipode_mono hy_le
    have hnorm_sq : ‖star (HopfAlgebra.antipode ℂ x) * HopfAlgebra.antipode ℂ x‖ ≤ ‖y‖ :=
      (CStarAlgebra.norm_le_iff_le_algebraMap _ (norm_nonneg y) (star_mul_self_nonneg _)).mpr hSy_le
    rw [CStarRing.norm_star_mul_self, CStarRing.norm_self_mul_star, ← sq, ← sq] at hnorm_sq
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hnorm_sq
  exact le_antisymm (hle a)
    (by simpa only [antipode_antipode] using hle (HopfAlgebra.antipode ℂ a))
end AntipodeCStar
end CStarHopfAlgebra

/-! ### 2. Riesz Densities Relative to the Haar State -/

namespace CStarHopfAlgebra
section RieszEquiv
variable (A : Type*) [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The $\mathbb{C}$-linear map $A \to \mathrm{WeakDual}\ \mathbb{C}\ A$ sending a density
$f \in A$ to the linear functional $a \mapsto \pi(a f)$. -/
@[expose] def densityFunctional : A →ₗ[ℂ] WeakDual ℂ A :=
  (StrongDual.toWeakDual (𝕜 := ℂ) (E := A)).toLinearMap ∘ₗ
    (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := A) (F' := ℂ)).toLinearMap ∘ₗ
    LinearMap.compRight (S := ℂ) (M := A) (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ) ∘ₗ
    (LinearMap.mul ℂ A).flip

/-- Definitional unfolding of `CStarHopfAlgebra.densityFunctional`. -/
theorem densityFunctional_def :
    densityFunctional A =
      (StrongDual.toWeakDual (𝕜 := ℂ) (E := A)).toLinearMap ∘ₗ
        (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := A) (F' := ℂ)).toLinearMap ∘ₗ
        LinearMap.compRight (S := ℂ) (M := A) (WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ) ∘ₗ
        (LinearMap.mul ℂ A).flip := rfl

@[simp, grind =]
theorem densityFunctional_apply (f a : A) : densityFunctional A f a = haarState A (a * f) := rfl

/-- Faithfulness of `haarState A` makes `densityFunctional A` injective. -/
theorem injective_densityFunctional : Function.Injective (densityFunctional A) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro f hf
  have h0 : densityFunctional A f (star f) = 0 := by rw [LinearMap.mem_ker.mp hf]; rfl
  exact WeakDual.isFaithful_iff.mp isFaithful_haarState f h0

/-- In finite dimension, `densityFunctional A` is a $\mathbb{C}$-linear bijection onto
$\mathrm{WeakDual}\ \mathbb{C}\ A$. -/
theorem bijective_densityFunctional : Function.Bijective (densityFunctional A) := by
  let eDual : WeakDual ℂ A ≃ₗ[ℂ] Module.Dual ℂ A :=
    (WeakDual.toStrongDual (𝕜 := ℂ) (E := A)).trans
      (LinearMap.toContinuousLinearMap (𝕜 := ℂ) (E := A) (F' := ℂ)).symm
  have _ : FiniteDimensional ℂ (WeakDual ℂ A) := Module.Finite.equiv eDual.symm
  have hrank : Module.finrank ℂ A = Module.finrank ℂ (WeakDual ℂ A) := by
    rw [eDual.finrank_eq, Subspace.dual_finrank_eq]
  exact ⟨injective_densityFunctional A,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).mp
      (injective_densityFunctional A)⟩

/-- **Riesz density linear equivalence**: the $\mathbb{C}$-linear isomorphism
$\mathrm{WeakDual}\ \mathbb{C}\ A \simeq_{\mathbb{C}} A$ sending $\varphi$ to the unique element
$f_\varphi \in A$ satisfying $\pi(a f_\varphi) = \varphi(a)$ for all $a \in A$. -/
@[expose] def rieszDensityEquiv : WeakDual ℂ A ≃ₗ[ℂ] A :=
  (LinearEquiv.ofBijective (densityFunctional A) (bijective_densityFunctional A)).symm

/-- Definitional unfolding of `CStarHopfAlgebra.rieszDensityEquiv`. -/
theorem rieszDensityEquiv_def :
    rieszDensityEquiv A =
      (LinearEquiv.ofBijective (densityFunctional A) (bijective_densityFunctional A)).symm := rfl

@[simp, grind =]
theorem rieszDensityEquiv_symm_apply (f a : A) :
    (rieszDensityEquiv A).symm f a = haarState A (a * f) := rfl
end RieszEquiv
end CStarHopfAlgebra

namespace WeakDual
section RieszDensity
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The **Riesz density** $f_\varphi \in A$ of a linear functional
$\varphi \in \mathrm{WeakDual}\ \mathbb{C}\ A$ relative to the Haar state $\pi$, uniquely
characterized by $\pi(a f_\varphi) = \varphi(a)$ for all $a \in A$. -/
@[expose] def rieszDensity (φ : WeakDual ℂ A) : A := CStarHopfAlgebra.rieszDensityEquiv A φ

/-- Definitional unfolding of `WeakDual.rieszDensity`. -/
theorem rieszDensity_def (φ : WeakDual ℂ A) :
    φ.rieszDensity = CStarHopfAlgebra.rieszDensityEquiv A φ := rfl

@[simp, grind =]
theorem _root_.CStarHopfAlgebra.rieszDensityEquiv_apply (φ : WeakDual ℂ A) :
    CStarHopfAlgebra.rieszDensityEquiv A φ = φ.rieszDensity := rfl

@[simp, grind =]
theorem rieszDensityEquiv_symm_rieszDensity (φ : WeakDual ℂ A) :
    (CStarHopfAlgebra.rieszDensityEquiv A).symm φ.rieszDensity = φ :=
  (CStarHopfAlgebra.rieszDensityEquiv A).symm_apply_apply φ

@[simp, grind =]
theorem rieszDensity_rieszDensityEquiv_symm (f : A) :
    ((CStarHopfAlgebra.rieszDensityEquiv A).symm f).rieszDensity = f :=
  (CStarHopfAlgebra.rieszDensityEquiv A).apply_symm_apply f

/-- Fundamental Riesz representation identity $\pi(a f_\varphi) = \varphi(a)$. -/
@[simp, grind =]
theorem _root_.CStarHopfAlgebra.haarState_mul_rieszDensity (φ : WeakDual ℂ A) (a : A) :
    CStarHopfAlgebra.haarState A (a * φ.rieszDensity) = φ a :=
  DFunLike.congr_fun (rieszDensityEquiv_symm_rieszDensity φ) a

/-- Tracial Riesz representation identity $\pi(f_\varphi a) = \varphi(a)$. -/
theorem _root_.CStarHopfAlgebra.haarState_rieszDensity_mul (φ : WeakDual ℂ A) (a : A) :
    CStarHopfAlgebra.haarState A (φ.rieszDensity * a) = φ a := by
  rw [CStarHopfAlgebra.haarState_mul_comm, CStarHopfAlgebra.haarState_mul_rieszDensity]

/-- Integral normalization $\pi(f_\varphi) = \varphi(1_A)$ of the Riesz density. -/
@[simp, grind =]
theorem _root_.CStarHopfAlgebra.haarState_rieszDensity (φ : WeakDual ℂ A) :
    CStarHopfAlgebra.haarState A φ.rieszDensity = φ 1 := by
  simpa only [one_mul] using CStarHopfAlgebra.haarState_mul_rieszDensity φ 1

/-- Uniqueness characterization of `WeakDual.rieszDensity`. -/
theorem eq_rieszDensity_iff {φ : WeakDual ℂ A} {f : A} :
    f = φ.rieszDensity ↔ ∀ a : A, CStarHopfAlgebra.haarState A (a * f) = φ a := by
  refine ⟨fun hf a ↦ by rw [hf, CStarHopfAlgebra.haarState_mul_rieszDensity], fun h ↦ ?_⟩
  have hsymm : (CStarHopfAlgebra.rieszDensityEquiv A).symm f = φ := DFunLike.ext _ _ h
  simpa only [rieszDensity_rieszDensityEquiv_symm] using congrArg rieszDensity hsymm

theorem rieszDensity_eq_iff {φ : WeakDual ℂ A} {f : A} :
    φ.rieszDensity = f ↔ ∀ a : A, CStarHopfAlgebra.haarState A (a * f) = φ a := by
  rw [eq_comm, eq_rieszDensity_iff]

/-- Existence and uniqueness of the Riesz density relative to the Haar state. -/
theorem existsUnique_rieszDensity (φ : WeakDual ℂ A) :
    ∃! f : A, ∀ a : A, CStarHopfAlgebra.haarState A (a * f) = φ a :=
  ⟨φ.rieszDensity, CStarHopfAlgebra.haarState_mul_rieszDensity φ,
    fun _ hf ↦ eq_rieszDensity_iff.mpr hf⟩

/-- Injectivity of `WeakDual.rieszDensity`. -/
theorem rieszDensity_injective : Function.Injective (rieszDensity (A := A)) :=
  (CStarHopfAlgebra.rieszDensityEquiv A).injective

@[simp, grind =]
theorem rieszDensity_zero : (0 : WeakDual ℂ A).rieszDensity = 0 :=
  map_zero (CStarHopfAlgebra.rieszDensityEquiv A)

@[simp, grind =]
theorem rieszDensity_eq_zero_iff {φ : WeakDual ℂ A} : φ.rieszDensity = 0 ↔ φ = 0 :=
  map_eq_zero_iff (CStarHopfAlgebra.rieszDensityEquiv A) rieszDensity_injective

@[simp, grind =]
theorem rieszDensity_neg (φ : WeakDual ℂ A) : (-φ).rieszDensity = -φ.rieszDensity :=
  map_neg (CStarHopfAlgebra.rieszDensityEquiv A) φ

/-- Additivity of `WeakDual.rieszDensity`. -/
theorem rieszDensity_add (φ ψ : WeakDual ℂ A) :
    (φ + ψ).rieszDensity = φ.rieszDensity + ψ.rieszDensity :=
  map_add (CStarHopfAlgebra.rieszDensityEquiv A) φ ψ

/-- Subtraction compatibility of `WeakDual.rieszDensity`. -/
theorem rieszDensity_sub (φ ψ : WeakDual ℂ A) :
    (φ - ψ).rieszDensity = φ.rieszDensity - ψ.rieszDensity :=
  map_sub (CStarHopfAlgebra.rieszDensityEquiv A) φ ψ

/-- Complex-scalar homogeneity of `WeakDual.rieszDensity`. -/
theorem rieszDensity_smul (c : ℂ) (φ : WeakDual ℂ A) :
    (c • φ).rieszDensity = c • φ.rieszDensity :=
  map_smul (CStarHopfAlgebra.rieszDensityEquiv A) c φ

/-- The Riesz density of the Haar state $\pi$ is the identity $1_A$. -/
@[simp, grind =]
theorem rieszDensity_haarState : (CStarHopfAlgebra.haarState A).rieszDensity = 1 :=
  rieszDensity_eq_iff.mpr fun a ↦ by rw [mul_one]

/-- The Riesz density of the counit state $\varepsilon$ equals $\pi(\eta)^{-1} \eta$. -/
theorem rieszDensity_counitState :
    (CStarHopfAlgebra.counitState A).rieszDensity =
      (CStarHopfAlgebra.haarState A (CStarHopfAlgebra.haarProjection A))⁻¹ •
        CStarHopfAlgebra.haarProjection A :=
  rieszDensity_eq_iff.mpr fun a ↦ by
    rw [CStarHopfAlgebra.haarState_mul_inv_haarState_smul_haarProjection,
      CStarHopfAlgebra.counitState_apply]

/-- Pairing against `star φ.rieszDensity` realizes the Hermitian adjoint functional
$a \mapsto \overline{\varphi(a^*)}$. -/
theorem _root_.CStarHopfAlgebra.haarState_mul_star_rieszDensity (φ : WeakDual ℂ A) (a : A) :
    CStarHopfAlgebra.haarState A (a * star φ.rieszDensity) = star (φ (star a)) := by
  have hstar : a * star φ.rieszDensity = star (φ.rieszDensity * star a) := by
    rw [star_mul, star_star]
  rw [hstar, CStarHopfAlgebra.isPositive_haarState.map_star,
    CStarHopfAlgebra.haarState_rieszDensity_mul]

/-- A functional $\varphi$ is Hermitian ($\varphi(a^*) = \overline{\varphi(a)}$ for all $a$) if and
only if its Riesz density $f_\varphi$ is self-adjoint. -/
theorem forall_map_star_iff_isSelfAdjoint_rieszDensity {φ : WeakDual ℂ A} :
    (∀ a : A, φ (star a) = star (φ a)) ↔ IsSelfAdjoint φ.rieszDensity := by
  refine ⟨fun h ↦ eq_rieszDensity_iff.mpr fun a ↦ ?_, fun hsa a ↦ ?_⟩
  · rw [CStarHopfAlgebra.haarState_mul_star_rieszDensity, h, star_star]
  · rw [← CStarHopfAlgebra.haarState_mul_rieszDensity, ← hsa.star_eq,
      CStarHopfAlgebra.haarState_mul_star_rieszDensity, star_star]

/-- **Positivity correspondence for Riesz densities**: $\varphi$ is positive if and only if
$0 \le f_\varphi$. -/
theorem isPositive_iff_rieszDensity_nonneg {φ : WeakDual ℂ A} :
    φ.IsPositive ↔ 0 ≤ φ.rieszDensity := by
  refine ⟨fun hφ ↦ ?_, fun hf ↦ isPositive_iff.mpr fun a ha ↦ ?_⟩
  · let f := φ.rieszDensity
    have hf_sa : IsSelfAdjoint f :=
      forall_map_star_iff_isSelfAdjoint_rieszDensity.mp hφ.map_star
    have hprod : f⁻ * f = -(star f⁻ * f⁻) := by
      calc f⁻ * f = f⁻ * (f⁺ - f⁻) := by rw [CFC.posPart_sub_negPart f hf_sa]
        _ = f⁻ * f⁺ - f⁻ * f⁻ := mul_sub _ _ _
        _ = -(star f⁻ * f⁻) := by
            rw [CFC.negPart_mul_posPart, zero_sub, (CFC.negPart_nonneg f).isSelfAdjoint.star_eq]
    have h1 : 0 ≤ φ f⁻ := hφ.apply_nonneg (CFC.negPart_nonneg f)
    have h2 : φ f⁻ = -CStarHopfAlgebra.haarState A (star f⁻ * f⁻) := by
      rw [← CStarHopfAlgebra.haarState_mul_rieszDensity, hprod, map_neg]
    have h3 : 0 ≤ CStarHopfAlgebra.haarState A (star f⁻ * f⁻) :=
      CStarHopfAlgebra.isPositive_haarState.apply_nonneg (star_mul_self_nonneg f⁻)
    have hzero : CStarHopfAlgebra.haarState A (star f⁻ * f⁻) = 0 :=
      le_antisymm (neg_nonneg.mp (h2 ▸ h1)) h3
    have hf_neg : f⁻ = 0 := isFaithful_iff.mp CStarHopfAlgebra.isFaithful_haarState f⁻ hzero
    calc (0 : A) ≤ f⁺ := CFC.posPart_nonneg f
      _ = f⁺ - f⁻ := by rw [hf_neg, sub_zero]
      _ = f := CFC.posPart_sub_negPart f hf_sa
  · obtain ⟨b, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
    obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hf
    have htr : CStarHopfAlgebra.haarState A (star b * b * φ.rieszDensity) =
        CStarHopfAlgebra.haarState A (star (d * star b) * (d * star b)) := by
      rw [hd, mul_assoc (star b), CStarHopfAlgebra.haarState_mul_comm]
      simp only [star_mul, star_star, mul_assoc]
    rw [← CStarHopfAlgebra.haarState_mul_rieszDensity, htr]
    exact CStarHopfAlgebra.isPositive_haarState.apply_nonneg (star_mul_self_nonneg (d * star b))

/-- Every positive functional $\varphi$ has nonnegative Riesz density $0 \le f_\varphi$. -/
theorem IsPositive.rieszDensity_nonneg {φ : WeakDual ℂ A} (hφ : φ.IsPositive) :
    0 ≤ φ.rieszDensity := isPositive_iff_rieszDensity_nonneg.mp hφ

/-- Every state $\varphi \in S(A)$ has nonnegative Riesz density $0 \le f_\varphi$. -/
theorem rieszDensity_nonneg_of_mem_stateSpace {φ : WeakDual ℂ A}
    (hφ : φ ∈ TauCeti.stateSpace A) : 0 ≤ φ.rieszDensity :=
  (isPositive_of_mem_stateSpace hφ).rieszDensity_nonneg

/-- **State-space Riesz density characterization**: $\varphi \in S(A)$ if and only if
$0 \le f_\varphi$ and $\pi(f_\varphi) = 1$. -/
theorem mem_stateSpace_iff_rieszDensity {φ : WeakDual ℂ A} :
    φ ∈ TauCeti.stateSpace A ↔
      0 ≤ φ.rieszDensity ∧ CStarHopfAlgebra.haarState A φ.rieszDensity = 1 := by
  rw [TauCeti.mem_stateSpace_iff_map_one, ← isPositive_iff, isPositive_iff_rieszDensity_nonneg,
    CStarHopfAlgebra.haarState_rieszDensity]

/-- **Antipode compatibility of Riesz densities**: $f_{\varphi \circ S} = S(f_\varphi)$. -/
@[simp, grind =]
theorem rieszDensity_antipodePullback (φ : WeakDual ℂ A) :
    φ.antipodePullback.rieszDensity = HopfAlgebra.antipode ℂ φ.rieszDensity :=
  rieszDensity_eq_iff.mpr fun a ↦ by
    rw [← CStarHopfAlgebra.haarState_antipode (a * HopfAlgebra.antipode ℂ φ.rieszDensity),
      HopfAlgebra.antipode_mul_antidistrib, CStarHopfAlgebra.antipode_antipode,
      CStarHopfAlgebra.haarState_rieszDensity_mul, antipodePullback_apply]

theorem antipodePullback_eq_self_iff_antipode_rieszDensity {φ : WeakDual ℂ A} :
    φ.antipodePullback = φ ↔ HopfAlgebra.antipode ℂ φ.rieszDensity = φ.rieszDensity := by
  rw [← rieszDensity_injective.eq_iff, rieszDensity_antipodePullback]
end RieszDensity
end WeakDual

/-! ### 3. $L^2(\pi)$-Adjointness of Markov Slices and Van Daele Density Convolution -/

namespace CStarHopfAlgebra
section AdjointAndDensityConv
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- **Duality of Markov slices under the Haar state**: for all
$\mu \in \mathrm{WeakDual}\ \mathbb{C}\ A$ and $a, b \in A$,
$\pi(T_\mu(a) b) = \pi(a T_{\mu \circ S}(b))$. -/
theorem haarState_markovSlice_mul (μ : WeakDual ℂ A) (a b : A) :
    haarState A (markovSlice μ a * b) = haarState A (a * markovSlice μ.antipodePullback b) := by
  let ra := ℛ ℂ a; let rb := ℛ ℂ b
  have hμ := congrArg μ (isLeftInvariantIntegral_haarState.strong_invariance ra rb)
  simp only [map_sum, map_smul, smul_eq_mul] at hμ
  have hlhs : (∑ i ∈ ra.index, haarState A (b * ra.right i) * μ (ra.left i)) =
      haarState A (markovSlice μ a * b) := by
    rw [markovSlice_apply_repr μ ra, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [haarState_mul_comm b (ra.right i), smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]
  have hrhs : (∑ j ∈ rb.index,
        haarState A (rb.right j * a) * μ (HopfAlgebra.antipode ℂ (rb.left j))) =
      haarState A (a * markovSlice μ.antipodePullback b) := by
    rw [markovSlice_apply_repr μ.antipodePullback rb, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [haarState_mul_comm (rb.right j) a, mul_smul_comm, map_smul, smul_eq_mul,
      WeakDual.antipodePullback_apply, mul_comm]
  exact hlhs.symm.trans (hμ.trans hrhs)

/-- **$L^2(\pi)$-inner-product adjointness of Markov slices**: for any Hermitian functional $\nu$,
$\pi(T_\nu(a)^* b) = \pi(a^* T_{\nu \circ S}(b))$. -/
theorem haarState_star_markovSlice_mul {ν : WeakDual ℂ A}
    (hν : ∀ x : A, ν (star x) = star (ν x)) (a b : A) :
    haarState A (star (markovSlice ν a) * b) =
      haarState A (star a * markovSlice ν.antipodePullback b) := by
  rw [← markovSlice_star_of_map_star hν, haarState_markovSlice_mul]

/-- **$L^2(\pi)$-adjointness for states**: for every $\nu \in S(A)$,
$\langle T_\nu(a), b \rangle_{L^2(\pi)} = \langle a, T_{\nu \circ S}(b) \rangle_{L^2(\pi)}$. -/
theorem haarState_star_markovSlice_mul_of_mem_stateSpace {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) (a b : A) :
    haarState A (star (markovSlice ν a) * b) =
      haarState A (star a * markovSlice ν.antipodePullback b) :=
  haarState_star_markovSlice_mul (WeakDual.isPositive_of_mem_stateSpace hν).map_star a b

/-- Symmetric Hermitian functionals ($\nu \circ S = \nu$) induce $L^2(\pi)$-symmetric slice
operators. -/
theorem haarState_star_markovSlice_mul_of_antipodePullback_eq {ν : WeakDual ℂ A}
    (hν : ∀ x : A, ν (star x) = star (ν x)) (hsym : ν.antipodePullback = ν) (a b : A) :
    haarState A (star (markovSlice ν a) * b) = haarState A (star a * markovSlice ν b) := by
  rw [haarState_star_markovSlice_mul hν, hsym]

/-- On the Hilbert space $L^2(A, \pi)$ (`CStarAlgebra.FaithfulStateL2` of `haarState A`), the
Hilbert-space `LinearMap.adjoint` of `markovSlice ν` for any Hermitian $\nu$ equals
`markovSlice ν.antipodePullback`. -/
theorem adjoint_markovSlice_faithfulStateL2 {ν : WeakDual ℂ A}
    (hν : ∀ x : A, ν (star x) = star (ν x)) :
    let e := CStarAlgebra.toFaithfulStateL2 (haarState A) haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp isFaithful_haarState)
    ((e.toLinearMap.comp (markovSlice ν)).comp e.symm.toLinearMap).adjoint =
      (e.toLinearMap.comp (markovSlice ν.antipodePullback)).comp e.symm.toLinearMap := by
  intro e
  have hsymm : ∀ w, e.symm w = CStarAlgebra.ofFaithfulStateL2 (haarState A)
      haarState_mem_stateSpace (WeakDual.isFaithful_iff.mp isFaithful_haarState) w :=
    fun w ↦ e.symm_apply_eq.mpr (CStarAlgebra.toFaithfulStateL2_ofFaithfulStateL2 _ _ _ w).symm
  ext v; refine ext_inner_left ℂ fun u ↦ ?_
  rw [LinearMap.adjoint_inner_right]; dsimp only [e]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2]
  rw [← hsymm u, ← hsymm v]
  exact haarState_star_markovSlice_mul hν (e.symm u) (e.symm v)

/-- On $L^2(A, \pi)$, `markovSlice ν` is `LinearMap.IsSymmetric` whenever $\nu$ is Hermitian and
$\nu \circ S = \nu$. -/
theorem isSymmetric_markovSlice_faithfulStateL2 {ν : WeakDual ℂ A}
    (hν : ∀ x : A, ν (star x) = star (ν x)) (hsym : ν.antipodePullback = ν) :
    let e := CStarAlgebra.toFaithfulStateL2 (haarState A) haarState_mem_stateSpace
      (WeakDual.isFaithful_iff.mp isFaithful_haarState)
    ((e.toLinearMap.comp (markovSlice ν)).comp e.symm.toLinearMap).IsSymmetric := by
  intro e u v
  have hsymm : ∀ w, e.symm w = CStarAlgebra.ofFaithfulStateL2 (haarState A)
      haarState_mem_stateSpace (WeakDual.isFaithful_iff.mp isFaithful_haarState) w :=
    fun w ↦ e.symm_apply_eq.mpr (CStarAlgebra.toFaithfulStateL2_ofFaithfulStateL2 _ _ _ w).symm
  dsimp only [e]
  simp only [LinearMap.coe_comp, LinearEquiv.coe_toLinearMap, Function.comp_apply,
    CStarAlgebra.inner_faithfulStateL2_eq, CStarAlgebra.ofFaithfulStateL2_toFaithfulStateL2]
  rw [← hsymm u, ← hsymm v]
  exact haarState_star_markovSlice_mul_of_antipodePullback_eq hν hsym (e.symm u) (e.symm v)

/-- **Van Daele's density convolution** on $A$:
$f \mathbin{\tilde{\star}} g \coloneqq
(\pi \otimes \mathrm{id}_A)(((S \otimes \mathrm{id}_A)\Delta(g))(f \otimes 1_A))$. -/
@[expose] def densityConv (f g : A) : A :=
  TensorProduct.lid ℂ A ((WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).rTensor A
    (((HopfAlgebra.antipode ℂ).rTensor A (Coalgebra.comul (R := ℂ) g)) * (f ⊗ₜ[ℂ] 1)))

/-- Definitional unfolding of `CStarHopfAlgebra.densityConv`. -/
theorem densityConv_def (f g : A) :
    densityConv f g =
      TensorProduct.lid ℂ A ((WeakDual.toStrongDual (haarState A) : A →ₗ[ℂ] ℂ).rTensor A
        (((HopfAlgebra.antipode ℂ).rTensor A (Coalgebra.comul (R := ℂ) g)) * (f ⊗ₜ[ℂ] 1))) := rfl

/-- Evaluation of `CStarHopfAlgebra.densityConv` in any finite coproduct representation of $g$:
$f \mathbin{\tilde{\star}} g = \sum_i \pi(S(g_{(1),i}) f)\,g_{(2),i}$. -/
theorem densityConv_apply_repr (f : A) {g : A} {ι : Type*} (r : Coalgebra.Repr ℂ g ι) :
    densityConv f g =
      ∑ i ∈ r.index, haarState A (HopfAlgebra.antipode ℂ (r.left i) * f) • r.right i := by
  rw [densityConv_def, ← r.eq, map_sum, Finset.sum_mul, map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    simp only [LinearMap.rTensor_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_one,
      TensorProduct.lid_tmul]; rfl

@[simp, grind =] theorem zero_densityConv (g : A) : densityConv 0 g = 0 := by simp [densityConv_def]

@[simp, grind =] theorem densityConv_zero (f : A) : densityConv f 0 = 0 := by simp [densityConv_def]

/-- Left additivity of `CStarHopfAlgebra.densityConv`. -/
theorem add_densityConv (f₁ f₂ g : A) :
    densityConv (f₁ + f₂) g = densityConv f₁ g + densityConv f₂ g := by
  let r := ℛ ℂ g
  simp only [densityConv_apply_repr _ r, mul_add, map_add, add_smul, Finset.sum_add_distrib]

/-- Right additivity of `CStarHopfAlgebra.densityConv`. -/
theorem densityConv_add (f g₁ g₂ : A) :
    densityConv f (g₁ + g₂) = densityConv f g₁ + densityConv f g₂ := by
  rw [densityConv_def, densityConv_def, densityConv_def, map_add, map_add, add_mul, map_add,
    map_add]

/-- Left scalar homogeneity of `CStarHopfAlgebra.densityConv`. -/
theorem smul_densityConv (c : ℂ) (f g : A) : densityConv (c • f) g = c • densityConv f g := by
  let r := ℛ ℂ g
  simp only [densityConv_apply_repr _ r, mul_smul_comm, map_smul, smul_eq_mul, Finset.smul_sum,
    smul_smul]

/-- Right scalar homogeneity of `CStarHopfAlgebra.densityConv`. -/
theorem densityConv_smul (c : ℂ) (f g : A) : densityConv f (c • g) = c • densityConv f g := by
  rw [densityConv_def, densityConv_def, map_smul, map_smul, smul_mul_assoc, map_smul, map_smul]

@[simp, grind =]
theorem neg_densityConv (f g : A) : densityConv (-f) g = -densityConv f g := by
  simpa only [neg_one_smul] using smul_densityConv (-1 : ℂ) f g

@[simp, grind =]
theorem densityConv_neg (f g : A) : densityConv f (-g) = -densityConv f g := by
  simpa only [neg_one_smul] using densityConv_smul (-1 : ℂ) f g

/-- Left subtraction compatibility of `CStarHopfAlgebra.densityConv`. -/
theorem sub_densityConv (f₁ f₂ g : A) :
    densityConv (f₁ - f₂) g = densityConv f₁ g - densityConv f₂ g := by
  rw [sub_eq_add_neg, add_densityConv, neg_densityConv, ← sub_eq_add_neg]

/-- Right subtraction compatibility of `CStarHopfAlgebra.densityConv`. -/
theorem densityConv_sub (f g₁ g₂ : A) :
    densityConv f (g₁ - g₂) = densityConv f g₁ - densityConv f g₂ := by
  rw [sub_eq_add_neg, densityConv_add, densityConv_neg, ← sub_eq_add_neg]

/-- **Slice representation of Van Daele density convolution**:
$f_\nu \mathbin{\tilde{\star}} g = T_{\nu \circ S}(g)$. -/
theorem densityConv_rieszDensity_eq_markovSlice_antipodePullback (ν : WeakDual ℂ A) (g : A) :
    densityConv ν.rieszDensity g = markovSlice ν.antipodePullback g := by
  let r := ℛ ℂ g
  rw [densityConv_apply_repr ν.rieszDensity r, markovSlice_apply_repr ν.antipodePullback r]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [haarState_mul_rieszDensity, WeakDual.antipodePullback_apply]

/-- Expressing `markovSlice ν` via Van Daele density convolution:
$T_\nu(g) = S(f_\nu) \mathbin{\tilde{\star}} g$. -/
theorem markovSlice_eq_densityConv_antipode_rieszDensity (ν : WeakDual ℂ A) (g : A) :
    markovSlice ν g = densityConv (HopfAlgebra.antipode ℂ ν.rieszDensity) g := by
  rw [← WeakDual.rieszDensity_antipodePullback,
    densityConv_rieszDensity_eq_markovSlice_antipodePullback,
    WeakDual.antipodePullback_antipodePullback]

/-- **Van Daele's Convolution Theorem**: the Riesz density of $\mu \star \nu$ is the Van Daele
density convolution $f_\mu \mathbin{\tilde{\star}} f_\nu$. -/
theorem _root_.WeakDual.rieszDensity_conv (μ ν : WeakDual ℂ A) :
    (μ.conv ν).rieszDensity = densityConv μ.rieszDensity ν.rieszDensity :=
  WeakDual.rieszDensity_eq_iff.mpr fun a ↦ by
    rw [densityConv_rieszDensity_eq_markovSlice_antipodePullback, ← haarState_markovSlice_mul,
      haarState_mul_rieszDensity, WeakDual.conv_apply_eq_markovSlice]

/-- Riesz density recurrence for iterated convolution powers:
$f_{\omega^{\star(k+1)}} = f_\omega \mathbin{\tilde{\star}} f_{\omega^{\star k}}$. -/
theorem _root_.WeakDual.rieszDensity_convPow_succ (ω : WeakDual ℂ A) (k : ℕ) :
    (ω.convPow (k + 1)).rieszDensity = densityConv ω.rieszDensity (ω.convPow k).rieszDensity := by
  rw [WeakDual.convPow_succ, WeakDual.rieszDensity_conv]

@[simp, grind =]
theorem densityConv_one (f : A) : densityConv f 1 = haarState A f • (1 : A) := by
  rw [densityConv_def, Bialgebra.comul_one, Algebra.TensorProduct.one_def, LinearMap.rTensor_tmul,
    HopfAlgebra.antipode_one, Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one,
    LinearMap.rTensor_tmul, TensorProduct.lid_tmul]; rfl

/-- Any normalized functional ($\nu(1_A) = 1$) fixes $1_A$ on the right under Van Daele density
convolution: $f_\nu \mathbin{\tilde{\star}} 1_A = 1_A$. -/
theorem densityConv_one_right {ν : WeakDual ℂ A} (hν : ν 1 = 1) :
    densityConv ν.rieszDensity 1 = 1 := by
  rw [densityConv_one, haarState_rieszDensity, hν, one_smul]

/-- Left convolution with the Haar density $1_A$ projects onto $\mathbb{C} 1_A$:
$1_A \mathbin{\tilde{\star}} g = \pi(g) 1_A$. -/
@[simp, grind =]
theorem densityConv_one_left (g : A) : densityConv 1 g = haarState A g • (1 : A) := by
  conv_lhs => rw [← WeakDual.rieszDensity_haarState]
  rw [densityConv_rieszDensity_eq_markovSlice_antipodePullback, haarState_antipodePullback,
    markovSlice_haarState]

/-- Associativity $(f \mathbin{\tilde{\star}} g) \mathbin{\tilde{\star}} h =
f \mathbin{\tilde{\star}} (g \mathbin{\tilde{\star}} h)$ of Van Daele density convolution. -/
theorem densityConv_assoc (f g h : A) :
    densityConv (densityConv f g) h = densityConv f (densityConv g h) := by
  let μ := (rieszDensityEquiv A).symm f
  let ν := (rieszDensityEquiv A).symm g
  let ρ := (rieszDensityEquiv A).symm h
  calc densityConv (densityConv f g) h
      = densityConv (densityConv μ.rieszDensity ν.rieszDensity) ρ.rieszDensity := by
          simp only [μ, ν, ρ, WeakDual.rieszDensity_rieszDensityEquiv_symm]
    _ = ((μ.conv ν).conv ρ).rieszDensity := by
          rw [← WeakDual.rieszDensity_conv, ← WeakDual.rieszDensity_conv]
    _ = (μ.conv (ν.conv ρ)).rieszDensity := by rw [WeakDual.conv_assoc]
    _ = densityConv μ.rieszDensity (densityConv ν.rieszDensity ρ.rieszDensity) := by
          rw [WeakDual.rieszDensity_conv, WeakDual.rieszDensity_conv]
    _ = densityConv f (densityConv g h) := by
          simp only [μ, ν, ρ, WeakDual.rieszDensity_rieszDensityEquiv_symm]

/-- Multiplicativity of the Haar integral under Van Daele density convolution:
$\pi(f \mathbin{\tilde{\star}} g) = \pi(f) \pi(g)$. -/
@[simp, grind =]
theorem haarState_densityConv (f g : A) :
    haarState A (densityConv f g) = haarState A f * haarState A g := by
  let μ := (rieszDensityEquiv A).symm f; let ν := (rieszDensityEquiv A).symm g
  have hf : μ.rieszDensity = f := WeakDual.rieszDensity_rieszDensityEquiv_symm f
  have hg : ν.rieszDensity = g := WeakDual.rieszDensity_rieszDensityEquiv_symm g
  rw [← hf, ← hg, ← WeakDual.rieszDensity_conv, haarState_rieszDensity, WeakDual.conv_one,
    ← haarState_rieszDensity, ← haarState_rieszDensity]

/-- Van Daele density convolution preserves the positive cone $A_+$. -/
theorem densityConv_nonneg {f g : A} (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ densityConv f g := by
  let ν := (rieszDensityEquiv A).symm f
  have hνf : ν.rieszDensity = f := WeakDual.rieszDensity_rieszDensityEquiv_symm f
  have hν_pos : ν.IsPositive := WeakDual.isPositive_iff_rieszDensity_nonneg.mpr (hνf ▸ hf)
  rw [← hνf, densityConv_rieszDensity_eq_markovSlice_antipodePullback]
  exact markovSlice_map_nonneg hν_pos.antipodePullback hg

/-- Involution distributes over Van Daele density convolution:
$(f \mathbin{\tilde{\star}} g)^* = f^* \mathbin{\tilde{\star}} g^*$. -/
theorem star_densityConv (f g : A) :
    star (densityConv f g) = densityConv (star f) (star g) := by
  let r := ℛ ℂ g
  rw [densityConv_apply_repr f r, densityConv_apply_repr (star f) r.star,
    Coalgebra.Repr.star_index, star_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Coalgebra.Repr.star_left, Coalgebra.Repr.star_right, star_smul, antipode_star]
  congr 1; rw [← isPositive_haarState.map_star, star_mul, haarState_mul_comm]

/-- Self-adjointness is preserved under Van Daele density convolution. -/
theorem IsSelfAdjoint.densityConv {f g : A} (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) :
    IsSelfAdjoint (CStarHopfAlgebra.densityConv f g) := by
  rw [IsSelfAdjoint, star_densityConv, hf.star_eq, hg.star_eq]
end AdjointAndDensityConv
end CStarHopfAlgebra

/-! ### 4. Noncommutative $L^1(\pi)$-Norm, Total Variation Distances, and Contraction -/

namespace CStarHopfAlgebra
section AbsElem
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]

/-- The operator modulus $|f| \coloneqq (f^* f)^{1/2} \in A_+$ via the continuous functional
calculus. -/
@[expose] def absElem (f : A) : A := CFC.sqrt (star f * f)

/-- Definitional unfolding of `CStarHopfAlgebra.absElem`. -/
theorem absElem_def (f : A) : absElem f = CFC.sqrt (star f * f) := rfl

/-- Positivity $0 \le |f|$ of `CStarHopfAlgebra.absElem`. -/
theorem absElem_nonneg (f : A) : 0 ≤ absElem f := CFC.abs_nonneg f

/-- Every operator modulus `absElem f` is self-adjoint. -/
theorem isSelfAdjoint_absElem (f : A) : IsSelfAdjoint (absElem f) :=
  (absElem_nonneg f).isSelfAdjoint

@[simp, grind =]
theorem star_absElem (f : A) : star (absElem f) = absElem f := (isSelfAdjoint_absElem f).star_eq

/-- Defining square identity $|f| \cdot |f| = f^* f$. -/
@[simp, grind =]
theorem absElem_mul_self (f : A) : absElem f * absElem f = star f * f := CFC.abs_mul_abs f

@[simp, grind =] theorem absElem_zero : absElem (0 : A) = 0 := CFC.abs_zero

@[simp, grind =] theorem absElem_one : absElem (1 : A) = 1 := CFC.abs_one

@[simp, grind =] theorem absElem_neg (f : A) : absElem (-f) = absElem f := CFC.abs_neg f

@[simp, grind =]
theorem absElem_smul (c : ℂ) (f : A) : absElem (c • f) = ‖c‖ • absElem f := CFC.abs_smul c f

@[simp, grind =]
theorem absElem_eq_zero_iff {f : A} : absElem f = 0 ↔ f = 0 := CFC.abs_eq_zero_iff

/-- On nonnegative elements $f \ge 0$, `absElem f = f`. -/
theorem absElem_of_nonneg {f : A} (hf : 0 ≤ f) : absElem f = f := CFC.abs_of_nonneg f hf

/-- Jordan decomposition identity $f^+ + f^- = |f|$ for self-adjoint $f \in A$. -/
theorem posPart_add_negPart_eq_absElem {f : A} (hf : IsSelfAdjoint f) :
    f⁺ + f⁻ = absElem f := CFC.posPart_add_negPart f hf
end AbsElem

section L1Norm
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

/-- The **noncommutative $L^1(\pi)$-norm** $\|f\|_1 \coloneqq \mathrm{Re}\,\pi(|f|)$ relative to
the Van Daele Haar state $\pi$. -/
@[expose] def l1Norm (f : A) : ℝ := (haarState A (absElem f)).re

/-- Definitional unfolding of `CStarHopfAlgebra.l1Norm`. -/
theorem l1Norm_def (f : A) : l1Norm f = (haarState A (absElem f)).re := rfl

/-- Complex evaluation $\pi(|f|) = \|f\|_1$ of the Haar state on `absElem f`. -/
theorem haarState_absElem (f : A) : haarState A (absElem f) = (l1Norm f : ℂ) := by
  have hnn := isPositive_haarState.apply_nonneg (absElem_nonneg f)
  exact Complex.ext rfl (Complex.nonneg_iff.mp hnn).2.symm

/-- Nonnegativity $0 \le \|f\|_1$ of `CStarHopfAlgebra.l1Norm`. -/
theorem l1Norm_nonneg (f : A) : 0 ≤ l1Norm f :=
  (Complex.nonneg_iff.mp (isPositive_haarState.apply_nonneg (absElem_nonneg f))).1

@[simp, grind =] theorem l1Norm_zero : l1Norm (0 : A) = 0 := by simp [l1Norm_def]

@[simp, grind =] theorem l1Norm_one : l1Norm (1 : A) = 1 := by simp [l1Norm_def]

@[simp, grind =] theorem l1Norm_neg (f : A) : l1Norm (-f) = l1Norm f := by simp [l1Norm_def]

/-- Faithfulness of the noncommutative $L^1(\pi)$-norm: $\|f\|_1 = 0 \iff f = 0$. -/
@[simp, grind =]
theorem l1Norm_eq_zero_iff {f : A} : l1Norm f = 0 ↔ f = 0 := by
  refine ⟨fun h0 ↦ ?_, fun hf ↦ hf ▸ l1Norm_zero⟩
  by_contra hne
  have habs_ne : absElem f ≠ 0 := mt absElem_eq_zero_iff.mp hne
  have hpos := (WeakDual.isFaithful_iff_forall_nonneg_re_pos isPositive_haarState).mp
    isFaithful_haarState (absElem f) (absElem_nonneg f) habs_ne
  exact hpos.ne' h0

/-- Homogeneous scaling $\|\lambda f\|_1 = \|\lambda\| \cdot \|f\|_1$ for
$\lambda \in \mathbb{C}$. -/
theorem l1Norm_smul (c : ℂ) (f : A) : l1Norm (c • f) = ‖c‖ * l1Norm f := by
  rw [l1Norm_def, absElem_smul, ← Complex.coe_smul, map_smul, smul_eq_mul, Complex.re_ofReal_mul,
    l1Norm_def]

/-- On positive elements $f \ge 0$, $\|f\|_1 = \mathrm{Re}\,\pi(f)$. -/
theorem l1Norm_of_nonneg {f : A} (hf : 0 ≤ f) : l1Norm f = (haarState A f).re := by
  rw [l1Norm_def, absElem_of_nonneg hf]

/-- Every state $\nu \in S(A)$ has Riesz density of $L^1(\pi)$-norm $1$. -/
theorem l1Norm_rieszDensity_of_mem_stateSpace {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : l1Norm ν.rieszDensity = 1 := by
  obtain ⟨hnn, h1⟩ := WeakDual.mem_stateSpace_iff_rieszDensity.mp hν
  rw [l1Norm_of_nonneg hnn, h1, Complex.one_re]

/-- Jordan decomposition of $\|f\|_1$ for self-adjoint $f \in A$. -/
theorem l1Norm_eq_add_posPart_negPart {f : A} (hf : IsSelfAdjoint f) :
    l1Norm f = (haarState A f⁺).re + (haarState A f⁻).re := by
  rw [l1Norm_def, ← posPart_add_negPart_eq_absElem hf, map_add, Complex.add_re]
end L1Norm
end CStarHopfAlgebra

namespace WeakDual
section TVNormAndProjDist
variable {A : Type*} [CStarAlgebra A]

/-- Nonemptiness of the unit-ball evaluation image in `WeakDual.tvNorm`. -/
theorem nonempty_image_norm_closedBall (φ : WeakDual ℂ A) :
    ((fun a : A ↦ ‖φ a‖) '' Metric.closedBall (0 : A) 1).Nonempty :=
  (Metric.nonempty_closedBall.mpr zero_le_one).image _

/-- Upper boundedness of the unit-ball evaluation image in `WeakDual.tvNorm`. -/
theorem bddAbove_image_norm_closedBall (φ : WeakDual ℂ A) :
    BddAbove ((fun a : A ↦ ‖φ a‖) '' Metric.closedBall (0 : A) 1) := by
  refine ⟨‖toStrongDual φ‖, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  calc ‖φ a‖ = ‖toStrongDual φ a‖ := rfl
    _ ≤ ‖toStrongDual φ‖ * ‖a‖ := (toStrongDual φ).le_opNorm a
    _ ≤ ‖toStrongDual φ‖ * 1 := by gcongr; exact mem_closedBall_zero_iff.mp ha
    _ = ‖toStrongDual φ‖ := mul_one _

/-- The **total variation norm** $\|\varphi\|_{\mathrm{TV}} \coloneqq
\frac{1}{2} \sup_{\|a\| \le 1} \|\varphi(a)\|$ on $\mathrm{WeakDual}\ \mathbb{C}\ A$. -/
@[expose] def tvNorm (φ : WeakDual ℂ A) : ℝ :=
  (1 / 2 : ℝ) * sSup ((fun a : A ↦ ‖φ a‖) '' Metric.closedBall (0 : A) 1)

/-- Definitional unfolding of `WeakDual.tvNorm`. -/
theorem tvNorm_def (φ : WeakDual ℂ A) :
    φ.tvNorm = (1 / 2 : ℝ) * sSup ((fun a : A ↦ ‖φ a‖) '' Metric.closedBall (0 : A) 1) := rfl

/-- Identification of `WeakDual.tvNorm` with half the dual operator norm
$\frac{1}{2}\|\varphi\|$. -/
theorem tvNorm_eq_half_norm_toStrongDual (φ : WeakDual ℂ A) :
    φ.tvNorm = (1 / 2 : ℝ) * ‖toStrongDual φ‖ := by
  rw [tvNorm_def, ← (toStrongDual φ).sSup_unitClosedBall_eq_norm]; rfl

/-- Nonnegativity of `WeakDual.tvNorm`. -/
theorem tvNorm_nonneg (φ : WeakDual ℂ A) : 0 ≤ φ.tvNorm := by
  rw [tvNorm_eq_half_norm_toStrongDual]; positivity

@[simp, grind =]
theorem tvNorm_zero : (0 : WeakDual ℂ A).tvNorm = 0 := by simp [tvNorm_eq_half_norm_toStrongDual]

@[simp, grind =]
theorem tvNorm_eq_zero_iff {φ : WeakDual ℂ A} : φ.tvNorm = 0 ↔ φ = 0 := by
  rw [tvNorm_eq_half_norm_toStrongDual, mul_eq_zero]
  refine ⟨fun h ↦ toStrongDual.injective (norm_eq_zero.mp (h.resolve_left (by norm_num))),
    fun h ↦ by simp [h]⟩

@[simp, grind =]
theorem tvNorm_neg (φ : WeakDual ℂ A) : (-φ).tvNorm = φ.tvNorm := by
  simp [tvNorm_eq_half_norm_toStrongDual]

/-- Symmetry $\|\varphi - \psi\|_{\mathrm{TV}} = \|\psi - \varphi\|_{\mathrm{TV}}$. -/
theorem tvNorm_sub_comm (φ ψ : WeakDual ℂ A) : (φ - ψ).tvNorm = (ψ - φ).tvNorm := by
  rw [← tvNorm_neg, neg_sub]

/-- Homogeneous scaling $\|c \varphi\|_{\mathrm{TV}} = \|c\| \cdot \|\varphi\|_{\mathrm{TV}}$. -/
theorem tvNorm_smul (c : ℂ) (φ : WeakDual ℂ A) : (c • φ).tvNorm = ‖c‖ * φ.tvNorm := by
  rw [tvNorm_eq_half_norm_toStrongDual, tvNorm_eq_half_norm_toStrongDual, map_smul, norm_smul]; ring

/-- Subadditivity of `WeakDual.tvNorm`. -/
theorem tvNorm_add_le (φ ψ : WeakDual ℂ A) : (φ + ψ).tvNorm ≤ φ.tvNorm + ψ.tvNorm := by
  rw [tvNorm_eq_half_norm_toStrongDual, tvNorm_eq_half_norm_toStrongDual,
    tvNorm_eq_half_norm_toStrongDual, map_add]
  linarith [norm_add_le (toStrongDual φ) (toStrongDual ψ)]

/-- Pointwise bound $\|\varphi(a)\| \le 2 \|\varphi\|_{\mathrm{TV}}$ on the unit ball
$\|a\| \le 1$. -/
theorem norm_apply_le_two_mul_tvNorm_of_norm_le_one (φ : WeakDual ℂ A) {a : A} (ha : ‖a‖ ≤ 1) :
    ‖φ a‖ ≤ 2 * φ.tvNorm := by
  rw [tvNorm_def, ← mul_assoc]; norm_num
  exact le_csSup (bddAbove_image_norm_closedBall φ) ⟨a, mem_closedBall_zero_iff.mpr ha, rfl⟩

/-- Every state $\nu \in S(A)$ satisfies $\|\nu\|_{\mathrm{TV}} = 1 / 2$. -/
theorem tvNorm_of_mem_stateSpace [PartialOrder A] {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) : ν.tvNorm = 1 / 2 := by
  rw [tvNorm_eq_half_norm_toStrongDual, TauCeti.norm_toStrongDual_of_mem_stateSpace hν, mul_one]

/-- Nonemptiness of the $*$-projection evaluation image in `WeakDual.projDist`. -/
theorem nonempty_image_sub_isStarProjection (μ ν : WeakDual ℂ A) :
    ((fun p : A ↦ ‖μ p - ν p‖) '' {p : A | IsStarProjection p}).Nonempty :=
  ⟨‖μ 0 - ν 0‖, 0, IsStarProjection.zero A, rfl⟩

/-- Upper boundedness of the $*$-projection evaluation image in `WeakDual.projDist`. -/
theorem bddAbove_image_sub_isStarProjection (μ ν : WeakDual ℂ A) :
    BddAbove ((fun p : A ↦ ‖μ p - ν p‖) '' {p : A | IsStarProjection p}) := by
  refine ⟨‖toStrongDual (μ - ν)‖, ?_⟩
  rintro _ ⟨p, hp, rfl⟩
  calc ‖μ p - ν p‖ = ‖toStrongDual (μ - ν) p‖ := rfl
    _ ≤ ‖toStrongDual (μ - ν)‖ * ‖p‖ := (toStrongDual (μ - ν)).le_opNorm p
    _ ≤ ‖toStrongDual (μ - ν)‖ * 1 := by gcongr; exact hp.norm_le
    _ = ‖toStrongDual (μ - ν)‖ := mul_one _

/-- **Projection total-variation distance** on $\mathrm{WeakDual}\ \mathbb{C}\ A$:
$d_{\mathrm{proj}}(\mu, \nu) \coloneqq \sup_{p \in \mathcal{P}(A)} \|\mu(p) - \nu(p)\|$. -/
@[expose] def projDist (μ ν : WeakDual ℂ A) : ℝ :=
  sSup ((fun p : A ↦ ‖μ p - ν p‖) '' {p : A | IsStarProjection p})

/-- Definitional unfolding of `WeakDual.projDist`. -/
theorem projDist_def (μ ν : WeakDual ℂ A) :
    μ.projDist ν = sSup ((fun p : A ↦ ‖μ p - ν p‖) '' {p : A | IsStarProjection p}) := rfl

/-- Nonnegativity of `WeakDual.projDist`. -/
theorem projDist_nonneg (μ ν : WeakDual ℂ A) : 0 ≤ μ.projDist ν :=
  le_csSup (bddAbove_image_sub_isStarProjection μ ν) ⟨0, IsStarProjection.zero A, by simp⟩

@[simp, grind =]
theorem projDist_self (μ : WeakDual ℂ A) : μ.projDist μ = 0 := by
  refine le_antisymm (csSup_le (nonempty_image_sub_isStarProjection μ μ) ?_) (projDist_nonneg μ μ)
  rintro _ ⟨p, _, rfl⟩; simp

/-- Symmetry $d_{\mathrm{proj}}(\mu, \nu) = d_{\mathrm{proj}}(\nu, \mu)$. -/
theorem projDist_comm (μ ν : WeakDual ℂ A) : μ.projDist ν = ν.projDist μ := by
  rw [projDist_def, projDist_def]; congr 1; ext r; simp only [mem_image, norm_sub_rev]

/-- Evaluation bound $\|\mu(p) - \nu(p)\| \le d_{\mathrm{proj}}(\mu, \nu)$ on $*$-projections. -/
theorem norm_sub_apply_le_projDist (μ ν : WeakDual ℂ A) {p : A} (hp : IsStarProjection p) :
    ‖μ p - ν p‖ ≤ μ.projDist ν :=
  le_csSup (bddAbove_image_sub_isStarProjection μ ν) ⟨p, hp, rfl⟩

/-- Triangle inequality for `WeakDual.projDist`. -/
theorem projDist_triangle (μ ν ρ : WeakDual ℂ A) :
    μ.projDist ρ ≤ μ.projDist ν + ν.projDist ρ := by
  refine csSup_le (nonempty_image_sub_isStarProjection μ ρ) ?_
  rintro _ ⟨p, hp, rfl⟩
  calc ‖μ p - ρ p‖ = ‖(μ p - ν p) + (ν p - ρ p)‖ := by ring_nf
    _ ≤ ‖μ p - ν p‖ + ‖ν p - ρ p‖ := norm_add_le _ _
    _ ≤ μ.projDist ν + ν.projDist ρ :=
        add_le_add (norm_sub_apply_le_projDist μ ν hp) (norm_sub_apply_le_projDist ν ρ hp)

/-- Whenever $\mu(1_A) = \nu(1_A)$, every $*$-projection $p$ yields a self-adjoint contraction
$2p - 1_A$ with $\|2p - 1_A\| \le 1$, so
$d_{\mathrm{proj}}(\mu, \nu) \le \|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem projDist_le_tvNorm_sub_of_apply_one_eq {μ ν : WeakDual ℂ A} (h1 : μ 1 = ν 1) :
    μ.projDist ν ≤ (μ - ν).tvNorm := by
  refine csSup_le (nonempty_image_sub_isStarProjection μ ν) ?_
  rintro _ ⟨p, hp, rfl⟩; dsimp only
  let v : A := (2 : ℂ) • p - 1
  have hv_star : star v = v := by
    dsimp only [v]; rw [star_sub, star_smul, star_one, hp.isSelfAdjoint.star_eq]; norm_num
  have hv_sq : v * v = 1 := by
    simp only [v, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      hp.isIdempotentElem.eq]; module
  have hv_norm : ‖v‖ ≤ 1 := by
    have hnorm1 : ‖(1 : A)‖ ≤ 1 := by
      rcases subsingleton_or_nontrivial A with _ | _ <;> [simp [Subsingleton.elim (1 : A) 0]; simp]
    have hsq : ‖v‖ ^ 2 ≤ 1 ^ 2 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hv_star, hv_sq]; simpa using hnorm1
    exact (sq_le_sq₀ (norm_nonneg v) zero_le_one).mp hsq
  have happly : (μ - ν) v = (2 : ℂ) * (μ p - ν p) := by
    change μ ((2 : ℂ) • p - 1) - ν ((2 : ℂ) • p - 1) = (2 : ℂ) * (μ p - ν p)
    rw [map_sub, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, h1]; ring
  have hbound := norm_apply_le_two_mul_tvNorm_of_norm_le_one (μ - ν) hv_norm
  rw [happly, norm_mul, Complex.norm_ofNat] at hbound; linarith
end TVNormAndProjDist
end WeakDual

/-! ### 5. Spectral Polar Duality, $L^1$--TV Equality, and Random-Walk Contraction -/

namespace CStarHopfAlgebra
section FiniteSpectrumPolar
variable {A : Type*} [CStarHopfAlgebra A] [FiniteDimensional ℂ A]

private lemma finite_spectrum_real (x : A) : (spectrum ℝ x).Finite := by
  have hspec : spectrum ℂ x = spectrum ℂ (Algebra.lmul ℂ A x) := by
    ext z; rw [spectrum.mem_iff, spectrum.mem_iff, ← (Algebra.lmul ℂ A).commutes z, ← map_sub,
      Algebra.lmul_isUnit_iff]
  have hfinC : (spectrum ℂ x).Finite := hspec ▸ Module.End.finite_spectrum (Algebra.lmul ℂ A x)
  exact (hfinC.preimage (algebraMap ℝ ℂ).injective.injOn).subset fun r hr ↦
    (spectrum.algebraMap_mem_iff ℂ (R := ℝ) (a := x)).mpr hr

private lemma exists_posSupportProj {x : A} (hx : IsSelfAdjoint x) :
    ∃ q : A, IsStarProjection q ∧ q * x = x⁺ := by
  have hfin : (spectrum ℝ x).Finite := finite_spectrum_real x
  let f : ℝ → ℝ := fun t ↦ if 0 < t then 1 else 0
  let q : A := cfc f x
  have hq : IsStarProjection q := TauCeti.isStarProjection_cfc fun t _ ↦ by
    dsimp only [f]; split_ifs <;> simp
  have hqx : q * x = x⁺ := by
    calc q * x = cfc f x * cfc (fun t : ℝ ↦ t) x := by rw [cfc_id' ℝ x hx]
      _ = cfc (fun t : ℝ ↦ f t * t) x :=
          (cfc_mul f (fun t : ℝ ↦ t) x (hfin.continuousOn f) continuousOn_id).symm
      _ = cfc (·⁺ : ℝ → ℝ) x := by
          refine cfc_congr fun t _ ↦ ?_; dsimp only [f, _root_.posPart_def]
          split_ifs with ht <;> [rw [one_mul, max_eq_left ht.le];
            rw [zero_mul, max_eq_right (not_lt.mp ht)]]
      _ = x⁺ := by rw [CFC.posPart_def, cfcₙ_eq_cfc]
  exact ⟨q, hq, hqx⟩
end FiniteSpectrumPolar

section PolarAndContraction
variable {A : Type*} [CStarHopfAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [FiniteDimensional ℂ A]

private lemma exists_selfAdjoint_polar_unitary {x : A} (hx : IsSelfAdjoint x) :
    ∃ u : A, IsSelfAdjoint u ∧ u * u = 1 ∧ ‖u‖ ≤ 1 ∧ u * x = absElem x ∧ u * absElem x = x := by
  have hfin : (spectrum ℝ x).Finite := finite_spectrum_real x
  let s : ℝ → ℝ := fun t ↦ if 0 ≤ t then 1 else -1
  let u : A := cfc s x
  have hu_sa : IsSelfAdjoint u := cfc_predicate s x
  have hu_sq : u * u = 1 := by
    dsimp only [u]
    refine (cfc_mul s s x (hfin.continuousOn s) (hfin.continuousOn s)).symm.trans
      ((cfc_congr fun t _ ↦ ?_).trans (cfc_const_one ℝ x))
    dsimp only [s]; split_ifs <;> norm_num
  have hu_norm : ‖u‖ ≤ 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [sq, ← CStarRing.norm_star_mul_self, hu_sa.star_eq, hu_sq, norm_one]
    nlinarith [norm_nonneg u]
  have hux : u * x = absElem x := by
    calc u * x = cfc s x * cfc (fun t : ℝ ↦ t) x := by rw [cfc_id' ℝ x hx]
      _ = cfc (fun t : ℝ ↦ s t * t) x :=
          (cfc_mul s (fun t : ℝ ↦ t) x (hfin.continuousOn s) continuousOn_id).symm
      _ = cfc (‖·‖ : ℝ → ℝ) x := by
          refine cfc_congr fun t _ ↦ ?_; dsimp only [s, Real.norm_eq_abs]
          split_ifs with ht <;> [rw [one_mul, abs_of_nonneg ht];
            rw [neg_one_mul, abs_of_neg (not_le.mp ht)]]
      _ = absElem x := (CFC.abs_eq_cfc_norm x hx).symm
  exact ⟨u, hu_sa, hu_sq, hu_norm, hux, by rw [← hux, ← mul_assoc, hu_sq, one_mul]⟩

private lemma norm_haarState_mul_le_of_nonneg {b y : A} (hb : ‖b‖ ≤ 1) (hy : 0 ≤ y) :
    ‖haarState A (b * y)‖ ≤ (haarState A y).re := by
  let w : A := CFC.sqrt y
  have hw_nn : 0 ≤ w := CFC.sqrt_nonneg y
  have hw_sq : w * w = y := CFC.sqrt_mul_sqrt_self y hy
  let p : A := star b * w
  have htr : haarState A (b * y) = haarState A (star p * w) := by
    dsimp only [p]
    rw [← hw_sq, ← mul_assoc, haarState_mul_comm (b * w) w, star_mul, hw_nn.isSelfAdjoint.star_eq,
      star_star, mul_assoc]
  have hb_le : b * star b ≤ 1 := by
    have hbb_nn : 0 ≤ b * star b := by simpa only [star_star] using star_mul_self_nonneg (star b)
    have hbb_norm : ‖b * star b‖ ≤ 1 := by
      rw [CStarRing.norm_self_mul_star]; nlinarith [norm_nonneg b]
    exact (CStarAlgebra.norm_le_one_iff_of_nonneg (b * star b) hbb_nn).mp hbb_norm
  have hpp_le : star p * p ≤ y := by
    obtain ⟨d, hd⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (sub_nonneg.mpr hb_le)
    have hw_star : star w = w := hw_nn.isSelfAdjoint.star_eq
    have hdiff : y - star p * p = star (d * w) * (d * w) := by
      calc y - star p * p = star w * 1 * w - star w * (b * star b) * w := by
            dsimp only [p]; rw [mul_one, star_mul, star_star, hw_star, hw_sq]; simp only [mul_assoc]
        _ = star w * (1 - b * star b) * w := by rw [← sub_mul, ← mul_sub]
        _ = star (d * w) * (d * w) := by rw [hd, star_mul]; simp only [mul_assoc]
    exact sub_nonneg.mp (hdiff ▸ star_mul_self_nonneg (d * w))
  have hre_le : (haarState A (star p * p)).re ≤ (haarState A y).re := by
    have hnn := isPositive_haarState.apply_nonneg (sub_nonneg.mpr hpp_le)
    have hre := (Complex.nonneg_iff.mp hnn).1
    rwa [map_sub, Complex.sub_re, sub_nonneg] at hre
  have hww : star w * w = y := by rw [hw_nn.isSelfAdjoint.star_eq, hw_sq]
  have hcs := isPositive_haarState.norm_map_star_mul_sq_le p w
  rw [← htr, hww] at hcs
  have hy_re_nn : 0 ≤ (haarState A y).re :=
    (Complex.nonneg_iff.mp (isPositive_haarState.apply_nonneg hy)).1
  have hsq : ‖haarState A (b * y)‖ ^ 2 ≤ (haarState A y).re ^ 2 :=
    hcs.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right hre_le hy_re_nn)
  exact (sq_le_sq₀ (norm_nonneg _) hy_re_nn).mp hsq

/-- **Total-variation--$L^1(\pi)$ duality**: for every Hermitian functional
$\varphi \in \mathrm{WeakDual}\ \mathbb{C}\ A$,
$\|\varphi\|_{\mathrm{TV}} = \frac{1}{2}\|f_\varphi\|_1$. -/
theorem _root_.WeakDual.tvNorm_eq_half_l1Norm_rieszDensity {φ : WeakDual ℂ A}
    (hφ : ∀ a : A, φ (star a) = star (φ a)) :
    φ.tvNorm = (1 / 2 : ℝ) * l1Norm φ.rieszDensity := by
  let x : A := φ.rieszDensity
  have hx : IsSelfAdjoint x :=
    WeakDual.forall_map_star_iff_isSelfAdjoint_rieszDensity.mp hφ
  obtain ⟨u, _, _, hu_norm, hux, hpolar⟩ := exists_selfAdjoint_polar_unitary hx
  have hsup_eq : sSup ((fun a : A ↦ ‖φ a‖) '' Metric.closedBall (0 : A) 1) = l1Norm x := by
    refine le_antisymm ?_ ?_
    · refine csSup_le (WeakDual.nonempty_image_norm_closedBall φ) ?_
      rintro _ ⟨a, ha, rfl⟩; dsimp only
      have ha_norm : ‖a‖ ≤ 1 := mem_closedBall_zero_iff.mp ha
      have hbu : ‖a * u‖ ≤ 1 :=
        calc ‖a * u‖ ≤ ‖a‖ * ‖u‖ := norm_mul_le a u
          _ ≤ 1 * 1 := mul_le_mul ha_norm hu_norm (norm_nonneg u) zero_le_one
          _ = 1 := one_mul 1
      have hpolar' : u * absElem x = φ.rieszDensity := hpolar
      have hφa : φ a = haarState A ((a * u) * absElem x) := by
        rw [← haarState_mul_rieszDensity, ← hpolar', mul_assoc]
      rw [hφa]; exact norm_haarState_mul_le_of_nonneg hbu (absElem_nonneg x)
    · have hφu : ‖φ u‖ = l1Norm x := by
        rw [← haarState_mul_rieszDensity, show φ.rieszDensity = x from rfl, hux,
          haarState_absElem, Complex.norm_real, Real.norm_of_nonneg (l1Norm_nonneg x)]
      rw [← hφu]
      exact le_csSup (WeakDual.bddAbove_image_norm_closedBall φ)
        ⟨u, mem_closedBall_zero_iff.mpr hu_norm, rfl⟩
  rw [WeakDual.tvNorm_def, hsup_eq]

/-- For any two Hermitian functionals $\varphi_1, \varphi_2 \in \mathrm{WeakDual}\ \mathbb{C}\ A$,
$\|\varphi_1 - \varphi_2\|_{\mathrm{TV}} = \frac{1}{2}\|f_{\varphi_1} - f_{\varphi_2}\|_1$. -/
theorem _root_.WeakDual.tvNorm_sub_eq_half_l1Norm_rieszDensity_sub {φ₁ φ₂ : WeakDual ℂ A}
    (h₁ : ∀ a : A, φ₁ (star a) = star (φ₁ a)) (h₂ : ∀ a : A, φ₂ (star a) = star (φ₂ a)) :
    (φ₁ - φ₂).tvNorm = (1 / 2 : ℝ) * l1Norm (φ₁.rieszDensity - φ₂.rieszDensity) := by
  have hsub : ∀ a : A, (φ₁ - φ₂) (star a) = star ((φ₁ - φ₂) a) := fun a ↦ by
    change φ₁ (star a) - φ₂ (star a) = star (φ₁ a - φ₂ a); rw [h₁, h₂, star_sub]
  rw [WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hsub, WeakDual.rieszDensity_sub]

/-- For any two states $\mu, \nu \in S(A)$,
$\|\mu - \nu\|_{\mathrm{TV}} = \frac{1}{2}\|f_\mu - f_\nu\|_1$. -/
theorem _root_.WeakDual.tvNorm_sub_of_mem_stateSpace {μ ν : WeakDual ℂ A}
    (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A) :
    (μ - ν).tvNorm = (1 / 2 : ℝ) * l1Norm (μ.rieszDensity - ν.rieszDensity) :=
  WeakDual.tvNorm_sub_eq_half_l1Norm_rieszDensity_sub
    (WeakDual.isPositive_of_mem_stateSpace hμ).map_star
    (WeakDual.isPositive_of_mem_stateSpace hν).map_star

/-- Triangle inequality $\|f + g\|_1 \le \|f\|_1 + \|g\|_1$ for self-adjoint elements of $A$. -/
theorem l1Norm_add_le_of_isSelfAdjoint {f g : A} (hf : IsSelfAdjoint f) (hg : IsSelfAdjoint g) :
    l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  let φ := (rieszDensityEquiv A).symm f; let ψ := (rieszDensityEquiv A).symm g
  have hφ_sa : ∀ a : A, φ (star a) = star (φ a) :=
    WeakDual.forall_map_star_iff_isSelfAdjoint_rieszDensity.mpr (by simpa [φ] using hf)
  have hψ_sa : ∀ a : A, ψ (star a) = star (ψ a) :=
    WeakDual.forall_map_star_iff_isSelfAdjoint_rieszDensity.mpr (by simpa [ψ] using hg)
  have hadd_sa : ∀ a : A, (φ + ψ) (star a) = star ((φ + ψ) a) := fun a ↦ by
    change φ (star a) + ψ (star a) = star (φ a + ψ a); rw [hφ_sa, hψ_sa, star_add]
  have htv := WeakDual.tvNorm_add_le φ ψ
  rw [WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hadd_sa,
    WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hφ_sa,
    WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hψ_sa, WeakDual.rieszDensity_add] at htv
  simp only [φ, ψ, WeakDual.rieszDensity_rieszDensityEquiv_symm] at htv; linarith

/-- **Projection total-variation equality** for Hermitian functionals with equal unit value: if
$\mu - \nu$ is Hermitian and $\mu(1_A) = \nu(1_A)$, then
$d_{\mathrm{proj}}(\mu, \nu) = \|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem _root_.WeakDual.projDist_eq_tvNorm_sub {μ ν : WeakDual ℂ A}
    (hsa : ∀ a : A, (μ - ν) (star a) = star ((μ - ν) a)) (h1 : μ 1 = ν 1) :
    μ.projDist ν = (μ - ν).tvNorm := by
  refine le_antisymm (WeakDual.projDist_le_tvNorm_sub_of_apply_one_eq h1) ?_
  let φ := μ - ν; let x := φ.rieszDensity
  have hx : IsSelfAdjoint x :=
    WeakDual.forall_map_star_iff_isSelfAdjoint_rieszDensity.mp hsa
  obtain ⟨q, hq, hqx⟩ := exists_posSupportProj hx
  have hπx : haarState A x = 0 := by rw [haarState_rieszDensity]; exact sub_eq_zero.mpr h1
  have hpos_eq_neg : haarState A x⁺ = haarState A x⁻ := by
    refine sub_eq_zero.mp ?_; rw [← map_sub, CFC.posPart_sub_negPart x hx, hπx]
  have hl1 : l1Norm x = 2 * (haarState A x⁺).re := by
    rw [l1Norm_eq_add_posPart_negPart hx, ← hpos_eq_neg, two_mul]
  have htv : φ.tvNorm = (haarState A x⁺).re := by
    rw [WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hsa, show φ.rieszDensity = x from rfl, hl1]
    ring
  have hφq : ‖μ q - ν q‖ = (haarState A x⁺).re := by
    have hnn := isPositive_haarState.apply_nonneg (CFC.posPart_nonneg x)
    have hval : μ q - ν q = haarState A x⁺ := by
      change φ q = haarState A x⁺
      rw [← haarState_mul_rieszDensity, show φ.rieszDensity = x from rfl, hqx]
    rw [hval]; exact (congrArg Complex.re (Complex.eq_coe_norm_of_nonneg hnn)).symm
  rw [show (μ - ν).tvNorm = φ.tvNorm from rfl, htv, ← hφq]
  exact WeakDual.norm_sub_apply_le_projDist μ ν hq

/-- If $\mu - \nu$ is Hermitian and $\mu(1_A) = \nu(1_A)$, then
$d_{\mathrm{proj}}(\mu, \nu) = \frac{1}{2}\|f_\mu - f_\nu\|_1$. -/
theorem _root_.WeakDual.projDist_eq_half_l1Norm_rieszDensity_sub {μ ν : WeakDual ℂ A}
    (hsa : ∀ a : A, (μ - ν) (star a) = star ((μ - ν) a)) (h1 : μ 1 = ν 1) :
    μ.projDist ν = (1 / 2 : ℝ) * l1Norm (μ.rieszDensity - ν.rieszDensity) := by
  rw [WeakDual.projDist_eq_tvNorm_sub hsa h1, WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hsa,
    WeakDual.rieszDensity_sub]

/-- **State projection total-variation identity**: for any two states
$\mu, \nu \in S(A)$, $d_{\mathrm{proj}}(\mu, \nu) = \|\mu - \nu\|_{\mathrm{TV}}$. -/
theorem _root_.WeakDual.projDist_eq_tvNorm_sub_of_mem_stateSpace {μ ν : WeakDual ℂ A}
    (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A) :
    μ.projDist ν = (μ - ν).tvNorm := by
  refine WeakDual.projDist_eq_tvNorm_sub (fun a ↦ ?_) ?_
  · change μ (star a) - ν (star a) = star (μ a - ν a)
    rw [(WeakDual.isPositive_of_mem_stateSpace hμ).map_star,
      (WeakDual.isPositive_of_mem_stateSpace hν).map_star, star_sub]
  · rw [TauCeti.map_one_of_mem_stateSpace hμ, TauCeti.map_one_of_mem_stateSpace hν]

/-- **State projection distance and noncommutative $L^1(\pi)$-distance**: for any two states
$\mu, \nu \in S(A)$, $d_{\mathrm{proj}}(\mu, \nu) = \frac{1}{2}\|f_\mu - f_\nu\|_1$. -/
theorem _root_.WeakDual.projDist_eq_half_l1Norm_rieszDensity_sub_of_mem_stateSpace
    {μ ν : WeakDual ℂ A} (hμ : μ ∈ TauCeti.stateSpace A) (hν : ν ∈ TauCeti.stateSpace A) :
    μ.projDist ν = (1 / 2 : ℝ) * l1Norm (μ.rieszDensity - ν.rieszDensity) := by
  rw [WeakDual.projDist_eq_tvNorm_sub_of_mem_stateSpace hμ hν,
    WeakDual.tvNorm_sub_of_mem_stateSpace hμ hν]

/-- Antipode pullback preserves the total variation norm on $\mathrm{WeakDual}\ \mathbb{C}\ A$. -/
@[simp, grind =]
theorem _root_.WeakDual.tvNorm_antipodePullback (φ : WeakDual ℂ A) :
    φ.antipodePullback.tvNorm = φ.tvNorm := by
  have hle : ∀ ψ : WeakDual ℂ A, ψ.antipodePullback.tvNorm ≤ ψ.tvNorm := fun ψ ↦ by
    rw [WeakDual.tvNorm_def]
    have hsup : sSup ((fun a : A ↦ ‖ψ.antipodePullback a‖) '' Metric.closedBall (0 : A) 1) ≤
        2 * ψ.tvNorm := by
      refine csSup_le (WeakDual.nonempty_image_norm_closedBall _) ?_
      rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [WeakDual.antipodePullback_apply]
      exact WeakDual.norm_apply_le_two_mul_tvNorm_of_norm_le_one ψ
        (by rw [norm_antipode]; exact mem_closedBall_zero_iff.mp ha)
    linarith
  exact le_antisymm (hle φ)
    (by simpa only [WeakDual.antipodePullback_antipodePullback] using hle φ.antipodePullback)

/-- Left convolution by a state $\nu \in S(A)$ contracts `WeakDual.tvNorm`. -/
theorem _root_.WeakDual.tvNorm_conv_le {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (φ : WeakDual ℂ A) : (ν.conv φ).tvNorm ≤ φ.tvNorm := by
  rw [WeakDual.tvNorm_def]
  have hsup : sSup ((fun a : A ↦ ‖ν.conv φ a‖) '' Metric.closedBall (0 : A) 1) ≤ 2 * φ.tvNorm := by
    refine csSup_le (WeakDual.nonempty_image_norm_closedBall _) ?_
    rintro _ ⟨a, ha, rfl⟩; dsimp only; rw [WeakDual.conv_apply_eq_markovSlice]
    exact WeakDual.norm_apply_le_two_mul_tvNorm_of_norm_le_one φ
      ((norm_markovSlice_le hν a).trans (mem_closedBall_zero_iff.mp ha))
  linarith

/-- Right convolution by a state $\nu \in S(A)$ contracts `WeakDual.tvNorm`. -/
theorem _root_.WeakDual.tvNorm_conv_right_le {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (φ : WeakDual ℂ A) : (φ.conv ν).tvNorm ≤ φ.tvNorm := by
  calc (φ.conv ν).tvNorm = (φ.conv ν).antipodePullback.tvNorm :=
        (WeakDual.tvNorm_antipodePullback _).symm
    _ = (ν.antipodePullback.conv φ.antipodePullback).tvNorm := by
        rw [WeakDual.conv_antipodePullback]
    _ ≤ φ.antipodePullback.tvNorm :=
        WeakDual.tvNorm_conv_le (WeakDual.antipodePullback_mem_stateSpace hν) φ.antipodePullback
    _ = φ.tvNorm := WeakDual.tvNorm_antipodePullback φ

/-- **Total-variation contraction under Markov convolution**: for any state $\nu \in S(A)$ and
functionals $\varphi_1, \varphi_2 \in \mathrm{WeakDual}\ \mathbb{C}\ A$,
$\|\nu \star \varphi_1 - \nu \star \varphi_2\|_{\mathrm{TV}} \le
\|\varphi_1 - \varphi_2\|_{\mathrm{TV}}$. -/
theorem _root_.WeakDual.tvNorm_conv_sub_le {ν : WeakDual ℂ A} (hν : ν ∈ TauCeti.stateSpace A)
    (φ₁ φ₂ : WeakDual ℂ A) :
    (ν.conv φ₁ - ν.conv φ₂).tvNorm ≤ (φ₁ - φ₂).tvNorm := by
  have hsub : ν.conv φ₁ - ν.conv φ₂ = ν.conv (φ₁ - φ₂) := by
    rw [sub_eq_add_neg, sub_eq_add_neg, WeakDual.conv_add]; congr 1
    simpa only [neg_one_smul] using (WeakDual.conv_smul (-1 : ℂ) ν φ₂).symm
  rw [hsub]; exact WeakDual.tvNorm_conv_le hν (φ₁ - φ₂)

/-- **Noncommutative $L^1(\pi)$-contraction of Van Daele density convolution**: for every state
$\nu \in S(A)$ and self-adjoint $g \in A$, $\|f_\nu \mathbin{\tilde{\star}} g\|_1 \le \|g\|_1$. -/
theorem l1Norm_densityConv_le_of_isSelfAdjoint {ν : WeakDual ℂ A}
    (hν : ν ∈ TauCeti.stateSpace A) {g : A} (hg : IsSelfAdjoint g) :
    l1Norm (densityConv ν.rieszDensity g) ≤ l1Norm g := by
  let φ := (rieszDensityEquiv A).symm g
  have hφg : φ.rieszDensity = g := WeakDual.rieszDensity_rieszDensityEquiv_symm g
  have hφ_sa : ∀ a : A, φ (star a) = star (φ a) :=
    WeakDual.forall_map_star_iff_isSelfAdjoint_rieszDensity.mpr (hφg ▸ hg)
  have hconv_sa : ∀ a : A, (ν.conv φ) (star a) = star ((ν.conv φ) a) := fun a ↦ by
    rw [WeakDual.conv_apply_eq_markovSlice,
      markovSlice_star (WeakDual.isPositive_of_mem_stateSpace hν), hφ_sa,
      ← WeakDual.conv_apply_eq_markovSlice]
  have hle := WeakDual.tvNorm_conv_le hν φ
  rw [WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hconv_sa,
    WeakDual.tvNorm_eq_half_l1Norm_rieszDensity hφ_sa, WeakDual.rieszDensity_conv, hφg] at hle
  linarith
end PolarAndContraction
end CStarHopfAlgebra

/-! ### 6. Concrete Witnesses on $\mathbb{C}$ and Non-Abelian $\mathcal{B}(\mathbb{C}^2)$ -/

namespace CStarHopfAlgebra

/-- On $\mathbb{C}$, `rieszDensityEquiv ℂ` evaluates a functional at $1$. -/
@[simp, grind =]
theorem rieszDensity_complex (φ : WeakDual ℂ ℂ) : φ.rieszDensity = φ 1 := by
  refine WeakDual.rieszDensity_eq_iff.mpr fun z ↦ ?_
  rw [haarState_complex_apply, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]

theorem rieszDensityEquiv_complex_apply (φ : WeakDual ℂ ℂ) : rieszDensityEquiv ℂ φ = φ 1 :=
  rieszDensity_complex φ

/-- On $\mathbb{C}$, Van Daele's density convolution reduces to complex multiplication. -/
@[simp, grind =]
theorem densityConv_complex (w z : ℂ) : densityConv w z = w * z := by
  have hz : z = z • (1 : ℂ) := (mul_one z).symm
  conv_lhs => rw [hz]
  rw [densityConv_smul, densityConv_one, haarState_complex_apply, smul_eq_mul, smul_eq_mul,
    mul_one, mul_comm]

/-- On $\mathbb{C}$, `absElem z` equals `(‖z‖ : ℂ)`. -/
@[simp, grind =]
theorem absElem_complex (z : ℂ) : absElem z = (‖z‖ : ℂ) := by
  rw [absElem_def, CFC.sqrt_eq_iff (star z * z) (‖z‖ : ℂ) (star_mul_self_nonneg z)
    (Complex.zero_le_real.mpr (norm_nonneg z))]
  rw [Complex.star_def, Complex.conj_mul', sq]

/-- On $\mathbb{C}$, the noncommutative $L^1(\pi)$-norm coincides with the complex modulus. -/
@[simp, grind =]
theorem l1Norm_complex (z : ℂ) : l1Norm z = ‖z‖ := by
  rw [l1Norm_def, absElem_complex, haarState_complex_apply, Complex.ofReal_re]

/-- On $\mathbb{C}$, `tvNorm φ` equals $\frac{1}{2}\|\varphi(1)\|$. -/
theorem tvNorm_complex (φ : WeakDual ℂ ℂ) : φ.tvNorm = (1 / 2 : ℝ) * ‖φ 1‖ := by
  refine le_antisymm ?_ ?_
  · rw [WeakDual.tvNorm_def]
    have hsup : sSup ((fun z : ℂ ↦ ‖φ z‖) '' Metric.closedBall (0 : ℂ) 1) ≤ ‖φ 1‖ := by
      refine csSup_le (WeakDual.nonempty_image_norm_closedBall φ) ?_
      rintro _ ⟨z, hz, rfl⟩; dsimp only
      have hφz : φ z = z * φ 1 := by
        conv_lhs => rw [← mul_one z, ← smul_eq_mul]
        rw [map_smul, smul_eq_mul]
      rw [hφz, norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (mem_closedBall_zero_iff.mp hz)
    linarith
  · have h1 := WeakDual.norm_apply_le_two_mul_tvNorm_of_norm_le_one φ (a := (1 : ℂ)) (by simp)
    linarith

@[simp, grind =]
theorem tvNorm_counitState_complex : (counitState ℂ).tvNorm = 1 / 2 :=
  WeakDual.tvNorm_of_mem_stateSpace counitState_mem_stateSpace

/-- On $\mathbb{C}$, the Haar state has total variation norm $1 / 2$. -/
theorem tvNorm_haarState_complex : (haarState ℂ).tvNorm = 1 / 2 := by
  rw [haarState_complex, tvNorm_counitState_complex]

/-- Positive projection-distance witness on $\mathbb{C}$:
$d_{\mathrm{proj}}(\pi_{\mathbb{C}}, 0) = 1$. -/
theorem projDist_haarState_zero_complex : (haarState ℂ).projDist (0 : WeakDual ℂ ℂ) = 1 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (WeakDual.nonempty_image_sub_isStarProjection _ _) ?_
    rintro _ ⟨p, hp, rfl⟩; dsimp only
    have h0 : (0 : WeakDual ℂ ℂ) p = 0 := rfl
    rw [h0, sub_zero, haarState_complex_apply]; exact hp.norm_le
  · have h1 : ‖haarState ℂ 1 - (0 : WeakDual ℂ ℂ) 1‖ ≤
        (haarState ℂ).projDist (0 : WeakDual ℂ ℂ) :=
      WeakDual.norm_sub_apply_le_projDist _ _ (IsStarProjection.one ℂ)
    have h0 : (0 : WeakDual ℂ ℂ) 1 = 0 := rfl
    simpa only [h0, sub_zero, haarState_complex_apply, norm_one] using h1

/-- Non-abelian state-separation witness on $\mathcal{B}(\mathbb{C}^2)$: the two orthogonal pure
vector states at the standard basis vectors of `EuclideanSpace ℂ (Fin 2)` lie at maximal projection
distance $d_{\mathrm{proj}}(\omega_0, \omega_1) = 1$. -/
theorem projDist_vectorFunctional_finTwo_single_zero_one :
    let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 0 1
    let e₁ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single 1 1
    (WeakDual.vectorFunctional e₀).projDist (WeakDual.vectorFunctional e₁) = 1 := by
  intro e₀ e₁
  obtain ⟨hω₀, hp₀_eq, _, _, _⟩ :=
    CStarAlgebra.supportProjection_vectorFunctional_finTwo_single_zero
  have horth_basis := EuclideanSpace.orthonormal_single (𝕜 := ℂ) (ι := Fin 2)
  have hω₁ : WeakDual.vectorFunctional e₁ ∈
      TauCeti.stateSpace (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
    WeakDual.vectorFunctional_mem_stateSpace (horth_basis.1 1)
  let p₀ := (WeakDual.vectorFunctional e₀).supportProjection
    (WeakDual.isPositive_of_mem_stateSpace hω₀)
  have hp₀ : IsStarProjection p₀ := WeakDual.isStarProjection_supportProjection _ _
  refine le_antisymm ?_ ?_
  · refine csSup_le (WeakDual.nonempty_image_sub_isStarProjection _ _) ?_
    rintro _ ⟨p, hp, rfl⟩; dsimp only
    have hnn₀ := (WeakDual.isPositive_of_mem_stateSpace hω₀).apply_nonneg hp.nonneg
    have hnn₁ := (WeakDual.isPositive_of_mem_stateSpace hω₁).apply_nonneg hp.nonneg
    have hle₀ : ‖WeakDual.vectorFunctional e₀ p‖ ≤ 1 :=
      (TauCeti.norm_apply_le_of_mem_stateSpace hω₀ p).trans hp.norm_le
    have hle₁ : ‖WeakDual.vectorFunctional e₁ p‖ ≤ 1 :=
      (TauCeti.norm_apply_le_of_mem_stateSpace hω₁ p).trans hp.norm_le
    rw [Complex.eq_coe_norm_of_nonneg hnn₀, Complex.eq_coe_norm_of_nonneg hnn₁,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    exact abs_sub_le_iff.mpr ⟨by linarith [norm_nonneg (WeakDual.vectorFunctional e₁ p)],
      by linarith [norm_nonneg (WeakDual.vectorFunctional e₀ p)]⟩
  · have hval₀ : WeakDual.vectorFunctional e₀ p₀ = 1 := WeakDual.apply_supportProjection_eq_one hω₀
    have horth : p₀ e₁ = 0 := by
      have hp₀_eq' : p₀ = InnerProductSpace.rankOne ℂ e₀ e₀ := hp₀_eq
      rw [hp₀_eq', InnerProductSpace.rankOne_apply]
      have h01 : ⟪e₀, e₁⟫_ℂ = 0 := horth_basis.2 (by decide)
      rw [h01, zero_smul]
    have hval₁ : WeakDual.vectorFunctional e₁ p₀ = 0 := by
      rw [WeakDual.vectorFunctional_apply, horth, inner_zero_right]
    have hle := WeakDual.norm_sub_apply_le_projDist
      (WeakDual.vectorFunctional e₀) (WeakDual.vectorFunctional e₁) hp₀
    simpa only [hval₀, hval₁, sub_zero, norm_one] using hle

end CStarHopfAlgebra

end
end
