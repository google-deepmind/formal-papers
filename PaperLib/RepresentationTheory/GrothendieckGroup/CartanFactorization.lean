module

public import PaperLib.RepresentationTheory.GrothendieckGroup.BrauerTriangle
public import PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal.Artin
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.NumberTheory.Padics.RingHoms
public import TauCeti.Algebra.Module.ProjectiveCover.Basic
public import TauCeti.Algebra.MonoidAlgebra.CyclicTwo
public import TauCeti.RepresentationTheory.LinearCharacter.Basic

import Mathlib.RepresentationTheory.Maschke
import TauCeti.Algebra.Module.ProjectiveCover.Simple
import TauCeti.Algebra.MonoidAlgebra.LocalRing
import TauCeti.RepresentationTheory.GrothendieckGroup.Artinian
import TauCeti.RepresentationTheory.GrothendieckGroup.EulerDuality
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.PGroup
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
import TauCeti.RepresentationTheory.LinearCharacter.OrderTwo
import TauCeti.RingTheory.Semisimple.Schur

/-!
# Cartan--Brauer Factorizations, Positive Definiteness, and the Dyadic $C_2$ Triangle

Over an $\mathfrak{m}_R$-adically complete characteristic-zero modular system $(K, R, k)$ for a
finite group $G$, this module builds on
`PaperLib.RepresentationTheory.GrothendieckGroup.BrauerTriangle` and
`PaperLib.RepresentationTheory.GrothendieckGroup.ProjectiveIdeal` to establish:

1. **Multiplicity reciprocity and Cartan factorizations**: the Brauer lift matrix $E$,
   multiplicity reciprocity $E_{r, i} \delta_r = D_{r, i} d_i$, the general-field symmetrized Gram
   identity $\Delta_k C = E^{\mathsf{T}} \Delta_K E$, symmetry of $\Delta_k C$, and Brauer's
   symmetric split-system factorization $C = D^{\mathsf{T}} D$.
2. **Injectivity and positive definiteness**: injectivity of $e : K_0(\mathrm{proj}\,k[G]) \to
   G_0(K[G])$, strict positive definiteness of $\Delta_k C$ (and of $C$ in a splitting modular
   system), and strict positivity $\det C > 0$.
3. **Explicit dyadic $C_2$ modular system**: concrete verification on
   $(\mathbb{Q}_2, \mathbb{Z}_2, \mathbb{F}_2)[C_2]$ yielding $D = \binom{1}{1}$,
   $C = D^{\mathsf{T}} D = (2)$, and $\det C = 2 > 0$.

## Main declarations

- `TauCeti.brauerLiftMatrix`, `TauCeti.brauerLiftMatrix_apply`,
  `TauCeti.brauerLiftMatrix_mul_finrank_end_eq`,
  `TauCeti.diagonal_mul_brauerLiftMatrix_eq_decompositionMatrix_mul_diagonal`,
  `TauCeti.cartanMatrix_eq_decompositionMatrix_transpose_mul_brauerLiftMatrix`
- `TauCeti.diagonal_mul_cartanMatrix_eq_brauerLiftMatrix_transpose_mul`,
  `TauCeti.isSymm_diagonal_mul_cartanMatrix`,
  `TauCeti.cartanMatrix_eq_decompositionMatrix_transpose_mul`,
  `TauCeti.isSymm_cartanMatrix_of_split`
- `TauCeti.brauerLiftK0_injective`, `TauCeti.dotProduct_mulVec_diagonal_cartanMatrix_pos`,
  `TauCeti.posDef_diagonal_mul_cartanMatrix`, `TauCeti.posDef_cartanMatrix`,
  `TauCeti.dotProduct_mulVec_cartanMatrix_pos`, `TauCeti.det_cartanMatrix_pos`
- `TauCeti.cyclicTwoRatPadicSimple`, `TauCeti.cyclicTwoZModTwoSimple`,
  `TauCeti.cyclicTwoZModTwoProj`, `TauCeti.decompositionMatrix_cyclicTwo_padic`,
  `TauCeti.cartanMatrix_cyclicTwo_zmodTwo`, `TauCeti.det_cartanMatrix_cyclicTwo_zmodTwo`,
  `TauCeti.brauerLiftK0_cyclicTwoZModTwoProj`, `TauCeti.decompositionMapK0_cyclicTwoRatPadicSimple`
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Function
open scoped _root_.MonoidAlgebra Matrix ModuleCat.Algebra

universe u

section CartanFactorization

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K]
  [Field k] [Algebra R k] [Group G] [Finite G]

section Matrices

variable {J I : Type*}
variable (V : J → FGModuleCat.{u} K[G])
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G])

/-- **Brauer lift matrix** $E \in \mathrm{Mat}_{J \times I}(\mathbb{Z})$ whose $(r, i)$ entry is the
multiplicity coordinate $[e([P_i]) : V_r]$ in $G_0(K[G])$. -/
noncomputable def brauerLiftMatrix [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    Matrix J I ℤ :=
  Matrix.of fun r i ↦
    @jordanHolderCoordinate K[G] _ (IsArtinianRing.of_finite K K[G]) (V r) _ _
      (brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P i)))

/-- Entry formula for `TauCeti.brauerLiftMatrix`: the `(r, i)` entry is the Jordan--Hölder
multiplicity `[e([P_i]) : V_r]` in `G₀(K[G])`. -/
@[simp]
theorem brauerLiftMatrix_apply [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [IsArtinianRing K[G]]
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (r : J) (i : I) :
    brauerLiftMatrix V P hπ_surj hπ_ker r i =
      jordanHolderCoordinate K[G] (V r)
        (brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P i))) := by
  change @jordanHolderCoordinate K[G] _ (IsArtinianRing.of_finite K K[G]) (V r) _ _ _ =
    @jordanHolderCoordinate K[G] _ _ (V r) _ _ _
  congr!

variable [IsFractionRing R K]

/-- **General-field unsymmetrized Cartan factorization** $C = D^{\mathsf{T}} E$ in
$M_I(\mathbb{Z})$, expressing $c_{k[G]} = d \circ e$ in the ordinary and modular
simple-class bases. -/
theorem cartanMatrix_eq_decompositionMatrix_transpose_mul_brauerLiftMatrix
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsArtinianRing k[G]]
    [Fintype J] [Fintype I]
    [∀ r, IsSimpleModule K[G] (V r)]
    (hVnoniso : Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s))
    (hVexhaustive : IsExhaustiveSimpleFamily V)
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    [∀ i, IsSimpleModule k[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
      (decompositionMatrix V S hπ_surj hπ_ker)ᵀ *
        brauerLiftMatrix V P hπ_surj hπ_ker := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  let bV := simpleClassBasis V hVnoniso hVexhaustive
  have hexp (j : I) : brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P j)) =
      ∑ r, brauerLiftMatrix V P hπ_surj hπ_ker r j • ExactK0.of (V r) := by
    refine (bV.sum_repr _).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [simpleClassBasis_repr_apply, simpleClassBasis_apply, brauerLiftMatrix_apply]
  apply Matrix.ext
  intro i j
  rw [cartanMatrix_apply_eq_projectiveSimplePairing, projectiveSimplePairing_of_left,
    ← decompositionMapK0_brauerLiftK0 (K := K) hπ_surj hπ_ker, hexp j, map_sum, map_sum]
  change (∑ r, jordanHolderCoordinate k[G] (S i)
      (decompositionMapK0 hπ_surj hπ_ker
        (brauerLiftMatrix V P hπ_surj hπ_ker r j • ExactK0.of (V r)))) =
    ((decompositionMatrix V S hπ_surj hπ_ker)ᵀ * brauerLiftMatrix V P hπ_surj hπ_ker) i j
  rw [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, map_zsmul, map_zsmul, smul_eq_mul, ← decompositionMatrix_apply,
    mul_comm]

variable [CharZero K]

/-- **Brauer multiplicity reciprocity over general fields:**
$[e([P_i]) : V_r] \cdot \dim_K \mathrm{End}_{K[G]}(V_r) =
[d([V_r]) : S_i] \cdot \dim_k \mathrm{End}_{k[G]}(S_i)$. -/
theorem brauerLiftMatrix_mul_finrank_end_eq [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
    [∀ r, IsSimpleModule K[G] (V r)] [∀ i, IsSimpleModule k[G] (S i)]
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (r : J) (i : I) :
    brauerLiftMatrix V P hπ_surj hπ_ker r i *
        (Module.finrank K (Module.End K[G] (V r)) : ℤ) =
      decompositionMatrix V S hπ_surj hπ_ker r i *
        (Module.finrank k (Module.End k[G] (S i)) : ℤ) := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : Module.Finite k k[G] := .of_basis (MonoidAlgebra.basis G k)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  let _ : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : IsSemisimpleRing K[G] := inferInstance
  have hrec := homPairingK_brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P i))
    (ExactK0.of (V r))
  have hrhs : projectiveExtEuler k k[G] (ExactK0.of.{u} (P i))
      (decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (V r))) =
      decompositionMatrix V S hπ_surj hπ_ker r i *
        (Module.finrank k (Module.End k[G] (S i)) : ℤ) := by
    rw [(hf i).projectiveExtEuler_of_eq_jordanHolderCoordinate_mul, decompositionMatrix_apply]
  let PVr : (finiteProjectiveModules K[G]).FullSubcategory :=
    ⟨(V r).obj, finiteModules_le_finiteProjectiveModules K[G] (V r).obj (V r).property⟩
  have hPVr_cov : IsProjectiveCover (LinearMap.id : PVr.obj →ₗ[K[G]] (V r)) :=
    isProjectiveCover_id
  have hlhs : homPairingK (brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P i)))
      (ExactK0.of (V r)) =
      brauerLiftMatrix V P hπ_surj hπ_ker r i *
        (Module.finrank K (Module.End K[G] (V r)) : ℤ) := by
    rw [homPairingK_comm, ← cartanMap_of K[G] PVr, homPairingK_cartanMap,
      hPVr_cov.projectiveExtEuler_of_eq_jordanHolderCoordinate_mul, brauerLiftMatrix_apply]
  exact hlhs.symm.trans (hrec.trans hrhs)

/-- **Matrix multiplicity reciprocity** $\Delta_K E = D \Delta_k$ over general fields, where
$\Delta_K = \mathrm{diag}(\dim_K \mathrm{End}_{K[G]}(V_r))$ and
$\Delta_k = \mathrm{diag}(\dim_k \mathrm{End}_{k[G]}(S_i))$. -/
theorem diagonal_mul_brauerLiftMatrix_eq_decompositionMatrix_mul_diagonal
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [Fintype J] [DecidableEq J]
    [Fintype I] [DecidableEq I]
    [∀ r, IsSimpleModule K[G] (V r)] [∀ i, IsSimpleModule k[G] (S i)]
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    Matrix.diagonal (fun r ↦ (Module.finrank K (Module.End K[G] (V r)) : ℤ)) *
        brauerLiftMatrix V P hπ_surj hπ_ker =
      decompositionMatrix V S hπ_surj hπ_ker *
        Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) := by
  ext r i
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal, mul_comm]
  exact brauerLiftMatrix_mul_finrank_end_eq V P S hf hπ_surj hπ_ker r i

/-- **General-field symmetrized Cartan--Brauer Gram factorization**
$\Delta_k C = E^{\mathsf{T}} \Delta_K E$, where
$\Delta_k = \mathrm{diag}(\dim_k \mathrm{End}_{k[G]}(S_i))$
and $\Delta_K = \mathrm{diag}(\dim_K \mathrm{End}_{K[G]}(V_r))$. -/
theorem diagonal_mul_cartanMatrix_eq_brauerLiftMatrix_transpose_mul
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsArtinianRing k[G]]
    [Fintype J] [DecidableEq J] [Fintype I] [DecidableEq I]
    [∀ r, IsSimpleModule K[G] (V r)]
    (hVnoniso : Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s))
    (hVexhaustive : IsExhaustiveSimpleFamily V)
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    [∀ i, IsSimpleModule k[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) *
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
      (brauerLiftMatrix V P hπ_surj hπ_ker)ᵀ *
        Matrix.diagonal (fun r ↦ (Module.finrank K (Module.End K[G] (V r)) : ℤ)) *
          brauerLiftMatrix V P hπ_surj hπ_ker := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : Module.Finite k k[G] := .of_basis (MonoidAlgebra.basis G k)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  let _ : IsArtinianRing k[G] := IsArtinianRing.of_finite k k[G]
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  have : IsSemisimpleRing K[G] := inferInstance
  ext i j
  rw [Matrix.diagonal_mul, cartanMatrix_apply_eq_projectiveSimplePairing, mul_comm,
    ← projectiveExtEuler_of_left_eq_projectiveSimplePairing_mul P S hind hPnoniso hPexhaustive
        hSnoniso hSexhaustive hf,
    ← decompositionMapK0_brauerLiftK0 (K := K) hπ_surj hπ_ker,
    ← homPairingK_brauerLiftK0 (K := K) hπ_surj hπ_ker]
  let bV := simpleClassBasis V hVnoniso hVexhaustive
  have hexp (c : I) : brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P c)) =
      ∑ r, brauerLiftMatrix V P hπ_surj hπ_ker r c • ExactK0.of (V r) := by
    refine (bV.sum_repr _).symm.trans (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [simpleClassBasis_repr_apply, simpleClassBasis_apply, brauerLiftMatrix_apply]
  rw [hexp i, map_sum]
  simp only [LinearMap.sum_apply, map_zsmul, LinearMap.smul_apply, smul_eq_mul]
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.transpose_apply, Matrix.diagonal_mul]
  let PVr : (finiteProjectiveModules K[G]).FullSubcategory :=
    ⟨(V r).obj, finiteModules_le_finiteProjectiveModules K[G] (V r).obj (V r).property⟩
  have hPVr_cov : IsProjectiveCover (LinearMap.id : PVr.obj →ₗ[K[G]] (V r)) :=
    isProjectiveCover_id
  have hVr : homPairingK (ExactK0.of (V r))
      (brauerLiftK0 (K := K) hπ_surj hπ_ker (ExactK0.of.{u} (P j))) =
      brauerLiftMatrix V P hπ_surj hπ_ker r j *
        (Module.finrank K (Module.End K[G] (V r)) : ℤ) := by
    rw [← cartanMap_of K[G] PVr, homPairingK_cartanMap,
      hPVr_cov.projectiveExtEuler_of_eq_jordanHolderCoordinate_mul, brauerLiftMatrix_apply]
  rw [hVr]
  ring

/-- **Brauer's Cartan factorization $C = D^{\mathsf{T}} D$ in a splitting modular system.** When
every ordinary simple $V_r$ and every modular simple $S_i$ is absolutely simple
($\dim_K \mathrm{End}_{K[G]}(V_r) = 1$ and $\dim_k \mathrm{End}_{k[G]}(S_i) = 1$), the Cartan
matrix factors as $C = D^{\mathsf{T}} D$. -/
theorem cartanMatrix_eq_decompositionMatrix_transpose_mul
    [IsAdicComplete (IsLocalRing.maximalIdeal R) R] [IsArtinianRing k[G]]
    [Fintype J] [Fintype I]
    [∀ r, IsSimpleModule K[G] (V r)]
    (hVnoniso : Pairwise fun r s ↦ IsEmpty ((V r : Type u) ≃ₗ[K[G]] V s))
    (hVexhaustive : IsExhaustiveSimpleFamily V)
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    [∀ i, IsSimpleModule k[G] (S i)]
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (hVsplit : ∀ r, Module.finrank K (Module.End K[G] (V r)) = 1)
    (hSsplit : ∀ i, Module.finrank k (Module.End k[G] (S i)) = 1) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
      (decompositionMatrix V S hπ_surj hπ_ker)ᵀ *
        decompositionMatrix V S hπ_surj hπ_ker := by
  classical
  let _ := Fintype.ofFinite G
  have hED : brauerLiftMatrix V P hπ_surj hπ_ker = decompositionMatrix V S hπ_surj hπ_ker := by
    ext r i
    have h := brauerLiftMatrix_mul_finrank_end_eq V P S hf hπ_surj hπ_ker r i
    simpa only [hVsplit r, hSsplit i, Nat.cast_one, mul_one] using h
  have hfac := diagonal_mul_cartanMatrix_eq_brauerLiftMatrix_transpose_mul V P S hVnoniso
    hVexhaustive hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker
  simpa only [hSsplit, hVsplit, Nat.cast_one, Matrix.diagonal_one, Matrix.one_mul,
    Matrix.mul_one, hED]
    using hfac

end Matrices

end CartanFactorization


section CartanInjectiveAndPosDef

section CompletePosDef

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [IsAdicComplete (IsLocalRing.maximalIdeal R) R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Group G] [Finite G]

/-- **Injectivity of the Brauer lift $e : K_0(\mathrm{proj}\,k[G]) \to_+ G_0(K[G])$.** -/
theorem brauerLiftK0_injective
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    Injective (brauerLiftK0 (K := K) (G := G) hπ_surj hπ_ker) := by
  refine Function.Injective.of_comp (f := decompositionMapK0 (K := K) (G := G) hπ_surj hπ_ker) ?_
  have hcomp : (decompositionMapK0 (K := K) (G := G) hπ_surj hπ_ker) ∘
      (brauerLiftK0 (K := K) (G := G) hπ_surj hπ_ker) = cartanMap k[G] :=
    funext (decompositionMapK0_brauerLiftK0 hπ_surj hπ_ker)
  rw [hcomp]
  exact cartanMap_groupAlgebra_injective (k := k) (G := G)

variable [CharZero K]
variable {I : Type*} [Fintype I]
variable (P : I → (finiteProjectiveModules k[G]).FullSubcategory)
variable (S : I → FGModuleCat.{u} k[G]) [∀ i, IsSimpleModule k[G] (S i)]

include K in
/-- **Symmetry of the scaled Cartan matrix** $\Delta_k C$ in any complete characteristic-zero
discrete valuation ring modular system. -/
theorem isSymm_diagonal_mul_cartanMatrix
    [IsArtinianRing k[G]] [DecidableEq I]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    (Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) *
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsSymm := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  obtain ⟨n, V, hV, hVnoniso, hVexhaustive⟩ := exists_isExhaustiveSimpleFamily K[G]
  let _ : ∀ r, IsSimpleModule K[G] (V r) := hV
  rw [Matrix.IsSymm,
    diagonal_mul_cartanMatrix_eq_brauerLiftMatrix_transpose_mul V P S hVnoniso hVexhaustive
      hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker,
    Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.diagonal_transpose, Matrix.mul_assoc]

include K in
/-- Symmetry of the Cartan matrix $C^{\mathsf{T}} = C$ over a complete characteristic-zero modular
system when every simple $k[G]$-module is absolutely simple
($\dim_k \mathrm{End}_{k[G]}(S_i) = 1$). -/
theorem isSymm_cartanMatrix_of_split
    [IsArtinianRing k[G]]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (hSsplit : ∀ i, Module.finrank k (Module.End k[G] (S i)) = 1) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).IsSymm := by
  classical
  have hsymm := isSymm_diagonal_mul_cartanMatrix (K := K) P S hind hPnoniso hPexhaustive
    hSnoniso hSexhaustive hf hπ_surj hπ_ker
  simpa only [hSsplit, Nat.cast_one, Matrix.diagonal_one, Matrix.one_mul] using hsymm

include K in
/-- **Strict positive definiteness of the general-field scaled Cartan quadratic form**
$x^{\mathsf{T}} (\Delta_k C) x > 0$ for all $x \neq 0$ in $\mathbb{Z}^I$ over a complete
characteristic-zero modular system. -/
theorem dotProduct_mulVec_diagonal_cartanMatrix_pos [IsArtinianRing k[G]] [DecidableEq I]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {x : I → ℤ} (hx : x ≠ 0) :
    0 < dotProduct x
      ((Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) *
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive) *ᵥ x) := by
  classical
  let _ := Fintype.ofFinite G
  let _ : Module.Finite K K[G] := .of_basis (MonoidAlgebra.basis G K)
  let _ : IsArtinianRing K[G] := IsArtinianRing.of_finite K K[G]
  obtain ⟨n, V, hV, hVnoniso, hVexhaustive⟩ := exists_isExhaustiveSimpleFamily K[G]
  let _ : ∀ r, IsSimpleModule K[G] (V r) := hV
  set E := brauerLiftMatrix V P hπ_surj hπ_ker
  have hEx_ne : E *ᵥ x ≠ 0 := by
    intro h0
    let bP := indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive
    let bV := simpleClassBasis V hVnoniso hVexhaustive
    have heqE : E =
        LinearMap.toMatrix bP bV (brauerLiftK0 (K := K) hπ_surj hπ_ker).toIntLinearMap := by
      ext r i
      rw [LinearMap.toMatrix_apply, indecomposableProjectiveClassBasis_apply,
        AddMonoidHom.coe_toIntLinearMap, simpleClassBasis_repr_apply]
      rfl
    let u := bP.equivFun.symm x
    have hu_repr : ⇑(bP.repr u) = x := bP.equivFun.apply_symm_apply x
    have hvec := LinearMap.toMatrix_mulVec_repr bP bV
      (brauerLiftK0 (K := K) hπ_surj hπ_ker).toIntLinearMap u
    rw [← heqE, hu_repr, h0] at hvec
    have hbu0 : brauerLiftK0 (K := K) hπ_surj hπ_ker u = 0 :=
      bV.repr.injective <| Finsupp.ext fun r ↦ by
        simpa using (congrFun hvec r).symm
    have hu0 : u = 0 := brauerLiftK0_injective (K := K) hπ_surj hπ_ker
      (hbu0.trans (map_zero _).symm)
    exact hx (by rw [← hu_repr, hu0, map_zero]; rfl)
  obtain ⟨r₀, hr₀⟩ := Function.ne_iff.mp hEx_ne
  rw [diagonal_mul_cartanMatrix_eq_brauerLiftMatrix_transpose_mul V P S hVnoniso hVexhaustive
    hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker]
  have hquad : dotProduct x
      ((Eᵀ * Matrix.diagonal (fun r ↦ (Module.finrank K (Module.End K[G] (V r)) : ℤ)) * E) *ᵥ x) =
      ∑ r : Fin n, (Module.finrank K (Module.End K[G] (V r)) : ℤ) * (E *ᵥ x) r ^ 2 := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec]
    simp only [dotProduct, Matrix.mulVec_diagonal]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    ring
  rw [hquad]
  have hd_pos (r : Fin n) : 0 < (Module.finrank K (Module.End K[G] (V r)) : ℤ) := by
    have : Module.Finite K[G] (V r) := (V r).property
    have : Module.Finite K (V r) := .trans K[G] (V r)
    exact Nat.cast_pos.mpr (finrank_end_pos (k := K) (A := K[G]) (S := V r))
  exact Finset.sum_pos' (fun r _ ↦ mul_nonneg (hd_pos r).le (sq_nonneg _))
    ⟨r₀, Finset.mem_univ _, mul_pos (hd_pos r₀) (sq_pos_of_ne_zero hr₀)⟩

include K in
/-- **`Matrix.PosDef` for the general-field scaled Cartan matrix** $\Delta_k C$ over a complete
characteristic-zero modular system. -/
theorem posDef_diagonal_mul_cartanMatrix [IsArtinianRing k[G]] [DecidableEq I]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    (Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End k[G] (S i)) : ℤ)) *
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).PosDef := by
  refine Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_diagonal_mul_cartanMatrix (K := K) P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive hf hπ_surj hπ_ker), fun x hx ↦ ?_⟩
  simpa only [star_trivial] using dotProduct_mulVec_diagonal_cartanMatrix_pos (K := K) P S
    hind hPnoniso hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker hx

include K in
/-- **Strict positive definiteness of the Cartan matrix $C$** over a complete characteristic-zero
modular system when every simple $k[G]$-module is absolutely simple
($\dim_k \mathrm{End}_{k[G]}(S_i) = 1$). -/
theorem posDef_cartanMatrix [IsArtinianRing k[G]]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (hSsplit : ∀ i, Module.finrank k (Module.End k[G] (S i)) = 1) :
    (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).PosDef := by
  classical
  have hpd := posDef_diagonal_mul_cartanMatrix (K := K) P S hind hPnoniso
    hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker
  simpa only [hSsplit, Nat.cast_one, Matrix.diagonal_one, one_mul] using hpd

include K in
/-- Strict positivity $x^{\mathsf{T}} C x > 0$ ($x \neq 0$) for the Cartan quadratic form over a
complete characteristic-zero modular system when every simple $k[G]$-module is absolutely simple. -/
theorem dotProduct_mulVec_cartanMatrix_pos [IsArtinianRing k[G]]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (hSsplit : ∀ i, Module.finrank k (Module.End k[G] (S i)) = 1)
    {x : I → ℤ} (hx : x ≠ 0) :
    0 < dotProduct x
      (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive *ᵥ x) := by
  classical
  have h := dotProduct_mulVec_diagonal_cartanMatrix_pos (K := K) P S hind hPnoniso
    hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker hx
  simpa only [hSsplit, Nat.cast_one, Matrix.diagonal_one, one_mul] using h

include K in
/-- **Strict positivity of the Cartan determinant** $\det(C) > 0$ in any complete
characteristic-zero modular system (without requiring a splitting field). -/
theorem det_cartanMatrix_pos [IsArtinianRing k[G]] [DecidableEq I]
    (hind : ∀ i, IsIndecomposableModule k[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[k[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    {f : ∀ i, (P i).obj →ₗ[k[G]] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    0 < (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive).det := by
  let _ := Fintype.ofFinite G
  let _ : Module.Finite k k[G] := .of_basis (MonoidAlgebra.basis G k)
  have hpd := (posDef_diagonal_mul_cartanMatrix (K := K) P S hind hPnoniso
    hPexhaustive hSnoniso hSexhaustive hf hπ_surj hπ_ker).det_pos
  rw [Matrix.det_mul, Matrix.det_diagonal] at hpd
  have hd_pos : 0 < ∏ i : I, (Module.finrank k (Module.End k[G] (S i)) : ℤ) := by
    refine Finset.prod_pos fun i _ ↦ ?_
    have : Module.Finite k[G] (S i) := (S i).property
    have : Module.Finite k (S i) := .trans k[G] (S i)
    exact Nat.cast_pos.mpr (finrank_end_pos (k := k) (A := k[G]) (S := S i))
  exact pos_of_mul_pos_right hpd hd_pos.le

end CompletePosDef

end CartanInjectiveAndPosDef

/-! ### Part 4: Concrete $(\mathbb{Q}_2, \mathbb{Z}_2, \mathbb{F}_2)[C_2]$ Modular System Witness -/

section DyadicCyclicTwo

private lemma isPGroup_two_cyclicTwo : IsPGroup 2 (Multiplicative (ZMod 2)) := by
  intro g
  rcases g.eq_one_or_eq_ofAdd_one with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by rw [pow_one, sq, ofAdd_one_mul_ofAdd_one]⟩

private lemma isLocalRing_zmodTwo_cyclicTwo :
    IsLocalRing ((ZMod 2)[Multiplicative (ZMod 2)]) := by
  have h2 : ¬ IsUnit ((2 : ℕ) : ZMod 2) := by
    rw [CharP.cast_eq_zero (ZMod 2) 2]; exact not_isUnit_zero
  exact TauCeti.MonoidAlgebra.isLocalRing_of_isPGroup h2 isPGroup_two_cyclicTwo

private noncomputable def cyclicTwoRatPadicRep (b : Bool) :
    _root_.Representation ℚ_[2] (Multiplicative (ZMod 2)) ℚ_[2] :=
  bif b then _root_.Representation.ofLinearCharacter (cyclicTwoSign ℚ_[2]ˣ)
  else _root_.Representation.trivial ℚ_[2] (Multiplicative (ZMod 2)) ℚ_[2]

/-- The two irreducible $\mathbb{Q}_2[C_2]$-modules indexed by `Bool`: `false` is the trivial
representation and `true` is the sign representation. -/
noncomputable def cyclicTwoRatPadicSimple (b : Bool) :
    FGModuleCat ℚ_[2][Multiplicative (ZMod 2)] :=
  let _ : Module.Finite ℚ_[2][Multiplicative (ZMod 2)] (cyclicTwoRatPadicRep b).asModule :=
    Module.Finite.of_restrictScalars_finite ℚ_[2] ℚ_[2][Multiplicative (ZMod 2)] _
  FGModuleCat.of ℚ_[2][Multiplicative (ZMod 2)] (cyclicTwoRatPadicRep b).asModule

/-- Each member of `cyclicTwoRatPadicSimple` is a simple `ℚ_[2][C_2]`-module. -/
scoped instance instIsSimpleModuleCyclicTwoRatPadicSimple (b : Bool) :
    IsSimpleModule ℚ_[2][Multiplicative (ZMod 2)] (cyclicTwoRatPadicSimple b) := by
  have hirr : (cyclicTwoRatPadicRep b).IsIrreducible := by
    cases b
    · simpa [cyclicTwoRatPadicRep] using
        _root_.Representation.isIrreducible_ofLinearCharacter
          (1 : Multiplicative (ZMod 2) →* ℚ_[2]ˣ)
    · exact _root_.Representation.isIrreducible_ofLinearCharacter _
  exact (_root_.Representation.irreducible_iff_isSimpleModule_asModule (cyclicTwoRatPadicRep b)).mp
    hirr

/-- The trivial and sign `ℚ_[2][C_2]`-representations are nonisomorphic. -/
theorem pairwise_noniso_cyclicTwoRatPadicSimple :
    Pairwise fun b₁ b₂ : Bool ↦
      IsEmpty ((cyclicTwoRatPadicSimple b₁ : Type) ≃ₗ[ℚ_[2][Multiplicative (ZMod 2)]]
        cyclicTwoRatPadicSimple b₂) := by
  have hno : IsEmpty ((cyclicTwoRatPadicRep false).asModule ≃ₗ[ℚ_[2][Multiplicative (ZMod 2)]]
      (cyclicTwoRatPadicRep true).asModule) := by
    refine ⟨fun e ↦ ?_⟩
    let eR : (_root_.Representation.trivial ℚ_[2] (Multiplicative (ZMod 2)) ℚ_[2]).Equiv
        (_root_.Representation.ofLinearCharacter (cyclicTwoSign ℚ_[2]ˣ)) :=
      Representation.equivOfAsModuleLinearEquiv e
    let σ : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1
    have hcomm := LinearMap.congr_fun (eR.isIntertwining' σ) (1 : ℚ_[2])
    simp only [LinearMap.comp_apply, _root_.Representation.trivial_apply,
      _root_.Representation.ofLinearCharacter_apply] at hcomm
    have hsign : ((cyclicTwoSign ℚ_[2]ˣ σ : ℚ_[2]ˣ) : ℚ_[2]) = -1 := by
      rw [show σ = Multiplicative.ofAdd 1 from rfl, cyclicTwoSign_ofAdd_one, Units.val_neg,
        Units.val_one]
    rw [hsign, neg_one_mul] at hcomm
    have hne0 : eR.toLinearMap (1 : ℚ_[2]) ≠ 0 := eR.toLinearEquiv.map_ne_zero_iff.mpr one_ne_zero
    have htwo : (2 : ℚ_[2]) * eR.toLinearMap 1 = 0 := by linear_combination hcomm
    exact (mul_eq_zero.mp htwo).elim (by norm_num) hne0
  intro b₁ b₂ hb
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · exact hno
  · exact ⟨fun e ↦ hno.false e.symm⟩
  · exact absurd rfl hb

/-- Every simple `ℚ_[2][C_2]`-module is isomorphic to either the trivial or sign representation. -/
theorem isExhaustiveSimpleFamily_cyclicTwoRatPadicSimple :
    IsExhaustiveSimpleFamily cyclicTwoRatPadicSimple :=
  isExhaustiveSimpleFamily_of_forall_isIrreducible cyclicTwoRatPadicSimple fun _ hIrr ↦
    (hIrr.nonempty_equiv_trivial_or_ofLinearCharacter_of_forall_eq_one_or_eq
      (Multiplicative.ofAdd 1) ofAdd_one_mul_ofAdd_one
      (fun g ↦ g.eq_one_or_eq_ofAdd_one) (cyclicTwoSign ℚ_[2]ˣ)
      (cyclicTwoSign_ofAdd_one ℚ_[2]ˣ)).elim
      (fun ⟨e⟩ ↦ ⟨false, ⟨(Representation.asModuleLinearEquivOfEquiv e :
        _ ≃ₗ[_] (cyclicTwoRatPadicRep false).asModule)⟩⟩)
      (fun ⟨e⟩ ↦ ⟨true, ⟨(Representation.asModuleLinearEquivOfEquiv e :
        _ ≃ₗ[_] (cyclicTwoRatPadicRep true).asModule)⟩⟩)

/-- The unique simple $\mathbb{F}_2[C_2]$-module family indexed by `Unit`. -/
noncomputable def cyclicTwoZModTwoSimple (_ : Unit) :
    FGModuleCat (ZMod 2)[Multiplicative (ZMod 2)] :=
  let G := Multiplicative (ZMod 2)
  let ρ := _root_.Representation.trivial (ZMod 2) G (ZMod 2)
  let _ : Module.Finite (ZMod 2)[G] ρ.asModule :=
    Module.Finite.of_restrictScalars_finite (ZMod 2) (ZMod 2)[G] _
  FGModuleCat.of (ZMod 2)[G] ρ.asModule

/-- The trivial `𝔽_2[C_2]`-module is simple. -/
scoped instance instIsSimpleModuleCyclicTwoZModTwoSimple (u : Unit) :
    IsSimpleModule (ZMod 2)[Multiplicative (ZMod 2)] (cyclicTwoZModTwoSimple u) := by
  change IsSimpleModule (ZMod 2)[Multiplicative (ZMod 2)]
    (_root_.Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2)).asModule
  rw [← _root_.Representation.irreducible_iff_isSimpleModule_asModule]
  simpa using _root_.Representation.isIrreducible_ofLinearCharacter
    (1 : Multiplicative (ZMod 2) →* (ZMod 2)ˣ)

/-- Pairwise nonisomorphism of the `Unit`-indexed simple family `cyclicTwoZModTwoSimple`. -/
theorem pairwise_noniso_cyclicTwoZModTwoSimple :
    Pairwise fun u₁ u₂ : Unit ↦
      IsEmpty ((cyclicTwoZModTwoSimple u₁ : Type) ≃ₗ[(ZMod 2)[Multiplicative (ZMod 2)]]
        cyclicTwoZModTwoSimple u₂) :=
  Subsingleton.pairwise

/-- Up to isomorphism, the trivial representation is the unique simple `𝔽_2[C_2]`-module. -/
theorem isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple :
    IsExhaustiveSimpleFamily cyclicTwoZModTwoSimple :=
  isExhaustiveSimpleFamily_trivial_of_isPGroup 2 isPGroup_two_cyclicTwo

/-- The unique indecomposable projective $\mathbb{F}_2[C_2]$-module family indexed by `Unit`
(the left regular module). -/
noncomputable def cyclicTwoZModTwoProj (_ : Unit) :
    (finiteProjectiveModules ((ZMod 2)[Multiplicative (ZMod 2)])).FullSubcategory :=
  let A := (ZMod 2)[Multiplicative (ZMod 2)]
  ⟨ModuleCat.of A A, finiteProjectiveModules_iff.mpr ⟨Module.Finite.self A, .of_free⟩⟩

/-- The regular module `𝔽_2[C_2]` is indecomposable (as a local ring over itself). -/
theorem isIndecomposable_cyclicTwoZModTwoProj (u : Unit) :
    IsIndecomposableModule ((ZMod 2)[Multiplicative (ZMod 2)]) (cyclicTwoZModTwoProj u).obj := by
  let _ : IsLocalRing ((ZMod 2)[Multiplicative (ZMod 2)]) := isLocalRing_zmodTwo_cyclicTwo
  exact isIndecomposableModule_self ((ZMod 2)[Multiplicative (ZMod 2)])

/-- Pairwise nonisomorphism of the `Unit`-indexed projective family `cyclicTwoZModTwoProj`. -/
theorem pairwise_noniso_cyclicTwoZModTwoProj :
    Pairwise fun u₁ u₂ : Unit ↦
      IsEmpty (↥(cyclicTwoZModTwoProj u₁).obj ≃ₗ[(ZMod 2)[Multiplicative (ZMod 2)]]
        ↥(cyclicTwoZModTwoProj u₂).obj) :=
  Subsingleton.pairwise

/-- Up to isomorphism, the regular module is the unique indecomposable projective
`𝔽_2[C_2]`-module. -/
theorem isExhaustive_cyclicTwoZModTwoProj :
    IsExhaustiveIndecomposableProjectiveFamily cyclicTwoZModTwoProj := by
  let _ : IsLocalRing ((ZMod 2)[Multiplicative (ZMod 2)]) := isLocalRing_zmodTwo_cyclicTwo
  exact isExhaustiveIndecomposableProjectiveFamily_of_isLocalRing
    (cyclicTwoZModTwoProj ()) (.refl _ _)

private lemma finrank_cyclicTwoRatPadicSimple (b : Bool) :
    Module.finrank ℚ_[2] (cyclicTwoRatPadicSimple b) = 1 := by
  have h := _root_.Representation.finrank_moduleCat_asModule (cyclicTwoRatPadicRep b)
  refine h.trans ?_
  cases b <;> exact Module.finrank_self ℚ_[2]

private lemma finrank_cyclicTwoZModTwoSimple (u : Unit) :
    Module.finrank (ZMod 2) (cyclicTwoZModTwoSimple u) = 1 :=
  (_root_.Representation.finrank_moduleCat_asModule
    (_root_.Representation.trivial (ZMod 2) (Multiplicative (ZMod 2)) (ZMod 2))).trans
    (Module.finrank_self (ZMod 2))

/-- Canonical `ℤ_[2]`-algebra structure on `ZMod 2` via `PadicInt.toZMod`. -/
noncomputable local instance instAlgebraPadicIntTwoZModTwo : Algebra ℤ_[2] (ZMod 2) :=
  (PadicInt.toZMod (p := 2)).toAlgebra

/-- Left Artinian ring structure on the finite group algebra `(ZMod 2)[Multiplicative (ZMod 2)]`. -/
local instance instIsArtinianRingZModTwoCyclicTwo :
    IsArtinianRing ((ZMod 2)[Multiplicative (ZMod 2)]) :=
  IsArtinianRing.of_finite (ZMod 2) ((ZMod 2)[Multiplicative (ZMod 2)])

/-- **Decomposition matrix of the dyadic $(\mathbb{Q}_2, \mathbb{Z}_2, \mathbb{F}_2)[C_2]$ modular
system:** both the trivial and sign $\mathbb{Q}_2[C_2]$-representations reduce modulo
$2\mathbb{Z}_2$ to the trivial $\mathbb{F}_2[C_2]$-representation, giving $D = \binom{1}{1}$. -/
theorem decompositionMatrix_cyclicTwo_padic :
    decompositionMatrix (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2)
      cyclicTwoRatPadicSimple cyclicTwoZModTwoSimple
      (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod =
      Matrix.of fun (_ : Bool) (_ : Unit) ↦ (1 : ℤ) := by
  let G := Multiplicative (ZMod 2)
  let _ : IsArtinianRing (ZMod 2)[G] := IsArtinianRing.of_finite (ZMod 2) (ZMod 2)[G]
  have hsurj : Surjective (algebraMap ℤ_[2] (ZMod 2)) :=
    ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))
  have hker : RingHom.ker (algebraMap ℤ_[2] (ZMod 2)) = IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.ker_toZMod
  ext b ⟨⟩
  rw [decompositionMatrix_apply, Matrix.of_apply]
  have hcls := eq_finrankK0_smul_trivial_of_isPGroup (k := ZMod 2) 2 isPGroup_two_cyclicTwo
    (decompositionMapK0 hsurj hker (ExactK0.of (cyclicTwoRatPadicSimple b)))
  have hdim : finrankK0 (ZMod 2) (ZMod 2)[G]
      (decompositionMapK0 hsurj hker (ExactK0.of (cyclicTwoRatPadicSimple b))) = 1 := by
    rw [finrankK0_decompositionMapK0, finrankK0_of]
    exact mod_cast finrank_cyclicTwoRatPadicSimple b
  rw [hdim, one_smul] at hcls
  rw [hcls]
  exact jordanHolderCoordinate_self (ZMod 2)[G] (cyclicTwoZModTwoSimple ())

private lemma exists_cyclicTwoZModTwo_projectiveCover :
    ∃ covMap : ∀ u : Unit,
      (cyclicTwoZModTwoProj u).obj →ₗ[(ZMod 2)[Multiplicative (ZMod 2)]]
        cyclicTwoZModTwoSimple u,
      ∀ u : Unit, IsProjectiveCover (covMap u) := by
  let A := (ZMod 2)[Multiplicative (ZMod 2)]
  let _ : IsLocalRing A := isLocalRing_zmodTwo_cyclicTwo
  have : IsSemisimpleRing (A ⧸ Ring.jacobson A) :=
    IsArtinianRing.isSemisimpleRing_iff_jacobson.mpr (Ring.jacobson_quotient_jacobson A)
  have hlen : IsFiniteLength A (cyclicTwoZModTwoProj ()).obj :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  have hhead : IsSimpleModule A
      ((cyclicTwoZModTwoProj ()).obj ⧸
        Ring.jacobson A • (⊤ : Submodule A (cyclicTwoZModTwoProj ()).obj)) :=
    (isIndecomposable_cyclicTwoZModTwoProj ()).isSimpleModule_quotient_jacobson_smul_top hlen
  obtain ⟨⟨⟩, ⟨eH⟩⟩ := (isExhaustiveSimpleFamily_iff cyclicTwoZModTwoSimple).mp
    isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple
    (FGModuleCat.of A ((cyclicTwoZModTwoProj ()).obj ⧸
      Ring.jacobson A • (⊤ : Submodule A (cyclicTwoZModTwoProj ()).obj))) hhead
  refine ⟨fun ⟨⟩ ↦ eH.toLinearMap ∘ₗ (Ring.jacobson A • (⊤ : Submodule A _)).mkQ, fun ⟨⟩ ↦ ?_⟩
  have : Nontrivial (cyclicTwoZModTwoSimple ()) :=
    IsSimpleModule.nontrivial A (cyclicTwoZModTwoSimple ())
  exact isProjectiveCover_of_isSimpleModule_quotient_jacobson_smul_top
    (eH.surjective.comp (Submodule.mkQ_surjective _))

private lemma finrank_end_eq_one_of_finrank_eq_one {k A M : Type*} [Field k] [Ring A]
    [Algebra k A] [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
    [IsSimpleModule A M] (hdim : Module.finrank k M = 1) :
    Module.finrank k (Module.End A M) = 1 := by
  have : Module.Finite k M := Module.finite_of_finrank_pos (hdim ▸ Nat.zero_lt_one)
  let resEnd : Module.End A M →ₗ[k] Module.End k M :=
    { toFun := fun φ ↦ φ.restrictScalars k
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hinj : Injective resEnd := fun _ _ h ↦ LinearMap.ext fun x ↦ LinearMap.congr_fun h x
  have hle : Module.finrank k (Module.End A M) ≤ 1 := by
    simpa [Module.finrank_linearMap, hdim] using LinearMap.finrank_le_finrank_of_injective hinj
  exact le_antisymm hle (finrank_end_pos (k := k) (A := A) (S := M))

private lemma finrank_end_cyclicTwoRatPadicSimple (b : Bool) :
    Module.finrank ℚ_[2]
      (Module.End ℚ_[2][Multiplicative (ZMod 2)] (cyclicTwoRatPadicSimple b)) = 1 :=
  finrank_end_eq_one_of_finrank_eq_one (finrank_cyclicTwoRatPadicSimple b)

private lemma finrank_end_cyclicTwoZModTwoSimple (u : Unit) :
    Module.finrank (ZMod 2)
      (Module.End ((ZMod 2)[Multiplicative (ZMod 2)]) (cyclicTwoZModTwoSimple u)) = 1 :=
  finrank_end_eq_one_of_finrank_eq_one (finrank_cyclicTwoZModTwoSimple u)

/-- **Cartan matrix of $\mathbb{F}_2[C_2]$ via $C = D^{\mathsf{T}} D = (2)$.** -/
theorem cartanMatrix_cyclicTwo_zmodTwo :
    cartanMatrix cyclicTwoZModTwoProj cyclicTwoZModTwoSimple
      isIndecomposable_cyclicTwoZModTwoProj pairwise_noniso_cyclicTwoZModTwoProj
      isExhaustive_cyclicTwoZModTwoProj pairwise_noniso_cyclicTwoZModTwoSimple
      isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple =
      Matrix.of fun (_ _ : Unit) ↦ (2 : ℤ) := by
  obtain ⟨_, hcov⟩ := exists_cyclicTwoZModTwo_projectiveCover
  rw [cartanMatrix_eq_decompositionMatrix_transpose_mul (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2)
    cyclicTwoRatPadicSimple cyclicTwoZModTwoProj cyclicTwoZModTwoSimple
    pairwise_noniso_cyclicTwoRatPadicSimple isExhaustiveSimpleFamily_cyclicTwoRatPadicSimple
    isIndecomposable_cyclicTwoZModTwoProj pairwise_noniso_cyclicTwoZModTwoProj
    isExhaustive_cyclicTwoZModTwoProj pairwise_noniso_cyclicTwoZModTwoSimple
    isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple hcov
    (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
    finrank_end_cyclicTwoRatPadicSimple finrank_end_cyclicTwoZModTwoSimple,
    decompositionMatrix_cyclicTwo_padic]
  ext ⟨⟩ ⟨⟩
  simp [Matrix.mul_apply]

/-- **Determinant of the Cartan matrix of $\mathbb{F}_2[C_2]$ is $2 > 0$.** -/
theorem det_cartanMatrix_cyclicTwo_zmodTwo :
    (cartanMatrix cyclicTwoZModTwoProj cyclicTwoZModTwoSimple
      isIndecomposable_cyclicTwoZModTwoProj pairwise_noniso_cyclicTwoZModTwoProj
      isExhaustive_cyclicTwoZModTwoProj pairwise_noniso_cyclicTwoZModTwoSimple
      isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple).det = 2 := by
  rw [cartanMatrix_cyclicTwo_zmodTwo]
  simp [Matrix.det_unique]

/-- **Brauer lift of the regular $\mathbb{F}_2[C_2]$-module**:
$e([\mathbb{F}_2[C_2]]) = [\mathbb{Q}_{2, \mathrm{triv}}] + [\mathbb{Q}_{2, \mathrm{sgn}}]$ in
$G_0(\mathbb{Q}_2[C_2])$. -/
theorem brauerLiftK0_cyclicTwoZModTwoProj :
    brauerLiftK0 (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2)
      (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
      (ExactK0.of (cyclicTwoZModTwoProj ())) =
      ExactK0.of (cyclicTwoRatPadicSimple false) +
        ExactK0.of (cyclicTwoRatPadicSimple true) := by
  let _ : IsArtinianRing ℚ_[2][Multiplicative (ZMod 2)] :=
    IsArtinianRing.of_finite ℚ_[2] ℚ_[2][Multiplicative (ZMod 2)]
  obtain ⟨_, hcov⟩ := exists_cyclicTwoZModTwo_projectiveCover
  have hsurj : Surjective (algebraMap ℤ_[2] (ZMod 2)) :=
    ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))
  have hker : RingHom.ker (algebraMap ℤ_[2] (ZMod 2)) = IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.ker_toZMod
  let bV := simpleClassBasis cyclicTwoRatPadicSimple
    pairwise_noniso_cyclicTwoRatPadicSimple isExhaustiveSimpleFamily_cyclicTwoRatPadicSimple
  have hexp := (bV.sum_repr
    (brauerLiftK0 (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2) hsurj hker
      (ExactK0.of (cyclicTwoZModTwoProj ())))).symm
  rw [hexp, Fintype.sum_bool]
  have hcoord (b : Bool) :
      bV.repr (brauerLiftK0 (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2) hsurj hker
        (ExactK0.of (cyclicTwoZModTwoProj ()))) b = 1 := by
    rw [simpleClassBasis_repr_apply, ← brauerLiftMatrix_apply cyclicTwoRatPadicSimple
      cyclicTwoZModTwoProj hsurj hker b ()]
    have hrec := brauerLiftMatrix_mul_finrank_end_eq (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2)
      cyclicTwoRatPadicSimple cyclicTwoZModTwoProj cyclicTwoZModTwoSimple hcov hsurj hker b ()
    rw [finrank_end_cyclicTwoRatPadicSimple b, finrank_end_cyclicTwoZModTwoSimple (),
      Nat.cast_one, mul_one, mul_one, decompositionMatrix_cyclicTwo_padic, Matrix.of_apply] at hrec
    exact hrec
  rw [hcoord true, hcoord false, simpleClassBasis_apply, simpleClassBasis_apply,
    one_smul, one_smul, add_comm]

/-- **Modular reduction of the ordinary simple $\mathbb{Q}_2[C_2]$-modules**: both
$[\mathbb{Q}_{2, \mathrm{triv}}]$ and $[\mathbb{Q}_{2, \mathrm{sgn}}]$ map under $d$ to
$[\mathbb{F}_{2, \mathrm{triv}}]$ in $G_0(\mathbb{F}_2[C_2])$. -/
theorem decompositionMapK0_cyclicTwoRatPadicSimple (b : Bool) :
    decompositionMapK0 (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2)
      (ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))) PadicInt.ker_toZMod
      (ExactK0.of (cyclicTwoRatPadicSimple b)) =
      ExactK0.of (cyclicTwoZModTwoSimple ()) := by
  have hsurj : Surjective (algebraMap ℤ_[2] (ZMod 2)) :=
    ZMod.ringHom_surjective (PadicInt.toZMod (p := 2))
  have hker : RingHom.ker (algebraMap ℤ_[2] (ZMod 2)) = IsLocalRing.maximalIdeal ℤ_[2] :=
    PadicInt.ker_toZMod
  have hsum := decompositionMapK0_of_eq_sum (R := ℤ_[2]) (K := ℚ_[2]) (k := ZMod 2)
    cyclicTwoRatPadicSimple cyclicTwoZModTwoSimple pairwise_noniso_cyclicTwoZModTwoSimple
    isExhaustiveSimpleFamily_cyclicTwoZModTwoSimple hsurj hker b
  rw [hsum, Finset.univ_unique, Finset.sum_singleton, decompositionMatrix_cyclicTwo_padic,
    Matrix.of_apply, one_smul]

end DyadicCyclicTwo

end TauCeti
