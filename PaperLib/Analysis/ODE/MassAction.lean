/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import TauCeti.Analysis.ODE.ScalarComparison

/-!
# Mass-Action Chemical Reaction Networks

Canonical Feinberg--Horn--Jackson chemical reaction network theory (CRNT) on arbitrary species,
complex, and reaction index types `σ`, `κ`, `ρ`, and rate scalars `R`:

- **Network & rates**: `ODE.MassActionNetwork σ κ ρ R`, `complexCol`, `HasDistinctComplexes`,
  `IsLoopless`, `HasNonnegRates`, `HasPosRates`, and polymorphic rate replacement `withRate`.
- **Monomials & stoichiometry**: `complexMatrixRing`, `complexMonomial`, `complexMonomialPoly`,
  `stoichiometricVec`, `stoichiometricMatrix`, `stoichiometricMatrixRing`, `stoichiometricSubspace`
  (`= LinearMap.range mulVecLin`), and `IsStoichiometricFirstIntegral`.
- **Kinetics & kinetic Laplacian**: `massActionFlux`, `unitReactionDrift`, `massActionDrift`
  (plus `MvPolynomial` forms), `kineticLaplacian` (`A(k)` with zero column sums and Metzler sign),
  and the factorization `F(x) = Y A(k) x^Y` in functional and polynomial form.
- **Linkage graph & deficiency**: `linkageGraph : SimpleGraph κ`, `linkageClassCount`,
  `stoichiometricRank`, Feinberg's inequality `s + ℓ ≤ |κ|`, and `feinbergDeficiency`.
- **Real dynamics**: `ContDiff ℝ ⊤`, `LocallyLipschitz`, conservation along trajectories, Kamke
  boundary condition, and forward invariance of the nonnegative orthant via the `C¹` negative-part
  energy and `TauCeti.eq_zero_on_interval_of_deriv_le_mul`.
- **Witnesses**: reversible `ODE.michaelisMentenNetwork` (drift, Laplacian, two first integrals,
  negative witness, deficiency zero), `ODE.decayNetwork` (negative-rate trajectory escaping
  `ℝ≥0²`), `ODE.selfLoopNetwork`, and `ODE.duplicateComplexNetwork`.

## Main declarations

- `ODE.MassActionNetwork`, `ODE.MassActionNetwork.withRate`, `ODE.MassActionNetwork.complexCol`,
  `ODE.MassActionNetwork.HasDistinctComplexes`, `ODE.MassActionNetwork.IsLoopless`,
  `ODE.MassActionNetwork.HasNonnegRates`, `ODE.MassActionNetwork.HasPosRates`.
- `ODE.MassActionNetwork.complexMonomial`, `ODE.MassActionNetwork.complexMonomialPoly`,
  `ODE.MassActionNetwork.complexMatrixRing`, `ODE.MassActionNetwork.stoichiometricVec`,
  `ODE.MassActionNetwork.stoichiometricMatrix`, `ODE.MassActionNetwork.stoichiometricMatrixRing`,
  `ODE.MassActionNetwork.stoichiometricSubspace`,
  `ODE.MassActionNetwork.IsStoichiometricFirstIntegral`.
- `ODE.MassActionNetwork.massActionFlux`, `ODE.MassActionNetwork.unitReactionDrift`,
  `ODE.MassActionNetwork.massActionDrift`, `ODE.MassActionNetwork.kineticLaplacian`,
  `ODE.MassActionNetwork.massActionDrift_eq_complexMatrix_mul_kineticLaplacian_mulVec`.
- `ODE.MassActionNetwork.linkageGraph`, `ODE.MassActionNetwork.linkageClassCount`,
  `ODE.MassActionNetwork.stoichiometricRank`, `ODE.MassActionNetwork.feinbergDeficiency`,
  `ODE.MassActionNetwork.stoichiometricRank_add_linkageClassCount_le_card`.
- `ODE.MassActionNetwork.contDiff_massActionDrift`,
  `ODE.MassActionNetwork.locallyLipschitz_massActionDrift`,
  `ODE.MassActionNetwork.dotProduct_eq_const_of_isStoichiometricFirstIntegral`,
  `ODE.MassActionNetwork.massActionDrift_nonneg_of_coord_eq_zero`,
  `ODE.MassActionNetwork.nonneg_along_trajectory_of_hasDerivAt`.
- `ODE.michaelisMentenNetwork`, `ODE.decayNetwork`, `ODE.selfLoopNetwork`,
  `ODE.duplicateComplexNetwork`.

## References

* Su Hyeong Lee, *Chemical Integration of ODEs using Idealized Abstract Solutions*,
  arXiv:2301.09987 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Matrix MvPolynomial Set
open scoped Matrix NNReal Topology

namespace ODE

/-! ## Canonical Mass-Action Reaction Network Structure -/

/-- A mass-action chemical reaction network with species index `σ`, complex index `κ`, reaction
index `ρ`, and rate scalar type `R`, following the Feinberg--Horn--Jackson formalism. -/
@[ext]
structure MassActionNetwork (σ κ ρ R : Type*) where
  /-- Stoichiometric coefficients `Y_{i, u} ∈ ℕ` of species `i` in complex `u`. -/
  complexMatrix : Matrix σ κ ℕ
  /-- Source (reactant) complex index of each reaction. -/
  sourceComplex : ρ → κ
  /-- Target (product) complex index of each reaction. -/
  targetComplex : ρ → κ
  /-- Rate constant `k_j` of each reaction. -/
  rate : ρ → R

namespace MassActionNetwork

section Basic
variable {σ κ ρ R S T : Type*} (M : MassActionNetwork σ κ ρ R)

/-- The stoichiometric column vector `i ↦ Y_{i, u}` of complex `u`. -/
def complexCol (u : κ) : σ → ℕ := fun i ↦ M.complexMatrix i u

theorem complexCol_def (u : κ) : M.complexCol u = fun i ↦ M.complexMatrix i u := rfl

@[simp, grind =] theorem complexCol_apply (u : κ) (i : σ) :
    M.complexCol u i = M.complexMatrix i u := rfl

/-- Distinct complex indices carry distinct stoichiometric column vectors. -/
def HasDistinctComplexes : Prop := Function.Injective M.complexCol

theorem hasDistinctComplexes_def : M.HasDistinctComplexes ↔ Function.Injective M.complexCol :=
  Iff.rfl

@[grind =] theorem hasDistinctComplexes_iff_forall :
    M.HasDistinctComplexes ↔ ∀ u v, (∀ i, M.complexMatrix i u = M.complexMatrix i v) → u = v :=
  ⟨fun h _ _ huv ↦ h (funext huv), fun h _ _ huv ↦ h _ _ (congrFun huv)⟩

/-- No reaction has identical source and target complexes. -/
def IsLoopless : Prop := ∀ j : ρ, M.sourceComplex j ≠ M.targetComplex j

@[grind =] theorem isLoopless_def : M.IsLoopless ↔ ∀ j : ρ, M.sourceComplex j ≠ M.targetComplex j :=
  Iff.rfl

/-- All reaction rate constants are nonnegative. -/
def HasNonnegRates [LE R] [Zero R] : Prop := ∀ j : ρ, 0 ≤ M.rate j

@[grind =] theorem hasNonnegRates_def [LE R] [Zero R] :
    M.HasNonnegRates ↔ ∀ j : ρ, 0 ≤ M.rate j := Iff.rfl

/-- All reaction rate constants are strictly positive. -/
def HasPosRates [LT R] [Zero R] : Prop := ∀ j : ρ, 0 < M.rate j

@[grind =] theorem hasPosRates_def [LT R] [Zero R] :
    M.HasPosRates ↔ ∀ j : ρ, 0 < M.rate j := Iff.rfl

/-- Strictly positive rates imply nonnegative rates. -/
theorem HasPosRates.hasNonnegRates [Preorder R] [Zero R] {M : MassActionNetwork σ κ ρ R}
    (h : M.HasPosRates) : M.HasNonnegRates := fun j ↦ (h j).le

/-- Replace the rate vector of `M` by `k : ρ → S`, preserving the complex matrix and reactions. -/
def withRate (k : ρ → S) : MassActionNetwork σ κ ρ S :=
  ⟨M.complexMatrix, M.sourceComplex, M.targetComplex, k⟩

theorem withRate_def (k : ρ → S) :
    M.withRate k = ⟨M.complexMatrix, M.sourceComplex, M.targetComplex, k⟩ := rfl

@[simp, grind =] theorem withRate_complexMatrix (k : ρ → S) :
    (M.withRate k).complexMatrix = M.complexMatrix := rfl

@[simp, grind =] theorem withRate_sourceComplex (k : ρ → S) :
    (M.withRate k).sourceComplex = M.sourceComplex := rfl

@[simp, grind =] theorem withRate_targetComplex (k : ρ → S) :
    (M.withRate k).targetComplex = M.targetComplex := rfl

@[simp, grind =] theorem withRate_rate (k : ρ → S) : (M.withRate k).rate = k := rfl

@[simp, grind =] theorem withRate_withRate (k : ρ → S) (k' : ρ → T) :
    (M.withRate k).withRate k' = M.withRate k' := rfl

@[simp, grind =] theorem withRate_self : M.withRate M.rate = M := rfl

@[simp, grind =] theorem complexCol_withRate (k : ρ → S) (u : κ) :
    (M.withRate k).complexCol u = M.complexCol u := rfl

@[simp, grind =] theorem hasDistinctComplexes_withRate_iff (k : ρ → S) :
    (M.withRate k).HasDistinctComplexes ↔ M.HasDistinctComplexes := Iff.rfl

@[simp, grind =] theorem isLoopless_withRate_iff (k : ρ → S) :
    (M.withRate k).IsLoopless ↔ M.IsLoopless := Iff.rfl

@[simp, grind =] theorem hasNonnegRates_withRate_iff [LE S] [Zero S] (k : ρ → S) :
    (M.withRate k).HasNonnegRates ↔ ∀ j, 0 ≤ k j := Iff.rfl

@[simp, grind =] theorem hasPosRates_withRate_iff [LT S] [Zero S] (k : ρ → S) :
    (M.withRate k).HasPosRates ↔ ∀ j, 0 < k j := Iff.rfl
end Basic

/-! ## Complex Monomials, Polynomials, and Matrix Casts -/

section Monomials
variable {σ κ ρ R S T : Type*} (M : MassActionNetwork σ κ ρ R)

/-- The complex matrix `Y` cast into a semiring `S`. -/
def complexMatrixRing (S : Type*) [Semiring S] : Matrix σ κ S :=
  M.complexMatrix.map (Nat.cast : ℕ → S)

theorem complexMatrixRing_def (S : Type*) [Semiring S] :
    M.complexMatrixRing S = M.complexMatrix.map (Nat.cast : ℕ → S) := rfl

@[simp, grind =] theorem complexMatrixRing_apply [Semiring S] (i : σ) (u : κ) :
    M.complexMatrixRing S i u = (M.complexMatrix i u : S) := rfl

@[simp, grind =] theorem complexMatrixRing_withRate [Semiring S] (k : ρ → T) :
    (M.withRate k).complexMatrixRing S = M.complexMatrixRing S := rfl

section FintypeSpecies
variable [Fintype σ]

/-- Mass-action monomial `x^{Y_u} = ∏ i, x i ^ Y_{i, u}` associated to complex `u`. -/
def complexMonomial [CommMonoid S] (x : σ → S) (u : κ) : S := ∏ i : σ, x i ^ M.complexMatrix i u

theorem complexMonomial_def [CommMonoid S] (x : σ → S) (u : κ) :
    M.complexMonomial x u = ∏ i : σ, x i ^ M.complexMatrix i u := rfl

@[simp, grind =] theorem complexMonomial_withRate [CommMonoid S] (k : ρ → T) (x : σ → S) (u : κ) :
    (M.withRate k).complexMonomial x u = M.complexMonomial x u := rfl

/-- If `x i = 0` and `Y_{i, u} ≠ 0`, then `M.complexMonomial x u = 0`. -/
theorem complexMonomial_eq_zero_of_coord_eq_zero [CommMonoidWithZero S] {x : σ → S} {i : σ}
    {u : κ} (hx : x i = 0) (hpos : M.complexMatrix i u ≠ 0) : M.complexMonomial x u = 0 :=
  Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hx, zero_pow hpos])

/-- Nonnegative concentrations yield nonnegative complex monomials. -/
theorem complexMonomial_nonneg [CommSemiring S] [PartialOrder S] [IsOrderedRing S]
    {x : σ → S} (hx : ∀ i, 0 ≤ x i) (u : κ) : 0 ≤ M.complexMonomial x u :=
  Finset.prod_nonneg fun i _ ↦ pow_nonneg (hx i) _

/-- Strictly positive concentrations yield strictly positive complex monomials. -/
theorem complexMonomial_pos [CommSemiring S] [PartialOrder S] [IsStrictOrderedRing S]
    {x : σ → S} (hx : ∀ i, 0 < x i) (u : κ) : 0 < M.complexMonomial x u :=
  Finset.prod_pos fun i _ ↦ pow_pos (hx i) _

/-- Multivariate polynomial monomial `∏ i, X i ^ Y_{i, u}` associated to complex `u`. -/
noncomputable def complexMonomialPoly [CommSemiring S] (u : κ) : MvPolynomial σ S :=
  ∏ i : σ, MvPolynomial.X i ^ M.complexMatrix i u

theorem complexMonomialPoly_def [CommSemiring S] (u : κ) :
    (M.complexMonomialPoly u : MvPolynomial σ S) =
      ∏ i : σ, MvPolynomial.X i ^ M.complexMatrix i u := rfl

@[simp, grind =] theorem complexMonomialPoly_withRate [CommSemiring S] (k : ρ → T) (u : κ) :
    ((M.withRate k).complexMonomialPoly u : MvPolynomial σ S) = M.complexMonomialPoly u := rfl

@[simp, grind =] theorem eval_complexMonomialPoly [CommSemiring S] (x : σ → S) (u : κ) :
    MvPolynomial.eval x (M.complexMonomialPoly u) = M.complexMonomial x u := by
  simp [complexMonomialPoly, complexMonomial, map_prod]
end FintypeSpecies
end Monomials

/-! ## Stoichiometry and Conservation Laws -/

section Stoichiometry
variable {σ κ ρ R S T : Type*} (M : MassActionNetwork σ κ ρ R)

/-- Integer stoichiometric reaction vector `ν_j = Y_{·, tgt(j)} - Y_{·, src(j)}`. -/
def stoichiometricVec (j : ρ) (i : σ) : ℤ :=
  (M.complexMatrix i (M.targetComplex j) : ℤ) - (M.complexMatrix i (M.sourceComplex j) : ℤ)

theorem stoichiometricVec_def (j : ρ) : M.stoichiometricVec j = fun i ↦
    (M.complexMatrix i (M.targetComplex j) : ℤ) - (M.complexMatrix i (M.sourceComplex j) : ℤ) := rfl

@[simp, grind =] theorem stoichiometricVec_apply (j : ρ) (i : σ) : M.stoichiometricVec j i =
    (M.complexMatrix i (M.targetComplex j) : ℤ) - (M.complexMatrix i (M.sourceComplex j) : ℤ) := rfl

@[simp, grind =] theorem stoichiometricVec_withRate (k : ρ → S) (j : ρ) :
    (M.withRate k).stoichiometricVec j = M.stoichiometricVec j := rfl

/-- Integer stoichiometric matrix `N ∈ ℤ^{σ × ρ}` with columns `stoichiometricVec j`. -/
def stoichiometricMatrix : Matrix σ ρ ℤ := Matrix.of fun i j ↦ M.stoichiometricVec j i

theorem stoichiometricMatrix_def :
    M.stoichiometricMatrix = Matrix.of fun i j ↦ M.stoichiometricVec j i := rfl

@[simp, grind =] theorem stoichiometricMatrix_apply (i : σ) (j : ρ) : M.stoichiometricMatrix i j =
    (M.complexMatrix i (M.targetComplex j) : ℤ) - (M.complexMatrix i (M.sourceComplex j) : ℤ) := rfl

@[simp, grind =] theorem stoichiometricMatrix_withRate (k : ρ → S) :
    (M.withRate k).stoichiometricMatrix = M.stoichiometricMatrix := rfl

/-- Stoichiometric matrix `N_S ∈ S^{σ × ρ}` cast into an arbitrary ring `S`. -/
def stoichiometricMatrixRing (S : Type*) [Ring S] : Matrix σ ρ S :=
  M.stoichiometricMatrix.map (Int.cast : ℤ → S)

theorem stoichiometricMatrixRing_def (S : Type*) [Ring S] :
    M.stoichiometricMatrixRing S = M.stoichiometricMatrix.map (Int.cast : ℤ → S) := rfl

@[simp, grind =] theorem stoichiometricMatrixRing_apply [Ring S] (i : σ) (j : ρ) :
    M.stoichiometricMatrixRing S i j =
      (M.complexMatrix i (M.targetComplex j) : S) -
        (M.complexMatrix i (M.sourceComplex j) : S) := by simp [stoichiometricMatrixRing]

@[simp, grind =] theorem stoichiometricMatrixRing_int :
    M.stoichiometricMatrixRing ℤ = M.stoichiometricMatrix := by ext i j; simp

@[simp, grind =] theorem stoichiometricMatrixRing_withRate [Ring S] (k : ρ → T) :
    (M.withRate k).stoichiometricMatrixRing S = M.stoichiometricMatrixRing S := rfl

/-- A self-loop reaction has zero stoichiometric column. -/
theorem stoichiometricMatrixRing_eq_zero_of_target_eq_source [Ring S] {j : ρ}
    (h : M.targetComplex j = M.sourceComplex j) (i : σ) : M.stoichiometricMatrixRing S i j = 0 := by
  simp [h]

/-- The stoichiometric subspace `S ⊆ S^σ` spanned by the columns of `stoichiometricMatrixRing S`. -/
def stoichiometricSubspace (S : Type*) [CommRing S] : Submodule S (σ → S) :=
  Submodule.span S (Set.range fun j i ↦ M.stoichiometricMatrixRing S i j)

theorem stoichiometricSubspace_def (S : Type*) [CommRing S] : M.stoichiometricSubspace S =
    Submodule.span S (Set.range fun j i ↦ M.stoichiometricMatrixRing S i j) := rfl

@[simp, grind =] theorem stoichiometricSubspace_withRate [CommRing S] (k : ρ → T) :
    (M.withRate k).stoichiometricSubspace S = M.stoichiometricSubspace S := rfl

theorem stoichiometricCol_mem_stoichiometricSubspace [CommRing S] (j : ρ) :
    (fun i ↦ M.stoichiometricMatrixRing S i j) ∈ M.stoichiometricSubspace S :=
  Submodule.subset_span ⟨j, rfl⟩

/-- For finite `ρ`, the stoichiometric subspace equals `LinearMap.range (mulVecLin)`. -/
theorem stoichiometricSubspace_eq_range_mulVecLin [Fintype ρ] [CommRing S] :
    M.stoichiometricSubspace S = LinearMap.range (M.stoichiometricMatrixRing S).mulVecLin := by
  classical
  refine le_antisymm ?_ ?_
  · rw [stoichiometricSubspace, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, funext fun i ↦ by simp [Matrix.mulVec, dotProduct, Pi.single_apply]⟩
  · rintro _ ⟨v, rfl⟩
    have hmul : (M.stoichiometricMatrixRing S).mulVecLin v =
        ∑ j : ρ, v j • fun i ↦ M.stoichiometricMatrixRing S i j :=
      funext fun i ↦ by simp [Matrix.mulVec, dotProduct, mul_comm]
    rw [hmul]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (M.stoichiometricCol_mem_stoichiometricSubspace j)

section FirstIntegral
variable [Fintype σ]

/-- A linear conservation law (stoichiometric first integral): `c ⬝ᵥ ν_j = 0` for all `j : ρ`. -/
def IsStoichiometricFirstIntegral [Ring S] (c : σ → S) : Prop :=
  ∀ j : ρ, ∑ i : σ, c i * M.stoichiometricMatrixRing S i j = 0

@[grind =] theorem isStoichiometricFirstIntegral_def [Ring S] (c : σ → S) :
    M.IsStoichiometricFirstIntegral c ↔
      ∀ j : ρ, ∑ i : σ, c i * M.stoichiometricMatrixRing S i j = 0 := Iff.rfl

@[simp, grind =] theorem isStoichiometricFirstIntegral_withRate_iff [Ring S] (k : ρ → T)
    (c : σ → S) :
    (M.withRate k).IsStoichiometricFirstIntegral c ↔ M.IsStoichiometricFirstIntegral c := Iff.rfl

/-- Matrix-vector characterization `c ᵥ* N_S = 0` over any ring. -/
theorem isStoichiometricFirstIntegral_iff_vecMul [Ring S] (c : σ → S) :
    M.IsStoichiometricFirstIntegral c ↔ c ᵥ* M.stoichiometricMatrixRing S = 0 :=
  ⟨fun hc ↦ funext hc, fun hc j ↦ congrFun hc j⟩

/-- Transpose characterization `N_Sᵀ *ᵥ c = 0` over a commutative ring. -/
theorem isStoichiometricFirstIntegral_iff_transpose_mulVec [CommRing S] (c : σ → S) :
    M.IsStoichiometricFirstIntegral c ↔ (M.stoichiometricMatrixRing S)ᵀ *ᵥ c = 0 := by
  rw [isStoichiometricFirstIntegral_iff_vecMul, ← Matrix.vecMul_transpose]
  simp [Matrix.transpose_transpose]

/-- Orthogonality characterization: `c` is a stoichiometric first integral iff `c ⬝ᵥ v = 0` for
every `v ∈ M.stoichiometricSubspace S`. -/
theorem isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace [CommRing S]
    (c : σ → S) :
    M.IsStoichiometricFirstIntegral c ↔ ∀ v ∈ M.stoichiometricSubspace S, c ⬝ᵥ v = 0 := by
  refine ⟨fun hc v hv ↦ ?_, fun h j ↦ h _ (M.stoichiometricCol_mem_stoichiometricSubspace j)⟩
  induction hv using Submodule.span_induction with
  | mem _ hw => rcases hw with ⟨j, rfl⟩; exact hc j
  | zero => simp [dotProduct]
  | add _ _ _ _ hx hy => simp [dotProduct_add, hx, hy]
  | smul _ _ _ hx => simp [dotProduct_smul, smul_eq_mul, hx]

theorem isStoichiometricFirstIntegral_zero [Ring S] :
    M.IsStoichiometricFirstIntegral (0 : σ → S) := fun _ ↦ by simp

theorem IsStoichiometricFirstIntegral.add [Ring S] {M : MassActionNetwork σ κ ρ R} {c₁ c₂ : σ → S}
    (h₁ : M.IsStoichiometricFirstIntegral c₁) (h₂ : M.IsStoichiometricFirstIntegral c₂) :
    M.IsStoichiometricFirstIntegral (c₁ + c₂) :=
  fun j ↦ by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, h₁ j, h₂ j, add_zero]

theorem IsStoichiometricFirstIntegral.neg [Ring S] {M : MassActionNetwork σ κ ρ R} {c : σ → S}
    (hc : M.IsStoichiometricFirstIntegral c) : M.IsStoichiometricFirstIntegral (-c) :=
  fun j ↦ by simp only [Pi.neg_apply, neg_mul, Finset.sum_neg_distrib, hc j, neg_zero]

theorem IsStoichiometricFirstIntegral.smul [Ring S] {M : MassActionNetwork σ κ ρ R} {c : σ → S}
    (a : S) (hc : M.IsStoichiometricFirstIntegral c) : M.IsStoichiometricFirstIntegral (a • c) :=
  fun j ↦ by simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hc j, mul_zero]

/-- Ring homomorphisms preserve stoichiometric first integrals (lifting `ℤ`-laws to `ℚ`, `ℝ`). -/
theorem IsStoichiometricFirstIntegral.map [Ring S] [Ring T] {M : MassActionNetwork σ κ ρ R}
    {c : σ → S} (f : S →+* T) (hc : M.IsStoichiometricFirstIntegral c) :
    M.IsStoichiometricFirstIntegral (f ∘ c) := fun j ↦ by
  have hmap : f (∑ i : σ, c i * M.stoichiometricMatrixRing S i j) = 0 := by rw [hc j, map_zero]
  simpa [map_sum, map_mul, map_sub, map_natCast, Function.comp_apply] using hmap
end FirstIntegral
end Stoichiometry

/-! ## Fluxes, Unit Reaction Drifts, Full Drift, and Kinetic Laplacian -/

section Kinetics
variable {σ κ ρ R S T : Type*} (M : MassActionNetwork σ κ ρ R)

section FluxAndUnit
variable [Fintype σ]

/-- Reaction flux `k_j * x^{Y_{src(j)}}` of reaction `j` under mass-action kinetics. -/
def massActionFlux [CommSemiring R] (x : σ → R) (j : ρ) : R :=
  M.rate j * M.complexMonomial x (M.sourceComplex j)

theorem massActionFlux_def [CommSemiring R] (x : σ → R) (j : ρ) :
    M.massActionFlux x j = M.rate j * M.complexMonomial x (M.sourceComplex j) := rfl

/-- Polynomial reaction flux `C (k_j) * X^{Y_{src(j)}}`. -/
noncomputable def massActionFluxPoly [CommSemiring R] (j : ρ) : MvPolynomial σ R :=
  MvPolynomial.C (M.rate j) * M.complexMonomialPoly (M.sourceComplex j)

theorem massActionFluxPoly_def [CommSemiring R] (j : ρ) : M.massActionFluxPoly j =
    MvPolynomial.C (M.rate j) * M.complexMonomialPoly (M.sourceComplex j) := rfl

@[simp, grind =] theorem eval_massActionFluxPoly [CommSemiring R] (x : σ → R) (j : ρ) :
    MvPolynomial.eval x (M.massActionFluxPoly j) = M.massActionFlux x j := by
  simp [massActionFluxPoly, massActionFlux]

/-- Nonnegative rate constants and concentrations yield nonnegative fluxes. -/
theorem massActionFlux_nonneg [CommSemiring R] [PartialOrder R] [IsOrderedRing R]
    (hr : M.HasNonnegRates) {x : σ → R} (hx : ∀ i, 0 ≤ x i) (j : ρ) : 0 ≤ M.massActionFlux x j :=
  mul_nonneg (hr j) (M.complexMonomial_nonneg hx _)

/-- Rate-independent unit drift `ν_j * x^{Y_{src(j)}}` of a single reaction `j`. -/
def unitReactionDrift [CommRing S] (j : ρ) (x : σ → S) : σ → S :=
  fun i ↦ M.stoichiometricMatrixRing S i j * M.complexMonomial x (M.sourceComplex j)

theorem unitReactionDrift_def [CommRing S] (j : ρ) (x : σ → S) : M.unitReactionDrift j x =
    fun i ↦ M.stoichiometricMatrixRing S i j * M.complexMonomial x (M.sourceComplex j) := rfl

@[simp, grind =] theorem unitReactionDrift_apply [CommRing S] (j : ρ) (x : σ → S) (i : σ) :
    M.unitReactionDrift j x i =
      M.stoichiometricMatrixRing S i j * M.complexMonomial x (M.sourceComplex j) := rfl

@[simp, grind =] theorem unitReactionDrift_withRate [CommRing S] (k : ρ → T) (j : ρ) (x : σ → S) :
    (M.withRate k).unitReactionDrift j x = M.unitReactionDrift j x := rfl

theorem unitReactionDrift_eq_smul [CommRing S] (j : ρ) (x : σ → S) : M.unitReactionDrift j x =
    M.complexMonomial x (M.sourceComplex j) • fun i ↦ M.stoichiometricMatrixRing S i j :=
  funext fun _ ↦ mul_comm _ _

theorem unitReactionDrift_mem_stoichiometricSubspace [CommRing S] (j : ρ) (x : σ → S) :
    M.unitReactionDrift j x ∈ M.stoichiometricSubspace S := by
  rw [unitReactionDrift_eq_smul]
  exact Submodule.smul_mem _ _ (M.stoichiometricCol_mem_stoichiometricSubspace j)

/-- Polynomial unit reaction drift of reaction `j`. -/
noncomputable def unitReactionDriftPoly [CommRing S] (j : ρ) : σ → MvPolynomial σ S :=
  fun i ↦ MvPolynomial.C (M.stoichiometricMatrixRing S i j) *
    M.complexMonomialPoly (M.sourceComplex j)

theorem unitReactionDriftPoly_def [CommRing S] (j : ρ) :
    (M.unitReactionDriftPoly j : σ → MvPolynomial σ S) = fun i ↦
      MvPolynomial.C (M.stoichiometricMatrixRing S i j) *
        M.complexMonomialPoly (M.sourceComplex j) := rfl

@[simp, grind =] theorem unitReactionDriftPoly_apply [CommRing S] (j : ρ) (i : σ) :
    (M.unitReactionDriftPoly j i : MvPolynomial σ S) =
      MvPolynomial.C (M.stoichiometricMatrixRing S i j) *
        M.complexMonomialPoly (M.sourceComplex j) := rfl

@[simp, grind =] theorem unitReactionDriftPoly_withRate [CommRing S] (k : ρ → T) (j : ρ) :
    ((M.withRate k).unitReactionDriftPoly j : σ → MvPolynomial σ S) =
      M.unitReactionDriftPoly j := rfl

@[grind =] theorem eval_unitReactionDriftPoly [CommRing S] (j : ρ) (x : σ → S) (i : σ) :
    MvPolynomial.eval x (M.unitReactionDriftPoly j i) = M.unitReactionDrift j x i := by
  simp [unitReactionDriftPoly, unitReactionDrift]

section Drift
variable [Fintype ρ]

/-- Full mass-action drift vector field `F(x) = ∑ j, k_j x^{Y_{src(j)}} ν_j`. -/
def massActionDrift [CommRing R] (x : σ → R) : σ → R :=
  fun i ↦ ∑ j : ρ, M.stoichiometricMatrixRing R i j * M.massActionFlux x j

theorem massActionDrift_def [CommRing R] (x : σ → R) : M.massActionDrift x =
    fun i ↦ ∑ j : ρ, M.stoichiometricMatrixRing R i j * M.massActionFlux x j := rfl

@[simp, grind =] theorem massActionDrift_apply [CommRing R] (x : σ → R) (i : σ) :
    M.massActionDrift x i = ∑ j : ρ, M.stoichiometricMatrixRing R i j * M.massActionFlux x j := rfl

theorem massActionDrift_eq_mulVec [CommRing R] (x : σ → R) :
    M.massActionDrift x = M.stoichiometricMatrixRing R *ᵥ M.massActionFlux x := rfl

/-- Decomposition of `massActionDrift` as a rate-weighted sum of `unitReactionDrift`. -/
theorem massActionDrift_eq_sum_unitReactionDrift [CommRing R] (x : σ → R) :
    M.massActionDrift x = ∑ j : ρ, M.rate j • M.unitReactionDrift j x := by
  refine funext fun i ↦ ?_
  simp only [massActionDrift_apply, massActionFlux, unitReactionDrift_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem massActionDrift_mem_stoichiometricSubspace [CommRing R] (x : σ → R) :
    M.massActionDrift x ∈ M.stoichiometricSubspace R := by
  rw [massActionDrift_eq_sum_unitReactionDrift]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (M.unitReactionDrift_mem_stoichiometricSubspace j x)

/-- Every stoichiometric first integral annihilates the mass-action drift everywhere. -/
theorem dotProduct_massActionDrift_eq_zero [CommRing R] {c : σ → R}
    (hc : M.IsStoichiometricFirstIntegral c) (x : σ → R) : c ⬝ᵥ M.massActionDrift x = 0 :=
  (M.isStoichiometricFirstIntegral_iff_forall_mem_stoichiometricSubspace c).mp hc _
    (M.massActionDrift_mem_stoichiometricSubspace x)

theorem massActionDrift_withRate_zero [CommRing S] (x : σ → S) :
    (M.withRate (0 : ρ → S)).massActionDrift x = 0 := funext fun _ ↦ by simp [massActionFlux]

theorem massActionDrift_withRate_add [CommRing S] (k₁ k₂ : ρ → S) (x : σ → S) :
    (M.withRate (k₁ + k₂)).massActionDrift x =
      (M.withRate k₁).massActionDrift x + (M.withRate k₂).massActionDrift x := by
  refine funext fun i ↦ ?_
  simp only [massActionDrift_apply, Pi.add_apply, massActionFlux, withRate_rate,
    stoichiometricMatrixRing_withRate, complexMonomial_withRate, withRate_sourceComplex,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem massActionDrift_withRate_smul [CommRing S] (a : S) (k : ρ → S) (x : σ → S) :
    (M.withRate (a • k)).massActionDrift x = a • (M.withRate k).massActionDrift x := by
  refine funext fun i ↦ ?_
  simp only [massActionDrift_apply, Pi.smul_apply, smul_eq_mul, massActionFlux, withRate_rate,
    stoichiometricMatrixRing_withRate, complexMonomial_withRate, withRate_sourceComplex,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Multivariate polynomial vector field representing `M.massActionDrift`. -/
noncomputable def massActionDriftPoly [CommRing R] : σ → MvPolynomial σ R :=
  fun i ↦ ∑ j : ρ, MvPolynomial.C (M.stoichiometricMatrixRing R i j) * M.massActionFluxPoly j

theorem massActionDriftPoly_def [CommRing R] : M.massActionDriftPoly =
    fun i ↦ ∑ j : ρ, MvPolynomial.C (M.stoichiometricMatrixRing R i j) * M.massActionFluxPoly j :=
  rfl

@[simp, grind =] theorem massActionDriftPoly_apply [CommRing R] (i : σ) : M.massActionDriftPoly i =
    ∑ j : ρ, MvPolynomial.C (M.stoichiometricMatrixRing R i j) * M.massActionFluxPoly j := rfl

@[grind =] theorem eval_massActionDriftPoly_apply [CommRing R] (x : σ → R) (i : σ) :
    MvPolynomial.eval x (M.massActionDriftPoly i) = M.massActionDrift x i := by
  simp [massActionDriftPoly, massActionDrift, map_sum]

/-- Vector form of polynomial drift evaluation. -/
theorem eval_massActionDriftPoly [CommRing R] (x : σ → R) :
    (fun i ↦ MvPolynomial.eval x (M.massActionDriftPoly i)) = M.massActionDrift x :=
  funext (M.eval_massActionDriftPoly_apply x)

theorem massActionDriftPoly_eq_sum_unitReactionDriftPoly [CommRing R] :
    M.massActionDriftPoly =
      ∑ j : ρ, M.rate j • (M.unitReactionDriftPoly j : σ → MvPolynomial σ R) := by
  refine funext fun i ↦ ?_
  simp only [massActionDriftPoly_apply, massActionFluxPoly, unitReactionDriftPoly_apply,
    Finset.sum_apply, Pi.smul_apply, MvPolynomial.smul_eq_C_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
end Drift
end FluxAndUnit

section Laplacian
variable [Fintype ρ] [DecidableEq κ]

/-- The Feinberg--Horn--Jackson kinetic Laplacian matrix `A(k) ∈ R^{κ × κ}`: off-diagonal `(u, v)`
sums rates of reactions `v → u`, and diagonal `(u, u)` equals `-∑_{src = u, tgt ≠ u} k_j`. Column
sums vanish identically, even with self-loops. -/
def kineticLaplacian [AddCommGroup R] : Matrix κ κ R :=
  Matrix.of fun u v ↦
    (∑ j : ρ, if M.sourceComplex j = v ∧ M.targetComplex j = u then M.rate j else 0) -
      if u = v then ∑ j : ρ, if M.sourceComplex j = v then M.rate j else 0 else 0

theorem kineticLaplacian_def [AddCommGroup R] : M.kineticLaplacian = Matrix.of fun u v ↦
    (∑ j : ρ, if M.sourceComplex j = v ∧ M.targetComplex j = u then M.rate j else 0) -
      if u = v then ∑ j : ρ, if M.sourceComplex j = v then M.rate j else 0 else 0 := rfl

@[simp, grind =] theorem kineticLaplacian_apply [AddCommGroup R] (u v : κ) :
    M.kineticLaplacian u v =
      (∑ j : ρ, if M.sourceComplex j = v ∧ M.targetComplex j = u then M.rate j else 0) -
        if u = v then ∑ j : ρ, if M.sourceComplex j = v then M.rate j else 0 else 0 := rfl

/-- Off-diagonal entry of the kinetic Laplacian (`u ≠ v`). -/
theorem kineticLaplacian_apply_of_ne [AddCommGroup R] {u v : κ} (huv : u ≠ v) :
    M.kineticLaplacian u v =
      ∑ j : ρ, if M.sourceComplex j = v ∧ M.targetComplex j = u then M.rate j else 0 := by
  simp [kineticLaplacian, huv]

/-- Diagonal entry of the kinetic Laplacian: `-∑_{src = u, tgt ≠ u} k_j`. -/
theorem kineticLaplacian_apply_diag [AddCommGroup R] (u : κ) : M.kineticLaplacian u u =
    -∑ j : ρ, if M.sourceComplex j = u ∧ M.targetComplex j ≠ u then M.rate j else 0 := by
  simp only [kineticLaplacian_apply, ↓reduceIte, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hs : M.sourceComplex j = u
  · by_cases ht : M.targetComplex j = u <;> simp [hs, ht]
  · simp [hs]

/-- Every column sum of `M.kineticLaplacian` vanishes. -/
theorem sum_kineticLaplacian_eq_zero [Fintype κ] [AddCommGroup R] (v : κ) :
    ∑ u : κ, M.kineticLaplacian u v = 0 := by
  simp only [kineticLaplacian_apply, Finset.sum_sub_distrib]; rw [Finset.sum_comm]
  have h1 (j : ρ) :
      (∑ u : κ, if M.sourceComplex j = v ∧ M.targetComplex j = u then M.rate j else 0) =
        if M.sourceComplex j = v then M.rate j else 0 := by
    by_cases hs : M.sourceComplex j = v <;> simp [hs]
  simp_rw [h1]; simp

/-- Metzler (off-diagonal nonnegative) property of `kineticLaplacian` under nonnegative rates. -/
theorem kineticLaplacian_nonneg_of_ne [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    (hr : M.HasNonnegRates) {u v : κ} (huv : u ≠ v) : 0 ≤ M.kineticLaplacian u v := by
  rw [M.kineticLaplacian_apply_of_ne huv]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hr j, le_rfl]

/-- Nonpositive diagonal entries of `kineticLaplacian` under nonnegative rates. -/
theorem kineticLaplacian_diag_nonpos [AddCommGroup R] [PartialOrder R] [IsOrderedAddMonoid R]
    (hr : M.HasNonnegRates) (u : κ) : M.kineticLaplacian u u ≤ 0 := by
  rw [M.kineticLaplacian_apply_diag u, neg_nonpos]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [hr j, le_rfl]

/-- Action of `M.kineticLaplacian` on an arbitrary complex-indexed vector `f : κ → R`. -/
theorem kineticLaplacian_mulVec_apply [Fintype κ] [Ring R] (f : κ → R) (u : κ) :
    (M.kineticLaplacian *ᵥ f) u =
      (∑ j : ρ, if M.targetComplex j = u then M.rate j * f (M.sourceComplex j) else 0) -
        ∑ j : ρ, if M.sourceComplex j = u then M.rate j * f (M.sourceComplex j) else 0 := by
  simp only [Matrix.mulVec, dotProduct, kineticLaplacian_apply, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul]
  congr 1
  · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases ht : M.targetComplex j = u
    · rw [Finset.sum_eq_single (M.sourceComplex j)] <;> simp +contextual [ht, eq_comm]
    · simp [ht]
  · rw [Finset.sum_eq_single u]
    · simp only [↓reduceIte, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by by_cases hs : M.sourceComplex j = u <;> simp [hs]
    · intro v _ hv; simp [hv.symm]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- General matrix factorization `Y *ᵥ (A(k) *ᵥ f) = ∑ j, ν_j * (k_j * f (src j))`. -/
theorem complexMatrixRing_mulVec_kineticLaplacian_mulVec [Fintype κ] [Ring R] (f : κ → R) (i : σ) :
    (M.complexMatrixRing R *ᵥ (M.kineticLaplacian *ᵥ f)) i =
      ∑ j : ρ, M.stoichiometricMatrixRing R i j * (M.rate j * f (M.sourceComplex j)) := by
  change ∑ u : κ, M.complexMatrixRing R i u * (M.kineticLaplacian *ᵥ f) u = _
  simp_rw [complexMatrixRing_apply, M.kineticLaplacian_mulVec_apply f, mul_sub,
    Finset.sum_sub_distrib, Finset.mul_sum]
  have hswap (g : ρ → κ) :
      (∑ u : κ, ∑ j : ρ, (M.complexMatrix i u : R) *
        if g j = u then M.rate j * f (M.sourceComplex j) else 0) =
      ∑ j : ρ, (M.complexMatrix i (g j) : R) * (M.rate j * f (M.sourceComplex j)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Finset.sum_eq_single (g j)] <;> simp +contextual [eq_comm]
  rw [hswap M.targetComplex, hswap M.sourceComplex, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [stoichiometricMatrixRing_apply, sub_mul]

/-- **Feinberg--Horn--Jackson factorization** `F(x) = Y A(k) x^Y` for the mass-action drift. -/
theorem massActionDrift_eq_complexMatrix_mul_kineticLaplacian_mulVec [Fintype σ] [Fintype κ]
    [CommRing R] (x : σ → R) : M.massActionDrift x =
      M.complexMatrixRing R *ᵥ (M.kineticLaplacian *ᵥ M.complexMonomial x) :=
  funext fun i ↦ by rw [complexMatrixRing_mulVec_kineticLaplacian_mulVec]; rfl

/-- Polynomial **Feinberg--Horn--Jackson factorization** `F_poly = Y A(k) X^Y` in
`MvPolynomial σ R`. -/
theorem massActionDriftPoly_eq_complexMatrix_mul_kineticLaplacian_mulVec [Fintype σ] [Fintype κ]
    [CommRing R] : M.massActionDriftPoly =
      M.complexMatrixRing (MvPolynomial σ R) *ᵥ
        (M.kineticLaplacian.map MvPolynomial.C *ᵥ M.complexMonomialPoly) := by
  let M' : MassActionNetwork σ κ ρ (MvPolynomial σ R) := M.withRate (MvPolynomial.C ∘ M.rate)
  have hmap : M.kineticLaplacian.map MvPolynomial.C = M'.kineticLaplacian := by
    refine Matrix.ext fun u v ↦ ?_
    simp only [Matrix.map_apply, kineticLaplacian_apply, map_sub, map_sum]
    have hite {P : Prop} [Decidable P] (r : R) :
        MvPolynomial.C (if P then r else 0) =
          (if P then MvPolynomial.C r else (0 : MvPolynomial σ R)) := by
      by_cases h : P <;> simp [h]
    congr 1
    · exact Finset.sum_congr rfl fun j _ ↦ hite (M.rate j)
    · by_cases huv : u = v
      · simp only [huv, ↓reduceIte, map_sum]; exact Finset.sum_congr rfl fun j _ ↦ hite (M.rate j)
      · simp [huv]
  refine funext fun i ↦ ?_
  rw [hmap]
  change M.massActionDriftPoly i = (M'.complexMatrixRing (MvPolynomial σ R) *ᵥ
    (M'.kineticLaplacian *ᵥ M.complexMonomialPoly)) i
  rw [M'.complexMatrixRing_mulVec_kineticLaplacian_mulVec]
  exact Finset.sum_congr rfl fun j _ ↦ by simp [M', massActionFluxPoly]
end Laplacian
end Kinetics

/-! ## Linkage Graph and Feinberg Deficiency -/

section LinkageGraph
variable {σ κ ρ R S : Type*} (M : MassActionNetwork σ κ ρ R)

/-- The undirected **linkage graph** on complexes `κ`, joining distinct complexes `u ≠ v` whenever
some reaction runs `u → v` or `v → u`. -/
def linkageGraph : SimpleGraph κ where
  Adj u v := u ≠ v ∧ ∃ j : ρ,
    (M.sourceComplex j = u ∧ M.targetComplex j = v) ∨
    (M.sourceComplex j = v ∧ M.targetComplex j = u)
  symm := ⟨by rintro u v ⟨hne, j, h | h⟩; exacts [⟨hne.symm, j, Or.inr h⟩, ⟨hne.symm, j, Or.inl h⟩]⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

@[simp, grind =] theorem linkageGraph_adj_iff (u v : κ) :
    M.linkageGraph.Adj u v ↔ u ≠ v ∧ ∃ j : ρ,
      (M.sourceComplex j = u ∧ M.targetComplex j = v) ∨
      (M.sourceComplex j = v ∧ M.targetComplex j = u) := Iff.rfl

theorem linkageGraph_adj_of_reaction {j : ρ} (h : M.sourceComplex j ≠ M.targetComplex j) :
    M.linkageGraph.Adj (M.sourceComplex j) (M.targetComplex j) := ⟨h, j, Or.inl ⟨rfl, rfl⟩⟩

@[simp, grind =] theorem linkageGraph_withRate (k : ρ → S) :
    (M.withRate k).linkageGraph = M.linkageGraph := rfl

/-- The source and target complexes of any reaction lie in the same linkage class. -/
theorem linkageGraph_connectedComponentMk_eq (j : ρ) :
    M.linkageGraph.connectedComponentMk (M.sourceComplex j) =
      M.linkageGraph.connectedComponentMk (M.targetComplex j) := by
  by_cases h : M.sourceComplex j = M.targetComplex j
  · rw [h]
  · exact SimpleGraph.ConnectedComponent.eq.mpr (M.linkageGraph_adj_of_reaction h).reachable

/-- Number `ℓ` of linkage classes (connected components of `M.linkageGraph`). -/
noncomputable def linkageClassCount : ℕ := Nat.card M.linkageGraph.ConnectedComponent

theorem linkageClassCount_def :
    M.linkageClassCount = Nat.card M.linkageGraph.ConnectedComponent := rfl

@[simp, grind =] theorem linkageClassCount_withRate (k : ρ → S) :
    (M.withRate k).linkageClassCount = M.linkageClassCount := rfl

/-- Dimension `s = dim_K S` of the stoichiometric subspace over a field `K`. -/
noncomputable def stoichiometricRank (K : Type*) [Field K] : ℕ :=
  Module.finrank K (M.stoichiometricSubspace K)

theorem stoichiometricRank_def (K : Type*) [Field K] :
    M.stoichiometricRank K = Module.finrank K (M.stoichiometricSubspace K) := rfl

@[simp, grind =] theorem stoichiometricRank_withRate (k : ρ → S) (K : Type*) [Field K] :
    (M.withRate k).stoichiometricRank K = M.stoichiometricRank K := rfl

/-- **Feinberg's fundamental inequality**: over any field `K` and finite `κ` (and arbitrary `σ`),
`dim_K S + ℓ ≤ |κ|`, guaranteeing the natural-number subtraction in `feinbergDeficiency` never
clamps. -/
theorem stoichiometricRank_add_linkageClassCount_le_card [Fintype κ] (K : Type*) [Field K] :
    M.stoichiometricRank K + M.linkageClassCount ≤ Fintype.card κ := by
  classical
  let CC := M.linkageGraph.ConnectedComponent
  have hmk : Function.Surjective M.linkageGraph.connectedComponentMk := Quot.mk_surjective
  have : Finite CC := Finite.of_surjective _ hmk
  have : Fintype CC := Fintype.ofFinite CC
  let π : (κ → K) →ₗ[K] (CC → K) :=
    { toFun := fun w c ↦ ∑ u : κ, if M.linkageGraph.connectedComponentMk u = c then w u else 0
      map_add' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
      map_smul' := fun _ _ ↦ funext fun _ ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp }
  have hπ_surj : Function.Surjective π := by
    intro z; choose rep hrep using hmk
    refine ⟨fun u ↦ ∑ c : CC, if rep c = u then z c else 0, funext fun c ↦ ?_⟩
    change (∑ u : κ, if M.linkageGraph.connectedComponentMk u = c then
      ∑ c' : CC, if rep c' = u then z c' else 0 else 0) = z c
    rw [Finset.sum_congr rfl fun u _ ↦ (by split_ifs <;> simp :
      (if M.linkageGraph.connectedComponentMk u = c then
        ∑ c' : CC, if rep c' = u then z c' else 0 else 0) =
      ∑ c' : CC, if M.linkageGraph.connectedComponentMk u = c then
        if rep c' = u then z c' else 0 else 0), Finset.sum_comm]
    have hterm (c' : CC) : (∑ u : κ, if M.linkageGraph.connectedComponentMk u = c then
        if rep c' = u then z c' else 0 else 0) = if c' = c then z c' else 0 := by
      rw [Finset.sum_eq_single (rep c')] <;> simp +contextual [hrep c', eq_comm]
    simp_rw [hterm]; simp
  have hker_dim : Module.finrank K (LinearMap.ker π) + Fintype.card CC = Fintype.card κ := by
    have hrm := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top, Module.finrank_pi, Module.finrank_pi]
      at hrm
    omega
  let Y : (κ → K) →ₗ[K] (σ → K) := (M.complexMatrixRing K).mulVecLin
  have hsub : M.stoichiometricSubspace K ≤ Submodule.map Y (LinearMap.ker π) := by
    rw [stoichiometricSubspace, Submodule.span_le]; rintro _ ⟨j, rfl⟩
    let eT : κ → K := Pi.single (M.targetComplex j) 1
    let eS : κ → K := Pi.single (M.sourceComplex j) 1
    refine ⟨eT - eS, ?_, funext fun i ↦ ?_⟩
    · simp only [SetLike.mem_coe, LinearMap.mem_ker]; refine funext fun c ↦ ?_
      change (∑ v : κ, if M.linkageGraph.connectedComponentMk v = c then eT v - eS v else 0) = 0
      have hsingle (u : κ) : (∑ v : κ, if M.linkageGraph.connectedComponentMk v = c then
          (Pi.single u (1 : K) : κ → K) v else 0) =
          if M.linkageGraph.connectedComponentMk u = c then 1 else 0 := by
        rw [Finset.sum_eq_single u] <;> simp +contextual [Pi.single_eq_of_ne]
      rw [Finset.sum_congr rfl fun v _ ↦ (by split_ifs <;> simp :
        (if M.linkageGraph.connectedComponentMk v = c then eT v - eS v else 0) =
        (if M.linkageGraph.connectedComponentMk v = c then eT v else 0) -
          if M.linkageGraph.connectedComponentMk v = c then eS v else 0),
        Finset.sum_sub_distrib, hsingle, hsingle,
        M.linkageGraph_connectedComponentMk_eq j, sub_self]
    · change (∑ u : κ, (M.complexMatrix i u : K) * (eT u - eS u)) = M.stoichiometricMatrixRing K i j
      simp_rw [mul_sub, Finset.sum_sub_distrib, eT, eS, Pi.single_apply, mul_ite, mul_one, mul_zero]
      simp [stoichiometricMatrixRing_apply]
  have hle := (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le Y (LinearMap.ker π))
  have hcard : M.linkageClassCount = Fintype.card CC := Nat.card_eq_fintype_card
  rw [stoichiometricRank_def]; omega

/-- The **Feinberg deficiency** `δ = |κ| - ℓ - s` over `ℚ`. By
`stoichiometricRank_add_linkageClassCount_le_card`, `s + ℓ ≤ |κ|` so no clamping occurs. -/
noncomputable def feinbergDeficiency [Fintype κ] : ℕ :=
  Fintype.card κ - M.linkageClassCount - M.stoichiometricRank ℚ

theorem feinbergDeficiency_def [Fintype κ] :
    M.feinbergDeficiency = Fintype.card κ - M.linkageClassCount - M.stoichiometricRank ℚ := rfl

@[simp, grind =] theorem feinbergDeficiency_withRate [Fintype κ] (k : ρ → S) :
    (M.withRate k).feinbergDeficiency = M.feinbergDeficiency := rfl

/-- Exact additive identity `δ + ℓ + s = |κ|` witnessing that `feinbergDeficiency` never clamps. -/
theorem feinbergDeficiency_add_linkageClassCount_add_stoichiometricRank [Fintype κ] :
    M.feinbergDeficiency + M.linkageClassCount + M.stoichiometricRank ℚ = Fintype.card κ := by
  have h := M.stoichiometricRank_add_linkageClassCount_le_card ℚ
  rw [feinbergDeficiency_def]; omega
end LinkageGraph

/-! ## Dynamical Properties: Smoothness, Conservation, and Orthant Invariance -/

section Dynamics
variable {σ κ ρ R S : Type*} [Fintype σ]

/-- Single-reaction Kamke inward-pointing condition: when `∀ k, 0 ≤ x k` and `x i = 0`, we have
`0 ≤ M.unitReactionDrift j x i`. -/
theorem unitReactionDrift_nonneg_of_coord_eq_zero [CommRing S] [PartialOrder S] [IsOrderedRing S]
    (M : MassActionNetwork σ κ ρ R) {x : σ → S} (hx : ∀ k, 0 ≤ x k) {i : σ} (hxi : x i = 0)
    (j : ρ) : 0 ≤ M.unitReactionDrift j x i := by
  by_cases hsrc : M.complexMatrix i (M.sourceComplex j) = 0
  · rw [unitReactionDrift_apply, stoichiometricMatrixRing_apply, hsrc, Nat.cast_zero, sub_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (M.complexMonomial_nonneg hx _)
  · rw [unitReactionDrift_apply, M.complexMonomial_eq_zero_of_coord_eq_zero hxi hsrc, mul_zero]

/-- **Kamke inward-pointing boundary condition** over any ordered commutative ring: if
`M.HasNonnegRates`, `∀ k, 0 ≤ x k`, and `x i = 0`, then `0 ≤ M.massActionDrift x i`. -/
theorem massActionDrift_nonneg_of_coord_eq_zero [Fintype ρ] [CommRing R] [PartialOrder R]
    [IsOrderedRing R] (M : MassActionNetwork σ κ ρ R) (hr : M.HasNonnegRates) {x : σ → R}
    (hx : ∀ k, 0 ≤ x k) {i : σ} (hxi : x i = 0) : 0 ≤ M.massActionDrift x i := by
  rw [massActionDrift_eq_sum_unitReactionDrift, Finset.sum_apply]
  refine Finset.sum_nonneg fun j _ ↦ ?_
  simpa only [Pi.smul_apply, smul_eq_mul] using
    mul_nonneg (hr j) (M.unitReactionDrift_nonneg_of_coord_eq_zero hx hxi j)

/-- Smoothness (`C^∞`) of each complex monomial on `σ → ℝ`. -/
theorem contDiff_complexMonomial (M : MassActionNetwork σ κ ρ R) (u : κ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : σ → ℝ ↦ M.complexMonomial x u) :=
  contDiff_prod fun i _ ↦ (contDiff_apply ℝ (fun _ : σ ↦ ℝ) i).pow _

/-- Smoothness (`C^∞`) of each unit reaction drift on `σ → ℝ`. -/
theorem contDiff_unitReactionDrift (M : MassActionNetwork σ κ ρ R) (j : ρ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (M.unitReactionDrift (S := ℝ) j) :=
  contDiff_pi.mpr fun _ ↦ contDiff_const.mul (M.contDiff_complexMonomial (M.sourceComplex j))

/-- Smoothness (`C^∞`) of each mass-action flux on `σ → ℝ`. -/
theorem contDiff_massActionFlux (M : MassActionNetwork σ κ ρ ℝ) (j : ρ) :
    ContDiff ℝ (⊤ : WithTop ℕ∞) (fun x : σ → ℝ ↦ M.massActionFlux x j) :=
  contDiff_const.mul (M.contDiff_complexMonomial (M.sourceComplex j))

section RealDynamics
variable [Fintype ρ] (M : MassActionNetwork σ κ ρ ℝ)

/-- Smoothness (`C^∞`) of `M.massActionDrift` on `σ → ℝ`. -/
theorem contDiff_massActionDrift : ContDiff ℝ (⊤ : WithTop ℕ∞) M.massActionDrift :=
  contDiff_pi.mpr fun _ ↦ ContDiff.sum fun j _ ↦ contDiff_const.mul (M.contDiff_massActionFlux j)

/-- Continuity of `M.massActionDrift` on `σ → ℝ`. -/
theorem continuous_massActionDrift : Continuous M.massActionDrift :=
  M.contDiff_massActionDrift.continuous

/-- Every mass-action drift vector field is locally Lipschitz on `σ → ℝ`. -/
theorem locallyLipschitz_massActionDrift : LocallyLipschitz M.massActionDrift :=
  (M.contDiff_massActionDrift.of_le (by simp)).locallyLipschitz

/-- On any compact subset `K ⊆ σ → ℝ`, `M.massActionDrift` is globally Lipschitz. -/
theorem exists_lipschitzOnWith_massActionDrift_of_isCompact {K : Set (σ → ℝ)} (hK : IsCompact K) :
    ∃ L : ℝ≥0, LipschitzOnWith L M.massActionDrift K :=
  M.locallyLipschitz_massActionDrift.locallyLipschitzOn.exists_lipschitzOnWith_of_compact hK

/-- **Stoichiometric conservation along trajectories on `[a, b]`**: if `c` is a stoichiometric first
integral and `x` is continuous on `Icc a b` solving `x' = M.massActionDrift (x t)` on `Ioo a b`,
then `c ⬝ᵥ x t = c ⬝ᵥ x a` for all `t ∈ Icc a b`. -/
theorem dotProduct_eq_const_of_isStoichiometricFirstIntegral {c : σ → ℝ}
    (hc : M.IsStoichiometricFirstIntegral c) {a b : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (M.massActionDrift (x t)) t) :
    ∀ t ∈ Icc a b, c ⬝ᵥ x t = c ⬝ᵥ x a := by
  let g : ℝ → ℝ := fun t ↦ c ⬝ᵥ x t
  have hcoord_cont (i : σ) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hg_cont : ContinuousOn g (Icc a b) := by
    change ContinuousOn (fun t ↦ ∑ i : σ, c i * x t i) (Icc a b); fun_prop
  have hg_deriv : ∀ t ∈ interior (Icc a b), HasDerivWithinAt g 0 (interior (Icc a b)) t := by
    intro t ht; rw [interior_Icc] at ht
    have hd : HasDerivAt g (c ⬝ᵥ M.massActionDrift (x t)) t :=
      HasDerivAt.fun_sum fun i _ ↦ (hasDerivAt_pi.mp (hx_deriv t ht) i).const_mul (c i)
    rw [M.dotProduct_massActionDrift_eq_zero hc (x t)] at hd
    exact hd.hasDerivWithinAt
  have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b) hg_cont hg_deriv
    (fun _ _ ↦ le_rfl)
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b) hg_cont hg_deriv
    (fun _ _ ↦ le_rfl)
  exact fun t ht ↦ le_antisymm (hanti ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)
    (hmono ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1)

/-- Global stoichiometric conservation along trajectories defined on all of `ℝ`. -/
theorem dotProduct_eq_const_of_isStoichiometricFirstIntegral_univ {c : σ → ℝ}
    (hc : M.IsStoichiometricFirstIntegral c) {x : ℝ → σ → ℝ}
    (hx_deriv : ∀ t : ℝ, HasDerivAt x (M.massActionDrift (x t)) t) (t t₀ : ℝ) :
    c ⬝ᵥ x t = c ⬝ᵥ x t₀ := by
  have hcont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hx_deriv s).continuousAt
  rcases le_total t₀ t with h | h
  · exact M.dotProduct_eq_const_of_isStoichiometricFirstIntegral hc hcont.continuousOn
      (fun s _ ↦ hx_deriv s) t ⟨h, le_rfl⟩
  · exact (M.dotProduct_eq_const_of_isStoichiometricFirstIntegral hc hcont.continuousOn
      (fun s _ ↦ hx_deriv s) t₀ ⟨h, le_rfl⟩).symm

private theorem hasDerivAt_sq_min_zero (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (min s 0) ^ 2) (2 * min r 0) r := by
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun s : ℝ ↦ s ^ 2) := by
      filter_upwards [Iio_mem_nhds hr] with s hs; simp [min_eq_left hs.le]
    rw [min_eq_left hr.le]
    exact (by convert hasDerivAt_pow 2 r using 1; ring : HasDerivAt (fun s ↦ s ^ 2) (2 * r) r)
      |>.congr_of_eventuallyEq h_ev
  · rw [min_self, mul_zero, hasDerivAt_iff_tendsto_slope_zero]
    have h0 : Tendsto (fun h : ℝ ↦ |h|) (𝓝 (0 : ℝ)) (𝓝 |(0 : ℝ)|) :=
      continuous_abs.continuousAt.tendsto
    rw [abs_zero] at h0
    refine squeeze_zero_norm' (a := fun h : ℝ ↦ |h|) ?_ (h0.mono_left nhdsWithin_le_nhds)
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    simp only [zero_add, min_self, sq, mul_zero, sub_zero, smul_eq_mul, norm_mul, norm_inv,
      Real.norm_eq_abs]
    have hmin : |min h 0| ≤ |h| := by
      rcases le_total h 0 with h0 | h0
      · rw [min_eq_left h0]
      · rw [min_eq_right h0, abs_zero]; exact abs_nonneg h
    calc |h|⁻¹ * (|min h 0| * |min h 0|)
      _ ≤ |h|⁻¹ * (|h| * |h|) := mul_le_mul_of_nonneg_left
          (mul_le_mul hmin hmin (abs_nonneg _) (abs_nonneg _)) (inv_nonneg.mpr (abs_nonneg h))
      _ = |h| := by rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hh), one_mul]
  · have h_ev : (fun s : ℝ ↦ (min s 0) ^ 2) =ᶠ[𝓝 r] (fun _ : ℝ ↦ (0 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds hr] with s hs; simp [min_eq_right hs.le]
    rw [min_eq_right hr.le, mul_zero]
    exact (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq h_ev

/-- **Forward invariance of the nonnegative orthant on `[a, b]`**: if `M` has nonnegative rate
constants and `x` is continuous on `Icc a b`, starts nonnegative at `a`, and satisfies
`x' = M.massActionDrift (x t)` on `Ioo a b`, then `0 ≤ x t i` for all `t ∈ Icc a b` and `i : σ`. -/
theorem nonneg_along_trajectory_of_hasDerivAt (hr : M.HasNonnegRates) {a b : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ioo a b, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : ∀ i, 0 ≤ x a i) : ∀ t ∈ Icc a b, ∀ i, 0 ≤ x t i := by
  obtain ⟨R, hR⟩ := (isCompact_Icc.image_of_continuousOn hx_cont).isBounded.subset_closedBall
    (0 : σ → ℝ)
  let R₀ : ℝ := max R 0
  have hx_mem : ∀ t ∈ Icc a b, x t ∈ Metric.closedBall (0 : σ → ℝ) R₀ := fun t ht ↦
    Metric.closedBall_subset_closedBall (le_max_left R 0) (hR (mem_image_of_mem x ht))
  obtain ⟨L, hL⟩ :=
    M.exists_lipschitzOnWith_massActionDrift_of_isCompact (isCompact_closedBall (0 : σ → ℝ) R₀)
  let E : ℝ → ℝ := fun t ↦ ∑ i : σ, (min (x t i) 0) ^ 2
  have hcoord_cont (i : σ) : ContinuousOn (fun t ↦ x t i) (Icc a b) :=
    (continuous_apply i).comp_continuousOn hx_cont
  have hE_cont : ContinuousOn E (Icc a b) := by
    change ContinuousOn (fun t ↦ ∑ i : σ, (min (x t i) 0) ^ 2) (Icc a b); fun_prop
  have hE_deriv :
      ∀ t ∈ Ioo a b, HasDerivAt E (2 * ∑ i : σ, min (x t i) 0 * M.massActionDrift (x t) i) t := by
    intro t ht
    have hsum : HasDerivAt E (∑ i : σ, 2 * min (x t i) 0 * M.massActionDrift (x t) i) t :=
      HasDerivAt.fun_sum fun i _ ↦ by
        change HasDerivAt ((fun s : ℝ ↦ (min s 0) ^ 2) ∘ fun s ↦ x s i) _ t
        exact (hasDerivAt_sq_min_zero (x t i)).comp t (hasDerivAt_pi.mp (hx_deriv t ht) i)
    simpa only [Finset.mul_sum, mul_assoc] using hsum
  have hE_a : E a = 0 := Finset.sum_eq_zero fun i _ ↦ by
    rw [min_eq_right (hxa i), zero_pow two_ne_zero]
  have hE_ineq : ∀ t ∈ Ioo a b, deriv E t ≤ (2 * (Fintype.card σ : ℝ) * L) * E t := by
    intro t ht; rw [(hE_deriv t ht).deriv]
    let yPos : σ → ℝ := fun i ↦ max (x t i) 0
    have hyPos_mem : yPos ∈ Metric.closedBall (0 : σ → ℝ) R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right R 0)]
      intro i
      have hxi : |x t i| ≤ R₀ := by
        have hmem := hx_mem t (Ioo_subset_Icc_self ht)
        rw [Metric.mem_closedBall, dist_zero_right] at hmem
        exact (norm_le_pi_norm (x t) i).trans hmem
      rcases le_total (x t i) 0 with hle | hge
      · simp [yPos, max_eq_right hle]
      · rw [show yPos i = x t i from max_eq_left hge, Real.norm_eq_abs]
        exact hxi
    have hdiff (i : σ) : (x t - yPos) i = min (x t i) 0 := by
      change x t i - max (x t i) 0 = min (x t i) 0
      rcases le_total (x t i) 0 with hle | hge
      · rw [max_eq_right hle, min_eq_left hle, sub_zero]
      · rw [max_eq_left hge, min_eq_right hge, sub_self]
    have hnorm_sq : ‖x t - yPos‖ ^ 2 ≤ E t := by
      have hnn : 0 ≤ E t := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hle_s : ‖x t - yPos‖ ≤ Real.sqrt (E t) := by
        rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
        intro j; rw [hdiff j, Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun k ↦ (min (x t k) 0) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      calc ‖x t - yPos‖ ^ 2 ≤ Real.sqrt (E t) ^ 2 :=
            sq_le_sq' (by linarith [norm_nonneg (x t - yPos), Real.sqrt_nonneg (E t)]) hle_s
        _ = E t := Real.sq_sqrt hnn
    have hlip : ‖M.massActionDrift (x t) - M.massActionDrift yPos‖ ≤ (L : ℝ) * ‖x t - yPos‖ := by
      simpa [dist_eq_norm] using hL.dist_le_mul (x t) (hx_mem t (Ioo_subset_Icc_self ht))
        yPos hyPos_mem
    have hsum_le : ∑ i : σ, min (x t i) 0 * M.massActionDrift (x t) i ≤
        (Fintype.card σ : ℝ) * (L : ℝ) * E t := by
      calc ∑ i : σ, min (x t i) 0 * M.massActionDrift (x t) i
        _ ≤ ∑ _ : σ, ((L : ℝ) * E t) := Finset.sum_le_sum fun i _ ↦ by
            have hbd : min (x t i) 0 * M.massActionDrift yPos i ≤ 0 := by
              rcases lt_or_ge (x t i) 0 with hlt | hge
              · exact mul_nonpos_of_nonpos_of_nonneg (min_le_right _ _)
                  (M.massActionDrift_nonneg_of_coord_eq_zero hr (fun _ ↦ le_max_right _ _)
                    (max_eq_right hlt.le))
              · rw [min_eq_right hge, zero_mul]
            have h2 : |min (x t i) 0| ≤ ‖x t - yPos‖ := by
              rw [← hdiff i, ← Real.norm_eq_abs]; exact norm_le_pi_norm (x t - yPos) i
            have h3 : |M.massActionDrift (x t) i - M.massActionDrift yPos i| ≤
                (L : ℝ) * ‖x t - yPos‖ := by
              simpa [Pi.sub_apply, Real.norm_eq_abs] using
                (norm_le_pi_norm (M.massActionDrift (x t) - M.massActionDrift yPos) i).trans hlip
            calc min (x t i) 0 * M.massActionDrift (x t) i
              _ ≤ min (x t i) 0 * (M.massActionDrift (x t) i - M.massActionDrift yPos i) := by
                  linarith
              _ ≤ |min (x t i) 0 * (M.massActionDrift (x t) i - M.massActionDrift yPos i)| :=
                  le_abs_self _
              _ = |min (x t i) 0| * |M.massActionDrift (x t) i - M.massActionDrift yPos i| :=
                  abs_mul _ _
              _ ≤ ‖x t - yPos‖ * ((L : ℝ) * ‖x t - yPos‖) :=
                  mul_le_mul h2 h3 (abs_nonneg _) (norm_nonneg _)
              _ = (L : ℝ) * ‖x t - yPos‖ ^ 2 := by ring
              _ ≤ (L : ℝ) * E t := mul_le_mul_of_nonneg_left hnorm_sq L.coe_nonneg
        _ = (Fintype.card σ : ℝ) * (L : ℝ) * E t := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc]
    linarith
  have hE_zero := TauCeti.eq_zero_on_interval_of_deriv_le_mul hE_cont
    (fun t ht ↦ (hE_deriv t ht).differentiableAt) hE_a
    (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) hE_ineq
  intro t ht i
  have hsq0 : (min (x t i) 0) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp (hE_zero ht) i (Finset.mem_univ i)
  exact min_eq_right_iff.mp (sq_eq_zero_iff.mp hsq0)

/-- **Forward invariance on `[a, ∞)`**: any solution continuous on `Ici a`, differentiable with
drift `M.massActionDrift` on `Ioi a`, and starting nonnegative stays nonnegative for all `t ≥ a`. -/
theorem nonneg_along_trajectory_on_Ici (hr : M.HasNonnegRates) {a : ℝ} {x : ℝ → σ → ℝ}
    (hx_cont : ContinuousOn x (Ici a))
    (hx_deriv : ∀ t ∈ Ioi a, HasDerivAt x (M.massActionDrift (x t)) t)
    (hxa : ∀ i, 0 ≤ x a i) : ∀ t ≥ a, ∀ i, 0 ≤ x t i := fun t ht ↦
  M.nonneg_along_trajectory_of_hasDerivAt hr
    (hx_cont.mono fun _ hs ↦ hs.1) (fun s hs ↦ hx_deriv s hs.1) hxa t ⟨ht, le_rfl⟩
end RealDynamics
end Dynamics

end MassActionNetwork

/-! ## Canonical Examples and Sharpness Witnesses -/

section Examples
open MassActionNetwork

/-- The reversible **Michaelis--Menten enzymatic reaction network** `E + S ⇌ C ⇌ E + P` with
species `(0: E, 1: S, 2: C, 3: P)`, complexes `(0: E + S, 1: C, 2: E + P)`, and reactions
`(0: E+S → C, 1: C → E+S, 2: C → E+P, 3: E+P → C)`. -/
def michaelisMentenNetwork {R : Type*} (k₁ km₁ k₂ km₂ : R) :
    MassActionNetwork (Fin 4) (Fin 3) (Fin 4) R where
  complexMatrix := Matrix.of fun i u ↦
    match i, u with
    | 0, 0 => 1 | 1, 0 => 1 | 2, 1 => 1 | 0, 2 => 1 | 3, 2 => 1 | _, _ => 0
  sourceComplex := ![0, 1, 1, 2]
  targetComplex := ![1, 0, 2, 1]
  rate := ![k₁, km₁, k₂, km₂]

theorem hasDistinctComplexes_michaelisMentenNetwork {R : Type*} (k₁ km₁ k₂ km₂ : R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; intro u v huv; fin_cases u <;> fin_cases v
  all_goals first
    | rfl
    | (have h := huv 1; simp [michaelisMentenNetwork] at h; done)
    | (have h := huv 2; simp [michaelisMentenNetwork] at h)

theorem isLoopless_michaelisMentenNetwork {R : Type*} (k₁ km₁ k₂ km₂ : R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).IsLoopless :=
  fun j ↦ by fin_cases j <;> simp [michaelisMentenNetwork]

/-- Explicit enzyme/substrate/complex/product drift equations for `michaelisMentenNetwork`. -/
theorem massActionDrift_michaelisMentenNetwork {R : Type*} [CommRing R]
    (k₁ km₁ k₂ km₂ : R) (x : Fin 4 → R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).massActionDrift x =
      ![(km₁ + k₂) * x 2 - k₁ * x 0 * x 1 - km₂ * x 0 * x 3,
        -k₁ * x 0 * x 1 + km₁ * x 2,
        k₁ * x 0 * x 1 - (km₁ + k₂) * x 2 + km₂ * x 0 * x 3,
        k₂ * x 2 - km₂ * x 0 * x 3] := by
  ext i; fin_cases i <;>
    simp [michaelisMentenNetwork, massActionDrift, massActionFlux, complexMonomial,
      Fin.sum_univ_four, Fin.prod_univ_four] <;> ring

/-- Explicit `3 × 3` kinetic Laplacian matrix of `michaelisMentenNetwork`. -/
theorem kineticLaplacian_michaelisMentenNetwork {R : Type*} [CommRing R] (k₁ km₁ k₂ km₂ : R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).kineticLaplacian =
      Matrix.of fun u v : Fin 3 ↦
        match u, v with
        | 0, 0 => -k₁ | 0, 1 => km₁ | 0, 2 => 0
        | 1, 0 => k₁  | 1, 1 => -(km₁ + k₂) | 1, 2 => km₂
        | 2, 0 => 0   | 2, 1 => k₂  | 2, 2 => -km₂ := by
  ext u v; fin_cases u <;> fin_cases v <;>
    simp [michaelisMentenNetwork, kineticLaplacian, Fin.sum_univ_four, neg_add_rev, add_comm]

/-- Total enzyme conservation `e + c` is a stoichiometric first integral of Michaelis--Menten. -/
theorem isStoichiometricFirstIntegral_enzyme_michaelisMentenNetwork {R S : Type*} [Ring S]
    (k₁ km₁ k₂ km₂ : R) : (michaelisMentenNetwork k₁ km₁ k₂ km₂).IsStoichiometricFirstIntegral
      (![1, 0, 1, 0] : Fin 4 → S) :=
  fun j ↦ by fin_cases j <;> simp [michaelisMentenNetwork, Fin.sum_univ_four]

/-- Total substrate-product conservation `s + c + p` is a stoichiometric first integral. -/
theorem isStoichiometricFirstIntegral_substrate_michaelisMentenNetwork {R S : Type*} [Ring S]
    (k₁ km₁ k₂ km₂ : R) : (michaelisMentenNetwork k₁ km₁ k₂ km₂).IsStoichiometricFirstIntegral
      (![0, 1, 1, 1] : Fin 4 → S) :=
  fun j ↦ by fin_cases j <;> simp [michaelisMentenNetwork, Fin.sum_univ_four]

/-- Non-tautology witness: free enzyme `e` alone is not conserved over any nontrivial ring `S`. -/
theorem not_isStoichiometricFirstIntegral_freeEnzyme_michaelisMentenNetwork {R S : Type*}
    [Ring S] [Nontrivial S] (k₁ km₁ k₂ km₂ : R) :
    ¬ (michaelisMentenNetwork k₁ km₁ k₂ km₂).IsStoichiometricFirstIntegral
      (![1, 0, 0, 0] : Fin 4 → S) := fun h ↦ by
  have h0 := h 0; simp [michaelisMentenNetwork, Fin.sum_univ_four] at h0

/-- The Michaelis--Menten linkage graph is connected (`ℓ = 1`). -/
theorem linkageClassCount_michaelisMentenNetwork {R : Type*} (k₁ km₁ k₂ km₂ : R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).linkageClassCount = 1 := by
  let M := michaelisMentenNetwork k₁ km₁ k₂ km₂
  have h01 : M.linkageGraph.Adj 0 1 :=
    M.linkageGraph_adj_of_reaction (j := 0) (by simp [M, michaelisMentenNetwork])
  have h12 : M.linkageGraph.Adj 1 2 :=
    M.linkageGraph_adj_of_reaction (j := 2) (by simp [M, michaelisMentenNetwork])
  have hreach (w : Fin 3) : M.linkageGraph.Reachable 1 w := by
    fin_cases w; exacts [h01.symm.reachable, SimpleGraph.Reachable.refl 1, h12.reachable]
  have : Unique M.linkageGraph.ConnectedComponent :=
    { default := M.linkageGraph.connectedComponentMk 1
      uniq := fun c ↦ by
        obtain ⟨u, rfl⟩ := Quot.exists_rep c
        exact (SimpleGraph.ConnectedComponent.eq.mpr (hreach u)).symm }
  simp [linkageClassCount]

/-- The stoichiometric subspace of Michaelis--Menten has dimension `2` over `ℚ`. -/
theorem stoichiometricRank_michaelisMentenNetwork {R : Type*} (k₁ km₁ k₂ km₂ : R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).stoichiometricRank ℚ = 2 := by
  let M := michaelisMentenNetwork k₁ km₁ k₂ km₂
  have hle : M.stoichiometricRank ℚ ≤ 2 := by
    have h := M.stoichiometricRank_add_linkageClassCount_le_card ℚ
    rw [linkageClassCount_michaelisMentenNetwork] at h
    have hc : Fintype.card (Fin 3) = 3 := Fintype.card_fin 3; omega
  have hge : 2 ≤ M.stoichiometricRank ℚ := by
    let v : Fin 2 → M.stoichiometricSubspace ℚ :=
      ![⟨fun i ↦ M.stoichiometricMatrixRing ℚ i 0,
          M.stoichiometricCol_mem_stoichiometricSubspace 0⟩,
        ⟨fun i ↦ M.stoichiometricMatrixRing ℚ i 2,
          M.stoichiometricCol_mem_stoichiometricSubspace 2⟩]
    have hli : LinearIndependent ℚ v := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h1 : (∑ k : Fin 2, g k • (v k : Fin 4 → ℚ)) 1 = 0 := by
        simpa using congrFun (congrArg Subtype.val hg) 1
      have h3 : (∑ k : Fin 2, g k • (v k : Fin 4 → ℚ)) 3 = 0 := by
        simpa using congrFun (congrArg Subtype.val hg) 3
      simp [v, M, michaelisMentenNetwork, Fin.sum_univ_two] at h1 h3
      intro i; fin_cases i <;> assumption
    rw [stoichiometricRank_def]; simpa using hli.fintype_card_le_finrank
  exact le_antisymm hle hge

/-- The reversible Michaelis--Menten network has Feinberg deficiency zero (`3 - 1 - 2 = 0`). -/
theorem feinbergDeficiency_michaelisMentenNetwork {R : Type*} (k₁ km₁ k₂ km₂ : R) :
    (michaelisMentenNetwork k₁ km₁ k₂ km₂).feinbergDeficiency = 0 := by
  rw [feinbergDeficiency_def, linkageClassCount_michaelisMentenNetwork,
    stoichiometricRank_michaelisMentenNetwork]; simp

/-- Single-reaction two-species decay network `X₀ → X₁` with rate `k`. -/
def decayNetwork {R : Type*} (k : R) : MassActionNetwork (Fin 2) (Fin 2) (Fin 1) R where
  complexMatrix := Matrix.of fun i u ↦ if i = u then 1 else 0
  sourceComplex := fun _ ↦ 0
  targetComplex := fun _ ↦ 1
  rate := fun _ ↦ k

theorem hasDistinctComplexes_decayNetwork {R : Type*} (k : R) :
    (decayNetwork k).HasDistinctComplexes := by
  rw [hasDistinctComplexes_iff_forall]; intro u v huv; fin_cases u <;> fin_cases v
  all_goals first | rfl | (have h := huv 0; simp [decayNetwork] at h)

theorem isLoopless_decayNetwork {R : Type*} (k : R) : (decayNetwork k).IsLoopless :=
  fun _ ↦ by simp [decayNetwork]

theorem massActionDrift_decayNetwork {R : Type*} [CommRing R] (k : R) (x : Fin 2 → R) :
    (decayNetwork k).massActionDrift x = ![-k * x 0, k * x 0] := by
  ext i; fin_cases i <;> simp [decayNetwork, massActionDrift, massActionFlux, complexMonomial]

/-- Analytic trajectory `t ↦ (e^t, 1 - e^t)` for `decayNetwork (-1 : ℝ)` starting at `(1, 0)`. -/
noncomputable def decayNegTrajectory (t : ℝ) : Fin 2 → ℝ := ![Real.exp t, 1 - Real.exp t]

theorem decayNegTrajectory_def (t : ℝ) :
    decayNegTrajectory t = ![Real.exp t, 1 - Real.exp t] := rfl

/-- **Sharpness counterexample**: dropping `HasNonnegRates` breaks forward invariance of the
nonnegative orthant (`decayNetwork (-1 : ℝ)` leaves `ℝ≥0²` at `t = 1` with `1 - exp 1 < 0`). -/
theorem decayNegTrajectory_exits_nonnegOrthant :
    ¬ (decayNetwork (-1 : ℝ)).HasNonnegRates ∧ (∀ i, 0 ≤ decayNegTrajectory 0 i) ∧
      (∀ t : ℝ, HasDerivAt decayNegTrajectory
        ((decayNetwork (-1 : ℝ)).massActionDrift (decayNegTrajectory t)) t) ∧
      decayNegTrajectory 1 1 < 0 := by
  refine ⟨fun h ↦ by have h0 := h 0; norm_num [decayNetwork] at h0,
    fun i ↦ by fin_cases i <;> simp [decayNegTrajectory], fun t ↦ ?_, ?_⟩
  · rw [hasDerivAt_pi]; intro i; rw [massActionDrift_decayNetwork]; fin_cases i
    · simpa [decayNegTrajectory] using Real.hasDerivAt_exp t
    · simpa [decayNegTrajectory] using (hasDerivAt_const t (1 : ℝ)).fun_sub (Real.hasDerivAt_exp t)
  · simp only [decayNegTrajectory, Matrix.cons_val_one, Matrix.cons_val_zero, sub_neg]
    linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- Witness network on `Fin 2` with distinct complexes `(1, 0), (0, 1)` and self-loop `0 → 0`,
showing `HasDistinctComplexes` does not imply `IsLoopless`. -/
def selfLoopNetwork {R : Type*} (k : R) : MassActionNetwork (Fin 2) (Fin 2) (Fin 1) R where
  complexMatrix := Matrix.of fun i u ↦ if i = u then 1 else 0
  sourceComplex := fun _ ↦ 0
  targetComplex := fun _ ↦ 0
  rate := fun _ ↦ k

theorem hasDistinctComplexes_and_not_isLoopless_selfLoopNetwork {R : Type*} (k : R) :
    (selfLoopNetwork k).HasDistinctComplexes ∧ ¬ (selfLoopNetwork k).IsLoopless := by
  refine ⟨?_, fun h ↦ h 0 rfl⟩
  rw [hasDistinctComplexes_iff_forall]; intro u v huv; fin_cases u <;> fin_cases v
  all_goals first | rfl | (have h := huv 0; simp [selfLoopNetwork] at h)

/-- Witness network on `Fin 2` with duplicate complexes `(1, 0), (1, 0)` and loopless reaction
`0 → 1`, showing `IsLoopless` does not imply `HasDistinctComplexes`. -/
def duplicateComplexNetwork {R : Type*} (k : R) : MassActionNetwork (Fin 2) (Fin 2) (Fin 1) R where
  complexMatrix := Matrix.of fun i _ ↦ if i = 0 then 1 else 0
  sourceComplex := fun _ ↦ 0
  targetComplex := fun _ ↦ 1
  rate := fun _ ↦ k

theorem isLoopless_and_not_hasDistinctComplexes_duplicateComplexNetwork {R : Type*} (k : R) :
    (duplicateComplexNetwork k).IsLoopless ∧
      ¬ (duplicateComplexNetwork k).HasDistinctComplexes :=
  ⟨fun _ ↦ by simp [duplicateComplexNetwork],
    fun h ↦ absurd (h (by ext i; simp [duplicateComplexNetwork]) : (0 : Fin 2) = 1) (by decide)⟩

end Examples

end ODE
