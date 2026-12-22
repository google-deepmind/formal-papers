/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.LineDeriv.IntegrationByParts
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Integral.Exp.Decay
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# Multi-Center Coulomb Schrödinger Setup, Coincidence Sets, and 3D Hardy Inequality

Foundational Euclidean, measure-theoretic, and distributional setup for $N$-particle multi-center
Coulomb Schrödinger operators $H = -\Delta + V$ on `Config N = PiLp 2 (fun _ : Fin N ↦ ℝ³)`.

## Main declarations

* `Config`, `configEquivEuclidean`, `permConfig`, `splitParticleEquiv`: configuration space
  $\mathbb{R}^{3N}$ and linear isometric equivalences.
* `coulombPotential`, `coulombPotentialWithout`, `coulombPotentialSmoothPair`: multi-center
  Coulomb potential, partial decompositions, permutation invariance, and regularity.
* `nuclearCoincidenceSet`, `pairCoincidenceSet`, `regularSet`, `pairRegularSet`, `pairDiagonalSet`,
  `particleDist`: coincidence sets, full-measure open domains, and $2$-Lipschitz distance $\ell_j$.
* `pairCoordEquiv`, `particleLaplacian`: unit-Jacobian pair coordinates and partial Laplacians.
* `hardy_ineq_three`, `hardy_ineq_three_sub`, `locallyIntegrable_coulombPotential_sq`: sharp 3D
  Hardy inequality and local $L^2$ integrability of Coulomb potentials.
* `IsWeakCoulombEigenfunction`, `HasExpDecay`, `hydrogenGroundState`: weak Coulomb eigenfunctions,
  exponential decay, and hydrogen $1s$ / constant-function witnesses.
-/

public section
noncomputable section
namespace CoulombEigenfunction

open Filter InnerProductSpace Laplacian MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal RealInnerProductSpace

/-! ### Configuration Space and Canonical Equivalences -/

/-- The $N$-particle $3$-dimensional configuration space $(\mathbb{R}^3)^N$ endowed with the
Euclidean $L^2$ inner product and canonical Lebesgue measure. -/
abbrev Config (N : ℕ) : Type := PiLp 2 fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)
/-- Index flattening equivalence `Fin N × Fin 3 ≃ Fin (3 * N)`. -/
def configIndexEquiv (N : ℕ) : Fin N × Fin 3 ≃ Fin (3 * N) :=
  (finProdFinEquiv (m := N) (n := 3)).trans (finCongr (Nat.mul_comm N 3))

/-- Canonical linear isometry equivalence `Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N))`. -/
def configEquivEuclidean (N : ℕ) : Config N ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (3 * N)) where
  toFun x := WithLp.toLp 2 fun idx ↦
    x ((configIndexEquiv N).symm idx).1 ((configIndexEquiv N).symm idx).2
  invFun y := WithLp.toLp 2 fun j ↦ WithLp.toLp 2 fun a ↦ y (configIndexEquiv N (j, a))
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x := by ext j a; simp [Equiv.symm_apply_apply]
  right_inv y := by ext idx; simp [Equiv.apply_symm_apply]
  norm_map' x := by
    let y : EuclideanSpace ℝ (Fin (3 * N)) := WithLp.toLp 2 fun idx ↦
      x ((configIndexEquiv N).symm idx).1 ((configIndexEquiv N).symm idx).2
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, PiLp.norm_sq_eq_of_L2,
        Equiv.sum_comp (configIndexEquiv N).symm (fun p : Fin N × Fin 3 ↦ ‖x p.1 p.2‖ ^ 2),
        Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun j _ ↦ (EuclideanSpace.norm_sq_eq (x j)).symm
    change ‖y‖ = ‖x‖; nlinarith [norm_nonneg x, norm_nonneg y]
@[simp] theorem configEquivEuclidean_apply (N : ℕ) (x : Config N) (idx : Fin (3 * N)) :
    configEquivEuclidean N x idx =
      x ((configIndexEquiv N).symm idx).1 ((configIndexEquiv N).symm idx).2 := by
  rw [configEquivEuclidean]; rfl
@[simp] theorem configEquivEuclidean_symm_apply (N : ℕ) (y : EuclideanSpace ℝ (Fin (3 * N)))
    (j : Fin N) (a : Fin 3) : (configEquivEuclidean N).symm y j a = y (configIndexEquiv N (j, a)) :=
  by rw [configEquivEuclidean]; rfl
@[simp] theorem finrank_config (N : ℕ) : Module.finrank ℝ (Config N) = 3 * N := by
  rw [(configEquivEuclidean N).toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
theorem measurePreserving_configEquivEuclidean (N : ℕ) :
    MeasurePreserving (configEquivEuclidean N) volume volume :=
  (configEquivEuclidean N).measurePreserving
/-- Coordinate permutation on `Config N` induced by `σ : Equiv.Perm (Fin N)`. -/
def permConfig {N : ℕ} (σ : Equiv.Perm (Fin N)) : Config N ≃ₗᵢ[ℝ] Config N where
  toFun x := WithLp.toLp 2 fun j ↦ x (σ j)
  invFun x := WithLp.toLp 2 fun j ↦ x (σ.symm j)
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  left_inv x := by ext j a; simp
  right_inv x := by ext j a; simp
  norm_map' x := by
    let y : Config N := WithLp.toLp 2 fun j ↦ x (σ j)
    have hsq : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]; exact Equiv.sum_comp σ (fun j ↦ ‖x j‖ ^ 2)
    change ‖y‖ = ‖x‖; nlinarith [norm_nonneg x, norm_nonneg y]
@[simp] theorem permConfig_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Config N) (j : Fin N) :
    permConfig σ x j = x (σ j) := by rw [permConfig]; rfl
@[simp] theorem permConfig_symm_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (x : Config N) (j : Fin N) :
    (permConfig σ).symm x j = x (σ.symm j) := by rw [permConfig]; rfl
@[simp] theorem permConfig_one {N : ℕ} (x : Config N) :
    permConfig (1 : Equiv.Perm (Fin N)) x = x := by ext j a; simp
theorem permConfig_mul {N : ℕ} (σ τ : Equiv.Perm (Fin N)) (x : Config N) :
    permConfig (σ * τ) x = permConfig τ (permConfig σ x) := by ext j a; simp
theorem measurePreserving_permConfig {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    MeasurePreserving (permConfig σ) volume volume := (permConfig σ).measurePreserving

/-- Replaces the `j`-th particle coordinate of `x : Config N` by `u : EuclideanSpace ℝ (Fin 3)`. -/
def updateParticle {N : ℕ} (x : Config N) (j : Fin N) (u : EuclideanSpace ℝ (Fin 3)) :
    Config N := WithLp.toLp 2 (Function.update (WithLp.ofLp x) j u)
@[simp] theorem updateParticle_self {N : ℕ} (x : Config N) (j : Fin N)
    (u : EuclideanSpace ℝ (Fin 3)) : updateParticle x j u j = u := by simp [updateParticle]
@[simp] theorem updateParticle_of_ne {N : ℕ} (x : Config N) {i j : Fin N} (h : i ≠ j)
    (u : EuclideanSpace ℝ (Fin 3)) : updateParticle x j u i = x i := by simp [updateParticle, h]
@[simp] theorem updateParticle_eq_self {N : ℕ} (x : Config N) (j : Fin N) :
    updateParticle x j (x j) = x := by ext i a; by_cases h : i = j <;> simp [h]

/-- Linear isometric equivalence splitting off particle `j`:
$\mathbf{x} \mapsto (x_j, \hat{\mathbf{x}}_j)$. -/
def splitParticleEquiv {N : ℕ} (j : Fin N) :
    Config N ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
      PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)) where
  toFun x := WithLp.toLp 2 (x j, WithLp.toLp 2 fun i ↦ x i.val)
  invFun p := WithLp.toLp 2 fun i ↦ if h : i = j then p.fst else p.snd ⟨i, h⟩
  map_add' _ _ := WithLp.ofLp_injective _ (Prod.ext rfl rfl)
  map_smul' _ _ := WithLp.ofLp_injective _ (Prod.ext rfl rfl)
  left_inv x := by ext i a; by_cases h : i = j <;> simp [h]
  right_inv p := WithLp.ofLp_injective _ (Prod.ext (by ext a; simp) (by ext i a; simp [i.property]))
  norm_map' x := by
    let p : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
        PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)) :=
      WithLp.toLp 2 (x j, WithLp.toLp 2 fun i ↦ x i.val)
    have hsq : ‖p‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [WithLp.prod_norm_sq_eq_of_L2 p, PiLp.norm_sq_eq_of_L2 _ p.snd, PiLp.norm_sq_eq_of_L2 _ x,
        ← Finset.add_sum_erase Finset.univ (fun i ↦ ‖x i‖ ^ 2) (Finset.mem_univ j)]
      congr 1
      exact Finset.sum_bij (fun (i : {i : Fin N // i ≠ j}) _ ↦ i.val)
        (fun i _ ↦ Finset.mem_erase.mpr ⟨i.property,
          Finset.mem_univ _⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
    change ‖p‖ = ‖x‖; nlinarith [norm_nonneg x, norm_nonneg p]
@[simp] theorem splitParticleEquiv_apply_fst {N : ℕ} (j : Fin N) (x : Config N) :
    (splitParticleEquiv j x).fst = x j := by rw [splitParticleEquiv]; rfl
@[simp] theorem splitParticleEquiv_apply_snd {N : ℕ} (j : Fin N) (x : Config N)
    (i : {i : Fin N // i ≠ j}) : (splitParticleEquiv j x).snd i = x i.val := by
  rw [splitParticleEquiv]; rfl
@[simp] theorem splitParticleEquiv_symm_apply_self {N : ℕ} (j : Fin N)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
      PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3))) :
    (splitParticleEquiv j).symm p j = p.fst := by
  change (if h : j = j then p.fst else p.snd ⟨j, h⟩) = p.fst; simp
@[simp] theorem splitParticleEquiv_symm_apply_ne {N : ℕ} (j : Fin N)
    (p : WithLp 2 (EuclideanSpace ℝ (Fin 3) ×
      PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)))
    {i : Fin N} (h : i ≠ j) : (splitParticleEquiv j).symm p i = p.snd ⟨i, h⟩ := by
  change (if h' : i = j then p.fst else p.snd ⟨i, h'⟩) = p.snd ⟨i, h⟩; simp [h]
theorem measurePreserving_splitParticleEquiv {N : ℕ} (j : Fin N) :
    MeasurePreserving (splitParticleEquiv j) volume volume :=
  (splitParticleEquiv j).measurePreserving

/-! ### Multi-Center Coulomb Potentials -/

section Potentials
variable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)

/-- The multi-center $N$-particle Coulomb potential with nuclei `R`, charges `Z`, and unit
repulsive pair interactions. -/
def coulombPotential (x : Config N) : ℝ :=
  -∑ l : Fin M, ∑ j : Fin N, Z l / ‖x j - R l‖ +
    ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ else 0
theorem coulombPotential_def (x : Config N) :
    coulombPotential R Z x = -∑ l : Fin M, ∑ j : Fin N, Z l / ‖x j - R l‖ +
      ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ else 0 := by
  rw [coulombPotential]
private lemma ite_ne_eq_add_lt {α : Type*} [LinearOrder α] (a b : α) (c : ℝ) :
    (if a ≠ b then c else 0) = (if a < b then c else 0) + (if b < a then c else 0) := by
  rcases lt_trichotomy a b with h | rfl | h <;>
    simp [*, ne_of_lt, ne_of_gt, not_lt.mpr (le_of_lt _)]
private lemma sum_lt_inv_norm_eq_half (x : Config N) :
    ∑ j : Fin N, ∑ k : Fin N, (if j < k then (1 : ℝ) / ‖x j - x k‖ else 0) =
      (1 / 2 : ℝ) * ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then (1 : ℝ) / ‖x j - x k‖ else 0) := by
  set f : Fin N → Fin N → ℝ := fun j k ↦ (1 : ℝ) / ‖x j - x k‖
  have hswap : (∑ j : Fin N, ∑ k : Fin N, if k < j then f j k else 0) =
      ∑ j : Fin N, ∑ k : Fin N, if j < k then f j k else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [f, norm_sub_rev]
  have hdouble : (∑ j : Fin N, ∑ k : Fin N, if j ≠ k then f j k else 0) =
      2 * ∑ j : Fin N, ∑ k : Fin N, if j < k then f j k else 0 := by
    simp_rw [ite_ne_eq_add_lt, Finset.sum_add_distrib, hswap]; ring
  linarith

/-- The multi-center Coulomb potential is invariant under all particle permutations. -/
@[simp] theorem coulombPotential_perm (σ : Equiv.Perm (Fin N)) (x : Config N) :
    coulombPotential R Z (permConfig σ x) = coulombPotential R Z x := by
  rw [coulombPotential_def, coulombPotential_def, sum_lt_inv_norm_eq_half, sum_lt_inv_norm_eq_half]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun l _ ↦ Equiv.sum_comp σ (fun j ↦ Z l / ‖x j - R l‖)
  · congr 1
    calc ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then (1 : ℝ) / ‖x (σ j) - x (σ k)‖ else 0)
        = ∑ j : Fin N, ∑ k : Fin N, (if σ j ≠ σ k then (1 : ℝ) / ‖x (σ j) - x (σ k)‖ else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [σ.injective.ne_iff]
      _ = ∑ j : Fin N, ∑ k : Fin N, (if σ j ≠ k then (1 : ℝ) / ‖x (σ j) - x k‖ else 0) :=
          Finset.sum_congr rfl fun j _ ↦
            Equiv.sum_comp σ (fun k ↦ if σ j ≠ k then (1 : ℝ) / ‖x (σ j) - x k‖ else 0)
      _ = ∑ j : Fin N, ∑ k : Fin N, (if j ≠ k then (1 : ℝ) / ‖x j - x k‖ else 0) :=
          Equiv.sum_comp σ (fun j ↦ ∑ k : Fin N, if j ≠ k then (1 : ℝ) / ‖x j - x k‖ else 0)

/-- The partial Coulomb potential omitting all interactions involving particle `i`. -/
def coulombPotentialWithout (i : Fin N) (x : Config N) : ℝ :=
  -∑ l : Fin M, ∑ j ∈ Finset.univ.erase i, Z l / ‖x j - R l‖ +
    ∑ j : Fin N, ∑ k : Fin N, if j < k ∧ j ≠ i ∧ k ≠ i then (1 : ℝ) / ‖x j - x k‖ else 0
theorem coulombPotentialWithout_def (i : Fin N) (x : Config N) :
    coulombPotentialWithout R Z i x =
      -∑ l : Fin M, ∑ j ∈ Finset.univ.erase i, Z l / ‖x j - R l‖ +
        ∑ j : Fin N, ∑ k : Fin N, if j < k ∧ j ≠ i ∧ k ≠ i then (1 : ℝ) / ‖x j - x k‖ else 0 := by
  rw [coulombPotentialWithout]

/-- Splitting `coulombPotential` into `coulombPotentialWithout` plus particle `i`'s terms. -/
theorem coulombPotential_eq_without_add (i : Fin N) (x : Config N) :
    coulombPotential R Z x = coulombPotentialWithout R Z i x - ∑ l : Fin M, Z l / ‖x i - R l‖ +
      ∑ k ∈ Finset.univ.erase i, (1 : ℝ) / ‖x i - x k‖ := by
  rw [coulombPotential_def, coulombPotentialWithout_def]
  have hnuc : (∑ l : Fin M, ∑ j : Fin N, Z l / ‖x j - R l‖) = (∑ l : Fin M, Z l / ‖x i - R l‖) +
      ∑ l : Fin M, ∑ j ∈ Finset.univ.erase i, Z l / ‖x j - R l‖ := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ ↦
      (Finset.add_sum_erase Finset.univ (fun j ↦ Z l / ‖x j - R l‖) (Finset.mem_univ i)).symm
  set f : Fin N → Fin N → ℝ := fun j k ↦ (1 : ℝ) / ‖x j - x k‖
  have hpt : ∀ j k : Fin N, (if j < k then f j k else 0) =
      (if j < k ∧ j ≠ i ∧ k ≠ i then f j k else 0) +
        (if j = i ∧ i < k then f i k else 0) + (if k = i ∧ j < i then f j i else 0) := fun j k ↦ by
    by_cases hjk : j < k
    · by_cases hji : j = i
      · subst hji; simp [hjk, ne_of_gt hjk]
      · by_cases hki : k = i <;> [ (subst hki; simp [hjk, hji]); simp [hjk, hji, hki] ]
    · simp [hjk, show ¬ (j = i ∧ i < k) from fun ⟨h1, h2⟩ ↦ hjk (h1 ▸ h2),
        show ¬ (k = i ∧ j < i) from fun ⟨h1, h2⟩ ↦ hjk (h1 ▸ h2)]
  have hpair : (∑ j : Fin N, ∑ k : Fin N, if j < k then f j k else 0) =
      (∑ j : Fin N, ∑ k : Fin N, if j < k ∧ j ≠ i ∧ k ≠ i then f j k else 0) +
        ∑ k ∈ Finset.univ.erase i, f i k := by
    simp_rw [hpt, Finset.sum_add_distrib]
    rw [show (∑ j : Fin N, ∑ k : Fin N, if j = i ∧ i < k then f i k else 0) =
        ∑ k : Fin N, if i < k then f i k else 0 by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun k _ ↦ by by_cases h : i < k <;> simp [h],
      show (∑ j : Fin N, ∑ k : Fin N, if k = i ∧ j < i then f j i else 0) =
        ∑ j : Fin N, if j < i then f i j else 0 from
      Finset.sum_congr rfl fun j _ ↦ by by_cases h : j < i <;> simp [h, f, norm_sub_rev],
      add_assoc]
    congr 1; rw [← Finset.sum_add_distrib]; simp_rw [← ite_ne_eq_add_lt i, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext k; simp [Finset.mem_erase, ne_comm]) (fun _ _ ↦ rfl)
  linarith

/-- The Coulomb potential with the single pair interaction `1 / ‖x j - x k‖` omitted. -/
def coulombPotentialSmoothPair (j k : Fin N) (x : Config N) : ℝ :=
  -∑ l : Fin M, ∑ i : Fin N, Z l / ‖x i - R l‖ +
    ∑ a : Fin N, ∑ b : Fin N,
      if a < b ∧ ({a, b} : Set (Fin N)) ≠ {j, k} then (1 : ℝ) / ‖x a - x b‖ else 0
theorem coulombPotentialSmoothPair_def (j k : Fin N) (x : Config N) :
    coulombPotentialSmoothPair R Z j k x = -∑ l : Fin M, ∑ i : Fin N, Z l / ‖x i - R l‖ +
      ∑ a : Fin N, ∑ b : Fin N,
        if a < b ∧ ({a, b} : Set (Fin N)) ≠ {j, k} then (1 : ℝ) / ‖x a - x b‖ else 0 := by
  rw [coulombPotentialSmoothPair]
theorem coulombPotentialSmoothPair_comm (j k : Fin N) (x : Config N) :
    coulombPotentialSmoothPair R Z j k x = coulombPotentialSmoothPair R Z k j x := by
  simp only [coulombPotentialSmoothPair_def, Set.pair_comm j k]

/-- For `j ≠ k`, `coulombPotential` splits into `coulombPotentialSmoothPair` plus
`1 / ‖x j - x k‖`. -/
theorem coulombPotential_eq_smoothPair_add {j k : Fin N} (hjk : j ≠ k) (x : Config N) :
    coulombPotential R Z x = coulombPotentialSmoothPair R Z j k x + (1 : ℝ) / ‖x j - x k‖ := by
  rw [coulombPotential_def, coulombPotentialSmoothPair_def]
  have hsingle : ∀ p q : Fin N,
      (∑ a : Fin N, ∑ b : Fin N, if a = p ∧ b = q then (1 : ℝ) / ‖x a - x b‖ else 0) =
        (1 : ℝ) / ‖x p - x q‖ := fun p q ↦ by
    simp_rw [show ∀ a : Fin N, (∑ b : Fin N, if a = p ∧ b = q then (1 : ℝ) / ‖x a - x b‖ else 0) =
      if a = p then (1 : ℝ) / ‖x p - x q‖ else 0 from fun a ↦ by by_cases ha : a = p <;> simp [ha]]
    simp
  have hlt_uniq : ∀ {p q : Fin N}, p < q → ∀ a b : Fin N,
      (a < b ∧ ({a, b} : Set (Fin N)) = {p, q}) ↔ (a = p ∧ b = q) := fun {p q} hpq a b ↦ by
    refine ⟨fun ⟨hab, heq⟩ ↦ ?_, fun ⟨ha, hb⟩ ↦ by subst ha; subst hb; exact ⟨hpq, rfl⟩⟩
    have ha : a ∈ ({p, q} : Set (Fin N)) := heq ▸ Set.mem_insert a {b}
    have hb : b ∈ ({p, q} : Set (Fin N)) := heq ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact ⟨rfl, rfl⟩ | exact absurd hab (lt_irrefl _) |
        exact absurd (lt_trans hpq hab) (lt_irrefl _)
  have hpair : (∑ a : Fin N, ∑ b : Fin N, if a < b then (1 : ℝ) / ‖x a - x b‖ else 0) =
      (∑ a : Fin N, ∑ b : Fin N,
          if a < b ∧ ({a, b} : Set (Fin N)) ≠ {j, k} then (1 : ℝ) / ‖x a - x b‖ else 0) +
        (1 : ℝ) / ‖x j - x k‖ := by
    simp_rw [show ∀ a b : Fin N, (if a < b then (1 : ℝ) / ‖x a - x b‖ else 0) =
      (if a < b ∧ ({a, b} : Set (Fin N)) ≠ {j, k} then (1 : ℝ) / ‖x a - x b‖ else 0) +
        if a < b ∧ ({a, b} : Set (Fin N)) = {j, k} then (1 : ℝ) / ‖x a - x b‖ else 0 from
      fun a b ↦ by by_cases h1 : a < b <;> by_cases h2 : ({a, b} : Set (Fin N)) = {j, k} <;>
        simp [h1, h2], Finset.sum_add_distrib]
    congr 1
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · simp_rw [hlt_uniq hlt]; exact hsingle j k
    · simp_rw [Set.pair_comm j k, hlt_uniq hgt]; rw [hsingle k j, norm_sub_rev]
  linarith
end Potentials

/-! ### Coincidence Sets, Regular Domains, and Particle Distance -/

/-- The nuclear coincidence set $\{\mathbf{x} : \exists j, l,\, x_j = R_l\}$. -/
def nuclearCoincidenceSet (N : ℕ) {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) :
    Set (Config N) := {x | ∃ j l, x j = R l}
/-- The pair coincidence hyperplane $\{\mathbf{x} : x_j = x_k\}$. -/
def pairCoincidenceSet {N : ℕ} (j k : Fin N) : Set (Config N) := {x | x j = x k}
/-- The regular configuration domain $\mathsf{U}$ avoiding all collisions. -/
def regularSet (N : ℕ) {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) : Set (Config N) :=
  {x | (∀ j l, x j ≠ R l) ∧ (∀ j k, j ≠ k → x j ≠ x k)}
/-- The pair-regular domain $\mathsf{U}_{j,k}$ allowing only the coalescence $x_j = x_k$. -/
def pairRegularSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j k : Fin N) :
    Set (Config N) :=
  {x | (∀ i l, x i ≠ R l) ∧ (∀ a b, a ≠ b → ({a, b} : Set (Fin N)) ≠ {j, k} → x a ≠ x b)}
/-- The pair diagonal $\mathsf{U}_{j,k}^{(d)} = \mathsf{U}_{j,k} \cap \{x_j = x_k\}$. -/
def pairDiagonalSet {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3)) (j k : Fin N) :
    Set (Config N) := pairRegularSet R j k ∩ pairCoincidenceSet j k

section CoincidenceProps
variable {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))

@[simp] theorem mem_nuclearCoincidenceSet (x : Config N) :
    x ∈ nuclearCoincidenceSet N R ↔ ∃ j l, x j = R l := Iff.rfl
@[simp] theorem mem_pairCoincidenceSet (j k : Fin N) (x : Config N) :
    x ∈ pairCoincidenceSet j k ↔ x j = x k := Iff.rfl
@[simp] theorem mem_regularSet (x : Config N) :
    x ∈ regularSet N R ↔ (∀ j l, x j ≠ R l) ∧ (∀ j k, j ≠ k → x j ≠ x k) := Iff.rfl
@[simp] theorem mem_pairRegularSet (j k : Fin N) (x : Config N) : x ∈ pairRegularSet R j k ↔
    (∀ i l, x i ≠ R l) ∧ (∀ a b, a ≠ b → ({a, b} : Set (Fin N)) ≠ {j, k} → x a ≠ x b) := Iff.rfl
@[simp] theorem mem_pairDiagonalSet (j k : Fin N) (x : Config N) :
    x ∈ pairDiagonalSet R j k ↔ x ∈ pairRegularSet R j k ∧ x j = x k := Iff.rfl
theorem pairCoincidenceSet_comm (j k : Fin N) :
    pairCoincidenceSet j k = pairCoincidenceSet k j := by ext x; simp [eq_comm]
theorem pairRegularSet_comm (j k : Fin N) :
    pairRegularSet R j k = pairRegularSet R k j := by ext x; simp [Set.pair_comm j k]
theorem pairDiagonalSet_comm (j k : Fin N) : pairDiagonalSet R j k = pairDiagonalSet R k j := by
  rw [pairDiagonalSet, pairDiagonalSet, pairRegularSet_comm, pairCoincidenceSet_comm]
theorem regularSet_subset_pairRegularSet (j k : Fin N) :
    regularSet N R ⊆ pairRegularSet R j k := fun _ ⟨h1, h2⟩ ↦ ⟨h1, fun a b hab _ ↦ h2 a b hab⟩
theorem isClosed_pairCoincidenceSet (j k : Fin N) : IsClosed (pairCoincidenceSet j k) :=
  isClosed_eq (PiLp.continuous_apply 2 _ j) (PiLp.continuous_apply 2 _ k)
theorem isClosed_nuclearCoincidenceSet (N : ℕ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) :
    IsClosed (nuclearCoincidenceSet N R) := by
  rw [show nuclearCoincidenceSet N R = ⋃ j : Fin N, ⋃ l : Fin M, {x : Config N | x j = R l} by
    ext x; simp]
  exact isClosed_iUnion_of_finite fun j ↦ isClosed_iUnion_of_finite fun _ ↦
    isClosed_eq (PiLp.continuous_apply 2 _ j) continuous_const
theorem isOpen_regularSet (N : ℕ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) :
    IsOpen (regularSet N R) := by
  rw [show regularSet N R = (nuclearCoincidenceSet N R)ᶜ ∩
      ⋂ j : Fin N, ⋂ k : Fin N, ⋂ (_ : j ≠ k), (pairCoincidenceSet j k)ᶜ by ext x; simp]
  exact (isClosed_nuclearCoincidenceSet N R).isOpen_compl.inter
    (isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun k ↦ isOpen_iInter_of_finite fun _ ↦
      (isClosed_pairCoincidenceSet j k).isOpen_compl)
theorem isOpen_pairRegularSet (j k : Fin N) : IsOpen (pairRegularSet R j k) := by
  rw [show pairRegularSet R j k = (nuclearCoincidenceSet N R)ᶜ ∩
      ⋂ a : Fin N, ⋂ b : Fin N, ⋂ (_ : a ≠ b),
        ⋂ (_ : ({a, b} : Set (Fin N)) ≠ {j, k}), (pairCoincidenceSet a b)ᶜ by ext x; simp]
  exact (isClosed_nuclearCoincidenceSet N R).isOpen_compl.inter
    (isOpen_iInter_of_finite fun a ↦ isOpen_iInter_of_finite fun b ↦ isOpen_iInter_of_finite fun _ ↦
      isOpen_iInter_of_finite fun _ ↦ (isClosed_pairCoincidenceSet a b).isOpen_compl)
private lemma volume_affine_ker_zero (L : Config N →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
    (v c : Config N) (hv : L v ≠ 0) : volume {x : Config N | L x = L c} = 0 := by
  have hne : LinearMap.ker L ≠ ⊤ := fun htop ↦
    hv (LinearMap.mem_ker.mp (htop.symm ▸ Submodule.mem_top))
  rw [show {x : Config N | L x = L c} = (fun x : Config N ↦ x - c) ⁻¹' (LinearMap.ker L : Set _) by
    ext x; simp [sub_eq_zero]]
  simpa [sub_eq_add_neg] using (measure_preimage_add_right (μ := (volume : Measure (Config N)))
    (-c) (LinearMap.ker L : Set (Config N))).trans (Measure.addHaar_submodule volume _ hne)
theorem volume_nuclearCoincidenceSet (N : ℕ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) :
    volume (nuclearCoincidenceSet N R) = 0 := by
  rw [show nuclearCoincidenceSet N R = ⋃ j : Fin N, ⋃ l : Fin M, {x : Config N | x j = R l} by
    ext x; simp]
  refine measure_iUnion_null fun j ↦ measure_iUnion_null fun l ↦ ?_
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j).toLinearMap
  have hne : L (updateParticle 0 j (EuclideanSpace.single 0 1)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h; simp [L] at h0
  simpa [L] using volume_affine_ker_zero L (updateParticle 0 j (EuclideanSpace.single 0 1))
    (updateParticle 0 j (R l)) hne
theorem volume_pairCoincidenceSet {j k : Fin N} (hjk : j ≠ k) :
    volume (pairCoincidenceSet j k) = 0 := by
  let L := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) j).toLinearMap -
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) k).toLinearMap
  have hne : L (updateParticle 0 j (EuclideanSpace.single 0 1)) ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u 0) h; simp [L, hjk.symm] at h0
  simpa [pairCoincidenceSet, L, sub_eq_zero] using
    volume_affine_ker_zero L (updateParticle 0 j (EuclideanSpace.single 0 1)) 0 hne
theorem volume_compl_regularSet (N : ℕ) (R : Fin M → EuclideanSpace ℝ (Fin 3)) :
    volume (regularSet N R)ᶜ = 0 :=
  measure_mono_null (t := nuclearCoincidenceSet N R ∪
      ⋃ j, ⋃ k, ⋃ (_ : j ≠ k), pairCoincidenceSet j k) (fun x hx ↦ by
    simp only [mem_compl_iff, mem_regularSet, not_and_or, not_forall, not_not] at hx
    rcases hx with ⟨j, l, h⟩ | ⟨j, k, hjk, h⟩
    · exact Or.inl ⟨j, l, h⟩
    · exact Or.inr (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hjk, h⟩⟩⟩))
    (measure_union_null (volume_nuclearCoincidenceSet N R) (measure_iUnion_null fun _ ↦
      measure_iUnion_null fun _ ↦ measure_iUnion_null fun hjk ↦ volume_pairCoincidenceSet hjk))
theorem volume_compl_pairRegularSet (j k : Fin N) : volume (pairRegularSet R j k)ᶜ = 0 :=
  measure_mono_null (compl_subset_compl.mpr (regularSet_subset_pairRegularSet R j k))
    (volume_compl_regularSet N R)
private lemma contDiffOn_div_norm {s : Set (Config N)} {c : ℝ}
    {g : Config N → EuclideanSpace ℝ (Fin 3)} (hg : ContDiffOn ℝ ⊤ g s)
    (hne : ∀ x ∈ s, g x ≠ 0) : ContDiffOn ℝ ⊤ (fun x ↦ c / ‖g x‖) s :=
  contDiffOn_const.div (hg.norm ℝ hne) fun x hx ↦ norm_ne_zero_iff.mpr (hne x hx)
private lemma contDiffOn_potential_aux (Z : Fin M → ℝ) (s : Set (Config N))
    (P : Fin N → Fin N → Prop) [DecidableRel P]
    (hnuc : ∀ x ∈ s, ∀ i l, x i ≠ R l) (hpair : ∀ x ∈ s, ∀ a b, P a b → x a ≠ x b) :
    ContDiffOn ℝ ⊤ (fun x : Config N ↦ (-∑ l : Fin M, ∑ i : Fin N, Z l / ‖x i - R l‖) +
      ∑ a : Fin N, ∑ b : Fin N, if P a b then (1 : ℝ) / ‖x a - x b‖ else 0) s := by
  let proj : Fin N → Config N →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    fun i ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin 3)) i
  refine (ContDiffOn.neg (ContDiffOn.sum fun l _ ↦ ContDiffOn.sum fun i _ ↦
    contDiffOn_div_norm (((proj i).contDiff.sub contDiff_const).contDiffOn) fun x hx ↦
      sub_ne_zero.mpr (hnuc x hx i l))).add (ContDiffOn.sum fun a _ ↦ ContDiffOn.sum fun b _ ↦ ?_)
  split_ifs with h
  · exact contDiffOn_div_norm ((proj a).contDiff.sub (proj b).contDiff).contDiffOn
      fun x hx ↦ sub_ne_zero.mpr (hpair x hx a b h)
  · exact contDiffOn_const
theorem contDiffOn_coulombPotential (N : ℕ) (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : ContDiffOn ℝ ⊤ (coulombPotential (N := N) R Z) (regularSet N R) :=
  contDiffOn_potential_aux R Z (regularSet N R) (fun j k ↦ j < k) (fun _ hx ↦ hx.1)
    fun _ hx j k hjk ↦ hx.2 j k (ne_of_lt hjk)
theorem contDiffOn_coulombPotentialSmoothPair (Z : Fin M → ℝ) (j k : Fin N) :
    ContDiffOn ℝ ⊤ (coulombPotentialSmoothPair R Z j k) (pairRegularSet R j k) :=
  contDiffOn_potential_aux R Z (pairRegularSet R j k)
    (fun a b ↦ a < b ∧ ({a, b} : Set (Fin N)) ≠ {j, k}) (fun _ hx ↦ hx.1)
    fun _ hx a b hab ↦ hx.2 a b (ne_of_lt hab.1) hab.2
private def particleDistSet (j : Fin N) (x : Config N) : Finset ℝ :=
  (Finset.univ.image fun l : Fin M ↦ ‖x j - R l‖) ∪
    ((Finset.univ.erase j).image fun k : Fin N ↦ ‖x j - x k‖)
private lemma mem_particleDistSet_iff (j : Fin N) (x : Config N) (r : ℝ) :
    r ∈ particleDistSet R j x ↔ (∃ l : Fin M, ‖x j - R l‖ = r) ∨ (∃ k ≠ j, ‖x j - x k‖ = r) := by
  simp [particleDistSet]
private lemma particleDistSet_nonempty (j : Fin N) (x : Config N) (h : 0 < M ∨ 2 ≤ N) :
    (particleDistSet R j x).Nonempty := by
  rcases h with hM | hN
  · exact ⟨_, (mem_particleDistSet_iff ..).mpr (Or.inl ⟨⟨0, hM⟩, rfl⟩)⟩
  · obtain ⟨k, hkj⟩ : ∃ k : Fin N, k ≠ j :=
      if hj0 : j = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, fun h ↦ by simp [hj0, Fin.ext_iff] at h⟩
      else ⟨⟨0, by omega⟩, Ne.symm hj0⟩
    exact ⟨_, (mem_particleDistSet_iff ..).mpr (Or.inr ⟨k, hkj, rfl⟩)⟩

/-- The distance $\ell_j(\mathbf{x})$ from particle `j` to the nearest nucleus or other particle,
taking the value `0` when `M = 0` and `N ≤ 1`. -/
def particleDist (j : Fin N) (x : Config N) : ℝ :=
  if h : (particleDistSet R j x).Nonempty then (particleDistSet R j x).min' h else 0
private lemma particleDist_le_of_mem {j : Fin N} {x : Config N} {r : ℝ}
    (hm : r ∈ particleDistSet R j x) : particleDist R j x ≤ r := by
  have hne : (particleDistSet R j x).Nonempty := ⟨_, hm⟩
  simp only [particleDist, hne, ↓reduceDIte]; exact Finset.min'_le _ _ hm
theorem particleDist_nonneg (j : Fin N) (x : Config N) : 0 ≤ particleDist R j x := by
  unfold particleDist; split_ifs with h
  · refine Finset.le_min' _ _ _ fun r hr ↦ ?_
    rcases (mem_particleDistSet_iff R j x r).mp hr with ⟨_, rfl⟩ | ⟨_, -, rfl⟩ <;>
      exact norm_nonneg _
  · exact le_rfl
theorem particleDist_le_nuclear (j : Fin N) (l : Fin M) (x : Config N) :
    particleDist R j x ≤ ‖x j - R l‖ :=
  particleDist_le_of_mem R ((mem_particleDistSet_iff ..).mpr (Or.inl ⟨l, rfl⟩))
theorem particleDist_le_pair {j k : Fin N} (hkj : k ≠ j) (x : Config N) :
    particleDist R j x ≤ ‖x j - x k‖ :=
  particleDist_le_of_mem R ((mem_particleDistSet_iff ..).mpr (Or.inr ⟨k, hkj, rfl⟩))
theorem le_particleDist_iff (j : Fin N) (x : Config N) (h : 0 < M ∨ 2 ≤ N) (r : ℝ) :
    r ≤ particleDist R j x ↔
      (∀ l : Fin M, r ≤ ‖x j - R l‖) ∧ (∀ k : Fin N, k ≠ j → r ≤ ‖x j - x k‖) := by
  simp only [particleDist, particleDistSet_nonempty R j x h, ↓reduceDIte, Finset.le_min'_iff,
    mem_particleDistSet_iff]
  exact ⟨fun hr ↦ ⟨fun l ↦ hr _ (Or.inl ⟨l, rfl⟩), fun k hkj ↦ hr _ (Or.inr ⟨k, hkj, rfl⟩)⟩,
    fun ⟨h1, h2⟩ _ hd ↦ by rcases hd with ⟨l, rfl⟩ | ⟨k, hkj, rfl⟩; exacts [h1 l, h2 k hkj]⟩
theorem particleDist_pos_iff (j : Fin N) (x : Config N) (h : 0 < M ∨ 2 ≤ N) :
    0 < particleDist R j x ↔ (∀ l : Fin M, x j ≠ R l) ∧ (∀ k : Fin N, k ≠ j → x j ≠ x k) := by
  simp only [particleDist, particleDistSet_nonempty R j x h, ↓reduceDIte, Finset.lt_min'_iff,
    mem_particleDistSet_iff]
  refine ⟨fun hr ↦ ⟨fun l ↦ sub_ne_zero.mp (norm_pos_iff.mp (hr _ (Or.inl ⟨l, rfl⟩))),
      fun k hkj ↦ sub_ne_zero.mp (norm_pos_iff.mp (hr _ (Or.inr ⟨k, hkj, rfl⟩)))⟩,
    fun ⟨h1, h2⟩ _ hd ↦ ?_⟩
  rcases hd with ⟨l, rfl⟩ | ⟨k, hkj, rfl⟩
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (h1 l))
  · exact norm_pos_iff.mpr (sub_ne_zero.mpr (h2 k hkj))
private lemma particleDist_sub_le (j : Fin N) (x y : Config N) :
    particleDist R j x - particleDist R j y ≤ 2 * ‖x - y‖ := by
  by_cases hne : (particleDistSet R j y).Nonempty
  · have hmem := (mem_particleDistSet_iff R j y _).mp (Finset.min'_mem _ hne)
    rw [show particleDist R j y = (particleDistSet R j y).min' hne by simp [particleDist, hne]]
    have hcoord : ∀ i : Fin N, ‖x i - y i‖ ≤ ‖x - y‖ := fun i ↦ PiLp.norm_apply_le (x - y) i
    rcases hmem with ⟨l, hrl⟩ | ⟨k, hkj, hrk⟩
    · rw [← hrl]
      have htri : ‖x j - R l‖ ≤ ‖y j - R l‖ + ‖x j - y j‖ := by
        simpa [sub_add_sub_cancel'] using norm_add_le (y j - R l) (x j - y j)
      linarith [particleDist_le_nuclear R j l x, hcoord j, norm_nonneg (x - y)]
    · rw [← hrk]
      have htri : ‖x j - x k‖ ≤ ‖y j - y k‖ + ‖x j - y j‖ + ‖x k - y k‖ := calc
        ‖x j - x k‖ = ‖(y j - y k) + (x j - y j) + (y k - x k)‖ := by abel_nf
        _ ≤ ‖(y j - y k) + (x j - y j)‖ + ‖y k - x k‖ := norm_add_le _ _
        _ ≤ ‖y j - y k‖ + ‖x j - y j‖ + ‖x k - y k‖ := by
          rw [norm_sub_rev (y k) (x k)]; linarith [norm_add_le (y j - y k) (x j - y j)]
      linarith [particleDist_le_pair R hkj x, hcoord j, hcoord k]
  · have hnx : ¬ (particleDistSet R j x).Nonempty := fun ⟨_, hd⟩ ↦ by
      rcases (mem_particleDistSet_iff R j x _).mp hd with ⟨l, -⟩ | ⟨k, hkj, -⟩
      · exact hne ⟨_, (mem_particleDistSet_iff ..).mpr (Or.inl ⟨l, rfl⟩)⟩
      · exact hne ⟨_, (mem_particleDistSet_iff ..).mpr (Or.inr ⟨k, hkj, rfl⟩)⟩
    simp only [particleDist, hne, hnx, ↓reduceDIte, sub_self]; positivity

/-- The particle distance `particleDist R j` is $2$-Lipschitz on `Config N`. -/
theorem abs_particleDist_sub_le (j : Fin N) (x y : Config N) :
    |particleDist R j x - particleDist R j y| ≤ 2 * ‖x - y‖ :=
  abs_sub_le_iff.mpr ⟨particleDist_sub_le R j x y, by
    rw [norm_sub_rev]; exact particleDist_sub_le R j y x⟩
theorem lipschitzWith_particleDist (j : Fin N) : LipschitzWith 2 (particleDist R j) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa [Real.dist_eq, dist_eq_norm] using abs_particleDist_sub_le R j x y
theorem continuous_particleDist (j : Fin N) : Continuous (particleDist R j) :=
  (lipschitzWith_particleDist R j).continuous
end CoincidenceProps

/-! ### Pair-Coordinate Transformation and Partial Laplacians -/

/-- The pair-coordinate continuous linear equivalence on `Config N` for `j ≠ k`, replacing
`(x j, x k)` by `(r, y) = (x j - x k, (x j + x k) / 2)`. -/
def pairCoordEquiv {N : ℕ} {j k : Fin N} (hjk : j ≠ k) : Config N ≃L[ℝ] Config N :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦ WithLp.toLp 2 fun i ↦
        if i = j then x j - x k else if i = k then (1 / 2 : ℝ) • (x j + x k) else x i
      invFun := fun z ↦ WithLp.toLp 2 fun i ↦
        if i = j then z k + (1 / 2 : ℝ) • z j else if i = k then z k - (1 / 2 : ℝ) • z j else z i
      map_add' := fun _ _ ↦ by
        ext i a; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> simp <;> ring
      map_smul' := fun _ _ ↦ by
        ext i a; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply]
        split_ifs <;> simp <;> ring
      left_inv := fun x ↦ by
        ext i a; by_cases hij : i = j
        · subst hij; simp [hjk.symm]; ring
        · by_cases hik : i = k <;> [ (subst hik; simp [hjk.symm]; ring); simp [hij, hik] ]
      right_inv := fun z ↦ by
        ext i a; by_cases hij : i = j
        · subst hij; simp [hjk.symm]; ring
        · by_cases hik : i = k <;> [ (subst hik; simp [hjk.symm]; ring); simp [hij, hik] ] }

section PairCoord
variable {N : ℕ} {j k : Fin N}

@[simp] theorem pairCoordEquiv_apply_left (hjk : j ≠ k) (x : Config N) :
    pairCoordEquiv hjk x j = x j - x k := by change (if j = j then _ else _) = _; simp
@[simp] theorem pairCoordEquiv_apply_right (hjk : j ≠ k) (x : Config N) :
    pairCoordEquiv hjk x k = (1 / 2 : ℝ) • (x j + x k) := by
  change (if k = j then _ else if k = k then _ else _) = _; simp [hjk.symm]
@[simp] theorem pairCoordEquiv_apply_of_ne {i : Fin N} (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k)
    (x : Config N) : pairCoordEquiv hjk x i = x i := by
  change (if i = j then _ else if i = k then _ else x i) = x i; simp [hij, hik]
@[simp] theorem pairCoordEquiv_symm_apply_left (hjk : j ≠ k) (z : Config N) :
    (pairCoordEquiv hjk).symm z j = z k + (1 / 2 : ℝ) • z j := by
  change (if j = j then _ else _) = _; simp
@[simp] theorem pairCoordEquiv_symm_apply_right (hjk : j ≠ k) (z : Config N) :
    (pairCoordEquiv hjk).symm z k = z k - (1 / 2 : ℝ) • z j := by
  change (if k = j then _ else if k = k then _ else _) = _; simp [hjk.symm]
@[simp] theorem pairCoordEquiv_symm_apply_of_ne {i : Fin N} (hjk : j ≠ k) (hij : i ≠ j)
    (hik : i ≠ k) (z : Config N) : (pairCoordEquiv hjk).symm z i = z i := by
  change (if i = j then _ else if i = k then _ else z i) = z i; simp [hij, hik]
private def configOrthonormalBasis (N : ℕ) : OrthonormalBasis (Fin N × Fin 3) ℝ (Config N) :=
  (EuclideanSpace.basisFun (Fin (3 * N)) ℝ).map (configEquivEuclidean N).symm |>.reindex
    (configIndexEquiv N).symm
private lemma configOrthonormalBasis_apply (j : Fin N) (a : Fin 3) :
    configOrthonormalBasis N (j, a) = updateParticle 0 j (EuclideanSpace.single a 1) := by
  ext i b
  simp only [configOrthonormalBasis, OrthonormalBasis.reindex_apply, OrthonormalBasis.map_apply,
    Equiv.symm_symm, configEquivEuclidean_symm_apply, EuclideanSpace.basisFun_apply]
  change Pi.single (M := fun _ ↦ ℝ) (configIndexEquiv N (j, a)) 1 (configIndexEquiv N (i, b)) = _
  by_cases hi : i = j
  · subst hi; simp only [updateParticle_self]
    change Pi.single (M := fun _ ↦ ℝ) (configIndexEquiv N (i, a)) 1 (configIndexEquiv N (i, b)) =
      Pi.single (M := fun _ ↦ ℝ) a 1 b
    simp only [Pi.single_apply, (configIndexEquiv N).injective.eq_iff, Prod.mk.injEq, true_and]
  · simp [updateParticle_of_ne _ hi, show configIndexEquiv N (i, b) ≠ configIndexEquiv N (j, a)
      from fun h ↦ hi (congrArg Prod.fst ((configIndexEquiv N).injective h))]
private def axisShear (p q : Fin N) (r : Fin 3) (c : ℝ) : Config N →ₗ[ℝ] Config N where
  toFun x := WithLp.toLp 2 fun i ↦ WithLp.toLp 2 fun a ↦
    x i a + if i = p ∧ a = r then c * x q r else 0
  map_add' _ _ := by ext i a; simp only [WithLp.ofLp_add, Pi.add_apply]; split_ifs <;> ring
  map_smul' _ _ := by
    ext i a; simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
private lemma det_axisShear {p q : Fin N} (hpq : p ≠ q) (r : Fin 3) (c : ℝ) :
    LinearMap.det (axisShear p q r c) = 1 := by
  let b := (configOrthonormalBasis N).toBasis; rw [← LinearMap.det_toMatrix b]
  have heval : ∀ (j i : Fin N) (d a : Fin 3),
      configOrthonormalBasis N (j, d) i a = if (i, a) = (j, d) then 1 else 0 := fun j i d a ↦ by
    rw [configOrthonormalBasis_apply]; by_cases hij : i = j
    · subst hij; simp only [updateParticle_self, Prod.mk.injEq, true_and]
      change Pi.single (M := fun _ ↦ ℝ) d 1 a = _; simp [Pi.single_apply]
    · simp [hij]
  rw [show LinearMap.toMatrix b b (axisShear p q r c) = Matrix.transvection (p, r) (q, r) c by
    ext ⟨i, a⟩ ⟨j, d⟩
    rw [LinearMap.toMatrix_apply, Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, show b.repr (axisShear p q r c (b (j, d))) (i, a) =
        (axisShear p q r c (configOrthonormalBasis N (j, d))) i a by
      rw [show b.repr _ (i, a) = ⟪configOrthonormalBasis N (i, a), _⟫_ℝ by
        simpa [b] using (configOrthonormalBasis N).repr_apply_apply _ (i, a),
        configOrthonormalBasis_apply, PiLp.inner_apply,
        Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki]) (by simp), updateParticle_self,
        EuclideanSpace.inner_single_left]; simp]
    change (configOrthonormalBasis N (j, d) i a +
      if i = p ∧ a = r then c * configOrthonormalBasis N (j, d) q r else 0) = _
    simp only [heval]
    by_cases hpr : (i, a) = (p, r)
    · rcases Prod.mk.inj hpr with ⟨hi, ha⟩; rw [hi, ha]
      by_cases hqr : (j, d) = (q, r)
      · rcases Prod.mk.inj hqr with ⟨hj, hd⟩; rw [hj, hd]; simp [hpq]
      · simp [Ne.symm hqr]
    · simp [show ¬ (i = p ∧ a = r) from fun ⟨h1, h2⟩ ↦ hpr (Prod.ext h1 h2), Ne.symm hpr]]
  exact Matrix.det_transvection_of_ne (p, r) (q, r) (fun h ↦ hpq (congrArg Prod.fst h)) c
private def particleShear (p q : Fin N) (c : ℝ) : Config N →ₗ[ℝ] Config N :=
  (axisShear p q 0 c).comp ((axisShear p q 1 c).comp (axisShear p q 2 c))
private lemma particleShear_apply {p q : Fin N} (hpq : p ≠ q) (c : ℝ) (x : Config N) :
    particleShear p q c x = updateParticle x p (x p + c • x q) := by
  ext i a; simp only [particleShear, LinearMap.comp_apply, axisShear, LinearMap.coe_mk,
    AddHom.coe_mk]
  by_cases hip : i = p
  · subst hip; fin_cases a <;> simp [hpq.symm]
  · simp [hip]

/-- The pair-coordinate transformation `pairCoordEquiv hjk` has Jacobian determinant `1`. -/
theorem det_pairCoordEquiv (hjk : j ≠ k) :
    LinearMap.det (pairCoordEquiv hjk : Config N →ₗ[ℝ] Config N) = 1 := by
  rw [show (pairCoordEquiv hjk : Config N →ₗ[ℝ] Config N) =
      (particleShear k j (1 / 2)).comp (particleShear j k (-1)) by
    ext x i a; change (pairCoordEquiv hjk x) i a = _
    rw [LinearMap.comp_apply, particleShear_apply hjk, particleShear_apply hjk.symm]
    by_cases hij : i = j
    · subst hij; simp [hjk]; ring
    · by_cases hik : i = k <;> [ (subst hik; simp [hjk.symm]; ring); simp [hij, hik] ]]
  simp only [particleShear, LinearMap.det_comp, det_axisShear hjk.symm, det_axisShear hjk, mul_one]

/-- The pair-coordinate transformation `pairCoordEquiv hjk` preserves Lebesgue volume. -/
theorem measurePreserving_pairCoordEquiv (hjk : j ≠ k) :
    MeasurePreserving (pairCoordEquiv hjk) volume volume := by
  refine ⟨(pairCoordEquiv hjk).continuous.measurable, ?_⟩
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (μ := (volume : Measure (Config N)))
    (f := (pairCoordEquiv hjk : Config N →ₗ[ℝ] Config N)) (by rw [det_pairCoordEquiv hjk]; norm_num)
  rw [det_pairCoordEquiv hjk] at hmap; simpa using hmap

/-- The partial Laplacian $\Delta_{x_j} f(\mathbf{x})$ with respect to particle `j`. -/
def particleLaplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin N) (f : Config N → F) (x : Config N) : F :=
  Δ (fun u : EuclideanSpace ℝ (Fin 3) ↦ f (updateParticle x j u)) (x j)
theorem particleLaplacian_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (j : Fin N) (f : Config N → F) (x : Config N) : particleLaplacian j f x =
      Δ (fun u : EuclideanSpace ℝ (Fin 3) ↦ f (updateParticle x j u)) (x j) := by
  rw [particleLaplacian]
private def singleParticleCLM (j : Fin N) : EuclideanSpace ℝ (Fin 3) →L[ℝ] Config N :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ updateParticle 0 j u
      map_add' := fun _ _ ↦ by ext i a; by_cases h : i = j <;> simp [h]
      map_smul' := fun _ _ ↦ by ext i a; by_cases h : i = j <;> simp [h] }
private lemma particleLaplacian_eq_sum_iteratedFDeriv {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Config N → F} (hf : ContDiff ℝ 2 f)
    (j : Fin N) (x : Config N) : particleLaplacian j f x = ∑ a : Fin 3, iteratedFDeriv ℝ 2 f x
      ![configOrthonormalBasis N (j, a), configOrthonormalBasis N (j, a)] := by
  rw [particleLaplacian_def,
    laplacian_eq_iteratedFDeriv_orthonormalBasis _ (EuclideanSpace.basisFun (Fin 3) ℝ)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let g : Config N → F := fun w ↦ f (updateParticle x j 0 + w)
  have hg : ContDiff ℝ 2 g := hf.comp (contDiff_const.add contDiff_id)
  have hfun : (fun u : EuclideanSpace ℝ (Fin 3) ↦ f (updateParticle x j u)) =
      g ∘ singleParticleCLM j := funext fun u ↦ by
    dsimp only [g, Function.comp_apply]; congr 1
    ext i b; by_cases h : i = j <;> simp [singleParticleCLM, h]
  have hpt : updateParticle x j 0 + singleParticleCLM j (x j) = x := by
    ext i b; by_cases h : i = j <;> simp [singleParticleCLM, h]
  rw [hfun, (singleParticleCLM j).iteratedFDeriv_comp_right hg (x j) le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    show iteratedFDeriv ℝ 2 g (singleParticleCLM j (x j)) = iteratedFDeriv ℝ 2 f x by
      simpa [g, hpt] using iteratedFDeriv_comp_add_left (f := f) 2 (updateParticle x j 0)
        (singleParticleCLM j (x j))]
  congr 1; funext m; fin_cases m <;>
    simp [singleParticleCLM, configOrthonormalBasis_apply, EuclideanSpace.basisFun_apply]
theorem laplacian_eq_sum_particleLaplacian {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : Config N → F} (hf : ContDiff ℝ 2 f) (x : Config N) :
    Δ f x = ∑ j : Fin N, particleLaplacian j f x := by
  rw [congrFun (laplacian_eq_iteratedFDeriv_orthonormalBasis f (configOrthonormalBasis N)) x,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ (particleLaplacian_eq_sum_iteratedFDeriv hf j x).symm
private lemma iteratedFDeriv_two_comp_clEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (e : Config N ≃L[ℝ] Config N) (g : Config N → F) (x v : Config N) :
    iteratedFDeriv ℝ 2 (g ∘ e) x ![v, v] = fderiv ℝ (fderiv ℝ g) (e x) (e v) (e v) := by
  have h := e.iteratedFDerivWithin_comp_right g uniqueDiffOn_univ (x := x) (mem_univ _) 2
  rw [preimage_univ, iteratedFDerivWithin_univ, iteratedFDerivWithin_univ] at h
  rw [h, ContinuousMultilinearMap.compContinuousLinearMap_apply, iteratedFDeriv_two_apply]; simp

/-- Exact pair-Laplacian transformation:
$(\Delta_{x_j} + \Delta_{x_k})(g \circ \Phi_{j,k})(\mathbf{x})
= 2 (\Delta_r g)(\Phi_{j,k}(\mathbf{x})) + \frac{1}{2} (\Delta_y g)(\Phi_{j,k}(\mathbf{x}))$. -/
theorem particleLaplacian_add_comp_pairCoordEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (hjk : j ≠ k) {g : Config N → F} (hg : ContDiff ℝ 2 g) (x : Config N) :
    particleLaplacian j (g ∘ pairCoordEquiv hjk) x +
        particleLaplacian k (g ∘ pairCoordEquiv hjk) x =
      (2 : ℝ) • particleLaplacian j g (pairCoordEquiv hjk x) +
        (1 / 2 : ℝ) • particleLaplacian k g (pairCoordEquiv hjk x) := by
  set e := pairCoordEquiv hjk
  rw [particleLaplacian_eq_sum_iteratedFDeriv (hg.comp e.contDiff) j x,
    particleLaplacian_eq_sum_iteratedFDeriv (hg.comp e.contDiff) k x,
    particleLaplacian_eq_sum_iteratedFDeriv hg j (e x),
    particleLaplacian_eq_sum_iteratedFDeriv hg k (e x),
    Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  set u := configOrthonormalBasis N (j, a); set w := configOrthonormalBasis N (k, a)
  have heu : e u = u + (1 / 2 : ℝ) • w := by
    ext i b; by_cases hij : i = j
    · subst hij; simp [e, u, w, configOrthonormalBasis_apply, hjk, hjk.symm]
    · by_cases hik : i = k <;>
        [ (subst hik; simp [e, u, w, configOrthonormalBasis_apply, hjk.symm]);
          simp [e, u, w, configOrthonormalBasis_apply, hij, hik] ]
  have hew : e w = -u + (1 / 2 : ℝ) • w := by
    ext i b; by_cases hij : i = j
    · subst hij; simp [e, u, w, configOrthonormalBasis_apply, hjk]
    · by_cases hik : i = k <;>
        [ (subst hik; simp [e, u, w, configOrthonormalBasis_apply, hjk, hjk.symm]);
          simp [e, u, w, configOrthonormalBasis_apply, hij, hik] ]
  rw [iteratedFDeriv_two_comp_clEquiv e g x u, iteratedFDeriv_two_comp_clEquiv e g x w,
    heu, hew, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, map_add,
    map_neg, map_smul, add_apply, neg_apply, smul_apply, smul_add, smul_neg, smul_smul]; module
theorem particleLaplacian_comp_pairCoordEquiv_of_ne {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {i : Fin N} (hjk : j ≠ k) (hij : i ≠ j) (hik : i ≠ k)
    {g : Config N → F} (hg : ContDiff ℝ 2 g) (x : Config N) :
    particleLaplacian i (g ∘ pairCoordEquiv hjk) x =
      particleLaplacian i g (pairCoordEquiv hjk x) := by
  set e := pairCoordEquiv hjk
  rw [particleLaplacian_eq_sum_iteratedFDeriv (hg.comp e.contDiff) i x,
    particleLaplacian_eq_sum_iteratedFDeriv hg i (e x)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hei : e (configOrthonormalBasis N (i, a)) = configOrthonormalBasis N (i, a) := by
    ext m b; by_cases hmj : m = j
    · subst hmj; simp [e, configOrthonormalBasis_apply, hij.symm, hik.symm]
    · by_cases hmk : m = k <;>
        [ (subst hmk; simp [e, configOrthonormalBasis_apply, hij.symm, hik.symm]);
          simp [e, configOrthonormalBasis_apply, hmj, hmk] ]
  rw [iteratedFDeriv_two_comp_clEquiv e g x, hei, iteratedFDeriv_two_apply]; simp
theorem laplacian_comp_pairCoordEquiv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (hjk : j ≠ k) {g : Config N → F} (hg : ContDiff ℝ 2 g) (x : Config N) :
    Δ (g ∘ pairCoordEquiv hjk) x =
      (2 : ℝ) • particleLaplacian j g (pairCoordEquiv hjk x) +
        (1 / 2 : ℝ) • particleLaplacian k g (pairCoordEquiv hjk x) +
        ∑ i ∈ (Finset.univ.erase j).erase k, particleLaplacian i g (pairCoordEquiv hjk x) := by
  rw [laplacian_eq_sum_particleLaplacian (hg.comp (pairCoordEquiv hjk).contDiff) x,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩), ← add_assoc,
    particleLaplacian_add_comp_pairCoordEquiv hjk hg x]
  congr 1
  exact Finset.sum_congr rfl fun i hi ↦ particleLaplacian_comp_pairCoordEquiv_of_ne hjk
    (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1 (Finset.mem_erase.mp hi).1 hg x
end PairCoord

/-! ### Three-Dimensional Hardy Inequality and Local $L^2$ Integrability -/

theorem locallyIntegrable_inv_norm_sq_sub (a : EuclideanSpace ℝ (Fin 3)) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) / ‖x - a‖ ^ 2) volume :=
  (TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin 3)) (mu := volume)
    (s := -2) (by norm_num) a).congr (ae_of_all _ fun _ ↦ by
    dsimp only; rw [norm_sub_rev, Real.rpow_neg (norm_nonneg _), Real.rpow_two, one_div])
theorem locallyIntegrable_inv_norm_sub (a : EuclideanSpace ℝ (Fin 3)) :
    LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ) / ‖x - a‖) volume :=
  (TauCeti.locallyIntegrable_norm_sub_rpow (E := EuclideanSpace ℝ (Fin 3)) (mu := volume)
    (s := -1) (by norm_num) a).congr (ae_of_all _ fun _ ↦ by
    dsimp only; rw [norm_sub_rev, Real.rpow_neg_one, one_div])

private lemma hardy_div_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : EuclideanSpace ℝ (Fin 3) → E} (hu : ContDiff ℝ 1 u) {ε : ℝ} (hε : 0 < ε)
    (x : EuclideanSpace ℝ (Fin 3)) :
    let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ (‖y‖ ^ 2 + ε ^ 2)⁻¹
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    ∑ i : Fin 3, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * w y * ‖u y‖ ^ 2) x (b i) =
      (‖x‖ ^ 2 + 3 * ε ^ 2) * (w x) ^ 2 * ‖u x‖ ^ 2 + 2 * w x * ⟪u x, fderiv ℝ u x x⟫_ℝ := by
  intro w b
  have hpos : 0 < ‖x‖ ^ 2 + ε ^ 2 := by positivity
  have hw_mul : w x * (‖x‖ ^ 2 + ε ^ 2) = 1 := inv_mul_cancel₀ hpos.ne'
  have hdu : HasFDerivAt u (fderiv ℝ u x) x := (hu.differentiable one_ne_zero x).hasFDerivAt
  have hdu2 : HasFDerivAt (fun y ↦ ‖u y‖ ^ 2)
      ((2 : ℝ) • ((innerSL ℝ (u x)).comp (fderiv ℝ u x))) x :=
    ((hdu.inner ℝ hdu).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (real_inner_self_eq_norm_sq (u y)).symm)).congr_fderiv
      (by ext v; simp [real_inner_comm]; ring)
  have hdw : HasFDerivAt w ((-(w x) ^ 2) • ((2 : ℝ) • innerSL ℝ x)) x :=
    ((hasDerivAt_inv hpos.ne').comp_hasFDerivAt x
      ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2))).congr_fderiv
      (by ext v; simp [w, smul_smul]; ring)
  have hgi : ∀ i : Fin 3, fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * w y * ‖u y‖ ^ 2) x
      (b i) = (w x - 2 * (x i) ^ 2 * (w x) ^ 2) * ‖u x‖ ^ 2 +
        2 * x i * w x * ⟪u x, fderiv ℝ u x (b i)⟫_ℝ := fun i ↦ by
    let pi : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i
    rw [show fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ y i * w y * ‖u y‖ ^ 2) x = _ from
      ((pi.hasFDerivAt.mul hdw).mul hdu2).fderiv]
    have hpi : pi (b i) = 1 := by simp [pi, b, EuclideanSpace.basisFun_apply]
    have hxi : ⟪x, b i⟫_ℝ = x i := by rw [real_inner_comm, ← b.repr_apply_apply]; rfl
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      Pi.mul_apply, smul_eq_mul, hpi, hxi, pi, PiLp.proj_apply]; ring
  rw [Finset.sum_congr rfl fun i _ ↦ hgi i, Finset.sum_add_distrib, ← Finset.sum_mul,
    show ∑ i : Fin 3, (w x - 2 * (x i) ^ 2 * (w x) ^ 2) = (‖x‖ ^ 2 + 3 * ε ^ 2) * (w x) ^ 2 by
      have hnormsq : ∑ i : Fin 3, (x i) ^ 2 = ‖x‖ ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using (EuclideanSpace.norm_sq_eq x).symm
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_ofNat]
      simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hnormsq]; nlinarith [hw_mul],
    show ∑ i : Fin 3, 2 * x i * w x * ⟪u x, fderiv ℝ u x (b i)⟫_ℝ =
        2 * w x * ⟪u x, fderiv ℝ u x x⟫_ℝ by
      have hf : fderiv ℝ u x x = ∑ i : Fin 3, x i • fderiv ℝ u x (b i) := by
        conv_lhs => arg 2; rw [← (by simpa [b, EuclideanSpace.basisFun_apply,
          EuclideanSpace.inner_single_left] using b.sum_repr' x : ∑ i : Fin 3, x i • b i = x)]
        rw [map_sum]; exact Finset.sum_congr rfl fun _ _ ↦ map_smul _ _ _
      rw [hf, inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring]
private lemma hardy_ineq_three_reg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : EuclideanSpace ℝ (Fin 3) → E} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u)
    {ε : ℝ} (hε : 0 < ε) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) ≤
      4 * ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ u x‖ ^ 2 := by
  let w : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ (‖x‖ ^ 2 + ε ^ 2)⁻¹
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have hpos : ∀ x : EuclideanSpace ℝ (Fin 3), 0 < ‖x‖ ^ 2 + ε ^ 2 := fun _ ↦ by positivity
  have hw_cd : ContDiff ℝ 1 w := by
    rw [show w = fun x : EuclideanSpace ℝ (Fin 3) ↦ (⟪x, x⟫_ℝ + ε ^ 2)⁻¹ from
      funext fun _ ↦ by simp [w]]
    exact ((contDiff_id.inner ℝ contDiff_id).add contDiff_const).inv fun x ↦ by
      rw [real_inner_self_eq_norm_sq]; exact (hpos x).ne'
  let g : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun i x ↦ x i * w x * ‖u x‖ ^ 2
  have hg_cd : ∀ i, ContDiff ℝ 1 (g i) := fun i ↦
    (((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) i).contDiff).mul hw_cd).mul
      (by simpa only [real_inner_self_eq_norm_sq] using hu.inner ℝ hu)
  have hcu2 : HasCompactSupport (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ 2) :=
    hc.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp)
  have hg_int : ∀ i, Integrable (fun x ↦ fderiv ℝ (g i) x (b i)) volume := fun i ↦
    TauCeti.integrable_fderiv_apply_of_hasCompactSupport (hg_cd i) hcu2.mul_left (b i)
  have hpt : ∀ x : EuclideanSpace ℝ (Fin 3),
      (1 / 2 : ℝ) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * ‖fderiv ℝ u x‖ ^ 2 ≤
        ∑ i : Fin 3, fderiv ℝ (g i) x (b i) := fun x ↦ by
    rw [hardy_div_identity hu hε x, show ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) = w x * ‖u x‖ ^ 2 from
      div_eq_inv_mul _ _]
    have hw0 : 0 ≤ w x := inv_nonneg.mpr (hpos x).le
    have hw_mul : w x * (‖x‖ ^ 2 + ε ^ 2) = 1 := inv_mul_cancel₀ (hpos x).ne'
    have hdiv_ge : w x ≤ (‖x‖ ^ 2 + 3 * ε ^ 2) * (w x) ^ 2 := by
      nlinarith [hw_mul, sq_nonneg ε, sq_nonneg (w x)]
    have hcs : -⟪u x, fderiv ℝ u x x⟫_ℝ ≤ ‖u x‖ * ‖fderiv ℝ u x‖ * ‖x‖ :=
      ((neg_le_abs _).trans (abs_real_inner_le_norm _ _)).trans (by
        simpa [mul_assoc] using
          mul_le_mul_of_nonneg_left ((fderiv ℝ u x).le_opNorm x) (norm_nonneg (u x)))
    have h1 : 0 ≤ w x * (‖u x‖ - 2 * ‖fderiv ℝ u x‖ * ‖x‖) ^ 2 := mul_nonneg hw0 (sq_nonneg _)
    have h2 : w x * ‖x‖ ^ 2 * ‖fderiv ℝ u x‖ ^ 2 ≤ ‖fderiv ℝ u x‖ ^ 2 :=
      mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [hw_mul, sq_nonneg ε])
    nlinarith [mul_le_mul_of_nonneg_right hdiv_ge (sq_nonneg ‖u x‖),
      mul_le_mul_of_nonneg_left hcs (by positivity : (0 : ℝ) ≤ 2 * w x)]
  have hint_lhs : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦
      (1 / 2 : ℝ) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2))) volume :=
    (continuous_const.mul ((hu.continuous.norm.pow 2).div
      ((continuous_norm.pow 2).add continuous_const) fun x ↦ (hpos x).ne'))
      |>.integrable_of_hasCompactSupport (hcu2.mono fun _ hx h0 ↦ hx (by simp [h0]))
  have hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * ‖fderiv ℝ u x‖ ^ 2) volume :=
    Continuous.integrable_of_hasCompactSupport
      (f := fun x : EuclideanSpace ℝ (Fin 3) ↦ 2 * ‖fderiv ℝ u x‖ ^ 2)
      (continuous_const.mul ((hu.continuous_fderiv one_ne_zero).norm.pow 2))
      ((hc.fderiv ℝ).comp_left (g := fun L ↦ 2 * ‖L‖ ^ 2) (by simp))
  have hmono := integral_mono (hint_lhs.sub hint_rhs)
    (integrable_finsetSum _ fun _ _ ↦ hg_int _) hpt
  change (∫ x, ((1 / 2 : ℝ) * (‖u x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2)) - 2 * ‖fderiv ℝ u x‖ ^ 2)) ≤ _
    at hmono
  rw [integral_sub hint_lhs hint_rhs, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun i _ ↦ hg_int i, Finset.sum_eq_zero fun i _ ↦
      TauCeti.integral_fderiv_apply_eq_zero_of_hasCompactSupport (hg_cd i) hcu2.mul_left (b i)]
    at hmono
  linarith

/-- **Sharp three-dimensional Hardy inequality:**
$\int \|u(x)\|^2 / \|x\|^2 \,dx \le 4 \int \|Du(x)\|^2 \,dx$ for `u ∈ C_c¹(ℝ³, E)`. -/
theorem hardy_ineq_three {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : EuclideanSpace ℝ (Fin 3) → E} (hu : ContDiff ℝ 1 u) (hc : HasCompactSupport u) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ^ 2 / ‖x‖ ^ 2 ≤
      4 * ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ u x‖ ^ 2 := by
  let F : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun n x ↦ ‖u x‖ ^ 2 / (‖x‖ ^ 2 + ((n : ℝ) + 1)⁻¹ ^ 2)
  let bound : EuclideanSpace ℝ (Fin 3) → ℝ := fun x ↦ ‖u x‖ ^ 2 / ‖x‖ ^ 2
  have hcont2 : Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖u x‖ ^ 2) :=
    hu.continuous.norm.pow 2
  have hbound_int : Integrable bound volume :=
    ((locallyIntegrable_inv_norm_sq_sub (0 : EuclideanSpace ℝ (Fin 3)))
      |>.integrable_smul_left_of_hasCompactSupport hcont2
        (hc.comp_left (g := fun v : E ↦ ‖v‖ ^ 2) (by simp))).congr
      (ae_of_all _ fun _ ↦ by simp [bound, sub_zero, div_eq_mul_inv])
  have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hε_pos : ∀ n : ℕ, (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := fun _ ↦ by positivity
  refine le_of_tendsto (tendsto_integral_of_dominated_convergence (F := F) bound
      (fun n ↦ (((hu.continuous.norm.pow 2).div ((continuous_norm.pow 2).add continuous_const)
        fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne'))
        |>.aestronglyMeasurable)
      hbound_int (fun n ↦ ?_) ?_)
    (Eventually.of_forall fun n ↦ hardy_ineq_three_reg hu hc (hε_pos n))
  · filter_upwards [hne0] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hx))
      (le_add_of_nonneg_right (sq_nonneg _))
  · filter_upwards [hne0] with x hx
    have hε : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 (0 : ℝ)) := by
      simpa [zero_pow two_ne_zero] using (tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
    exact tendsto_const_nhds.div (by simpa using tendsto_const_nhds.add hε)
      (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne'

/-- **Translated three-dimensional Hardy inequality** for any pole `a ∈ ℝ³`. -/
theorem hardy_ineq_three_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a : EuclideanSpace ℝ (Fin 3)) {u : EuclideanSpace ℝ (Fin 3) → E} (hu : ContDiff ℝ 1 u)
    (hc : HasCompactSupport u) :
    ∫ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ^ 2 / ‖x - a‖ ^ 2 ≤
      4 * ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ u x‖ ^ 2 := by
  let v : EuclideanSpace ℝ (Fin 3) → E := fun y ↦ u (y + a)
  have hhardy := hardy_ineq_three (u := v) (hu.comp (contDiff_id.add contDiff_const))
    (hc.comp_homeomorph (Homeomorph.addRight a))
  rw [show (∫ y : EuclideanSpace ℝ (Fin 3), ‖v y‖ ^ 2 / ‖y‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖u x‖ ^ 2 / ‖x - a‖ ^ 2 by
      simpa [v] using integral_add_right_eq_self
        (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (fun x ↦ ‖u x‖ ^ 2 / ‖x - a‖ ^ 2) a,
    show (∫ y : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ v y‖ ^ 2) =
      ∫ x : EuclideanSpace ℝ (Fin 3), ‖fderiv ℝ u x‖ ^ 2 by
      simp_rw [show ∀ y, fderiv ℝ v y = fderiv ℝ u (y + a) from fun _ ↦ fderiv_comp_add_right a]
      exact integral_add_right_eq_self (fun x ↦ ‖fderiv ℝ u x‖ ^ 2) a] at hhardy
  exact hhardy

private lemma locallyIntegrable_comp_particle {N : ℕ} (j : Fin N)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun x : Config N ↦ f (x j)) volume := by
  let Rest := PiLp 2 fun _ : {i : Fin N // i ≠ j} ↦ EuclideanSpace ℝ (Fin 3)
  let e : Config N ≃ₜ EuclideanSpace ℝ (Fin 3) × Rest :=
    (splitParticleEquiv j).toHomeomorph.trans
      (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin 3)) Rest).toHomeomorph
  have hmp : MeasurePreserving e volume volume :=
    (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin 3)) Rest).comp
      (measurePreserving_splitParticleEquiv j)
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hprod : IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × Rest ↦ f p.1 * (1 : ℝ))
      ((Prod.fst '' (e '' K)) ×ˢ (Prod.snd '' (e '' K))) volume := by
    change IntegrableOn _ _ (volume.prod volume); rw [IntegrableOn, ← Measure.prod_restrict]
    exact (hf.integrableOn_isCompact ((hK.image e.continuous).image continuous_fst)).mul_prod
      (integrableOn_const ((hK.image e.continuous).image continuous_snd).measure_lt_top.ne)
  have hpre := (hmp.integrableOn_comp_preimage e.toMeasurableEquiv.measurableEmbedding).mpr
    (by simpa only [mul_one] using hprod.mono_set fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩)
  rw [e.preimage_image] at hpre; exact hpre.congr_fun (fun _ _ ↦ rfl) hK.measurableSet
theorem locallyIntegrable_inv_norm_particle_sub_sq {N : ℕ} (j : Fin N)
    (a : EuclideanSpace ℝ (Fin 3)) :
    LocallyIntegrable (fun x : Config N ↦ (1 : ℝ) / ‖x j - a‖ ^ 2) volume :=
  locallyIntegrable_comp_particle j (locallyIntegrable_inv_norm_sq_sub a)
theorem locallyIntegrable_inv_norm_pair_sub_sq {N : ℕ} {j k : Fin N} (hjk : j ≠ k) :
    LocallyIntegrable (fun x : Config N ↦ (1 : ℝ) / ‖x j - x k‖ ^ 2) volume := by
  let he := (pairCoordEquiv hjk).toHomeomorph
  have hmp : MeasurePreserving he volume volume := measurePreserving_pairCoordEquiv hjk
  refine locallyIntegrable_iff.mpr fun K hK ↦ ?_
  have hpull := (hmp.integrableOn_comp_preimage he.toMeasurableEquiv.measurableEmbedding).mpr
    ((locallyIntegrable_inv_norm_particle_sub_sq (N := N) j 0).integrableOn_isCompact
      (hK.image he.continuous))
  rw [he.preimage_image] at hpull; exact hpull.congr_fun (fun _ _ ↦ by simp [he]) hK.measurableSet

/-- On every compact set `K ⊆ Config N`, the Coulomb potential lies in $L^2(K)$. -/
theorem memLp_coulombPotential_isCompact {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) {K : Set (Config N)} (hK : IsCompact K) :
    MemLp (coulombPotential R Z) 2 (volume.restrict K) := by
  have hinv : ∀ {g : Config N → EuclideanSpace ℝ (Fin 3)}, Measurable g →
      LocallyIntegrable (fun x ↦ (1 : ℝ) / ‖g x‖ ^ 2) volume →
      MemLp (fun x ↦ (1 : ℝ) / ‖g x‖) 2 (volume.restrict K) := fun {g} hg hloc ↦ by
    rw [memLp_two_iff_integrable_sq ((by fun_prop : Measurable fun x ↦ (1 : ℝ) / ‖g x‖)
      |>.aestronglyMeasurable)]
    exact (hloc.integrableOn_isCompact hK).congr (ae_of_all _ fun _ ↦ by simp)
  have h1 : MemLp (fun x : Config N ↦ -∑ l : Fin M, ∑ j : Fin N, Z l / ‖x j - R l‖) 2
      (volume.restrict K) :=
    ((memLp_finsetSum' Finset.univ fun l _ ↦ memLp_finsetSum' Finset.univ fun j _ ↦ by
      simpa only [mul_one_div] using (hinv (by fun_prop)
        (locallyIntegrable_inv_norm_particle_sub_sq j (R l))).const_mul (Z l)).neg).ae_eq
      (ae_of_all _ fun _ ↦ by simp)
  have h2 : MemLp (fun x : Config N ↦
      ∑ j : Fin N, ∑ k : Fin N, if j < k then (1 : ℝ) / ‖x j - x k‖ else 0) 2
      (volume.restrict K) :=
    (memLp_finsetSum' Finset.univ fun j _ ↦ memLp_finsetSum' Finset.univ fun k _ ↦
      (by split_ifs with hjk
          · exact hinv (by fun_prop) (locallyIntegrable_inv_norm_pair_sub_sq (ne_of_lt hjk))
          · exact MemLp.zero : MemLp (fun x : Config N ↦
              if j < k then (1 : ℝ) / ‖x j - x k‖ else 0) 2 (volume.restrict K))).ae_eq
      (ae_of_all _ fun _ ↦ by simp)
  exact h1.add h2
theorem locallyIntegrable_coulombPotential_sq {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) :
    LocallyIntegrable (fun x : Config N ↦ (coulombPotential R Z x) ^ 2) volume :=
  locallyIntegrable_iff.mpr fun _ hK ↦ (memLp_coulombPotential_isCompact R Z hK).integrable_sq
theorem locallyIntegrable_coulombPotential (N : ℕ) {M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) : LocallyIntegrable (coulombPotential (N := N) R Z) volume :=
  locallyIntegrable_iff.mpr fun K hK ↦ by
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact (memLp_coulombPotential_isCompact (N := N) R Z hK).integrable one_le_two

/-- For $\psi \in L^2(\mathrm{Config}\,N)$ and continuous compactly supported $\varphi$,
$V \psi \varphi$ is integrable. -/
theorem integrable_coulombPotential_mul_of_memLp {N M : ℕ} (R : Fin M → EuclideanSpace ℝ (Fin 3))
    (Z : Fin M → ℝ) {ψ φ : Config N → ℂ} (hψ : MemLp ψ 2 volume) (hφ : Continuous φ)
    (hφc : HasCompactSupport φ) :
    Integrable (fun x : Config N ↦ (coulombPotential R Z x : ℂ) * ψ x * φ x) volume := by
  have hVψ : IntegrableOn (fun x : Config N ↦ (coulombPotential R Z x : ℂ) * ψ x)
      (tsupport φ) volume :=
    (Complex.ofRealCLM.comp_memLp' (memLp_coulombPotential_isCompact R Z hφc)).integrable_mul
      (hψ.restrict (tsupport φ))
  obtain ⟨C, hC⟩ := hφc.exists_bound_of_continuousOn hφ.continuousOn
  have hmul : IntegrableOn (fun x : Config N ↦ (coulombPotential R Z x : ℂ) * ψ x * φ x)
      (tsupport φ) volume :=
    (hVψ.norm.mul_const C).mono' (hVψ.aestronglyMeasurable.mul hφ.aestronglyMeasurable) <| by
      filter_upwards [ae_restrict_mem (isClosed_tsupport φ).measurableSet] with x hx
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hC x hx) (norm_nonneg _)
  refine (hmul.integrable_indicator (isClosed_tsupport φ).measurableSet).congr
    (ae_of_all _ fun x ↦ ?_)
  by_cases hx : x ∈ tsupport φ
  · simp [Set.indicator_of_mem hx]
  · simp [Set.indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hx]

/-! ### Weak Coulomb Eigenfunctions and Exponential Decay -/

section WeakEigenfunction
variable {N M : ℕ} {R : Fin M → EuclideanSpace ℝ (Fin 3)} {Z : Fin M → ℝ} {E : ℝ}

/-- A square-integrable function `ψ : Config N → ℂ` is a **weak Coulomb eigenfunction** with
nuclear positions `R`, charges `Z`, and energy `E : ℝ` if `ψ ∈ L²(Config N)` and
$(-\Delta + V)\psi = E\psi$ in the sense of distributions against $C_c^\infty$ test functions. -/
def IsWeakCoulombEigenfunction (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (E : ℝ)
    (ψ : Config N → ℂ) : Prop := MemLp ψ 2 volume ∧
  ∀ φ : Config N → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    (∫ x, ψ x * (-Δ φ x)) + ∫ x, (coulombPotential R Z x : ℂ) * ψ x * φ x =
      (E : ℂ) * ∫ x, ψ x * φ x
theorem isWeakCoulombEigenfunction_iff (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (E : ℝ) (ψ : Config N → ℂ) : IsWeakCoulombEigenfunction R Z E ψ ↔ MemLp ψ 2 volume ∧
      ∀ φ : Config N → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, ψ x * (-Δ φ x)) + ∫ x, (coulombPotential R Z x : ℂ) * ψ x * φ x =
          (E : ℂ) * ∫ x, ψ x * φ x := Iff.rfl
private lemma integrable_mul_of_memLp_hasCompactSupport {ψ φ : Config N → ℂ}
    (hψ : MemLp ψ 2 volume) (hφ : Continuous φ) (hφc : HasCompactSupport φ) :
    Integrable (fun x : Config N ↦ ψ x * φ x) volume :=
  hψ.integrable_mul (hφ.memLp_of_hasCompactSupport (p := 2) hφc)

/-- Equivalence with testing against real-valued $C_c^\infty$ test functions. -/
theorem isWeakCoulombEigenfunction_iff_real (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (E : ℝ) (ψ : Config N → ℂ) : IsWeakCoulombEigenfunction R Z E ψ ↔ MemLp ψ 2 volume ∧
      ∀ φ : Config N → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (∫ x, ψ x * (-(Δ φ x : ℂ))) + ∫ x, (coulombPotential R Z x : ℂ) * ψ x * (φ x : ℂ) =
          (E : ℂ) * ∫ x, ψ x * (φ x : ℂ) := by
  refine ⟨fun ⟨hψ, hEq⟩ ↦ ⟨hψ, fun φ hφ hφc ↦ ?_⟩, fun ⟨hψ, hEq⟩ ↦ ⟨hψ, fun φ hφ hφc ↦ ?_⟩⟩
  · have hcomp : Δ (fun x ↦ (φ x : ℂ)) = fun x ↦ (Δ φ x : ℂ) := funext fun x ↦ by
      change Δ (Complex.ofRealCLM ∘ φ) x = _
      simpa using (hφ.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := Complex.ofRealCLM)
    simpa [hcomp] using hEq (fun x ↦ (φ x : ℂ)) (Complex.ofRealCLM.contDiff.comp hφ)
      (hφc.comp_left Complex.ofReal_zero)
  · let u : Config N → ℝ := fun x ↦ (φ x).re; let v : Config N → ℝ := fun x ↦ (φ x).im
    have hu : ContDiff ℝ ∞ u := Complex.reCLM.contDiff.comp hφ
    have hv : ContDiff ℝ ∞ v := Complex.imCLM.contDiff.comp hφ
    have huc : HasCompactSupport u := hφc.comp_left Complex.zero_re
    have hvc : HasCompactSupport v := hφc.comp_left Complex.zero_im
    have huC : Continuous (fun x ↦ (u x : ℂ)) := Complex.ofRealCLM.continuous.comp hu.continuous
    have hvC : Continuous (fun x ↦ (v x : ℂ)) := Complex.ofRealCLM.continuous.comp hv.continuous
    have hucC : HasCompactSupport (fun x ↦ (u x : ℂ)) := huc.comp_left Complex.ofReal_zero
    have hvcC : HasCompactSupport (fun x ↦ (v x : ℂ)) := hvc.comp_left Complex.ofReal_zero
    have hφ_eq : φ = fun x ↦ (u x : ℂ) + Complex.I * (v x : ℂ) :=
      funext fun x ↦ by rw [← Complex.re_add_im (φ x)]; ring
    have hΔφ : ∀ x, Δ φ x = (Δ u x : ℂ) + Complex.I * (Δ v x : ℂ) := fun x ↦ by
      let LI : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.mul ℝ ℂ Complex.I).comp Complex.ofRealCLM
      rw [hφ_eq]; change Δ ((Complex.ofRealCLM ∘ u) + (LI ∘ v)) x = _
      rw [((Complex.ofRealCLM.contDiff.comp hu).contDiffAt (x := x)
            |>.of_le (by simp)).laplacian_add
          ((LI.contDiff.comp hv).contDiffAt (x := x) |>.of_le (by simp)),
        (hu.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := Complex.ofRealCLM),
        (hv.contDiffAt.of_le (by simp)).laplacian_CLM_comp_left (l := LI)]; rfl
    have hI_split : ∀ (f g₁ g₂ : Config N → ℂ),
        Integrable g₁ volume → Integrable g₂ volume → (∀ x, f x = g₁ x + Complex.I * g₂ x) →
        ∫ x, f x = (∫ x, g₁ x) + Complex.I * ∫ x, g₂ x := fun f g₁ g₂ h1 h2 heq ↦ by
      rw [show f = fun x ↦ g₁ x + Complex.I * g₂ x from funext heq,
        integral_add h1 (h2.const_mul Complex.I), integral_const_mul]
    rw [hI_split (fun x ↦ ψ x * (-Δ φ x)) (fun x ↦ ψ x * (-(Δ u x : ℂ)))
        (fun x ↦ ψ x * (-(Δ v x : ℂ)))
        (integrable_mul_of_memLp_hasCompactSupport hψ
          (Complex.ofRealCLM.continuous.comp (hu.of_le (by simp)).continuous_laplacian).neg
          (huc.laplacian.comp_left Complex.ofReal_zero).neg)
        (integrable_mul_of_memLp_hasCompactSupport hψ
          (Complex.ofRealCLM.continuous.comp (hv.of_le (by simp)).continuous_laplacian).neg
          (hvc.laplacian.comp_left Complex.ofReal_zero).neg) (fun x ↦ by rw [hΔφ x]; ring),
      hI_split (fun x ↦ (coulombPotential R Z x : ℂ) * ψ x * φ x)
        (fun x ↦ (coulombPotential R Z x : ℂ) * ψ x * (u x : ℂ))
        (fun x ↦ (coulombPotential R Z x : ℂ) * ψ x * (v x : ℂ))
        (integrable_coulombPotential_mul_of_memLp R Z hψ huC hucC)
        (integrable_coulombPotential_mul_of_memLp R Z hψ hvC hvcC)
        (fun x ↦ by rw [congrFun hφ_eq x]; ring),
      hI_split (fun x ↦ ψ x * φ x) (fun x ↦ ψ x * (u x : ℂ)) (fun x ↦ ψ x * (v x : ℂ))
        (integrable_mul_of_memLp_hasCompactSupport hψ huC hucC)
        (integrable_mul_of_memLp_hasCompactSupport hψ hvC hvcC)
        (fun x ↦ by rw [congrFun hφ_eq x]; ring)]
    linear_combination hEq u hu huc + Complex.I * hEq v hv hvc

theorem IsWeakCoulombEigenfunction.memLp {ψ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ) : MemLp ψ 2 volume := h.1
theorem IsWeakCoulombEigenfunction.zero (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ)
    (E : ℝ) : IsWeakCoulombEigenfunction R Z E (0 : Config N → ℂ) :=
  ⟨MemLp.zero, fun _ _ _ ↦ by simp⟩
theorem IsWeakCoulombEigenfunction.congr_ae {ψ₁ ψ₂ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ₁) (hae : ψ₁ =ᵐ[volume] ψ₂) :
    IsWeakCoulombEigenfunction R Z E ψ₂ :=
  ⟨h.1.ae_eq hae, fun φ hφ hφc ↦ by
    have hcongr : ∀ (a b : Config N → ℂ), (∫ x, a x * ψ₂ x * b x) = ∫ x, a x * ψ₁ x * b x :=
      fun _ _ ↦ integral_congr_ae (hae.symm.mono fun _ hx ↦ by dsimp only; rw [hx])
    have h1 := hcongr (fun _ ↦ 1) (fun x ↦ -Δ φ x); have h3 := hcongr (fun _ ↦ 1) φ
    simp only [one_mul] at h1 h3; rw [h1, hcongr _ φ, h3]; exact h.2 φ hφ hφc⟩
theorem IsWeakCoulombEigenfunction.add {ψ₁ ψ₂ : Config N → ℂ}
    (h₁ : IsWeakCoulombEigenfunction R Z E ψ₁) (h₂ : IsWeakCoulombEigenfunction R Z E ψ₂) :
    IsWeakCoulombEigenfunction R Z E (ψ₁ + ψ₂) := by
  refine ⟨h₁.1.add h₂.1, fun φ hφ hφc ↦ ?_⟩
  have hΔc : Continuous (fun x ↦ -Δ φ x) := (hφ.of_le (by simp)).continuous_laplacian.neg
  have hΔs : HasCompactSupport (fun x ↦ -Δ φ x) := hφc.laplacian.neg
  simp only [Pi.add_apply, add_mul, mul_add]
  rw [integral_add (integrable_mul_of_memLp_hasCompactSupport h₁.1 hΔc hΔs)
      (integrable_mul_of_memLp_hasCompactSupport h₂.1 hΔc hΔs),
    integral_add (integrable_coulombPotential_mul_of_memLp R Z h₁.1 hφ.continuous hφc)
      (integrable_coulombPotential_mul_of_memLp R Z h₂.1 hφ.continuous hφc),
    integral_add (integrable_mul_of_memLp_hasCompactSupport h₁.1 hφ.continuous hφc)
      (integrable_mul_of_memLp_hasCompactSupport h₂.1 hφ.continuous hφc)]
  linear_combination h₁.2 φ hφ hφc + h₂.2 φ hφ hφc
theorem IsWeakCoulombEigenfunction.smul {ψ : Config N → ℂ} (c : ℂ)
    (h : IsWeakCoulombEigenfunction R Z E ψ) :
    IsWeakCoulombEigenfunction R Z E (fun x ↦ c * ψ x) := by
  refine ⟨h.1.const_mul c, fun φ hφ hφc ↦ ?_⟩
  have h2 : (∫ x, (coulombPotential R Z x : ℂ) * (c * (ψ x * φ x))) =
      c * ∫ x, (coulombPotential R Z x : ℂ) * ψ x * φ x := by
    rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  simp_rw [mul_assoc, integral_const_mul]; rw [h2]; linear_combination c * h.2 φ hφ hφc

/-- Particle permutations preserve weak Coulomb eigenfunctions. -/
theorem IsWeakCoulombEigenfunction.permConfig {ψ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ) (σ : Equiv.Perm (Fin N)) :
    IsWeakCoulombEigenfunction R Z E (ψ ∘ CoulombEigenfunction.permConfig σ) := by
  set p := CoulombEigenfunction.permConfig σ; have hmp := measurePreserving_permConfig σ
  refine ⟨h.1.comp_measurePreserving hmp, fun φ hφ hφc ↦ ?_⟩
  let φ' : Config N → ℂ := φ ∘ p.symm
  have hΔ : ∀ x, Δ φ' (p x) = Δ φ x := fun x ↦ by
    simpa [φ'] using congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right p.symm φ) (p x)
  have hchg : ∀ (f g : Config N → ℂ), (∀ x, f x = g (p x)) → (∫ x, f x) = ∫ y, g y :=
    fun f g hfg ↦ by
      rw [← hmp.integral_comp' (f := p.toMeasurableEquiv) (g := g)]
      exact integral_congr_ae (ae_of_all _ hfg)
  simp only [Function.comp_apply]
  rw [hchg (fun x ↦ ψ (p x) * (-Δ φ x)) (fun y ↦ ψ y * (-Δ φ' y)) (fun x ↦ by simp [hΔ x]),
    hchg (fun x ↦ (coulombPotential R Z x : ℂ) * ψ (p x) * φ x)
      (fun y ↦ (coulombPotential R Z y : ℂ) * ψ y * φ' y) (fun x ↦ by simp [φ', p]),
    hchg (fun x ↦ ψ (p x) * φ x) (fun y ↦ ψ y * φ' y) (fun x ↦ by simp [φ'])]
  exact h.2 φ' (hφ.comp p.symm.contDiff) (hφc.comp_homeomorph p.symm.toHomeomorph)

/-- On any open subset `U ⊆ regularSet N R` where `ψ` is `C²`, a weak Coulomb eigenfunction
satisfies the classical PDE $-\Delta \psi + V \psi = E \psi$ pointwise on `U`. -/
theorem IsWeakCoulombEigenfunction.eqOn_classical {ψ : Config N → ℂ}
    (h : IsWeakCoulombEigenfunction R Z E ψ) {U : Set (Config N)} (hU : IsOpen U)
    (hUreg : U ⊆ regularSet N R) (hψ : ContDiffOn ℝ 2 ψ U) :
    ∀ x ∈ U, -Δ ψ x + (coulombPotential R Z x : ℂ) * ψ x = (E : ℂ) * ψ x := by
  let Ω : TopologicalSpace.Opens (Config N) := ⟨U, hU⟩
  let f : Config N → ℂ := fun x ↦ ((coulombPotential R Z x : ℂ) - (E : ℂ)) * ψ x
  have hf : ContinuousOn f Ω :=
    ((Complex.ofRealCLM.continuous.comp_continuousOn
      ((contDiffOn_coulombPotential N R Z).continuousOn.mono hUreg)).sub continuousOn_const).mul
      hψ.continuousOn
  have heq : Set.EqOn (Δ ψ) f Ω := by
    refine hψ.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume) (Ω := Ω) hf
      fun φ ↦ ?_
    have hφC : Continuous (fun x ↦ ((φ : Config N → ℝ) x : ℂ)) :=
      Complex.continuous_ofReal.comp φ.contDiff.continuous
    have hφcC : HasCompactSupport (fun x ↦ ((φ : Config N → ℝ) x : ℂ)) :=
      φ.hasCompactSupport.comp_left Complex.ofReal_zero
    rw [show (∫ x, Δ (φ : Config N → ℝ) x • ψ x) = -(∫ x, ψ x * (-(Δ (φ : Config N → ℝ) x : ℂ))) by
        rw [← integral_neg]; exact integral_congr_ae (ae_of_all _ fun _ ↦ by
          simp [Complex.real_smul]; ring),
      show (∫ x, (φ : Config N → ℝ) x • f x) =
          (∫ x, (coulombPotential R Z x : ℂ) * ψ x * ((φ : Config N → ℝ) x : ℂ)) -
            (E : ℂ) * ∫ x, ψ x * ((φ : Config N → ℝ) x : ℂ) by
        rw [← integral_const_mul, ← integral_sub
          (integrable_coulombPotential_mul_of_memLp R Z h.1 hφC hφcC)
          ((integrable_mul_of_memLp_hasCompactSupport h.1 hφC hφcC).const_mul (E : ℂ))]
        exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [f, Complex.real_smul]; ring)]
    linear_combination -((isWeakCoulombEigenfunction_iff_real R Z E ψ).mp h).2 _ φ.contDiff
      φ.hasCompactSupport
  intro x hx; have hx' := heq hx; dsimp [f] at hx'; linear_combination -hx'
end WeakEigenfunction

/-- Pointwise exponential decay at rate `κ : ℝ`: `∃ C, ∀ x, ‖ψ x‖ ≤ C * Real.exp (-κ * ‖x‖)`. -/
def HasExpDecay {N : ℕ} (κ : ℝ) (ψ : Config N → ℂ) : Prop :=
  ∃ C : ℝ, ∀ x : Config N, ‖ψ x‖ ≤ C * Real.exp (-κ * ‖x‖)
theorem hasExpDecay_def {N : ℕ} (κ : ℝ) (ψ : Config N → ℂ) :
    HasExpDecay κ ψ ↔ ∃ C : ℝ, ∀ x : Config N, ‖ψ x‖ ≤ C * Real.exp (-κ * ‖x‖) := Iff.rfl
theorem HasExpDecay.zero {N : ℕ} (κ : ℝ) : HasExpDecay κ (0 : Config N → ℂ) := ⟨0, fun _ ↦ by simp⟩
theorem HasExpDecay.add {N : ℕ} {κ : ℝ} {ψ₁ ψ₂ : Config N → ℂ}
    (h₁ : HasExpDecay κ ψ₁) (h₂ : HasExpDecay κ ψ₂) : HasExpDecay κ (ψ₁ + ψ₂) :=
  let ⟨C₁, hC₁⟩ := h₁; let ⟨C₂, hC₂⟩ := h₂
  ⟨C₁ + C₂, fun x ↦ (norm_add_le _ _).trans (by linarith [hC₁ x, hC₂ x])⟩
theorem HasExpDecay.smul {N : ℕ} {κ : ℝ} {ψ : Config N → ℂ} (c : ℂ) (h : HasExpDecay κ ψ) :
    HasExpDecay κ (fun x ↦ c * ψ x) :=
  let ⟨C, hC⟩ := h; ⟨‖c‖ * C, fun x ↦ by
    rw [norm_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg c)⟩
theorem HasExpDecay.mono {N : ℕ} {κ₁ κ₂ : ℝ} {ψ : Config N → ℂ} (hκ : κ₂ ≤ κ₁)
    (h : HasExpDecay κ₁ ψ) : HasExpDecay κ₂ ψ :=
  let ⟨C, hC⟩ := h; have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
  ⟨C, fun x ↦ (hC x).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith [norm_nonneg x])) hC0)⟩

/-- Any measurable function with positive exponential decay rate `0 < κ` lies in $L^p$
for every $1 \le p \le \infty$. -/
theorem HasExpDecay.memLp {N : ℕ} {κ : ℝ} (hκ : 0 < κ) {ψ : Config N → ℂ}
    (hmeas : AEStronglyMeasurable ψ volume) (h : HasExpDecay κ ψ) (p : ℝ≥0∞) (hp : 1 ≤ p) :
    MemLp ψ p volume := by
  rcases h with ⟨C, hC⟩; have hC0 : 0 ≤ C := (norm_nonneg _).trans (by simpa using hC 0)
  by_cases hp_top : p = (⊤ : ℝ≥0∞)
  · subst hp_top
    exact memLp_top_of_bound hmeas C (ae_of_all _ fun x ↦ (hC x).trans
      (mul_le_of_le_one_right hC0 (Real.exp_le_one_iff.mpr (by nlinarith [norm_nonneg x]))))
  · have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hpr : 0 < p.toReal := ENNReal.toReal_pos hp0 hp_top
    have hint := (TauCeti.integrable_exp_neg_mul_norm (μ := (volume : Measure (Config N)))
      (mul_pos hpr hκ)).const_mul (C ^ p.toReal)
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hp0 hp_top hmeas]
    refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hint.2
    rw [Real.eNorm_of_nonneg (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hpr.le]
    exact ENNReal.ofReal_le_ofReal ((Real.rpow_le_rpow (norm_nonneg _) (hC x) hpr.le).trans
      (le_of_eq (by rw [Real.mul_rpow hC0 (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring)))
theorem HasExpDecay.integrable {N : ℕ} {κ : ℝ} (hκ : 0 < κ) {ψ : Config N → ℂ}
    (hmeas : AEStronglyMeasurable ψ volume) (h : HasExpDecay κ ψ) : Integrable ψ volume :=
  memLp_one_iff_integrable.mp (h.memLp hκ hmeas 1 le_rfl)

/-! ### Domain-Authentic Non-Vacuity and Negative Witnesses -/

/-- The hydrogen $1s$ ground state $\psi(\mathbf{x}) = e^{-\|x_0\|}$ on `Config 1` (nucleus of
charge $Z = 2$ at the origin, energy $E = -1$). -/
def hydrogenGroundState (x : Config 1) : ℂ := Complex.exp (-(‖x 0‖ : ℂ))
@[simp] theorem hydrogenGroundState_apply (x : Config 1) :
    hydrogenGroundState x = Complex.exp (-(‖x 0‖ : ℂ)) := by rw [hydrogenGroundState]
theorem hydrogenGroundState_ne_zero : hydrogenGroundState ≠ 0 := fun h ↦ by
  have h0 := congrFun h 0; simp [hydrogenGroundState_apply] at h0
theorem hasExpDecay_hydrogenGroundState : HasExpDecay 1 hydrogenGroundState := by
  refine ⟨1, fun x ↦ ?_⟩
  have hnorm : ‖x‖ = ‖x 0‖ := by
    have hsq : ‖x‖ ^ 2 = ‖x 0‖ ^ 2 := by simpa using PiLp.norm_sq_eq_of_L2 _ x
    nlinarith [norm_nonneg x, norm_nonneg (x 0)]
  rw [hydrogenGroundState_apply, Complex.norm_exp, hnorm]; simp
private lemma contDiff_norm_sq_euc3 :
    ContDiff ℝ 2 (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) := by
  simpa only [real_inner_self_eq_norm_sq, id_eq] using
    (contDiff_id (E := EuclideanSpace ℝ (Fin 3))).inner ℝ contDiff_id
private lemma laplacian_exp_neg_sqrt_sq_add {ε : ℝ} (hε : 0 < ε) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y : EuclideanSpace ℝ (Fin 3) ↦ Real.exp (-Real.sqrt (‖y‖ ^ 2 + ε ^ 2))) x =
      (‖x‖ ^ 2 / (‖x‖ ^ 2 + ε ^ 2) -
        (2 * ‖x‖ ^ 2 + 3 * ε ^ 2) / ((‖x‖ ^ 2 + ε ^ 2) * Real.sqrt (‖x‖ ^ 2 + ε ^ 2))) *
        Real.exp (-Real.sqrt (‖x‖ ^ 2 + ε ^ 2)) := by
  let F : ℝ → ℝ := fun t ↦ Real.exp (-Real.sqrt t)
  let q : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ ‖y‖ ^ 2 + ε ^ 2
  have hqx : 0 < q x := by dsimp [q]; positivity
  have hs : Real.sqrt (q x) ≠ 0 := (Real.sqrt_pos.mpr hqx).ne'
  have hsq : Real.sqrt (q x) ^ 2 = q x := Real.sq_sqrt hqx.le
  have hF_deriv : ∀ t > 0, HasDerivAt F (-(2 * Real.sqrt t)⁻¹ * Real.exp (-Real.sqrt t)) t :=
    fun t ht ↦ ((by simpa [one_div] using (Real.hasDerivAt_sqrt ht.ne').fun_neg :
      HasDerivAt (fun s : ℝ ↦ -Real.sqrt s) (-(2 * Real.sqrt t)⁻¹) t).exp).congr_deriv (by ring)
  have hF2 : HasDerivAt (deriv F)
      ((1 / (4 * q x) + 1 / (4 * q x * Real.sqrt (q x))) * Real.exp (-Real.sqrt (q x))) (q x) := by
    have hinv : HasDerivAt (fun y : ℝ ↦ -(2 * Real.sqrt y)⁻¹)
        ((4 * q x * Real.sqrt (q x))⁻¹) (q x) :=
      ((((Real.hasDerivAt_sqrt hqx.ne').const_mul 2).inv (by positivity)).fun_neg).congr_deriv
        (by field_simp [hs, hqx.ne']; nlinarith [hsq])
    refine ((hinv.mul (hF_deriv (q x) hqx)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioi.mem_nhds hqx] with t ht; exact (hF_deriv t ht).deriv)).congr_deriv
      (by dsimp only [F]; field_simp [hs, hqx.ne']; nlinarith [hsq])
  have hq_cd : ContDiff ℝ 2 q := contDiff_norm_sq_euc3.add contDiff_const
  have hF_cd : ContDiffAt ℝ 2 F (q x) := (contDiffAt_id.sqrt hqx.ne').neg.exp
  have hgradq : ‖gradient q x‖ ^ 2 = 4 * ‖x‖ ^ 2 := by
    have hgr : HasGradientAt q ((2 : ℝ) • x) x := hasGradientAt_iff_hasFDerivAt.mpr
      (((hasStrictFDerivAt_norm_sq x).hasFDerivAt.add_const (ε ^ 2)).congr_fderiv (by ext v; simp))
    rw [hgr.gradient, norm_smul, Real.norm_of_nonneg zero_le_two, mul_pow]; ring
  have hΔq : Δ q x = 6 := by
    change Δ ((fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y‖ ^ 2) +
      fun _ : EuclideanSpace ℝ (Fin 3) ↦ ε ^ 2) x = 6
    rw [contDiff_norm_sq_euc3.contDiffAt.laplacian_add contDiffAt_const]
    simp [TauCeti.laplacian_norm_sq]; norm_num
  change Δ (F ∘ q) x = _
  rw [hF_cd.laplacian_comp hq_cd.contDiffAt, hgradq, hΔq, (hF_deriv (q x) hqx).deriv, hF2.deriv]
  dsimp only [q] at hs hsq hqx ⊢; field_simp [hs, hqx.ne']; nlinarith [hsq]
private lemma integral_exp_neg_norm_mul_laplacian {ψ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∫ x : EuclideanSpace ℝ (Fin 3), Real.exp (-‖x‖) * Δ ψ x =
      ∫ x : EuclideanSpace ℝ (Fin 3), (1 - 2 / ‖x‖) * Real.exp (-‖x‖) * ψ x := by
  let ε : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let f : ℕ → EuclideanSpace ℝ (Fin 3) → ℝ :=
    fun n x ↦ Real.exp (-Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))
  have hε_pos : ∀ n, 0 < ε n := fun _ ↦ by dsimp [ε]; positivity
  have hf_cd : ∀ n, ContDiff ℝ 2 (f n) := fun n ↦
    ((contDiff_norm_sq_euc3.add contDiff_const).sqrt
      fun _ ↦ (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (hε_pos n))).ne').neg.exp
  have hgreen : ∀ n, (∫ x, f n x * Δ ψ x) = ∫ x, Δ (f n) x * ψ x := fun n ↦ by
    let φ : TestFunction (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) ℝ ⊤ :=
      ⟨ψ, hψ, hψc, subset_univ _⟩
    simpa [φ, mul_comm] using
      (hf_cd n).contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian (μ := volume) φ
  have hne0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 3) ∂volume, x ≠ 0 := by rw [ae_iff]; simp
  have hε0 : Tendsto (fun n ↦ (ε n) ^ 2) atTop (𝓝 (0 : ℝ)) := by
    simpa [ε, zero_pow two_ne_zero] using (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).pow 2
  have hsqrt : ∀ x : EuclideanSpace ℝ (Fin 3),
      Tendsto (fun n ↦ Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2)) atTop (𝓝 ‖x‖) := fun x ↦ by
    simpa [Real.sqrt_sq (norm_nonneg x)] using (by simpa using tendsto_const_nhds.add hε0 :
      Tendsto (fun n ↦ ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2))).sqrt
  have hL : Tendsto (fun n ↦ ∫ x, f n x * Δ ψ x) atTop (𝓝 (∫ x, Real.exp (-‖x‖) * Δ ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ ‖Δ ψ x‖)
      (fun n ↦ ((hf_cd n).continuous.mul (hψ.of_le (by simp)).continuous_laplacian)
        |>.aestronglyMeasurable)
      ((hψ.of_le (by simp)).continuous_laplacian.norm.integrable_of_hasCompactSupport
        hψc.laplacian.norm) (fun n ↦ ae_of_all _ fun x ↦ ?_) (ae_of_all _ fun x ↦
        (Real.continuous_exp.continuousAt.tendsto.comp (hsqrt x).neg).mul tendsto_const_nhds)
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _)))
  have hbound_int : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (1 + 3 / ‖x‖) * ‖ψ x‖)
      volume := by
    have h1 := hψ.continuous.norm.integrable_of_hasCompactSupport
      (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3)))) hψc.norm
    have h2 : Integrable (fun x : EuclideanSpace ℝ (Fin 3) ↦ (3 / ‖x‖) * ‖ψ x‖) volume :=
      (((locallyIntegrable_inv_norm_sub (0 : EuclideanSpace ℝ (Fin 3)))
        |>.integrable_smul_left_of_hasCompactSupport hψ.continuous.norm hψc.norm).const_mul 3).congr
        (ae_of_all _ fun _ ↦ by simp [sub_zero]; ring)
    exact (h1.add h2).congr (ae_of_all _ fun _ ↦ by dsimp only [Pi.add_apply]; ring)
  have hR : Tendsto (fun n ↦ ∫ x, Δ (f n) x * ψ x) atTop
      (𝓝 (∫ x, (1 - 2 / ‖x‖) * Real.exp (-‖x‖) * ψ x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (1 + 3 / ‖x‖) * ‖ψ x‖)
      (fun n ↦ ((hf_cd n).continuous_laplacian.mul hψ.continuous).aestronglyMeasurable)
      hbound_int (fun n ↦ ?_) ?_
    · filter_upwards [hne0] with x hx
      rw [laplacian_exp_neg_sqrt_sq_add (hε_pos n) x, norm_mul, norm_mul]
      set q := ‖x‖ ^ 2 + (ε n) ^ 2; set s := Real.sqrt q
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx; have ht : 0 < q := by positivity
      have hs : ‖x‖ ≤ s := (Real.sqrt_sq (norm_nonneg x)).symm.trans_le
        (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
      have hA : ‖x‖ ^ 2 / q ≤ 1 := (div_le_one ht).mpr (le_add_of_nonneg_right (sq_nonneg _))
      have hB : (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) / (q * s) ≤ 3 / ‖x‖ := calc
        _ ≤ (3 * q) / (q * s) :=
            div_le_div_of_nonneg_right (by dsimp [q]; nlinarith [sq_nonneg ‖x‖]) (by positivity)
        _ = 3 / s := by rw [mul_comm 3, mul_div_mul_left _ _ ht.ne']
        _ ≤ 3 / ‖x‖ := div_le_div_of_nonneg_left (by norm_num) hx0 hs
      have hcoef : ‖‖x‖ ^ 2 / q - (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) / (q * s)‖ ≤ 1 + 3 / ‖x‖ := by
        rw [Real.norm_eq_abs, abs_le]
        have : 0 ≤ ‖x‖ ^ 2 / q := by positivity
        have : 0 ≤ (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) / (q * s) := by positivity
        constructor <;> linarith
      have hexp : ‖Real.exp (-s)‖ ≤ 1 := by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_right (norm_nonneg _) hexp).trans hcoef)
        (norm_nonneg _)
    · filter_upwards [hne0] with x hx
      have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
      dsimp only [f]; simp_rw [laplacian_exp_neg_sqrt_sq_add (hε_pos _) x]
      have ht : Tendsto (fun n ↦ ‖x‖ ^ 2 + (ε n) ^ 2) atTop (𝓝 (‖x‖ ^ 2)) := by
        simpa using tendsto_const_nhds.add hε0
      have hA := (tendsto_const_nhds (x := ‖x‖ ^ 2)).div ht (sq_pos_of_pos hx0).ne'
      rw [div_self (sq_pos_of_pos hx0).ne'] at hA
      have hB : Tendsto (fun n ↦ (2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) /
          ((‖x‖ ^ 2 + (ε n) ^ 2) * Real.sqrt (‖x‖ ^ 2 + (ε n) ^ 2))) atTop (𝓝 (2 / ‖x‖)) := by
        have hq := (by simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul hε0) :
          Tendsto (fun n ↦ 2 * ‖x‖ ^ 2 + 3 * (ε n) ^ 2) atTop (𝓝 (2 * ‖x‖ ^ 2))).div
          (ht.mul (hsqrt x)) (mul_pos (sq_pos_of_pos hx0) hx0).ne'
        rwa [show (2 * ‖x‖ ^ 2) / (‖x‖ ^ 2 * ‖x‖) = 2 / ‖x‖ by field_simp [hx0.ne']] at hq
      exact ((hA.sub hB).mul (Real.continuous_exp.continuousAt.tendsto.comp (hsqrt x).neg)).mul
        tendsto_const_nhds
  simp_rw [hgreen] at hL; exact tendsto_nhds_unique hL hR

/-- Positive non-vacuity witness: the hydrogen $1s$ ground state `hydrogenGroundState` is a weak
Coulomb eigenfunction on `Config 1` with charge $Z = 2$ at the origin and energy $E = -1$. -/
theorem isWeakCoulombEigenfunction_hydrogenGroundState :
    IsWeakCoulombEigenfunction (N := 1) (M := 1) (fun _ ↦ 0) (fun _ ↦ 2) (-1)
      hydrogenGroundState := by
  rw [isWeakCoulombEigenfunction_iff_real]
  refine ⟨hasExpDecay_hydrogenGroundState.memLp zero_lt_one
    (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0).norm).neg)
    ).aestronglyMeasurable 2 one_le_two, fun φ hφ hφc ↦ ?_⟩
  let e : Config 1 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun x ↦ x 0, invFun := fun y ↦ WithLp.toLp 2 fun _ ↦ y, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, left_inv := fun x ↦ by ext i a; fin_cases i; rfl,
      right_inv := fun _ ↦ rfl, norm_map' := fun x ↦ by
        have hsq : ‖x 0‖ ^ 2 = ‖x‖ ^ 2 := by simpa using (PiLp.norm_sq_eq_of_L2 _ x).symm
        change ‖x 0‖ = ‖x‖; nlinarith [norm_nonneg x, norm_nonneg (x 0)] }
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := φ ∘ e.symm
  have hreal := integral_exp_neg_norm_mul_laplacian (hψ := hφ.comp e.symm.contDiff)
    (hψc := hφc.comp_homeomorph e.symm.toHomeomorph)
  have hΔ : ∀ x : Config 1, Δ ψ (e x) = Δ φ x := fun x ↦ by
    simpa [ψ] using congrFun (TauCeti.laplacian_comp_linearIsometryEquiv_right e.symm φ) (e x)
  have hpull : ∀ (f : Config 1 → ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ),
      (∀ x, f x = g (e x)) → (∫ x, f x) = ∫ y, g y := fun f g hfg ↦ by
    rw [← e.measurePreserving.integral_comp' (f := e.toMeasurableEquiv) (g := g)]
    exact integral_congr_ae (ae_of_all _ hfg)
  have hexp_c : Continuous (fun x : Config 1 ↦ Real.exp (-‖x 0‖)) :=
    Real.continuous_exp.comp (PiLp.continuous_apply 2 _ 0).norm.neg
  have hI1 : Integrable (fun x : Config 1 ↦ Real.exp (-‖x 0‖) * φ x) volume :=
    (hexp_c.mul hφ.continuous).integrable_of_hasCompactSupport hφc.mul_left
  have hI2 : Integrable (fun x : Config 1 ↦ (2 / ‖x 0‖) * Real.exp (-‖x 0‖) * φ x) volume :=
    (((locallyIntegrable_comp_particle (N := 1) 0 (locallyIntegrable_inv_norm_sub 0))
      |>.integrable_smul_left_of_hasCompactSupport (hexp_c.mul hφ.continuous) hφc.mul_left)
      |>.const_mul 2).congr (ae_of_all _ fun _ ↦ by simp [sub_zero]; ring)
  have hI0 : Integrable (fun x : Config 1 ↦ Real.exp (-‖x 0‖) * Δ φ x) volume :=
    (hexp_c.mul (hφ.of_le (by simp)).continuous_laplacian).integrable_of_hasCompactSupport
      hφc.laplacian.mul_left
  have hEqR : (∫ x : Config 1, Real.exp (-‖x 0‖) * Δ φ x) =
      (∫ x : Config 1, Real.exp (-‖x 0‖) * φ x) -
        ∫ x : Config 1, (2 / ‖x 0‖) * Real.exp (-‖x 0‖) * φ x := by
    rw [← integral_sub hI1 hI2,
      hpull _ (fun y ↦ Real.exp (-‖y‖) * Δ ψ y) (fun x ↦ by dsimp only; rw [hΔ x]; rfl), hreal,
      ← hpull (fun x ↦ (1 - 2 / ‖x 0‖) * Real.exp (-‖x 0‖) * φ x)
        (fun y ↦ (1 - 2 / ‖y‖) * Real.exp (-‖y‖) * ψ y)
        (fun x ↦ by dsimp only [ψ, Function.comp_apply]; rw [e.symm_apply_apply]; rfl)]
    exact integral_congr_ae (ae_of_all _ fun _ ↦ by ring)
  rw [show (∫ x : Config 1, hydrogenGroundState x * (-(Δ φ x : ℂ))) =
      -((∫ x : Config 1, Real.exp (-‖x 0‖) * Δ φ x : ℝ) : ℂ) by
      rw [← Complex.ofReal_neg, ← integral_neg]
      simpa [Complex.ofRealCLM_apply, hydrogenGroundState_apply, Complex.ofReal_exp] using
        Complex.ofRealCLM.integral_comp_comm hI0.neg,
    show (∫ x : Config 1, (coulombPotential (fun _ : Fin 1 ↦ 0) (fun _ : Fin 1 ↦ 2) x : ℂ) *
        hydrogenGroundState x * (φ x : ℂ)) =
      -((∫ x : Config 1, (2 / ‖x 0‖) * Real.exp (-‖x 0‖) * φ x : ℝ) : ℂ) by
      rw [← Complex.ofReal_neg, ← integral_neg]
      simpa [Complex.ofRealCLM_apply, coulombPotential_def, hydrogenGroundState_apply,
        Complex.ofReal_exp] using Complex.ofRealCLM.integral_comp_comm hI2.neg,
    show (∫ x : Config 1, hydrogenGroundState x * (φ x : ℂ)) =
      ((∫ x : Config 1, Real.exp (-‖x 0‖) * φ x : ℝ) : ℂ) by
      simpa [Complex.ofRealCLM_apply, hydrogenGroundState_apply, Complex.ofReal_exp] using
        Complex.ofRealCLM.integral_comp_comm hI1,
    hEqR, Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_one]; ring

/-- Negative witness: for `1 ≤ N`, the constant function `1` is not a weak Coulomb eigenfunction. -/
theorem not_isWeakCoulombEigenfunction_const_one {N M : ℕ} (hN : 1 ≤ N)
    (R : Fin M → EuclideanSpace ℝ (Fin 3)) (Z : Fin M → ℝ) (E : ℝ) :
    ¬ IsWeakCoulombEigenfunction R Z E (fun _ : Config N ↦ (1 : ℂ)) := by
  intro h
  have hfin : volume (Set.univ : Set (Config N)) < (⊤ : ℝ≥0∞) :=
    ((integrable_const_iff.mp (by
      simpa using (memLp_two_iff_integrable_sq_norm h.1.aestronglyMeasurable).mp h.1 :
      Integrable (fun _ : Config N ↦ (1 : ℝ)) volume)).resolve_left one_ne_zero).measure_univ_lt_top
  have hbp : 0 < volume.real (ball (0 : Config N) 1) :=
    ENNReal.toReal_pos (measure_ball_pos volume (0 : Config N) zero_lt_one).ne' measure_ball_ne_top
  let r : ℝ := max 1 (volume.real (Set.univ : Set (Config N)) /
    volume.real (ball (0 : Config N) 1) + 1)
  have hr1 : 1 ≤ r := le_max_left 1 _
  have hscale : volume (ball (0 : Config N) r) =
      ENNReal.ofReal (r ^ (3 * N)) * volume (ball (0 : Config N) 1) := by
    rw [Measure.addHaar_ball_of_pos (μ := (volume : Measure (Config N))) (0 : Config N)
      (zero_lt_one.trans_le hr1), finrank_config]
  have hr_le := ENNReal.toReal_mono hfin.ne (measure_mono (subset_univ (ball (0 : Config N) r)))
  rw [hscale, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hr_le
  have h3 := mul_le_mul_of_nonneg_right (le_max_right 1 _ :
    volume.real (Set.univ : Set (Config N)) / volume.real (ball (0 : Config N) 1) + 1 ≤ r) hbp.le
  rw [add_mul, div_mul_cancel₀ _ hbp.ne', one_mul] at h3
  have hpow := mul_le_mul_of_nonneg_right (le_self_pow₀ hr1 (by omega) : r ≤ r ^ (3 * N)) hbp.le
  linarith [show r ^ (3 * N) * volume.real (ball (0 : Config N) 1) ≤
    volume.real (Set.univ : Set (Config N)) from hr_le]
/-- Negative witness: for `1 ≤ N` and `0 < κ`, the constant function `1` fails exponential decay. -/
theorem not_hasExpDecay_const_one {N : ℕ} (hN : 1 ≤ N) {κ : ℝ} (hκ : 0 < κ) :
    ¬ HasExpDecay κ (fun _ : Config N ↦ (1 : ℂ)) := by
  rintro ⟨C, hC⟩
  let u : Config N := updateParticle 0 ⟨0, hN⟩ (EuclideanSpace.single 0 1)
  have hu : ‖u‖ = 1 := by
    have hsq : ‖u‖ ^ 2 = 1 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single ⟨0, hN⟩ (fun _ _ hk ↦ by simp [u, hk])
        (by simp)]; simp [u]
    nlinarith [norm_nonneg u]
  obtain ⟨t, htC, ht0⟩ := ((Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop hκ)).eventually (eventually_gt_atTop C) |>.and
    (eventually_ge_atTop (0 : ℝ))).exists
  have hbound := hC (t • u)
  rw [norm_one, norm_smul, Real.norm_of_nonneg ht0, hu, mul_one, neg_mul, Real.exp_neg] at hbound
  have hmul := mul_le_mul_of_nonneg_right hbound (Real.exp_pos (κ * t)).le
  rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos _).ne', mul_one, one_mul] at hmul
  dsimp only [Function.comp_apply, id_eq] at htC; linarith
end CoulombEigenfunction
