/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.MeanInequalities.BajraktarevicMean.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Analysis.Calculus.SecondOrderTaylor
import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Topology.MetricSpace.Basic

/-!
# Páles–Zakaria Local Comparison Criterion for Multivariate Means

This module establishes the first- and second-order infinitesimal characterization of local
dominance `PaperLib.Real.LocallySmallerOn` for smooth `n`-variable means on nonempty open real
intervals, together with the Lagrange sum-of-squares positive definiteness criterion for the
diagonal Hessian difference of generalized Bajraktarević means:

1. **Second-order Fréchet derivatives in standard basis directions**:
   `PaperLib.Real.fderiv_two_single_eq_add_smul`, `PaperLib.Real.fderiv_two_single_self`,
   `PaperLib.Real.fderiv_two_single_eq_iterated_partial`, and
   `PaperLib.Real.fderiv_two_single_eq_iterated_partial_symm`.
2. **Páles–Zakaria first- and second-order necessary conditions**:
   `PaperLib.Real.partialDeriv_diag_eq_of_locallySmallerOn` and
   `PaperLib.Real.hessianSubmatrix_posSemidef_of_locallySmallerOn`.
3. **Páles–Zakaria second-order sufficient condition**:
   `PaperLib.Real.locallySmallerOn_of_hessianSubmatrix_posDef`.
4. **Weighted rank-one perturbed diagonal Hessian positivity**:
   `PaperLib.Matrix.posDef_bajraktarevicHessianDiff`.

## Main results

* `PaperLib.Real.fderiv_two_single_eq_add_smul`
* `PaperLib.Real.fderiv_two_single_self`
* `PaperLib.Real.fderiv_two_single_eq_iterated_partial`
* `PaperLib.Real.fderiv_two_single_eq_iterated_partial_symm`
* `PaperLib.Real.partialDeriv_diag_eq_of_locallySmallerOn`
* `PaperLib.Real.hessianSubmatrix_posSemidef_of_locallySmallerOn`
* `PaperLib.Real.locallySmallerOn_of_hessianSubmatrix_posDef`
* `PaperLib.Matrix.posDef_bajraktarevicHessianDiff`

## References

* P. S. Bullen, *Handbook of Means and Their Inequalities*, Mathematics and Its Applications 560,
  Springer, Dordrecht, 2003, DOI: `10.1007/978-94-017-0399-4`.
* Z. Páles, A. Zakaria, *On the local and global comparison of generalized Bajraktarević means*,
  Journal of Mathematical Analysis and Applications (2017), DOI: `10.1016/j.jmaa.2017.05.073`.
* Z. Páles, A. Zakaria, *On the Equality of Bajraktarević Means to Quasi-Arithmetic Means*,
  Results in Mathematics (2019), DOI: `10.1007/s00025-019-1141-5`.
* Richárd Grünwald, Zsolt Páles, *Local and global comparison of nonsymmetric generalized
  Bajraktarevi\'c means*, arXiv:2112.11871 (2021) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Real Set
open scoped Matrix Topology

namespace PaperLib.Real

/-! ### 1. Second-Order Fréchet Derivatives in Coordinate Directions -/

private lemma add_smul_single_eq_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    x + s • Pi.single i (1 : ℝ) = Function.update x i (x i + s) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

private lemma update_eq_add_smul_single {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (s : ℝ) :
    Function.update x i s = x + (s - x i) • Pi.single i (1 : ℝ) := by
  ext k
  by_cases hk : k = i
  · subst hk; simp
  · simp [hk]

private lemma add_smul_add_smul_single_ne {n : ℕ} (x : Fin n → ℝ) {i j : Fin n} (hij : i ≠ j)
    (s t : ℝ) :
    x + s • Pi.single i (1 : ℝ) + t • Pi.single j (1 : ℝ) =
      Function.update (Function.update x i (x i + s)) j (x j + t) := by
  ext k
  by_cases hkj : k = j
  · subst hkj; simp [hij]
  · by_cases hki : k = i
    · subst hki; simp [hkj]
    · simp [hkj, hki]

/-- Unconditional representation of the second Fréchet derivative `D²M(x)(eᵢ, eⱼ)` as an
iterated directional derivative along coordinate rays `s ↦ x + s • eᵢ` and `t ↦ · + t • eⱼ`. -/
theorem fderiv_two_single_eq_add_smul {n : ℕ} {M : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hM1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ M z)
    (hM2 : DifferentiableAt ℝ (fderiv ℝ M) x) (i j : Fin n) :
    fderiv ℝ (fderiv ℝ M) x (Pi.single i 1) (Pi.single j 1) =
      deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ M (x + s • Pi.single i 1 + t • Pi.single j 1)) 0)
        0 := by
  let ei : Fin n → ℝ := Pi.single i (1 : ℝ)
  let ej : Fin n → ℝ := Pi.single j (1 : ℝ)
  have hcont : ContinuousAt (fun s : ℝ ↦ x + s • ei) 0 := (by fun_prop : Continuous _).continuousAt
  have htend : Tendsto (fun s : ℝ ↦ x + s • ei) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa only [ContinuousAt, zero_smul, add_zero] using hcont
  have hs_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ M (x + s • ei) :=
    htend.eventually hM1
  have hev : (fun s : ℝ ↦ deriv (fun t : ℝ ↦ M (x + s • ei + t • ej)) 0) =ᶠ[𝓝 (0 : ℝ)]
      fun s : ℝ ↦ fderiv ℝ M (x + s • ei) ej := by
    filter_upwards [hs_diff] with s hs
    have hline : HasDerivAt (fun t : ℝ ↦ (x + s • ei) + t • ej) ej 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ej).const_add (x + s • ei)
    have hs' : HasFDerivAt M (fderiv ℝ M (x + s • ei)) (x + s • ei + (0 : ℝ) • ej) := by
      simpa using hs.hasFDerivAt
    exact (hs'.comp_hasDerivAt 0 hline).deriv
  have hray : HasDerivAt (fun s : ℝ ↦ x + s • ei) ei 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ei).const_add x
  have hf' : HasFDerivAt (fderiv ℝ M) (fderiv ℝ (fderiv ℝ M) x) (x + (0 : ℝ) • ei) := by
    simpa using hM2.hasFDerivAt
  have hcomp : HasDerivAt (fun s : ℝ ↦ fderiv ℝ M (x + s • ei) ej)
      (fderiv ℝ (fderiv ℝ M) x ei ej) 0 := by
    simpa [Function.comp_def] using
      (ContinuousLinearMap.apply ℝ ℝ ej).hasFDerivAt.comp_hasDerivAt 0 (hf'.comp_hasDerivAt 0 hray)
  exact (hcomp.congr_of_eventuallyEq hev).deriv.symm

/-- Representation of the diagonal second Fréchet derivative `D²M(x)(eᵢ, eᵢ)` as the second
ordinary derivative of the single-coordinate slice `t ↦ M (Function.update x i t)` at `x i`. -/
theorem fderiv_two_single_self {n : ℕ} {M : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hM1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ M z)
    (hM2 : DifferentiableAt ℝ (fderiv ℝ M) x) (i : Fin n) :
    fderiv ℝ (fderiv ℝ M) x (Pi.single i 1) (Pi.single i 1) =
      deriv (deriv (fun t ↦ M (Function.update x i t))) (x i) := by
  rw [fderiv_two_single_eq_add_smul hM1 hM2 i i]
  let g : ℝ → ℝ := fun r ↦ M (Function.update x i r)
  have hinner : (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ M (x + s • Pi.single i 1 + t • Pi.single i 1)) 0) =
      fun s : ℝ ↦ deriv g (x i + s) := by
    ext s
    have hfun : (fun t : ℝ ↦ M (x + s • Pi.single i 1 + t • Pi.single i 1)) =
        fun t : ℝ ↦ g ((x i + s) + t) := by
      ext t
      have hvec : x + s • Pi.single i (1 : ℝ) + t • Pi.single i (1 : ℝ) =
          Function.update x i ((x i + s) + t) := by
        rw [add_assoc, ← add_smul, add_smul_single_eq_update, add_assoc]
      simp only [g, hvec]
    rw [hfun, deriv_comp_const_add g (x i + s) 0, add_zero]
  rw [hinner, deriv_comp_const_add (deriv g) (x i) 0, add_zero]

/-- Representation of the off-diagonal second Fréchet derivative `D²M(x)(eᵢ, eⱼ)` (`i ≠ j`) as an
iterated coordinate partial derivative via `Function.update`. -/
theorem fderiv_two_single_eq_iterated_partial {n : ℕ} {M : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hM1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ M z)
    (hM2 : DifferentiableAt ℝ (fderiv ℝ M) x) {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ M) x (Pi.single i 1) (Pi.single j 1) =
      deriv (fun s ↦ deriv (fun t ↦ M (Function.update (Function.update x i s) j t)) (x j))
        (x i) := by
  rw [fderiv_two_single_eq_add_smul hM1 hM2 i j]
  let F : ℝ → ℝ → ℝ := fun u v ↦ M (Function.update (Function.update x i u) j v)
  have hinner : (fun s : ℝ ↦
      deriv (fun t : ℝ ↦ M (x + s • Pi.single i 1 + t • Pi.single j 1)) 0) =
      fun s : ℝ ↦ deriv (fun v ↦ F (x i + s) v) (x j) := by
    ext s
    have hfun : (fun t : ℝ ↦ M (x + s • Pi.single i 1 + t • Pi.single j 1)) =
        fun t : ℝ ↦ F (x i + s) (x j + t) := by
      ext t
      simp only [F, add_smul_add_smul_single_ne x hij s t]
    rw [hfun, deriv_comp_const_add (fun v ↦ F (x i + s) v) (x j) 0, add_zero]
  rw [hinner, deriv_comp_const_add (fun u ↦ deriv (fun v ↦ F u v) (x j)) (x i) 0, add_zero]

/-- Symmetric iterated partial derivative representation of `D²M(x)(eᵢ, eⱼ)` for distinct
coordinates `i ≠ j`. -/
theorem fderiv_two_single_eq_iterated_partial_symm {n : ℕ} {M : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ}
    (hM1 : ∀ᶠ z in 𝓝 x, DifferentiableAt ℝ M z)
    (hM2 : DifferentiableAt ℝ (fderiv ℝ M) x) {i j : Fin n} (hij : i ≠ j) :
    fderiv ℝ (fderiv ℝ M) x (Pi.single i 1) (Pi.single j 1) =
      deriv (fun t ↦ deriv (fun s ↦ M (Function.update (Function.update x i s) j t)) (x i))
        (x j) := by
  have hsymm : fderiv ℝ (fderiv ℝ M) x (Pi.single i 1) (Pi.single j 1) =
      fderiv ℝ (fderiv ℝ M) x (Pi.single j 1) (Pi.single i 1) :=
    second_derivative_symmetric_of_eventually (hM1.mono fun _ hz ↦ hz.hasFDerivAt)
      hM2.hasFDerivAt (Pi.single i 1) (Pi.single j 1)
  rw [hsymm, fderiv_two_single_eq_iterated_partial hM1 hM2 hij.symm]
  refine congrArg (deriv · (x j)) (funext fun t ↦ congrArg (deriv · (x i)) (funext fun s ↦ ?_))
  rw [Function.update_comm hij s t x]

/-! ### 2. Páles–Zakaria First- and Second-Order Necessary Conditions -/

/-- **Páles–Zakaria first-order necessary condition**: if two `n`-variable means `M` and `N` on
`I` satisfy `LocallySmallerOn I n M N` and have coordinate partial derivatives along the diagonal,
then all first-order partial derivatives of `M` and `N` agree at every diagonal point
`(y, …, y)` (`y ∈ I`). -/
theorem partialDeriv_diag_eq_of_locallySmallerOn {I : Set ℝ} {n : ℕ}
    {M N : (Fin n → ℝ) → ℝ} (hM : IsMeanOn I n M) (hN : IsMeanOn I n N)
    (hloc : LocallySmallerOn I n M N)
    (hMd : ∀ i : Fin n, ∀ y ∈ I,
      DifferentiableAt ℝ (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y)
    (hNd : ∀ i : Fin n, ∀ y ∈ I,
      DifferentiableAt ℝ (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y)
    (i : Fin n) {y : ℝ} (hy : y ∈ I) :
    deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
      deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y := by
  obtain ⟨U, hU_open, _, hU_diag, hU_le⟩ := hloc
  let γ : ℝ → (Fin n → ℝ) := fun t ↦ Function.update (fun _ ↦ y) i t
  have hγ_cont : Continuous γ := by
    have hfun : γ = fun t : ℝ ↦ (fun _ : Fin n ↦ y) + (t - y) • Pi.single i (1 : ℝ) := by
      ext t k
      exact congrFun (update_eq_add_smul_single (fun _ ↦ y) i t) k
    rw [hfun]
    fun_prop
  have hdiag : γ y = fun _ : Fin n ↦ y := Function.update_eq_self i (fun _ : Fin n ↦ y)
  have hγ_mem : γ y ∈ U := hdiag ▸ hU_diag y hy
  have hnhds : γ ⁻¹' U ∈ 𝓝 y := (hU_open.preimage hγ_cont).mem_nhds hγ_mem
  have hmin : IsLocalMin (fun t : ℝ ↦ N (γ t) - M (γ t)) y := by
    refine Eventually.mono hnhds fun t ht ↦ ?_
    change N (γ y) - M (γ y) ≤ N (γ t) - M (γ t)
    rw [hdiag, hN.apply_diag hy, hM.apply_diag hy, sub_self]
    exact sub_nonneg.mpr (hU_le (γ t) ht)
  have hzero : deriv (fun t : ℝ ↦ N (γ t) - M (γ t)) y = 0 := hmin.deriv_eq_zero
  have hsub : (fun t : ℝ ↦ N (γ t) - M (γ t)) = (fun t ↦ N (γ t)) - (fun t ↦ M (γ t)) := rfl
  rw [hsub, deriv_sub (hNd i y hy) (hMd i y hy), sub_eq_zero] at hzero
  exact hzero.symm

private lemma bilinear_sum_castSucc_eq {n : ℕ}
    (B : (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ)) (v : Fin (n - 1) → ℝ) :
    B (∑ i : Fin (n - 1), v i • Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
      (∑ j : Fin (n - 1), v j • Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) =
      ∑ i : Fin (n - 1), ∑ j : Fin (n - 1),
        v i * v j *
          B (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
            (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) := by
  have h1 : B (∑ i : Fin (n - 1), v i • Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1) =
      ∑ i : Fin (n - 1), v i • B (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1) := by
    simp only [map_sum, map_smul]
  rw [h1, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, smul_eq_mul, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, smul_eq_mul]
  ring

/-- **Páles–Zakaria second-order necessary condition**: if two `n`-variable means `M` and `N` on
`I` satisfy `LocallySmallerOn I n M N` and are twice differentiable along the diagonal, then for
every `y ∈ I` the `(n - 1) × (n - 1)` leading principal submatrix of
`D²N(y, …, y) - D²M(y, …, y)` is positive semidefinite. -/
theorem hessianSubmatrix_posSemidef_of_locallySmallerOn {I : Set ℝ} {n : ℕ}
    {M N : (Fin n → ℝ) → ℝ} (hM : IsMeanOn I n M) (hN : IsMeanOn I n N)
    (hloc : LocallySmallerOn I n M N)
    (hM1 : ∀ y ∈ I, ∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ M x)
    (hM2 : ∀ y ∈ I, DifferentiableAt ℝ (fderiv ℝ M) (fun _ : Fin n ↦ y))
    (hN1 : ∀ y ∈ I, ∀ᶠ x in 𝓝 (fun _ : Fin n ↦ y), DifferentiableAt ℝ N x)
    (hN2 : ∀ y ∈ I, DifferentiableAt ℝ (fderiv ℝ N) (fun _ : Fin n ↦ y))
    {y : ℝ} (hy : y ∈ I) :
    Matrix.PosSemidef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1)) := by
  let x₀ : Fin n → ℝ := fun _ ↦ y
  let emb : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
  let A : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun i j ↦
    fderiv ℝ (fderiv ℝ N) x₀ (Pi.single (emb i) 1) (Pi.single (emb j) 1) -
    fderiv ℝ (fderiv ℝ M) x₀ (Pi.single (emb i) 1) (Pi.single (emb j) 1)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · change A.IsHermitian
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    have hNsymm := second_derivative_symmetric_of_eventually
      ((hN1 y hy).mono fun _ hz ↦ hz.hasFDerivAt) (hN2 y hy).hasFDerivAt
      (Pi.single (emb j) 1) (Pi.single (emb i) 1)
    have hMsymm := second_derivative_symmetric_of_eventually
      ((hM1 y hy).mono fun _ hz ↦ hz.hasFDerivAt) (hM2 y hy).hasFDerivAt
      (Pi.single (emb j) 1) (Pi.single (emb i) 1)
    simp only [A, x₀, hNsymm, hMsymm]
  · obtain ⟨U, hU_open, _, hU_diag, hU_le⟩ := hloc
    have hmin : IsLocalMin (fun x : Fin n → ℝ ↦ N x - M x) x₀ := by
      refine Eventually.mono (hU_open.mem_nhds (hU_diag y hy)) fun x hx ↦ ?_
      change N x₀ - M x₀ ≤ N x - M x
      rw [hN.apply_diag hy, hM.apply_diag hy, sub_self]
      exact sub_nonneg.mpr (hU_le x hx)
    let d : Fin n → ℝ := ∑ i : Fin (n - 1), v i • Pi.single (emb i) 1
    have hle : fderiv ℝ (fderiv ℝ M) x₀ d d ≤ fderiv ℝ (fderiv ℝ N) x₀ d d :=
      ContDiff.fderiv_two_le_of_isLocalMin_of_differentiableAt
        (hN1 y hy) (hN2 y hy) (hM1 y hy) (hM2 y hy) hmin d
    have hquad : star v ⬝ᵥ (A *ᵥ v) =
        fderiv ℝ (fderiv ℝ N) x₀ d d - fderiv ℝ (fderiv ℝ M) x₀ d d := by
      rw [bilinear_sum_castSucc_eq (fderiv ℝ (fderiv ℝ N) x₀) v,
        bilinear_sum_castSucc_eq (fderiv ℝ (fderiv ℝ M) x₀) v, ← Finset.sum_sub_distrib]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, A, emb]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    exact sub_nonneg.mpr hle

/-! ### 3. Páles–Zakaria Second-Order Sufficient Condition -/

private lemma eq_sum_castSucc_of_last_eq_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ)
    (hv : v ⟨n - 1, by omega⟩ = 0) :
    v = ∑ i : Fin (n - 1),
      v (Fin.castLE (Nat.sub_le n 1) i) • Pi.single (Fin.castLE (Nat.sub_le n 1) i) (1 : ℝ) := by
  let emb : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
  ext k
  rw [Finset.sum_apply]
  by_cases hk : k.val < n - 1
  · let k₀ : Fin (n - 1) := ⟨k.val, hk⟩
    have hk₀ : emb k₀ = k := Fin.ext rfl
    rw [← hk₀, Finset.sum_eq_single k₀]
    · simp [emb]
    · intro j _ hjk
      have hjne : emb j ≠ emb k₀ := fun h ↦ hjk (Fin.castLE_injective _ h)
      simp [emb, hjne]
    · intro hk₀_mem
      exact absurd (Finset.mem_univ k₀) hk₀_mem
  · have hklast : k = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hklast, hv]
    symm
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hjne : emb j ≠ ⟨n - 1, by omega⟩ := fun h ↦
      Nat.ne_of_lt j.isLt (congrArg Fin.val h)
    simp [emb, hjne]

private lemma norm_le_castSucc_of_last_eq_zero {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℝ)
    (hv : v ⟨n - 1, by omega⟩ = 0) :
    ‖v‖ ≤ ‖fun i : Fin (n - 1) ↦ v (Fin.castLE (Nat.sub_le n 1) i)‖ := by
  let u : Fin (n - 1) → ℝ := fun i ↦ v (Fin.castLE (Nat.sub_le n 1) i)
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun k ↦ ?_
  by_cases hk : k.val < n - 1
  · exact norm_le_pi_norm u ⟨k.val, hk⟩
  · have hklast : k = ⟨n - 1, by omega⟩ := Fin.ext (by simp; omega)
    rw [hklast, hv, norm_zero]
    exact norm_nonneg u

private lemma fderiv_two_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {N M : E → ℝ} {x₀ : E} (hN : ContDiffAt ℝ 2 N x₀) (hM : ContDiffAt ℝ 2 M x₀) :
    fderiv ℝ (fderiv ℝ (fun x ↦ N x - M x)) x₀ =
      fderiv ℝ (fderiv ℝ N) x₀ - fderiv ℝ (fderiv ℝ M) x₀ := by
  have hN1 : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ N z :=
    (hN.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hM1 : ∀ᶠ z in 𝓝 x₀, DifferentiableAt ℝ M z :=
    (hM.eventually (by simp)).mono fun _ hz ↦ hz.differentiableAt (by norm_num)
  have hN2 : DifferentiableAt ℝ (fderiv ℝ N) x₀ :=
    (hN.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hM2 : DifferentiableAt ℝ (fderiv ℝ M) x₀ :=
    (hM.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : fderiv ℝ (fun x ↦ N x - M x) =ᶠ[𝓝 x₀] fun x ↦ fderiv ℝ N x - fderiv ℝ M x := by
    filter_upwards [hN1, hM1] with z hNz hMz
    exact fderiv_fun_sub hNz hMz
  rw [hev.fderiv_eq]
  exact fderiv_fun_sub hN2 hM2

private lemma exists_hessian_coercive_on_hyperplane {n : ℕ} (hn : 2 ≤ n)
    {M N : (Fin n → ℝ) → ℝ} {y : ℝ}
    (hMC2 : ContDiffAt ℝ 2 M (fun _ : Fin n ↦ y))
    (hNC2 : ContDiffAt ℝ 2 N (fun _ : Fin n ↦ y))
    (hpos : Matrix.PosDef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1))) :
    ∃ c > 0, ∀ v : Fin n → ℝ, v ⟨n - 1, by omega⟩ = 0 →
      c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ (fun x ↦ N x - M x)) (fun _ ↦ y) v v := by
  let x₀ : Fin n → ℝ := fun _ ↦ y
  let emb : Fin (n - 1) → Fin n := Fin.castLE (Nat.sub_le n 1)
  let H : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ := fun i j ↦
    fderiv ℝ (fderiv ℝ N) x₀ (Pi.single (emb i) 1) (Pi.single (emb j) 1) -
    fderiv ℝ (fderiv ℝ M) x₀ (Pi.single (emb i) 1) (Pi.single (emb j) 1)
  let q : (Fin (n - 1) → ℝ) → ℝ := fun u ↦ star u ⬝ᵥ (H *ᵥ u)
  have hq_cont : Continuous q := by
    have hq_eq : q = fun u : Fin (n - 1) → ℝ ↦
        ∑ i : Fin (n - 1), ∑ j : Fin (n - 1), u i * (H i j * u j) := by
      ext u
      simp [q, dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [hq_eq]
    fun_prop
  have hSne : (Metric.sphere (0 : Fin (n - 1) → ℝ) 1).Nonempty := by
    let w : Fin (n - 1) → ℝ := fun _ ↦ 1
    have hw0 : w ≠ 0 := by
      intro h
      have h0 : w ⟨0, by omega⟩ = (0 : Fin (n - 1) → ℝ) ⟨0, by omega⟩ := congrFun h _
      norm_num [w] at h0
    exact ⟨‖w‖⁻¹ • w, by simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw0)]⟩
  obtain ⟨u₀, hu₀, hmin⟩ :=
    (isCompact_sphere (0 : Fin (n - 1) → ℝ) 1).exists_isMinOn hSne hq_cont.continuousOn
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by simp [h0] at hu₀
  have hc_pos : 0 < q u₀ := hpos.dotProduct_mulVec_pos hu₀_ne
  refine ⟨q u₀, hc_pos, fun v hv ↦ ?_⟩
  let u : Fin (n - 1) → ℝ := fun i ↦ v (emb i)
  have hcoerc_u : q u₀ * ‖u‖ ^ 2 ≤ q u := by
    by_cases hu : u = 0
    · rw [hu]
      simp [q, dotProduct]
    · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hle : q u₀ ≤ (‖u‖ ^ 2)⁻¹ * q u := by
        have h : q u₀ ≤ q (‖u‖⁻¹ • u) :=
          hmin (by simp [norm_smul, inv_mul_cancel₀ hnu.ne'])
        have hscale : q (‖u‖⁻¹ • u) = (‖u‖ ^ 2)⁻¹ * q u := by
          simp only [q, star_trivial, smul_eq_mul, Matrix.mulVec_smul,
            dotProduct_smul, smul_dotProduct]
          field_simp [hnu.ne']
        exact hscale ▸ h
      have hnu2 : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnu
      exact (mul_le_mul_of_nonneg_right hle hnu2.le).trans_eq (by field_simp [hnu2.ne'])
  have hnorm_le : q u₀ * ‖v‖ ^ 2 ≤ q u₀ * ‖u‖ ^ 2 := by
    have hvu := norm_le_castSucc_of_last_eq_zero hn v hv
    gcongr
  have hhess_eq : fderiv ℝ (fderiv ℝ (fun x ↦ N x - M x)) x₀ v v = q u := by
    have hv_eq := eq_sum_castSucc_of_last_eq_zero hn v hv
    rw [fderiv_two_sub hNC2 hMC2]
    simp only [sub_apply]
    conv_lhs =>
      arg 1
      rw [hv_eq]
    conv_lhs =>
      arg 2
      rw [hv_eq]
    rw [bilinear_sum_castSucc_eq (fderiv ℝ (fderiv ℝ N) x₀) u,
      bilinear_sum_castSucc_eq (fderiv ℝ (fderiv ℝ M) x₀) u, ← Finset.sum_sub_distrib]
    simp only [q, dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum, H, u, emb]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  exact hnorm_le.trans (hcoerc_u.trans_eq hhess_eq.symm)

private lemma exists_ball_sub_of_posDef {I : Set ℝ} (hI : IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {M N : (Fin n → ℝ) → ℝ}
    (hM : IsMeanOn I n M) (hN : IsMeanOn I n N)
    (hMC2 : ∀ y ∈ I, ContDiffAt ℝ 2 M (fun _ : Fin n ↦ y))
    (hNC2 : ∀ y ∈ I, ContDiffAt ℝ 2 N (fun _ : Fin n ↦ y))
    (hfirst : ∀ i : Fin n, ∀ y ∈ I,
      deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
        deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y)
    (hpos : ∀ y ∈ I, Matrix.PosDef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1)))
    {y : ℝ} (hy : y ∈ I) :
    ∃ r > 0, (∀ x ∈ Metric.ball (fun _ : Fin n ↦ y) r, ∀ i : Fin n, x i ∈ I) ∧
      ∀ x ∈ Metric.ball (fun _ : Fin n ↦ y) r, M x ≤ N x := by
  let Φ : (Fin n → ℝ) → ℝ := fun x ↦ N x - M x
  let d : ℝ → (Fin n → ℝ) := fun t _ ↦ t
  let lastIdx : Fin n := ⟨n - 1, by omega⟩
  have hΦC2 : ContDiffAt ℝ 2 Φ (d y) := (hNC2 y hy).sub (hMC2 y hy)
  obtain ⟨u, hu, hΦu⟩ : ∃ u ∈ 𝓝 (d y), ContDiffOn ℝ 2 Φ u :=
    hΦC2.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨W, hWu, hW_open, hdyW⟩ := mem_nhds_iff.mp hu
  have hΦW : ContDiffOn ℝ 2 Φ W := hΦu.mono hWu
  obtain ⟨c, hc_pos, hcoerc⟩ :=
    exists_hessian_coercive_on_hyperplane hn (hMC2 y hy) (hNC2 y hy) (hpos y hy)
  have hcont2 : ContinuousAt (fderiv ℝ (fderiv ℝ Φ)) (d y) :=
    ((hΦC2.fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0) (by norm_num)).continuousAt
  have hhess_nhds : {ξ : Fin n → ℝ |
      ‖fderiv ℝ (fderiv ℝ Φ) ξ - fderiv ℝ (fderiv ℝ Φ) (d y)‖ ≤ c / 2} ∈ 𝓝 (d y) := by
    obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousAt_iff (α := Fin n → ℝ)
      (β := (Fin n → ℝ) →L[ℝ] ((Fin n → ℝ) →L[ℝ] ℝ))).mp hcont2 (c / 2) (half_pos hc_pos)
    refine mem_nhds_iff.mpr ⟨Metric.ball (d y) δ, fun ξ hξ ↦ ?_, Metric.isOpen_ball,
      Metric.mem_ball_self hδ_pos⟩
    have h1 : ‖fderiv ℝ (fderiv ℝ Φ) ξ - fderiv ℝ (fderiv ℝ Φ) (d y)‖ =
        dist (fderiv ℝ (fderiv ℝ Φ) ξ) (fderiv ℝ (fderiv ℝ Φ) (d y)) :=
      (@dist_eq_norm _ ContinuousLinearMap.toSeminormedAddCommGroup _ _).symm
    change ‖fderiv ℝ (fderiv ℝ Φ) ξ - fderiv ℝ (fderiv ℝ Φ) (d y)‖ ≤ c / 2
    rw [h1]
    exact (hδ (Metric.mem_ball.mp hξ)).le
  let box : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ ↦ I)
  have hbox_open : IsOpen box := isOpen_set_pi Set.finite_univ fun _ _ ↦ hI.isOpen
  have hbox_nhds : box ∈ 𝓝 (d y) := hbox_open.mem_nhds fun _ _ ↦ hy
  obtain ⟨r, hr_pos, hr_sub⟩ :=
    Metric.mem_nhds_iff.mp (Filter.inter_mem (hW_open.mem_nhds hdyW)
      (Filter.inter_mem hbox_nhds hhess_nhds))
  refine ⟨r, hr_pos, fun x hx i ↦ (hr_sub hx).2.1 i (mem_univ i), fun x hx ↦ ?_⟩
  let z : Fin n → ℝ := d (x lastIdx)
  have hz_ball : z ∈ Metric.ball (d y) r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hle_norm : ‖z - d y‖ ≤ ‖x - d y‖ := by
      refine (pi_norm_le_iff_of_nonneg (norm_nonneg (x - d y))).mpr fun k ↦ ?_
      change ‖x lastIdx - y‖ ≤ ‖x - d y‖
      exact norm_le_pi_norm (x - d y) lastIdx
    exact hle_norm.trans_lt (dist_eq_norm x (d y) ▸ Metric.mem_ball.mp hx)
  have hseg : segment ℝ z x ⊆ Metric.ball (d y) r :=
    (convex_ball (d y) r).segment_subset hz_ball hx
  have hseg_W : segment ℝ z x ⊆ W := hseg.trans fun ξ hξ ↦ (hr_sub hξ).1
  have hseg_coerc : ∀ ξ ∈ segment ℝ z x,
      (c / 2) * ‖x - z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Φ) ξ (x - z) (x - z) := by
    intro ξ hξ
    have hξ_ball : ξ ∈ Metric.ball (d y) r := hseg hξ
    have hdiff_norm : ‖fderiv ℝ (fderiv ℝ Φ) (d y) - fderiv ℝ (fderiv ℝ Φ) ξ‖ ≤ c / 2 := by
      rw [← neg_sub (fderiv ℝ (fderiv ℝ Φ) ξ) (fderiv ℝ (fderiv ℝ Φ) (d y)),
        ContinuousLinearMap.opNorm_neg]
      exact (hr_sub hξ_ball).2.2
    let L := fderiv ℝ (fderiv ℝ Φ) (d y) - fderiv ℝ (fderiv ℝ Φ) ξ
    have hL_le : L (x - z) (x - z) ≤ (c / 2) * ‖x - z‖ ^ 2 := by
      calc L (x - z) (x - z)
          ≤ ‖L (x - z) (x - z)‖ := Real.le_norm_self _
        _ ≤ ‖L (x - z)‖ * ‖x - z‖ := (L (x - z)).le_opNorm (x - z)
        _ ≤ (‖L‖ * ‖x - z‖) * ‖x - z‖ :=
            mul_le_mul_of_nonneg_right (L.le_opNorm (x - z)) (norm_nonneg (x - z))
        _ = ‖L‖ * ‖x - z‖ ^ 2 := by ring
        _ ≤ (c / 2) * ‖x - z‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hdiff_norm (sq_nonneg ‖x - z‖)
    have hL_eq : L (x - z) (x - z) =
        fderiv ℝ (fderiv ℝ Φ) (d y) (x - z) (x - z) - fderiv ℝ (fderiv ℝ Φ) ξ (x - z) (x - z) :=
      rfl
    have hxz_last : (x - z) lastIdx = 0 := sub_self (x lastIdx)
    have hcoerc_xz : c * ‖x - z‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ Φ) (d y) (x - z) (x - z) :=
      hcoerc (x - z) hxz_last
    linarith
  have htaylor := Convex.quadratic_le_taylorRemainder_of_segment hW_open hΦW hseg_W hseg_coerc
  have hzI : x lastIdx ∈ I := (hr_sub hz_ball).2.1 lastIdx (mem_univ lastIdx)
  have hΦz : Φ z = 0 := by
    simp only [Φ, z, d, hN.apply_diag hzI, hM.apply_diag hzI, sub_self]
  have hDfΦz : fderiv ℝ Φ z = 0 := by
    have hΦz_diff : DifferentiableAt ℝ Φ z :=
      (hΦW.contDiffAt (hW_open.mem_nhds (hseg_W (left_mem_segment ℝ z x)))).differentiableAt
        (by norm_num)
    have hNz_diff : DifferentiableAt ℝ N z := (hNC2 (x lastIdx) hzI).differentiableAt (by norm_num)
    have hMz_diff : DifferentiableAt ℝ M z := (hMC2 (x lastIdx) hzI).differentiableAt (by norm_num)
    have hsingle : ∀ i : Fin n, fderiv ℝ Φ z (Pi.single i 1) = 0 := by
      intro i
      let γ : ℝ → (Fin n → ℝ) := fun t ↦ Function.update z i t
      have hγ_at : γ (x lastIdx) = z := Function.update_eq_self i z
      have hγ_deriv : HasDerivAt γ (Pi.single i (1 : ℝ)) (x lastIdx) := by
        have hfun : γ = fun t : ℝ ↦ z + (t - x lastIdx) • Pi.single i (1 : ℝ) := by
          ext t k
          exact congrFun (update_eq_add_smul_single z i t) k
        rw [hfun]
        simpa using (((hasDerivAt_id (x lastIdx)).sub_const (x lastIdx)).smul_const
          (Pi.single i (1 : ℝ))).const_add z
      have hΦ_deriv : HasDerivAt (fun t : ℝ ↦ Φ (γ t))
          (fderiv ℝ Φ z (Pi.single i 1)) (x lastIdx) := by
        have h1 : HasFDerivAt Φ (fderiv ℝ Φ z) (γ (x lastIdx)) := by
          rw [hγ_at]
          exact hΦz_diff.hasFDerivAt
        exact h1.comp_hasDerivAt (x lastIdx) hγ_deriv
      have hN_diff_t : DifferentiableAt ℝ (fun t : ℝ ↦ N (γ t)) (x lastIdx) := by
        have h1 : HasFDerivAt N (fderiv ℝ N z) (γ (x lastIdx)) := by
          rw [hγ_at]
          exact hNz_diff.hasFDerivAt
        exact (h1.comp_hasDerivAt (x lastIdx) hγ_deriv).differentiableAt
      have hM_diff_t : DifferentiableAt ℝ (fun t : ℝ ↦ M (γ t)) (x lastIdx) := by
        have h1 : HasFDerivAt M (fderiv ℝ M z) (γ (x lastIdx)) := by
          rw [hγ_at]
          exact hMz_diff.hasFDerivAt
        exact (h1.comp_hasDerivAt (x lastIdx) hγ_deriv).differentiableAt
      rw [← hΦ_deriv.deriv]
      change deriv (fun t : ℝ ↦ N (Function.update (fun _ ↦ x lastIdx) i t) -
        M (Function.update (fun _ ↦ x lastIdx) i t)) (x lastIdx) = 0
      have hsub : (fun t : ℝ ↦ N (Function.update (fun _ ↦ x lastIdx) i t) -
          M (Function.update (fun _ ↦ x lastIdx) i t)) =
          (fun t ↦ N (Function.update (fun _ ↦ x lastIdx) i t)) -
          (fun t ↦ M (Function.update (fun _ ↦ x lastIdx) i t)) := rfl
      rw [hsub, deriv_sub hN_diff_t hM_diff_t, hfirst i (x lastIdx) hzI, sub_self]
    ext h
    have hdecomp : h = ∑ i : Fin n, h i • Pi.single i (1 : ℝ) := by
      ext k
      simp [Finset.sum_apply, Pi.single_apply]
    nth_rw 1 [hdecomp]
    simp [map_sum, map_smul, hsingle]
  have hrem_eq : Convex.taylorRemainder Φ x z = N x - M x := by
    rw [Convex.taylorRemainder_def, hΦz, hDfΦz]
    simp [Φ]
  rw [hrem_eq] at htaylor
  have hnonneg : 0 ≤ ((c / 2) / 2) * ‖x - z‖ ^ 2 := by positivity
  linarith

/-- **Páles–Zakaria second-order sufficient condition**: if two `n`-variable means `M` and `N`
(`2 ≤ n`) on a nonempty open interval `I` are `C²` at every diagonal point `(y, …, y)` (`y ∈ I`),
their first-order partial derivatives coincide along the diagonal, and the `(n - 1) × (n - 1)`
leading principal submatrix of `D²N(y, …, y) - D²M(y, …, y)` is positive definite for every
`y ∈ I`, then `LocallySmallerOn I n M N`. -/
theorem locallySmallerOn_of_hessianSubmatrix_posDef {I : Set ℝ} (hI : IsOpenInterval I)
    {n : ℕ} (hn : 2 ≤ n) {M N : (Fin n → ℝ) → ℝ}
    (hM : IsMeanOn I n M) (hN : IsMeanOn I n N)
    (hMC2 : ∀ y ∈ I, ContDiffAt ℝ 2 M (fun _ : Fin n ↦ y))
    (hNC2 : ∀ y ∈ I, ContDiffAt ℝ 2 N (fun _ : Fin n ↦ y))
    (hfirst : ∀ i : Fin n, ∀ y ∈ I,
      deriv (fun t ↦ M (Function.update (fun _ ↦ y) i t)) y =
        deriv (fun t ↦ N (Function.update (fun _ ↦ y) i t)) y)
    (hpos : ∀ y ∈ I, Matrix.PosDef (fun i j : Fin (n - 1) ↦
      fderiv ℝ (fderiv ℝ N) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1) -
      fderiv ℝ (fderiv ℝ M) (fun _ ↦ y)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) i) 1)
        (Pi.single (Fin.castLE (Nat.sub_le n 1) j) 1))) :
    LocallySmallerOn I n M N := by
  have hex : ∀ y : ℝ, ∃ r : ℝ, 0 < r ∧
      (y ∈ I → (∀ x ∈ Metric.ball (fun _ : Fin n ↦ y) r, ∀ i : Fin n, x i ∈ I) ∧
        ∀ x ∈ Metric.ball (fun _ : Fin n ↦ y) r, M x ≤ N x) := by
    intro y
    by_cases hy : y ∈ I
    · obtain ⟨r, hr, hmem, hle⟩ :=
        exists_ball_sub_of_posDef hI hn hM hN hMC2 hNC2 hfirst hpos hy
      exact ⟨r, hr, fun _ ↦ ⟨hmem, hle⟩⟩
    · exact ⟨1, one_pos, fun hy' ↦ absurd hy' hy⟩
  choose r hr_pos hr_spec using hex
  refine ⟨⋃ y ∈ I, Metric.ball (fun _ : Fin n ↦ y) (r y),
    isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball, ?_, ?_, ?_⟩
  · intro x hx i
    obtain ⟨y, hy, hx_ball⟩ := mem_iUnion₂.mp hx
    exact (hr_spec y hy).1 x hx_ball i
  · intro y hy
    exact mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hr_pos y)⟩
  · intro x hx
    obtain ⟨y, hy, hx_ball⟩ := mem_iUnion₂.mp hx
    exact (hr_spec y hy).2 x hx_ball

end PaperLib.Real

namespace PaperLib.Matrix

/-! ### 4. Positive Definiteness of the Weighted Rank-One Diagonal Hessian -/

private lemma lagrange_weighted_sum_sq {m : ℕ} (a v : Fin m → ℝ) :
    (∑ j : Fin m, a j) * (∑ i : Fin m, a i * v i ^ 2) - (∑ i : Fin m, a i * v i) ^ 2 =
      (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m, a i * a j * (v i - v j) ^ 2 := by
  have hexpand : ∀ i j : Fin m, a i * a j * (v i - v j) ^ 2 =
      (a i * v i ^ 2) * a j - 2 * ((a i * v i) * (a j * v j)) + a i * (a j * v j ^ 2) := by
    intro i j
    ring
  simp_rw [hexpand, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.sum_mul]
  ring

/-- **Lagrange sum-of-squares positive definiteness**: for `2 ≤ n`, `α > 0`, and strictly positive
weights `w : Fin n → ℝ` with total weight `W = ∑ k, w k`, the `(n - 1) × (n - 1)` symmetric matrix
with `(i, j)` entry `α * (w i * (δᵢⱼ W - w j)) / W ^ 2` is strictly positive definite. -/
theorem posDef_bajraktarevicHessianDiff {n : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α)
    {w : Fin n → ℝ} (hw : ∀ k : Fin n, 0 < w k) :
    Matrix.PosDef (fun i j : Fin (n - 1) ↦
      α * (w (Fin.castLE (Nat.sub_le n 1) i) *
        ((if i = j then (∑ k : Fin n, w k) else 0) - w (Fin.castLE (Nat.sub_le n 1) j))) /
        (∑ k : Fin n, w k) ^ 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  let W : ℝ := ∑ k : Fin (m + 1), w k
  let emb : Fin m → Fin (m + 1) := Fin.castLE (Nat.sub_le (m + 1) 1)
  have hemb : emb = Fin.castSucc := by ext i; rfl
  let B : Matrix (Fin m) (Fin m) ℝ := fun i j ↦
    α * (w (emb i) * ((if i = j then W else 0) - w (emb j))) / W ^ 2
  have hW_split : W = (∑ i : Fin m, w (emb i)) + w (Fin.last m) := by
    rw [hemb]
    exact Fin.sum_univ_castSucc w
  have hW_pos : 0 < W := by
    have hnonneg : 0 ≤ ∑ i : Fin m, w (emb i) :=
      Finset.sum_nonneg fun i _ ↦ (hw (emb i)).le
    linarith [hw (Fin.last m)]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun v hv ↦ ?_
  · change B.IsHermitian
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp only [B]
    by_cases hij : i = j
    · subst hij; rfl
    · have hji : j ≠ i := Ne.symm hij
      simp only [hij, hji, ↓reduceIte]
      ring
  · have hquad_id : ∀ u : Fin m → ℝ, star u ⬝ᵥ (B *ᵥ u) =
        (α / W ^ 2) * (w (Fin.last m) * (∑ i : Fin m, w (emb i) * u i ^ 2) +
          (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
            w (emb i) * w (emb j) * (u i - u j) ^ 2) := by
      intro u
      have hterm : ∀ i j : Fin m, u i * (B i j * u j) = (α / W ^ 2) *
          ((if i = j then W * (w (emb i) * u i ^ 2) else 0) -
            (w (emb i) * u i) * (w (emb j) * u j)) := by
        intro i j
        by_cases hij : i = j
        · subst hij
          simp only [B, ↓reduceIte]
          ring
        · simp only [B, hij, ↓reduceIte]
          ring
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib]
      have hdiag : (∑ x : Fin m, ∑ x_1 : Fin m,
          if x = x_1 then W * (w (emb x) * u x ^ 2) else 0) =
          W * ∑ i : Fin m, w (emb i) * u i ^ 2 := by
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, ← Finset.mul_sum]
      have hoff : (∑ x : Fin m, ∑ x_1 : Fin m,
          (w (emb x) * u x) * (w (emb x_1) * u x_1)) =
          (∑ i : Fin m, w (emb i) * u i) ^ 2 := by
        rw [← Finset.sum_mul_sum, sq]
      rw [hdiag, hoff]
      conv_lhs =>
        arg 2
        arg 1
        rw [hW_split, add_comm]
      rw [add_mul, add_sub_assoc, lagrange_weighted_sum_sq (fun i : Fin m ↦ w (emb i)) u]
    change 0 < star v ⬝ᵥ (B *ᵥ v)
    rw [hquad_id v]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
    have hsingle_pos : 0 < w (emb i₀) * v i₀ ^ 2 :=
      mul_pos (hw (emb i₀)) (sq_pos_of_ne_zero hi₀)
    have hsum_pos : 0 < ∑ i : Fin m, w (emb i) * v i ^ 2 :=
      lt_of_lt_of_le hsingle_pos <| Finset.single_le_sum
        (fun i _ ↦ mul_nonneg (hw (emb i)).le (sq_nonneg (v i))) (Finset.mem_univ i₀)
    have hfirst_pos : 0 < w (Fin.last m) * ∑ i : Fin m, w (emb i) * v i ^ 2 :=
      mul_pos (hw (Fin.last m)) hsum_pos
    have hsecond_nonneg : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin m, ∑ j : Fin m,
        w (emb i) * w (emb j) * (v i - v j) ^ 2 := by
      refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      exact mul_nonneg (mul_nonneg (hw (emb i)).le (hw (emb j)).le) (sq_nonneg _)
    exact mul_pos (div_pos hα (sq_pos_of_pos hW_pos))
      (add_pos_of_pos_of_nonneg hfirst_pos hsecond_nonneg)

end PaperLib.Matrix
