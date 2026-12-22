module

public import PaperLib.LinearAlgebra.Matrix.JointSpectralRadius
public import PaperLib.LinearAlgebra.Matrix.StochasticChain.BackwardProd
public import Mathlib.Analysis.Convex.Hull

import PaperLib.LinearAlgebra.Matrix.JointSpectralConvergence
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Convex-Hull Invariance of the Joint Spectral Radius

Convexifying a bounded family `S` of finite real square matrices leaves both its finite-word
`L^∞` operator-norm suprema `Matrix.jointProductOpNormSup` and its Rota–Strang joint spectral
radius `Matrix.jointSpectralRadius` unchanged. Boundedness invariance (`isBounded_convexHull`)
comes directly from Mathlib; the word-product supremum invariance is established by multilinearity
of matrix multiplication via `LinearMap.mulLeft` and `LinearMap.mulRight` combined with
convexity of closed operator-norm balls. Consequently, all uniform exponential decay and
asymptotic convergence bounds for backward matrix products extend from `S` to arbitrary switching
sequences taking values in `convexHull ℝ S`.

## Main declarations

* `Matrix.list_ofFn_prod_mem_convexHull`: every length-`k` product of matrices in
  `convexHull ℝ S` lies in the convex hull of length-`k` products from `S`.
* `Matrix.jointProductOpNormSup_convexHull`:
  `jointProductOpNormSup (convexHull ℝ S) k = jointProductOpNormSup S k`.
* `Matrix.jointSpectralRadius_convexHull`, `Matrix.jointSpectralRadius_convexHull_finset`:
  `jointSpectralRadius (convexHull ℝ S) = jointSpectralRadius S` (and `Finset` specialization).
* `Matrix.hasJointSpectralFiniteness_convexHull`: the Lagarias–Wang finiteness property
  passes from `S` to `convexHull ℝ S`.
* `Matrix.norm_backwardProd_le_jointProductOpNormSup_of_mem_convexHull`,
  `Matrix.exists_backwardProd_norm_le_pow_of_mem_convexHull`,
  `Matrix.tendsto_backwardProd_zero_of_mem_convexHull`,
  `Matrix.jointSpectralRadius_lt_one_iff_forall_mem_convexHull_tendsto_backwardProd_zero`:
  backward-product norm bounds and convergence characterizations on `convexHull ℝ S`.

## References

* Donghwan Lee, *Spectral Analysis of Heavy-Ball Q-value Iteration*, arXiv:2607.22627 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Filter
open scoped Matrix Topology Matrix.Norms.Operator

namespace Matrix

open PaperLib.Matrix (backwardProd)

section ConvexInvariance

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Multilinear convex-hull containment for matrix words: every length-`k` product of matrices
drawn from `convexHull ℝ S` lies in the convex hull of all length-`k` products of matrices drawn
from `S`. -/
theorem list_ofFn_prod_mem_convexHull {S : Set (Matrix ι ι ℝ)} {k : ℕ}
    {f : Fin k → Matrix ι ι ℝ} (hf : ∀ r, f r ∈ convexHull ℝ S) :
    (List.ofFn f).prod ∈
      convexHull ℝ (Set.range fun g : Fin k → S ↦ (List.ofFn fun r ↦ (g r).val).prod) := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact subset_convexHull ℝ _ ⟨Fin.elim0, by simp⟩
  | succ k ih =>
    rw [List.ofFn_succ, List.prod_cons]
    let Wk : Set (Matrix ι ι ℝ) :=
      Set.range fun g : Fin k → S ↦ (List.ofFn fun r ↦ (g r).val).prod
    let Wk1 : Set (Matrix ι ι ℝ) :=
      Set.range fun g : Fin (k + 1) → S ↦ (List.ofFn fun r ↦ (g r).val).prod
    have hleft : ∀ B ∈ Wk, f 0 * B ∈ convexHull ℝ Wk1 := by
      rintro _ ⟨g, rfl⟩
      let L : Matrix ι ι ℝ →ₗ[ℝ] Matrix ι ι ℝ :=
        LinearMap.mulRight ℝ (List.ofFn fun r : Fin k ↦ (g r).val).prod
      have hconv : Convex ℝ (L ⁻¹' convexHull ℝ Wk1) :=
        (convex_convexHull ℝ Wk1).linear_preimage L
      have hsub : S ⊆ L ⁻¹' convexHull ℝ Wk1 := by
        intro A hA
        refine subset_convexHull ℝ Wk1 ⟨Fin.cons ⟨A, hA⟩ g, ?_⟩
        dsimp only
        rw [List.ofFn_succ, List.prod_cons]
        simp [L]
      exact convexHull_min hsub hconv (hf 0)
    have hconv2 : Convex ℝ ((LinearMap.mulLeft ℝ (f 0)) ⁻¹' convexHull ℝ Wk1) :=
      (convex_convexHull ℝ Wk1).linear_preimage (LinearMap.mulLeft ℝ (f 0))
    have hsub2 : Wk ⊆ (LinearMap.mulLeft ℝ (f 0)) ⁻¹' convexHull ℝ Wk1 :=
      fun B hB ↦ hleft B hB
    exact convexHull_min hsub2 hconv2 (ih fun r ↦ hf r.succ)

/-- Passing to the real convex hull preserves `Matrix.jointProductOpNormSup` at every word
length `k`. -/
theorem jointProductOpNormSup_convexHull (S : Set (Matrix ι ι ℝ)) (k : ℕ) :
    jointProductOpNormSup (convexHull ℝ S) k = jointProductOpNormSup S k := by
  by_cases hι : Nonempty ι
  · by_cases hSne : S.Nonempty
    · by_cases hS : Bornology.IsBounded S
      · have hCne : (convexHull ℝ S).Nonempty := convexHull_nonempty_iff.mpr hSne
        have hCbdd : Bornology.IsBounded (convexHull ℝ S) := isBounded_convexHull.mpr hS
        refine le_antisymm ?_ (jointProductOpNormSup_mono (subset_convexHull ℝ S) hCbdd k)
        rcases k.eq_zero_or_pos with rfl | hk
        · rw [jointProductOpNormSup_zero hCne hCbdd, jointProductOpNormSup_zero hSne hS]
        · obtain ⟨A₀, hA₀⟩ := hSne
          rw [jointProductOpNormSup_def]
          refine csSup_le ⟨‖(List.ofFn fun _ : Fin k ↦ A₀).prod‖,
            hι, hCne, hCbdd, fun _ ↦ A₀, fun _ ↦ subset_convexHull ℝ S hA₀, rfl⟩ ?_
          rintro _ ⟨_, _, _, f, hf, rfl⟩
          have hsub : (Set.range fun g : Fin k → S ↦ (List.ofFn fun r ↦ (g r).val).prod) ⊆
              Metric.closedBall (0 : Matrix ι ι ℝ) (jointProductOpNormSup S k) := by
            rintro _ ⟨g, rfl⟩
            rw [Metric.mem_closedBall, dist_zero_right]
            exact norm_list_prod_le_jointProductOpNormSup hS hk (fun r ↦ (g r).property)
          have hball : (List.ofFn f).prod ∈
              Metric.closedBall (0 : Matrix ι ι ℝ) (jointProductOpNormSup S k) :=
            convexHull_min hsub (convex_closedBall 0 (jointProductOpNormSup S k))
              (list_ofFn_prod_mem_convexHull hf)
          simpa [Metric.mem_closedBall, dist_zero_right] using hball
      · have hCb : ¬ Bornology.IsBounded (convexHull ℝ S) := by rwa [isBounded_convexHull]
        rw [jointProductOpNormSup_of_not_isBounded hCb, jointProductOpNormSup_of_not_isBounded hS]
    · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hSne
      rw [hS0, convexHull_empty, jointProductOpNormSup_empty]
  · have hem : IsEmpty ι := not_nonempty_iff.mp hι
    rw [jointProductOpNormSup_of_isEmpty, jointProductOpNormSup_of_isEmpty]

/-- The Rota–Strang joint spectral radius is invariant under taking the real convex hull. -/
@[simp]
theorem jointSpectralRadius_convexHull (S : Set (Matrix ι ι ℝ)) :
    jointSpectralRadius (convexHull ℝ S) = jointSpectralRadius S := by
  simp_rw [jointSpectralRadius_def, jointProductOpNormSup_convexHull]

/-- Specialization of `Matrix.jointSpectralRadius_convexHull` to a finite set of matrices. -/
theorem jointSpectralRadius_convexHull_finset (F : Finset (Matrix ι ι ℝ)) :
    jointSpectralRadius (convexHull ℝ (F : Set (Matrix ι ι ℝ))) =
      jointSpectralRadius (F : Set (Matrix ι ι ℝ)) :=
  jointSpectralRadius_convexHull (F : Set (Matrix ι ι ℝ))

/-- If `S` has the Lagarias–Wang finiteness property, then so does `convexHull ℝ S`. -/
theorem hasJointSpectralFiniteness_convexHull {S : Set (Matrix ι ι ℝ)}
    (hS : HasJointSpectralFiniteness S) : HasJointSpectralFiniteness (convexHull ℝ S) := by
  obtain ⟨k, hk, f, hf, heq⟩ := hS
  exact ⟨k, hk, f, fun r ↦ subset_convexHull ℝ S (hf r),
    heq.trans (jointSpectralRadius_convexHull S).symm⟩

end ConvexInvariance

section BackwardProdConvex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every positive-length backward product of matrices drawn from `convexHull ℝ S` has `L^∞`
operator norm at most `Matrix.jointProductOpNormSup S k`. -/
theorem norm_backwardProd_le_jointProductOpNormSup_of_mem_convexHull
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    {A : ℕ → Matrix ι ι ℝ} (hA : ∀ t, A t ∈ convexHull ℝ S)
    (t₀ : ℕ) {k : ℕ} (hk : 0 < k) :
    ‖backwardProd A (t₀ + k) t₀‖ ≤ jointProductOpNormSup S k := by
  calc ‖backwardProd A (t₀ + k) t₀‖
      ≤ jointProductOpNormSup (convexHull ℝ S) k :=
        norm_backwardProd_le_jointProductOpNormSup (isBounded_convexHull.mpr hS) hA t₀ hk
    _ = jointProductOpNormSup S k := jointProductOpNormSup_convexHull S k

/-- Uniform exponential bound for backward products taking values in `convexHull ℝ S` whenever
`S` is bounded and `Matrix.jointSpectralRadius S < δ` with `0 < δ`. -/
theorem exists_backwardProd_norm_le_pow_of_mem_convexHull
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S) {δ : ℝ}
    (hδ_gt : jointSpectralRadius S < δ) (hδ_pos : 0 < δ) :
    ∃ C > 0, ∀ A : ℕ → Matrix ι ι ℝ, (∀ t, A t ∈ convexHull ℝ S) → ∀ t : ℕ,
      ‖backwardProd A t 0‖ ≤ C * δ ^ t := by
  refine exists_backwardProd_norm_le_pow_of_jointSpectralRadius_lt
    (isBounded_convexHull.mpr hS) ?_ hδ_pos
  rwa [jointSpectralRadius_convexHull]

/-- If `S` is bounded and `Matrix.jointSpectralRadius S < 1`, then every infinite backward
product taking values in `convexHull ℝ S` converges to `0`. -/
theorem tendsto_backwardProd_zero_of_mem_convexHull
    {S : Set (Matrix ι ι ℝ)} (hS : Bornology.IsBounded S)
    (h1 : jointSpectralRadius S < 1) {A : ℕ → Matrix ι ι ℝ}
    (hA : ∀ t, A t ∈ convexHull ℝ S) :
    Tendsto (fun t ↦ backwardProd A t 0) atTop (𝓝 0) := by
  let δ : ℝ := (jointSpectralRadius S + 1) / 2
  have hjsr_nn : 0 ≤ jointSpectralRadius S := jointSpectralRadius_nonneg S
  have hδ_gt : jointSpectralRadius S < δ := by dsimp [δ]; linarith
  have hδ_lt1 : δ < 1 := by dsimp [δ]; linarith
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨C, _, hbound⟩ := exists_backwardProd_norm_le_pow_of_mem_convexHull hS hδ_gt hδ_pos
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  simp only [sub_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (hbound A hA) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hδ_pos.le hδ_lt1).const_mul C

/-- When `S` is compact, `Matrix.jointSpectralRadius S < 1` if and only if every infinite
backward product taking values in `convexHull ℝ S` converges to `0`. -/
theorem jointSpectralRadius_lt_one_iff_forall_mem_convexHull_tendsto_backwardProd_zero
    {S : Set (Matrix ι ι ℝ)} (hK : IsCompact S) :
    jointSpectralRadius S < 1 ↔
      ∀ A : ℕ → Matrix ι ι ℝ, (∀ t, A t ∈ convexHull ℝ S) →
        Tendsto (fun t ↦ backwardProd A t 0) atTop (𝓝 0) :=
  ⟨fun h _ hA ↦ tendsto_backwardProd_zero_of_mem_convexHull hK.isBounded h hA,
    fun h ↦ (jointSpectralRadius_lt_one_iff_forall_tendsto_backwardProd_zero hK).mpr
      fun A hA ↦ h A fun t ↦ subset_convexHull ℝ S (hA t)⟩

end BackwardProdConvex

end Matrix
