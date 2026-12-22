/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.Sobolev.Wkp.Basic

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Higher-Order Sobolev Trace Lifting via Hilbert-Space Embedding

This file constructs continuous linear trace-factoring right inverses on arbitrary-order Sobolev
spaces `Wkp volume Ω 2 k` for any continuous linear trace operator `T : Wkp volume Ω 2 k →L[ℝ] Y`.

Because `Wkp volume Ω 2 k` uses operator norms on higher derivatives (`IteratedGradient E j`), its
canonical Banach norm need not satisfy the parallelogram law for `k ≥ 2`. However, each finite-
dimensional target `IteratedGradient E j` is continuously linearly equivalent to Euclidean space, so
`Wkp volume Ω 2 k` embeds as a closed subspace of a Hilbert space (`L²(Ω) × ∏_j L²(Ω; ℝ^{d_j})`).
Taking the orthogonal projection onto the closed image of `ker T` inside this Hilbert space and
pulling back yields a continuous linear projection complement `E : Wkp →L[ℝ] Wkp` with
`T (E u) = T u` and `T u₁ = T u₂ → E u₁ = E u₂`.

## Main results

* `TauCeti.PDE.exists_wkp_trace_liftHigh`: for any open set `Ω`, order `k`, and continuous linear
  map `T : Wkp volume Ω 2 k →L[ℝ] Y`, there exists `L : Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 k`
  preserving `T` and depending only on `T u`.
-/

public section

noncomputable section

namespace TauCeti.PDE

open MeasureTheory TopologicalSpace Filter
open scoped Topology

section HilbertComplement

variable {X H Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- If a complete normed space `X` embeds into a Hilbert space `H` with lower norm bound
`c * ‖u‖ ≤ ‖ι u‖` (`c > 0`), then every continuous linear map `T : X →L[ℝ] Y` admits a continuous
linear endomorphism `L : X →L[ℝ] X` preserving `T` and factoring through `T`. -/
private theorem exists_continuousLinear_factor_of_hilbertEmbedding
    (ι : X →L[ℝ] H) {c : ℝ} (hc : 0 < c) (hι : ∀ u : X, c * ‖u‖ ≤ ‖ι u‖)
    (T : X →L[ℝ] Y) :
    ∃ L : X →L[ℝ] X, (∀ u : X, T (L u) = T u) ∧ (∀ u₁ u₂ : X, T u₁ = T u₂ → L u₁ = L u₂) := by
  have hι_inj : Function.Injective ι := by
    intro u v huv
    have h0 : c * ‖u - v‖ ≤ 0 := by
      have h1 := hι (u - v)
      rwa [map_sub, huv, sub_self, norm_zero] at h1
    have hnorm0 : ‖u - v‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right h0 hc) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
  let K : Submodule ℝ X := LinearMap.ker T.toLinearMap
  let K' : Submodule ℝ H := K.map ι.toLinearMap
  have hK'_closed : IsClosed (K' : Set H) := by
    refine IsSeqClosed.isClosed fun y z hy hlim ↦ ?_
    choose u huK huy using hy
    simp only [ContinuousLinearMap.coe_coe] at huy
    have hu_cauchy : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq (c * ε) (mul_pos hc hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hbd : c * ‖u m - u n‖ < c * ε := by
        calc
          c * ‖u m - u n‖ ≤ ‖ι (u m - u n)‖ := hι (u m - u n)
          _ = dist (y m) (y n) := by rw [map_sub, huy m, huy n, dist_eq_norm]
          _ < c * ε := hN m hm n hn
      exact lt_of_mul_lt_mul_left hbd hc.le
    obtain ⟨u₀, hu₀⟩ := cauchySeq_tendsto_of_complete hu_cauchy
    have hu₀_ker : u₀ ∈ K := by
      change T u₀ = 0
      have hTu : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (T u₀)) :=
        T.continuous.continuousAt.tendsto.comp hu₀
      have hT0 : Tendsto (fun n ↦ T (u n)) atTop (𝓝 (0 : Y)) := by
        have hconst : (fun n ↦ T (u n)) = fun _ ↦ (0 : Y) := funext fun n ↦ huK n
        rw [hconst]
        exact tendsto_const_nhds
      exact tendsto_nhds_unique hTu hT0
    have hy_lim : Tendsto y atTop (𝓝 (ι u₀)) := by
      have h1 : Tendsto (fun n ↦ ι (u n)) atTop (𝓝 (ι u₀)) :=
        ι.continuous.continuousAt.tendsto.comp hu₀
      simpa only [huy] using h1
    have hz : z = ι u₀ := tendsto_nhds_unique hlim hy_lim
    exact ⟨u₀, hu₀_ker, hz.symm⟩
  let K'c : ClosedSubmodule ℝ H := ⟨K', hK'_closed⟩
  let P : H →L[ℝ] H := K'c.toSubmodule.starProjection
  have hP_mem (v : H) : P v ∈ K' := K'c.toSubmodule.starProjection_apply_mem v
  have hP_id {v : H} (hv : v ∈ K') : P v = v :=
    Submodule.eq_starProjection_of_mem_of_inner_eq_zero hv fun w _ ↦ by
      rw [sub_self, inner_zero_left]
  let Q : X →L[ℝ] H := (ContinuousLinearMap.id ℝ H - P).comp ι
  have hQ_mem (u : X) : Q u ∈ LinearMap.range ι.toLinearMap := by
    have hPu : P (ι u) ∈ LinearMap.range ι.toLinearMap := by
      obtain ⟨v, _, hv⟩ := hP_mem (ι u)
      exact ⟨v, hv⟩
    exact Submodule.sub_mem _ ⟨u, rfl⟩ hPu
  let e : LinearMap.range ι.toLinearMap ≃ₗ[ℝ] X :=
    (LinearEquiv.ofInjective ι.toLinearMap hι_inj).symm
  have he_apply (y : LinearMap.range ι.toLinearMap) : ι (e y) = y.val := by
    have h1 := (LinearEquiv.ofInjective ι.toLinearMap hι_inj).apply_symm_apply y
    exact congrArg Subtype.val h1
  let invR : LinearMap.range ι.toLinearMap →L[ℝ] X :=
    e.toLinearMap.mkContinuous c⁻¹ fun y ↦ by
      have h1 := hι (e y)
      rw [he_apply y] at h1
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at h2
  let L : X →L[ℝ] X := invR.comp (Q.codRestrict (LinearMap.range ι.toLinearMap) hQ_mem)
  have hιL (u : X) : ι (L u) = ι u - P (ι u) := by
    change ι (e ⟨Q u, hQ_mem u⟩) = ι u - P (ι u)
    rw [he_apply]
    rfl
  refine ⟨L, fun u ↦ ?_, fun u₁ u₂ hT ↦ ?_⟩
  · have hdiff : ι (u - L u) = P (ι u) := by
      rw [map_sub, hιL u, sub_sub_cancel]
    obtain ⟨v, hvK, hv⟩ := hP_mem (ι u)
    have heq : u - L u = v := hι_inj (hdiff.trans hv.symm)
    have hsub0 : T u - T (L u) = 0 := by
      rw [← map_sub, heq]
      exact hvK
    exact (sub_eq_zero.mp hsub0).symm
  · have hker : u₁ - u₂ ∈ K := by
      change T (u₁ - u₂) = 0
      rw [map_sub, hT, sub_self]
    have hmem : ι (u₁ - u₂) ∈ K' := ⟨u₁ - u₂, hker, rfl⟩
    have hzero : ι (L (u₁ - u₂)) = 0 := by
      rw [hιL (u₁ - u₂), hP_id hmem, sub_self]
    have hL0 : L (u₁ - u₂) = 0 := hι_inj (hzero.trans (map_zero ι).symm)
    rw [map_sub, sub_eq_zero] at hL0
    exact hL0

end HilbertComplement

section WkpEmbedding

/-- Fixed continuous linear equivalence between `IteratedGradient E j` and Euclidean space. -/
private def iteratedGradEquiv (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (j : ℕ) :
    IteratedGradient E j ≃L[ℝ]
      EuclideanSpace ℝ (Fin (Module.finrank ℝ (IteratedGradient E j))) :=
  ((Module.finBasis ℝ (IteratedGradient E j)).equivFun.trans
    (WithLp.linearEquiv 2 ℝ (Fin (Module.finrank ℝ (IteratedGradient E j)) → ℝ)).symm
  ).toContinuousLinearEquiv

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- The `j`-th Euclideanized `L²` derivative space on `Ω`. -/
private abbrev WkpGradSpace (Ω : Opens E) (j : ℕ) : Type _ :=
  Lp (EuclideanSpace ℝ (Fin (Module.finrank ℝ (IteratedGradient E j)))) 2
    ((volume : Measure E).restrict (Ω : Set E))

/-- The ambient Hilbert space into which `Wkp volume Ω 2 k` embeds. -/
private abbrev WkpTotalHilbert (Ω : Opens E) (k : ℕ) : Type _ :=
  WithLp 2 (Lp ℝ 2 ((volume : Measure E).restrict (Ω : Set E)) ×
    PiLp 2 (fun j : Fin k ↦ WkpGradSpace Ω j.val))

/-- The continuous projection extracting the `j`-th iterated weak gradient (`0 ≤ j < k`) from
`Wkp volume Ω 2 k`. -/
private def wkpGradAt (Ω : Opens E) :
    ∀ (k : ℕ) (j : Fin k), Wkp (volume : Measure E) Ω 2 k →L[ℝ]
      Lp (IteratedGradient E j.val) 2 ((volume : Measure E).restrict (Ω : Set E))
  | 0, j => Fin.elim0 j
  | k + 1, j =>
      Fin.lastCases (Wkp.iteratedGradientL k)
        (fun i ↦ (wkpGradAt Ω k i).comp (Wkp.lowerOrderL k)) j

private theorem wkp_norm_sq_eq_value_add_sum (Ω : Opens E) :
    ∀ (k : ℕ) (u : Wkp (volume : Measure E) Ω 2 k),
      ‖u‖ ^ 2 = ‖Wkp.value k u‖ ^ 2 + ∑ j : Fin k, ‖wkpGradAt Ω k j u‖ ^ 2
  | 0, u => by simp [Wkp.value_zero]
  | k + 1, u => by
      rw [Wkp.norm_sq_eq_norm_lowerOrder_sq_add_norm_iteratedGradient_sq k u,
        wkp_norm_sq_eq_value_add_sum Ω k (Wkp.lowerOrder k u),
        Wkp.value_succ, Fin.sum_univ_castSucc]
      have hcast (i : Fin k) :
          wkpGradAt Ω (k + 1) i.castSucc u = wkpGradAt Ω k i (Wkp.lowerOrder k u) := by
        simp only [wkpGradAt, Fin.lastCases_castSucc, ContinuousLinearMap.comp_apply]
        rw [Wkp.lowerOrderL_apply]
      have hlast :
          wkpGradAt Ω (k + 1) (Fin.last k) u = Wkp.iteratedGradient k u := by
        simp only [wkpGradAt, Fin.lastCases_last]
        exact Wkp.iteratedGradientL_apply k u
      simp only [hcast, hlast]
      ring

/-- Continuous linear embedding of `Wkp volume Ω 2 k` into `WkpTotalHilbert Ω k`. -/
private def wkpToHilbert (Ω : Opens E) (k : ℕ) :
    Wkp (volume : Measure E) Ω 2 k →L[ℝ] WkpTotalHilbert Ω k :=
  let gradComp (j : Fin k) : Wkp (volume : Measure E) Ω 2 k →L[ℝ] WkpGradSpace Ω j.val :=
    ((iteratedGradEquiv E j.val).toContinuousLinearMap.compLpL 2
      ((volume : Measure E).restrict (Ω : Set E))).comp (wkpGradAt Ω k j)
  let ePi := PiLp.continuousLinearEquiv 2 ℝ (fun j : Fin k ↦ WkpGradSpace Ω j.val)
  let gradPi : Wkp (volume : Measure E) Ω 2 k →L[ℝ] PiLp 2 (fun j : Fin k ↦ WkpGradSpace Ω j.val) :=
    ePi.symm.toContinuousLinearMap.comp (ContinuousLinearMap.pi gradComp)
  (WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp
    ((Wkp.valueL k).prod gradPi)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
private theorem norm_le_compLpL_equiv {F G : Type*} {μ : Measure E}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (e : F ≃L[ℝ] G) (f : Lp F 2 μ) :
    ‖f‖ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap.compLpL 2 μ f‖ := by
  have hcomp : e.symm.toContinuousLinearMap.compLpL 2 μ (e.toContinuousLinearMap.compLpL 2 μ f) =
      f := by
    refine Lp.ext ?_
    filter_upwards [e.symm.toContinuousLinearMap.coeFn_compLpL
        (e.toContinuousLinearMap.compLpL 2 μ f),
      e.toContinuousLinearMap.coeFn_compLpL f] with x hx1 hx2
    rw [hx1, hx2]
    exact e.symm_apply_apply (f x)
  calc
    ‖f‖ = ‖e.symm.toContinuousLinearMap.compLpL 2 μ (e.toContinuousLinearMap.compLpL 2 μ f)‖ := by
          rw [hcomp]
    _ ≤ ‖e.symm.toContinuousLinearMap.compLpL 2 μ‖ * ‖e.toContinuousLinearMap.compLpL 2 μ f‖ :=
          (e.symm.toContinuousLinearMap.compLpL 2 μ).le_opNorm _
    _ ≤ ‖e.symm.toContinuousLinearMap‖ * ‖e.toContinuousLinearMap.compLpL 2 μ f‖ :=
          mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compLpL_le _) (norm_nonneg _)

/-- For any open set `Ω`, order `k`, and continuous linear map `T : Wkp volume Ω 2 k →L[ℝ] Y`,
there exists a continuous linear operator `L : Wkp volume Ω 2 k →L[ℝ] Wkp volume Ω 2 k` preserving
`T` and depending only on `T u`. -/
theorem exists_wkp_trace_liftHigh {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (Ω : Opens E) (k : ℕ) (T : Wkp (volume : Measure E) Ω 2 k →L[ℝ] Y) :
    ∃ L : Wkp (volume : Measure E) Ω 2 k →L[ℝ] Wkp (volume : Measure E) Ω 2 k,
      (∀ u, T (L u) = T u) ∧ (∀ u₁ u₂, T u₁ = T u₂ → L u₁ = L u₂) := by
  let M : ℝ := 1 + ∑ j : Fin k, ‖(iteratedGradEquiv E j.val).symm.toContinuousLinearMap‖ ^ 2
  have hsum_nn : 0 ≤ ∑ j : Fin k, ‖(iteratedGradEquiv E j.val).symm.toContinuousLinearMap‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hM_ge_one : 1 ≤ M := by linarith
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge_one
  have hc_pos : 0 < (Real.sqrt M)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hM_pos)
  refine exists_continuousLinear_factor_of_hilbertEmbedding (wkpToHilbert Ω k) hc_pos (fun u ↦ ?_) T
  have hnorm_sq :
      ‖wkpToHilbert Ω k u‖ ^ 2 =
        ‖Wkp.value k u‖ ^ 2 +
          ∑ j : Fin k, ‖(iteratedGradEquiv E j.val).toContinuousLinearMap.compLpL 2
            ((volume : Measure E).restrict (Ω : Set E)) (wkpGradAt Ω k j u)‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    simp only [wkpToHilbert, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearEquiv.coe_coe, WithLp.prodContinuousLinearEquiv_symm_apply,
      WithLp.toLp_fst, WithLp.toLp_snd, PiLp.continuousLinearEquiv_symm_apply,
      PiLp.norm_sq_eq_of_L2, ContinuousLinearMap.pi_apply, Wkp.valueL_apply]
  have hbd_sq : ‖u‖ ^ 2 ≤ M * ‖wkpToHilbert Ω k u‖ ^ 2 := by
    rw [wkp_norm_sq_eq_value_add_sum Ω k u, hnorm_sq, mul_add, Finset.mul_sum]
    refine add_le_add ?_ (Finset.sum_le_sum fun j _ ↦ ?_)
    · exact le_mul_of_one_le_left (sq_nonneg _) hM_ge_one
    · have h1 := norm_le_compLpL_equiv (iteratedGradEquiv E j.val) (wkpGradAt Ω k j u)
      have h2 : ‖wkpGradAt Ω k j u‖ ^ 2 ≤
          ‖(iteratedGradEquiv E j.val).symm.toContinuousLinearMap‖ ^ 2 *
            ‖(iteratedGradEquiv E j.val).toContinuousLinearMap.compLpL 2
              ((volume : Measure E).restrict (Ω : Set E)) (wkpGradAt Ω k j u)‖ ^ 2 := by
        calc
          ‖wkpGradAt Ω k j u‖ ^ 2
              ≤ (‖(iteratedGradEquiv E j.val).symm.toContinuousLinearMap‖ *
                  ‖(iteratedGradEquiv E j.val).toContinuousLinearMap.compLpL 2
                    ((volume : Measure E).restrict (Ω : Set E)) (wkpGradAt Ω k j u)‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = _ := mul_pow _ _ 2
      have hMj : ‖(iteratedGradEquiv E j.val).symm.toContinuousLinearMap‖ ^ 2 ≤ M := by
        have hle := Finset.single_le_sum
          (f := fun i : Fin k ↦ ‖(iteratedGradEquiv E i.val).symm.toContinuousLinearMap‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
        linarith
      exact h2.trans (mul_le_mul_of_nonneg_right hMj (sq_nonneg _))
  have hsq_le : ((Real.sqrt M)⁻¹ * ‖u‖) ^ 2 ≤ ‖wkpToHilbert Ω k u‖ ^ 2 := by
    rw [mul_pow, inv_pow, Real.sq_sqrt hM_pos.le]
    have hmul := mul_le_mul_of_nonneg_left hbd_sq (inv_nonneg.mpr hM_pos.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hM_pos.ne', one_mul] at hmul
  exact le_of_sq_le_sq hsq_le (norm_nonneg _)

end WkpEmbedding

end TauCeti.PDE
