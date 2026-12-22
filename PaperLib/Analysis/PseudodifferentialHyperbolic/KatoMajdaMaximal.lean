/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaApriori

/-!
# Maximal Solution, Uniqueness, and Kato–Majda Continuation Criterion

This module finishes the proof of the Kato–Majda local well-posedness and continuation criterion
for smooth quasilinear Friedrichs symmetric hyperbolic systems (`s > d / 2 + 1`):

* `TauCeti.km_compact_range_on_Icc`: for any `U ∈ C([0, T₁]; H^s)` taking pointwise values in an
  open domain `𝒪 ∋ 0`, the closure of `{kmRep (U t) x | t ∈ [0, T₁], x ∈ ℝ^d}` is compact and
  contained in `𝒪`.
* `TauCeti.exists_km_maximal_solution`: constructs the maximal lifespan `Tstar ∈ (0, ∞]` and
  maximal classical `H^s` solution `(U, dtU)` on `[0, Tstar)`, proves uniqueness on every `[0, T')`
  (`0 < T' ≤ Tstar`), and establishes the Kato–Majda blow-up/continuation alternative via the tame
  a priori `H^s` bound (`exists_km_apriori_hs_bound`) and backward `L²` uniqueness
  (`exists_km_l2_diff_estimate` applied to `S.timeReverse`).
-/

open MeasureTheory Filter Topology Real BesselPotentialSpace
open scoped Matrix ComplexConjugate InnerProductSpace FourierTransform
  BesselPotentialSpace ZeroAtInfty SchwartzMap

public section

namespace TauCeti

section CompactRangeAndUniqueness

variable {d M : ℕ}

/-- Compactness of the closed image of `kmRep hs0 (U t) x` over `[0, T₁] × ℝ^d` when
`U ∈ C([0, T₁]; H^s)` takes values in an open set `𝒪 ∋ 0`. -/
theorem km_compact_range_on_Icc {𝒪 : Set (Fin M → ℂ)} (h0_mem : (0 : Fin M → ℂ) ∈ 𝒪)
    {s T₁ : ℝ} (hs0 : (d : ℝ) / 2 < s) (_hT₁ : 0 ≤ T₁)
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)} (hU_cont : ContinuousOn U (Set.Icc 0 T₁))
    (hU_mem : ∀ t ∈ Set.Icc 0 T₁, ∀ x : CoordinateSpace d, kmRep hs0 (U t) x ∈ 𝒪) :
    ∃ K : Set (Fin M → ℂ), IsCompact K ∧ K ⊆ 𝒪 ∧
      ∀ t ∈ Set.Icc 0 T₁, ∀ x : CoordinateSpace d, kmRep hs0 (U t) x ∈ K := by
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  let img : Set (Fin M → ℂ) :=
    {w | ∃ t ∈ Set.Icc 0 T₁, ∃ x : CoordinateSpace d, kmRep hs0 (U t) x = w}
  refine ⟨closure img, ?_, ?_, fun t ht x ↦ subset_closure ⟨t, ht, x, rfl⟩⟩
  · obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_cont
    set R' : ℝ := max R 0
    have hR'_nn : 0 ≤ R' := le_max_right _ _
    have hsub_ball : img ⊆ Metric.closedBall (0 : Fin M → ℂ)
        (‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hs'‖ * R') := by
      rintro w ⟨t, ht, x, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right,
        pi_norm_le_iff_of_nonneg (mul_nonneg (norm_nonneg _) hR'_nn)]
      intro α
      have h1 : ‖toZeroAtInftyCLM hs' (U t α) x‖ ≤ ‖toZeroAtInftyCLM hs' (U t α)‖ :=
        ((toZeroAtInftyCLM hs' (U t α)).toBCF.norm_coe_le_norm x).trans_eq
          (toZeroAtInftyCLM hs' (U t α)).norm_toBCF_eq_norm
      have h2 : ‖toZeroAtInftyCLM hs' (U t α)‖ ≤ ‖toZeroAtInftyCLM hs'‖ * ‖U t α‖ :=
        (toZeroAtInftyCLM hs').le_opNorm (U t α)
      have h3 : ‖U t α‖ ≤ R' := ((norm_le_pi_norm (U t) α).trans (hR t ht)).trans (le_max_left _ _)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _)))
    exact (isCompact_closedBall (0 : Fin M → ℂ) _).of_isClosed_subset isClosed_closure
      (closure_minimal hsub_ball Metric.isClosed_closedBall)
  · intro w hw
    obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hw
    choose t ht x htx using hu_mem
    obtain ⟨t₀, ht₀, φ, hφ, ht_tend⟩ := isCompact_Icc.tendsto_subseq ht
    have hU_tend : Tendsto (fun k ↦ U (t (φ k))) atTop (𝓝 (U t₀)) :=
      (hU_cont t₀ ht₀).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
        (t ∘ φ) ht_tend (Eventually.of_forall fun k ↦ ht (φ k)))
    have hc0_tend (α : Fin M) : Tendsto (fun k ↦ toZeroAtInftyCLM hs' (U (t (φ k)) α))
        atTop (𝓝 (toZeroAtInftyCLM hs' (U t₀ α))) :=
      ((toZeroAtInftyCLM hs').continuous.tendsto _).comp
        ((continuous_apply α).continuousAt.tendsto.comp hU_tend)
    by_cases hbd : ∃ B : ℝ, ∃ᶠ k in atTop, ‖x (φ k)‖ ≤ B
    · obtain ⟨B, hfreq⟩ := hbd
      obtain ⟨ψ, hψ, hx_bd⟩ := Filter.extraction_of_frequently_atTop hfreq
      have hx_mem (m : ℕ) : x (φ (ψ m)) ∈ Metric.closedBall (0 : CoordinateSpace d) B := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hx_bd m
      obtain ⟨x₀, -, θ, hθ, hx_tend⟩ :=
        (isCompact_closedBall (0 : CoordinateSpace d) B).tendsto_subseq hx_mem
      have hcomp_mono : StrictMono (φ ∘ ψ ∘ θ) := hφ.comp (hψ.comp hθ)
      have hlim_w : Tendsto (fun m ↦ u (φ (ψ (θ m)))) atTop (𝓝 w) :=
        hu_tend.comp hcomp_mono.tendsto_atTop
      have hlim_pt : Tendsto (fun m ↦ kmRep hs0 (U (t (φ (ψ (θ m))))) (x (φ (ψ (θ m)))))
          atTop (𝓝 (kmRep hs0 (U t₀) x₀)) := by
        rw [tendsto_pi_nhds]
        intro α
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hc0_sub := (tendsto_iff_norm_sub_tendsto_zero.mp (hc0_tend α)).comp
          (hψ.comp hθ).tendsto_atTop
        have hx_sub := tendsto_iff_norm_sub_tendsto_zero.mp
          (((toZeroAtInftyCLM hs' (U t₀ α)).continuous.tendsto x₀).comp hx_tend)
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (by simpa only [add_zero] using hc0_sub.add hx_sub)
        have htri : kmRep hs0 (U (t (φ (ψ (θ m))))) (x (φ (ψ (θ m)))) α -
              kmRep hs0 (U t₀) x₀ α =
            (toZeroAtInftyCLM hs' (U (t (φ (ψ (θ m)))) α) - toZeroAtInftyCLM hs' (U t₀ α))
              (x (φ (ψ (θ m)))) +
            (toZeroAtInftyCLM hs' (U t₀ α) (x (φ (ψ (θ m)))) -
              toZeroAtInftyCLM hs' (U t₀ α) x₀) := by
          simp only [kmRep_apply, FunLike.coe_sub, Pi.sub_apply]; ring
        rw [htri]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact ((toZeroAtInftyCLM hs' (U (t (φ (ψ (θ m)))) α) -
          toZeroAtInftyCLM hs' (U t₀ α)).toBCF.norm_coe_le_norm _).trans_eq
          (toZeroAtInftyCLM hs' (U (t (φ (ψ (θ m)))) α) -
            toZeroAtInftyCLM hs' (U t₀ α)).norm_toBCF_eq_norm
      have hlim_pt' : Tendsto (fun m ↦ u (φ (ψ (θ m)))) atTop (𝓝 (kmRep hs0 (U t₀) x₀)) :=
        hlim_pt.congr fun m ↦ htx (φ (ψ (θ m)))
      rw [tendsto_nhds_unique hlim_w hlim_pt']
      exact hU_mem t₀ ht₀ x₀
    · push Not at hbd
      have hnorm_gt (B : ℝ) : ∀ᶠ k in atTop, B < ‖x (φ k)‖ := by
        simpa only [Filter.not_frequently, not_le] using hbd B
      have hlim_w : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 w) := hu_tend.comp hφ.tendsto_atTop
      have hlim_0 : Tendsto (fun k ↦ kmRep hs0 (U (t (φ k))) (x (φ k))) atTop (𝓝 0) := by
        rw [tendsto_pi_nhds]
        intro α
        rw [Pi.zero_apply, tendsto_iff_norm_sub_tendsto_zero]
        have hc0_sub := tendsto_iff_norm_sub_tendsto_zero.mp (hc0_tend α)
        have hinf : Tendsto (fun k ↦ ‖toZeroAtInftyCLM hs' (U t₀ α) (x (φ k))‖) atTop (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro ε hε
          obtain ⟨Kc, hKc, hKc_sub⟩ := Filter.mem_cocompact.mp
            ((toZeroAtInftyCLM hs' (U t₀ α)).zero_at_infty' (Metric.ball_mem_nhds 0 hε))
          obtain ⟨B, hB⟩ := hKc.isBounded.subset_closedBall (0 : CoordinateSpace d)
          filter_upwards [hnorm_gt B] with k hk
          have hnot : x (φ k) ∉ Kc := fun hmem ↦ by
            have hle : ‖x (φ k)‖ ≤ B := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hB hmem
            linarith
          have hlt : ‖toZeroAtInftyCLM hs' (U t₀ α) (x (φ k))‖ < ε := by
            simpa [Metric.mem_ball, dist_zero_right] using hKc_sub hnot
          simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hlt
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
          (by simpa only [add_zero] using hc0_sub.add hinf)
        rw [sub_zero]
        have htri : kmRep hs0 (U (t (φ k))) (x (φ k)) α =
            (toZeroAtInftyCLM hs' (U (t (φ k)) α) - toZeroAtInftyCLM hs' (U t₀ α)) (x (φ k)) +
            toZeroAtInftyCLM hs' (U t₀ α) (x (φ k)) := by
          simp only [kmRep_apply, FunLike.coe_sub, Pi.sub_apply]; ring
        rw [htri]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        exact ((toZeroAtInftyCLM hs' (U (t (φ k)) α) -
          toZeroAtInftyCLM hs' (U t₀ α)).toBCF.norm_coe_le_norm _).trans_eq
          (toZeroAtInftyCLM hs' (U (t (φ k)) α) - toZeroAtInftyCLM hs' (U t₀ α)).norm_toBCF_eq_norm
      have hlim_0' : Tendsto (fun k ↦ u (φ k)) atTop (𝓝 0) := hlim_0.congr fun k ↦ htx (φ k)
      rw [tendsto_nhds_unique hlim_w hlim_0']
      exact h0_mem

/-- Classical `H^s` solution `(U, dtU)` of the quasilinear system on `[0, T]` (`0 < T`). -/
private def KmSolIcc (𝒪 : Set (Fin M → ℂ))
    (𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
    (𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ)
    (ℱ : (Fin M → ℂ) → (Fin M → ℂ)) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) (T : ℝ)
    (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
    (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) : Prop :=
  0 < T ∧ U 0 = U₀ ∧
  ContinuousOn U (Set.Icc 0 T) ∧ ContinuousOn dtU (Set.Icc 0 T) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ α,
    HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
      (dtU t α) (Set.Icc 0 T) t) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x, kmRep (by linarith) (U t) x ∈ 𝒪) ∧
  (∀ t ∈ Set.Icc 0 T, ∀ x α,
    (∑ β, 𝒜₀ (kmRep (by linarith) (U t) x) α β * kmRep (by linarith) (dtU t) x β) +
      (∑ j, ∑ β, 𝒜 j (kmRep (by linarith) (U t) x) α β *
        fderiv ℝ (fun y ↦ kmRep (by linarith) (U t) y β) x (EuclideanSpace.single j (1 : ℝ))) =
      ℱ (kmRep (by linarith) (U t) x) α)

/-- Uniqueness of both `U` and `dtU` on `[0, min T₁ T₂]` for any two `KmSolIcc` solutions with
the same initial data `U₀`. -/
private theorem km_icc_unique {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)} {T₁ T₂ : ℝ}
    {U V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU dtV : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hU : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T₁ U dtU) (hV : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T₂ V dtV) :
    (∀ t ∈ Set.Icc 0 (min T₁ T₂), U t = V t) ∧
    (∀ t ∈ Set.Icc 0 (min T₁ T₂), dtU t = dtV t) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  set T : ℝ := min T₁ T₂
  have hT_pos : 0 < T := lt_min hU.1 hV.1
  have hsub1 : Set.Icc 0 T ⊆ Set.Icc 0 T₁ := Set.Icc_subset_Icc_right (min_le_left _ _)
  have hsub2 : Set.Icc 0 T ⊆ Set.Icc 0 T₂ := Set.Icc_subset_Icc_right (min_le_right _ _)
  obtain ⟨K₁, hK₁, hK₁_sub, hU_K₁⟩ := km_compact_range_on_Icc hSys.2.1
    hs0 hT_pos.le (hU.2.2.1.mono hsub1) (fun t ht x ↦ hU.2.2.2.2.2.1 t (hsub1 ht) x)
  obtain ⟨K₂, hK₂, hK₂_sub, hV_K₂⟩ := km_compact_range_on_Icc hSys.2.1
    hs0 hT_pos.le (hV.2.2.1.mono hsub2) (fun t ht x ↦ hV.2.2.2.2.2.1 t (hsub2 ht) x)
  obtain ⟨S, hS_eq⟩ := exists_kmGlobalCoeff hSys (hK₁.union hK₂) (Set.union_subset hK₁_sub hK₂_sub)
  have hpde_U (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∀ α, kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)))
          (dtU t) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)) α -
        kmMollFluxSub1 S hs 0 (U t) α := by
    rw [km_pointwise_pde_iff_hsub1 S hs (U t) (dtU t)]
    intro x α
    obtain ⟨hA0, hA, hF⟩ := hS_eq (kmRep hs0 (U t) x) (Or.inl (hU_K₁ t ht x))
    simpa only [hA0, hA, hF] using hU.2.2.2.2.2.2 t (hsub1 ht) x α
  have hpde_V (t : ℝ) (ht : t ∈ Set.Icc 0 T) :
      ∀ α, kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (V t β)))
          (dtV t) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (V t β)) α -
        kmMollFluxSub1 S hs 0 (V t) α := by
    rw [km_pointwise_pde_iff_hsub1 S hs (V t) (dtV t)]
    intro x α
    obtain ⟨hA0, hA, hF⟩ := hS_eq (kmRep hs0 (V t) x) (Or.inr (hV_K₂ t ht x))
    simpa only [hA0, hA, hF] using hV.2.2.2.2.2.2 t (hsub2 ht) x α
  have hU_eq : ∀ t ∈ Set.Icc 0 T, U t = V t := km_global_unique S hs
    (hU.2.2.1.mono hsub1) (hV.2.2.1.mono hsub2) (hU.2.1.trans hV.2.1.symm)
    (fun t ht α ↦ (hU.2.2.2.2.1 t (hsub1 ht) α).mono hsub1)
    (fun t ht α ↦ (hV.2.2.2.2.1 t (hsub2 ht) α).mono hsub2) hpde_U hpde_V
  refine ⟨hU_eq, fun t ht ↦ funext fun α ↦ ?_⟩
  have hd1 : HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (V τ α))
      (dtU t α) (Set.Icc 0 T) t :=
    ((hU.2.2.2.2.1 t (hsub1 ht) α).mono hsub1).congr
      (fun τ hτ ↦ by rw [hU_eq τ hτ]) (by rw [hU_eq t ht])
  have hd2 := (hV.2.2.2.2.1 t (hsub2 ht) α).mono hsub2
  exact UniqueDiffWithinAt.eq_deriv _ (uniqueDiffOn_Icc hT_pos t ht) hd1 hd2

/-- Equivalence between the `H^{s - 1}` PDE of `S` for `(U, dU)` and that of `S.timeReverse` for
`(U, -dU)`. -/
private theorem km_timeReverse_pde_iff (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
    (dU : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) :
    (∀ α, kmApplyMatBessel (by linarith) S.a0Const
        (kmMatBessel₀ S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)))
        dU α =
      kmVecBesselF S (by linarith) (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
      kmMollFluxSub1 S hs 0 U α) ↔
    (∀ α, kmApplyMatBessel (by linarith) S.timeReverse.a0Const
        (kmMatBessel₀ S.timeReverse (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β))) (-dU) α =
      kmVecBesselF S.timeReverse (by linarith)
        (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
      kmMollFluxSub1 S.timeReverse hs 0 U α) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  rw [km_pointwise_pde_iff_hsub1 S hs U dU, km_pointwise_pde_iff_hsub1 S.timeReverse hs U (-dU)]
  have hmat0 (w : Fin M → ℂ) (α β : Fin M) : S.timeReverse.mat₀ w α β = S.mat₀ w α β := by
    simp [KmGlobalCoeff.mat₀_apply]
  have hmat (j : Fin d) (w : Fin M → ℂ) (α β : Fin M) :
      S.timeReverse.mat j w α β = -S.mat j w α β := by
    simp [KmGlobalCoeff.mat_apply]; ring
  have hvec (w : Fin M → ℂ) (α : Fin M) : S.timeReverse.vecF w α = -S.vecF w α := by
    simp [KmGlobalCoeff.vecF_apply]
  have hneg (x : CoordinateSpace d) (β : Fin M) :
      kmRep hs1 (-dU) x β = -kmRep hs1 dU x β := by
    simp only [kmRep_apply, Pi.neg_apply, map_neg, FunLike.coe_neg]
  constructor
  · intro h x α
    have hx := h x α
    simp only [hmat0, hmat, hvec, hneg, mul_neg, neg_mul, Finset.sum_neg_distrib]
    linear_combination -hx
  · intro h x α
    have hx := h x α
    simp only [hmat0, hmat, hvec, hneg, mul_neg, neg_mul, Finset.sum_neg_distrib] at hx
    linear_combination -hx

end CompactRangeAndUniqueness

section ContinuationExtension

variable {d M : ℕ}

/-- **Steps 1–4 of the Kato–Majda continuation step**: given a classical `H^s` solution `(U, dtU)`
on `[0, T₀)` (`0 < T₀`) remaining in a compact `K ⊆ 𝒪` with uniformly bounded spatial Fréchet
derivative `≤ Mg`, extends `(U, dtU)` continuously and differentiably to the closed interval
`[0, T₀]` such that the endpoint `(U_ext T₀, dtU_ext T₀)` stays in `K` and satisfies the globalized
`H^{s - 1}` PDE of `S`. -/
private theorem km_extend_to_closed_Icc {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s T₀ : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hT₀ : 0 < T₀)
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hU_cont : ContinuousOn U (Set.Ico 0 T₀))
    (hdtU_cont : ContinuousOn dtU (Set.Ico 0 T₀))
    (hderiv : ∀ t ∈ Set.Ico 0 T₀, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
        (dtU t α) (Set.Ico 0 T₀) t)
    (hpde : ∀ t ∈ Set.Ico 0 T₀, ∀ x α,
      (∑ β, 𝒜₀ (kmRep (by linarith) (U t) x) α β * kmRep (by linarith) (dtU t) x β) +
        (∑ j, ∑ β, 𝒜 j (kmRep (by linarith) (U t) x) α β *
          fderiv ℝ (fun y ↦ kmRep (by linarith) (U t) y β) x (EuclideanSpace.single j (1 : ℝ))) =
        ℱ (kmRep (by linarith) (U t) x) α)
    {K : Set (Fin M → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ 𝒪)
    (hU_K : ∀ t ∈ Set.Ico 0 T₀, ∀ x, kmRep (by linarith) (U t) x ∈ K)
    {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hU_grad : ∀ t ∈ Set.Ico 0 T₀, ∀ x, ‖fderiv ℝ (kmRep (by linarith) (U t)) x‖ ≤ Mg) :
    ∃ (S : KmGlobalCoeff d M) (U_ext : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (dtU_ext : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
      (∀ w ∈ K, S.mat₀ w = 𝒜₀ w ∧ (∀ j, S.mat j w = 𝒜 j w) ∧ S.vecF w = ℱ w) ∧
      (∀ t ∈ Set.Ico 0 T₀, U_ext t = U t ∧ dtU_ext t = dtU t) ∧
      ContinuousOn U_ext (Set.Icc 0 T₀) ∧ ContinuousOn dtU_ext (Set.Icc 0 T₀) ∧
      (∀ t ∈ Set.Icc 0 T₀, ∀ α,
        HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U_ext τ α))
          (dtU_ext t α) (Set.Icc 0 T₀) t) ∧
      (∀ x, kmRep (by linarith) (U_ext T₀) x ∈ K) ∧
      (∀ α, kmApplyMatBessel (by linarith) S.a0Const
          (kmMatBessel₀ S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (U_ext T₀ β)))
          (dtU_ext T₀) α =
        kmVecBesselF S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (U_ext T₀ β)) α -
        kmMollFluxSub1 S hs 0 (U_ext T₀) α) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs0_nn : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  have hσ_pos : 0 < min (s - 1) 1 :=
    lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  -- Step 1: Global localization on `K` and uniform `H^s` a priori bound on `[0, T₀)`
  obtain ⟨M₀_raw, hK_ball⟩ := hK.isBounded.subset_closedBall (0 : Fin M → ℂ)
  set M₀ : ℝ := max M₀_raw 0
  have hM₀ : 0 ≤ M₀ := le_max_right _ _
  have hU_M₀ (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) (x : CoordinateSpace d) :
      ‖kmRep hs0 (U t) x‖ ≤ M₀ :=
    (by simpa [Metric.mem_closedBall, dist_zero_right] using
      hK_ball (hU_K t ht x) : ‖kmRep hs0 (U t) x‖ ≤ M₀_raw).trans (le_max_left _ _)
  obtain ⟨S, hS_eq⟩ := exists_kmGlobalCoeff hSys hK hK_sub
  have hpde_S (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) :
      ∀ α, kmApplyMatBessel hs1 S.a0Const
          (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U t β))) (dtU t) α =
        kmVecBesselF S hs1 (fun β ↦ inclusion hle (U t β)) α -
        kmMollFluxSub1 S hs 0 (U t) α := by
    rw [km_pointwise_pde_iff_hsub1 S hs (U t) (dtU t)]
    intro x α
    obtain ⟨hA0, hA, hF⟩ := hS_eq (kmRep hs0 (U t) x) (hU_K t ht x)
    simpa only [hA0, hA, hF] using hpde t ht x α
  obtain ⟨K_exp, hKexp_pos, hapriori⟩ := exists_km_apriori_hs_bound S hs hM₀ hMg
  set B_sq : ℝ := (S.C₀ / S.c₀) * (∑ α : Fin M, ‖U 0 α‖ ^ 2) * Real.exp (K_exp * T₀)
  set R : ℝ := Real.sqrt B_sq
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hU_bd (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) (α : Fin M) : ‖U t α‖ ≤ R := by
    have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T₀ := fun τ hτ ↦ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
    have hsum_le := hapriori t U dtU ht.1 (hU_cont.mono hsub)
      (fun τ hτ β ↦ (hderiv τ (hsub hτ) β).mono hsub)
      (fun τ hτ β ↦ hpde_S τ (hsub hτ) β)
      (fun τ hτ x ↦ hU_M₀ τ (hsub hτ) x) (fun τ hτ x ↦ hU_grad τ (hsub hτ) x)
      t ⟨ht.1, le_rfl⟩
    have hsq_le : ‖U t α‖ ^ 2 ≤ B_sq := by
      have h1 : ‖U t α‖ ^ 2 ≤ ∑ β : Fin M, ‖U t β‖ ^ 2 :=
        Finset.single_le_sum (f := fun β : Fin M ↦ ‖U t β‖ ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
      have hexp : Real.exp (K_exp * t) ≤ Real.exp (K_exp * T₀) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2.le hKexp_pos.le)
      exact h1.trans (hsum_le.trans (mul_le_mul_of_nonneg_left hexp
        (mul_nonneg (div_nonneg (S.hc₀.le.trans S.hcC) S.hc₀.le)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))))
    exact Real.le_sqrt_of_sq_le hsq_le
  -- Step 2: Uniform `H^{s - 1}` bound on `dtU`, Lipschitz continuity, and limit `U_end ∈ H^s`
  obtain ⟨_, C_dt1, _, hCdt1_nn, hdtU_bd⟩ := km_apriori_dtU_bounds S hs hM₀ hMg
  set L_dt : ℝ := C_dt1 * ((M : ℝ) * R)
  have hLdt_nn : 0 ≤ L_dt := mul_nonneg hCdt1_nn (mul_nonneg (Nat.cast_nonneg _) hR_nn)
  have hdtU_le (t : ℝ) (ht : t ∈ Set.Ico 0 T₀) (α : Fin M) : ‖dtU t α‖ ≤ L_dt := by
    have h1 := (hdtU_bd (U t) (dtU t) (hU_M₀ t ht) (hU_grad t ht) (hpde_S t ht)).2 α
    have hsum : ∑ γ : Fin M, ‖U t γ‖ ≤ (M : ℝ) * R := by
      calc ∑ γ : Fin M, ‖U t γ‖ ≤ ∑ _γ : Fin M, R := Finset.sum_le_sum fun γ _ ↦ hU_bd t ht γ
        _ = (M : ℝ) * R := by simp
    exact h1.trans (mul_le_mul_of_nonneg_left hsum hCdt1_nn)
  have hlip_s1 (α : Fin M) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Set.Ico 0 T₀) (ht₂ : t₂ ∈ Set.Ico 0 T₀) :
      ‖inclusion hle (U t₂ α) - inclusion hle (U t₁ α)‖ ≤ L_dt * ‖t₂ - t₁‖ :=
    Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun τ hτ ↦ hderiv τ hτ α) (fun τ hτ ↦ hdtU_le τ hτ α) (convex_Ico 0 T₀) ht₁ ht₂
  have hex_vend (α : Fin M) : ∃ v : H^{s - 1}(CoordinateSpace d, ℂ),
      Tendsto (fun t ↦ inclusion hle (U t α)) (𝓝[<] T₀) (𝓝 v) := by
    have hcauchy : Cauchy (Filter.map (fun t ↦ inclusion hle (U t α)) (𝓝[<] T₀)) := by
      rw [Metric.cauchy_iff]
      refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
      set δ : ℝ := min T₀ (ε / (2 * (L_dt + 1)))
      have hδ_pos : 0 < δ := lt_min hT₀ (div_pos hε (by positivity))
      refine ⟨(fun t ↦ inclusion hle (U t α)) '' Set.Ioo (T₀ - δ) T₀,
        Filter.image_mem_map (Ioo_mem_nhdsLT (by linarith)), ?_⟩
      rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
      have ht₁_mem : t₁ ∈ Set.Ico 0 T₀ :=
        ⟨by linarith [ht₁.1, min_le_left T₀ (ε / (2 * (L_dt + 1)))], ht₁.2⟩
      have ht₂_mem : t₂ ∈ Set.Ico 0 T₀ :=
        ⟨by linarith [ht₂.1, min_le_left T₀ (ε / (2 * (L_dt + 1)))], ht₂.2⟩
      rw [dist_eq_norm]
      have hdiff_lt : ‖t₁ - t₂‖ ≤ δ := by
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith [ht₁.1, ht₁.2, ht₂.1, ht₂.2]
      calc ‖inclusion hle (U t₁ α) - inclusion hle (U t₂ α)‖
          ≤ L_dt * ‖t₁ - t₂‖ := hlip_s1 α ht₂_mem ht₁_mem
        _ ≤ L_dt * δ := mul_le_mul_of_nonneg_left hdiff_lt hLdt_nn
        _ ≤ L_dt * (ε / (2 * (L_dt + 1))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hLdt_nn
        _ < ε := by
            have hpos : 0 < 2 * (L_dt + 1) := by positivity
            rw [mul_div_assoc', div_lt_iff₀ hpos]
            nlinarith
    obtain ⟨v, hv⟩ := CompleteSpace.complete hcauchy
    exact ⟨v, hv⟩
  choose v_end hv_tend using hex_vend
  -- Upgrade `v_end ∈ H^{s - 1}` to `U_end ∈ H^s` via weak compactness along `t_n → T₀⁻`
  let tseq : ℕ → ℝ := fun n ↦ T₀ - T₀ / ((n : ℝ) + 2)
  have htseq_mem (n : ℕ) : tseq n ∈ Set.Ico 0 T₀ := by
    have hden : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv_lt : T₀ / ((n : ℝ) + 2) < T₀ := div_lt_self hT₀ hden
    have hdiv_pos : 0 < T₀ / ((n : ℝ) + 2) := div_pos hT₀ (by linarith)
    exact ⟨by linarith, by linarith⟩
  have htseq_tend : Tendsto tseq atTop (𝓝[<] T₀) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, Eventually.of_forall fun n ↦ (htseq_mem n).2⟩
    have h0 : Tendsto (fun n : ℕ ↦ T₀ / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      have h2 := (h1.comp (tendsto_add_atTop_nat 1)).const_mul T₀
      have h2' : Tendsto (fun n : ℕ ↦ T₀ * (1 / (((n + 1 : ℕ) : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_apply, mul_zero] using h2
      refine h2'.congr fun n ↦ ?_
      simp only [Nat.cast_add, Nat.cast_one]
      ring
    simpa [tseq] using tendsto_const_nhds.sub h0
  have hex_Uend (α : Fin M) : ∃ u : H^{s}(CoordinateSpace d, ℂ),
      inclusion hle u = v_end α ∧ ‖u‖ ≤ R := by
    have hlp_tend : Tendsto (fun n ↦ (inclusion hs0_nn (U (tseq n) α)).toLp) atTop
        (𝓝 (inclusion hs1_0 (v_end α)).toLp) := by
      have h1 : Tendsto (fun n ↦ (inclusion hs1_0 (inclusion hle (U (tseq n) α))).toLp) atTop
          (𝓝 (inclusion hs1_0 (v_end α)).toLp) := by
        have hcont : Continuous fun w : H^{s - 1}(CoordinateSpace d, ℂ) ↦
            (inclusion hs1_0 w).toLp := by
          simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
            (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2).continuous.comp
              (inclusion hs1_0).continuous
        exact (hcont.tendsto _).comp ((hv_tend α).comp htseq_tend)
      refine h1.congr fun n ↦ ?_
      rw [BesselPotentialSpace.inclusion_inclusion hle hs1_0]
    obtain ⟨u, hu_lp, hu_norm⟩ := exists_bessel_of_tendsto_l2_norm_le hs0_nn hR_nn
      (fun n ↦ U (tseq n) α) (fun n ↦ hU_bd (tseq n) (htseq_mem n) α)
      (inclusion hs1_0 (v_end α)).toLp hlp_tend
    refine ⟨u, ?_, hu_norm⟩
    refine km_inclusion_injective hs1_0 ?_
    apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2).injective
    rw [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply,
      BesselPotentialSpace.inclusion_inclusion hle hs1_0]
    exact hu_lp
  choose U_end hUend_inc _ using hex_Uend
  have hU_tend_s1 (α : Fin M) :
      Tendsto (fun t ↦ inclusion hle (U t α)) (𝓝[<] T₀) (𝓝 (inclusion hle (U_end α))) := by
    rw [hUend_inc α]; exact hv_tend α
  have hU_tend_l2 (α : Fin M) :
      Tendsto (fun t ↦ inclusion hs0_nn (U t α)) (𝓝[<] T₀) (𝓝 (inclusion hs0_nn (U_end α))) := by
    have h1 := ((inclusion hs1_0).continuous.tendsto _).comp (hU_tend_s1 α)
    simpa only [Function.comp_def, BesselPotentialSpace.inclusion_inclusion hle hs1_0] using h1
  have hUend_K (x : CoordinateSpace d) : kmRep hs0 U_end x ∈ K := by
    have hpt_tend : Tendsto (fun t ↦ kmRep hs0 (U t) x) (𝓝[<] T₀) (𝓝 (kmRep hs0 U_end x)) := by
      rw [tendsto_pi_nhds]
      intro α
      have h1 := (((evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hs1')).continuous.tendsto _).comp
        (hU_tend_s1 α)
      refine h1.congr' (Eventually.of_forall fun t ↦ ?_) |>.trans ?_
      · exact congrArg (fun f : C₀(CoordinateSpace d, ℂ) ↦ f x)
          (toZeroAtInftyCLM_inclusion hs1' hle (U t α))
      · rw [show ((evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hs1')) (inclusion hle (U_end α)) =
            kmRep hs0 U_end x α from congrArg (fun f : C₀(CoordinateSpace d, ℂ) ↦ f x)
              (toZeroAtInftyCLM_inclusion hs1' hle (U_end α))]
    have hev : ∀ᶠ t in 𝓝[<] T₀, kmRep hs0 (U t) x ∈ K := by
      filter_upwards [Ioo_mem_nhdsLT hT₀] with t ht
      exact hU_K t ⟨ht.1.le, ht.2⟩ x
    exact hK.isClosed.mem_of_tendsto hpt_tend hev
  -- Step 3: Backward local `H^s` solution from `U_end` and backward uniqueness on `(0, δ'')`
  obtain ⟨δ_b, U_back, dtU_back, hδb_pos, hUb0, hUb_cont, hdtUb_cont, hUb_deriv, hUb_pde⟩ :=
    exists_km_global_solution S.timeReverse hs U_end
  obtain ⟨R_b, hRb⟩ := isCompact_Icc.exists_bound_of_continuousOn hUb_cont
  set R' : ℝ := max R (max R_b 0)
  have hR'_nn : 0 ≤ R' := le_trans (le_max_right _ _) (le_max_right _ _)
  set δ'' : ℝ := min δ_b (T₀ / 2) / 2
  have hδ''_pos : 0 < δ'' := half_pos (lt_min hδb_pos (half_pos hT₀))
  have h2δ''_le_b : 2 * δ'' ≤ δ_b := by
    dsimp only [δ'']; linarith [min_le_left δ_b (T₀ / 2)]
  have h2δ''_le_T : 2 * δ'' ≤ T₀ / 2 := by
    dsimp only [δ'']; linarith [min_le_right δ_b (T₀ / 2)]
  have hback_eq (τ : ℝ) (hτ : τ ∈ Set.Ioo 0 δ'') : U (T₀ - τ) = U_back τ := by
    obtain ⟨C_diff, _, hdiff_est⟩ :=
      exists_km_l2_diff_estimate S.timeReverse hs (R := R') (T := τ) hR'_nn
    have hineq (η : ℝ) (hη : η ∈ Set.Ioo 0 δ'') :
        (∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - η - τ) α - U_back (η + τ) α)‖ ^ 2) ≤
          C_diff * (∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - η) α - U_back η α)‖ ^ 2) := by
      let uη : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun r ↦ U (T₀ - η - r)
      let duη : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun r ↦ -dtU (T₀ - η - r)
      let vη : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun r ↦ U_back (η + r)
      let dvη : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun r ↦ dtU_back (η + r)
      have harg_u (r : ℝ) (hr : r ∈ Set.Icc 0 τ) : T₀ - η - r ∈ Set.Ico 0 T₀ :=
        ⟨by linarith [hη.2, hτ.2, hr.2, h2δ''_le_T], by linarith [hη.1, hr.1]⟩
      have harg_v (r : ℝ) (hr : r ∈ Set.Icc 0 τ) : η + r ∈ Set.Icc 0 δ_b :=
        ⟨by linarith [hη.1, hr.1], by linarith [hη.2, hτ.2, hr.2, h2δ''_le_b]⟩
      have hbd_η (r : ℝ) (hr : r ∈ Set.Icc 0 τ) (α : Fin M) :
          ‖uη r α‖ ≤ R' ∧ ‖vη r α‖ ≤ R' :=
        ⟨(hU_bd _ (harg_u r hr) α).trans (le_max_left _ _),
         ((norm_le_pi_norm (U_back (η + r)) α).trans (hRb _ (harg_v r hr))).trans
           ((le_max_left _ _).trans (le_max_right _ _))⟩
      have hder_η (r : ℝ) (hr : r ∈ Set.Icc 0 τ) (α : Fin M) :
          HasDerivWithinAt (fun ρ ↦ inclusion hle (uη ρ α)) (duη r α) (Set.Icc 0 τ) r ∧
          HasDerivWithinAt (fun ρ ↦ inclusion hle (vη ρ α)) (dvη r α) (Set.Icc 0 τ) r := by
        constructor
        · have haff : HasDerivWithinAt (fun ρ : ℝ ↦ T₀ - η - ρ) (-1) (Set.Icc 0 τ) r :=
            ((hasDerivAt_id' r).const_sub (T₀ - η)).hasDerivWithinAt
          have hc : HasDerivWithinAt (fun ρ ↦ inclusion hle (uη ρ α))
              ((-1 : ℝ) • dtU (T₀ - η - r) α) (Set.Icc 0 τ) r :=
            (hderiv (T₀ - η - r) (harg_u r hr) α).scomp r haff (fun ρ hρ ↦ harg_u ρ hρ)
          have hsm : ((-1 : ℝ) • dtU (T₀ - η - r) α) = duη r α := by
            simp only [duη, Pi.neg_apply]; exact neg_one_smul ℝ _
          rwa [hsm] at hc
        · have haff : HasDerivWithinAt (fun ρ : ℝ ↦ η + ρ) 1 (Set.Icc 0 τ) r :=
            ((hasDerivAt_id' r).const_add η).hasDerivWithinAt
          have hc := (hUb_deriv (η + r) (harg_v r hr) α).scomp r haff
            (fun ρ hρ ↦ harg_v ρ hρ)
          simpa only [Function.comp_def, one_smul] using hc
      have hpde_uη (r : ℝ) (hr : r ∈ Set.Icc 0 τ) (α : Fin M) :
          kmApplyMatBessel hs1 S.timeReverse.a0Const
              (kmMatBessel₀ S.timeReverse hs1 (fun β ↦ inclusion hle (uη r β))) (duη r) α =
            kmVecBesselF S.timeReverse hs1 (fun β ↦ inclusion hle (uη r β)) α -
            kmMollFluxSub1 S.timeReverse hs 0 (uη r) α :=
        (km_timeReverse_pde_iff S hs (uη r) (dtU (T₀ - η - r))).mp (hpde_S _ (harg_u r hr)) α
      have hpde_vη (r : ℝ) (hr : r ∈ Set.Icc 0 τ) (α : Fin M) :
          kmApplyMatBessel hs1 S.timeReverse.a0Const
              (kmMatBessel₀ S.timeReverse hs1 (fun β ↦ inclusion hle (vη r β))) (dvη r) α =
            kmVecBesselF S.timeReverse hs1 (fun β ↦ inclusion hle (vη r β)) α -
            kmMollFluxSub1 S.timeReverse hs 0 (vη r) α :=
        hUb_pde (η + r) (harg_v r hr) α
      have hest := hdiff_est 0 0 le_rfl le_rfl uη vη duη dvη hbd_η hder_η hpde_uη hpde_vη
        τ ⟨hτ.1.le, le_rfl⟩
      simpa only [uη, vη, sub_zero, add_zero, Real.zero_rpow hσ_pos.ne',
        zero_pow (by norm_num : 2 ≠ 0)] using hest
    have hlhs_tend : Tendsto (fun η : ℝ ↦
        ∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - η - τ) α - U_back (η + τ) α)‖ ^ 2)
        (𝓝[>] (0 : ℝ))
        (𝓝 (∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - τ) α - U_back τ α)‖ ^ 2)) := by
      refine tendsto_finsetSum Finset.univ fun α _ ↦ ?_
      have hU_t : Tendsto (fun η : ℝ ↦ U (T₀ - η - τ) α) (𝓝[>] (0 : ℝ)) (𝓝 (U (T₀ - τ) α)) := by
        have hmem_t : T₀ - τ ∈ Set.Ico 0 T₀ :=
          ⟨by linarith [hτ.2, h2δ''_le_T], by linarith [hτ.1]⟩
        have ha : Tendsto (fun η : ℝ ↦ T₀ - η - τ) (𝓝[>] (0 : ℝ)) (𝓝[Set.Ico 0 T₀] (T₀ - τ)) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous fun η : ℝ ↦ T₀ - η - τ :=
              (continuous_const.sub continuous_id).sub continuous_const
            simpa only [sub_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT hδ''_pos] with η hη
            exact ⟨by linarith [hη.2, hτ.2, h2δ''_le_T], by linarith [hη.1, hτ.1]⟩
        exact ((continuousOn_pi.mp hU_cont α) (T₀ - τ) hmem_t).tendsto.comp ha
      have hUb_t : Tendsto (fun η : ℝ ↦ U_back (η + τ) α) (𝓝[>] (0 : ℝ)) (𝓝 (U_back τ α)) := by
        have hmem_t : τ ∈ Set.Icc 0 δ_b := ⟨hτ.1.le, by linarith [hτ.2, h2δ''_le_b]⟩
        have ha : Tendsto (fun η : ℝ ↦ η + τ) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc 0 δ_b] τ) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous fun η : ℝ ↦ η + τ := continuous_id.add continuous_const
            simpa only [zero_add] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsGT hδ''_pos] with η hη
            exact ⟨by linarith [hη.1, hτ.1], by linarith [hη.2, hτ.2, h2δ''_le_b]⟩
        exact ((continuousOn_pi.mp hUb_cont α) τ hmem_t).tendsto.comp ha
      exact (((inclusion hs0_nn).continuous.tendsto _).comp (hU_t.sub hUb_t)).norm.pow 2
    have hrhs_tend : Tendsto (fun η : ℝ ↦
        C_diff * ∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - η) α - U_back η α)‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have h_each (α : Fin M) : Tendsto (fun η : ℝ ↦
          ‖inclusion hs0_nn (U (T₀ - η) α - U_back η α)‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have ha_left : Tendsto (fun η : ℝ ↦ T₀ - η) (𝓝[>] (0 : ℝ)) (𝓝[<] T₀) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, ?_⟩
          · have hc : Continuous fun η : ℝ ↦ T₀ - η := continuous_const.sub continuous_id
            simpa only [sub_zero] using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
          · filter_upwards [self_mem_nhdsWithin] with η hη
            change T₀ - η < T₀; linarith [show (0 : ℝ) < η from hη]
        have h1 : Tendsto (fun η : ℝ ↦ inclusion hs0_nn (U (T₀ - η) α))
            (𝓝[>] (0 : ℝ)) (𝓝 (inclusion hs0_nn (U_end α))) := (hU_tend_l2 α).comp ha_left
        have h2 : Tendsto (fun η : ℝ ↦ inclusion hs0_nn (U_back η α))
            (𝓝[>] (0 : ℝ)) (𝓝 (inclusion hs0_nn (U_end α))) := by
          have ha_r : Tendsto (fun η : ℝ ↦ η) (𝓝[>] (0 : ℝ)) (𝓝[Set.Icc 0 δ_b] 0) := by
            rw [tendsto_nhdsWithin_iff]
            refine ⟨tendsto_id.mono_left nhdsWithin_le_nhds, ?_⟩
            filter_upwards [Ioo_mem_nhdsGT hδb_pos] with η hη
            exact ⟨hη.1.le, hη.2.le⟩
          have hb := ((continuousOn_pi.mp hUb_cont α) 0 ⟨le_rfl, hδb_pos.le⟩).tendsto.comp ha_r
          rw [hUb0] at hb
          exact ((inclusion hs0_nn).continuous.tendsto _).comp hb
        have hsub : Tendsto (fun η : ℝ ↦ inclusion hs0_nn (U (T₀ - η) α - U_back η α))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [map_sub, sub_self] using h1.sub h2
        simpa only [norm_zero, zero_pow (by norm_num : 2 ≠ 0)] using hsub.norm.pow 2
      have hsum : Tendsto (fun η : ℝ ↦
          ∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - η) α - U_back η α)‖ ^ 2)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa only [Finset.sum_const_zero] using tendsto_finsetSum Finset.univ fun α _ ↦ h_each α
      simpa only [mul_zero] using hsum.const_mul C_diff
    have hsum_le0 : ∑ α : Fin M, ‖inclusion hs0_nn (U (T₀ - τ) α - U_back τ α)‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs_tend hrhs_tend
        (Filter.mem_of_superset (Ioo_mem_nhdsGT hδ''_pos) fun η hη ↦ hineq η hη)
    funext α
    have hsq_le : ‖inclusion hs0_nn (U (T₀ - τ) α - U_back τ α)‖ ^ 2 ≤ 0 :=
      (Finset.single_le_sum
        (f := fun β : Fin M ↦ ‖inclusion hs0_nn (U (T₀ - τ) β - U_back τ β)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans hsum_le0
    have hnorm0 : ‖inclusion hs0_nn (U (T₀ - τ) α - U_back τ α)‖ = 0 := by
      nlinarith [norm_nonneg (inclusion hs0_nn (U (T₀ - τ) α - U_back τ α))]
    exact sub_eq_zero.mp (km_inclusion_injective hs0_nn (by rw [norm_eq_zero.mp hnorm0, map_zero]))
  -- Step 4: Extend `(U, dtU)` continuously and differentiably to `[0, T₀]`
  have hback_t (t : ℝ) (ht : t ∈ Set.Ioo (T₀ - δ'') T₀) : U t = U_back (T₀ - t) := by
    have h1 := hback_eq (T₀ - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    simpa only [sub_sub_cancel] using h1
  have hback_dt (t : ℝ) (ht : t ∈ Set.Ioo (T₀ - δ'') T₀) : dtU t = -dtU_back (T₀ - t) := by
    funext α
    have hd1 : HasDerivWithinAt (fun τ ↦ inclusion hle (U τ α)) (dtU t α)
        (Set.Ioo (T₀ - δ'') T₀) t :=
      (hderiv t ⟨by linarith [ht.1, h2δ''_le_T], ht.2⟩ α).mono
        fun τ hτ ↦ ⟨by linarith [hτ.1, h2δ''_le_T], hτ.2⟩
    have haff : HasDerivWithinAt (fun τ : ℝ ↦ T₀ - τ) (-1) (Set.Ioo (T₀ - δ'') T₀) t :=
      ((hasDerivAt_id' t).const_sub T₀).hasDerivWithinAt
    have hd2_raw : HasDerivWithinAt (fun τ ↦ inclusion hle (U_back (T₀ - τ) α))
        ((-1 : ℝ) • dtU_back (T₀ - t) α) (Set.Ioo (T₀ - δ'') T₀) t :=
      (hUb_deriv (T₀ - t) ⟨by linarith [ht.2], by linarith [ht.1, h2δ''_le_b]⟩ α
        ).scomp t haff (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, h2δ''_le_b]⟩)
    have hd2 : HasDerivWithinAt (fun τ ↦ inclusion hle (U τ α)) (-dtU_back (T₀ - t) α)
        (Set.Ioo (T₀ - δ'') T₀) t := by
      have hsm : ((-1 : ℝ) • dtU_back (T₀ - t) α) = -dtU_back (T₀ - t) α := neg_one_smul ℝ _
      rw [hsm] at hd2_raw
      exact hd2_raw.congr (fun τ hτ ↦ by simp only [hback_t τ hτ]) (by simp only [hback_t t ht])
    exact UniqueDiffWithinAt.eq_deriv _ (isOpen_Ioo.uniqueDiffOn t ht) hd1 hd2
  let U_ext : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun t ↦ if t < T₀ then U t else U_end
  let dtU_ext : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    fun t ↦ if t < T₀ then dtU t else -dtU_back 0
  have hUext_back (t : ℝ) (ht : t ∈ Set.Ioc (T₀ - δ'') T₀) : U_ext t = U_back (T₀ - t) := by
    by_cases hlt : t < T₀
    · simp only [U_ext, hlt, ↓reduceIte]; exact hback_t t ⟨ht.1, hlt⟩
    · have heq : t = T₀ := le_antisymm ht.2 (not_lt.mp hlt)
      simp only [U_ext, heq, lt_irrefl, ↓reduceIte, sub_self, hUb0]
  have hdtUext_back (t : ℝ) (ht : t ∈ Set.Ioc (T₀ - δ'') T₀) : dtU_ext t = -dtU_back (T₀ - t) := by
    by_cases hlt : t < T₀
    · simp only [dtU_ext, hlt, ↓reduceIte]; exact hback_dt t ⟨ht.1, hlt⟩
    · have heq : t = T₀ := le_antisymm ht.2 (not_lt.mp hlt)
      simp only [dtU_ext, heq, lt_irrefl, ↓reduceIte, sub_self]
  have hUext_cont : ContinuousOn U_ext (Set.Icc 0 T₀) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | ht_eq
    · have hmem : Set.Ico 0 T₀ ∈ 𝓝[Set.Icc 0 T₀] t :=
        mem_nhdsWithin.mpr ⟨Set.Iio T₀, isOpen_Iio, hlt, fun τ hτ ↦ ⟨hτ.2.1, hτ.1⟩⟩
      exact ((hU_cont t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun τ hτ ↦ by simp only [U_ext, hτ.2, ↓reduceIte])
        (by simp only [U_ext, hlt, ↓reduceIte])
    · rw [ht_eq]
      have hmem : Set.Ioc (T₀ - δ'') T₀ ∈ 𝓝[Set.Icc 0 T₀] T₀ :=
        mem_nhdsWithin.mpr
          ⟨Set.Ioi (T₀ - δ''), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), fun τ hτ ↦ ⟨hτ.1, hτ.2.2⟩⟩
      have hc_sub : ContinuousWithinAt (fun τ : ℝ ↦ T₀ - τ) (Set.Ioc (T₀ - δ'') T₀) T₀ :=
        (continuous_const.sub continuous_id).continuousWithinAt
      have hUb0_cont : ContinuousWithinAt U_back (Set.Icc 0 δ_b) (T₀ - T₀) := by
        simpa only [sub_self] using hUb_cont 0 ⟨le_rfl, hδb_pos.le⟩
      have hc_back : ContinuousWithinAt (fun τ ↦ U_back (T₀ - τ)) (Set.Ioc (T₀ - δ'') T₀) T₀ :=
        hUb0_cont.comp hc_sub (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, h2δ''_le_b]⟩)
      exact (hc_back.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun τ hτ ↦ hUext_back τ hτ)
        (hUext_back T₀ ⟨by linarith, le_rfl⟩)
  have hdtUext_cont : ContinuousOn dtU_ext (Set.Icc 0 T₀) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | ht_eq
    · have hmem : Set.Ico 0 T₀ ∈ 𝓝[Set.Icc 0 T₀] t :=
        mem_nhdsWithin.mpr ⟨Set.Iio T₀, isOpen_Iio, hlt, fun τ hτ ↦ ⟨hτ.2.1, hτ.1⟩⟩
      exact ((hdtU_cont t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun τ hτ ↦ by simp only [dtU_ext, hτ.2, ↓reduceIte])
        (by simp only [dtU_ext, hlt, ↓reduceIte])
    · rw [ht_eq]
      have hmem : Set.Ioc (T₀ - δ'') T₀ ∈ 𝓝[Set.Icc 0 T₀] T₀ :=
        mem_nhdsWithin.mpr
          ⟨Set.Ioi (T₀ - δ''), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), fun τ hτ ↦ ⟨hτ.1, hτ.2.2⟩⟩
      have hc_sub : ContinuousWithinAt (fun τ : ℝ ↦ T₀ - τ) (Set.Ioc (T₀ - δ'') T₀) T₀ :=
        (continuous_const.sub continuous_id).continuousWithinAt
      have hdtUb0_cont : ContinuousWithinAt dtU_back (Set.Icc 0 δ_b) (T₀ - T₀) := by
        simpa only [sub_self] using hdtUb_cont 0 ⟨le_rfl, hδb_pos.le⟩
      have hc_back : ContinuousWithinAt (fun τ ↦ -dtU_back (T₀ - τ))
          (Set.Ioc (T₀ - δ'') T₀) T₀ :=
        (hdtUb0_cont.comp hc_sub
          (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, h2δ''_le_b]⟩)).neg
      exact (hc_back.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun τ hτ ↦ hdtUext_back τ hτ)
        (hdtUext_back T₀ ⟨by linarith, le_rfl⟩)
  have hUext_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 T₀) (α : Fin M) :
      HasDerivWithinAt (fun τ ↦ inclusion hle (U_ext τ α)) (dtU_ext t α) (Set.Icc 0 T₀) t := by
    rcases lt_or_eq_of_le ht.2 with hlt | ht_eq
    · have hmem : Set.Ico 0 T₀ ∈ 𝓝[Set.Icc 0 T₀] t :=
        mem_nhdsWithin.mpr ⟨Set.Iio T₀, isOpen_Iio, hlt, fun τ hτ ↦ ⟨hτ.2.1, hτ.1⟩⟩
      have hd := (hderiv t ⟨ht.1, hlt⟩ α).mono_of_mem_nhdsWithin hmem
      have hEq : dtU_ext t α = dtU t α := by simp only [dtU_ext, hlt, ↓reduceIte]
      rw [hEq]
      exact hd.congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun τ hτ ↦ by simp only [U_ext, hτ.2, ↓reduceIte])
        (by simp only [U_ext, hlt, ↓reduceIte])
    · rw [ht_eq]
      have hmem : Set.Ioc (T₀ - δ'') T₀ ∈ 𝓝[Set.Icc 0 T₀] T₀ :=
        mem_nhdsWithin.mpr
          ⟨Set.Ioi (T₀ - δ''), isOpen_Ioi, Set.mem_Ioi.mpr (by linarith), fun τ hτ ↦ ⟨hτ.1, hτ.2.2⟩⟩
      have haff : HasDerivWithinAt (fun τ : ℝ ↦ T₀ - τ) (-1) (Set.Ioc (T₀ - δ'') T₀) T₀ :=
        ((hasDerivAt_id' T₀).const_sub T₀).hasDerivWithinAt
      have hUb0_deriv : HasDerivWithinAt (fun τ ↦ inclusion hle (U_back τ α)) (dtU_back 0 α)
          (Set.Icc 0 δ_b) (T₀ - T₀) := by
        simpa only [sub_self] using hUb_deriv 0 ⟨le_rfl, hδb_pos.le⟩ α
      have hd_raw : HasDerivWithinAt (fun τ ↦ inclusion hle (U_back (T₀ - τ) α))
          ((-1 : ℝ) • dtU_back 0 α) (Set.Ioc (T₀ - δ'') T₀) T₀ :=
        hUb0_deriv.scomp T₀ haff (fun τ hτ ↦ ⟨by linarith [hτ.2], by linarith [hτ.1, h2δ''_le_b]⟩)
      have hsm : ((-1 : ℝ) • dtU_back 0 α) = dtU_ext T₀ α := by
        simp only [dtU_ext, lt_irrefl, ↓reduceIte, Pi.neg_apply]; exact neg_one_smul ℝ _
      rw [hsm] at hd_raw
      exact (hd_raw.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
        (Filter.eventually_of_mem hmem fun τ hτ ↦ by simp only [hUext_back τ hτ])
        (by simp only [hUext_back T₀ ⟨by linarith, le_rfl⟩])
  have hpde_end : ∀ α, kmApplyMatBessel hs1 S.a0Const
      (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U_ext T₀ β))) (dtU_ext T₀) α =
    kmVecBesselF S hs1 (fun β ↦ inclusion hle (U_ext T₀ β)) α -
      kmMollFluxSub1 S hs 0 (U_ext T₀) α := by
    have h1 := hUb_pde 0 ⟨le_rfl, hδb_pos.le⟩
    rw [hUb0] at h1
    have h2 := (km_timeReverse_pde_iff S hs U_end (-dtU_back 0)).mpr
      (by simpa only [neg_neg] using h1)
    simpa only [U_ext, dtU_ext, lt_irrefl, ↓reduceIte] using h2
  refine ⟨S, U_ext, dtU_ext, hS_eq, ?_, hUext_cont, hdtUext_cont, hUext_deriv, ?_, hpde_end⟩
  · intro t ht; simp only [U_ext, dtU_ext, ht.2, ↓reduceIte, and_self]
  · intro x; simpa only [U_ext, lt_irrefl, ↓reduceIte] using hUend_K x

/-- **Kato–Majda continuation step**: if a classical `H^s` solution `(U, dtU)` on `[0, T₀)`
(`0 < T₀`) remains inside a compact subset `K ⊆ 𝒪` with uniformly bounded spatial Fréchet
derivative `‖fderiv ℝ (kmRep U) x‖ ≤ Mg`, then `(U, dtU)` extends to a `KmSolIcc` solution on
`[0, T₀ + δ_f]` for some `δ_f > 0`. -/
private theorem km_extend_beyond_T0 {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s T₀ : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hT₀ : 0 < T₀)
    {U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hU0 : U 0 = U₀) (hU_cont : ContinuousOn U (Set.Ico 0 T₀))
    (hdtU_cont : ContinuousOn dtU (Set.Ico 0 T₀))
    (hderiv : ∀ t ∈ Set.Ico 0 T₀, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
        (dtU t α) (Set.Ico 0 T₀) t)
    (hpde : ∀ t ∈ Set.Ico 0 T₀, ∀ x α,
      (∑ β, 𝒜₀ (kmRep (by linarith) (U t) x) α β * kmRep (by linarith) (dtU t) x β) +
        (∑ j, ∑ β, 𝒜 j (kmRep (by linarith) (U t) x) α β *
          fderiv ℝ (fun y ↦ kmRep (by linarith) (U t) y β) x (EuclideanSpace.single j (1 : ℝ))) =
        ℱ (kmRep (by linarith) (U t) x) α)
    {K : Set (Fin M → ℂ)} (hK : IsCompact K) (hK_sub : K ⊆ 𝒪)
    (hU_K : ∀ t ∈ Set.Ico 0 T₀, ∀ x, kmRep (by linarith) (U t) x ∈ K)
    {Mg : ℝ} (hMg : 0 ≤ Mg)
    (hU_grad : ∀ t ∈ Set.Ico 0 T₀, ∀ x, ‖fderiv ℝ (kmRep (by linarith) (U t)) x‖ ≤ Mg) :
    ∃ (δ_f : ℝ) (W : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (dtW : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
      0 < δ_f ∧ KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ (T₀ + δ_f) W dtW := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  obtain ⟨S, U_ext, dtU_ext, hS_eq, hExt_eq, hUext_cont, hdtUext_cont, hUext_deriv, hUend_K,
    hpde_end⟩ := km_extend_to_closed_Icc hSys hs hT₀ hU_cont hdtU_cont hderiv hpde hK hK_sub
      hU_K hMg hU_grad
  obtain ⟨δ_f, V, dtV, hδf_pos, hV0, hV_cont, hdtV_cont, hV_deriv, hV_mem, hV_pde⟩ :=
    exists_km_local_solution hSys hs (U_ext T₀) hK hK_sub hUend_K
  have hdt_match : dtU_ext T₀ = dtV 0 := by
    have hpde_fwd : ∀ α, kmApplyMatBessel hs1 S.a0Const
        (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U_ext T₀ β))) (dtV 0) α =
      kmVecBesselF S hs1 (fun β ↦ inclusion hle (U_ext T₀ β)) α -
        kmMollFluxSub1 S hs 0 (U_ext T₀) α := by
      rw [km_pointwise_pde_iff_hsub1 S hs (U_ext T₀) (dtV 0)]
      intro x α
      obtain ⟨hA0, hA, hF⟩ := hS_eq (kmRep hs0 (U_ext T₀) x) (hUend_K x)
      have h0 := hV_pde 0 ⟨le_rfl, hδf_pos.le⟩ x α
      rw [hV0] at h0
      simpa only [hA0, hA, hF] using h0
    have hEq_mat : kmApplyMatBessel hs1 S.a0Const
        (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U_ext T₀ β))) (dtU_ext T₀) =
      kmApplyMatBessel hs1 S.a0Const
        (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U_ext T₀ β))) (dtV 0) :=
      funext fun α ↦ (hpde_end α).trans (hpde_fwd α).symm
    have hinv := congrArg
      (kmApplyMatBessel hs1 S.a0InvConst
        (kmMatBesselInv S hs1 (fun β ↦ inclusion hle (U_ext T₀ β)))) hEq_mat
    simpa only [kmApplyMatBessel_matInv_mat₀] using hinv
  let W : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) :=
    fun t ↦ if t ≤ T₀ then U_ext t else V (t - T₀)
  let dtW : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) :=
    fun t ↦ if t ≤ T₀ then dtU_ext t else dtV (t - T₀)
  have hW_cont : ContinuousOn W (Set.Icc 0 (T₀ + δ_f)) := by
    have hV_shift : ContinuousOn (fun t ↦ V (t - T₀)) (Set.Icc T₀ (T₀ + δ_f)) :=
      hV_cont.comp (continuous_id.sub continuous_const).continuousOn
        (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hU_W : ContinuousOn W (Set.Icc 0 T₀) :=
      hUext_cont.congr fun τ hτ ↦ by simp only [W, hτ.2, ↓reduceIte]
    have hV_W : ContinuousOn W (Set.Icc T₀ (T₀ + δ_f)) :=
      hV_shift.congr fun τ hτ ↦ by
        by_cases hle' : τ ≤ T₀
        · have heq : τ = T₀ := le_antisymm hle' hτ.1
          simp only [W, heq, le_refl, ↓reduceIte, sub_self, hV0]
        · simp only [W, hle', ↓reduceIte]
    have hunion : Set.Icc 0 T₀ ∪ Set.Icc T₀ (T₀ + δ_f) = Set.Icc 0 (T₀ + δ_f) :=
      Set.Icc_union_Icc_eq_Icc hT₀.le (by linarith)
    rw [← hunion]
    exact hU_W.union_of_isClosed hV_W isClosed_Icc isClosed_Icc
  have hdtW_cont : ContinuousOn dtW (Set.Icc 0 (T₀ + δ_f)) := by
    have hdtV_shift : ContinuousOn (fun t ↦ dtV (t - T₀)) (Set.Icc T₀ (T₀ + δ_f)) :=
      hdtV_cont.comp (continuous_id.sub continuous_const).continuousOn
        (fun τ hτ ↦ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
    have hU_W : ContinuousOn dtW (Set.Icc 0 T₀) :=
      hdtUext_cont.congr fun τ hτ ↦ by simp only [dtW, hτ.2, ↓reduceIte]
    have hV_W : ContinuousOn dtW (Set.Icc T₀ (T₀ + δ_f)) :=
      hdtV_shift.congr fun τ hτ ↦ by
        by_cases hle' : τ ≤ T₀
        · have heq : τ = T₀ := le_antisymm hle' hτ.1
          simp only [dtW, heq, le_refl, ↓reduceIte, sub_self, hdt_match]
        · simp only [dtW, hle', ↓reduceIte]
    have hunion : Set.Icc 0 T₀ ∪ Set.Icc T₀ (T₀ + δ_f) = Set.Icc 0 (T₀ + δ_f) :=
      Set.Icc_union_Icc_eq_Icc hT₀.le (by linarith)
    rw [← hunion]
    exact hU_W.union_of_isClosed hV_W isClosed_Icc isClosed_Icc
  have hW_deriv (t : ℝ) (ht : t ∈ Set.Icc 0 (T₀ + δ_f)) (α : Fin M) :
      HasDerivWithinAt (fun τ ↦ inclusion hle (W τ α)) (dtW t α) (Set.Icc 0 (T₀ + δ_f)) t := by
    have hV_sh_deriv (τ : ℝ) (hτ : τ ∈ Set.Icc T₀ (T₀ + δ_f)) :
        HasDerivWithinAt (fun ρ ↦ inclusion hle (V (ρ - T₀) α)) (dtV (τ - T₀) α)
          (Set.Icc T₀ (T₀ + δ_f)) τ := by
      have haff : HasDerivWithinAt (fun ρ : ℝ ↦ ρ - T₀) 1 (Set.Icc T₀ (T₀ + δ_f)) τ :=
        ((hasDerivAt_id' τ).sub_const T₀).hasDerivWithinAt
      have hmap : Set.MapsTo (fun ρ : ℝ ↦ ρ - T₀) (Set.Icc T₀ (T₀ + δ_f)) (Set.Icc 0 δ_f) :=
        fun ρ hρ ↦ ⟨by linarith [hρ.1], by linarith [hρ.2]⟩
      have hc := (hV_deriv (τ - T₀) (hmap hτ) α).scomp τ haff hmap
      simpa only [Function.comp_def, one_smul] using hc
    have hpw := hasDerivWithinAt_piecewise_Icc (a := 0) (b := T₀) (c := T₀ + δ_f)
      hT₀.le (by linarith)
      (by simp only [sub_self, hV0])
      (by simp only [sub_self, hdt_match])
      (fun τ hτ ↦ hUext_deriv τ hτ α) hV_sh_deriv t ht
    have hdtW_eq : (if t ≤ T₀ then dtU_ext t α else dtV (t - T₀) α) = dtW t α := by
      by_cases hle' : t ≤ T₀ <;> simp only [dtW, hle', ↓reduceIte]
    rw [hdtW_eq] at hpw
    refine hpw.congr (fun τ _ ↦ ?_) ?_
    · by_cases hle' : τ ≤ T₀ <;> simp only [W, hle', ↓reduceIte]
    · by_cases hle' : t ≤ T₀ <;> simp only [W, hle', ↓reduceIte]
  refine ⟨δ_f, W, dtW, hδf_pos, by linarith, ?_, hW_cont, hdtW_cont, hW_deriv, ?_, ?_⟩
  · simp only [W, hT₀.le, ↓reduceIte, (hExt_eq 0 ⟨le_rfl, hT₀⟩).1, hU0]
  · intro t ht x
    rcases lt_trichotomy t T₀ with hlt | rfl | hgt
    · simp only [W, hlt.le, ↓reduceIte, (hExt_eq t ⟨ht.1, hlt⟩).1]
      exact hK_sub (hU_K t ⟨ht.1, hlt⟩ x)
    · simp only [W, le_refl, ↓reduceIte]; exact hK_sub (hUend_K x)
    · simp only [W, not_le.mpr hgt, ↓reduceIte]
      exact hV_mem (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ x
  · intro t ht x α
    rcases lt_trichotomy t T₀ with hlt | rfl | hgt
    · simp only [W, dtW, hlt.le, ↓reduceIte, (hExt_eq t ⟨ht.1, hlt⟩).1, (hExt_eq t ⟨ht.1, hlt⟩).2]
      exact hpde t ⟨ht.1, hlt⟩ x α
    · have h0 := hV_pde 0 ⟨le_rfl, hδf_pos.le⟩ x α
      rw [hV0] at h0
      simpa only [W, dtW, le_refl, ↓reduceIte, hdt_match] using h0
    · simp only [W, dtW, not_le.mpr hgt, ↓reduceIte]
      exact hV_pde (t - T₀) ⟨by linarith, by linarith [ht.2]⟩ x α

end ContinuationExtension

section MaximalSolution

variable {d M : ℕ}

/-- **Kato–Majda Maximal `H^s` Existence, Uniqueness, and Continuation Criterion**:
for any smooth quasilinear Friedrichs symmetric hyperbolic system `(𝒜₀, 𝒜, ℱ)` on an open domain
`𝒪 ⊆ ℂ^M`, regularity `s > d / 2 + 1`, and initial datum `U₀ ∈ H^s` taking values in a compact
`K₀ ⊆ 𝒪`, constructs the maximal lifespan `Tstar ∈ (0, ∞]` and maximal classical `H^s` solution
`(U, dtU)` on `[0, Tstar)`, unique on every `[0, T')` (`0 < T' ≤ Tstar`), satisfying the
global-existence / compact-escape / gradient-blow-up alternative. -/
theorem exists_km_maximal_solution {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) {K₀ : Set (Fin M → ℂ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ 𝒪) (hU₀ : ∀ x, kmRep (by linarith) U₀ x ∈ K₀) :
    ∃ (Tstar : WithTop ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
      (0 : WithTop ℝ) < Tstar ∧
      ContinuousOn U {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar} ∧
      ContinuousOn dtU {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar} ∧
      (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}, ∀ α,
        HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
          (dtU t α) {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar} t) ∧
      U 0 = U₀ ∧
      ContDiffOn ℝ 1 (Function.uncurry fun t ↦ kmRep (by linarith) (U t))
        ({t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar} ×ˢ Set.univ) ∧
      (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}, ∀ x,
        kmRep (by linarith) (U t) x ∈ 𝒪 ∧
        DifferentiableAt ℝ (kmRep (by linarith) (U t)) x ∧
        ∀ α, HasDerivWithinAt (fun τ ↦ kmRep (by linarith) (U τ) x α)
          (kmRep (by linarith) (dtU t) x α)
          {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar} t) ∧
      (∀ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}, ∀ x α,
        (∑ β, 𝒜₀ (kmRep (by linarith) (U t) x) α β * kmRep (by linarith) (dtU t) x β) +
          (∑ j, ∑ β, 𝒜 j (kmRep (by linarith) (U t) x) α β *
            fderiv ℝ (fun y ↦ kmRep (by linarith) (U t) y β) x (EuclideanSpace.single j (1 : ℝ))) =
          ℱ (kmRep (by linarith) (U t) x) α) ∧
      (∀ T' : ℝ, 0 < T' → (T' : WithTop ℝ) ≤ Tstar →
        ∀ (V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
          (dtV : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
          ContinuousOn V (Set.Ico 0 T') → ContinuousOn dtV (Set.Ico 0 T') →
          (∀ t ∈ Set.Ico 0 T', ∀ α,
            HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (V τ α))
              (dtV t α) (Set.Ico 0 T') t) →
          V 0 = U₀ →
          (∀ t ∈ Set.Ico 0 T', ∀ x, kmRep (by linarith) (V t) x ∈ 𝒪) →
          (∀ t ∈ Set.Ico 0 T', ∀ x α,
            (∑ β, 𝒜₀ (kmRep (by linarith) (V t) x) α β * kmRep (by linarith) (dtV t) x β) +
              (∑ j, ∑ β, 𝒜 j (kmRep (by linarith) (V t) x) α β *
                fderiv ℝ (fun y ↦ kmRep (by linarith) (V t) y β) x
                  (EuclideanSpace.single j (1 : ℝ))) =
              ℱ (kmRep (by linarith) (V t) x) α) →
          ∀ t ∈ Set.Ico 0 T', V t = U t) ∧
      (Tstar = ⊤ ∨
        (∀ K : Set (Fin M → ℂ), IsCompact K → K ⊆ 𝒪 →
          ∃ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}, ∃ x,
            kmRep (by linarith) (U t) x ∉ K) ∨
        (∀ M_grad : ℝ, ∃ t ∈ {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}, ∃ x,
          M_grad < ‖fderiv ℝ (kmRep (by linarith) (U t)) x‖)) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  let 𝒮 : Set ℝ := {T : ℝ | ∃ U dtU, KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T U dtU}
  obtain ⟨T_loc, U_loc, dtU_loc, hTloc_pos, hUloc0, hUloc_c, hdtUloc_c, hUloc_d, hUloc_m,
      hUloc_p⟩ := exists_km_local_solution hSys hs U₀ hK₀ hK₀_sub hU₀
  have hTloc_sol : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T_loc U_loc dtU_loc :=
    ⟨hTloc_pos, hUloc0, hUloc_c, hdtUloc_c, hUloc_d, hUloc_m, hUloc_p⟩
  have hTstar_ex : ∃ Tstar : WithTop ℝ,
      (∀ T ∈ 𝒮, (T : WithTop ℝ) ≤ Tstar) ∧
      (∀ t : ℝ, (t : WithTop ℝ) < Tstar → ∃ T ∈ 𝒮, t < T) := by
    by_cases hB : BddAbove 𝒮
    · refine ⟨((sSup 𝒮 : ℝ) : WithTop ℝ), fun T hT ↦ WithTop.coe_le_coe.mpr (le_csSup hB hT),
        fun t ht ↦ ?_⟩
      obtain ⟨T, hT, htT⟩ :=
        (lt_csSup_iff hB ⟨T_loc, U_loc, dtU_loc, hTloc_sol⟩).mp (WithTop.coe_lt_coe.mp ht)
      exact ⟨T, hT, htT⟩
    · refine ⟨⊤, fun _ _ ↦ le_top, fun t _ ↦ ?_⟩
      obtain ⟨T, hT, htT⟩ := not_bddAbove_iff.mp hB t
      exact ⟨T, hT, htT⟩
  obtain ⟨Tstar, hmem_le_Tstar, hex_gt_raw⟩ := hTstar_ex
  have hTstar_pos : (0 : WithTop ℝ) < Tstar :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hTloc_sol.1)
      (hmem_le_Tstar T_loc ⟨U_loc, dtU_loc, hTloc_sol⟩)
  let dom : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < Tstar}
  have hex_gt (t : ℝ) (ht : t ∈ dom) :
      ∃ T : ℝ, t < T ∧ ∃ U dtU, KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T U dtU := by
    obtain ⟨T, hT, htT⟩ := hex_gt_raw t ht.2
    exact ⟨T, htT, hT⟩
  let U_max : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ) := fun t ↦
    if ht : t ∈ dom then (hex_gt t ht).choose_spec.2.choose t else 0
  let dtU_max : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun t ↦
    if ht : t ∈ dom then (hex_gt t ht).choose_spec.2.choose_spec.choose t else 0
  have hagree {T : ℝ} {U_T : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
      {dtU_T : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
      (hsol : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T U_T dtU_T) :
      ∀ t ∈ Set.Ico 0 T, U_max t = U_T t ∧ dtU_max t = dtU_T t := by
    intro t ht
    have hT_le : (T : WithTop ℝ) ≤ Tstar := hmem_le_Tstar T ⟨U_T, dtU_T, hsol⟩
    have ht_dom : t ∈ dom := ⟨ht.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr ht.2) hT_le⟩
    set T' := (hex_gt t ht_dom).choose
    have hT'_gt : t < T' := (hex_gt t ht_dom).choose_spec.1
    set U' := (hex_gt t ht_dom).choose_spec.2.choose
    set dtU' := (hex_gt t ht_dom).choose_spec.2.choose_spec.choose
    have hsol' : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ T' U' dtU' :=
      (hex_gt t ht_dom).choose_spec.2.choose_spec.choose_spec
    have huniq := km_icc_unique hSys hs hsol' hsol
    have ht_min : t ∈ Set.Icc 0 (min T' T) := ⟨ht.1, le_min hT'_gt.le ht.2.le⟩
    simp only [U_max, dtU_max, ht_dom, ↓reduceDIte]
    exact ⟨huniq.1 t ht_min, huniq.2 t ht_min⟩
  have hIco_mem_dom {t T : ℝ} (ht : t ∈ dom) (hlt : t < T) : Set.Ico 0 T ∈ 𝓝[dom] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio T, isOpen_Iio, hlt, fun τ hτ ↦ ⟨hτ.2.1, hτ.1⟩⟩
  have hU_cont : ContinuousOn U_max dom := by
    intro t ht
    obtain ⟨T, hlt, U_T, dtU_T, hsol⟩ := hex_gt t ht
    have hmem := hIco_mem_dom ht hlt
    exact ((hsol.2.2.1 t ⟨ht.1, hlt.le⟩).mono Set.Ico_subset_Icc_self
      |>.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun τ hτ ↦ (hagree hsol τ hτ).1)
      (hagree hsol t ⟨ht.1, hlt⟩).1
  have hdtU_cont : ContinuousOn dtU_max dom := by
    intro t ht
    obtain ⟨T, hlt, U_T, dtU_T, hsol⟩ := hex_gt t ht
    have hmem := hIco_mem_dom ht hlt
    exact ((hsol.2.2.2.1 t ⟨ht.1, hlt.le⟩).mono Set.Ico_subset_Icc_self
      |>.mono_of_mem_nhdsWithin hmem).congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun τ hτ ↦ (hagree hsol τ hτ).2)
      (hagree hsol t ⟨ht.1, hlt⟩).2
  have hderiv : ∀ t ∈ dom, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U_max τ α))
        (dtU_max t α) dom t := by
    intro t ht α
    obtain ⟨T, hlt, U_T, dtU_T, hsol⟩ := hex_gt t ht
    have hmem := hIco_mem_dom ht hlt
    have hd := (hsol.2.2.2.2.1 t ⟨ht.1, hlt.le⟩ α).mono_of_mem_nhdsWithin
      (Filter.mem_of_superset hmem Set.Ico_subset_Icc_self)
    rw [(hagree hsol t ⟨ht.1, hlt⟩).2]
    exact hd.congr_of_eventuallyEq
      (Filter.eventually_of_mem hmem fun τ hτ ↦ by simp only [(hagree hsol τ hτ).1])
      (by simp only [(hagree hsol t ⟨ht.1, hlt⟩).1])
  have hU_0 : U_max 0 = U₀ :=
    (hagree hTloc_sol 0 ⟨le_rfl, hTloc_sol.1⟩).1.trans hTloc_sol.2.1
  have hU_mem : ∀ t ∈ dom, ∀ x, kmRep hs0 (U_max t) x ∈ 𝒪 := by
    intro t ht x
    obtain ⟨T, hlt, U_T, dtU_T, hsol⟩ := hex_gt t ht
    rw [(hagree hsol t ⟨ht.1, hlt⟩).1]
    exact hsol.2.2.2.2.2.1 t ⟨ht.1, hlt.le⟩ x
  have hU_pde : ∀ t ∈ dom, ∀ x α,
      (∑ β, 𝒜₀ (kmRep hs0 (U_max t) x) α β * kmRep (by linarith) (dtU_max t) x β) +
        (∑ j, ∑ β, 𝒜 j (kmRep hs0 (U_max t) x) α β *
          fderiv ℝ (fun y ↦ kmRep hs0 (U_max t) y β) x (EuclideanSpace.single j (1 : ℝ))) =
        ℱ (kmRep hs0 (U_max t) x) α := by
    intro t ht x α
    obtain ⟨T, hlt, U_T, dtU_T, hsol⟩ := hex_gt t ht
    rw [(hagree hsol t ⟨ht.1, hlt⟩).1, (hagree hsol t ⟨ht.1, hlt⟩).2]
    exact hsol.2.2.2.2.2.2 t ⟨ht.1, hlt.le⟩ x α
  have hdom_udiff : UniqueDiffOn ℝ dom := by
    cases hTstar : Tstar with
    | top =>
      have hEq : dom = Set.Ici 0 := by
        ext t; simp [dom, hTstar, WithTop.coe_lt_top]
      rw [hEq]; exact uniqueDiffOn_Ici 0
    | coe T₀ =>
      have hEq : dom = Set.Ico 0 T₀ := by
        ext t; simp [dom, hTstar]
      rw [hEq]; exact uniqueDiffOn_Ico 0 T₀
  have hC1 : ContDiffOn ℝ 1 (Function.uncurry fun t ↦ kmRep hs0 (U_max t)) (dom ×ˢ Set.univ) :=
    km_contDiffOn_one_uncurry hdom_udiff hs hU_cont hdtU_cont hderiv
  -- Uniqueness on every `[0, T')` with `0 < T' ≤ Tstar`
  have huniq : ∀ T' : ℝ, 0 < T' → (T' : WithTop ℝ) ≤ Tstar →
      ∀ (V : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
        (dtV : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
        ContinuousOn V (Set.Ico 0 T') → ContinuousOn dtV (Set.Ico 0 T') →
        (∀ t ∈ Set.Ico 0 T', ∀ α,
          HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (V τ α))
            (dtV t α) (Set.Ico 0 T') t) →
        V 0 = U₀ →
        (∀ t ∈ Set.Ico 0 T', ∀ x, kmRep hs0 (V t) x ∈ 𝒪) →
        (∀ t ∈ Set.Ico 0 T', ∀ x α,
          (∑ β, 𝒜₀ (kmRep hs0 (V t) x) α β * kmRep (by linarith) (dtV t) x β) +
            (∑ j, ∑ β, 𝒜 j (kmRep hs0 (V t) x) α β *
              fderiv ℝ (fun y ↦ kmRep hs0 (V t) y β) x (EuclideanSpace.single j (1 : ℝ))) =
            ℱ (kmRep hs0 (V t) x) α) →
        ∀ t ∈ Set.Ico 0 T', V t = U_max t := by
    intro T' _ hT'_le V dtV hV_c hdtV_c hV_d hV0 hV_m hV_p t ht
    rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
    · exact hV0.trans hU_0.symm
    · have hsub_Ico : Set.Icc 0 t ⊆ Set.Ico 0 T' := fun τ hτ ↦ ⟨hτ.1, lt_of_le_of_lt hτ.2 ht.2⟩
      have hsub_dom : Set.Icc 0 t ⊆ dom := fun τ hτ ↦
        ⟨hτ.1, lt_of_lt_of_le (WithTop.coe_lt_coe.mpr (lt_of_le_of_lt hτ.2 ht.2)) hT'_le⟩
      have hsol_V : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ t V dtV :=
        ⟨ht_pos, hV0, hV_c.mono hsub_Ico, hdtV_c.mono hsub_Ico,
         fun τ hτ α ↦ (hV_d τ (hsub_Ico hτ) α).mono hsub_Ico,
         fun τ hτ x ↦ hV_m τ (hsub_Ico hτ) x,
         fun τ hτ x α ↦ hV_p τ (hsub_Ico hτ) x α⟩
      have hsol_U : KmSolIcc 𝒪 𝒜₀ 𝒜 ℱ hs U₀ t U_max dtU_max :=
        ⟨ht_pos, hU_0, hU_cont.mono hsub_dom, hdtU_cont.mono hsub_dom,
         fun τ hτ α ↦ (hderiv τ (hsub_dom hτ) α).mono hsub_dom,
         fun τ hτ x ↦ hU_mem τ (hsub_dom hτ) x,
         fun τ hτ x α ↦ hU_pde τ (hsub_dom hτ) x α⟩
      exact (km_icc_unique hSys hs hsol_V hsol_U).1 t ⟨ht.1, le_min le_rfl le_rfl⟩
  -- Blow-up / continuation criterion by contradiction
  have hcont : Tstar = ⊤ ∨
      (∀ K : Set (Fin M → ℂ), IsCompact K → K ⊆ 𝒪 →
        ∃ t ∈ dom, ∃ x, kmRep hs0 (U_max t) x ∉ K) ∨
      (∀ M_grad : ℝ, ∃ t ∈ dom, ∃ x, M_grad < ‖fderiv ℝ (kmRep hs0 (U_max t)) x‖) := by
    by_contra hneg
    push Not at hneg
    obtain ⟨hfin, ⟨K, hK, hK_sub, hU_K⟩, ⟨Mg_raw, hU_grad_raw⟩⟩ := hneg
    obtain ⟨T₀, hTstar_eq⟩ := WithTop.ne_top_iff_exists.mp hfin
    have hT₀ : 0 < T₀ := WithTop.coe_lt_coe.mp (hTstar_eq ▸ hTstar_pos)
    have hdom_eq : dom = Set.Ico 0 T₀ := by
      ext t; simp [dom, ← hTstar_eq]
    rw [hdom_eq] at hU_cont hdtU_cont hderiv hU_pde hU_K hU_grad_raw
    set Mg : ℝ := max Mg_raw 0
    obtain ⟨δ_f, W, dtW, hδf_pos, hW_sol⟩ := km_extend_beyond_T0 hSys hs hT₀ hU_0 hU_cont hdtU_cont
      hderiv hU_pde hK hK_sub hU_K (le_max_right _ _)
      (fun t ht x ↦ (hU_grad_raw t ht x).trans (le_max_left _ _))
    have hle_Tstar : ((T₀ + δ_f : ℝ) : WithTop ℝ) ≤ Tstar :=
      hmem_le_Tstar (T₀ + δ_f) ⟨W, dtW, hW_sol⟩
    rw [← hTstar_eq] at hle_Tstar
    have hle_real : T₀ + δ_f ≤ T₀ := WithTop.coe_le_coe.mp hle_Tstar
    linarith
  exact ⟨Tstar, U_max, dtU_max, hTstar_pos, hU_cont, hdtU_cont, hderiv, hU_0, hC1,
    fun t ht x ↦ ⟨hU_mem t ht x, km_spatial_differentiableAt hs (U_max t) x,
      fun α ↦ km_pointwise_time_deriv hs α (hderiv t ht α) x⟩,
    hU_pde, huniq, hcont⟩

end MaximalSolution

end TauCeti
