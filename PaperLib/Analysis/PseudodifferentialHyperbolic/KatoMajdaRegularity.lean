module

public import PaperLib.Analysis.PseudodifferentialHyperbolic.KatoMajdaLocal

/-!
# Kato–Majda Global Existence, Classical `C¹` Regularity, and Local Localization

This module completes the local well-posedness construction for smooth quasilinear symmetric
hyperbolic systems (`s > d / 2 + 1`):

* `TauCeti.exists_km_global_solution`: extracts a continuous `H^s` solution `(U, dtU)` on `[0, T]`
  (`T > 0`) of the globalized system `S : KmGlobalCoeff d M` from the mollified limit sequence
  `km_mollified_limit_seq`, proving `ContinuousOn dtU (Icc 0 T)`, `HasDerivWithinAt` of
  `inclusion (U · α)` in `H^{s - 1}`, and the exact `H^{s - 1}` PDE.
* `TauCeti.km_contDiffOn_one_uncurry`, `TauCeti.km_spatial_differentiableAt`,
  `TauCeti.km_pointwise_time_deriv`, `TauCeti.km_pointwise_pde_iff_hsub1`: classical `C¹`
  spacetime regularity of `sobolevVectorRep`/`kmRep` on any `UniqueDiffOn` time domain `I` and
  exact equivalence between the `H^{s - 1}` PDE and the pointwise PDE.
* `TauCeti.exists_km_local_solution`: local classical `H^s` existence on `[0, T]` (`0 < T`) for
  any smooth quasilinear symmetric hyperbolic system `(𝒜₀, 𝒜, ℱ)` on an open state domain `𝒪`
  with initial data in a compact subset `K₀ ⊆ 𝒪`.
-/

open MeasureTheory Filter Topology Real BesselPotentialSpace
open scoped Matrix ComplexConjugate InnerProductSpace FourierTransform
  BesselPotentialSpace ZeroAtInfty SchwartzMap

public section

namespace TauCeti

section GlobalExistence

variable {d M : ℕ}

/-- Continuity on `Icc 0 T` of `t ↦ kmApplyMatBessel hr Ac (G (U t)) (V t)` when `U, V` are
continuous into `H^r` (`r > d / 2`). -/
private lemma continuousOn_kmApplyMatBessel_comp {r T : ℝ} (hr : (d : ℝ) / 2 < r)
    (Ac : Matrix (Fin M) (Fin M) ℂ) (G : Fin M → Fin M → 𝓢(kmStateSpace M, ℂ))
    {U V : ℝ → Fin M → H^{r}(CoordinateSpace d, ℂ)}
    (hU : ContinuousOn U (Set.Icc 0 T)) (hV : ContinuousOn V (Set.Icc 0 T)) :
    ContinuousOn (fun t ↦ kmApplyMatBessel hr Ac
      (fun p q ↦ besselCompS (by rw [finrank_euclideanSpace_fin]; linarith) (G p q) (U t))
      (V t)) (Set.Icc 0 T) := by
  have hr' : Module.finrank ℝ (CoordinateSpace d) < 2 * r := by
    rw [finrank_euclideanSpace_fin]; linarith
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hU
  obtain ⟨Rv, hRv⟩ := isCompact_Icc.exists_bound_of_continuousOn hV
  obtain ⟨L, hL0, hL⟩ := exists_norm_kmApplyMatBessel_sub_ball_le (d := d) hr Ac G Ru Rv
  rw [continuousOn_pi]
  intro α t₀ ht₀
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero'
    (g := fun t ↦ L * (∑ β : Fin M, ‖U t β - U t₀ β‖ + ∑ β : Fin M, ‖V t β - V t₀ β‖))
    (Eventually.of_forall fun _ ↦ norm_nonneg _)
    (eventually_nhdsWithin_of_forall fun t ht ↦
      hL (U t) (U t₀) (V t) (V t₀)
        (fun β ↦ (norm_le_pi_norm (U t) β).trans (hRu t ht))
        (fun β ↦ (norm_le_pi_norm (U t₀) β).trans (hRu t₀ ht₀))
        (fun β ↦ (norm_le_pi_norm (V t) β).trans (hRv t ht)) α) ?_
  have hU_sum : Tendsto (fun t ↦ ∑ β : Fin M, ‖U t β - U t₀ β‖)
      (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun β _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuousOn_pi.mp hU β) t₀ ht₀)
  have hV_sum : Tendsto (fun t ↦ ∑ β : Fin M, ‖V t β - V t₀ β‖)
      (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun β _ ↦
      tendsto_iff_norm_sub_tendsto_zero.mp ((continuousOn_pi.mp hV β) t₀ ht₀)
  simpa using (hU_sum.add hV_sum).const_mul L

/-- Continuity in `H^{s - 1}` of the unmollified PDE time derivative
`A₀(U)⁻¹ (F(U) - ∑_j A_j(U) ∂_j U)` when `U` is continuous in `H^s` on `[0, T]`. -/
private lemma km_continuousOn_dtU (S : KmGlobalCoeff d M) {s T : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hU : ContinuousOn U (Set.Icc 0 T)) :
    have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
    have hle : s - 1 ≤ s := sub_le_self s zero_le_one
    ContinuousOn (fun t ↦ kmApplyMatBessel hs1 S.a0InvConst
      (kmMatBesselInv S hs1 (fun β ↦ inclusion hle (U t β)))
      (fun β ↦ kmVecBesselF S hs1 (fun γ ↦ inclusion hle (U t γ)) β -
        kmMollFluxSub1 S hs 0 (U t) β)) (Set.Icc 0 T) := by
  intro hs1 hle
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hU_inc : ContinuousOn (fun t (β : Fin M) ↦ inclusion hle (U t β)) (Set.Icc 0 T) :=
    continuousOn_pi.mpr fun β ↦
      (inclusion hle).continuous.comp_continuousOn (continuousOn_pi.mp hU β)
  obtain ⟨Ru, hRu⟩ := isCompact_Icc.exists_bound_of_continuousOn hU_inc
  have hF_cont : ContinuousOn
      (fun t (β : Fin M) ↦ kmVecBesselF S hs1 (fun γ ↦ inclusion hle (U t γ)) β)
      (Set.Icc 0 T) := by
    rw [continuousOn_pi]
    intro β
    obtain ⟨Lf, _, hLf⟩ := exists_norm_besselCompS_sub_ball_le (d := d) hs1 (S.gF β) Ru
    intro t₀ ht₀
    rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero'
      (g := fun t ↦ Lf * ∑ γ : Fin M, ‖inclusion hle (U t γ) - inclusion hle (U t₀ γ)‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (eventually_nhdsWithin_of_forall fun t ht ↦
        hLf _ _ (fun γ ↦ (norm_le_pi_norm _ γ).trans (hRu t ht))
          (fun γ ↦ (norm_le_pi_norm _ γ).trans (hRu t₀ ht₀))) ?_
    have hsum : Tendsto (fun t ↦
        ∑ γ : Fin M, ‖inclusion hle (U t γ) - inclusion hle (U t₀ γ)‖)
        (𝓝[Set.Icc 0 T] t₀) (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ fun γ _ ↦
        tendsto_iff_norm_sub_tendsto_zero.mp ((continuousOn_pi.mp hU_inc γ) t₀ ht₀)
    simpa using hsum.const_mul Lf
  have hFlux_cont : ContinuousOn (fun t ↦ kmMollFluxSub1 S hs 0 (U t)) (Set.Icc 0 T) := by
    have heq : (fun t ↦ kmMollFluxSub1 S hs 0 (U t)) = fun t α ↦
        ∑ j : Fin d, kmApplyMatBessel hs1 (S.aConst j)
          (kmMatBessel S hs1 j (fun β ↦ inclusion hle (U t β)))
          (fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U t β)) α := by
      funext t α; exact kmMollFluxSub1_zero S hs (U t) α
    rw [heq, continuousOn_pi]
    intro α
    refine continuousOn_finsetSum Finset.univ fun j _ ↦ ?_
    have hDj : ContinuousOn (fun t (β : Fin M) ↦
        besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U t β)) (Set.Icc 0 T) :=
      continuousOn_pi.mpr fun β ↦
        (besselLineDerivCLM s _).continuous.comp_continuousOn (continuousOn_pi.mp hU β)
    exact continuousOn_pi.mp
      (continuousOn_kmApplyMatBessel_comp hs1 (S.aConst j) (S.G j) hU_inc hDj) α
  exact continuousOn_kmApplyMatBessel_comp hs1 S.a0InvConst S.gInv hU_inc
    (hF_cont.sub hFlux_cont)

/-- `L²` norm bound for `besselLineDerivCLM s v u` controlled by the `H¹` norm of `u`. -/
private lemma norm_toLp_inclusion_besselLineDeriv_le {s : ℝ} (hs : 1 ≤ s)
    (v : CoordinateSpace d) (u : H^{s}(CoordinateSpace d, ℂ)) :
    ‖(inclusion (sub_nonneg.mpr hs) (besselLineDerivCLM s v u)).toLp‖ ≤
      ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) 1 v‖ *
        ‖inclusion hs u‖ := by
  have heq : (inclusion (sub_nonneg.mpr hs) (besselLineDerivCLM s v u)).toLp =
      (inclusion (sub_nonneg.mpr le_rfl)
        (besselLineDerivCLM 1 v (inclusion hs u))).toLp := by
    apply (Lp.fourierTransformₗᵢ (CoordinateSpace d) ℂ).injective
    apply Lp.ext
    have h1 := BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq
      (s := s) hs v u
    have h2 := BesselPotentialSpace.fourier_inclusion_besselLineDerivCLM_ae_eq
      (s := 1) le_rfl v (inclusion hs u)
    rw [BesselPotentialSpace.inclusion_inclusion hs zero_le_one] at h2
    filter_upwards [h1, h2] with ξ hξ1 hξ2
    exact hξ1.trans hξ2.symm
  rw [heq, BesselPotentialSpace.norm_toLp_eq]
  calc ‖inclusion (sub_nonneg.mpr le_rfl) (besselLineDerivCLM 1 v (inclusion hs u))‖
      ≤ ‖besselLineDerivCLM 1 v (inclusion hs u)‖ :=
        ((inclusion _).le_opNorm _).trans
          (mul_le_of_le_one_left (norm_nonneg _) (norm_inclusion_le _))
    _ ≤ ‖besselLineDerivCLM 1 v‖ * ‖inclusion hs u‖ :=
        (besselLineDerivCLM 1 v).le_opNorm _

/-- Quantitative `L²` mollification error `‖(inc (J_ε w - w)).toLp‖ ≤ ε^σ * ‖w‖` for `w ∈ H^r`
with `0 < r` and `σ = min r 1`. -/
private lemma norm_toLp_inclusion_kmMollCLM_sub_le {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 ≤ ε)
    (w : H^{r}(CoordinateSpace d, ℂ)) :
    ‖(inclusion hr (kmMollCLM r ε w - w)).toLp‖ ≤ ε ^ min r 1 * ‖w‖ := by
  set σ : ℝ := min r 1
  have hσ0 : 0 ≤ σ := le_min hr zero_le_one
  have hσ1 : σ ≤ 1 := min_le_right r 1
  have hσr : σ ≤ r := min_le_left r 1
  rw [BesselPotentialSpace.norm_toLp_eq, map_sub, inclusion_kmMollCLM hr, norm_sub_rev,
    ← BesselPotentialSpace.inclusion_inclusion hσr hσ0]
  have hinc : ‖inclusion hσr w‖ ≤ ‖w‖ :=
    ((inclusion hσr).le_opNorm w).trans
      (mul_le_of_le_one_left (norm_nonneg w) (norm_inclusion_le hσr))
  exact (norm_sub_kmMollCLM_zero_le hσ0 hσ1 hε (inclusion hσr w)).trans
    (mul_le_mul_of_nonneg_left hinc (Real.rpow_nonneg hε σ))

/-- Triangle bound for the `L²` difference of two `kmMatMulLp` applications. -/
private lemma norm_kmMatMulLp_sub_le (Ac : Matrix (Fin M) (Fin M) ℂ)
    (B₁ B₂ : Fin M → Fin M → C₀(CoordinateSpace d, ℂ))
    (v₁ v₂ : Fin M → Lp ℂ 2 (volume : Measure (CoordinateSpace d))) (α : Fin M) :
    ‖kmMatMulLp Ac B₁ v₁ α - kmMatMulLp Ac B₂ v₂ α‖ ≤
      ∑ β : Fin M, ((‖Ac α β‖ + ‖B₂ α β‖) * ‖v₁ β - v₂ β‖ +
        ‖B₁ α β - B₂ α β‖ * ‖v₁ β‖) := by
  have hrew : kmMatMulLp Ac B₁ v₁ α - kmMatMulLp Ac B₂ v₂ α =
      ∑ β : Fin M, (Ac α β • (v₁ β - v₂ β) +
        c0MulLp (B₁ α β - B₂ α β) (v₁ β) +
        c0MulLp (B₂ α β) (v₁ β - v₂ β)) := by
    simp only [kmMatMulLp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    simp only [smul_sub, map_sub, sub_apply]
    abel
  rw [hrew]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ ↦ ?_)
  have h1 : ‖Ac α β • (v₁ β - v₂ β)‖ = ‖Ac α β‖ * ‖v₁ β - v₂ β‖ := norm_smul _ _
  have h2 : ‖c0MulLp (B₁ α β - B₂ α β) (v₁ β)‖ ≤ ‖B₁ α β - B₂ α β‖ * ‖v₁ β‖ :=
    norm_c0MulLp_le _ _
  have h3 : ‖c0MulLp (B₂ α β) (v₁ β - v₂ β)‖ ≤ ‖B₂ α β‖ * ‖v₁ β - v₂ β‖ :=
    norm_c0MulLp_le _ _
  calc ‖Ac α β • (v₁ β - v₂ β) + c0MulLp (B₁ α β - B₂ α β) (v₁ β) +
          c0MulLp (B₂ α β) (v₁ β - v₂ β)‖
      ≤ ‖Ac α β • (v₁ β - v₂ β) + c0MulLp (B₁ α β - B₂ α β) (v₁ β)‖ +
          ‖c0MulLp (B₂ α β) (v₁ β - v₂ β)‖ := norm_add_le _ _
    _ ≤ (‖Ac α β • (v₁ β - v₂ β)‖ + ‖c0MulLp (B₁ α β - B₂ α β) (v₁ β)‖) +
          ‖c0MulLp (B₂ α β) (v₁ β - v₂ β)‖ :=
        add_le_add (norm_add_le _ _) le_rfl
    _ ≤ (‖Ac α β‖ * ‖v₁ β - v₂ β‖ + ‖B₁ α β - B₂ α β‖ * ‖v₁ β‖) +
          ‖B₂ α β‖ * ‖v₁ β - v₂ β‖ := by linarith
    _ = (‖Ac α β‖ + ‖B₂ α β‖) * ‖v₁ β - v₂ β‖ + ‖B₁ α β - B₂ α β‖ * ‖v₁ β‖ := by ring

/-- Uniform `L²` convergence on `[0, T]` of the mollified ODE RHS `kmMollRhs S hs (ε n) (u n τ)`
to the unmollified `H^{s - 1}` time derivative `dtU τ`. -/
private lemma km_l2_unif_mollRhs_dtU (S : KmGlobalCoeff d M) {s T R C_rate : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (hR : 0 ≤ R) (hC_rate : 0 ≤ C_rate)
    {u : ℕ → ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    (hu_bd : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ α, ‖u n t α‖ ≤ R)
    (hU_bd : ∀ t ∈ Set.Icc 0 T, ∀ α, ‖U t α‖ ≤ R)
    (hrate : ∀ n, ∀ t ∈ Set.Icc 0 T, ∀ α,
      ‖inclusion (by linarith [Nat.cast_nonneg (α := ℝ) d] : 0 ≤ s)
        (u n t α - U t α)‖ ≤ C_rate * (1 / ((n : ℝ) + 1)) ^ min (s - 1) 1) :
    have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
    have hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
    have hle : s - 1 ≤ s := sub_le_self s zero_le_one
    let dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun τ ↦
      kmApplyMatBessel hs1 S.a0InvConst
        (kmMatBesselInv S hs1 (fun β ↦ inclusion hle (U τ β)))
        (fun β ↦ kmVecBesselF S hs1 (fun γ ↦ inclusion hle (U τ γ)) β -
          kmMollFluxSub1 S hs 0 (U τ) β)
    ∃ a : ℕ → ℝ, Tendsto a atTop (𝓝 0) ∧ ∀ n : ℕ, ∀ τ ∈ Set.Icc 0 T, ∀ α,
      ‖(inclusion hs0 (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n τ) α)).toLp -
        (inclusion hs1_0 (dtU τ α)).toLp‖ ≤ a n := by
  intro hs0 hs1 hs1_0 hle dtU
  have hs_pos : 0 < s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have h1s : 1 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  set σ : ℝ := min (s - 1) 1
  have hσ_pos : 0 < σ := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos (n : ℕ) : 0 < ε n := by dsimp only [ε]; positivity
  have hε_tend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow_σ : Tendsto (fun n ↦ (ε n) ^ σ) atTop (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp hε_tend
    rwa [Real.zero_rpow hσ_pos.ne'] at h
  -- Uniform interpolation rates in `H^{s - 1}` and `H¹`
  have hexp_s1 : 0 < 1 - (s - 1) / s := by rw [sub_pos, div_lt_one hs_pos]; linarith
  have hexp_h1 : 0 < 1 - 1 / s := by
    rw [sub_pos, div_lt_one hs_pos]; linarith [Nat.cast_nonneg (α := ℝ) d]
  let δ_s1 : ℕ → ℝ := fun n ↦
    (C_rate * (ε n) ^ σ) ^ (1 - (s - 1) / s) * (2 * R) ^ ((s - 1) / s)
  let δ_h1 : ℕ → ℝ := fun n ↦
    (C_rate * (ε n) ^ σ) ^ (1 - 1 / s) * (2 * R) ^ (1 / s)
  have hδ_s1_tend : Tendsto δ_s1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C_rate * (ε n) ^ σ) atTop (𝓝 0) := by
      simpa using hpow_σ.const_mul C_rate
    have h2 := (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_s1.le)).tendsto.comp h1
    rw [Real.zero_rpow hexp_s1.ne'] at h2
    simpa only [δ_s1, Function.comp_def, zero_mul] using
      h2.mul_const ((2 * R) ^ ((s - 1) / s))
  have hδ_h1_tend : Tendsto δ_h1 atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ C_rate * (ε n) ^ σ) atTop (𝓝 0) := by
      simpa using hpow_σ.const_mul C_rate
    have h2 := (Real.continuousAt_rpow_const 0 _ (Or.inr hexp_h1.le)).tendsto.comp h1
    rw [Real.zero_rpow hexp_h1.ne'] at h2
    simpa only [δ_h1, Function.comp_def, zero_mul] using h2.mul_const ((2 * R) ^ (1 / s))
  have hdiff_s1 (n : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) (α : Fin M) :
      ‖inclusion hle (u n τ α) - inclusion hle (U τ α)‖ ≤ δ_s1 n := by
    rw [← map_sub]
    refine (norm_inclusion_le_rpow_mul_rpow hs1_0 hle hs_pos (u n τ α - U τ α)).trans ?_
    have hsub : ‖u n τ α - U τ α‖ ≤ 2 * R := by
      calc ‖u n τ α - U τ α‖ ≤ ‖u n τ α‖ + ‖U τ α‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hu_bd n τ hτ α) (hU_bd τ hτ α)
        _ = 2 * R := by ring
    exact mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (hrate n τ hτ α) hexp_s1.le)
      (Real.rpow_le_rpow (norm_nonneg _) hsub (by positivity))
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
  have hdiff_h1 (n : ℕ) (τ : ℝ) (hτ : τ ∈ Set.Icc 0 T) (α : Fin M) :
      ‖inclusion h1s (u n τ α - U τ α)‖ ≤ δ_h1 n := by
    refine (norm_inclusion_le_rpow_mul_rpow zero_le_one h1s hs_pos (u n τ α - U τ α)).trans ?_
    have hsub : ‖u n τ α - U τ α‖ ≤ 2 * R := by
      calc ‖u n τ α - U τ α‖ ≤ ‖u n τ α‖ + ‖U τ α‖ := norm_sub_le _ _
        _ ≤ R + R := add_le_add (hu_bd n τ hτ α) (hU_bd τ hτ α)
        _ = 2 * R := by ring
    exact mul_le_mul
      (Real.rpow_le_rpow (norm_nonneg _) (hrate n τ hτ α) hexp_h1.le)
      (Real.rpow_le_rpow (norm_nonneg _) hsub (by positivity))
      (Real.rpow_nonneg (norm_nonneg _) _) (Real.rpow_nonneg (by positivity) _)
  -- Uniform `H^{s - 1}` Lipschitz & ball bounds for `gInv`, `G j`, `gF`, and flux terms
  set C_inf : ℝ := ‖toZeroAtInftyCLM (E := CoordinateSpace d) (F := ℂ) hs1'‖
  choose C_inv hC_inv0 hC_inv using
    fun p q ↦ exists_norm_besselCompS_ball_le (d := d) hs1 (S.gInv p q) R
  choose L_inv hL_inv0 hL_inv using
    fun p q ↦ exists_norm_besselCompS_sub_ball_le (d := d) hs1 (S.gInv p q) R
  choose C_G hC_G0 hC_G using
    fun j p q ↦ exists_norm_besselCompS_ball_le (d := d) hs1 (S.G j p q) R
  choose L_G hL_G0 hL_G using
    fun j p q ↦ exists_norm_besselCompS_sub_ball_le (d := d) hs1 (S.G j p q) R
  choose C_F hC_F0 hC_F using
    fun β ↦ exists_norm_besselCompS_ball_le (d := d) hs1 (S.gF β) R
  choose L_F hL_F0 hL_F using
    fun β ↦ exists_norm_besselCompS_sub_ball_le (d := d) hs1 (S.gF β) R
  choose C_Aj hC_Aj0 hC_Aj using
    fun j ↦ exists_norm_kmApplyMatBessel_ball_le (d := d) hs1 (S.aConst j) (S.G j) R
  set K_Ds : ℝ := ∑ j : Fin d, ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
    (EuclideanSpace.single j (1 : ℝ))‖
  set K_D1 : ℝ := ∑ j : Fin d, ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) 1
    (EuclideanSpace.single j (1 : ℝ))‖
  have hK_Ds_le (j : Fin d) :
      ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ K_Ds :=
    Finset.single_le_sum
      (f := fun i : Fin d ↦ ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) s
        (EuclideanSpace.single i (1 : ℝ))‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  have hK_D1_le (j : Fin d) :
      ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) 1
        (EuclideanSpace.single j (1 : ℝ))‖ ≤ K_D1 :=
    Finset.single_le_sum
      (f := fun i : Fin d ↦ ‖besselLineDerivCLM (E := CoordinateSpace d) (F := ℂ) 1
        (EuclideanSpace.single i (1 : ℝ))‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)
  set K_F_b : ℝ := ∑ β : Fin M, C_F β
  set K_F_L : ℝ := ∑ β : Fin M, L_F β
  set K_Aj_b : ℝ := ∑ j : Fin d, C_Aj j
  set K_G_b : ℝ := ∑ j : Fin d, ∑ p : Fin M, ∑ q : Fin M,
    (‖S.aConst j p q‖ + C_inf * C_G j p q * ((M : ℝ) * R))
  set K_G_L : ℝ := ∑ j : Fin d, ∑ p : Fin M, ∑ q : Fin M, C_inf * L_G j p q
  set K_inv_b : ℝ := ∑ p : Fin M, ∑ q : Fin M,
    (‖S.a0InvConst p q‖ + C_inf * C_inv p q * ((M : ℝ) * R))
  set K_inv_L : ℝ := ∑ p : Fin M, ∑ q : Fin M, C_inf * L_inv p q
  have hK_F_b0 : 0 ≤ K_F_b := Finset.sum_nonneg fun _ _ ↦ hC_F0 _
  have hK_F_L0 : 0 ≤ K_F_L := Finset.sum_nonneg fun _ _ ↦ hL_F0 _
  have hK_Aj_b0 : 0 ≤ K_Aj_b := Finset.sum_nonneg fun _ _ ↦ hC_Aj0 _
  have hK_G_b0 : 0 ≤ K_G_b := Finset.sum_nonneg fun j _ ↦ Finset.sum_nonneg fun p _ ↦
    Finset.sum_nonneg fun q _ ↦ add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (hC_G0 j p q)) (mul_nonneg (Nat.cast_nonneg _) hR))
  have hK_G_L0 : 0 ≤ K_G_L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (norm_nonneg _) (hL_G0 _ _ _)
  have hK_inv_b0 : 0 ≤ K_inv_b := Finset.sum_nonneg fun p _ ↦ Finset.sum_nonneg fun q _ ↦
    add_nonneg (norm_nonneg _)
      (mul_nonneg (mul_nonneg (norm_nonneg _) (hC_inv0 p q)) (mul_nonneg (Nat.cast_nonneg _) hR))
  have hK_inv_L0 : 0 ≤ K_inv_L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (norm_nonneg _) (hL_inv0 _ _)
  -- Step 1: Uniform `L²` bound on `F(u n) - Flux(ε_n, u n)` and convergence to `F(U) - Flux(0, U)`
  set M_V : ℝ := K_F_b * ((M : ℝ) * R) + K_Aj_b * ((M : ℝ) * (K_Ds * R))
  let δ_flux : ℕ → ℝ := fun n ↦
    K_Aj_b * ((M : ℝ) * (K_Ds * R)) * (ε n) ^ σ +
    K_G_b * (K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n) +
    K_G_L * ((M : ℝ) * δ_s1 n) * (K_Ds * R)
  let δ_V : ℕ → ℝ := fun n ↦ K_F_L * ((M : ℝ) * δ_s1 n) + δ_flux n
  let a : ℕ → ℝ := fun n ↦ K_inv_b * δ_V n + K_inv_L * ((M : ℝ) * δ_s1 n) * M_V
  have hδ_flux_tend : Tendsto δ_flux atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ K_Aj_b * ((M : ℝ) * (K_Ds * R)) * (ε n) ^ σ) atTop (𝓝 0) := by
      simpa using hpow_σ.const_mul (K_Aj_b * ((M : ℝ) * (K_Ds * R)))
    have h2 : Tendsto (fun n ↦ K_G_b * (K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n)) atTop (𝓝 0) := by
      have ha : Tendsto (fun n ↦ K_Ds * R * (ε n) ^ σ) atTop (𝓝 0) := by
        simpa using hpow_σ.const_mul (K_Ds * R)
      have hb : Tendsto (fun n ↦ K_D1 * δ_h1 n) atTop (𝓝 0) := by
        simpa using hδ_h1_tend.const_mul K_D1
      simpa using (ha.add hb).const_mul K_G_b
    have h3 : Tendsto (fun n ↦ K_G_L * ((M : ℝ) * δ_s1 n) * (K_Ds * R)) atTop (𝓝 0) := by
      simpa using (((hδ_s1_tend.const_mul (M : ℝ)).const_mul K_G_L).mul_const (K_Ds * R))
    simpa [δ_flux] using (h1.add h2).add h3
  have hδ_V_tend : Tendsto δ_V atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ K_F_L * ((M : ℝ) * δ_s1 n)) atTop (𝓝 0) := by
      simpa using (hδ_s1_tend.const_mul (M : ℝ)).const_mul K_F_L
    simpa [δ_V] using h1.add hδ_flux_tend
  have ha_tend : Tendsto a atTop (𝓝 0) := by
    have h1 : Tendsto (fun n ↦ K_inv_b * δ_V n) atTop (𝓝 0) := by
      simpa using hδ_V_tend.const_mul K_inv_b
    have h2 : Tendsto (fun n ↦ K_inv_L * ((M : ℝ) * δ_s1 n) * M_V) atTop (𝓝 0) := by
      simpa using (((hδ_s1_tend.const_mul (M : ℝ)).const_mul K_inv_L).mul_const M_V)
    simpa [a] using h1.add h2
  have hinc_le : ∀ {r₁ r₂ : ℝ} (h : r₁ ≤ r₂) (w : H^{r₂}(CoordinateSpace d, ℂ)),
      ‖inclusion h w‖ ≤ ‖w‖ := fun h w ↦
    ((inclusion h).le_opNorm w).trans (mul_le_of_le_one_left (norm_nonneg w) (norm_inclusion_le h))
  have hmoll_le : ∀ (r δ : ℝ) (w : H^{r}(CoordinateSpace d, ℂ)), ‖kmMollCLM r δ w‖ ≤ ‖w‖ :=
    fun r δ w ↦
      ((kmMollCLM r δ).le_opNorm w).trans
        (mul_le_of_le_one_left (norm_nonneg w) (norm_kmMollCLM_le r δ))
  refine ⟨a, ha_tend, fun n τ hτ α ↦ ?_⟩
  let un1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (u n τ β)
  let U1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U τ β)
  have hun1_bd (β : Fin M) : ‖un1 β‖ ≤ R := (hinc_le hle _).trans (hu_bd n τ hτ β)
  have hU1_bd (β : Fin M) : ‖U1 β‖ ≤ R := (hinc_le hle _).trans (hU_bd τ hτ β)
  have hsum_un1 : ∑ β : Fin M, ‖un1 β‖ ≤ (M : ℝ) * R := by
    calc ∑ β : Fin M, ‖un1 β‖ ≤ ∑ _β : Fin M, R := Finset.sum_le_sum fun β _ ↦ hun1_bd β
      _ = (M : ℝ) * R := by simp
  have hsum_U1 : ∑ β : Fin M, ‖U1 β‖ ≤ (M : ℝ) * R := by
    calc ∑ β : Fin M, ‖U1 β‖ ≤ ∑ _β : Fin M, R := Finset.sum_le_sum fun β _ ↦ hU1_bd β
      _ = (M : ℝ) * R := by simp
  have hsum_diff : ∑ β : Fin M, ‖un1 β - U1 β‖ ≤ (M : ℝ) * δ_s1 n := by
    calc ∑ β : Fin M, ‖un1 β - U1 β‖ ≤ ∑ _β : Fin M, δ_s1 n :=
          Finset.sum_le_sum fun β _ ↦ hdiff_s1 n τ hτ β
      _ = (M : ℝ) * δ_s1 n := by simp
  -- Identity for `inclusion hle (kmMollRhs ...)` in `H^{s - 1}`
  let Vn : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦
    kmVecBesselF S hs1 un1 β - kmMollFluxSub1 S hs (ε n) (u n τ) β
  let VU : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦
    kmVecBesselF S hs1 U1 β - kmMollFluxSub1 S hs 0 (U τ) β
  have hrhs_eq : inclusion hle (kmMollRhs S hs (ε n) (hε_pos n) (u n τ) α) =
      kmApplyMatBessel hs1 S.a0InvConst (kmMatBesselInv S hs1 un1) Vn α := by
    have h0 : (fun β ↦ kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 un1)
        (fun γ ↦ inclusion hle (kmMollRhs S hs (ε n) (hε_pos n) (u n τ) γ)) β) = Vn :=
      funext fun β ↦ kmApplyMatBessel_mat₀_inclusion_kmMollRhs S hs (ε n) (hε_pos n) (u n τ) β
    rw [← h0, kmApplyMatBessel_matInv_mat₀ S hs1 un1]
  have hinc_eq : (inclusion hs0 (kmMollRhs S hs (ε n) (hε_pos n) (u n τ) α)).toLp =
      (inclusion hs1_0
        (kmApplyMatBessel hs1 S.a0InvConst (kmMatBesselInv S hs1 un1) Vn α)).toLp := by
    rw [← hrhs_eq, BesselPotentialSpace.inclusion_inclusion hle hs1_0]
  rw [hinc_eq, toLp_inclusion_kmApplyMatBessel, toLp_inclusion_kmApplyMatBessel]
  -- Bound `‖(inclusion hs1_0 (Vn β)).toLp‖ ≤ M_V`
  have hVn_bd (β : Fin M) : ‖(inclusion hs1_0 (Vn β)).toLp‖ ≤ M_V := by
    rw [BesselPotentialSpace.norm_toLp_eq]
    refine (hinc_le hs1_0 _).trans ((norm_sub_le _ _).trans ?_)
    have hF_le : ‖kmVecBesselF S hs1 un1 β‖ ≤ K_F_b * ((M : ℝ) * R) := by
      have hC_le : C_F β ≤ K_F_b :=
        Finset.single_le_sum (fun γ _ ↦ hC_F0 γ) (Finset.mem_univ β)
      exact (hC_F β un1 hun1_bd).trans
        (mul_le_mul hC_le hsum_un1 (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hK_F_b0)
    have hFl_le : ‖kmMollFluxSub1 S hs (ε n) (u n τ) β‖ ≤ K_Aj_b * ((M : ℝ) * (K_Ds * R)) := by
      rw [kmMollFluxSub1_apply]
      refine (norm_sum_le _ _).trans ?_
      have hterm (j : Fin d) :
          ‖kmMollCLM (s - 1) (ε n) (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j un1)
            (fun γ ↦ kmMollCLM (s - 1) (ε n)
              (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ))) β)‖ ≤
            C_Aj j * ((M : ℝ) * (K_Ds * R)) := by
        refine (hmoll_le _ _ _).trans ((hC_Aj j un1 _ hun1_bd β).trans ?_)
        refine mul_le_mul_of_nonneg_left ?_ (hC_Aj0 j)
        calc ∑ γ : Fin M, ‖kmMollCLM (s - 1) (ε n)
                (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ))‖
            ≤ ∑ _γ : Fin M, K_Ds * R := Finset.sum_le_sum fun γ _ ↦
              (hmoll_le _ _ _).trans (((besselLineDerivCLM s _).le_opNorm _).trans
                (mul_le_mul (hK_Ds_le j) (hu_bd n τ hτ γ) (norm_nonneg _)
                  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
          _ = (M : ℝ) * (K_Ds * R) := by simp
      calc ∑ j : Fin d, _ ≤ ∑ j : Fin d, C_Aj j * ((M : ℝ) * (K_Ds * R)) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = K_Aj_b * ((M : ℝ) * (K_Ds * R)) := by rw [← Finset.sum_mul]
    exact add_le_add hF_le hFl_le
  -- Bound `‖(inclusion hs1_0 (Vn β)).toLp - (inclusion hs1_0 (VU β)).toLp‖ ≤ δ_V n`
  have hV_diff (β : Fin M) :
      ‖(inclusion hs1_0 (Vn β)).toLp - (inclusion hs1_0 (VU β)).toLp‖ ≤ δ_V n := by
    rw [← BesselPotentialSpace.toLp_sub, ← map_sub]
    have hsplit : Vn β - VU β = (kmVecBesselF S hs1 un1 β - kmVecBesselF S hs1 U1 β) -
        (kmMollFluxSub1 S hs (ε n) (u n τ) β - kmMollFluxSub1 S hs 0 (U τ) β) := by
      simp only [Vn, VU]; abel
    rw [hsplit, map_sub, BesselPotentialSpace.toLp_sub]
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · rw [BesselPotentialSpace.norm_toLp_eq]
      refine (hinc_le hs1_0 _).trans ((hL_F β un1 U1 hun1_bd hU1_bd).trans ?_)
      have hL_le : L_F β ≤ K_F_L :=
        Finset.single_le_sum (fun γ _ ↦ hL_F0 γ) (Finset.mem_univ β)
      exact mul_le_mul hL_le hsum_diff (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hK_F_L0
    · rw [kmMollFluxSub1_apply, kmMollFluxSub1_zero, ← Finset.sum_sub_distrib, map_sum,
        ← BesselPotentialSpace.toLpₗᵢ_apply, map_sum]
      refine (norm_sum_le _ _).trans ?_
      -- Split each `j` into outer mollifier error + matrix/inner error
      have hj_le (j : Fin d) :
          ‖((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2) (inclusion hs1_0
            (kmMollCLM (s - 1) (ε n) (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j un1)
              (fun γ ↦ kmMollCLM (s - 1) (ε n)
                (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ))) β) -
            kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j U1)
              (fun γ ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U τ γ)) β)))‖ ≤
          C_Aj j * ((M : ℝ) * (K_Ds * R)) * (ε n) ^ σ +
          (∑ γ : Fin M, (‖S.aConst j β γ‖ + C_inf * C_G j β γ * ((M : ℝ) * R))) *
            (K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n) +
          (∑ γ : Fin M, C_inf * L_G j β γ) * ((M : ℝ) * δ_s1 n) * (K_Ds * R) := by
        let Wj : H^{s - 1}(CoordinateSpace d, ℂ) :=
          kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j un1)
            (fun γ ↦ kmMollCLM (s - 1) (ε n)
              (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ))) β
        let Zj : H^{s - 1}(CoordinateSpace d, ℂ) :=
          kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j U1)
            (fun γ ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U τ γ)) β
        have hdecomp : kmMollCLM (s - 1) (ε n) Wj - Zj =
            (kmMollCLM (s - 1) (ε n) Wj - Wj) + (Wj - Zj) := by abel
        rw [BesselPotentialSpace.toLpₗᵢ_apply, hdecomp, map_add, BesselPotentialSpace.toLp_add]
        refine (norm_add_le _ _).trans ?_
        have h_outer : ‖(inclusion hs1_0 (kmMollCLM (s - 1) (ε n) Wj - Wj)).toLp‖ ≤
            C_Aj j * ((M : ℝ) * (K_Ds * R)) * (ε n) ^ σ := by
          refine (norm_toLp_inclusion_kmMollCLM_sub_le hs1_0 (hε_pos n).le Wj).trans ?_
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hε_pos n).le σ)
          refine (hC_Aj j un1 _ hun1_bd β).trans (mul_le_mul_of_nonneg_left ?_ (hC_Aj0 j))
          calc ∑ γ : Fin M, ‖kmMollCLM (s - 1) (ε n)
                  (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ))‖
              ≤ ∑ _γ : Fin M, K_Ds * R := Finset.sum_le_sum fun γ _ ↦
                (hmoll_le _ _ _).trans (((besselLineDerivCLM s _).le_opNorm _).trans
                  (mul_le_mul (hK_Ds_le j) (hu_bd n τ hτ γ) (norm_nonneg _)
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
            _ = (M : ℝ) * (K_Ds * R) := by simp
        have h_inner : ‖(inclusion hs1_0 (Wj - Zj)).toLp‖ ≤
            (∑ γ : Fin M, (‖S.aConst j β γ‖ + C_inf * C_G j β γ * ((M : ℝ) * R))) *
              (K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n) +
            (∑ γ : Fin M, C_inf * L_G j β γ) * ((M : ℝ) * δ_s1 n) * (K_Ds * R) := by
          rw [map_sub, BesselPotentialSpace.toLp_sub,
            toLp_inclusion_kmApplyMatBessel, toLp_inclusion_kmApplyMatBessel]
          refine (norm_kmMatMulLp_sub_le (S.aConst j) _ _ _ _ β).trans ?_
          rw [Finset.sum_add_distrib]
          refine add_le_add ?_ ?_
          · rw [Finset.sum_mul]
            refine Finset.sum_le_sum fun γ _ ↦ ?_
            have hB2 : ‖toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ)‖ ≤
                C_inf * C_G j β γ * ((M : ℝ) * R) := by
              refine (((toZeroAtInftyCLM hs1').le_opNorm _).trans
                (mul_le_mul_of_nonneg_left ((hC_G j β γ U1 hU1_bd).trans
                  (mul_le_mul_of_nonneg_left hsum_U1 (hC_G0 j β γ))) (norm_nonneg _))).trans_eq ?_
              ring
            have hv_diff :
                ‖(inclusion hs1_0 (kmMollCLM (s - 1) (ε n)
                    (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ)))).toLp -
                  (inclusion hs1_0
                    (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U τ γ))).toLp‖ ≤
                  K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n := by
              rw [← BesselPotentialSpace.toLp_sub, ← map_sub]
              let d_un := besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ)
              let d_U := besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U τ γ)
              have hs_sub : kmMollCLM (s - 1) (ε n) d_un - d_U =
                  (kmMollCLM (s - 1) (ε n) d_un - d_un) +
                    besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ - U τ γ) := by
                rw [map_sub]; dsimp only [d_un, d_U]; abel
              rw [hs_sub, map_add, BesselPotentialSpace.toLp_add]
              refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
              · refine (norm_toLp_inclusion_kmMollCLM_sub_le hs1_0 (hε_pos n).le d_un).trans ?_
                rw [mul_comm]
                refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (hε_pos n).le σ)
                exact ((besselLineDerivCLM s _).le_opNorm _).trans
                  (mul_le_mul (hK_Ds_le j) (hu_bd n τ hτ γ) (norm_nonneg _)
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
              · exact (norm_toLp_inclusion_besselLineDeriv_le h1s _ _).trans
                  (mul_le_mul (hK_D1_le j) (hdiff_h1 n τ hτ γ) (norm_nonneg _)
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
            exact mul_le_mul (add_le_add le_rfl hB2) hv_diff (norm_nonneg _)
              (add_nonneg (norm_nonneg _)
                (mul_nonneg (mul_nonneg (norm_nonneg _) (hC_G0 j β γ))
                  (mul_nonneg (Nat.cast_nonneg _) hR)))
          · rw [mul_assoc (∑ γ : Fin M, C_inf * L_G j β γ), Finset.sum_mul]
            refine Finset.sum_le_sum fun γ _ ↦ ?_
            have hB_diff : ‖toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j un1 β γ) -
                toZeroAtInftyCLM hs1' (kmMatBessel S hs1 j U1 β γ)‖ ≤
                C_inf * L_G j β γ * ((M : ℝ) * δ_s1 n) := by
              rw [← map_sub]
              refine (((toZeroAtInftyCLM hs1').le_opNorm _).trans
                (mul_le_mul_of_nonneg_left
                  ((hL_G j β γ un1 U1 hun1_bd hU1_bd).trans
                    (mul_le_mul_of_nonneg_left hsum_diff (hL_G0 j β γ)))
                  (norm_nonneg _))).trans_eq ?_
              ring
            have hv1 : ‖(inclusion hs1_0 (kmMollCLM (s - 1) (ε n)
                (besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (u n τ γ)))).toLp‖ ≤
                K_Ds * R := by
              rw [BesselPotentialSpace.norm_toLp_eq]
              exact (hinc_le hs1_0 _).trans ((hmoll_le _ _ _).trans
                (((besselLineDerivCLM s _).le_opNorm _).trans
                  (mul_le_mul (hK_Ds_le j) (hu_bd n τ hτ γ) (norm_nonneg _)
                    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))))
            exact (mul_le_mul hB_diff hv1 (norm_nonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (hL_G0 j β γ))
                (mul_nonneg (Nat.cast_nonneg _) (by dsimp only [δ_s1]; positivity)))).trans_eq
              (by ring)
        linarith
      calc ∑ j : Fin d, _ ≤ ∑ j : Fin d, (C_Aj j * ((M : ℝ) * (K_Ds * R)) * (ε n) ^ σ +
              (∑ γ : Fin M, (‖S.aConst j β γ‖ + C_inf * C_G j β γ * ((M : ℝ) * R))) *
                (K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n) +
              (∑ γ : Fin M, C_inf * L_G j β γ) * ((M : ℝ) * δ_s1 n) * (K_Ds * R)) :=
            Finset.sum_le_sum fun j _ ↦ hj_le j
        _ ≤ δ_flux n := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
            dsimp only [δ_flux]
            have h1 : (∑ j : Fin d, ∑ γ : Fin M,
                (‖S.aConst j β γ‖ + C_inf * C_G j β γ * ((M : ℝ) * R))) ≤ K_G_b :=
              Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
                (f := fun p : Fin M ↦ ∑ q : Fin M,
                  (‖S.aConst j p q‖ + C_inf * C_G j p q * ((M : ℝ) * R)))
                (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ add_nonneg (norm_nonneg _)
                  (mul_nonneg (mul_nonneg (norm_nonneg _) (hC_G0 j p q))
                    (mul_nonneg (Nat.cast_nonneg _) hR)))
                (Finset.mem_univ β)
            have h2 : (∑ j : Fin d, ∑ γ : Fin M, C_inf * L_G j β γ) ≤ K_G_L :=
              Finset.sum_le_sum fun j _ ↦ Finset.single_le_sum
                (f := fun p : Fin M ↦ ∑ q : Fin M, C_inf * L_G j p q)
                (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
                  mul_nonneg (norm_nonneg _) (hL_G0 j p q))
                (Finset.mem_univ β)
            have h_nonneg1 : 0 ≤ K_Ds * R * (ε n) ^ σ + K_D1 * δ_h1 n := by
              have hKd : 0 ≤ K_Ds := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
              have hKd1 : 0 ≤ K_D1 := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
              have hdh1 : 0 ≤ δ_h1 n := by dsimp only [δ_h1]; positivity
              positivity
            have h_nonneg2 : 0 ≤ (M : ℝ) * δ_s1 n := by dsimp only [δ_s1]; positivity
            have h_nonneg3 : 0 ≤ K_Ds * R :=
              mul_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) hR
            refine add_le_add (add_le_add ?_ ?_) ?_
            · simp only [← Finset.sum_mul]; rfl
            · rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right h1 h_nonneg1
            · rw [← Finset.sum_mul, ← Finset.sum_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2 h_nonneg2) h_nonneg3
  -- Combine outer `A₀⁻¹` matrix error and `Vn - VU` error
  refine (norm_kmMatMulLp_sub_le S.a0InvConst _ _ _ _ α).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · calc ∑ β : Fin M, (‖S.a0InvConst α β‖ +
            ‖toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β)‖) *
            ‖(inclusion hs1_0 (Vn β)).toLp - (inclusion hs1_0 (VU β)).toLp‖
        ≤ ∑ β : Fin M, (‖S.a0InvConst α β‖ + C_inf * C_inv α β * ((M : ℝ) * R)) * δ_V n := by
          refine Finset.sum_le_sum fun β _ ↦ mul_le_mul ?_ (hV_diff β) (norm_nonneg _)
            (add_nonneg (norm_nonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (hC_inv0 α β))
                (mul_nonneg (Nat.cast_nonneg _) hR)))
          refine add_le_add le_rfl ?_
          refine (((toZeroAtInftyCLM hs1').le_opNorm _).trans
            (mul_le_mul_of_nonneg_left ((hC_inv α β U1 hU1_bd).trans
              (mul_le_mul_of_nonneg_left hsum_U1 (hC_inv0 α β))) (norm_nonneg _))).trans_eq ?_
          ring
      _ = (∑ β : Fin M, (‖S.a0InvConst α β‖ + C_inf * C_inv α β * ((M : ℝ) * R))) * δ_V n := by
          rw [← Finset.sum_mul]
      _ ≤ K_inv_b * δ_V n := by
          have hδV_nn : 0 ≤ δ_V n := le_trans (norm_nonneg _) (hV_diff α)
          refine mul_le_mul_of_nonneg_right ?_ hδV_nn
          exact Finset.single_le_sum
            (f := fun p : Fin M ↦ ∑ q : Fin M,
              (‖S.a0InvConst p q‖ + C_inf * C_inv p q * ((M : ℝ) * R)))
            (fun p _ ↦ Finset.sum_nonneg fun q _ ↦ add_nonneg (norm_nonneg _)
              (mul_nonneg (mul_nonneg (norm_nonneg _) (hC_inv0 p q))
                (mul_nonneg (Nat.cast_nonneg _) hR)))
            (Finset.mem_univ α)
  · calc ∑ β : Fin M, ‖toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 un1 α β) -
            toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β)‖ *
            ‖(inclusion hs1_0 (Vn β)).toLp‖
        ≤ ∑ β : Fin M, (C_inf * L_inv α β * ((M : ℝ) * δ_s1 n)) * M_V := by
          refine Finset.sum_le_sum fun β _ ↦ ?_
          have hB_diff : ‖toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 un1 α β) -
              toZeroAtInftyCLM hs1' (kmMatBesselInv S hs1 U1 α β)‖ ≤
              C_inf * L_inv α β * ((M : ℝ) * δ_s1 n) := by
            rw [← map_sub]
            refine (((toZeroAtInftyCLM hs1').le_opNorm _).trans
              (mul_le_mul_of_nonneg_left ((hL_inv α β un1 U1 hun1_bd hU1_bd).trans
                (mul_le_mul_of_nonneg_left hsum_diff (hL_inv0 α β))) (norm_nonneg _))).trans_eq ?_
            ring
          exact mul_le_mul hB_diff (hVn_bd β) (norm_nonneg _)
            (mul_nonneg (mul_nonneg (norm_nonneg _) (hL_inv0 α β))
              (mul_nonneg (Nat.cast_nonneg _) (by dsimp only [δ_s1]; positivity)))
      _ = (∑ β : Fin M, C_inf * L_inv α β) * ((M : ℝ) * δ_s1 n) * M_V := by
          simp only [← Finset.sum_mul]
      _ ≤ K_inv_L * ((M : ℝ) * δ_s1 n) * M_V := by
          have h1 : (∑ β : Fin M, C_inf * L_inv α β) ≤ K_inv_L :=
            Finset.single_le_sum (f := fun p : Fin M ↦ ∑ q : Fin M, C_inf * L_inv p q)
              (fun p _ ↦ Finset.sum_nonneg fun q _ ↦
                mul_nonneg (norm_nonneg _) (hL_inv0 p q)) (Finset.mem_univ α)
          have h2 : 0 ≤ (M : ℝ) * δ_s1 n := by dsimp only [δ_s1]; positivity
          have h3 : 0 ≤ M_V := le_trans (norm_nonneg _) (hVn_bd α)
          gcongr

/-- **Local `H^s` existence for a globally localized symmetric hyperbolic system `S`**:
returns `(T, U, dtU)` with `0 < T`, `U 0 = U₀`, `U ∈ C([0, T]; H^s)`, `dtU ∈ C([0, T]; H^{s - 1})`,
`HasDerivWithinAt` of `inclusion (U · α)` equal to `dtU t α`, and the exact `H^{s - 1}` PDE. -/
theorem exists_km_global_solution (S : KmGlobalCoeff d M) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s) (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) :
    ∃ (T : ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
      0 < T ∧ U 0 = U₀ ∧
      ContinuousOn U (Set.Icc 0 T) ∧ ContinuousOn dtU (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ α,
        HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
          (dtU t α) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ α,
        kmApplyMatBessel (by linarith) S.a0Const
            (kmMatBessel₀ S (by linarith)
              (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)))
            (dtU t) α =
          kmVecBesselF S (by linarith)
            (fun β ↦ inclusion (sub_le_self s zero_le_one) (U t β)) α -
          kmMollFluxSub1 S hs 0 (U t) α) := by
  have hs0 : 0 ≤ s := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs1_0 : 0 ≤ s - 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  set σ : ℝ := min (s - 1) 1
  have hσ_pos : 0 < σ := lt_min (by linarith [Nat.cast_nonneg (α := ℝ) d]) zero_lt_one
  obtain ⟨R, Φ, T, u, U, hR, _, hT, hU0, hu_spec, hU_bd, _, C_rate, hC_rate, hrate⟩ :=
    km_mollified_limit_seq S hs U₀
  have hl2_cont : ∀ α : Fin M,
      ContinuousOn (fun t ↦ (inclusion hs0 (U t α)).toLp) (Set.Icc 0 T) := fun α ↦ by
    simpa only [Function.comp_def, BesselPotentialSpace.toLpₗᵢ_apply] using
      (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2).continuous.comp_continuousOn
        ((km_limit_continuousOn_lower hs hR hC_rate
          (fun n ↦ (hu_spec n).2.1) (fun n ↦ (hu_spec n).2.2.2) hU_bd hrate le_rfl
          (by linarith [Nat.cast_nonneg (α := ℝ) d])).2 α)
  have hl2_tend (t : ℝ) (ht : t ∈ Set.Icc 0 T) (α : Fin M) :
      Tendsto (fun n ↦ (inclusion hs0 (u n t α)).toLp) atTop
        (𝓝 (inclusion hs0 (U t α)).toLp) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (g := fun n : ℕ ↦ C_rate * (1 / ((n : ℝ) + 1)) ^ σ)
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) ?_
    · rw [← BesselPotentialSpace.toLp_sub, ← map_sub, BesselPotentialSpace.norm_toLp_eq]
      exact hrate n t ht α
    · have h1 := (Real.continuousAt_rpow_const 0 σ (Or.inr hσ_pos.le)).tendsto.comp
        tendsto_one_div_add_atTop_nhds_zero_nat
      rw [Real.zero_rpow hσ_pos.ne'] at h1
      simpa using h1.const_mul C_rate
  have hU_cont : ContinuousOn U (Set.Icc 0 T) :=
    km_limit_continuousOn_hs S hs hR
      (fun n ↦ (hu_spec n).2.2.1) (fun n ↦ (hu_spec n).2.2.2) hU_bd hl2_cont hl2_tend
  let dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun τ ↦
    kmApplyMatBessel hs1 S.a0InvConst
      (kmMatBesselInv S hs1 (fun β ↦ inclusion hle (U τ β)))
      (fun β ↦ kmVecBesselF S hs1 (fun γ ↦ inclusion hle (U τ γ)) β -
        kmMollFluxSub1 S hs 0 (U τ) β)
  have hdtU_cont : ContinuousOn dtU (Set.Icc 0 T) := km_continuousOn_dtU S hs hU_cont
  have hpde (t : ℝ) (_ : t ∈ Set.Icc 0 T) (α : Fin M) :
      kmApplyMatBessel hs1 S.a0Const
          (kmMatBessel₀ S hs1 (fun β ↦ inclusion hle (U t β))) (dtU t) α =
        kmVecBesselF S hs1 (fun β ↦ inclusion hle (U t β)) α -
          kmMollFluxSub1 S hs 0 (U t) α :=
    congrFun (kmApplyMatBessel_mat₀_matInv S hs1 (fun β ↦ inclusion hle (U t β)) _) α
  obtain ⟨a, ha_tend, ha_bd⟩ := km_l2_unif_mollRhs_dtU S hs hR hC_rate
    (fun n ↦ (hu_spec n).2.2.2) hU_bd hrate
  -- Fundamental theorem of calculus in `H^{s - 1}` via uniform `L²` convergence of the integral
  have hint_eq (t : ℝ) (ht : t ∈ Set.Icc 0 T) (α : Fin M) :
      inclusion hle (U t α) - inclusion hle (U₀ α) = ∫ τ in (0 : ℝ)..t, dtU τ α := by
    let L₀ : H^{s}(CoordinateSpace d, ℂ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2
        ).toLinearIsometry.toContinuousLinearMap.comp (inclusion hs0)).restrictScalars ℝ
    let L₁ : H^{s - 1}(CoordinateSpace d, ℂ) →L[ℝ]
        Lp ℂ 2 (volume : Measure (CoordinateSpace d)) :=
      ((BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2
        ).toLinearIsometry.toContinuousLinearMap.comp (inclusion hs1_0)).restrictScalars ℝ
    have hL₀_app (w : H^{s}(CoordinateSpace d, ℂ)) : L₀ w = (inclusion hs0 w).toLp := by
      simp [L₀, BesselPotentialSpace.toLpₗᵢ_apply]
    have hL₁_app (w : H^{s - 1}(CoordinateSpace d, ℂ)) : L₁ w = (inclusion hs1_0 w).toLp := by
      simp [L₁, BesselPotentialSpace.toLpₗᵢ_apply]
    have hftc_n (n : ℕ) : (inclusion hs0 (u n t α)).toLp - (inclusion hs0 (U₀ α)).toLp =
        ∫ τ in (0 : ℝ)..t,
          (inclusion hs0 (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity)
            (u n τ) α)).toLp := by
      have hrhs_cont : ContinuousOn
          (fun τ ↦ kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n τ) α)
          (Set.Icc 0 T) := by
        obtain ⟨_, L_ode, _, _, hlip⟩ :=
          exists_lipschitzOn_kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) hR
        have hcomp : ContinuousOn
            (fun τ ↦ kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n τ))
            (Set.Icc 0 T) :=
          hlip.continuousOn.comp (hu_spec n).2.1 fun τ hτ ↦ by
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
            exact (hu_spec n).2.2.2 τ hτ
        exact continuousOn_pi.mp hcomp α
      have hint_u : IntervalIntegrable
          (fun τ ↦ kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n τ) α)
          volume 0 t :=
        (hrhs_cont.mono (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
      have hsub_u : ∫ τ in (0 : ℝ)..t,
            kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) (u n τ) α =
          u n t α - U₀ α := by
        rw [← (hu_spec n).1]
        exact intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1
          ((continuousOn_pi.mp (hu_spec n).2.1 α).mono (Set.Icc_subset_Icc_right ht.2))
          (fun τ hτ ↦ ((hu_spec n).2.2.1 τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩ α).mono_of_mem_nhdsWithin
            (Filter.mem_of_superset (Ioo_mem_nhdsGT (lt_of_lt_of_le hτ.2 ht.2))
              fun x hx ↦ ⟨hτ.1.le.trans hx.1.le, hx.2.le⟩))
          hint_u
      have hcomm := L₀.intervalIntegral_comp_comm hint_u
      simpa only [hsub_u, map_sub, hL₀_app, BesselPotentialSpace.toLp_sub] using hcomm.symm
    have hint_dtU : IntervalIntegrable (fun τ ↦ dtU τ α) volume 0 t :=
      ((continuousOn_pi.mp hdtU_cont α).mono
        (Set.Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1
    have hL1_comm : (inclusion hs1_0 (∫ τ in (0 : ℝ)..t, dtU τ α)).toLp =
        ∫ τ in (0 : ℝ)..t, (inclusion hs1_0 (dtU τ α)).toLp := by
      simpa only [hL₁_app] using (L₁.intervalIntegral_comp_comm hint_dtU).symm
    have hlhs_tend : Tendsto (fun n ↦ (inclusion hs0 (u n t α)).toLp -
        (inclusion hs0 (U₀ α)).toLp) atTop
        (𝓝 ((inclusion hs0 (U t α)).toLp - (inclusion hs0 (U₀ α)).toLp)) :=
      (hl2_tend t ht α).sub_const _
    have hrhs_tend : Tendsto (fun n : ℕ ↦ ∫ τ in (0 : ℝ)..t,
          (inclusion hs0 (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity)
            (u n τ) α)).toLp) atTop
        (𝓝 (∫ τ in (0 : ℝ)..t, (inclusion hs1_0 (dtU τ α)).toLp)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (g := fun n : ℕ ↦ a n * |t - 0|)
        (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by simpa using ha_tend.mul_const |t - 0|)
      have hint_n : IntervalIntegrable (fun τ ↦
            (inclusion hs0 (kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity)
              (u n τ) α)).toLp) volume 0 t := by
        obtain ⟨_, _, _, _, hlip⟩ :=
          exists_lipschitzOn_kmMollRhs S hs (1 / ((n : ℝ) + 1)) (by positivity) hR
        have hc : ContinuousOn (fun τ ↦ L₀ (kmMollRhs S hs (1 / ((n : ℝ) + 1))
            (by positivity) (u n τ) α)) (Set.Icc 0 t) :=
          L₀.continuous.comp_continuousOn ((continuousOn_pi.mp
            (hlip.continuousOn.comp (hu_spec n).2.1 fun τ hτ ↦ by
              rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR]
              exact (hu_spec n).2.2.2 τ hτ) α).mono (Set.Icc_subset_Icc_right ht.2))
        simpa only [hL₀_app] using hc.intervalIntegrable_of_Icc ht.1
      have hint_d : IntervalIntegrable (fun τ ↦ (inclusion hs1_0 (dtU τ α)).toLp) volume 0 t := by
        have hc : ContinuousOn (fun τ ↦ L₁ (dtU τ α)) (Set.Icc 0 t) :=
          L₁.continuous.comp_continuousOn ((continuousOn_pi.mp hdtU_cont α).mono
            (Set.Icc_subset_Icc_right ht.2))
        simpa only [hL₁_app] using hc.intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_sub hint_n hint_d]
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le ht.1] at hτ
      exact ha_bd n τ ⟨hτ.1.le, hτ.2.trans ht.2⟩ α
    have hEq_lp : (inclusion hs0 (U t α)).toLp - (inclusion hs0 (U₀ α)).toLp =
        (inclusion hs1_0 (∫ τ in (0 : ℝ)..t, dtU τ α)).toLp := by
      rw [hL1_comm]
      exact tendsto_nhds_unique hlhs_tend (by simpa only [← hftc_n] using hrhs_tend)
    have hEq_h0 : inclusion hs1_0 (inclusion hle (U t α) - inclusion hle (U₀ α)) =
        inclusion hs1_0 (∫ τ in (0 : ℝ)..t, dtU τ α) := by
      apply (BesselPotentialSpace.toLpₗᵢ (CoordinateSpace d) ℂ 0 2).injective
      rw [BesselPotentialSpace.toLpₗᵢ_apply, BesselPotentialSpace.toLpₗᵢ_apply,
        map_sub, BesselPotentialSpace.toLp_sub,
        BesselPotentialSpace.inclusion_inclusion hle hs1_0,
        BesselPotentialSpace.inclusion_inclusion hle hs1_0]
      exact hEq_lp
    exact km_inclusion_injective hs1_0 hEq_h0
  refine ⟨T, U, dtU, hT, hU0, hU_cont, hdtU_cont, fun t ht α ↦ ?_, hpde⟩
  have hbase := (hasDerivWithinAt_const t (Set.Icc 0 T) (inclusion hle (U₀ α))).add
    (hasDerivWithinAt_intervalIntegral_Icc hT.le (continuousOn_pi.mp hdtU_cont α) ht)
  rw [zero_add] at hbase
  refine hbase.congr (fun τ hτ ↦ ?_) ?_
  · exact eq_add_of_sub_eq' (hint_eq τ hτ α)
  · exact eq_add_of_sub_eq' (hint_eq t ht α)

end GlobalExistence

section ClassicalRegularity

variable {d M : ℕ}

/-- Joint continuity on `I ×ˢ univ` of `(t, x) ↦ g t x` for a continuous map
`g : ℝ → C₀(CoordinateSpace d, ℂ)` on `I`. -/
private lemma continuousOn_eval_c0 {I : Set ℝ}
    {g : ℝ → C₀(CoordinateSpace d, ℂ)} (hg : ContinuousOn g I) :
    ContinuousOn (fun p : ℝ × CoordinateSpace d ↦ g p.1 p.2) (I ×ˢ Set.univ) := by
  intro ⟨t₀, x₀⟩ hp₀
  have ht₀ : t₀ ∈ I := hp₀.1
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ t in 𝓝[I] t₀, ‖g t - g t₀‖ < ε / 2 := by
    have ht := Metric.tendsto_nhds.mp (hg t₀ ht₀) (ε / 2) (half_pos hε)
    exact ht.mono fun t ht' ↦ by rwa [dist_eq_norm] at ht'
  have h2 : ∀ᶠ x in 𝓝 x₀, ‖g t₀ x - g t₀ x₀‖ < ε / 2 := by
    have hx := Metric.tendsto_nhds.mp ((g t₀).continuous.tendsto x₀) (ε / 2) (half_pos hε)
    exact hx.mono fun x hx' ↦ by rwa [dist_eq_norm] at hx'
  have hnhds : 𝓝[I ×ˢ Set.univ] (t₀, x₀) = 𝓝[I] t₀ ×ˢ 𝓝 x₀ := by
    rw [nhdsWithin_prod_eq, nhdsWithin_univ]
  rw [hnhds]
  filter_upwards [Filter.prod_mem_prod h1 h2] with ⟨t, x⟩ ⟨ht, hx⟩
  change ‖g t - g t₀‖ < ε / 2 at ht
  change ‖g t₀ x - g t₀ x₀‖ < ε / 2 at hx
  rw [dist_eq_norm]
  have htri : g t x - g t₀ x₀ = (g t - g t₀) x + (g t₀ x - g t₀ x₀) := by
    simp only [FunLike.coe_sub, Pi.sub_apply]; ring
  rw [htri]
  refine (norm_add_le _ _).trans_lt ?_
  have hle : ‖(g t - g t₀) x‖ ≤ ‖g t - g t₀‖ :=
    ((g t - g t₀).toBCF.norm_coe_le_norm x).trans_eq (g t - g t₀).norm_toBCF_eq_norm
  linarith

/-- Classical `C¹` spacetime regularity of `sobolevVectorRep`/`kmRep` on `I ×ˢ univ` for any
`UniqueDiffOn` time interval `I`, given `U ∈ C(I; H^s)`, `dtU ∈ C(I; H^{s - 1})`, and
`HasDerivWithinAt` of `inclusion (U · α)` equal to `dtU t α`. -/
theorem km_contDiffOn_one_uncurry {I : Set ℝ} (hI : UniqueDiffOn ℝ I) {s : ℝ}
    (hs : (d : ℝ) / 2 + 1 < s)
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)}
    (hU : ContinuousOn U I) (hdtU : ContinuousOn dtU I)
    (hderiv : ∀ t ∈ I, ∀ α,
      HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
        (dtU t α) I t) :
    ContDiffOn ℝ 1 (Function.uncurry fun t ↦ kmRep (by linarith) (U t)) (I ×ˢ Set.univ) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  rw [contDiffOn_pi]
  intro α
  let f : ℝ × CoordinateSpace d → ℂ := fun p ↦ toZeroAtInftyCLM hs' (U p.1 α) p.2
  let DF : ℝ × CoordinateSpace d → (ℝ × CoordinateSpace d →L[ℝ] ℂ) := fun p ↦
    (ContinuousLinearMap.fst ℝ ℝ (CoordinateSpace d)).smulRight
      (toZeroAtInftyCLM hs1' (dtU p.1 α) p.2) +
    (besselFDerivCand hs1' (U p.1 α) p.2).comp
      (ContinuousLinearMap.snd ℝ ℝ (CoordinateSpace d))
  have hDF_cont : ContinuousOn DF (I ×ˢ Set.univ) := by
    have h1_c0 : ContinuousOn (fun t ↦ toZeroAtInftyCLM hs1' (dtU t α)) I :=
      (toZeroAtInftyCLM hs1').continuous.comp_continuousOn (continuousOn_pi.mp hdtU α)
    have h1 : ContinuousOn (fun p : ℝ × CoordinateSpace d ↦
        (ContinuousLinearMap.fst ℝ ℝ (CoordinateSpace d)).smulRight
          (toZeroAtInftyCLM hs1' (dtU p.1 α) p.2)) (I ×ˢ Set.univ) :=
      ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × CoordinateSpace d) ℂ
        (ContinuousLinearMap.fst ℝ ℝ (CoordinateSpace d))).continuous).comp_continuousOn
        (continuousOn_eval_c0 h1_c0)
    have h2 : ContinuousOn (fun p : ℝ × CoordinateSpace d ↦
        (besselFDerivCand hs1' (U p.1 α) p.2).comp
          (ContinuousLinearMap.snd ℝ ℝ (CoordinateSpace d))) (I ×ˢ Set.univ) := by
      set e := stdOrthonormalBasis ℝ (CoordinateSpace d)
      have hcand_eq : (fun p : ℝ × CoordinateSpace d ↦
            (besselFDerivCand hs1' (U p.1 α) p.2).comp
              (ContinuousLinearMap.snd ℝ ℝ (CoordinateSpace d))) =
          fun p ↦ ∑ i : Fin (Module.finrank ℝ (CoordinateSpace d)),
            ((innerSL ℝ (e i)).comp
              (ContinuousLinearMap.snd ℝ ℝ (CoordinateSpace d))).smulRight
              (toZeroAtInftyCLM hs1' (besselLineDerivCLM s (e i) (U p.1 α)) p.2) := by
        funext p
        refine ContinuousLinearMap.ext fun v ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd',
          besselFDerivCand_apply, FunLike.coe_sum, Finset.sum_apply,
          ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, Complex.real_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [hcand_eq]
      refine continuousOn_finsetSum Finset.univ fun i _ ↦ ?_
      have hi_c0 : ContinuousOn
          (fun t ↦ toZeroAtInftyCLM hs1' (besselLineDerivCLM s (e i) (U t α))) I :=
        ((toZeroAtInftyCLM hs1').continuous.comp
          (besselLineDerivCLM s (e i)).continuous).comp_continuousOn (continuousOn_pi.mp hU α)
      exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ (ℝ × CoordinateSpace d) ℂ
        ((innerSL ℝ (e i)).comp
          (ContinuousLinearMap.snd ℝ ℝ (CoordinateSpace d)))).continuous).comp_continuousOn
        (continuousOn_eval_c0 hi_c0)
    exact h1.add h2
  have hhas : ∀ p ∈ I ×ˢ (Set.univ : Set (CoordinateSpace d)),
      HasFDerivWithinAt f (DF p) (I ×ˢ Set.univ) p := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    let g : ℝ → C₀(CoordinateSpace d, ℂ) :=
      fun τ ↦ toZeroAtInftyCLM hs1' (inclusion hle (U τ α))
    have hg_eq (τ : ℝ) : g τ = toZeroAtInftyCLM hs' (U τ α) :=
      toZeroAtInftyCLM_inclusion hs1' hle (U τ α)
    have hg_deriv : HasDerivWithinAt g (toZeroAtInftyCLM hs1' (dtU t α)) I t := by
      let L : H^{s - 1}(CoordinateSpace d, ℂ) →L[ℝ] C₀(CoordinateSpace d, ℂ) :=
        (toZeroAtInftyCLM hs1').restrictScalars ℝ
      exact L.hasFDerivAt.comp_hasDerivWithinAt t (hderiv t ht α)
    have hsp : HasFDerivAt (fun y ↦ toZeroAtInftyCLM hs' (U t α) y)
        (besselFDerivCand hs1' (U t α) x) x :=
      hasFDerivAt_toZeroAtInftyCLM hs1' (U t α) x
    rw [hasFDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hc3 : 0 < c / 3 := by positivity
    have h1_ev : ∀ᶠ τ in 𝓝[I] t,
        ‖g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)‖ ≤ (c / 3) * ‖τ - t‖ := by
      have hlo := (Asymptotics.isLittleO_iff.mp
        (hasFDerivWithinAt_iff_isLittleO.mp hg_deriv.hasFDerivWithinAt) hc3)
      exact hlo.mono fun τ hτ ↦ by simpa [ContinuousLinearMap.smulRight_apply] using hτ
    have h2_ev : ∀ᶠ y in 𝓝 x,
        ‖toZeroAtInftyCLM hs1' (dtU t α) y - toZeroAtInftyCLM hs1' (dtU t α) x‖ ≤ c / 3 := by
      have hy := Metric.tendsto_nhds.mp
        ((toZeroAtInftyCLM hs1' (dtU t α)).continuous.tendsto x) (c / 3) hc3
      exact hy.mono fun y hy' ↦ by rw [dist_eq_norm] at hy'; exact hy'.le
    have h3_ev : ∀ᶠ y in 𝓝 x,
        ‖toZeroAtInftyCLM hs' (U t α) y - toZeroAtInftyCLM hs' (U t α) x -
          besselFDerivCand hs1' (U t α) x (y - x)‖ ≤ (c / 3) * ‖y - x‖ :=
      Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp hsp) hc3
    have hnhds : 𝓝[I ×ˢ Set.univ] (t, x) = 𝓝[I] t ×ˢ 𝓝 x := by
      rw [nhdsWithin_prod_eq, nhdsWithin_univ]
    rw [hnhds]
    filter_upwards [Filter.prod_mem_prod h1_ev (h2_ev.and h3_ev)] with ⟨τ, y⟩ ⟨hτ1, hy2, hy3⟩
    have hsplit : f (τ, y) - f (t, x) - DF (t, x) ((τ, y) - (t, x)) =
        (g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)) y +
        (τ - t) • (toZeroAtInftyCLM hs1' (dtU t α) y - toZeroAtInftyCLM hs1' (dtU t α) x) +
        (toZeroAtInftyCLM hs' (U t α) y - toZeroAtInftyCLM hs' (U t α) x -
          besselFDerivCand hs1' (U t α) x (y - x)) := by
      simp only [f, DF, add_apply, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_snd', FunLike.coe_sub, FunLike.coe_smul,
        Pi.sub_apply, Pi.smul_apply, hg_eq]
      rw [smul_sub]
      abel
    rw [hsplit]
    have hτ_le : ‖τ - t‖ ≤ ‖(τ, y) - (t, x)‖ := le_max_left ‖τ - t‖ ‖y - x‖
    have hy_le : ‖y - x‖ ≤ ‖(τ, y) - (t, x)‖ := le_max_right ‖τ - t‖ ‖y - x‖
    have hA : ‖(g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)) y‖ ≤
        (c / 3) * ‖(τ, y) - (t, x)‖ := by
      have hpt : ‖(g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)) y‖ ≤
          ‖g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)‖ :=
        ((g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)).toBCF.norm_coe_le_norm y
          ).trans_eq (g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)).norm_toBCF_eq_norm
      exact hpt.trans (hτ1.trans (mul_le_mul_of_nonneg_left hτ_le hc3.le))
    have hB : ‖(τ - t) • (toZeroAtInftyCLM hs1' (dtU t α) y -
        toZeroAtInftyCLM hs1' (dtU t α) x)‖ ≤ (c / 3) * ‖(τ, y) - (t, x)‖ := by
      rw [norm_smul]
      calc ‖τ - t‖ * ‖toZeroAtInftyCLM hs1' (dtU t α) y - toZeroAtInftyCLM hs1' (dtU t α) x‖
          ≤ ‖(τ, y) - (t, x)‖ * (c / 3) := mul_le_mul hτ_le hy2 (norm_nonneg _) (norm_nonneg _)
        _ = (c / 3) * ‖(τ, y) - (t, x)‖ := mul_comm _ _
    have hC : ‖toZeroAtInftyCLM hs' (U t α) y - toZeroAtInftyCLM hs' (U t α) x -
        besselFDerivCand hs1' (U t α) x (y - x)‖ ≤ (c / 3) * ‖(τ, y) - (t, x)‖ :=
      hy3.trans (mul_le_mul_of_nonneg_left hy_le hc3.le)
    calc ‖(g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)) y +
            (τ - t) • (toZeroAtInftyCLM hs1' (dtU t α) y - toZeroAtInftyCLM hs1' (dtU t α) x) +
            (toZeroAtInftyCLM hs' (U t α) y - toZeroAtInftyCLM hs' (U t α) x -
              besselFDerivCand hs1' (U t α) x (y - x))‖
        ≤ ‖(g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)) y +
            (τ - t) • (toZeroAtInftyCLM hs1' (dtU t α) y -
              toZeroAtInftyCLM hs1' (dtU t α) x)‖ +
          ‖toZeroAtInftyCLM hs' (U t α) y - toZeroAtInftyCLM hs' (U t α) x -
            besselFDerivCand hs1' (U t α) x (y - x)‖ := norm_add_le _ _
      _ ≤ (‖(g τ - g t - (τ - t) • toZeroAtInftyCLM hs1' (dtU t α)) y‖ +
            ‖(τ - t) • (toZeroAtInftyCLM hs1' (dtU t α) y -
              toZeroAtInftyCLM hs1' (dtU t α) x)‖) +
          ‖toZeroAtInftyCLM hs' (U t α) y - toZeroAtInftyCLM hs' (U t α) x -
            besselFDerivCand hs1' (U t α) x (y - x)‖ := add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((c / 3) * ‖(τ, y) - (t, x)‖ + (c / 3) * ‖(τ, y) - (t, x)‖) +
            (c / 3) * ‖(τ, y) - (t, x)‖ := by linarith
      _ = c * ‖(τ, y) - (t, x)‖ := by ring
  change ContDiffOn ℝ 1 f (I ×ˢ Set.univ)
  rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by rfl,
    contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn (hI.prod uniqueDiffOn_univ)]
  exact ⟨fun h ↦ absurd h (by simp), DF, contDiffOn_zero.mpr hDF_cont, hhas⟩

/-- Spatial Fréchet differentiability of `kmRep hs0 U` at every `x : CoordinateSpace d` when
`s > d / 2 + 1`. -/
theorem km_spatial_differentiableAt {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ)) (x : CoordinateSpace d) :
    DifferentiableAt ℝ (kmRep (by linarith) U) x := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact differentiableAt_pi.mpr fun α ↦ (hasFDerivAt_toZeroAtInftyCLM hs1' (U α) x).differentiableAt

/-- Pointwise time derivative of `kmRep hs0 (U τ) x α` from the `H^{s - 1}` time derivative. -/
theorem km_pointwise_time_deriv {I : Set ℝ} {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    {U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ)}
    {dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)} {t : ℝ} (α : Fin M)
    (hderiv : HasDerivWithinAt
      (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α)) (dtU t α) I t)
    (x : CoordinateSpace d) :
    HasDerivWithinAt (fun τ ↦ kmRep (by linarith) (U τ) x α)
      (kmRep (by linarith) (dtU t) x α) I t := by
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  let ev : H^{s - 1}(CoordinateSpace d, ℂ) →L[ℝ] ℂ :=
    ((evalZeroAtInftyCLM x).comp (toZeroAtInftyCLM hs1')).restrictScalars ℝ
  have h1 := ev.hasFDerivAt.comp_hasDerivWithinAt t hderiv
  refine h1.congr (fun τ _ ↦ ?_) ?_
  · exact (congrArg (fun f : C₀(CoordinateSpace d, ℂ) ↦ f x)
      (toZeroAtInftyCLM_inclusion hs1' hle (U τ α))).symm
  · exact (congrArg (fun f : C₀(CoordinateSpace d, ℂ) ↦ f x)
      (toZeroAtInftyCLM_inclusion hs1' hle (U t α))).symm

/-- Exact equivalence between the `H^{s - 1}` globalized PDE of `S` and its pointwise classical
PDE at every `(x, α)`. -/
theorem km_pointwise_pde_iff_hsub1 (S : KmGlobalCoeff d M) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U : Fin M → H^{s}(CoordinateSpace d, ℂ))
    (dU : Fin M → H^{s - 1}(CoordinateSpace d, ℂ)) :
    (∀ α, kmApplyMatBessel (by linarith) S.a0Const
        (kmMatBessel₀ S (by linarith)
          (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β))) dU α =
      kmVecBesselF S (by linarith)
        (fun β ↦ inclusion (sub_le_self s zero_le_one) (U β)) α -
      kmMollFluxSub1 S hs 0 U α) ↔
    (∀ x α,
      (∑ β, S.mat₀ (kmRep (by linarith) U x) α β * kmRep (by linarith) dU x β) +
        (∑ j, ∑ β, S.mat j (kmRep (by linarith) U x) α β *
          fderiv ℝ (fun y ↦ kmRep (by linarith) U y β) x (EuclideanSpace.single j (1 : ℝ))) =
        S.vecF (kmRep (by linarith) U x) α) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs1 : (d : ℝ) / 2 < s - 1 := by linarith
  have hs1' : Module.finrank ℝ (CoordinateSpace d) < 2 * (s - 1) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hle : s - 1 ≤ s := sub_le_self s zero_le_one
  let U1 : Fin M → H^{s - 1}(CoordinateSpace d, ℂ) := fun β ↦ inclusion hle (U β)
  have hrep_eq (x : CoordinateSpace d) : kmRep hs1 U1 x = kmRep hs0 U x := by
    funext β
    exact congrArg (fun f : C₀(CoordinateSpace d, ℂ) ↦ f x)
      (toZeroAtInftyCLM_inclusion hs1' hle (U β))
  have heval (α : Fin M) (x : CoordinateSpace d) :
      (toZeroAtInftyCLM hs1' (kmApplyMatBessel hs1 S.a0Const (kmMatBessel₀ S hs1 U1) dU α) x =
        toZeroAtInftyCLM hs1' (kmVecBesselF S hs1 U1 α - kmMollFluxSub1 S hs 0 U α) x) ↔
      ((∑ β, S.mat₀ (kmRep hs0 U x) α β * kmRep hs1 dU x β) +
        (∑ j, ∑ β, S.mat j (kmRep hs0 U x) α β *
          fderiv ℝ (fun y ↦ kmRep hs0 U y β) x (EuclideanSpace.single j (1 : ℝ))) =
        S.vecF (kmRep hs0 U x) α) := by
    rw [toZeroAtInftyCLM_kmApplyMatBessel_apply, map_sub, FunLike.coe_sub,
      Pi.sub_apply, toZeroAtInftyCLM_kmVecBesselF_apply, kmMollFluxSub1_zero, map_sum,
      FunLike.coe_sum, Finset.sum_apply]
    have hA0 (β : Fin M) :
        (S.a0Const α β + toZeroAtInftyCLM hs1' (kmMatBessel₀ S hs1 U1 α β) x) *
          toZeroAtInftyCLM hs1' (dU β) x =
        S.mat₀ (kmRep hs0 U x) α β * kmRep hs1 dU x β := by
      rw [toZeroAtInftyCLM_kmMatBessel₀_apply, hrep_eq x]; rfl
    have hFl (j : Fin d) :
        toZeroAtInftyCLM hs1' (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j U1)
          (fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)) α) x =
        ∑ β : Fin M, S.mat j (kmRep hs0 U x) α β *
          fderiv ℝ (fun y ↦ kmRep hs0 U y β) x (EuclideanSpace.single j (1 : ℝ)) := by
      rw [toZeroAtInftyCLM_kmApplyMatBessel_apply]
      refine Finset.sum_congr rfl fun β _ ↦ ?_
      rw [toZeroAtInftyCLM_kmMatBessel_apply, hrep_eq x,
        ← fderiv_toZeroAtInftyCLM_apply hs1' (U β) x (EuclideanSpace.single j (1 : ℝ))]
      rfl
    have hF : S.gF α (kmStateEquiv M (kmRep hs1 U1 x)) = S.vecF (kmRep hs0 U x) α := by
      rw [hrep_eq x]; rfl
    have hFl_sum : (∑ j : Fin d, toZeroAtInftyCLM hs1'
          (kmApplyMatBessel hs1 (S.aConst j) (kmMatBessel S hs1 j U1)
            (fun β ↦ besselLineDerivCLM s (EuclideanSpace.single j (1 : ℝ)) (U β)) α) x) =
        ∑ j : Fin d, ∑ β : Fin M, S.mat j (kmRep hs0 U x) α β *
          fderiv ℝ (fun y ↦ kmRep hs0 U y β) x (EuclideanSpace.single j (1 : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ hFl j
    have hA0_sum : (∑ β : Fin M, (S.a0Const α β +
          toZeroAtInftyCLM hs1' (kmMatBessel₀ S hs1 U1 α β) x) *
            toZeroAtInftyCLM hs1' (dU β) x) =
        ∑ β : Fin M, S.mat₀ (kmRep hs0 U x) α β * kmRep hs1 dU x β :=
      Finset.sum_congr rfl fun β _ ↦ hA0 β
    rw [hA0_sum, hFl_sum, hF]
    exact eq_sub_iff_add_eq
  constructor
  · intro h x α
    exact (heval α x).mp (congrArg (fun u ↦ toZeroAtInftyCLM hs1' u x) (h α))
  · intro h α
    refine toZeroAtInftyCLM_injective hs1' (ZeroAtInftyContinuousMap.ext fun x ↦ ?_)
    exact (heval α x).mpr (h x α)

end ClassicalRegularity

section LocalExistence

variable {d M : ℕ}

/-- Compact neighborhood thickening of a nonempty compact subset `K₀` inside an open set `𝒪`. -/
theorem exists_km_compact_nbhd {𝒪 K₀ : Set (Fin M → ℂ)} (h𝒪 : IsOpen 𝒪)
    (hK₀ : IsCompact K₀) (hK₀_sub : K₀ ⊆ 𝒪) (hne : K₀.Nonempty) :
    ∃ (δ : ℝ) (K₁ : Set (Fin M → ℂ)),
      0 < δ ∧ IsCompact K₁ ∧ K₁ ⊆ 𝒪 ∧ ∀ w ∈ K₀, ∀ v, ‖v - w‖ < δ → v ∈ K₁ := by
  have hball : ∀ w ∈ K₀, ∃ r > (0 : ℝ), Metric.closedBall w (2 * r) ⊆ 𝒪 := by
    intro w hw
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp h𝒪 w (hK₀_sub hw)
    refine ⟨ε / 4, by positivity, ?_⟩
    intro v hv
    apply hsub
    rw [Metric.mem_closedBall] at hv
    rw [Metric.mem_ball]
    linarith
  choose r hr_pos hr_sub using fun w : K₀ ↦ hball w.val w.property
  have hcov : K₀ ⊆ ⋃ w : K₀, Metric.ball w.val (r w) := fun w hw ↦
    Set.mem_iUnion.mpr ⟨⟨w, hw⟩, Metric.mem_ball_self (hr_pos ⟨w, hw⟩)⟩
  obtain ⟨s_fin, hs_cov⟩ := hK₀.elim_finite_subcover
    (fun w : K₀ ↦ Metric.ball w.val (r w)) (fun _ ↦ Metric.isOpen_ball) hcov
  have hs_ne : s_fin.Nonempty := by
    obtain ⟨w₀, hw₀⟩ := hne
    have hmem := hs_cov hw₀
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨w, hw_s, _⟩ := hmem
    exact ⟨w, hw_s⟩
  let δ : ℝ := s_fin.inf' hs_ne r
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hs_ne).mpr fun w _ ↦ hr_pos w
  let K₁ : Set (Fin M → ℂ) := ⋃ w ∈ s_fin, Metric.closedBall w.val (2 * r w)
  refine ⟨δ, K₁, hδ_pos, s_fin.isCompact_biUnion fun w _ ↦ isCompact_closedBall _ _, ?_, ?_⟩
  · refine Set.iUnion₂_subset fun w _ ↦ hr_sub w
  · intro w hw v hvw
    have hmem := hs_cov hw
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨w₀, hw₀_s, hw_ball⟩ := hmem
    refine Set.mem_iUnion₂.mpr ⟨w₀, hw₀_s, ?_⟩
    rw [Metric.mem_closedBall]
    rw [Metric.mem_ball] at hw_ball
    have hδ_le : δ ≤ r w₀ := Finset.inf'_le r hw₀_s
    calc dist v w₀.val ≤ dist v w + dist w w₀.val := dist_triangle v w w₀.val
      _ = ‖v - w‖ + dist w w₀.val := by rw [dist_eq_norm]
      _ ≤ 2 * r w₀ := by linarith

/-- **Local classical `H^s` existence on `[0, T]` (`0 < T`)** for a smooth quasilinear symmetric
hyperbolic system `(𝒜₀, 𝒜, ℱ)` on an open state domain `𝒪`, with initial data `U₀` taking values
in a compact subset `K₀ ⊆ 𝒪`. -/
theorem exists_km_local_solution {𝒪 : Set (Fin M → ℂ)}
    {𝒜₀ : (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ}
    {𝒜 : Fin d → (Fin M → ℂ) → Matrix (Fin M) (Fin M) ℂ} {ℱ : (Fin M → ℂ) → (Fin M → ℂ)}
    (hSys : IsSmoothQuasilinearSymmetricHyperbolic 𝒪 𝒜₀ 𝒜 ℱ) {s : ℝ} (hs : (d : ℝ) / 2 + 1 < s)
    (U₀ : Fin M → H^{s}(CoordinateSpace d, ℂ)) {K₀ : Set (Fin M → ℂ)} (hK₀ : IsCompact K₀)
    (hK₀_sub : K₀ ⊆ 𝒪) (hU₀ : ∀ x, kmRep (by linarith) U₀ x ∈ K₀) :
    ∃ (T : ℝ) (U : ℝ → Fin M → H^{s}(CoordinateSpace d, ℂ))
      (dtU : ℝ → Fin M → H^{s - 1}(CoordinateSpace d, ℂ)),
      0 < T ∧ U 0 = U₀ ∧
      ContinuousOn U (Set.Icc 0 T) ∧ ContinuousOn dtU (Set.Icc 0 T) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ α,
        HasDerivWithinAt (fun τ ↦ inclusion (sub_le_self s zero_le_one) (U τ α))
          (dtU t α) (Set.Icc 0 T) t) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x, kmRep (by linarith) (U t) x ∈ 𝒪) ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x α,
        (∑ β, 𝒜₀ (kmRep (by linarith) (U t) x) α β * kmRep (by linarith) (dtU t) x β) +
          (∑ j, ∑ β, 𝒜 j (kmRep (by linarith) (U t) x) α β *
            fderiv ℝ (fun y ↦ kmRep (by linarith) (U t) y β) x
              (EuclideanSpace.single j (1 : ℝ))) =
          ℱ (kmRep (by linarith) (U t) x) α) := by
  have hs0 : (d : ℝ) / 2 < s := by linarith
  have hs' : Module.finrank ℝ (CoordinateSpace d) < 2 * s := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hK₀_ne : K₀.Nonempty := ⟨kmRep hs0 U₀ 0, hU₀ 0⟩
  obtain ⟨δ, K₁, hδ_pos, hK₁, hK₁_sub, hK₁_nbhd⟩ :=
    exists_km_compact_nbhd hSys.1 hK₀ hK₀_sub hK₀_ne
  obtain ⟨S, hS_eq⟩ := exists_kmGlobalCoeff hSys hK₁ hK₁_sub
  obtain ⟨Tg, U, dtU, hTg, hU0, hU_cont, hdtU_cont, hderiv, hpde⟩ :=
    exists_km_global_solution S hs U₀
  -- Shrink `T ∈ (0, Tg]` by continuity of `U` at `0` so `kmRep (U t) x ∈ K₁ ⊆ 𝒪`
  have hcont_c0 : ContinuousWithinAt
      (fun t (α : Fin M) ↦ toZeroAtInftyCLM hs' (U t α)) (Set.Icc 0 Tg) 0 :=
    continuousWithinAt_pi.mpr fun α ↦
      ((toZeroAtInftyCLM hs').continuous.tendsto _).comp
        ((continuousOn_pi.mp hU_cont α) 0 ⟨le_rfl, hTg.le⟩)
  obtain ⟨η, hη_pos, hη⟩ :=
    Metric.mem_nhdsWithin_iff.mp (Metric.tendsto_nhds.mp hcont_c0 δ hδ_pos)
  set T : ℝ := min Tg (η / 2)
  have hT_pos : 0 < T := lt_min hTg (half_pos hη_pos)
  have hT_le : T ≤ Tg := min_le_left _ _
  have hsub : Set.Icc 0 T ⊆ Set.Icc 0 Tg := Set.Icc_subset_Icc_right hT_le
  have hmem_K₁ (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : CoordinateSpace d) :
      kmRep hs0 (U t) x ∈ K₁ := by
    refine hK₁_nbhd (kmRep hs0 U₀ x) (hU₀ x) (kmRep hs0 (U t) x) ?_
    have hdist0 : t ∈ Metric.ball (0 : ℝ) η := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
      linarith [ht.2, min_le_right Tg (η / 2)]
    have hlt : dist (fun α ↦ toZeroAtInftyCLM hs' (U t α))
        (fun α ↦ toZeroAtInftyCLM hs' (U 0 α)) < δ := hη ⟨hdist0, hsub ht⟩
    rw [dist_eq_norm, hU0] at hlt
    rw [pi_norm_lt_iff hδ_pos]
    intro α
    have hle_α : ‖(toZeroAtInftyCLM hs' (U t α) - toZeroAtInftyCLM hs' (U₀ α)) x‖ ≤
        ‖toZeroAtInftyCLM hs' (U t α) - toZeroAtInftyCLM hs' (U₀ α)‖ :=
      ((toZeroAtInftyCLM hs' (U t α) - toZeroAtInftyCLM hs' (U₀ α)).toBCF.norm_coe_le_norm x
        ).trans_eq (toZeroAtInftyCLM hs' (U t α) - toZeroAtInftyCLM hs' (U₀ α)).norm_toBCF_eq_norm
    have hlt_α : ‖toZeroAtInftyCLM hs' (U t α) - toZeroAtInftyCLM hs' (U₀ α)‖ < δ :=
      (pi_norm_lt_iff hδ_pos).mp hlt α
    exact hle_α.trans_lt hlt_α
  refine ⟨T, U, dtU, hT_pos, hU0, hU_cont.mono hsub, hdtU_cont.mono hsub,
    fun t ht α ↦ (hderiv t (hsub ht) α).mono hsub,
    fun t ht x ↦ hK₁_sub (hmem_K₁ t ht x), fun t ht x α ↦ ?_⟩
  have hpt := (km_pointwise_pde_iff_hsub1 S hs (U t) (dtU t)).mp (hpde t (hsub ht)) x α
  obtain ⟨hA0, hA, hF⟩ := hS_eq (kmRep hs0 (U t) x) (hmem_K₁ t ht x)
  simpa only [hA0, hA, hF] using hpt

end LocalExistence

end TauCeti
