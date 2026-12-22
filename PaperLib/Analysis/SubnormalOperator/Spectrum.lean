module

public import PaperLib.Analysis.SubnormalOperator.Basic

import PaperLib.Analysis.InnerProductSpace.OperatorNormIsometry.Basic
import PaperLib.Analysis.Spectral.JacobiOperator.Basic
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import TauCeti.Analysis.InnerProductSpace.BorelCalculus.Basic
import TauCeti.Analysis.Normed.Operator.ApproximatePointSpectrum

/-!
# Spectral Inclusion, Hole Filling, and Rotational Invariance for Subnormal Operators

Spectral theory for normal extensions and minimal normal extensions of subnormal operators on
complex Hilbert spaces:

- Boundary inclusion (`ContinuousLinearMap.IsNormalExtension.frontier_spectrum_subset`): for any
  normal extension `(ι, N)` of `S`, `frontier (spectrum ℂ S) ⊆ spectrum ℂ N`.
- Conway's spectral inclusion theorem
  (`ContinuousLinearMap.IsMinimalNormalExtension.spectrum_subset_spectrum`): for any minimal normal
  extension `(ι, N)` of `S`, `spectrum ℂ N ⊆ spectrum ℂ S`.
- Connected-component dichotomy and Conway's hole-filling theorem
  (`ContinuousLinearMap.IsMinimalNormalExtension.subset_or_disjoint_spectrum_of_isConnected`,
  `ContinuousLinearMap.IsMinimalNormalExtension.spectrum_eq_union_holes`): every connected
  component of `(spectrum ℂ N)ᶜ` either lies entirely inside `spectrum ℂ S` or is disjoint from it,
  and `spectrum ℂ S` equals the union of `spectrum ℂ N` with those components of `(spectrum ℂ N)ᶜ`
  contained in `spectrum ℂ S`, each of which is bounded.
- Rotational invariance (`ContinuousLinearMap.isConnectedComponent_circle_invariant`,
  `ContinuousLinearMap.IsMinimalNormalExtension.isRotationallyInvariant_spectrum`): connected
  components of circle-invariant subsets of `ℂ` are circle-invariant, and rotational invariance of
  `spectrum ℂ N` implies rotational invariance of `spectrum ℂ S`.
- Concrete witnesses: spectral equality for minimal normal extensions of normal operators
  (`ContinuousLinearMap.IsMinimalNormalExtension.spectrum_eq_of_isStarNormal`,
  `ContinuousLinearMap.reflection2Op_spectrum_witness`), and strict inclusion
  `spectrum ℂ N = Metric.sphere 0 1 ⊂ Metric.closedBall 0 1 = spectrum ℂ S` for the unilateral
  shift on `ℓ²(ℕ)` extending minimally to the bilateral shift on `ℓ²(ℤ)`
  (`ContinuousLinearMap.exists_isMinimalNormalExtension_spectrum_ssubset`).

## Main declarations

- `ContinuousLinearMap.IsNormalExtension.frontier_spectrum_subset`
- `ContinuousLinearMap.IsMinimalNormalExtension.spectrum_subset_spectrum`
- `ContinuousLinearMap.IsMinimalNormalExtension.subset_or_disjoint_spectrum_of_isConnected`
- `ContinuousLinearMap.IsMinimalNormalExtension.spectrum_eq_union_holes`
- `ContinuousLinearMap.isConnectedComponent_circle_invariant`
- `ContinuousLinearMap.IsMinimalNormalExtension.isRotationallyInvariant_spectrum`
- `ContinuousLinearMap.IsMinimalNormalExtension.spectrum_eq_of_isStarNormal`
- `ContinuousLinearMap.reflection2Op_spectrum_witness`
- `ContinuousLinearMap.exists_isMinimalNormalExtension_spectrum_ssubset`

## References

* A. R. Mirotin, *On the spectra of multidimensional normal discrete Hausdorff operators*,
  arXiv:2307.03271 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set TauCeti Topology
open scoped InnerProductSpace

namespace ContinuousLinearMap

universe u v

/-! ### Section 1: Boundary and Spectral Inclusion -/

section SpectralInclusion

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

private lemma isNormalExtension_approximatePointSpectrum_subset
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) :
    S.approximatePointSpectrum ⊆ N.approximatePointSpectrum := by
  intro z hz
  rw [mem_approximatePointSpectrum_iff] at hz ⊢
  rcases hz with ⟨x, hx_norm, hx_lim⟩
  refine ⟨fun n ↦ ι (x n), fun n ↦ (ι.norm_map (x n)).trans (hx_norm n), ?_⟩
  have hres : (fun n ↦ N (ι (x n)) - z • ι (x n)) = fun n ↦ ι (S (x n) - z • x n) := by
    ext n
    rw [hN.apply_isometry, map_sub, map_smul]
  rw [hres]
  simpa only [Function.comp_def, map_zero] using ι.continuous.continuousAt.tendsto.comp hx_lim

/-- **Boundary inclusion for normal extensions**: if `(ι, N)` is a normal extension of `S`, then
`frontier (spectrum ℂ S) ⊆ spectrum ℂ N`. -/
theorem IsNormalExtension.frontier_spectrum_subset [CompleteSpace H]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsNormalExtension ι N) :
    frontier (spectrum ℂ S) ⊆ spectrum ℂ N :=
  (S.frontier_spectrum_subset_approximatePointSpectrum).trans
    ((isNormalExtension_approximatePointSpectrum_subset hN).trans
      N.approximatePointSpectrum_subset_spectrum)

private lemma isMinimalNormalExtension_sub_smul
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) (μ : ℂ) :
    (S - μ • 1).IsMinimalNormalExtension ι (N - μ • 1) := by
  have hnorm : IsStarNormal (N - μ • 1) := by
    refine ⟨?_⟩
    have hcomm : Commute N.adjoint N := hN.isNormalExtension.isStarNormal.star_comm_self
    have hstar : star (N - μ • (1 : K →L[ℂ] K)) = N.adjoint - (star μ) • 1 := by
      simp [star_eq_adjoint, star_smul]
    rw [hstar]
    exact (hcomm.sub_right (Algebra.commute_algebraMap_right μ N.adjoint)).sub_left
      ((Algebra.commute_algebraMap_left (star μ) N).sub_right
        (Algebra.commute_algebraMap_right μ (star μ • (1 : K →L[ℂ] K))))
  have hext : ∀ h : H, (N - μ • 1) (ι h) = ι ((S - μ • 1) h) := fun h ↦ by
    simp [hN.isNormalExtension.apply_isometry h]
  refine ⟨(isNormalExtension_iff (S - μ • 1) ι (N - μ • 1)).mpr ⟨hnorm, hext⟩, ?_⟩
  intro M hM_cl hM_range hM_red
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hM_inv : M ∈ Module.End.invtSubmodule ((N - μ • 1 : K →L[ℂ] K) : Module.End ℂ K) ∧
      M ∈ Module.End.invtSubmodule ((N - μ • 1).adjoint : Module.End ℂ K) :=
    isReducing_iff_mem_invtSubmodule_adjoint.mp hM_red
  have hM_N : M ∈ Module.End.invtSubmodule (N : Module.End ℂ K) := fun x hx ↦ by
    have h1 : (N - μ • (1 : K →L[ℂ] K)) x ∈ M := hM_inv.1 hx
    have h2 : μ • x ∈ M := M.smul_mem μ hx
    simpa [sub_apply, smul_apply, one_def] using M.add_mem h1 h2
  have hadj : (N - μ • (1 : K →L[ℂ] K)).adjoint = N.adjoint - (star μ) • 1 := by
    rw [← star_eq_adjoint, star_sub, star_smul, star_one, star_eq_adjoint]
  have hM_adj : M ∈ Module.End.invtSubmodule (N.adjoint : Module.End ℂ K) := fun x hx ↦ by
    have h1 : (N - μ • (1 : K →L[ℂ] K)).adjoint x ∈ M := hM_inv.2 hx
    rw [hadj] at h1
    have h2 : (star μ) • x ∈ M := M.smul_mem (star μ) hx
    simpa [sub_apply, smul_apply, one_def] using M.add_mem h1 h2
  exact hN.eq_top_of_isReducing hM_cl hM_range
    (isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨hM_N, hM_adj⟩)

private lemma mem_spectrum_iff_zero_mem_spectrum_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (T : E →L[ℂ] E) (μ : ℂ) :
    μ ∈ spectrum ℂ T ↔ (0 : ℂ) ∈ spectrum ℂ (T - μ • 1) := by
  rw [spectrum.mem_iff, spectrum.mem_iff, Algebra.algebraMap_eq_smul_one,
    Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff,
    ← neg_sub T (μ • 1), IsUnit.neg_iff]

private lemma notMem_spectrum_zero_of_isMinimalNormalExtension
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) (h0 : (0 : ℂ) ∉ spectrum ℂ S) :
    (0 : ℂ) ∉ spectrum ℂ N := by
  let _ : IsStarNormal N := hN.isNormalExtension.isStarNormal
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, zero_smul, zero_sub, IsUnit.neg_iff,
    not_not] at h0
  obtain ⟨u, hu⟩ := h0
  let M : ℝ := ‖(u⁻¹ : (H →L[ℂ] H)ˣ).val‖
  let δ : ℝ := (2 * (M + 1))⁻¹
  have hM_nonneg : 0 ≤ M := norm_nonneg _
  have hδ_pos : 0 < δ := inv_pos.mpr (by linarith)
  let U : Set (spectrum ℂ N) := Subtype.val ⁻¹' Metric.ball (0 : ℂ) δ
  have hU_open : IsOpen U := Metric.isOpen_ball.preimage continuous_subtypeVal
  let P : K →L[ℂ] K := N.spectralPVM.proj U hU_open.measurableSet
  let idB : BoundedBorelFunction (spectrum ℂ N) := N.spectrumId
  let χU : BoundedBorelFunction (spectrum ℂ N) :=
    BoundedBorelFunction.indicator U hU_open.measurableSet 1
  have hNP_eq : ∀ n : ℕ, N ^ n * P = N.borelCalculus (idB ^ n * χU) := fun n ↦ by
    rw [map_mul, map_pow, N.borelCalculus_spectrumId, N.borelCalculus_indicator]
  have hNP_norm : ∀ n : ℕ, ‖N ^ n * P‖ ≤ δ ^ n := fun n ↦ by
    rw [hNP_eq n]
    refine N.norm_borelCalculus_le (pow_nonneg hδ_pos.le n) fun x ↦ ?_
    change ‖(idB x) ^ n * χU x‖ ≤ δ ^ n
    have hid : idB x = (x : ℂ) := N.spectrumId_apply x
    by_cases hx : x ∈ U
    · have hx_lt : ‖(x : ℂ)‖ < δ := by simpa [U, Metric.mem_ball, dist_zero_right] using hx
      have hχ : χU x = 1 := by
        simp only [χU, BoundedBorelFunction.indicator_apply, Set.indicator_of_mem hx,
          IsOneApply.one_apply]
      rw [hχ, hid, mul_one, norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) hx_lt.le n
    · have hχ : χU x = 0 := by
        simp only [χU, BoundedBorelFunction.indicator_apply, Set.indicator_of_notMem hx]
      rw [hχ, mul_zero, norm_zero]
      exact pow_nonneg hδ_pos.le n
  have hcomm_N : Commute N P :=
    (N.forall_commute_spectralPVM_proj_iff N).mpr (Commute.refl N) U hU_open.measurableSet
  have hcomm_adj : Commute P N.adjoint :=
    hN.isNormalExtension.isStarNormal.commute_star_right hcomm_N.symm
  have hP_range : ∀ h : H, P (ι h) = 0 := fun h ↦ by
    have hbound : ∀ n : ℕ, 1 ≤ n → ‖P (ι h)‖ ≤ (δ * M) ^ n * ‖h‖ := fun n hn ↦ by
      have hinv : (S ^ n) (((u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h) = h := by
        have hmul_pow : (u : H →L[ℂ] H) ^ n * (u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n = 1 := by
          rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← Units.val_mul,
            inv_pow, mul_inv_cancel, Units.val_one]
        have hu_pow : (u : H →L[ℂ] H) ^ n = S ^ n := by rw [hu]
        change (S ^ n * (u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h = h
        rw [← hu_pow, hmul_pow, one_def, id_apply]
      have hι_pow : ι h = (N ^ n) (ι (((u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h)) := by
        rw [hN.isNormalExtension.pow, hinv]
      have hP_comm : P * N ^ n = N ^ n * P := (hcomm_N.pow_left n).symm
      calc ‖P (ι h)‖
          = ‖(P * N ^ n) (ι (((u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h))‖ := by
              rw [hι_pow]; rfl
        _ = ‖(N ^ n * P) (ι (((u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h))‖ := by rw [hP_comm]
        _ ≤ ‖N ^ n * P‖ * ‖ι (((u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h)‖ := (N ^ n * P).le_opNorm _
        _ = ‖N ^ n * P‖ * ‖((u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n) h‖ := by rw [ι.norm_map]
        _ ≤ δ ^ n * (‖(u⁻¹ : (H →L[ℂ] H)ˣ).val ^ n‖ * ‖h‖) := by
              gcongr
              · exact hNP_norm n
              · exact ContinuousLinearMap.le_opNorm _ h
        _ ≤ δ ^ n * (M ^ n * ‖h‖) := by
              gcongr
              exact norm_pow_le' _ hn
        _ = (δ * M) ^ n * ‖h‖ := by rw [mul_pow, mul_assoc]
    have hδM_nonneg : 0 ≤ δ * M := mul_nonneg hδ_pos.le hM_nonneg
    have hδM_lt : δ * M < 1 := by
      rw [show δ * M = M / (2 * (M + 1)) by simp [δ, div_eq_inv_mul, mul_comm]]
      rw [div_lt_one (by linarith)]
      linarith
    have htend : Tendsto (fun n : ℕ ↦ (δ * M) ^ n * ‖h‖) atTop (nhds 0) := by
      simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one hδM_nonneg hδM_lt).mul_const ‖h‖
    have hle0 : ‖P (ι h)‖ ≤ 0 :=
      ge_of_tendsto htend ((eventually_ge_atTop 1).mono fun n hn ↦ hbound n hn)
    exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
  have hker_range : LinearMap.range ι.toLinearMap ≤ P.ker := by
    rintro _ ⟨h, rfl⟩
    exact LinearMap.mem_ker.mpr (hP_range h)
  have hker_red : P.ker.IsReducing (N : Module.End ℂ K) := by
    have : CompleteSpace P.ker := P.isClosed_ker.completeSpace_coe
    refine isReducing_iff_mem_invtSubmodule_adjoint.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
    · change P (N x) = 0
      change P x = 0 at hx
      rw [← comp_apply, ← mul_def, hcomm_N.symm.eq, mul_def, comp_apply, hx, map_zero]
    · change P (N.adjoint x) = 0
      change P x = 0 at hx
      rw [← comp_apply, ← mul_def, hcomm_adj.eq, mul_def, comp_apply, hx, map_zero]
  have hker_top : P.ker = ⊤ := hN.eq_top_of_isReducing P.isClosed_ker hker_range hker_red
  have hP0 : P = 0 := by
    ext x
    exact LinearMap.mem_ker.mp (hker_top ▸ Submodule.mem_top)
  have hU_empty : U = ∅ := (N.spectralPVM_proj_eq_zero_iff hU_open).mp hP0
  intro h0N
  have hmem : (⟨0, h0N⟩ : spectrum ℂ N) ∈ U := by simp [U, hδ_pos]
  rw [hU_empty] at hmem
  exact hmem

/-- **Conway's spectral inclusion theorem**: if `(ι, N)` is a minimal normal extension of `S`,
then `spectrum ℂ N ⊆ spectrum ℂ S`. -/
theorem IsMinimalNormalExtension.spectrum_subset_spectrum
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) :
    spectrum ℂ N ⊆ spectrum ℂ S := by
  intro μ hμN
  by_contra hμS
  rw [mem_spectrum_iff_zero_mem_spectrum_sub_smul] at hμN hμS
  exact notMem_spectrum_zero_of_isMinimalNormalExtension (isMinimalNormalExtension_sub_smul hN μ)
    hμS hμN

end SpectralInclusion

/-! ### Section 2: Hole Filling and Connected Component Dichotomy -/

section HoleFilling

variable {H : Type u} {K : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- **Component dichotomy for minimal normal extensions**: if `(ι, N)` is a minimal normal
extension of `S` and `U ⊆ (spectrum ℂ N)ᶜ` is connected, then either `U ⊆ spectrum ℂ S` or `U` is
disjoint from `spectrum ℂ S`. -/
theorem IsMinimalNormalExtension.subset_or_disjoint_spectrum_of_isConnected [CompleteSpace H]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) {U : Set ℂ} (hUN : U ⊆ (spectrum ℂ N)ᶜ)
    (hU : IsConnected U) :
    U ⊆ spectrum ℂ S ∨ Disjoint U (spectrum ℂ S) := by
  have hfr : frontier (spectrum ℂ S) ⊆ spectrum ℂ N := hN.isNormalExtension.frontier_spectrum_subset
  have hsub : U ⊆ interior (spectrum ℂ S) ∪ (spectrum ℂ S)ᶜ := by
    intro z hzU
    by_cases hzS : z ∈ spectrum ℂ S
    · left
      by_contra hzint
      have hzfr : z ∈ frontier (spectrum ℂ S) := ⟨subset_closure hzS, hzint⟩
      exact hUN hzU (hfr hzfr)
    · exact Or.inr hzS
  have hdisj : Disjoint (interior (spectrum ℂ S)) (spectrum ℂ S)ᶜ :=
    Set.disjoint_compl_right_iff_subset.mpr interior_subset
  rcases hU.isPreconnected.subset_or_subset isOpen_interior (spectrum.isClosed ℂ S).isOpen_compl
      hdisj hsub with h1 | h2
  · exact Or.inl (h1.trans interior_subset)
  · exact Or.inr (Set.disjoint_left.mpr fun _ hzU hzS ↦ h2 hzU hzS)

/-- **Conway's hole-filling theorem**: if `(ι, N)` is a minimal normal extension of `S`, then
`spectrum ℂ S` equals `spectrum ℂ N` together with the union of those connected components of
`(spectrum ℂ N)ᶜ` contained in `spectrum ℂ S`, and every such component is bounded. -/
theorem IsMinimalNormalExtension.spectrum_eq_union_holes [CompleteSpace H]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) :
    spectrum ℂ S =
      spectrum ℂ N ∪
        ⋃₀ {U : Set ℂ |
          (∃ z ∈ (spectrum ℂ N)ᶜ, U = connectedComponentIn (spectrum ℂ N)ᶜ z) ∧
            U ⊆ spectrum ℂ S} ∧
      ∀ U : Set ℂ,
        (∃ z ∈ (spectrum ℂ N)ᶜ, U = connectedComponentIn (spectrum ℂ N)ᶜ z) →
          U ⊆ spectrum ℂ S → Bornology.IsBounded U := by
  refine ⟨Set.Subset.antisymm ?_ ?_, fun U _ hUS ↦ (spectrum.isBounded ℂ S).subset hUS⟩
  · intro z hzS
    by_cases hzN : z ∈ spectrum ℂ N
    · exact Or.inl hzN
    · right
      have hzC : z ∈ (spectrum ℂ N)ᶜ := hzN
      let U : Set ℂ := connectedComponentIn (spectrum ℂ N)ᶜ z
      have hU_conn : IsConnected U := isConnected_connectedComponentIn_iff.mpr hzC
      have hU_sub : U ⊆ (spectrum ℂ N)ᶜ := connectedComponentIn_subset _ _
      have hzU : z ∈ U := mem_connectedComponentIn hzC
      have hU_S : U ⊆ spectrum ℂ S := by
        rcases hN.subset_or_disjoint_spectrum_of_isConnected hU_sub hU_conn with hsub | hdisj
        · exact hsub
        · exact False.elim (Set.disjoint_left.mp hdisj hzU hzS)
      exact Set.mem_sUnion.mpr ⟨U, ⟨⟨z, hzC, rfl⟩, hU_S⟩, hzU⟩
  · refine Set.union_subset hN.spectrum_subset_spectrum ?_
    exact Set.sUnion_subset fun _ hU ↦ hU.2

end HoleFilling

/-! ### Section 3: Rotational Invariance -/

section RotationalInvariance

/-- **Circle invariance of connected components**: if a planar set `V ⊆ ℂ` is invariant under
multiplication by every unimodular scalar `ζ` (`‖ζ‖ = 1`), then each connected component of `V` is
likewise invariant under multiplication by every unimodular scalar. -/
theorem isConnectedComponent_circle_invariant {V : Set ℂ}
    (hV : ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' V = V)
    {U : Set ℂ} (hU : ∃ z ∈ V, U = connectedComponentIn V z) :
    ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' U = U := by
  have hstep : ∀ (x : ℂ) (hx : x ∈ V) (ζ : ℂ), ‖ζ‖ = 1 →
      ζ * x ∈ connectedComponentIn V x := by
    intro x hx ζ hζ
    obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff ζ).mp hζ
    let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t * θ : ℝ) * Complex.I) * x
    have hγ_cont : Continuous γ :=
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).mul
          continuous_const)).mul continuous_const
    have hγ_conn : IsPreconnected (γ '' Set.Icc (0 : ℝ) 1) :=
      isPreconnected_Icc.image γ hγ_cont.continuousOn
    have hγ_sub : γ '' Set.Icc (0 : ℝ) 1 ⊆ V := by
      rintro _ ⟨t, -, rfl⟩
      have hη : ‖Complex.exp ((t * θ : ℝ) * Complex.I)‖ = 1 :=
        (Complex.norm_eq_one_iff _).mpr ⟨t * θ, rfl⟩
      rw [← hV _ hη]
      exact ⟨x, hx, rfl⟩
    have hx_mem : x ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [γ]⟩
    have hζx_mem : ζ * x ∈ γ '' Set.Icc (0 : ℝ) 1 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [γ, hθ]⟩
    exact hγ_conn.subset_connectedComponentIn hx_mem hγ_sub hζx_mem
  have hsub : ∀ {W : Set ℂ}, (∃ z ∈ V, W = connectedComponentIn V z) →
      ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' W ⊆ W := by
    rintro W ⟨z, -, rfl⟩ ζ hζ _ ⟨u, hu, rfl⟩
    have huV : u ∈ V := connectedComponentIn_subset V z hu
    rw [connectedComponentIn_eq hu]
    exact hstep u huV ζ hζ
  intro ζ hζ
  refine Set.Subset.antisymm (hsub hU ζ hζ) ?_
  intro u hu
  have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
  have hζ_ne : ζ ≠ 0 := by
    intro h0
    simp [h0] at hζ
  have hinv_mem : ζ⁻¹ * u ∈ U := hsub hU ζ⁻¹ hζ_inv ⟨u, hu, rfl⟩
  exact ⟨ζ⁻¹ * u, hinv_mem, mul_inv_cancel_left₀ hζ_ne u⟩

/-- **Rotational invariance of subnormal spectra**: if `(ι, N)` is a minimal normal extension of
`S` and `spectrum ℂ N` is invariant under multiplication by every unimodular scalar `ζ`
(`‖ζ‖ = 1`), then `spectrum ℂ S` is invariant under multiplication by every unimodular scalar. -/
theorem IsMinimalNormalExtension.isRotationallyInvariant_spectrum {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N)
    (hrot : ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' spectrum ℂ N = spectrum ℂ N) :
    ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' spectrum ℂ S = spectrum ℂ S := by
  have hrot_compl : ∀ ζ : ℂ, ‖ζ‖ = 1 →
      (fun z ↦ ζ * z) '' (spectrum ℂ N)ᶜ = (spectrum ℂ N)ᶜ := by
    intro ζ hζ
    have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
    ext w
    simp only [Set.mem_image, Set.mem_compl_iff]
    refine ⟨?_, fun hwN ↦ ⟨ζ⁻¹ * w, fun hmem ↦ ?_, mul_inv_cancel_left₀ hζ_ne w⟩⟩
    · rintro ⟨z, hzN, rfl⟩ hmem
      apply hzN
      rw [← hrot ζ⁻¹ hζ_inv]
      exact ⟨ζ * z, hmem, inv_mul_cancel_left₀ hζ_ne z⟩
    · apply hwN
      rw [← hrot ζ hζ]
      exact ⟨ζ⁻¹ * w, hmem, mul_inv_cancel_left₀ hζ_ne w⟩
  have hsub : ∀ ζ : ℂ, ‖ζ‖ = 1 → (fun z ↦ ζ * z) '' spectrum ℂ S ⊆ spectrum ℂ S := by
    rintro ζ hζ _ ⟨z, hzS, rfl⟩
    rw [hN.spectrum_eq_union_holes.1] at hzS
    rcases hzS with hzN | hzU
    · refine hN.spectrum_subset_spectrum ?_
      rw [← hrot ζ hζ]
      exact ⟨z, hzN, rfl⟩
    · rcases Set.mem_sUnion.mp hzU with ⟨U, ⟨hU_comp, hU_sub⟩, hzU_mem⟩
      have hU_inv := isConnectedComponent_circle_invariant hrot_compl hU_comp ζ hζ
      refine hU_sub ?_
      rw [← hU_inv]
      exact ⟨z, hzU_mem, rfl⟩
  intro ζ hζ
  refine Set.Subset.antisymm (hsub ζ hζ) ?_
  have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
  have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
  intro w hwS
  exact ⟨ζ⁻¹ * w, hsub ζ⁻¹ hζ_inv ⟨w, hwS, rfl⟩, mul_inv_cancel_left₀ hζ_ne w⟩

end RotationalInvariance

/-! ### Section 4: Concrete Spectral Witnesses -/

section Witnesses

/-- Every minimal normal extension `(ι, N)` of a normal operator `S` has `spectrum ℂ N =
spectrum ℂ S`. -/
theorem IsMinimalNormalExtension.spectrum_eq_of_isStarNormal {H : Type u} {K : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : H →L[ℂ] H} {ι : H →ₗᵢ[ℂ] K} {N : K →L[ℂ] K}
    (hN : S.IsMinimalNormalExtension ι N) (hS : IsStarNormal S) :
    spectrum ℂ N = spectrum ℂ S := by
  obtain ⟨U, -, hUS⟩ := hN.exists_linearIsometryEquiv hS.isMinimalNormalExtension_id
  let Uclm : K →L[ℂ] H := U.toLinearIsometry.toContinuousLinearMap
  let Uinv : H →L[ℂ] K := U.symm.toLinearIsometry.toContinuousLinearMap
  let e : (K →L[ℂ] K) ≃ₐ[ℂ] (H →L[ℂ] H) :=
    { toFun := fun A ↦ Uclm ∘L A ∘L Uinv
      invFun := fun B ↦ Uinv ∘L B ∘L Uclm
      left_inv := fun A ↦ by ext x; simp [Uclm, Uinv]
      right_inv := fun B ↦ by ext y; simp [Uclm, Uinv]
      map_mul' := fun A B ↦ by ext y; simp [Uclm, Uinv]
      map_add' := fun A B ↦ by ext y; simp
      map_smul' := fun c A ↦ by ext y; simp [Uclm, Uinv] }
  have heN : e N = S := by
    ext y
    change U (N (U.symm y)) = S y
    rw [hUS, U.apply_symm_apply]
  rw [← heN, AlgEquiv.spectrum_eq]

/-- Concrete normal witness: `reflection2Op` on `WithLp 2 (ℂ × ℂ)` is its own minimal normal
extension and has spectrum `{-1, 1}`. -/
theorem reflection2Op_spectrum_witness :
    reflection2Op.IsMinimalNormalExtension LinearIsometry.id reflection2Op ∧
      spectrum ℂ reflection2Op = {(-1 : ℂ), (1 : ℂ)} := by
  refine ⟨isSymmetryOperator_reflection2Op.1.isStarNormal.isMinimalNormalExtension_id, ?_⟩
  have hsq : reflection2Op * reflection2Op = 1 := by
    refine ContinuousLinearMap.ext fun x ↦ WithLp.ofLp_injective 2 ?_
    ext <;> simp [reflection2Op_apply]
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    by_contra hne
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have hinv : IsUnit (z • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - reflection2Op) := by
      have hz2 : z ^ 2 - 1 ≠ 0 := fun h0 ↦ by
        have hfac : (z - 1) * (z + 1) = 0 := by linear_combination h0
        rcases mul_eq_zero.mp hfac with h | h
        · exact hne.2 (sub_eq_zero.mp h)
        · exact hne.1 (eq_neg_of_add_eq_zero_left h)
      let c : ℂ := (z ^ 2 - 1)⁻¹
      let R : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ) :=
        c • (z • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) + reflection2Op)
      refine ⟨⟨z • 1 - reflection2Op, R, ?_, ?_⟩, rfl⟩
      · calc (z • 1 - reflection2Op) * R
            = c • ((z • 1 - reflection2Op) * (z • 1 + reflection2Op)) := by
                simp only [R, mul_smul_comm]
          _ = c • ((z ^ 2) • 1 - reflection2Op * reflection2Op) := by
                congr 1
                rw [sub_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc,
                  one_mul, mul_smul_comm, mul_one, sq]
                abel
          _ = c • ((z ^ 2 - 1) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) := by
                rw [hsq, sub_smul, one_smul]
          _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hz2, one_smul]
      · calc R * (z • 1 - reflection2Op)
            = c • ((z • 1 + reflection2Op) * (z • 1 - reflection2Op)) := by
                simp only [R, smul_mul_assoc]
          _ = c • ((z ^ 2) • 1 - reflection2Op * reflection2Op) := by
                congr 1
                rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, mul_one, smul_mul_assoc,
                  one_mul, mul_smul_comm, mul_one, sq]
                abel
          _ = c • ((z ^ 2 - 1) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ))) := by
                rw [hsq, sub_smul, one_smul]
          _ = 1 := by rw [smul_smul, inv_mul_cancel₀ hz2, one_smul]
    exact (spectrum.mem_iff.mp hz) (by simpa [Algebra.algebraMap_eq_smul_one] using hinv)
  · rintro z (rfl | rfl)
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro hu
      let e₁ : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (0, 1)
      have he₁ : ((-1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - reflection2Op)
          e₁ = 0 := by
        apply WithLp.ofLp_injective 2
        ext <;> simp [e₁, reflection2Op_apply]
      have h0 : e₁ = 0 := (isUnit_iff_bijective.mp hu).1 (he₁.trans (map_zero _).symm)
      have h1 := congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).2) h0
      simp [e₁] at h1
    · rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one]
      intro hu
      let e₀ : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (1, 0)
      have he₀ : ((1 : ℂ) • (1 : WithLp 2 (ℂ × ℂ) →L[ℂ] WithLp 2 (ℂ × ℂ)) - reflection2Op)
          e₀ = 0 := by
        apply WithLp.ofLp_injective 2
        ext <;> simp [e₀, reflection2Op_apply]
      have h0 : e₀ = 0 := (isUnit_iff_bijective.mp hu).1 (he₀.trans (map_zero _).symm)
      have h1 := congrArg (fun x : WithLp 2 (ℂ × ℂ) ↦ (WithLp.ofLp x).1) h0
      simp [e₀] at h1

private lemma isMinimalNormalExtension_unilateralShift_bilateralShift :
    unilateralShift.IsMinimalNormalExtension JacobiOperator.halfLineInclusion
      JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap := by
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := unilateralShift
  let ι : lp (fun _ : ℕ ↦ ℂ) 2 →ₗᵢ[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 := JacobiOperator.halfLineInclusion
  let U := JacobiOperator.bilateralShift.symm
  let N : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    U.toLinearIsometry.toContinuousLinearMap
  let eZ : ℤ → lp (fun _ : ℤ ↦ ℂ) 2 := fun n ↦ lp.single 2 n (1 : ℂ)
  have hN_apply : ∀ (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ), N x n = x (n - 1) := fun x n ↦ by
    change U x n = x (n - 1)
    exact JacobiOperator.bilateralShift_symm_apply x n
  have hN_adj : N.adjoint =
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap := by
    dsimp only [N, U]
    rw [← JacobiOperator.adjoint_bilateralShift, adjoint_adjoint]
  have hN_adj_apply : ∀ (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ), N.adjoint x n = x (n + 1) :=
    fun x n ↦ by
      rw [hN_adj]
      change JacobiOperator.bilateralShift x n = x (n + 1)
      exact JacobiOperator.bilateralShift_apply x n
  have hN_star : IsStarNormal N := by
    refine ⟨?_⟩
    change Commute N.adjoint N
    rw [hN_adj]
    have h1 : JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap * N = 1 := by
      ext x n
      change JacobiOperator.bilateralShift (U x) n = x n
      simp [U]
    have h2 : N * JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap = 1 := by
      ext x n
      change U (JacobiOperator.bilateralShift x) n = x n
      simp [U]
    exact h1.trans h2.symm
  have hN_ext : ∀ h : lp (fun _ : ℕ ↦ ℂ) 2, N (ι h) = ι (S h) := fun h ↦ by
    ext n
    rw [hN_apply]
    change ι h (n - 1) = ι (S h) n
    by_cases hn0 : 0 ≤ n
    · lift n to ℕ using hn0
      rcases n with _ | k
      · simp only [Nat.cast_zero, zero_sub]
        rw [JacobiOperator.halfLineInclusion_apply_neg (by norm_num),
          JacobiOperator.halfLineInclusion_apply_zero, unilateralShift_apply_zero]
      · rw [show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
          JacobiOperator.halfLineInclusion_apply_natCast,
          JacobiOperator.halfLineInclusion_apply_natCast, unilateralShift_apply_succ]
    · have hn_neg : n < 0 := not_le.mp hn0
      have hn1_neg : n - 1 < 0 := by omega
      rw [JacobiOperator.halfLineInclusion_apply_neg hn_neg,
        JacobiOperator.halfLineInclusion_apply_neg hn1_neg]
  refine ⟨(isNormalExtension_iff S ι N).mpr ⟨hN_star, hN_ext⟩, fun M hM_cl hM_range hM_red ↦ ?_⟩
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have hM_inv := isReducing_iff_mem_invtSubmodule_adjoint.mp hM_red
  have h0_mem : eZ 0 ∈ M := by
    have he0 : ι (lp.single 2 (0 : ℕ) (1 : ℂ)) ∈ M := hM_range ⟨lp.single 2 (0 : ℕ) (1 : ℂ), rfl⟩
    have he0_eq : ι (lp.single 2 (0 : ℕ) (1 : ℂ)) = eZ 0 := by
      ext n
      by_cases hn : n = 0
      · subst hn; simp [ι, eZ]
      · by_cases hn0 : 0 ≤ n
        · lift n to ℕ using hn0
          have hn_nat : n ≠ 0 := by omega
          simp [ι, eZ, lp.single_apply, hn_nat]
        · rw [JacobiOperator.halfLineInclusion_apply_neg (not_le.mp hn0)]
          simp [eZ, lp.single_apply, hn]
    rwa [he0_eq] at he0
  have hpos_mem : ∀ k : ℕ, eZ (k : ℤ) ∈ M := fun k ↦ by
    induction k with
    | zero => exact h0_mem
    | succ k ih =>
      have hN_step : N (eZ (k : ℤ)) = eZ ((k + 1 : ℕ) : ℤ) := by
        ext n
        rw [hN_apply]
        simp only [eZ, lp.single_apply, Pi.single_apply]
        split_ifs <;> first | rfl | omega
      rw [← hN_step]
      exact hM_inv.1 ih
  have hneg_mem : ∀ k : ℕ, eZ (-(k : ℤ)) ∈ M := fun k ↦ by
    induction k with
    | zero => simpa using h0_mem
    | succ k ih =>
      have hadj_step : N.adjoint (eZ (-(k : ℤ))) = eZ (-((k + 1 : ℕ) : ℤ)) := by
        ext n
        rw [hN_adj_apply]
        simp only [eZ, lp.single_apply, Pi.single_apply]
        split_ifs <;> first | rfl | omega
      rw [← hadj_step]
      exact hM_inv.2 ih
  have hall_mem : ∀ n : ℤ, eZ n ∈ M := fun n ↦ by
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · exact hpos_mem k
    · exact hneg_mem k
  have horth_bot : Mᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    ext n
    have hinner : ⟪eZ n, y⟫_ℂ = 0 := hy _ (hall_mem n)
    rw [lp.inner_single_left] at hinner
    simpa using hinner
  rw [← M.orthogonal_orthogonal, horth_bot, Submodule.bot_orthogonal_eq_top]

private lemma spectrum_bilateralShift_symm :
    spectrum ℂ JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap =
      Metric.sphere (0 : ℂ) 1 := by
  let U := JacobiOperator.bilateralShift.symm
  let N : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2 :=
    U.toLinearIsometry.toContinuousLinearMap
  have hN_apply : ∀ (x : lp (fun _ : ℤ ↦ ℂ) 2) (n : ℤ), N x n = x (n - 1) := fun x n ↦ by
    change U x n = x (n - 1)
    exact JacobiOperator.bilateralShift_symm_apply x n
  have hN_adj : N.adjoint =
      JacobiOperator.bilateralShift.toLinearIsometry.toContinuousLinearMap := by
    dsimp only [N, U]
    rw [← JacobiOperator.adjoint_bilateralShift, adjoint_adjoint]
  have hN_norm : ‖N‖ ≤ 1 := by
    refine opNorm_le_bound N zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact (U.norm_map x).le
  have hN_adj_norm : ‖N.adjoint‖ ≤ 1 := by
    rw [hN_adj]
    refine opNorm_le_bound _ zero_le_one fun x ↦ ?_
    rw [one_mul]
    exact (JacobiOperator.bilateralShift.norm_map x).le
  have hN_mul_adj : N * N.adjoint = 1 := by
    ext x n
    rw [hN_adj]
    change U (JacobiOperator.bilateralShift x) n = x n
    simp [U]
  refine Set.Subset.antisymm ?_ ?_
  · intro z hz
    rw [Metric.mem_sphere, dist_zero_right]
    have hle1 : ‖z‖ ≤ 1 := (spectrum.norm_le_norm_of_mem hz).trans hN_norm
    refine le_antisymm hle1 ?_
    by_contra hlt
    push Not at hlt
    have hnorm_lt : ‖z • N.adjoint‖ < 1 := by
      rw [norm_smul]
      nlinarith [norm_nonneg z]
    let v : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)ˣ :=
      Units.oneSub (z • N.adjoint) hnorm_lt
    let Nunit : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)ˣ :=
      ⟨N, N.adjoint, hN_mul_adj, by
        ext x n
        rw [hN_adj]
        change JacobiOperator.bilateralShift (U x) n = x n
        simp [U]⟩
    have hprod : (Nunit * v : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) =
        N - z • 1 := by
      change N * (1 - z • N.adjoint) = N - z • 1
      rw [mul_sub, mul_one, mul_smul_comm, hN_mul_adj]
    have hu : IsUnit (z • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) - N) := by
      rw [← IsUnit.neg_iff, neg_sub, ← hprod]
      exact (Nunit * v).isUnit
    exact (spectrum.mem_iff.mp hz) (by simpa [Algebra.algebraMap_eq_smul_one] using hu)
  · intro ζ hζ
    rw [Metric.mem_sphere, dist_zero_right] at hζ
    by_contra hnot
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
    obtain ⟨R, hR⟩ := hnot
    have hζ_inv : ‖ζ⁻¹‖ = 1 := by simp [hζ]
    have hζ_ne : ζ ≠ 0 := fun h0 ↦ by simp [h0] at hζ
    have hw_mem : ∀ m : ℕ, Memℓp
        (fun n : ℤ ↦ if 0 ≤ n ∧ n ≤ (m : ℤ) then ζ⁻¹ ^ n.natAbs else 0) 2 := fun m ↦ by
      refine memℓp_gen ?_
      refine summable_of_ne_finset_zero (s := (Finset.range (m + 1)).image Int.ofNat) fun n hn ↦ ?_
      have hnot_mem : ¬ (0 ≤ n ∧ n ≤ (m : ℤ)) := fun ⟨h0, hm⟩ ↦ hn <|
        Finset.mem_image.mpr ⟨n.natAbs, Finset.mem_range.mpr (by omega),
          Int.ofNat_natAbs_of_nonneg h0⟩
      simp [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_mem]
    let w : ℕ → lp (fun _ : ℤ ↦ ℂ) 2 := fun m ↦
      ⟨fun n : ℤ ↦ if 0 ≤ n ∧ n ≤ (m : ℤ) then ζ⁻¹ ^ n.natAbs else 0, hw_mem m⟩
    have hw_norm_sq : ∀ m : ℕ, ‖w m‖ ^ 2 = (m : ℝ) + 1 := fun m ↦ by
      have hr := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) (w m)
      have hr' : ‖w m‖ ^ 2 = ∑' n : ℤ, ‖w m n‖ ^ 2 := by
        simpa [ENNReal.toReal_ofNat, Real.rpow_two] using hr
      rw [hr']
      let s : Finset ℤ := (Finset.range (m + 1)).image Int.ofNat
      have htsum : ∑' n : ℤ, ‖w m n‖ ^ 2 = ∑ n ∈ s, ‖w m n‖ ^ 2 := by
        refine tsum_eq_sum fun n hn ↦ ?_
        have hnot_mem : ¬ (0 ≤ n ∧ n ≤ (m : ℤ)) := fun ⟨h0, hm⟩ ↦ by
          apply hn
          refine Finset.mem_image.mpr ⟨n.natAbs, Finset.mem_range.mpr (by omega), ?_⟩
          exact Int.ofNat_natAbs_of_nonneg h0
        change ‖(if 0 ≤ n ∧ n ≤ (m : ℤ) then ζ⁻¹ ^ n.natAbs else 0)‖ ^ 2 = 0
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot_mem]
        simp
      rw [htsum]
      have hsum_eq : ∑ n ∈ s, ‖w m n‖ ^ 2 = ∑ _ ∈ s, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun n hn ↦ ?_
        obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hn
        have hk' : 0 ≤ (k : ℤ) ∧ (k : ℤ) ≤ (m : ℤ) := by
          rw [Finset.mem_range] at hk
          omega
        change ‖(if 0 ≤ (k : ℤ) ∧ (k : ℤ) ≤ (m : ℤ) then ζ⁻¹ ^ (k : ℤ).natAbs else 0)‖ ^ 2 = 1
        rw [ite_eq_left_iff.mpr fun h ↦ absurd hk' h, norm_pow, hζ_inv, one_pow, one_pow]
      rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_image_of_injective _ Int.ofNat_injective, Finset.card_range]
      push_cast
      rfl
    have hw_res : ∀ m : ℕ, (ζ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) - N)
        (w m) = lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) ζ -
          lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((m : ℤ) + 1) (ζ⁻¹ ^ m) := fun m ↦ by
      ext n
      change ζ * w m n - N (w m) n =
        lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) ζ n -
          lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((m : ℤ) + 1) (ζ⁻¹ ^ m) n
      rw [hN_apply]
      change ζ * (if 0 ≤ n ∧ n ≤ (m : ℤ) then ζ⁻¹ ^ n.natAbs else 0) -
          (if 0 ≤ n - 1 ∧ n - 1 ≤ (m : ℤ) then ζ⁻¹ ^ (n - 1).natAbs else 0) = _
      by_cases hn0 : n = 0
      · subst hn0
        have hne_top : (m : ℤ) + 1 ≠ 0 := by omega
        simp [lp.single_apply, hne_top.symm]
      · by_cases hn_mid : 0 < n ∧ n ≤ (m : ℤ)
        · have h1 : 0 ≤ n ∧ n ≤ (m : ℤ) := ⟨by omega, hn_mid.2⟩
          have h2 : 0 ≤ n - 1 ∧ n - 1 ≤ (m : ℤ) := ⟨by omega, by omega⟩
          have hnat : n.natAbs = (n - 1).natAbs + 1 := by omega
          have hne_top : n ≠ (m : ℤ) + 1 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
            ite_eq_left_iff.mpr fun h ↦ absurd h2 h,
            hnat, pow_succ', ← mul_assoc, mul_inv_cancel₀ hζ_ne, one_mul, sub_self]
          simp [lp.single_apply, hn0, hne_top]
        · by_cases hn_top : n = (m : ℤ) + 1
          · subst hn_top
            have h1 : ¬ (0 ≤ (m : ℤ) + 1 ∧ (m : ℤ) + 1 ≤ (m : ℤ)) := by omega
            have h2 : 0 ≤ ((m : ℤ) + 1) - 1 ∧ ((m : ℤ) + 1) - 1 ≤ (m : ℤ) := by omega
            have hnat : (((m : ℤ) + 1) - 1).natAbs = m := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_left_iff.mpr fun h ↦ absurd h2 h, hnat, mul_zero, zero_sub]
            simp [lp.single_apply, hn0]
          · have h1 : ¬ (0 ≤ n ∧ n ≤ (m : ℤ)) := by omega
            have h2 : ¬ (0 ≤ n - 1 ∧ n - 1 ≤ (m : ℤ)) := by omega
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h h1,
              ite_eq_right_iff.mpr fun h ↦ absurd h h2, mul_zero, sub_zero]
            simp [lp.single_apply, hn0, hn_top]
    have hnorm_res : ∀ m : ℕ, ‖(ζ • (1 : lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2) - N)
        (w m)‖ ≤ 2 := fun m ↦ by
      rw [hw_res m]
      calc ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) ζ -
              lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((m : ℤ) + 1) (ζ⁻¹ ^ m)‖
          ≤ ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 (0 : ℤ) ζ‖ +
              ‖lp.single (E := fun _ : ℤ ↦ ℂ) 2 ((m : ℤ) + 1) (ζ⁻¹ ^ m)‖ := norm_sub_le _ _
        _ = ‖ζ‖ + ‖ζ⁻¹ ^ m‖ := by simp [lp.norm_single]
        _ = 2 := by simp [hζ]; norm_num
    have hR_bound : ∀ m : ℕ, (m : ℝ) + 1 ≤ (2 * ‖(R⁻¹ : _).val‖) ^ 2 := fun m ↦ by
      have hinv : (R⁻¹ : (lp (fun _ : ℤ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℤ ↦ ℂ) 2)ˣ).val *
          (ζ • 1 - N) = 1 := by
        rw [← hR, ← Units.val_mul, inv_mul_cancel, Units.val_one]
      have hleft : w m = ((R⁻¹ : _).val) ((ζ • 1 - N) (w m)) := by
        rw [← comp_apply, ← mul_def, hinv, one_def, id_apply]
      have hle : ‖w m‖ ≤ 2 * ‖(R⁻¹ : _).val‖ := by
        calc ‖w m‖ = ‖((R⁻¹ : _).val) ((ζ • 1 - N) (w m))‖ := by rw [← hleft]
          _ ≤ ‖(R⁻¹ : _).val‖ * ‖(ζ • 1 - N) (w m)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ ‖(R⁻¹ : _).val‖ * 2 := by gcongr; exact hnorm_res m
          _ = 2 * ‖(R⁻¹ : _).val‖ := mul_comm _ _
      rw [← hw_norm_sq m]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    obtain ⟨m, hm⟩ := exists_nat_gt ((2 * ‖(R⁻¹ : _).val‖) ^ 2)
    linarith [hR_bound m]

private lemma spectrum_unilateralShift :
    spectrum ℂ unilateralShift = Metric.closedBall (0 : ℂ) 1 := by
  let S : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 := unilateralShift
  have hS_norm : ‖S‖ ≤ 1 := isMaximalPartialIsometry_unilateralShift.1.norm_le_one
  have hsub : spectrum ℂ S ⊆ Metric.closedBall (0 : ℂ) 1 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (spectrum.norm_le_norm_of_mem hz).trans hS_norm
  have hball : Metric.ball (0 : ℂ) 1 ⊆ spectrum ℂ S := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    let w : ℂ := star z
    have hw_lt : ‖w‖ < 1 := by simpa [w] using hz
    have hw_mem : Memℓp (fun n : ℕ ↦ w ^ n) 2 := by
      rw [memℓp_gen_iff (by norm_num)]
      have hsq_lt : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
      have hsum := summable_geometric_of_lt_one (sq_nonneg ‖w‖) hsq_lt
      refine hsum.congr fun n ↦ ?_
      simp [norm_pow, pow_right_comm]
    let v : lp (fun _ : ℕ ↦ ℂ) 2 := ⟨fun n : ℕ ↦ w ^ n, hw_mem⟩
    have hv_ne : v ≠ 0 := by
      intro h0
      have hv0 : v 0 = 0 := by rw [h0]; rfl
      simp [v] at hv0
    have hS_adj : S.adjoint v = w • v := by
      ext n
      have hinner : ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), S.adjoint v⟫_ℂ =
          ⟪lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ), w • v⟫_ℂ := by
        rw [adjoint_inner_right]
        have hS_single : S (lp.single (E := fun _ : ℕ ↦ ℂ) 2 n (1 : ℂ)) =
            lp.single (E := fun _ : ℕ ↦ ℂ) 2 (n + 1) (1 : ℂ) := by
          ext k
          rcases k with _ | k
          · simp [S, lp.single_apply]
          · simp only [S, unilateralShift_apply_succ, lp.single_apply, Pi.single_apply]
            split_ifs <;> first | rfl | omega
        rw [hS_single, lp.inner_single_left, lp.inner_single_left]
        simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        change ⟪(1 : ℂ), w ^ (n + 1)⟫_ℂ = ⟪(1 : ℂ), w * w ^ n⟫_ℂ
        rw [pow_succ']
      rw [lp.inner_single_left, lp.inner_single_left] at hinner
      simpa using hinner
    by_contra hnot
    rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one] at hnot
    have hadj_unit : IsUnit (w • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) -
        S.adjoint) := by
      have hs := hnot.star
      have hstar : star (z • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - S) =
          w • 1 - S.adjoint := by
        simp [w, star_eq_adjoint, star_smul]
      rwa [hstar] at hs
    have hzero : (w • (1 : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) - S.adjoint) v =
        0 := by
      simp [hS_adj]
    exact hv_ne ((isUnit_iff_bijective.mp hadj_unit).1 (hzero.trans (map_zero _).symm))
  refine Set.Subset.antisymm hsub ?_
  rw [← closure_ball (0 : ℂ) one_ne_zero]
  exact closure_minimal hball (spectrum.isClosed ℂ S)

/-- Concrete strict-inclusion witness: there exists a subnormal operator `S` (the unilateral shift
on `ℓ²(ℕ)`) with minimal normal extension `(ι, N)` (the bilateral shift on `ℓ²(ℤ)`) such that
`spectrum ℂ N = Metric.sphere 0 1 ⊂ Metric.closedBall 0 1 = spectrum ℂ S`. -/
theorem exists_isMinimalNormalExtension_spectrum_ssubset :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (K : Type) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K) (_ : CompleteSpace K)
      (S : H →L[ℂ] H) (ι : H →ₗᵢ[ℂ] K) (N : K →L[ℂ] K),
      S.IsMinimalNormalExtension ι N ∧
        spectrum ℂ N = Metric.sphere (0 : ℂ) 1 ∧
        spectrum ℂ S = Metric.closedBall (0 : ℂ) 1 ∧
        spectrum ℂ N ⊂ spectrum ℂ S := by
  refine ⟨lp (fun _ : ℕ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
    lp (fun _ : ℤ ↦ ℂ) 2, inferInstance, inferInstance, inferInstance,
    unilateralShift, JacobiOperator.halfLineInclusion,
    JacobiOperator.bilateralShift.symm.toLinearIsometry.toContinuousLinearMap,
    isMinimalNormalExtension_unilateralShift_bilateralShift,
    spectrum_bilateralShift_symm, spectrum_unilateralShift, ?_⟩
  rw [spectrum_bilateralShift_symm, spectrum_unilateralShift]
  refine ⟨Metric.sphere_subset_closedBall, fun hsub ↦ ?_⟩
  have h0 : (0 : ℂ) ∈ Metric.sphere (0 : ℂ) 1 := hsub (by simp)
  simp at h0

end Witnesses

end ContinuousLinearMap
