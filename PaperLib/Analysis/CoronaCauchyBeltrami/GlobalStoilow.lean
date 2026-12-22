module

public import PaperLib.Analysis.CoronaCauchyBeltrami.BeltramiPullback.Quasiconformal
public import PaperLib.Analysis.CoronaCauchyBeltrami.MeasurableRiemann

import PaperLib.Analysis.CoronaCauchyBeltrami.AhlforsBersStoilow
import PaperLib.Analysis.CoronaCauchyBeltrami.StoilowFactorize
import TauCeti.Analysis.Complex.Conformal.Inverse.Function

/-!
# Global Stoïlow Factorization Theorem for Planar Quasiregular Mappings

This module develops auxiliary lemmas on the canonical planar Beltrami coefficient
`Complex.beltramiCoeff`, the existence predicate `Complex.IsPlanarQuasiregular` for planar
quasiregular mappings, explicit holomorphic and affine Beltrami base cases under standard Lean
axioms, and the global Stoïlow decomposition theorem (`Complex.stoilow_decomposition`): every
globally `K`-quasiregular mapping `f : ℂ → ℂ` (`K ≥ 1`) factors globally as `f = g ∘ h` for a
global quasiconformal homeomorphism `h : ℂ ≃ₜ ℂ` and an entire function `g : ℂ → ℂ`.

## Main declarations

- `Complex.beltramiCoeff_of_differentiableAt`, `Complex.beltramiCoeff_affineBeltramiMap`:
  pointwise evaluations of `Complex.beltramiCoeff` for complex-differentiable and
  constant-dilatation maps.
- `Complex.IsPlanarQuasiregular`, `Complex.isPlanarQuasiregular_def`,
  `Complex.isPlanarQuasiregular_iff`, `Complex.IsKQuasiregularOn.isPlanarQuasiregular`,
  `Complex.isGlobalBeltramiCoeff_beltramiCoeff`: global planar quasiregularity predicate and global
  `beltramiEccentricity K`-Beltrami coefficient regularity of `Complex.beltramiCoeff f`.
- `Complex.exists_stoilow_decomposition_of_differentiable`,
  `Complex.isPlanarQuasiregular_of_differentiable`,
  `Complex.exists_stoilow_decomposition_affineBeltramiMap`,
  `Complex.isPlanarQuasiregular_affineBeltramiMap`: explicit base cases under standard Lean axioms
  for entire functions (`h = Homeomorph.refl ℂ`) and normalized affine Beltrami maps (`‖c‖ < 1`).
- `Complex.stoilow_decomposition`, `Complex.IsPlanarQuasiregular.exists_stoilow_decomposition`,
  `Complex.exists_normalized_stoilow_decomposition`,
  `Complex.isPlanarQuasiregular_iff_exists_comp_differentiable`: global Stoïlow decomposition
  `f = g ∘ h` with `IsQuasiconformalHomeomorph h` and `Differentiable ℂ g`, `(0, 1)`-normalized
  form, and equivalence with global planar quasiregularity.

## References

* Mark Broderius, Alastair Fletcher, *An analogue of Green's Functions for Quasiregular Maps*,
  arXiv:2408.11256 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open Set Metric Filter MeasureTheory
open scoped ComplexConjugate Topology

/-! ### 1. Pointwise Beltrami Coefficient and Global Planar Quasiregularity -/

section BeltramiCoeffAndQuasiregularity

/-- At any complex-differentiable point of `f`, `beltramiCoeff f z = 0`. -/
lemma beltramiCoeff_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    beltramiCoeff f z = 0 := by
  simp [beltramiCoeff_apply, planarWirtingerDerivBar_of_differentiableAt hf]

/-- For `‖c‖ < 1`, the normalized affine Beltrami map `affineBeltramiMap c` has constant Beltrami
coefficient `c` everywhere on `ℂ`. -/
lemma beltramiCoeff_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) (z : ℂ) :
    beltramiCoeff (affineBeltramiMap c) z = c := by
  have h1c : 1 + c ≠ 0 := fun h ↦ by
    have hc1 : ‖c‖ = 1 := by
      have : c = -1 := eq_neg_of_add_eq_zero_right h
      simp [this]
    linarith
  rw [beltramiCoeff_apply, planarWirtingerDerivBar_affineBeltramiMap,
    planarWirtingerDeriv_affineBeltramiMap]
  field_simp [h1c]

/-- A map `f : ℂ → ℂ` is *globally planar quasiregular* if there exists `K : ℝ` such that
`IsKQuasiregularOn K f Set.univ`. -/
@[expose] def IsPlanarQuasiregular (f : ℂ → ℂ) : Prop :=
  ∃ K : ℝ, IsKQuasiregularOn K f Set.univ

/-- Definitional unfolding of `Complex.IsPlanarQuasiregular`. -/
lemma isPlanarQuasiregular_def (f : ℂ → ℂ) :
    IsPlanarQuasiregular f = (∃ K : ℝ, IsKQuasiregularOn K f Set.univ) := rfl

/-- Characterization of `Complex.IsPlanarQuasiregular` in terms of `Complex.IsKQuasiregularOn`. -/
@[simp, grind =]
lemma isPlanarQuasiregular_iff {f : ℂ → ℂ} :
    IsPlanarQuasiregular f ↔ ∃ K : ℝ, IsKQuasiregularOn K f Set.univ := Iff.rfl

/-- Promote `IsKQuasiregularOn K f Set.univ` to `IsPlanarQuasiregular f`. -/
lemma IsKQuasiregularOn.isPlanarQuasiregular {K : ℝ} {f : ℂ → ℂ}
    (hf : IsKQuasiregularOn K f Set.univ) : IsPlanarQuasiregular f :=
  ⟨K, hf⟩

/-- Every globally `K`-quasiregular map `f : ℂ → ℂ` (`K ≥ 1`) has `beltramiCoeff f` as a global
`beltramiEccentricity K`-Beltrami coefficient on `ℂ`. -/
theorem isGlobalBeltramiCoeff_beltramiCoeff {K : ℝ} {f : ℂ → ℂ} (hK : 1 ≤ K)
    (hf : IsKQuasiregularOn K f Set.univ) :
    IsGlobalBeltramiCoeff (beltramiEccentricity K) (beltramiCoeff f) := by
  have hk : IsBeltramiCoeff (beltramiEccentricity K) := isBeltramiCoeff_beltramiEccentricity hK
  have hmeas : Measurable (beltramiCoeff f) := by
    rw [beltramiCoeff_def]
    exact (measurable_planarWirtingerDerivBar f).div (measurable_planarWirtingerDeriv f)
  have hecc : ∀ᵐ z : ℂ ∂volume,
      ‖planarWirtingerDerivBar f z‖ ≤ beltramiEccentricity K * ‖planarWirtingerDeriv f z‖ := by
    simpa only [Measure.restrict_univ] using hf.2.2.2.2.2.2
  refine ⟨hk, hmeas.aestronglyMeasurable, ?_⟩
  filter_upwards [hecc] with z hz
  rw [beltramiCoeff_apply]
  by_cases hp : planarWirtingerDeriv f z = 0
  · simpa [hp] using hk.nonneg
  · rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hp)]
    exact hz

end BeltramiCoeffAndQuasiregularity

/-! ### 2. Explicit Base Cases Under Standard Lean Axioms -/

section StandardAxiomsBaseCases

/-- Base case (under standard Lean axioms): every entire function `f : ℂ → ℂ` admits a global
Stoïlow decomposition `f = f ∘ id` with `h = Homeomorph.refl ℂ`. -/
theorem exists_stoilow_decomposition_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    ∃ (h : ℂ ≃ₜ ℂ) (g : ℂ → ℂ),
      IsQuasiconformalHomeomorph h ∧ Differentiable ℂ g ∧ ∀ z : ℂ, f z = g (h z) :=
  ⟨Homeomorph.refl ℂ, f, isQuasiconformalHomeomorph_refl, hf, fun _ ↦ rfl⟩

/-- Base case (under standard Lean axioms): every entire function `f : ℂ → ℂ` is globally planar
quasiregular. -/
theorem isPlanarQuasiregular_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    IsPlanarQuasiregular f :=
  ⟨1, isKQuasiregularOn_one_of_differentiableOn hf.differentiableOn isOpen_univ⟩

/-- Base case (under standard Lean axioms): for `‖c‖ < 1`, the normalized affine Beltrami map
`affineBeltramiMap c` admits the global Stoïlow decomposition
`affineBeltramiMap c = id ∘ affineBeltramiHomeomorph c hc`. -/
theorem exists_stoilow_decomposition_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) :
    ∃ (h : ℂ ≃ₜ ℂ) (g : ℂ → ℂ),
      IsQuasiconformalHomeomorph h ∧ Differentiable ℂ g ∧
        ∀ z : ℂ, affineBeltramiMap c z = g (h z) := by
  have hk : IsBeltramiCoeff ‖c‖ := ⟨norm_nonneg c, hc⟩
  have hsol := isNormalizedPlanarBeltramiSolution_affineBeltramiHomeomorph hk le_rfl
  have huniv := isPlanarBeltramiSolution_iff_univ.mp hsol.1
  refine ⟨affineBeltramiHomeomorph c hc, id, ⟨maximalDilatation ‖c‖, huniv.2.1⟩,
    differentiable_id, fun z ↦ ?_⟩
  simp [affineBeltramiHomeomorph_apply]

/-- Base case (under standard Lean axioms): for `‖c‖ < 1`, `affineBeltramiMap c` is globally
planar quasiregular. -/
theorem isPlanarQuasiregular_affineBeltramiMap {c : ℂ} (hc : ‖c‖ < 1) :
    IsPlanarQuasiregular (affineBeltramiMap c) :=
  ⟨maximalDilatation ‖c‖, (isQuasiconformalHomeomorphOn_affineBeltramiMap hc).isKQuasiregularOn⟩

end StandardAxiomsBaseCases

/-! ### 3. Global Stoïlow Decomposition Theorem -/

section GlobalStoilowDecomposition

private lemma isCompactBeltramiCoeff_indicator_closedBall_of_global {k : ℝ} {μ : ℂ → ℂ}
    (hμ : IsGlobalBeltramiCoeff k μ) (R : ℝ) :
    IsCompactBeltramiCoeff k ((Metric.closedBall (0 : ℂ) R).indicator μ) := by
  refine ⟨hμ.isBeltramiCoeff,
    hμ.aestronglyMeasurable.indicator isClosed_closedBall.measurableSet, ?_, ?_⟩
  · refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : ℂ) R) (isClosed_tsupport _) ?_
    refine closure_minimal (fun z hz ↦ ?_) isClosed_closedBall
    by_contra hnot
    exact hz (Set.indicator_of_notMem hnot _)
  · filter_upwards [hμ.ae_norm_le] with z hz
    by_cases hzB : z ∈ Metric.closedBall (0 : ℂ) R <;>
      simp [hzB, hz, hμ.isBeltramiCoeff.nonneg]

private theorem differentiableOn_comp_symm_ball_of_isKQuasiregularOn {k K R : ℝ}
    {ν G : ℂ → ℂ} {ρ : ℂ ≃ₜ ℂ} (hρ : IsCompactBeltramiSolution k ν ρ)
    (hG : IsKQuasiregularOn K G Set.univ)
    (hG_bel : ∀ᵐ z : ℂ ∂volume.restrict (Metric.ball (0 : ℂ) R),
      planarWirtingerDerivBar G z = ν z * planarWirtingerDeriv G z) :
    DifferentiableOn ℂ (fun u : ℂ ↦ G (ρ.symm u)) (ρ '' Metric.ball (0 : ℂ) R) := by
  obtain ⟨p, _, hp1, hp_top, _, hp_gt2, _, _, _, ρs, _, _, hρs_prop, hρ_unif, hρ_symm_unif,
    _, _, hbar_tend, hpart_tend⟩ := hρ.exists_smooth_approx
  let U : TopologicalSpace.Opens ℂ := ⟨Metric.ball (0 : ℂ) R, Metric.isOpen_ball⟩
  have hG_cont : ContinuousOn G (U : Set ℂ) := hG.2.1.mono (Set.subset_univ _)
  have hG_acl : IsACLOn (U : Set ℂ) G := hG.2.2.1.mono (Set.subset_univ _)
  have hG_loc : LocallyIntegrableOn (fun z : ℂ ↦ ‖fderiv ℝ G z‖ ^ 2) (U : Set ℂ) volume :=
    hG.2.2.2.1.mono_set (Set.subset_univ _)
  have hG_ae : ∀ᵐ z : ℂ ∂volume.restrict (U : Set ℂ), DifferentiableAt ℝ G z :=
    ae_mono (Measure.restrict_mono (Set.subset_univ _) le_rfl) hG.2.2.2.2.1
  have hG_weak : TauCeti.HasWeakFDerivOn volume U G (fderiv ℝ G) :=
    Complex.AhlforsBers.hasWeakFDerivOn_of_acl hG_cont hG_acl hG_loc hG_ae
  have hDG_l2 : TauCeti.MemLpLoc 2 (U : Set ℂ) (fderiv ℝ G) :=
    TauCeti.memLpLoc_iff.2 fun C _ hC_cpt ↦
      (memLp_two_iff_integrable_sq_norm
        (measurable_fderiv ℝ G).aestronglyMeasurable.restrict).2
        (hG.2.2.2.1.integrableOn_compact_subset (Set.subset_univ _) hC_cpt)
  have hG_belt_U : ∀ᵐ z : ℂ ∂volume.restrict (U : Set ℂ),
      wirtingerBarCLM (fderiv ℝ G z) = ν z * wirtingerCLM (fderiv ℝ G z) := by
    filter_upwards [hG_bel] with z hz
    rwa [wirtingerBarCLM_fderiv, wirtingerCLM_fderiv]
  have hρ_belt_U : ∀ᵐ z : ℂ ∂volume.restrict (U : Set ℂ),
      planarWirtingerDerivBar ρ z = ν z * planarWirtingerDeriv ρ z :=
    ae_restrict_of_ae hρ.ae_planarWirtingerDerivBar_eq
  exact stoilow_base_case (fun n ↦ (hρs_prop n).1) (fun n ↦ (hρs_prop n).2.1)
    (fun n ↦ (hρs_prop n).2.2.1) hρ_unif hρ_symm_unif hp_gt2.le hp_top
    (measurable_planarWirtingerDeriv ρ).aestronglyMeasurable
    (measurable_planarWirtingerDerivBar ρ).aestronglyMeasurable
    hpart_tend hbar_tend hG_cont hG_weak hDG_l2 hG_belt_U hρ_belt_U

private theorem differentiableOn_comp_symm_image_of_differentiableOn_comp_symm {f : ℂ → ℂ}
    {h ρ : ℂ ≃ₜ ℂ} {B : Set ℂ} (hB : IsOpen B)
    (hf_hol : DifferentiableOn ℂ (fun u : ℂ ↦ f (ρ.symm u)) (ρ '' B))
    (hh_hol : DifferentiableOn ℂ (fun u : ℂ ↦ h (ρ.symm u)) (ρ '' B)) :
    DifferentiableOn ℂ (fun w : ℂ ↦ f (h.symm w)) (h '' B) := by
  let U : Set ℂ := ρ '' B
  have hU : IsOpen U := ρ.isOpenMap B hB
  let ψ : ℂ → ℂ := fun u ↦ h (ρ.symm u)
  have hψ_inj : Set.InjOn ψ U := fun u₁ _ u₂ _ heq ↦ ρ.symm.injective (h.injective heq)
  have hψ_img : ψ '' U = h '' B := by
    ext w
    refine ⟨?_, ?_⟩
    · rintro ⟨u, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨z, hz, by simp [ψ]⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨ρ z, ⟨z, hz, rfl⟩, by simp [ψ]⟩
  have hinv_hol : DifferentiableOn ℂ (Function.invFunOn ψ U) (h '' B) := by
    have hinv := @_root_.DifferentiableOn.invFunOn ψ U hh_hol hU hψ_inj
    rwa [hψ_img] at hinv
  have hinv_congr : DifferentiableOn ℂ (fun w : ℂ ↦ ρ (h.symm w)) (h '' B) := by
    refine hinv_hol.congr fun w hw ↦ ?_
    rcases hw with ⟨z, hz, rfl⟩
    have hρz : ρ z ∈ U := ⟨z, hz, rfl⟩
    have hψρz : ψ (ρ z) = h z := by simp [ψ]
    rw [h.symm_apply_apply, ← hψρz]
    exact (hψ_inj.leftInvOn_invFunOn hρz).symm
  have hmaps : Set.MapsTo (fun w : ℂ ↦ ρ (h.symm w)) (h '' B) U := by
    rintro w ⟨z, hz, rfl⟩
    exact ⟨z, hz, by simp⟩
  exact (hf_hol.comp hinv_congr hmaps).congr fun w _ ↦ by simp

/-- **Global Stoïlow Decomposition Theorem** (`(0, 1)`-normalized form): for every `K ≥ 1` and
globally `K`-quasiregular mapping `f : ℂ → ℂ` (`IsKQuasiregularOn K f Set.univ`), there exist a
global quasiconformal homeomorphism `h : ℂ ≃ₜ ℂ` fixing `0` and `1` and an entire function
`g : ℂ → ℂ` such that `f z = g (h z)` for all `z ∈ ℂ`. -/
theorem exists_normalized_stoilow_decomposition {K : ℝ} {f : ℂ → ℂ} (hK : 1 ≤ K)
    (hf : IsKQuasiregularOn K f Set.univ) :
    ∃ (h : ℂ ≃ₜ ℂ) (g : ℂ → ℂ),
      IsQuasiconformalHomeomorph h ∧ h 0 = 0 ∧ h 1 = 1 ∧
        Differentiable ℂ g ∧ ∀ z : ℂ, f z = g (h z) := by
  let μ : ℂ → ℂ := beltramiCoeff f
  let k : ℝ := beltramiEccentricity K
  have hμ : IsGlobalBeltramiCoeff k μ := isGlobalBeltramiCoeff_beltramiCoeff hK hf
  obtain ⟨h, hh_norm, _⟩ := existsUnique_isNormalizedPlanarBeltramiSolution hμ
  have hh_norm_parts := isNormalizedPlanarBeltramiSolution_iff_map_zero_one.mp hh_norm
  have hh_univ := isPlanarBeltramiSolution_iff_univ.mp hh_norm_parts.1
  have hh_qc : IsQuasiconformalHomeomorph h := ⟨maximalDilatation k, hh_univ.2.1⟩
  have hh_qr : IsKQuasiregularOn (maximalDilatation k) h Set.univ := hh_univ.2.1.isKQuasiregularOn
  let g : ℂ → ℂ := fun w ↦ f (h.symm w)
  have hg_diff : Differentiable ℂ g := by
    intro w
    let z₀ : ℂ := h.symm w
    obtain ⟨n, hn⟩ := exists_nat_gt ‖z₀‖
    let R : ℝ := (n : ℝ) + 1
    let B : Set ℂ := Metric.ball (0 : ℂ) R
    have hz₀_B : z₀ ∈ B := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp [R]
      linarith
    let μ_n : ℂ → ℂ := (Metric.closedBall (0 : ℂ) R).indicator μ
    obtain ⟨ρ_n, hρ_n, _⟩ :=
      ahlforsBers_compactBeltrami (isCompactBeltramiCoeff_indicator_closedBall_of_global hμ R)
    have hμ_eq_B : ∀ z ∈ B, μ_n z = μ z := fun z hz ↦
      Set.indicator_of_mem (Metric.ball_subset_closedBall hz) μ
    have hecc_f : ∀ᵐ z : ℂ ∂volume,
        ‖planarWirtingerDerivBar f z‖ ≤ k * ‖planarWirtingerDeriv f z‖ := by
      simpa only [Measure.restrict_univ] using hf.2.2.2.2.2.2
    have hf_bel_B : ∀ᵐ z : ℂ ∂volume.restrict B,
        planarWirtingerDerivBar f z = μ_n z * planarWirtingerDeriv f z := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [hecc_f] with z hz hzB
      rw [hμ_eq_B z hzB]
      dsimp only [μ]
      rw [beltramiCoeff_apply]
      by_cases hp : planarWirtingerDeriv f z = 0
      · rw [hp, norm_zero, mul_zero] at hz
        have hb0 : planarWirtingerDerivBar f z = 0 :=
          norm_le_zero_iff.mp hz
        simp [hb0, hp]
      · exact (div_mul_cancel₀ _ hp).symm
    have hh_bel_B : ∀ᵐ z : ℂ ∂volume.restrict B,
        planarWirtingerDerivBar h z = μ_n z * planarWirtingerDeriv h z := by
      rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
      filter_upwards [hh_univ.2.2] with z hz hzB
      rw [hμ_eq_B z hzB, hz]
    have hf_hol : DifferentiableOn ℂ (fun u : ℂ ↦ f (ρ_n.symm u)) (ρ_n '' B) :=
      differentiableOn_comp_symm_ball_of_isKQuasiregularOn hρ_n hf hf_bel_B
    have hh_hol : DifferentiableOn ℂ (fun u : ℂ ↦ h (ρ_n.symm u)) (ρ_n '' B) :=
      differentiableOn_comp_symm_ball_of_isKQuasiregularOn hρ_n hh_qr hh_bel_B
    have hg_hol : DifferentiableOn ℂ g (h '' B) :=
      differentiableOn_comp_symm_image_of_differentiableOn_comp_symm
        Metric.isOpen_ball hf_hol hh_hol
    have hw_mem : w ∈ h '' B := ⟨z₀, hz₀_B, h.apply_symm_apply w⟩
    exact hg_hol.differentiableAt ((h.isOpenMap B Metric.isOpen_ball).mem_nhds hw_mem)
  exact ⟨h, g, hh_qc, hh_norm_parts.2.1, hh_norm_parts.2.2, hg_diff, fun z ↦ by simp [g]⟩

/-- **Global Stoïlow Decomposition Theorem**: for every `K ≥ 1` and globally `K`-quasiregular
mapping `f : ℂ → ℂ` (`IsKQuasiregularOn K f Set.univ`), there exist a global quasiconformal
homeomorphism `h : ℂ ≃ₜ ℂ` and an entire function `g : ℂ → ℂ` such that `f z = g (h z)` for all
`z ∈ ℂ`. -/
theorem stoilow_decomposition {K : ℝ} {f : ℂ → ℂ} (hK : 1 ≤ K)
    (hf : IsKQuasiregularOn K f Set.univ) :
    ∃ (h : ℂ ≃ₜ ℂ) (g : ℂ → ℂ),
      IsQuasiconformalHomeomorph h ∧ Differentiable ℂ g ∧ ∀ z : ℂ, f z = g (h z) := by
  obtain ⟨h, g, hh, _, _, hg, hfg⟩ := exists_normalized_stoilow_decomposition hK hf
  exact ⟨h, g, hh, hg, hfg⟩

/-- Global Stoïlow decomposition for any map `f : ℂ → ℂ` satisfying `IsPlanarQuasiregular f`. -/
theorem IsPlanarQuasiregular.exists_stoilow_decomposition {f : ℂ → ℂ}
    (hf : IsPlanarQuasiregular f) :
    ∃ (h : ℂ ≃ₜ ℂ) (g : ℂ → ℂ),
      IsQuasiconformalHomeomorph h ∧ Differentiable ℂ g ∧ ∀ z : ℂ, f z = g (h z) := by
  obtain ⟨K, hKf⟩ := hf
  exact stoilow_decomposition hKf.1 hKf

/-- Characterization of globally planar quasiregular mappings as global compositions `g ∘ h` of
an entire function `g : ℂ → ℂ` and a global quasiconformal homeomorphism `h : ℂ ≃ₜ ℂ`. -/
theorem isPlanarQuasiregular_iff_exists_comp_differentiable {f : ℂ → ℂ} :
    IsPlanarQuasiregular f ↔
      ∃ (h : ℂ ≃ₜ ℂ) (g : ℂ → ℂ),
        IsQuasiconformalHomeomorph h ∧ Differentiable ℂ g ∧ ∀ z : ℂ, f z = g (h z) := by
  refine ⟨IsPlanarQuasiregular.exists_stoilow_decomposition, ?_⟩
  rintro ⟨h, g, ⟨K, hh⟩, hg, hfg⟩
  have hf_eq : f = g ∘ h := funext hfg
  rw [hf_eq]
  have hg_cd : ContDiff ℝ 1 g := (hg.contDiff (n := 1)).restrict_scalars ℝ
  refine ⟨K, hh.one_le, hg.continuous.comp h.continuous |>.continuousOn, ?_, ?_, ?_, ?_, ?_⟩
  · exact isACLOn_comp_left_contDiffOn hh.isACLOn h.continuous.continuousOn
      (Set.mapsTo_univ _ _) hg_cd.contDiffOn isOpen_univ
  · intro z₀ _
    have hdg_cont : Continuous (fun w ↦ ‖fderiv ℝ g w‖) :=
      continuous_norm.comp (hg_cd.continuous_fderiv one_ne_zero)
    obtain ⟨V, hV_nhds, hV_int⟩ := hh.locallyIntegrableOn z₀ (Set.mem_univ z₀)
    have hV' : V ∈ 𝓝 z₀ := by rwa [nhdsWithin_univ] at hV_nhds
    have hW₁ : (fun z ↦ ‖fderiv ℝ g (h z)‖) ⁻¹' Metric.ball ‖fderiv ℝ g (h z₀)‖ 1 ∈ 𝓝 z₀ :=
      (hdg_cont.comp h.continuous).continuousAt.preimage_mem_nhds
        (Metric.ball_mem_nhds _ one_pos)
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV' hW₁)
    refine ⟨Metric.ball z₀ r, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hr), ?_⟩
    let M : ℝ := ‖fderiv ℝ g (h z₀)‖ + 1
    refine Integrable.mono
      ((hV_int.mono_set (fun z hz ↦ (hball hz).1)).const_mul (M ^ 2))
      (((measurable_fderiv ℝ (g ∘ h)).norm.pow_const 2).aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' Metric.isOpen_ball.measurableSet]
    have hdf_ae : ∀ᵐ z : ℂ ∂volume, DifferentiableAt ℝ (h : ℂ → ℂ) z := by
      simpa only [Measure.restrict_univ] using hh.ae_differentiableAt
    filter_upwards [hdf_ae] with z hdz hzW
    have hm_le : ‖fderiv ℝ g (h z)‖ ≤ M := by
      have hdist : dist ‖fderiv ℝ g (h z)‖ ‖fderiv ℝ g (h z₀)‖ < 1 := (hball hzW).2
      rw [Real.dist_eq] at hdist
      linarith [abs_lt.mp hdist]
    have hnorm_le : ‖fderiv ℝ (g ∘ h) z‖ ≤ M * ‖fderiv ℝ (h : ℂ → ℂ) z‖ := by
      rw [fderiv_comp z ((hg (h z)).restrictScalars ℝ) hdz]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right hm_le (norm_nonneg _))
    rw [Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)), ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  · filter_upwards [hh.ae_differentiableAt] with z hdz
    exact ((hg (h z)).restrictScalars ℝ).comp z hdz
  · filter_upwards [hh.ae_differentiableAt, hh.ae_complexJacobian_pos] with z hdz hJ
    rw [complexJacobian_apply, planarWirtingerDeriv_comp_of_differentiableAt_left (hg (h z)) hdz,
      planarWirtingerDerivBar_comp_of_differentiableAt_left (hg (h z)) hdz,
      norm_mul, norm_mul, mul_pow, mul_pow, ← mul_sub]
    exact mul_nonneg (sq_nonneg _) hJ.le
  · filter_upwards [hh.ae_differentiableAt, hh.ae_norm_planarWirtingerDerivBar_le] with z hdz hle
    rw [planarWirtingerDeriv_comp_of_differentiableAt_left (hg (h z)) hdz,
      planarWirtingerDerivBar_comp_of_differentiableAt_left (hg (h z)) hdz,
      norm_mul, norm_mul]
    exact (mul_le_mul_of_nonneg_left hle (norm_nonneg _)).trans_eq (by ring)

end GlobalStoilowDecomposition

end Complex
