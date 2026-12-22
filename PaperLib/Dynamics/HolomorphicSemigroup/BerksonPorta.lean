module

public import PaperLib.Dynamics.HolomorphicSemigroup.Generator

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Calculus.Deriv.InjOn
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.FixedPoint
import TauCeti.Analysis.Normed.Module.Ball.Retraction
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# General Berkson–Porta Characterization of Infinitesimal Generators on the Unit Disc

This module establishes the full unrestricted Berkson–Porta characterization on
`Metric.ball (0 : ℂ) 1` for arbitrary holomorphic functions `f` and arbitrary Denjoy–Wolff points
`τ ∈ Metric.closedBall (0 : ℂ) 1` (both interior `‖τ‖ < 1` and boundary `‖τ‖ = 1`, including
degenerate purely imaginary Carathéodory factors and the identically zero generator), together
with Wolff's horocycle lemma and an explicit counterexample showing that uniqueness of `τ` fails
at `f ≡ 0`.

## Main declarations

- `Complex.isInfinitesimalGenerator_zero`, `Complex.hasBerksonPortaRepr_zero`,
  `Complex.not_unique_tau_hasBerksonPortaRepr_zero`: zero-generator witness and refutation of
  unqualified Denjoy–Wolff uniqueness at `f ≡ 0`.
- `Complex.exists_mem_sphere_re_cayley_le_of_no_fixedPt`: Wolff's lemma for fixed-point-free
  holomorphic self-maps of `Metric.ball (0 : ℂ) 1`.
- `Complex.IsInfinitesimalGenerator.exists_hasBerksonPortaRepr`,
  `Complex.HasBerksonPortaRepr.isInfinitesimalGenerator`,
  `Complex.isInfinitesimalGenerator_iff_exists_hasBerksonPortaRepr`: full bidirectional
  Berkson–Porta characterization of infinitesimal generators on `Metric.ball (0 : ℂ) 1`.

## References

* Fiana Jacobzon, *On one filtration of holomorphic functions*, arXiv:2512.21405 (2025) (source
  licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace Complex

/-! ### Zero-generator witnesses and shared calculus helpers -/

section ZeroAndHelpers

/-- The identically zero function is an infinitesimal generator on `Metric.ball (0 : ℂ) 1`,
generating the constant identity semigroup. -/
theorem isInfinitesimalGenerator_zero : IsInfinitesimalGenerator (fun _ : ℂ ↦ (0 : ℂ)) :=
  isInfinitesimalGenerator_iff.mpr ⟨fun _ z ↦ z, isInfinitesimalGeneratorOf_iff.mpr
    ⟨isHolomorphicSemigroup_iff.mpr ⟨fun _ _ ↦ ⟨differentiableOn_id, mapsTo_id _⟩, fun _ _ ↦ rfl,
      fun _ _ _ _ _ _ ↦ rfl, TendstoUniformlyOn.tendstoLocallyUniformlyOn
        (Metric.tendstoUniformlyOn_iff.mpr fun _ hε ↦ Eventually.of_forall fun _ _ _ ↦ by simpa)⟩,
      differentiableOn_const 0, fun _ _ ↦ by simp,
      fun z _ t _ ↦ by simpa using hasDerivWithinAt_const t (Ici (0 : ℝ)) z⟩⟩

/-- The identically zero function admits a Berkson–Porta representation with Carathéodory factor
`0` at every point `τ ∈ Metric.closedBall (0 : ℂ) 1`. -/
theorem hasBerksonPortaRepr_zero {τ : ℂ} (hτ : τ ∈ Metric.closedBall (0 : ℂ) 1) :
    HasBerksonPortaRepr (fun _ : ℂ ↦ (0 : ℂ)) τ (fun _ : ℂ ↦ (0 : ℂ)) :=
  hasBerksonPortaRepr_iff.mpr ⟨hτ, isCaratheodoryOnDisc_iff.mpr
    ⟨differentiableOn_const 0, fun _ _ ↦ by simp⟩, fun _ _ ↦ by simp⟩

/-- Counterexample refuting unqualified uniqueness of the Denjoy–Wolff point: the identically zero
infinitesimal generator admits Berkson–Porta representations at both `τ = 0` and `τ = 1`. -/
theorem not_unique_tau_hasBerksonPortaRepr_zero :
    IsInfinitesimalGenerator (fun _ : ℂ ↦ (0 : ℂ)) ∧
      HasBerksonPortaRepr (fun _ : ℂ ↦ (0 : ℂ)) 0 (fun _ : ℂ ↦ (0 : ℂ)) ∧
      HasBerksonPortaRepr (fun _ : ℂ ↦ (0 : ℂ)) 1 (fun _ : ℂ ↦ (0 : ℂ)) ∧
      (0 : ℂ) ≠ 1 :=
  ⟨isInfinitesimalGenerator_zero, hasBerksonPortaRepr_zero (mem_closedBall_self zero_le_one),
    hasBerksonPortaRepr_zero (by simp), zero_ne_one⟩

private lemma exists_lipschitzOnWith_closedBall_of_differentiableOn {v : ℂ → ℂ}
    (hv : DifferentiableOn ℂ v (Metric.ball 0 1)) {r : ℝ} (hr : r < 1) :
    ∃ K : ℝ≥0, LipschitzOnWith K v (Metric.closedBall 0 r) := by
  have hsub := closedBall_subset_ball (x := (0 : ℂ)) hr
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    ((hv.deriv isOpen_ball).continuousOn.mono hsub)
  refine ⟨⟨max K 0, le_max_right K 0⟩,
    (convex_closedBall (0 : ℂ) r).lipschitzOnWith_of_nnNorm_deriv_le
      (fun w hw ↦ hv.differentiableAt (isOpen_ball.mem_nhds (hsub hw))) fun w hw ↦
        by exact_mod_cast (hK w hw).trans (le_max_left K 0)⟩

private lemma tendsto_generator_of_hasDerivWithinAt_zero {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {z : ℂ}
    (h0 : φ 0 z = z) (hd : HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f z) (Set.Ici 0) 0) :
    Tendsto (fun t : ℝ ↦ (t : ℂ)⁻¹ * (z - φ t z)) (𝓝[>] 0) (𝓝 (f z)) := by
  have hsl := ((hasDerivWithinAt_iff_tendsto_slope.mp hd).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩)).neg
  simp only [neg_neg] at hsl
  refine hsl.congr' (eventually_nhdsWithin_of_forall fun _ _ ↦ by
    simp only [slope_def_module, sub_zero, h0, Complex.real_smul, ofReal_inv]; ring)

private lemma isInfinitesimalGeneratorOf_congr_left {f g : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (h : IsInfinitesimalGeneratorOf g φ) (heq : Set.EqOn g f (Metric.ball 0 1)) :
    IsInfinitesimalGeneratorOf f φ :=
  isInfinitesimalGeneratorOf_iff.mpr ⟨h.isHolomorphicSemigroup, h.differentiableOn.congr heq.symm,
    fun z hz ↦ by rw [← heq hz]; exact h.tendsto_generator hz,
    fun z hz t ht ↦ by
      rw [← heq (h.isHolomorphicSemigroup.mem_ball ht hz)]; exact h.hasDerivWithinAt hz ht⟩

private lemma isInfinitesimalGenerator_of_linearizer_ode {f v L : ℂ → ℂ} {A : ℝ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hv_eq : ∀ w ∈ ball (0 : ℂ) 1, v w = -f w)
    (hL_diff : DifferentiableOn ℂ L (ball 0 1)) (hL_inj : InjOn L (ball 0 1))
    (hA_diff : ∀ t : ℝ, 0 ≤ t → DifferentiableOn ℂ (fun z ↦ A t (L z)) (ball 0 1))
    (hA_zero : ∀ u, A 0 u = u) (hA_add : ∀ t s : ℝ, 0 ≤ t → 0 ≤ s → ∀ u, A (t + s) u = A t (A s u))
    (hode : ∀ r₀ : ℝ, 0 ≤ r₀ → r₀ < 1 → ∀ T : ℝ, 0 ≤ T →
      ∃ R : ℝ, ∃ hR0 : 0 ≤ R, R < 1 ∧ ∃ (K : ℝ≥0)
        (hv_lip : LipschitzOnWith K v (closedBall 0 R)),
        ∀ z : ℂ, ‖z‖ ≤ r₀ →
          let γ := ODE.globalSolution (v ∘ TauCeti.radialRetraction R)
            (hv_lip.comp_radialRetraction hR0) z
          ∀ t ∈ Icc 0 T, γ t ∈ ball 0 1 ∧ HasDerivAt γ (v (γ t)) t ∧ L (γ t) = A t (L z)) :
    IsInfinitesimalGenerator f := by
  have himg : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ ball (0 : ℂ) 1, A t (L z) ∈ L '' ball 0 1 := fun t ht z hz ↦ by
    obtain ⟨_, _, _, _, _, hspec⟩ := hode ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.mp hz) t ht
    obtain ⟨hmem, _, hlin⟩ := hspec z le_rfl t ⟨ht, le_rfl⟩; exact ⟨_, hmem, hlin⟩
  let φ : ℝ → ℂ → ℂ := fun t z ↦ Function.invFunOn L (ball 0 1) (A t (L z))
  have hφ_mem : ∀ t ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, φ t z ∈ ball (0 : ℂ) 1 :=
    fun t ht z hz ↦ Function.invFunOn_mem (himg t ht z hz)
  have hφ_L : ∀ t ≥ 0, ∀ z ∈ ball (0 : ℂ) 1, L (φ t z) = A t (L z) :=
    fun t ht z hz ↦ Function.invFunOn_eq (himg t ht z hz)
  have hφ_0 : ∀ z ∈ ball (0 : ℂ) 1, φ 0 z = z := fun z hz ↦ by
    simpa [φ, hA_zero] using hL_inj.leftInvOn_invFunOn hz
  have hsemi : IsHolomorphicSemigroup φ := by
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦ ⟨(hL_diff.invFunOn isOpen_ball hL_inj).comp
        (hA_diff t ht) fun _ hz ↦ himg t ht _ hz, fun z hz ↦ hφ_mem t ht z hz⟩,
      hφ_0, fun t ht s hs z hz ↦ hL_inj (hφ_mem (t + s) (add_nonneg ht hs) z hz)
        (hφ_mem t ht _ (hφ_mem s hs z hz)) (by
          simp only [Function.comp_apply]
          rw [hφ_L (t + s) (add_nonneg ht hs) z hz, hφ_L t ht _ (hφ_mem s hs z hz),
            hφ_L s hs z hz, hA_add t s ht hs]), ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro S hSsub hSc
    by_cases hSne : S.Nonempty
    · obtain ⟨w₀, hw₀S, hw₀max⟩ := hSc.exists_isMaxOn hSne continuous_norm.continuousOn
      obtain ⟨R, hR0, hR1, K, hv_lip, hspec⟩ :=
        hode ‖w₀‖ (norm_nonneg w₀) (mem_ball_zero_iff.mp (hSsub hw₀S)) 1 zero_le_one
      obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
        ((hf.neg.congr fun w hw ↦ hv_eq w hw).continuousOn.mono (closedBall_subset_ball hR1))
      let M' : ℝ := max M 1
      have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
      rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (lt_min zero_lt_one (div_pos hε hM'_pos)))]
        with t ht hlt z hzS
      let γ := ODE.globalSolution (v ∘ TauCeti.radialRetraction R)
        (hv_lip.comp_radialRetraction hR0) z
      have ht1 : t ≤ 1 := (hlt.trans_le (min_le_left _ _)).le
      have heq_ode : φ t z = γ t :=
        hL_inj (hφ_mem t ht z (hSsub hzS)) (hspec z (hw₀max hzS) t ⟨ht, ht1⟩).1
          (by rw [hφ_L t ht z (hSsub hzS), (hspec z (hw₀max hzS) t ⟨ht, ht1⟩).2.2])
      rw [dist_comm, dist_eq_norm, id_eq, heq_ode]; dsimp only [γ]
      rw [ODE.globalSolution_eq_integral, add_sub_cancel_left]
      have hint := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := t)
        (f := fun s ↦ (v ∘ TauCeti.radialRetraction R) (γ s)) (C := M') fun _ _ ↦
          (hM _ (TauCeti.radialRetraction_mem_closedBall hR0 _)).trans (le_max_left M 1)
      rw [sub_zero, abs_of_nonneg ht] at hint
      exact hint.trans_lt
        ((mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) hM'_pos).trans_eq
          (mul_div_cancel₀ ε hM'_pos.ne'))
    · rw [not_nonempty_iff_eq_empty.mp hSne]; exact tendstoUniformlyOn_empty
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f (φ t z)) (Ici 0) t := fun z hz t ht ↦ by
    obtain ⟨R, hR0, _, K, hv_lip, hspec⟩ :=
      hode ‖z‖ (norm_nonneg z) (mem_ball_zero_iff.mp hz) (t + 1) (by linarith)
    let γ := ODE.globalSolution (v ∘ TauCeti.radialRetraction R)
      (hv_lip.comp_radialRetraction hR0) z
    have hcongr : ∀ s ∈ Icc (0 : ℝ) (t + 1), φ s z = γ s := fun s hs ↦
      hL_inj (hφ_mem s hs.1 z hz) (hspec z le_rfl s hs).1
        (by rw [hφ_L s hs.1 z hz, (hspec z le_rfl s hs).2.2])
    have hev : (fun s : ℝ ↦ φ s z) =ᶠ[𝓝[Ici 0] t] γ := by
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Iio_mem_nhds (by linarith : t < t + 1))] with s hs0 hs1
      exact hcongr s ⟨hs0, hs1.le⟩
    refine ((hspec z le_rfl t ⟨ht, by linarith⟩).2.1.hasDerivWithinAt.congr_of_eventuallyEq hev
      (hcongr t ⟨ht, by linarith⟩)).congr_deriv ?_
    change v (γ t) = -f (φ t z); rw [← hcongr t ⟨ht, by linarith⟩, hv_eq _ (hφ_mem t ht z hz)]
  exact isInfinitesimalGenerator_iff.mpr ⟨φ, isInfinitesimalGeneratorOf_iff.mpr
    ⟨hsemi, hf, fun z hz ↦ tendsto_generator_of_hasDerivWithinAt_zero (hφ_0 z hz)
      (by simpa [hφ_0 z hz] using hderiv z hz 0 le_rfl), hderiv⟩⟩

end ZeroAndHelpers

/-! ### Möbius conjugation and circle rotation of holomorphic semigroups -/

section ConjugationAndRotation

private lemma moebius_one_add_conj_mul {τ z : ℂ} (hτ : ‖τ‖ < 1) (hz : z ∈ ball (0 : ℂ) 1) :
    1 + starRingEnd ℂ τ * ((z - τ) / (1 - starRingEnd ℂ τ * z)) =
      (1 - starRingEnd ℂ τ * τ) / (1 - starRingEnd ℂ τ * z) := by
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (mem_ball_zero_iff.mpr hτ)
  field_simp [hden]; ring

private lemma isInfinitesimalGeneratorOf_moebius_conj {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {τ : ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hφ : IsInfinitesimalGeneratorOf f φ)
    (hτ : ‖τ‖ < 1) :
    let M : ℂ → ℂ := fun z ↦ (z - τ) / (1 - starRingEnd ℂ τ * z)
    let Minv : ℂ → ℂ := fun w ↦ (w - (-τ)) / (1 - starRingEnd ℂ (-τ) * w)
    let ψ : ℝ → ℂ → ℂ := fun t w ↦ M (φ t (Minv w))
    let g : ℂ → ℂ := fun w ↦
      ((1 + starRingEnd ℂ τ * w) ^ 2 / (1 - starRingEnd ℂ τ * τ)) * f (Minv w)
    IsInfinitesimalGeneratorOf g ψ := by
  intro M Minv ψ g
  have hτ' : ‖-τ‖ < 1 := by simpa using hτ
  have hM_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hτ
  have hMinv_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hτ'
  have hM_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hτ
  have hMinv_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hτ'
  have hMinv_M : ∀ z ∈ ball (0 : ℂ) 1, Minv (M z) = z :=
    TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ
  have hM_Minv : ∀ w ∈ ball (0 : ℂ) 1, M (Minv w) = w := fun w hw ↦ by
    simpa [M, Minv, neg_neg] using TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ' hw
  have h1τ_ne := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball (mem_ball_zero_iff.mpr hτ)
    (mem_ball_zero_iff.mpr hτ)
  have hψ_semi : IsHolomorphicSemigroup ψ := by
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦
      ⟨hM_diff.comp ((hφ.isHolomorphicSemigroup.differentiableOn ht).comp hMinv_diff hMinv_maps)
        ((hφ.isHolomorphicSemigroup.mapsTo ht).comp hMinv_maps),
      fun w hw ↦ hM_maps (hφ.isHolomorphicSemigroup.mem_ball ht (hMinv_maps hw))⟩,
      fun w hw ↦ by
        dsimp only [ψ]
        rw [hφ.isHolomorphicSemigroup.zero_apply (hMinv_maps hw), hM_Minv w hw]; rfl,
      fun t ht s hs w hw ↦ by
        dsimp only [ψ, Function.comp_apply]
        rw [hMinv_M _ (hφ.isHolomorphicSemigroup.mem_ball hs (hMinv_maps hw)),
          hφ.isHolomorphicSemigroup.add_apply ht hs (hMinv_maps hw)], ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro S hSsub hSc
    by_cases hSne : S.Nonempty
    · have hK_cpt := hSc.image_of_continuousOn (hMinv_diff.continuousOn.mono hSsub)
      have hK_sub : Minv '' S ⊆ ball 0 1 := fun _ ⟨w, hw, heq⟩ ↦ heq ▸ hMinv_maps (hSsub hw)
      obtain ⟨u₀, hu₀K, hu₀max⟩ :=
        hK_cpt.exists_isMaxOn (hSne.image Minv) continuous_norm.continuousOn
      have hu₀_lt : ‖u₀‖ < 1 := mem_ball_zero_iff.mp (hK_sub hu₀K)
      let R : ℝ := (1 + ‖u₀‖) / 2
      obtain ⟨L, hL⟩ := exists_lipschitzOnWith_closedBall_of_differentiableOn hM_diff (r := R)
        (by dsimp only [R]; linarith)
      have hφ_unif := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
        hφ.isHolomorphicSemigroup.tendstoLocallyUniformlyOn (Minv '' S) hK_sub hK_cpt
      rw [Metric.tendstoUniformlyOn_iff] at hφ_unif ⊢; intro ε hε
      let δ : ℝ := min (R - ‖u₀‖) (ε / ((L : ℝ) + 1))
      filter_upwards [hφ_unif δ (lt_min (by dsimp only [R]; linarith) (div_pos hε (by positivity)))]
        with t ht w hw
      have hdist := ht (Minv w) ⟨w, hw, rfl⟩
      have hle_u₀ : ‖Minv w‖ ≤ ‖u₀‖ := hu₀max ⟨w, hw, rfl⟩
      have hu_cb : Minv w ∈ closedBall (0 : ℂ) R :=
        mem_closedBall_zero_iff.mpr (by dsimp only [R]; linarith)
      have hφu_cb : φ t (Minv w) ∈ closedBall (0 : ℂ) R := by
        rw [mem_closedBall_zero_iff]
        have hsub : ‖φ t (Minv w) - Minv w‖ < δ := by
          rw [id_eq, dist_comm, dist_eq_norm] at hdist; exact hdist
        linarith [norm_le_norm_add_norm_sub' (φ t (Minv w)) (Minv w), min_le_left (R - ‖u₀‖)
          (ε / ((L : ℝ) + 1))]
      rw [show dist (id w) (ψ t w) = dist (M (φ t (Minv w))) (M (Minv w)) by
        rw [id_eq, dist_comm]; exact congrArg (dist (M (φ t (Minv w)))) (hM_Minv w (hSsub hw)).symm]
      have hlt2 : dist (φ t (Minv w)) (Minv w) < ε / ((L : ℝ) + 1) :=
        (dist_comm (Minv w) _ ▸ hdist).trans_le (min_le_right _ _)
      calc dist (M (φ t (Minv w))) (M (Minv w))
          ≤ (L : ℝ) * dist (φ t (Minv w)) (Minv w) := hL.dist_le_mul _ hφu_cb _ hu_cb
        _ ≤ ((L : ℝ) + 1) * dist (φ t (Minv w)) (Minv w) := by
            nlinarith [dist_nonneg (x := φ t (Minv w)) (y := Minv w)]
        _ < ε := (mul_lt_mul_of_pos_left hlt2 (by positivity)).trans_eq
            (mul_div_cancel₀ ε (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp hSne]; exact tendstoUniformlyOn_empty
  have hderiv : ∀ w ∈ ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ ψ s w) (-g (ψ t w)) (Set.Ici 0) t := fun w hw t ht ↦ by
    let zt : ℂ := φ t (Minv w)
    have hzt : zt ∈ ball (0 : ℂ) 1 := hφ.isHolomorphicSemigroup.mem_ball ht (hMinv_maps hw)
    have hden_zt := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hzt (mem_ball_zero_iff.mpr hτ)
    refine ((TauCeti.hasDerivAt_unitDiscMoebiusFormula τ zt hden_zt).comp_hasDerivWithinAt t
      (hφ.hasDerivWithinAt (hMinv_maps hw) ht)).congr_deriv ?_
    change (1 - starRingEnd ℂ τ * τ) / (1 - starRingEnd ℂ τ * zt) ^ 2 * -f zt = -g (M zt)
    dsimp only [g]
    rw [hMinv_M zt hzt, show M zt = (zt - τ) / (1 - starRingEnd ℂ τ * zt) from rfl,
      moebius_one_add_conj_mul hτ hzt]
    field_simp [h1τ_ne, hden_zt]
  exact isInfinitesimalGeneratorOf_iff.mpr ⟨hψ_semi,
    (((((differentiableOn_const (1 : ℂ)).add ((differentiableOn_const _).mul
      differentiableOn_id)).pow 2).div_const _).mul (hf.comp hMinv_diff hMinv_maps)),
    fun w hw ↦ tendsto_generator_of_hasDerivWithinAt_zero (hψ_semi.zero_apply hw)
      (by simpa [hψ_semi.zero_apply hw] using hderiv w hw 0 le_rfl), hderiv⟩

private lemma isInfinitesimalGeneratorOf_rotate {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ} {τ : ℂ}
    (hτ : ‖τ‖ = 1) (hφ : IsInfinitesimalGeneratorOf f φ) :
    IsInfinitesimalGeneratorOf (fun z ↦ τ * f (starRingEnd ℂ τ * z))
      (fun t z ↦ τ * φ t (starRingEnd ℂ τ * z)) := by
  have hτ_mul : starRingEnd ℂ τ * τ = 1 := by rw [conj_mul', hτ]; norm_num
  have hτ_mul' : τ * starRingEnd ℂ τ = 1 := by rw [mul_conj', hτ]; norm_num
  have hmaps_s : MapsTo (fun z : ℂ ↦ starRingEnd ℂ τ * z) (ball 0 1) (ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff, norm_mul, RCLike.norm_conj, hτ, one_mul]; exact mem_ball_zero_iff.mp hz
  have hsemi : IsHolomorphicSemigroup (fun t z ↦ τ * φ t (starRingEnd ℂ τ * z)) := by
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t ht ↦
      ⟨((hφ.isHolomorphicSemigroup.differentiableOn ht).comp
        (differentiableOn_id.const_mul _) hmaps_s).const_mul τ, fun z hz ↦ by
        rw [mem_ball_zero_iff, norm_mul, hτ, one_mul]
        exact mem_ball_zero_iff.mp (hφ.isHolomorphicSemigroup.mem_ball ht (hmaps_s hz))⟩,
      fun z hz ↦ by
        dsimp only
        rw [hφ.isHolomorphicSemigroup.zero_apply (hmaps_s hz), ← mul_assoc, hτ_mul', one_mul]; rfl,
      fun t ht s hs z hz ↦ by
        simp only [Function.comp_apply]
        rw [← mul_assoc, hτ_mul, one_mul, hφ.isHolomorphicSemigroup.add_apply ht hs (hmaps_s hz)],
      ?_⟩
    rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]; intro S hSsub hSc
    have hφu := (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp
      hφ.isHolomorphicSemigroup.tendstoLocallyUniformlyOn ((fun z : ℂ ↦ starRingEnd ℂ τ * z) '' S)
      (fun _ ⟨z, hz, heq⟩ ↦ heq ▸ hmaps_s (hSsub hz))
      (hSc.image (continuous_const.mul continuous_id))
    rw [Metric.tendstoUniformlyOn_iff] at hφu ⊢; intro ε hε
    filter_upwards [hφu ε hε] with t ht z hz
    have h := ht (starRingEnd ℂ τ * z) ⟨z, hz, rfl⟩
    rw [dist_eq_norm, id_eq] at h ⊢
    rwa [show z - τ * φ t (starRingEnd ℂ τ * z) =
      τ * (starRingEnd ℂ τ * z - φ t (starRingEnd ℂ τ * z)) by linear_combination z * hτ_mul'.symm,
      norm_mul, hτ, one_mul]
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ τ * φ s (starRingEnd ℂ τ * z))
        (-(τ * f (starRingEnd ℂ τ * (τ * φ t (starRingEnd ℂ τ * z))))) (Ici 0) t :=
    fun z hz t ht ↦ by
      rw [← mul_assoc, hτ_mul, one_mul]
      simpa [mul_neg] using (hφ.hasDerivWithinAt (hmaps_s hz) ht).const_mul τ
  exact isInfinitesimalGeneratorOf_iff.mpr ⟨hsemi,
    (hφ.differentiableOn.comp (differentiableOn_id.const_mul _) hmaps_s).const_mul τ,
    fun z hz ↦ by
      have hd0 := hderiv z hz 0 le_rfl; rw [hsemi.zero_apply hz] at hd0
      exact tendsto_generator_of_hasDerivWithinAt_zero (f := fun z ↦ τ * f (starRingEnd ℂ τ * z))
        (φ := fun t z ↦ τ * φ t (starRingEnd ℂ τ * z)) (z := z) (hsemi.zero_apply hz) hd0, hderiv⟩

end ConjugationAndRotation

/-! ### Wolff's horocycle lemma on the unit disc -/

section WolffLemma

private lemma artanh_mul_le_mul_artanh {R x : ℝ} (hR0 : 0 ≤ R) (hR1 : R ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x < 1) : Real.artanh (R * x) ≤ R * Real.artanh x := by
  let g : ℝ → ℝ := fun t ↦ R * Real.artanh t - Real.artanh (R * t)
  have hg_d : ∀ t ∈ Icc (0 : ℝ) x,
      HasDerivAt g (R * (1 - t ^ 2)⁻¹ - (1 - (R * t) ^ 2)⁻¹ * R) t := fun t ht ↦
    ((Real.hasDerivAt_artanh ⟨by linarith [ht.1], ht.2.trans_lt hx1⟩).const_mul R).sub
      ((Real.hasDerivAt_artanh ⟨by nlinarith [ht.1],
        (mul_le_of_le_one_left ht.1 hR1).trans_lt (ht.2.trans_lt hx1)⟩).comp t
        (by simpa using (hasDerivAt_id t).const_mul R))
  have h0x := monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
    (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ by
      have ht_i := interior_subset ht; rw [(hg_d t ht_i).deriv]
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht_i.1, ht_i.2.trans_lt hx1]
      have hle : 1 - t ^ 2 ≤ 1 - (R * t) ^ 2 := by
        rw [mul_pow]; linarith [mul_le_of_le_one_left (sq_nonneg t) (by nlinarith : R ^ 2 ≤ 1)]
      nlinarith [inv_anti₀ hden hle]) ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  simp only [g, mul_zero, Real.artanh_zero, sub_self] at h0x; linarith

private lemma exists_fixedPt_mul_of_lt_one {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (ball 0 1))
    (hmaps : MapsTo g (ball 0 1) (ball 0 1)) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∃ a ∈ ball (0 : ℂ) 1, (r : ℂ) * g a = a := by
  let Tr : ℂ → ℂ := fun z ↦ (r : ℂ) * g z
  have hTr_norm : ∀ z ∈ ball (0 : ℂ) 1, ‖Tr z‖ < r := fun z hz ↦ by
    dsimp only [Tr]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    nlinarith [mem_ball_zero_iff.mp (hmaps hz)]
  have hTr_maps : MapsTo Tr (ball 0 1) (ball 0 1) := fun _ hz ↦
    mem_ball_zero_iff.mpr ((hTr_norm _ hz).trans hr1)
  let R : ℝ := (r + r) / (1 + r * r)
  have hR_pos : 0 < R := by positivity
  have hR_lt : R < 1 := by dsimp only [R]; rw [div_lt_one (by positivity)]; nlinarith
  have hp_le : ∀ z ∈ ball (0 : ℂ) 1, ∀ a ∈ ball (0 : ℂ) 1,
      TauCeti.pseudoHyperbolicExpr (Tr z) (Tr a) ≤ R * TauCeti.pseudoHyperbolicExpr z a := by
    intro z hz a ha
    have ha_n : ‖a‖ < 1 := mem_ball_zero_iff.mp ha; have hz_n : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hTr_diff : DifferentiableOn ℂ Tr (ball 0 1) := hg.const_mul (r : ℂ)
    obtain ⟨hH_diff, _, hH_zero⟩ :=
      TauCeti.differentiableOn_and_mapsTo_ball_and_apply_zero_schwarzPickConjugate
        hTr_diff hTr_maps ha_n
    let H := TauCeti.schwarzPickConjugate Tr a
    have hS_maps : MapsTo (fun ξ ↦ ((R : ℂ)⁻¹) * H ξ) (ball 0 1) (closedBall 0 1) := fun ξ hξ ↦ by
      rw [mem_closedBall_zero_iff, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, inv_mul_le_iff₀ hR_pos, mul_one]
      let u := (ξ - (-a)) / (1 - starRingEnd ℂ (-a) * ξ)
      have hu : u ∈ ball (0 : ℂ) 1 :=
        TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one (by simpa using ha_n) hξ
      have hH_eq : ‖H ξ‖ = TauCeti.pseudoHyperbolicExpr (Tr u) (Tr a) := by
        rw [TauCeti.pseudoHyperbolicExpr_def,
          show H ξ = TauCeti.schwarzPickConjugate Tr a ξ from rfl, TauCeti.schwarzPickConjugate_def]
        rfl
      rw [hH_eq]
      have htri := TauCeti.hyperbolicDist_triangle (hTr_maps hu) (hTr_maps ha)
        (mem_ball_self one_pos)
      rw [TauCeti.hyperbolicDist_comm (0 : ℂ) (Tr a), TauCeti.hyperbolicDist_zero_right,
        TauCeti.hyperbolicDist_zero_right, TauCeti.hyperbolicDist_def] at htri
      have hr_ioo : r ∈ Ioo (-1 : ℝ) 1 := ⟨by linarith, hr1⟩
      have hsum : Real.artanh ‖Tr u‖ + Real.artanh ‖Tr a‖ ≤ Real.artanh R := by
        rw [← Real.artanh_add hr_ioo hr_ioo]
        exact add_le_add (Real.artanh_le_artanh (by linarith [norm_nonneg (Tr u)]) hr1
            (hTr_norm u hu).le)
          (Real.artanh_le_artanh (by linarith [norm_nonneg (Tr a)]) hr1 (hTr_norm a ha).le)
      exact (Real.artanh_le_artanh_iff
        ⟨by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (Tr u) (Tr a)],
          TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball (hTr_maps hu) (hTr_maps ha)⟩
        ⟨by linarith, hR_lt⟩).mp (htri.trans hsum)
    have hsch := Complex.norm_le_norm_of_mapsTo_ball (hH_diff.const_mul _) hS_maps
      (by simp [hH_zero]) (mem_ball_zero_iff.mp
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one ha_n hz))
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      inv_mul_le_iff₀ hR_pos] at hsch
    have hHξ := TauCeti.schwarzPickConjugate_apply_unitDiscMoebiusFormula (f := Tr) ha_n hz_n
    rw [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_def]
    simpa only [H, hHξ] using hsch
  let F : TauCeti.PoincareDisc → TauCeti.PoincareDisc := fun p ↦
    UnitDisc.toPoincare (UnitDisc.mk (Tr (TauCeti.PoincareDisc.toUnitDisc p : ℂ))
      (mem_ball_zero_iff.mp (hTr_maps (TauCeti.PoincareDisc.coe_mem_ball p))))
  have hcon : ContractingWith ⟨R, hR_pos.le⟩ F := ⟨hR_lt, LipschitzWith.of_dist_le_mul fun p q ↦ by
    simp only [TauCeti.PoincareDisc.dist_eq, TauCeti.hyperbolicDist_def]
    let zp : ℂ := (TauCeti.PoincareDisc.toUnitDisc p : ℂ)
    let zq : ℂ := (TauCeti.PoincareDisc.toUnitDisc q : ℂ)
    have hlt1 := TauCeti.pseudoHyperbolicExpr_lt_one_of_mem_ball
      (TauCeti.PoincareDisc.coe_mem_ball p) (TauCeti.PoincareDisc.coe_mem_ball q)
    exact (Real.artanh_le_artanh (by linarith [TauCeti.pseudoHyperbolicExpr_nonneg (Tr zp) (Tr zq)])
      ((mul_le_of_le_one_left (TauCeti.pseudoHyperbolicExpr_nonneg zp zq) hR_lt.le).trans_lt hlt1)
      (hp_le zp (TauCeti.PoincareDisc.coe_mem_ball p) zq
        (TauCeti.PoincareDisc.coe_mem_ball q))).trans
      (artanh_mul_le_mul_artanh hR_pos.le hR_lt.le
        (TauCeti.pseudoHyperbolicExpr_nonneg zp zq) hlt1)⟩
  obtain ⟨p, hfix, _, _⟩ := hcon.exists_fixedPoint (UnitDisc.toPoincare 0) (edist_ne_top _ _)
  exact ⟨(TauCeti.PoincareDisc.toUnitDisc p : ℂ), TauCeti.PoincareDisc.coe_mem_ball p,
    congrArg (fun x : TauCeti.PoincareDisc ↦ (TauCeti.PoincareDisc.toUnitDisc x : ℂ)) hfix⟩

private lemma re_cayley_mul_conj_eq {u z : ℂ} (hu : ‖u‖ = 1) :
    ((1 + z * starRingEnd ℂ u) / (1 - z * starRingEnd ℂ u)).re =
      (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ u * z‖ ^ 2 := by
  rw [div_re, normSq_eq_norm_sq, show z * starRingEnd ℂ u = starRingEnd ℂ u * z from mul_comm _ _,
    ← add_div]
  have hsq : (starRingEnd ℂ u * z).re ^ 2 + (starRingEnd ℂ u * z).im ^ 2 = ‖z‖ ^ 2 := by
    have h := Complex.normSq_apply (starRingEnd ℂ u * z)
    rw [Complex.normSq_eq_norm_sq, norm_mul, RCLike.norm_conj, hu, one_mul] at h; nlinarith
  congr 1; simp only [add_re, add_im, sub_re, sub_im, one_re, one_im]; linarith

/-- **Wolff's horocycle lemma.** Every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` with no
fixed point in `Metric.ball (0 : ℂ) 1` admits a boundary point `τ ∈ Metric.sphere (0 : ℂ) 1` whose
horocycles are forward-invariant under `g`, expressed in Cayley form as
`Re((1 + z * conj τ) / (1 - z * conj τ)) ≤ Re((1 + g z * conj τ) / (1 - g z * conj τ))`. -/
theorem exists_mem_sphere_re_cayley_le_of_no_fixedPt {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1))
    (hnofix : ∀ z ∈ Metric.ball (0 : ℂ) 1, g z ≠ z) :
    ∃ τ ∈ Metric.sphere (0 : ℂ) 1, ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ((1 + z * starRingEnd ℂ τ) / (1 - z * starRingEnd ℂ τ)).re ≤
        ((1 + g z * starRingEnd ℂ τ) / (1 - g z * starRingEnd ℂ τ)).re := by
  let r : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1) / ((n : ℝ) + 2)
  have hr_pos : ∀ n, 0 < r n := fun _ ↦ by dsimp only [r]; positivity
  have hr_lt : ∀ n, r n < 1 := fun _ ↦ by dsimp only [r]; rw [div_lt_one (by positivity)]; linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    rw [show r = fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2) from funext fun _ ↦ by
      dsimp only [r]; field_simp; ring]
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  choose a ha_ball ha_fix using fun n ↦ exists_fixedPt_mul_of_lt_one hg hmaps (hr_pos n) (hr_lt n)
  obtain ⟨τ, hτ_cb, k, hk_mono, hτ_lim⟩ :=
    (isCompact_closedBall (0 : ℂ) 1).tendsto_subseq fun n ↦ ball_subset_closedBall (ha_ball n)
  have hτ_norm : ‖τ‖ = 1 := by
    rcases (mem_closedBall_zero_iff.mp hτ_cb).lt_or_eq with hlt | heq
    · have hτ_ball : τ ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr hlt
      have hlimL : Tendsto (fun m ↦ ((r (k m) : ℝ) : ℂ) * g (a (k m))) atTop (𝓝 (1 * g τ)) :=
        ((Complex.continuous_ofReal.tendsto 1).comp (hr_lim.comp hk_mono.tendsto_atTop)).mul
          (((hg.differentiableAt (isOpen_ball.mem_nhds hτ_ball)).continuousAt).tendsto.comp hτ_lim)
      rw [one_mul] at hlimL
      exact False.elim (hnofix τ hτ_ball
        (tendsto_nhds_unique hlimL (hτ_lim.congr fun m ↦ (ha_fix (k m)).symm)))
    · exact heq
  refine ⟨τ, mem_sphere_zero_iff_norm.mpr hτ_norm, fun z hz ↦ ?_⟩
  rw [re_cayley_mul_conj_eq hτ_norm, re_cayley_mul_conj_eq hτ_norm]
  have hineq : ∀ n, (1 - ‖z‖ ^ 2) / ‖1 - starRingEnd ℂ (a n) * z‖ ^ 2 ≤
      (1 - ‖(r n : ℂ) * g z‖ ^ 2) / ‖1 - starRingEnd ℂ (a n) * ((r n : ℂ) * g z)‖ ^ 2 := fun n ↦ by
    have hTr_maps : MapsTo (fun w ↦ (r n : ℂ) * g w) (ball 0 1) (ball 0 1) := fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr_pos n).le]
      nlinarith [hr_lt n, mem_ball_zero_iff.mp (hmaps hw), norm_nonneg (g w)]
    have hsp := TauCeti.pseudoHyperbolicExpr_map_le (hg.const_mul (r n : ℂ)) hTr_maps hz (ha_ball n)
    rw [ha_fix n] at hsp
    have hdefect : ∀ u ∈ ball (0 : ℂ) 1,
        1 - TauCeti.pseudoHyperbolicExpr u (a n) ^ 2 =
          (1 - ‖u‖ ^ 2) * (1 - ‖a n‖ ^ 2) / ‖1 - starRingEnd ℂ (a n) * u‖ ^ 2 := fun u hu ↦ by
      have hden_ne := pow_ne_zero 2 (TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.mp hu).le (mem_ball_zero_iff.mp (ha_ball n))).ne'
      rw [TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, div_pow, one_sub_div hden_ne,
        TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub]
    have hdef_le : (1 - ‖z‖ ^ 2) * (1 - ‖a n‖ ^ 2) / ‖1 - starRingEnd ℂ (a n) * z‖ ^ 2 ≤
        (1 - ‖(r n : ℂ) * g z‖ ^ 2) * (1 - ‖a n‖ ^ 2) /
          ‖1 - starRingEnd ℂ (a n) * ((r n : ℂ) * g z)‖ ^ 2 := by
      rw [← hdefect z hz, ← hdefect _ (hTr_maps hz)]
      nlinarith [TauCeti.pseudoHyperbolicExpr_nonneg ((r n : ℂ) * g z) (a n),
        TauCeti.pseudoHyperbolicExpr_nonneg z (a n)]
    rw [mul_div_right_comm, mul_div_right_comm] at hdef_le
    exact le_of_mul_le_mul_right hdef_le
      (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp (ha_ball n)))
  have hden : ∀ u ∈ ball (0 : ℂ) 1, ‖1 - starRingEnd ℂ τ * u‖ ^ 2 ≠ 0 := fun u hu ↦
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul, RCLike.norm_conj, hτ_norm, one_mul]; exact mem_ball_zero_iff.mp hu)).ne_zero)
  have hconj_lim := Complex.continuous_conj.continuousAt.tendsto.comp hτ_lim
  have hrg_lim : Tendsto (fun m ↦ ((r (k m) : ℝ) : ℂ) * g z) atTop (𝓝 (g z)) := by
    simpa using ((Complex.continuous_ofReal.tendsto 1).comp
      (hr_lim.comp hk_mono.tendsto_atTop)).mul_const (g z)
  exact le_of_tendsto_of_tendsto
    (tendsto_const_nhds.div (((tendsto_const_nhds.sub (hconj_lim.mul_const z)).norm).pow 2)
      (hden z hz))
    ((tendsto_const_nhds.sub ((hrg_lim.norm).pow 2)).div
      (((tendsto_const_nhds.sub (hconj_lim.mul hrg_lim)).norm).pow 2) (hden _ (hmaps hz)))
    (Eventually.of_forall fun m ↦ hineq (k m))

end WolffLemma

/-! ### Forward direction: infinitesimal generators admit Berkson–Porta representations -/

section ForwardDirection

private lemma re_conj_mul_nonneg_of_map_zero {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hφ : IsInfinitesimalGeneratorOf f φ) (hf0 : f 0 = 0) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) : 0 ≤ (starRingEnd ℂ z * f z).re := by
  have hnorm_le : ∀ t ≥ 0, ‖φ t z‖ ≤ ‖z‖ := fun t ht ↦
    IsSchwarzMap.norm_le_norm (isSchwarzMap_iff.mpr
      ⟨hφ.isHolomorphicSemigroup.differentiableOn ht, hφ.isHolomorphicSemigroup.mapsTo ht,
        hφ.apply_eq_of_map_eq_zero (mem_ball_self one_pos) hf0 ht⟩) hz
  have hnsq := (show HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-f z) (Ici 0) 0 by
    simpa [hφ.isHolomorphicSemigroup.zero_apply hz] using hφ.hasDerivWithinAt hz le_rfl).norm_sq
  rw [hφ.isHolomorphicSemigroup.zero_apply hz, Complex.inner, mul_comm (-f z)] at hnsq
  have hd_nonpos : 2 * (starRingEnd ℂ z * -f z).re ≤ 0 :=
    le_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope.mp hnsq).mono_left
      (nhdsWithin_mono (0 : ℝ) (s := Ioi 0) (t := Ici 0 \ {0}) fun _ ht ↦ ⟨ht.le, ht.ne'⟩))
      (by
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [slope_def_field, sub_zero, hφ.isHolomorphicSemigroup.zero_apply hz]
        exact div_nonpos_of_nonpos_of_nonneg
          (by nlinarith [hnorm_le t ht.le, norm_nonneg (φ t z), norm_nonneg z]) ht.le)
  rw [mul_neg, neg_re] at hd_nonpos; linarith

private lemma exists_hasBerksonPortaRepr_of_zero_mem_ball {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hφ : IsInfinitesimalGeneratorOf f φ)
    {τ : ℂ} (hτ_ball : τ ∈ Metric.ball (0 : ℂ) 1) (hfτ : f τ = 0) :
    ∃ q : ℂ → ℂ, HasBerksonPortaRepr f τ q := by
  have hτ : ‖τ‖ < 1 := mem_ball_zero_iff.mp hτ_ball
  let M : ℂ → ℂ := fun z ↦ (z - τ) / (1 - starRingEnd ℂ τ * z)
  let Minv : ℂ → ℂ := fun w ↦ (w - (-τ)) / (1 - starRingEnd ℂ (-τ) * w)
  let g : ℂ → ℂ := fun w ↦
    ((1 + starRingEnd ℂ τ * w) ^ 2 / (1 - starRingEnd ℂ τ * τ)) * f (Minv w)
  have hψ : IsInfinitesimalGeneratorOf g (fun t w ↦ M (φ t (Minv w))) :=
    isInfinitesimalGeneratorOf_moebius_conj hf hφ hτ
  have hg0 : g 0 = 0 := by simp [g, Minv, hfτ]
  have hdslope_diff : DifferentiableOn ℂ (dslope g 0) (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr hψ.differentiableOn
  have hdslope_re : ∀ u ∈ ball (0 : ℂ) 1, 0 ≤ (dslope g 0 u).re := by
    have hnz : ∀ u ∈ ball (0 : ℂ) 1, u ≠ 0 → 0 ≤ (dslope g 0 u).re := fun u hu hne ↦ by
      have hdiv : dslope g 0 u = (starRingEnd ℂ u * g u) / ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [dslope_of_ne _ hne, slope_def_field, hg0, sub_zero, sub_zero,
          show ((‖u‖ ^ 2 : ℝ) : ℂ) = starRingEnd ℂ u * u by rw [conj_mul']; push_cast; rfl,
          mul_div_mul_left _ _ (by simpa using hne)]
      rw [hdiv, div_ofReal_re]
      exact div_nonneg (re_conj_mul_nonneg_of_map_zero hψ hg0 hu) (sq_nonneg ‖u‖)
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0
      have hc := Complex.continuous_re.continuousAt.comp
        (hdslope_diff.differentiableAt (isOpen_ball.mem_nhds hu)).continuousAt
      refine ge_of_tendsto (hc.tendsto.mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ)))) ?_
      filter_upwards [nhdsWithin_le_nhds (isOpen_ball.mem_nhds hu), self_mem_nhdsWithin] with w hw
        (hne : w ≠ 0)
      exact hnz w hw hne
    · exact hnz u hu hu0
  have h1τ_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hτ
  have h1τ_eq : 1 - starRingEnd ℂ τ * τ = ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) := by
    rw [conj_mul']; push_cast; rfl
  let q : ℂ → ℂ := fun z ↦ (((1 - ‖τ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) * dslope g 0 (M z)
  have hM_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hτ
  refine ⟨q, hasBerksonPortaRepr_iff.mpr ⟨ball_subset_closedBall hτ_ball,
    isCaratheodoryOnDisc_iff.mpr ⟨(hdslope_diff.comp
      (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hτ) hM_maps).const_mul _,
      fun z hz ↦ by
        dsimp only [q]; rw [re_ofReal_mul]
        exact mul_nonneg (inv_nonneg.mpr h1τ_pos.le) (hdslope_re _ (hM_maps hz))⟩, fun z hz ↦ ?_⟩⟩
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz hτ_ball
  have h1ne : ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1τ_pos.ne'
  have hg_eq : g (M z) = M z * dslope g 0 (M z) := by
    have h := sub_smul_dslope g 0 (M z)
    rw [sub_zero, smul_eq_mul, hg0, sub_zero] at h; exact h.symm
  have hcomb : ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) / (1 - starRingEnd ℂ τ * z) ^ 2 * f z =
      (z - τ) / (1 - starRingEnd ℂ τ * z) * dslope g 0 (M z) := by
    have hMinv_M : Minv (M z) = z := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ hz
    rw [← hg_eq]; dsimp only [g]
    rw [hMinv_M, show M z = (z - τ) / (1 - starRingEnd ℂ τ * z) from rfl,
      moebius_one_add_conj_mul hτ hz, h1τ_eq]
    field_simp [h1ne, hden]
  dsimp only [q]; rw [show (((1 - ‖τ‖ ^ 2 : ℝ)⁻¹ : ℝ) : ℂ) = (((1 - ‖τ‖ ^ 2 : ℝ) : ℂ))⁻¹ by
    push_cast; rfl]
  field_simp [h1ne, hden] at hcomb ⊢; linear_combination hcomb

private lemma exists_hasBerksonPortaRepr_of_ne_zero_on_ball {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hφ : IsInfinitesimalGeneratorOf f φ)
    (hnz : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0) :
    ∃ τ q, HasBerksonPortaRepr f τ q := by
  have hne0 : {t : ℝ | φ t 0 ≠ 0} ∈ 𝓝[>] (0 : ℝ) := by
    filter_upwards [(hφ.tendsto_generator (mem_ball_self one_pos)).eventually_ne
      (hnz 0 (mem_ball_self one_pos))] with _ ht h0; exact ht (by simp [h0])
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.mem_nhdsWithin_iff.mp hne0
  have hnofix : ∀ t ∈ Ioo (0 : ℝ) δ, ∀ a ∈ ball (0 : ℂ) 1, φ t a ≠ a := fun t ht a ha hfix ↦ by
    have hnea : ∀ᶠ s : ℝ in 𝓝[>] 0, φ s a ≠ a := by
      filter_upwards [(hφ.tendsto_generator ha).eventually_ne (hnz a ha)] with _ hs h0
      exact hs (by simp [h0])
    have hpos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, (0 : ℝ) < s := self_mem_nhdsWithin
    obtain ⟨s, hs_pos, hsa_ne⟩ := (hpos_ev.and hnea).exists
    have hfix_b : Function.IsFixedPt (φ t) (φ s a) := by
      change φ t (φ s a) = φ s a
      rw [← hφ.isHolomorphicSemigroup.add_apply ht.1.le hs_pos.le ha, add_comm,
        hφ.isHolomorphicSemigroup.add_apply hs_pos.le ht.1.le ha, hfix]
    have hid := TauCeti.eqOn_id_of_isFixedPt_of_isFixedPt
      (hφ.isHolomorphicSemigroup.differentiableOn ht.1.le)
      (hφ.isHolomorphicSemigroup.mapsTo ht.1.le) ha
      (hφ.isHolomorphicSemigroup.mem_ball hs_pos.le ha) hsa_ne.symm hfix hfix_b
    exact hδ_sub ⟨by simpa [mem_ball, Real.dist_eq, abs_of_pos ht.1] using ht.2, ht.1⟩
      (hid (mem_ball_self one_pos))
  let tn : ℕ → ℝ := fun n ↦ δ / ((n : ℝ) + 2)
  have htn_mem : ∀ n, tn n ∈ Ioo (0 : ℝ) δ := fun _ ↦
    ⟨by dsimp only [tn]; positivity, by dsimp only [tn]; exact div_lt_self hδ_pos (by linarith)⟩
  have htn_lim : Tendsto tn atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
      (Eventually.of_forall fun n ↦ (htn_mem n).1)
  choose τn hτn_sph hτn_le using fun n ↦ exists_mem_sphere_re_cayley_le_of_no_fixedPt
    (hφ.isHolomorphicSemigroup.differentiableOn (htn_mem n).1.le)
    (hφ.isHolomorphicSemigroup.mapsTo (htn_mem n).1.le) (hnofix (tn n) (htn_mem n))
  obtain ⟨τ, hτ_sph, k, hk_mono, hτ_lim⟩ := (isCompact_sphere (0 : ℂ) 1).tendsto_subseq hτn_sph
  have hτ_norm : ‖τ‖ = 1 := mem_sphere_zero_iff_norm.mp hτ_sph
  have hden_unit : ∀ (u w : ℂ), ‖u‖ = 1 → w ∈ ball (0 : ℂ) 1 → 1 - w * starRingEnd ℂ u ≠ 0 :=
    fun _ _ hu hw ↦ (isUnit_one_sub_of_norm_lt_one (by
      rw [norm_mul, RCLike.norm_conj, hu, mul_one]; exact mem_ball_zero_iff.mp hw)).ne_zero
  have hq_re : ∀ z ∈ ball (0 : ℂ) 1,
      0 ≤ (-starRingEnd ℂ τ * f z / (1 - z * starRingEnd ℂ τ) ^ 2).re := fun z hz ↦ by
    have hsub_lim := htn_lim.comp hk_mono.tendsto_atTop
    have hconj_lim := Complex.continuous_conj.continuousAt.tendsto.comp hτ_lim
    have hφ_lim := (hφ.isHolomorphicSemigroup.tendsto_zero hz).comp
      (hsub_lim.mono_right (nhdsWithin_mono 0 fun _ hx ↦ le_of_lt hx))
    have hquot_lim := (hφ.tendsto_generator hz).comp hsub_lim
    let expr : ℕ → ℂ := fun m ↦
      2 * (-starRingEnd ℂ (τn (k m)) * (((tn (k m) : ℝ) : ℂ)⁻¹ * (z - φ (tn (k m)) z))) /
        ((1 - φ (tn (k m)) z * starRingEnd ℂ (τn (k m))) * (1 - z * starRingEnd ℂ (τn (k m))))
    have hlim_nn : 0 ≤ (2 * (-starRingEnd ℂ τ * f z) /
        ((1 - z * starRingEnd ℂ τ) * (1 - z * starRingEnd ℂ τ))).re :=
      ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp
        (((tendsto_const_nhds.mul ((hconj_lim.neg).mul hquot_lim))).div
          ((tendsto_const_nhds.sub (hφ_lim.mul hconj_lim)).mul
            (tendsto_const_nhds.sub (tendsto_const_nhds.mul hconj_lim)))
          (mul_ne_zero (hden_unit τ z hτ_norm hz) (hden_unit τ z hτ_norm hz))))
        (Eventually.of_forall fun m ↦ by
          have hu_norm : ‖τn (k m)‖ = 1 := mem_sphere_zero_iff_norm.mp (hτn_sph (k m))
          have hd1 := hden_unit _ _ hu_norm
            (hφ.isHolomorphicSemigroup.mem_ball (htn_mem (k m)).1.le hz)
          have hd2 := hden_unit _ _ hu_norm hz
          change 0 ≤ (expr m).re
          rw [show expr m = ((tn (k m) : ℝ) : ℂ)⁻¹ *
              ((1 + φ (tn (k m)) z * starRingEnd ℂ (τn (k m))) /
                (1 - φ (tn (k m)) z * starRingEnd ℂ (τn (k m))) -
              (1 + z * starRingEnd ℂ (τn (k m))) / (1 - z * starRingEnd ℂ (τn (k m)))) by
            dsimp only [expr]; rw [div_sub_div _ _ hd1 hd2]; ring,
            ← Complex.ofReal_inv, re_ofReal_mul, sub_re]
          exact mul_nonneg (inv_nonneg.mpr (htn_mem (k m)).1.le)
            (sub_nonneg.mpr (hτn_le (k m) z hz)))
    rw [show 2 * (-starRingEnd ℂ τ * f z) /
          ((1 - z * starRingEnd ℂ τ) * (1 - z * starRingEnd ℂ τ)) =
        ((2 : ℝ) : ℂ) * (-starRingEnd ℂ τ * f z / (1 - z * starRingEnd ℂ τ) ^ 2) by
      push_cast; ring, re_ofReal_mul] at hlim_nn
    linarith
  let q : ℂ → ℂ := fun z ↦ -starRingEnd ℂ τ * f z / (1 - z * starRingEnd ℂ τ) ^ 2
  refine ⟨τ, q, hasBerksonPortaRepr_iff.mpr ⟨sphere_subset_closedBall hτ_sph,
    isCaratheodoryOnDisc_iff.mpr ⟨(hf.const_mul _).div
      (((differentiableOn_const 1).sub (differentiableOn_id.mul (differentiableOn_const _))).pow 2)
      fun z hz ↦ pow_ne_zero 2 (hden_unit τ z hτ_norm hz), hq_re⟩, fun z hz ↦ ?_⟩⟩
  have hτ_mul : τ * starRingEnd ℂ τ = 1 := by rw [mul_conj', hτ_norm]; norm_num
  have hden := hden_unit τ z hτ_norm hz
  dsimp only [q]; field_simp [hden]
  calc f z * (1 - z * starRingEnd ℂ τ)
      = f z * (τ * starRingEnd ℂ τ - z * starRingEnd ℂ τ) := by rw [hτ_mul]
    _ = -(f z * (z - τ) * starRingEnd ℂ τ) := by ring

private lemma exists_hasBerksonPortaRepr_of_isInfinitesimalGeneratorOf {f : ℂ → ℂ} {φ : ℝ → ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hφ : IsInfinitesimalGeneratorOf f φ) :
    ∃ τ q, HasBerksonPortaRepr f τ q := by
  by_cases hzero : ∃ τ ∈ Metric.ball (0 : ℂ) 1, f τ = 0
  · obtain ⟨τ, hτ, hfτ⟩ := hzero
    exact ⟨τ, exists_hasBerksonPortaRepr_of_zero_mem_ball hf hφ hτ hfτ⟩
  · push Not at hzero; exact exists_hasBerksonPortaRepr_of_ne_zero_on_ball hf hφ hzero

end ForwardDirection

/-! ### Reverse direction: interior Denjoy–Wolff point `‖τ‖ < 1` -/

section ReverseInterior

private lemma isInfinitesimalGenerator_mul_const_I (b : ℝ) :
    IsInfinitesimalGenerator (fun z : ℂ ↦ z * ((b : ℂ) * I)) := by
  let φ : ℝ → ℂ → ℂ := fun t z ↦ Complex.exp (-(t : ℂ) * ((b : ℂ) * I)) * z
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (-(t : ℂ) * ((b : ℂ) * I))‖ = 1 := fun t ↦ by
    rw [Complex.norm_exp, show (-(t : ℂ) * ((b : ℂ) * I)).re = 0 by simp, Real.exp_zero]
  have hsemi : IsHolomorphicSemigroup φ := by
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t _ ↦ ⟨differentiableOn_id.const_mul _, fun z hz ↦ by
        rw [mem_ball_zero_iff, show φ t z = Complex.exp (-(t : ℂ) * ((b : ℂ) * I)) * z from rfl,
          norm_mul, hnorm_exp, one_mul]; exact mem_ball_zero_iff.mp hz⟩,
      fun _ _ ↦ by simp [φ],
      fun t _ s _ z _ ↦ by
        dsimp only [φ, Function.comp_apply]
        rw [← mul_assoc (Complex.exp _), ← Complex.exp_add]; congr 2; push_cast; ring, ?_⟩
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn (tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_)
    have hlim : Tendsto (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ) * ((b : ℂ) * I)) - 1‖)
        (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ ‖Complex.exp (-(t : ℂ) * ((b : ℂ) * I)) - 1‖) := by
        fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with t ht z hz
    rw [dist_comm, dist_eq_norm, id_eq, show φ t z - z =
      (Complex.exp (-(t : ℂ) * ((b : ℂ) * I)) - 1) * z by dsimp only [φ]; ring, norm_mul]
    nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg (Complex.exp (-(t : ℂ) * ((b : ℂ) * I)) - 1),
      norm_nonneg z]
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ φ s z) (-(φ t z * ((b : ℂ) * I))) (Ici 0) t := fun z _ t _ ↦ by
    have hd : HasDerivAt (fun s : ℝ ↦ -(s : ℂ) * ((b : ℂ) * I)) (-((b : ℂ) * I)) t := by
      simpa using ((hasDerivAt_id t).ofReal_comp.neg).mul_const ((b : ℂ) * I)
    exact ((hd.cexp.mul_const z).hasDerivWithinAt).congr_deriv (by dsimp only [φ]; ring)
  exact isInfinitesimalGenerator_iff.mpr ⟨φ, isInfinitesimalGeneratorOf_iff.mpr
    ⟨hsemi, differentiableOn_id.mul (differentiableOn_const _),
      fun z hz ↦ tendsto_generator_of_hasDerivWithinAt_zero (f := fun w ↦ w * ((b : ℂ) * I))
        (hsemi.zero_apply hz) (by simpa [hsemi.zero_apply hz] using hderiv z hz 0 le_rfl), hderiv⟩⟩

private lemma hasDerivAt_spirallike {p : ℂ → ℂ} (hp : IsCaratheodoryOnDisc p)
    (hpos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (p w).re) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    let p₀ : ℂ → ℂ := fun w ↦ (p 0)⁻¹ * p w
    HasDerivAt (starlikeLinearizer p₀)
      (Complex.exp (Complex.wedgeIntegral 0 z (dslope (fun w ↦ (p₀ w)⁻¹) 0)) * (p₀ z)⁻¹) z := by
  intro p₀
  have hp_ne : ∀ w ∈ ball (0 : ℂ) 1, p w ≠ 0 := fun w hw h0 ↦ by
    have := hpos w hw; rw [h0, zero_re] at this; exact lt_irrefl 0 this
  have hp0_ne := hp_ne 0 (mem_ball_self one_pos)
  have hq : DifferentiableOn ℂ (dslope (fun w ↦ (p₀ w)⁻¹) 0) (ball 0 1) :=
    (_root_.Complex.differentiableOn_dslope (isOpen_ball.mem_nhds (mem_ball_self one_pos))).mpr
      (((isCaratheodoryOnDisc_iff.mp hp).1.const_mul _).inv fun w hw ↦
        mul_ne_zero (inv_ne_zero hp0_ne) (hp_ne w hw))
  rw [show starlikeLinearizer p₀ =
      fun w ↦ w * Complex.exp (Complex.wedgeIntegral 0 w (dslope (fun u ↦ (p₀ u)⁻¹) 0)) from
    funext fun w ↦ starlikeLinearizer_def p₀ w]
  refine ((hasDerivAt_id z).mul
    (hq.isConservativeOn.hasDerivAt_wedgeIntegral hq.continuousOn hz).cexp).congr_deriv ?_
  have hslope := sub_smul_dslope (fun w ↦ (p₀ w)⁻¹) 0 z
  rw [sub_zero, smul_eq_mul, show p₀ 0 = 1 from inv_mul_cancel₀ hp0_ne, inv_one] at hslope
  rw [← show 1 + z * dslope (fun w ↦ (p₀ w)⁻¹) 0 z = (p₀ z)⁻¹ by linear_combination hslope]
  simp only [id_eq]; ring

private lemma globalSolution_interior_ode_spec {p : ℂ → ℂ} (hp : IsCaratheodoryOnDisc p)
    (hpos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (p w).re) {R : ℝ} (hR0 : 0 ≤ R) (hR1 : R < 1) {K : ℝ≥0}
    (hv_lip : LipschitzOnWith K (fun w ↦ -(w * p w)) (closedBall 0 R)) {z : ℂ} (hzR : ‖z‖ ≤ R) :
    let p₀ : ℂ → ℂ := fun w ↦ (p 0)⁻¹ * p w
    let γ := ODE.globalSolution ((fun w ↦ -(w * p w)) ∘ TauCeti.radialRetraction R)
      (hv_lip.comp_radialRetraction hR0) z
    γ 0 = z ∧ (∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖) ∧ (∀ t ≥ 0, HasDerivAt γ (-(γ t * p (γ t))) t) ∧
      (∀ t ≥ 0, starlikeLinearizer p₀ (γ t) =
        Complex.exp (-(t : ℂ) * p 0) * starlikeLinearizer p₀ z) := by
  intro p₀ γ
  let v_cut := (fun w ↦ -(w * p w)) ∘ TauCeti.radialRetraction R
  let hv_cut := hv_lip.comp_radialRetraction hR0
  have hγ0 : γ 0 = z := ODE.globalSolution_zero v_cut hv_cut z
  have hN_anti : Antitone (fun s ↦ ‖γ s‖ ^ 2) := antitone_of_deriv_nonpos
    (fun t ↦ (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).norm_sq.differentiableAt)
    fun t ↦ by
      rw [(ODE.hasDerivAt_globalSolution v_cut hv_cut z t).norm_sq.deriv, Complex.inner,
        mul_comm (v_cut _)]
      let u := γ t; let uR := TauCeti.radialRetraction R u; let c : ℝ := min 1 (R / ‖u‖)
      have hmul : starRingEnd ℂ u * v_cut u = -(((c * ‖u‖ ^ 2 : ℝ) : ℂ) * p uR) := by
        have hret : uR = (c : ℂ) * u := by
          rw [show uR = TauCeti.radialRetraction R u from rfl, TauCeti.radialRetraction_def,
            Complex.real_smul]
        have huu : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [conj_mul']; push_cast; rfl
        change starRingEnd ℂ u * -(uR * p uR) = _
        rw [congrArg (· * p uR) hret, mul_neg, show starRingEnd ℂ u * ((c : ℂ) * u * p uR) =
          (c : ℂ) * (starRingEnd ℂ u * u) * p uR by ring, huu]
        push_cast; ring
      rw [hmul, neg_re, re_ofReal_mul]
      nlinarith [(isCaratheodoryOnDisc_iff.mp hp).2 _
          (closedBall_subset_ball hR1 (TauCeti.radialRetraction_mem_closedBall hR0 u)),
        mul_nonneg (le_min zero_le_one (div_nonneg hR0 (norm_nonneg u))) (sq_nonneg ‖u‖)]
  have hnorm_le : ∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖ := fun t ht ↦ by
    have hsq : ‖γ t‖ ^ 2 ≤ ‖z‖ ^ 2 := by simpa [hγ0] using hN_anti ht
    nlinarith [norm_nonneg (γ t), norm_nonneg z]
  have hderiv : ∀ t ≥ 0, HasDerivAt γ (-(γ t * p (γ t))) t := fun t ht ↦
    (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).congr_deriv (by
      change -(TauCeti.radialRetraction R (γ t) * p (TauCeti.radialRetraction R (γ t))) = _
      rw [TauCeti.radialRetraction_of_norm_le ((hnorm_le t ht).trans hzR)])
  refine ⟨hγ0, hnorm_le, hderiv, fun t ht ↦ ?_⟩
  let F : ℝ → ℂ := fun s ↦ Complex.exp ((s : ℂ) * p 0) * starlikeLinearizer p₀ (γ s)
  have hF_deriv : ∀ s ≥ 0, HasDerivAt F 0 s := fun s hs ↦ by
    have hγs : γ s ∈ ball (0 : ℂ) 1 :=
      mem_ball_zero_iff.mpr ((hnorm_le s hs).trans_lt (hzR.trans_lt hR1))
    have hmul_lin : deriv (starlikeLinearizer p₀) (γ s) * (γ s * p (γ s)) =
        p 0 * starlikeLinearizer p₀ (γ s) := by
      rw [(hasDerivAt_spirallike hp hpos hγs).deriv, starlikeLinearizer_def]
      have hpne : p (γ s) ≠ 0 := fun h0 ↦ by
        have := hpos _ hγs; rw [h0, zero_re] at this; exact lt_irrefl 0 this
      have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by
        have := hpos 0 (mem_ball_self one_pos); rw [h0, zero_re] at this; exact lt_irrefl 0 this
      dsimp only [p₀]; field_simp [hpne, hp0_ne]
    have hd2 : HasDerivAt (fun r : ℝ ↦ starlikeLinearizer p₀ (γ r))
        (-(p 0 * starlikeLinearizer p₀ (γ s))) s :=
      ((hasDerivAt_spirallike hp hpos hγs).scomp s (hderiv s hs)).congr_deriv (by
        rw [smul_eq_mul, ← (hasDerivAt_spirallike hp hpos hγs).deriv]
        linear_combination -hmul_lin)
    exact ((by simpa using ((hasDerivAt_id s).ofReal_comp.mul_const (p 0)).cexp :
      HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * p 0))
        (Complex.exp ((s : ℂ) * p 0) * p 0) s).mul hd2).congr_deriv (by ring)
  have hFt : F t = F 0 := (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
    (fun s hs ↦ (hF_deriv s hs).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ ((hF_deriv s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
      (uniqueDiffOn_Ici 0 s hs) ▸ by simp) ht le_rfl
  dsimp only [F] at hFt; rw [ofReal_zero, zero_mul, Complex.exp_zero, one_mul, hγ0] at hFt
  calc starlikeLinearizer p₀ (γ t)
      = Complex.exp (-(t : ℂ) * p 0) *
          (Complex.exp ((t : ℂ) * p 0) * starlikeLinearizer p₀ (γ t)) := by
        rw [← mul_assoc, ← Complex.exp_add, show -(t : ℂ) * p 0 + (t : ℂ) * p 0 = 0 by ring,
          Complex.exp_zero, one_mul]
    _ = Complex.exp (-(t : ℂ) * p 0) * starlikeLinearizer p₀ z := by rw [hFt]

private lemma isInfinitesimalGenerator_mul_of_re_pos {p : ℂ → ℂ} (hp : IsCaratheodoryOnDisc p)
    (hpos : ∀ w ∈ ball (0 : ℂ) 1, 0 < (p w).re) :
    IsInfinitesimalGenerator (fun z : ℂ ↦ z * p z) := by
  let p₀ : ℂ → ℂ := fun w ↦ (p 0)⁻¹ * p w; let h : ℂ → ℂ := starlikeLinearizer p₀
  have hh_diff : DifferentiableOn ℂ h (ball 0 1) := fun _ hw ↦
    (hasDerivAt_spirallike hp hpos hw).differentiableAt.differentiableWithinAt
  have hp0_ne : p 0 ≠ 0 := fun h0 ↦ by
    have := hpos 0 (mem_ball_self one_pos); rw [h0, zero_re] at this; exact lt_irrefl 0 this
  have hh_d0 : deriv h 0 = 1 := by
    rw [(hasDerivAt_spirallike hp hpos (mem_ball_self one_pos)).deriv,
      show Complex.wedgeIntegral 0 0 (dslope (fun w ↦ (p₀ w)⁻¹) 0) = 0 by
        simp [Complex.wedgeIntegral]]
    simp [inv_mul_cancel₀ hp0_ne]
  have hv_diff : DifferentiableOn ℂ (fun w ↦ -(w * p w)) (ball 0 1) :=
    (differentiableOn_id.mul (isCaratheodoryOnDisc_iff.mp hp).1).neg
  have hh_inj : InjOn h (ball 0 1) := by
    have hcont_d := ((hh_diff.deriv isOpen_ball).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).continuousAt
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp
      ((Complex.continuous_re.continuousAt.comp hcont_d).eventually
        (lt_mem_nhds (by rw [hh_d0]; norm_num : 0 < (deriv h 0).re)))
    have hloc_inj : InjOn h (ball 0 δ) :=
      (convex_ball (0 : ℂ) δ).injOn_of_re_mul_deriv_pos (1 : ℂ) fun w hw ↦ by
        simpa [RCLike.re_to_complex] using hδ_ball w hw
    intro z₁ hz₁ z₂ hz₂ heq
    let R : ℝ := (1 + max ‖z₁‖ ‖z₂‖) / 2
    have hR0 : 0 ≤ R := by dsimp only [R]; linarith [norm_nonneg z₁, le_max_left ‖z₁‖ ‖z₂‖]
    have hR1 : R < 1 := by
      dsimp only [R]; linarith [max_lt (mem_ball_zero_iff.mp hz₁) (mem_ball_zero_iff.mp hz₂)]
    have hz₁R : ‖z₁‖ ≤ R := by
      dsimp only [R]; linarith [le_max_left ‖z₁‖ ‖z₂‖, mem_ball_zero_iff.mp hz₁]
    have hz₂R : ‖z₂‖ ≤ R := by
      dsimp only [R]; linarith [le_max_right ‖z₁‖ ‖z₂‖, mem_ball_zero_iff.mp hz₂]
    obtain ⟨K, hv_lip⟩ := exists_lipschitzOnWith_closedBall_of_differentiableOn hv_diff hR1
    let v_cut := (fun w ↦ -(w * p w)) ∘ TauCeti.radialRetraction R
    let hv_cut := hv_lip.comp_radialRetraction hR0
    let γ₁ := ODE.globalSolution v_cut hv_cut z₁; let γ₂ := ODE.globalSolution v_cut hv_cut z₂
    obtain ⟨hγ₁0, hγ₁n, hγ₁d, hγ₁l⟩ := globalSolution_interior_ode_spec hp hpos hR0 hR1 hv_lip hz₁R
    obtain ⟨hγ₂0, hγ₂n, hγ₂d, hγ₂l⟩ := globalSolution_interior_ode_spec hp hpos hR0 hR1 hv_lip hz₂R
    let c : ℝ := (p 0).re * ((1 - R) / (1 + R))
    have hc_pos : 0 < c :=
      mul_pos (hpos 0 (mem_ball_self one_pos)) (div_pos (by linarith) (by linarith))
    have hlim_exp : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * c * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atTop_atBot.comp
        (tendsto_id.const_mul_atTop (by positivity : 0 < 2 * c)))
    obtain ⟨T, hT_mem⟩ :=
      (hlim_exp.eventually (gt_mem_nhds (by positivity : 0 < δ ^ 2))).exists_forall_of_atTop
    let T₀ : ℝ := max T 0; have hT₀_nn : 0 ≤ T₀ := le_max_right T 0
    have hmem_δ : ∀ (z : ℂ) (γ : ℝ → ℂ), z ∈ ball (0 : ℂ) 1 → ‖z‖ ≤ R → γ 0 = z →
        (∀ t ≥ 0, ‖γ t‖ ≤ ‖z‖) → (∀ t ≥ 0, HasDerivAt γ (-(γ t * p (γ t))) t) →
        γ T₀ ∈ ball (0 : ℂ) δ := fun z γ hz hzR h0 hn hd ↦ by
      let E : ℝ → ℝ := fun s ↦ Real.exp (2 * c * s) * ‖γ s‖ ^ 2
      have hEd : ∀ s ≥ 0, HasDerivAt E
          (Real.exp (2 * c * s) * (2 * c * ‖γ s‖ ^ 2 - 2 * ‖γ s‖ ^ 2 * (p (γ s)).re)) s :=
        fun s hs ↦ by
          have hd2 : HasDerivAt (fun r ↦ ‖γ r‖ ^ 2) (-(2 * ‖γ s‖ ^ 2 * (p (γ s)).re)) s :=
            (hd s hs).norm_sq.congr_deriv (by
              have huu : starRingEnd ℂ (γ s) * γ s = ((‖γ s‖ ^ 2 : ℝ) : ℂ) := by
                rw [conj_mul']; push_cast; rfl
              rw [Complex.inner, mul_comm (-(γ s * p (γ s))),
                show starRingEnd ℂ (γ s) * -(γ s * p (γ s)) =
                  -(((‖γ s‖ ^ 2 : ℝ) : ℂ) * p (γ s)) by linear_combination -p (γ s) * huu,
                neg_re, re_ofReal_mul]; ring)
          exact ((by simpa using ((hasDerivAt_id s).const_mul (2 * c)).exp :
            HasDerivAt (fun r : ℝ ↦ Real.exp (2 * c * r))
              (Real.exp (2 * c * s) * (2 * c)) s).mul hd2).congr_deriv (by ring)
      have hle : E T₀ ≤ E 0 := antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun s hs ↦ (hEd s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hEd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ by
          have hs0 : 0 ≤ s := interior_subset hs; rw [(hEd s hs0).deriv]
          have hfrac : (1 - R) / (1 + R) ≤ (1 - ‖γ s‖) / (1 + ‖γ s‖) := by
            rw [div_le_div_iff₀ (by linarith) (by linarith [norm_nonneg (γ s)])]
            nlinarith [(hn s hs0).trans hzR]
          have hp_lb : c ≤ (p (γ s)).re :=
            (mul_le_mul_of_nonneg_left hfrac (hpos 0 (mem_ball_self one_pos)).le).trans
              (hp.re_zero_mul_one_sub_div_one_add_le_re
                (mem_ball_zero_iff.mpr ((hn s hs0).trans_lt (hzR.trans_lt hR1))))
          nlinarith [mul_le_mul_of_nonneg_left hp_lb (sq_nonneg ‖γ s‖), Real.exp_pos (2 * c * s)])
        le_rfl hT₀_nn hT₀_nn
      dsimp only [E] at hle; rw [mul_zero, Real.exp_zero, one_mul, h0] at hle
      have hsq : ‖γ T₀‖ ^ 2 ≤ Real.exp (-(2 * c * T₀)) * ‖z‖ ^ 2 := by
        calc ‖γ T₀‖ ^ 2 = Real.exp (-(2 * c * T₀)) * (Real.exp (2 * c * T₀) * ‖γ T₀‖ ^ 2) := by
              rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le
      rw [mem_ball_zero_iff]
      have h1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
      nlinarith [norm_nonneg (γ T₀), hT_mem T₀ (le_max_left T 0), Real.exp_pos (-(2 * c * T₀))]
    have hγ_eq : γ₁ T₀ = γ₂ T₀ := hloc_inj
      (hmem_δ z₁ γ₁ hz₁ hz₁R hγ₁0 hγ₁n hγ₁d) (hmem_δ z₂ γ₂ hz₂ hz₂R hγ₂0 hγ₂n hγ₂d)
      (by
        dsimp only [h, p₀, γ₁, γ₂, v_cut, hv_cut]
        rw [hγ₁l T₀ hT₀_nn, hγ₂l T₀ hT₀_nn]; exact congrArg _ heq)
    calc z₁ = γ₁ (T₀ + (-T₀)) := by simp [γ₁]
      _ = ODE.globalSolution v_cut hv_cut (γ₁ T₀) (-T₀) :=
          ODE.globalSolution_add v_cut hv_cut z₁ T₀ (-T₀)
      _ = ODE.globalSolution v_cut hv_cut (γ₂ T₀) (-T₀) := by rw [hγ_eq]
      _ = γ₂ (T₀ + (-T₀)) := (ODE.globalSolution_add v_cut hv_cut z₂ T₀ (-T₀)).symm
      _ = z₂ := by simp [γ₂]
  refine isInfinitesimalGenerator_of_linearizer_ode (v := fun w ↦ -(w * p w))
    (A := fun t u ↦ Complex.exp (-(t : ℂ) * p 0) * u)
    (differentiableOn_id.mul (isCaratheodoryOnDisc_iff.mp hp).1) (fun _ _ ↦ rfl) hh_diff hh_inj
    (fun _ _ ↦ hh_diff.const_mul _) (fun _ ↦ by simp)
    (fun _ _ _ _ _ ↦ by rw [← mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring)
    fun r₀ hr₀0 hr₀1 _ _ ↦ ?_
  let R : ℝ := (1 + r₀) / 2
  have hR0 : 0 ≤ R := by dsimp only [R]; linarith
  have hR1 : R < 1 := by dsimp only [R]; linarith
  obtain ⟨K, hv_lip⟩ := exists_lipschitzOnWith_closedBall_of_differentiableOn hv_diff hR1
  refine ⟨R, hR0, hR1, K, hv_lip, fun z hz t ht ↦ ?_⟩
  have hzR : ‖z‖ ≤ R := by dsimp only [R]; linarith
  obtain ⟨_, hnorm, hderiv, hlin⟩ := globalSolution_interior_ode_spec hp hpos hR0 hR1 hv_lip hzR
  exact ⟨mem_ball_zero_iff.mpr ((hnorm t ht.1).trans_lt (hzR.trans_lt hR1)),
    hderiv t ht.1, hlin t ht.1⟩

private lemma isInfinitesimalGenerator_of_hasBerksonPortaRepr_interior {f : ℂ → ℂ} {τ : ℂ}
    {q : ℂ → ℂ} (hBP : HasBerksonPortaRepr f τ q) (hτ : ‖τ‖ < 1) :
    IsInfinitesimalGenerator f := by
  let Minv : ℂ → ℂ := fun w ↦ (w - (-τ)) / (1 - starRingEnd ℂ (-τ) * w)
  have hτ' : ‖-τ‖ < 1 := by simpa using hτ
  have h1τ_pos := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hτ
  let p : ℂ → ℂ := fun w ↦ ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) * q (Minv w)
  have hp : IsCaratheodoryOnDisc p := (hBP.isCaratheodoryOnDisc.comp_mapsTo
    (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hτ')
    (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hτ')).real_smul h1τ_pos.le
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsInfinitesimalGeneratorOf (fun w ↦ w * p w) ψ := by
    rcases hp.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
    · exact isInfinitesimalGenerator_iff.mp (isInfinitesimalGenerator_mul_of_re_pos hp hpos)
    · obtain ⟨ψ, hψ⟩ := isInfinitesimalGenerator_iff.mp (isInfinitesimalGenerator_mul_const_I b)
      exact ⟨ψ, isInfinitesimalGeneratorOf_congr_left hψ fun w hw ↦ by rw [hb w hw]⟩
  refine isInfinitesimalGenerator_iff.mpr ⟨_, isInfinitesimalGeneratorOf_congr_left
    (isInfinitesimalGeneratorOf_moebius_conj hψ.differentiableOn hψ hτ') fun z hz ↦ ?_⟩
  have hden := TauCeti.one_sub_conj_mul_ne_zero_of_mem_ball hz (mem_ball_zero_iff.mpr hτ)
  have h1τ_eq : 1 - starRingEnd ℂ (-τ) * (-τ) = ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) := by
    simp only [map_neg, neg_mul, mul_neg, neg_neg]; rw [conj_mul']; push_cast; rfl
  have h1ne : ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1τ_pos.ne'
  rw [hBP.apply_eq hz, h1τ_eq]
  simp only [map_neg, neg_mul, neg_neg]
  rw [show p ((z - τ) / (1 - starRingEnd ℂ τ * z)) = ((1 - ‖τ‖ ^ 2 : ℝ) : ℂ) * q z by
    have hinv : Minv ((z - τ) / (1 - starRingEnd ℂ τ * z)) = z :=
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hτ hz
    dsimp only [p]; rw [hinv]]
  field_simp [h1ne, hden]; ring

end ReverseInterior

/-! ### Reverse direction: boundary Denjoy–Wolff point `‖τ‖ = 1` -/

section ReverseBoundary

private lemma add_one_ne_zero_of_re_pos {w : ℂ} (hw : 0 < w.re) : w + 1 ≠ 0 := fun h0 ↦ by
  have := congrArg re h0; simp at this; linarith

private lemma invCayley_mem_ball {w : ℂ} (hw : 0 < w.re) :
    (w - 1) / (w + 1) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.mpr (add_one_ne_zero_of_re_pos hw)),
    ← sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _), ← normSq_eq_norm_sq, ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply]
  simp only [sub_re, sub_im, add_re, add_im, one_re, one_im]; linarith

private lemma re_cayley_pos {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 0 < ((1 + z) / (1 - z)).re := by
  have h := re_cayley_mul_conj_eq (u := (1 : ℂ)) (z := z) (by simp)
  simp only [map_one, mul_one, one_mul] at h
  rw [h]
  exact div_pos (TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz))
    (pow_pos (norm_pos_iff.mpr (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero) 2)

private lemma invCayley_cayley {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ((1 + z) / (1 - z) - 1) / ((1 + z) / (1 - z) + 1) = z := by
  have hne := (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  field_simp [hne]; ring

private lemma hasDerivAt_invCayley {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt (fun u : ℂ ↦ (u - 1) / (u + 1)) (2 / (w + 1) ^ 2) w :=
  (((hasDerivAt_id' w).sub_const (1 : ℂ)).div ((hasDerivAt_id' w).add_const (1 : ℂ))
    (add_one_ne_zero_of_re_pos hw)).congr_deriv (by ring)

private lemma isInfinitesimalGenerator_parabolic_const_I (b : ℝ) :
    IsInfinitesimalGenerator (fun z : ℂ ↦ -(1 - z) ^ 2 * ((b : ℂ) * I)) := by
  let C : ℂ → ℂ := fun z ↦ (1 + z) / (1 - z)
  let Cinv : ℂ → ℂ := fun w ↦ (w - 1) / (w + 1)
  let φ : ℝ → ℂ → ℂ := fun t z ↦ Cinv (C z + 2 * (t : ℂ) * ((b : ℂ) * I))
  have hCw_re : ∀ (t : ℝ), ∀ z ∈ ball (0 : ℂ) 1, 0 < (C z + 2 * (t : ℂ) * ((b : ℂ) * I)).re :=
    fun _ z hz ↦ by simpa [add_re, mul_re, I_re, I_im] using re_cayley_pos hz
  have hsemi : IsHolomorphicSemigroup φ := by
    have hC_diff : DifferentiableOn ℂ C (ball 0 1) :=
      ((differentiableOn_const 1).add differentiableOn_id).div
        ((differentiableOn_const 1).sub differentiableOn_id)
        fun _ hz ↦ (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
    have hCinv_diff : DifferentiableOn ℂ Cinv {w : ℂ | 0 < w.re} :=
      (differentiableOn_id.sub (differentiableOn_const 1)).div
        (differentiableOn_id.add (differentiableOn_const 1)) fun _ hw ↦ add_one_ne_zero_of_re_pos hw
    refine isHolomorphicSemigroup_iff.mpr ⟨fun t _ ↦ ⟨hCinv_diff.comp
        (hC_diff.add (differentiableOn_const _)) fun z hz ↦ hCw_re t z hz,
        fun z hz ↦ invCayley_mem_ball (hCw_re t z hz)⟩,
      fun z hz ↦ by
        dsimp only [φ, C, Cinv]
        rw [ofReal_zero, mul_zero, zero_mul, add_zero, invCayley_cayley hz]; rfl,
      fun t _ s _ z hz ↦ by
        dsimp only [φ, C, Cinv, Function.comp_apply]
        have hne := add_one_ne_zero_of_re_pos (hCw_re s z hz)
        set u : ℂ := C z + 2 * (s : ℂ) * ((b : ℂ) * I)
        rw [show (1 + (u - 1) / (u + 1)) / (1 - (u - 1) / (u + 1)) = u by field_simp [hne]; ring]
        congr 1 <;> (dsimp only [u, C]; push_cast; ring), ?_⟩
    refine TendstoUniformlyOn.tendstoLocallyUniformlyOn
      (Metric.tendstoUniformlyOn_iff.mpr fun ε hε ↦ ?_)
    have hlim : Tendsto (fun t : ℝ ↦ 4 * |t| * |b|) (𝓝[≥] 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℝ ↦ 4 * |t| * |b|) := by fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with t ht z hz
    have hw1 := add_one_ne_zero_of_re_pos (hCw_re t z hz)
    have hw2 := add_one_ne_zero_of_re_pos (re_cayley_pos hz)
    have hdiff : φ t z - z = 2 * (2 * (t : ℂ) * ((b : ℂ) * I)) /
        ((C z + 2 * (t : ℂ) * ((b : ℂ) * I) + 1) * (C z + 1)) := by
      calc φ t z - z = Cinv (C z + 2 * (t : ℂ) * ((b : ℂ) * I)) - Cinv (C z) := by
            dsimp only [φ, C, Cinv]; rw [invCayley_cayley hz]
        _ = _ := by dsimp only [Cinv]; rw [div_sub_div _ _ hw1 hw2]; ring
    have hn1 : 1 ≤ ‖C z + 2 * (t : ℂ) * ((b : ℂ) * I) + 1‖ :=
      (by rw [add_re, one_re]; linarith [hCw_re t z hz] :
        (1 : ℝ) ≤ (C z + 2 * (t : ℂ) * ((b : ℂ) * I) + 1).re).trans (Complex.re_le_norm _)
    have hn2 : 1 ≤ ‖C z + 1‖ :=
      (by rw [add_re, one_re]; linarith [re_cayley_pos hz] :
        (1 : ℝ) ≤ (C z + 1).re).trans (Complex.re_le_norm _)
    rw [dist_comm, dist_eq_norm, id_eq, hdiff, norm_div, norm_mul, norm_mul, norm_mul, norm_mul,
      norm_mul, Complex.norm_ofNat, Complex.norm_real, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs, Real.norm_eq_abs]
    exact (div_le_self (by positivity) (by nlinarith)).trans_lt (by linarith)
  have hderiv : ∀ z ∈ ball (0 : ℂ) 1, ∀ t ≥ 0,
      HasDerivWithinAt (fun s : ℝ ↦ φ s z)
        (-(-(1 - φ t z) ^ 2 * ((b : ℂ) * I))) (Ici 0) t := fun z hz t _ ↦ by
    let w : ℂ := C z + 2 * (t : ℂ) * ((b : ℂ) * I)
    have hline_d : HasDerivAt (fun s : ℝ ↦ C z + 2 * (s : ℂ) * ((b : ℂ) * I))
        (2 * ((b : ℂ) * I)) t := by
      simpa using (((hasDerivAt_id t).ofReal_comp.const_mul (2 : ℂ)).mul_const
        ((b : ℂ) * I)).const_add (C z)
    refine ((hasDerivAt_invCayley (hCw_re t z hz)).scomp t hline_d).hasDerivWithinAt.congr_deriv ?_
    have hw_ne : w + 1 ≠ 0 := add_one_ne_zero_of_re_pos (hCw_re t z hz)
    rw [smul_eq_mul, show 1 - φ t z = 2 / (w + 1) by
      change 1 - (w - 1) / (w + 1) = 2 / (w + 1); field_simp [hw_ne]; ring, div_pow]; ring
  exact isInfinitesimalGenerator_iff.mpr ⟨φ, isInfinitesimalGeneratorOf_iff.mpr
    ⟨hsemi, (((differentiableOn_const 1).sub differentiableOn_id).pow 2).neg.mul
        (differentiableOn_const _),
      fun z hz ↦ by
        have hd0 := hderiv z hz 0 le_rfl; rw [hsemi.zero_apply hz] at hd0
        exact tendsto_generator_of_hasDerivWithinAt_zero
          (f := fun w ↦ -(1 - w) ^ 2 * ((b : ℂ) * I)) (hsemi.zero_apply hz) hd0, hderiv⟩⟩

private lemma re_conj_mul_one_sub_sq_mul_herglotzKernel_le {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    (ζ : Circle) :
    (starRingEnd ℂ z * (1 - z) ^ 2 * (((ζ : ℂ) + z) / ((ζ : ℂ) - z))).re ≤ 1 - ‖z‖ ^ 2 := by
  let w : ℂ := (ζ : ℂ)
  let x : ℝ := z.re; let y : ℝ := z.im; let c : ℝ := w.re; let s : ℝ := w.im
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have h := normSq_apply w; rw [normSq_eq_norm_sq, Circle.norm_coe] at h; nlinarith
  have hr2 : x ^ 2 + y ^ 2 = ‖z‖ ^ 2 := by
    have h := normSq_apply z; rw [normSq_eq_norm_sq] at h; nlinarith
  have hr_lt : x ^ 2 + y ^ 2 < 1 := by rw [hr2]; nlinarith [mem_ball_zero_iff.mp hz, norm_nonneg z]
  have hx_lt : x < 1 := by nlinarith [sq_nonneg y]
  have hnsq_eq : normSq (w - z) = (c - x) ^ 2 + (s - y) ^ 2 := by
    rw [normSq_apply]; simp only [sub_re, sub_im, c, s, x, y]; ring
  have hden_pos : 0 < (c - x) ^ 2 + (s - y) ^ 2 := hnsq_eq ▸ normSq_pos.mpr fun h0 ↦ by
    have h2 := mem_ball_zero_iff.mp hz; rw [← sub_eq_zero.mp h0, Circle.norm_coe] at h2; linarith
  have hre_eq : (starRingEnd ℂ z * (1 - z) ^ 2 * ((w + z) / (w - z))).re =
      (1 - (x ^ 2 + y ^ 2)) *
        (x * ((1 - x) ^ 2 + y ^ 2) - 2 * (1 - c) * y ^ 2 - 2 * s * x * y) /
        ((c - x) ^ 2 + (s - y) ^ 2) := by
    rw [← mul_div_assoc, div_re, hnsq_eq, ← add_div]; congr 1
    simp only [mul_re, mul_im, pow_two, conj_re, conj_im, sub_re, sub_im, add_re, add_im,
      one_re, one_im, x, y, c, s]
    linear_combination (x * ((1 - x) ^ 2 + y ^ 2) - 2 * y ^ 2) * hcs
  change (starRingEnd ℂ z * (1 - z) ^ 2 * ((w + z) / (w - z))).re ≤ 1 - ‖z‖ ^ 2
  rw [hre_eq, ← hr2, div_le_iff₀ hden_pos]
  let A : ℝ := (1 - x) * (1 + (x ^ 2 + y ^ 2)) + 2 * (x ^ 2 + y ^ 2)
  let u₁ : ℝ := x + y ^ 2; let v₁ : ℝ := y * (1 - x)
  have hA_nn : 0 ≤ A := by dsimp only [A]; nlinarith [sq_nonneg x, sq_nonneg y]
  have hA_sq : 4 * (u₁ ^ 2 + v₁ ^ 2) ≤ A ^ 2 := by
    have hid : A ^ 2 - 4 * (u₁ ^ 2 + v₁ ^ 2) =
        (1 - x) ^ 2 * (1 - x ^ 2 - y ^ 2) ^ 2 + 4 * (1 - x) ^ 3 * (x ^ 2 + y ^ 2) +
          4 * (1 - x) * (x ^ 2 + y ^ 2) * y ^ 2 := by dsimp only [A, u₁, v₁]; ring
    have : 0 ≤ 1 - x := by linarith
    have : 0 ≤ x ^ 2 + y ^ 2 := by positivity
    linarith [show 0 ≤ (1 - x) ^ 2 * (1 - x ^ 2 - y ^ 2) ^ 2 + 4 * (1 - x) ^ 3 * (x ^ 2 + y ^ 2) +
      4 * (1 - x) * (x ^ 2 + y ^ 2) * y ^ 2 by positivity]
  have hcs_sq : (2 * c * u₁ + 2 * s * v₁) ^ 2 ≤ 4 * (u₁ ^ 2 + v₁ ^ 2) := by
    have hid : (2 * c * u₁ + 2 * s * v₁) ^ 2 + (2 * c * v₁ - 2 * s * u₁) ^ 2 =
        4 * (c ^ 2 + s ^ 2) * (u₁ ^ 2 + v₁ ^ 2) := by ring
    rw [hcs, mul_one] at hid; nlinarith [sq_nonneg (2 * c * v₁ - 2 * s * u₁)]
  have hcs_le : 2 * c * u₁ + 2 * s * v₁ ≤ A := by nlinarith
  have hdiff_id : (c - x) ^ 2 + (s - y) ^ 2 -
      (x * ((1 - x) ^ 2 + y ^ 2) - 2 * (1 - c) * y ^ 2 - 2 * s * x * y) =
      A - (2 * c * u₁ + 2 * s * v₁) + (c ^ 2 + s ^ 2 - 1) := by dsimp only [A, u₁, v₁]; ring
  have hND : x * ((1 - x) ^ 2 + y ^ 2) - 2 * (1 - c) * y ^ 2 - 2 * s * x * y ≤
      (c - x) ^ 2 + (s - y) ^ 2 := by linarith
  nlinarith

private lemma re_conj_mul_one_sub_sq_mul_le {q : ℂ → ℂ} (hq : IsCaratheodoryOnDisc q) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (starRingEnd ℂ z * (1 - z) ^ 2 * q z).re ≤ ((q 0).re + |(q 0).im|) * (1 - ‖z‖ ^ 2) := by
  obtain ⟨μ, hμ, hrep⟩ := TauCeti.exists_isFiniteMeasure_eq_herglotzTransform_add
    (isCaratheodoryOnDisc_iff.mp hq).1 (isCaratheodoryOnDisc_iff.mp hq).2
  have hmass : μ.real univ = (q 0).re := by
    simpa [Measure.herglotzTransform_zero] using (congrArg re (hrep 0 (mem_ball_self one_pos))).symm
  have hcont : Continuous fun ζ : Circle ↦ ((ζ : ℂ) + z) / ((ζ : ℂ) - z) :=
    (continuous_subtypeVal.add continuous_const).div (continuous_subtypeVal.sub continuous_const)
      fun (ζ : Circle) h0 ↦ by
        have h2 := mem_ball_zero_iff.mp hz
        rw [← sub_eq_zero.mp h0, Circle.norm_coe] at h2; linarith
  have hint : Integrable (fun ζ : Circle ↦
      starRingEnd ℂ z * (1 - z) ^ 2 * (((ζ : ℂ) + z) / ((ζ : ℂ) - z))) μ :=
    (continuous_const.mul hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 : (starRingEnd ℂ z * (1 - z) ^ 2 * μ.herglotzTransform z).re ≤
      (q 0).re * (1 - ‖z‖ ^ 2) := by
    rw [Measure.herglotzTransform_def, ← MeasureTheory.integral_const_mul,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint]
    simpa [hmass] using MeasureTheory.integral_mono hint.re (integrable_const (1 - ‖z‖ ^ 2))
      fun ζ ↦ re_conj_mul_one_sub_sq_mul_herglotzKernel_le hz ζ
  have h2 : (starRingEnd ℂ z * (1 - z) ^ 2 * (((q 0).im : ℂ) * I)).re ≤
      |(q 0).im| * (1 - ‖z‖ ^ 2) := by
    have hid : (starRingEnd ℂ z * (1 - z) ^ 2 * (((q 0).im : ℂ) * I)).re =
        (q 0).im * z.im * (1 - ‖z‖ ^ 2) := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [mul_re, mul_im, pow_two, conj_re, conj_im, sub_re, sub_im, one_re, one_im,
        ofReal_re, ofReal_im, I_re, I_im]; ring
    have hab : (q 0).im * z.im ≤ |(q 0).im| := (le_abs_self _).trans (by
      rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _)
        ((Complex.abs_im_le_norm z).trans (mem_ball_zero_iff.mp hz).le))
    rw [hid]; nlinarith [TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)]
  rw [hrep z hz, mul_add, add_re]; linarith

private lemma exists_boundary_ode_on_Icc {q : ℂ → ℂ} (hq : IsCaratheodoryOnDisc q)
    {r₀ T : ℝ} (hr₀0 : 0 ≤ r₀) (hr₀1 : r₀ < 1) (hT : 0 ≤ T) :
    let Cq : ℝ := 2 * ((q 0).re + |(q 0).im|)
    let R : ℝ := Real.sqrt (1 - Real.exp (-Cq * T) * (1 - r₀ ^ 2) / 2)
    0 ≤ R ∧ R < 1 ∧
    ∃ (K : ℝ≥0) (hv_lip : LipschitzOnWith K (fun w ↦ (1 - w) ^ 2 * q w) (closedBall 0 R)),
      ∀ z : ℂ, ‖z‖ ≤ r₀ →
        let γ := ODE.globalSolution ((fun w ↦ (1 - w) ^ 2 * q w) ∘ TauCeti.radialRetraction R)
          (hv_lip.comp_radialRetraction (Real.sqrt_nonneg _)) z
        γ 0 = z ∧ (∀ t ∈ Icc 0 T, ‖γ t‖ < R) ∧
          (∀ t ∈ Icc 0 T, HasDerivAt γ ((1 - γ t) ^ 2 * q (γ t)) t) := by
  intro Cq R
  have hCq_nn : 0 ≤ Cq := by
    dsimp only [Cq]; linarith [(isCaratheodoryOnDisc_iff.mp hq).2 0 (mem_ball_self one_pos),
      abs_nonneg (q 0).im]
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _; have h1r₀ : 0 < 1 - r₀ ^ 2 := by nlinarith
  have hexp_pos : 0 < Real.exp (-Cq * T) := Real.exp_pos _
  have hexp_le1 : Real.exp (-Cq * T) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hRsq : R ^ 2 = 1 - Real.exp (-Cq * T) * (1 - r₀ ^ 2) / 2 := Real.sq_sqrt (by nlinarith)
  have hR1 : R < 1 := by nlinarith
  obtain ⟨K, hv_lip⟩ := exists_lipschitzOnWith_closedBall_of_differentiableOn
    ((((differentiableOn_const 1).sub differentiableOn_id).pow 2).mul
      (isCaratheodoryOnDisc_iff.mp hq).1) hR1
  refine ⟨hR0, hR1, K, hv_lip, fun z hz ↦ ?_⟩
  let v_cut := (fun w ↦ (1 - w) ^ 2 * q w) ∘ TauCeti.radialRetraction R
  let hv_cut := hv_lip.comp_radialRetraction hR0; let γ := ODE.globalSolution v_cut hv_cut z
  have hγ0 : γ 0 = z := ODE.globalSolution_zero v_cut hv_cut z
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun t ↦
    (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).continuousAt
  have hstay : ∀ t ∈ Icc 0 T, ‖γ t‖ < R := by
    by_contra hnot; push Not at hnot
    let B : Set ℝ := {t ∈ Icc 0 T | R ≤ ‖γ t‖}
    have hB_bdd : BddBelow B := ⟨0, fun _ ht ↦ ht.1.1⟩
    let t₀ : ℝ := sInf B
    have ht₀_mem : t₀ ∈ B :=
      (isClosed_Icc.inter (isClosed_le continuous_const hγ_cont.norm)).csInf_mem hnot hB_bdd
    have ht₀_pos : 0 < t₀ := lt_of_le_of_ne ht₀_mem.1.1 fun h0 ↦ by
      have := ht₀_mem.2; rw [← h0, hγ0] at this; nlinarith
    have hlt_before : ∀ s ∈ Ico 0 t₀, ‖γ s‖ < R := fun s hs ↦ by
      by_contra hge; push Not at hge
      linarith [hs.2, csInf_le hB_bdd ⟨⟨hs.1, hs.2.le.trans ht₀_mem.1.2⟩, hge⟩]
    have hγt₀_norm : ‖γ t₀‖ = R := le_antisymm
      (le_of_tendsto
        (hγ_cont.norm.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio t₀)))
        (by filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht₀_pos), self_mem_nhdsWithin] with s
              hs0 hs1; exact (hlt_before s ⟨le_of_lt hs0, hs1⟩).le)) ht₀_mem.2
    let E : ℝ → ℝ := fun s ↦ Real.exp (Cq * s) * (1 - ‖γ s‖ ^ 2)
    have hEd : ∀ s ∈ Ioo 0 t₀, HasDerivAt E (Real.exp (Cq * s) * (Cq * (1 - ‖γ s‖ ^ 2) -
        2 * (starRingEnd ℂ (γ s) * (1 - γ s) ^ 2 * q (γ s)).re)) s := fun s hs ↦ by
      have hdγ : HasDerivAt γ ((1 - γ s) ^ 2 * q (γ s)) s :=
        (ODE.hasDerivAt_globalSolution v_cut hv_cut z s).congr_deriv (by
          dsimp only [v_cut, Function.comp_apply]
          rw [TauCeti.radialRetraction_of_norm_le (hlt_before s ⟨hs.1.le, hs.2⟩).le])
      refine (((by simpa using ((hasDerivAt_id s).const_mul Cq).exp :
        HasDerivAt (fun r : ℝ ↦ Real.exp (Cq * r)) (Real.exp (Cq * s) * Cq) s).mul
        (hdγ.norm_sq.const_sub 1)).congr_deriv ?_)
      rw [Complex.inner, mul_comm ((1 - γ s) ^ 2 * q (γ s)),
        ← mul_assoc (starRingEnd ℂ (γ s))]
      ring
    have hle := monotoneOn_of_deriv_nonneg (f := E) (convex_Icc 0 t₀)
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        (continuous_const.sub (hγ_cont.norm.pow 2))).continuousOn)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; exact (hEd s hs).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hEd s hs).deriv]
        have hbd := re_conj_mul_one_sub_sq_mul_le hq
          (mem_ball_zero_iff.mpr ((hlt_before s ⟨hs.1.le, hs.2⟩).trans hR1))
        dsimp only [Cq] at *; nlinarith [Real.exp_pos (Cq * s)])
      ⟨le_rfl, ht₀_pos.le⟩ ⟨ht₀_pos.le, le_rfl⟩ ht₀_pos.le
    dsimp only [E] at hle; rw [mul_zero, Real.exp_zero, one_mul, hγ0, hγt₀_norm, hRsq] at hle
    have h1 : Real.exp (Cq * t₀) * (Real.exp (-Cq * T) * (1 - r₀ ^ 2) / 2) ≤ (1 - r₀ ^ 2) / 2 := by
      calc Real.exp (Cq * t₀) * (Real.exp (-Cq * T) * (1 - r₀ ^ 2) / 2)
          ≤ Real.exp (Cq * T) * (Real.exp (-Cq * T) * (1 - r₀ ^ 2) / 2) :=
            mul_le_mul_of_nonneg_right
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀_mem.1.2 hCq_nn)) (by positivity)
        _ = (Real.exp (Cq * T) * Real.exp (-(Cq * T))) * ((1 - r₀ ^ 2) / 2) := by ring_nf
        _ = (1 - r₀ ^ 2) / 2 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    nlinarith [norm_nonneg z]
  refine ⟨hγ0, hstay, fun t ht ↦ (ODE.hasDerivAt_globalSolution v_cut hv_cut z t).congr_deriv ?_⟩
  dsimp only [v_cut, Function.comp_apply]
  rw [TauCeti.radialRetraction_of_norm_le (hstay t ht).le]

private lemma isInfinitesimalGenerator_boundary_re_pos {q : ℂ → ℂ} (hq : IsCaratheodoryOnDisc q)
    (hpos : ∀ z ∈ ball (0 : ℂ) 1, 0 < (q z).re) :
    IsInfinitesimalGenerator (fun z : ℂ ↦ -(1 - z) ^ 2 * q z) := by
  have hq_ne : ∀ z ∈ ball (0 : ℂ) 1, q z ≠ 0 := fun z hz h0 ↦ by
    have := hpos z hz; rw [h0, zero_re] at this; exact lt_irrefl 0 this
  have h1z_ne : ∀ z ∈ ball (0 : ℂ) 1, 1 - z ≠ 0 := fun _ hz ↦
    (isUnit_one_sub_of_norm_lt_one (mem_ball_zero_iff.mp hz)).ne_zero
  let g : ℂ → ℂ := fun u ↦ ((1 - u) ^ 2 * q u)⁻¹
  have hg_diff : DifferentiableOn ℂ g (ball 0 1) :=
    ((((differentiableOn_const 1).sub differentiableOn_id).pow 2).mul
      (isCaratheodoryOnDisc_iff.mp hq).1).inv fun u hu ↦
      mul_ne_zero (pow_ne_zero 2 (h1z_ne u hu)) (hq_ne u hu)
  let σ : ℂ → ℂ := fun z ↦ Complex.wedgeIntegral 0 z g
  have hσ_deriv : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt σ (g z) z := fun _ hz ↦
    hg_diff.isConservativeOn.hasDerivAt_wedgeIntegral hg_diff.continuousOn hz
  have hσ_diff : DifferentiableOn ℂ σ (ball 0 1) := fun z hz ↦
    (hσ_deriv z hz).differentiableAt.differentiableWithinAt
  have hσ_inj : InjOn σ (ball 0 1) := by
    let H : Set ℂ := {w : ℂ | 0 < w.re}
    have hH_conv : Convex ℝ H := fun _ hw₁ _ hw₂ a b ha hb hab ↦ by
      simp only [H, Set.mem_ofPred_eq, add_re, Complex.real_smul, re_ofReal_mul] at hw₁ hw₂ ⊢
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_add] at hab; subst hab; nlinarith
      · nlinarith
    let Cinv : ℂ → ℂ := fun w ↦ (w - 1) / (w + 1)
    have hσC_inj : InjOn (σ ∘ Cinv) H :=
      hH_conv.injOn_of_re_mul_deriv_pos (1 : ℂ) fun w (hw : 0 < w.re) ↦ by
        have hw_ne := add_one_ne_zero_of_re_pos hw
        have hmem := invCayley_mem_ball hw
        have hval : g (Cinv w) * (2 / (w + 1) ^ 2) = (2 * q (Cinv w))⁻¹ := by
          dsimp only [g]
          rw [show 1 - Cinv w = 2 / (w + 1) by dsimp only [Cinv]; field_simp [hw_ne]; ring]
          have := hq_ne _ hmem; field_simp [hw_ne, this]
        rw [one_mul, ((hσ_deriv _ hmem).comp w (hasDerivAt_invCayley hw)).deriv, hval,
          RCLike.re_to_complex, inv_re]
        exact div_pos (by simpa using hpos _ hmem)
          (Complex.normSq_pos.mpr (mul_ne_zero two_ne_zero (hq_ne _ hmem)))
    intro z₁ hz₁ z₂ hz₂ heq
    have hCeq := hσC_inj (re_cayley_pos hz₁) (re_cayley_pos hz₂) (by
      simp only [Function.comp_apply, Cinv, invCayley_cayley hz₁, invCayley_cayley hz₂]; exact heq)
    rw [← invCayley_cayley hz₁, ← invCayley_cayley hz₂, hCeq]
  refine isInfinitesimalGenerator_of_linearizer_ode (v := fun w ↦ (1 - w) ^ 2 * q w)
    (A := fun t u ↦ u + (t : ℂ))
    ((((differentiableOn_const 1).sub differentiableOn_id).pow 2).neg.mul
      (isCaratheodoryOnDisc_iff.mp hq).1)
    (fun _ _ ↦ by ring) hσ_diff hσ_inj (fun _ _ ↦ hσ_diff.add (differentiableOn_const _))
    (fun _ ↦ by simp) (fun _ _ _ _ _ ↦ by push_cast; ring) fun r₀ hr₀0 hr₀1 T hT ↦ ?_
  obtain ⟨hR0, hR1, K, hv_lip, hode⟩ := exists_boundary_ode_on_Icc hq hr₀0 hr₀1 hT
  refine ⟨_, hR0, hR1, K, hv_lip, fun z hz t ht ↦ ?_⟩
  obtain ⟨hγ0, hstay, hderiv⟩ := hode z hz
  let γ := ODE.globalSolution ((fun w ↦ (1 - w) ^ 2 * q w) ∘ TauCeti.radialRetraction _)
    (hv_lip.comp_radialRetraction hR0) z
  have hmem : ∀ s ∈ Icc 0 T, γ s ∈ ball 0 1 :=
    fun s hs ↦ mem_ball_zero_iff.mpr ((hstay s hs).trans hR1)
  refine ⟨hmem t ht, hderiv t ht, ?_⟩
  by_cases h0T : T = 0
  · subst h0T; have ht0 : t = 0 := le_antisymm ht.2 ht.1; subst ht0; rw [hγ0]; simp
  · let F : ℝ → ℂ := fun s ↦ σ (γ s) - (s : ℂ)
    have hFd : ∀ s ∈ Icc 0 T, HasDerivAt F 0 s := fun s hs ↦ by
      refine (((hσ_deriv (γ s) (hmem s hs)).scomp s (hderiv s hs)).sub
        (hasDerivAt_id s).ofReal_comp).congr_deriv ?_
      rw [smul_eq_mul]; dsimp only [g, γ]
      have hne := mul_ne_zero (pow_ne_zero 2 (h1z_ne _ (hmem s hs))) (hq_ne _ (hmem s hs))
      dsimp only [γ] at hne; rw [mul_inv_cancel₀ hne]; simp
    have hFt : F t = F 0 :=
      (convex_Icc (0 : ℝ) T).is_const_of_fderivWithin_eq_zero
        (fun s hs ↦ (hFd s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ((hFd s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
          (uniqueDiffOn_Icc (lt_of_le_of_ne hT (Ne.symm h0T)) s hs) ▸ by simp) ht ⟨le_rfl, hT⟩
    dsimp only [F, γ] at hFt; rw [hγ0, ofReal_zero, sub_zero] at hFt; exact eq_add_of_sub_eq hFt

private lemma isInfinitesimalGenerator_of_hasBerksonPortaRepr_boundary {f : ℂ → ℂ} {τ : ℂ}
    {q : ℂ → ℂ} (hBP : HasBerksonPortaRepr f τ q) (hτ : ‖τ‖ = 1) :
    IsInfinitesimalGenerator f := by
  let q₁ : ℂ → ℂ := fun w ↦ q (τ * w)
  have hq₁ : IsCaratheodoryOnDisc q₁ := hBP.isCaratheodoryOnDisc.comp_mapsTo
    (differentiableOn_id.const_mul τ) fun w hw ↦ by
      rw [mem_ball_zero_iff, norm_mul, hτ, one_mul]; exact mem_ball_zero_iff.mp hw
  obtain ⟨ψ, hψ⟩ : ∃ ψ, IsInfinitesimalGeneratorOf (fun w ↦ -(1 - w) ^ 2 * q₁ w) ψ := by
    rcases hq₁.re_pos_or_eq_im_mul_I with hpos | ⟨b, hb⟩
    · exact isInfinitesimalGenerator_iff.mp (isInfinitesimalGenerator_boundary_re_pos hq₁ hpos)
    · obtain ⟨ψ, hψ⟩ := isInfinitesimalGenerator_iff.mp
        (isInfinitesimalGenerator_parabolic_const_I b)
      exact ⟨ψ, isInfinitesimalGeneratorOf_congr_left hψ fun w hw ↦ by rw [hb w hw]⟩
  refine isInfinitesimalGenerator_iff.mpr ⟨_, isInfinitesimalGeneratorOf_congr_left
    (isInfinitesimalGeneratorOf_rotate hτ hψ) fun z hz ↦ ?_⟩
  have hτ_mul : τ * starRingEnd ℂ τ = 1 := by rw [mul_conj', hτ]; norm_num
  rw [hBP.apply_eq hz]; dsimp only [q₁]
  rw [show τ * (starRingEnd ℂ τ * z) = z by rw [← mul_assoc, hτ_mul, one_mul]]
  calc τ * (-(1 - starRingEnd ℂ τ * z) ^ 2 * q z)
      = -(τ - (τ * starRingEnd ℂ τ) * z) * (1 - z * starRingEnd ℂ τ) * q z := by ring
    _ = (z - τ) * (1 - z * starRingEnd ℂ τ) * q z := by rw [hτ_mul]; ring

end ReverseBoundary

/-! ### Full unrestricted Berkson–Porta characterization -/

section MainTheorems

/-- **Berkson–Porta existence.** Every infinitesimal generator on `Metric.ball (0 : ℂ) 1` admits a
Berkson–Porta representation with Denjoy–Wolff point `τ ∈ Metric.closedBall (0 : ℂ) 1` and
Carathéodory factor `q`. -/
theorem IsInfinitesimalGenerator.exists_hasBerksonPortaRepr {f : ℂ → ℂ}
    (hf : IsInfinitesimalGenerator f) : ∃ τ q, HasBerksonPortaRepr f τ q := by
  obtain ⟨φ, hφ⟩ := isInfinitesimalGenerator_iff.mp hf
  exact exists_hasBerksonPortaRepr_of_isInfinitesimalGeneratorOf hφ.differentiableOn hφ

/-- **Berkson–Porta sufficiency.** Every function admitting a Berkson–Porta representation on
`Metric.ball (0 : ℂ) 1` (at any interior or boundary Denjoy–Wolff point
`τ ∈ Metric.closedBall (0 : ℂ) 1` and any Carathéodory factor `q`, including degenerate cases) is
an infinitesimal generator on `Metric.ball (0 : ℂ) 1`. -/
theorem HasBerksonPortaRepr.isInfinitesimalGenerator {f : ℂ → ℂ} {τ : ℂ} {q : ℂ → ℂ}
    (h : HasBerksonPortaRepr f τ q) : IsInfinitesimalGenerator f := by
  rcases (mem_closedBall_zero_iff.mp h.tau_mem_closedBall).lt_or_eq with hlt | heq
  · exact isInfinitesimalGenerator_of_hasBerksonPortaRepr_interior h hlt
  · exact isInfinitesimalGenerator_of_hasBerksonPortaRepr_boundary h heq

/-- **Full unrestricted Berkson–Porta characterization.** A holomorphic function `f` on
`Metric.ball (0 : ℂ) 1` is an infinitesimal generator if and only if there exist a Denjoy–Wolff
point `τ ∈ Metric.closedBall (0 : ℂ) 1` and a Carathéodory function `q` such that
`HasBerksonPortaRepr f τ q`. -/
theorem isInfinitesimalGenerator_iff_exists_hasBerksonPortaRepr {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.ball (0 : ℂ) 1)) :
    IsInfinitesimalGenerator f ↔ ∃ τ q, HasBerksonPortaRepr f τ q :=
  ⟨fun h ↦ let ⟨_, hφ⟩ := isInfinitesimalGenerator_iff.mp h
      exists_hasBerksonPortaRepr_of_isInfinitesimalGeneratorOf hf hφ,
    fun ⟨_, _, h⟩ ↦ h.isInfinitesimalGenerator⟩

end MainTheorems

end Complex
