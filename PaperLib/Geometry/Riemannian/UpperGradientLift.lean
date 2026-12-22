module

public import PaperLib.Geometry.Riemannian.UpperGradientChart

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.Analysis.Sobolev.W1p.Density
import TauCeti.Geometry.Manifold.ContMDiff.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.ChartCutoff
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Local `W^{1,p}` Assembly and the Converse `N^{1,p} → W^{1,p}` Construction

This module constructs global `C¹` approximations and manifold weak `W^{1,p}` gradients from
`p`-weak upper gradients (`1 ≤ p`) on compact boundaryless `C¹` Riemannian manifolds, proving the
converse direction `N^{1,p}(M) → W^{1,p}(M)` together with the almost-everywhere bound
`‖g x‖ₑ ≤ h_m x`.

## Main declarations

* `RiemannianManifold.liftChartGrad`, `RiemannianManifold.inner_liftChartGrad`,
  `RiemannianManifold.inner_liftChartGrad_chartEuclidDeriv`,
  `RiemannianManifold.mgradient_eq_liftChartGrad`: lifting Euclidean chart gradients to
  Riemannian tangent vectors via the Riesz dual of `chartEuclidDerivInv`.
* `RiemannianManifold.exists_c1_chartBall_partitionOfUnity`: finite `C¹` partition of unity
  subordinate to chart balls with compactly contained doubles.
* `RiemannianManifold.exists_hasWeakMGradientLp_and_le_ae_of_isWeakUpperGradient`: given
  `u ∈ L^p(M)` with a measurable `L^p` `p`-weak upper gradient `h_m` (`1 ≤ p`), constructs a
  manifold weak `W^{1,p}` gradient `g` of `u` satisfying `‖g x‖ₑ ≤ h_m x` almost everywhere.

## References

* Brian Allen, Edward Bryden, *Exploring a modification of dp convergence*, arXiv:2311.13450
  (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter MeasureTheory Metric Module Set TopologicalSpace Topology TauCeti.Manifold
  RiemannianManifold
open scoped ContDiff ENNReal Gradient InnerProductSpace Manifold NNReal

namespace RiemannianManifold

/-! ### 1. Lifting Euclidean chart gradients to Riemannian tangent vectors -/

section LiftChartGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- Lifts a Euclidean vector `ξ` at `z` in the chart around `α` to a tangent vector at
`chartEuclidParam α z` representing the linear functional `w ↦ ⟪ξ, chartEuclidDerivInv α z w⟫`. -/
def liftChartGrad (α : M) (z ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    TangentSpace I (chartEuclidParam (I := I) α z) :=
  (InnerProductSpace.toDual ℝ (TangentSpace I (chartEuclidParam (I := I) α z))).symm
    ((innerSL ℝ ξ).comp (chartEuclidDerivInv (I := I) α z))

/-- Unfolding lemma for `liftChartGrad`. -/
theorem liftChartGrad_def (α : M) (z ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    liftChartGrad (I := I) α z ξ =
      (InnerProductSpace.toDual ℝ (TangentSpace I (chartEuclidParam (I := I) α z))).symm
        ((innerSL ℝ ξ).comp (chartEuclidDerivInv (I := I) α z)) := by
  rfl

/-- Characterizing inner-product identity for `liftChartGrad`. -/
theorem inner_liftChartGrad (α : M) (z ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    (w : TangentSpace I (chartEuclidParam (I := I) α z)) :
    inner ℝ (liftChartGrad (I := I) α z ξ) w =
      inner ℝ ξ (chartEuclidDerivInv (I := I) α z w) := by
  simp only [liftChartGrad, InnerProductSpace.toDual_symm_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply]

/-- Pairing `liftChartGrad α z ξ` against a pushforward vector `chartEuclidDeriv α z v` recovers
the Euclidean inner product `⟪ξ, v⟫`. -/
theorem inner_liftChartGrad_chartEuclidDeriv [I.Boundaryless] [IsManifold I 1 M] (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ chartEuclidTarget (I := I) α)
    (ξ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    inner ℝ (liftChartGrad (I := I) α z ξ) (chartEuclidDeriv (I := I) α z v) = inner ℝ ξ v := by
  rw [inner_liftChartGrad, (chartEuclidDeriv_inv (I := I) α hz).2 v]

private lemma liftChartGrad_sub (α : M) (z ξ₁ ξ₂ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :
    liftChartGrad (I := I) α z (ξ₁ - ξ₂) =
      liftChartGrad (I := I) α z ξ₁ - liftChartGrad (I := I) α z ξ₂ := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_sub_left, inner_liftChartGrad, inner_liftChartGrad, inner_liftChartGrad, inner_sub_left]

private lemma norm_liftChartGrad_le (α : M) (z ξ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
    {C : ℝ} (hC : 0 ≤ C) (hinv : ∀ w, ‖chartEuclidDerivInv (I := I) α z w‖ ≤ C * ‖w‖) :
    ‖liftChartGrad (I := I) α z ξ‖ ≤ C * ‖ξ‖ := by
  let w := liftChartGrad (I := I) α z ξ
  rcases eq_or_ne ‖w‖ 0 with h0 | hne
  · change ‖w‖ ≤ _; rw [h0]; positivity
  · have hpos : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne)
    have hsq : ‖w‖ * ‖w‖ ≤ (C * ‖ξ‖) * ‖w‖ := by
      calc ‖w‖ * ‖w‖ = inner ℝ w w := by rw [real_inner_self_eq_norm_sq, sq]
        _ = inner ℝ ξ (chartEuclidDerivInv (I := I) α z w) := inner_liftChartGrad (I := I) α z ξ w
        _ ≤ ‖ξ‖ * ‖chartEuclidDerivInv (I := I) α z w‖ := real_inner_le_norm _ _
        _ ≤ ‖ξ‖ * (C * ‖w‖) := mul_le_mul_of_nonneg_left (hinv w) (norm_nonneg _)
        _ = (C * ‖ξ‖) * ‖w‖ := by ring
    exact le_of_mul_le_mul_right hsq hpos

/-- For any function `f : M → ℝ` differentiable at `chartEuclidParam α z`, its Riemannian gradient
equals the lift of the Euclidean gradient of `f ∘ chartEuclidParam α` at `z`. -/
theorem mgradient_eq_liftChartGrad [I.Boundaryless] [IsManifold I 1 M] (α : M)
    {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} (hz : z ∈ chartEuclidTarget (I := I) α)
    {f : M → ℝ} (hf : MDifferentiableAt I 𝓘(ℝ) f (chartEuclidParam (I := I) α z)) :
    mgradient I f (chartEuclidParam (I := I) α z) =
      liftChartGrad (I := I) α z (∇ (f ∘ chartEuclidParam (I := I) α) z) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hΦ_diff : MDifferentiableAt 𝓘(ℝ, F) I (chartEuclidParam (I := I) α) z :=
    ((contMDiffOn_chartEuclidParam (I := I) α).contMDiffAt
      ((isOpen_chartEuclidTarget (I := I) α).mem_nhds hz)).mdifferentiableAt one_ne_zero
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [inner_mgradient, inner_liftChartGrad]
  let v := chartEuclidDerivInv (I := I) α z w
  have hv : chartEuclidDeriv (I := I) α z v = w := (chartEuclidDeriv_inv (I := I) α hz).1 w
  have hcomp := hf.hasMFDerivAt.comp z hΦ_diff.hasMFDerivAt
  have hfd : fderiv ℝ (f ∘ chartEuclidParam (I := I) α) z v =
      mvfderiv I f (chartEuclidParam (I := I) α z) w := by
    have h1 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ chartEuclidParam (I := I) α) z v =
        fderiv ℝ (f ∘ chartEuclidParam (I := I) α) z v := by
      rw [mfderiv_eq_fderiv]; rfl
    have h2 : mfderiv 𝓘(ℝ, F) 𝓘(ℝ) (f ∘ chartEuclidParam (I := I) α) z v =
        mfderiv I 𝓘(ℝ) f (chartEuclidParam (I := I) α z)
          (mfderiv 𝓘(ℝ, F) I (chartEuclidParam (I := I) α) z v) :=
      congrArg (fun L ↦ L v) hcomp.mfderiv
    have hv' : mfderiv 𝓘(ℝ, F) I (chartEuclidParam (I := I) α) z v = w := by
      rwa [chartEuclidDeriv_def] at hv
    rw [← h1, h2, hv']
    rfl
  rw [← hfd]; exact (InnerProductSpace.toDual_symm_apply).symm

end LiftChartGrad

/-! ### 2. `C¹` chart-ball partition of unity -/

section PartitionOfUnity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [CompactSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I 1 M]

/-- Every compact boundaryless `C¹` manifold admits a finite `C¹` partition of unity subordinate to
Euclidean chart balls whose doubles have compact closures inside the corresponding chart targets. -/
theorem exists_c1_chartBall_partitionOfUnity :
    ∃ (N : ℕ) (α : Fin N → M) (z₀ : Fin N → EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
      (r : Fin N → ℝ) (χ : Fin N → M → ℝ),
      (∀ j, 0 < r j) ∧
      (∀ j, closure (Metric.ball (z₀ j) (2 * r j)) ⊆ chartEuclidTarget (I := I) (α j)) ∧
      (∀ j, ContMDiff I 𝓘(ℝ) 1 (χ j)) ∧
      (∀ j x, 0 ≤ χ j x) ∧
      (∀ x, ∑ j, χ j x = 1) ∧
      (∀ j, tsupport (χ j) ⊆
        chartEuclidParam (I := I) (α j) '' Metric.closedBall (z₀ j) (3 * r j / 4)) := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hloc (x : M) : ∃ r > 0,
      closure (Metric.ball (chartEuclidCoord (I := I) x x) (2 * r)) ⊆
        chartEuclidTarget (I := I) x := by
    have hmem : chartEuclidCoord (I := I) x x ∈ chartEuclidTarget (I := I) x := by
      rw [chartEuclidTarget_def, mem_preimage, chartEuclidCoord_def,
        (chartEuclidEquiv E).symm_apply_apply]
      exact mem_extChartAt_target x
    obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (isOpen_chartEuclidTarget (I := I) x) _ hmem
    refine ⟨ε / 4, by positivity, ?_⟩
    exact (closure_minimal ball_subset_closedBall isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith)).trans hsub)
  choose rx hrx_pos hrx_sub using hloc
  let U (x : M) : Set M :=
    (extChartAt I x).source ∩
      chartEuclidCoord (I := I) x ⁻¹' Metric.ball (chartEuclidCoord (I := I) x x) (rx x / 2)
  have hU_open (x : M) : IsOpen (U x) := by
    have hU_eq : U x = (extChartAt I x).source ∩
        (extChartAt I x) ⁻¹' ((chartEuclidEquiv E) ⁻¹'
          Metric.ball (chartEuclidCoord (I := I) x x) (rx x / 2)) := by
      ext y; simp only [U, mem_inter_iff, mem_preimage, chartEuclidCoord_def]
    rw [hU_eq]
    exact isOpen_extChartAt_preimage' x (isOpen_ball.preimage (chartEuclidEquiv E).continuous)
  have hU_cov : (Set.univ : Set M) ⊆ ⋃ x : M, U x := fun x _ ↦
    Set.mem_iUnion.2 ⟨x, mem_extChartAt_source x, Metric.mem_ball_self (by linarith [hrx_pos x])⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cov
  let N := s.card
  let e : Fin N ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let α : Fin N → M := fun j ↦ (e j).val
  let z₀ : Fin N → F := fun j ↦ chartEuclidCoord (I := I) (α j) (α j)
  let r : Fin N → ℝ := fun j ↦ rx (α j)
  have hψ (j : Fin N) : ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ ∧ (∀ x, 0 ≤ ψ x) ∧
      (∀ x ∈ U (α j), ψ x = 1) ∧
      tsupport ψ ⊆ chartEuclidParam (I := I) (α j) '' Metric.closedBall (z₀ j) (3 * r j / 4) := by
    let b : ContDiffBump (z₀ j) := ⟨r j / 2, 3 * r j / 4, by linarith [hrx_pos (α j)],
      by linarith [hrx_pos (α j)]⟩
    let w : E → ℝ := fun y ↦ b (chartEuclidEquiv E y)
    have hw_c : ContDiff ℝ (1 : WithTop ℕ∞) w :=
      (b.contDiff (n := (1 : ℕ∞))).comp (chartEuclidEquiv E).contDiff
    have hts_w : tsupport w ⊆
        (chartEuclidEquiv E).symm '' Metric.closedBall (z₀ j) (3 * r j / 4) := by
      refine closure_minimal (fun y hy ↦ ?_)
        (((isCompact_closedBall _ _).image (chartEuclidEquiv E).symm.continuous).isClosed)
      have hmem : chartEuclidEquiv E y ∈ Metric.closedBall (z₀ j) (3 * r j / 4) := by
        have := subset_tsupport b (by simpa [w] using hy)
        rwa [b.tsupport_eq] at this
      exact ⟨chartEuclidEquiv E y, hmem, (chartEuclidEquiv E).symm_apply_apply y⟩
    have hw_cpt : HasCompactSupport w :=
      ((isCompact_closedBall _ _).image (chartEuclidEquiv E).symm.continuous).of_isClosed_subset
        (isClosed_tsupport w) hts_w
    have hw_sub : tsupport w ⊆ (extChartAt I (α j)).target :=
      hts_w.trans fun y ⟨z, hz, hzy⟩ ↦ by
        have hz_t := hrx_sub (α j) (subset_closure (Metric.closedBall_subset_ball
          (by linarith [hrx_pos (α j)]) hz))
        rw [chartEuclidTarget_def, mem_preimage] at hz_t
        exact hzy ▸ hz_t
    obtain ⟨ψ, hψ_c1, _, hψ_supp, hψ_eq⟩ :=
      TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) hw_c hw_cpt hw_sub
    refine ⟨ψ, hψ_c1, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · by_cases hmem : x ∈ (extChartAt I (α j)).source
      · have hval := hψ_eq (extChartAt I (α j) x) ((extChartAt I (α j)).map_source hmem)
        rw [(extChartAt I (α j)).left_inv hmem] at hval
        rw [hval]; exact b.nonneg
      · have hnt : x ∉ tsupport ψ := fun ht ↦ by
          obtain ⟨y, hy, rfl⟩ := hψ_supp ht
          exact hmem ((extChartAt I (α j)).map_target (hw_sub hy))
        rw [image_eq_zero_of_notMem_tsupport hnt]
    · have hval := hψ_eq (extChartAt I (α j) x) ((extChartAt I (α j)).map_source hx.1)
      rw [(extChartAt I (α j)).left_inv hx.1] at hval
      rw [hval]
      have hx2 : chartEuclidEquiv E (extChartAt I (α j) x) ∈
          Metric.ball (z₀ j) (r j / 2) := by
        have hmem : chartEuclidCoord (I := I) (α j) x ∈ Metric.ball (z₀ j) (r j / 2) := hx.2
        rwa [chartEuclidCoord_def (I := I) (α j) x] at hmem
      exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hx2)
    · refine hψ_supp.trans fun x ⟨y, hy, hxy⟩ ↦ ?_
      obtain ⟨z, hz, rfl⟩ := hts_w hy
      refine ⟨z, hz, ?_⟩
      rwa [chartEuclidParam_def]
  choose ψ hψ_c1 hψ_nn hψ_one hψ_supp using hψ
  let S : M → ℝ := fun x ↦ ∑ j, ψ j x
  have hS_pos : ∀ x, 0 < S x := fun x ↦ by
    obtain ⟨a, has, hxa⟩ := Set.mem_iUnion₂.1 (hs (Set.mem_univ x))
    let j : Fin N := e.symm ⟨a, has⟩
    have hj : α j = a := congrArg Subtype.val (e.apply_symm_apply ⟨a, has⟩)
    calc (0 : ℝ) < 1 := one_pos
      _ = ψ j x := (hψ_one j x (hj ▸ hxa)).symm
      _ ≤ S x := Finset.single_le_sum (fun i _ ↦ hψ_nn i x) (Finset.mem_univ j)
  have hS_c1 : ContMDiff I 𝓘(ℝ) 1 S := by
    have hsum : ∀ t : Finset (Fin N), ContMDiff I 𝓘(ℝ) 1 (fun x ↦ ∑ j ∈ t, ψ j x) := fun t ↦
      Finset.induction_on t (by simpa using contMDiff_const) fun a t hat ih ↦ by
        have heq : (fun x ↦ ∑ j ∈ insert a t, ψ j x) = ψ a + fun x ↦ ∑ j ∈ t, ψ j x :=
          funext fun x ↦ Finset.sum_insert hat
        rw [heq]
        exact (hψ_c1 a).add ih
    exact hsum Finset.univ
  let χ : Fin N → M → ℝ := fun j x ↦ ψ j x / S x
  refine ⟨N, α, z₀, r, χ, fun j ↦ hrx_pos (α j), fun j ↦ hrx_sub (α j),
    fun j ↦ show ContMDiff I 𝓘(ℝ) 1 (ψ j / S) from
      (hψ_c1 j).div₀ hS_c1 fun x ↦ (hS_pos x).ne',
    fun j x ↦ div_nonneg (hψ_nn j x) (hS_pos x).le,
    fun x ↦ by simp only [χ, ← Finset.sum_div]; exact div_self (hS_pos x).ne', fun j ↦ ?_⟩
  refine (closure_mono fun x hx ↦ ?_).trans (hψ_supp j)
  exact Function.mem_support.2 fun h0 ↦ Function.mem_support.1 hx (by simp [χ, h0])

end PartitionOfUnity

/-! ### 3. Local `W^{1,p}` assembly and global `N^{1,p} → W^{1,p}` construction -/

section NewtonToW1p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

private lemma chartBall_exists_w1p_and_bound {p : ℝ} (hp : 1 ≤ p) {u : M → ℝ}
    (hu_lp : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M))
    {h_m : M → ℝ≥0∞} (hhm_meas : Measurable h_m)
    (hhm_lp : ∫⁻ x, h_m x ^ p ∂(TauCeti.riemannianVolume I M) < ⊤)
    (hhm_wug : IsWeakUpperGradient p (TauCeti.riemannianVolume I M) u h_m)
    (α : M) {z₀ : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))} {r : ℝ} (hr : 0 < r)
    (hball : closure (Metric.ball z₀ (2 * r)) ⊆ chartEuclidTarget (I := I) α) :
    let Ω : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) := ⟨Metric.ball z₀ r, isOpen_ball⟩
    have : Fact (1 ≤ ENNReal.ofReal p) :=
      ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
    ∃ (U : TauCeti.W1p volume Ω (ENNReal.ofReal p)),
      TauCeti.W1p.value U =ᵐ[volume.restrict
        (Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))]
        (fun z ↦ u (chartEuclidParam (I := I) α z)) ∧
      ∀ᵐ z ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))),
        ‖liftChartGrad (I := I) α z (TauCeti.W1p.gradient U z)‖ₑ ≤
          h_m (chartEuclidParam (I := I) α z) := by
  intro Ω
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  let Φ := chartEuclidParam (I := I) α
  let u_loc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ := fun z ↦ u (Φ z)
  let b := EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ
  have hwi : ∀ i, ∃ w : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ,
      MemLp w (ENNReal.ofReal p) (volume.restrict (Ω : Set _)) ∧
      TauCeti.HasWeakLineDerivOn volume Ω u_loc w (b i) ∧
      ∀ᵐ z ∂(volume.restrict (Ω : Set _)),
        ‖w z‖ₑ ≤ h_m (Φ z) * ‖chartEuclidDeriv (I := I) α z (b i)‖ₑ := fun i ↦
    chartBall_weakLineDeriv_of_isWeakUpperGradient (I := I) hp hu_lp hhm_meas hhm_lp hhm_wug
      α hr hball (b.orthonormal.1 i)
  choose wi hwi_lp hwi_wk _ using hwi
  let grad_loc : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := fun z ↦ ∑ i, wi i z • b i
  have hgrad_lp : MemLp grad_loc (ENNReal.ofReal p) (volume.restrict (Ω : Set _)) := by
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        MemLp (fun z ↦ ∑ i ∈ s, wi i z • b i) (ENNReal.ofReal p) (volume.restrict (Ω : Set _)) :=
      fun s ↦ Finset.induction_on s (by simp only [Finset.sum_empty]; exact MemLp.zero)
        fun a s has ih ↦ by
        have heq : (fun z ↦ ∑ i ∈ insert a s, wi i z • b i) =
            (fun z ↦ wi a z • b a) + fun z ↦ ∑ i ∈ s, wi i z • b i :=
          funext fun z ↦ Finset.sum_insert has
        rw [heq]
        have ha_lp : MemLp (fun z ↦ wi a z • b a) (ENNReal.ofReal p)
            (volume.restrict (Ω : Set _)) :=
          (ContinuousLinearMap.toSpanSingleton ℝ (b a)).comp_memLp' (hwi_lp a)
        exact ha_lp.add ih
    exact hsum Finset.univ
  have hu_loc_loc : LocallyIntegrableOn u_loc (Ω : Set _) volume := by
    by_cases hn : 0 < Module.finrank ℝ E
    · exact (hwi_wk ⟨0, hn⟩).locallyIntegrableOn
    · have h0 : Module.finrank ℝ E = 0 := Nat.eq_zero_of_not_pos hn
      have : Subsingleton (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
        Module.finrank_zero_iff.1 (by rw [finrank_euclideanSpace_fin, h0])
      exact (continuous_of_discreteTopology (f := u_loc)).continuousOn.locallyIntegrableOn
        isOpen_ball.measurableSet
  have hD_wk : TauCeti.HasWeakFDerivOn volume Ω u_loc (fun z ↦ innerSL ℝ (grad_loc z)) := by
    refine b.toBasis.hasWeakFDerivOn_of_forall hu_loc_loc fun i ↦ ?_
    have heq : (fun z ↦ innerSL ℝ (grad_loc z) (b.toBasis i)) = wi i := funext fun z ↦ by
      simp only [grad_loc, innerSL_apply_apply, OrthonormalBasis.coe_toBasis, sum_inner,
        inner_smul_left, conj_trivial, orthonormal_iff_ite.1 b.orthonormal, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact heq ▸ hwi_wk i
  have hD_lp : MemLp (fun z ↦ innerSL ℝ (grad_loc z)) (ENNReal.ofReal p)
      (volume.restrict (Ω : Set _)) :=
    hgrad_lp.of_le ((InnerProductSpace.toDual ℝ _).continuous.comp_aestronglyMeasurable
      hgrad_lp.aestronglyMeasurable) (Eventually.of_forall fun z ↦ by simp)
  have hu_loc_lp : MemLp u_loc (ENNReal.ofReal p) (volume.restrict (Ω : Set _)) := by
    have hp0 : 0 < p := zero_lt_one.trans_le hp
    have h2r_cpt : IsCompact (closure (Metric.ball z₀ (2 * r))) :=
      (isCompact_closedBall z₀ (2 * r)).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    obtain ⟨m_ρ, hm_ρ, _, _, _, _, _, _, hρ_bd, _, _⟩ :=
      exists_chartEuclidParam_bounds (I := I) α h2r_cpt hball
    have h2r_t : Metric.ball z₀ (2 * r) ⊆ chartEuclidTarget (I := I) α :=
      subset_closure.trans hball
    have hr_sub : Metric.ball z₀ r ⊆ Metric.ball z₀ (2 * r) := Metric.ball_subset_ball (by linarith)
    have haesm : AEStronglyMeasurable u_loc (volume.restrict (Metric.ball z₀ r)) := by
      have hΦ_m : AEMeasurable Φ (volume.restrict (Metric.ball z₀ r)) :=
        ((contMDiffOn_chartEuclidParam (I := I) α).continuousOn.mono
          (hr_sub.trans h2r_t)).aemeasurable isOpen_ball.measurableSet
      exact (hu_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable.comp_aemeasurable
        hΦ_m).aestronglyMeasurable.congr (ae_eq_symm (ae_restrict_of_ae_restrict_of_subset hr_sub
          (ae_chartEuclidParam_of_ae (I := I) α isOpen_ball
            h2r_cpt hball hu_lp.aestronglyMeasurable.ae_eq_mk)))
    change MemLp u_loc (ENNReal.ofReal p) (volume.restrict (Metric.ball z₀ r))
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top haesm, ENNReal.toReal_ofReal hp0.le]
    have hfin := hu_lp.eLpNorm_lt_top
    rw [eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hu_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp0.le] at hfin
    exact (lintegral_mono_set hr_sub).trans_lt
      ((setLIntegral_chartEuclidParam_le (I := I) α isOpen_ball.measurableSet h2r_t hm_ρ
        (fun z hz ↦ (hρ_bd z (subset_closure hz)).1) (fun x ↦ ‖u x‖ₑ ^ p)).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin))
  obtain ⟨U, hU_val, hU_grad⟩ :=
    TauCeti.W1p.exists_value_gradient_ae_eq_of_hasWeakFDerivOn hu_loc_lp hD_lp hD_wk
  have hU_grad' : TauCeti.W1p.gradient U =ᵐ[volume.restrict (Ω : Set _)] grad_loc := by
    filter_upwards [hU_grad] with z hz
    refine ext_inner_right ℝ fun v ↦ ?_
    rw [hz, InnerProductSpace.toDual_symm_apply, innerSL_apply_apply]
  refine ⟨U, hU_val, ?_⟩
  obtain ⟨D, hD_cnt, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
  have hv_ae : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
      ∀ᵐ z ∂(volume.restrict (Ω : Set _)),
        ‖inner ℝ (grad_loc z) v‖ₑ ≤ h_m (Φ z) * ‖chartEuclidDeriv (I := I) α z v‖ₑ := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hvne
    · exact Eventually.of_forall fun z ↦ by simp
    · have hnv : 0 < ‖v‖ := norm_pos_iff.2 hvne
      let e : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := ‖v‖⁻¹ • v
      have he : ‖e‖ = 1 := by simp [e, norm_smul, inv_mul_cancel₀ hnv.ne']
      obtain ⟨w_e, _, hwe_wk, hwe_bd⟩ :=
        chartBall_weakLineDeriv_of_isWeakUpperGradient (I := I) hp hu_lp hhm_meas hhm_lp hhm_wug
          α hr hball he
      have hae_eq := (hD_wk.hasWeakLineDerivOn e).ae_eq hwe_wk
      filter_upwards [hae_eq, hwe_bd] with z hze hzb
      have hv_eq : v = ‖v‖ • e := by simp [e, smul_smul, mul_inv_cancel₀ hnv.ne']
      rw [hv_eq, real_inner_smul_right, map_smul, eNorm_mul, eNorm_smul, mul_left_comm]
      simp only [innerSL_apply_apply] at hze
      exact mul_le_mul_right (hze.symm ▸ hzb) _
  have hall : ∀ᵐ z ∂(volume.restrict (Ω : Set _)), ∀ v ∈ D,
      ‖inner ℝ (grad_loc z) v‖ₑ ≤ h_m (Φ z) * ‖chartEuclidDeriv (I := I) α z v‖ₑ := by
    have : Countable D := hD_cnt.to_subtype
    filter_upwards [ae_all_iff.2 fun v : D ↦ hv_ae v.val] with z hz v hv
    exact hz ⟨v, hv⟩
  filter_upwards [hU_grad', hall, ae_restrict_mem isOpen_ball.measurableSet] with z hzU hzD hzΩ
  rw [hzU]
  have hz_t : z ∈ chartEuclidTarget (I := I) α :=
    hball (subset_closure (Metric.ball_subset_ball (by linarith) hzΩ))
  let w := liftChartGrad (I := I) α z (grad_loc z)
  change ‖w‖ₑ ≤ h_m (Φ z)
  rcases eq_or_ne (h_m (Φ z)) ⊤ with htop | hfin
  · rw [htop]; exact le_top
  · have hle_D : ∀ v ∈ D, |inner ℝ w (chartEuclidDeriv (I := I) α z v)| ≤
        (h_m (Φ z)).toReal * ‖chartEuclidDeriv (I := I) α z v‖ := fun v hv ↦ by
      have h1 := hzD v hv
      rw [← inner_liftChartGrad_chartEuclidDeriv (I := I) α hz_t, ← ofReal_norm, Real.norm_eq_abs,
        ← ofReal_norm, ← ENNReal.ofReal_toReal hfin,
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg] at h1
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))).1 h1
    have hle_all : ∀ v : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)),
        |inner ℝ w (chartEuclidDeriv (I := I) α z v)| ≤
          (h_m (Φ z)).toReal * ‖chartEuclidDeriv (I := I) α z v‖ :=
      fun v ↦ (isClosed_le ((continuous_const.inner (chartEuclidDeriv (I := I) α z).continuous).abs)
        (continuous_const.mul (chartEuclidDeriv (I := I) α z).continuous.norm)).closure_subset_iff.2
        hle_D (hD_dense v)
    have hspec := hle_all (chartEuclidDerivInv (I := I) α z w)
    rw [(chartEuclidDeriv_inv (I := I) α hz_t).1 w, real_inner_self_eq_norm_sq,
      abs_of_nonneg (sq_nonneg ‖w‖)] at hspec
    have hnw : ‖w‖ ≤ (h_m (Φ z)).toReal := by
      rcases eq_or_ne ‖w‖ 0 with h0 | hne
      · rw [h0]; exact ENNReal.toReal_nonneg
      · exact le_of_mul_le_mul_right (by linarith) (lt_of_le_of_ne (norm_nonneg w) (Ne.symm hne))
    rw [← ofReal_norm, ← ENNReal.ofReal_toReal hfin]
    exact ENNReal.ofReal_le_ofReal hnw

end NewtonToW1p

section NewtonHelpers

private lemma contMDiff_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    {ι : Type*} (t : Finset ι) (F : ι → M → ℝ)
    (hF : ∀ i ∈ t, ContMDiff I 𝓘(ℝ) 1 (F i)) :
    ContMDiff I 𝓘(ℝ) 1 (fun y ↦ ∑ i ∈ t, F i y) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using contMDiff_const
  | @insert a s has ih =>
    have heq : (fun y ↦ ∑ i ∈ insert a s, F i y) = F a + fun y ↦ ∑ i ∈ s, F i y :=
      funext fun y ↦ Finset.sum_insert has
    rw [heq]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun c hc ↦ hF c (Finset.mem_insert_of_mem hc))

private lemma mgradient_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    {ι : Type*} (t : Finset ι) (F : ι → M → ℝ)
    (hF : ∀ i ∈ t, ContMDiff I 𝓘(ℝ) 1 (F i)) (x : M) :
    mgradient I (fun y ↦ ∑ i ∈ t, F i y) x = ∑ i ∈ t, mgradient I (F i) x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_mgradient, inner_zero_left]
    exact congrFun (congrArg DFunLike.coe
      (mfderiv_const (I := I) (I' := 𝓘(ℝ)) (c := (0 : ℝ)))) w
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    have ha := (hF a (Finset.mem_insert_self a s)).mdifferentiable one_ne_zero x
    have hs := contMDiff_finset_sum (I := I) s F
      (fun c hc ↦ hF c (Finset.mem_insert_of_mem hc))
    have hadd : mgradient I (fun y ↦ F a y + ∑ i ∈ s, F i y) x =
        mgradient I (F a) x + mgradient I (fun y ↦ ∑ i ∈ s, F i y) x := by
      refine ext_inner_right ℝ fun w ↦ ?_
      rw [inner_add_left, inner_mgradient, inner_mgradient, inner_mgradient]
      have hsum_d := hs.mdifferentiable one_ne_zero x
      have := (ha.hasMFDerivAt.add hsum_d.hasMFDerivAt).mfderiv
      exact congrFun (congrArg DFunLike.coe this) w
    rw [hadd, ih fun c hc ↦ hF c (Finset.mem_insert_of_mem hc)]

private lemma lintegral_finset_sum_ae_helper {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    simp only [Finset.sum_insert has]
    rw [lintegral_add_left' (hf a (Finset.mem_insert_self a s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma fin_sum_rpow_le {p : ℝ} (hp0 : 0 < p) {N : ℕ} (a : Fin N → ℝ≥0∞) :
    (∑ j, a j) ^ p ≤ (N : ℝ≥0∞) ^ p * ∑ j, a j ^ p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [ENNReal.zero_rpow_of_pos hp0]
  · have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ a Finset.univ_nonempty
    calc (∑ j, a j) ^ p ≤ (∑ _ : Fin N, a j₀) ^ p :=
          ENNReal.rpow_le_rpow (Finset.sum_le_sum fun j _ ↦ hj₀ j (Finset.mem_univ j)) hp0.le
      _ = ((N : ℝ≥0∞) * a j₀) ^ p := by simp
      _ = (N : ℝ≥0∞) ^ p * a j₀ ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
      _ ≤ (N : ℝ≥0∞) ^ p * ∑ j, a j ^ p :=
          mul_le_mul_right
            (Finset.single_le_sum (f := fun j ↦ a j ^ p) (fun _ _ ↦ bot_le) (Finset.mem_univ j₀)) _

private lemma add_rpow_le {p : ℝ} (hp0 : 0 < p) (a b : ℝ≥0∞) :
    (a + b) ^ p ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
  have hle : a + b ≤ 2 * max a b := by
    rw [two_mul]; exact add_le_add (le_max_left _ _) (le_max_right _ _)
  calc (a + b) ^ p ≤ (2 * max a b) ^ p := ENNReal.rpow_le_rpow hle hp0.le
    _ = (2 : ℝ≥0∞) ^ p * (max a b) ^ p := ENNReal.mul_rpow_of_nonneg _ _ hp0.le
    _ ≤ (2 : ℝ≥0∞) ^ p * (a ^ p + b ^ p) := by
        refine mul_le_mul_right ?_ _
        rcases le_total a b with h | h
        · rw [max_eq_right h]; exact le_add_self
        · rw [max_eq_left h]; exact le_self_add

private lemma lintegral_rpow_enorm_le_of_lp_norm_le {α G : Type*} [MeasurableSpace α]
    [NormedAddCommGroup G] {μ : Measure α} {p c : ℝ} (hp0 : 0 < p) (hc : 0 ≤ c)
    (f : Lp G (ENNReal.ofReal p) μ) (hf : ‖f‖ ≤ c ^ (1 / p)) :
    ∫⁻ x, ‖(f : α → G) x‖ₑ ^ p ∂μ ≤ ENNReal.ofReal c := by
  have heq : (∫⁻ x, ‖(f : α → G) x‖ₑ ^ p ∂μ) ^ (1 / p) = ENNReal.ofReal ‖f‖ := by
    rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp0).ne' ENNReal.ofReal_ne_top
        (Lp.aestronglyMeasurable f),
      ENNReal.toReal_ofReal hp0.le]
  calc ∫⁻ x, ‖(f : α → G) x‖ₑ ^ p ∂μ
      = ((∫⁻ x, ‖(f : α → G) x‖ₑ ^ p ∂μ) ^ (1 / p)) ^ p := by
          rw [← ENNReal.rpow_mul, one_div_mul_cancel hp0.ne', ENNReal.rpow_one]
    _ = ENNReal.ofReal ‖f‖ ^ p := by rw [heq]
    _ ≤ ENNReal.ofReal (c ^ (1 / p)) ^ p :=
          ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hf) hp0.le
    _ = ENNReal.ofReal c := by
          rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hc _) hp0.le,
            ← Real.rpow_mul hc, one_div_mul_cancel hp0.ne', Real.rpow_one]

private lemma w1p_top_value_testFunction_lintegral_le {d : ℕ} {p c : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (hc : 0 ≤ c)
    {K : Set (EuclideanSpace ℝ (Fin d))} {g : EuclideanSpace ℝ (Fin d) → ℝ}
    (W : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ (ENNReal.ofReal p))
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hW : ∀ᵐ z ∂(volume.restrict K), TauCeti.W1p.value W z = g z)
    (hdist : ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ - W‖ ≤ c ^ (1 / p)) :
    ∫⁻ z in K, ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) z - g z‖ₑ ^ p ∂volume ≤ ENNReal.ofReal c := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set D := TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ - W
  have hv1 : (TauCeti.W1p.value D : EuclideanSpace ℝ (Fin d) → ℝ) =ᵐ[volume]
      (TauCeti.W1p.value (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ) :
        EuclideanSpace ℝ (Fin d) → ℝ) -
      (TauCeti.W1p.value W : EuclideanSpace ℝ (Fin d) → ℝ) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      TauCeti.W1p.value_sub_ae
        (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ) W
  have hv2 := TauCeti.W1p.value_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal p) φ
  have hcongr : ∀ᵐ z ∂(volume.restrict K),
      ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) z - g z‖ₑ ^ p =
      ‖(TauCeti.W1p.value D : EuclideanSpace ℝ (Fin d) → ℝ) z‖ₑ ^ p := by
    filter_upwards [hW, ae_restrict_of_ae hv1, ae_restrict_of_ae hv2] with z hz h1 h2
    rw [h1, Pi.sub_apply, h2, hz]
  have hle1 : ∫⁻ z in K, ‖(φ : EuclideanSpace ℝ (Fin d) → ℝ) z - g z‖ₑ ^ p ∂volume ≤
      ∫⁻ z in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
        ‖(TauCeti.W1p.value D : EuclideanSpace ℝ (Fin d) → ℝ) z‖ₑ ^ p ∂volume :=
    (lintegral_congr_ae hcongr).le.trans (lintegral_mono_set fun _ _ ↦ trivial)
  exact hle1.trans (lintegral_rpow_enorm_le_of_lp_norm_le hp0 hc
    (TauCeti.W1p.value D) ((TauCeti.W1p.norm_value_le D).trans hdist))

private lemma w1p_top_gradient_testFunction_lintegral_le {d : ℕ} {p c : ℝ}
    [Fact (1 ≤ ENNReal.ofReal p)] (hp : 1 ≤ p) (hc : 0 ≤ c)
    {K : Set (EuclideanSpace ℝ (Fin d))}
    (W : TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin d))) ⊤ (ENNReal.ofReal p))
    (φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin d))) ℝ ⊤)
    (hdist : ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ - W‖ ≤ c ^ (1 / p)) :
    ∫⁻ z in K, ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z - TauCeti.W1p.gradient W z‖ₑ ^ p ∂volume ≤
      ENNReal.ofReal c := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  set D := TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ - W
  have hsub : TauCeti.W1p.gradient D =
      TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ) -
        TauCeti.W1p.gradient W := map_sub _ _ _
  have hcoe : ⇑(TauCeti.W1p.gradient
      (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ) -
      TauCeti.W1p.gradient W) =ᵐ[volume]
      ⇑(TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) -
      ⇑(TauCeti.W1p.gradient W) := by
    simpa only [Opens.coe_top, Measure.restrict_univ] using
      Lp.coeFn_sub
        (TauCeti.W1p.gradient (TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ))
        (TauCeti.W1p.gradient W)
  have htf := TauCeti.W1p.gradient_ofTestFunctionₗ_top_ae (mu := volume) (p := ENNReal.ofReal p) φ
  have hcongr : ∀ᵐ z ∂(volume.restrict K),
      ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z - TauCeti.W1p.gradient W z‖ₑ ^ p =
      ‖(TauCeti.W1p.gradient D : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z‖ₑ ^ p := by
    filter_upwards [ae_restrict_of_ae hcoe, ae_restrict_of_ae htf] with z hz1 hz2
    rw [hsub, hz1, Pi.sub_apply, hz2]
  have hle1 : ∫⁻ z in K,
      ‖∇ (φ : EuclideanSpace ℝ (Fin d) → ℝ) z - TauCeti.W1p.gradient W z‖ₑ ^ p ∂volume ≤
      ∫⁻ z in ((⊤ : Opens (EuclideanSpace ℝ (Fin d))) : Set _),
        ‖(TauCeti.W1p.gradient D :
          EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) z‖ₑ ^ p ∂volume :=
    (lintegral_congr_ae hcongr).le.trans (lintegral_mono_set fun _ _ ↦ trivial)
  exact hle1.trans (lintegral_rpow_enorm_le_of_lp_norm_le hp0 hc
    (TauCeti.W1p.gradient D) ((TauCeti.W1p.norm_gradient_le D).trans hdist))

end NewtonHelpers

section GlobalNewtonToW1p

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M]

/-- On a compact boundaryless `C¹` Riemannian manifold, any `u ∈ L^p(M)` (`1 ≤ p`) admitting a
measurable `L^p` `p`-weak upper gradient `h_m` possesses a manifold weak `W^{1,p}` gradient `g`
whose pointwise Riemannian norm satisfies `‖g x‖ₑ ≤ h_m x` almost everywhere. -/
theorem exists_hasWeakMGradientLp_and_le_ae_of_isWeakUpperGradient {p : ℝ} (hp : 1 ≤ p)
    {u : M → ℝ} (hu_lp : MemLp u (ENNReal.ofReal p) (TauCeti.riemannianVolume I M))
    {h_m : M → ℝ≥0∞} (hhm_meas : Measurable h_m)
    (hhm_lp : ∫⁻ x, h_m x ^ p ∂(TauCeti.riemannianVolume I M) < ⊤)
    (hhm_wug : IsWeakUpperGradient p (TauCeti.riemannianVolume I M) u h_m) :
    ∃ g : (x : M) → TangentSpace I x,
      HasWeakMGradientLp I p u g ∧
      ∀ᵐ x ∂(TauCeti.riemannianVolume I M), ‖g x‖ₑ ≤ h_m x := by
  classical
  let dV := TauCeti.riemannianVolume I M
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have : Fact (1 ≤ ENNReal.ofReal p) :=
    ⟨by simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal hp⟩
  obtain ⟨N, α, z₀, r, χ, hr_pos, hball, hχ_c1, hχ_nn, hχ_sum, hχ_supp⟩ :=
    exists_c1_chartBall_partitionOfUnity (I := I) (M := M)
  have hχ_le1 : ∀ j x, χ j x ≤ 1 := fun j x ↦
    (Finset.single_le_sum (fun i _ ↦ hχ_nn i x) (Finset.mem_univ j)).trans_eq (hχ_sum x)
  have hχ_grad_bd : ∀ j, ∃ Cχ : ℝ, 0 ≤ Cχ ∧ ∀ x, ‖mgradient I (χ j) x‖ ≤ Cχ := fun j ↦ by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_norm_mgradient (hχ_c1 j)).continuousOn
    exact ⟨max C 0, le_max_right _ _, fun x ↦ by
      have := hC x (Set.mem_univ x); rw [Real.norm_of_nonneg (norm_nonneg _)] at this
      exact this.trans (le_max_left _ _)⟩
  choose Cχ hCχ_nn hCχ_bd using hχ_grad_bd
  have hloc (j : Fin N) : ∃ (W : TauCeti.W1p volume ⊤ (ENNReal.ofReal p)),
      (∀ᵐ z ∂(volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))),
        TauCeti.W1p.value W z = u (chartEuclidParam (I := I) (α j) z)) ∧
      (∀ᵐ z ∂(volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))),
        ‖liftChartGrad (I := I) (α j) z (TauCeti.W1p.gradient W z)‖ₑ ≤
          h_m (chartEuclidParam (I := I) (α j) z)) := by
    obtain ⟨U, hU_val, hU_bd⟩ := chartBall_exists_w1p_and_bound (I := I) hp hu_lp hhm_meas hhm_lp
      hhm_wug (α j) (hr_pos j) (hball j)
    have hKsub : Metric.closedBall (z₀ j) (3 * r j / 4) ⊆ Metric.ball (z₀ j) (r j) :=
      Metric.closedBall_subset_ball (by linarith [hr_pos j])
    obtain ⟨W, hWv, hWg⟩ := TauCeti.W1p.exists_top_value_gradient_ae_eq_on_of_isCompact
      ENNReal.ofReal_ne_top U (isCompact_closedBall _ _) hKsub
    have hK_m : MeasurableSet (Metric.closedBall (z₀ j) (3 * r j / 4)) :=
      isClosed_closedBall.measurableSet
    refine ⟨W, ?_, ?_⟩
    · filter_upwards [(ae_restrict_iff' hK_m).2 hWv,
        ae_restrict_of_ae_restrict_of_subset hKsub hU_val] with z hz1 hz2
      exact hz1.trans hz2
    · filter_upwards [(ae_restrict_iff' hK_m).2 hWg,
        ae_restrict_of_ae_restrict_of_subset hKsub hU_bd] with z hz1 hz2
      rwa [hz1]
  choose W hW_val hW_bd using hloc
  have happrox (j : Fin N) (k : ℕ) :
      ∃ φ : TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))) ℝ ⊤,
        ‖TauCeti.W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ - W j‖ <
          ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) := by
    have hpos : 0 < ((2 : ℝ)⁻¹ ^ k) ^ (1 / p) := Real.rpow_pos_of_pos (by positivity) _
    obtain ⟨φ, hφ⟩ := Metric.denseRange_iff.1
      (TauCeti.W1p.denseRange_ofTestFunctionₗ_top
        (E := EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
        (mu := volume) (p := ENNReal.ofReal p) ENNReal.ofReal_ne_top) (W j) _ hpos
    exact ⟨φ, by rwa [dist_comm, dist_eq_norm] at hφ⟩
  choose φ hφ_dist using happrox
  have hlift (j : Fin N) (k : ℕ) : ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) 1 ψ ∧
      ∀ z ∈ Metric.ball (z₀ j) (7 * r j / 8),
        ψ (chartEuclidParam (I := I) (α j) z) = (φ j k : _ → ℝ) z := by
    let b : ContDiffBump (z₀ j) := ⟨7 * r j / 8, 15 * r j / 16, by linarith [hr_pos j],
      by linarith [hr_pos j]⟩
    let w : E → ℝ := fun y ↦ b (chartEuclidEquiv E y) * (φ j k : _ → ℝ) (chartEuclidEquiv E y)
    have hw_c : ContDiff ℝ (1 : WithTop ℕ∞) w :=
      ((b.contDiff (n := (1 : ℕ∞))).comp (chartEuclidEquiv E).contDiff).mul
        (((φ j k).contDiff.of_le (by simp)).comp (chartEuclidEquiv E).contDiff)
    have hts_w : tsupport w ⊆
        (chartEuclidEquiv E).symm '' Metric.closedBall (z₀ j) (15 * r j / 16) := by
      refine closure_minimal (fun y hy ↦ ?_)
        (((isCompact_closedBall _ _).image (chartEuclidEquiv E).symm.continuous).isClosed)
      have hne : b (chartEuclidEquiv E y) ≠ 0 := left_ne_zero_of_mul (Function.mem_support.1 hy)
      have hmem : chartEuclidEquiv E y ∈ Metric.closedBall (z₀ j) (15 * r j / 16) := by
        have := subset_tsupport b (Function.mem_support.2 hne); rwa [b.tsupport_eq] at this
      exact ⟨chartEuclidEquiv E y, hmem, (chartEuclidEquiv E).symm_apply_apply y⟩
    have hw_cpt : HasCompactSupport w :=
      ((isCompact_closedBall _ _).image (chartEuclidEquiv E).symm.continuous).of_isClosed_subset
        (isClosed_tsupport w) hts_w
    have hw_sub : tsupport w ⊆ (extChartAt I (α j)).target :=
      hts_w.trans fun y ⟨z, hz, hzy⟩ ↦ by
        have hz_t := hball j (subset_closure (Metric.closedBall_subset_ball
          (by linarith [hr_pos j]) hz))
        rw [chartEuclidTarget_def, mem_preimage] at hz_t
        exact hzy ▸ hz_t
    obtain ⟨ψ, hψ_c1, _, _, hψ_eq⟩ :=
      TauCeti.Manifold.exists_contMDiff_comp_extChartAt_symm_eq (I := I) hw_c hw_cpt hw_sub
    refine ⟨ψ, hψ_c1, fun z hz ↦ ?_⟩
    have hz_t : z ∈ chartEuclidTarget (I := I) (α j) :=
      hball j (subset_closure (Metric.ball_subset_ball (by linarith [hr_pos j]) hz))
    rw [chartEuclidTarget_def, mem_preimage] at hz_t
    have h1 := hψ_eq ((chartEuclidEquiv E).symm z) hz_t
    rw [← chartEuclidParam_def] at h1
    rw [h1]; dsimp only [w]; rw [(chartEuclidEquiv E).apply_symm_apply,
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hz), one_mul]
  choose ψ hψ_c1 hψ_eq using hlift
  have hψ_grad (j : Fin N) (k : ℕ) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
      (hz : z ∈ Metric.closedBall (z₀ j) (3 * r j / 4)) :
      mgradient I (ψ j k) (chartEuclidParam (I := I) (α j) z) =
        liftChartGrad (I := I) (α j) z (∇ (φ j k : _ → ℝ) z) := by
    have hz_b : z ∈ Metric.ball (z₀ j) (7 * r j / 8) :=
      Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz
    have hz_t : z ∈ chartEuclidTarget (I := I) (α j) :=
      hball j (subset_closure (Metric.ball_subset_ball (by linarith [hr_pos j]) hz_b))
    rw [mgradient_eq_liftChartGrad (I := I) (α j) hz_t ((hψ_c1 j k).mdifferentiable one_ne_zero _)]
    congr 1; unfold _root_.gradient
    congr 1
    exact Filter.EventuallyEq.fderiv_eq
      (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz_b) fun z' hz' ↦ hψ_eq j k z' hz')
  let v : Fin N → ℕ → M → ℝ := fun j k x ↦ χ j x * ψ j k x
  let uSeq : ℕ → M → ℝ := fun k x ↦ ∑ j, v j k x
  have huSeq_c1 : ∀ k, ContMDiff I 𝓘(ℝ) 1 (uSeq k) := fun k ↦
    contMDiff_finset_sum (I := I) Finset.univ (fun j ↦ v j k)
      fun j _ ↦ (hχ_c1 j).mul (hψ_c1 j k)
  have hsum_grad_χ : ∀ x, ∑ j : Fin N, mgradient I (χ j) x = 0 := fun x ↦ by
    rw [← mgradient_finset_sum (I := I) Finset.univ χ (fun j _ ↦ hχ_c1 j) x]
    have h1 : (fun y ↦ ∑ j : Fin N, χ j y) = fun _ ↦ (1 : ℝ) := funext hχ_sum
    rw [h1]; refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_mgradient, inner_zero_left]
    exact congrFun (congrArg DFunLike.coe (mfderiv_const (I := I) (I' := 𝓘(ℝ)) (c := (1 : ℝ)))) w
  let gj (j : Fin N) (x : M) : TangentSpace I x :=
    if x ∈ (extChartAt I (α j)).source then
      (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm
        ((innerSL ℝ (TauCeti.W1p.gradient (W j) (chartEuclidCoord (I := I) (α j) x))).comp
          (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))
            (chartEuclidCoord (I := I) (α j)) x))
    else 0
  have hgj_eq (j : Fin N) {z : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))}
      (hz : z ∈ chartEuclidTarget (I := I) (α j)) :
      gj j (chartEuclidParam (I := I) (α j) z) =
        liftChartGrad (I := I) (α j) z (TauCeti.W1p.gradient (W j) z) := by
    have hz' : (chartEuclidEquiv E).symm z ∈ (extChartAt I (α j)).target := by
      rwa [chartEuclidTarget_def, mem_preimage] at hz
    have hsrc : chartEuclidParam (I := I) (α j) z ∈ (extChartAt I (α j)).source := by
      rw [chartEuclidParam_def]; exact (extChartAt I (α j)).map_target hz'
    have hcc : chartEuclidCoord (I := I) (α j) (chartEuclidParam (I := I) (α j) z) = z := by
      rw [chartEuclidCoord_def, chartEuclidParam_def, (extChartAt I (α j)).right_inv hz',
        (chartEuclidEquiv E).apply_symm_apply]
    simp only [gj, ite_eq_left hsrc, hcc, liftChartGrad_def, chartEuclidDerivInv_def]
  let g : (x : M) → TangentSpace I x := fun x ↦ ∑ j, χ j x • gj j x
  have hbd_chart (j : Fin N) : ∃ M_ρ > 0, ∃ C_inv > 0,
      (∀ z ∈ Metric.closedBall (z₀ j) (3 * r j / 4),
        TauCeti.chartVolumeDensity (I := I) (α j) (chartEuclidParam (I := I) (α j) z) ≤ M_ρ) ∧
      (∀ z ∈ Metric.closedBall (z₀ j) (3 * r j / 4),
        ∀ w, ‖chartEuclidDerivInv (I := I) (α j) z w‖ ≤ C_inv * ‖w‖) := by
    have h2r_cpt : IsCompact (closure (Metric.ball (z₀ j) (2 * r j))) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    obtain ⟨_, _, M_ρ, hM_ρ, _, _, C_inv, hCinv, hρ_bd, _, hinv_bd⟩ :=
      exists_chartEuclidParam_bounds (I := I) (α j) h2r_cpt (hball j)
    refine ⟨M_ρ, hM_ρ, C_inv, hCinv, fun z hz ↦ (hρ_bd z ?_).2, fun z hz ↦ hinv_bd z ?_⟩ <;>
      exact subset_closure (Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz)
  choose M_ρ hM_ρ C_inv hC_inv hMρ_bd hCinv_bd using hbd_chart
  have hφ_err_val (j : Fin N) (k : ℕ) :
      ∫⁻ z in Metric.closedBall (z₀ j) (3 * r j / 4),
        ‖(φ j k : _ → ℝ) z - u (chartEuclidParam (I := I) (α j) z)‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
    w1p_top_value_testFunction_lintegral_le hp (by positivity) (W j) (φ j k) (hW_val j)
      (hφ_dist j k).le
  have hφ_err_grad (j : Fin N) (k : ℕ) :
      ∫⁻ z in Metric.closedBall (z₀ j) (3 * r j / 4),
        ‖∇ (φ j k : _ → ℝ) z - TauCeti.W1p.gradient (W j) z‖ₑ ^ p ∂volume ≤
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
    w1p_top_gradient_testFunction_lintegral_le hp (by positivity) (W j) (φ j k) (hφ_dist j k).le
  have hset_push (j : Fin N) (F : M → ℝ≥0∞)
      (hzero : ∀ x, x ∉ chartEuclidParam (I := I) (α j) ''
        Metric.closedBall (z₀ j) (3 * r j / 4) → F x = 0) :
      ∫⁻ x, F x ∂dV ≤ ENNReal.ofReal (M_ρ j) *
        ∫⁻ z in Metric.closedBall (z₀ j) (3 * r j / 4),
          F (chartEuclidParam (I := I) (α j) z) ∂volume := by
    let K := Metric.closedBall (z₀ j) (3 * r j / 4)
    have hK_m : MeasurableSet K := isClosed_closedBall.measurableSet
    have hK_t : K ⊆ chartEuclidTarget (I := I) (α j) := fun z hz ↦
      hball j (subset_closure (Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz))
    have hPK_m : MeasurableSet (chartEuclidParam (I := I) (α j) '' K) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        ((contMDiffOn_chartEuclidParam (I := I) (α j)).continuousOn.mono
          hK_t)).isClosed.measurableSet
    have heq : ∫⁻ x, F x ∂dV = ∫⁻ x in chartEuclidParam (I := I) (α j) '' K, F x ∂dV := by
      rw [← lintegral_indicator hPK_m]
      exact lintegral_congr fun x ↦ by
        by_cases hx : x ∈ chartEuclidParam (I := I) (α j) '' K
        · simp [indicator_of_mem hx]
        · simp [indicator_of_notMem hx, hzero x hx]
    rw [heq, setLIntegral_chartEuclidParam_eq (I := I) (α j) hK_m hK_t]
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' hK_m fun z hz ↦ ?_
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hMρ_bd j z hz)) _
  let C_val : ℝ≥0∞ := (N : ℝ≥0∞) ^ p * ∑ j : Fin N, ENNReal.ofReal (M_ρ j)
  have hCval_ne : C_val ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N))
    (ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.ofReal_ne_top)
  have hu_err_bd : ∀ k, ∫⁻ x, ‖uSeq k x - u x‖ₑ ^ p ∂dV ≤
      C_val * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := fun k ↦ by
    have hpt : ∀ x, ‖uSeq k x - u x‖ₑ ^ p ≤
        (N : ℝ≥0∞) ^ p * ∑ j : Fin N, ‖v j k x - χ j x * u x‖ₑ ^ p := fun x ↦ by
      have hdiff : uSeq k x - u x = ∑ j : Fin N, (v j k x - χ j x * u x) := by
        simp only [uSeq, Finset.sum_sub_distrib, ← Finset.sum_mul, hχ_sum x, one_mul]
      rw [hdiff]
      exact (ENNReal.rpow_le_rpow (eNorm_sum_le _ _) hp0.le).trans (fin_sum_rpow_le hp0 _)
    calc ∫⁻ x, ‖uSeq k x - u x‖ₑ ^ p ∂dV
        ≤ ∫⁻ x, (N : ℝ≥0∞) ^ p * ∑ j : Fin N, ‖v j k x - χ j x * u x‖ₑ ^ p ∂dV :=
            lintegral_mono hpt
      _ = (N : ℝ≥0∞) ^ p * ∫⁻ x, ∑ j : Fin N, ‖v j k x - χ j x * u x‖ₑ ^ p ∂dV :=
            lintegral_const_mul' _ _
              (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N))
      _ = (N : ℝ≥0∞) ^ p * ∑ j : Fin N, ∫⁻ x, ‖v j k x - χ j x * u x‖ₑ ^ p ∂dV := by
            congr 1
            refine lintegral_finset_sum_ae_helper _ fun j _ ↦ ?_
            have h1 : AEStronglyMeasurable (fun x ↦ v j k x - χ j x * u x) dV :=
              (((hχ_c1 j).continuous.mul (hψ_c1 j k).continuous).aestronglyMeasurable).sub
                ((hχ_c1 j).continuous.aestronglyMeasurable.mul hu_lp.aestronglyMeasurable)
            exact h1.eNorm.pow_const p
      _ ≤ (N : ℝ≥0∞) ^ p * ∑ j : Fin N,
            ENNReal.ofReal (M_ρ j) * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
            refine mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ ?_) _
            have hpush := hset_push j (fun x ↦ ‖v j k x - χ j x * u x‖ₑ ^ p) fun x hx ↦ by
              have h0 : χ j x = 0 :=
                image_eq_zero_of_notMem_tsupport fun ht ↦ hx (hχ_supp j ht)
              simp [v, h0, ENNReal.zero_rpow_of_pos hp0]
            refine hpush.trans (mul_le_mul_right ((setLIntegral_mono'
              isClosed_closedBall.measurableSet fun z hz ↦ ?_).trans (hφ_err_val j k)) _)
            have hz_b : z ∈ Metric.ball (z₀ j) (7 * r j / 8) :=
              Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz
            simp only [v, hψ_eq j k z hz_b, ← mul_sub]
            refine ENNReal.rpow_le_rpow ?_ hp0.le
            rw [eNorm_mul, ← ofReal_norm, Real.norm_of_nonneg (hχ_nn j _)]
            calc ENNReal.ofReal (χ j (chartEuclidParam (I := I) (α j) z)) *
                  ‖(φ j k : _ → ℝ) z - u (chartEuclidParam (I := I) (α j) z)‖ₑ
                ≤ 1 * ‖(φ j k : _ → ℝ) z - u (chartEuclidParam (I := I) (α j) z)‖ₑ :=
                    mul_le_mul_left (by simpa using ENNReal.ofReal_le_ofReal (hχ_le1 j _)) _
              _ = _ := one_mul _
      _ = C_val * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
            simp only [C_val, ← Finset.sum_mul, mul_assoc]
  let C_gr : ℝ≥0∞ := (N : ℝ≥0∞) ^ p * (2 : ℝ≥0∞) ^ p *
    ∑ j : Fin N, ENNReal.ofReal (M_ρ j) *
      (ENNReal.ofReal (C_inv j) ^ p + ENNReal.ofReal (Cχ j) ^ p)
  have hCgr_ne : C_gr ≠ ⊤ := ENNReal.mul_ne_top
    (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg hp0.le (ENNReal.natCast_ne_top N))
      (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofNat_ne_top))
    (ENNReal.sum_ne_top.2 fun j _ ↦ ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.2 ⟨ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top,
        ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top⟩))
  have hg_err_pt (k : ℕ) (x : M) :
      ‖mgradient I (uSeq k) x - g x‖ₑ ^ p ≤
        (N : ℝ≥0∞) ^ p * (2 : ℝ≥0∞) ^ p * ∑ j : Fin N,
          ((chartEuclidParam (I := I) (α j) '' Metric.closedBall (z₀ j) (3 * r j / 4)).indicator
            (fun y ↦ ENNReal.ofReal (C_inv j) ^ p *
              ‖∇ (φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) y) -
                TauCeti.W1p.gradient (W j) (chartEuclidCoord (I := I) (α j) y)‖ₑ ^ p +
              ENNReal.ofReal (Cχ j) ^ p *
                ‖(φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) y) - u y‖ₑ ^ p) x) := by
    have hdiff : mgradient I (uSeq k) x - g x =
        ∑ j : Fin N, (mgradient I (v j k) x - χ j x • gj j x - u x • mgradient I (χ j) x) := by
      rw [mgradient_finset_sum (I := I) Finset.univ (fun j ↦ v j k)
        (fun j _ ↦ (hχ_c1 j).mul (hψ_c1 j k)) x]
      simp only [g, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum_grad_χ x, smul_zero, sub_zero]
    rw [hdiff]
    refine ((ENNReal.rpow_le_rpow (eNorm_sum_le _ _) hp0.le).trans (fin_sum_rpow_le hp0 _)).trans ?_
    rw [mul_assoc]
    refine mul_le_mul_right ?_ _
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hx : x ∈ chartEuclidParam (I := I) (α j) '' Metric.closedBall (z₀ j) (3 * r j / 4)
    · rw [indicator_of_mem hx]
      obtain ⟨z, hz, rfl⟩ := hx
      have hz_b : z ∈ Metric.ball (z₀ j) (7 * r j / 8) :=
        Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz
      have hz_t : z ∈ chartEuclidTarget (I := I) (α j) :=
        hball j (subset_closure (Metric.ball_subset_ball (by linarith [hr_pos j]) hz_b))
      have hz_t' : (chartEuclidEquiv E).symm z ∈ (extChartAt I (α j)).target := by
        rwa [chartEuclidTarget_def, mem_preimage] at hz_t
      have hcc : chartEuclidCoord (I := I) (α j) (chartEuclidParam (I := I) (α j) z) = z := by
        rw [chartEuclidCoord_def, chartEuclidParam_def, (extChartAt I (α j)).right_inv hz_t',
          (chartEuclidEquiv E).apply_symm_apply]
      have hmv : mgradient I (v j k) (chartEuclidParam (I := I) (α j) z) =
          χ j (chartEuclidParam (I := I) (α j) z) •
            mgradient I (ψ j k) (chartEuclidParam (I := I) (α j) z) +
          ψ j k (chartEuclidParam (I := I) (α j) z) •
            mgradient I (χ j) (chartEuclidParam (I := I) (α j) z) :=
        congrFun (mgradient_mul ((hχ_c1 j).mdifferentiable one_ne_zero)
          ((hψ_c1 j k).mdifferentiable one_ne_zero)) _
      have hterm : mgradient I (v j k) (chartEuclidParam (I := I) (α j) z) -
            χ j (chartEuclidParam (I := I) (α j) z) • gj j (chartEuclidParam (I := I) (α j) z) -
            u (chartEuclidParam (I := I) (α j) z) •
              mgradient I (χ j) (chartEuclidParam (I := I) (α j) z) =
          χ j (chartEuclidParam (I := I) (α j) z) •
            liftChartGrad (I := I) (α j) z (∇ (φ j k : _ → ℝ) z - TauCeti.W1p.gradient (W j) z) +
          ((φ j k : _ → ℝ) z - u (chartEuclidParam (I := I) (α j) z)) •
            mgradient I (χ j) (chartEuclidParam (I := I) (α j) z) := by
        rw [hmv, hψ_grad j k hz, hgj_eq j hz_t, hψ_eq j k z hz_b, liftChartGrad_sub, smul_sub,
          sub_smul]
        abel
      rw [hterm, hcc]
      refine ((ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp0.le).trans (add_rpow_le hp0 _ _)).trans ?_
      refine mul_le_mul_right (add_le_add ?_ ?_) _
      · refine (ENNReal.rpow_le_rpow ?_ hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
        rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (hχ_nn j _), ← ofReal_norm]
        calc ENNReal.ofReal (χ j (chartEuclidParam (I := I) (α j) z)) *
              ENNReal.ofReal ‖liftChartGrad (I := I) (α j) z _‖
            ≤ 1 * ENNReal.ofReal
                (C_inv j * ‖∇ (φ j k : _ → ℝ) z - TauCeti.W1p.gradient (W j) z‖) :=
              mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal (hχ_le1 j _))
                (ENNReal.ofReal_le_ofReal (norm_liftChartGrad_le (I := I) (α j) z _ (hC_inv j).le
                  (hCinv_bd j z hz)))
          _ = ENNReal.ofReal (C_inv j) *
                ‖∇ (φ j k : _ → ℝ) z - TauCeti.W1p.gradient (W j) z‖ₑ := by
              rw [one_mul, ENNReal.ofReal_mul (hC_inv j).le, ofReal_norm]
      · refine (ENNReal.rpow_le_rpow ?_ hp0.le).trans_eq (ENNReal.mul_rpow_of_nonneg _ _ hp0.le)
        rw [eNorm_smul, mul_comm, ← ofReal_norm (mgradient I (χ j) _)]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hCχ_bd j _)) _
    · rw [indicator_of_notMem hx, mul_zero]
      have hnt : x ∉ tsupport (χ j) := fun ht ↦ hx (hχ_supp j ht)
      have hχ0 : χ j x = 0 := image_eq_zero_of_notMem_tsupport hnt
      have hχ_ev : χ j =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hnt
      have hv_ev : v j k =ᶠ[𝓝 x] 0 := by
        filter_upwards [hχ_ev] with y hy; simp [v, hy]
      have hmg0 : ∀ {F : M → ℝ}, F =ᶠ[𝓝 x] 0 → mgradient I F x = 0 := fun {F} hF ↦ by
        refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_mgradient, inner_zero_left]
        have hd : mfderiv I 𝓘(ℝ) F x = 0 := by
          rw [hF.mfderiv_eq]; exact mfderiv_const (I := I) (I' := 𝓘(ℝ)) (c := (0 : ℝ))
        exact congrFun (congrArg DFunLike.coe hd) w
      rw [hmg0 hv_ev, hmg0 hχ_ev, hχ0, zero_smul, smul_zero, sub_zero, sub_zero, eNorm_zero,
        ENNReal.zero_rpow_of_pos hp0]
  let u_m : M → ℝ := hu_lp.aestronglyMeasurable.mk u
  have hu_m_meas : Measurable u_m := hu_lp.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  let grad_m (j : Fin N) : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
      EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (W j))).mk _
  have hgrad_m_meas (j : Fin N) : Measurable (grad_m j) :=
    (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (W j))).stronglyMeasurable_mk.measurable
  let PK (j : Fin N) : Set M :=
    chartEuclidParam (I := I) (α j) '' Metric.closedBall (z₀ j) (3 * r j / 4)
  have hPK_t (j : Fin N) :
      Metric.closedBall (z₀ j) (3 * r j / 4) ⊆ chartEuclidTarget (I := I) (α j) :=
    fun z hz ↦ hball j (subset_closure (Metric.closedBall_subset_ball (by linarith [hr_pos j]) hz))
  have hPK_m (j : Fin N) : MeasurableSet (PK j) :=
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((contMDiffOn_chartEuclidParam (I := I) (α j)).continuousOn.mono
        (hPK_t j))).isClosed.measurableSet
  let term_m (j : Fin N) (k : ℕ) (y : M) : ℝ≥0∞ :=
    (PK j).indicator (fun y ↦
      ENNReal.ofReal (C_inv j) ^ p *
        ‖∇ (φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) y) -
          grad_m j (chartEuclidCoord (I := I) (α j) y)‖ₑ ^ p +
      ENNReal.ofReal (Cχ j) ^ p *
        ‖(φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) y) - u_m y‖ₑ ^ p) y
  have hterm_meas (j : Fin N) (k : ℕ) : Measurable (term_m j k) := by
    refine measurable_of_restrict_of_restrict_compl (hPK_m j) ?_ ?_
    · have hPK_src : PK j ⊆ (extChartAt I (α j)).source := fun x ⟨z, hz, hzx⟩ ↦ by
        have hzt : (chartEuclidEquiv E).symm z ∈ (extChartAt I (α j)).target := by
          have := hPK_t j hz; rwa [chartEuclidTarget_def, mem_preimage] at this
        rw [← hzx, chartEuclidParam_def]
        exact (extChartAt I (α j)).map_target hzt
      have hcc_cont : ContinuousOn (chartEuclidCoord (I := I) (α j)) (PK j) := by
        have hce : chartEuclidCoord (I := I) (α j) =
            (chartEuclidEquiv E) ∘ (extChartAt I (α j)) :=
          funext fun y ↦ chartEuclidCoord_def (I := I) (α j) y
        rw [hce]
        exact (chartEuclidEquiv E).continuous.comp_continuousOn
          ((continuousOn_extChartAt (I := I) (α j)).mono hPK_src)
      have hcc_m : Measurable ((PK j).domRestrict (chartEuclidCoord (I := I) (α j))) :=
        (continuousOn_iff_continuous_domRestrict.1 hcc_cont).measurable
      have hgrad_φ_c : Continuous (∇ (φ j k : _ → ℝ)) :=
        (InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((φ j k).contDiff.continuous_fderiv (by simp))
      have h1 : Measurable (fun x : PK j ↦ ENNReal.ofReal (C_inv j) ^ p *
          ‖∇ (φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) x.val) -
            grad_m j (chartEuclidCoord (I := I) (α j) x.val)‖ₑ ^ p) :=
        measurable_const.mul ((((hgrad_φ_c.measurable.comp hcc_m).sub
          ((hgrad_m_meas j).comp hcc_m)).eNorm).pow_const p)
      have h2 : Measurable (fun x : PK j ↦ ENNReal.ofReal (Cχ j) ^ p *
          ‖(φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) x.val) - u_m x.val‖ₑ ^ p) :=
        measurable_const.mul (((((φ j k).contDiff.continuous.measurable.comp hcc_m).sub
          (hu_m_meas.comp measurable_subtypeVal)).eNorm).pow_const p)
      have heq1 : (PK j).domRestrict (term_m j k) = fun x : PK j ↦
          ENNReal.ofReal (C_inv j) ^ p *
            ‖∇ (φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) x.val) -
              grad_m j (chartEuclidCoord (I := I) (α j) x.val)‖ₑ ^ p +
          ENNReal.ofReal (Cχ j) ^ p *
            ‖(φ j k : _ → ℝ) (chartEuclidCoord (I := I) (α j) x.val) - u_m x.val‖ₑ ^ p :=
        funext fun x ↦ by simp [term_m, x.property]
      rw [heq1]; exact h1.add h2
    · have heq2 : (PK j)ᶜ.domRestrict (term_m j k) = fun _ ↦ (0 : ℝ≥0∞) :=
        funext fun x ↦ by simp [term_m, indicator_of_notMem x.property]
      rw [heq2]; exact measurable_const
  let B (k : ℕ) (x : M) : ℝ≥0∞ :=
    (N : ℝ≥0∞) ^ p * (2 : ℝ≥0∞) ^ p * ∑ j : Fin N, term_m j k x
  have hB_meas (k : ℕ) : Measurable (B k) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦ hterm_meas j k)
  have hB_ae_dom : ∀ᵐ x ∂dV, ∀ k, ‖mgradient I (uSeq k) x - g x‖ₑ ^ p ≤ B k x := by
    have hgm_ae (j : Fin N) : ∀ᵐ x ∂dV, x ∈ PK j →
        grad_m j (chartEuclidCoord (I := I) (α j) x) =
          TauCeti.W1p.gradient (W j) (chartEuclidCoord (I := I) (α j) x) := by
      refine ae_chartEuclidParam_image_of_ae (I := I) (α j) isClosed_closedBall.measurableSet
        (hPK_t j) ?_
      have hmk : (TauCeti.W1p.gradient (W j) : _ → _) =ᵐ[volume] grad_m j := by
        simpa only [Opens.coe_top, Measure.restrict_univ] using
          (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (W j))).ae_eq_mk
      filter_upwards [ae_restrict_of_ae hmk,
        ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hmem
      have hzt : (chartEuclidEquiv E).symm z ∈ (extChartAt I (α j)).target := by
        have := hPK_t j hmem; rwa [chartEuclidTarget_def, mem_preimage] at this
      have hcc : chartEuclidCoord (I := I) (α j) (chartEuclidParam (I := I) (α j) z) = z := by
        rw [chartEuclidCoord_def, chartEuclidParam_def,
          (extChartAt I (α j)).right_inv hzt, (chartEuclidEquiv E).apply_symm_apply]
      rw [hcc]; exact hz.symm
    filter_upwards [hu_lp.aestronglyMeasurable.ae_eq_mk, ae_all_iff.2 hgm_ae] with x hxu hxg k
    refine (hg_err_pt k x).trans_eq ?_
    congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hx : x ∈ PK j
    · simp only [term_m, PK, indicator_of_mem hx, hxu, hxg j hx, u_m]
    · simp only [term_m, PK, indicator_of_notMem hx]
  have hB_int (k : ℕ) : ∫⁻ x, B k x ∂dV ≤ C_gr * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := by
    have h1 : ∫⁻ x, B k x ∂dV = (N : ℝ≥0∞) ^ p * (2 : ℝ≥0∞) ^ p *
        ∑ j : Fin N, ∫⁻ x, term_m j k x ∂dV := by
      simp only [B]
      rw [lintegral_const_mul _ (Finset.measurable_sum _ fun j _ ↦ hterm_meas j k),
        lintegral_finset_sum_ae_helper _ fun j _ ↦ (hterm_meas j k).aemeasurable]
    rw [h1]
    simp only [C_gr, mul_assoc]
    rw [Finset.sum_mul]
    refine mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun j _ ↦ ?_) _) _
    have hpush := hset_push j (term_m j k) fun x hx ↦ indicator_of_notMem hx _
    refine hpush.trans ?_
    rw [mul_assoc]; refine mul_le_mul_right ?_ _
    have hgm_z : (TauCeti.W1p.gradient (W j) : _ → _) =ᵐ[volume] grad_m j := by
      simpa only [Opens.coe_top, Measure.restrict_univ] using
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (W j))).ae_eq_mk
    have h2r_cpt : IsCompact (closure (Metric.ball (z₀ j) (2 * r j))) :=
      (isCompact_closedBall _ _).of_isClosed_subset isClosed_closure
        (closure_minimal ball_subset_closedBall isClosed_closedBall)
    have hum_z : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))),
        u (chartEuclidParam (I := I) (α j) z) = u_m (chartEuclidParam (I := I) (α j) z) :=
      ae_restrict_of_ae_restrict_of_subset (Metric.closedBall_subset_ball (by linarith [hr_pos j]))
        (ae_chartEuclidParam_of_ae (I := I) (α j) isOpen_ball h2r_cpt (hball j)
          hu_lp.aestronglyMeasurable.ae_eq_mk)
    have hcongr : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))),
        term_m j k (chartEuclidParam (I := I) (α j) z) =
          ENNReal.ofReal (C_inv j) ^ p *
            ‖∇ (φ j k : _ → ℝ) z - TauCeti.W1p.gradient (W j) z‖ₑ ^ p +
          ENNReal.ofReal (Cχ j) ^ p *
            ‖(φ j k : _ → ℝ) z - u (chartEuclidParam (I := I) (α j) z)‖ₑ ^ p := by
      filter_upwards [ae_restrict_of_ae hgm_z, hum_z,
        ae_restrict_mem isClosed_closedBall.measurableSet] with z hzg hzu hz
      have hzt : (chartEuclidEquiv E).symm z ∈ (extChartAt I (α j)).target := by
        have := hPK_t j hz; rwa [chartEuclidTarget_def, mem_preimage] at this
      have hcc : chartEuclidCoord (I := I) (α j) (chartEuclidParam (I := I) (α j) z) = z := by
        rw [chartEuclidCoord_def, chartEuclidParam_def,
          (extChartAt I (α j)).right_inv hzt, (chartEuclidEquiv E).apply_symm_apply]
      simp only [term_m, PK, indicator_of_mem (Set.mem_image_of_mem _ hz), hcc, ← hzg, ← hzu]
    have hgrad_m_aesm :
        AEMeasurable (fun z ↦ ‖∇ (φ j k : _ → ℝ) z - TauCeti.W1p.gradient (W j) z‖ₑ ^ p)
          (volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))) := by
      have h1 : AEStronglyMeasurable (∇ (φ j k : _ → ℝ))
          (volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))) :=
        ((InnerProductSpace.toDual ℝ _).symm.continuous.comp
          ((φ j k).contDiff.continuous_fderiv (by simp))).aestronglyMeasurable
      have h2 : AEStronglyMeasurable (TauCeti.W1p.gradient (W j) : _ → _)
          (volume.restrict (Metric.closedBall (z₀ j) (3 * r j / 4))) :=
        (Lp.aestronglyMeasurable (TauCeti.W1p.gradient (W j))).mono_measure
          (Measure.restrict_mono (fun _ _ ↦ trivial) le_rfl)
      exact (h1.sub h2).eNorm.pow_const p
    rw [lintegral_congr_ae hcongr,
      lintegral_add_left' (hgrad_m_aesm.const_mul _),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg hp0.le ENNReal.ofReal_ne_top),
      add_mul]
    exact add_le_add (mul_le_mul_right (hφ_err_grad j k) _) (mul_le_mul_right (hφ_err_val j k) _)
  have hg_err_bd (k : ℕ) : ∫⁻ x, ‖mgradient I (uSeq k) x - g x‖ₑ ^ p ∂dV ≤
      C_gr * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) :=
    (lintegral_mono_ae (hB_ae_dom.mono fun _ h ↦ h k)).trans (hB_int k)
  have hle_hm : ∀ᵐ x ∂dV, ‖g x‖ₑ ≤ h_m x := by
    have hj_ae (j : Fin N) : ∀ᵐ x ∂dV, x ∈ PK j → ‖gj j x‖ₑ ≤ h_m x := by
      refine ae_chartEuclidParam_image_of_ae (I := I) (α j) isClosed_closedBall.measurableSet
        (hPK_t j) ?_
      filter_upwards [hW_bd j, ae_restrict_mem isClosed_closedBall.measurableSet] with z hz hmem
      rw [hgj_eq j (hPK_t j hmem)]; exact hz
    filter_upwards [ae_all_iff.2 hj_ae] with x hx
    calc ‖g x‖ₑ ≤ ∑ j : Fin N, ‖χ j x • gj j x‖ₑ := eNorm_sum_le _ _
      _ ≤ ∑ j : Fin N, ENNReal.ofReal (χ j x) * h_m x := Finset.sum_le_sum fun j _ ↦ by
            by_cases hmem : x ∈ PK j
            · rw [eNorm_smul, ← ofReal_norm, Real.norm_of_nonneg (hχ_nn j x)]
              exact mul_le_mul_right (hx j hmem) _
            · have h0 : χ j x = 0 :=
                image_eq_zero_of_notMem_tsupport fun ht ↦ hmem (hχ_supp j ht)
              simp [h0]
      _ = (∑ j : Fin N, ENNReal.ofReal (χ j x)) * h_m x := (Finset.sum_mul _ _ _).symm
      _ = ENNReal.ofReal (∑ j : Fin N, χ j x) * h_m x := by
            rw [ENNReal.ofReal_sum_of_nonneg fun j _ ↦ hχ_nn j x]
      _ = h_m x := by rw [hχ_sum x, ENNReal.ofReal_one, one_mul]
  have hcauchy_ae : ∀ᵐ x ∂dV, Tendsto (fun k ↦ ‖mgradient I (uSeq k) x - g x‖) atTop (𝓝 0) := by
    have htsum : ∫⁻ x, ∑' k, B k x ∂dV < ⊤ := by
      rw [lintegral_tsum fun k ↦ (hB_meas k).aemeasurable]
      calc ∑' k, ∫⁻ x, B k x ∂dV
          ≤ ∑' k, C_gr * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := tsum_le_tsum hB_int
        _ = C_gr * ∑' k, ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k) := ENNReal.tsum_mul_left
        _ < ⊤ := ENNReal.mul_lt_top hCgr_ne.lt_top <| by
            rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
              (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
            exact ENNReal.ofReal_lt_top
    filter_upwards [hB_ae_dom, ae_lt_top (Measurable.tsum hB_meas) htsum.ne] with x hdom hfin
    have ht0 : Tendsto (fun k ↦ B k x) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
    rw [Metric.tendsto_atTop]; intro ε hε
    have hδ_pos : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) ^ p :=
      ENNReal.rpow_pos (ENNReal.ofReal_pos.2 (half_pos hε)) ENNReal.ofReal_ne_top
    have hδ_lt : ENNReal.ofReal (ε / 2) ^ p < ENNReal.ofReal ε ^ p :=
      ENNReal.rpow_lt_rpow ((ENNReal.ofReal_lt_ofReal_iff hε).2 (half_lt_self hε)) hp0
    obtain ⟨K, hK⟩ := (ENNReal.tendsto_atTop_zero.1 ht0) (ENNReal.ofReal (ε / 2) ^ p) hδ_pos
    refine ⟨K, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    by_contra hge; push Not at hge
    have h1 : ENNReal.ofReal ε ^ p ≤ B k x :=
      ((ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hge) hp0.le).trans_eq
        (by rw [ofReal_norm])).trans (hdom k)
    exact (h1.trans (hK k hk)).not_gt hδ_lt
  have hg_aesm : AEStronglyMeasurable (fun x ↦ ‖g x‖) dV := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (fun k ↦ (continuous_norm_mgradient (huSeq_c1 k)).aestronglyMeasurable) ?_
    filter_upwards [hcauchy_ae] with x hx
    have hle : ∀ k, dist ‖mgradient I (uSeq k) x‖ ‖g x‖ ≤ ‖mgradient I (uSeq k) x - g x‖ :=
      fun k ↦ by rw [Real.dist_eq]; exact abs_norm_sub_norm_le _ _
    exact tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) hle hx
  have hdiff_g_aesm (k : ℕ) :
      AEStronglyMeasurable (fun x ↦ ‖mgradient I (uSeq k) x - g x‖) dV := by
    have hcont (m : ℕ) :
        Continuous (fun x ↦ ‖mgradient I (uSeq k) x - mgradient I (uSeq m) x‖) := by
      have heq : (fun x ↦ ‖mgradient I (uSeq k) x - mgradient I (uSeq m) x‖) =
          fun x ↦ ‖mgradient I (uSeq k - uSeq m) x‖ := funext fun x ↦ by
        congr 1; refine ext_inner_right ℝ fun w ↦ ?_
        rw [inner_sub_left, inner_mgradient, inner_mgradient, inner_mgradient]
        have := (((huSeq_c1 k).mdifferentiable one_ne_zero x).hasMFDerivAt.sub
          ((huSeq_c1 m).mdifferentiable one_ne_zero x).hasMFDerivAt).mfderiv
        exact (congrFun (congrArg DFunLike.coe this) w).symm
      rw [heq]; exact continuous_norm_mgradient ((huSeq_c1 k).sub (huSeq_c1 m))
    refine aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hcont m).aestronglyMeasurable) ?_
    filter_upwards [hcauchy_ae] with x hx
    have hle : ∀ m, dist ‖mgradient I (uSeq k) x - mgradient I (uSeq m) x‖
        ‖mgradient I (uSeq k) x - g x‖ ≤ ‖mgradient I (uSeq m) x - g x‖ := fun m ↦ by
      rw [Real.dist_eq]
      calc |‖mgradient I (uSeq k) x - mgradient I (uSeq m) x‖ -
              ‖mgradient I (uSeq k) x - g x‖|
          ≤ ‖(mgradient I (uSeq k) x - mgradient I (uSeq m) x) -
              (mgradient I (uSeq k) x - g x)‖ := abs_norm_sub_norm_le _ _
        _ = ‖-(mgradient I (uSeq m) x - g x)‖ := by congr 1; abel
        _ = ‖mgradient I (uSeq m) x - g x‖ := norm_neg _
    exact tendsto_iff_dist_tendsto_zero.2 <|
      squeeze_zero (fun _ ↦ dist_nonneg) hle hx
  have hg_lp : MemLp (fun x ↦ ‖g x‖) (ENNReal.ofReal p) dV := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top (ENNReal.ofReal_pos.2 hp0).ne'
      ENNReal.ofReal_ne_top hg_aesm, ENNReal.toReal_ofReal hp0.le]
    calc ∫⁻ x, ‖‖g x‖‖ₑ ^ p ∂dV = ∫⁻ x, ‖g x‖ₑ ^ p ∂dV :=
          lintegral_congr fun x ↦ by simp only [eNorm_norm]
      _ ≤ ∫⁻ x, h_m x ^ p ∂dV :=
          lintegral_mono_ae (hle_hm.mono fun _ h ↦ ENNReal.rpow_le_rpow h hp0.le)
      _ < ⊤ := hhm_lp
  have hdiff_u_pow_aesm (k : ℕ) :
      AEStronglyMeasurable (fun x ↦ |uSeq k x - u x| ^ p) dV :=
    (continuous_abs.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable
      ((huSeq_c1 k).continuous.aestronglyMeasurable.sub hu_lp.aestronglyMeasurable)
  have hdiff_g_pow_aesm (k : ℕ) :
      AEStronglyMeasurable (fun x ↦ ‖mgradient I (uSeq k) x - g x‖ ^ p) dV :=
    (continuous_id.rpow_const fun _ ↦ Or.inr hp0.le).comp_aestronglyMeasurable (hdiff_g_aesm k)
  refine ⟨g, (hasWeakMGradientLp_iff I p u g).2 ⟨hu_lp, hg_lp, uSeq, huSeq_c1, ?_, ?_, ?_, ?_⟩,
    hle_hm⟩
  · intro k
    refine ⟨hdiff_u_pow_aesm k, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x ↦ ‖|uSeq k x - u x| ^ p‖ₑ) = fun x ↦ ‖uSeq k x - u x‖ₑ ^ p :=
      funext fun x ↦ by
        rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.norm_eq_abs, ofReal_norm]
    rw [heq]
    exact (hu_err_bd k).trans_lt (ENNReal.mul_lt_top hCval_ne.lt_top ENNReal.ofReal_lt_top)
  · intro k
    refine ⟨hdiff_g_pow_aesm k, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun x ↦ ‖‖mgradient I (uSeq k) x - g x‖ ^ p‖ₑ) =
        fun x ↦ ‖mgradient I (uSeq k) x - g x‖ₑ ^ p := funext fun x ↦ by
      rw [← ofReal_norm, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [heq]
    exact (hg_err_bd k).trans_lt (ENNReal.mul_lt_top hCgr_ne.lt_top ENNReal.ofReal_lt_top)
  · refine squeeze_zero (fun k ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (fun k ↦ ?_) (by
        have h0 : Tendsto (fun k : ℕ ↦ C_val.toReal * (2 : ℝ)⁻¹ ^ k) atTop
            (𝓝 (C_val.toReal * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        simpa only [mul_zero] using h0)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hdiff_u_pow_aesm k)]
    have heq : (fun x ↦ ENNReal.ofReal (|uSeq k x - u x| ^ p)) =
        fun x ↦ ‖uSeq k x - u x‖ₑ ^ p := funext fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le, ← Real.norm_eq_abs, ofReal_norm]
    rw [heq]
    calc (∫⁻ x, ‖uSeq k x - u x‖ₑ ^ p ∂dV).toReal
        ≤ (C_val * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hCval_ne ENNReal.ofReal_ne_top) (hu_err_bd k)
      _ = C_val.toReal * (2 : ℝ)⁻¹ ^ k := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
  · refine squeeze_zero (fun k ↦ integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (fun k ↦ ?_) (by
        have h0 : Tendsto (fun k : ℕ ↦ C_gr.toReal * (2 : ℝ)⁻¹ ^ k) atTop (𝓝 (C_gr.toReal * 0)) :=
          tendsto_const_nhds.mul
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
        simpa only [mul_zero] using h0)
    rw [integral_eq_lintegral_of_nonneg_ae
      (Eventually.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) _)
      (hdiff_g_pow_aesm k)]
    have heq : (fun x ↦ ENNReal.ofReal (‖mgradient I (uSeq k) x - g x‖ ^ p)) =
        fun x ↦ ‖mgradient I (uSeq k) x - g x‖ₑ ^ p := funext fun x ↦ by
      rw [← ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp0.le, ofReal_norm]
    rw [heq]
    calc (∫⁻ x, ‖mgradient I (uSeq k) x - g x‖ₑ ^ p ∂dV).toReal
        ≤ (C_gr * ENNReal.ofReal ((2 : ℝ)⁻¹ ^ k)).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hCgr_ne ENNReal.ofReal_ne_top) (hg_err_bd k)
      _ = C_gr.toReal * (2 : ℝ)⁻¹ ^ k := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

end GlobalNewtonToW1p

end RiemannianManifold

end
