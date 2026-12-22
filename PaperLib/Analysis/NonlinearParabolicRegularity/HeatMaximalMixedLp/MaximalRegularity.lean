module

public import PaperLib.Analysis.NonlinearParabolicRegularity.HeatMaximalMixedLp.ResolventBounds
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Localized Parabolic Cylinder Maximal Regularity and Sharpness

Localizes the whole-space compactly supported `C^{1,2}` mixed-norm `L^m_t(ℝ; L^r_x(ℝ^N))` maximal
regularity estimate (`ResolventBounds`) to interior parabolic cylinders via smooth spatial and
temporal cutoffs uniformly in the cylinder center time `s₀`, accompanied by a compactly supported
non-vacuity witness and a caloric polynomial sharpness witness.

## Main declarations

* `PDE.exists_localized_heat_mixedLp_ennreal_le`: localized interior parabolic cylinder
  `eMixedLpNorm` bound for `ψ w_t` and `ψ Δ_y w`.
* `PDE.exists_localized_heat_timeDeriv_mixedLp_le`: localized interior real Bochner-integral
  mixed-norm maximal regularity estimate uniform in the cylinder center time `s₀`.
* `PDE.exists_compactSupport_heat_mixedLp_witness`: smooth compactly supported non-vacuity witness
  with strictly positive and finite mixed-norm time derivative.
* `PDE.not_exists_localized_heat_bound_without_lowerOrder`: caloric polynomial sharpness witness
  showing necessity of lower-order interior terms in localized parabolic maximal regularity.

## References

* Mohamed Ali Hamza, Hatem Zaag, *The Blow-Up Rate for a Non-Scaling Invariant Semilinear Heat
  Equation*, arXiv:2102.00768 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function Gradient InnerProductSpace Laplacian MeasureTheory
  Metric Real Set TauCeti TauCeti.PDE TopologicalSpace
open scoped ContDiff ENNReal Laplacian NNReal RealInnerProductSpace Topology

namespace PDE

private abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

section LocalizedMaximalRegularity

private lemma gradient_and_laplacian_eq_zero_of_notMem_ball {N : ℕ} {R : ℝ} (hR : 0 < R)
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_supp : ∀ y, y ∉ ball 0 (2 * R) → ψ y = 0)
    {y : Euc N} (hy : y ∉ ball 0 (2 * R)) :
    ∇ ψ y = 0 ∧ Δ ψ y = 0 := by
  have hy_norm : 2 * R ≤ ‖y‖ := by
    simpa only [mem_ball, dist_zero_right, not_lt] using hy
  have hy_pos : 0 < ‖y‖ := by linarith
  let yk : ℕ → Euc N := fun k => (1 + ((k : ℝ) + 1)⁻¹) • y
  have hyk_out : ∀ k : ℕ, yk k ∈ (closedBall (0 : Euc N) (2 * R))ᶜ := fun k => by
    rw [mem_compl_iff, mem_closedBall, dist_zero_right, not_le]
    have hinv_pos : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
    have hgt : 1 * ‖y‖ < (1 + ((k : ℝ) + 1)⁻¹) * ‖y‖ :=
      mul_lt_mul_of_pos_right (by linarith) hy_pos
    have hnorm : ‖yk k‖ = (1 + ((k : ℝ) + 1)⁻¹) * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    linarith
  have hyk_ev : ∀ k : ℕ, ψ =ᶠ[𝓝 (yk k)] 0 := fun k => by
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds (hyk_out k)] with z hz
    exact hψ_supp z fun hzb => hz (ball_subset_closedBall hzb)
  have hyk_grad : ∀ k : ℕ, ∇ ψ (yk k) = 0 := fun k => by
    rw [TauCeti.gradient_eq_zero_iff]
    exact ((hasFDerivAt_const (0 : ℝ) (yk k)).congr_of_eventuallyEq (hyk_ev k)).fderiv
  have hyk_lap : ∀ k : ℕ, Δ ψ (yk k) = 0 := fun k => by
    have hev : Δ ψ =ᶠ[𝓝 (yk k)] Δ (fun _ : Euc N => (0 : ℝ)) := laplacian_congr_nhds (hyk_ev k)
    simpa using hev.self_of_nhds
  have hyk_lim : Tendsto yk atTop (𝓝 y) := by
    have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa only [add_zero, one_smul] using
      ((tendsto_const_nhds (x := (1 : ℝ))).add h0).smul_const y
  have hgrad_cont : Continuous (∇ ψ) := hψ.continuous_gradient (by norm_num)
  have hlap_cont : Continuous (Δ ψ) := hψ.continuous_laplacian
  refine ⟨?_, ?_⟩
  · exact tendsto_nhds_unique (hgrad_cont.tendsto y |>.comp hyk_lim)
      (tendsto_const_nhds.congr fun k => (hyk_grad k).symm)
  · exact tendsto_nhds_unique (hlap_cont.tendsto y |>.comp hyk_lim)
      (tendsto_const_nhds.congr fun k => (hyk_lap k).symm)

private lemma exists_spatial_cutoff_bounds {N : ℕ} {R : ℝ} (hR : 0 < R)
    {ψ : Euc N → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_supp : ∀ y, y ∉ ball 0 (2 * R) → ψ y = 0) :
    ∃ Mψ : ℝ, 0 < Mψ ∧ ∀ y : Euc N, |ψ y| ≤ Mψ ∧ ‖∇ ψ y‖ ≤ Mψ ∧ |Δ ψ y| ≤ Mψ := by
  have hc0 : HasCompactSupport ψ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      fun y hy => ball_subset_closedBall (by by_contra h; exact hy (hψ_supp y h))
  have hc1 : HasCompactSupport (∇ ψ) :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      fun y hy => ball_subset_closedBall (by
        by_contra h
        exact hy (gradient_and_laplacian_eq_zero_of_notMem_ball hR hψ hψ_supp h).1)
  have hc2 : HasCompactSupport (Δ ψ) := hc0.laplacian
  obtain ⟨B₀, hB₀⟩ := hψ.continuous.bounded_above_of_compact_support hc0
  obtain ⟨B₁, hB₁⟩ := (hψ.continuous_gradient (by norm_num)).bounded_above_of_compact_support hc1
  obtain ⟨B₂, hB₂⟩ := hψ.continuous_laplacian.bounded_above_of_compact_support hc2
  let Mψ : ℝ := max 1 (max B₀ (max B₁ B₂))
  refine ⟨Mψ, lt_of_lt_of_le one_pos (le_max_left _ _), fun y => ⟨?_, ?_, ?_⟩⟩
  · exact (Real.norm_eq_abs _ ▸ hB₀ y).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hB₁ y).trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  · exact (Real.norm_eq_abs _ ▸ hB₂ y).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))

private def timeBump₀ : ContDiffBump (1 / 2 : ℝ) :=
  ⟨5 / 8, 3 / 4, by positivity, by norm_num⟩

private lemma exists_timeBump₀_deriv_bound :
    ∃ Mη : ℝ, 0 < Mη ∧ ∀ s : ℝ, |deriv timeBump₀ s| ≤ Mη := by
  have hcont : Continuous (deriv timeBump₀) :=
    (timeBump₀.contDiff (n := 2)).continuous_deriv (by norm_num)
  have hsupp : HasCompactSupport (deriv timeBump₀) := timeBump₀.hasCompactSupport.deriv
  obtain ⟨B, hB⟩ := hcont.bounded_above_of_compact_support hsupp
  exact ⟨max 1 B, lt_of_lt_of_le one_pos (le_max_left _ _),
    fun s => (Real.norm_eq_abs _ ▸ hB s).trans (le_max_right _ _)⟩

private lemma timeBump₀_eq_one_and_deriv_eq_zero_of_mem {s₀ τ : ℝ}
    (hτ : τ ∈ Icc s₀ (s₀ + 1)) :
    timeBump₀ (τ - s₀) = 1 ∧ deriv (fun s => timeBump₀ (s - s₀)) τ = 0 := by
  have hin : τ - s₀ ∈ ball (1 / 2 : ℝ) (5 / 8) := by
    rw [mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hev : (fun s : ℝ => timeBump₀ (s - s₀)) =ᶠ[𝓝 τ] fun _ => (1 : ℝ) := by
    have hcont_sub : Continuous (fun s : ℝ => s - s₀) := continuous_id.sub continuous_const
    filter_upwards [(isOpen_ball.preimage hcont_sub).mem_nhds hin] with s hs
    exact timeBump₀.one_of_mem_closedBall (ball_subset_closedBall hs)
  exact ⟨hev.self_of_nhds, ((hasDerivAt_const τ (1 : ℝ)).congr_of_eventuallyEq hev).deriv⟩

private lemma timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem {s₀ τ : ℝ}
    (hτ : τ ∉ Icc (s₀ - 1 / 2) (s₀ + 3 / 2)) :
    timeBump₀ (τ - s₀) = 0 ∧ deriv (fun s => timeBump₀ (s - s₀)) τ = 0 := by
  have hdist : 3 / 4 < |(τ - s₀) - 1 / 2| := by
    by_contra hle
    push Not at hle
    rw [abs_le] at hle
    exact hτ ⟨by linarith, by linarith⟩
  have hout : τ - s₀ ∈ (closedBall (1 / 2 : ℝ) (3 / 4))ᶜ := by
    rw [mem_compl_iff, mem_closedBall, Real.dist_eq, not_le]
    exact hdist
  have hev : (fun s : ℝ => timeBump₀ (s - s₀)) =ᶠ[𝓝 τ] 0 := by
    have hcont_sub : Continuous (fun s : ℝ => s - s₀) := continuous_id.sub continuous_const
    filter_upwards [(isClosed_closedBall.isOpen_compl.preimage hcont_sub).mem_nhds hout] with s hs
    by_contra hne
    have hmem : s - s₀ ∈ support timeBump₀ := hne
    rw [timeBump₀.support_eq, show timeBump₀.rOut = 3 / 4 from rfl] at hmem
    exact hs (ball_subset_closedBall hmem)
  exact ⟨hev.self_of_nhds, ((hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev).deriv⟩

private lemma continuous_of_slab_and_compl {N : ℕ} {s₀ : ℝ} {F : Euc N × ℝ → ℝ}
    (h1 : ContinuousOn F (univ ×ˢ Ioo (s₀ - 1) (s₀ + 2)))
    (h2 : ∀ z : Euc N × ℝ, z.2 ∉ Icc (s₀ - 1 / 2) (s₀ + 3 / 2) → F z = 0) :
    Continuous F := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z.2 ∈ Ioo (s₀ - 1) (s₀ + 2)
  · exact h1.continuousAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hz⟩)
  · have hout : z.2 ∈ (Icc (s₀ - 1 / 2) (s₀ + 3 / 2))ᶜ := by
      intro hmem
      exact hz ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    have hev : F =ᶠ[𝓝 z] 0 := by
      filter_upwards [(isOpen_univ.prod isClosed_Icc.isOpen_compl).mem_nhds ⟨trivial, hout⟩]
        with q hq
      exact h2 q hq.2
    exact continuousAt_const.congr hev.symm

private lemma laplacian_const_mul_prod {N : ℕ} (c : ℝ) {ψ u : Euc N → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hu : ContDiff ℝ 2 u) (y : Euc N) :
    Δ (fun x => c * (ψ x * u x)) y =
      c * (ψ y * Δ u y + 2 * ⟪∇ ψ y, ∇ u y⟫_ℝ + u y * Δ ψ y) := by
  have hc_grad : ∇ (fun _ : Euc N => c) y = 0 :=
    TauCeti.gradient_eq_zero_iff.2 (fderiv_const_apply c)
  have hc_lap : Δ (fun _ : Euc N => c) y = 0 := by simp
  rw [contDiffAt_const.laplacian_fun_mul (hψ.mul hu).contDiffAt, hc_grad, hc_lap,
    inner_zero_left, mul_zero, mul_zero, add_zero, add_zero,
    hψ.contDiffAt.laplacian_fun_mul hu.contDiffAt]

private lemma eMixedLpNorm_eq_restrict_of_vanish {N : ℕ} {r m : ℝ≥0∞}
    (hm0 : m ≠ 0) (hmt : m ≠ ⊤)
    {A : Set (Euc N)} (hA : MeasurableSet A) {B : Set ℝ} (hB : MeasurableSet B)
    {G : Euc N × ℝ → ℝ} (hG : Continuous G)
    (hvan : ∀ z : Euc N × ℝ, z.1 ∉ A ∨ z.2 ∉ B → G z = 0) :
    eMixedLpNorm G r m volume volume =
      eMixedLpNorm G r m (volume.restrict A) (volume.restrict B) := by
  have hG_prod : AEStronglyMeasurable G
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]; exact hG.aestronglyMeasurable
  have hG_rest : AEStronglyMeasurable G ((volume.restrict A).prod (volume.restrict B)) :=
    hG_prod.mono_measure (Measure.prod_mono Measure.restrict_le_self Measure.restrict_le_self)
  have hslice : ∀ τ : ℝ, eLpNorm (fun x : Euc N => G (x, τ)) r volume =
      B.indicator (fun t => eLpNorm (fun x : Euc N => G (x, t)) r (volume.restrict A)) τ := by
    intro τ
    by_cases hτ : τ ∈ B
    · rw [indicator_of_mem hτ]
      have hind : (fun x : Euc N => G (x, τ)) = A.indicator (fun x : Euc N => G (x, τ)) := by
        ext x
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx, hvan (x, τ) (Or.inl hx)]
      conv_lhs => rw [hind]
      exact eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet
    · rw [indicator_of_notMem hτ]
      have h0 : (fun x : Euc N => G (x, τ)) = 0 := funext fun x => hvan (x, τ) (Or.inr hτ)
      rw [h0, eLpNorm_zero]
  have hm_pos : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  rw [eMixedLpNorm_def, eMixedLpNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt (hG_prod.eLpNorm_prod_left (p := r)),
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hm0 hmt (hG_rest.eLpNorm_prod_left (p := r))]
  congr 1
  have hfn : (fun t : ℝ => ‖eLpNorm (fun x : Euc N => G (x, t)) r volume‖ₑ ^ m.toReal) =
      B.indicator (fun t : ℝ =>
        ‖eLpNorm (fun x : Euc N => G (x, t)) r (volume.restrict A)‖ₑ ^ m.toReal) := by
    ext τ
    rw [hslice τ]
    by_cases hτ : τ ∈ B
    · simp [hτ]
    · simp [hτ, ENNReal.zero_rpow_of_pos hm_pos]
  rw [hfn, lintegral_indicator hB]

private lemma deriv_sub_const_eq {g : ℝ → ℝ} (hg : Differentiable ℝ g) (s₀ τ : ℝ) :
    deriv (fun s => g (s - s₀)) τ = deriv g (τ - s₀) := by
  have hd : HasDerivAt (fun s => g (s - s₀)) (deriv g (τ - s₀) * 1) τ :=
    (hg (τ - s₀)).hasDerivAt.comp τ ((hasDerivAt_id' τ).sub_const s₀)
  simpa only [mul_one] using hd.deriv

private lemma combine_localized_ennreal_bounds {C₀ Mψ Mη : ℝ}
    (hC₀0 : 0 < C₀) (hMψ0 : 0 < Mψ) (_hMη0 : 0 < Mη)
    {L₁ L₂ B₁ B₂ D₁ D₂ E_f E_g E_w : ℝ≥0∞}
    (hmain : B₁ + B₂ ≤ ENNReal.ofReal C₀ * (D₁ + D₂))
    (hlhs₁ : L₁ ≤ B₁)
    (hlhs₂ : L₂ ≤ B₂ + ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal Mψ * E_w)
    (hv_bd : D₂ ≤ ENNReal.ofReal Mψ * E_w)
    (hdiff_bd : D₁ ≤ ENNReal.ofReal Mψ * E_f + ENNReal.ofReal (2 * Mψ) * E_g +
      ENNReal.ofReal ((Mη + 1) * Mψ) * E_w) :
    L₁ + L₂ ≤ ENNReal.ofReal ((C₀ + 1) * ((Mη + 3) * Mψ)) * (E_f + E_g + E_w) := by
  let K_M : ℝ := (Mη + 3) * Mψ
  have hK_M_pos : 0 ≤ K_M := by positivity
  have hsum_rhs : D₁ + D₂ ≤ ENNReal.ofReal K_M * (E_f + E_g + E_w) := by
    have h1 : ENNReal.ofReal Mψ ≤ ENNReal.ofReal K_M :=
      ENNReal.ofReal_le_ofReal (by dsimp only [K_M]; nlinarith)
    have h2 : ENNReal.ofReal (2 * Mψ) ≤ ENNReal.ofReal K_M :=
      ENNReal.ofReal_le_ofReal (by dsimp only [K_M]; nlinarith)
    have h3 : ENNReal.ofReal ((Mη + 1) * Mψ) + ENNReal.ofReal Mψ ≤ ENNReal.ofReal K_M := by
      rw [← ENNReal.ofReal_add (by positivity) hMψ0.le]
      exact ENNReal.ofReal_le_ofReal (by dsimp only [K_M]; nlinarith)
    calc D₁ + D₂
        ≤ (ENNReal.ofReal Mψ * E_f + ENNReal.ofReal (2 * Mψ) * E_g +
            ENNReal.ofReal ((Mη + 1) * Mψ) * E_w) + ENNReal.ofReal Mψ * E_w :=
          add_le_add hdiff_bd hv_bd
      _ = ENNReal.ofReal Mψ * E_f + ENNReal.ofReal (2 * Mψ) * E_g +
            (ENNReal.ofReal ((Mη + 1) * Mψ) + ENNReal.ofReal Mψ) * E_w := by ring
      _ ≤ ENNReal.ofReal K_M * E_f + ENNReal.ofReal K_M * E_g +
            ENNReal.ofReal K_M * E_w := by gcongr
      _ = ENNReal.ofReal K_M * (E_f + E_g + E_w) := by ring
  have hrem_le : ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal Mψ * E_w ≤
      ENNReal.ofReal K_M * (E_f + E_g + E_w) := by
    have h2 : ENNReal.ofReal (2 * Mψ) ≤ ENNReal.ofReal K_M :=
      ENNReal.ofReal_le_ofReal (by dsimp only [K_M]; nlinarith)
    have h3 : ENNReal.ofReal Mψ ≤ ENNReal.ofReal K_M :=
      ENNReal.ofReal_le_ofReal (by dsimp only [K_M]; nlinarith)
    calc ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal Mψ * E_w
        ≤ ENNReal.ofReal K_M * E_g + ENNReal.ofReal K_M * E_w := by gcongr
      _ ≤ ENNReal.ofReal K_M * E_f + ENNReal.ofReal K_M * E_g +
            ENNReal.ofReal K_M * E_w := by
          rw [add_assoc]
          exact le_add_self
      _ = ENNReal.ofReal K_M * (E_f + E_g + E_w) := by ring
  calc L₁ + L₂
      ≤ B₁ + (B₂ + ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal Mψ * E_w) :=
        add_le_add hlhs₁ hlhs₂
    _ = (B₁ + B₂) + (ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal Mψ * E_w) := by ring
    _ ≤ ENNReal.ofReal C₀ * (ENNReal.ofReal K_M * (E_f + E_g + E_w)) +
          ENNReal.ofReal K_M * (E_f + E_g + E_w) :=
        add_le_add (hmain.trans (mul_le_mul_right hsum_rhs _)) hrem_le
    _ = ENNReal.ofReal ((C₀ + 1) * ((Mη + 3) * Mψ)) * (E_f + E_g + E_w) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₀0.le]
        have hadd : ENNReal.ofReal (C₀ * K_M) + ENNReal.ofReal K_M =
            ENNReal.ofReal ((C₀ + 1) * ((Mη + 3) * Mψ)) := by
          rw [← ENNReal.ofReal_add (mul_nonneg hC₀0.le hK_M_pos) hK_M_pos]
          dsimp only [K_M]
          ring_nf
        rw [← hadd]
        ring

private lemma continuousOn_swap_uncurry {α β γ : Type*} [TopologicalSpace α]
    [TopologicalSpace β] [TopologicalSpace γ] {f : β → α → γ}
    {S : Set (α × β)} {T : Set (β × α)}
    (hf : ContinuousOn (Function.uncurry f) T) (hmaps : MapsTo Prod.swap S T) :
    ContinuousOn (fun z : α × β => f z.2 z.1) S :=
  (hf.comp continuous_swap.continuousOn hmaps).congr (by rintro ⟨_, _⟩ _; rfl)

/-- **Localized interior mixed-norm parabolic maximal regularity (`eMixedLpNorm` form)**:
uniform in `s₀ : ℝ`, controls `ψ w_t` and `ψ Δ_y w` on `B_{2R}(0) × [s₀, s₀ + 1]` by the
inhomogeneous heat forcing and lower-order `w, ∇_y w` norms on
`B_{2R}(0) × [s₀ - 1/2, s₀ + 3/2]`. -/
theorem exists_localized_heat_mixedLp_ennreal_le {N : ℕ}
    {r m : ℝ≥0∞} (hr1 : 1 < r) (hrt : r < ⊤) (hm1 : 1 < m) (hmt : m < ⊤)
    {R : ℝ} (hR : 0 < R) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_supp : ∀ y, y ∉ Metric.ball 0 (2 * R) → ψ y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s₀ : ℝ) {w w_t : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      ContinuousOn (Function.uncurry w) (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry w_t) (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry fun τ y => ∇ (w τ) y)
        (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry fun τ y => Δ (w τ) y)
        (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      (∀ τ ∈ Set.Ioo (s₀ - 1) (s₀ + 2), ContDiff ℝ 2 (w τ)) →
      (∀ τ ∈ Set.Ioo (s₀ - 1) (s₀ + 2), ∀ y, HasDerivAt (fun τ' => w τ' y) (w_t τ y) τ) →
        eMixedLpNorm (fun z => ψ z.1 * w_t z.2 z.1) r m
          (volume.restrict (Metric.ball 0 (2 * R)))
          (volume.restrict (Set.Icc s₀ (s₀ + 1))) +
        eMixedLpNorm (fun z => ψ z.1 * Δ (w z.2) z.1) r m
          (volume.restrict (Metric.ball 0 (2 * R)))
          (volume.restrict (Set.Icc s₀ (s₀ + 1))) ≤
        ENNReal.ofReal C *
          (eMixedLpNorm (fun z => w_t z.2 z.1 - Δ (w z.2) z.1) r m
              (volume.restrict (Metric.ball 0 (2 * R)))
              (volume.restrict (Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2))) +
            eMixedLpNorm (fun z => ‖∇ (w z.2) z.1‖) r m
              (volume.restrict (Metric.ball 0 (2 * R)))
              (volume.restrict (Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2))) +
            eMixedLpNorm (fun z => w z.2 z.1) r m
              (volume.restrict (Metric.ball 0 (2 * R)))
              (volume.restrict (Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2)))) := by
  obtain ⟨C₀, hC₀0, hC₀⟩ := exists_c12_compactSupport_heat_mixedLp_le N hr1 hrt hm1 hmt
  obtain ⟨Mψ, hMψ0, hMψ⟩ := exists_spatial_cutoff_bounds hR hψ hψ_supp
  obtain ⟨Mη, hMη0, hMη⟩ := exists_timeBump₀_deriv_bound
  let C_out : ℝ := (C₀ + 1) * ((Mη + 3) * Mψ)
  refine ⟨C_out, by positivity,
    fun s₀ {w w_t} hw_on hwt_on hgw_on hlw_on hw_c2 hw_deriv => ?_⟩
  let B₂ : Set (Euc N) := ball 0 (2 * R)
  let I_in : Set ℝ := Icc s₀ (s₀ + 1)
  let I_out : Set ℝ := Icc (s₀ - 1 / 2) (s₀ + 3 / 2)
  let I_open : Set ℝ := Ioo (s₀ - 1) (s₀ + 2)
  let μX : Measure (Euc N) := volume.restrict B₂
  let ν_in : Measure ℝ := volume.restrict I_in
  let ν_out : Measure ℝ := volume.restrict I_out
  let η : ℝ → ℝ := fun τ => timeBump₀ (τ - s₀)
  have hη_c2 : ContDiff ℝ 2 η :=
    (timeBump₀.contDiff (n := 2)).comp (contDiff_id.sub contDiff_const)
  have hη_le : ∀ τ : ℝ, |η τ| ≤ 1 := fun τ => by
    rw [abs_of_nonneg timeBump₀.nonneg]; exact timeBump₀.le_one
  have hη'_le : ∀ τ : ℝ, |deriv η τ| ≤ Mη := fun τ => by
    rw [deriv_sub_const_eq ((timeBump₀.contDiff (n := 2)).differentiable (by norm_num)) s₀ τ]
    exact hMη (τ - s₀)
  let v : Euc N × ℝ → ℝ := fun z =>
    if z.2 ∈ I_open then η z.2 * (ψ z.1 * w z.2 z.1) else 0
  let v_t : Euc N × ℝ → ℝ := fun z =>
    if z.2 ∈ I_open then deriv η z.2 * (ψ z.1 * w z.2 z.1) + η z.2 * (ψ z.1 * w_t z.2 z.1) else 0
  let vlap : Euc N × ℝ → ℝ := fun z => Δ (fun x => v (x, z.2)) z.1
  have hswap_maps : MapsTo Prod.swap
      ((univ : Set (Euc N)) ×ˢ I_open) (I_open ×ˢ (univ : Set (Euc N))) :=
    fun _ hz => ⟨hz.2, hz.1⟩
  have hw_swap : ContinuousOn (fun z : Euc N × ℝ => w z.2 z.1) (univ ×ˢ I_open) :=
    continuousOn_swap_uncurry hw_on hswap_maps
  have hwt_swap : ContinuousOn (fun z : Euc N × ℝ => w_t z.2 z.1) (univ ×ˢ I_open) :=
    continuousOn_swap_uncurry hwt_on hswap_maps
  have hgw_swap : ContinuousOn (fun z : Euc N × ℝ => ∇ (w z.2) z.1) (univ ×ˢ I_open) :=
    continuousOn_swap_uncurry hgw_on hswap_maps
  have hlw_swap : ContinuousOn (fun z : Euc N × ℝ => Δ (w z.2) z.1) (univ ×ˢ I_open) :=
    continuousOn_swap_uncurry hlw_on hswap_maps
  have hv_cont : Continuous v := by
    refine continuous_of_slab_and_compl (s₀ := s₀) ?_ (fun z hz => ?_)
    · refine ((hη_c2.continuous.comp continuous_snd).continuousOn.mul
        ((hψ.continuous.comp continuous_fst).continuousOn.mul hw_swap)).congr
        fun z hz => by simp only [v, hz.2, ↓reduceIte]; rfl
    · simp [v, η, (timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem hz).1]
  have hv_supp : HasCompactSupport v := by
    refine HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Euc N) (2 * R)).prod (isCompact_Icc (a := s₀ - 1 / 2)
        (b := s₀ + 3 / 2))) fun z hz => ⟨?_, ?_⟩
    · by_contra hx
      have hx' : z.1 ∉ B₂ := fun hmem => hx (ball_subset_closedBall hmem)
      exact hz (by simp [v, hψ_supp z.1 hx'])
    · by_contra ht
      exact hz (by simp [v, η, (timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem ht).1])
  have hvt_cont : Continuous v_t := by
    refine continuous_of_slab_and_compl (s₀ := s₀) ?_ (fun z hz => ?_)
    · have hη'_cont : Continuous (deriv η) := hη_c2.continuous_deriv (by norm_num)
      refine (((hη'_cont.comp continuous_snd).continuousOn.mul
        ((hψ.continuous.comp continuous_fst).continuousOn.mul hw_swap)).add
        ((hη_c2.continuous.comp continuous_snd).continuousOn.mul
          ((hψ.continuous.comp continuous_fst).continuousOn.mul hwt_swap))).congr
        fun z hz => by simp only [v_t, hz.2, ↓reduceIte]; rfl
    · obtain ⟨h0, hd0⟩ := timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem hz
      simp [v_t, η, h0, hd0]
  have hv_deriv : ∀ y τ, HasDerivAt (fun s => v (y, s)) (v_t (y, τ)) τ := fun y τ => by
    by_cases hτ : τ ∈ I_open
    · have hev : (fun s => v (y, s)) =ᶠ[𝓝 τ] fun s => η s * (ψ y * w s y) := by
        filter_upwards [isOpen_Ioo.mem_nhds hτ] with s hs
        simp only [v, I_open, hs, ↓reduceIte]
      have hdη : HasDerivAt η (deriv η τ) τ :=
        (hη_c2.differentiable (by norm_num) τ).hasDerivAt
      have hdw : HasDerivAt (fun s => ψ y * w s y) (ψ y * w_t τ y) τ :=
        (hw_deriv τ hτ y).const_mul (ψ y)
      simpa only [v_t, hτ, ↓reduceIte] using (hdη.mul hdw).congr_of_eventuallyEq hev
    · have hout : τ ∈ I_outᶜ := fun hmem =>
        hτ ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      have hev : (fun s => v (y, s)) =ᶠ[𝓝 τ] 0 := by
        filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hout] with s hs
        simp [v, η, (timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem hs).1]
      obtain ⟨h0, hd0⟩ := timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem hout
      have hvt0 : v_t (y, τ) = 0 := by simp [v_t, η, h0, hd0]
      rw [hvt0]
      exact (hasDerivAt_const τ (0 : ℝ)).congr_of_eventuallyEq hev
  have hv_slice_c2 : ∀ τ : ℝ, ContDiff ℝ 2 (fun x => v (x, τ)) := fun τ => by
    by_cases hτ : τ ∈ I_open
    · simpa only [v, hτ, ↓reduceIte] using contDiff_const.mul (hψ.mul (hw_c2 τ hτ))
    · simpa only [v, hτ, ↓reduceIte] using contDiff_const
  have hvlap_formula : ∀ z : Euc N × ℝ,
      vlap z =
        if z.2 ∈ I_open then
          η z.2 * (ψ z.1 * Δ (w z.2) z.1 + 2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ +
            w z.2 z.1 * Δ ψ z.1)
        else 0 := fun z => by
    by_cases hτ : z.2 ∈ I_open
    · simp only [vlap, v, hτ, ↓reduceIte]
      exact laplacian_const_mul_prod (η z.2) hψ (hw_c2 z.2 hτ) z.1
    · simp [vlap, v, hτ]
  have hvlap_cont : Continuous vlap := by
    refine continuous_of_slab_and_compl (s₀ := s₀) ?_ (fun z hz => ?_)
    · have h1 : ContinuousOn (fun z : Euc N × ℝ => ψ z.1 * Δ (w z.2) z.1) (univ ×ˢ I_open) :=
        (hψ.continuous.comp continuous_fst).continuousOn.mul hlw_swap
      have h2 : ContinuousOn (fun z : Euc N × ℝ => 2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ)
          (univ ×ˢ I_open) :=
        continuousOn_const.mul
          (((hψ.continuous_gradient (by norm_num)).comp continuous_fst).continuousOn.inner
            hgw_swap)
      have h3 : ContinuousOn (fun z : Euc N × ℝ => w z.2 z.1 * Δ ψ z.1) (univ ×ˢ I_open) :=
        hw_swap.mul (hψ.continuous_laplacian.comp continuous_fst).continuousOn
      refine ((hη_c2.continuous.comp continuous_snd).continuousOn.mul ((h1.add h2).add h3)).congr
        fun z hz => by rw [hvlap_formula z]; simp [I_open, hz.2]
    · rw [hvlap_formula z]
      simp [η, (timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem hz).1]
  have hmain := hC₀ hv_cont hv_supp hvt_cont hv_deriv hv_slice_c2 hvlap_cont
  change eMixedLpNorm v_t r m volume volume + eMixedLpNorm vlap r m volume volume ≤
    ENNReal.ofReal C₀ *
      (eMixedLpNorm (v_t - vlap) r m volume volume + eMixedLpNorm v r m volume volume) at hmain
  have hsub_in_open : ∀ {τ : ℝ}, τ ∈ I_in → τ ∈ I_open :=
    fun hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsub_in_out : I_in ⊆ I_out :=
    fun _ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hsub_out_open : I_out ⊆ I_open :=
    fun _ hτ => ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hmeas_out : ∀ {F : Euc N × ℝ → ℝ}, ContinuousOn F (univ ×ˢ I_open) →
      AEStronglyMeasurable F (μX.prod ν_out) := fun {F} hF => by
    rw [Measure.prod_restrict]
    exact (hF.mono (Set.prod_mono (subset_univ B₂) hsub_out_open)).aestronglyMeasurable
      (measurableSet_ball.prod measurableSet_Icc)
  have hmeas_in : ∀ {F : Euc N × ℝ → ℝ}, ContinuousOn F (univ ×ˢ I_open) →
      AEStronglyMeasurable F (μX.prod ν_in) := fun {F} hF =>
    (hmeas_out hF).mono_measure
      (Measure.prod_mono le_rfl (Measure.restrict_mono hsub_in_out le_rfl))
  let E_f : ℝ≥0∞ := eMixedLpNorm (fun z => w_t z.2 z.1 - Δ (w z.2) z.1) r m μX ν_out
  let E_g : ℝ≥0∞ := eMixedLpNorm (fun z => ‖∇ (w z.2) z.1‖) r m μX ν_out
  let E_w : ℝ≥0∞ := eMixedLpNorm (fun z => w z.2 z.1) r m μX ν_out
  have hEf_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => w_t z.2 z.1 - Δ (w z.2) z.1)
      (μX.prod ν_out) := hmeas_out (hwt_swap.sub hlw_swap)
  have hEg_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => ‖∇ (w z.2) z.1‖) (μX.prod ν_out) :=
    hmeas_out hgw_swap.norm
  have hEw_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => w z.2 z.1) (μX.prod ν_out) :=
    hmeas_out hw_swap
  -- Step A: Bound interior norms on `B₂ ×ˢ I_in` by `v_t`, `vlap`, and lower-order terms.
  have hlhs_vt : eMixedLpNorm (fun z => ψ z.1 * w_t z.2 z.1) r m μX ν_in ≤
      eMixedLpNorm v_t r m volume volume := by
    have hae : (fun z : Euc N × ℝ => ψ z.1 * w_t z.2 z.1) =ᵐ[μX.prod ν_in] v_t := by
      rw [Filter.EventuallyEq, Measure.prod_restrict, ae_restrict_iff'
        (measurableSet_ball.prod measurableSet_Icc)]
      refine ae_of_all _ fun z ⟨_, hτ⟩ => ?_
      obtain ⟨hη1, hη'0⟩ := timeBump₀_eq_one_and_deriv_eq_zero_of_mem hτ
      simp [v_t, hsub_in_open hτ, η, hη1, hη'0]
    have hvt_meas_in : AEStronglyMeasurable v_t (μX.prod ν_in) :=
      hmeas_in hvt_cont.continuousOn
    rw [eMixedLpNorm_congr_ae hae]
    exact eMixedLpNorm_mono_measure hvt_meas_in Measure.restrict_le_self
      Measure.restrict_le_self r m
  have hlhs_lap : eMixedLpNorm (fun z => ψ z.1 * Δ (w z.2) z.1) r m μX ν_in ≤
      eMixedLpNorm vlap r m volume volume + ENNReal.ofReal (2 * Mψ) * E_g +
        ENNReal.ofReal Mψ * E_w := by
    let G_in : Euc N × ℝ → ℝ := fun z =>
      ‖vlap z‖ + ((2 * Mψ) * ‖∇ (w z.2) z.1‖ + Mψ * |w z.2 z.1|)
    have hplap_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => ψ z.1 * Δ (w z.2) z.1)
        (μX.prod ν_in) :=
      hmeas_in ((hψ.continuous.comp continuous_fst).continuousOn.mul hlw_swap)
    have hpt : ∀ᵐ z ∂(μX.prod ν_in), ‖ψ z.1 * Δ (w z.2) z.1‖ ≤ G_in z := by
      rw [Measure.prod_restrict, ae_restrict_iff'
        (measurableSet_ball.prod measurableSet_Icc)]
      refine ae_of_all _ fun z ⟨_, hτ⟩ => ?_
      obtain ⟨hη1, _⟩ := timeBump₀_eq_one_and_deriv_eq_zero_of_mem hτ
      have hvlap_z : vlap z = ψ z.1 * Δ (w z.2) z.1 +
          2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ + w z.2 z.1 * Δ ψ z.1 := by
        rw [hvlap_formula z]
        simp [hsub_in_open hτ, η, hη1]
      have h_id : ψ z.1 * Δ (w z.2) z.1 =
          vlap z - 2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ - w z.2 z.1 * Δ ψ z.1 := by linarith
      have hcs : |⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ| ≤ Mψ * ‖∇ (w z.2) z.1‖ :=
        (abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_right (hMψ z.1).2.1 (norm_nonneg _))
      have hdl : |w z.2 z.1 * Δ ψ z.1| ≤ Mψ * |w z.2 z.1| := by
        rw [abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (hMψ z.1).2.2 (abs_nonneg _)
      rw [Real.norm_eq_abs, h_id]
      calc |vlap z - 2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ - w z.2 z.1 * Δ ψ z.1|
          ≤ |vlap z - 2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ| + |w z.2 z.1 * Δ ψ z.1| :=
            abs_sub _ _
        _ ≤ (|vlap z| + |2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ|) + |w z.2 z.1 * Δ ψ z.1| :=
            add_le_add (abs_sub _ _) le_rfl
        _ = ‖vlap z‖ + 2 * |⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ| + |w z.2 z.1 * Δ ψ z.1| := by
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        _ ≤ ‖vlap z‖ + 2 * (Mψ * ‖∇ (w z.2) z.1‖) + Mψ * |w z.2 z.1| := by gcongr
        _ = G_in z := by dsimp only [G_in]; ring
    have h1_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => ‖vlap z‖) (μX.prod ν_in) :=
      hmeas_in hvlap_cont.norm.continuousOn
    have h2_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => (2 * Mψ) • ‖∇ (w z.2) z.1‖)
        (μX.prod ν_in) := (hmeas_in hgw_swap.norm).const_smul (2 * Mψ)
    have h3_meas : AEStronglyMeasurable (fun z : Euc N × ℝ => Mψ • |w z.2 z.1|)
        (μX.prod ν_in) := (hmeas_in hw_swap.abs).const_smul Mψ
    calc eMixedLpNorm (fun z => ψ z.1 * Δ (w z.2) z.1) r m μX ν_in
        ≤ eMixedLpNorm G_in r m μX ν_in := eMixedLpNorm_mono_ae_real hplap_meas hpt r m
      _ ≤ eMixedLpNorm (fun z => ‖vlap z‖) r m μX ν_in +
            (eMixedLpNorm (fun z => (2 * Mψ) • ‖∇ (w z.2) z.1‖) r m μX ν_in +
              eMixedLpNorm (fun z => Mψ • |w z.2 z.1|) r m μX ν_in) := by
          refine (eMixedLpNorm_add_le hr1.le hm1.le (h1_meas.add (h2_meas.add h3_meas))).trans ?_
          exact add_le_add_right (eMixedLpNorm_add_le hr1.le hm1.le (h2_meas.add h3_meas)) _
      _ ≤ eMixedLpNorm vlap r m volume volume +
            (ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal Mψ * E_w) := by
          have hv1 : eMixedLpNorm (fun z => ‖vlap z‖) r m μX ν_in ≤
              eMixedLpNorm vlap r m volume volume := by
            have hnorm_eq : eMixedLpNorm (fun z => ‖vlap z‖) r m μX ν_in =
                eMixedLpNorm vlap r m μX ν_in := by
              refine le_antisymm
                (eMixedLpNorm_mono_ae h1_meas (ae_of_all _ fun z => by simp) r m)
                (eMixedLpNorm_mono_ae (hmeas_in hvlap_cont.continuousOn)
                  (ae_of_all _ fun z => by simp) r m)
            rw [hnorm_eq]
            exact eMixedLpNorm_mono_measure (hmeas_in hvlap_cont.continuousOn)
              Measure.restrict_le_self Measure.restrict_le_self r m
          have hv2 : eMixedLpNorm (fun z => (2 * Mψ) • ‖∇ (w z.2) z.1‖) r m μX ν_in ≤
              ENNReal.ofReal (2 * Mψ) * E_g := by
            change eMixedLpNorm ((2 * Mψ) • fun z : Euc N × ℝ => ‖∇ (w z.2) z.1‖) r m μX ν_in ≤ _
            rw [eMixedLpNorm_const_smul (2 * Mψ) (hmeas_in hgw_swap.norm),
              ← ofReal_norm, Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_right (eMixedLpNorm_mono_measure (hmeas_in hgw_swap.norm)
              le_rfl (Measure.restrict_mono hsub_in_out le_rfl) r m) _
          have hv3 : eMixedLpNorm (fun z => Mψ • |w z.2 z.1|) r m μX ν_in ≤
              ENNReal.ofReal Mψ * E_w := by
            change eMixedLpNorm (Mψ • fun z : Euc N × ℝ => |w z.2 z.1|) r m μX ν_in ≤ _
            rw [eMixedLpNorm_const_smul Mψ (hmeas_in hw_swap.abs),
              ← ofReal_norm, Real.norm_of_nonneg hMψ0.le]
            refine mul_le_mul_right ?_ _
            refine (eMixedLpNorm_mono_ae (g := fun z : Euc N × ℝ => w z.2 z.1)
              (hmeas_in hw_swap.abs) (ae_of_all _ fun z => by simp) r m).trans ?_
            exact eMixedLpNorm_mono_measure (hmeas_in hw_swap)
              le_rfl (Measure.restrict_mono hsub_in_out le_rfl) r m
          exact add_le_add hv1 (add_le_add hv2 hv3)
      _ = eMixedLpNorm vlap r m volume volume + ENNReal.ofReal (2 * Mψ) * E_g +
            ENNReal.ofReal Mψ * E_w := by rw [← add_assoc]
  -- Step B: Bound whole-space norms of `v` and `v_t - vlap` on `B₂ ×ˢ I_out`.
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm1).ne'
  have hv_bd : eMixedLpNorm v r m volume volume ≤ ENNReal.ofReal Mψ * E_w := by
    have hv_van : ∀ z : Euc N × ℝ, z.1 ∉ B₂ ∨ z.2 ∉ I_out → v z = 0 := fun z hz => by
      rcases hz with hx | ht
      · simp [v, hψ_supp z.1 hx]
      · simp [v, η, (timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem ht).1]
    rw [eMixedLpNorm_eq_restrict_of_vanish hm0 hmt.ne measurableSet_ball measurableSet_Icc
      hv_cont hv_van]
    have hpt : ∀ᵐ z ∂(μX.prod ν_out), ‖v z‖ ≤ (Mψ • fun q : Euc N × ℝ => |w q.2 q.1|) z := by
      rw [Measure.prod_restrict, ae_restrict_iff'
        (measurableSet_ball.prod measurableSet_Icc)]
      refine ae_of_all _ fun z ⟨_, hτ⟩ => ?_
      simp only [v, hsub_out_open hτ, ↓reduceIte, Real.norm_eq_abs, abs_mul, Pi.smul_apply,
        smul_eq_mul]
      calc |η z.2| * (|ψ z.1| * |w z.2 z.1|)
          ≤ 1 * (Mψ * |w z.2 z.1|) :=
            mul_le_mul (hη_le z.2)
              (mul_le_mul_of_nonneg_right (hMψ z.1).1 (abs_nonneg _))
              (by positivity) zero_le_one
        _ = Mψ * |w z.2 z.1| := one_mul _
    calc eMixedLpNorm v r m μX ν_out
        ≤ eMixedLpNorm (Mψ • fun q : Euc N × ℝ => |w q.2 q.1|) r m μX ν_out :=
          eMixedLpNorm_mono_ae_real (hmeas_out hv_cont.continuousOn) hpt r m
      _ = ENNReal.ofReal Mψ * eMixedLpNorm (fun q : Euc N × ℝ => |w q.2 q.1|) r m μX ν_out := by
          rw [eMixedLpNorm_const_smul Mψ (hmeas_out hw_swap.abs), ← ofReal_norm,
            Real.norm_of_nonneg hMψ0.le]
      _ ≤ ENNReal.ofReal Mψ * E_w :=
          mul_le_mul_right (eMixedLpNorm_mono_ae (hmeas_out hw_swap.abs)
            (ae_of_all _ fun z => by simp) r m) _
  have hdiff_bd : eMixedLpNorm (v_t - vlap) r m volume volume ≤
      ENNReal.ofReal Mψ * E_f + ENNReal.ofReal (2 * Mψ) * E_g +
        ENNReal.ofReal ((Mη + 1) * Mψ) * E_w := by
    have hdiff_van : ∀ z : Euc N × ℝ, z.1 ∉ B₂ ∨ z.2 ∉ I_out → (v_t - vlap) z = 0 :=
      fun z hz => by
        rcases hz with hx | ht
        · obtain ⟨hg0, hl0⟩ := gradient_and_laplacian_eq_zero_of_notMem_ball hR hψ hψ_supp hx
          have hp0 : ψ z.1 = 0 := hψ_supp z.1 hx
          simp only [Pi.sub_apply, v_t, hvlap_formula z, hp0, hg0, hl0, zero_mul, mul_zero,
            inner_zero_left, add_zero, ite_self, sub_zero]
        · obtain ⟨h0, hd0⟩ := timeBump₀_eq_zero_and_deriv_eq_zero_of_notMem ht
          simp only [Pi.sub_apply, v_t, hvlap_formula z, η, h0, hd0, zero_mul, add_zero,
            ite_self, sub_zero]
    rw [eMixedLpNorm_eq_restrict_of_vanish hm0 hmt.ne measurableSet_ball measurableSet_Icc
      (hvt_cont.sub hvlap_cont) hdiff_van]
    let H_out : Euc N × ℝ → ℝ := fun z =>
      Mψ • |w_t z.2 z.1 - Δ (w z.2) z.1| +
        ((2 * Mψ) • ‖∇ (w z.2) z.1‖ + ((Mη + 1) * Mψ) • |w z.2 z.1|)
    have hpt : ∀ᵐ z ∂(μX.prod ν_out), ‖(v_t - vlap) z‖ ≤ H_out z := by
      rw [Measure.prod_restrict, ae_restrict_iff'
        (measurableSet_ball.prod measurableSet_Icc)]
      refine ae_of_all _ fun z ⟨_, hτ⟩ => ?_
      have hopen : z.2 ∈ I_open := hsub_out_open hτ
      have hval : (v_t - vlap) z =
          η z.2 * ψ z.1 * (w_t z.2 z.1 - Δ (w z.2) z.1) +
            deriv η z.2 * ψ z.1 * w z.2 z.1 -
            2 * η z.2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ -
            η z.2 * w z.2 z.1 * Δ ψ z.1 := by
        simp only [Pi.sub_apply, v_t, hvlap_formula z, hopen, ↓reduceIte]
        ring
      have h1 : |η z.2 * ψ z.1 * (w_t z.2 z.1 - Δ (w z.2) z.1)| ≤
          Mψ * |w_t z.2 z.1 - Δ (w z.2) z.1| := by
        rw [abs_mul, abs_mul]
        calc |η z.2| * |ψ z.1| * |w_t z.2 z.1 - Δ (w z.2) z.1|
            ≤ (1 * Mψ) * |w_t z.2 z.1 - Δ (w z.2) z.1| :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul (hη_le z.2) (hMψ z.1).1 (abs_nonneg _) zero_le_one)
                (abs_nonneg _)
          _ = Mψ * |w_t z.2 z.1 - Δ (w z.2) z.1| := by ring
      have h2 : |deriv η z.2 * ψ z.1 * w z.2 z.1| ≤ Mη * Mψ * |w z.2 z.1| := by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (hη'_le z.2) (hMψ z.1).1 (abs_nonneg _) hMη0.le) (abs_nonneg _)
      have h3 : |2 * η z.2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ| ≤ 2 * Mψ * ‖∇ (w z.2) z.1‖ := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2)]
        have hcs : |⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ| ≤ Mψ * ‖∇ (w z.2) z.1‖ :=
          (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hMψ z.1).2.1 (norm_nonneg _))
        calc 2 * |η z.2| * |⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ|
            ≤ (2 * 1) * (Mψ * ‖∇ (w z.2) z.1‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (hη_le z.2) (by positivity)) hcs
                (abs_nonneg _) (by positivity)
          _ = 2 * Mψ * ‖∇ (w z.2) z.1‖ := by ring
      have h4 : |η z.2 * w z.2 z.1 * Δ ψ z.1| ≤ Mψ * |w z.2 z.1| := by
        rw [abs_mul, abs_mul]
        calc |η z.2| * |w z.2 z.1| * |Δ ψ z.1|
            ≤ 1 * |w z.2 z.1| * Mψ :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hη_le z.2) (abs_nonneg _))
                (hMψ z.1).2.2 (abs_nonneg _) (mul_nonneg zero_le_one (abs_nonneg _))
          _ = Mψ * |w z.2 z.1| := by ring
      rw [Real.norm_eq_abs, hval]
      dsimp only [H_out, smul_eq_mul]
      calc |η z.2 * ψ z.1 * (w_t z.2 z.1 - Δ (w z.2) z.1) +
              deriv η z.2 * ψ z.1 * w z.2 z.1 -
              2 * η z.2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ -
              η z.2 * w z.2 z.1 * Δ ψ z.1|
          ≤ |η z.2 * ψ z.1 * (w_t z.2 z.1 - Δ (w z.2) z.1) +
              deriv η z.2 * ψ z.1 * w z.2 z.1 -
              2 * η z.2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ| +
            |η z.2 * w z.2 z.1 * Δ ψ z.1| := abs_sub _ _
        _ ≤ (|η z.2 * ψ z.1 * (w_t z.2 z.1 - Δ (w z.2) z.1) +
              deriv η z.2 * ψ z.1 * w z.2 z.1| +
            |2 * η z.2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ|) +
            |η z.2 * w z.2 z.1 * Δ ψ z.1| :=
            add_le_add (abs_sub _ _) le_rfl
        _ ≤ ((|η z.2 * ψ z.1 * (w_t z.2 z.1 - Δ (w z.2) z.1)| +
              |deriv η z.2 * ψ z.1 * w z.2 z.1|) +
            |2 * η z.2 * ⟪∇ ψ z.1, ∇ (w z.2) z.1⟫_ℝ|) +
            |η z.2 * w z.2 z.1 * Δ ψ z.1| :=
            add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
        _ ≤ ((Mψ * |w_t z.2 z.1 - Δ (w z.2) z.1| + Mη * Mψ * |w z.2 z.1|) +
              2 * Mψ * ‖∇ (w z.2) z.1‖) + Mψ * |w z.2 z.1| := by gcongr
        _ = Mψ * |w_t z.2 z.1 - Δ (w z.2) z.1| +
              (2 * Mψ * ‖∇ (w z.2) z.1‖ + (Mη + 1) * Mψ * |w z.2 z.1|) := by ring
    have hEf_abs_meas : AEStronglyMeasurable
        (fun z : Euc N × ℝ => |w_t z.2 z.1 - Δ (w z.2) z.1|) (μX.prod ν_out) :=
      hmeas_out (hwt_swap.sub hlw_swap).abs
    have hEw_abs_meas : AEStronglyMeasurable
        (fun z : Euc N × ℝ => |w z.2 z.1|) (μX.prod ν_out) :=
      hmeas_out hw_swap.abs
    have hm1_out : AEStronglyMeasurable
        (fun z : Euc N × ℝ => Mψ • |w_t z.2 z.1 - Δ (w z.2) z.1|) (μX.prod ν_out) :=
      hEf_abs_meas.const_smul Mψ
    have hm2_out : AEStronglyMeasurable
        (fun z : Euc N × ℝ => (2 * Mψ) • ‖∇ (w z.2) z.1‖) (μX.prod ν_out) :=
      hEg_meas.const_smul (2 * Mψ)
    have hm3_out : AEStronglyMeasurable
        (fun z : Euc N × ℝ => ((Mη + 1) * Mψ) • |w z.2 z.1|) (μX.prod ν_out) :=
      hEw_abs_meas.const_smul ((Mη + 1) * Mψ)
    calc eMixedLpNorm (v_t - vlap) r m μX ν_out
        ≤ eMixedLpNorm H_out r m μX ν_out :=
          eMixedLpNorm_mono_ae_real (hmeas_out (hvt_cont.sub hvlap_cont).continuousOn) hpt r m
      _ ≤ eMixedLpNorm (fun z => Mψ • |w_t z.2 z.1 - Δ (w z.2) z.1|) r m μX ν_out +
            (eMixedLpNorm (fun z => (2 * Mψ) • ‖∇ (w z.2) z.1‖) r m μX ν_out +
              eMixedLpNorm (fun z => ((Mη + 1) * Mψ) • |w z.2 z.1|) r m μX ν_out) := by
          refine (eMixedLpNorm_add_le hr1.le hm1.le
            (hm1_out.add (hm2_out.add hm3_out))).trans ?_
          exact add_le_add_right (eMixedLpNorm_add_le hr1.le hm1.le (hm2_out.add hm3_out)) _
      _ ≤ ENNReal.ofReal Mψ * E_f +
            (ENNReal.ofReal (2 * Mψ) * E_g + ENNReal.ofReal ((Mη + 1) * Mψ) * E_w) := by
          have hb1 : eMixedLpNorm (fun z => Mψ • |w_t z.2 z.1 - Δ (w z.2) z.1|) r m μX ν_out ≤
              ENNReal.ofReal Mψ * E_f := by
            change eMixedLpNorm (Mψ • fun z : Euc N × ℝ => |w_t z.2 z.1 - Δ (w z.2) z.1|) r m
              μX ν_out ≤ _
            rw [eMixedLpNorm_const_smul Mψ hEf_abs_meas, ← ofReal_norm,
              Real.norm_of_nonneg hMψ0.le]
            exact mul_le_mul_right
              (eMixedLpNorm_mono_ae hEf_abs_meas (ae_of_all _ fun z => by simp) r m) _
          have hb2 : eMixedLpNorm (fun z => (2 * Mψ) • ‖∇ (w z.2) z.1‖) r m μX ν_out ≤
              ENNReal.ofReal (2 * Mψ) * E_g := by
            change eMixedLpNorm ((2 * Mψ) • fun z : Euc N × ℝ => ‖∇ (w z.2) z.1‖) r m μX ν_out ≤ _
            rw [eMixedLpNorm_const_smul (2 * Mψ) hEg_meas, ← ofReal_norm,
              Real.norm_of_nonneg (by positivity)]
          have hb3 : eMixedLpNorm (fun z => ((Mη + 1) * Mψ) • |w z.2 z.1|) r m μX ν_out ≤
              ENNReal.ofReal ((Mη + 1) * Mψ) * E_w := by
            change eMixedLpNorm (((Mη + 1) * Mψ) • fun z : Euc N × ℝ => |w z.2 z.1|) r m
              μX ν_out ≤ _
            rw [eMixedLpNorm_const_smul ((Mη + 1) * Mψ) hEw_abs_meas, ← ofReal_norm,
              Real.norm_of_nonneg (by positivity)]
            exact mul_le_mul_right
              (eMixedLpNorm_mono_ae hEw_abs_meas (ae_of_all _ fun z => by simp) r m) _
          exact add_le_add hb1 (add_le_add hb2 hb3)
      _ = ENNReal.ofReal Mψ * E_f + ENNReal.ofReal (2 * Mψ) * E_g +
            ENNReal.ofReal ((Mη + 1) * Mψ) * E_w := by rw [← add_assoc]
  exact combine_localized_ennreal_bounds hC₀0 hMψ0 hMη0 hmain hlhs_vt hlhs_lap hv_bd hdiff_bd

private lemma add_three_rpow_le (a b c : ℝ≥0∞) {m : ℝ} (hm : 0 ≤ m) :
    (a + b + c) ^ m ≤ 3 ^ m * (a ^ m + b ^ m + c ^ m) := by
  let M : ℝ≥0∞ := max a (max b c)
  have ha : a ≤ M := le_max_left _ _
  have hb : b ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hsum : a + b + c ≤ 3 * M := by
    calc a + b + c ≤ M + M + M := add_le_add (add_le_add ha hb) hc
      _ = 3 * M := by ring
  have hM : M ^ m ≤ a ^ m + b ^ m + c ^ m := by
    rcases max_choice a (max b c) with h1 | h1
    · rw [show M = a from h1, add_assoc]
      exact le_self_add
    · rcases max_choice b c with h2 | h2
      · rw [show M = b from h1.trans h2]
        calc b ^ m ≤ a ^ m + b ^ m := le_add_self
          _ ≤ a ^ m + b ^ m + c ^ m := le_self_add
      · rw [show M = c from h1.trans h2]
        exact le_add_self
  calc (a + b + c) ^ m
      ≤ (3 * M) ^ m := ENNReal.rpow_le_rpow hsum hm
    _ = 3 ^ m * M ^ m := ENNReal.mul_rpow_of_nonneg 3 M hm
    _ ≤ 3 ^ m * (a ^ m + b ^ m + c ^ m) := mul_le_mul_right hM _

private lemma ofReal_setIntegral_rpow_eq_eMixedLpNorm_rpow {N : ℕ}
    {r m : ℝ} (hr1 : 1 < r) (hm1 : 1 < m) {R a b : ℝ}
    {H : Euc N × ℝ → ℝ}
    (hH : ContinuousOn H (closedBall (0 : Euc N) (2 * R) ×ˢ Icc a b)) :
    eMixedLpNorm H (ENNReal.ofReal r) (ENNReal.ofReal m)
        (volume.restrict (ball 0 (2 * R))) (volume.restrict (Icc a b)) < ⊤ ∧
      ENNReal.ofReal
          (∫ τ in Icc a b,
            (∫ y in ball (0 : Euc N) (2 * R), |H (y, τ)| ^ r) ^ (m / r)) =
        eMixedLpNorm H (ENNReal.ofReal r) (ENNReal.ofReal m)
          (volume.restrict (ball 0 (2 * R))) (volume.restrict (Icc a b)) ^ m := by
  let qr : ℝ≥0∞ := ENNReal.ofReal r
  let qm : ℝ≥0∞ := ENNReal.ofReal m
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  have hqr0 : qr ≠ 0 := (ENNReal.ofReal_pos.2 hr_pos).ne'
  have hqrt : qr ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqr_toReal : qr.toReal = r := ENNReal.toReal_ofReal hr_pos.le
  have hqm0 : qm ≠ 0 := (ENNReal.ofReal_pos.2 hm_pos).ne'
  have hqmt : qm ≠ ⊤ := ENNReal.ofReal_ne_top
  have hqm_toReal : qm.toReal = m := ENNReal.toReal_ofReal hm_pos.le
  let B₂ : Set (Euc N) := ball 0 (2 * R)
  let Iab : Set ℝ := Icc a b
  let μX : Measure (Euc N) := volume.restrict B₂
  let μT : Measure ℝ := volume.restrict Iab
  have hμX_fin : IsFiniteMeasure μX := isFiniteMeasure_restrict.2 measure_ball_lt_top.ne
  have hμT_fin : IsFiniteMeasure μT := isFiniteMeasure_restrict.2 measure_Icc_lt_top.ne
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Euc N) (2 * R)).prod
    (isCompact_Icc (a := a) (b := b))).exists_bound_of_continuousOn hH
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right _ _
  have hH_meas : AEStronglyMeasurable H (μX.prod μT) := by
    rw [Measure.prod_restrict]
    exact (hH.mono (Set.prod_mono ball_subset_closedBall Subset.rfl)).aestronglyMeasurable
      (measurableSet_ball.prod measurableSet_Icc)
  have hH_lt : eMixedLpNorm H qr qm μX μT < ⊤ := by
    have hpt : ∀ᵐ z ∂(μX.prod μT), ‖H z‖ ≤ (fun _ : Euc N × ℝ => M') z := by
      rw [Measure.prod_restrict, ae_restrict_iff'
        (measurableSet_ball.prod measurableSet_Icc)]
      exact ae_of_all _ fun z hz =>
        (hM z ⟨ball_subset_closedBall hz.1, hz.2⟩).trans (le_max_left _ _)
    calc eMixedLpNorm H qr qm μX μT
        ≤ eMixedLpNorm (fun z : Euc N × ℝ => (fun _ : Euc N => M') z.1 *
            (fun _ : ℝ => (1 : ℝ)) z.2) qr qm μX μT :=
          eMixedLpNorm_mono_ae_real hH_meas (hpt.mono fun _ hz => by simpa using hz) qr qm
      _ = eLpNorm (fun _ : Euc N => M') qr μX * eLpNorm (fun _ : ℝ => (1 : ℝ)) qm μT :=
          eMixedLpNorm_prod_mul (u := fun _ : Euc N => M') (v := fun _ : ℝ => (1 : ℝ))
            aestronglyMeasurable_const qr qm
      _ < ⊤ := ENNReal.mul_lt_top (memLp_const M').eLpNorm_lt_top (memLp_const 1).eLpNorm_lt_top
  refine ⟨hH_lt, ?_⟩
  let g : ℝ → ℝ := fun τ => (∫ y in B₂, |H (y, τ)| ^ r) ^ (m / r)
  have hslice_eq : ∀ τ ∈ Iab,
      eLpNorm (fun y : Euc N => H (y, τ)) qr μX ^ m = ENNReal.ofReal (g τ) := by
    intro τ hτ
    have hcont_y : ContinuousOn (fun y : Euc N => H (y, τ)) B₂ :=
      (hH.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => ⟨ball_subset_closedBall hy, hτ⟩)
    have hmeas_y : AEStronglyMeasurable (fun y : Euc N => H (y, τ)) μX :=
      hcont_y.aestronglyMeasurable measurableSet_ball
    have hmem_y : MemLp (fun y : Euc N => H (y, τ)) qr μX := by
      refine MemLp.of_bound hmeas_y M' ?_
      rw [ae_restrict_iff' measurableSet_ball]
      exact ae_of_all _ fun y hy =>
        (hM (y, τ) ⟨ball_subset_closedBall hy, hτ⟩).trans (le_max_left _ _)
    have hel := hmem_y.eLpNorm_eq_integral_rpow_norm hqr0 hqrt
    rw [hqr_toReal] at hel
    have hint_nn : 0 ≤ ∫ y in B₂, ‖H (y, τ)‖ ^ r :=
      integral_nonneg fun y => rpow_nonneg (norm_nonneg _) r
    have hel_abs : eLpNorm (fun y : Euc N => H (y, τ)) qr μX =
        ENNReal.ofReal ((∫ y in B₂, |H (y, τ)| ^ r) ^ r⁻¹) := by
      simpa only [Real.norm_eq_abs] using hel
    rw [hel_abs, ENNReal.ofReal_rpow_of_nonneg (rpow_nonneg
      (integral_nonneg fun y => rpow_nonneg (abs_nonneg _) r) _) hm_pos.le,
      ← Real.rpow_mul (integral_nonneg fun y => rpow_nonneg (abs_nonneg _) r) r⁻¹ m,
      inv_mul_eq_div]
  have hslice_lt : ∀ τ ∈ Iab, eLpNorm (fun y : Euc N => H (y, τ)) qr μX ^ m ≠ ⊤ := by
    intro τ hτ
    rw [hslice_eq τ hτ]
    exact ENNReal.ofReal_ne_top
  have hg_ae_eq : g =ᵐ[μT] fun τ => (eLpNorm (fun y : Euc N => H (y, τ)) qr μX ^ m).toReal := by
    rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun τ hτ => ?_
    rw [hslice_eq τ hτ, ENNReal.toReal_ofReal
      (rpow_nonneg (integral_nonneg fun y => rpow_nonneg (abs_nonneg _) r) _)]
  have hg_meas : AEStronglyMeasurable g μT := by
    refine AEStronglyMeasurable.congr ?_ hg_ae_eq.symm
    exact (ENNReal.measurable_toReal.comp_aemeasurable
      ((hH_meas.eLpNorm_prod_left (p := qr)).aemeasurable.pow_const m)).aestronglyMeasurable
  have hg_bound : ∀ᵐ τ ∂μT, ‖g τ‖ ≤ (M' ^ r * (volume B₂).toReal) ^ (m / r) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine ae_of_all _ fun τ hτ => ?_
    have hg_nn : 0 ≤ g τ := rpow_nonneg (integral_nonneg fun y => rpow_nonneg (abs_nonneg _) r) _
    rw [Real.norm_of_nonneg hg_nn]
    refine rpow_le_rpow (integral_nonneg fun y => rpow_nonneg (abs_nonneg _) r) ?_
      (div_nonneg hm_pos.le hr_pos.le)
    have hcont_r : ContinuousOn (fun y : Euc N => |H (y, τ)| ^ r) B₂ :=
      (((hH.comp (continuous_id.prodMk continuous_const).continuousOn
        fun y hy => ⟨ball_subset_closedBall hy, hτ⟩).abs).rpow_const fun _ _ => Or.inr hr_pos.le)
    have hint_r : Integrable (fun y : Euc N => |H (y, τ)| ^ r) μX := by
      refine Integrable.of_bound (hcont_r.aestronglyMeasurable measurableSet_ball) (M' ^ r) ?_
      rw [ae_restrict_iff' measurableSet_ball]
      refine ae_of_all _ fun y hy => ?_
      rw [Real.norm_of_nonneg (rpow_nonneg (abs_nonneg _) r)]
      exact rpow_le_rpow (abs_nonneg _)
        ((Real.norm_eq_abs _ ▸ hM (y, τ) ⟨ball_subset_closedBall hy, hτ⟩).trans
          (le_max_left _ _)) hr_pos.le
    calc ∫ y in B₂, |H (y, τ)| ^ r
        ≤ ∫ _y in B₂, M' ^ r := by
          refine integral_mono_ae hint_r (integrable_const _) ?_
          rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_ball]
          exact ae_of_all _ fun y hy => rpow_le_rpow (abs_nonneg _)
            ((Real.norm_eq_abs _ ▸ hM (y, τ) ⟨ball_subset_closedBall hy, hτ⟩).trans
              (le_max_left _ _)) hr_pos.le
      _ = M' ^ r * (volume B₂).toReal := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; rfl
  have hg_int : Integrable g μT := Integrable.of_bound hg_meas _ hg_bound
  have hg_nn_ae : 0 ≤ᵐ[μT] g :=
    ae_of_all _ fun τ => rpow_nonneg (integral_nonneg fun y => rpow_nonneg (abs_nonneg _) r) _
  rw [ofReal_integral_eq_lintegral_ofReal hg_int hg_nn_ae, eMixedLpNorm_def,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hqm0 hqmt (hH_meas.eLpNorm_prod_left (p := qr)),
    hqm_toReal, ← ENNReal.rpow_mul, one_div_mul_cancel hm_pos.ne', ENNReal.rpow_one]
  rw [lintegral_congr_ae]
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
  refine ae_of_all _ fun τ hτ => ?_
  simp only [eNorm_eq_self]
  exact (hslice_eq τ hτ).symm

private lemma ofReal_le_of_rpow_three_bound {C₁ m JL J₁ J₂ J₃ : ℝ}
    {L A₁ A₂ A₃ : ℝ≥0∞}
    (hC₁0 : 0 < C₁) (hm_pos : 0 < m)
    (hJ₁ : 0 ≤ J₁) (hJ₂ : 0 ≤ J₂) (hJ₃ : 0 ≤ J₃)
    (hIL : ENNReal.ofReal JL = L ^ m)
    (hI₁ : ENNReal.ofReal J₁ = A₁ ^ m)
    (hI₂ : ENNReal.ofReal J₂ = A₂ ^ m)
    (hI₃ : ENNReal.ofReal J₃ = A₃ ^ m)
    (hbound : L ≤ ENNReal.ofReal C₁ * (A₁ + A₂ + A₃)) :
    JL ≤ (3 * C₁) ^ m * (J₁ + J₂ + J₃) := by
  have h3C₁_pos : 0 < (3 * C₁) ^ m := rpow_pos_of_pos (by positivity) m
  have hrhs_nn : 0 ≤ (3 * C₁) ^ m * (J₁ + J₂ + J₃) :=
    mul_nonneg h3C₁_pos.le (add_nonneg (add_nonneg hJ₁ hJ₂) hJ₃)
  rw [← ENNReal.ofReal_le_ofReal_iff hrhs_nn]
  calc ENNReal.ofReal JL
      = L ^ m := hIL
    _ ≤ (ENNReal.ofReal C₁ * (A₁ + A₂ + A₃)) ^ m :=
        ENNReal.rpow_le_rpow hbound hm_pos.le
    _ ≤ ENNReal.ofReal C₁ ^ m *
          (3 ^ m * (ENNReal.ofReal J₁ + ENNReal.ofReal J₂ + ENNReal.ofReal J₃)) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hm_pos.le, hI₁, hI₂, hI₃]
        exact mul_le_mul_right (add_three_rpow_le _ _ _ hm_pos.le) _
    _ = ENNReal.ofReal ((3 * C₁) ^ m * (J₁ + J₂ + J₃)) := by
        have h3_eq : (3 : ℝ≥0∞) ^ m = ENNReal.ofReal ((3 : ℝ) ^ m) := by
          rw [← ENNReal.ofReal_ofNat, ENNReal.ofReal_rpow_of_nonneg (by positivity) hm_pos.le]
        have hC₁m_nn : 0 ≤ C₁ ^ m := rpow_nonneg hC₁0.le m
        rw [ENNReal.ofReal_rpow_of_nonneg hC₁0.le hm_pos.le, h3_eq, ← mul_assoc,
          ← ENNReal.ofReal_mul hC₁m_nn, ← Real.mul_rpow hC₁0.le (by positivity),
          mul_comm C₁ 3, ← ENNReal.ofReal_add hJ₁ hJ₂,
          ← ENNReal.ofReal_add (add_nonneg hJ₁ hJ₂) hJ₃,
          ← ENNReal.ofReal_mul h3C₁_pos.le]

/-- **Localized interior mixed-norm parabolic maximal regularity (real Bochner-integral form)**:
uniform in `s₀ : ℝ`, controls the mixed `L^m_τ L^r_y` integral of `ψ w_t` on
`[s₀, s₀ + 1] × B_{2R}(0)` by the inhomogeneous heat forcing `w_t - Δ_y w` and the lower-order
`∇_y w` and `w` integrals on `[s₀ - 1/2, s₀ + 3/2] × B_{2R}(0)`. -/
theorem exists_localized_heat_timeDeriv_mixedLp_le {N : ℕ}
    {r m : ℝ} (hr1 : 1 < r) (hm1 : 1 < m)
    {R : ℝ} (hR : 0 < R) {ψ : EuclideanSpace ℝ (Fin N) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hψ_supp : ∀ y, y ∉ Metric.ball 0 (2 * R) → ψ y = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (s₀ : ℝ) {w w_t : ℝ → EuclideanSpace ℝ (Fin N) → ℝ},
      ContinuousOn (Function.uncurry w) (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry w_t) (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry fun τ y => ∇ (w τ) y)
        (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      ContinuousOn (Function.uncurry fun τ y => Δ (w τ) y)
        (Set.Ioo (s₀ - 1) (s₀ + 2) ×ˢ Set.univ) →
      (∀ τ ∈ Set.Ioo (s₀ - 1) (s₀ + 2), ContDiff ℝ 2 (w τ)) →
      (∀ τ ∈ Set.Ioo (s₀ - 1) (s₀ + 2), ∀ y, HasDerivAt (fun τ' => w τ' y) (w_t τ y) τ) →
        ∫ τ in Set.Icc s₀ (s₀ + 1),
          (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R),
            |ψ y * w_t τ y| ^ r) ^ (m / r) ≤
          C * ((∫ τ in Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2),
                (∫ y in Metric.ball 0 (2 * R), |w_t τ y - Δ (w τ) y| ^ r) ^ (m / r)) +
              (∫ τ in Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2),
                (∫ y in Metric.ball 0 (2 * R), ‖∇ (w τ) y‖ ^ r) ^ (m / r)) +
              (∫ τ in Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2),
                (∫ y in Metric.ball 0 (2 * R), |w τ y| ^ r) ^ (m / r))) := by
  let qr : ℝ≥0∞ := ENNReal.ofReal r
  let qm : ℝ≥0∞ := ENNReal.ofReal m
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  have hqr1 : 1 < qr := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).2 hr1
  have hqm1 : 1 < qm := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hm_pos).2 hm1
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_localized_heat_mixedLp_ennreal_le
    hqr1 ENNReal.ofReal_ne_top.lt_top hqm1 ENNReal.ofReal_ne_top.lt_top hR hψ hψ_supp
  refine ⟨(3 * C₁) ^ m, by positivity,
    fun s₀ {w w_t} hw_on hwt_on hgw_on hlw_on hw_c2 hw_deriv => ?_⟩
  have henn := hC₁ s₀ hw_on hwt_on hgw_on hlw_on hw_c2 hw_deriv
  have hmaps_in : MapsTo Prod.swap
      (closedBall (0 : Euc N) (2 * R) ×ˢ Icc s₀ (s₀ + 1))
      (Ioo (s₀ - 1) (s₀ + 2) ×ˢ univ) := fun z hz => by
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> rw [Prod.fst_swap] <;> linarith [hz.2.1, hz.2.2]
  have hmaps_out : MapsTo Prod.swap
      (closedBall (0 : Euc N) (2 * R) ×ˢ Icc (s₀ - 1 / 2) (s₀ + 3 / 2))
      (Ioo (s₀ - 1) (s₀ + 2) ×ˢ univ) := fun z hz => by
    refine ⟨⟨?_, ?_⟩, trivial⟩ <;> rw [Prod.fst_swap] <;> linarith [hz.2.1, hz.2.2]
  have hcont_lhs : ContinuousOn (fun z : Euc N × ℝ => ψ z.1 * w_t z.2 z.1)
      (closedBall 0 (2 * R) ×ˢ Icc s₀ (s₀ + 1)) :=
    (hψ.continuous.comp continuous_fst).continuousOn.mul
      (continuousOn_swap_uncurry hwt_on hmaps_in)
  have hcont_f : ContinuousOn (fun z : Euc N × ℝ => w_t z.2 z.1 - Δ (w z.2) z.1)
      (closedBall 0 (2 * R) ×ˢ Icc (s₀ - 1 / 2) (s₀ + 3 / 2)) :=
    (continuousOn_swap_uncurry hwt_on hmaps_out).sub
      (continuousOn_swap_uncurry hlw_on hmaps_out)
  have hcont_g : ContinuousOn (fun z : Euc N × ℝ => ‖∇ (w z.2) z.1‖)
      (closedBall 0 (2 * R) ×ˢ Icc (s₀ - 1 / 2) (s₀ + 3 / 2)) :=
    (continuousOn_swap_uncurry hgw_on hmaps_out).norm
  have hcont_w : ContinuousOn (fun z : Euc N × ℝ => w z.2 z.1)
      (closedBall 0 (2 * R) ×ˢ Icc (s₀ - 1 / 2) (s₀ + 3 / 2)) :=
    continuousOn_swap_uncurry hw_on hmaps_out
  obtain ⟨_, hI_lhs⟩ := ofReal_setIntegral_rpow_eq_eMixedLpNorm_rpow hr1 hm1 hcont_lhs
  obtain ⟨_, hI_f⟩ := ofReal_setIntegral_rpow_eq_eMixedLpNorm_rpow hr1 hm1 hcont_f
  obtain ⟨_, hI_g⟩ := ofReal_setIntegral_rpow_eq_eMixedLpNorm_rpow hr1 hm1 hcont_g
  obtain ⟨_, hI_w⟩ := ofReal_setIntegral_rpow_eq_eMixedLpNorm_rpow hr1 hm1 hcont_w
  simp only [abs_norm] at hI_g
  exact ofReal_le_of_rpow_three_bound hC₁0 hm_pos
    (integral_nonneg fun _ =>
      rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) r) _)
    (integral_nonneg fun _ =>
      rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (norm_nonneg _) r) _)
    (integral_nonneg fun _ =>
      rpow_nonneg (integral_nonneg fun _ => rpow_nonneg (abs_nonneg _) r) _)
    hI_lhs hI_f hI_g hI_w (le_self_add.trans henn)

end LocalizedMaximalRegularity

section WitnessAndSharpness

/-- **Non-vacuity witness for compactly supported mixed-norm maximal regularity**:
there exists `v ∈ C^∞_c(ℝ^N × ℝ)` with `0 < ‖∂_t v‖_{L^m_t L^r_x} < ∞`. -/
theorem exists_compactSupport_heat_mixedLp_witness (N : ℕ)
    {r m : ℝ≥0∞} (hr1 : 1 < r) (hrt : r < ⊤) (hm1 : 1 < m) (hmt : m < ⊤) :
    ∃ v : EuclideanSpace ℝ (Fin N) × ℝ → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧
      0 < eMixedLpNorm (fun z => deriv (fun t => v (z.1, t)) z.2) r m volume volume ∧
      eMixedLpNorm (fun z => deriv (fun t => v (z.1, t)) z.2) r m volume volume < ⊤ := by
  let BX : ContDiffBump (0 : Euc N) := ⟨1, 2, by positivity, by norm_num⟩
  let BT : ContDiffBump (0 : ℝ) := ⟨1, 2, by positivity, by norm_num⟩
  let v : Euc N × ℝ → ℝ := fun z => BX z.1 * (z.2 * BT z.2)
  have hv_smooth : ContDiff ℝ (⊤ : ℕ∞) v :=
    (BX.contDiff.comp contDiff_fst).mul (contDiff_snd.mul (BT.contDiff.comp contDiff_snd))
  have hv_supp_sub : support v ⊆ closedBall (0 : Euc N) 2 ×ˢ closedBall (0 : ℝ) 2 := by
    intro z hz
    refine ⟨?_, ?_⟩
    · by_contra hx
      have h0 : BX z.1 = 0 := by
        by_contra hne
        have hmem : z.1 ∈ support BX := hne
        rw [BX.support_eq, show BX.rOut = 2 from rfl] at hmem
        exact hx (ball_subset_closedBall hmem)
      exact hz (by simp [v, h0])
    · by_contra ht
      have h0 : BT z.2 = 0 := by
        by_contra hne
        have hmem : z.2 ∈ support BT := hne
        rw [BT.support_eq, show BT.rOut = 2 from rfl] at hmem
        exact ht (ball_subset_closedBall hmem)
      exact hz (by simp [v, h0])
  have hv_supp : HasCompactSupport v :=
    HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall (0 : Euc N) 2).prod (isCompact_closedBall (0 : ℝ) 2)) hv_supp_sub
  let vt : Euc N × ℝ → ℝ := fun z => deriv (fun t => v (z.1, t)) z.2
  have hv_c1 : ContDiff ℝ 1 v := hv_smooth.of_le (by simp)
  have hvt_eq : vt = fun z => fderiv ℝ v z (0, 1) :=
    funext fun z => deriv_time_eq (hv_c1.differentiable one_ne_zero) z.1 z.2
  have hvt_cont : Continuous vt := by
    rw [hvt_eq]
    exact (hv_c1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hvt_supp : HasCompactSupport vt := by
    rw [hvt_eq]
    exact HasCompactSupport.comp_left (hv_supp.fderiv (𝕜 := ℝ)) (by simp)
      (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hm0 : m ≠ 0 := (zero_lt_one.trans hm1).ne'
  have hvt_van : ∀ z : Euc N × ℝ,
      z.1 ∉ ball (0 : Euc N) (2 * 2) ∨ z.2 ∉ Icc (-3 : ℝ) 3 → vt z = 0 := by
    intro z hz
    have hts : tsupport vt ⊆ closedBall (0 : Euc N) 2 ×ˢ closedBall (0 : ℝ) 2 := by
      rw [hvt_eq]
      refine (tsupport_comp_subset (by simp) (fderiv ℝ v)
        (g := fun L : (Euc N × ℝ) →L[ℝ] ℝ => L (0, 1))).trans
        ((tsupport_fderiv_subset ℝ).trans ?_)
      exact closure_minimal hv_supp_sub
        (isClosed_closedBall.prod isClosed_closedBall)
    by_contra hne
    have hmem := hts (subset_tsupport vt hne)
    rcases hz with hx | ht
    · exact hx (closedBall_subset_ball (by norm_num : (2 : ℝ) < 2 * 2) hmem.1)
    · have hmem2 := hmem.2
      rw [mem_closedBall, Real.dist_eq, sub_zero, abs_le] at hmem2
      exact ht ⟨by linarith [hmem2.1], by linarith [hmem2.2]⟩
  have hvt_fin : eMixedLpNorm vt r m volume volume < ⊤ := by
    rw [eMixedLpNorm_eq_restrict_of_vanish hm0 hmt.ne measurableSet_ball measurableSet_Icc
      hvt_cont hvt_van]
    have hr1_real : 1 < r.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hrt.ne).2 hr1
    have hm1_real : 1 < m.toReal := by
      rw [← ENNReal.toReal_one]
      exact (ENNReal.toReal_lt_toReal ENNReal.one_ne_top hmt.ne).2 hm1
    have hr_eq : ENNReal.ofReal r.toReal = r := ENNReal.ofReal_toReal hrt.ne
    have hm_eq : ENNReal.ofReal m.toReal = m := ENNReal.ofReal_toReal hmt.ne
    rw [← hr_eq, ← hm_eq]
    exact (ofReal_setIntegral_rpow_eq_eMixedLpNorm_rpow hr1_real hm1_real
      (R := 2) (a := -3) (b := 3) hvt_cont.continuousOn).1
  let U : Set (Euc N) := ball 0 1
  let J : Set ℝ := Ioo (-1 : ℝ) 1
  have hvt_ge : ∀ z : Euc N × ℝ,
      U.indicator (fun _ => (1 : ℝ)) z.1 * J.indicator (fun _ => (1 : ℝ)) z.2 ≤ ‖vt z‖ := by
    intro z
    by_cases hz : z.1 ∈ U ∧ z.2 ∈ J
    · simp only [hz.1, hz.2, indicator_of_mem, mul_one]
      have hbx : BX z.1 = 1 := BX.one_of_mem_closedBall (ball_subset_closedBall hz.1)
      have hev : (fun t : ℝ => v (z.1, t)) =ᶠ[𝓝 z.2] id := by
        filter_upwards [isOpen_Ioo.mem_nhds hz.2] with s hs
        have hbs : BT s = 1 := by
          refine BT.one_of_mem_closedBall ?_
          rw [mem_closedBall, Real.dist_eq, sub_zero, show BT.rIn = 1 from rfl, abs_le]
          exact ⟨hs.1.le, hs.2.le⟩
        simp [v, hbx, hbs]
      have hd : vt z = 1 := by
        dsimp only [vt]
        rw [((hasDerivAt_id z.2).congr_of_eventuallyEq hev).deriv]
      simp [hd]
    · by_cases hx : z.1 ∈ U
      · have ht : z.2 ∉ J := fun h => hz ⟨hx, h⟩
        simp [ht]
      · simp [hx]
  have hind_meas : AEStronglyMeasurable
      (fun z : Euc N × ℝ => U.indicator (fun _ => (1 : ℝ)) z.1 *
        J.indicator (fun _ => (1 : ℝ)) z.2)
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) :=
    ((measurable_const.indicator measurableSet_ball).comp measurable_fst).mul
      ((measurable_const.indicator measurableSet_Ioo).comp measurable_snd) |>.aestronglyMeasurable
  have hpos_prod : 0 < eMixedLpNorm
      (fun z : Euc N × ℝ => U.indicator (fun _ => (1 : ℝ)) z.1 *
        J.indicator (fun _ => (1 : ℝ)) z.2) r m volume volume := by
    rw [eMixedLpNorm_prod_mul (u := U.indicator fun _ => (1 : ℝ))
        (v := J.indicator fun _ => (1 : ℝ))
        (measurable_const.indicator measurableSet_Ioo).aestronglyMeasurable,
      eLpNorm_indicator_const measurableSet_ball.nullMeasurableSet hr0 hrt.ne,
      eLpNorm_indicator_const measurableSet_Ioo.nullMeasurableSet hm0 hmt.ne,
      eNorm_one, one_mul, one_mul]
    refine ENNReal.mul_pos ?_ ?_
    · exact (ENNReal.rpow_pos (measure_ball_pos volume (0 : Euc N) one_pos)
        measure_ball_lt_top.ne).ne'
    · have hJ_pos : (0 : ℝ≥0∞) < volume J := by simp [J, Real.volume_Ioo]
      have hJ_top : volume J ≠ ⊤ := by simp [J, Real.volume_Ioo]
      exact (ENNReal.rpow_pos hJ_pos hJ_top).ne'
  have hvt_meas_all : AEStronglyMeasurable vt
      ((volume : Measure (Euc N)).prod (volume : Measure ℝ)) := by
    rw [← Measure.volume_eq_prod]; exact hvt_cont.aestronglyMeasurable
  have hnorm_eq : eMixedLpNorm (fun z => ‖vt z‖) r m volume volume =
      eMixedLpNorm vt r m volume volume :=
    le_antisymm
      (eMixedLpNorm_mono_ae hvt_meas_all.norm (ae_of_all _ fun _ => by simp) r m)
      (eMixedLpNorm_mono_ae hvt_meas_all (ae_of_all _ fun _ => by simp) r m)
  refine ⟨v, hv_smooth, hv_supp, hpos_prod.trans_le ?_, hvt_fin⟩
  rw [← hnorm_eq]
  exact eMixedLpNorm_mono_ae_real hind_meas (ae_of_all _ fun z => by
    rw [Real.norm_of_nonneg (mul_nonneg
      (indicator_nonneg (fun _ _ => zero_le_one) _)
      (indicator_nonneg (fun _ _ => zero_le_one) _))]
    exact hvt_ge z) r m

/-- **Sharpness of localized parabolic maximal regularity**: for `N ≥ 1` and nontrivial spatial
cutoff `ψ`, no constant `C` bounds the interior mixed norm of `ψ ∂_τ w` solely by the
inhomogeneous forcing `∂_τ w - Δ_y w` without lower-order interior terms. -/
theorem not_exists_localized_heat_bound_without_lowerOrder {N : ℕ} (hN : 1 ≤ N)
    {r m : ℝ} (hr1 : 1 < r) (hm1 : 1 < m) {R : ℝ} (hR : 0 < R) (s₀ : ℝ)
    {ψ : EuclideanSpace ℝ (Fin N) → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (hψ_supp : ∀ y, y ∉ Metric.ball 0 (2 * R) → ψ y = 0)
    (hψ_nontriv : ∃ y₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R), ψ y₀ ≠ 0) :
    ¬ ∃ C : ℝ, ∀ w : ℝ → EuclideanSpace ℝ (Fin N) → ℝ,
      ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w) →
      ∫ τ in Set.Icc s₀ (s₀ + 1),
        (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R),
          |ψ y * deriv (fun τ' => w τ' y) τ| ^ r) ^ (m / r) ≤
        C * ∫ τ in Set.Icc (s₀ - 1 / 2) (s₀ + 3 / 2),
          (∫ y in Metric.ball (0 : EuclideanSpace ℝ (Fin N)) (2 * R),
            |deriv (fun τ' => w τ' y) τ - Δ (w τ) y| ^ r) ^ (m / r) := by
  rintro ⟨C, hC⟩
  have hr_pos : 0 < r := zero_lt_one.trans hr1
  have hm_pos : 0 < m := zero_lt_one.trans hm1
  let i₀ : Fin N := ⟨0, by omega⟩
  let L : Euc N →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i₀).comp
      (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin N => ℝ).toContinuousLinearMap
  let w : ℝ → Euc N → ℝ := fun τ y => τ + (L y) ^ 2 / 2
  have hw_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry w) := by
    have heq : Function.uncurry w = fun p : ℝ × Euc N => p.1 + (L p.2) ^ 2 / 2 := by
      ext ⟨τ, y⟩; rfl
    rw [heq]
    exact contDiff_fst.add (((L.contDiff.comp contDiff_snd).pow 2).div_const 2)
  have hdt_w : ∀ τ : ℝ, ∀ y : Euc N, deriv (fun τ' => w τ' y) τ = 1 := fun τ y =>
    ((hasDerivAt_id τ).add_const ((L y) ^ 2 / 2)).deriv
  have hlap_w : ∀ τ : ℝ, ∀ y : Euc N, Δ (w τ) y = 1 := fun τ y => by
    let b := EuclideanSpace.basisFun (Fin N) ℝ
    have hfd_eq : fderiv ℝ (w τ) = fun z : Euc N => (L z) • L := by
      ext z v
      have hsq : HasFDerivAt (fun x : Euc N => (L x) ^ 2 / 2) ((L z) • L) z := by
        have hmul : (fun x : Euc N => (L x) ^ 2 / 2) = fun x => (1 / 2 : ℝ) * (L x * L x) := by
          ext x; ring
        rw [hmul]
        have h1 : HasFDerivAt (fun x : Euc N => L x * L x) (L z • L + L z • L) z :=
          L.hasFDerivAt.mul L.hasFDerivAt
        refine (h1.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
        ext u
        simp only [smul_apply, add_apply, smul_eq_mul]
        ring
      have hd : HasFDerivAt (w τ) ((L z) • L) z := hsq.const_add τ
      rw [hd.fderiv]
    have hfd_diff : DifferentiableAt ℝ (fderiv ℝ (w τ)) y := by
      rw [hfd_eq]
      exact L.differentiableAt.smul (differentiableAt_const L)
    rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b hfd_diff]
    have hterm : ∀ i : Fin N,
        fderiv ℝ (fun z => fderiv ℝ (w τ) z (b i)) y (b i) = (L (b i)) ^ 2 := fun i => by
      have hfn : (fun z : Euc N => fderiv ℝ (w τ) z (b i)) = fun z => L (b i) * L z := by
        ext z; rw [hfd_eq]; simp [mul_comm]
      rw [hfn]
      have hd : HasFDerivAt (fun z : Euc N => L (b i) * L z) (L (b i) • L) y :=
        L.hasFDerivAt.const_mul (L (b i))
      rw [hd.fderiv]
      simp [sq]
    simp_rw [hterm]
    rw [Finset.sum_eq_single i₀]
    · have hb0 : L (b i₀) = 1 := by
        change (b i₀).ofLp i₀ = 1
        simp [b, EuclideanSpace.basisFun_apply]
      rw [hb0, one_pow]
    · intro i _ hi
      have hbi : L (b i) = 0 := by
        change (b i).ofLp i₀ = 0
        simp [b, EuclideanSpace.basisFun_apply, hi.symm]
      rw [hbi, zero_pow (by norm_num)]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ i₀))
  have hspec := hC w hw_smooth
  have hrhs_zero : ∫ τ in Icc (s₀ - 1 / 2) (s₀ + 3 / 2),
      (∫ y in ball (0 : Euc N) (2 * R),
        |deriv (fun τ' => w τ' y) τ - Δ (w τ) y| ^ r) ^ (m / r) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun τ _ => ?_
    have hinner : ∫ y in ball (0 : Euc N) (2 * R),
        |deriv (fun τ' => w τ' y) τ - Δ (w τ) y| ^ r = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ => ?_
      rw [hdt_w τ y, hlap_w τ y, sub_self, abs_zero, zero_rpow hr_pos.ne']
    rw [hinner, zero_rpow (div_pos hm_pos hr_pos).ne']
  rw [hrhs_zero, mul_zero] at hspec
  -- Show the LHS integral is strictly positive.
  obtain ⟨y₀, hy₀_ball, hy₀_ne⟩ := hψ_nontriv
  have hψ_r_cont : Continuous (fun y : Euc N => |ψ y| ^ r) :=
    hψ.continuous.abs.rpow_const fun _ => Or.inr hr_pos.le
  have hψ_r_supp : HasCompactSupport (fun y : Euc N => |ψ y| ^ r) := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (2 * R))
      fun y hy => ball_subset_closedBall ?_
    by_contra hout
    exact hy (by simp [hψ_supp y hout, zero_rpow hr_pos.ne'])
  have hψ_r_int : IntegrableOn (fun y : Euc N => |ψ y| ^ r) (ball 0 (2 * R)) volume :=
    (hψ_r_cont.integrable_of_hasCompactSupport hψ_r_supp).integrableOn
  have hy₀_pos : 0 < |ψ y₀| ^ r := rpow_pos_of_pos (abs_pos.2 hy₀_ne) r
  have hopen_pos : IsOpen ({y : Euc N | |ψ y₀| ^ r / 2 < |ψ y| ^ r} ∩ ball 0 (2 * R)) :=
    (isOpen_lt continuous_const hψ_r_cont).inter isOpen_ball
  have hy₀_mem : y₀ ∈ {y : Euc N | |ψ y₀| ^ r / 2 < |ψ y| ^ r} ∩ ball 0 (2 * R) :=
    ⟨half_lt_self hy₀_pos, hy₀_ball⟩
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 hopen_pos y₀ hy₀_mem
  have hrad_pos : 0 < min (δ / 2) R := lt_min (half_pos hδ_pos) hR
  have hrad_lt : min (δ / 2) R < δ := (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  let Bδ : Set (Euc N) := closedBall y₀ (min (δ / 2) R)
  have hBδ_sub_ball : Bδ ⊆ ball y₀ δ := closedBall_subset_ball hrad_lt
  have hBδ_sub_B₂ : Bδ ⊆ ball 0 (2 * R) :=
    fun y hy => (hδ_sub (hBδ_sub_ball hy)).2
  have hBδ_lower : ∀ y ∈ Bδ, |ψ y₀| ^ r / 2 ≤ |ψ y| ^ r :=
    fun y hy => (hδ_sub (hBδ_sub_ball hy)).1.le
  have hBδ_vol_pos : 0 < (volume Bδ).toReal :=
    ENNReal.toReal_pos
      (measure_ball_pos volume y₀ hrad_pos |>.trans_le
        (measure_mono ball_subset_closedBall)).ne'
      measure_closedBall_lt_top.ne
  have hint_pos : 0 < ∫ y in ball (0 : Euc N) (2 * R), |ψ y| ^ r := by
    calc 0 < (volume Bδ).toReal * (|ψ y₀| ^ r / 2) := by positivity
      _ = ∫ _y in Bδ, (|ψ y₀| ^ r / 2) := by
          rw [setIntegral_const, smul_eq_mul]; rfl
      _ ≤ ∫ y in Bδ, |ψ y| ^ r := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_closedBall_lt_top.ne))
            (hψ_r_int.mono_set hBδ_sub_B₂) measurableSet_closedBall hBδ_lower
      _ ≤ ∫ y in ball (0 : Euc N) (2 * R), |ψ y| ^ r :=
          setIntegral_mono_set hψ_r_int
            (ae_of_all _ fun y => rpow_nonneg (abs_nonneg _) r) hBδ_sub_B₂.eventuallySubset
  let c : ℝ := (∫ y in ball (0 : Euc N) (2 * R), |ψ y| ^ r) ^ (m / r)
  have hc_pos : 0 < c := rpow_pos_of_pos hint_pos (m / r)
  have hlhs_eq : ∫ τ in Icc s₀ (s₀ + 1),
      (∫ y in ball (0 : Euc N) (2 * R),
        |ψ y * deriv (fun τ' => w τ' y) τ| ^ r) ^ (m / r) = c := by
    have hcongr : ∀ τ : ℝ,
        (∫ y in ball (0 : Euc N) (2 * R),
          |ψ y * deriv (fun τ' => w τ' y) τ| ^ r) ^ (m / r) = c := fun τ => by
      simp only [hdt_w τ, mul_one, c]
    simp_rw [hcongr]
    rw [setIntegral_const, Measure.real, Real.volume_Icc, add_sub_cancel_left,
      ENNReal.toReal_ofReal zero_le_one, one_smul]
  linarith [hlhs_eq, hspec, hc_pos]

end WitnessAndSharpness

end PDE
