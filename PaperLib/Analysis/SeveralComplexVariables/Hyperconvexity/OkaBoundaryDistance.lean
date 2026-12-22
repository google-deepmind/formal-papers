module

public import PaperLib.Analysis.SeveralComplexVariables.Biholomorphism
public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain

import PaperLib.Analysis.SeveralComplexVariables.LeviCriterion
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustion
import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviProblem
import TauCeti.Analysis.Complex.CauchyIntegralPolydisc
import TauCeti.Analysis.Complex.Poisson.Integral
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Biholomorphic Invariance of Pseudoconvexity and Oka's Boundary-Distance Theorem

This module establishes holomorphic pullback of continuous plurisubharmonic functions along
complex-differentiable maps from finite-dimensional complex normed spaces into `ℂⁿ`, biholomorphic
invariance of holomorphic hulls, holomorphic convexity, and pseudoconvexity, the metric
boundary-distance identity `dist(z, ∂Ω) = dist(z, Ωᶜ) > 0` on nonempty proper open subsets of real
normed spaces, and Oka's boundary-distance plurisubharmonicity theorem characterizing pseudoconvex
proper open subsets `Ω ⊂ ℂⁿ` by plurisubharmonicity of `z ↦ -log dist(z, Ωᶜ)` (together with its
frontier specialization and Hartogs-shell sharpness counterexample).

## Main declarations

* `Complex.isPlurisubharmonicOn_comp_differentiableOn`: pullback of a continuous plurisubharmonic
  function `u : EuclideanSpace ℂ (Fin n) → ℝ` on an open set `Ω` along a complex-differentiable map
  `f : V → EuclideanSpace ℂ (Fin n)` on an open subset `U` of a finite-dimensional complex normed
  space `V`.
* `Complex.IsBiholomorphicOn.holomorphicHull_image`,
  `Complex.IsBiholomorphicOn.isHolomorphicallyConvex_iff`,
  `Complex.IsBiholomorphicOn.isPseudoconvex_iff`: biholomorphic transport of
  `Complex.holomorphicHull` and biholomorphic invariance of `Complex.IsHolomorphicallyConvex` and
  `Complex.IsPseudoconvex`.
* `Complex.nonempty_frontier_of_isOpen_of_nonempty_of_ne_univ`,
  `Complex.infDist_frontier_eq_infDist_compl_of_isOpen`: nonemptiness of `frontier Ω` and the
  metric identity `Metric.infDist z (frontier Ω) = Metric.infDist z Ωᶜ > 0` on nonempty proper open
  subsets of real normed spaces.
* `Complex.IsPseudoconvex.isPlurisubharmonicOn_neg_log_infDist_compl`,
  `Complex.IsPseudoconvex.isPlurisubharmonicOn_neg_log_infDist_frontier`,
  `Complex.isPseudoconvex_iff_isPlurisubharmonicOn_neg_log_infDist_compl`: Oka's boundary-distance
  plurisubharmonicity theorem and characterization of pseudoconvex proper open subsets of
  `EuclideanSpace ℂ (Fin n)`.
* `Complex.not_isPlurisubharmonicOn_neg_log_infDist_compl_hartogsShell`: sharpness witness showing
  that `z ↦ -Real.log (Metric.infDist z Sᶜ)` fails to be plurisubharmonic on the Euclidean Hartogs
  spherical shell `S = Metric.ball 0 2 \ Metric.closedBall 0 1 ⊆ EuclideanSpace ℂ (Fin 2)`.

## References

* Tianlong Yu, *On the log-hyperconvexity index of pseudoconvex H$\ddot{o}$lder domains in
  $\mathbb{C}^n$*, arXiv:2402.05047 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set
open scoped Topology

namespace Complex

/-! ### Holomorphic pullback and biholomorphic invariance of pseudoconvexity -/

section HolomorphicPullback

/-- **Holomorphic pullback of continuous plurisubharmonic functions.** Let `V` be a
finite-dimensional complex normed space, let `U ⊆ V` and `Ω ⊆ EuclideanSpace ℂ (Fin n)` be open
sets, let `f : V → EuclideanSpace ℂ (Fin n)` be complex differentiable on `U` with `MapsTo f U Ω`,
and let `u : EuclideanSpace ℂ (Fin n) → ℝ` be continuous and plurisubharmonic on `Ω`. Then `u ∘ f`
is continuous and plurisubharmonic on `U`. -/
theorem isPlurisubharmonicOn_comp_differentiableOn
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    {n : ℕ} {U : Set V} (hU : IsOpen U) {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω)
    {f : V → EuclideanSpace ℂ (Fin n)} (hf : DifferentiableOn ℂ f U) (hf_maps : MapsTo f U Ω)
    {u : EuclideanSpace ℂ (Fin n) → ℝ} (hu_cont : ContinuousOn u Ω)
    (hu_psh : IsPlurisubharmonicOn (fun z ↦ (u z : EReal)) Ω) :
    ContinuousOn (fun w ↦ u (f w)) U ∧
      IsPlurisubharmonicOn (fun w ↦ (u (f w) : EReal)) U := by
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd_of_finiteDimensional hU
  exact ⟨hu_cont.comp hf.continuousOn hf_maps,
    isPlurisubharmonicOn_comp_contDiffOn hU hΩ (hf_an.contDiffOn hU.uniqueDiffOn)
      hf_maps hu_cont hu_psh⟩

end HolomorphicPullback

section BiholomorphicInvariance

variable {V₁ V₂ : Type*}
  [NormedAddCommGroup V₁] [NormedSpace ℂ V₁]
  [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]

private lemma IsBiholomorphicOn.image_holomorphicHull_subset
    {Φ : V₁ → V₂} {U₁ : Set V₁} {U₂ : Set V₂}
    (hΦ : IsBiholomorphicOn Φ U₁ U₂) (K : Set V₁) :
    Φ '' holomorphicHull U₁ K ⊆ holomorphicHull U₂ (Φ '' K) := by
  obtain ⟨hΦd, hbij, _⟩ := isBiholomorphicOn_iff.mp hΦ
  rintro _ ⟨z, hz, rfl⟩
  obtain ⟨hzU₁, hz_bound⟩ := mem_holomorphicHull_iff.mp hz
  refine mem_holomorphicHull_iff.mpr ⟨hbij.mapsTo hzU₁, fun g hg c hc ↦ ?_⟩
  exact hz_bound (g ∘ Φ) (hg.comp hΦd hbij.mapsTo) c fun w hwK ↦ hc (Φ w) ⟨w, hwK, rfl⟩

/-- A biholomorphic map `Φ` from `U₁ ⊆ V₁` onto `U₂ ⊆ V₂` transports the holomorphic hull of every
subset `K ⊆ U₁`: `Φ '' holomorphicHull U₁ K = holomorphicHull U₂ (Φ '' K)`. -/
theorem IsBiholomorphicOn.holomorphicHull_image
    {Φ : V₁ → V₂} {U₁ : Set V₁} {U₂ : Set V₂}
    (hΦ : IsBiholomorphicOn Φ U₁ U₂) {K : Set V₁} (hK : K ⊆ U₁) :
    Φ '' holomorphicHull U₁ K = holomorphicHull U₂ (Φ '' K) := by
  refine Subset.antisymm (hΦ.image_holomorphicHull_subset K) ?_
  obtain ⟨Ψ, hΨ, hleft, hright⟩ := hΦ.exists_symm
  have hΨΦK : Ψ '' (Φ '' K) = K := by
    ext w
    simp only [mem_image]
    constructor
    · rintro ⟨_, ⟨x, hxK, rfl⟩, rfl⟩
      simpa only [hleft (hK hxK)] using hxK
    · exact fun hwK ↦ ⟨Φ w, ⟨w, hwK, rfl⟩, hleft (hK hwK)⟩
  intro y hy
  have hyU₂ : y ∈ U₂ := holomorphicHull_subset U₂ (Φ '' K) hy
  have hΨy : Ψ y ∈ holomorphicHull U₁ K :=
    hΨΦK ▸ hΨ.image_holomorphicHull_subset (Φ '' K) ⟨y, hy, rfl⟩
  exact ⟨Ψ y, hΨy, hright hyU₂⟩

private lemma IsBiholomorphicOn.isHolomorphicallyConvex_imp
    {Φ : V₁ → V₂} {U₁ : Set V₁} {U₂ : Set V₂}
    (hΦ : IsBiholomorphicOn Φ U₁ U₂) (h₁ : IsHolomorphicallyConvex U₁) :
    IsHolomorphicallyConvex U₂ := by
  obtain ⟨hΦd, _, _⟩ := isBiholomorphicOn_iff.mp hΦ
  obtain ⟨Ψ, hΨ, _, hright⟩ := hΦ.exists_symm
  obtain ⟨hΨd, hΨbij, _⟩ := isBiholomorphicOn_iff.mp hΨ
  refine isHolomorphicallyConvex_iff.mpr fun L hLU₂ hLc ↦ ?_
  let K : Set V₁ := Ψ '' L
  have hKU₁ : K ⊆ U₁ := by
    rintro _ ⟨y, hyL, rfl⟩
    exact hΨbij.mapsTo (hLU₂ hyL)
  have hKc : IsCompact K := hLc.image_of_continuousOn (hΨd.continuousOn.mono hLU₂)
  have hΦK : Φ '' K = L := by
    ext y
    simp only [K, mem_image]
    constructor
    · rintro ⟨_, ⟨w, hwL, rfl⟩, rfl⟩
      simpa only [hright (hLU₂ hwL)] using hwL
    · exact fun hyL ↦ ⟨Ψ y, ⟨y, hyL, rfl⟩, hright (hLU₂ hyL)⟩
  rw [← hΦK, ← hΦ.holomorphicHull_image hKU₁]
  exact (isHolomorphicallyConvex_iff.mp h₁ hKU₁ hKc).image_of_continuousOn
    (hΦd.continuousOn.mono (holomorphicHull_subset U₁ K))

/-- **Biholomorphic invariance of holomorphic convexity.** If `Φ` is biholomorphic from `U₁ ⊆ V₁`
onto `U₂ ⊆ V₂`, then `U₁` is holomorphically convex if and only if `U₂` is holomorphically
convex. -/
theorem IsBiholomorphicOn.isHolomorphicallyConvex_iff
    {Φ : V₁ → V₂} {U₁ : Set V₁} {U₂ : Set V₂}
    (hΦ : IsBiholomorphicOn Φ U₁ U₂) :
    IsHolomorphicallyConvex U₁ ↔ IsHolomorphicallyConvex U₂ := by
  obtain ⟨Ψ, hΨ, _, _⟩ := hΦ.exists_symm
  exact ⟨hΦ.isHolomorphicallyConvex_imp, hΨ.isHolomorphicallyConvex_imp⟩

end BiholomorphicInvariance

section BiholomorphicPseudoconvexity

/-- **Biholomorphic invariance of pseudoconvexity.** If `U₁ ⊆ EuclideanSpace ℂ (Fin n)` and
`U₂ ⊆ EuclideanSpace ℂ (Fin m)` are open sets and `Φ` is biholomorphic from `U₁` onto `U₂`, then
`U₁` is pseudoconvex if and only if `U₂` is pseudoconvex. -/
theorem IsBiholomorphicOn.isPseudoconvex_iff
    {n m : ℕ} {Φ : EuclideanSpace ℂ (Fin n) → EuclideanSpace ℂ (Fin m)}
    {U₁ : Set (EuclideanSpace ℂ (Fin n))} {U₂ : Set (EuclideanSpace ℂ (Fin m))}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hΦ : IsBiholomorphicOn Φ U₁ U₂) :
    IsPseudoconvex U₁ ↔ IsPseudoconvex U₂ :=
  ((isPseudoconvex_tfae_euclideanSpace hU₁).out 1 4).trans
    (hΦ.isHolomorphicallyConvex_iff.trans
      ((isPseudoconvex_tfae_euclideanSpace hU₂).out 1 4).symm)

end BiholomorphicPseudoconvexity

/-! ### Metric boundary-distance identity on proper open subsets of real normed spaces -/

section MetricBoundaryDistance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma exists_mem_frontier_dist_le_of_isOpen {Ω : Set E} (hΩ : IsOpen Ω)
    {z p : E} (hz : z ∈ Ω) (hp : p ∈ Ωᶜ) :
    ∃ q ∈ frontier Ω, dist z q ≤ dist z p := by
  let γ : ℝ → E := fun t ↦ (1 - t) • z + t • p
  have hγ_cont : Continuous γ :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  let T : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | γ t ∈ Ω}
  let t₀ : ℝ := sSup T
  have h0T : (0 : ℝ) ∈ T := ⟨⟨le_rfl, zero_le_one⟩, by simpa [γ] using hz⟩
  have hT_bdd : BddAbove T := ⟨1, fun _ ht ↦ ht.1.2⟩
  have ht₀_nn : 0 ≤ t₀ := le_csSup hT_bdd h0T
  have ht₀_le : t₀ ≤ 1 := csSup_le ⟨0, h0T⟩ fun _ ht ↦ ht.1.2
  have hcl : γ t₀ ∈ closure Ω := mem_closure_iff_nhds.mpr fun W hW ↦ by
    obtain ⟨r, hr, hrW⟩ := Metric.mem_nhds_iff.mp (hγ_cont.continuousAt.preimage_mem_nhds hW)
    obtain ⟨t, htT, hlt⟩ := exists_lt_of_lt_csSup ⟨0, h0T⟩ (by linarith : t₀ - r < t₀)
    have ht_le : t ≤ t₀ := le_csSup hT_bdd htT
    refine ⟨γ t, hrW (mem_ball.mpr ?_), htT.2⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hnot_mem : γ t₀ ∉ Ω := fun hmem ↦ by
    have ht₀_lt : t₀ < 1 := lt_of_le_of_ne ht₀_le fun h1 ↦ hp (by simpa [γ, h1] using hmem)
    obtain ⟨r, hr, hrΩ⟩ := Metric.isOpen_iff.mp (hΩ.preimage hγ_cont) t₀ hmem
    let s : ℝ := min (t₀ + r / 2) 1
    have hs_gt : t₀ < s := lt_min (by linarith) ht₀_lt
    have hs_ball : s ∈ ball t₀ r := by
      rw [mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
      linarith [min_le_left (t₀ + r / 2) 1]
    exact (le_csSup hT_bdd ⟨⟨ht₀_nn.trans hs_gt.le, min_le_right _ _⟩, hrΩ hs_ball⟩).not_gt hs_gt
  have hfr : γ t₀ ∈ frontier Ω := by
    rw [hΩ.frontier_eq]
    exact ⟨hcl, hnot_mem⟩
  refine ⟨γ t₀, hfr, ?_⟩
  have hsub : z - γ t₀ = t₀ • (z - p) := by
    dsimp only [γ]
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg ht₀_nn]
  exact mul_le_of_le_one_left (norm_nonneg _) ht₀_le

/-- Every nonempty proper open subset `Ω` of a real normed space `E` has nonempty frontier. -/
theorem nonempty_frontier_of_isOpen_of_nonempty_of_ne_univ
    {Ω : Set E} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) (hproper : Ω ≠ Set.univ) :
    (frontier Ω).Nonempty := by
  obtain ⟨z, hz⟩ := hne
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hproper
  obtain ⟨q, hq, _⟩ := exists_mem_frontier_dist_le_of_isOpen hΩ hz hp
  exact ⟨q, hq⟩

/-- **Metric boundary-distance identity.** For any proper open subset `Ω ≠ Set.univ` of a real
normed space `E` and any point `z ∈ Ω`, the distance from `z` to `frontier Ω` equals the distance
from `z` to `Ωᶜ` and is strictly positive. -/
theorem infDist_frontier_eq_infDist_compl_of_isOpen
    {Ω : Set E} (hΩ : IsOpen Ω) (hproper : Ω ≠ Set.univ) {z : E} (hz : z ∈ Ω) :
    Metric.infDist z (frontier Ω) = Metric.infDist z Ωᶜ ∧
      0 < Metric.infDist z (frontier Ω) := by
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hproper
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_of_isOpen_of_nonempty_of_ne_univ hΩ ⟨z, hz⟩ hproper
  have hfr_sub : frontier Ω ⊆ Ωᶜ := by
    rw [hΩ.frontier_eq]
    exact fun _ hx ↦ hx.2
  have heq : Metric.infDist z (frontier Ω) = Metric.infDist z Ωᶜ := by
    refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset hfr_sub hfr_ne)
    refine (Metric.le_infDist hcompl_ne).mpr fun p hp ↦ ?_
    obtain ⟨q, hq, hle⟩ := exists_mem_frontier_dist_le_of_isOpen hΩ hz hp
    exact (Metric.infDist_le_dist_of_mem hq).trans hle
  have hpos : 0 < Metric.infDist z Ωᶜ :=
    (hΩ.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hz)
  exact ⟨heq, heq.symm ▸ hpos⟩

end MetricBoundaryDistance

/-! ### Oka's boundary-distance plurisubharmonicity theorem and Hartogs-shell sharpness -/

section OkaBoundaryDistance

private lemma exists_differentiableOn_re_approx_sphere_of_continuousOn
    {g : ℂ → ℝ} (hg : ContinuousOn g (sphere (0 : ℂ) 1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (R : ℝ) (h : ℂ → ℂ), 1 < R ∧ DifferentiableOn ℂ h (ball (0 : ℂ) R) ∧
      (h 0).re = Real.circleAverage g 0 1 + ε ∧
      ∀ ζ ∈ sphere (0 : ℂ) 1, g ζ + ε / 2 < (h ζ).re := by
  classical
  have hg_abs : ContinuousOn g (sphere (0 : ℂ) |(1 : ℝ)|) := by simpa using hg
  have hg_ci : CircleIntegrable g 0 1 := hg_abs.circleIntegrable'
  have hgc_ci : CircleIntegrable (fun ζ ↦ (g ζ : ℂ)) 0 1 := by
    simp only [CircleIntegrable, intervalIntegrable_iff] at hg_ci ⊢
    exact Complex.ofRealCLM.integrable_comp hg_ci
  let F : ℂ → ℂ :=
    fun w ↦ Real.circleAverage (fun ζ ↦ herglotzRieszKernel 0 w ζ • (g ζ : ℂ)) 0 1
  let P : ℂ → ℝ := (ball (0 : ℂ) 1).piecewise (TauCeti.planarPoissonIntegral g 0 1) g
  have hball_sub_compl : ball (0 : ℂ) 1 ⊆ (sphere (0 : ℂ) |(1 : ℝ)|)ᶜ := fun w hw hws ↦ by
    have h1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    have h2 : ‖w‖ = 1 := by simpa using hws
    linarith
  have hF_an : AnalyticOnNhd ℂ F (ball (0 : ℂ) 1) :=
    (analyticOnNhd_circleAverage_herglotzRieszKernel_smul hgc_ci).mono hball_sub_compl
  have hF_re : ∀ w ∈ ball (0 : ℂ) 1, (F w).re = P w := fun w hw ↦ by
    dsimp only [F, P]
    rw [Set.piecewise_eq_of_mem _ _ _ hw, TauCeti.planarPoissonIntegral_def,
      poissonKernel_eq_re_herglotzRieszKernel]
    exact re_circleAverage_herglotzRieszKernel_smul hg_ci (hball_sub_compl hw)
  have hP0 : P 0 = Real.circleAverage g 0 1 := by
    have h0b : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    dsimp only [P]
    rw [Set.piecewise_eq_of_mem _ _ _ h0b, TauCeti.planarPoissonIntegral_def]
    refine Real.circleAverage_congr_sphere fun ζ hζ ↦ ?_
    have hζ1 : ‖ζ‖ = 1 := by simpa using hζ
    simp [poissonKernel_def, hζ1]
  have hP_cont : ContinuousOn P (closedBall (0 : ℂ) 1) := fun w hw ↦ by
    by_cases hwb : w ∈ ball (0 : ℂ) 1
    · have hev : P =ᶠ[𝓝 w] fun z ↦ (F z).re :=
        eventually_of_mem (isOpen_ball.mem_nhds hwb) fun z hz ↦ (hF_re z hz).symm
      exact ((Complex.continuous_re.comp_continuousOn hF_an.continuousOn).continuousAt
        (isOpen_ball.mem_nhds hwb) |>.congr hev.symm).continuousWithinAt
    · have hws : w ∈ sphere (0 : ℂ) 1 := by
        rw [mem_closedBall_zero_iff] at hw
        rw [mem_ball_zero_iff, not_lt] at hwb
        exact mem_sphere_zero_iff_norm.mpr (le_antisymm hw hwb)
      have hPw : P w = g w := Set.piecewise_eq_of_notMem _ _ _ hwb
      have hcb_sub : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) 1 ∪ sphere (0 : ℂ) 1 := fun z hz ↦ by
        rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hz) with hlt | heq
        · exact Or.inl (mem_ball_zero_iff.mpr hlt)
        · exact Or.inr (mem_sphere_zero_iff_norm.mpr heq)
      have ht_ball : Tendsto P (𝓝[ball (0 : ℂ) 1] w) (𝓝 (g w)) := by
        have hws_abs : w ∈ sphere (0 : ℂ) |(1 : ℝ)| := by simpa using hws
        have ht0 := TauCeti.tendsto_planarPoissonIntegral hg_abs hws_abs
        rw [abs_one] at ht0
        exact ht0.congr' (eventually_nhdsWithin_of_forall fun z hz ↦
          (Set.piecewise_eq_of_mem _ _ _ hz).symm)
      have ht_sph : Tendsto P (𝓝[sphere (0 : ℂ) 1] w) (𝓝 (g w)) :=
        (hg.continuousWithinAt hws).congr' (eventually_nhdsWithin_of_forall fun z hz ↦ by
          have hznb : z ∉ ball (0 : ℂ) 1 := by
            rw [mem_sphere_zero_iff_norm] at hz
            simp [hz]
          exact (Set.piecewise_eq_of_notMem _ _ _ hznb).symm)
      rw [ContinuousWithinAt, hPw]
      exact (tendsto_sup.mpr ⟨ht_ball, ht_sph⟩).mono_left
        ((nhdsWithin_mono w hcb_sub).trans_eq (nhdsWithin_union w _ _))
  obtain ⟨δ, hδ_pos, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp
    ((isCompact_closedBall (0 : ℂ) 1).uniformContinuousOn_of_continuous hP_cont)
    (ε / 2) (half_pos hε)
  let r : ℝ := max (1 / 2) (1 - δ / 2)
  have hr_pos : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hr_lt : r < 1 := max_lt (by norm_num) (by linarith)
  let h : ℂ → ℂ := fun ζ ↦ F ((r : ℂ) * ζ) + (ε : ℂ)
  have hmaps_r : MapsTo (fun ζ : ℂ ↦ (r : ℂ) * ζ) (ball (0 : ℂ) r⁻¹) (ball (0 : ℂ) 1) := by
    intro ζ hζ
    rw [mem_ball_zero_iff] at hζ ⊢
    rw [norm_mul, Complex.norm_of_nonneg hr_pos.le]
    exact (mul_lt_mul_of_pos_left hζ hr_pos).trans_eq (mul_inv_cancel₀ hr_pos.ne')
  have hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) r⁻¹) :=
    (hF_an.differentiableOn.comp (differentiable_id.const_mul (r : ℂ)).differentiableOn
      hmaps_r).add_const (ε : ℂ)
  refine ⟨r⁻¹, h, one_lt_inv₀ hr_pos |>.mpr hr_lt, hh_diff, ?_, fun ζ hζ ↦ ?_⟩
  · dsimp only [h]
    rw [mul_zero, Complex.add_re, hF_re 0 (mem_ball_self zero_lt_one), hP0, Complex.ofReal_re]
  · have hζ1 : ‖ζ‖ = 1 := mem_sphere_zero_iff_norm.mp hζ
    have hrζ_ball : (r : ℂ) * ζ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr_pos.le, hζ1, mul_one]
      exact hr_lt
    have hζ_nb : ζ ∉ ball (0 : ℂ) 1 := by simp [hζ1]
    have hPζ : P ζ = g ζ := Set.piecewise_eq_of_notMem _ _ _ hζ_nb
    have hdist : dist ((r : ℂ) * ζ) ζ < δ := by
      rw [dist_eq_norm, show (r : ℂ) * ζ - ζ = ((r - 1 : ℝ) : ℂ) * ζ by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ1, mul_one,
        abs_of_neg (sub_neg.mpr hr_lt)]
      linarith [le_max_right (1 / 2) (1 - δ / 2)]
    have hnear := hδ_uc ((r : ℂ) * ζ) (ball_subset_closedBall hrζ_ball) ζ
      (sphere_subset_closedBall hζ) hdist
    rw [Real.dist_eq, hPζ] at hnear
    dsimp only [h]
    rw [Complex.add_re, hF_re ((r : ℂ) * ζ) hrζ_ball, Complex.ofReal_re]
    linarith [(abs_lt.mp hnear).1]

private lemma exp_neg_mem_of_isPseudoconvex_disc {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hopen : IsOpen Ω)
    {ψ : EuclideanSpace ℂ (Fin n) → ℝ} (hψ_cont : ContinuousOn ψ Ω)
    (hψ_psh : IsPlurisubharmonicOn (fun z ↦ (ψ z : EReal)) Ω)
    (hψ_exh : ∀ c : ℝ, IsCompact {z ∈ Ω | ψ z ≤ c})
    {z₀ v w : EuclideanSpace ℂ (Fin n)}
    (hD : (fun ζ : ℂ ↦ z₀ + ζ • v) '' closedBall (0 : ℂ) 1 ⊆ Ω) (hw : ‖w‖ ≤ 1)
    {R : ℝ} (hR : 1 < R) {h : ℂ → ℂ} (hh_diff : DifferentiableOn ℂ h (ball (0 : ℂ) R))
    (hh_sph : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ‖Complex.exp (-h ζ)‖ < Metric.infDist (z₀ + ζ • v) Ωᶜ) :
    z₀ + Complex.exp (-h 0) • w ∈ Ω := by
  let Φ : ℝ → ℂ → EuclideanSpace ℂ (Fin n) :=
    fun t ζ ↦ z₀ + ζ • v + ((t : ℂ) * Complex.exp (-h ζ)) • w
  have hcb_sub_R : closedBall (0 : ℂ) 1 ⊆ ball (0 : ℂ) R := fun ζ hζ ↦
    mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hζ).trans_lt hR)
  have hΦ_diff : ∀ t : ℝ, DifferentiableOn ℂ (Φ t) (ball (0 : ℂ) R) := fun t ↦
    ((differentiable_const z₀).add (differentiable_id.smul_const v)).differentiableOn.add
      (((hh_diff.neg.cexp).const_mul (t : ℂ)).smul_const w)
  let Dbar := ↥(closedBall (0 : ℂ) 1)
  have : CompactSpace Dbar := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : ℂ) 1)
  let Ψ : ℝ × Dbar → EuclideanSpace ℂ (Fin n) := fun p ↦ Φ p.1 p.2.val
  have hh_Dbar : Continuous (fun q : Dbar ↦ h q.val) :=
    continuousOn_iff_continuous_domRestrict.mp (hh_diff.continuousOn.mono hcb_sub_R)
  have hΨ_cont : Continuous Ψ := by
    refine ((continuous_const.add (continuous_subtypeVal.comp continuous_snd |>.smul
      continuous_const)).add (((Complex.continuous_ofReal.comp continuous_fst).mul
        (Complex.continuous_exp.comp (hh_Dbar.comp continuous_snd).neg)).smul continuous_const))
  let B : Set (EuclideanSpace ℂ (Fin n)) :=
    (fun p : ℝ × ℂ ↦ Φ p.1 p.2) '' (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1)
  have hΦ_uncurry_cont : ContinuousOn (fun p : ℝ × ℂ ↦ Φ p.1 p.2)
      (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) := by
    have hh_sph_cont : ContinuousOn (fun p : ℝ × ℂ ↦ h p.2)
        (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) 1) :=
      (hh_diff.continuousOn.mono (sphere_subset_closedBall.trans hcb_sub_R)).comp
        continuous_snd.continuousOn fun _ hp ↦ hp.2
    exact ((continuousOn_const.add (continuous_snd.continuousOn.smul continuousOn_const)).add
      (((Complex.continuous_ofReal.comp continuous_fst).continuousOn.mul
        (Complex.continuous_exp.comp_continuousOn hh_sph_cont.neg)).smul continuousOn_const))
  have hB_comp : IsCompact B :=
    (isCompact_Icc.prod (isCompact_sphere (0 : ℂ) 1)).image_of_continuousOn hΦ_uncurry_cont
  have hB_ne : B.Nonempty :=
    ⟨Φ 0 1, ⟨(0, 1), ⟨⟨le_rfl, zero_le_one⟩, by simp⟩, rfl⟩⟩
  have hB_sub : B ⊆ Ω := by
    rintro _ ⟨⟨t, ζ⟩, ⟨ht, hζ⟩, rfl⟩
    have hnorm : dist (Φ t ζ) (z₀ + ζ • v) < Metric.infDist (z₀ + ζ • v) Ωᶜ := by
      have hsub : Φ t ζ - (z₀ + ζ • v) = ((t : ℂ) * Complex.exp (-h ζ)) • w :=
        add_sub_cancel_left _ _
      rw [dist_eq_norm, hsub, norm_smul, norm_mul, Complex.norm_of_nonneg ht.1]
      have h1 : t * ‖Complex.exp (-h ζ)‖ * ‖w‖ ≤ 1 * ‖Complex.exp (-h ζ)‖ * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)) hw (norm_nonneg w)
          (mul_nonneg zero_le_one (norm_nonneg _))
      have h2 : t * ‖Complex.exp (-h ζ)‖ * ‖w‖ ≤ ‖Complex.exp (-h ζ)‖ := by simpa using h1
      exact h2.trans_lt (hh_sph ζ hζ)
    by_contra hxΩ
    exact hnorm.not_ge
      ((Metric.infDist_le_dist_of_mem (mem_compl hxΩ)).trans_eq (dist_comm _ _))
  obtain ⟨b₀, _, hb₀_max⟩ := hB_comp.exists_isMaxOn hB_ne (hψ_cont.mono hB_sub)
  let M : ℝ := ψ b₀
  let KM : Set (EuclideanSpace ℂ (Fin n)) := {x ∈ Ω | ψ x ≤ M}
  have hKM_closed : IsClosed KM := (hψ_exh M).isClosed
  have htrap : ∀ t ∈ Icc (0 : ℝ) 1, (∀ q : Dbar, Ψ (t, q) ∈ Ω) →
      ∀ q : Dbar, Ψ (t, q) ∈ KM := by
    intro t ht htΩ q
    let Wt : Set ℂ := ball (0 : ℂ) R ∩ (Φ t) ⁻¹' Ω
    have hWt_open : IsOpen Wt :=
      (hΦ_diff t).continuousOn.isOpen_inter_preimage isOpen_ball hopen
    have hcb_Wt : closedBall (0 : ℂ) 1 ⊆ Wt := fun ζ hζ ↦ ⟨hcb_sub_R hζ, htΩ ⟨ζ, hζ⟩⟩
    obtain ⟨_, hcomp_psh⟩ := isPlurisubharmonicOn_comp_differentiableOn hWt_open hopen
      ((hΦ_diff t).mono inter_subset_left) (fun _ hζ ↦ hζ.2) hψ_cont hψ_psh
    obtain ⟨ζ₀, hζ₀_fr, hζ₀_max⟩ :=
      (hcomp_psh.mono (interior_subset.trans hcb_Wt)).exists_mem_frontier_forall_le
        (isCompact_closedBall (0 : ℂ) 1) ⟨0, mem_closedBall_self zero_le_one⟩
        (hcomp_psh.mono hcb_Wt).upperSemicontinuousOn
    have hζ₀_sph : ζ₀ ∈ sphere (0 : ℂ) 1 := by
      have h1 : ζ₀ ∈ closedBall (0 : ℂ) 1 := isClosed_closedBall.frontier_subset hζ₀_fr
      have h2 : ζ₀ ∉ ball (0 : ℂ) 1 := fun hb ↦
        hζ₀_fr.2 (interior_maximal ball_subset_closedBall isOpen_ball hb)
      rw [mem_closedBall_zero_iff] at h1
      rw [mem_ball_zero_iff, not_lt] at h2
      exact mem_sphere_zero_iff_norm.mpr (le_antisymm h1 h2)
    have hle_ζ₀ : ψ (Φ t q.val) ≤ ψ (Φ t ζ₀) := EReal.coe_le_coe_iff.mp (hζ₀_max q.val q.property)
    have hle_M : ψ (Φ t ζ₀) ≤ M := isMaxOn_iff.mp hb₀_max (Φ t ζ₀) ⟨(t, ζ₀), ⟨ht, hζ₀_sph⟩, rfl⟩
    exact ⟨htΩ q, hle_ζ₀.trans hle_M⟩
  let U_good : Set ℝ := (Prod.fst '' (Ψ ⁻¹' Ωᶜ))ᶜ
  let V_bad : Set ℝ := Prod.fst '' (Ψ ⁻¹' KMᶜ)
  have hU_open : IsOpen U_good :=
    (isClosedMap_fst_of_compactSpace _ (hopen.isClosed_compl.preimage hΨ_cont)).isOpen_compl
  have hV_open : IsOpen V_bad :=
    isOpenMap_fst _ (hKM_closed.isOpen_compl.preimage hΨ_cont)
  have hcov : Icc (0 : ℝ) 1 ⊆ U_good ∪ V_bad := fun t _ ↦ by
    classical
    refine if htV : t ∈ V_bad then Or.inr htV else Or.inl fun ⟨⟨t', q⟩, hqΩc, htt'⟩ ↦ ?_
    subst htt'
    exact htV ⟨(t', q), fun hqKM ↦ hqΩc hqKM.1, rfl⟩
  have h0U : (0 : ℝ) ∈ U_good := by
    rintro ⟨⟨t, q⟩, hqΩc, ht0⟩
    dsimp only at ht0
    subst ht0
    have hmem : Ψ (0, q) ∈ Ω := by simpa [Ψ, Φ] using hD ⟨q.val, q.property, rfl⟩
    exact hqΩc hmem
  have h1_not_V : (1 : ℝ) ∉ V_bad := fun h1V ↦ by
    obtain ⟨t, ht_Icc, htU, ⟨⟨t', q⟩, hqKM, htt'⟩⟩ :=
      isPreconnected_Icc U_good V_bad hU_open hV_open hcov
        ⟨0, left_mem_Icc.mpr zero_le_one, h0U⟩ ⟨1, right_mem_Icc.mpr zero_le_one, h1V⟩
    dsimp only at htt'
    subst htt'
    have htΩ : ∀ p : Dbar, Ψ (t', p) ∈ Ω := fun p ↦
      by_contra fun hp ↦ htU ⟨(t', p), hp, rfl⟩
    exact hqKM (htrap t' ht_Icc htΩ q)
  have h1_0 : Ψ (1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ KM :=
    by_contra fun hnot ↦ h1_not_V ⟨(1, ⟨0, mem_closedBall_self zero_le_one⟩), hnot, rfl⟩
  simpa [Ψ, Φ] using h1_0.1

/-- **Oka's boundary-distance theorem.** On every proper pseudoconvex open subset
`Ω ⊂ EuclideanSpace ℂ (Fin n)` (`Ω ≠ Set.univ`), the function
`z ↦ -Real.log (Metric.infDist z Ωᶜ)` is continuous and plurisubharmonic on `Ω`. -/
theorem IsPseudoconvex.isPlurisubharmonicOn_neg_log_infDist_compl
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsPseudoconvex Ω) (hproper : Ω ≠ Set.univ) :
    ContinuousOn (fun z ↦ -Real.log (Metric.infDist z Ωᶜ)) Ω ∧
      IsPlurisubharmonicOn (fun z ↦ ((-Real.log (Metric.infDist z Ωᶜ) : ℝ) : EReal)) Ω := by
  obtain ⟨hopen, ψ, hψ_cont, hψ_psh, hψ_exh⟩ := isPseudoconvex_iff.mp hΩ
  have hcompl_ne : Ωᶜ.Nonempty := nonempty_compl.mpr hproper
  have hinf_pos : ∀ z ∈ Ω, 0 < Metric.infDist z Ωᶜ := fun z hz ↦
    (hopen.isClosed_compl.notMem_iff_infDist_pos hcompl_ne).mp (not_not.mpr hz)
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -Real.log (Metric.infDist z Ωᶜ)
  have hu_cont : ContinuousOn u Ω :=
    ((Metric.continuous_infDist_pt Ωᶜ).continuousOn.log fun z hz ↦ (hinf_pos z hz).ne').neg
  refine ⟨hu_cont, (isPlurisubharmonicOn_coe_iff hu_cont).2 fun z₀ hz₀ v hD ↦ ?_⟩
  let g : ℂ → ℝ := fun ζ ↦ u (z₀ + ζ • v)
  have hg_sph : ContinuousOn g (sphere (0 : ℂ) 1) :=
    hu_cont.comp (continuous_const.add (continuous_id.smul continuous_const)).continuousOn
      fun ζ hζ ↦ hD ⟨ζ, sphere_subset_closedBall hζ, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨R, h, hR, hh_diff, hh0_re, hh_sph_re⟩ :=
    exists_differentiableOn_re_approx_sphere_of_continuousOn hg_sph hε
  have hh_sph_norm : ∀ ζ ∈ sphere (0 : ℂ) 1,
      ‖Complex.exp (-h ζ)‖ < Metric.infDist (z₀ + ζ • v) Ωᶜ := fun ζ hζ ↦ by
    have hre := hh_sph_re ζ hζ
    have hpos_ζ : 0 < Metric.infDist (z₀ + ζ • v) Ωᶜ :=
      hinf_pos _ (hD ⟨ζ, sphere_subset_closedBall hζ, rfl⟩)
    rw [Complex.norm_exp, Complex.neg_re, ← Real.exp_log hpos_ζ]
    exact Real.exp_lt_exp.mpr (by dsimp only [g, u] at hre; linarith)
  have hexp_le : ‖Complex.exp (-h 0)‖ ≤ Metric.infDist z₀ Ωᶜ := by
    refine (Metric.le_infDist hcompl_ne).mpr fun p hp ↦ ?_
    by_contra! hlt
    let c₀ : ℂ := Complex.exp (-h 0)
    have hc₀_pos : 0 < ‖c₀‖ := by
      dsimp only [c₀]
      rw [Complex.norm_exp]
      exact Real.exp_pos _
    let w : EuclideanSpace ℂ (Fin n) := c₀⁻¹ • (p - z₀)
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [norm_smul, norm_inv, ← div_eq_inv_mul, div_le_one hc₀_pos]
      rw [dist_comm, dist_eq_norm] at hlt
      exact hlt.le
    have hp_eq : z₀ + c₀ • w = p := by
      dsimp only [w]
      rw [smul_smul, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_smul, add_sub_cancel]
    have hp_mem : z₀ + c₀ • w ∈ Ω :=
      exp_neg_mem_of_isPseudoconvex_disc hopen hψ_cont hψ_psh hψ_exh hD hw_norm hR hh_diff
        hh_sph_norm
    exact hp (hp_eq ▸ hp_mem)
  have hlog_le : -(h 0).re ≤ Real.log (Metric.infDist z₀ Ωᶜ) := by
    have h1 := Real.log_le_log (by rw [Complex.norm_exp]; exact Real.exp_pos _) hexp_le
    rwa [Complex.norm_exp, Complex.neg_re, Real.log_exp] at h1
  dsimp only [u, g]
  linarith [hh0_re]

/-- **Oka's boundary-distance theorem for `frontier Ω`.** On every nonempty proper pseudoconvex open
subset `Ω ⊂ EuclideanSpace ℂ (Fin n)`, `z ↦ -Real.log (Metric.infDist z (frontier Ω))` is
continuous and plurisubharmonic on `Ω`. -/
theorem IsPseudoconvex.isPlurisubharmonicOn_neg_log_infDist_frontier
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsPseudoconvex Ω) (hne : Ω.Nonempty) (hproper : Ω ≠ Set.univ) :
    ContinuousOn (fun z ↦ -Real.log (Metric.infDist z (frontier Ω))) Ω ∧
      IsPlurisubharmonicOn
        (fun z ↦ ((-Real.log (Metric.infDist z (frontier Ω)) : ℝ) : EReal)) Ω := by
  have hfr_ne : (frontier Ω).Nonempty :=
    nonempty_frontier_of_isOpen_of_nonempty_of_ne_univ hΩ.isOpen hne hproper
  have hfr_pos : ∀ z ∈ Ω, 0 < Metric.infDist z (frontier Ω) := fun z hz ↦
    (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun hz_fr ↦
      hz_fr.2 (hΩ.isOpen.interior_eq.symm ▸ hz)
  have hcont : ContinuousOn (fun z ↦ -Real.log (Metric.infDist z (frontier Ω))) Ω :=
    ((Metric.continuous_infDist_pt (frontier Ω)).continuousOn.log
      fun z hz ↦ (hfr_pos z hz).ne').neg
  refine ⟨hcont, (hΩ.isPlurisubharmonicOn_neg_log_infDist_compl hproper).2.congr fun z hz ↦ ?_⟩
  rw [(infDist_frontier_eq_infDist_compl_of_isOpen hΩ.isOpen hproper hz).1]

private lemma isPseudoconvex_of_isPlurisubharmonicOn_neg_log_infDist_compl
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))} (hΩ : IsOpen Ω) (hproper : Ω ≠ Set.univ)
    (hpsh : IsPlurisubharmonicOn (fun z ↦ ((-Real.log (Metric.infDist z Ωᶜ) : ℝ) : EReal)) Ω) :
    IsPseudoconvex Ω := by
  obtain ⟨p, hp⟩ := nonempty_compl.mpr hproper
  have hinf_pos : ∀ z ∈ Ω, 0 < Metric.infDist z Ωᶜ := fun z hz ↦
    (hΩ.isClosed_compl.notMem_iff_infDist_pos ⟨p, hp⟩).mp (not_not.mpr hz)
  let ψ : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -Real.log (Metric.infDist z Ωᶜ) + ‖z‖ ^ 2
  have hcont_ψ : ContinuousOn ψ Ω :=
    ((Metric.continuous_infDist_pt Ωᶜ).continuousOn.log fun z hz ↦ (hinf_pos z hz).ne').neg.add
      (continuous_norm.pow 2).continuousOn
  have hpsh_sq : IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin n) ↦ ((‖z‖ ^ 2 : ℝ) : EReal)) Ω :=
    (isPlurisubharmonicOn_coe_iff_re_leviForm_nonneg hΩ (contDiff_norm_sq ℂ).contDiffOn).2
      fun _ _ _ ↦ by
        rw [TauCeti.leviForm_norm_sq]
        simp [← Complex.ofReal_pow]
  refine isPseudoconvex_iff.mpr ⟨hΩ, ψ, hcont_ψ,
    (hpsh.add hpsh_sq).congr fun _ _ ↦ (EReal.coe_add _ _).symm, fun c ↦ ?_⟩
  let S : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | ψ z ≤ c}
  have hS_closed : IsClosed S := by
    refine closure_subset_iff_isClosed.mp fun z hz_cl ↦ ?_
    have : (𝓝[S] z).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hz_cl
    have hinf_ge : Real.exp (-c) ≤ Metric.infDist z Ωᶜ :=
      ge_of_tendsto ((Metric.continuous_infDist_pt Ωᶜ).continuousAt.tendsto.mono_left
        nhdsWithin_le_nhds) (eventually_nhdsWithin_of_forall fun w (hw : w ∈ S) ↦ by
          have hw_le : -c ≤ Real.log (Metric.infDist w Ωᶜ) := by
            dsimp only [S, ψ] at hw
            nlinarith [hw.2, sq_nonneg ‖w‖]
          exact (Real.exp_le_exp.mpr hw_le).trans_eq (Real.exp_log (hinf_pos w hw.1)))
    have hzΩ : z ∈ Ω := by
      by_contra hnot
      linarith [Metric.infDist_zero_of_mem (mem_compl hnot), Real.exp_pos (-c)]
    exact ⟨hzΩ, le_of_tendsto
      ((hcont_ψ.continuousAt (hΩ.mem_nhds hzΩ)).tendsto.mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun _ (hw : _ ∈ S) ↦ hw.2)⟩
  have hS_bdd : Bornology.IsBounded S :=
    (isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin n))) (r := max 2 (c + ‖p‖))).subset
      fun z hz ↦ by
        rw [mem_closedBall_zero_iff]
        have hinf_le : Metric.infDist z Ωᶜ ≤ ‖z‖ + ‖p‖ :=
          (Metric.infDist_le_dist_of_mem hp).trans (by rw [dist_eq_norm]; exact norm_sub_le z p)
        have hlog_le : Real.log (Metric.infDist z Ωᶜ) ≤ ‖z‖ + ‖p‖ :=
          (Real.log_le_log (hinf_pos z hz.1) hinf_le).trans
            ((Real.log_le_sub_one_of_pos ((hinf_pos z hz.1).trans_le hinf_le)).trans (by linarith))
        by_cases h2 : ‖z‖ ≤ 2
        · exact h2.trans (le_max_left _ _)
        · have hz2 : -Real.log (Metric.infDist z Ωᶜ) + ‖z‖ ^ 2 ≤ c := hz.2
          exact (by nlinarith : ‖z‖ ≤ c + ‖p‖).trans (le_max_right _ _)
  exact Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd

/-- **Oka's boundary-distance characterization of pseudoconvexity.** A proper open subset
`Ω ⊂ EuclideanSpace ℂ (Fin n)` (`Ω ≠ Set.univ`) is pseudoconvex if and only if
`z ↦ -Real.log (Metric.infDist z Ωᶜ)` is plurisubharmonic on `Ω`. -/
theorem isPseudoconvex_iff_isPlurisubharmonicOn_neg_log_infDist_compl
    {n : ℕ} {Ω : Set (EuclideanSpace ℂ (Fin n))}
    (hΩ : IsOpen Ω) (hproper : Ω ≠ Set.univ) :
    IsPseudoconvex Ω ↔
      IsPlurisubharmonicOn (fun z ↦ ((-Real.log (Metric.infDist z Ωᶜ) : ℝ) : EReal)) Ω :=
  ⟨fun h ↦ (h.isPlurisubharmonicOn_neg_log_infDist_compl hproper).2,
    isPseudoconvex_of_isPlurisubharmonicOn_neg_log_infDist_compl hΩ hproper⟩

/-- **Sharpness on the Euclidean Hartogs spherical shell.** On the proper open spherical shell
`S = Metric.ball 0 2 \ Metric.closedBall 0 1 ⊆ EuclideanSpace ℂ (Fin 2)`, the function
`z ↦ -Real.log (Metric.infDist z Sᶜ)` is not plurisubharmonic on `S`. -/
theorem not_isPlurisubharmonicOn_neg_log_infDist_compl_hartogsShell :
    ¬ IsPlurisubharmonicOn
      (fun z : EuclideanSpace ℂ (Fin 2) ↦
        ((-Real.log (Metric.infDist z
          (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 2 \
            Metric.closedBall 0 1)ᶜ) : ℝ) : EReal))
      (Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 2 \ Metric.closedBall 0 1) := by
  let S : Set (EuclideanSpace ℂ (Fin 2)) := Metric.ball 0 2 \ Metric.closedBall 0 1
  obtain ⟨hS_open, _, hnot_pc, _⟩ := hartogsShell_euclideanSpace_not_levi_problem
  have hS_proper : S ≠ Set.univ := fun huniv ↦ by
    have h0 : (0 : EuclideanSpace ℂ (Fin 2)) ∈ S := huniv ▸ mem_univ 0
    exact h0.2 (mem_closedBall_self zero_le_one)
  exact mt (isPseudoconvex_iff_isPlurisubharmonicOn_neg_log_infDist_compl hS_open hS_proper).mpr
    hnot_pc

end OkaBoundaryDistance

end Complex
