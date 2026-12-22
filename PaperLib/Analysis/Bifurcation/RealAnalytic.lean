module

public import PaperLib.Analysis.Bifurcation.BifurcationDirection
public import PaperLib.Analysis.Bifurcation.CrandallRabinowitz
public import TauCeti.Analysis.Analytic.Inverse

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Real-Analytic Lyapunov–Schmidt Reduction and Crandall–Rabinowitz Bifurcation

Real-analytic regularity for parametric Lyapunov–Schmidt reduction, Hadamard divided-slope
desingularization, and the Crandall–Rabinowitz simple-eigenvalue bifurcation theorem on Banach
spaces over `ℝ` (and `RCLike` fields for Lyapunov–Schmidt reduction), together with a direct
continuous-dual constructor for `IsCrandallRabinowitzAt` and branch-shifted real-analytic
bifurcation along an analytic reference curve $\gamma(\lambda)$.

## Main declarations

- `Bifurcation.LyapunovSchmidtSplitting.analyticAt_complementMap`,
  `Bifurcation.LyapunovSchmidtSplitting.analyticAt_reducedMap`,
  `Bifurcation.LyapunovSchmidtSplitting.exists_isOpen_analyticOnNhd_of_analyticAt`:
  real/complex analyticity of the Lyapunov–Schmidt complementary and reduced maps.
- `Bifurcation.dividedSlope_analyticAt`: real analyticity of the Banach-valued Hadamard divided
  slope `dividedSlope g` at $(\mu_0, 0)$ when $g$ is analytic at $(\mu_0, 0)$.
- `Bifurcation.crandallRabinowitzReducedFn_analyticAt`,
  `Bifurcation.crandallRabinowitzParam_analyticAt`,
  `Bifurcation.crandallRabinowitzCompl_analyticAt`,
  `Bifurcation.crandallRabinowitzState_analyticAt`,
  `Bifurcation.exists_analyticOnNhd_crandallRabinowitz_branch`: real-analytic Crandall–Rabinowitz
  curves $\mu, z, w, x$ on $(-\varepsilon, \varepsilon)$ with quadratic remainder bound
  $\|s z(s)\| \le C s^2$.
- `Bifurcation.IsCrandallRabinowitzAt.of_continuousLinear_dual`,
  `Bifurcation.exists_analyticOnNhd_crandallRabinowitz_along`: continuous-dual constructor for
  `IsCrandallRabinowitzAt` and real-analytic bifurcation along a reference curve $\gamma(\lambda)$.
- `Bifurcation.exists_analyticOnNhd_crandallRabinowitz_planarTranscriticalMap`,
  `Bifurcation.exists_analyticOnNhd_crandallRabinowitz_coupledQuadraticMap`: domain-authentic
  planar real-analytic bifurcation witnesses.

## References

* Yuri Cacchiò, *Local Bifurcations from Single-Mode Traveling Waves in the Filamentation
  Equation*, arXiv:2609.23145 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology
open scoped ContDiff

namespace Bifurcation

/-! ### 1. Analyticity of Lyapunov–Schmidt Complementary and Reduced Maps -/

section AnalyticLyapunovSchmidt

variable {𝕜 Λ E Y : Type*} [RCLike 𝕜]
  [NormedAddCommGroup Λ] [NormedSpace 𝕜 Λ] [CompleteSpace Λ]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

omit [CompleteSpace Λ] [CompleteSpace E] in
private lemma analyticAt_rangeEquationMap_base
    {F : Λ × E → Y} {μ₀ : Λ} {x₀ : E}
    (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
    (hF_an : AnalyticAt 𝕜 F (μ₀, x₀)) :
    AnalyticAt 𝕜 S.rangeEquationMap ((μ₀, 0), 0) := by
  rw [funext S.rangeEquationMap_def]
  let coord : (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker) × S.domCompl → Λ × E :=
    fun q ↦ (q.1.1, x₀ + (q.1.2 : E) + (q.2 : E))
  have hcoord : AnalyticAt 𝕜 coord ((μ₀, 0), 0) := by
    refine (analyticAt_fst.comp analyticAt_fst).prod ?_
    exact (analyticAt_const.add
      ((spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker.subtypeL.analyticAt _ |>.comp
        (analyticAt_snd.comp analyticAt_fst))).add
      (S.domCompl.subtypeL.analyticAt _ |>.comp analyticAt_snd)
  have hF_comp : AnalyticAt 𝕜 (fun q ↦ F (coord q)) ((μ₀, 0), 0) :=
    hF_an.comp_of_eq hcoord (by simp [coord])
  exact ((S.equivRange.symm : _ →L[𝕜] S.domCompl).analyticAt _).comp
    ((S.projRange.analyticAt _).comp hF_comp)

/-- Analyticity at $(\mu_0, 0)$ of the Lyapunov–Schmidt complementary map `S.complementMap`
whenever $F$ is analytic at $(\mu_0, x_0)$. -/
theorem LyapunovSchmidtSplitting.analyticAt_complementMap
    {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}
    (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
    (hF_an : AnalyticAt 𝕜 F (μ₀, x₀)) :
    AnalyticAt 𝕜 (S.complementMap hΩ hmem hf hn) (μ₀, 0) := by
  rw [S.complementMap_def, ContDiffAt.implicitFunction_def]
  exact HasStrictFDerivAt.analyticAt_implicitFunctionOfProdDomain _ _
    (analyticAt_rangeEquationMap_base S hF_an)

/-- Analyticity at $(\mu_0, 0)$ of the Lyapunov–Schmidt reduced map `S.reducedMap` whenever $F$
is analytic at $(\mu_0, x_0)$. -/
theorem LyapunovSchmidtSplitting.analyticAt_reducedMap
    {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}
    (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
    (hF_an : AnalyticAt 𝕜 F (μ₀, x₀)) :
    AnalyticAt 𝕜 (S.reducedMap hΩ hmem hf hn) (μ₀, 0) := by
  rw [funext (S.reducedMap_def hΩ hmem hf hn)]
  let lift : Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker → Λ × E :=
    fun p ↦ (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E))
  have hψ := S.analyticAt_complementMap hΩ hmem hf hn hF_an
  have hlift : AnalyticAt 𝕜 lift (μ₀, 0) := by
    refine analyticAt_fst.prod ?_
    exact (analyticAt_const.add
      ((spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker.subtypeL.analyticAt _ |>.comp analyticAt_snd)).add
      ((S.domCompl.subtypeL.analyticAt _).comp hψ)
  have hlift0 : lift (μ₀, 0) = (μ₀, x₀) := by simp [lift]
  exact (S.projCoker.analyticAt _).comp (hF_an.comp_of_eq hlift hlift0)

/-- Open-neighborhood analytic Lyapunov–Schmidt reduction: when $F$ is analytic at $(\mu_0, x_0)$
with $F(\mu_0, x_0) = 0$, the neighborhoods $U, V$ in
`exists_isOpen_contDiffOn_complementMap_reducedMap` can be shrunk so that `S.complementMap` and
`S.reducedMap` are `AnalyticOnNhd 𝕜` on $U$. -/
theorem LyapunovSchmidtSplitting.exists_isOpen_analyticOnNhd_of_analyticAt
    [CompleteSpace Y]
    {F : Λ × E → Y} {Ω : Set (Λ × E)} {μ₀ : Λ} {x₀ : E} {n : WithTop ℕ∞}
    (S : LyapunovSchmidtSplitting (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀))
    (hΩ : IsOpen Ω) (hmem : (μ₀, x₀) ∈ Ω) (hf : ContDiffOn 𝕜 n F Ω) (hn : n ≠ 0)
    (hF_an : AnalyticAt 𝕜 F (μ₀, x₀)) (hF₀ : F (μ₀, x₀) = 0) :
    ∃ (U : Set (Λ × (spatialFDeriv (𝕜 := 𝕜) F x₀ μ₀).ker)) (V : Set S.domCompl),
      IsOpen U ∧ (μ₀, 0) ∈ U ∧ IsOpen V ∧ (0 : S.domCompl) ∈ V ∧
      AnalyticOnNhd 𝕜 (S.complementMap hΩ hmem hf hn) U ∧
      AnalyticOnNhd 𝕜 (S.reducedMap hΩ hmem hf hn) U ∧
      (∀ p ∈ U, (p.1, x₀ + (p.2 : E) + (S.complementMap hΩ hmem hf hn p : E)) ∈ Ω ∧
        S.complementMap hΩ hmem hf hn p ∈ V) ∧
      ∀ p ∈ U, ∀ w ∈ V,
        (S.projRange (F (p.1, x₀ + (p.2 : E) + (w : E))) = 0 ↔
          w = S.complementMap hΩ hmem hf hn p) ∧
        (F (p.1, x₀ + (p.2 : E) + (w : E)) = 0 ↔
          w = S.complementMap hΩ hmem hf hn p ∧ S.reducedMap hΩ hmem hf hn p = 0) := by
  have : CompleteSpace S.codomCompl := S.isTopCompl_codom.isClosed.completeSpace_coe
  obtain ⟨U₀, V, hU₀_open, hμU₀, hV_open, h0V, -, -, hmemUV, hUV⟩ :=
    S.exists_isOpen_contDiffOn_complementMap_reducedMap hΩ hmem hf hn hF₀
  let ψ := S.complementMap hΩ hmem hf hn
  let Φ := S.reducedMap hΩ hmem hf hn
  let U := U₀ ∩ {p | AnalyticAt 𝕜 ψ p} ∩ {p | AnalyticAt 𝕜 Φ p}
  have hU_open : IsOpen U :=
    (hU₀_open.inter (isOpen_analyticAt 𝕜 ψ)).inter (isOpen_analyticAt 𝕜 Φ)
  have hμU : (μ₀, 0) ∈ U :=
    ⟨⟨hμU₀, S.analyticAt_complementMap hΩ hmem hf hn hF_an⟩,
      S.analyticAt_reducedMap hΩ hmem hf hn hF_an⟩
  exact ⟨U, V, hU_open, hμU, hV_open, h0V, fun _ hp ↦ hp.1.2, fun _ hp ↦ hp.2,
    fun p hp ↦ hmemUV p hp.1.1, fun p hp w hw ↦ hUV p hp.1.1 w hw⟩

end AnalyticLyapunovSchmidt

/-! ### 2. Analyticity of the Hadamard Divided Slope -/

section AnalyticDividedSlope

variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

private noncomputable def sndDilateCLM (t : ℝ) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0 +
    t • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

private lemma sndDilateCLM_apply (t : ℝ) (p : ℝ × ℝ) : sndDilateCLM t p = (p.1, t * p.2) := by
  ext <;> simp [sndDilateCLM]

private lemma norm_sndDilateCLM_le_one {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ‖sndDilateCLM t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p ↦ ?_
  rw [one_mul, Prod.norm_def, sndDilateCLM_apply, Prod.norm_def, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
  refine max_le (le_max_left _ _) ?_
  exact (mul_le_of_le_one_left (abs_nonneg p.2) ht.2).trans (le_max_right _ _)

private lemma continuous_sndDilateCLM : Continuous sndDilateCLM := by
  change Continuous fun t : ℝ ↦ (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0 +
    t • ((0 : (ℝ × ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))
  fun_prop

/-- **Real analyticity of the Hadamard divided slope**: if $g : \mathbb{R} \times \mathbb{R} \to G$
is analytic at $(\mu_0, 0)$ into a real Banach space $G$, then `dividedSlope g` is analytic at
$(\mu_0, 0)$. -/
theorem dividedSlope_analyticAt {g : ℝ × ℝ → G} {μ₀ : ℝ} (hg : AnalyticAt ℝ g (μ₀, 0)) :
    AnalyticAt ℝ (dividedSlope g) (μ₀, 0) := by
  obtain ⟨r, hr, hg_an⟩ := hg.exists_ball_analyticOnNhd
  let h : ℝ × ℝ → G := fun p ↦ fderiv ℝ g p (0, 1)
  have hh_an : AnalyticAt ℝ h (μ₀, 0) :=
    (ContinuousLinearMap.apply ℝ G ((0 : ℝ), (1 : ℝ))).analyticAt _ |>.comp hg.fderiv
  have hint_an : AnalyticAt ℝ
      (fun z : ℝ × ℝ ↦ ∫ t in (0 : ℝ)..1, (1 : ℝ) • h ((μ₀, 0) + sndDilateCLM t (z - (μ₀, 0))))
      (μ₀, 0) := by
    refine hh_an.intervalIntegral_smul_comp (w := fun _ ↦ (1 : ℝ)) (M := 1)
      MeasureTheory.aestronglyMeasurable_const (Eventually.of_forall fun _ _ ↦ by norm_num)
      continuous_sndDilateCLM.aestronglyMeasurable ?_
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact norm_sndDilateCLM_le_one ⟨ht.1.le, ht.2⟩
  refine hint_an.congr ?_
  filter_upwards [Metric.ball_mem_nhds (μ₀, (0 : ℝ)) hr] with p hp
  have hball_pt : ∀ t ∈ Set.Icc (0 : ℝ) 1, (p.1, t * p.2) ∈ Metric.ball (μ₀, (0 : ℝ)) r := by
    intro t ht
    rw [Metric.mem_ball, Prod.dist_eq] at hp ⊢
    refine max_lt (lt_of_le_of_lt (le_max_left _ _) hp) ?_
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg ht.1]
    exact lt_of_le_of_lt ((mul_le_of_le_one_left (abs_nonneg p.2) ht.2).trans
      (by simp [Real.dist_eq])) hp
  rw [dividedSlope_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le zero_le_one] at ht
  have hdiff : DifferentiableAt ℝ g (p.1, t * p.2) :=
    (hg_an _ (hball_pt t ht)).differentiableAt
  have hcomp : (μ₀, (0 : ℝ)) + sndDilateCLM t (p - (μ₀, 0)) = (p.1, t * p.2) := by
    rw [sndDilateCLM_apply]; ext <;> simp
  rw [one_smul, hcomp, show h (p.1, t * p.2) = fderiv ℝ g (p.1, t * p.2) (0, 1) from rfl]
  exact (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun μ y ↦ g (μ, y)) hdiff).deriv.symm

end AnalyticDividedSlope

/-! ### 3. Real-Analytic Crandall–Rabinowitz Theorem -/

section AnalyticCrandallRabinowitz

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Analyticity at $(\mu_0, 0)$ of the scalar reduced bifurcation function
`crandallRabinowitzReducedFn` when $F$ is real analytic at $(\mu_0, 0)$. -/
theorem crandallRabinowitzReducedFn_analyticAt
    {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U)
    (h : IsCrandallRabinowitzAt F μ₀ v₀) (hF_an : AnalyticAt ℝ F (μ₀, 0))
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    AnalyticAt ℝ (crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl) (μ₀, 0) := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have : CompleteSpace S.codomCompl := S.isTopCompl_codom.isClosed.completeSpace_coe
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hΦ := S.analyticAt_reducedMap hU hmem hF hk0 hF_an
  have hsub : AnalyticAt ℝ (fun q : ℝ × ℝ ↦
      (((S.reducedMap hU hmem hF hk0 (h.paramKerEmbed q) : S.codomCompl) : Y))) (μ₀, 0) :=
    (S.codomCompl.subtypeL.analyticAt _).comp
      (hΦ.comp_of_eq (h.paramKerEmbed.analyticAt _) (h.paramKerEmbed_zero_right μ₀))
  rw [funext (crandallRabinowitzReducedFn_eq_dual_reducedMap hU hmem hF h hZ_cl hZ_compl)]
  exact ((crandallRabinowitzDual h).analyticAt _).comp hsub

/-- Real analyticity at $s = 0$ of the Crandall–Rabinowitz parameter curve
`crandallRabinowitzParam` when $F$ is real analytic at $(\mu_0, 0)$. -/
theorem crandallRabinowitzParam_analyticAt
    {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    (hF_an : AnalyticAt ℝ F (μ₀, 0))
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    AnalyticAt ℝ (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl) 0 := by
  let f := crandallRabinowitzReducedFn hU hmem hF h hZ_cl hZ_compl
  let μ := crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl
  obtain ⟨ε₁, hε₁, η₁, hη₁, -, hμ_cd₁, hμ0, hμ_mem₁, -, hG_iff₁, -, -⟩ :=
    crandallRabinowitzParam_spec hU hmem hk hF h hZ_cl hZ_compl
  obtain ⟨-, -, -, -, -, -, -, hds0, hmix⟩ :=
    exists_rect_contDiffOn_crandallRabinowitzReducedFn hU hmem hk hF h hZ_cl hZ_compl
  have hf_an : AnalyticAt ℝ f (μ₀, 0) :=
    crandallRabinowitzReducedFn_analyticAt hU hmem hF h hF_an hZ_cl hZ_compl
  have hds_an : AnalyticAt ℝ (dividedSlope f) (μ₀, 0) := dividedSlope_analyticAt hf_an
  let G : ℝ × ℝ → ℝ := fun q ↦ dividedSlope f (q.2, q.1)
  have hG_an : AnalyticAt ℝ G (0, μ₀) :=
    hds_an.comp_of_eq (analyticAt_snd.prod analyticAt_fst) rfl
  have hG0 : G (0, μ₀) = 0 := by
    simp only [G, dividedSlope_zero_right]
    exact hds0
  have hG_d : _root_.deriv (fun z ↦ G (0, z)) μ₀ ≠ 0 := by
    change _root_.deriv (fun z ↦ dividedSlope f (z, 0)) μ₀ ≠ 0
    simp_rw [dividedSlope_zero_right]
    rw [hmix]
    exact one_ne_zero
  obtain ⟨g, hg_an, hg0, -, hG_iff_g⟩ :=
    hG_an.exists_analyticAt_eventually_eq_zero_iff hG0 hG_d
  have hμ_cont : ContinuousAt μ 0 :=
    (hμ_cd₁.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε₁, hε₁⟩)).continuousAt
  have hpair_nhds : Tendsto (fun s : ℝ ↦ (s, μ s)) (𝓝 (0 : ℝ)) (𝓝 (0, μ₀)) :=
    tendsto_id.prodMk_nhds (hμ0 ▸ hμ_cont)
  have hev_eq : μ =ᶠ[𝓝 (0 : ℝ)] g := by
    have hs_in : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s ∈ Ioo (-ε₁) ε₁ ∧ μ s ∈ Ioo (μ₀ - η₁) (μ₀ + η₁) :=
      Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε₁, hε₁⟩)
        (hμ_cont.preimage_mem_nhds (isOpen_Ioo.mem_nhds (by
          change crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl 0 ∈ _
          rw [hμ0]; exact ⟨by linarith, by linarith⟩)))
    filter_upwards [hs_in, hpair_nhds.eventually hG_iff_g] with s ⟨hs, hμs⟩ hiff
    have hGs : G (s, μ s) = 0 := (hG_iff₁ (μ s) hμs s hs).mpr rfl
    exact (hiff.mp hGs).symm
  exact hg_an.congr hev_eq.symm

/-- Real analyticity at $s = 0$ of the Crandall–Rabinowitz complementary curve
`crandallRabinowitzCompl` when $F$ is real analytic at $(\mu_0, 0)$. -/
theorem crandallRabinowitzCompl_analyticAt
    {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    (hF_an : AnalyticAt ℝ F (μ₀, 0))
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    AnalyticAt ℝ (crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl) 0 := by
  let S := crandallRabinowitzSplitting h hZ_cl hZ_compl
  have hk0 : ((k + 1 : ℕ∞) : WithTop ℕ∞) ≠ 0 := WithTop.coe_ne_zero.mpr (by simp)
  have hψ_an : AnalyticAt ℝ (S.complementMap hU hmem hF hk0) (μ₀, 0) :=
    S.analyticAt_complementMap hU hmem hF hk0 hF_an
  have hψs_an : AnalyticAt ℝ
      (fun q : ℝ × ℝ ↦ S.complementMap hU hmem hF hk0 (h.paramKerEmbed q)) (μ₀, 0) :=
    hψ_an.comp_of_eq (h.paramKerEmbed.analyticAt _) (h.paramKerEmbed_zero_right μ₀)
  have hds_an : AnalyticAt ℝ
      (dividedSlope (fun q : ℝ × ℝ ↦ S.complementMap hU hmem hF hk0 (h.paramKerEmbed q)))
      (μ₀, 0) := dividedSlope_analyticAt hψs_an
  have hμ_an : AnalyticAt ℝ (crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl) 0 :=
    crandallRabinowitzParam_analyticAt hU hmem hk hF h hF_an hZ_cl hZ_compl
  rw [funext (crandallRabinowitzCompl_def hU hmem hk hF h hZ_cl hZ_compl)]
  exact hds_an.comp_of_eq (hμ_an.prod analyticAt_id)
    (Prod.ext (crandallRabinowitzParam_zero hU hmem hk hF h hZ_cl hZ_compl) rfl)

/-- Real analyticity at $s = 0$ of the Crandall–Rabinowitz state curve
`crandallRabinowitzState` when $F$ is real analytic at $(\mu_0, 0)$. -/
theorem crandallRabinowitzState_analyticAt
    {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    (hF_an : AnalyticAt ℝ F (μ₀, 0))
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    AnalyticAt ℝ (crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl) 0 := by
  have hz_an := crandallRabinowitzCompl_analyticAt hU hmem hk hF h hF_an hZ_cl hZ_compl
  rw [funext (crandallRabinowitzState_def hU hmem hk hF h hZ_cl hZ_compl)]
  exact (analyticAt_id.smul analyticAt_const).add
    (analyticAt_id.smul ((Z.subtypeL.analyticAt _).comp hz_an))

private lemma quadratic_bound_of_smul_analyticAt {z : ℝ → E} (hz0 : z 0 = 0)
    (hz_an : AnalyticAt ℝ z 0) :
    ∃ δ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∀ s ∈ Ioo (-δ) δ, ‖s • z s‖ ≤ C * s ^ 2 := by
  obtain ⟨r, hr, hz_ball⟩ := hz_an.exists_ball_analyticOnNhd
  let δ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hIcc_sub : Icc (-δ) δ ⊆ Metric.ball (0 : ℝ) r := fun s hs ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    dsimp only [δ] at hs
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hz_cd : ContDiffOn ℝ 1 z (Metric.ball (0 : ℝ) r) :=
    hz_ball.contDiffOn (n := 1) Metric.isOpen_ball.uniqueDiffOn
  have hderiv_cont : ContinuousOn (fun s : ℝ ↦ _root_.deriv z s) (Icc (-δ) δ) :=
    (hz_cd.continuousOn_deriv_of_isOpen Metric.isOpen_ball le_rfl).mono hIcc_sub
  obtain ⟨smax, _, hsmax⟩ := isCompact_Icc.exists_isMaxOn (⟨0, ⟨by linarith, by linarith⟩⟩ :
    (Icc (-δ) δ).Nonempty) hderiv_cont.norm
  let C := ‖_root_.deriv z smax‖
  have hC : 0 ≤ C := norm_nonneg _
  refine ⟨δ, hδ, C, hC, fun s hs ↦ ?_⟩
  have hmv : ‖z s - z 0‖ ≤ C * ‖s - 0‖ :=
    (convex_Icc (-δ) δ).norm_image_sub_le_of_norm_deriv_le
      (fun t ht ↦ (hz_ball _ (hIcc_sub ht)).differentiableAt)
      (fun t ht ↦ hsmax ht) ⟨by linarith, by linarith⟩ ⟨hs.1.le, hs.2.le⟩
  rw [hz0, sub_zero, sub_zero, Real.norm_eq_abs] at hmv
  rw [norm_smul, Real.norm_eq_abs, ← sq_abs s, sq]
  calc |s| * ‖z s‖ ≤ |s| * (C * |s|) := mul_le_mul_of_nonneg_left hmv (abs_nonneg s)
    _ = C * (|s| * |s|) := by ring

/-- **Real-Analytic Crandall–Rabinowitz Simple-Eigenvalue Theorem**: under `IsCrandallRabinowitzAt`
and real analyticity of $F$ at $(\mu_0, 0)$, the named curves `crandallRabinowitzParam`,
`crandallRabinowitzCompl`, and `crandallRabinowitzState` are real analytic (`AnalyticOnNhd ℝ`) on
$(-\varepsilon, \varepsilon)$, satisfy the quadratic remainder bound $\|s z(s)\| \le C s^2$, and
exhaust the zero set of $F$ in an open neighborhood $W \subseteq U$ of $(\mu_0, 0)$. -/
theorem exists_analyticOnNhd_crandallRabinowitz_branch
    {F : ℝ × E → Y} {U : Set (ℝ × E)} {μ₀ : ℝ} {v₀ : E} {k : ℕ∞}
    (hU : IsOpen U) (hmem : (μ₀, (0 : E)) ∈ U) (hk : 1 ≤ k)
    (hF : ContDiffOn ℝ (k + 1 : ℕ∞) F U) (h : IsCrandallRabinowitzAt F μ₀ v₀)
    (hF_an : AnalyticAt ℝ F (μ₀, 0))
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    let μ := crandallRabinowitzParam hU hmem hk hF h hZ_cl hZ_compl
    let z := crandallRabinowitzCompl hU hmem hk hF h hZ_cl hZ_compl
    let x := crandallRabinowitzState hU hmem hk hF h hZ_cl hZ_compl
    ∃ ε > (0 : ℝ), ∃ W : Set (ℝ × E), IsOpen W ∧ (μ₀, (0 : E)) ∈ W ∧ W ⊆ U ∧
      AnalyticOnNhd ℝ μ (Ioo (-ε) ε) ∧ AnalyticOnNhd ℝ z (Ioo (-ε) ε) ∧
      AnalyticOnNhd ℝ (fun s : ℝ ↦ s • z s) (Ioo (-ε) ε) ∧
      AnalyticOnNhd ℝ x (Ioo (-ε) ε) ∧
      (∃ C ≥ (0 : ℝ), ∀ s ∈ Ioo (-ε) ε, ‖s • (z s : E)‖ ≤ C * s ^ 2) ∧
      HasDerivAt x v₀ 0 ∧ _root_.deriv x 0 = v₀ ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → x s ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε, (μ s, x s) ∈ W ∧ F (μ s, x s) = 0) ∧
      {q ∈ W | F q = 0} = {q ∈ W | q.2 = 0} ∪ (fun s ↦ (μ s, x s)) '' Ioo (-ε) ε := by
  intro μ z x
  obtain ⟨ε₀, hε₀, W₀, hW₀_open, hmemW₀, hW₀U, -, -, -, -, hx_hd, hx_deriv, hne₀, hbr₀, hset₀⟩ :=
    exists_crandallRabinowitz_open_nhds hU hmem hk hF h hZ_cl hZ_compl
  have hμ_an : AnalyticAt ℝ μ 0 :=
    crandallRabinowitzParam_analyticAt hU hmem hk hF h hF_an hZ_cl hZ_compl
  have hz_an : AnalyticAt ℝ z 0 :=
    crandallRabinowitzCompl_analyticAt hU hmem hk hF h hF_an hZ_cl hZ_compl
  have hsz_an : AnalyticAt ℝ (fun s : ℝ ↦ s • z s) 0 := analyticAt_id.smul hz_an
  have hx_an : AnalyticAt ℝ x 0 :=
    crandallRabinowitzState_analyticAt hU hmem hk hF h hF_an hZ_cl hZ_compl
  have hzw_an : AnalyticAt ℝ (fun s : ℝ ↦ (z s : E)) 0 := (Z.subtypeL.analyticAt _).comp hz_an
  have hzw0 : (z 0 : E) = 0 := by simp [z, crandallRabinowitzCompl_zero]
  obtain ⟨δ_q, hδ_q, C, hC, hquad⟩ := quadratic_bound_of_smul_analyticAt hzw0 hzw_an
  let A_set : Set ℝ := Ioo (-ε₀) ε₀ ∩ Ioo (-δ_q) δ_q ∩ {s | AnalyticAt ℝ μ s} ∩
    {s | AnalyticAt ℝ z s} ∩ {s | AnalyticAt ℝ (fun t : ℝ ↦ t • z t) s} ∩
    {s | AnalyticAt ℝ x s}
  have hA_open : IsOpen A_set :=
    ((((((isOpen_Ioo.inter isOpen_Ioo).inter (isOpen_analyticAt ℝ μ)).inter
      (isOpen_analyticAt ℝ z)).inter (isOpen_analyticAt ℝ (fun t : ℝ ↦ t • z t))).inter
      (isOpen_analyticAt ℝ x)))
  have h0A : (0 : ℝ) ∈ A_set :=
    ⟨⟨⟨⟨⟨⟨neg_neg_of_pos hε₀, hε₀⟩, ⟨neg_neg_of_pos hδ_q, hδ_q⟩⟩, hμ_an⟩, hz_an⟩, hsz_an⟩,
      hx_an⟩
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp (hA_open.mem_nhds h0A)
  have hIoo_sub : Ioo (-ε) ε ⊆ A_set := fun s hs ↦
    hε_sub (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])
  let φ₀ := crandallRabinowitzDomDual h.ne_zero hZ_cl hZ_compl
  let W : Set (ℝ × E) := W₀ ∩ {q : ℝ × E | φ₀ q.2 ∈ Ioo (-ε) ε}
  have hW_open : IsOpen W :=
    hW₀_open.inter (isOpen_Ioo.preimage (φ₀.continuous.comp continuous_snd))
  have hmemW : (μ₀, (0 : E)) ∈ W := ⟨hmemW₀, by
    change φ₀ 0 ∈ Ioo (-ε) ε
    rw [map_zero]
    exact ⟨neg_neg_of_pos hε_pos, hε_pos⟩⟩
  have hbr : ∀ s ∈ Ioo (-ε) ε, (μ s, x s) ∈ W ∧ F (μ s, x s) = 0 := fun s hs ↦ by
    have hs0 := (hIoo_sub hs).1.1.1.1.1
    refine ⟨⟨(hbr₀ s hs0).1, ?_⟩, (hbr₀ s hs0).2⟩
    change φ₀ (x s) ∈ Ioo (-ε) ε
    rwa [crandallRabinowitzDomDual_state]
  refine ⟨ε, hε_pos, W, hW_open, hmemW, inter_subset_left.trans hW₀U,
    fun s hs ↦ (hIoo_sub hs).1.1.1.2,
    fun s hs ↦ (hIoo_sub hs).1.1.2,
    fun s hs ↦ (hIoo_sub hs).1.2,
    fun s hs ↦ (hIoo_sub hs).2,
    ⟨C, hC, fun s hs ↦ hquad s (hIoo_sub hs).1.1.1.1.2⟩,
    hx_hd, hx_deriv, fun s hs ↦ hne₀ s (hIoo_sub hs).1.1.1.1.1, hbr, ?_⟩
  ext ⟨a, y⟩
  simp only [Set.mem_ofPred_eq, mem_union, mem_image]
  refine ⟨fun ⟨⟨hqW₀, hφ_y⟩, hF0⟩ ↦ ?_, ?_⟩
  · have hmem₀ : (a, y) ∈ {q ∈ W₀ | F q = 0} := ⟨hqW₀, hF0⟩
    rw [hset₀] at hmem₀
    rcases hmem₀ with ⟨_, hy0⟩ | ⟨s, -, hs_eq⟩
    · exact Or.inl ⟨⟨hqW₀, hφ_y⟩, hy0⟩
    · have hs_in : s ∈ Ioo (-ε) ε := by
        have h1 : φ₀ (x s) = φ₀ y := congrArg (fun q : ℝ × E ↦ φ₀ q.2) hs_eq
        have h2 : φ₀ (x s) = s := crandallRabinowitzDomDual_state _ _ _ _ _ _ _ s
        rw [h2] at h1
        exact h1 ▸ hφ_y
      exact Or.inr ⟨s, hs_in, hs_eq⟩
  · rintro (⟨hqW, hy0⟩ | ⟨s, hs, hs_eq⟩)
    · have hmem₀ : (a, y) ∈ {q ∈ W₀ | F q = 0} := by
        rw [hset₀]; exact Or.inl ⟨hqW.1, hy0⟩
      exact ⟨hqW, hmem₀.2⟩
    · rw [← hs_eq]
      exact hbr s hs

end AnalyticCrandallRabinowitz

/-! ### 4. Dual Constructor and Bifurcation Along a Real-Analytic Reference Branch -/

section DualAndAlong

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Continuous-dual constructor for `IsCrandallRabinowitzAt`**: if $L_0 = D_x F(\mu_0, 0)$ has
one-dimensional kernel $\mathbb{R} v_0$ and range equal to $\ker \ell$ for a continuous linear
functional $\ell \in Y^*$ satisfying $\ell(L_1 v_0) \ne 0$, then $F$ satisfies
`IsCrandallRabinowitzAt F μ₀ v₀`. -/
theorem IsCrandallRabinowitzAt.of_continuousLinear_dual
    {F : ℝ × E → Y} {μ₀ : ℝ} {v₀ : E}
    (hF : ContDiffAt ℝ 2 F (μ₀, 0)) (htriv : ∀ᶠ μ in 𝓝 μ₀, F (μ, 0) = 0) (hv₀ : v₀ ≠ 0)
    (hker : (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).ker = Submodule.span ℝ {v₀})
    {ℓ : Y →L[ℝ] ℝ}
    (hrange : (spatialFDeriv (𝕜 := ℝ) F 0 μ₀).range = LinearMap.ker (ℓ : Y →ₗ[ℝ] ℝ))
    (htrans : ℓ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀) ≠ 0) :
    IsCrandallRabinowitzAt F μ₀ v₀ := by
  let L₀ := spatialFDeriv (𝕜 := ℝ) F 0 μ₀
  let y₁ := (_root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) μ₀) v₀
  let ℓ₀ : Y →L[ℝ] ℝ := (ℓ y₁)⁻¹ • ℓ
  have hℓ₀_ker : LinearMap.ker (ℓ₀ : Y →ₗ[ℝ] ℝ) = L₀.range := by
    ext y
    change (ℓ y₁)⁻¹ * ℓ y = 0 ↔ y ∈ L₀.range
    rw [mul_eq_zero, inv_eq_zero, or_iff_right htrans, hrange]
    rfl
  have hℓ₀_y₁ : ℓ₀ y₁ = 1 := inv_mul_cancel₀ htrans
  have hex : ∃! φ : Y →L[ℝ] ℝ, LinearMap.ker (φ : Y →ₗ[ℝ] ℝ) = L₀.range ∧ φ y₁ = 1 := by
    refine ⟨ℓ₀, ⟨hℓ₀_ker, hℓ₀_y₁⟩, fun φ ⟨hφ_ker, hφ_y₁⟩ ↦ ?_⟩
    ext y
    have hy_sub : y - ℓ₀ y • y₁ ∈ L₀.range := by
      rw [← hℓ₀_ker]
      change ℓ₀ (y - ℓ₀ y • y₁) = 0
      simp [hℓ₀_y₁]
    have hφ_sub : φ (y - ℓ₀ y • y₁) = 0 := by
      change (y - ℓ₀ y • y₁) ∈ LinearMap.ker (φ : Y →ₗ[ℝ] ℝ)
      rwa [hφ_ker]
    simpa [map_sub, map_smul, hφ_y₁, sub_eq_zero] using hφ_sub
  obtain ⟨hcl, hrk, hnot⟩ :=
    (isClosed_range_and_rank_quotient_eq_one_iff_existsUnique_dual L₀ y₁).mpr hex
  exact ⟨hF, htriv, hv₀, hker, hcl, hrk, hnot⟩

end DualAndAlong

section BranchAlong

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Real-analytic Crandall–Rabinowitz bifurcation along an analytic reference curve**
$\gamma : \mathbb{R} \to E$: if $F(\lambda, \gamma(\lambda)) = 0$ near $\lambda_0$ with
$F$ real analytic at $(\lambda_0, \gamma(\lambda_0))$ and $\gamma$ real analytic at $\lambda_0$,
and the shifted map $F_{\mathrm{shift}}(\lambda, v) := F(\lambda, \gamma(\lambda) + v)$ satisfies
`IsCrandallRabinowitzAt F_shift μ₀ v₀`, then for any closed complement $Z$ of $\mathbb{R} v_0$
there exist $\alpha_0 > 0$, an open neighborhood $W$ of $(\mu_0, \gamma(\mu_0))$, and
real-analytic curves $\mu : (-\alpha_0, \alpha_0) \to \mathbb{R}$ and
$z : (-\alpha_0, \alpha_0) \to Z$ with $\mu(0) = \mu_0$, $z(0) = 0$,
$\|\alpha z(\alpha)\| \le C \alpha^2$,
$F(\mu(\alpha), \gamma(\mu(\alpha)) + \alpha v_0 + \alpha z(\alpha)) = 0$, local
zero-set exhaustiveness in $W$, and the exact first-derivative formula for $\mu'(0)$. -/
theorem exists_analyticOnNhd_crandallRabinowitz_along
    {F : ℝ × E → Y} {γ : ℝ → E} {μ₀ : ℝ} {v₀ : E}
    (hF_an : AnalyticAt ℝ F (μ₀, γ μ₀)) (hγ_an : AnalyticAt ℝ γ μ₀)
    (hγ_sol : ∀ᶠ lam in 𝓝 μ₀, F (lam, γ lam) = 0)
    (hCR : IsCrandallRabinowitzAt (fun q : ℝ × E ↦ F (q.1, γ q.1 + q.2)) μ₀ v₀)
    {Z : Submodule ℝ E} (hZ_cl : IsClosed (Z : Set E))
    (hZ_compl : IsCompl (Submodule.span ℝ {v₀}) Z) :
    let Fshift : ℝ × E → Y := fun q ↦ F (q.1, γ q.1 + q.2)
    ∃ α₀ > (0 : ℝ), ∃ W : Set (ℝ × E), IsOpen W ∧ (μ₀, γ μ₀) ∈ W ∧
      ∃ (μCurve : ℝ → ℝ) (zCurve : ℝ → Z),
        AnalyticOnNhd ℝ μCurve (Ioo (-α₀) α₀) ∧
        AnalyticOnNhd ℝ zCurve (Ioo (-α₀) α₀) ∧
        AnalyticOnNhd ℝ (fun α : ℝ ↦ α • (zCurve α : E)) (Ioo (-α₀) α₀) ∧
        μCurve 0 = μ₀ ∧ zCurve 0 = 0 ∧
        (∃ C ≥ (0 : ℝ), ∀ α ∈ Ioo (-α₀) α₀, ‖α • (zCurve α : E)‖ ≤ C * α ^ 2) ∧
        (∀ α ∈ Ioo (-α₀) α₀, α ≠ 0 → α • v₀ + α • (zCurve α : E) ≠ 0) ∧
        (∀ α ∈ Ioo (-α₀) α₀,
          (μCurve α, γ (μCurve α) + α • v₀ + α • (zCurve α : E)) ∈ W ∧
          F (μCurve α, γ (μCurve α) + α • v₀ + α • (zCurve α : E)) = 0) ∧
        IsBifurcationPointAlong F γ μ₀ ∧
        {q ∈ W | F q = 0} = {q ∈ W | q.2 = γ q.1} ∪
          (fun α : ℝ ↦ (μCurve α, γ (μCurve α) + α • v₀ + α • (zCurve α : E))) ''
            Ioo (-α₀) α₀ ∧
        (∀ ℓ₀ : Y →L[ℝ] ℝ,
          LinearMap.ker (ℓ₀ : Y →ₗ[ℝ] ℝ) = (spatialFDeriv (𝕜 := ℝ) Fshift 0 μ₀).range →
          _root_.deriv μCurve 0 =
            -ℓ₀ (fderiv ℝ (fderiv ℝ Fshift) (μ₀, 0) (0, v₀) (0, v₀)) /
              (2 * ℓ₀ ((_root_.deriv (spatialFDeriv (𝕜 := ℝ) Fshift 0) μ₀) v₀))) := by
  intro Fshift
  have hshift_an : AnalyticAt ℝ Fshift (μ₀, 0) :=
    hF_an.comp_of_eq (analyticAt_fst.prod ((hγ_an.comp analyticAt_fst).add analyticAt_snd))
      (by simp)
  obtain ⟨r, hr, hball_an⟩ := hshift_an.exists_ball_analyticOnNhd
  have hU_open : IsOpen (Metric.ball (μ₀, (0 : E)) r) := Metric.isOpen_ball
  have hmemU : (μ₀, (0 : E)) ∈ Metric.ball (μ₀, (0 : E)) r := Metric.mem_ball_self hr
  have hF_cd : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞)) Fshift (Metric.ball (μ₀, (0 : E)) r) :=
    hball_an.contDiffOn (n := ((⊤ : ℕ∞) + 1 : ℕ∞)) Metric.isOpen_ball.uniqueDiffOn
  obtain ⟨ε, hε, W₀, hW₀_open, hmemW₀, -, hμ_an, hz_an, hsz_an, -, ⟨C, hC, hquad⟩,
      -, -, hne, hbr, hset⟩ :=
    exists_analyticOnNhd_crandallRabinowitz_branch hU_open hmemU le_top hF_cd hCR hshift_an
      hZ_cl hZ_compl
  let μ := crandallRabinowitzParam hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl
  let z := crandallRabinowitzCompl hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl
  let x := crandallRabinowitzState hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl
  have hx_fn : ∀ s, x s = s • v₀ + s • (z s : E) :=
    crandallRabinowitzState_def hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl
  let shearInv : ℝ × E → ℝ × E := fun q ↦ (q.1, q.2 - γ q.1)
  have hγ_open : ∃ Uγ : Set ℝ, IsOpen Uγ ∧ μ₀ ∈ Uγ ∧ ContinuousOn γ Uγ ∧
      ∀ lam ∈ Uγ, F (lam, γ lam) = 0 := by
    obtain ⟨U₁, hU₁_sub, hU₁_open, hμ₁⟩ := mem_nhds_iff.mp hγ_sol
    obtain ⟨rγ, hrγ, hballγ⟩ := hγ_an.exists_ball_analyticOnNhd
    refine ⟨U₁ ∩ Metric.ball μ₀ rγ, hU₁_open.inter Metric.isOpen_ball,
      ⟨hμ₁, Metric.mem_ball_self hrγ⟩,
      hballγ.continuousOn.mono inter_subset_right, fun lam hlam ↦ hU₁_sub hlam.1⟩
  obtain ⟨Uγ, hUγ_open, hμUγ, hγ_cont, hγ_sol_on⟩ := hγ_open
  let W : Set (ℝ × E) := {q : ℝ × E | q.1 ∈ Uγ ∧ (q.1, q.2 - γ q.1) ∈ W₀}
  have hW_open : IsOpen W := by
    have h1 : IsOpen ((Prod.fst : ℝ × E → ℝ) ⁻¹' Uγ) := hUγ_open.preimage continuous_fst
    have hcont_inv : ContinuousOn shearInv ((Prod.fst : ℝ × E → ℝ) ⁻¹' Uγ) :=
      (continuousOn_fst (α := ℝ) (β := E)).prodMk
        (continuousOn_snd.sub (hγ_cont.comp continuousOn_fst fun _ h ↦ h))
    exact hcont_inv.isOpen_inter_preimage h1 hW₀_open
  have hmemW : (μ₀, γ μ₀) ∈ W := ⟨hμUγ, by simpa using hmemW₀⟩
  have hμ_pre : μ ⁻¹' Uγ ∈ 𝓝 (0 : ℝ) := by
    have hμ0 : μ 0 = μ₀ :=
      crandallRabinowitzParam_zero hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl
    refine (hμ_an.continuousOn.continuousAt (isOpen_Ioo.mem_nhds
      ⟨neg_neg_of_pos hε, hε⟩)).preimage_mem_nhds ?_
    change Uγ ∈ 𝓝 (μ 0)
    rw [hμ0]
    exact hUγ_open.mem_nhds hμUγ
  obtain ⟨α₀, hα₀, hα₀_ball⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (isOpen_Ioo.mem_nhds ⟨neg_neg_of_pos hε, hε⟩) hμ_pre)
  have hα₀_sub : Ioo (-α₀) α₀ ⊆ Ioo (-ε) ε := fun α hα ↦
    (hα₀_ball (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])).1
  have hα₀_Uγ : ∀ α ∈ Ioo (-α₀) α₀, μ α ∈ Uγ := fun α hα ↦
    (hα₀_ball (by rwa [Real.ball_eq_Ioo, zero_sub, zero_add])).2
  have hbr_W : ∀ α ∈ Ioo (-α₀) α₀,
      (μ α, γ (μ α) + α • v₀ + α • (z α : E)) ∈ W ∧
      F (μ α, γ (μ α) + α • v₀ + α • (z α : E)) = 0 := fun α hα ↦ by
    have hα_ε := hα₀_sub hα
    have hsol := (hbr α hα_ε).2
    have hmem₀ := (hbr α hα_ε).1
    change (μ α, x α) ∈ W₀ at hmem₀
    change Fshift (μ α, x α) = 0 at hsol
    rw [hx_fn α] at hsol hmem₀
    refine ⟨⟨hα₀_Uγ α hα, ?_⟩, ?_⟩
    · simpa [add_assoc] using hmem₀
    · simpa [Fshift, add_assoc] using hsol
  have hbif_shift : IsBifurcationPoint Fshift μ₀ := hCR.isBifurcationPoint
  have hbif_along : IsBifurcationPointAlong F γ μ₀ :=
    (isBifurcationPointAlong_iff_isBifurcationPoint_translate hγ_an.continuousAt).mpr hbif_shift
  let φ₀ := crandallRabinowitzDomDual hCR.ne_zero hZ_cl hZ_compl
  let W_loc : Set (ℝ × E) := W ∩ {q : ℝ × E | φ₀ (q.2 - γ q.1) ∈ Ioo (-α₀) α₀}
  have hW_loc_open : IsOpen W_loc := by
    have hcont_φ : ContinuousOn (fun q : ℝ × E ↦ φ₀ (q.2 - γ q.1)) W :=
      φ₀.continuous.comp_continuousOn
        (continuousOn_snd.sub (hγ_cont.comp continuousOn_fst fun _ hq ↦ hq.1))
    exact hcont_φ.isOpen_inter_preimage hW_open isOpen_Ioo
  have hmemW_loc : (μ₀, γ μ₀) ∈ W_loc :=
    ⟨hmemW, by change φ₀ (γ μ₀ - γ μ₀) ∈ Ioo (-α₀) α₀; rw [sub_self, map_zero]; exact
      ⟨neg_neg_of_pos hα₀, hα₀⟩⟩
  have hsz_an_E : AnalyticOnNhd ℝ (fun α : ℝ ↦ α • (z α : E)) (Ioo (-α₀) α₀) := fun α hα ↦
    (Z.subtypeL.analyticAt _).comp (hsz_an α (hα₀_sub hα))
  refine ⟨α₀, hα₀, W_loc, hW_loc_open, hmemW_loc, μ, z,
    hμ_an.mono hα₀_sub, hz_an.mono hα₀_sub, hsz_an_E,
    crandallRabinowitzParam_zero hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl,
    crandallRabinowitzCompl_zero hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl,
    ⟨C, hC, fun α hα ↦ hquad α (hα₀_sub hα)⟩,
    fun α hα hne0 ↦ ?_, fun α hα ↦ ?_, hbif_along, ?_, fun ℓ₀ hker ↦ ?_⟩
  · have hne' : x α ≠ 0 := hne α (hα₀_sub hα) hne0
    rwa [hx_fn α] at hne'
  · refine ⟨⟨(hbr_W α hα).1, ?_⟩, (hbr_W α hα).2⟩
    change φ₀ (γ (μ α) + α • v₀ + α • (z α : E) - γ (μ α)) ∈ Ioo (-α₀) α₀
    rw [show γ (μ α) + α • v₀ + α • (z α : E) - γ (μ α) = α • v₀ + α • (z α : E) by abel,
      ← hx_fn α]
    have h2 : φ₀ (x α) = α := crandallRabinowitzDomDual_state _ _ _ _ _ _ _ α
    rwa [h2]
  · ext ⟨a, y⟩
    simp only [Set.mem_ofPred_eq, mem_union, mem_image]
    refine ⟨fun ⟨⟨hqW, hφq⟩, hFq⟩ ↦ ?_, ?_⟩
    · have h0 : (a, y - γ a) ∈ {q ∈ W₀ | Fshift q = 0} :=
        ⟨hqW.2, by simpa [Fshift] using hFq⟩
      rw [hset] at h0
      rcases h0 with ⟨_, hsub0⟩ | ⟨α, -, hpair⟩
      · exact Or.inl ⟨⟨hqW, hφq⟩, sub_eq_zero.mp hsub0⟩
      · change (μ α, x α) = (a, y - γ a) at hpair
        have hα_in : α ∈ Ioo (-α₀) α₀ := by
          have h1 : φ₀ (x α) = φ₀ (y - γ a) := congrArg (fun q : ℝ × E ↦ φ₀ q.2) hpair
          have h2 : φ₀ (x α) = α := crandallRabinowitzDomDual_state _ _ _ _ _ _ _ α
          rw [h2] at h1
          exact h1 ▸ hφq
        have ha_eq : μ α = a := congrArg Prod.fst hpair
        have hy_eq : x α = y - γ a := congrArg Prod.snd hpair
        rw [hx_fn α] at hy_eq
        refine Or.inr ⟨α, hα_in, Prod.ext ha_eq ?_⟩
        rw [ha_eq, add_assoc, hy_eq, add_sub_cancel]
    · rintro (⟨hqW, rfl⟩ | ⟨α, hα_in, hpair⟩)
      · exact ⟨hqW, hγ_sol_on a hqW.1.1⟩
      · rw [← hpair]
        refine ⟨⟨(hbr_W α hα_in).1, ?_⟩, (hbr_W α hα_in).2⟩
        change φ₀ (γ (μ α) + α • v₀ + α • (z α : E) - γ (μ α)) ∈ Ioo (-α₀) α₀
        rw [show γ (μ α) + α • v₀ + α • (z α : E) - γ (μ α) = α • v₀ + α • (z α : E) by abel,
          ← hx_fn α]
        have h2 : φ₀ (x α) = α := crandallRabinowitzDomDual_state _ _ _ _ _ _ _ α
        rwa [h2]
  · exact deriv_crandallRabinowitzParam_zero hU_open hmemU le_top hF_cd hCR hZ_cl hZ_compl hker

end BranchAlong

/-! ### 5. Domain-Authentic Real-Analytic Planar Witnesses -/

section RealAnalyticWitnesses

/-- Real-analyticity of `planarTranscriticalMap` at $(0, 0)$. -/
theorem analyticAt_planarTranscriticalMap_zero :
    AnalyticAt ℝ planarTranscriticalMap (0, 0) := by
  rw [funext planarTranscriticalMap_def]
  have hp0 : AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) (0, 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticAt _).comp analyticAt_snd
  have hp1 : AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2) (0, 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).analyticAt _).comp analyticAt_snd
  exact (((analyticAt_fst.mul hp0).sub (hp0.pow 2)).smul analyticAt_const).add
    (hp1.smul analyticAt_const)

/-- **Positive real-analytic transcritical witness**: `planarTranscriticalMap` admits a
real-analytic (`AnalyticOnNhd ℝ`) Crandall–Rabinowitz bifurcating branch at $(0, 0)$ with the
quadratic complementary bound. -/
theorem exists_analyticOnNhd_crandallRabinowitz_planarTranscriticalMap :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ∃ (Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
      (W : Set (ℝ × EuclideanSpace ℝ (Fin 2))) (μ : ℝ → ℝ) (z : ℝ → Z),
      IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCompl (Submodule.span ℝ {e₀}) Z ∧ 0 < ε ∧
      IsOpen W ∧ (0, (0 : EuclideanSpace ℝ (Fin 2))) ∈ W ∧ μ 0 = 0 ∧ z 0 = 0 ∧
      AnalyticOnNhd ℝ μ (Ioo (-ε) ε) ∧ AnalyticOnNhd ℝ z (Ioo (-ε) ε) ∧
      (∃ C ≥ (0 : ℝ), ∀ s ∈ Ioo (-ε) ε, ‖s • (z s : EuclideanSpace ℝ (Fin 2))‖ ≤ C * s ^ 2) ∧
      HasDerivAt (fun s : ℝ ↦ s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) e₀ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε,
        (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) ∈ W ∧
        planarTranscriticalMap (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) = 0) ∧
      {q ∈ W | planarTranscriticalMap q = 0} = {q ∈ W | q.2 = 0} ∪
        (fun s ↦ (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2)))) '' Ioo (-ε) ε := by
  intro e₀
  obtain ⟨Z, hZ_cl, hZ_compl⟩ := exists_isClosed_isCompl_span_singleton
    isCrandallRabinowitzAt_planarTranscriticalMap.ne_zero
  have hk : (1 : ℕ∞) ≤ ⊤ := le_top
  have hF_cd : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞)) planarTranscriticalMap univ :=
    contDiff_planarTranscriticalMap.contDiffOn.of_le le_top
  obtain ⟨ε, hε, W, hW, hmW, -, hμ_an, hz_an, -, -, hquad, hxd, -, hne, hbr, hset⟩ :=
    exists_analyticOnNhd_crandallRabinowitz_branch isOpen_univ (mem_univ (0, 0))
      hk hF_cd isCrandallRabinowitzAt_planarTranscriticalMap
      analyticAt_planarTranscriticalMap_zero hZ_cl hZ_compl
  have hx_eq := funext (crandallRabinowitzState_def isOpen_univ (mem_univ (0, 0)) hk hF_cd
    isCrandallRabinowitzAt_planarTranscriticalMap hZ_cl hZ_compl)
  rw [hx_eq] at hxd hne hbr hset
  exact ⟨Z, ε, W, _, _, hZ_cl, hZ_compl, hε, hW, hmW,
    crandallRabinowitzParam_zero _ _ _ _ _ _ _,
    crandallRabinowitzCompl_zero _ _ _ _ _ _ _,
    hμ_an, hz_an, hquad, hxd, hne, hbr, hset⟩

/-- Real-analyticity of `coupledQuadraticMap` at $(0, 0)$. -/
theorem analyticAt_coupledQuadraticMap_zero :
    AnalyticAt ℝ coupledQuadraticMap (0, 0) := by
  rw [funext coupledQuadraticMap_def]
  have hp0 : AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2) q.2) (0, 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).analyticAt _).comp analyticAt_snd
  have hp1 : AnalyticAt ℝ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2) q.2) (0, 0) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).analyticAt _).comp analyticAt_snd
  exact (((analyticAt_fst.mul hp0).add (hp0.mul hp1)).smul analyticAt_const).add
    ((hp1.sub (hp0.pow 2)).smul analyticAt_const)

/-- **Positive real-analytic coupled-quadratic witness**: `coupledQuadraticMap` admits a
real-analytic (`AnalyticOnNhd ℝ`) Crandall–Rabinowitz bifurcating branch at $(0, 0)$ with the
quadratic complementary remainder bound and local zero-set exhaustiveness. -/
theorem exists_analyticOnNhd_crandallRabinowitz_coupledQuadraticMap :
    let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ∃ (Z : Submodule ℝ (EuclideanSpace ℝ (Fin 2))) (ε : ℝ)
      (W : Set (ℝ × EuclideanSpace ℝ (Fin 2))) (μ : ℝ → ℝ) (z : ℝ → Z),
      IsClosed (Z : Set (EuclideanSpace ℝ (Fin 2))) ∧
      IsCompl (Submodule.span ℝ {e₀}) Z ∧ 0 < ε ∧
      IsOpen W ∧ (0, (0 : EuclideanSpace ℝ (Fin 2))) ∈ W ∧ μ 0 = 0 ∧ z 0 = 0 ∧
      AnalyticOnNhd ℝ μ (Ioo (-ε) ε) ∧ AnalyticOnNhd ℝ z (Ioo (-ε) ε) ∧
      (∃ C ≥ (0 : ℝ), ∀ s ∈ Ioo (-ε) ε, ‖s • (z s : EuclideanSpace ℝ (Fin 2))‖ ≤ C * s ^ 2) ∧
      HasDerivAt (fun s : ℝ ↦ s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) e₀ 0 ∧
      (∀ s ∈ Ioo (-ε) ε, s ≠ 0 → s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2)) ≠ 0) ∧
      (∀ s ∈ Ioo (-ε) ε,
        (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) ∈ W ∧
        coupledQuadraticMap (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2))) = 0) ∧
      {q ∈ W | coupledQuadraticMap q = 0} = {q ∈ W | q.2 = 0} ∪
        (fun s ↦ (μ s, s • e₀ + s • (z s : EuclideanSpace ℝ (Fin 2)))) '' Ioo (-ε) ε := by
  intro e₀
  obtain ⟨Z, hZ_cl, hZ_compl⟩ := exists_isClosed_isCompl_span_singleton
    isCrandallRabinowitzAt_coupledQuadraticMap.ne_zero
  have hk : (1 : ℕ∞) ≤ ⊤ := le_top
  have hF_cd : ContDiffOn ℝ (((⊤ : ℕ∞) + 1 : ℕ∞)) coupledQuadraticMap univ :=
    contDiff_coupledQuadraticMap.contDiffOn.of_le le_top
  obtain ⟨ε, hε, W, hW, hmW, -, hμ_an, hz_an, -, -, hquad, hxd, -, hne, hbr, hset⟩ :=
    exists_analyticOnNhd_crandallRabinowitz_branch isOpen_univ (mem_univ (0, 0))
      hk hF_cd isCrandallRabinowitzAt_coupledQuadraticMap
      analyticAt_coupledQuadraticMap_zero hZ_cl hZ_compl
  have hx_eq := funext (crandallRabinowitzState_def isOpen_univ (mem_univ (0, 0)) hk hF_cd
    isCrandallRabinowitzAt_coupledQuadraticMap hZ_cl hZ_compl)
  rw [hx_eq] at hxd hne hbr hset
  exact ⟨Z, ε, W, _, _, hZ_cl, hZ_compl, hε, hW, hmW,
    crandallRabinowitzParam_zero _ _ _ _ _ _ _,
    crandallRabinowitzCompl_zero _ _ _ _ _ _ _,
    hμ_an, hz_an, hquad, hxd, hne, hbr, hset⟩

end RealAnalyticWitnesses

end Bifurcation
end
