module

public import PaperLib.Analysis.StokesOseenExterior.BogovskiiKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Normed.Lp.SmoothApprox
import TauCeti.MeasureTheory.Function.Lp.Duality

/-!
# Open-Set $L^p$ Duality and Formal Transpose of the Raw Bogovskii Operator

This module proves an open-set $L^p$ duality norming lemma against smooth compactly supported
test functions $C_c^\infty(U; H)$ on any finite-dimensional real inner product space, constructs
the smooth formal $L^2$-transpose `bogovskiiRawAdj` of `bogovskiiRaw`, verifies its exact pairing
identity, and establishes its uniform $W^{1,q'}$ bound by duality from the singular $L^q$
estimates in `BogovskiiKernel`.

## Main declarations

* `PaperLib.Analysis.StokesOseenExterior.eLpNorm_restrict_open_le_of_forall_contDiff`: open-set
  $L^p$ duality norming lemma against $C_c^\infty(U; H)$ on any finite-dimensional Euclidean space.
* `TauCeti.PDE.eLpNorm_restrict_open_le_of_forall_contDiff_tsupport_subset`: $\mathbb{R}^3$
  compatibility specialization of the open-set $L^p$ duality norming lemma.
* `TauCeti.PDE.bogovskiiRawAdj`: smooth formal transpose $\mathcal{B}_\eta^*$ of `bogovskiiRaw`.
* `TauCeti.PDE.bogovskiiRawAdj_apply`: pointwise evaluation of `bogovskiiRawAdj`.
* `TauCeti.PDE.contDiff_bogovskiiRawAdj`: smoothness of $\mathcal{B}_\eta^* \Psi$.
* `TauCeti.PDE.integral_bogovskiiRaw_eq_adjoint`: exact pairing
  $\int \sum_j (\mathcal{B}_\eta h)_j \Psi_j = \int h\,\mathcal{B}_\eta^* \Psi$.
* `TauCeti.PDE.exists_eLpNorm_bogovskiiRawAdj_W1_le`: uniform $W^{1,q'}(B(0, R_0))$ estimate for
  $\mathcal{B}_\eta^* \Psi$ obtained by duality.
-/

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal NNReal Real InnerProductSpace

namespace PaperLib.Analysis.StokesOseenExterior

/-! ### Open-Set $L^p$ Duality Norming Against $C_c^\infty(U; H)$ -/

/-- Auxiliary version of `eLpNorm_restrict_open_le_of_forall_contDiff` taking
`[p.HolderConjugate p']` as an instance parameter. -/
private lemma eLpNorm_restrict_open_le_aux
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Set E} (hU : IsOpen U) {p p' : ℝ≥0∞} [hpp' : p.HolderConjugate p']
    (hp' : p' ≠ ⊤)
    {F : E → H} (hF : MemLp F p (volume.restrict U)) {C : ℝ≥0∞}
    (hC : ∀ g : E → H, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ‖∫ x in U, ⟪F x, g x⟫_ℂ‖ₑ ≤ C * eLpNorm g p' (volume.restrict U)) :
    eLpNorm F p (volume.restrict U) ≤ C := by
  by_cases hCtop : C = ⊤
  · subst hCtop; exact le_top
  refine hF.aestronglyMeasurable.eLpNorm_le_of_forall_enorm_integral_inner_le (𝕜 := ℂ) (q' := p')
    fun g s hs_fin hg_supp hg_inf ↦ ?_
  have hp'1 : 1 ≤ p' := by
    have hsum : p⁻¹ + p'⁻¹ = 1 := ENNReal.holderConjugate_iff.mp hpp'
    have hinv : p'⁻¹ ≤ (1 : ℝ≥0∞)⁻¹ := by
      rw [inv_one, ← hsum]
      exact le_add_of_nonneg_left zero_le
    exact ENNReal.inv_le_inv.mp hinv
  have hp'0 : p' ≠ 0 := (lt_of_lt_of_le zero_lt_one hp'1).ne'
  have hp'_pos : 0 < p'.toReal := ENNReal.toReal_pos hp'0 hp'
  -- Measurable finite-measure envelope of `s` inside `U`.
  let s' : Set E := toMeasurable (volume.restrict U) s
  have hs'_m : MeasurableSet s' := measurableSet_toMeasurable _ _
  have hs_sub : s ⊆ s' := subset_toMeasurable _ _
  have hs'_fin : volume (s' ∩ U) ≠ ⊤ := by
    rw [← Measure.restrict_apply hs'_m, measure_toMeasurable]
    exact hs_fin
  -- Extend `g` by zero outside `U` and verify `gU ∈ L^{p'}(volume)`.
  let gU : E → H := U.indicator g
  have hgU_meas : AEStronglyMeasurable gU volume :=
    (aestronglyMeasurable_indicator_iff hU.measurableSet).mpr hg_inf.aestronglyMeasurable
  have hgU_mem : MemLp gU p' volume := by
    have hM_ne : eLpNormEssSup g (volume.restrict U) ≠ ⊤ := by
      simpa [eLpNorm_exponent_top hg_inf.aestronglyMeasurable] using hg_inf.eLpNorm_lt_top.ne
    let M : ℝ := (eLpNormEssSup g (volume.restrict U)).toReal
    have hgU_bd : ∀ᵐ x ∂volume, ‖gU x‖ ≤ M := by
      have hae := ae_le_eLpNormEssSup (f := g) (μ := volume.restrict U)
      rw [ae_restrict_iff' hU.measurableSet] at hae
      filter_upwards [hae] with x hx
      by_cases hxU : x ∈ U
      · dsimp only [gU]; rw [indicator_of_mem hxU]
        have hle := hx hxU
        rw [← ofReal_norm] at hle
        exact (ENNReal.ofReal_le_iff_le_toReal hM_ne).mp hle
      · dsimp only [gU]; rw [indicator_of_notMem hxU, norm_zero]
        exact ENNReal.toReal_nonneg
    have hgU_top : MemLp gU ⊤ volume := memLp_top_of_bound hgU_meas M hgU_bd
    refine hgU_top.mono_exponent_of_measure_support_ne_top ?_ hs'_fin le_top
    intro x hx
    by_cases hxU : x ∈ U
    · dsimp only [gU]; rw [indicator_of_mem hxU]
      have hxs : x ∉ s := fun hmem ↦ hx ⟨hs_sub hmem, hxU⟩
      exact hg_supp x hxs
    · dsimp only [gU]; rw [indicator_of_notMem hxU]
  have hg_p' : MemLp g p' (volume.restrict U) :=
    (memLp_indicator_iff_restrict hU.measurableSet.nullMeasurableSet).mp hgU_mem
  -- Exhaust `U` by closed subsets `K n ⊆ U` and approximate `1_{K n} gU` by `φ n`.
  let K : ℕ → Set E := fun n ↦
    closedBall (0 : E) ((n : ℝ) + 1) ∩ (thickening (1 / ((n : ℝ) + 1)) Uᶜ)ᶜ
  have hK_closed : ∀ n : ℕ, IsClosed (K n) := fun n ↦
    isClosed_closedBall.inter isOpen_thickening.isClosed_compl
  have hK_sub : ∀ n : ℕ, K n ⊆ U := fun n x hx ↦ by
    by_contra hxU
    exact hx.2 (self_subset_thickening (by positivity : (0 : ℝ) < 1 / ((n : ℝ) + 1)) Uᶜ hxU)
  have hK_nhds : ∀ n : ℕ, U ∈ 𝓝ˢ (K n) := fun n ↦ hU.mem_nhdsSet.mpr (hK_sub n)
  have hK_ev : ∀ x ∈ U, ∀ᶠ n : ℕ in atTop, x ∈ K n := by
    intro x hxU
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    have hev1 : ∀ᶠ n : ℕ in atTop, ‖x‖ ≤ (n : ℝ) + 1 := by
      obtain ⟨N, hN⟩ := exists_nat_ge ‖x‖
      refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
      have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      linarith
    have hev2 : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < r :=
      tendsto_one_div_add_atTop_nhds_zero_nat.eventually (Iio_mem_nhds hr_pos)
    filter_upwards [hev1, hev2] with n hn1 hn2
    refine ⟨mem_closedBall_zero_iff.mpr hn1, fun hmem ↦ ?_⟩
    obtain ⟨y, hyUc, hdist⟩ := Metric.mem_thickening_iff.mp hmem
    have hyB : y ∈ ball x r := by rw [mem_ball, dist_comm]; exact hdist.trans hn2
    exact hyUc (hball hyB)
  let gn : ℕ → E → H := fun n ↦ (K n).indicator gU
  have hgn_mem : ∀ n : ℕ, MemLp (gn n) p' volume := fun n ↦
    hgU_mem.indicator (hK_closed n).measurableSet.nullMeasurableSet
  have happrox : ∀ n : ℕ, ∃ φ : E → H,
      HasCompactSupport φ ∧ ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ U ∧
      eLpNorm (gn n - φ) p' volume ≤ ENNReal.ofReal (1 / ((n : ℝ) + 1)) := fun n ↦
    (hgn_mem n).exist_contDiff_tsupport_subset_eLpNorm_sub_le hp' hp'1 (hK_closed n) (hK_nhds n)
      (ae_of_all _ fun y hy ↦ indicator_of_notMem hy _) (by positivity)
  choose φ hφ_cs hφ_cd hφ_sub hφ_est using happrox
  -- `eLpNorm (gU - gn n) p' volume → 0` by dominated convergence on `gU' = hgU_meas.mk gU`.
  have hlim_gn : Tendsto (fun n : ℕ ↦ eLpNorm (gU - gn n) p' volume) atTop (𝓝 0) := by
    let gU' : E → H := hgU_meas.mk gU
    have hgU'_sm : StronglyMeasurable gU' := hgU_meas.stronglyMeasurable_mk
    have hgU'_ae : gU =ᵐ[volume] gU' := hgU_meas.ae_eq_mk
    let r : ℝ := p'.toReal
    have hr_pos : 0 < r := hp'_pos
    have hfin_gU' : ∫⁻ x : E, ‖gU' x‖ₑ ^ r ≠ ⊤ := by
      have hlt := hgU_mem.eLpNorm_lt_top
      rw [eLpNorm_congr_ae hgU'_ae,
        eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp' hgU'_sm.aestronglyMeasurable] at hlt
      by_contra htop
      rw [htop, ENNReal.top_rpow_of_pos (by positivity : (0 : ℝ) < 1 / r)] at hlt
      exact lt_irrefl ⊤ hlt
    have hlint_lim : Tendsto (fun n : ℕ ↦ ∫⁻ x : E,
        ‖gU' x - (K n).indicator gU' x‖ₑ ^ r) atTop (𝓝 0) := by
      rw [show (0 : ℝ≥0∞) = ∫⁻ _ : E, (0 : ℝ≥0∞) by simp]
      refine tendsto_lintegral_of_dominated_convergence (fun x ↦ ‖gU' x‖ₑ ^ r) ?_ ?_
        hfin_gU' ?_
      · intro n
        exact ((hgU'_sm.sub
          (hgU'_sm.indicator (hK_closed n).measurableSet)).eNorm).pow_const r
      · intro n
        refine ae_of_all _ fun x ↦ ?_
        by_cases hx : x ∈ K n
        · simp [indicator_of_mem hx, ENNReal.zero_rpow_of_pos hr_pos]
        · simp [indicator_of_notMem hx]
      · filter_upwards [hgU'_ae] with x hxeq
        by_cases hxU : x ∈ U
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [hK_ev x hxU] with n hn
          simp [indicator_of_mem hn, ENNReal.zero_rpow_of_pos hr_pos]
        · have hx0 : gU' x = 0 := by rw [← hxeq]; exact indicator_of_notMem hxU _
          exact tendsto_const_nhds.congr fun n ↦ by
            by_cases hn : x ∈ K n
            · simp [indicator_of_mem hn, ENNReal.zero_rpow_of_pos hr_pos]
            · simp [indicator_of_notMem hn, hx0, ENNReal.zero_rpow_of_pos hr_pos]
    have hpow_lim : Tendsto (fun n : ℕ ↦ (∫⁻ x : E,
        ‖gU' x - (K n).indicator gU' x‖ₑ ^ r) ^ (1 / r)) atTop (𝓝 0) := by
      have hcont := (ENNReal.continuous_rpow_const (y := 1 / r)).tendsto (0 : ℝ≥0∞)
      rw [ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / r)] at hcont
      exact hcont.comp hlint_lim
    refine hpow_lim.congr fun n ↦ ?_
    have hae_sub : gU - gn n =ᵐ[volume] gU' - (K n).indicator gU' := by
      filter_upwards [hgU'_ae] with x hxeq
      by_cases hx : x ∈ K n
      · simp [gn, indicator_of_mem hx, hxeq]
      · simp [gn, indicator_of_notMem hx, hxeq]
    rw [eLpNorm_congr_ae hae_sub, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp'0 hp'
      (hgU'_sm.sub (hgU'_sm.indicator (hK_closed n).measurableSet)).aestronglyMeasurable]
    rfl
  -- Hence `eLpNorm (gU - φ n) p' volume → 0`.
  have hlim_φ : Tendsto (fun n : ℕ ↦ eLpNorm (gU - φ n) p' volume) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦
        eLpNorm (gU - gn n) p' volume + ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
        have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 / ((n : ℝ) + 1))) atTop
            (𝓝 (ENNReal.ofReal 0)) :=
          (ENNReal.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
        rwa [ENNReal.ofReal_zero] at h0
      simpa only [add_zero] using hlim_gn.add h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_lim
      (fun _ ↦ by positivity) (fun n ↦ ?_)
    have hsplit : gU - φ n = (gU - gn n) + (gn n - φ n) := by
      ext x; simp only [Pi.add_apply, Pi.sub_apply]; abel
    rw [hsplit]
    exact (eLpNorm_add_le hp'1).trans (add_le_add le_rfl (hφ_est n))
  -- For each `n`, pair `F` with `φ n` and control the remainder by Hölder.
  have hpair_n : ∀ n : ℕ, ‖∫ x in U, ⟪F x, g x⟫_ℂ‖ₑ ≤
      C * eLpNorm g p' (volume.restrict U) +
        (C + eLpNorm F p (volume.restrict U)) * eLpNorm (gU - φ n) p' volume := by
    intro n
    have hdiff_norm : eLpNorm (g - φ n) p' (volume.restrict U) =
        eLpNorm (gU - φ n) p' volume := by
      rw [← eLpNorm_indicator_eq_eLpNorm_restrict hU.measurableSet.nullMeasurableSet]
      congr 1; ext x
      by_cases hxU : x ∈ U
      · simp [gU, indicator_of_mem hxU]
      · have h0 : φ n x = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦ hxU (hφ_sub n hmem)
        simp [gU, indicator_of_notMem hxU, h0]
    have hφ_mem : MemLp (φ n) p' (volume.restrict U) :=
      ((hφ_cd n).continuous.memLp_of_hasCompactSupport (hφ_cs n)).restrict U
    have hint_inner : ∀ v : E → H, MemLp v p' (volume.restrict U) →
        Integrable (fun x ↦ ⟪F x, v x⟫_ℂ) (volume.restrict U) := by
      intro v hv
      rw [← memLp_one_iff_integrable, memLp_iff_eLpNorm_of_ne_zero one_ne_zero]
      have hle : eLpNorm (fun x ↦ ⟪F x, v x⟫_ℂ) 1 (volume.restrict U) ≤
          eLpNorm F p (volume.restrict U) * eLpNorm v p' (volume.restrict U) := by
        simpa using eLpNorm_le_eLpNorm_mul_eLpNorm_of_norm_of_pos (fun a b : H ↦ ⟪a, b⟫_ℂ) 1
          continuous_inner (ae_of_all _ fun x ↦ by simpa using norm_inner_le_norm (F x) (v x))
          zero_lt_one
      exact hle.trans_lt (ENNReal.mul_lt_top hF.eLpNorm_lt_top hv.eLpNorm_lt_top)
    have hsplit_int : ∫ x in U, ⟪F x, g x⟫_ℂ =
        (∫ x in U, ⟪F x, φ n x⟫_ℂ) + ∫ x in U, ⟪F x, g x - φ n x⟫_ℂ := by
      rw [← integral_add (hint_inner (φ n) hφ_mem)
        (hint_inner (fun x ↦ g x - φ n x) (hg_p'.sub hφ_mem))]
      congr 1; ext x; rw [← inner_add_right, add_sub_cancel]
    have hφ_tri : eLpNorm (φ n) p' (volume.restrict U) ≤
        eLpNorm g p' (volume.restrict U) + eLpNorm (gU - φ n) p' volume := by
      have heq : φ n = g + (-(g - φ n)) := by
        ext x; simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply]; abel
      conv_lhs => rw [heq]
      rw [← hdiff_norm]
      calc eLpNorm (g + (-(g - φ n))) p' (volume.restrict U)
          ≤ eLpNorm g p' (volume.restrict U) + eLpNorm (-(g - φ n)) p' (volume.restrict U) :=
            eLpNorm_add_le hp'1
        _ = eLpNorm g p' (volume.restrict U) + eLpNorm (g - φ n) p' (volume.restrict U) := by
            rw [eLpNorm_neg]
    calc ‖∫ x in U, ⟪F x, g x⟫_ℂ‖ₑ
        = ‖(∫ x in U, ⟪F x, φ n x⟫_ℂ) + ∫ x in U, ⟪F x, g x - φ n x⟫_ℂ‖ₑ := by
            rw [hsplit_int]
      _ ≤ ‖∫ x in U, ⟪F x, φ n x⟫_ℂ‖ₑ + ‖∫ x in U, ⟪F x, g x - φ n x⟫_ℂ‖ₑ :=
            eNorm_add_le _ _
      _ ≤ C * eLpNorm (φ n) p' (volume.restrict U) +
            eLpNorm F p (volume.restrict U) * eLpNorm (g - φ n) p' (volume.restrict U) := by
          gcongr
          · exact hC (φ n) (hφ_cd n) (hφ_cs n) (hφ_sub n)
          · exact TauCeti.enorm_integral_inner_le
      _ ≤ C * (eLpNorm g p' (volume.restrict U) + eLpNorm (gU - φ n) p' volume) +
            eLpNorm F p (volume.restrict U) * eLpNorm (gU - φ n) p' volume := by
          rw [hdiff_norm]; gcongr
      _ = C * eLpNorm g p' (volume.restrict U) +
            (C + eLpNorm F p (volume.restrict U)) * eLpNorm (gU - φ n) p' volume := by ring
  have hRHS_lim : Tendsto (fun n : ℕ ↦
      C * eLpNorm g p' (volume.restrict U) +
        (C + eLpNorm F p (volume.restrict U)) * eLpNorm (gU - φ n) p' volume)
      atTop (𝓝 (C * eLpNorm g p' (volume.restrict U))) := by
    have hcoeff_ne : C + eLpNorm F p (volume.restrict U) ≠ ⊤ :=
      ENNReal.add_ne_top.mpr ⟨hCtop, hF.eLpNorm_lt_top.ne⟩
    have hmul : Tendsto (fun n : ℕ ↦
        (C + eLpNorm F p (volume.restrict U)) * eLpNorm (gU - φ n) p' volume) atTop (𝓝 0) := by
      simpa only [mul_zero] using ENNReal.Tendsto.const_mul hlim_φ (Or.inr hcoeff_ne)
    simpa only [add_zero] using tendsto_const_nhds.add hmul
  exact ge_of_tendsto hRHS_lim (Eventually.of_forall hpair_n)

/-- **Open-set $L^p$ duality norming lemma**: if $E$ is a finite-dimensional real inner product
space equipped with an additive Haar measure, $U \subseteq E$ is open, $1 < p < \infty$ with
Hölder conjugate $p'$, and $F \in L^p(U; H)$ satisfies
$\|\int_U \langle F(x), g(x) \rangle\,dx\| \le C\,\|g\|_{L^{p'}(U)}$ for every
$g \in C_c^\infty(U; H)$, then $\|F\|_{L^p(U)} \le C$. -/
public theorem eLpNorm_restrict_open_le_of_forall_contDiff
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasureSpace E] [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Set E} (hU : IsOpen U) {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤)
    {F : E → H} (hF : MemLp F p (volume.restrict U)) {C : ℝ≥0∞}
    (hC : ∀ g : E → H, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ‖∫ x in U, ⟪F x, g x⟫_ℂ‖ₑ ≤ C * eLpNorm g p' (volume.restrict U)) :
    eLpNorm F p (volume.restrict U) ≤ C :=
  (fun _ ↦ @eLpNorm_restrict_open_le_aux E _ _ _ _ _ _ H _ _ U hU p p' hpp' hp' F hF C hC) hp

end PaperLib.Analysis.StokesOseenExterior

namespace TauCeti.PDE

/-- **Open-set $L^p$ duality norming lemma on $\mathbb{R}^3$**: specialization of
`PaperLib.Analysis.StokesOseenExterior.eLpNorm_restrict_open_le_of_forall_contDiff` to
`Euclid3` retained for compatibility. -/
public theorem eLpNorm_restrict_open_le_of_forall_contDiff_tsupport_subset
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {U : Set Euclid3} (hU : IsOpen U) {p p' : ℝ≥0∞} (hpp' : p.HolderConjugate p')
    (hp : p ≠ ⊤) (hp' : p' ≠ ⊤) (hp'1 : 1 ≤ p')
    {F : Euclid3 → H} (hF : MemLp F p (volume.restrict U)) {C : ℝ≥0∞}
    (hC : ∀ g : Euclid3 → H, ContDiff ℝ ∞ g → HasCompactSupport g → tsupport g ⊆ U →
      ‖∫ x in U, ⟪F x, g x⟫_ℂ‖ₑ ≤ C * eLpNorm g p' (volume.restrict U)) :
    eLpNorm F p (volume.restrict U) ≤ C :=
  (fun _ ↦ PaperLib.Analysis.StokesOseenExterior.eLpNorm_restrict_open_le_of_forall_contDiff
    hU hpp' hp hp' hF hC) hp'1

/-! ### Compact-Domain Measure Helpers -/

/-- Constant $1$ is integrable with respect to `volume.comap Subtype.val` on any closed ball. -/
private lemma integrable_one_comap_closedBall_adj (R : ℝ) :
    Integrable (fun _ : closedBall (0 : Euclid3) R ↦ (1 : ℝ)) (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_closedBall).mp
    (integrableOn_const (isCompact_closedBall (0 : Euclid3) R).measure_lt_top.ne)

/-- Constant $1$ is integrable with respect to `volume.comap Subtype.val` on $[0, 1]$. -/
private lemma integrable_one_comap_Icc_adj :
    Integrable (fun _ : Icc (0 : ℝ) 1 ↦ (1 : ℝ)) (volume.comap Subtype.val) :=
  (integrableOn_iff_comap_subtypeVal measurableSet_Icc).mp
    (integrableOn_const isCompact_Icc.measure_lt_top.ne)

/-! ### Smooth Formal Transpose and $W^{1,q'}$ Bound -/

/-- Smooth formal $L^2$-transpose of `bogovskiiRaw`:
$$(\mathcal{B}_\eta^* \Psi)(y) = -\sum_{j=0}^2 \int_0^1 (1 + s)^2 \int_{\mathbb{R}^3}
  \bigl(\Psi_j(y - w) + \Psi_j(y - s w)\bigr)\,\eta(y - (1 + s) w)\,w_j\,dw\,ds.$$ -/
@[expose] public def bogovskiiRawAdj (η : Euclid3 → ℝ) (Ψ : Euclid3 → Vec3C) (y : Euclid3) : ℂ :=
  -∑ j : Fin 3, ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
    ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
      (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)

/-- Pointwise evaluation of `bogovskiiRawAdj`. -/
public lemma bogovskiiRawAdj_apply (η : Euclid3 → ℝ) (Ψ : Euclid3 → Vec3C) (y : Euclid3) :
    bogovskiiRawAdj η Ψ y =
      -∑ j : Fin 3, ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
        ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
          (η (y - (1 + s) • w) : ℂ) * (w j : ℂ) := rfl

/-- When `tsupport η ⊆ ball 0 R₀`, `y ∈ ball 0 R_y`, and `0 ≤ s`, the inner `w`-integral of
`bogovskiiRawAdj` reduces to the compact ball `closedBall 0 (R_y + R₀)`. -/
private lemma bogovskiiRawAdj_inner_eq_setIntegral_closedBall {η : Euclid3 → ℝ}
    {R₀ R_y : ℝ} (hηR : tsupport η ⊆ ball 0 R₀) (Ψ : Euclid3 → Vec3C) (j : Fin 3)
    {y : Euclid3} (hy : y ∈ ball 0 R_y) {s : ℝ} (hs : 0 ≤ s) :
    (∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
        (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)) =
      ∫ w in closedBall (0 : Euclid3) (R_y + R₀), (Ψ (y - w) j + Ψ (y - s • w) j) *
        (η (y - (1 + s) • w) : ℂ) * (w j : ℂ) := by
  rw [← integral_indicator measurableSet_closedBall]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  by_cases hw : w ∈ closedBall (0 : Euclid3) (R_y + R₀)
  · rw [indicator_of_mem hw]
  · rw [indicator_of_notMem hw]
    have hgt : R_y + R₀ < ‖w‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hw)
    have hη0 : η (y - (1 + s) • w) = 0 := by
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have h1 : ‖y - (1 + s) • w‖ < R₀ := mem_ball_zero_iff.mp (hηR hmem)
      have h2 : ‖y‖ < R_y := mem_ball_zero_iff.mp hy
      have h3 : ‖(1 + s) • w‖ = (1 + s) * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith)]
      have htri : ‖(1 + s) • w‖ ≤ ‖y‖ + ‖y - (1 + s) • w‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le y (y - (1 + s) • w)
      nlinarith [norm_nonneg w]
    simp [hη0]

/-- Smoothness of `bogovskiiRawAdj η Ψ` for smooth compactly supported `η` and smooth `Ψ`. -/
public theorem contDiff_bogovskiiRawAdj {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    (hηs : HasCompactSupport η) {Ψ : Euclid3 → Vec3C} (hΨ : ContDiff ℝ ∞ Ψ) :
    ContDiff ℝ ∞ (bogovskiiRawAdj η Ψ) := by
  obtain ⟨R₀, hR₀, hηR⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ tsupport η ⊆ ball 0 R₀ := by
    obtain ⟨R, hR⟩ := hηs.isCompact.isBounded.subset_ball (0 : Euclid3)
    exact ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR.trans (ball_subset_ball (le_max_left _ _))⟩
  rw [contDiff_iff_contDiffAt]
  intro y₀
  let R_y : ℝ := ‖y₀‖ + 1
  let U_y : Set Euclid3 := ball (0 : Euclid3) R_y
  have hy₀U : y₀ ∈ U_y := mem_ball_zero_iff.mpr (by simp [R_y])
  let K_w : Set Euclid3 := closedBall (0 : Euclid3) (R_y + R₀)
  have hK_w_cpt : CompactSpace K_w := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have hμ_w := integrable_one_comap_closedBall_adj (R_y + R₀)
  let K_s : Set ℝ := Icc (0 : ℝ) 1
  have hK_s_cpt : CompactSpace K_s := isCompact_iff_compactSpace.mp isCompact_Icc
  have hμ_s := integrable_one_comap_Icc_adj
  have hcoord : ∀ j : Fin 3, ContDiffAt ℝ ∞ (fun y : Euclid3 ↦
      ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
        ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
          (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)) y₀ := by
    intro j
    let F_w : (Euclid3 × ℝ) × Euclid3 → ℂ := fun p ↦
      (Ψ (p.1.1 - p.2) j + Ψ (p.1.1 - p.1.2 • p.2) j) *
        (η (p.1.1 - (1 + p.1.2) • p.2) : ℂ) * (p.2 j : ℂ)
    have hF_w : ContDiff ℝ ∞ F_w := by
      have hprojC : ContDiff ℝ ∞ (fun v : Vec3C ↦ v j) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℂ) j).contDiff
      have hprojR : ContDiff ℝ ∞ (fun w : Euclid3 ↦ w j) :=
        (PiLp.proj (p := 2) (𝕜 := ℝ) (fun _ : Fin 3 ↦ ℝ) j).contDiff
      have h1 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ Ψ (p.1.1 - p.2) j) :=
        hprojC.comp (hΨ.comp ((contDiff_fst.comp contDiff_fst).sub contDiff_snd))
      have h2 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦
          Ψ (p.1.1 - p.1.2 • p.2) j) :=
        hprojC.comp (hΨ.comp ((contDiff_fst.comp contDiff_fst).sub
          ((contDiff_snd.comp contDiff_fst).smul contDiff_snd)))
      have h3 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦
          (η (p.1.1 - (1 + p.1.2) • p.2) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hη.comp ((contDiff_fst.comp contDiff_fst).sub
          ((contDiff_const.add (contDiff_snd.comp contDiff_fst)).smul contDiff_snd)))
      have h4 : ContDiff ℝ ∞ (fun p : (Euclid3 × ℝ) × Euclid3 ↦ (p.2 j : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (hprojR.comp contDiff_snd)
      exact ((h1.add h2).mul h3).mul h4
    let G_inner : Euclid3 × ℝ → ℂ := fun p ↦
      ∫ w : K_w, (1 : ℝ) • F_w (p, (w : Euclid3)) ∂(volume.comap Subtype.val)
    have hG_inner : ContDiff ℝ ∞ G_inner := by
      rw [← contDiffOn_univ]
      exact TauCeti.contDiffOn_integral_smul_of_contDiffOn hμ_w continuous_subtypeVal isOpen_univ
        hF_w.contDiffOn (fun _ _ _ ↦ mem_univ _)
    let F_s : Euclid3 × ℝ → ℂ := fun p ↦ ((1 + p.2) ^ 2 : ℂ) * G_inner p
    have hF_s : ContDiff ℝ ∞ F_s :=
      ((contDiff_const.add (Complex.ofRealCLM.contDiff.comp contDiff_snd)).pow 2).mul hG_inner
    have houter : ContDiff ℝ ∞ (fun y : Euclid3 ↦
        ∫ s : K_s, (1 : ℝ) • F_s (y, (s : ℝ)) ∂(volume.comap Subtype.val)) := by
      rw [← contDiffOn_univ]
      exact TauCeti.contDiffOn_integral_smul_of_contDiffOn hμ_s continuous_subtypeVal isOpen_univ
        hF_s.contDiffOn (fun _ _ _ ↦ mem_univ _)
    refine houter.contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hy₀U] with y hy
    simp only [K_s, one_smul]
    rw [integral_subtype_comap (f := fun s : ℝ ↦ F_s (y, s)) measurableSet_Icc]
    refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
    simp only [F_s, G_inner, K_w, one_smul]
    rw [integral_subtype_comap (f := fun w : Euclid3 ↦ F_w ((y, s), w)) measurableSet_closedBall,
      bogovskiiRawAdj_inner_eq_setIntegral_closedBall hηR Ψ j hy hs.1]
  have hsum : ContDiffAt ℝ ∞ (fun y : Euclid3 ↦
      -∑ j : Fin 3, ∫ s in Icc (0 : ℝ) 1, ((1 + s) ^ 2 : ℂ) *
        ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
          (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)) y₀ :=
    (ContDiffAt.sum fun j _ ↦ hcoord j).neg
  simpa only [funext (bogovskiiRawAdj_apply η Ψ)] using hsum

/-- Exact $L^2$-pairing identity between `bogovskiiRaw` and `bogovskiiRawAdj`:
$$\int_{\mathbb{R}^3} \sum_{j=0}^2 (\mathcal{B}_\eta h)_j(x)\,\Psi_j(x)\,dx
  = \int_{\mathbb{R}^3} h(y)\,(\mathcal{B}_\eta^* \Psi)(y)\,dy.$$ -/
public theorem integral_bogovskiiRaw_eq_adjoint {η : Euclid3 → ℝ} (hη : Continuous η)
    (hηs : HasCompactSupport η) {h : Euclid3 → ℂ} (hh : Continuous h)
    (hhs : HasCompactSupport h) {Ψ : Euclid3 → Vec3C} (hΨ : Continuous Ψ) :
    ∫ x : Euclid3, ∑ j : Fin 3, bogovskiiRaw η h x j * Ψ x j =
      ∫ y : Euclid3, h y * bogovskiiRawAdj η Ψ y := by
  obtain ⟨R₀, hR₀, hηR, hhR⟩ : ∃ R₀ : ℝ, 0 < R₀ ∧ tsupport η ⊆ ball 0 R₀ ∧
      tsupport h ⊆ ball 0 R₀ := by
    obtain ⟨R₁, hR₁⟩ := hηs.isCompact.isBounded.subset_ball (0 : Euclid3)
    obtain ⟨R₂, hR₂⟩ := hhs.isCompact.isBounded.subset_ball (0 : Euclid3)
    refine ⟨max (max R₁ R₂) 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      hR₁.trans (ball_subset_ball ((le_max_left _ _).trans (le_max_left _ _))),
      hR₂.trans (ball_subset_ball ((le_max_right _ _).trans (le_max_left _ _)))⟩
  let Bx : Set Euclid3 := closedBall (0 : Euclid3) (3 * R₀)
  let By : Set Euclid3 := closedBall (0 : Euclid3) R₀
  let Bw : Set Euclid3 := closedBall (0 : Euclid3) (2 * R₀)
  let Is : Set ℝ := Icc (0 : ℝ) 1
  have hΨj : ∀ j : Fin 3, Continuous (fun x : Euclid3 ↦ Ψ x j) := fun j ↦
    (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp hΨ
  -- Support helper for the forward integrand.
  have hsupp_x : ∀ {x w : Euclid3} {s : ℝ}, s ∈ Is →
      (h (x + w) * (η (x - s • w) : ℂ) ≠ 0 ∨
        h (x + s • w) * (η (x - w) : ℂ) ≠ 0) →
      x ∈ Bx ∧ w ∈ Bw := by
    intro x w s hs hne
    have htri : ∀ {a b : Euclid3}, a ∈ ball (0 : Euclid3) R₀ →
        b ∈ ball (0 : Euclid3) R₀ → ‖a - b‖ < 2 * R₀ := fun {a b} ha hb ↦ by
      have h1 : ‖a‖ < R₀ := mem_ball_zero_iff.mp ha
      have h2 : ‖b‖ < R₀ := mem_ball_zero_iff.mp hb
      calc ‖a - b‖ ≤ ‖a‖ + ‖b‖ := norm_sub_le a b
        _ < 2 * R₀ := by linarith
    rcases hne with h1 | h2
    · have hh1 : x + w ∈ ball 0 R₀ := hhR (subset_tsupport h fun h0 ↦ h1 (by simp [h0]))
      have hη1 : x - s • w ∈ ball 0 R₀ :=
        hηR (subset_tsupport η fun h0 ↦ h1 (by simp [h0]))
      have hd := htri hh1 hη1
      have heq : (x + w) - (x - s • w) = (1 + s) • w := by rw [add_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at hd
      have hw : ‖w‖ ≤ 2 * R₀ := by nlinarith [hs.1, norm_nonneg w]
      have hx : ‖x‖ ≤ 3 * R₀ := by
        have hxw : ‖x + w‖ < R₀ := mem_ball_zero_iff.mp hh1
        calc ‖x‖ = ‖(x + w) - w‖ := by congr 1; abel
          _ ≤ ‖x + w‖ + ‖w‖ := norm_sub_le _ _
          _ ≤ 3 * R₀ := by linarith
      exact ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hw⟩
    · have hh2 : x + s • w ∈ ball 0 R₀ :=
        hhR (subset_tsupport h fun h0 ↦ h2 (by simp [h0]))
      have hη2 : x - w ∈ ball 0 R₀ := hηR (subset_tsupport η fun h0 ↦ h2 (by simp [h0]))
      have hd := htri hh2 hη2
      have heq : (x + s • w) - (x - w) = (1 + s) • w := by rw [add_smul, one_smul]; abel
      rw [heq, norm_smul, Real.norm_of_nonneg (by linarith [hs.1])] at hd
      have hw : ‖w‖ ≤ 2 * R₀ := by nlinarith [hs.1, norm_nonneg w]
      have hx : ‖x‖ ≤ 3 * R₀ := by
        have hxw : ‖x - w‖ < R₀ := mem_ball_zero_iff.mp hη2
        calc ‖x‖ = ‖(x - w) + w‖ := by congr 1; abel
          _ ≤ ‖x - w‖ + ‖w‖ := norm_add_le _ _
          _ ≤ 3 * R₀ := by linarith
      exact ⟨mem_closedBall_zero_iff.mpr hx, mem_closedBall_zero_iff.mpr hw⟩
  -- Support helper for the adjoint integrand.
  have hsupp_y : ∀ {y w : Euclid3} {s : ℝ}, s ∈ Is →
      h y * (η (y - (1 + s) • w) : ℂ) ≠ 0 → y ∈ By ∧ w ∈ Bw := by
    intro y w s hs hne
    have hy : y ∈ ball 0 R₀ := hhR (subset_tsupport h fun h0 ↦ hne (by simp [h0]))
    have hη1 : y - (1 + s) • w ∈ ball 0 R₀ :=
      hηR (subset_tsupport η fun h0 ↦ hne (by simp [h0]))
    have h1 : ‖y‖ < R₀ := mem_ball_zero_iff.mp hy
    have h2 : ‖y - (1 + s) • w‖ < R₀ := mem_ball_zero_iff.mp hη1
    have h3 : (1 + s) * ‖w‖ < 2 * R₀ := by
      have hnorm : ‖(1 + s) • w‖ = (1 + s) * ‖w‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.1])]
      have htri : ‖(1 + s) • w‖ ≤ ‖y‖ + ‖y - (1 + s) • w‖ := by
        simpa only [sub_sub_cancel] using norm_sub_le y (y - (1 + s) • w)
      linarith
    exact ⟨mem_closedBall_zero_iff.mpr h1.le,
      mem_closedBall_zero_iff.mpr (by nlinarith [hs.1, norm_nonneg w])⟩
  -- Term-by-term identity for each coordinate `j : Fin 3`.
  have hterm : ∀ j : Fin 3,
      Integrable (fun x : Euclid3 ↦ bogovskiiRawCoord η h j x * Ψ x j) volume ∧
      Integrable (fun y : Euclid3 ↦ h y *
        ∫ s in Is, ((1 + s) ^ 2 : ℂ) *
          ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
            (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)) volume ∧
      (∫ x : Euclid3, bogovskiiRawCoord η h j x * Ψ x j) =
        -∫ y : Euclid3, h y *
          ∫ s in Is, ((1 + s) ^ 2 : ℂ) *
            ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
              (η (y - (1 + s) • w) : ℂ) * (w j : ℂ) := by
    intro j
    let F_L : Euclid3 × (ℝ × Euclid3) → ℂ := fun p ↦
      ((1 + p.2.1) ^ 2 : ℂ) *
        ((h (p.1 + p.2.2) * (η (p.1 - p.2.1 • p.2.2) : ℂ) +
          h (p.1 + p.2.1 • p.2.2) * (η (p.1 - p.2.2) : ℂ)) * (p.2.2 j : ℂ)) * Ψ p.1 j
    let F_R : Euclid3 × (ℝ × Euclid3) → ℂ := fun p ↦
      h p.1 * (((1 + p.2.1) ^ 2 : ℂ) *
        ((Ψ (p.1 - p.2.2) j + Ψ (p.1 - p.2.1 • p.2.2) j) *
          (η (p.1 - (1 + p.2.1) • p.2.2) : ℂ) * (p.2.2 j : ℂ)))
    have hF_L_cont : Continuous F_L := by
      have c1 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦ ((1 + p.2.1) ^ 2 : ℂ)) :=
        (continuous_const.add (Complex.continuous_ofReal.comp
          (continuous_fst.comp continuous_snd))).pow 2
      have c2 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦
          h (p.1 + p.2.2) * (η (p.1 - p.2.1 • p.2.2) : ℂ)) :=
        (hh.comp (continuous_fst.add (continuous_snd.comp continuous_snd))).mul
          (Complex.continuous_ofReal.comp (hη.comp (continuous_fst.sub
            ((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd)))))
      have c3 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦
          h (p.1 + p.2.1 • p.2.2) * (η (p.1 - p.2.2) : ℂ)) :=
        (hh.comp (continuous_fst.add ((continuous_fst.comp continuous_snd).smul
          (continuous_snd.comp continuous_snd)))).mul
          (Complex.continuous_ofReal.comp (hη.comp
            (continuous_fst.sub (continuous_snd.comp continuous_snd))))
      have c4 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦ (p.2.2 j : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
            (continuous_snd.comp continuous_snd))
      exact ((c1.mul ((c2.add c3).mul c4)).mul ((hΨj j).comp continuous_fst))
    have hF_R_cont : Continuous F_R := by
      have c1 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦ h p.1) := hh.comp continuous_fst
      have c2 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦ ((1 + p.2.1) ^ 2 : ℂ)) :=
        (continuous_const.add (Complex.continuous_ofReal.comp
          (continuous_fst.comp continuous_snd))).pow 2
      have c3 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦
          Ψ (p.1 - p.2.2) j + Ψ (p.1 - p.2.1 • p.2.2) j) :=
        ((hΨj j).comp (continuous_fst.sub (continuous_snd.comp continuous_snd))).add
          ((hΨj j).comp (continuous_fst.sub
            ((continuous_fst.comp continuous_snd).smul (continuous_snd.comp continuous_snd))))
      have c4 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦
          (η (p.1 - (1 + p.2.1) • p.2.2) : ℂ)) :=
        Complex.continuous_ofReal.comp (hη.comp (continuous_fst.sub
          ((continuous_const.add (continuous_fst.comp continuous_snd)).smul
            (continuous_snd.comp continuous_snd))))
      have c5 : Continuous (fun p : Euclid3 × (ℝ × Euclid3) ↦ (p.2.2 j : ℂ)) :=
        Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) j).comp
            (continuous_snd.comp continuous_snd))
      exact c1.mul (c2.mul ((c3.mul c4).mul c5))
    let μsw : Measure (ℝ × Euclid3) := (volume.restrict Is).prod (volume.restrict Bw)
    have hF_L_int : Integrable F_L ((volume.restrict Bx).prod μsw) := by
      have hcomp : IsCompact (Bx ×ˢ (Is ×ˢ Bw)) :=
        (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
      have h := hF_L_cont.continuousOn.integrableOn_compact
        (μ := volume.prod (volume.prod volume)) hcomp
      rwa [IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict] at h
    have hF_R_int : Integrable F_R ((volume.restrict By).prod μsw) := by
      have hcomp : IsCompact (By ×ˢ (Is ×ˢ Bw)) :=
        (isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_closedBall _ _))
      have h := hF_R_cont.continuousOn.integrableOn_compact
        (μ := volume.prod (volume.prod volume)) hcomp
      rwa [IntegrableOn, ← Measure.prod_restrict, ← Measure.prod_restrict] at h
    -- Relate the iterated integrals to `bogovskiiRawCoord` and `bogovskiiRawAdj`.
    have hL_eq : ∀ x : Euclid3, bogovskiiRawCoord η h j x * Ψ x j =
        -(Bx.indicator (fun x ↦ ∫ sw, F_L (x, sw) ∂μsw) x) := by
      intro x
      by_cases hx : x ∈ Bx
      · rw [indicator_of_mem hx, bogovskiiRawCoord_apply, neg_mul]; congr 1
        have hF_Lx : Integrable (fun sw : ℝ × Euclid3 ↦ F_L (x, sw)) μsw := by
          rw [show μsw = (volume.prod volume).restrict (Is ×ˢ Bw) from
            Measure.prod_restrict Is Bw]
          exact (hF_L_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
            |>.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
        rw [← integral_mul_const, integral_prod _ hF_Lx]
        refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
        dsimp only [F_L]
        rw [integral_mul_const, integral_const_mul]; congr 2
        rw [← integral_indicator measurableSet_closedBall]
        refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
        by_cases hw : w ∈ Bw
        · rw [indicator_of_mem hw]
        · rw [indicator_of_notMem hw]
          by_contra hne
          have hor : h (x + w) * (η (x - s • w) : ℂ) ≠ 0 ∨
              h (x + s • w) * (η (x - w) : ℂ) ≠ 0 := by
            by_contra hboth; push Not at hboth; exact hne (by simp [hboth.1, hboth.2])
          exact hw (hsupp_x hs hor).2
      · rw [indicator_of_notMem hx, neg_zero, bogovskiiRawCoord_apply, neg_mul, neg_eq_zero,
          mul_eq_zero]
        left
        refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
        have h0 : ∀ w : Euclid3, (h (x + w) * (η (x - s • w) : ℂ) +
            h (x + s • w) * (η (x - w) : ℂ)) * (w j : ℂ) = 0 := by
          intro w; by_contra hne
          have hor : h (x + w) * (η (x - s • w) : ℂ) ≠ 0 ∨
              h (x + s • w) * (η (x - w) : ℂ) ≠ 0 := by
            by_contra hboth; push Not at hboth; exact hne (by simp [hboth.1, hboth.2])
          exact hx (hsupp_x hs hor).1
        simp [h0]
    have hR_eq : ∀ y : Euclid3, h y *
        (∫ s in Is, ((1 + s) ^ 2 : ℂ) *
          ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
            (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)) =
        By.indicator (fun y ↦ ∫ sw, F_R (y, sw) ∂μsw) y := by
      intro y
      by_cases hy : y ∈ By
      · rw [indicator_of_mem hy]
        by_cases hhy0 : h y = 0
        · simp [F_R, hhy0]
        · have hF_Ry : Integrable (fun sw : ℝ × Euclid3 ↦ F_R (y, sw)) μsw := by
            rw [show μsw = (volume.prod volume).restrict (Is ×ˢ Bw) from
              Measure.prod_restrict Is Bw]
            exact (hF_R_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
              |>.integrableOn_compact (isCompact_Icc.prod (isCompact_closedBall _ _))
          rw [← integral_const_mul, integral_prod _ hF_Ry]
          refine setIntegral_congr_fun measurableSet_Icc fun s hs ↦ ?_
          dsimp only [F_R]
          rw [integral_const_mul, integral_const_mul]; congr 2
          rw [← integral_indicator measurableSet_closedBall]
          refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
          by_cases hw : w ∈ Bw
          · rw [indicator_of_mem hw]
          · rw [indicator_of_notMem hw]
            by_contra hne
            have hη_ne : (η (y - (1 + s) • w) : ℂ) ≠ 0 := fun h0 ↦ hne (by simp [h0])
            exact hw (hsupp_y hs (mul_ne_zero hhy0 hη_ne)).2
      · rw [indicator_of_notMem hy]
        have hh0 : h y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hy (ball_subset_closedBall (hhR hmem))
        simp [hh0]
    have hL_ind : Integrable (Bx.indicator fun x ↦ ∫ sw, F_L (x, sw) ∂μsw) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr hF_L_int.integral_prod_left
    have hR_ind : Integrable (By.indicator fun y ↦ ∫ sw, F_R (y, sw) ∂μsw) volume :=
      (integrable_indicator_iff measurableSet_closedBall).mpr hF_R_int.integral_prod_left
    refine ⟨by convert hL_ind.neg using 1; exact funext hL_eq,
      by simpa only [funext hR_eq] using hR_ind, ?_⟩
    rw [show (fun x : Euclid3 ↦ bogovskiiRawCoord η h j x * Ψ x j) =
        fun x ↦ -(Bx.indicator (fun x ↦ ∫ sw, F_L (x, sw) ∂μsw) x) from funext hL_eq,
      show (fun y : Euclid3 ↦ h y * ∫ s in Is, ((1 + s) ^ 2 : ℂ) *
        ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
          (η (y - (1 + s) • w) : ℂ) * (w j : ℂ)) =
        By.indicator (fun y ↦ ∫ sw, F_R (y, sw) ∂μsw) from funext hR_eq,
      integral_neg, integral_indicator measurableSet_closedBall,
      integral_indicator measurableSet_closedBall,
      ← integral_prod _ hF_L_int, integral_prod_symm _ hF_L_int,
      ← integral_prod _ hF_R_int, integral_prod_symm _ hF_R_int]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [(Measure.quasiMeasurePreserving_fst
      (μ := volume.restrict Is) (ν := volume.restrict Bw)).ae
      (ae_restrict_mem (s := Is) measurableSet_Icc)] with sw hs
    rcases sw with ⟨s, w⟩
    -- Extend both inner integrals from `Bx` / `By` to all of `ℝ³`.
    have hL_ext : ∫ x in Bx, F_L (x, (s, w)) = ∫ x : Euclid3, F_L (x, (s, w)) := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      by_cases hx : x ∈ Bx
      · rw [indicator_of_mem hx]
      · rw [indicator_of_notMem hx]
        by_contra hne
        have hor : h (x + w) * (η (x - s • w) : ℂ) ≠ 0 ∨
            h (x + s • w) * (η (x - w) : ℂ) ≠ 0 := by
          by_contra hboth; push Not at hboth; exact hne (by simp [F_L, hboth.1, hboth.2])
        exact hx (hsupp_x hs hor).1
    have hR_ext : ∫ y in By, F_R (y, (s, w)) = ∫ y : Euclid3, F_R (y, (s, w)) := by
      rw [← integral_indicator measurableSet_closedBall]
      refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
      by_cases hy : y ∈ By
      · rw [indicator_of_mem hy]
      · rw [indicator_of_notMem hy]
        have hh0 : h y = 0 := image_eq_zero_of_notMem_tsupport fun hmem ↦
          hy (ball_subset_closedBall (hhR hmem))
        simp [F_R, hh0]
    rw [hL_ext, hR_ext]
    let G1 : Euclid3 → ℂ := fun x ↦ ((1 + s) ^ 2 : ℂ) *
      (h (x + w) * (η (x - s • w) : ℂ) * (w j : ℂ)) * Ψ x j
    let G2 : Euclid3 → ℂ := fun x ↦ ((1 + s) ^ 2 : ℂ) *
      (h (x + s • w) * (η (x - w) : ℂ) * (w j : ℂ)) * Ψ x j
    have hG1_int : Integrable G1 volume := by
      have hc : Continuous G1 :=
        (continuous_const.mul
          (((hh.comp (continuous_id.add continuous_const)).mul
            (Complex.continuous_ofReal.comp
              (hη.comp (continuous_id.sub continuous_const)))).mul continuous_const)).mul (hΨj j)
      have hcs : HasCompactSupport G1 :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * R₀))
          fun x hx ↦ by
            have hne : h (x + w) * (η (x - s • w) : ℂ) ≠ 0 := fun h0 ↦ hx (by simp [G1, h0])
            exact (hsupp_x hs (Or.inl hne)).1
      exact hc.integrable_of_hasCompactSupport hcs
    have hG2_int : Integrable G2 volume := by
      have hc : Continuous G2 :=
        (continuous_const.mul
          (((hh.comp (continuous_id.add continuous_const)).mul
            (Complex.continuous_ofReal.comp
              (hη.comp (continuous_id.sub continuous_const)))).mul continuous_const)).mul (hΨj j)
      have hcs : HasCompactSupport G2 :=
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (3 * R₀))
          fun x hx ↦ by
            have hne : h (x + s • w) * (η (x - w) : ℂ) ≠ 0 := fun h0 ↦ hx (by simp [G2, h0])
            exact (hsupp_x hs (Or.inr hne)).1
      exact hc.integrable_of_hasCompactSupport hcs
    have hFL_split : (fun x : Euclid3 ↦ F_L (x, (s, w))) = fun x ↦ G1 x + G2 x := by
      ext x; simp only [F_L, G1, G2]; ring
    rw [hFL_split, integral_add hG1_int hG2_int, ← integral_sub_right_eq_self G1 w,
      ← integral_sub_right_eq_self G2 (s • w),
      ← integral_add (hG1_int.comp_sub_right w) (hG2_int.comp_sub_right (s • w))]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hsub1 : (y - w) - s • w = y - (1 + s) • w := by rw [add_smul, one_smul]; abel
    have hsub2 : (y - s • w) - w = y - (1 + s) • w := by rw [add_smul, one_smul]; abel
    simp only [G1, G2, F_R, sub_add_cancel, hsub1, hsub2]; ring
  simp only [bogovskiiRaw_apply]
  rw [integral_finsetSum _ (fun j _ ↦ (hterm j).1)]
  have hsum_eq : ∑ j : Fin 3, ∫ x : Euclid3, bogovskiiRawCoord η h j x * Ψ x j =
      -∑ j : Fin 3, ∫ y : Euclid3, h y * ∫ s in Is, ((1 + s) ^ 2 : ℂ) *
        ∫ w : Euclid3, (Ψ (y - w) j + Ψ (y - s • w) j) *
          (η (y - (1 + s) • w) : ℂ) * (w j : ℂ) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ (hterm j).2.2
  rw [hsum_eq, ← integral_finsetSum _ (fun j _ ↦ (hterm j).2.1), ← integral_neg]
  refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
  dsimp only
  rw [bogovskiiRawAdj_apply, mul_neg, Finset.mul_sum]

/-- Auxiliary `W^{1,q'}` duality estimate for `bogovskiiRawAdj`, taking `[p.HolderConjugate p']`
as an instance parameter. -/
private lemma exists_eLpNorm_bogovskiiRawAdj_W1_le_aux {η : Euclid3 → ℝ}
    (hη : ContDiff ℝ ∞ η) {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀)
    {q : ℝ} (hq : 1 < q) {p p' : ℝ≥0∞} [hpp' : p.HolderConjugate p']
    (hp_eq : p = ENNReal.ofReal (q / (q - 1))) (hp'_eq : p' = ENNReal.ofReal q) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      HasCompactSupport Ψ → tsupport Ψ ⊆ ball 0 R₀ →
      eLpNorm (bogovskiiRawAdj η Ψ) p (volume.restrict (ball 0 R₀)) ≤
        ENNReal.ofReal C * eLpNorm Ψ p (volume.restrict (ball 0 R₀)) ∧
      ∀ k : Fin 3,
        eLpNorm (partialDerivComplex k (bogovskiiRawAdj η Ψ)) p
            (volume.restrict (ball 0 R₀)) ≤
          ENNReal.ofReal C * eLpNorm Ψ p (volume.restrict (ball 0 R₀)) := by
  have hηs : HasCompactSupport η := HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall 0 R₀) ((subset_tsupport η).trans (hηR.trans ball_subset_closedBall))
  obtain ⟨C₀, hC₀⟩ := exists_eLpNorm_bogovskiiRawCoord_le hη.continuous hR₀ hηR hq.le
  obtain ⟨C₁, hC₁⟩ := exists_eLpNorm_bogovskiiRawCoord_partialDeriv_le hη hR₀ hηR hq
  let C : ℝ := 3 * (max (C₀ : ℝ) (C₁ : ℝ) + 1)
  have hC_pos : 0 < C := by positivity
  have hC0_le : (C₀ : ℝ≥0∞) ≤ ENNReal.ofReal (max (C₀ : ℝ) (C₁ : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_left (C₀ : ℝ) (C₁ : ℝ)])
  have hC1_le : (C₁ : ℝ≥0∞) ≤ ENNReal.ofReal (max (C₀ : ℝ) (C₁ : ℝ) + 1) := by
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (by linarith [le_max_right (C₀ : ℝ) (C₁ : ℝ)])
  have hp_ne : p ≠ ⊤ := by rw [hp_eq]; exact ENNReal.ofReal_ne_top
  have hp'_ne : p' ≠ ⊤ := by rw [hp'_eq]; exact ENNReal.ofReal_ne_top
  have hmem_ball : ∀ F : Euclid3 → ℂ, Continuous F →
      MemLp F p (volume.restrict (ball 0 R₀)) := by
    intro F hF
    obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : Euclid3) R₀).exists_bound_of_continuousOn
      hF.continuousOn
    have hbd := eLpNorm_le_of_ae_bound (p := p) (μ := volume.restrict (ball 0 R₀))
      hF.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_ball
        fun x hx ↦ hM x (ball_subset_closedBall hx))
    rw [memLp_iff_eLpNorm_of_ne_zero (ENNReal.HolderConjugate.ne_zero p p')]
    refine hbd.trans_lt (ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top)
    rw [Measure.restrict_apply_univ]
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) measure_ball_lt_top.ne
  refine ⟨C, hC_pos, fun Ψ hΨ hΨs hΨR ↦ ?_⟩
  have hadj_cd : ContDiff ℝ ∞ (bogovskiiRawAdj η Ψ) := contDiff_bogovskiiRawAdj hη hηs hΨ
  -- Common pairing helper for both `u = h` and `u = ∂_k h`.
  have hpair_raw : ∀ (u : Euclid3 → ℂ) (K B_u : ℝ≥0∞), ContDiff ℝ ∞ u →
      HasCompactSupport u →
      (∀ j : Fin 3, eLpNorm (bogovskiiRawCoord η u j) p' volume ≤ K * B_u) →
      ‖∫ y : Euclid3, u y * bogovskiiRawAdj η Ψ y‖ₑ ≤
        (3 * K * eLpNorm Ψ p (volume.restrict (ball 0 R₀))) * B_u := by
    intro u K B_u hu hus hK
    rw [← integral_bogovskiiRaw_eq_adjoint hη.continuous hηs hu.continuous hus hΨ.continuous]
    have hint_j : ∀ j : Fin 3,
        Integrable (fun x : Euclid3 ↦ bogovskiiRaw η u x j * Ψ x j) volume := fun j ↦
      ((contDiff_bogovskiiRawCoord hη hηs hu hus j).continuous.mul
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp hΨ.continuous))
        |>.integrable_of_hasCompactSupport
          ((hΨs.comp_left (show (0 : Vec3C) j = 0 by rfl)).mul_left)
    rw [integral_finsetSum _ (fun j _ ↦ hint_j j)]
    calc ‖∑ j : Fin 3, ∫ x : Euclid3, bogovskiiRaw η u x j * Ψ x j‖ₑ
        ≤ ∑ j : Fin 3, ‖∫ x : Euclid3, bogovskiiRaw η u x j * Ψ x j‖ₑ :=
          eNorm_sum_le _ _
      _ ≤ ∑ j : Fin 3, K * B_u * eLpNorm Ψ p (volume.restrict (ball 0 R₀)) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hrest : ∫ x : Euclid3, bogovskiiRaw η u x j * Ψ x j =
              ∫ x in ball (0 : Euclid3) R₀, bogovskiiRawCoord η u j x * Ψ x j := by
            rw [← integral_indicator measurableSet_ball]
            refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
            by_cases hx : x ∈ ball (0 : Euclid3) R₀
            · rw [indicator_of_mem hx]; dsimp only; rw [bogovskiiRaw_apply]
            · rw [indicator_of_notMem hx]
              have hΨ0 : Ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hΨR hm)
              simp [hΨ0]
          rw [hrest]
          have h1 : ‖∫ x in ball (0 : Euclid3) R₀,
              bogovskiiRawCoord η u j x * Ψ x j‖ₑ ≤
              eLpNorm (bogovskiiRawCoord η u j) p' (volume.restrict (ball 0 R₀)) *
                eLpNorm (fun x ↦ Ψ x j) p (volume.restrict (ball 0 R₀)) :=
            TauCeti.enorm_integral_mul_le
          have h2 : eLpNorm (bogovskiiRawCoord η u j) p' (volume.restrict (ball 0 R₀)) ≤
              K * B_u :=
            (eLpNorm_mono_measure _ Measure.restrict_le_self).trans (hK j)
          have h3 : eLpNorm (fun x ↦ Ψ x j) p (volume.restrict (ball 0 R₀)) ≤
              eLpNorm Ψ p (volume.restrict (ball 0 R₀)) :=
            eLpNorm_mono_eNorm
              (((PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℂ) j).comp
                hΨ.continuous).aestronglyMeasurable) fun x ↦ by
              rw [← ofReal_norm, ← ofReal_norm]
              exact ENNReal.ofReal_le_ofReal (PiLp.norm_apply_le (Ψ x) j)
          exact h1.trans (mul_le_mul' h2 h3)
      _ = (3 * K * eLpNorm Ψ p (volume.restrict (ball 0 R₀))) * B_u := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          norm_cast; ring
  have hC_eq : ENNReal.ofReal C = 3 * ENNReal.ofReal (max (C₀ : ℝ) (C₁ : ℝ) + 1) := by
    simp only [C]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
  -- Shared setup for `h = conj ∘ g` with `g ∈ C_c^\infty(B(0, R₀))`.
  have hconj_setup : ∀ (F g : Euclid3 → ℂ), ContDiff ℝ ∞ g → HasCompactSupport g →
      tsupport g ⊆ ball 0 R₀ →
      let h : Euclid3 → ℂ := fun y ↦ (starRingEnd ℂ) (g y)
      ContDiff ℝ ∞ h ∧ HasCompactSupport h ∧ tsupport h ⊆ ball 0 R₀ ∧
        eLpNorm h p' volume = eLpNorm g p' (volume.restrict (ball 0 R₀)) ∧
        ‖∫ y in ball (0 : Euclid3) R₀, ⟪F y, g y⟫_ℂ‖ₑ =
          ‖∫ y : Euclid3, F y * h y‖ₑ := by
    intro F g hg_cd hg_cs hgR
    dsimp only
    let h : Euclid3 → ℂ := fun y ↦ (starRingEnd ℂ) (g y)
    have hh_cd : ContDiff ℝ ∞ h := Complex.conjCLE.contDiff.comp hg_cd
    have hh_cs : HasCompactSupport h := hg_cs.comp_left (map_zero _)
    have hhR : tsupport h ⊆ ball 0 R₀ := by
      have hsupp : Function.support h = Function.support g := by
        ext y; simp [h, Function.mem_support]
      simpa [tsupport, hsupp] using hgR
    have hnorm : eLpNorm h p' volume = eLpNorm g p' (volume.restrict (ball 0 R₀)) := by
      have h1 : eLpNorm h p' volume = eLpNorm h p' (volume.restrict (ball 0 R₀)) := by
        rw [← eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_ball.nullMeasurableSet]
        congr 1; ext x
        by_cases hx : x ∈ ball (0 : Euclid3) R₀
        · rw [indicator_of_mem hx]
        · rw [indicator_of_notMem hx]
          exact image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hhR hm)
      rw [h1]
      exact eLpNorm_congr_eNorm_ae hh_cd.continuous.aestronglyMeasurable
        hg_cd.continuous.aestronglyMeasurable
        (ae_of_all _ fun y ↦ RCLike.eNorm_conj (K := ℂ) (g y))
    refine ⟨hh_cd, hh_cs, hhR, hnorm, ?_⟩
    rw [← RCLike.eNorm_conj (K := ℂ), ← integral_conj]
    congr 1
    rw [← integral_indicator measurableSet_ball]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    by_cases hy : y ∈ ball (0 : Euclid3) R₀
    · rw [indicator_of_mem hy, RCLike.inner_apply, map_mul, RingHomCompTriple.comp_apply,
        RingHom.id_apply, mul_comm]
    · rw [indicator_of_notMem hy]
      have hg0 : g y = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦ hy (hgR hm)
      simp [hg0]
  constructor
  · refine PaperLib.Analysis.StokesOseenExterior.eLpNorm_restrict_open_le_of_forall_contDiff
      isOpen_ball hpp' hp_ne hp'_ne (hmem_ball _ hadj_cd.continuous)
      fun g hg_cd hg_cs hgR ↦ ?_
    obtain ⟨hh_cd, hh_cs, hhR, hnorm, heq⟩ :=
      hconj_setup (bogovskiiRawAdj η Ψ) g hg_cd hg_cs hgR
    have hcomm : (fun y ↦ bogovskiiRawAdj η Ψ y * (starRingEnd ℂ) (g y)) =
        fun y ↦ (starRingEnd ℂ) (g y) * bogovskiiRawAdj η Ψ y := funext fun _ ↦ mul_comm _ _
    rw [heq, hcomm, hC_eq, ← hnorm]
    exact hpair_raw _ _ _ hh_cd hh_cs fun j ↦ by
      rw [hp'_eq]; exact (hC₀ j _ hh_cd.continuous hhR).trans (by gcongr)
  · intro k
    refine PaperLib.Analysis.StokesOseenExterior.eLpNorm_restrict_open_le_of_forall_contDiff
      isOpen_ball hpp' hp_ne hp'_ne (hmem_ball _ (continuous_partialDerivComplex hadj_cd k))
      fun g hg_cd hg_cs hgR ↦ ?_
    obtain ⟨hh_cd, hh_cs, hhR, hnorm, heq⟩ :=
      hconj_setup (partialDerivComplex k (bogovskiiRawAdj η Ψ)) g hg_cd hg_cs hgR
    have hcomm : (fun y ↦ bogovskiiRawAdj η Ψ y *
          partialDerivComplex k (fun z ↦ (starRingEnd ℂ) (g z)) y) =
        fun y ↦ partialDerivComplex k (fun z ↦ (starRingEnd ℂ) (g z)) y *
          bogovskiiRawAdj η Ψ y := funext fun _ ↦ mul_comm _ _
    rw [heq, integral_partialDerivComplex_mul_eq_neg hadj_cd hh_cd hh_cs k, eNorm_neg,
      hcomm, hC_eq, ← hnorm]
    exact hpair_raw _ _ _ (contDiff_partialDerivComplex k hh_cd)
      (hasCompactSupport_partialDerivComplex hh_cs k) fun j ↦ by
        rw [hp'_eq]; exact (hC₁ j k _ hh_cd hhR).trans (by gcongr)

/-- **Uniform $W^{1,q'}(B(0, R_0))$ estimate for the formal transpose `bogovskiiRawAdj`**:
for every $q > 1$ and $\eta \in C_c^\infty(B(0, R_0); \mathbb{R})$, there exists $C > 0$ such
that for every $\Psi \in C_c^\infty(B(0, R_0); \mathbb{C}^3)$,
$$\|\mathcal{B}_\eta^* \Psi\|_{L^{q'}(B(0, R_0))} \le C\,\|\Psi\|_{L^{q'}(B(0, R_0))},
  \qquad \|\partial_k (\mathcal{B}_\eta^* \Psi)\|_{L^{q'}(B(0, R_0))} \le
  C\,\|\Psi\|_{L^{q'}(B(0, R_0))}$$
where $q' = q / (q - 1)$. -/
public theorem exists_eLpNorm_bogovskiiRawAdj_W1_le {η : Euclid3 → ℝ} (hη : ContDiff ℝ ∞ η)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hηR : tsupport η ⊆ ball 0 R₀) {q : ℝ} (hq : 1 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ Ψ : Euclid3 → Vec3C, ContDiff ℝ ∞ Ψ →
      HasCompactSupport Ψ → tsupport Ψ ⊆ ball 0 R₀ →
      eLpNorm (bogovskiiRawAdj η Ψ) (ENNReal.ofReal (q / (q - 1)))
          (volume.restrict (ball 0 R₀)) ≤
        ENNReal.ofReal C *
          eLpNorm Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (ball 0 R₀)) ∧
      ∀ k : Fin 3,
        eLpNorm (partialDerivComplex k (bogovskiiRawAdj η Ψ)) (ENNReal.ofReal (q / (q - 1)))
            (volume.restrict (ball 0 R₀)) ≤
          ENNReal.ofReal C *
            eLpNorm Ψ (ENNReal.ofReal (q / (q - 1))) (volume.restrict (ball 0 R₀)) := by
  have hq0 : 0 < q := zero_lt_one.trans hq
  have hqsub : 0 < q - 1 := sub_pos.mpr hq
  have hp_conj : (ENNReal.ofReal (q / (q - 1))).HolderConjugate (ENNReal.ofReal q) := by
    rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (div_pos hq0 hqsub),
      ← ENNReal.ofReal_inv_of_pos hq0, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hsum : (q / (q - 1))⁻¹ + q⁻¹ = 1 := by field_simp [hq0.ne', hqsub.ne']; ring
    rw [hsum, ENNReal.ofReal_one]
  exact @exists_eLpNorm_bogovskiiRawAdj_W1_le_aux η hη R₀ hR₀ hηR q hq
    (ENNReal.ofReal (q / (q - 1))) (ENNReal.ofReal q) hp_conj rfl rfl

end TauCeti.PDE
