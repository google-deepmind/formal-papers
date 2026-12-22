module

public import PaperLib.Analysis.Fourier.PontryaginTopology
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_2.PlancherelMeasure
public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_6P2.PlancherelLCA
public import PaperLib.MeasureTheory.Group.AutomorphismModulus
public import PaperLib.Topology.Algebra.Group.CompactDiscreteDuality
public import PaperLib.Topology.Algebra.Group.PontryaginDuality

import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_1.DualMap
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.MeasureTheory.Function.AEEqOfIntegral.Continuous
import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv

/-!
# Uniqueness, $L^1 \cap L^2$ Extension, Functoriality, and Biduality for Plancherel Duality

Building on the general Hausdorff LCA Plancherel theorem (`PontryaginDual.dualMeasure`,
`PontryaginDual.plancherelEquiv`) and uniqueness of the Plancherel measure
(`PontryaginDual.plancherelMeasure_unique`), this module develops the canonical Plancherel dual
measure API without second-countability or $\sigma$-finiteness assumptions:

1. Uniqueness of `dualMeasure μ` (`dualMeasure_eq_plancherelMeasure`, `dualMeasure_unique`,
   `dualMeasure_eq_of_isometry_cc`), full $L^1 \cap L^2$ extension of `plancherelEquiv`, and the
   converse $L^1$ Plancherel theorem (`memLp_of_integrable_of_memLp_l1FourierTransform`,
   `lintegral_enorm_sq_l1FourierTransform_eq`).
2. Measure rescaling (`dualMeasure_smul`), functorial transport along topological group isomorphisms
   (`dualMeasure_map_continuousMulEquiv`), and the unconditional dual automorphism Haar modulus
   formula $\Delta_{\widehat{G}}(\widehat{\alpha}) = \Delta_G(\alpha)^{-1}$
   (`mulEquivHaarChar_congr`).
3. Pontryagin–Plancherel biduality `dualMeasure (dualMeasure μ) = μ.map (evalEquiv G)`
   (`dualMeasure_dualMeasure`).
4. Explicit evaluation of `dualMeasure` on Euclidean spaces $\mathbb{R}^n$
   (`dualMeasure_multiplicative_pi_real`).

## Main declarations

* `PontryaginDual.dualMeasure_eq_plancherelMeasure`, `PontryaginDual.dualMeasure_unique`,
  `PontryaginDual.dualMeasure_eq_of_isometry_cc`.
* `PontryaginDual.coeFn_plancherelEquiv_toLp_of_integrable`,
  `PontryaginDual.memLp_l1FourierTransform_of_integrable`,
  `PontryaginDual.integral_norm_sq_l1FourierTransform_of_integrable`,
  `PontryaginDual.integral_inner_l1FourierTransform_of_integrable`,
  `PontryaginDual.memLp_of_integrable_of_memLp_l1FourierTransform`,
  `PontryaginDual.lintegral_enorm_sq_l1FourierTransform_eq`.
* `PontryaginDual.dualMeasure_smul`,
  `PontryaginDual.dualMeasure_map_continuousMulEquiv`, `PontryaginDual.mulEquivHaarChar_congr`.
* `PontryaginDual.dualMeasure_dualMeasure`.
* `PontryaginDual.isHaarMeasure_map_ofAdd`,
  `PontryaginDual.dualMeasure_multiplicative_pi_real`.

## Formalization notes

None.

## References

* Fatemeh Esmaeelzadeh, *The square integrable representations on generalized Weyl-Heisenberg
  groups*, arXiv:2102.08719 (2021) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open CompactlySupportedContinuousMap Filter Function MeasureTheory MeasureTheory.Measure
open Set Topology
open scoped CompactlySupported ComplexConjugate ENNReal InnerProductSpace NNReal Pointwise

namespace PontryaginDual

/-! ### 1. Uniqueness, $L^1 \cap L^2$ Extension, and Converse Plancherel -/

section UniquenessAndL1Extension

variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]

private theorem norm_sq_toLp_eq_integral {α : Type*} [MeasurableSpace α] {ρ : Measure α}
    {u : α → ℂ} (hu : MemLp u 2 ρ) :
    ‖hu.toLp u‖ ^ 2 = ∫ x, ‖u x‖ ^ 2 ∂ρ := by
  have h1 : (‖hu.toLp u‖ ^ 2 : ℝ) = RCLike.re ⟪hu.toLp u, hu.toLp u⟫_ℂ :=
    (inner_self_eq_norm_sq _).symm
  rw [h1, L2.inner_def]
  have hcongr : (∫ x, ⟪hu.toLp u x, hu.toLp u x⟫_ℂ ∂ρ) = ∫ x, ((‖u x‖ ^ 2 : ℝ) : ℂ) ∂ρ :=
    integral_congr_ae <| by
      filter_upwards [hu.coeFn_toLp] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K]
      norm_cast
  rw [hcongr]
  change RCLike.re (∫ x, Complex.ofRealCLM (‖u x‖ ^ 2) ∂ρ) = _
  rw [Complex.ofRealCLM.integral_comp_comm
    ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)]
  simp

/-- `PontryaginDual.dualMeasure μ` coincides with `PontryaginDual.plancherelMeasure μ`. -/
theorem dualMeasure_eq_plancherelMeasure (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    dualMeasure μ = plancherelMeasure μ :=
  plancherelMeasure_unique μ (dualMeasure μ) (plancherel_norm_sq_eq μ)

/-- **Uniqueness of the Plancherel dual Haar measure**: any regular left Haar measure `ν` on
`PontryaginDual G` satisfying Plancherel's norm identity on `C_c(G, ℂ)` equals `dualMeasure μ`. -/
theorem dualMeasure_unique (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (hplanch : ∀ f : C_c(G, ℂ),
      ∫ γ, ‖l1FourierTransform μ f γ‖ ^ 2 ∂ν = ∫ x, ‖f x‖ ^ 2 ∂μ) :
    ν = dualMeasure μ :=
  (plancherelMeasure_unique μ ν hplanch).trans (dualMeasure_eq_plancherelMeasure μ).symm

/-- If a regular left Haar measure `ν` on `PontryaginDual G` admits a `ℂ`-linear isometry
`ℱ : L²(G, μ) →ₗᵢ[ℂ] L²(PontryaginDual G, ν)` matching `l1FourierTransform μ` almost
everywhere on `C_c(G, ℂ)`, then `ν = dualMeasure μ`. -/
theorem dualMeasure_eq_of_isometry_cc (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    (ν : Measure (PontryaginDual G)) [ν.IsHaarMeasure] [ν.Regular]
    (ℱ : Lp (α := G) ℂ 2 μ →ₗᵢ[ℂ] Lp (α := PontryaginDual G) ℂ 2 ν)
    (hcc : ∀ f : C_c(G, ℂ),
      (⇑(ℱ ((f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport).toLp f)) :
        PontryaginDual G → ℂ) =ᵐ[ν] l1FourierTransform μ f) :
    ν = dualMeasure μ := by
  refine dualMeasure_unique μ ν fun f ↦ ?_
  have hf₂ : MemLp (f : G → ℂ) 2 μ :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  have hF_mem : MemLp (l1FourierTransform μ f) 2 ν :=
    (Lp.memLp (ℱ (hf₂.toLp f))).ae_eq (hcc f)
  have hF_eq : hF_mem.toLp (l1FourierTransform μ f) = ℱ (hf₂.toLp f) :=
    Lp.ext (hF_mem.coeFn_toLp.trans (hcc f).symm)
  rw [← norm_sq_toLp_eq_integral hF_mem, ← norm_sq_toLp_eq_integral hf₂, hF_eq, ℱ.norm_map]

/-- On all of $L^1(G, \mu) \cap L^2(G, \mu)$, `plancherelEquiv μ (hf₂.toLp f)` agrees
`dualMeasure μ`-almost everywhere with `l1FourierTransform μ f`. -/
theorem coeFn_plancherelEquiv_toLp_of_integrable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    (⇑(plancherelEquiv μ (hf₂.toLp f)) : PontryaginDual G → ℂ) =ᵐ[dualMeasure μ]
      l1FourierTransform μ f := by
  let ν : Measure (PontryaginDual G) := dualMeasure μ
  let ε : ℕ → ℝ := fun n ↦ (2⁻¹ : ℝ) ^ (n + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by positivity
  choose g hg_cont hg_supp hg_l1 hg_l2 using fun n : ℕ ↦
    exists_continuous_hasCompactSupport_norm_sub_lt_l1_l2 hf₁ hf₂ (hε_pos n)
  let gc : ℕ → C_c(G, ℂ) := fun n ↦ ⟨⟨g n, hg_cont n⟩, hg_supp n⟩
  let g_L2 : ℕ → Lp (α := G) ℂ 2 μ := fun n ↦
    ((hg_cont n).memLp_of_hasCompactSupport (hg_supp n)).toLp (g n)
  let H : Lp (α := PontryaginDual G) ℂ 2 ν := plancherelEquiv μ (hf₂.toLp f)
  let Hn : ℕ → Lp (α := PontryaginDual G) ℂ 2 ν := fun n ↦ plancherelEquiv μ (g_L2 n)
  have hnorm_diff : ∀ n : ℕ, ‖H - Hn n‖ ≤ ε n := fun n ↦ by
    have hmem_diff : MemLp (f - g n) 2 μ :=
      hf₂.sub ((hg_cont n).memLp_of_hasCompactSupport (hg_supp n))
    have hdiff_eq : hf₂.toLp f - g_L2 n = hmem_diff.toLp (f - g n) := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (hf₂.toLp f) (g_L2 n), hf₂.coeFn_toLp,
        ((hg_cont n).memLp_of_hasCompactSupport (hg_supp n)).coeFn_toLp,
        hmem_diff.coeFn_toLp] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4]; rfl
    rw [show H - Hn n = plancherelEquiv μ (hf₂.toLp f - g_L2 n) from (map_sub _ _ _).symm,
      (plancherelEquiv μ).norm_map, hdiff_eq, Lp.norm_toLp]
    have hle : eLpNorm (f - g n) 2 μ ≤ ENNReal.ofReal (ε n) := (hg_l2 n).le
    rw [← ENNReal.toReal_ofReal (hε_pos n).le]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  have hlin_bound : ∀ n : ℕ,
      (∫⁻ γ, ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ₑ ^ (2 : ℝ) ∂ν) ≤
        ENNReal.ofReal (ε n ^ 2) := fun n ↦ by
    have hmem : MemLp ((H : PontryaginDual G → ℂ) - (Hn n : PontryaginDual G → ℂ)) 2 ν :=
      (Lp.memLp H).sub (Lp.memLp (Hn n))
    have htoLp_eq : hmem.toLp _ = H - Hn n := Lp.ext <| by
      filter_upwards [hmem.coeFn_toLp, Lp.coeFn_sub H (Hn n)] with γ h1 h2
      rw [h1, h2]
    have hint_le : ∫ γ,
        ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ ^ 2 ∂ν ≤
        ε n ^ 2 := by
      change ∫ γ, ‖((H : PontryaginDual G → ℂ) - (Hn n : PontryaginDual G → ℂ)) γ‖ ^ 2 ∂ν ≤ _
      rw [← norm_sq_toLp_eq_integral hmem, htoLp_eq]
      exact pow_le_pow_left₀ (norm_nonneg _) (hnorm_diff n) 2
    have hlint_eq :
        (∫⁻ γ,
          ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ₑ ^ (2 : ℝ) ∂ν) =
          ENNReal.ofReal (∫ γ,
            ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ ^ 2 ∂ν) := by
      have hint_eq_sub :
          (∫ γ, ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ ^ 2 ∂ν) =
            ∫ γ, ‖((H : PontryaginDual G → ℂ) - (Hn n : PontryaginDual G → ℂ)) γ‖ ^ 2 ∂ν := rfl
      rw [hint_eq_sub, ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem)
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (.of_forall fun γ ↦ ?_)
      dsimp only [Pi.sub_apply]
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    rw [hlint_eq]
    exact ENNReal.ofReal_le_ofReal hint_le
  have hsum_top :
      (∫⁻ γ, ∑' n : ℕ,
        ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ₑ ^ (2 : ℝ) ∂ν) ≠ ⊤ := by
    have hts := lintegral_tsum (μ := ν)
      (f := fun n γ ↦ ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ₑ ^ (2 : ℝ))
      fun n ↦ ((Lp.aestronglyMeasurable (H - Hn n)).congr
        (Lp.coeFn_sub H (Hn n))).eNorm.pow_const _
    rw [hts]
    have hgeom : Summable fun n : ℕ ↦ ε n ^ 2 := by
      have hg : Summable fun n : ℕ ↦ ((2⁻¹ : ℝ) ^ 2) ^ n :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      refine (hg.mul_left ((2⁻¹ : ℝ) ^ 2)).congr fun n ↦ ?_
      dsimp only [ε]
      rw [← pow_mul, ← pow_mul, ← pow_add, add_mul, one_mul, mul_comm n 2, add_comm]
    refine ne_of_lt <| lt_of_le_of_lt (tsum_le_tsum hlin_bound) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hgeom]
    exact ENNReal.ofReal_lt_top
  have hae_fin : ∀ᵐ γ ∂ν, (∑' n : ℕ,
      ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ₑ ^ (2 : ℝ)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum fun n ↦
      ((Lp.aestronglyMeasurable (H - Hn n)).congr (Lp.coeFn_sub H (Hn n))).eNorm.pow_const _)
      hsum_top
  have hae_cc : ∀ᵐ γ ∂ν, ∀ n : ℕ,
      (Hn n : PontryaginDual G → ℂ) γ = l1FourierTransform μ (gc n) γ :=
    ae_all_iff.mpr fun n ↦ by
      filter_upwards [memLp_l1FourierTransform μ (gc n) |>.coeFn_toLp] with γ hγ
      change (plancherelEquiv μ (((gc n).continuous.memLp_of_hasCompactSupport
        (gc n).hasCompactSupport).toLp (gc n)) : PontryaginDual G → ℂ) γ = _
      rw [plancherelEquiv_coe_cc μ (gc n), hγ]
  filter_upwards [hae_fin, hae_cc] with γ hfin hcc_γ
  have htend_l : Tendsto (fun n : ℕ ↦ (Hn n : PontryaginDual G → ℂ) γ)
      atTop (𝓝 ((H : PontryaginDual G → ℂ) γ)) := by
    have h0 := ENNReal.tendsto_atTop_zero_of_tsum_ne_top hfin.ne
    rw [ENNReal.tendsto_nhds_zero] at h0
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro δ hδ
    have hr_pos : 0 < ENNReal.ofReal (δ ^ 2 / 2) := ENNReal.ofReal_pos.mpr (by positivity)
    filter_upwards [h0 (ENNReal.ofReal (δ ^ 2 / 2)) hr_pos] with n hn
    rw [dist_zero_right, Real.norm_of_nonneg (norm_nonneg _), norm_sub_rev]
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      Real.rpow_two] at hn
    have hsq : ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ ^ 2 ≤ δ ^ 2 / 2 :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hn
    have hlt : ‖(H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ‖ ^ 2 < δ ^ 2 :=
      lt_of_le_of_lt hsq (by linarith [sq_pos_of_pos hδ])
    nlinarith [norm_nonneg ((H : PontryaginDual G → ℂ) γ - (Hn n : PontryaginDual G → ℂ) γ)]
  have htend_r : Tendsto (fun n : ℕ ↦ (Hn n : PontryaginDual G → ℂ) γ)
      atTop (𝓝 (l1FourierTransform μ f γ)) := by
    simp_rw [hcc_γ]
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have ht_eps : Tendsto ε atTop (𝓝 0) := by
      have hpow : Tendsto (fun n : ℕ ↦ (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      exact hpow.comp (tendsto_add_atTop_nat 1)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_eps
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hsub_ft : l1FourierTransform μ (gc n) γ - l1FourierTransform μ f γ =
        -(l1FourierTransform μ (fun x ↦ f x - g n x) γ) := by
      rw [l1FourierTransform_def, l1FourierTransform_def, l1FourierTransform_def,
        ← integral_sub (integrable_mul_star_char (gc n).integrable γ)
          (integrable_mul_star_char hf₁ γ), ← integral_neg]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      change (g n x * star (γ x : ℂ) - f x * star (γ x : ℂ)) =
        -((f x - g n x) * star (γ x : ℂ))
      ring
    rw [hsub_ft, norm_neg]
    exact (norm_l1FourierTransform_le μ (fun x ↦ f x - g n x) γ).trans (hg_l1 n).le
  exact tendsto_nhds_unique htend_l htend_r

/-- For every $f \in L^1(G, \mu) \cap L^2(G, \mu)$, `l1FourierTransform μ f` lies in
$L^2(\widehat{G}, \text{dualMeasure } \mu)$. -/
theorem memLp_l1FourierTransform_of_integrable (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    MemLp (l1FourierTransform μ f) 2 (dualMeasure μ) :=
  (Lp.memLp (plancherelEquiv μ (hf₂.toLp f))).ae_eq
    (coeFn_plancherelEquiv_toLp_of_integrable μ hf₁ hf₂)

/-- **Plancherel norm identity** on $L^1(G, \mu) \cap L^2(G, \mu)$. -/
theorem integral_norm_sq_l1FourierTransform_of_integrable (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {f : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ) :
    ∫ γ, ‖l1FourierTransform μ f γ‖ ^ 2 ∂(dualMeasure μ) = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hmem := memLp_l1FourierTransform_of_integrable μ hf₁ hf₂
  have htoLp : hmem.toLp (l1FourierTransform μ f) = plancherelEquiv μ (hf₂.toLp f) :=
    Lp.ext (hmem.coeFn_toLp.trans (coeFn_plancherelEquiv_toLp_of_integrable μ hf₁ hf₂).symm)
  rw [← norm_sq_toLp_eq_integral hmem, ← norm_sq_toLp_eq_integral hf₂, htoLp,
    (plancherelEquiv μ).norm_map]

/-- **Plancherel inner-product identity** on $L^1(G, \mu) \cap L^2(G, \mu)$. -/
theorem integral_inner_l1FourierTransform_of_integrable (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {f g : G → ℂ} (hf₁ : Integrable f μ) (hf₂ : MemLp f 2 μ)
    (hg₁ : Integrable g μ) (hg₂ : MemLp g 2 μ) :
    ∫ γ, star (l1FourierTransform μ f γ) * l1FourierTransform μ g γ ∂(dualMeasure μ) =
      ∫ x, star (f x) * g x ∂μ := by
  have h1 : ⟪hf₂.toLp f, hg₂.toLp g⟫_ℂ = ∫ x, star (f x) * g x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with x hx hy
    rw [hx, hy, RCLike.inner_apply, mul_comm]; rfl
  have h2 : ⟪plancherelEquiv μ (hf₂.toLp f), plancherelEquiv μ (hg₂.toLp g)⟫_ℂ =
      ∫ γ, star (l1FourierTransform μ f γ) * l1FourierTransform μ g γ ∂(dualMeasure μ) := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_plancherelEquiv_toLp_of_integrable μ hf₁ hf₂,
      coeFn_plancherelEquiv_toLp_of_integrable μ hg₁ hg₂] with γ hγ₁ hγ₂
    rw [hγ₁, hγ₂, RCLike.inner_apply, mul_comm]; rfl
  exact h2.symm.trans (((plancherelEquiv μ).inner_map_map (hf₂.toLp f) (hg₂.toLp g)).trans h1)

private theorem integral_inv_mul_eq_integral_of_convCc (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {f u : G → ℂ} (hf₁ : Integrable f μ) (hu₂ : MemLp u 2 μ)
    (hhat : (⇑(plancherelEquiv μ (hu₂.toLp u)) : PontryaginDual G → ℂ) =ᵐ[dualMeasure μ]
      l1FourierTransform μ f) (a b : C_c(G, ℂ)) :
    ∫ x, convCc μ a (involutionCc b) x⁻¹ * f x ∂μ =
      ∫ x, convCc μ a (involutionCc b) x⁻¹ * u x ∂μ := by
  let c : C_c(G, ℂ) := convCc μ a (involutionCc b)
  let g : C_c(G, ℂ) := involutionCc c
  have hc_int : Integrable (l1FourierTransform μ c) (dualMeasure μ) := by
    have heq : l1FourierTransform μ c =
        fun γ ↦ l1FourierTransform μ a γ * star (l1FourierTransform μ b γ) := funext fun γ ↦ by
      rw [l1FourierTransform_convCc μ a (involutionCc b) γ, l1FourierTransform_involutionCc μ b γ]
    rw [heq]
    exact (memLp_l1FourierTransform μ a).integrable_mul
      ((memLp_l1FourierTransform μ b).congr_norm
        (continuous_star.comp (continuous_l1FourierTransform b.integrable)).aestronglyMeasurable
        (.of_forall fun γ ↦ (norm_star _).symm))
  have hlhs := integral_fourierTransform_mul_eq_integral_mul_fourierTransform_inv
    (μ := μ) (ν := dualMeasure μ) hf₁ hc_int
  have hfl_eq : ∀ γ : PontryaginDual G,
      fourierTransform μ f γ⁻¹ = l1FourierTransform μ f γ := fun γ ↦ by
    rw [fourierTransform_def, l1FourierTransform_def]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; congr 1
    rw [show (γ⁻¹ x : Circle) = (γ x)⁻¹ from rfl, Circle.coe_inv_eq_conj, RCLike.star_def]
  have hinv_eq : ∀ x : G,
      ∫ γ, l1FourierTransform μ c γ * (γ x⁻¹ : ℂ) ∂(dualMeasure μ) = c x⁻¹ := fun x ↦
    (fourier_inversion_convCc μ a b x⁻¹).symm
  simp_rw [hfl_eq, hinv_eq] at hlhs
  let g₂ : MemLp (g : G → ℂ) 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
  have hinner := (plancherelEquiv μ).inner_map_map (g₂.toLp g) (hu₂.toLp u)
  have hinner_l : ⟪plancherelEquiv μ (g₂.toLp g), plancherelEquiv μ (hu₂.toLp u)⟫_ℂ =
      ∫ γ, l1FourierTransform μ c γ * l1FourierTransform μ f γ ∂(dualMeasure μ) := by
    rw [L2.inner_def, plancherelEquiv_coe_cc μ g]
    refine integral_congr_ae ?_
    filter_upwards [(memLp_l1FourierTransform μ g).coeFn_toLp, hhat] with γ hγ₁ hγ₂
    rw [hγ₁, hγ₂, RCLike.inner_apply, mul_comm, l1FourierTransform_involutionCc μ c γ,
      ← RCLike.star_def, star_star]
  have hinner_r : ⟪g₂.toLp g, hu₂.toLp u⟫_ℂ = ∫ x, c x⁻¹ * u x ∂μ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [g₂.coeFn_toLp, hu₂.coeFn_toLp] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply, mul_comm]
    change star (g x) * u x = c x⁻¹ * u x
    rw [involutionCc_apply c x, star_star]
  rw [hinner_l, hinner_r] at hinner
  exact (integral_congr_ae (.of_forall fun x ↦ mul_comm _ _)).trans (hlhs.symm.trans hinner)

omit [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)] in
private theorem integral_mul_sub_eq_zero_of_orthogonal_convCc (μ : Measure G) [μ.IsHaarMeasure]
    {f u : G → ℂ} (hf_loc : LocallyIntegrable f μ) (hu₂ : MemLp u 2 μ)
    (horth : ∀ a b : C_c(G, ℂ),
      ∫ x, convCc μ a (involutionCc b) x⁻¹ * f x ∂μ =
        ∫ x, convCc μ a (involutionCc b) x⁻¹ * u x ∂μ)
    (ψ : C_c(G, ℂ)) :
    ∫ x, (ψ : G → ℂ) x * (f x - u x) ∂μ = 0 := by
  obtain ⟨V₀, hV₀_comp, hV₀_nhds⟩ := exists_compact_mem_nhds (1 : G)
  let K₀ : Set G := tsupport ψ * V₀⁻¹
  have hK₀_comp : IsCompact K₀ := ψ.hasCompactSupport.mul hV₀_comp.inv
  have hK₀_fin : Fact (μ K₀ < ⊤) := ⟨hK₀_comp.measure_lt_top⟩
  have hfu_intK : IntegrableOn (fun x ↦ f x - u x) K₀ μ :=
    (hf_loc.integrableOn_isCompact hK₀_comp).sub ((hu₂.restrict K₀).integrable (by norm_num))
  let M : ℝ := (∫ x in K₀, ‖f x - u x‖ ∂μ) + 1
  have hM_pos : 0 < M := add_pos_of_nonneg_of_pos (integral_nonneg fun _ ↦ norm_nonneg _) one_pos
  refine norm_eq_zero.mp <| le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
  rw [zero_add]
  let η : ℝ := ε / M
  have hη_pos : 0 < η := div_pos hε hM_pos
  have hnear : ∀ᶠ y in 𝓝 (1 : G), ∀ x ∈ K₀, ‖ψ (x * y) - ψ x‖ < η :=
    hK₀_comp.eventually_forall_of_forall_eventually fun x _ ↦
      ((ψ.continuous.comp (continuous_snd.mul continuous_fst)).sub
        (ψ.continuous.comp continuous_snd)).norm.continuousAt.eventually
          (isOpen_Iio.mem_nhds (by simpa using hη_pos))
  obtain ⟨U, hU_nhds, hU_sub⟩ :=
    Filter.eventually_iff_exists_mem.mp (Filter.Eventually.and hV₀_nhds hnear)
  obtain ⟨W, hW_nhds, hW_closed, hW_sub⟩ := exists_mem_nhds_isClosed_subset hU_nhds
  have hW_comp : IsCompact W :=
    hV₀_comp.of_isClosed_subset hW_closed (hW_sub.trans fun y hy ↦ (hU_sub y hy).1)
  have h1_int : (1 : G) ∈ interior W := mem_interior_iff_mem_nhds.mpr hW_nhds
  obtain ⟨a₀, ha₀_one, ha₀_zero, ha₀_supp, ha₀_range⟩ := exists_continuous_one_zero_of_isCompact
    (isCompact_singleton (x := (1 : G))) (isClosed_compl_iff.mpr isOpen_interior)
    (Set.disjoint_singleton_left.mpr (notMem_compl_iff.mpr h1_int))
  let I : ℝ := ∫ y, a₀ y ∂μ
  have hI_pos : 0 < I := a₀.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
    ha₀_supp (fun y ↦ (ha₀_range y).1) (x := 1) (by simp [ha₀_one (Set.mem_singleton 1)])
  let a : C_c(G, ℂ) :=
    { toFun := fun y ↦ ((I⁻¹ * a₀ y : ℝ) : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp (continuous_const.mul a₀.continuous)
      hasCompactSupport' := HasCompactSupport.of_support_subset_isCompact hW_comp fun y hy ↦ by
        by_contra hyW
        have hy_compl : y ∈ (interior W)ᶜ := fun hyi ↦ hyW (interior_subset hyi)
        simp only [Function.mem_support, ne_eq, Complex.ofReal_eq_zero, mul_eq_zero,
          inv_eq_zero, hI_pos.ne', false_or] at hy
        exact hy (ha₀_zero hy_compl) }
  have ha_nonneg : ∀ y, 0 ≤ I⁻¹ * a₀ y := fun y ↦ mul_nonneg (inv_nonneg.mpr hI_pos.le)
    (ha₀_range y).1
  have ha_supp : tsupport a ⊆ W := hW_closed.closure_subset_iff.mpr fun y hy ↦ by
    by_contra hyW
    have hy_compl : y ∈ (interior W)ᶜ := fun hyi ↦ hyW (interior_subset hyi)
    change ((I⁻¹ * a₀ y : ℝ) : ℂ) ≠ 0 at hy
    simp only [ne_eq, Complex.ofReal_eq_zero, mul_eq_zero, inv_eq_zero, hI_pos.ne', false_or] at hy
    exact hy (ha₀_zero hy_compl)
  have ha_int_one : ∫ y, a y ∂μ = 1 := by
    have hcomp : (∫ y, a y ∂μ) = (((I⁻¹ * ∫ y, a₀ y ∂μ : ℝ) : ℂ)) := by
      have hint : Integrable (fun y ↦ I⁻¹ * a₀ y) μ :=
        (continuous_const.mul a₀.continuous).integrable_of_hasCompactSupport ha₀_supp.mul_left
      change (∫ y, Complex.ofRealCLM (I⁻¹ * a₀ y) ∂μ) = _
      rw [Complex.ofRealCLM.integral_comp_comm hint]
      change (((∫ y, I⁻¹ * a₀ y ∂μ : ℝ) : ℂ)) = _
      rw [integral_const_mul]
    rw [hcomp]
    change (((I⁻¹ * I : ℝ) : ℂ)) = 1
    rw [inv_mul_cancel₀ hI_pos.ne', Complex.ofReal_one]
  let b : C_c(G, ℂ) :=
    { toFun := fun x ↦ star (ψ x)
      continuous_toFun := continuous_star.comp ψ.continuous
      hasCompactSupport' := ψ.hasCompactSupport.comp_left (star_zero (R := ℂ)) }
  let c : C_c(G, ℂ) := convCc μ a (involutionCc b)
  have hc_formula : ∀ x : G, c x⁻¹ = ∫ y, a y * ψ (x * y) ∂μ := fun x ↦ by
    rw [convCc_apply]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    dsimp only
    rw [involutionCc_apply, mul_inv_rev, inv_inv, inv_inv]
    change a y * star (star (ψ (x * y))) = a y * ψ (x * y)
    rw [star_star]
  have hc_sub_eq : ∀ x : G, ψ x - c x⁻¹ = ∫ y, a y * (ψ x - ψ (x * y)) ∂μ := fun x ↦ by
    have hint1 : Integrable (fun y ↦ a y * ψ x) μ := (a.integrable (μ := μ)).mul_const (ψ x)
    have hint2 : Integrable (fun y ↦ a y * ψ (x * y)) μ :=
      (a.continuous.mul (ψ.continuous.comp
        (continuous_const_mul x))).integrable_of_hasCompactSupport
        a.hasCompactSupport.mul_right
    have hψx_int : ψ x = ∫ y, a y * ψ x ∂μ := by rw [integral_mul_const, ha_int_one, one_mul]
    rw [hc_formula]
    conv_lhs => lhs; rw [hψx_int]
    rw [← integral_sub hint1 hint2]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; ring)
  have hpt_bd : ∀ x : G, ‖ψ x - c x⁻¹‖ ≤ K₀.indicator (fun _ ↦ η) x := fun x ↦ by
    by_cases hx : x ∈ K₀
    · rw [Set.indicator_of_mem hx, hc_sub_eq]
      have hdom : ∀ y : G, ‖a y * (ψ x - ψ (x * y))‖ ≤ (I⁻¹ * a₀ y) * η := fun y ↦ by
        rw [norm_mul]
        by_cases hy : y ∈ tsupport a
        · have hyU : y ∈ U := hW_sub (ha_supp hy)
          have hxy := ((hU_sub y hyU).2 x hx).le
          rw [norm_sub_rev] at hxy
          have hna : ‖a y‖ = I⁻¹ * a₀ y := by
            change ‖((I⁻¹ * a₀ y : ℝ) : ℂ)‖ = _
            rw [Complex.norm_real, Real.norm_of_nonneg (ha_nonneg y)]
          rw [hna]
          exact mul_le_mul_of_nonneg hxy (le_refl _) (by positivity) (ha_nonneg y) |> fun _ ↦
            mul_le_mul_of_nonneg_left hxy (ha_nonneg y)
        · have ha0 : a y = 0 := image_eq_zero_of_notMem_tsupport hy
          have ha₀0 : a₀ y = 0 := by
            have h0 : (I⁻¹ * a₀ y) = 0 := by simpa [a] using ha0
            exact (mul_eq_zero.mp h0).resolve_left (inv_ne_zero hI_pos.ne')
          simp [ha0, ha₀0]
      have hint_dom : Integrable (fun y ↦ (I⁻¹ * a₀ y) * η) μ :=
        ((continuous_const.mul a₀.continuous).mul continuous_const).integrable_of_hasCompactSupport
          ((ha₀_supp.mul_left).mul_right)
      have hint_lhs : Integrable (fun y ↦ a y * (ψ x - ψ (x * y))) μ :=
        (a.continuous.mul (continuous_const.sub
          (ψ.continuous.comp (continuous_const_mul x)))).integrable_of_hasCompactSupport
            a.hasCompactSupport.mul_right
      calc ‖∫ y, a y * (ψ x - ψ (x * y)) ∂μ‖
          ≤ ∫ y, ‖a y * (ψ x - ψ (x * y))‖ ∂μ := norm_integral_le_integral_norm _
        _ ≤ ∫ y, (I⁻¹ * a₀ y) * η ∂μ := integral_mono hint_lhs.norm hint_dom hdom
        _ = (∫ y, I⁻¹ * a₀ y ∂μ) * η := integral_mul_const _ _
        _ = η := by
          rw [integral_const_mul, show ∫ y, a₀ y ∂μ = I from rfl, inv_mul_cancel₀ hI_pos.ne',
            one_mul]
    · rw [Set.indicator_of_notMem hx]
      have hψx : ψ x = 0 := image_eq_zero_of_notMem_tsupport fun hmx ↦
        hx ⟨x, hmx, 1, by simpa using mem_of_mem_nhds hV₀_nhds, mul_one x⟩
      have hc0 : c x⁻¹ = 0 := by
        rw [hc_formula]
        have hzero : (fun y ↦ a y * ψ (x * y)) = 0 := funext fun y ↦ by
          by_cases hy : y ∈ tsupport a
          · have hyV₀ : y ∈ V₀ := (hU_sub y (hW_sub (ha_supp hy))).1
            have hxy : x * y ∉ tsupport ψ := fun hmem ↦
              hx ⟨x * y, hmem, y⁻¹, Set.inv_mem_inv.mpr hyV₀, mul_inv_cancel_right x y⟩
            simp [image_eq_zero_of_notMem_tsupport hxy]
          · simp [image_eq_zero_of_notMem_tsupport hy]
        simp [hzero]
      rw [hψx, hc0, sub_zero, norm_zero]
  let g_inv : C_c(G, ℂ) :=
    { toFun := fun x ↦ c x⁻¹
      continuous_toFun := c.continuous.comp continuous_inv
      hasCompactSupport' := c.hasCompactSupport.comp_homeomorph (Homeomorph.inv G) }
  have hint_cf : Integrable (fun x ↦ c x⁻¹ * f x) μ := by
    change Integrable (fun x ↦ (g_inv : G → ℂ) x • f x) μ
    exact hf_loc.integrable_smul_left_of_hasCompactSupport g_inv.continuous g_inv.hasCompactSupport
  have hint_cu : Integrable (fun x ↦ c x⁻¹ * u x) μ :=
    (g_inv.continuous.memLp_of_hasCompactSupport (p := 2) g_inv.hasCompactSupport).integrable_mul
      (Lp.memLp (hu₂.toLp u)) |>.congr
      (by filter_upwards [hu₂.coeFn_toLp] with x hx; simp [g_inv, hx])
  have hzero_c : ∫ x, c x⁻¹ * (f x - u x) ∂μ = 0 := by
    rw [show (fun x ↦ c x⁻¹ * (f x - u x)) = fun x ↦ c x⁻¹ * f x - c x⁻¹ * u x from
        funext fun x ↦ mul_sub _ _ _, integral_sub hint_cf hint_cu,
      horth a b, sub_self]
  have hint_ψf : Integrable (fun x ↦ ψ x * f x) μ := by
    change Integrable (fun x ↦ (ψ : G → ℂ) x • f x) μ
    exact hf_loc.integrable_smul_left_of_hasCompactSupport ψ.continuous ψ.hasCompactSupport
  have hint_ψu : Integrable (fun x ↦ ψ x * u x) μ :=
    (ψ.continuous.memLp_of_hasCompactSupport (p := 2) ψ.hasCompactSupport).integrable_mul
      (Lp.memLp (hu₂.toLp u)) |>.congr
      (by filter_upwards [hu₂.coeFn_toLp] with x hx; simp [hx])
  have hint_ψfu : Integrable (fun x ↦ ψ x * (f x - u x)) μ :=
    (hint_ψf.sub hint_ψu).congr (.of_forall fun x ↦ (mul_sub _ _ _).symm)
  have hint_cfu : Integrable (fun x ↦ c x⁻¹ * (f x - u x)) μ :=
    (hint_cf.sub hint_cu).congr (.of_forall fun x ↦ (mul_sub _ _ _).symm)
  have hdiff_eq : (∫ x, (ψ : G → ℂ) x * (f x - u x) ∂μ) =
      ∫ x, (ψ x - c x⁻¹) * (f x - u x) ∂μ := by
    rw [show (fun x ↦ (ψ x - c x⁻¹) * (f x - u x)) =
        fun x ↦ ψ x * (f x - u x) - c x⁻¹ * (f x - u x) from funext fun x ↦ sub_mul _ _ _,
      integral_sub hint_ψfu hint_cfu, hzero_c, sub_zero]
  rw [hdiff_eq]
  have hsupp_diff : ∀ x ∉ K₀, (ψ x - c x⁻¹) * (f x - u x) = 0 := fun x hx ↦ by
    have h0 := hpt_bd x
    rw [Set.indicator_of_notMem hx] at h0
    have hψc : ψ x - c x⁻¹ = 0 := norm_eq_zero.mp (le_antisymm h0 (norm_nonneg _))
    simp [hψc]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_diff]
  calc ‖∫ x in K₀, (ψ x - c x⁻¹) * (f x - u x) ∂μ‖
      ≤ ∫ x in K₀, ‖(ψ x - c x⁻¹) * (f x - u x)‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ x in K₀, η * ‖f x - u x‖ ∂μ :=
        integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _) (hfu_intK.norm.const_mul η) <| by
          filter_upwards [ae_restrict_mem hK₀_comp.isClosed.measurableSet] with x hx
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (by simpa [hx] using hpt_bd x) (norm_nonneg _)
    _ = η * ∫ x in K₀, ‖f x - u x‖ ∂μ := integral_const_mul _ _
    _ ≤ η * M := mul_le_mul_of_nonneg_left (le_of_lt (lt_add_one _)) hη_pos.le
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- **Converse Plancherel ($L^1 \implies L^2$)**: if `f ∈ L¹(G, μ)` has `l1FourierTransform μ f`
in `L²(PontryaginDual G, dualMeasure μ)`, then `f` lies in `L²(G, μ)`. -/
theorem memLp_of_integrable_of_memLp_l1FourierTransform (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] {f : G → ℂ} (hf₁ : Integrable f μ)
    (hf_hat : MemLp (l1FourierTransform μ f) 2 (dualMeasure μ)) :
    MemLp f 2 μ := by
  let U : Lp (α := G) ℂ 2 μ := (plancherelEquiv μ).symm (hf_hat.toLp (l1FourierTransform μ f))
  let u : G → ℂ := (U : G → ℂ)
  have hu₂ : MemLp u 2 μ := Lp.memLp U
  have hu_eq : hu₂.toLp u = U := Lp.ext hu₂.coeFn_toLp
  have hhat : (⇑(plancherelEquiv μ (hu₂.toLp u)) : PontryaginDual G → ℂ) =ᵐ[dualMeasure μ]
      l1FourierTransform μ f := by
    rw [hu_eq, LinearIsometryEquiv.apply_symm_apply]
    exact hf_hat.coeFn_toLp
  obtain ⟨H₁, hH₁_sig, hfH₁⟩ := hf₁.exists_openSubgroup_isSigmaCompact_ae_eq_zero
  let u_sq : G → ℂ := fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ)
  have hu_sq_int : Integrable u_sq μ := by
    have hnorm := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
    exact (Complex.ofRealCLM.integrable_comp hnorm).congr (.of_forall fun x ↦ rfl)
  obtain ⟨H₃, hH₃_sig, huH₃⟩ := hu_sq_int.exists_openSubgroup_isSigmaCompact_ae_eq_zero
  let S : Set G := (H₁ : Set G) ∪ (H₃ : Set G)
  have hS_sig : IsSigmaCompact S := by
    rcases hH₁_sig with ⟨K₁, hK₁, hK₁_eq⟩
    rcases hH₃_sig with ⟨K₃, hK₃, hK₃_eq⟩
    refine ⟨fun n ↦ K₁ n ∪ K₃ n, fun n ↦ (hK₁ n).union (hK₃ n), ?_⟩
    rw [Set.iUnion_union_distrib, hK₁_eq, hK₃_eq]
  have hSc : (fun x ↦ f x - u x) =ᵐ[μ.restrict Sᶜ] 0 := by
    have hfS : f =ᵐ[μ.restrict Sᶜ] 0 :=
      ae_restrict_of_ae_restrict_of_subset (Set.compl_subset_compl.mpr Set.subset_union_left) hfH₁
    have huS : u =ᵐ[μ.restrict Sᶜ] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Set.compl_subset_compl.mpr Set.subset_union_right) huH₃] with x hx
      simpa [u_sq, sq_eq_zero_iff] using hx
    filter_upwards [hfS, huS] with x hx hy; simp [hx, hy]
  have hloc : LocallyIntegrable (fun x ↦ f x - u x) μ :=
    hf₁.locallyIntegrable.sub (hu₂.locallyIntegrable (by norm_num))
  have hae0 : (fun x ↦ f x - u x) =ᵐ[μ] 0 := by
    refine ae_eq_zero_of_forall_integral_mul_eq_zero_of_isSigmaCompact_support
      hloc hS_sig hSc fun ψ hψ_cont hψ_supp ↦ ?_
    exact integral_mul_sub_eq_zero_of_orthogonal_convCc μ hf₁.locallyIntegrable hu₂
      (integral_inv_mul_eq_integral_of_convCc μ hf₁ hu₂ hhat) ⟨⟨ψ, hψ_cont⟩, hψ_supp⟩
  have hfu : f =ᵐ[μ] u := hae0.mono fun x hx ↦ sub_eq_zero.mp hx
  exact hu₂.ae_eq hfu.symm

/-- **Unconditional $L^1$ Plancherel identity in `ℝ≥0∞`**: for EVERY `f ∈ L¹(G, μ)` (with no
`MemLp f 2 μ` assumption),
`∫⁻ γ, ‖l1FourierTransform μ f γ‖ₑ ^ 2 ∂(dualMeasure μ) = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ`. -/
theorem lintegral_enorm_sq_l1FourierTransform_eq (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular]
    {f : G → ℂ} (hf₁ : Integrable f μ) :
    ∫⁻ γ, ‖l1FourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂(dualMeasure μ) =
      ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ := by
  have hf_hat_asm : AEStronglyMeasurable (l1FourierTransform μ f) (dualMeasure μ) :=
    (continuous_l1FourierTransform hf₁).aestronglyMeasurable
  by_cases hf₂ : MemLp f 2 μ
  · have hhat := memLp_l1FourierTransform_of_integrable μ hf₁ hf₂
    have hnorm := integral_norm_sq_l1FourierTransform_of_integrable μ hf₁ hf₂
    have hlin1 :
        (∫⁻ γ, ‖l1FourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂(dualMeasure μ)) =
          ENNReal.ofReal (∫ γ, ‖l1FourierTransform μ f γ‖ ^ 2 ∂(dualMeasure μ)) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm hf_hat_asm).mp hhat) (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (.of_forall fun γ ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    have hlin2 :
        (∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ) = ENNReal.ofReal (∫ x, ‖f x‖ ^ 2 ∂μ) := by
      rw [ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm hf₁.aestronglyMeasurable).mp hf₂)
        (.of_forall fun _ ↦ sq_nonneg _)]
      refine lintegral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
        Real.rpow_two]
    rw [hlin1, hlin2, hnorm]
  · have htop1 : ∫⁻ γ, ‖l1FourierTransform μ f γ‖ₑ ^ (2 : ℝ) ∂(dualMeasure μ) = ⊤ := by
      by_contra hne
      have hhat : MemLp (l1FourierTransform μ f) 2 (dualMeasure μ) := by
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top
          (by norm_num) ENNReal.ofNat_ne_top hf_hat_asm, ENNReal.toReal_ofNat]
        exact lt_top_iff_ne_top.mpr hne
      exact hf₂ (memLp_of_integrable_of_memLp_l1FourierTransform μ hf₁ hhat)
    have htop2 : ∫⁻ x, ‖f x‖ₑ ^ (2 : ℝ) ∂μ = ⊤ := by
      by_contra hne
      have hmem : MemLp f 2 μ := by
        rw [memLp_iff_lintegral_rpow_eNorm_lt_top
          (by norm_num) ENNReal.ofNat_ne_top hf₁.aestronglyMeasurable, ENNReal.toReal_ofNat]
        exact lt_top_iff_ne_top.mpr hne
      exact hf₂ hmem
    rw [htop1, htop2]

end UniquenessAndL1Extension

/-! ### 2. Scaling, Functorial Transport, and Dual Automorphism Haar Modulus -/

section ScalingFunctorialAndModulus

/-- **Rescaling formula for `dualMeasure`**: for any nonzero `c : ℝ≥0`,
`dualMeasure (c • μ) = c⁻¹ • dualMeasure μ`. -/
theorem dualMeasure_smul {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] {c : ℝ≥0} (hc : c ≠ 0) :
    have _ : (c • μ).IsHaarMeasure := Measure.IsHaarMeasure.nnreal_smul μ hc
    have _ : (c • μ).Regular := Measure.Regular.smul ENNReal.coe_ne_top
    dualMeasure (c • μ) = c⁻¹ • dualMeasure μ := by
  intro _ _
  have _ : (c⁻¹ • dualMeasure μ).IsHaarMeasure :=
    Measure.IsHaarMeasure.nnreal_smul (dualMeasure μ) (inv_ne_zero hc)
  have _ : (c⁻¹ • dualMeasure μ).Regular := Measure.Regular.smul ENNReal.coe_ne_top
  refine (dualMeasure_unique (c • μ) (c⁻¹ • dualMeasure μ) fun f ↦ ?_).symm
  have hl1 : ∀ γ : PontryaginDual G,
      l1FourierTransform (c • μ) f γ = (c : ℂ) * l1FourierTransform μ f γ := fun γ ↦ by
    rw [l1FourierTransform_def, l1FourierTransform_def, integral_smul_nnreal_measure,
      NNReal.smul_def, Complex.real_smul]
  have hnorm_sq : ∀ γ : PontryaginDual G,
      ‖l1FourierTransform (c • μ) f γ‖ ^ 2 = (c : ℝ) ^ 2 * ‖l1FourierTransform μ f γ‖ ^ 2 :=
    fun γ ↦ by
      rw [hl1, norm_mul, mul_pow]
      congr 1
      rw [Complex.norm_real, Real.norm_of_nonneg c.coe_nonneg]
  simp_rw [hnorm_sq]
  rw [integral_smul_nnreal_measure, integral_const_mul, NNReal.smul_def,
    plancherel_norm_sq_eq μ f, integral_smul_nnreal_measure, NNReal.smul_def, NNReal.coe_inv]
  have hc_pos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hc)
  simp only [smul_eq_mul]
  field_simp [hc_pos.ne']

/-- **Functorial transport for `dualMeasure`**: for any topological group isomorphism
`e : G₁ ≃ₜ* G₂`, `dualMeasure (μ.map e) = (dualMeasure μ).map (PontryaginDual.congr e)`. -/
theorem dualMeasure_map_continuousMulEquiv {G₁ G₂ : Type*}
    [CommGroup G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [LocallyCompactSpace G₁] [T2Space G₁] [MeasurableSpace G₁] [BorelSpace G₁]
    [MeasurableSpace (PontryaginDual G₁)] [BorelSpace (PontryaginDual G₁)]
    [CommGroup G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [LocallyCompactSpace G₂] [T2Space G₂] [MeasurableSpace G₂] [BorelSpace G₂]
    [MeasurableSpace (PontryaginDual G₂)] [BorelSpace (PontryaginDual G₂)]
    (e : G₁ ≃ₜ* G₂) (μ : Measure G₁) [μ.IsHaarMeasure] [μ.Regular] :
    have _ : (μ.map e).IsHaarMeasure := e.isHaarMeasure_map μ
    have _ : (μ.map e).Regular := Measure.Regular.map e.toHomeomorph
    dualMeasure (μ.map e) = (dualMeasure μ).map (PontryaginDual.congr e) := by
  intro _ _
  have _ : ((dualMeasure μ).map (PontryaginDual.congr e)).IsHaarMeasure :=
    (PontryaginDual.congr e).isHaarMeasure_map (dualMeasure μ)
  have _ : ((dualMeasure μ).map (PontryaginDual.congr e)).Regular :=
    Measure.Regular.map (PontryaginDual.congr e).toHomeomorph
  refine (dualMeasure_unique (μ.map e) ((dualMeasure μ).map (PontryaginDual.congr e))
    fun f ↦ ?_).symm
  let g : C_c(G₁, ℂ) :=
    { toFun := f ∘ e
      continuous_toFun := f.continuous.comp e.continuous
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph e.toHomeomorph }
  have hl1 : ∀ γ₂ : PontryaginDual G₂,
      l1FourierTransform (μ.map e) f γ₂ =
        l1FourierTransform μ g ((PontryaginDual.congr e).symm γ₂) := fun γ₂ ↦ by
    rw [l1FourierTransform_def, l1FourierTransform_def]
    have hmp := integral_map (μ := μ) (map_continuous e).measurable.aemeasurable
      (f.continuous.mul (continuous_star.comp (continuous_subtypeVal.comp
        (map_continuous γ₂)))).aestronglyMeasurable
    refine hmp.trans (integral_congr_ae (.of_forall fun x₁ ↦ ?_))
    dsimp only [g, Function.comp_apply]
    rw [PontryaginDual.congr_symm_apply]
    rfl
  have hlhs :
      (∫ γ₂, ‖l1FourierTransform (μ.map e) f γ₂‖ ^ 2 ∂
        ((dualMeasure μ).map (PontryaginDual.congr e))) =
        ∫ γ₁, ‖l1FourierTransform μ g γ₁‖ ^ 2 ∂(dualMeasure μ) := by
    have hmp := integral_map (μ := dualMeasure μ)
      (map_continuous (PontryaginDual.congr e)).measurable.aemeasurable
      ((continuous_l1FourierTransform (f.integrable (μ := μ.map e))).norm.pow
        2).aestronglyMeasurable
    refine hmp.trans (integral_congr_ae (.of_forall fun γ₁ ↦ ?_))
    change ‖l1FourierTransform (μ.map e) f ((PontryaginDual.congr e) γ₁)‖ ^ 2 = _
    rw [hl1, (PontryaginDual.congr e).symm_apply_apply]
  have hrhs : ∫ x₂, ‖f x₂‖ ^ 2 ∂(μ.map e) = ∫ x₁, ‖g x₁‖ ^ 2 ∂μ := by
    exact integral_map (map_continuous e).measurable.aemeasurable
      (f.continuous.norm.pow 2).aestronglyMeasurable
  rw [hlhs, hrhs, plancherel_norm_sq_eq μ g]

/-- **Unconditional dual automorphism Haar modulus formula**: for any topological group
automorphism `α : G ≃ₜ* G` of a locally compact Hausdorff abelian group `G`,
`mulEquivHaarChar (PontryaginDual.congr α) = (mulEquivHaarChar α)⁻¹`. -/
theorem mulEquivHaarChar_congr {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    (α : G ≃ₜ* G) :
    mulEquivHaarChar (PontryaginDual.congr α) = (mulEquivHaarChar α)⁻¹ := by
  let μG : Measure G := Measure.haar
  let μDual : Measure (PontryaginDual G) := dualMeasure μG
  obtain ⟨g, hg_supp, _, hg_one⟩ := exists_continuous_nonneg_pos (1 : G)
  let f : C_c(G, ℂ) :=
    { toFun := fun x ↦ (g x : ℂ)
      continuous_toFun := Complex.continuous_ofReal.comp g.continuous
      hasCompactSupport' := hg_supp.comp_left Complex.ofReal_zero }
  let fα : C_c(G, ℂ) :=
    { toFun := fun x ↦ f (α x)
      continuous_toFun := f.continuous.comp α.continuous
      hasCompactSupport' := f.hasCompactSupport.comp_homeomorph α.toHomeomorph }
  let I : ℝ := ∫ x, ‖f x‖ ^ 2 ∂μG
  have hI_pos : 0 < I :=
    ((f.continuous.norm).pow 2).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      (HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx ↦
        subset_tsupport f (by simpa using hx))
      (fun _ ↦ sq_nonneg _) (x := (1 : G)) (by simp [f, hg_one])
  set δ : ℝ := (mulEquivHaarChar α : ℝ)
  let β := PontryaginDual.congr α
  set δDual : ℝ := (mulEquivHaarChar β : ℝ)
  have hδ_pos : 0 < δ := NNReal.coe_pos.mpr (mulEquivHaarChar_pos α)
  have hδDual_pos : 0 < δDual := NNReal.coe_pos.mpr (mulEquivHaarChar_pos β)
  have hfour_fα : ∀ γ : PontryaginDual G,
      l1FourierTransform μG fα γ = (δ⁻¹ : ℂ) * l1FourierTransform μG f (β γ) := fun γ ↦ by
    rw [l1FourierTransform_def, l1FourierTransform_def]
    have hpt : (fun x : G ↦ fα x * star (γ x : ℂ)) =
        fun x : G ↦ f (α x) * star ((β γ) (α x) : ℂ) := funext fun x ↦ by
      change f (α x) * star (γ x : ℂ) = f (α x) * star ((β γ) (α x) : ℂ)
      dsimp only [β]
      rw [PontryaginDual.congr_apply, α.symm_apply_apply]
    rw [hpt]
    simpa [δ, Complex.real_smul] using
      MeasureTheory.integral_comp_mulEquiv μG α (fun y ↦ f y * star ((β γ) y : ℂ))
  have hlhs : ∫ γ, ‖l1FourierTransform μG fα γ‖ ^ 2 ∂μDual = δ⁻¹ * I := by
    rw [plancherel_norm_sq_eq μG fα]
    change ∫ x, ‖f (α x)‖ ^ 2 ∂μG = δ⁻¹ * I
    simpa [I, δ, smul_eq_mul] using MeasureTheory.integral_comp_mulEquiv μG α (fun x ↦ ‖f x‖ ^ 2)
  have hrhs : ∫ γ, ‖l1FourierTransform μG fα γ‖ ^ 2 ∂μDual =
      (δ⁻¹) ^ 2 * δDual⁻¹ * I := by
    rw [show (fun γ : PontryaginDual G ↦ ‖l1FourierTransform μG fα γ‖ ^ 2) =
        fun γ ↦ (δ⁻¹) ^ 2 * ‖l1FourierTransform μG f (β γ)‖ ^ 2 by
      ext γ
      rw [hfour_fα γ, norm_mul, mul_pow]
      congr 1
      rw [← Complex.ofReal_inv, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hδ_pos.le)],
      integral_const_mul]
    have hch := MeasureTheory.integral_comp_mulEquiv μDual β
      (fun η : PontryaginDual G ↦ ‖l1FourierTransform μG f η‖ ^ 2)
    rw [smul_eq_mul, plancherel_norm_sq_eq μG f] at hch
    rw [hch]
    dsimp [I, δDual]
    ring
  have h1 : (δ⁻¹) ^ 2 * δDual⁻¹ = δ⁻¹ := mul_right_cancel₀ hI_pos.ne' (hrhs.symm.trans hlhs)
  have h3 : δDual = δ⁻¹ := by
    have hmul := congrArg (δ * δDual * ·) h1
    field_simp [hδ_pos.ne', hδDual_pos.ne'] at hmul
    exact eq_inv_of_mul_eq_one_right hmul.symm
  exact NNReal.coe_injective (by simpa [δDual, δ, NNReal.coe_inv] using h3)

end ScalingFunctorialAndModulus

/-! ### 3. Pontryagin–Plancherel Biduality -/

section Biduality

/-- **Pontryagin–Plancherel biduality**: the Plancherel dual of `dualMeasure μ` coincides with the
pushforward of `μ` along `PontryaginDual.evalEquiv G`. -/
theorem dualMeasure_dualMeasure {G : Type*} [CommGroup G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace (PontryaginDual G)] [BorelSpace (PontryaginDual G)]
    [MeasurableSpace (PontryaginDual (PontryaginDual G))]
    [BorelSpace (PontryaginDual (PontryaginDual G))]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.Regular] :
    dualMeasure (dualMeasure μ) = μ.map (evalEquiv G) := by
  let ν : Measure (PontryaginDual G) := dualMeasure μ
  have _ : (μ.map (evalEquiv G)).IsHaarMeasure := (evalEquiv G).isHaarMeasure_map μ
  have _ : (μ.map (evalEquiv G)).Regular := Measure.Regular.map (evalEquiv G).toHomeomorph
  have _ : μ.IsInvInvariant := Measure.IsHaarMeasure.isInvInvariant_of_regular μ
  refine (dualMeasure_unique ν (μ.map (evalEquiv G)) fun F ↦ ?_).symm
  let F₂ : MemLp (F : PontryaginDual G → ℂ) 2 ν :=
    F.continuous.memLp_of_hasCompactSupport F.hasCompactSupport
  let U : Lp (α := G) ℂ 2 μ := (plancherelEquiv μ).symm (F₂.toLp F)
  let u : G → ℂ := (U : G → ℂ)
  have hu₂ : MemLp u 2 μ := Lp.memLp U
  have hu_eq : hu₂.toLp u = U := Lp.ext hu₂.coeFn_toLp
  let v : G → ℂ := fun x ↦ l1FourierTransform ν F (evalEquiv G x⁻¹)
  have hv_cont : Continuous v :=
    (continuous_l1FourierTransform F.integrable).comp
      ((evalEquiv G).continuous.comp continuous_inv)
  have horth : ∀ a b : C_c(G, ℂ),
      ∫ x, convCc μ a (involutionCc b) x⁻¹ * v x ∂μ =
        ∫ x, convCc μ a (involutionCc b) x⁻¹ * u x ∂μ := fun a b ↦ by
    let c : C_c(G, ℂ) := convCc μ a (involutionCc b)
    let g : C_c(G, ℂ) := involutionCc c
    have hc_int : Integrable (c : G → ℂ) μ := c.integrable
    have hF_int : Integrable (F : PontryaginDual G → ℂ) ν := F.integrable
    have hlhs_inv : (∫ x, c x⁻¹ * v x ∂μ) = ∫ x, c x * l1FourierTransform ν F (evalEquiv G x) ∂μ :=
      (integral_inv_eq_self (fun x ↦ c x⁻¹ * v x) μ).symm.trans <|
        integral_congr_ae (.of_forall fun x ↦ by simp [v])
    have hv_char : ∀ x : G, l1FourierTransform ν F (evalEquiv G x) = ∫ γ, F γ * (γ x⁻¹ : ℂ) ∂ν :=
      fun x ↦ by
        rw [l1FourierTransform_def]
        refine integral_congr_ae (.of_forall fun γ ↦ ?_)
        dsimp only; congr 1
        rw [evalEquiv_apply, show (γ x⁻¹ : Circle) = (γ x)⁻¹ from map_inv γ x,
          Circle.coe_inv_eq_conj, RCLike.star_def]
    have hfub := integral_fourierTransform_mul_eq_integral_mul_fourierTransform_inv
      (μ := μ) (ν := ν) hc_int hF_int
    have hfl_eq : ∀ γ : PontryaginDual G,
        fourierTransform μ c γ⁻¹ = l1FourierTransform μ c γ := fun γ ↦ by
      rw [fourierTransform_def, l1FourierTransform_def]
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      dsimp only; congr 1
      rw [show (γ⁻¹ x : Circle) = (γ x)⁻¹ from rfl, Circle.coe_inv_eq_conj, RCLike.star_def]
    simp_rw [hfl_eq] at hfub
    have hlhs_eq : (∫ x, c x⁻¹ * v x ∂μ) = ∫ γ, F γ * l1FourierTransform μ c γ ∂ν := by
      rw [hlhs_inv]
      simp_rw [hv_char]
      exact hfub.symm
    let g₂ : MemLp (g : G → ℂ) 2 μ := g.continuous.memLp_of_hasCompactSupport g.hasCompactSupport
    have hinner := (plancherelEquiv μ).inner_map_map (g₂.toLp g) U
    have hinner_l : ⟪plancherelEquiv μ (g₂.toLp g), plancherelEquiv μ U⟫_ℂ =
        ∫ γ, F γ * l1FourierTransform μ c γ ∂ν := by
      rw [L2.inner_def, plancherelEquiv_coe_cc μ g,
        show plancherelEquiv μ U = F₂.toLp F from LinearIsometryEquiv.apply_symm_apply _ _]
      refine integral_congr_ae ?_
      filter_upwards [(memLp_l1FourierTransform μ g).coeFn_toLp, F₂.coeFn_toLp] with γ hγ₁ hγ₂
      rw [hγ₁, hγ₂, RCLike.inner_apply, l1FourierTransform_involutionCc μ c γ,
        ← RCLike.star_def, star_star]
    have hinner_r : ⟪g₂.toLp g, U⟫_ℂ = ∫ x, c x⁻¹ * u x ∂μ := by
      rw [L2.inner_def]
      conv_lhs => rw [← hu_eq]
      refine integral_congr_ae ?_
      filter_upwards [g₂.coeFn_toLp, hu₂.coeFn_toLp] with x hx₁ hx₂
      rw [hx₁, hx₂, RCLike.inner_apply, mul_comm]
      change star (g x) * u x = c x⁻¹ * u x
      rw [involutionCc_apply c x, star_star]
    rw [hinner_l, hinner_r] at hinner
    exact hlhs_eq.trans hinner
  have hzero_test : ∀ ψ : C_c(G, ℂ), ∫ x, (ψ : G → ℂ) x * (v x - u x) ∂μ = 0 := fun ψ ↦
    integral_mul_sub_eq_zero_of_orthogonal_convCc μ hv_cont.locallyIntegrable hu₂ horth ψ
  let u_sq : G → ℂ := fun x ↦ ((‖u x‖ ^ 2 : ℝ) : ℂ)
  have hu_sq_int : Integrable u_sq μ := by
    have hnorm := (memLp_two_iff_integrable_sq_norm hu₂.aestronglyMeasurable).mp hu₂
    exact (Complex.ofRealCLM.integrable_comp hnorm).congr (.of_forall fun x ↦ rfl)
  obtain ⟨H₁, hH₁_sig, huH₁⟩ := hu_sq_int.exists_openSubgroup_isSigmaCompact_ae_eq_zero
  have hloc : LocallyIntegrable (fun x ↦ v x - u x) μ :=
    hv_cont.locallyIntegrable.sub (hu₂.locallyIntegrable (by norm_num))
  have hv_zero_compl : ∀ x ∈ (H₁ : Set G)ᶜ, v x = 0 := fun x hx ↦ by
    have hW_open : IsOpen (H₁ : Set G)ᶜ := H₁.isClosed.isOpen_compl
    obtain ⟨K, hK_comp, hK_mem, hK_sub⟩ := exists_compact_subset hW_open hx
    have hsub_ae : (fun y ↦ v y - u y) =ᵐ[μ.restrict K] 0 :=
      ae_restrict_eq_zero_of_forall_integral_mul_eq_zero hloc
        (fun ψ hψc hψs ↦ hzero_test ⟨⟨ψ, hψc⟩, hψs⟩) hK_comp
    have hu_K : u =ᵐ[μ.restrict K] 0 := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hK_sub huH₁] with y hy
      simpa [u_sq, sq_eq_zero_iff] using hy
    have hv_K : v =ᵐ[μ.restrict K] 0 := by
      filter_upwards [hsub_ae, hu_K] with y h1 h2
      simpa [h2] using h1
    by_contra hvx
    have hV_open : IsOpen (interior K ∩ {y : G | v y ≠ 0}) :=
      isOpen_interior.inter (isOpen_ne_fun hv_cont continuous_const)
    have hV_ne : (interior K ∩ {y : G | v y ≠ 0}).Nonempty := ⟨x, hK_mem, hvx⟩
    have hV_pos : 0 < μ (interior K ∩ {y : G | v y ≠ 0}) := hV_open.measure_pos μ hV_ne
    have hV_zero : μ (interior K ∩ {y : G | v y ≠ 0}) = 0 := by
      have hsub_int : interior K ∩ {y : G | v y ≠ 0} ⊆ K ∩ {y : G | v y ≠ 0} :=
        Set.inter_subset_inter_left _ interior_subset
      have hK_zero : μ (K ∩ {y : G | v y ≠ 0}) = 0 := by
        rw [Set.inter_comm K,
          ← Measure.restrict_apply₀' hK_comp.isClosed.measurableSet.nullMeasurableSet]
        exact ae_iff.mp hv_K
      exact measure_mono_null hsub_int hK_zero
    exact hV_pos.ne' hV_zero
  have hSc : (fun x ↦ v x - u x) =ᵐ[μ.restrict (H₁ : Set G)ᶜ] 0 := by
    have hu_c : u =ᵐ[μ.restrict (H₁ : Set G)ᶜ] 0 := by
      filter_upwards [huH₁] with x hx
      simpa [u_sq, sq_eq_zero_iff] using hx
    filter_upwards [ae_restrict_mem H₁.isClosed.isOpen_compl.measurableSet, hu_c] with x hx hux
    simp [hv_zero_compl x hx, hux]
  have hvu : v =ᵐ[μ] u := by
    have hdiff := ae_eq_zero_of_forall_integral_mul_eq_zero_of_isSigmaCompact_support
      hloc hH₁_sig hSc fun ψ hψc hψs ↦ hzero_test ⟨⟨ψ, hψc⟩, hψs⟩
    exact hdiff.mono fun x hx ↦ sub_eq_zero.mp hx
  have hlhs_map :
      (∫ Φ, ‖l1FourierTransform ν F Φ‖ ^ 2 ∂(μ.map (evalEquiv G))) =
        ∫ x, ‖v x‖ ^ 2 ∂μ := by
    have hmp := integral_map (μ := μ) (map_continuous (evalEquiv G)).measurable.aemeasurable
      ((continuous_l1FourierTransform (F.integrable (μ := ν))).norm.pow 2).aestronglyMeasurable
    have hinv := integral_inv_eq_self (fun x ↦ ‖l1FourierTransform ν F (evalEquiv G x)‖ ^ 2) μ
    refine hmp.trans (hinv.symm.trans (integral_congr_ae (.of_forall fun x ↦ ?_)))
    simp [v]
  have huv_int : ∫ x, ‖v x‖ ^ 2 ∂μ = ∫ x, ‖u x‖ ^ 2 ∂μ :=
    integral_congr_ae (hvu.mono fun x hx ↦ by simp [hx])
  have hu_norm : ∫ x, ‖u x‖ ^ 2 ∂μ = ‖U‖ ^ 2 := by
    rw [← hu_eq, norm_sq_toLp_eq_integral hu₂]
  have hU_norm : ‖U‖ ^ 2 = ‖F₂.toLp F‖ ^ 2 := by
    dsimp only [U]
    rw [(plancherelEquiv μ).symm.norm_map]
  rw [hlhs_map, huv_int, hu_norm, hU_norm, norm_sq_toLp_eq_integral F₂]

end Biduality

/-! ### 4. Canonical Euclidean Plancherel Pair -/

section Euclidean

open scoped FourierTransform RealInnerProductSpace

private noncomputable def transportLpEquiv {α₀ α₁ β₀ β₁ : Type*}
    [MeasurableSpace α₀] [MeasurableSpace α₁] [MeasurableSpace β₀] [MeasurableSpace β₁]
    {μ₀ : Measure α₀} {μ₁ : Measure α₁} {ν₀ : Measure β₀} {ν₁ : Measure β₁}
    (eα : α₀ ≃ᵐ α₁) (heα : MeasurePreserving eα μ₀ μ₁)
    (eβ : β₀ ≃ᵐ β₁) (heβ : MeasurePreserving eβ ν₀ ν₁)
    (ℱ₀ : Lp (α := α₀) ℂ 2 μ₀ ≃ₗᵢ[ℂ] Lp (α := β₀) ℂ 2 ν₀) :
    Lp (α := α₁) ℂ 2 μ₁ ≃ₗᵢ[ℂ] Lp (α := β₁) ℂ 2 ν₁ :=
  ((Lp.compMeasurePreservingₗᵢEquiv ℂ heα (heα.symm eα) (.of_forall eα.apply_symm_apply)).trans
    ℱ₀).trans
    (Lp.compMeasurePreservingₗᵢEquiv ℂ (heβ.symm eβ) heβ (.of_forall eβ.symm_apply_apply))

private theorem transportLpEquiv_toLp_ae {α₀ α₁ β₀ β₁ : Type*}
    [MeasurableSpace α₀] [MeasurableSpace α₁] [MeasurableSpace β₀] [MeasurableSpace β₁]
    {μ₀ : Measure α₀} {μ₁ : Measure α₁} {ν₀ : Measure β₀} {ν₁ : Measure β₁}
    (eα : α₀ ≃ᵐ α₁) (heα : MeasurePreserving eα μ₀ μ₁)
    (eβ : β₀ ≃ᵐ β₁) (heβ : MeasurePreserving eβ ν₀ ν₁)
    (ℱ₀ : Lp (α := α₀) ℂ 2 μ₀ ≃ₗᵢ[ℂ] Lp (α := β₀) ℂ 2 ν₀)
    {f₁ : α₁ → ℂ} (hf₁₂ : MemLp f₁ 2 μ₁) {g₀ : β₀ → ℂ}
    (hℱ₀ : (⇑(ℱ₀ ((hf₁₂.comp_measurePreserving heα).toLp (f₁ ∘ eα))) : β₀ → ℂ) =ᵐ[ν₀] g₀) :
    (⇑(transportLpEquiv eα heα eβ heβ ℱ₀ (hf₁₂.toLp f₁)) : β₁ → ℂ) =ᵐ[ν₁]
      fun y ↦ g₀ (eβ.symm y) := by
  have hu₁ : Lp.compMeasurePreservingₗᵢEquiv ℂ heα (heα.symm eα)
      (.of_forall eα.apply_symm_apply) (hf₁₂.toLp f₁) =
      (hf₁₂.comp_measurePreserving heα).toLp (f₁ ∘ eα) := Lp.ext <| by
    filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ heα (heα.symm eα)
        (.of_forall eα.apply_symm_apply) (hf₁₂.toLp f₁),
      heα.quasiMeasurePreserving.ae_eq_comp hf₁₂.coeFn_toLp,
      (hf₁₂.comp_measurePreserving heα).coeFn_toLp] with x h1 h2 h3
    exact (h1.trans h2).trans h3.symm
  dsimp only [transportLpEquiv]
  rw [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply, hu₁]
  filter_upwards [Lp.coeFn_compMeasurePreservingₗᵢEquiv ℂ (heβ.symm eβ) heβ
      (.of_forall eβ.symm_apply_apply)
      (ℱ₀ ((hf₁₂.comp_measurePreserving heα).toLp (f₁ ∘ eα))),
    (heβ.symm eβ).quasiMeasurePreserving.ae_eq_comp hℱ₀] with y h1 h2
  exact h1.trans h2

/-- Pushing forward an additive Haar measure along `Homeomorph.ofAdd` yields a left Haar
measure. -/
theorem isHaarMeasure_map_ofAdd {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    [IsTopologicalAddGroup A] [T2Space A] [MeasurableSpace A] [BorelSpace A]
    [MeasurableSpace (Multiplicative A)] [BorelSpace (Multiplicative A)]
    (μ : Measure A) [μ.IsAddHaarMeasure] :
    (μ.map (Homeomorph.ofAdd (X := A))).IsHaarMeasure where
  lt_top_of_isCompact K hK := by
    have _ : T2Space (Multiplicative A) := (Homeomorph.ofAdd (X := A)).t2Space
    rw [Measure.map_apply (Homeomorph.ofAdd (X := A)).continuous.measurable hK.measurableSet]
    exact ((Homeomorph.ofAdd (X := A)).isCompact_preimage.mpr hK).measure_lt_top
  open_pos U hU hne := by
    obtain ⟨x, hx⟩ := hne
    rw [Measure.map_apply (Homeomorph.ofAdd (X := A)).continuous.measurable hU.measurableSet]
    exact (hU.preimage (Homeomorph.ofAdd (X := A)).continuous).measure_ne_zero μ
      ⟨Multiplicative.toAdd x, hx⟩
  map_mul_left_eq_self x := by
    rw [Measure.map_map (by fun_prop : Measurable (fun y : Multiplicative A ↦ x * y))
      (Homeomorph.ofAdd (X := A)).continuous.measurable,
      show ((fun y : Multiplicative A ↦ x * y) ∘ Homeomorph.ofAdd (X := A)) =
        Homeomorph.ofAdd (X := A) ∘ (fun a : A ↦ Multiplicative.toAdd x + a) from rfl,
      ← Measure.map_map (Homeomorph.ofAdd (X := A)).continuous.measurable
        (by fun_prop : Measurable (fun a : A ↦ Multiplicative.toAdd x + a)), map_add_left_eq_self]

/-- **Euclidean Plancherel dual measure**: on `Multiplicative (Fin n → ℝ)` equipped with pushed
Lebesgue measure `volume`, `dualMeasure volume = volume.map (PontryaginDual.piRealMulEquiv n)`. -/
theorem dualMeasure_multiplicative_pi_real (n : ℕ) :
    let _ : MeasurableSpace (Multiplicative (Fin n → ℝ)) := borel _
    have _ : BorelSpace (Multiplicative (Fin n → ℝ)) := ⟨rfl⟩
    let _ : MeasureSpace (Multiplicative (Fin n → ℝ)) :=
      ⟨(volume : Measure (Fin n → ℝ)).map Homeomorph.ofAdd⟩
    let _ : MeasurableSpace (PontryaginDual (Multiplicative (Fin n → ℝ))) := borel _
    have _ : BorelSpace (PontryaginDual (Multiplicative (Fin n → ℝ))) := ⟨rfl⟩
    have _ : (volume : Measure (Multiplicative (Fin n → ℝ))).IsHaarMeasure :=
      isHaarMeasure_map_ofAdd (volume : Measure (Fin n → ℝ))
    have _ : (volume : Measure (Multiplicative (Fin n → ℝ))).Regular :=
      Measure.Regular.map (Homeomorph.ofAdd (X := Fin n → ℝ))
    dualMeasure (volume : Measure (Multiplicative (Fin n → ℝ))) =
      (volume : Measure (Multiplicative (Fin n → ℝ))).map (PontryaginDual.piRealMulEquiv n) := by
  intro _ _ _ _ _ _ _
  have _ : ((volume : Measure (Multiplicative (Fin n → ℝ))).map
      (PontryaginDual.piRealMulEquiv n)).IsHaarMeasure :=
    (PontryaginDual.piRealMulEquiv n).isHaarMeasure_map _
  have _ : ((volume : Measure (Multiplicative (Fin n → ℝ))).map
      (PontryaginDual.piRealMulEquiv n)).Regular :=
    Measure.Regular.map (PontryaginDual.piRealMulEquiv n).toHomeomorph
  let E := EuclideanSpace ℝ (Fin n)
  let π := PontryaginDual.piRealMulEquiv n
  let eE := (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.trans
    (Homeomorph.ofAdd (X := Fin n → ℝ)).toMeasurableEquiv
  have heE_mp : MeasurePreserving eE volume
      (volume : Measure (Multiplicative (Fin n → ℝ))) :=
    ((Homeomorph.ofAdd (X := Fin n → ℝ)).toMeasurableEquiv.measurable.measurePreserving _).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin n))
  let eDual := eE.trans π.toHomeomorph.toMeasurableEquiv
  have heDual_mp : MeasurePreserving eDual volume
      ((volume : Measure (Multiplicative (Fin n → ℝ))).map π) :=
    (π.toHomeomorph.toMeasurableEquiv.measurable.measurePreserving _).comp heE_mp
  refine (dualMeasure_eq_of_isometry_cc
    (volume : Measure (Multiplicative (Fin n → ℝ)))
    ((volume : Measure (Multiplicative (Fin n → ℝ))).map (PontryaginDual.piRealMulEquiv n))
    (transportLpEquiv eE heE_mp eDual heDual_mp
      (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ)).toLinearIsometry ?_).symm
  intro f
  have hf₁ : Integrable (f : Multiplicative (Fin n → ℝ) → ℂ)
      (volume : Measure (Multiplicative (Fin n → ℝ))) := f.integrable
  have hf₂ : MemLp (f : Multiplicative (Fin n → ℝ) → ℂ) 2
      (volume : Measure (Multiplicative (Fin n → ℝ))) :=
    f.continuous.memLp_of_hasCompactSupport f.hasCompactSupport
  filter_upwards [transportLpEquiv_toLp_ae eE heE_mp eDual heDual_mp
    (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ) hf₂
    (((heE_mp.integrable_comp_emb eE.measurableEmbedding).mpr hf₁).coeFn_fourier_toLp
      (hf₂.comp_measurePreserving heE_mp))] with γ hγ
  change (⇑(transportLpEquiv eE heE_mp eDual heDual_mp
    (MeasureTheory.Lp.fourierTransformₗᵢ E ℂ) (hf₂.toLp (f : Multiplicative (Fin n → ℝ) → ℂ))) :
      PontryaginDual (Multiplicative (Fin n → ℝ)) → ℂ) γ = _
  rw [hγ]
  set ξ := π.symm γ
  rw [show eDual.symm γ = WithLp.toLp 2 (Multiplicative.toAdd ξ) from rfl, Real.fourier_eq,
    l1FourierTransform_def,
    ← heE_mp.integral_comp eE.measurableEmbedding (fun x ↦ f x * star (γ x : ℂ))]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  change (Real.fourierChar (-⟪v, WithLp.toLp 2 (Multiplicative.toAdd ξ)⟫_ℝ) : ℂ) * f (eE v) = _
  rw [mul_comm, ← π.apply_symm_apply γ]
  congr 1
  rw [PontryaginDual.piRealMulEquiv_apply, AddCircle.toCircle_apply_mk, div_one,
    Real.fourierChar_apply, Circle.coe_exp]
  change _ = (starRingEnd ℂ) _
  rw [← Complex.exp_conj]
  congr 1
  rw [show ⟪v, WithLp.toLp 2 (Multiplicative.toAdd ξ)⟫_ℝ =
      ∑ i : Fin n, Multiplicative.toAdd ξ i * Multiplicative.toAdd (eE v) i by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ rfl]
  simp only [_root_.map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

end Euclidean

end PontryaginDual
