module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Probability.FunctionalLimit.Donsker
public import PaperLib.Probability.SpinGlassConformalKPZ.LatticeInterfaces

import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! # Rohde–Schramm $\mathrm{SLE}_\kappa$ Phases, Beffara Dimension, and Smirnov Scaling Limits
This module formalizes the Rohde–Schramm curve-generation, topological phase transition, LSW
locality, and Beffara Hausdorff dimension theory for chordal $\mathrm{SLE}_\kappa$, together with
Smirnov's conformal invariance theorems for critical triangular site percolation ($\mathrm{SLE}_6$)
and critical planar Dobrushin Ising domain walls ($\mathrm{SLE}_3$):
1. **Under standard Lean axioms, trace, phase, locality, and transported curve-law
   infrastructure**: Beffara dimension
   `beffaraDimension`, chordal Bessel phase windows on `ChordalLoewner.chordalBesselDim`, the
   deterministic $\kappa = 0$ vertical slit trace `sleZeroVerticalSlitTrace` (simple with Hausdorff
   dimension $1$), `IsRohdeSchrammTrace` with uniqueness `eqOn_Ici_of_isRohdeSchrammTrace`, the
   mutually exclusive topological regimes `IsSimpleSLETrace`, `IsSelfTouchingSLETrace`, and
   `IsSpaceFillingSLETrace`, stopped hull hitting times `sleHullHittingTime` / `stoppedSLEHull` and
   `HasSLELocalityProperty`, compactified `transportedSLECurve` and `IsChordalSLECurveLaw`, plus
   base cases under standard Lean axioms and sharpness counterexamples for all three pillars.
2. **Canonical proved megatheorems**: `rohde_schramm_beffara`, `smirnov_percolation_sle6`, and
   `smirnov_ising_sle3`.
3. **Standard `@[megatheorem_corollary]` consequences**: $\kappa = 6$ locality characterization,
   realization of `IsChordalSLECurveLaw` via `gluedWienerProcess` and scaling limits, continuum
   $\mathrm{SLE}_3$ simplicity, boundary avoidance, and $11/8$ Hausdorff dimension, continuum
   $\mathrm{SLE}_6$ self-touching, boundary touching, zero area, and $7/4$ Hausdorff dimension,
   space-filling closure coverage for $\kappa \ge 8$, and Cardy triangle map evaluations (including
   $1/2$ on conformally symmetric quads).

## Main declarations
* **Beffara dimension & Bessel windows**: `beffaraDimension`, `beffaraDimension_zero`,
  `beffaraDimension_three`, `beffaraDimension_six`, `beffaraDimension_of_ge_eight`,
  `two_le_chordalBesselDim_iff`, `chordalBesselDim_mem_Ioo_iff`,
  `chordalBesselDim_le_three_halves_iff`.
* **Trace, phases, locality, and curve laws**: `sleZeroVerticalSlitTrace`,
  `dimH_sleZeroVerticalSlitTrace`, `IsRohdeSchrammTrace`, `eqOn_Ici_of_isRohdeSchrammTrace`,
  `not_isRohdeSchrammTrace_const`, `IsSimpleSLETrace`, `IsSelfTouchingSLETrace`,
  `IsSpaceFillingSLETrace`, `isSimpleSLETrace_sleZeroVerticalSlitTrace`,
  `not_isSimpleSLETrace_const`, `not_isSelfTouchingSLETrace_of_isSimpleSLETrace`,
  `not_isSpaceFillingSLETrace_of_isSelfTouchingSLETrace`, `sleHullHittingTime`, `stoppedSLEHull`,
  `HasBoundaryHydrodynamicMap`, `hasBoundaryHydrodynamicMap_empty_id`,
  `not_hasBoundaryHydrodynamicMap_empty_jump`, `centeredHydrodynamicMap`,
  `sleLocalityImageBoundary`, `HasSLELocalityProperty`, `not_hasSLELocalityProperty_nonpos`,
  `transportedSLECurve`, `continuousOn_transportedSLECurve`, `range_transportedSLECurve`,
  `IsChordalSLECurveLaw`, `not_isChordalSLECurveLaw_nonpos`, `not_isChordalSLECurveLaw_same`.
* **Base cases (under standard Lean axioms) & sharpness**: `unitDisc_gluedWiener_sle_wellPosedness`,
  `cardyTriangleMap_eq_id_on_equilateralTriangle`,
  `not_tendsto_allMinus_crossingProb_cardyQuadCrossingLimit_unitDisc`,
  `integral_polygonalWalkCurve_dobrushinIsingMeasure_zero`,
  `polygonalWalkCurve_ising_two_site_endpoints`,
  `isPercolationExplorationInterface_unitDisc_allTrue`,
  `isIsingDomainWallInterface_unitDisc_allTrue`, `isIsingDomainWallInterface_unitDisc_allFalse`,
  `isIsingDomainWallInterface_checkerboard_revisit`.
* **Megatheorems**: `rohde_schramm_beffara`, `smirnov_percolation_sle6`, `smirnov_ising_sle3`.
* **Corollaries (`@[megatheorem_corollary]`)**: `rohde_schramm_locality_six`,
  `rohde_schramm_not_locality_of_ne_six`, `exists_isChordalSLECurveLaw_of_rohde_schramm_beffara`,
  `exists_isChordalSLECurveLaw_unitDisc`, `exists_percolation_chordalSLECurveLaw`,
  `exists_ising_chordalSLECurveLaw`, `IsChordalSLECurveLaw.ae_injOn_of_three`,
  `IsChordalSLECurveLaw.ae_inter_frontier_of_three`, `IsChordalSLECurveLaw.ae_dimH_of_three`,
  `IsChordalSLECurveLaw.ae_not_injOn_of_six`, `IsChordalSLECurveLaw.ae_touches_boundary_of_six`,
  `IsChordalSLECurveLaw.ae_volume_inter_zero_of_six`, `IsChordalSLECurveLaw.ae_dimH_inter_of_six`,
  `IsChordalSLECurveLaw.ae_dimH_of_six`, `IsChordalSLECurveLaw.ae_volume_zero_of_six`,
  `IsChordalSLECurveLaw.ae_image_eq_closure_of_ge_eight`, `cardyTriangleMap_eval_fourth`,
  `cardyTriangleMap_eval_eq_half_of_symmetric`,
  `tendsto_percolation_crossingProb_half_of_symmetric`. -/

@[expose] public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open scoped ENNReal NNReal

namespace ProbabilityTheory

/-! ### Section 1: standard Lean axioms Trace, Phase, Locality, Curve-Law APIs, Base Cases, &
Sharpness -/

section BeffaraAndBessel

/-- Beffara Hausdorff dimension $d_{\mathrm{SLE}}(\kappa) = \min(1 + \kappa / 8, 2)$ of the chordal
$\mathrm{SLE}_\kappa$ trace. -/
def beffaraDimension (κ : ℝ) : ℝ := min (1 + κ / 8) 2

theorem beffaraDimension_def (κ : ℝ) : beffaraDimension κ = min (1 + κ / 8) 2 := rfl

@[simp, grind =]
theorem beffaraDimension_zero : beffaraDimension 0 = 1 := by
  rw [beffaraDimension_def]; norm_num

@[simp, grind =]
theorem beffaraDimension_three : beffaraDimension 3 = 11 / 8 := by
  rw [beffaraDimension_def]; norm_num

@[simp, grind =]
theorem beffaraDimension_six : beffaraDimension 6 = 7 / 4 := by
  rw [beffaraDimension_def]; norm_num

/-- In the space-filling regime $\kappa \ge 8$, the Beffara dimension saturates at $2$. -/
theorem beffaraDimension_of_ge_eight {κ : ℝ} (hκ : 8 ≤ κ) : beffaraDimension κ = 2 := by
  rw [beffaraDimension_def]; exact min_eq_right (by linarith)

/-- Simple-curve Bessel threshold: for $\kappa > 0$, `2 ≤ chordalBesselDim κ` iff `κ ≤ 4`. -/
theorem two_le_chordalBesselDim_iff {κ : ℝ} (hκ : 0 < κ) :
    2 ≤ chordalBesselDim κ ↔ κ ≤ 4 := by
  rw [chordalBesselDim_def, ← sub_le_iff_le_add', show (2 : ℝ) - 1 = 1 by norm_num, one_le_div hκ]

/-- Self-touching Bessel window: for $\kappa > 0$, `chordalBesselDim κ ∈ (3 / 2, 2)` iff `κ ∈ (4,
8)`. -/
theorem chordalBesselDim_mem_Ioo_iff {κ : ℝ} (hκ : 0 < κ) :
    chordalBesselDim κ ∈ Ioo (3 / 2) 2 ↔ κ ∈ Ioo 4 8 := by
  simp only [chordalBesselDim_def, mem_Ioo]
  refine ⟨fun ⟨h1, h2⟩ ↦ ⟨(div_lt_one hκ).mp (by linarith), ?_⟩, fun ⟨h4, h8⟩ ↦ ?_⟩
  · have hgt : (1 / 2 : ℝ) < 4 / κ := by linarith
    rw [div_lt_div_iff₀ zero_lt_two hκ] at hgt; linarith
  · have hgt : (1 / 2 : ℝ) < 4 / κ := by rw [div_lt_div_iff₀ zero_lt_two hκ]; linarith
    exact ⟨by linarith, by linarith [(div_lt_one hκ).mpr h4]⟩

/-- Space-filling Bessel threshold: for $\kappa > 0$, `chordalBesselDim κ ≤ 3 / 2` iff `8 ≤ κ`. -/
theorem chordalBesselDim_le_three_halves_iff {κ : ℝ} (hκ : 0 < κ) :
    chordalBesselDim κ ≤ 3 / 2 ↔ 8 ≤ κ := by
  rw [chordalBesselDim_def, add_comm, ← le_sub_iff_add_le,
    show (3 / 2 : ℝ) - 1 = 1 / 2 by norm_num, div_le_div_iff₀ hκ zero_lt_two]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end BeffaraAndBessel

section TracePhaseLocality

/-- Deterministic $\kappa = 0$ chordal Loewner vertical-slit trace
$\gamma_0(t) = i \cdot (2 \sqrt{t})$. -/
def sleZeroVerticalSlitTrace (t : ℝ) : ℂ := Complex.I * ((2 * Real.sqrt t : ℝ) : ℂ)

theorem sleZeroVerticalSlitTrace_def (t : ℝ) :
    sleZeroVerticalSlitTrace t = Complex.I * ((2 * Real.sqrt t : ℝ) : ℂ) := rfl

@[simp, grind =]
theorem sleZeroVerticalSlitTrace_zero : sleZeroVerticalSlitTrace 0 = 0 := by
  simp [sleZeroVerticalSlitTrace_def]

@[simp, grind =]
theorem re_sleZeroVerticalSlitTrace (t : ℝ) : (sleZeroVerticalSlitTrace t).re = 0 := by
  simp [sleZeroVerticalSlitTrace_def]

@[simp, grind =]
theorem im_sleZeroVerticalSlitTrace (t : ℝ) :
    (sleZeroVerticalSlitTrace t).im = 2 * Real.sqrt t := by
  simp [sleZeroVerticalSlitTrace_def]

/-- The $\kappa = 0$ vertical-slit trace is injective on $[0, \infty)$. -/
theorem injOn_sleZeroVerticalSlitTrace : InjOn sleZeroVerticalSlitTrace (Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ heq
  have him : 2 * Real.sqrt t₁ = 2 * Real.sqrt t₂ := by simpa using congrArg Complex.im heq
  exact (Real.sqrt_inj ht₁ ht₂).mp (by linarith)

/-- Base case ($\kappa = 0$): the vertical-slit trace has Hausdorff dimension
$1 = d_{\mathrm{SLE}}(0)$. -/
theorem dimH_sleZeroVerticalSlitTrace :
    dimH (sleZeroVerticalSlitTrace '' Ici 0) = ENNReal.ofReal (beffaraDimension 0) := by
  have hiso : Isometry (fun y : ℝ ↦ Complex.I * (y : ℂ)) :=
    isometry_iff_dist_eq.mpr fun x y ↦ by
      rw [Complex.dist_eq, ← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs, Real.dist_eq]
  have himg : sleZeroVerticalSlitTrace '' Ici 0 = (fun y : ℝ ↦ Complex.I * (y : ℂ)) '' Ici 0 := by
    ext z; simp only [mem_image, mem_Ici, sleZeroVerticalSlitTrace_def]
    refine ⟨fun ⟨t, _, ht⟩ ↦ ⟨2 * Real.sqrt t, by positivity, ht⟩, fun ⟨y, hy, hz⟩ ↦ ?_⟩
    refine ⟨(y / 2) ^ 2, sq_nonneg _, ?_⟩
    rw [Real.sqrt_sq (by linarith), show 2 * (y / 2) = y by ring]; exact hz
  have hIci : dimH (Ici (0 : ℝ)) = 1 := by
    have hne : (interior (Ici (0 : ℝ))).Nonempty := ⟨1, by rw [interior_Ici]; norm_num⟩
    simpa [Module.finrank_self] using Real.dimH_of_nonempty_interior hne
  rw [himg, hiso.dimH_image, hIci, beffaraDimension_zero, ENNReal.ofReal_one]

private lemma volume_eq_zero_of_dimH_lt_two {s : Set ℂ} (h : dimH s < 2) : volume s = 0 := by
  have hd : dimH (Complex.equivRealProdCLM '' s) < (2 : NNReal) :=
    lt_of_le_of_lt Complex.equivRealProdCLM.differentiable.differentiableOn.dimH_image_le
      (by simpa using h)
  have hμ : (volume : Measure (ℝ × ℝ)) (Complex.equivRealProdCLM '' s) = 0 := by
    rw [← hausdorffMeasure_prod_real]; exact_mod_cast hausdorffMeasure_of_dimH_lt hd
  exact measure_mono_null (fun z hz ↦ (⟨z, hz, rfl⟩ :
      z ∈ Complex.measurableEquivRealProd ⁻¹' (Complex.equivRealProdCLM '' s)))
    ((Complex.volume_preserving_equiv_real_prod.measure_preimage
      (NullMeasurableSet.of_null hμ)).trans hμ)

private lemma dimH_realAxis : dimH ({z : ℂ | z.im = 0} : Set ℂ) = 1 := by
  have heq : ({z : ℂ | z.im = 0} : Set ℂ) = range (fun x : ℝ ↦ (x : ℂ)) := by
    ext z; simp [Complex.ext_iff, eq_comm]
  rw [heq, ← image_univ, Complex.isometry_ofReal.dimH_image, Real.dimH_univ]

/-- Rohde–Schramm curve-generation predicate for a chordal Loewner chain $(g_t)_{t \ge 0}$ and hull
family $(K_t)_{t \ge 0}$ driven by $W : \mathbb{R} \to \mathbb{R}$. -/
def IsRohdeSchrammTrace (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (K : ℝ≥0 → Set ℂ) (γ : ℝ → ℂ) : Prop :=
  IsChordalLoewnerChain W g ∧ (∀ t : ℝ≥0, K t = chordalLoewnerHull W g t) ∧
    (∃ f : ℝ → ℂ → ℂ, ∀ t : ℝ≥0, DifferentiableOn ℂ (f t) upperHalfPlaneSet ∧
      BijOn (f t) upperHalfPlaneSet (hullComplement (K t)) ∧
      EqOn (g t ∘ f t) id upperHalfPlaneSet ∧
      EqOn (f t ∘ g t) id (hullComplement (K t)) ∧
      Tendsto (fun y : ℝ ↦ f t ((W t : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 (γ t))) ∧
    MapsTo γ (Ici 0) {z : ℂ | 0 ≤ z.im} ∧ ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧
    Tendsto (fun t : ℝ ↦ ‖γ t‖) atTop atTop ∧
    ∀ t : ℝ≥0, hullComplement (K t) ⊆ upperHalfPlaneSet \ (γ '' Icc 0 (t : ℝ)) ∧
      IsConnected (hullComplement (K t)) ∧ ¬ Bornology.IsBounded (hullComplement (K t)) ∧
      ∀ U : Set ℂ, IsPreconnected U → U ⊆ upperHalfPlaneSet \ (γ '' Icc 0 (t : ℝ)) →
        (U ∩ hullComplement (K t)).Nonempty ∨ ¬ Bornology.IsBounded U → U ⊆ hullComplement (K t)

@[simp, grind =]
theorem isRohdeSchrammTrace_iff (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (K : ℝ≥0 → Set ℂ) (γ : ℝ → ℂ) :
    IsRohdeSchrammTrace W g K γ ↔
      IsChordalLoewnerChain W g ∧ (∀ t : ℝ≥0, K t = chordalLoewnerHull W g t) ∧
        (∃ f : ℝ → ℂ → ℂ, ∀ t : ℝ≥0, DifferentiableOn ℂ (f t) upperHalfPlaneSet ∧
          BijOn (f t) upperHalfPlaneSet (hullComplement (K t)) ∧
          EqOn (g t ∘ f t) id upperHalfPlaneSet ∧
          EqOn (f t ∘ g t) id (hullComplement (K t)) ∧
          Tendsto (fun y : ℝ ↦ f t ((W t : ℂ) + (y : ℂ) * I)) (𝓝[>] 0) (𝓝 (γ t))) ∧
        MapsTo γ (Ici 0) {z : ℂ | 0 ≤ z.im} ∧ ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧
        Tendsto (fun t : ℝ ↦ ‖γ t‖) atTop atTop ∧
        ∀ t : ℝ≥0, hullComplement (K t) ⊆ upperHalfPlaneSet \ (γ '' Icc 0 (t : ℝ)) ∧
          IsConnected (hullComplement (K t)) ∧ ¬ Bornology.IsBounded (hullComplement (K t)) ∧
          ∀ U : Set ℂ, IsPreconnected U → U ⊆ upperHalfPlaneSet \ (γ '' Icc 0 (t : ℝ)) →
            (U ∩ hullComplement (K t)).Nonempty ∨ ¬ Bornology.IsBounded U →
            U ⊆ hullComplement (K t) := Iff.rfl

/-- Negative sharpness witness: no constant curve satisfies `IsRohdeSchrammTrace`. -/
theorem not_isRohdeSchrammTrace_const (W : ℝ → ℝ) (g : ℝ → ℂ → ℂ) (K : ℝ≥0 → Set ℂ) (z : ℂ) :
    ¬ IsRohdeSchrammTrace W g K (fun _ ↦ z) := fun h ↦ by
  obtain ⟨_, ht⟩ := (Filter.tendsto_atTop.mp h.2.2.2.2.2.2.1 (‖z‖ + 1)).exists; linarith

/-- Uniqueness of the Rohde–Schramm trace: any two traces $(g_1, \gamma_1)$ and $(g_2, \gamma_2)$
for the same driving path $W$ and hull family $K$ agree everywhere on $[0, \infty)$. -/
theorem eqOn_Ici_of_isRohdeSchrammTrace {W : ℝ → ℝ} {g₁ g₂ : ℝ → ℂ → ℂ} {K : ℝ≥0 → Set ℂ}
    {γ₁ γ₂ : ℝ → ℂ} (h₁ : IsRohdeSchrammTrace W g₁ K γ₁) (h₂ : IsRohdeSchrammTrace W g₂ K γ₂) :
    EqOn γ₁ γ₂ (Ici 0) := by
  rcases (isRohdeSchrammTrace_iff _ _ _ _).mp h₁ with ⟨hc₁, hK₁, ⟨f₁, hf₁⟩, _, _, _, _, _⟩
  rcases (isRohdeSchrammTrace_iff _ _ _ _).mp h₂ with ⟨hc₂, hK₂, ⟨f₂, hf₂⟩, _, _, _, _, _⟩
  rw [isChordalLoewnerChain_iff, isChordalLoewnerChainOn_iff] at hc₁ hc₂
  have hg_eq : ∀ (t : ℝ≥0) z, z ∈ hullComplement (K t) → g₁ t z = g₂ t z := fun t z hz ↦ by
    have hz_im : 0 < z.im := ((mem_hullComplement_iff (K t) z).mp hz).1
    have hz_cl : 0 ≤ z.im := hz_im.le
    have hexp_gt (g : ℝ → ℂ → ℂ) (hm : z ∈ hullComplement (chordalLoewnerHull W g t)) :
        0 < chordalMinGap W g z t := by
      have hn : ¬ chordalExplosionTime W g z ≤ ENNReal.ofReal (t : ℝ) := fun h ↦
        ((mem_hullComplement_iff _ z).mp hm).2 ((mem_chordalLoewnerHull_iff W g t z).mpr ⟨hz_cl, h⟩)
      rw [ENNReal.ofReal_coe_nnreal, chordalExplosionTime_def] at hn
      obtain ⟨_, ⟨u, hu, rfl⟩, htu⟩ := lt_sSup_iff.mp (not_le.mp hn)
      rw [chordalMinGap_def]
      refine lt_of_lt_of_le hu (le_csInf ⟨‖g 0 z - (W 0 : ℂ)‖, 0, ⟨le_rfl, t.val_nonneg⟩, rfl⟩ ?_)
      rintro _ ⟨s, ⟨hs0, hst⟩, rfl⟩
      exact chordalMinGap_le_of_mem_Icc W g z u
        ⟨hs0, hst.trans (NNReal.coe_le_coe.mpr (ENNReal.coe_lt_coe.mp htu).le)⟩
    have hg1 := hexp_gt g₁ (hK₁ t ▸ hz); have hg2 := hexp_gt g₂ (hK₂ t ▸ hz)
    exact eqOn_of_satisfiesForwardLoewnerODE (t := t)
      (((hc₁.2 z hz_cl).1).trans ((hc₂.2 z hz_cl).1).symm)
      ((hc₁.2 z hz_cl).2 t t.val_nonneg |>.2 hg1)
      ((hc₂.2 z hz_cl).2 t t.val_nonneg |>.2 hg2) hg1 hg2
      (fun s hs ↦ chordalMinGap_le_of_mem_Icc W g₁ z t hs)
      (fun s hs ↦ chordalMinGap_le_of_mem_Icc W g₂ z t hs) ⟨t.val_nonneg, le_rfl⟩
  intro t (ht : 0 ≤ t); let tn : ℝ≥0 := ⟨t, ht⟩
  have hfeq : EqOn (f₁ tn) (f₂ tn) upperHalfPlaneSet := fun w hw ↦ by
    have hz : f₁ tn w ∈ hullComplement (K tn) := (hf₁ tn).2.1.mapsTo hw
    exact ((hf₂ tn).2.2.2.1 hz).symm.trans
      ((congrArg (f₂ tn) (hg_eq tn _ hz)).symm.trans (congrArg (f₂ tn) ((hf₁ tn).2.2.1 hw)))
  exact tendsto_nhds_unique (((hf₁ tn).2.2.2.2).congr' (by
    filter_upwards [self_mem_nhdsWithin] with y (hy : 0 < y)
    exact hfeq (by change 0 < ((W tn : ℂ) + (y : ℂ) * I).im; simp [hy]))) (hf₂ tn).2.2.2.2

/-- Simple-curve $\mathrm{SLE}_\kappa$ topological regime ($0 < \kappa \le 4$): $\gamma$ is
injective on $[0, \infty)$, stays in $\mathbb{H}$ for $t > 0$, and $K_t = \gamma([0, t])$. -/
def IsSimpleSLETrace (γ : ℝ → ℂ) (K : ℝ≥0 → Set ℂ) : Prop :=
  InjOn γ (Ici 0) ∧ γ '' Ioi 0 ⊆ upperHalfPlaneSet ∧ ∀ t : ℝ≥0, K t = γ '' Icc 0 (t : ℝ)

@[simp, grind =]
theorem isSimpleSLETrace_iff (γ : ℝ → ℂ) (K : ℝ≥0 → Set ℂ) :
    IsSimpleSLETrace γ K ↔ InjOn γ (Ici 0) ∧ γ '' Ioi 0 ⊆ upperHalfPlaneSet ∧
      ∀ t : ℝ≥0, K t = γ '' Icc 0 (t : ℝ) := Iff.rfl

/-- Self-touching $\mathrm{SLE}_\kappa$ topological regime ($4 < \kappa < 8$): $\gamma$ is
non-injective, touches $\mathbb{R} \setminus \{0\}$, swallows $\overline{\mathbb{H}}$ via its
hulls, and has zero planar Lebesgue measure. -/
def IsSelfTouchingSLETrace (γ : ℝ → ℂ) (K : ℝ≥0 → Set ℂ) : Prop :=
  ¬ InjOn γ (Ici 0) ∧ ((γ '' Ioi 0) ∩ ({z : ℂ | z.im = 0} \ {0})).Nonempty ∧
    (⋃ t : ℝ≥0, K t) = {z : ℂ | 0 ≤ z.im} ∧ volume (γ '' Ici (0 : ℝ)) = 0

@[simp, grind =]
theorem isSelfTouchingSLETrace_iff (γ : ℝ → ℂ) (K : ℝ≥0 → Set ℂ) :
    IsSelfTouchingSLETrace γ K ↔ ¬ InjOn γ (Ici 0) ∧
      ((γ '' Ioi 0) ∩ ({z : ℂ | z.im = 0} \ {0})).Nonempty ∧
      (⋃ t : ℝ≥0, K t) = {z : ℂ | 0 ≤ z.im} ∧ volume (γ '' Ici (0 : ℝ)) = 0 := Iff.rfl

/-- Space-filling $\mathrm{SLE}_\kappa$ topological regime ($\kappa \ge 8$):
$\gamma([0, \infty)) = \overline{\mathbb{H}}$. -/
def IsSpaceFillingSLETrace (γ : ℝ → ℂ) : Prop :=
  γ '' Ici (0 : ℝ) = {z : ℂ | 0 ≤ z.im}

@[simp, grind =]
theorem isSpaceFillingSLETrace_iff (γ : ℝ → ℂ) :
    IsSpaceFillingSLETrace γ ↔ γ '' Ici (0 : ℝ) = {z : ℂ | 0 ≤ z.im} := Iff.rfl

/-- Base case ($\kappa = 0$): the vertical-slit trace satisfies `IsSimpleSLETrace`. -/
theorem isSimpleSLETrace_sleZeroVerticalSlitTrace :
    IsSimpleSLETrace sleZeroVerticalSlitTrace
      (fun t : ℝ≥0 ↦ sleZeroVerticalSlitTrace '' Icc 0 (t : ℝ)) := by
  refine ⟨injOn_sleZeroVerticalSlitTrace, ?_, fun _ ↦ rfl⟩
  rintro _ ⟨t, (ht : 0 < t), rfl⟩
  change 0 < (sleZeroVerticalSlitTrace t).im
  rw [im_sleZeroVerticalSlitTrace]
  exact mul_pos zero_lt_two (Real.sqrt_pos.mpr ht)

/-- Negative sharpness witness: no constant curve satisfies `IsSimpleSLETrace`. -/
theorem not_isSimpleSLETrace_const (z : ℂ) (K : ℝ≥0 → Set ℂ) :
    ¬ IsSimpleSLETrace (fun _ ↦ z) K :=
  fun ⟨hinj, _⟩ ↦ zero_ne_one (hinj (le_rfl : (0 : ℝ) ≤ 0) (zero_le_one : (0 : ℝ) ≤ 1) rfl)

/-- Simple and self-touching $\mathrm{SLE}$ regimes are mutually exclusive. -/
theorem not_isSelfTouchingSLETrace_of_isSimpleSLETrace {γ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ}
    (h : IsSimpleSLETrace γ K) : ¬ IsSelfTouchingSLETrace γ K := fun hst ↦ hst.1 h.1

/-- Self-touching and space-filling $\mathrm{SLE}$ regimes are mutually exclusive. -/
theorem not_isSpaceFillingSLETrace_of_isSelfTouchingSLETrace {γ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ}
    (h : IsSelfTouchingSLETrace γ K) : ¬ IsSpaceFillingSLETrace γ := fun hsf ↦ by
  have hsub : ball (I : ℂ) (1 / 2) ⊆ {z : ℂ | 0 ≤ z.im} := fun z hz ↦ by
    rw [mem_ball, dist_eq_norm] at hz
    have him : |z.im - 1| ≤ ‖z - I‖ := by simpa using Complex.abs_im_le_norm (z - I)
    change 0 ≤ z.im; linarith [(abs_le.mp (him.trans hz.le)).1]
  exact absurd (measure_mono_null hsub (hsf ▸ h.2.2.2))
    (Metric.measure_ball_pos volume (I : ℂ) (by positivity)).ne'

/-- Hitting time $\tau_A = \inf\{t \ge 0 : K_t \cap A \ne \emptyset\} \in [0, \infty]$ of a hull
family $K$ on $A \subseteq \mathbb{C}$. -/
def sleHullHittingTime (K : ℝ≥0 → Set ℂ) (A : Set ℂ) : ℝ≥0∞ :=
  sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | (K t ∩ A).Nonempty})

theorem sleHullHittingTime_def (K : ℝ≥0 → Set ℂ) (A : Set ℂ) :
    sleHullHittingTime K A =
      sInf ((fun t : ℝ≥0 ↦ (t : ℝ≥0∞)) '' {t : ℝ≥0 | (K t ∩ A).Nonempty}) := rfl

@[simp, grind =]
theorem sleHullHittingTime_empty (K : ℝ≥0 → Set ℂ) : sleHullHittingTime K ∅ = ⊤ := by
  simp [sleHullHittingTime_def]

/-- Hull family $(g(K_{\sigma(t)}))$ truncated strictly before hitting $A$. -/
def stoppedSLEHull (K : ℝ≥0 → Set ℂ) (A : Set ℂ) (g : ℂ → ℂ) (σ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    Set ℂ :=
  @ite _ (((σ t : ℝ≥0) : ℝ≥0∞) < sleHullHittingTime K A) (Classical.propDecidable _)
    (g '' K (σ t)) ∅

theorem stoppedSLEHull_def (K : ℝ≥0 → Set ℂ) (A : Set ℂ) (g : ℂ → ℂ) (σ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    stoppedSLEHull K A g σ t =
      @ite _ (((σ t : ℝ≥0) : ℝ≥0∞) < sleHullHittingTime K A) (Classical.propDecidable _)
        (g '' K (σ t)) ∅ := rfl

@[simp, grind =]
theorem stoppedSLEHull_empty (K : ℝ≥0 → Set ℂ) (g : ℂ → ℂ) (σ : ℝ≥0 → ℝ≥0) (t : ℝ≥0) :
    stoppedSLEHull K ∅ g σ t = g '' K (σ t) := by
  simp [stoppedSLEHull_def]

/-- Boundary-continuous hydrodynamic conformal map $g_A : \overline{\mathbb{H}} \setminus A
\to \overline{\mathbb{H}}$ extending a hydrodynamically normalized map on $\mathbb{H} \setminus A$
continuously to $\mathbb{R} \setminus A$ with real boundary values. -/
def HasBoundaryHydrodynamicMap (A : Set ℂ) (gA : ℂ → ℂ) (a : ℝ) : Prop :=
  HasHydrodynamicNormalization A gA a ∧ ContinuousOn gA ({z : ℂ | 0 ≤ z.im} \ A) ∧
    ∀ x : ℝ, (x : ℂ) ∉ A → (gA (x : ℂ)).im = 0

@[simp, grind =]
theorem hasBoundaryHydrodynamicMap_iff (A : Set ℂ) (gA : ℂ → ℂ) (a : ℝ) :
    HasBoundaryHydrodynamicMap A gA a ↔
      HasHydrodynamicNormalization A gA a ∧ ContinuousOn gA ({z : ℂ | 0 ≤ z.im} \ A) ∧
        ∀ x : ℝ, (x : ℂ) ∉ A → (gA (x : ℂ)).im = 0 := Iff.rfl

/-- Positive witness: the identity map on $\overline{\mathbb{H}}$ satisfies
`HasBoundaryHydrodynamicMap ∅ id 0`. -/
theorem hasBoundaryHydrodynamicMap_empty_id : HasBoundaryHydrodynamicMap ∅ id 0 :=
  ⟨hasHydrodynamicNormalization_empty_id, continuousOn_id, fun _ _ ↦ by simp⟩

/-- Sharpness counterexample: modifying the identity on $\mathbb{R}$ by a jump to $-i$ preserves
`HasHydrodynamicNormalization ∅ gA 0` but violates `HasBoundaryHydrodynamicMap`. -/
theorem not_hasBoundaryHydrodynamicMap_empty_jump :
    let gA : ℂ → ℂ := fun z ↦ if 0 < z.im then z else -I
    HasHydrodynamicNormalization ∅ gA 0 ∧ ¬ HasBoundaryHydrodynamicMap ∅ gA 0 := by
  intro gA
  have heq : EqOn gA id (hullComplement ∅) := fun z hz ↦ by
    have him : 0 < z.im := hz.1; simp [gA, him]
  refine ⟨⟨hasHydrodynamicNormalization_empty_id.1.congr heq,
    hasHydrodynamicNormalization_empty_id.2.1.congr heq.symm,
    hasHydrodynamicNormalization_empty_id.2.2.congr'
      (Filter.eventually_inf_principal.mpr
        (Eventually.of_forall fun z hz ↦ by dsimp only; rw [heq hz]))
      EventuallyEq.rfl⟩, fun h ↦ ?_⟩
  have h0 := h.2.2 0 (notMem_empty _)
  simp [gA] at h0

/-- Centered hydrodynamic map $\tilde{g}_A(z) = g_A(z) - g_A(0)$ sending the origin to $0$. -/
def centeredHydrodynamicMap (gA : ℂ → ℂ) (z : ℂ) : ℂ := gA z - gA 0

theorem centeredHydrodynamicMap_def (gA : ℂ → ℂ) (z : ℂ) :
    centeredHydrodynamicMap gA z = gA z - gA 0 := rfl

@[simp, grind =]
theorem centeredHydrodynamicMap_zero (gA : ℂ → ℂ) : centeredHydrodynamicMap gA 0 = 0 := by
  simp [centeredHydrodynamicMap_def]

@[simp, grind =]
theorem centeredHydrodynamicMap_id : centeredHydrodynamicMap id = id := by
  funext z; simp [centeredHydrodynamicMap_def]

/-- Real boundary image $\tilde{I}_A = \mathbb{R} \setminus \tilde{g}_A(\mathbb{R} \setminus A)$
of the compact $\mathbb{H}$-hull $A$ under the centered hydrodynamic map $\tilde{g}_A$. -/
def sleLocalityImageBoundary (A : Set ℂ) (gA : ℂ → ℂ) : Set ℂ :=
  {z : ℂ | z.im = 0 ∧ z ∉ centeredHydrodynamicMap gA '' ({w : ℂ | w.im = 0} \ A)}

theorem sleLocalityImageBoundary_def (A : Set ℂ) (gA : ℂ → ℂ) :
    sleLocalityImageBoundary A gA =
      {z : ℂ | z.im = 0 ∧ z ∉ centeredHydrodynamicMap gA '' ({w : ℂ | w.im = 0} \ A)} := rfl

@[simp, grind =]
theorem mem_sleLocalityImageBoundary_iff {A : Set ℂ} {gA : ℂ → ℂ} {z : ℂ} :
    z ∈ sleLocalityImageBoundary A gA ↔
      z.im = 0 ∧ z ∉ centeredHydrodynamicMap gA '' ({w : ℂ | w.im = 0} \ A) := Iff.rfl

@[simp, grind =]
theorem sleLocalityImageBoundary_empty_id : sleLocalityImageBoundary ∅ id = ∅ := by
  ext z; simp [sleLocalityImageBoundary_def]

/-- Lawler–Schramm–Werner locality property of chordal $\mathrm{SLE}_\kappa$, tested against
hull observables whose pullback along `intrinsicChordalHull` is Borel-measurable on the space of
continuous driving paths `C(ℝ≥0, ℝ)`. -/
def HasSLELocalityProperty (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
    ∀ (A : Set ℂ) (gA : ℂ → ℂ) (a : ℝ), IsClosedCompactHHull A → (0 : ℂ) ∉ A →
      HasBoundaryHydrodynamicMap A gA a →
      ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B' : ℝ≥0 → Ω' → ℝ)
        (σ : Ω' → ℝ≥0 → ℝ≥0), IsBrownianReal B' P' ∧
        (∀ ω', StrictMono (σ ω') ∧ Continuous (σ ω') ∧ σ ω' 0 = 0) ∧
        ∀ Ψ : (ℝ≥0 → Set ℂ) → ℝ, Measurable (fun W : C(ℝ≥0, ℝ) ↦
            Ψ (stoppedSLEHull (fun u ↦ intrinsicChordalHull (fun s ↦ W s.toNNReal) u) A
              (centeredHydrodynamicMap gA) id)) →
          IdentDistrib
            (fun ω ↦ Ψ (stoppedSLEHull (sleHullProcess κ B ω) A (centeredHydrodynamicMap gA) id))
            (fun ω' ↦ Ψ (stoppedSLEHull (sleHullProcess κ B' ω')
              (sleLocalityImageBoundary A gA) id (σ ω'))) P P'

@[simp, grind =]
theorem hasSLELocalityProperty_iff (κ : ℝ) :
    HasSLELocalityProperty κ ↔ 0 < κ ∧ ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω)
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P → ∀ (A : Set ℂ) (gA : ℂ → ℂ) (a : ℝ),
        IsClosedCompactHHull A → (0 : ℂ) ∉ A → HasBoundaryHydrodynamicMap A gA a →
        ∃ (Ω' : Type) (_ : MeasurableSpace Ω') (P' : Measure Ω') (B' : ℝ≥0 → Ω' → ℝ)
          (σ : Ω' → ℝ≥0 → ℝ≥0), IsBrownianReal B' P' ∧
          (∀ ω', StrictMono (σ ω') ∧ Continuous (σ ω') ∧ σ ω' 0 = 0) ∧
          ∀ Ψ : (ℝ≥0 → Set ℂ) → ℝ, Measurable (fun W : C(ℝ≥0, ℝ) ↦ Ψ (stoppedSLEHull
              (fun u ↦ intrinsicChordalHull (fun s ↦ W s.toNNReal) u) A
              (centeredHydrodynamicMap gA) id)) →
            IdentDistrib
              (fun ω ↦ Ψ (stoppedSLEHull (sleHullProcess κ B ω) A
                (centeredHydrodynamicMap gA) id))
              (fun ω' ↦ Ψ (stoppedSLEHull (sleHullProcess κ B' ω')
                (sleLocalityImageBoundary A gA) id (σ ω'))) P P' := Iff.rfl

/-- Sharpness witness: nonpositive $\kappa \le 0$ never satisfies `HasSLELocalityProperty`. -/
theorem not_hasSLELocalityProperty_nonpos {κ : ℝ} (hκ : κ ≤ 0) : ¬ HasSLELocalityProperty κ :=
  fun h ↦ h.1.not_ge hκ

end TracePhaseLocality

section TransportedSLECurve

/-- Compactified chordal curve $[0, 1] \to \overline{D}$ transporting a half-plane curve
$\gamma_0 : [0, \infty) \to \overline{\mathbb{H}}$ via $\varphi$ using $t = s / (1 - s)$ on
$[0, 1)$ and sending $1 \mapsto b$ (clamped to $\varphi(\gamma_0(0))$ for $s \le 0$ and $b$ for
$s \ge 1$). -/
def transportedSLECurve (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) (s : ℝ) : ℂ :=
  if s < 1 then φ (γ₀ (max 0 s / (1 - max 0 s))) else b

theorem transportedSLECurve_def (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) (s : ℝ) :
    transportedSLECurve φ b γ₀ s = if s < 1 then φ (γ₀ (max 0 s / (1 - max 0 s))) else b := rfl

@[simp, grind =]
theorem transportedSLECurve_zero (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) :
    transportedSLECurve φ b γ₀ 0 = φ (γ₀ 0) := by
  simp [transportedSLECurve_def]

@[simp, grind =]
theorem transportedSLECurve_one (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) :
    transportedSLECurve φ b γ₀ 1 = b := by
  simp [transportedSLECurve_def]

/-- Evaluating `transportedSLECurve` at $t / (1 + t)$ for $t \ge 0$ recovers $\varphi(\gamma_0(t))$.
-/
theorem transportedSLECurve_div_one_add (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) {t : ℝ} (ht : 0 ≤ t) :
    transportedSLECurve φ b γ₀ (t / (1 + t)) = φ (γ₀ t) := by
  have h1t : 0 < 1 + t := by linarith
  have hs0 : 0 ≤ t / (1 + t) := div_nonneg ht h1t.le
  have hslt : t / (1 + t) < 1 := (div_lt_one h1t).mpr (by linarith)
  have hdiv : (t / (1 + t)) / (1 - t / (1 + t)) = t := by field_simp [h1t.ne']; ring
  simp [transportedSLECurve_def, hslt, max_eq_right hs0, hdiv]

/-- Image of $[0, 1]$ under `transportedSLECurve` equals $\{b\} \cup \varphi(\gamma_0([0,
\infty)))$. -/
theorem transportedSLECurve_image_Icc (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) :
    transportedSLECurve φ b γ₀ '' Icc 0 1 = insert b (φ '' (γ₀ '' Ici 0)) := by
  ext w; simp only [mem_image, mem_Icc, mem_insert_iff, mem_Ici]; refine ⟨?_, ?_⟩
  · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
    rcases eq_or_lt_of_le hs1 with rfl | hlt
    · exact Or.inl (by simp)
    · exact Or.inr ⟨γ₀ (s / (1 - s)), ⟨s / (1 - s), div_nonneg hs0 (sub_nonneg.mpr hlt.le), rfl⟩,
        by simp [transportedSLECurve_def, hlt, max_eq_right hs0]⟩
  · rintro (rfl | ⟨_, ⟨t, ht0, rfl⟩, rfl⟩)
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    · exact ⟨t / (1 + t),
        ⟨div_nonneg ht0 (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩,
        transportedSLECurve_div_one_add φ b γ₀ ht0⟩

/-- The full range of `transportedSLECurve` equals $\{b\} \cup \varphi(\gamma_0([0, \infty)))$. -/
theorem range_transportedSLECurve (φ : ℂ → ℂ) (b : ℂ) (γ₀ : ℝ → ℂ) :
    range (transportedSLECurve φ b γ₀) = insert b (φ '' (γ₀ '' Ici 0)) := by
  rw [← transportedSLECurve_image_Icc]
  refine Subset.antisymm ?_ (image_subset_range _ _)
  rintro _ ⟨s, rfl⟩
  by_cases hlt : s < 1
  · by_cases hs0 : 0 ≤ s
    · exact ⟨s, ⟨hs0, hlt.le⟩, rfl⟩
    · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      simp [transportedSLECurve_def, hlt, max_eq_left (le_of_not_ge hs0)]
  · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp [transportedSLECurve_def, hlt]⟩

/-- Continuity of `transportedSLECurve` on $[0, 1]$ up to the compactified target $1 \mapsto b$. -/
theorem continuousOn_transportedSLECurve {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    (hφ : IsChordalConformalMap D a b φ) {γ₀ : ℝ → ℂ}
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (hcont : ContinuousOn γ₀ (Ici 0)) (htend : Tendsto (fun t : ℝ ↦ ‖γ₀ t‖) atTop atTop) :
    ContinuousOn (transportedSLECurve φ b γ₀) (Icc 0 1) := fun s hs ↦ by
  have hφ_cont : ContinuousOn φ {z : ℂ | 0 ≤ z.im} :=
    ((isChordalConformalMap_iff _ _ _ _).mp hφ).2.1
  rcases eq_or_lt_of_le hs.2 with rfl | hlt
  · rw [ContinuousWithinAt, transportedSLECurve_one, Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    have hlim : Tendsto (φ ∘ γ₀) atTop (𝓝 b) := hφ.tendsto_atTop_closedUpperHalfPlane.comp
      (tendsto_inf.mpr ⟨(comap_norm_atTop (E := ℂ)).symm ▸ tendsto_comap_iff.mpr htend,
        tendsto_principal.mpr ((eventually_ge_atTop (0 : ℝ)).mono fun _ ht ↦ hmaps ht)⟩)
    obtain ⟨T, hT⟩ := Filter.mem_atTop_sets.mp (Metric.tendsto_nhds.mp hlim ε hε)
    have hT1 : 0 < max T 0 + 1 := by positivity
    refine ⟨1 / (max T 0 + 1), by positivity, fun u hu hud ↦ ?_⟩
    rcases eq_or_lt_of_le hu.2 with rfl | hult
    · simp [hε]
    · simp only [transportedSLECurve_def, hult, ↓reduceIte, max_eq_right hu.1]
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hult), neg_sub] at hud
      have hlt_inv : (max T 0 + 1) * (1 - u) < 1 := (lt_div_iff₀' hT1).mp hud
      exact hT (u / (1 - u)) (le_trans (le_max_left T 0)
        ((le_div_iff₀ (sub_pos.mpr hult)).mpr (by linarith)))
  · set q : ℝ → ℝ := fun u ↦ max 0 u / (1 - max 0 u)
    have hratio : ContinuousAt q s := (continuous_const.max continuous_id).continuousAt.div
      (continuous_const.sub (continuous_const.max continuous_id)).continuousAt
      (sub_ne_zero.mpr (max_lt zero_lt_one hlt).ne')
    have hm1 : MapsTo q (Iio 1) (Ici 0) :=
      fun u (hu : u < 1) ↦ div_nonneg (le_max_left 0 u) (sub_nonneg.mpr (max_lt zero_lt_one hu).le)
    have hc2 : ContinuousWithinAt (φ ∘ (γ₀ ∘ q)) (Iio 1) s :=
      ContinuousWithinAt.comp (hφ_cont (γ₀ (q s)) (hmaps (hm1 hlt)))
        (ContinuousWithinAt.comp (hcont (q s) (hm1 hlt)) hratio.continuousWithinAt hm1)
        fun u hu ↦ hmaps (hm1 hu)
    refine ((hc2.continuousAt (isOpen_Iio.mem_nhds hlt)).continuousWithinAt).congr_of_eventuallyEq
      ?_ (by simp [transportedSLECurve_def, hlt, q])
    filter_upwards [nhdsWithin_le_nhds (isOpen_Iio.mem_nhds hlt)] with u (hu : u < 1)
    simp [transportedSLECurve_def, hu, q]

/-- Law of a compactified chordal $\mathrm{SLE}_\kappa$ curve in $(D, a, b)$ modulo strictly
increasing continuous reparametrizations of $[0, 1]$. -/
def IsChordalSLECurveLaw (κ : ℝ) (D : Set ℂ) (a b : ℂ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : Ω → ℝ → ℂ) : Prop :=
  0 < κ ∧ IsChordalDomain D a b ∧ IsProbabilityMeasure P ∧
    (∀ᵐ ω ∂P, ContinuousOn (γ ω) (Icc 0 1) ∧ MapsTo (γ ω) (Icc 0 1) (closure D) ∧
      γ ω 0 = a ∧ γ ω 1 = b) ∧
    ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
      (B : ℝ≥0 → Ω₀ → ℝ) (g₀ : Ω₀ → ℝ → ℂ → ℂ) (γ₀ : Ω₀ → ℝ → ℂ) (φ : ℂ → ℂ),
      IsBrownianReal B P₀ ∧ IsChordalConformalMap D a b φ ∧
      (∀ᵐ ω₀ ∂P₀, IsRohdeSchrammTrace (fun s ↦ Real.sqrt κ * B s.toNNReal ω₀) (g₀ ω₀)
        (sleHullProcess κ B ω₀) (γ₀ ω₀)) ∧
      (∀ F : (ℝ → ℂ) → ℝ, (∀ α, IsUnitIntervalReparam α → ∀ c, F (c ∘ α) = F c) →
        ∫ ω, F (γ ω) ∂P = ∫ ω₀, F (transportedSLECurve φ b (γ₀ ω₀)) ∂P₀) ∧
      (∀ S : Set (ℝ → ℂ), (∀ α, IsUnitIntervalReparam α → ∀ c₁ c₂,
          EqOn c₂ (c₁ ∘ α) (Icc 0 1) → c₁ ∈ S → c₂ ∈ S) →
        (∀ᵐ ω₀ ∂P₀, transportedSLECurve φ b (γ₀ ω₀) ∈ S) → ∀ᵐ ω ∂P, γ ω ∈ S)

@[simp, grind =]
theorem isChordalSLECurveLaw_iff (κ : ℝ) (D : Set ℂ) (a b : ℂ) {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (γ : Ω → ℝ → ℂ) :
    IsChordalSLECurveLaw κ D a b P γ ↔ 0 < κ ∧ IsChordalDomain D a b ∧ IsProbabilityMeasure P ∧
      (∀ᵐ ω ∂P, ContinuousOn (γ ω) (Icc 0 1) ∧ MapsTo (γ ω) (Icc 0 1) (closure D) ∧
        γ ω 0 = a ∧ γ ω 1 = b) ∧
      ∃ (Ω₀ : Type) (_ : MeasurableSpace Ω₀) (P₀ : Measure Ω₀) (_ : IsProbabilityMeasure P₀)
        (B : ℝ≥0 → Ω₀ → ℝ) (g₀ : Ω₀ → ℝ → ℂ → ℂ) (γ₀ : Ω₀ → ℝ → ℂ) (φ : ℂ → ℂ),
        IsBrownianReal B P₀ ∧ IsChordalConformalMap D a b φ ∧
        (∀ᵐ ω₀ ∂P₀, IsRohdeSchrammTrace (fun s ↦ Real.sqrt κ * B s.toNNReal ω₀) (g₀ ω₀)
          (sleHullProcess κ B ω₀) (γ₀ ω₀)) ∧
        (∀ F : (ℝ → ℂ) → ℝ, (∀ α, IsUnitIntervalReparam α → ∀ c, F (c ∘ α) = F c) →
          ∫ ω, F (γ ω) ∂P = ∫ ω₀, F (transportedSLECurve φ b (γ₀ ω₀)) ∂P₀) ∧
        (∀ S : Set (ℝ → ℂ), (∀ α, IsUnitIntervalReparam α → ∀ c₁ c₂,
            EqOn c₂ (c₁ ∘ α) (Icc 0 1) → c₁ ∈ S → c₂ ∈ S) →
          (∀ᵐ ω₀ ∂P₀, transportedSLECurve φ b (γ₀ ω₀) ∈ S) → ∀ᵐ ω ∂P, γ ω ∈ S) := Iff.rfl

/-- Sharpness witness: $\kappa \le 0$ never yields a chordal $\mathrm{SLE}_\kappa$ curve law. -/
theorem not_isChordalSLECurveLaw_nonpos {κ : ℝ} (hκ : κ ≤ 0) (D : Set ℂ) (a b : ℂ)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (γ : Ω → ℝ → ℂ) :
    ¬ IsChordalSLECurveLaw κ D a b P γ := fun h ↦ h.1.not_ge hκ

/-- Sharpness witness: coinciding boundary marks $a = b$ never yield a chordal SLE curve law. -/
theorem not_isChordalSLECurveLaw_same (κ : ℝ) (D : Set ℂ) (a : ℂ) {Ω : Type*}
    [MeasurableSpace Ω] (P : Measure Ω) (γ : Ω → ℝ → ℂ) :
    ¬ IsChordalSLECurveLaw κ D a a P γ :=
  fun h ↦ not_isChordalDomain_same D a h.2.1

end TransportedSLECurve

section StandardAxiomsBaseCasesAndSharpness

/-- Base case (under standard Lean axioms) for `rohde_schramm_beffara`: unconditional conformal
well-posedness of
the chordal $\mathrm{SLE}_\kappa$ hull process on $(\mathbb{D}, -1, 1)$ driven by the canonical
glued standard Brownian motion `gluedWienerProcess` under `stdWienerInfinitePi`. -/
theorem unitDisc_gluedWiener_sle_wellPosedness {E : Type*} [MeasurableSpace E] (κ : ℝ)
    {φ : ℂ → ℂ} (hφ : IsChordalConformalMap (ball (0 : ℂ) 1) (-1) 1 φ)
    {Ψ : (ℝ≥0 → Set ℂ) → E}
    (hΨ : Measurable fun W : ℝ≥0 → ℝ ↦ Ψ fun t ↦
      (fun z : ℂ ↦ (z - I) / (z + I)) '' intrinsicChordalHull (fun s ↦ W s.toNNReal) t) :
    ∃! r : ℝ, 0 < r ∧
      (∀ z ∈ {w : ℂ | 0 ≤ w.im}, φ z = ((r : ℂ) * z - I) / ((r : ℂ) * z + I)) ∧
      IdentDistrib
        (fun ω ↦ Ψ fun t ↦ transportedSLEHullProcess φ κ gluedWienerProcess ω (t / r.toNNReal ^ 2))
        (fun ω ↦ Ψ (transportedSLEHullProcess (fun z : ℂ ↦ (z - I) / (z + I)) κ
          gluedWienerProcess ω))
        stdWienerInfinitePi stdWienerInfinitePi :=
  unitDisc_sle_conformalDomain_wellPosedness isBrownianReal_gluedWienerProcess κ hφ hΨ

/-- Base case (under standard Lean axioms) for `smirnov_percolation_sle6`: on the canonical unit
equilateral triangle
$T$, every Cardy triangle map equals the identity on $\overline{T}$ and sends each real point
$x \in [0, 1]$ to $x$. -/
theorem cardyTriangleMap_eq_id_on_equilateralTriangle {φ : ℂ → ℂ}
    (hφ : IsCardyTriangleMap equilateralTriangle 1 equilateralTopVertex 0 φ) :
    EqOn φ id (closure equilateralTriangle) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, φ (x : ℂ) = (x : ℂ) := by
  have heq : EqOn φ id (closure equilateralTriangle) :=
    eqOn_closure_of_isCardyTriangleMap hφ isCardyTriangleMap_id
  refine ⟨heq, fun x hx ↦ heq ?_⟩
  exact segment_zero_one_subset_closure_equilateralTriangle
    ⟨1 - x, x, sub_nonneg.mpr hx.2, hx.1, sub_add_cancel 1 x, by simp [Complex.real_smul]⟩

/-- Sharpness (under standard Lean axioms) counterexample for `smirnov_percolation_sle6` (necessity
of critical density
$p_c = 1/2$): on $(\mathbb{D}; 1, i, -1, -i)$, the all-closed ($p = 0$) site law assigns crossing
probability $0$ at every mesh $\delta > 0$, so it cannot converge to
`cardyQuadCrossingLimit (ball 0 1) 1 I (-1) (-I) = 1 / 2`. -/
theorem not_tendsto_allMinus_crossingProb_cardyQuadCrossingLimit_unitDisc
    {Ω_p : ℝ → Type*} [∀ δ, MeasurableSpace (Ω_p δ)] (P_δ : ∀ δ, Measure (Ω_p δ))
    (V arcAB arcCD : ℝ → Set ℂ) :
    ¬ Tendsto
        (fun δ ↦ (P_δ δ).real {ω : Ω_p δ | HasOpenPlusClusterCrossing δ (V δ) (arcAB δ) (arcCD δ)
          (extendTriangularSiteConfig δ (fun _ ↦ (fun _ : Ω_p δ ↦ false) ω))})
        (𝓝[>] 0) (𝓝 (cardyQuadCrossingLimit (ball (0 : ℂ) 1) 1 I (-1) (-I))) := by
  have hzero : (fun δ ↦ (P_δ δ).real {ω : Ω_p δ | HasOpenPlusClusterCrossing δ (V δ) (arcAB δ)
      (arcCD δ) (extendTriangularSiteConfig δ (fun _ ↦ (fun _ : Ω_p δ ↦ false) ω))}) =
      fun _ ↦ 0 := by
    funext δ
    have hemp : {ω : Ω_p δ | HasOpenPlusClusterCrossing δ (V δ) (arcAB δ) (arcCD δ)
        (extendTriangularSiteConfig δ (fun _ ↦ (fun _ : Ω_p δ ↦ false) ω))} = ∅ := by
      ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      have hfalse : extendTriangularSiteConfig δ (fun _ ↦ false) = fun _ ↦ false := by
        funext z
        by_cases hz : z ∈ rescaledTriangularLattice δ
        · simp [hz]
        · simp [hz]
      rw [hfalse]
      exact not_hasOpenPlusClusterCrossing_allMinus δ (V δ) (arcAB δ) (arcCD δ)
    rw [hemp, measureReal_empty]
  rw [hzero, cardyQuadCrossingLimit_unitDisc]
  intro ht
  have h0 : (0 : ℝ) = 1 / 2 := tendsto_const_nhds_iff.mp ht
  norm_num at h0

/-- Under standard Lean axioms, high-temperature ($\beta = 0$) base case for `smirnov_ising_sle3`:
on any finite square-lattice domain $V$, the expectation of any interface observable under
`dobrushinIsingMeasure V 0 plusArc` equals the uniform average over all $2^{|V|}$ spin
configurations. -/
theorem integral_polygonalWalkCurve_dobrushinIsingMeasure_zero (V : Finset (ℤ × ℤ))
    (plusArc : Set (ℤ × ℤ)) (γ : (V → Bool) → List ℂ) (F : (ℝ → ℂ) → ℝ) :
    ∫ σ, F (polygonalWalkCurve (γ σ)) ∂(dobrushinIsingMeasure V 0 plusArc) =
      ((2 : ℝ) ^ V.card)⁻¹ * ∑ σ : V → Bool, F (polygonalWalkCurve (γ σ)) := by
  rw [integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [smul_eq_mul, dobrushinIsingMeasure_zero_real_singleton]

/-- Base case (under standard Lean axioms) and non-criticality sharpness for `smirnov_ising_sle3`:
the two-site Dobrushin Ising domain wall has a continuous polygonal interpolation connecting
$\frac{1}{2} + \frac{i}{2}$ to $\frac{1}{2} - \frac{i}{2}$, while $\beta = 0$ breaks the
Kramers–Wannier self-duality condition $\sinh(2\beta) = 1$. -/
theorem polygonalWalkCurve_ising_two_site_endpoints :
    let w : List ℂ := [(1 / 2 : ℂ) + (1 / 2 : ℂ) * I, (1 / 2 : ℂ) - (1 / 2 : ℂ) * I]
    IsIsingDomainWallInterface 1 {(0, 0), (1, 0)} {(0, 0)}
      ((1 / 2 : ℂ) + (1 / 2 : ℂ) * I) ((1 / 2 : ℂ) - (1 / 2 : ℂ) * I)
      (fun x ↦ decide (x.val = (0, 0))) w ∧
      ContinuousOn (polygonalWalkCurve w) (Icc 0 1) ∧
      polygonalWalkCurve w 0 = (1 / 2 : ℂ) + (1 / 2 : ℂ) * I ∧
      polygonalWalkCurve w 1 = (1 / 2 : ℂ) - (1 / 2 : ℂ) * I ∧
      Real.sinh (2 * isingCriticalBeta) = 1 ∧ Real.sinh (2 * (0 : ℝ)) ≠ 1 :=
  ⟨isIsingDomainWallInterface_two_site, continuousOn_polygonalWalkCurve _,
    by simp, by simp, sinh_two_mul_isingCriticalBeta,
    sinh_two_mul_ne_one_of_ne_isingCriticalBeta isingCriticalBeta_pos.ne⟩

/-- Under standard Lean axioms, orientation non-vacuity witness for
`IsPercolationExplorationInterface`: on the
unit-disc triangular domain $V = \Lambda_{\mathrm{tri}} \cap \overline{\mathbb{D}}$ with pinned
lower $+1$ arc ($\mathrm{Im} \le 0$), upper $-1$ arc ($\mathrm{Im} > 0$), and all
interior sites open (`true`), the two-step left-to-right dual walk from $\frac{i}{\sqrt{3}}$ to
$1 + \frac{i}{\sqrt{3}}$ (with strictly increasing real part $0 < 1$) is a valid exploration
interface. -/
theorem isPercolationExplorationInterface_unitDisc_allTrue :
    let V : Set ℂ := rescaledTriangularLattice 1 ∩ closedBall 0 1
    let plusArc : Set ℂ := {v ∈ V | v.im ≤ 0}
    let minusArc : Set ℂ := {v ∈ V | 0 < v.im}
    let e₀ : ℂ := ⟨0, 1 / Real.sqrt 3⟩
    let e₁ : ℂ := ⟨1 / 2, 1 / (2 * Real.sqrt 3)⟩
    let e₂ : ℂ := ⟨1, 1 / Real.sqrt 3⟩
    IsPercolationExplorationInterface 1 V e₀ e₂
      (extendPinnedPercolationConfig 1 plusArc minusArc (fun _ ↦ true)) [e₀, e₁, e₂] := by
  intro V plusArc minusArc e₀ e₁ e₂
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h1V : (1 : ℂ) ∈ V := ⟨(mem_rescaledTriangularLattice_iff 1 1).mpr
    ⟨(1, 0), by apply Complex.ext <;> simp⟩, by simp⟩
  have h0V : (0 : ℂ) ∈ V := ⟨zero_mem_rescaledTriangularLattice 1, mem_closedBall_self zero_le_one⟩
  let u : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
  have hu_norm : ‖u‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
    dsimp only [u]; nlinarith [hsq3]
  have huV : u ∈ V := ⟨(mem_rescaledTriangularLattice_iff 1 u).mpr
    ⟨(1, 1), by apply Complex.ext <;> simp [u]; norm_num⟩,
    by rw [mem_closedBall, dist_zero_right, hu_norm]⟩
  have h0p : (0 : ℂ) ∈ plusArc := ⟨h0V, by simp⟩
  have h1p : (1 : ℂ) ∈ plusArc := ⟨h1V, by simp⟩
  have hum : u ∈ minusArc := ⟨huV, by dsimp [u]; positivity⟩
  have hdisj : Disjoint plusArc minusArc := Set.disjoint_left.mpr fun _ hp hm ↦ hm.2.not_ge hp.2
  refine ⟨zero_lt_one, ?_, List.cons_ne_nil _ _, rfl, rfl, ?_, fun i ↦ ?_⟩
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
      not_false_eq_true, and_true, not_or]
    refine ⟨⟨?_, ?_⟩, ?_⟩ <;> intro h <;> have hr := congrArg Complex.re h <;>
      dsimp only [e₀, e₁, e₂] at hr <;> norm_num at hr
  · simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_⟩ <;>
    · rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), Complex.sq_norm, normSq_apply]
      simp only [sub_re, sub_im, e₀, e₁, e₂]; field_simp [hs3.ne']; nlinarith [hsq3]
  · fin_cases i
    · refine ⟨0, u, h0V, huV, by rw [zero_sub, norm_neg, hu_norm],
        extendPinnedPercolationConfig_of_mem_plusArc 1 _ h0p,
        extendPinnedPercolationConfig_of_mem_minusArc 1 hdisj _ hum, ?_, ?_⟩
      · change (e₀ + e₁) / 2 = (0 + u) / 2
        apply Complex.ext <;> simp [e₀, e₁, u]; field_simp [hs3.ne']; nlinarith [hsq3]
      · change u - 0 = I * ((Real.sqrt 3 : ℝ) : ℂ) * (e₁ - e₀)
        apply Complex.ext <;> simp [e₀, e₁, u]
        · field_simp [hs3.ne']; nlinarith [hsq3]
        · ring
    · refine ⟨1, u, h1V, huV, ?_,
        extendPinnedPercolationConfig_of_mem_plusArc 1 _ h1p,
        extendPinnedPercolationConfig_of_mem_minusArc 1 hdisj _ hum, ?_, ?_⟩
      · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]
        simp only [sub_re, sub_im, one_re, one_im, u]; nlinarith [hsq3]
      · change (e₁ + e₂) / 2 = (1 + u) / 2
        apply Complex.ext <;> simp [e₁, e₂, u]
        · norm_num
        · field_simp [hs3.ne']; nlinarith [hsq3]
      · change u - 1 = I * ((Real.sqrt 3 : ℝ) : ℂ) * (e₂ - e₁)
        apply Complex.ext <;> simp [e₁, e₂, u]
        · field_simp [hs3.ne']; nlinarith [hsq3]
        · ring

/-- Under standard Lean axioms, orientation and checkerboard non-vacuity witness for
`IsIsingDomainWallInterface`: on
`unitDiscSqFinset 1` with the unit-disc Dobrushin $+1$ boundary arc and all-`true` interior spins,
the five-step left-to-right dual walk from $-\frac{3}{2} + \frac{i}{2}$ to
$\frac{3}{2} + \frac{i}{2}$ satisfies `IsIsingDomainWallInterface` (including both left-turn
checkerboard checks). -/
theorem isIsingDomainWallInterface_unitDisc_allTrue :
    let V := unitDiscSqFinset 1
    let plusArc : Set (ℤ × ℤ) := squareExtBoundary V ∩ {p : ℤ × ℤ | p.2 ≤ 0}
    let w : List ℂ :=
      [(-3 / 2 : ℂ) + (1 / 2 : ℂ) * I, (-1 / 2 : ℂ) + (1 / 2 : ℂ) * I,
       (-1 / 2 : ℂ) + (3 / 2 : ℂ) * I, (1 / 2 : ℂ) + (3 / 2 : ℂ) * I,
       (1 / 2 : ℂ) + (1 / 2 : ℂ) * I, (3 / 2 : ℂ) + (1 / 2 : ℂ) * I]
    IsIsingDomainWallInterface 1 V plusArc
      ((-3 / 2 : ℂ) + (1 / 2 : ℂ) * I) ((3 / 2 : ℂ) + (1 / 2 : ℂ) * I) (fun _ ↦ true) w := by
  intro V plusArc w
  have hV_iff : ∀ p : ℤ × ℤ, p ∈ V ↔ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 1 := fun p ↦ by
    rw [mem_unitDiscSqFinset_iff zero_lt_one, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      Complex.sq_norm, normSq_apply]; simp [squareLatticePoint_def, sq]
  have hspin_f {p : ℤ × ℤ} (h : 1 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2) (h2 : ¬ p.2 ≤ 0) :
      pastedDobrushinSpinConfig V plusArc (fun _ ↦ true) p = false := by
    have hnot : p ∉ V := fun hp ↦ by linarith [(hV_iff p).mp hp]
    rw [pastedDobrushinSpinConfig_of_notMem _ _ hnot, dobrushinBoundarySpinConfig_of_notMem]
    exact fun hp ↦ h2 hp.2
  refine ⟨zero_lt_one, ?_, List.cons_ne_nil _ _, rfl, rfl, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [w, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true,
      not_or, Prod.mk.injEq, Complex.ext_iff]; norm_num
  · simp only [w, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]; norm_num
  · let ps : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
      [((-1, 0), (-1, 1)), ((0, 1), (-1, 1)), ((0, 1), (0, 2)), ((0, 1), (1, 1)), ((1, 0), (1, 1))]
    refine ⟨(ps.getD i.val (0, 0)).1, (ps.getD i.val (0, 0)).2, ?_⟩
    fin_cases i <;> simp only [ps, List.getD_cons_zero, List.getD_cons_succ]
    all_goals refine ⟨Or.inl ((hV_iff _).mpr (by norm_num)), by simp,
      pastedDobrushinSpinConfig_of_mem _ _ ((hV_iff _).mpr (by norm_num)),
      hspin_f (by norm_num) (by omega),
      by apply Complex.ext <;> simp [w, pathStepMidpoint_def, squareLatticePoint_def] <;> norm_num,
      by apply Complex.ext <;> simp [w, squareLatticePoint_def]; norm_num⟩
  · fin_cases i <;> dsimp only
    all_goals first
      | (intro hturn; have hr := congrArg Complex.re hturn; simp [w] at hr; norm_num at hr; done)
      | (intro hturn; have hi := congrArg Complex.im hturn; simp [w] at hi; norm_num at hi; done)
      | (intro _ pPlus pMinus hdiff hmid _
         have hr1 := congrArg Complex.re hdiff; have hi1 := congrArg Complex.im hdiff
         have hr2 := congrArg Complex.re hmid; have hi2 := congrArg Complex.im hmid
         simp [w, pathStepMidpoint_def, squareLatticePoint_def] at hr1 hi1 hr2 hi2
         have hq : (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1)) = (0, 0) :=
           Prod.ext (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
             (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
         rw [hq]; exact pastedDobrushinSpinConfig_of_mem _ _ ((hV_iff (0, 0)).mpr (by norm_num)))

/-- Under standard Lean axioms, companion non-vacuity witness for `IsIsingDomainWallInterface`: on
`unitDiscSqFinset 1`
with the same unit-disc Dobrushin $+1$ boundary arc and endpoints as
`isIsingDomainWallInterface_unitDisc_allTrue`, the all-`false` interior configuration admits a
seven-step lower-boundary domain-wall interface navigating all exterior corners cleanly. -/
theorem isIsingDomainWallInterface_unitDisc_allFalse :
    let V := unitDiscSqFinset 1
    let plusArc : Set (ℤ × ℤ) := squareExtBoundary V ∩ {p : ℤ × ℤ | p.2 ≤ 0}
    let w : List ℂ :=
      [(-3 / 2 : ℂ) + (1 / 2 : ℂ) * I, (-3 / 2 : ℂ) - (1 / 2 : ℂ) * I,
       (-1 / 2 : ℂ) - (1 / 2 : ℂ) * I, (-1 / 2 : ℂ) - (3 / 2 : ℂ) * I,
       (1 / 2 : ℂ) - (3 / 2 : ℂ) * I, (1 / 2 : ℂ) - (1 / 2 : ℂ) * I,
       (3 / 2 : ℂ) - (1 / 2 : ℂ) * I, (3 / 2 : ℂ) + (1 / 2 : ℂ) * I]
    IsIsingDomainWallInterface 1 V plusArc
      ((-3 / 2 : ℂ) + (1 / 2 : ℂ) * I) ((3 / 2 : ℂ) + (1 / 2 : ℂ) * I) (fun _ ↦ false) w := by
  intro V plusArc w
  have hV_iff : ∀ p : ℤ × ℤ, p ∈ V ↔ (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2 ≤ 1 := fun p ↦ by
    rw [mem_unitDiscSqFinset_iff zero_lt_one, ← sq_le_sq₀ (norm_nonneg _) zero_le_one,
      Complex.sq_norm, normSq_apply]; simp [squareLatticePoint_def, sq]
  have hspin_t {p : ℤ × ℤ} (v : ℤ × ℤ) (hp : 1 < (p.1 : ℝ) ^ 2 + (p.2 : ℝ) ^ 2)
      (hv : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ 1) (hn : p ∈ squareLatticeNeighbors v) (h2 : p.2 ≤ 0) :
      pastedDobrushinSpinConfig V plusArc (fun _ ↦ false) p = true := by
    have hnot : p ∉ V := fun h ↦ by linarith [(hV_iff p).mp h]
    rw [pastedDobrushinSpinConfig_of_notMem _ _ hnot, dobrushinBoundarySpinConfig_of_mem]
    exact ⟨⟨hnot, v, (hV_iff v).mpr hv, hn⟩, h2⟩
  refine ⟨zero_lt_one, ?_, List.cons_ne_nil _ _, rfl, rfl, ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · simp only [w, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true,
      not_or, Prod.mk.injEq, Complex.ext_iff]; norm_num
  · simp only [w, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]; norm_num
  · let ps : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
      [((-2, 0), (-1, 0)), ((-1, -1), (-1, 0)), ((-1, -1), (0, -1)), ((0, -2), (0, -1)),
       ((1, -1), (0, -1)), ((1, -1), (1, 0)), ((2, 0), (1, 0))]
    let pr := ps.getD i.val (0, 0)
    have hv : (pr.2.1 : ℝ) ^ 2 + (pr.2.2 : ℝ) ^ 2 ≤ 1 := by
      fin_cases i <;> norm_num [pr, ps]
    have hn : pr.1 ∈ squareLatticeNeighbors pr.2 := by
      fin_cases i <;> simp [pr, ps]
    refine ⟨pr.1, pr.2, Or.inr ((hV_iff pr.2).mpr hv), by fin_cases i <;> simp [pr, ps],
      hspin_t pr.2 (by fin_cases i <;> norm_num [pr, ps]) hv hn (by fin_cases i <;> simp [pr, ps]),
      pastedDobrushinSpinConfig_of_mem _ _ ((hV_iff pr.2).mpr hv),
      by fin_cases i <;> (apply Complex.ext <;>
        simp [pr, ps, w, pathStepMidpoint_def, squareLatticePoint_def] <;> norm_num),
      by fin_cases i <;> (apply Complex.ext <;> simp [pr, ps, w, squareLatticePoint_def]; norm_num)⟩
  · fin_cases i <;> dsimp only
    all_goals first
      | (intro hturn; have hi := congrArg Complex.im hturn; simp [w] at hi; norm_num at hi; done)
      | (intro hturn; have hr := congrArg Complex.re hturn; simp [w] at hr; norm_num at hr; done)
      | (intro _ pPlus pMinus hdiff hmid hinc
         have hr1 := congrArg Complex.re hdiff; have hi1 := congrArg Complex.im hdiff
         have hr2 := congrArg Complex.re hmid; have hi2 := congrArg Complex.im hmid
         simp [w, pathStepMidpoint_def, squareLatticePoint_def] at hr1 hi1 hr2 hi2
         rcases hinc with hp | hq <;>
           [have hle := (hV_iff pPlus).mp hp; have hle := (hV_iff _).mp hq] <;>
           (push_cast at hle; nlinarith))

/-- Under standard Lean axioms, interior-checkerboard revisit witness for
`IsIsingDomainWallInterface`: on the
$2 \times 2$ square $V = \{0, 1\}^2$ with checkerboard spins $\sigma(1, 0) = \sigma(0, 1) = +1$,
$\sigma(0, 0) = \sigma(1, 1) = -1$, the canonical turn-right Ising domain-wall interface visits
the interior checkerboard dual vertex $\frac{1}{2} + \frac{i}{2}$ twice (`¬ w.Nodup`), while
remaining edge-simple (`(w.zip w.tail).Nodup`). -/
theorem isIsingDomainWallInterface_checkerboard_revisit :
    let V : Finset (ℤ × ℤ) := {(0, 0), (1, 0), (0, 1), (1, 1)}
    let plusArc : Set (ℤ × ℤ) := {(0, -1), (1, -1), (2, 0), (2, 1), (1, 2), (0, 2)}
    let σ : V → Bool := fun x ↦ decide (x.val = (1, 0) ∨ x.val = (0, 1))
    let w : List ℂ :=
      [(-1 / 2 : ℂ) - (1 / 2 : ℂ) * I, (1 / 2 : ℂ) - (1 / 2 : ℂ) * I,
       (1 / 2 : ℂ) + (1 / 2 : ℂ) * I, (3 / 2 : ℂ) + (1 / 2 : ℂ) * I,
       (3 / 2 : ℂ) + (3 / 2 : ℂ) * I, (1 / 2 : ℂ) + (3 / 2 : ℂ) * I,
       (1 / 2 : ℂ) + (1 / 2 : ℂ) * I, (-1 / 2 : ℂ) + (1 / 2 : ℂ) * I,
       (-1 / 2 : ℂ) + (3 / 2 : ℂ) * I]
    IsIsingDomainWallInterface 1 V plusArc
      ((-1 / 2 : ℂ) - (1 / 2 : ℂ) * I) ((-1 / 2 : ℂ) + (3 / 2 : ℂ) * I) σ w ∧ ¬ w.Nodup := by
  intro V plusArc σ w
  refine ⟨⟨zero_lt_one, ?_, List.cons_ne_nil _ _, rfl, rfl, ?_, fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩
  · simp only [w, List.tail_cons, List.zip_cons_cons, List.zip_nil_right, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, not_false_eq_true, and_true,
      not_or, Prod.mk.injEq, Complex.ext_iff]; norm_num
  · simp only [w, List.isChain_cons_cons, List.isChain_singleton, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, normSq_apply]; norm_num
  · let ps : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
      [((0, -1), (0, 0)), ((1, 0), (0, 0)), ((1, 0), (1, 1)), ((2, 1), (1, 1)),
       ((1, 2), (1, 1)), ((0, 1), (1, 1)), ((0, 1), (0, 0)), ((0, 1), (-1, 1))]
    refine ⟨(ps.getD i.val (0, 0)).1, (ps.getD i.val (0, 0)).2, ?_⟩
    fin_cases i <;> simp only [ps, List.getD_cons_zero, List.getD_cons_succ]
    all_goals refine ⟨by simp [V], by simp, by simp [V, plusArc, σ], by simp [V, plusArc, σ],
      by apply Complex.ext <;> simp [w, pathStepMidpoint_def, squareLatticePoint_def] <;> norm_num,
      by apply Complex.ext <;> simp [w, squareLatticePoint_def]; norm_num⟩
  · fin_cases i <;> dsimp only
    all_goals first
      | (intro hturn; have hr := congrArg Complex.re hturn; simp [w] at hr; norm_num at hr; done)
      | (intro hturn; have hi := congrArg Complex.im hturn; simp [w] at hi; norm_num at hi; done)
      | (intro _ pPlus pMinus hdiff hmid hinc
         have hr1 := congrArg Complex.re hdiff; have hi1 := congrArg Complex.im hdiff
         have hr2 := congrArg Complex.re hmid; have hi2 := congrArg Complex.im hmid
         simp [w, pathStepMidpoint_def, squareLatticePoint_def] at hr1 hi1 hr2 hi2
         have hp : pPlus = (2, 1) := Prod.ext (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
           (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
         have hq : (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1)) = (2, 2) :=
           Prod.ext (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
             (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
         rw [hq, hp] at hinc; simp [V] at hinc)
      | (intro _ pPlus pMinus hdiff hmid _
         have hr1 := congrArg Complex.re hdiff; have hi1 := congrArg Complex.im hdiff
         have hr2 := congrArg Complex.re hmid; have hi2 := congrArg Complex.im hmid
         simp [w, pathStepMidpoint_def, squareLatticePoint_def] at hr1 hi1 hr2 hi2
         have hq : (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1)) = (1, -1) ∨
             (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1)) = (2, 0) ∨
             (pPlus.1 - (pPlus.2 - pMinus.2), pPlus.2 + (pPlus.1 - pMinus.1)) = (0, 2) := by
           first
             | (left; exact Prod.ext (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
                 (by rw [← @Int.cast_inj ℝ]; push_cast; linarith))
             | (right; left; exact Prod.ext (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
                 (by rw [← @Int.cast_inj ℝ]; push_cast; linarith))
             | (right; right; exact Prod.ext (by rw [← @Int.cast_inj ℝ]; push_cast; linarith)
                 (by rw [← @Int.cast_inj ℝ]; push_cast; linarith))
         rcases hq with h | h | h <;> rw [h] <;> simp [V, plusArc])
  · simp [w]

end StandardAxiomsBaseCasesAndSharpness

/-! ### Section 2: Canonical Proved Megatheorems -/

section Megatheorems

/-- **Rohde–Schramm Curve Generation & Topological Phases, Beffara Hausdorff Dimension, and
Lawler–Schramm–Werner Locality for Chordal $\mathrm{SLE}_\kappa$** (Rohde–Schramm, *Ann. of Math.*
161 (2005), 883–924; Beffara, *Ann. Probab.* 36 (2008), 1421–1452; Lawler–Schramm–Werner,
*J. Amer. Math. Soc.* 16 (2003), 917–955): for every diffusivity $\kappa > 0$, chordal
$\mathrm{SLE}_\kappa$ driven by $\sqrt{\kappa} B_t$ is almost surely generated by a continuous
trace $\gamma : [0, \infty) \to \overline{\mathbb{H}}$ obeying the three topological regimes
($\kappa \le 4$ simple, $4 < \kappa < 8$ self-touching with zero area, $\kappa \ge 8$
space-filling) with Hausdorff dimension `beffaraDimension κ`, and satisfies LSW locality if and
only if $\kappa = 6$. -/
megatheorem rohde_schramm_beffara.{u} {κ : ℝ} (hκ : 0 < κ) :
    (∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℝ≥0 → Ω → ℝ), IsBrownianReal B P →
      ∃ (g : Ω → ℝ → ℂ → ℂ) (γ : Ω → ℝ → ℂ), ∀ᵐ ω ∂P,
        IsRohdeSchrammTrace (fun s ↦ Real.sqrt κ * B s.toNNReal ω) (g ω)
          (sleHullProcess κ B ω) (γ ω) ∧
        (κ ≤ 4 → IsSimpleSLETrace (γ ω) (sleHullProcess κ B ω)) ∧
        (4 < κ → κ < 8 → IsSelfTouchingSLETrace (γ ω) (sleHullProcess κ B ω)) ∧
        (8 ≤ κ → IsSpaceFillingSLETrace (γ ω)) ∧
        dimH (γ ω '' Ici (0 : ℝ)) = ENNReal.ofReal (beffaraDimension κ)) ∧
    (HasSLELocalityProperty κ ↔ κ = 6)

/-- **Smirnov's Conformal Invariance and $\mathrm{SLE}_6$ Scaling Limit of Critical Triangular
Site Percolation** (Smirnov, *C. R. Acad. Sci. Paris* 333 (2001), 239–244; Smirnov 2007;
Camia–Newman, *Comm. Math. Phys.* 268 (2007), 1–38):
(i) on every topological quad $(D; a, b, c, d)$, there exists a Cardy triangle map $\varphi$ with
$\varphi(d) = \mathrm{cardyQuadCrossingLimit}(D; a, b, c, d)$, and critical site-percolation
crossing probabilities on hexagonal-dual approximations converge to this limit as
$\delta \downarrow 0$;
(ii) on every chordal Jordan domain $(D, a, b)$, the critical percolation exploration interface
converges in distribution (under bounded Lipschitz observables with respect to
`unifModReparamDist` on continuous curves) to a chordal $\mathrm{SLE}_6$ curve law. -/
megatheorem smirnov_percolation_sle6.{u} :
    (∀ (D : Set ℂ) (a b c d : ℂ), IsTopologicalQuad D a b c d →
      (∃ φ : ℂ → ℂ, IsCardyTriangleMap D a b c φ ∧ φ d = (cardyQuadCrossingLimit D a b c d : ℂ)) ∧
      ∀ (V arcAB arcCD : ℝ → Set ℂ), IsHexPercolationQuadApprox D a b c d V arcAB arcCD →
        ∀ (Ω_p : ℝ → Type u) [∀ δ, MeasurableSpace (Ω_p δ)] (P_δ : ∀ δ, Measure (Ω_p δ))
          (η_δ : ∀ δ, rescaledTriangularLattice δ → Ω_p δ → Bool),
          (∀ᶠ δ in 𝓝[>] 0, IsCriticalSitePercolationLaw δ (P_δ δ) (η_δ δ)) →
          Tendsto
            (fun δ ↦ (P_δ δ).real {ω | HasOpenPlusClusterCrossing δ (V δ) (arcAB δ) (arcCD δ)
              (extendTriangularSiteConfig δ (fun v ↦ η_δ δ v ω))})
            (𝓝[>] 0) (𝓝 (cardyQuadCrossingLimit D a b c d))) ∧
    (∀ (D : Set ℂ) (a b : ℂ), IsChordalDomain D a b →
      ∃ (Ω_lim : Type) (_ : MeasurableSpace Ω_lim) (P_lim : Measure Ω_lim)
        (γ_lim : Ω_lim → ℝ → ℂ),
        IsChordalSLECurveLaw 6 D a b P_lim γ_lim ∧
        ∀ (V plusArc minusArc : ℝ → Set ℂ) (aMesh bMesh : ℝ → ℂ),
          IsHexPercolationDomainApprox D a b V plusArc minusArc aMesh bMesh →
          ∀ (Ω_p : ℝ → Type u) [∀ δ, MeasurableSpace (Ω_p δ)] (P_δ : ∀ δ, Measure (Ω_p δ))
            (η_δ : ∀ δ, rescaledTriangularLattice δ → Ω_p δ → Bool)
            (γ_δ : ∀ δ, Ω_p δ → List ℂ),
            (∀ᶠ δ in 𝓝[>] 0, IsCriticalSitePercolationLaw δ (P_δ δ) (η_δ δ) ∧
              ∀ ω, IsPercolationExplorationInterface δ (V δ) (aMesh δ) (bMesh δ)
                (extendPinnedPercolationConfig δ (plusArc δ) (minusArc δ) (fun v ↦ η_δ δ v ω))
                (γ_δ δ ω)) →
            ∀ F : (ℝ → ℂ) → ℝ, (∃ C : ℝ, ∀ c, |F c| ≤ C) →
              (∃ L : ℝ, ∀ c₁ c₂, ContinuousOn c₁ (Icc 0 1) → ContinuousOn c₂ (Icc 0 1) →
                |F c₁ - F c₂| ≤ L * unifModReparamDist c₁ c₂) →
              (∀ᶠ δ in 𝓝[>] 0,
                AEStronglyMeasurable (fun ω ↦ F (polygonalWalkCurve (γ_δ δ ω))) (P_δ δ)) →
              Tendsto (fun δ ↦ ∫ ω, F (polygonalWalkCurve (γ_δ δ ω)) ∂(P_δ δ))
                (𝓝[>] 0) (𝓝 (∫ ω, F (γ_lim ω) ∂P_lim)))

/-- **Smirnov–Chelkak–Duminil-Copin–Hongler–Kemppainen–Smirnov $\mathrm{SLE}_3$ Scaling Limit of
Critical Planar Dobrushin Ising Interfaces** (Smirnov, *Ann. of Math.* 172 (2010), 1435–1467;
Chelkak–Duminil-Copin–Hongler–Kemppainen–Smirnov, *C. R. Math.* 352 (2014), 157–161): on every
chordal Jordan domain $(D, a, b)$, the critical planar Dobrushin Ising spin domain-wall interface
converges in distribution (under bounded Lipschitz observables with respect to `unifModReparamDist`
on continuous curves) to a chordal $\mathrm{SLE}_3$ curve law. -/
megatheorem smirnov_ising_sle3 {D : Set ℂ} {a b : ℂ} (hD : IsChordalDomain D a b) :
    ∃ (Ω_lim : Type) (_ : MeasurableSpace Ω_lim) (P_lim : Measure Ω_lim)
      (γ_lim : Ω_lim → ℝ → ℂ),
      IsChordalSLECurveLaw 3 D a b P_lim γ_lim ∧
      ∀ (V : ℝ → Finset (ℤ × ℤ)) (plusArc : ℝ → Set (ℤ × ℤ)) (aMesh bMesh : ℝ → ℂ),
        IsDobrushinIsingDomainApprox D a b V plusArc aMesh bMesh →
        ∀ γ_δ : ∀ δ, (V δ → Bool) → List ℂ,
          (∀ᶠ δ in 𝓝[>] 0, ∀ σ, IsIsingDomainWallInterface δ (V δ) (plusArc δ)
            (aMesh δ) (bMesh δ) σ (γ_δ δ σ)) →
          ∀ F : (ℝ → ℂ) → ℝ, (∃ C : ℝ, ∀ c, |F c| ≤ C) →
            (∃ L : ℝ, ∀ c₁ c₂, ContinuousOn c₁ (Icc 0 1) → ContinuousOn c₂ (Icc 0 1) →
              |F c₁ - F c₂| ≤ L * unifModReparamDist c₁ c₂) →
            Tendsto
              (fun δ ↦ ∫ σ, F (polygonalWalkCurve (γ_δ δ σ))
                ∂(criticalDobrushinIsingMeasure (V δ) (plusArc δ)))
              (𝓝[>] 0) (𝓝 (∫ ω, F (γ_lim ω) ∂P_lim))

end Megatheorems

/-! ### Section 3: Standard `@[megatheorem_corollary]` Corollaries -/

section StandardAxiomsCurveTransportHelpers

private lemma dimH_insert_pt (w : ℂ) (S : Set ℂ) : dimH (insert w S) = dimH S := by
  rw [← singleton_union, dimH_union, dimH_singleton, zero_max]

private lemma image_Icc_eq_of_isUnitIntervalReparam {α : ℝ → ℝ} (hα : IsUnitIntervalReparam α)
    {c₁ c₂ : ℝ → ℂ} (heq : EqOn c₂ (c₁ ∘ α) (Icc 0 1)) :
    c₂ '' Icc 0 1 = c₁ '' Icc 0 1 := by
  have hbij : BijOn α (Icc 0 1) (Icc 0 1) := ((isUnitIntervalReparam_iff α).mp hα).1
  rw [heq.image_eq, image_comp, hbij.image_eq]

private lemma transportedSLECurve_inter_eq {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ} {γ₀ : ℝ → ℂ}
    (hD : IsChordalDomain D a b) (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im}) :
    (transportedSLECurve φ b γ₀ '' Icc 0 1) ∩ D =
      φ '' ((γ₀ '' Ici 0) ∩ upperHalfPlaneSet) := by
  have hD' := (isChordalDomain_iff D a b).mp hD
  have hbH := hφ.bijOn_upperHalfPlaneSet; have hbcl := hφ.bijOn_closedUpperHalfPlane
  rw [transportedSLECurve_image_Icc]; ext w
  simp only [mem_inter_iff, mem_insert_iff, mem_image, mem_Ici]; refine ⟨?_, ?_⟩
  · rintro ⟨rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hwD⟩
    · have hfrb := hD'.2.2.1; rw [frontier, hD'.1.isOpen.interior_eq] at hfrb
      exact absurd hwD hfrb.2
    · obtain ⟨u, huH, hueq⟩ := hbH.surjOn hwD
      exact ⟨γ₀ t, ⟨⟨t, ht, rfl⟩, hbcl.injOn (show 0 < u.im from huH).le (hmaps ht) hueq ▸ huH⟩,
        rfl⟩
  · rintro ⟨_, ⟨⟨t, ht, rfl⟩, hzH⟩, rfl⟩
    exact ⟨Or.inr ⟨γ₀ t, ⟨t, ht, rfl⟩, rfl⟩, hbH.mapsTo hzH⟩

private lemma dimH_eq_dimH_inter_of_subset_union {S A B : Set ℂ} (hsub : S ⊆ A ∪ B)
    (hB : dimH B ≤ 1) (hgt : 1 < max (dimH S) (dimH (S ∩ A))) : dimH S = dimH (S ∩ A) := by
  have hu : S = (S ∩ A) ∪ (S ∩ B) := by
    ext z; exact ⟨fun hz ↦ (hsub hz).elim (fun h ↦ Or.inl ⟨hz, h⟩) (fun h ↦ Or.inr ⟨hz, h⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hU : dimH S = max (dimH (S ∩ A)) (dimH (S ∩ B)) := by rw [← dimH_union, ← hu]
  have hle : dimH (S ∩ B) ≤ 1 := (dimH_mono inter_subset_right).trans hB
  rw [hU] at hgt ⊢; rcases le_total (dimH (S ∩ B)) (dimH (S ∩ A)) with h | h
  · exact max_eq_left h
  · rw [max_eq_right h, max_eq_left h] at hgt; exact absurd (hgt.trans_le hle) (lt_irrefl 1)

private lemma injOn_transportedSLECurve_of_isSimpleSLETrace {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    {γ₀ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ} (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (hsimple : IsSimpleSLETrace γ₀ K) : InjOn (transportedSLECurve φ b γ₀) (Icc 0 1) := by
  have hbcl := hφ.bijOn_closedUpperHalfPlane; intro s₁ hs₁ s₂ hs₂ heq
  rcases eq_or_lt_of_le hs₁.2 with rfl | hlt₁
  · rcases eq_or_lt_of_le hs₂.2 with rfl | hlt₂
    · rfl
    · simp only [transportedSLECurve_def, lt_irrefl, ↓reduceIte, hlt₂, max_eq_right hs₂.1] at heq
      exact absurd heq.symm (hbcl.mapsTo (hmaps (div_nonneg hs₂.1 (sub_nonneg.mpr hlt₂.le)))).2
  · rcases eq_or_lt_of_le hs₂.2 with rfl | hlt₂
    · simp only [transportedSLECurve_def, hlt₁, lt_irrefl, ↓reduceIte, max_eq_right hs₁.1] at heq
      exact absurd heq (hbcl.mapsTo (hmaps (div_nonneg hs₁.1 (sub_nonneg.mpr hlt₁.le)))).2
    · simp only [transportedSLECurve_def, hlt₁, hlt₂, ↓reduceIte, max_eq_right hs₁.1,
        max_eq_right hs₂.1] at heq
      have ht₁ := div_nonneg hs₁.1 (sub_nonneg.mpr hlt₁.le)
      have ht₂ := div_nonneg hs₂.1 (sub_nonneg.mpr hlt₂.le)
      have hteq := hsimple.1 ht₁ ht₂ (hbcl.injOn (hmaps ht₁) (hmaps ht₂) heq)
      field_simp [sub_ne_zero.mpr hlt₁.ne', sub_ne_zero.mpr hlt₂.ne'] at hteq; linarith

private lemma transportedSLECurve_inter_frontier_of_isSimpleSLETrace {D : Set ℂ} {a b : ℂ}
    {φ : ℂ → ℂ} {γ₀ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ} (hD : IsChordalDomain D a b)
    (hφ : IsChordalConformalMap D a b φ) (h0 : γ₀ 0 = 0) (hsimple : IsSimpleSLETrace γ₀ K) :
    (transportedSLECurve φ b γ₀ '' Icc 0 1) ∩ frontier D = {a, b} := by
  have hD' := (isChordalDomain_iff D a b).mp hD
  have hφ0 : φ 0 = a := ((isChordalConformalMap_iff D a b φ).mp hφ).2.2.1
  rw [transportedSLECurve_image_Icc]; ext w
  simp only [mem_inter_iff, mem_insert_iff, mem_image, mem_Ici, mem_singleton_iff]
  refine ⟨?_, fun h ↦ h.elim (fun r ↦ r ▸ ⟨Or.inr ⟨0, ⟨0, le_rfl, h0⟩, hφ0⟩, hD'.2.1⟩)
    fun r ↦ by rw [r]; exact ⟨Or.inl rfl, hD'.2.2.1⟩⟩
  rintro ⟨rfl | ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hw_fr⟩
  · exact Or.inr rfl
  · rcases eq_or_lt_of_le ht with rfl | ht_pos
    · exact Or.inl (by rw [h0, hφ0])
    · rw [frontier, hD'.1.isOpen.interior_eq] at hw_fr
      exact absurd (hφ.bijOn_upperHalfPlaneSet.mapsTo (hsimple.2.1 ⟨t, ht_pos, rfl⟩)) hw_fr.2

private lemma dimH_transportedSLECurve_of_isSimpleSLETrace {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    {γ₀ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ} (hφ : IsChordalConformalMap D a b φ) (h0 : γ₀ 0 = 0)
    (hsimple : IsSimpleSLETrace γ₀ K) :
    dimH (transportedSLECurve φ b γ₀ '' Icc 0 1) = dimH (γ₀ '' Ici 0) := by
  have hφ0 : φ 0 = a := ((isChordalConformalMap_iff D a b φ).mp hφ).2.2.1
  rw [transportedSLECurve_image_Icc,
    show Ici (0 : ℝ) = insert 0 (Ioi 0) by ext t; simp [le_iff_eq_or_lt, eq_comm],
    image_insert_eq, h0, image_insert_eq, hφ0, dimH_insert_pt, dimH_insert_pt,
    dimH_insert_pt, hφ.dimH_image_eq hsimple.2.1]

private lemma not_injOn_transportedSLECurve_of_isSelfTouchingSLETrace (φ : ℂ → ℂ) (b : ℂ)
    {γ₀ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ} (htouch : IsSelfTouchingSLETrace γ₀ K) :
    ¬ InjOn (transportedSLECurve φ b γ₀) (Icc 0 1) :=
  fun hinj ↦ htouch.1 fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have hmem (t : ℝ) (ht : 0 ≤ t) : t / (1 + t) ∈ Icc 0 1 :=
      ⟨div_nonneg ht (by linarith), (div_le_one (by linarith)).mpr (by linarith)⟩
    have h1t₁ : 0 < 1 + t₁ := by linarith [show 0 ≤ t₁ from ht₁]
    have h1t₂ : 0 < 1 + t₂ := by linarith [show 0 ≤ t₂ from ht₂]
    have hseq := hinj (hmem t₁ ht₁) (hmem t₂ ht₂)
      ((transportedSLECurve_div_one_add φ b γ₀ ht₁).trans
        ((congrArg φ heq).trans (transportedSLECurve_div_one_add φ b γ₀ ht₂).symm))
    field_simp [h1t₁.ne', h1t₂.ne'] at hseq; linarith

private lemma nonempty_inter_frontier_transportedSLECurve_of_isSelfTouchingSLETrace {D : Set ℂ}
    {a b : ℂ} {φ : ℂ → ℂ} {γ₀ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ} (hD : IsChordalDomain D a b)
    (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (htouch : IsSelfTouchingSLETrace γ₀ K) :
    ((transportedSLECurve φ b γ₀ '' Icc 0 1) ∩ (frontier D \ {a, b})).Nonempty := by
  have hD' := (isChordalDomain_iff D a b).mp hD
  have hφ0 : φ 0 = a := ((isChordalConformalMap_iff D a b φ).mp hφ).2.2.1
  obtain ⟨_, ⟨t, ht_pos, rfl⟩, hx_re, hx_ne0⟩ := htouch.2.1
  have hx_cl := hmaps (le_of_lt ht_pos); have hw_clb := hφ.bijOn_closedUpperHalfPlane.mapsTo hx_cl
  refine ⟨φ (γ₀ t), transportedSLECurve_image_Icc φ b γ₀ ▸
    Or.inr ⟨γ₀ t, ⟨t, le_of_lt ht_pos, rfl⟩, rfl⟩,
    by rw [frontier, hD'.1.isOpen.interior_eq]; refine ⟨hw_clb.1, fun hwD ↦ ?_⟩
       obtain ⟨u, huH, hu_eq⟩ := hφ.bijOn_upperHalfPlaneSet.surjOn hwD
       linarith [show 0 < u.im from huH, show (γ₀ t).im = 0 from hx_re, congrArg Complex.im
         (hφ.bijOn_closedUpperHalfPlane.injOn (show 0 < u.im from huH).le hx_cl hu_eq)],
    fun h ↦ h.elim (fun ha_eq ↦ hx_ne0 (hφ.bijOn_closedUpperHalfPlane.injOn hx_cl
      (by simp) (ha_eq.trans hφ0.symm))) hw_clb.2⟩

private lemma volume_inter_transportedSLECurve_of_isSelfTouchingSLETrace {D : Set ℂ} {a b : ℂ}
    {φ : ℂ → ℂ} {γ₀ : ℝ → ℂ} {K : ℝ≥0 → Set ℂ} (hD : IsChordalDomain D a b)
    (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (htouch : IsSelfTouchingSLETrace γ₀ K) :
    volume ((transportedSLECurve φ b γ₀ '' Icc 0 1) ∩ D) = 0 :=
  (transportedSLECurve_inter_eq hD hφ hmaps).symm ▸ hφ.volume_image_eq_zero inter_subset_right
    (measure_mono_null inter_subset_left htouch.2.2.2)

private lemma dimH_inter_transportedSLECurve_of_dimH {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ} {γ₀ : ℝ → ℂ}
    (hD : IsChordalDomain D a b) (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (hdim : dimH (γ₀ '' Ici 0) = ENNReal.ofReal (7 / 4)) :
    dimH ((transportedSLECurve φ b γ₀ '' Icc 0 1) ∩ D) = ENNReal.ofReal (7 / 4) := by
  have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal (7 / 4) :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by norm_num)
  rw [transportedSLECurve_inter_eq hD hφ hmaps, hφ.dimH_image_eq inter_subset_right]
  exact (dimH_eq_dimH_inter_of_subset_union
    (fun z hz ↦ (eq_or_lt_of_le (show 0 ≤ z.im from hmaps.image_subset hz)).elim
      (fun h ↦ Or.inr h.symm) Or.inl)
    dimH_realAxis.le (hgt.trans_le (hdim ▸ le_max_left _ _))).symm.trans hdim

private lemma dimH_transportedSLECurve_of_dimH_frontier_le_one {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    {γ₀ : ℝ → ℂ} (hD : IsChordalDomain D a b) (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (hdim : dimH (γ₀ '' Ici 0) = ENNReal.ofReal (7 / 4)) (hfr : dimH (frontier D) ≤ 1) :
    dimH (transportedSLECurve φ b γ₀ '' Icc 0 1) = ENNReal.ofReal (7 / 4) := by
  have hD' := (isChordalDomain_iff D a b).mp hD
  have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal (7 / 4) :=
    ENNReal.ofReal_one ▸ (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by norm_num)
  have hdim_inD := dimH_inter_transportedSLECurve_of_dimH hD hφ hmaps hdim
  exact (dimH_eq_dimH_inter_of_subset_union (fun w hw ↦ by
    rw [transportedSLECurve_image_Icc] at hw
    have hcl : w ∈ closure D := hw.elim (fun r ↦ r ▸ hD'.2.2.1.1)
      fun ⟨_, ⟨t, ht, hγ⟩, hφ_eq⟩ ↦ hφ_eq ▸ hγ ▸ (hφ.bijOn_closedUpperHalfPlane.mapsTo (hmaps ht)).1
    rwa [closure_eq_interior_union_frontier, hD'.1.isOpen.interior_eq] at hcl)
    hfr (hgt.trans_le (hdim_inD ▸ le_max_right _ _))).trans hdim_inD

private lemma volume_transportedSLECurve_of_dimH_frontier_le_one {D : Set ℂ} {a b : ℂ} {φ : ℂ → ℂ}
    {γ₀ : ℝ → ℂ} (hD : IsChordalDomain D a b) (hφ : IsChordalConformalMap D a b φ)
    (hmaps : MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im})
    (hdim : dimH (γ₀ '' Ici 0) = ENNReal.ofReal (7 / 4)) (hfr : dimH (frontier D) ≤ 1) :
    volume (transportedSLECurve φ b γ₀ '' Icc 0 1) = 0 :=
  volume_eq_zero_of_dimH_lt_two ((dimH_transportedSLECurve_of_dimH_frontier_le_one hD hφ hmaps hdim
    hfr) ▸ ENNReal.ofReal_ofNat 2 ▸ (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr (by norm_num))

end StandardAxiomsCurveTransportHelpers

section Corollaries

/-- Chordal $\mathrm{SLE}_6$ satisfies the Lawler–Schramm–Werner locality property. -/
@[megatheorem_corollary]
theorem rohde_schramm_locality_six : HasSLELocalityProperty 6 :=
  (rohde_schramm_beffara.{0} (by norm_num : (0 : ℝ) < 6)).2.mpr rfl

/-- No chordal $\mathrm{SLE}_\kappa$ with $\kappa > 0$ and $\kappa \ne 6$ satisfies the
Lawler–Schramm–Werner locality property. -/
@[megatheorem_corollary]
theorem rohde_schramm_not_locality_of_ne_six {κ : ℝ} (hκ : 0 < κ) (hne : κ ≠ 6) :
    ¬ HasSLELocalityProperty κ :=
  fun h ↦ hne ((rohde_schramm_beffara.{0} hκ).2.mp h)

/-- Realization of a chordal $\mathrm{SLE}_\kappa$ curve law on any chordal Jordan domain
$(D, a, b)$ equipped with a chordal conformal map $\varphi : \mathbb{H} \to D$, driven by the
canonical glued standard Brownian motion `gluedWienerProcess` under `stdWienerInfinitePi`. -/
@[megatheorem_corollary]
theorem exists_isChordalSLECurveLaw_of_rohde_schramm_beffara {κ : ℝ} (hκ : 0 < κ)
    {D : Set ℂ} {a b : ℂ} (hD : IsChordalDomain D a b)
    {φ : ℂ → ℂ} (hφ : IsChordalConformalMap D a b φ) :
    ∃ γ : (ℕ → C(unitInterval, ℝ)) → ℝ → ℂ,
      IsChordalSLECurveLaw κ D a b stdWienerInfinitePi γ := by
  have hD' := (isChordalDomain_iff D a b).mp hD
  have hφ0 : φ 0 = a := ((isChordalConformalMap_iff D a b φ).mp hφ).2.2.1
  obtain ⟨g₀, γ₀, hae⟩ :=
    (rohde_schramm_beffara.{0} hκ).1 stdWienerInfinitePi gluedWienerProcess
      isBrownianReal_gluedWienerProcess
  refine ⟨fun ω ↦ transportedSLECurve φ b (γ₀ ω), hκ, hD, inferInstance, ?_,
    ℕ → C(unitInterval, ℝ), inferInstance, stdWienerInfinitePi, inferInstance,
    gluedWienerProcess, g₀, γ₀, φ, isBrownianReal_gluedWienerProcess, hφ,
    hae.mono fun _ h ↦ h.1, fun _ _ ↦ rfl, fun _ _ hS ↦ hS⟩
  filter_upwards [hae] with ω ⟨⟨_, _, _, hmaps, hcont, h0, htend, _⟩, _⟩
  refine ⟨continuousOn_transportedSLECurve hφ hmaps hcont htend, fun s hs ↦ ?_,
    by simp [h0, hφ0], by simp⟩
  rcases transportedSLECurve_image_Icc φ b (γ₀ ω) ▸ mem_image_of_mem _ hs with
    h1 | ⟨_, ⟨t, ht, hγ⟩, hφ_eq⟩
  · rw [h1]; exact hD'.2.2.1.1
  · rw [← hφ_eq, ← hγ]; exact (hφ.bijOn_closedUpperHalfPlane.mapsTo (hmaps ht)).1

/-- Unconditional existence of a chordal $\mathrm{SLE}_\kappa$ curve law on $(\mathbb{D}, -1, 1)$
for every $\kappa > 0$. -/
@[megatheorem_corollary]
theorem exists_isChordalSLECurveLaw_unitDisc {κ : ℝ} (hκ : 0 < κ) :
    ∃ γ : (ℕ → C(unitInterval, ℝ)) → ℝ → ℂ,
      IsChordalSLECurveLaw κ (ball (0 : ℂ) 1) (-1) 1 stdWienerInfinitePi γ :=
  exists_isChordalSLECurveLaw_of_rohde_schramm_beffara hκ isChordalDomain_ball
    isChordalConformalMap_cayley

/-- Smirnov's scaling-limit theorem yields a chordal $\mathrm{SLE}_6$ percolation scaling-limit law
on every chordal Jordan domain $(D, a, b)$. -/
@[megatheorem_corollary]
theorem exists_percolation_chordalSLECurveLaw {D : Set ℂ} {a b : ℂ} (hD : IsChordalDomain D a b) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (γ : Ω → ℝ → ℂ),
      IsChordalSLECurveLaw 6 D a b P γ := by
  obtain ⟨Ω, m, P, γ, hlaw, _⟩ := (smirnov_percolation_sle6.{0}).2 D a b hD
  exact ⟨Ω, m, P, γ, hlaw⟩

/-- Smirnov's scaling-limit theorem yields a chordal $\mathrm{SLE}_3$ Ising scaling-limit law on
every chordal Jordan domain $(D, a, b)$. -/
@[megatheorem_corollary]
theorem exists_ising_chordalSLECurveLaw {D : Set ℂ} {a b : ℂ} (hD : IsChordalDomain D a b) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (γ : Ω → ℝ → ℂ),
      IsChordalSLECurveLaw 3 D a b P γ := by
  obtain ⟨Ω, m, P, γ, hlaw, _⟩ := smirnov_ising_sle3 hD
  exact ⟨Ω, m, P, γ, hlaw⟩

@[megatheorem_corollary]
private lemma IsChordalSLECurveLaw.ae_of_three {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 3 D a b P γ)
    {Q : (ℝ → ℂ) → Prop}
    (hrep : ∀ α, IsUnitIntervalReparam α → ∀ c₁ c₂, EqOn c₂ (c₁ ∘ α) (Icc 0 1) → Q c₁ → Q c₂)
    (htr : ∀ (φ : ℂ → ℂ) (γ₀ : ℝ → ℂ) (K : ℝ≥0 → Set ℂ), IsChordalConformalMap D a b φ →
      MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im} → γ₀ 0 = 0 →
      IsSimpleSLETrace γ₀ K → dimH (γ₀ '' Ici 0) = ENNReal.ofReal (11 / 8) →
      Q (transportedSLECurve φ b γ₀)) : ∀ᵐ ω ∂P, Q (γ ω) := by
  obtain ⟨Ω₀, _, P₀, _, B₀, _, γ₀, φ, hB₀, hφ, hae₀, _, hP⟩ := hlaw.2.2.2.2
  obtain ⟨_, _, hae₁⟩ := (rohde_schramm_beffara.{0} (by positivity : (0 : ℝ) < 3)).1 P₀ B₀ hB₀
  refine hP {c | Q c} hrep ?_; filter_upwards [hae₀, hae₁] with ω₀ h₀ h₁
  have heq := eqOn_Ici_of_isRohdeSchrammTrace h₀ h₁.1
  rcases h₁.2.1 (by norm_num) with ⟨hinj, hIoi, hK⟩
  exact htr φ (γ₀ ω₀) (sleHullProcess 3 B₀ ω₀) hφ h₀.2.2.2.1 h₀.2.2.2.2.2.1
    ⟨fun t₁ ht₁ t₂ ht₂ h ↦ hinj ht₁ ht₂ ((heq ht₁).symm.trans (h.trans (heq ht₂))),
      (heq.mono Ioi_subset_Ici_self).image_eq ▸ hIoi,
      fun t ↦ by rw [hK t, (heq.mono fun _ (hu : _ ∈ Icc 0 (t : ℝ)) ↦ hu.1).image_eq]⟩
    (by rw [heq.image_eq, h₁.2.2.2.2, beffaraDimension_three])

/-- Almost surely, a chordal $\mathrm{SLE}_3$ Ising scaling-limit curve in $(D, a, b)$ is simple
on $[0, 1]$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_injOn_of_three {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 3 D a b P γ) :
    ∀ᵐ ω ∂P, InjOn (γ ω) (Icc 0 1) :=
  hlaw.ae_of_three (Q := fun c ↦ InjOn c (Icc 0 1))
    (fun α hα _ _ heq hc₁ s₁ hs₁ s₂ hs₂ h12 ↦ by
      have hbij := ((isUnitIntervalReparam_iff α).mp hα).1
      exact hbij.injOn hs₁ hs₂
        (hc₁ (hbij.mapsTo hs₁) (hbij.mapsTo hs₂) (by rwa [heq hs₁, heq hs₂] at h12)))
    fun _ _ _ hφ hm _ hs _ ↦ injOn_transportedSLECurve_of_isSimpleSLETrace hφ hm hs

/-- Almost surely, a chordal $\mathrm{SLE}_3$ Ising scaling-limit curve meets $\partial D$ only at
$\{a, b\}$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_inter_frontier_of_three {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 3 D a b P γ) :
    ∀ᵐ ω ∂P, (γ ω '' Icc 0 1) ∩ frontier D = {a, b} :=
  hlaw.ae_of_three (Q := fun c ↦ (c '' Icc 0 1) ∩ frontier D = {a, b})
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ _ h0 hs _ ↦
      transportedSLECurve_inter_frontier_of_isSimpleSLETrace hlaw.2.1 hφ h0 hs

/-- Almost surely, a chordal $\mathrm{SLE}_3$ Ising scaling-limit curve has Hausdorff dimension
$11 / 8$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_dimH_of_three {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 3 D a b P γ) :
    ∀ᵐ ω ∂P, dimH (γ ω '' Icc 0 1) = ENNReal.ofReal (11 / 8) :=
  hlaw.ae_of_three (Q := fun c ↦ dimH (c '' Icc 0 1) = ENNReal.ofReal (11 / 8))
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ _ h0 hs hd ↦ (dimH_transportedSLECurve_of_isSimpleSLETrace hφ h0 hs).trans hd

@[megatheorem_corollary]
private lemma IsChordalSLECurveLaw.ae_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ)
    {Q : (ℝ → ℂ) → Prop}
    (hrep : ∀ α, IsUnitIntervalReparam α → ∀ c₁ c₂, EqOn c₂ (c₁ ∘ α) (Icc 0 1) → Q c₁ → Q c₂)
    (htr : ∀ (φ : ℂ → ℂ) (γ₀ : ℝ → ℂ) (K : ℝ≥0 → Set ℂ), IsChordalConformalMap D a b φ →
      MapsTo γ₀ (Ici 0) {z : ℂ | 0 ≤ z.im} → IsSelfTouchingSLETrace γ₀ K →
      dimH (γ₀ '' Ici 0) = ENNReal.ofReal (7 / 4) → Q (transportedSLECurve φ b γ₀)) :
    ∀ᵐ ω ∂P, Q (γ ω) := by
  obtain ⟨Ω₀, _, P₀, _, B₀, _, γ₀, φ, hB₀, hφ, hae₀, _, hP⟩ := hlaw.2.2.2.2
  obtain ⟨_, _, hae₁⟩ := (rohde_schramm_beffara.{0} (by positivity : (0 : ℝ) < 6)).1 P₀ B₀ hB₀
  refine hP {c | Q c} hrep ?_; filter_upwards [hae₀, hae₁] with ω₀ h₀ h₁
  have heq := eqOn_Ici_of_isRohdeSchrammTrace h₀ h₁.1
  rcases h₁.2.2.1 (by norm_num) (by norm_num) with ⟨hninj, _, hU, _⟩
  exact htr φ (γ₀ ω₀) (sleHullProcess 6 B₀ ω₀) hφ h₀.2.2.2.1
    ⟨fun hinj₀ ↦ hninj fun t₁ ht₁ t₂ ht₂ h ↦
      hinj₀ ht₁ ht₂ ((heq ht₁).trans (h.trans (heq ht₂).symm)),
      by rwa [(heq.mono Ioi_subset_Ici_self).image_eq], hU, by rwa [heq.image_eq]⟩
    (by rw [heq.image_eq, h₁.2.2.2.2, beffaraDimension_six])

/-- Almost surely, a chordal $\mathrm{SLE}_6$ percolation scaling-limit curve in $(D, a, b)$ is
non-simple on $[0, 1]$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_not_injOn_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ) :
    ∀ᵐ ω ∂P, ¬ InjOn (γ ω) (Icc 0 1) :=
  hlaw.ae_of_six (Q := fun c ↦ ¬ InjOn c (Icc 0 1))
    (fun α hα _ _ heq hc₁ hinj₂ ↦ hc₁ fun u₁ hu₁ u₂ hu₂ h12 ↦ by
      have hbij := ((isUnitIntervalReparam_iff α).mp hα).1
      obtain ⟨s₁, hs₁, rfl⟩ := hbij.surjOn hu₁; obtain ⟨s₂, hs₂, rfl⟩ := hbij.surjOn hu₂
      exact congrArg α (hinj₂ hs₁ hs₂ ((heq hs₁).trans (h12.trans (heq hs₂).symm))))
    fun φ _ _ _ _ ht _ ↦ not_injOn_transportedSLECurve_of_isSelfTouchingSLETrace φ b ht

/-- Almost surely, a chordal $\mathrm{SLE}_6$ percolation scaling-limit curve touches
$\partial D \setminus \{a, b\}$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_touches_boundary_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ) :
    ∀ᵐ ω ∂P, ((γ ω '' Icc 0 1) ∩ (frontier D \ {a, b})).Nonempty :=
  hlaw.ae_of_six (Q := fun c ↦ ((c '' Icc 0 1) ∩ (frontier D \ {a, b})).Nonempty)
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ hm ht _ ↦
      nonempty_inter_frontier_transportedSLECurve_of_isSelfTouchingSLETrace hlaw.2.1 hφ hm ht

/-- Almost surely, a chordal $\mathrm{SLE}_6$ percolation scaling-limit curve has zero planar
Lebesgue measure inside $D$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_volume_inter_zero_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ) :
    ∀ᵐ ω ∂P, volume ((γ ω '' Icc 0 1) ∩ D) = 0 :=
  hlaw.ae_of_six (Q := fun c ↦ volume ((c '' Icc 0 1) ∩ D) = 0)
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ hm ht _ ↦
      volume_inter_transportedSLECurve_of_isSelfTouchingSLETrace hlaw.2.1 hφ hm ht

/-- Almost surely, the interior trace $\gamma_{\mathrm{perc}} \cap D$ of chordal $\mathrm{SLE}_6$
has Hausdorff dimension $7 / 4$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_dimH_inter_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ) :
    ∀ᵐ ω ∂P, dimH ((γ ω '' Icc 0 1) ∩ D) = ENNReal.ofReal (7 / 4) :=
  hlaw.ae_of_six (Q := fun c ↦ dimH ((c '' Icc 0 1) ∩ D) = ENNReal.ofReal (7 / 4))
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ hm _ hd ↦ dimH_inter_transportedSLECurve_of_dimH hlaw.2.1 hφ hm hd

/-- When $\dim_{\mathcal{H}}(\partial D) \le 1$, a chordal $\mathrm{SLE}_6$ percolation
scaling-limit curve almost surely has full-closure Hausdorff dimension $7 / 4$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_dimH_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ)
    (hfr : dimH (frontier D) ≤ 1) :
    ∀ᵐ ω ∂P, dimH (γ ω '' Icc 0 1) = ENNReal.ofReal (7 / 4) :=
  hlaw.ae_of_six (Q := fun c ↦ dimH (c '' Icc 0 1) = ENNReal.ofReal (7 / 4))
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ hm _ hd ↦ dimH_transportedSLECurve_of_dimH_frontier_le_one hlaw.2.1 hφ hm hd hfr

/-- When $\dim_{\mathcal{H}}(\partial D) \le 1$, a chordal $\mathrm{SLE}_6$ percolation
scaling-limit curve almost surely has full-closure planar Lebesgue measure $0$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_volume_zero_of_six {D : Set ℂ} {a b : ℂ} {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ} (hlaw : IsChordalSLECurveLaw 6 D a b P γ)
    (hfr : dimH (frontier D) ≤ 1) :
    ∀ᵐ ω ∂P, volume (γ ω '' Icc 0 1) = 0 :=
  hlaw.ae_of_six (Q := fun c ↦ volume (c '' Icc 0 1) = 0)
    (fun _ hα _ _ heq h ↦ image_Icc_eq_of_isUnitIntervalReparam hα heq ▸ h)
    fun _ _ _ hφ hm _ hd ↦ volume_transportedSLECurve_of_dimH_frontier_le_one hlaw.2.1 hφ hm hd hfr

/-- In the space-filling regime $\kappa \ge 8$, a chordal $\mathrm{SLE}_\kappa$ curve in $(D, a, b)$
almost surely covers all of $\overline{D}$. -/
@[megatheorem_corollary]
theorem IsChordalSLECurveLaw.ae_image_eq_closure_of_ge_eight {κ : ℝ} (hκ : 8 ≤ κ)
    {D : Set ℂ} {a b : ℂ} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {γ : Ω → ℝ → ℂ}
    (hlaw : IsChordalSLECurveLaw κ D a b P γ) :
    ∀ᵐ ω ∂P, γ ω '' Icc 0 1 = closure D := by
  have hb_cl : b ∈ closure D := ((isChordalDomain_iff D a b).mp hlaw.2.1).2.2.1.1
  obtain ⟨Ω₀, _, P₀, _, B₀, _, γ₀, φ, hB₀, hφ, hae₀, _, hP⟩ := hlaw.2.2.2.2
  obtain ⟨_, _, hae₁⟩ := (rohde_schramm_beffara.{0} (by linarith : 0 < κ)).1 P₀ B₀ hB₀
  refine hP {c | c '' Icc 0 1 = closure D}
    (fun _ hα _ _ heq h ↦ by
      change _ '' Icc 0 1 = closure D
      rwa [image_Icc_eq_of_isUnitIntervalReparam hα heq]) ?_
  filter_upwards [hae₀, hae₁] with ω₀ h₀ h₁
  have heq := eqOn_Ici_of_isRohdeSchrammTrace h₀ h₁.1
  have hsf : γ₀ ω₀ '' Ici (0 : ℝ) = {z : ℂ | 0 ≤ z.im} := by
    rw [heq.image_eq]; exact h₁.2.2.2.1 hκ
  change transportedSLECurve φ b (γ₀ ω₀) '' Icc 0 1 = closure D
  rw [transportedSLECurve_image_Icc, hsf, hφ.bijOn_closedUpperHalfPlane.image_eq,
    insert_sdiff_singleton, insert_eq_of_mem hb_cl]

/-- Every Cardy equilateral-triangle map $\varphi$ on a topological quad $(D; a, b, c, d)$
evaluates at the fourth boundary point $d$ to `cardyQuadCrossingLimit D a b c d`. -/
@[megatheorem_corollary]
theorem cardyTriangleMap_eval_fourth {D : Set ℂ} {a b c d : ℂ} (hq : IsTopologicalQuad D a b c d)
    {φ : ℂ → ℂ} (hφ : IsCardyTriangleMap D a b c φ) :
    φ d = (cardyQuadCrossingLimit D a b c d : ℂ) := by
  obtain ⟨φ₁, hφ₁, hd₁⟩ := ((smirnov_percolation_sle6.{0}).1 D a b c d hq).1
  rcases (isTopologicalQuad_iff D a b c d).mp hq with
    ⟨_, _, _, _, θ₄, _, _, _, _, φ₀, _, _, _, hb₀, _, _, _, rfl⟩
  have hd_cl : φ₀ (Complex.exp (θ₄ * I)) ∈ closure D := hb₀.mapsTo (by simp)
  exact (eqOn_closure_of_isCardyTriangleMap hφ hφ₁ hd_cl).trans hd₁

/-- On a conformally symmetric quad $(D; a, b, c, d)$, every Cardy triangle map sends the fourth
boundary point $d$ to $1 / 2$. -/
@[megatheorem_corollary]
theorem cardyTriangleMap_eval_eq_half_of_symmetric {D : Set ℂ} {a b c d : ℂ}
    (hsym : IsConformallySymmetricQuad D a b c d) {φ : ℂ → ℂ} (hφ : IsCardyTriangleMap D a b c φ) :
    φ d = (1 / 2 : ℂ) := by
  have hq : IsTopologicalQuad D a b c d := ((isConformallySymmetricQuad_iff D a b c d).mp hsym).1
  rw [cardyTriangleMap_eval_fourth hq hφ, cardyQuadCrossingLimit_eq_half_of_symmetric hsym]
  push_cast; rfl

/-- On any conformally symmetric quad $(D; a, b, c, d)$, critical triangular site-percolation
crossing probabilities along any hexagonal-dual quad approximation converge to $1 / 2$. -/
@[megatheorem_corollary]
theorem tendsto_percolation_crossingProb_half_of_symmetric.{u} {D : Set ℂ} {a b c d : ℂ}
    (hsym : IsConformallySymmetricQuad D a b c d) {V arcAB arcCD : ℝ → Set ℂ}
    (happrox : IsHexPercolationQuadApprox D a b c d V arcAB arcCD)
    (Ω_p : ℝ → Type u) [∀ δ, MeasurableSpace (Ω_p δ)] (P_δ : ∀ δ, Measure (Ω_p δ))
    (η_δ : ∀ δ, rescaledTriangularLattice δ → Ω_p δ → Bool)
    (hcrit : ∀ᶠ δ in 𝓝[>] 0, IsCriticalSitePercolationLaw δ (P_δ δ) (η_δ δ)) :
    Tendsto
      (fun δ ↦ (P_δ δ).real {ω | HasOpenPlusClusterCrossing δ (V δ) (arcAB δ) (arcCD δ)
        (extendTriangularSiteConfig δ (fun v ↦ η_δ δ v ω))})
      (𝓝[>] 0) (𝓝 (1 / 2 : ℝ)) := by
  have hq : IsTopologicalQuad D a b c d := ((isConformallySymmetricQuad_iff D a b c d).mp hsym).1
  rw [← cardyQuadCrossingLimit_eq_half_of_symmetric hsym]
  exact ((smirnov_percolation_sle6.{u}).1 D a b c d hq).2 V arcAB arcCD happrox Ω_p P_δ η_δ hcrit

end Corollaries

end ProbabilityTheory
