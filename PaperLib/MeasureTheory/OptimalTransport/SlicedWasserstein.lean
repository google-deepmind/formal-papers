module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Basic
public import TauCeti.Probability.Quantile
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Measurable
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.OneDimensional
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Pushforward
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# Projected, Sliced, and Max-Sliced Wasserstein Geometry

This module develops projected, sliced, and max-sliced Wasserstein extended distances on general
measurable spaces, Polish extended pseudometric targets, real seminormed spaces, real Hilbert
spaces, and separable real Banach spaces, building on `TauCeti.wassersteinEDist`,
`TauCeti.measurable_wassersteinEDist`, `TauCeti.wassersteinEDist_map_le_mul_of_exists_isCoupling`,
`TauCeti.wassersteinEDist_eq_eLpNorm_quantile_sub`, and
`TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub`.

## Main declarations

- `MeasureTheory.projectedWassersteinEDist`, `MeasureTheory.slicedWassersteinEDist`,
  `MeasureTheory.maxSlicedWassersteinEDist`: projected, sliced, and max-sliced `p`-Wasserstein
  extended distances.
- `MeasureTheory.maxSlicedWassersteinEDist_eq_iSup_inner`: Fréchet–Riesz inner-product formula.
- `MeasureTheory.slicedWassersteinEDist_mono_exponent`,
  `MeasureTheory.maxSlicedWassersteinEDist_mono_exponent`,
  `MeasureTheory.measurable_projectedWassersteinEDist`,
  `MeasureTheory.slicedWassersteinEDist_triangle`,
  `MeasureTheory.maxSlicedWassersteinEDist_triangle`: monotonicity, Giry measurability, and
  Minkowski triangle inequalities.
- `MeasureTheory.slicedWassersteinEDist_le_maxSlicedWassersteinEDist`,
  `MeasureTheory.maxSlicedWassersteinEDist_le_wassersteinEDist`,
  `MeasureTheory.maxSlicedWassersteinEDist_dirac_dirac`: comparison hierarchy and Dirac calibration.
- `MeasureTheory.slicedWassersteinEDist_rpow_eq_lintegral_quantile`,
  `MeasureTheory.slicedWassersteinEDist_one_eq_lintegral_cdf`: 1D quantile and CDF representations.
- `MeasureTheory.maxSlicedWassersteinEDist_eq_zero_iff`,
  `MeasureTheory.planarFirstCoord_sliced_vs_maxSliced`: Cramér–Wold separation and planar witness.
-/

public section

noncomputable section

open ProbabilityTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

namespace MeasureTheory

section Definitions

variable {Θ X Z : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Z]

/-- The projected `p`-Wasserstein extended distance of two measures `μ, ν` on `X` along a map
`φ : X → Z`, defined as `TauCeti.wassersteinEDist p (μ.map φ) (ν.map φ)`. -/
def projectedWassersteinEDist [EDist Z] (p : ℝ≥0∞) (φ : X → Z) (μ ν : Measure X) : ℝ≥0∞ :=
  TauCeti.wassersteinEDist p (μ.map φ) (ν.map φ)

/-- Definitional equation for `MeasureTheory.projectedWassersteinEDist`. -/
theorem projectedWassersteinEDist_def [EDist Z] (p : ℝ≥0∞) (φ : X → Z) (μ ν : Measure X) :
    projectedWassersteinEDist p φ μ ν = TauCeti.wassersteinEDist p (μ.map φ) (ν.map φ) :=
  by rw [projectedWassersteinEDist]

/-- Along the identity projection, `MeasureTheory.projectedWassersteinEDist` reduces to
`TauCeti.wassersteinEDist`. -/
@[simp, grind =]
theorem projectedWassersteinEDist_id {Y : Type*} [MeasurableSpace Y] [EDist Y] (p : ℝ≥0∞)
    (μ ν : Measure Y) : projectedWassersteinEDist p id μ ν = TauCeti.wassersteinEDist p μ ν := by
  simp [projectedWassersteinEDist]

/-- At exponent `0`, the projected Wasserstein extended distance vanishes whenever the pushforward
measures admit a coupling and the target extended distance is jointly measurable. -/
theorem projectedWassersteinEDist_exponent_zero [EDist Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) {φ : X → Z} {μ ν : Measure X}
    (hcoup : ∃ π, TauCeti.IsCoupling π (μ.map φ) (ν.map φ)) :
    projectedWassersteinEDist 0 φ μ ν = 0 :=
  TauCeti.wassersteinEDist_exponent_zero hd hcoup

/-- The sliced `p`-Wasserstein extended distance of `μ` and `ν` with respect to an indexed family
of projections `Φ : Θ → X → Z` and a slicing measure `σ` on `Θ`, defined as the `L^p(σ)` seminorm
of `θ ↦ projectedWassersteinEDist p (Φ θ) μ ν`. -/
def slicedWassersteinEDist [EDist Z] (p : ℝ≥0∞) (Φ : Θ → X → Z) (σ : Measure Θ)
    (μ ν : Measure X) : ℝ≥0∞ :=
  eLpNorm (fun θ ↦ projectedWassersteinEDist p (Φ θ) μ ν) p σ

/-- Definitional equation for `MeasureTheory.slicedWassersteinEDist`. -/
theorem slicedWassersteinEDist_def [EDist Z] (p : ℝ≥0∞) (Φ : Θ → X → Z) (σ : Measure Θ)
    (μ ν : Measure X) : slicedWassersteinEDist p Φ σ μ ν =
      eLpNorm (fun θ ↦ projectedWassersteinEDist p (Φ θ) μ ν) p σ := by rw [slicedWassersteinEDist]

/-- With the zero slicing measure, `MeasureTheory.slicedWassersteinEDist` vanishes. -/
@[simp, grind =]
theorem slicedWassersteinEDist_measure_zero [EDist Z] (p : ℝ≥0∞) (Φ : Θ → X → Z)
    (μ ν : Measure X) : slicedWassersteinEDist p Φ (0 : Measure Θ) μ ν = 0 := by
  simp [slicedWassersteinEDist]

/-- At exponent `0`, `slicedWassersteinEDist 0 Φ σ μ ν = 0` whenever the directional profile
`θ ↦ projectedWassersteinEDist 0 (Φ θ) μ ν` is `σ`-almost everywhere strongly measurable. -/
@[simp, grind =]
theorem slicedWassersteinEDist_exponent_zero [EDist Z] {Φ : Θ → X → Z} {σ : Measure Θ}
    {μ ν : Measure X}
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist 0 (Φ θ) μ ν) σ) :
    slicedWassersteinEDist 0 Φ σ μ ν = 0 := eLpNorm_exponent_zero hm

/-- For `0 < p < ∞` and a `σ`-almost everywhere strongly measurable projected distance profile,
`slicedWassersteinEDist` equals `(∫⁻ θ, projectedWassersteinEDist p (Φ θ) μ ν ^ p ∂σ) ^ (1 / p)`. -/
theorem slicedWassersteinEDist_eq_lintegral_rpow [EDist Z] {p : ℝ≥0∞} (hp0 : p ≠ 0)
    (hp_top : p ≠ ∞) {Φ : Θ → X → Z} {σ : Measure Θ} {μ ν : Measure X}
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist p (Φ θ) μ ν) σ) :
    slicedWassersteinEDist p Φ σ μ ν =
      (∫⁻ θ, projectedWassersteinEDist p (Φ θ) μ ν ^ p.toReal ∂σ) ^ (1 / p.toReal) := by
  rw [slicedWassersteinEDist, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hp_top hm]
  simp only [eNorm_eq_self]

/-- At exponent `p = ∞`, `slicedWassersteinEDist` equals `eLpNormEssSup` whenever the directional
projected distance profile is `σ`-almost everywhere strongly measurable. -/
theorem slicedWassersteinEDist_top_eq_eLpNormEssSup [EDist Z] {Φ : Θ → X → Z} {σ : Measure Θ}
    {μ ν : Measure X}
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist ∞ (Φ θ) μ ν) σ) :
    slicedWassersteinEDist ∞ Φ σ μ ν =
      eLpNormEssSup (fun θ ↦ projectedWassersteinEDist ∞ (Φ θ) μ ν) σ := eLpNorm_exponent_top hm

end Definitions

section MaxSlicedDefinitions

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]

/-- The max-sliced `p`-Wasserstein extended distance on a real seminormed space `E`, defined as the
supremum of `TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ)` over `ℓ : StrongDual ℝ E` with
`‖ℓ‖ ≤ 1`. -/
def maxSlicedWassersteinEDist (p : ℝ≥0∞) (μ ν : Measure E) : ℝ≥0∞ :=
  ⨆ (ℓ : StrongDual ℝ E) (_ : ‖ℓ‖ ≤ 1), TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ)

/-- Definitional equation for `MeasureTheory.maxSlicedWassersteinEDist`. -/
theorem maxSlicedWassersteinEDist_def (p : ℝ≥0∞) (μ ν : Measure E) :
    maxSlicedWassersteinEDist p μ ν = ⨆ (ℓ : StrongDual ℝ E) (_ : ‖ℓ‖ ≤ 1),
      TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) := by rw [maxSlicedWassersteinEDist]

/-- Every `ℓ : StrongDual ℝ E` with `‖ℓ‖ ≤ 1` bounds `maxSlicedWassersteinEDist` from below. -/
theorem le_maxSlicedWassersteinEDist {p : ℝ≥0∞} {μ ν : Measure E} {ℓ : StrongDual ℝ E}
    (hℓ : ‖ℓ‖ ≤ 1) :
    TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) ≤ maxSlicedWassersteinEDist p μ ν :=
  le_iSup₂ (f := fun (ℓ : StrongDual ℝ E) (_ : ‖ℓ‖ ≤ 1) ↦
    TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ)) ℓ hℓ

/-- An upper bound valid on all `ℓ` with `‖ℓ‖ ≤ 1` bounds `maxSlicedWassersteinEDist` from above. -/
theorem maxSlicedWassersteinEDist_le {p c : ℝ≥0∞} {μ ν : Measure E}
    (h : ∀ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 → TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) ≤ c) :
    maxSlicedWassersteinEDist p μ ν ≤ c := iSup₂_le h

/-- `a < maxSlicedWassersteinEDist p μ ν` holds iff some `ℓ` with `‖ℓ‖ ≤ 1` exceeds `a`. -/
theorem lt_maxSlicedWassersteinEDist_iff {p a : ℝ≥0∞} {μ ν : Measure E} :
    a < maxSlicedWassersteinEDist p μ ν ↔
      ∃ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 ∧ a < TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) := by
  simp only [maxSlicedWassersteinEDist, lt_iSup_iff, exists_prop]

/-- `maxSlicedWassersteinEDist p μ ν < a` holds iff there is a uniform bound `b < a` over
`‖ℓ‖ ≤ 1`. -/
theorem maxSlicedWassersteinEDist_lt_iff {p a : ℝ≥0∞} {μ ν : Measure E} :
    maxSlicedWassersteinEDist p μ ν < a ↔
      ∃ b < a, ∀ ℓ : StrongDual ℝ E, ‖ℓ‖ ≤ 1 →
        TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) ≤ b :=
  ⟨fun h ↦ ⟨maxSlicedWassersteinEDist p μ ν, h, fun _ hℓ ↦ le_maxSlicedWassersteinEDist hℓ⟩,
    fun ⟨_, hba, hb⟩ ↦ (maxSlicedWassersteinEDist_le hb).trans_lt hba⟩

/-- At exponent `0`, `maxSlicedWassersteinEDist 0 μ ν = 0` when `μ, ν` admit a coupling and open
sets of `E` are measurable. -/
@[simp, grind =]
theorem maxSlicedWassersteinEDist_exponent_zero [OpensMeasurableSpace E] {μ ν : Measure E}
    (hcoup : ∃ π, TauCeti.IsCoupling π μ ν) :
    maxSlicedWassersteinEDist 0 μ ν = 0 := by
  obtain ⟨π, hπ⟩ := hcoup
  refine nonpos_iff_eq_zero.mp (maxSlicedWassersteinEDist_le fun ℓ _ ↦ ?_)
  exact (TauCeti.wassersteinEDist_exponent_zero measurable_edist
    ⟨_, hπ.map ℓ.continuous.measurable ℓ.continuous.measurable⟩).le

end MaxSlicedDefinitions

section HilbertRepresentation

/-- On a complete real inner product space `H`, Fréchet–Riesz duality (`InnerProductSpace.toDual`)
identifies `maxSlicedWassersteinEDist` with the supremum over `u : H` (`‖u‖ ≤ 1`) of the
one-dimensional Wasserstein distances along `x ↦ ⟪u, x⟫`. -/
theorem maxSlicedWassersteinEDist_eq_iSup_inner
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] (p : ℝ≥0∞) (μ ν : Measure H) :
    maxSlicedWassersteinEDist p μ ν =
      ⨆ (u : H) (_ : ‖u‖ ≤ 1),
        TauCeti.wassersteinEDist p (μ.map fun x ↦ ⟪u, x⟫) (ν.map fun x ↦ ⟪u, x⟫) := by
  rw [maxSlicedWassersteinEDist, ← (InnerProductSpace.toDual ℝ H).toEquiv.iSup_comp]
  refine iSup_congr fun u ↦ ?_
  have hcoe : (InnerProductSpace.toDual ℝ H).toEquiv u = (InnerProductSpace.toDual ℝ H) u := rfl
  have hnorm : ‖(InnerProductSpace.toDual ℝ H) u‖ = ‖u‖ :=
    (InnerProductSpace.toDual ℝ H).norm_map u
  have happ : (⇑((InnerProductSpace.toDual ℝ H) u) : H → ℝ) = fun x ↦ ⟪u, x⟫ :=
    funext fun _ ↦ InnerProductSpace.toDual_apply_apply
  rw [hcoe, hnorm, happ]

end HilbertRepresentation

private theorem not_aestronglyMeasurable_bool_bot
    {g : Bool → ℝ≥0∞} (hne : g false ≠ g true) :
    let _ : MeasurableSpace Bool := ⊥
    ¬ AEStronglyMeasurable g (Measure.dirac true) := by
  intro _ haesm
  let σ : Measure Bool := Measure.dirac true
  have hσ_univ : σ univ = 1 := Measure.dirac_apply_of_mem (mem_univ _)
  have hσ_ne : ∀ s : Set Bool, s.Nonempty → σ s = 1 := fun s hs ↦ by
    rw [measure_eq_iInf]
    refine le_antisymm ((iInf₂_le univ (subset_univ s)).trans
      ((iInf_le _ MeasurableSet.univ).trans hσ_univ.le))
      (le_iInf₂ fun t hst ↦ le_iInf fun ht ↦ ?_)
    rcases MeasurableSpace.measurableSet_bot_iff.mp ht with rfl | rfl
    · exact (hs.ne_empty (subset_empty_iff.mp hst)).elim
    · exact hσ_univ.ge
  let h := haesm.mk g
  have hh_set : MeasurableSet (h ⁻¹' {h false}) :=
    haesm.stronglyMeasurable_mk.measurable (measurableSet_singleton (h false))
  have hh_const : h false = h true := by
    rcases MeasurableSpace.measurableSet_bot_iff.mp hh_set with hemp | huniv
    · have hm0 : false ∈ h ⁻¹' {h false} := rfl; rw [hemp] at hm0; exact hm0.elim
    · exact (mem_singleton_iff.mp (show true ∈ h ⁻¹' {h false} from huniv ▸ mem_univ _)).symm
  have heq_all : ∀ θ, g θ = h θ := fun θ ↦ by
    by_contra hne'
    exact one_ne_zero ((hσ_ne _ ⟨θ, hne'⟩).symm.trans (haesm.ae_eq_mk : σ {x | g x ≠ h x} = 0))
  exact hne ((heq_all false).trans (hh_const.trans (heq_all true).symm))

private theorem slicedWassersteinEDist_bool_bot_eq_top {X Z : Type*} [MeasurableSpace X]
    [MeasurableSpace Z] [EDist Z] {p : ℝ≥0∞} {Φ : Bool → X → Z} {μ ν : Measure X}
    (hne : projectedWassersteinEDist p (Φ false) μ ν ≠ projectedWassersteinEDist p (Φ true) μ ν) :
    let _ : MeasurableSpace Bool := ⊥
    slicedWassersteinEDist p Φ (Measure.dirac true) μ ν = ∞ :=
  eLpNorm_of_not_aestronglyMeasurable (not_aestronglyMeasurable_bool_bot hne)

section PseudometricAndMonotonicity

variable {Θ X Z : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Z]

/-- Projected Wasserstein distance vanishes on the diagonal when `(Z, d_Z)` has a measurable
diagonal (`[MeasurableEq Z]`). -/
@[simp, grind =]
theorem projectedWassersteinEDist_self [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]
    [MeasurableEq Z] (p : ℝ≥0∞) (φ : X → Z) (μ : Measure X) :
    projectedWassersteinEDist p φ μ μ = 0 := TauCeti.wassersteinEDist_self p (μ.map φ)

/-- Sliced Wasserstein distance vanishes on the diagonal when `(Z, d_Z)` has a measurable diagonal
(`[MeasurableEq Z]`). -/
@[simp, grind =]
theorem slicedWassersteinEDist_self [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]
    [MeasurableEq Z] (p : ℝ≥0∞) (Φ : Θ → X → Z) (σ : Measure Θ) (μ : Measure X) :
    slicedWassersteinEDist p Φ σ μ μ = 0 := by simp [slicedWassersteinEDist]

/-- Max-sliced Wasserstein distance vanishes on the diagonal for every measure on `E`. -/
@[simp, grind =]
theorem maxSlicedWassersteinEDist_self {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (p : ℝ≥0∞) (μ : Measure E) :
    maxSlicedWassersteinEDist p μ μ = 0 := by simp [maxSlicedWassersteinEDist]

/-- Symmetry of `projectedWassersteinEDist` for a symmetric jointly measurable target distance. -/
theorem projectedWassersteinEDist_comm [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) (φ : X → Z) (μ ν : Measure X) :
    projectedWassersteinEDist p φ μ ν = projectedWassersteinEDist p φ ν μ :=
  TauCeti.wassersteinEDist_comm hd p _ _

/-- Symmetry of `slicedWassersteinEDist` for a symmetric jointly measurable target distance. -/
theorem slicedWassersteinEDist_comm [TopologicalSpace Z] [WeakPseudoEMetricSpace Z]
    (hd : Measurable fun z : Z × Z ↦ edist z.1 z.2) (p : ℝ≥0∞) (Φ : Θ → X → Z) (σ : Measure Θ)
    (μ ν : Measure X) :
    slicedWassersteinEDist p Φ σ μ ν = slicedWassersteinEDist p Φ σ ν μ := by
  simp_rw [slicedWassersteinEDist, projectedWassersteinEDist_comm hd]

/-- Symmetry of `maxSlicedWassersteinEDist` for arbitrary measures on a real seminormed space. -/
theorem maxSlicedWassersteinEDist_comm {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] (p : ℝ≥0∞) (μ ν : Measure E) :
    maxSlicedWassersteinEDist p μ ν = maxSlicedWassersteinEDist p ν μ := by
  simp_rw [maxSlicedWassersteinEDist, TauCeti.wassersteinEDist_comm measurable_edist]

private theorem measurable_probabilityMeasure_map_uncurry
    {Φ : Θ → X → Z} (hΦ : Measurable (Function.uncurry Φ))
    (μ : Measure X) [IsProbabilityMeasure μ] :
    Measurable fun θ : Θ ↦
      (⟨μ.map (Φ θ), (Measure.isProbabilityMeasure_map_iff
        hΦ.of_uncurry_left.aemeasurable).2 inferInstance⟩ : ProbabilityMeasure Z) := by
  refine (Measure.measurable_of_measurable_coe (fun θ ↦ μ.map (Φ θ)) fun s hs ↦ ?_).subtype_mk
  simp_rw [Measure.map_apply hΦ.of_uncurry_left hs]
  exact measurable_measure_prodMk_left (hΦ hs)

/-- On an extended pseudometric Polish Borel target `Z`, if `(θ, x) ↦ Φ θ x` is jointly measurable
and `μ, ν` are probability measures on `X`, then `θ ↦ projectedWassersteinEDist p (Φ θ) μ ν` is
measurable for every `p : ℝ≥0∞` (including `p = ∞`). -/
theorem measurable_projectedWassersteinEDist [PseudoEMetricSpace Z] [PolishSpace Z] [BorelSpace Z]
    {Φ : Θ → X → Z} (hΦ : Measurable (Function.uncurry Φ)) (p : ℝ≥0∞)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    Measurable fun θ : Θ ↦ projectedWassersteinEDist p (Φ θ) μ ν :=
  (TauCeti.measurable_wassersteinEDist p).comp
    ((measurable_probabilityMeasure_map_uncurry hΦ μ).prodMk
      (measurable_probabilityMeasure_map_uncurry hΦ ν))

/-- At exponent `0`, `slicedWassersteinEDist 0 Φ σ μ ν = 0` for probability measures `μ, ν` on `X`
and any jointly measurable family `Φ : Θ → X → Z` into an extended pseudometric Polish Borel
space. -/
theorem slicedWassersteinEDist_exponent_zero_of_uncurry [PseudoEMetricSpace Z] [PolishSpace Z]
    [BorelSpace Z] {Φ : Θ → X → Z} (hΦ : Measurable (Function.uncurry Φ)) (σ : Measure Θ)
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinEDist 0 Φ σ μ ν = 0 :=
  slicedWassersteinEDist_exponent_zero
    (measurable_projectedWassersteinEDist hΦ 0 μ ν).aestronglyMeasurable

/-- Monotonicity of `slicedWassersteinEDist` in `0 ≤ p ≤ q ≤ ∞` when `μ, σ` are probability
measures, `Φ θ` is `μ`-a.e. measurable for `σ`-a.e. `θ`, and the `p`-profile is `σ`-a.e. strongly
measurable. -/
theorem slicedWassersteinEDist_mono_exponent_of_aestronglyMeasurable [EDist Z] {p q : ℝ≥0∞}
    (hpq : p ≤ q) {Φ : Θ → X → Z} {σ : Measure Θ} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hΦ : ∀ᵐ θ ∂σ, AEMeasurable (Φ θ) μ)
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist p (Φ θ) μ ν) σ) :
    slicedWassersteinEDist p Φ σ μ ν ≤ slicedWassersteinEDist q Φ σ μ ν := by
  rw [slicedWassersteinEDist, slicedWassersteinEDist]
  refine (eLpNorm_mono_eNorm_ae hm ?_).trans (eLpNorm_le_eLpNorm_of_exponent_le hpq)
  filter_upwards [hΦ] with θ hθ
  have : IsProbabilityMeasure (μ.map (Φ θ)) :=
    (Measure.isProbabilityMeasure_map_iff hθ).2 inferInstance
  simp only [eNorm_eq_self, projectedWassersteinEDist]
  exact TauCeti.wassersteinEDist_mono_exponent hpq (μ.map (Φ θ)) (ν.map (Φ θ))

/-- Monotonicity of `slicedWassersteinEDist` in `0 ≤ p ≤ q ≤ ∞` for probability measures `μ, ν` on
`X`, probability measure `σ` on `Θ`, and jointly measurable `Φ : Θ → X → Z` into a Polish Borel
extended pseudometric space. -/
theorem slicedWassersteinEDist_mono_exponent [PseudoEMetricSpace Z] [PolishSpace Z] [BorelSpace Z]
    {p q : ℝ≥0∞} (hpq : p ≤ q) {Φ : Θ → X → Z} (hΦ : Measurable (Function.uncurry Φ))
    (σ : Measure Θ) (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure σ] :
    slicedWassersteinEDist p Φ σ μ ν ≤ slicedWassersteinEDist q Φ σ μ ν :=
  slicedWassersteinEDist_mono_exponent_of_aestronglyMeasurable hpq
    (.of_forall fun _ ↦ hΦ.of_uncurry_left.aemeasurable)
    (measurable_projectedWassersteinEDist hΦ p μ ν).aestronglyMeasurable

/-- Counterexample showing that `slicedWassersteinEDist_mono_exponent` fails without `σ`-almost
everywhere measurability of the lower-exponent profile (`SW_1 = ∞` while `SW_∞ = 2`). -/
theorem not_forall_slicedWassersteinEDist_mono_exponent :
    ¬ ∀ (Θ : Type) [MeasurableSpace Θ] (σ : Measure Θ) [IsProbabilityMeasure σ]
        (μ ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ] (Φ : Θ → ℝ × ℝ → ℝ),
        (∀ᵐ θ ∂σ, AEMeasurable (Φ θ) μ) →
        slicedWassersteinEDist 1 Φ σ μ ν ≤ slicedWassersteinEDist ∞ Φ σ μ ν := by
  intro h_all
  let _ : MeasurableSpace Bool := ⊥
  let σ : Measure Bool := Measure.dirac true
  have : IsProbabilityMeasure σ := ⟨Measure.dirac_apply_of_mem (mem_univ _)⟩
  let μ : Measure (ℝ × ℝ) := Measure.dirac (0, 0)
  let ν₀ : Measure ℝ := (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (2 : ℝ≥0∞)⁻¹ • Measure.dirac 2
  have : IsProbabilityMeasure ν₀ := ⟨by
    simp only [ν₀, FunLike.coe_add, Pi.add_apply, smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one]
    exact ENNReal.inv_two_add_inv_two⟩
  let ν : Measure (ℝ × ℝ) := ν₀.prod (Measure.dirac 2)
  let Φ : Bool → ℝ × ℝ → ℝ := fun | false => Prod.fst | true => Prod.snd
  have hΦ : ∀ θ, Measurable (Φ θ) := fun θ ↦ by cases θ <;> fun_prop
  have hle := @h_all Bool ⊥ σ inferInstance μ ν inferInstance Φ
    (.of_forall fun θ ↦ (hΦ θ).aemeasurable)
  have hμ0 : μ.map (Φ false) = Measure.dirac 0 := Measure.map_dirac' measurable_fst (0, 0)
  have hμ1 : μ.map (Φ true) = Measure.dirac 0 := Measure.map_dirac' measurable_snd (0, 0)
  have hν0 : ν.map (Φ false) = ν₀ := Measure.fst_prod
  have hν1 : ν.map (Φ true) = Measure.dirac 2 := Measure.snd_prod
  have hm : Measurable fun y : ℝ ↦ edist (0 : ℝ) y := measurable_edist_right
  have hed2 : edist (0 : ℝ) 2 = 2 := by rw [edist_dist, Real.dist_eq, zero_sub, abs_neg]; norm_num
  have hg1_0 : projectedWassersteinEDist 1 (Φ false) μ ν = 1 := by
    rw [projectedWassersteinEDist_def, hμ0, hν0, TauCeti.wassersteinEDist_dirac_left
      measurable_edist, eLpNorm_one_eq_lintegral_eNorm hm.aestronglyMeasurable]
    simp only [ν₀, eNorm_eq_self, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul]
    rw [lintegral_dirac' _ hm, lintegral_dirac' _ hm, edist_self, mul_zero, zero_add, hed2,
      ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]
  have hg1_1 : projectedWassersteinEDist 1 (Φ true) μ ν = 2 := by
    rw [projectedWassersteinEDist_def, hμ1, hν1,
      TauCeti.wassersteinEDist_dirac_dirac one_ne_zero, hed2]
  have hinv0 : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hgtop_0 : projectedWassersteinEDist ∞ (Φ false) μ ν = 2 := by
    rw [projectedWassersteinEDist_def, hμ0, hν0, TauCeti.wassersteinEDist_dirac_left
      measurable_edist, eLpNorm_exponent_top hm.aestronglyMeasurable, eLpNormEssSup_add_measure]
    simp [eLpNormEssSup, essSup_ennreal_smul_measure hinv0]
  have hgtop_1 : projectedWassersteinEDist ∞ (Φ true) μ ν = 2 := by
    rw [projectedWassersteinEDist_def, hμ1, hν1,
      TauCeti.wassersteinEDist_dirac_dirac ENNReal.top_ne_zero, hed2]
  have h_lhs : slicedWassersteinEDist 1 Φ σ μ ν = ∞ :=
    slicedWassersteinEDist_bool_bot_eq_top (by rw [hg1_0, hg1_1]; norm_num)
  have h_rhs : slicedWassersteinEDist ∞ Φ σ μ ν = 2 := by
    have hconst : (fun θ ↦ projectedWassersteinEDist ∞ (Φ θ) μ ν) = fun _ ↦ (2 : ℝ≥0∞) :=
      funext fun θ ↦ by cases θ <;> simp [hgtop_0, hgtop_1]
    rw [slicedWassersteinEDist_def, hconst,
      eLpNorm_const _ ENNReal.top_ne_zero (IsProbabilityMeasure.ne_zero σ)]
    simp
  rw [h_lhs, h_rhs] at hle
  exact ENNReal.ofNat_ne_top (top_unique hle)

/-- Monotonicity of `maxSlicedWassersteinEDist` in `0 ≤ p ≤ q ≤ ∞` on a real seminormed space with
measurable open sets when `μ` is a probability measure. -/
theorem maxSlicedWassersteinEDist_mono_exponent {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [OpensMeasurableSpace E] {p q : ℝ≥0∞} (hpq : p ≤ q)
    (μ ν : Measure E) [IsProbabilityMeasure μ] :
    maxSlicedWassersteinEDist p μ ν ≤ maxSlicedWassersteinEDist q μ ν := by
  refine iSup₂_mono fun ℓ _ ↦ ?_
  have : IsProbabilityMeasure (μ.map ℓ) :=
    (Measure.isProbabilityMeasure_map_iff ℓ.continuous.measurable.aemeasurable).2 inferInstance
  exact TauCeti.wassersteinEDist_mono_exponent hpq (μ.map ℓ) (ν.map ℓ)

/-- Triangle inequality for `maxSlicedWassersteinEDist` (`1 ≤ p ≤ ∞`) on any real seminormed space
`(E, Σ_E)` whenever at least one of `μ, ρ, ν` is finite. -/
theorem maxSlicedWassersteinEDist_triangle_of_isFiniteMeasure {E : Type*}
    [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p)
    {μ ρ ν : Measure E} (hfin : IsFiniteMeasure μ ∨ IsFiniteMeasure ρ ∨ IsFiniteMeasure ν) :
    maxSlicedWassersteinEDist p μ ν ≤
      maxSlicedWassersteinEDist p μ ρ + maxSlicedWassersteinEDist p ρ ν := by
  refine maxSlicedWassersteinEDist_le fun ℓ hℓ ↦ ?_
  have tri_of_fin_mid (hρ : IsFiniteMeasure (ρ.map ℓ)) :
      TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) ≤
        maxSlicedWassersteinEDist p μ ρ + maxSlicedWassersteinEDist p ρ ν :=
    (TauCeti.wassersteinEDist_triangle measurable_edist hp (μ.map ℓ) (ρ.map ℓ) (ν.map ℓ)).trans
      (add_le_add (le_maxSlicedWassersteinEDist hℓ) (le_maxSlicedWassersteinEDist hℓ))
  rcases hfin with hμ | hρ | hν
  · exact (em (∃ π, TauCeti.IsCoupling π (μ.map ℓ) (ρ.map ℓ))).elim
      (fun ⟨_, hπ⟩ ↦ tri_of_fin_mid ⟨hπ.measure_univ_eq ▸ measure_lt_top (μ.map ℓ) univ⟩)
      fun hc ↦ by simp [top_unique
        ((TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hc p).ge.trans
          (le_maxSlicedWassersteinEDist hℓ))]
  · exact tri_of_fin_mid inferInstance
  · exact (em (∃ π, TauCeti.IsCoupling π (ρ.map ℓ) (ν.map ℓ))).elim
      (fun ⟨_, hπ⟩ ↦ tri_of_fin_mid ⟨hπ.measure_univ_eq.symm ▸ measure_lt_top (ν.map ℓ) univ⟩)
      fun hc ↦ by simp [top_unique
        ((TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hc p).ge.trans
          (le_maxSlicedWassersteinEDist hℓ))]

/-- Triangle inequality for `maxSlicedWassersteinEDist` (`1 ≤ p ≤ ∞`) on any real seminormed space
`(E, Σ_E)` when the intermediate measure `ρ` is finite. -/
theorem maxSlicedWassersteinEDist_triangle {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] {p : ℝ≥0∞} (hp : 1 ≤ p) (μ ρ : Measure E) [IsFiniteMeasure ρ]
    (ν : Measure E) :
    maxSlicedWassersteinEDist p μ ν ≤
      maxSlicedWassersteinEDist p μ ρ + maxSlicedWassersteinEDist p ρ ν :=
  maxSlicedWassersteinEDist_triangle_of_isFiniteMeasure hp (Or.inr (Or.inl inferInstance))

private theorem maxSliced_top_inf_dirac_zero_le_one {A : Set ℝ} (hA : MeasurableSet A)
    (hsub : A ⊆ Icc (0 : ℝ) 1) (hinf : A.Infinite) :
    maxSlicedWassersteinEDist ∞ (Measure.count.restrict A) ((∞ : ℝ≥0∞) • Measure.dirac 0) ≤ 1 := by
  let μ := Measure.count.restrict A
  let g : ℝ → ℝ × ℝ := fun r ↦ (r, 0)
  have hg : Measurable g := measurable_id.prodMk measurable_const
  have huniv : μ univ = ∞ := by rw [Measure.restrict_apply_univ, Measure.count_apply_infinite hinf]
  have hπ : TauCeti.IsCoupling (μ.map g) μ ((∞ : ℝ≥0∞) • Measure.dirac 0) :=
    ⟨by rw [Measure.fst, Measure.map_map measurable_fst hg]; exact Measure.map_id,
      by rw [Measure.snd, Measure.map_map measurable_snd hg]
         change μ.map (fun _ : ℝ ↦ (0 : ℝ)) = _; rw [Measure.map_const, huniv]⟩
  have hW : TauCeti.wassersteinEDist ∞ μ ((∞ : ℝ≥0∞) • Measure.dirac 0) ≤ 1 := by
    refine (TauCeti.wassersteinEDist_le hπ ∞).trans ?_
    rw [eLpNorm_map_measure measurable_edist.aestronglyMeasurable hg.aemeasurable,
      eLpNorm_exponent_top (measurable_edist.comp hg).aestronglyMeasurable, eLpNormEssSup]
    refine essSup_le_of_ae_le 1 ?_
    filter_upwards [ae_restrict_mem hA] with r hr
    rcases hsub hr with ⟨hr0, hr1⟩
    simp only [Function.comp_apply, g, eNorm_eq_self, edist_dist, Real.dist_eq, sub_zero]
    rw [abs_of_nonneg hr0, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hr1
  refine maxSlicedWassersteinEDist_le fun ℓ hℓ ↦ ?_
  refine (TauCeti.wassersteinEDist_map_le_mul_of_exists_isCoupling measurable_edist
    ℓ.continuous.measurable ℓ.lipschitzWith ⟨μ.map g, hπ⟩).trans ?_
  have hnorm : (‖ℓ‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hℓ
  exact (mul_le_mul' hnorm hW).trans (by simp)

/-- Counterexample showing that `maxSlicedWassersteinEDist_triangle` fails without finiteness on
infinite measures (`W̄_∞(μ, ρ) ≤ 1` and `W̄_∞(ρ, ν) ≤ 1`, whereas `W̄_∞(μ, ν) = ∞`). -/
theorem not_forall_maxSlicedWassersteinEDist_triangle :
    ¬ ∀ (μ ρ ν : Measure ℝ),
      maxSlicedWassersteinEDist ∞ μ ν ≤
        maxSlicedWassersteinEDist ∞ μ ρ + maxSlicedWassersteinEDist ∞ ρ ν := by
  intro h_all
  let S : Set ℝ := Set.range fun n : ℕ ↦ ((n + 1 : ℝ))⁻¹
  let μ : Measure ℝ := Measure.count.restrict S
  let ρ : Measure ℝ := (∞ : ℝ≥0∞) • Measure.dirac (0 : ℝ)
  let ν : Measure ℝ := Measure.count.restrict (Icc (0 : ℝ) 1)
  have hmS : MeasurableSet S := (Set.countable_range _).measurableSet
  have hno_coup : ¬ ∃ π : Measure (ℝ × ℝ), TauCeti.IsCoupling π μ ν := by
    rintro ⟨π, hπ⟩
    let x : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ))⁻¹
    let πn : ℕ → Measure (ℝ × ℝ) := fun n ↦ π.restrict ({x n} ×ˢ univ)
    have : ∀ n, IsFiniteMeasure (πn n) := fun n ↦ ⟨by
      rw [Measure.restrict_apply_univ, hπ.measure_prod_univ (measurableSet_singleton _)]
      exact (Measure.restrict_apply_le _ _).trans_lt (by simp)⟩
    have hcnt : (⋃ n : ℕ, {y : ℝ | 0 < πn n {z : ℝ × ℝ | z.2 = y}}).Countable :=
      countable_iUnion fun n ↦ Measure.countable_meas_level_set_pos measurable_snd
    have hsub : Icc (0 : ℝ) 1 ⊆ ⋃ n : ℕ, {y : ℝ | 0 < πn n {z : ℝ × ℝ | z.2 = y}} := by
      intro y hy
      by_contra hny
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt, nonpos_iff_eq_zero] at hny
      have hcov : S ×ˢ {y} ⊆ ⋃ n : ℕ, {z : ℝ × ℝ | z.2 = y} ∩ ({x n} ×ˢ univ) := fun ⟨_, _⟩ ↦ by
        rintro ⟨⟨n, rfl⟩, rfl⟩; exact mem_iUnion.mpr ⟨n, rfl, rfl, trivial⟩
      have hzero_S : π (S ×ˢ {y}) = 0 := nonpos_iff_eq_zero.mp <|
        (measure_mono hcov).trans <| (measure_iUnion_le _).trans <| by
          rw [nonpos_iff_eq_zero, tsum_eq_zero_iff]
          exact fun n ↦ (Measure.restrict_apply
            (measurable_snd (measurableSet_singleton y))).symm.trans (hny n)
      have hzero_Sc : π (Sᶜ ×ˢ {y}) = 0 := nonpos_iff_eq_zero.mp <|
        (measure_mono (prod_mono_right (subset_univ {y}))).trans <| by
          rw [hπ.measure_prod_univ hmS.compl, Measure.restrict_apply hmS.compl, compl_inter_self,
            measure_empty]
      have huniv_y : π (univ ×ˢ {y}) = 0 := by
        rw [← union_compl_self S, union_prod]; exact measure_union_null hzero_S hzero_Sc
      have hone_y : π (univ ×ˢ {y}) = 1 := by
        rw [hπ.measure_univ_prod (measurableSet_singleton y),
          Measure.restrict_apply (measurableSet_singleton y),
          inter_eq_left.mpr (singleton_subset_iff.mpr hy), Measure.count_singleton]
      exact zero_ne_one (huniv_y.symm.trans hone_y)
    have hvol0 : volume (Icc (0 : ℝ) 1) = 0 := (hcnt.mono hsub).measure_zero volume
    simp at hvol0
  have h_lhs : maxSlicedWassersteinEDist ∞ μ ν = ∞ := by
    refine top_unique (le_trans ?_ (le_maxSlicedWassersteinEDist ContinuousLinearMap.norm_id_le))
    simp only [ContinuousLinearMap.coe_id', Measure.map_id]
    exact (TauCeti.wassersteinEDist_eq_top_of_not_exists_isCoupling hno_coup ∞).ge
  have hS_sub : S ⊆ Icc (0 : ℝ) 1 := by
    rintro _ ⟨n, rfl⟩; exact ⟨by positivity, inv_le_one_of_one_le₀ (by linarith)⟩
  have hS_inf : S.Infinite := Set.infinite_range_of_injective fun _ _ h ↦ by
    exact_mod_cast add_right_cancel (inv_injective h)
  have hIcc_inf : (Icc (0 : ℝ) 1).Infinite := fun hfin_Icc ↦ by
    have hvol0 : volume (Icc (0 : ℝ) 1) = 0 := hfin_Icc.countable.measure_zero volume
    simp at hvol0
  have h_μρ : maxSlicedWassersteinEDist ∞ μ ρ ≤ 1 :=
    maxSliced_top_inf_dirac_zero_le_one hmS hS_sub hS_inf
  have h_ρν : maxSlicedWassersteinEDist ∞ ρ ν ≤ 1 := by
    rw [maxSlicedWassersteinEDist_comm]
    exact maxSliced_top_inf_dirac_zero_le_one measurableSet_Icc Subset.rfl hIcc_inf
  have hle2 : (∞ : ℝ≥0∞) ≤ 1 + 1 := h_lhs ▸ (h_all μ ρ ν).trans (add_le_add h_μρ h_ρν)
  norm_num at hle2

/-- Minkowski triangle inequality for `slicedWassersteinEDist` (`1 ≤ p ≤ ∞`) when `Z` is an
extended pseudometric Polish Borel space, `(θ, x) ↦ Φ θ x` is jointly measurable, and `μ, ρ, ν` are
probability measures on `X`. -/
theorem slicedWassersteinEDist_triangle [PseudoEMetricSpace Z] [PolishSpace Z] [BorelSpace Z]
    {Φ : Θ → X → Z} (hΦ : Measurable (Function.uncurry Φ)) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (σ : Measure Θ) (μ ρ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν] :
    slicedWassersteinEDist p Φ σ μ ν ≤
      slicedWassersteinEDist p Φ σ μ ρ + slicedWassersteinEDist p Φ σ ρ ν := by
  rw [slicedWassersteinEDist, slicedWassersteinEDist, slicedWassersteinEDist]
  refine (eLpNorm_mono_eNorm
    (measurable_projectedWassersteinEDist hΦ p μ ν).aestronglyMeasurable fun θ ↦ ?_).trans
    (eLpNorm_add_le hp)
  have : IsProbabilityMeasure (ρ.map (Φ θ)) :=
    (Measure.isProbabilityMeasure_map_iff hΦ.of_uncurry_left.aemeasurable).2 inferInstance
  simpa only [eNorm_eq_self, Pi.add_apply, projectedWassersteinEDist] using
    TauCeti.wassersteinEDist_triangle measurable_edist hp
      (μ.map (Φ θ)) (ρ.map (Φ θ)) (ν.map (Φ θ))

end PseudometricAndMonotonicity

section ComparisonAndDirac

variable {Θ X Z : Type*} [MeasurableSpace Θ] [MeasurableSpace X] [MeasurableSpace Z]

/-- Slicing along a probability law `σ` over `L : Θ → StrongDual ℝ E` with `‖L θ‖ ≤ 1` for `σ`-a.e.
`θ` is bounded by `maxSlicedWassersteinEDist` when the directional profile is `σ`-a.e. strongly
measurable. -/
theorem slicedWassersteinEDist_le_maxSlicedWassersteinEDist_of_aestronglyMeasurable
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (p : ℝ≥0∞) {L : Θ → StrongDual ℝ E} {σ : Measure Θ} [IsProbabilityMeasure σ]
    (hL : ∀ᵐ θ ∂σ, ‖L θ‖ ≤ 1) {μ ν : Measure E}
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist p (fun x ↦ L θ x) μ ν) σ) :
    slicedWassersteinEDist p (fun θ x ↦ L θ x) σ μ ν ≤ maxSlicedWassersteinEDist p μ ν := by
  by_cases hp : p = 0
  · subst hp
    rw [slicedWassersteinEDist_exponent_zero hm]
    exact bot_le
  · rw [slicedWassersteinEDist]
    have hconst : eLpNorm (fun _ : Θ ↦ maxSlicedWassersteinEDist p μ ν) p σ =
        maxSlicedWassersteinEDist p μ ν := by
      rw [eLpNorm_const _ hp (IsProbabilityMeasure.ne_zero σ), measure_univ, ENNReal.one_rpow,
        eNorm_eq_self, mul_one]
    rw [← hconst]
    refine eLpNorm_mono_eNorm_ae hm ?_
    filter_upwards [hL] with θ hθ
    simp only [eNorm_eq_self, projectedWassersteinEDist]
    exact le_maxSlicedWassersteinEDist hθ

/-- Slicing two probability measures `μ, ν` along a probability law `σ` over
`L : Θ → StrongDual ℝ E` with jointly measurable `(θ, x) ↦ L θ x` and `‖L θ‖ ≤ 1` for `σ`-a.e. `θ`
is bounded above by `maxSlicedWassersteinEDist`. -/
theorem slicedWassersteinEDist_le_maxSlicedWassersteinEDist
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    (p : ℝ≥0∞) {L : Θ → StrongDual ℝ E}
    (hL_meas : Measurable (Function.uncurry fun θ x ↦ L θ x))
    (σ : Measure Θ) [IsProbabilityMeasure σ] (hL : ∀ᵐ θ ∂σ, ‖L θ‖ ≤ 1)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinEDist p (fun θ x ↦ L θ x) σ μ ν ≤ maxSlicedWassersteinEDist p μ ν :=
  slicedWassersteinEDist_le_maxSlicedWassersteinEDist_of_aestronglyMeasurable p hL
    (measurable_projectedWassersteinEDist hL_meas p μ ν).aestronglyMeasurable

/-- On a real seminormed space `E` with measurable open sets, `maxSlicedWassersteinEDist p μ ν` is
bounded by `TauCeti.wassersteinEDist p μ ν` whenever `μ` and `ν` admit a coupling. -/
theorem maxSlicedWassersteinEDist_le_wassersteinEDist
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (p : ℝ≥0∞) {μ ν : Measure E}
    (hcoup : ∃ π, TauCeti.IsCoupling π μ ν) :
    maxSlicedWassersteinEDist p μ ν ≤ TauCeti.wassersteinEDist p μ ν := by
  refine maxSlicedWassersteinEDist_le fun ℓ hℓ ↦ ?_
  refine (TauCeti.wassersteinEDist_map_le_mul_of_exists_isCoupling measurable_edist
    ℓ.continuous.measurable ℓ.lipschitzWith hcoup).trans ?_
  have hnorm : (‖ℓ‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hℓ
  exact (mul_le_mul' hnorm le_rfl).trans (one_mul _).le

/-- Probability-measure specialization of `maxSlicedWassersteinEDist_le_wassersteinEDist`. -/
theorem maxSlicedWassersteinEDist_le_wassersteinEDist_of_isProbabilityMeasure
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (p : ℝ≥0∞) (μ ν : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    maxSlicedWassersteinEDist p μ ν ≤ TauCeti.wassersteinEDist p μ ν :=
  maxSlicedWassersteinEDist_le_wassersteinEDist p ⟨μ.prod ν, TauCeti.isCoupling_prod μ ν⟩

/-- Two-Dirac formula for `slicedWassersteinEDist`: for `p ≠ 0` and measurable `Φ θ : X → Z` into a
space `Z` with measurable singletons, `SW_p(δ_x, δ_y) = ‖θ ↦ edist (Φ θ x) (Φ θ y)‖_{L^p(σ)}`. -/
theorem slicedWassersteinEDist_dirac_dirac [EDist Z] [MeasurableSingletonClass Z]
    {p : ℝ≥0∞} (hp : p ≠ 0) {Φ : Θ → X → Z} (hΦ : ∀ θ, Measurable (Φ θ))
    (σ : Measure Θ) (x y : X) :
    slicedWassersteinEDist p Φ σ (Measure.dirac x) (Measure.dirac y) =
      eLpNorm (fun θ ↦ edist (Φ θ x) (Φ θ y)) p σ := by
  rw [slicedWassersteinEDist_def]
  refine eLpNorm_congr_ae (.of_forall fun θ ↦ ?_)
  dsimp only
  rw [projectedWassersteinEDist_def, Measure.map_dirac' (hΦ θ) x, Measure.map_dirac' (hΦ θ) y,
    TauCeti.wassersteinEDist_dirac_dirac hp]

/-- Hahn–Banach Dirac calibration: on any real seminormed space `E` with measurable open sets and
any `p ≠ 0`, `maxSlicedWassersteinEDist p δ_x δ_y = edist x y`. -/
theorem maxSlicedWassersteinEDist_dirac_dirac
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {p : ℝ≥0∞} (hp : p ≠ 0) (x y : E) :
    maxSlicedWassersteinEDist p (Measure.dirac x) (Measure.dirac y) = edist x y := by
  refine le_antisymm ?_ ?_
  · refine maxSlicedWassersteinEDist_le fun ℓ hℓ ↦ ?_
    rw [Measure.map_dirac' ℓ.continuous.measurable x,
      Measure.map_dirac' ℓ.continuous.measurable y,
      TauCeti.wassersteinEDist_dirac_dirac hp]
    refine (ℓ.lipschitzWith.edist_le_mul x y).trans ?_
    have hnorm : (‖ℓ‖₊ : ℝ≥0∞) ≤ 1 := by exact_mod_cast hℓ
    exact (mul_le_mul' hnorm le_rfl).trans (by simp)
  · obtain ⟨ℓ, hℓ_norm, hℓ_apply⟩ := exists_dual_vector'' ℝ (x - y)
    refine le_trans ?_ (le_maxSlicedWassersteinEDist hℓ_norm)
    rw [Measure.map_dirac' ℓ.continuous.measurable x,
      Measure.map_dirac' ℓ.continuous.measurable y,
      TauCeti.wassersteinEDist_dirac_dirac hp, edist_dist (ℓ x) (ℓ y), Real.dist_eq, ← map_sub,
      hℓ_apply, edist_dist, dist_eq_norm]
    simp [abs_of_nonneg (norm_nonneg _)]

/-- Extended-norm form of `maxSlicedWassersteinEDist_dirac_dirac`: `W̄_p(δ_x, δ_y) = ‖x - y‖ₑ`. -/
theorem maxSlicedWassersteinEDist_dirac_dirac_eq_enorm_sub
    {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {p : ℝ≥0∞} (hp : p ≠ 0) (x y : E) :
    maxSlicedWassersteinEDist p (Measure.dirac x) (Measure.dirac y) = ‖x - y‖ₑ := by
  rw [maxSlicedWassersteinEDist_dirac_dirac hp, eDist_eq_eNorm_sub]

/-- Counterexample showing that `slicedWassersteinEDist_le_maxSlicedWassersteinEDist` fails without
`σ`-a.e. measurability of the directional profile (`SW_1 = ∞` whereas `W̄_1(δ_0, δ_1) = 1`). -/
theorem not_forall_slicedWassersteinEDist_le_maxSlicedWassersteinEDist :
    ¬ ∀ (Θ : Type) [MeasurableSpace Θ] (σ : Measure Θ) [IsProbabilityMeasure σ]
        (L : Θ → StrongDual ℝ ℝ), (∀ᵐ θ ∂σ, ‖L θ‖ ≤ 1) →
        ∀ (μ ν : Measure ℝ),
          slicedWassersteinEDist 1 (fun θ x ↦ L θ x) σ μ ν ≤ maxSlicedWassersteinEDist 1 μ ν := by
  intro h_all
  let _ : MeasurableSpace Bool := ⊥
  let σ : Measure Bool := Measure.dirac true
  have : IsProbabilityMeasure σ := ⟨Measure.dirac_apply_of_mem (mem_univ _)⟩
  let L : Bool → StrongDual ℝ ℝ := fun | false => .id ℝ ℝ | true => 0
  have hL_norm : ∀ θ, ‖L θ‖ ≤ 1 := fun θ ↦ by
    cases θ; exacts [ContinuousLinearMap.norm_id_le, by simp [L]]
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := Measure.dirac 1
  have hle := @h_all Bool ⊥ σ inferInstance L (.of_forall hL_norm) μ ν
  have hg0 : projectedWassersteinEDist 1 (fun x ↦ L false x) μ ν = 1 := by
    change TauCeti.wassersteinEDist 1 (μ.map id) (ν.map id) = 1
    simp [μ, ν, TauCeti.wassersteinEDist_dirac_dirac one_ne_zero]
  have hg1 : projectedWassersteinEDist 1 (fun x ↦ L true x) μ ν = 0 := by
    rw [projectedWassersteinEDist_def, Measure.map_dirac' (L true).continuous.measurable 0,
      Measure.map_dirac' (L true).continuous.measurable 1]
    exact TauCeti.wassersteinEDist_self 1 _
  have h_lhs : slicedWassersteinEDist 1 (fun θ x ↦ L θ x) σ μ ν = ∞ :=
    slicedWassersteinEDist_bool_bot_eq_top (by rw [hg0, hg1]; exact one_ne_zero)
  have h_rhs : maxSlicedWassersteinEDist 1 μ ν = 1 := by
    simp [μ, ν, maxSlicedWassersteinEDist_dirac_dirac one_ne_zero]
  exact ENNReal.one_ne_top (top_unique ((h_lhs ▸ hle).trans_eq h_rhs))

end ComparisonAndDirac

section OneDimensionalRepresentations

variable {Θ X : Type*} [MeasurableSpace Θ] [MeasurableSpace X]

/-- For `1 ≤ p < ∞`, probability measures `μ, ν` on `X`, measurable `Φ θ : X → ℝ`, and a `σ`-a.e.
strongly measurable projected distance profile, `slicedWassersteinEDist p Φ σ μ ν ^ p` equals the
iterated `Θ × (0, 1)` quantile integral. -/
theorem slicedWassersteinEDist_rpow_eq_lintegral_quantile_of_aestronglyMeasurable
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {Φ : Θ → X → ℝ} (hΦ : ∀ θ, Measurable (Φ θ))
    {σ : Measure Θ} {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist p (Φ θ) μ ν) σ) :
    slicedWassersteinEDist p Φ σ μ ν ^ p.toReal =
      ∫⁻ θ, (∫⁻ t in Ioo (0 : ℝ) 1,
        ‖(μ.map (Φ θ)).quantile t - (ν.map (Φ θ)).quantile t‖ₑ ^ p.toReal) ∂σ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  rw [slicedWassersteinEDist_eq_lintegral_rpow hp0 hp_top hm, one_div,
    ENNReal.rpow_inv_rpow (ENNReal.toReal_pos hp0 hp_top).ne']
  refine lintegral_congr fun θ ↦ ?_
  have : IsProbabilityMeasure (μ.map (Φ θ)) :=
    (Measure.isProbabilityMeasure_map_iff (hΦ θ).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map (Φ θ)) :=
    (Measure.isProbabilityMeasure_map_iff (hΦ θ).aemeasurable).2 inferInstance
  exact TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub hp
    (μ.map (Φ θ)) (ν.map (Φ θ))

/-- For `1 ≤ p < ∞`, probability measures `μ, ν` on `X`, and jointly measurable `Φ : Θ → X → ℝ`,
`slicedWassersteinEDist p Φ σ μ ν ^ p` equals the iterated `Θ × (0, 1)` quantile integral. -/
theorem slicedWassersteinEDist_rpow_eq_lintegral_quantile
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) {Φ : Θ → X → ℝ}
    (hΦ : Measurable (Function.uncurry Φ)) (σ : Measure Θ) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinEDist p Φ σ μ ν ^ p.toReal =
      ∫⁻ θ, (∫⁻ t in Ioo (0 : ℝ) 1,
        ‖(μ.map (Φ θ)).quantile t - (ν.map (Φ θ)).quantile t‖ₑ ^ p.toReal) ∂σ :=
  slicedWassersteinEDist_rpow_eq_lintegral_quantile_of_aestronglyMeasurable hp hp_top
    (fun _ ↦ hΦ.of_uncurry_left)
    (measurable_projectedWassersteinEDist hΦ p μ ν).aestronglyMeasurable

/-- At `p = 1`, for probability measures `μ, ν` on `X`, measurable `Φ θ : X → ℝ`, and a `σ`-a.e.
strongly measurable projected distance profile, `slicedWassersteinEDist 1 Φ σ μ ν` equals the
iterated `Θ × ℝ` cumulative-distribution gap integral. -/
theorem slicedWassersteinEDist_one_eq_lintegral_cdf_of_aestronglyMeasurable
    {Φ : Θ → X → ℝ} (hΦ : ∀ θ, Measurable (Φ θ)) {σ : Measure Θ} {μ ν : Measure X}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hm : AEStronglyMeasurable (fun θ ↦ projectedWassersteinEDist 1 (Φ θ) μ ν) σ) :
    slicedWassersteinEDist 1 Φ σ μ ν =
      ∫⁻ θ, (∫⁻ s, ‖cdf (μ.map (Φ θ)) s - cdf (ν.map (Φ θ)) s‖ₑ) ∂σ := by
  rw [slicedWassersteinEDist_def, eLpNorm_one_eq_lintegral_eNorm hm]
  refine lintegral_congr fun θ ↦ ?_
  have : IsProbabilityMeasure (μ.map (Φ θ)) :=
    (Measure.isProbabilityMeasure_map_iff (hΦ θ).aemeasurable).2 inferInstance
  have : IsProbabilityMeasure (ν.map (Φ θ)) :=
    (Measure.isProbabilityMeasure_map_iff (hΦ θ).aemeasurable).2 inferInstance
  simpa only [eNorm_eq_self, projectedWassersteinEDist] using
    TauCeti.wassersteinEDist_one_eq_lintegral_enorm_cdf_sub (μ.map (Φ θ)) (ν.map (Φ θ))

/-- At `p = 1`, for probability measures `μ, ν` on `X` and jointly measurable `Φ : Θ → X → ℝ`,
`slicedWassersteinEDist 1 Φ σ μ ν` equals the iterated `Θ × ℝ` cumulative-distribution gap
integral. -/
theorem slicedWassersteinEDist_one_eq_lintegral_cdf
    {Φ : Θ → X → ℝ} (hΦ : Measurable (Function.uncurry Φ)) (σ : Measure Θ) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    slicedWassersteinEDist 1 Φ σ μ ν =
      ∫⁻ θ, (∫⁻ s, ‖cdf (μ.map (Φ θ)) s - cdf (ν.map (Φ θ)) s‖ₑ) ∂σ :=
  slicedWassersteinEDist_one_eq_lintegral_cdf_of_aestronglyMeasurable
    (fun _ ↦ hΦ.of_uncurry_left)
    (measurable_projectedWassersteinEDist hΦ 1 μ ν).aestronglyMeasurable

private theorem lintegral_bool_bot_eq_zero_of_apply_false
    {g : Bool → ℝ≥0∞} (hg0 : g false = 0) :
    let _ : MeasurableSpace Bool := ⊥
    ∀ (σ : Measure Bool), ∫⁻ θ, g θ ∂σ = 0 := by
  intro _ σ
  rw [lintegral_def]
  refine nonpos_iff_eq_zero.mp (iSup_le fun f ↦ iSup_le fun hf ↦ ?_)
  have hf0 : f false = 0 := nonpos_iff_eq_zero.mp ((hf false).trans_eq hg0)
  have hfeq : f = (0 : SimpleFunc Bool ℝ≥0∞) := SimpleFunc.ext fun θ ↦ by
    rcases MeasurableSpace.measurableSet_bot_iff.mp
        (f.measurable (measurableSet_singleton 0)) with hemp | huniv
    · have hm0 : false ∈ f ⁻¹' {0} := hf0; rw [hemp] at hm0; exact hm0.elim
    · exact mem_singleton_iff.mp (mem_preimage.mp (huniv ▸ mem_univ θ))
  simp [hfeq]

/-- Counterexample showing that the quantile formula for `slicedWassersteinEDist` (`1 ≤ p < ∞`)
fails without `σ`-a.e. measurability of the directional profile (`SW_p ^ p = ∞` vs. `0`). -/
theorem not_forall_slicedWassersteinEDist_rpow_eq_lintegral_quantile
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hp_top : p ≠ ∞) :
    ¬ ∀ (Θ : Type) [MeasurableSpace Θ] (σ : Measure Θ) (μ ν : Measure ℝ)
        [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (Φ : Θ → ℝ → ℝ),
        (∀ θ, Measurable (Φ θ)) →
        slicedWassersteinEDist p Φ σ μ ν ^ p.toReal =
          ∫⁻ θ, (∫⁻ t in Ioo (0 : ℝ) 1,
            ‖(μ.map (Φ θ)).quantile t - (ν.map (Φ θ)).quantile t‖ₑ ^ p.toReal) ∂σ := by
  intro h_all
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  let _ : MeasurableSpace Bool := ⊥
  let σ : Measure Bool := Measure.dirac true
  let μ : Measure ℝ := Measure.dirac 0
  let ν : Measure ℝ := Measure.dirac 1
  let Φ : Bool → ℝ → ℝ := fun | false => fun _ ↦ 0 | true => id
  have hΦ : ∀ θ, Measurable (Φ θ) := fun θ ↦ by cases θ <;> fun_prop
  have heq := @h_all Bool ⊥ σ μ ν inferInstance inferInstance Φ hΦ
  have hg0 : projectedWassersteinEDist p (Φ false) μ ν = 0 := by
    rw [projectedWassersteinEDist_def, Measure.map_dirac' (hΦ false) 0,
      Measure.map_dirac' (hΦ false) 1]; exact TauCeti.wassersteinEDist_self p _
  have hg1 : projectedWassersteinEDist p (Φ true) μ ν = 1 := by
    rw [projectedWassersteinEDist_def, Measure.map_dirac' (hΦ true) 0,
      Measure.map_dirac' (hΦ true) 1, TauCeti.wassersteinEDist_dirac_dirac hp0]; simp [Φ]
  have h_lhs : slicedWassersteinEDist p Φ σ μ ν ^ p.toReal = ∞ := by
    rw [slicedWassersteinEDist_bool_bot_eq_top (by rw [hg0, hg1]; exact zero_ne_one),
      ENNReal.top_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top)]
  have hq0 : (∫⁻ t in Ioo (0 : ℝ) 1,
      ‖(μ.map (Φ false)).quantile t - (ν.map (Φ false)).quantile t‖ₑ ^ p.toReal) = 0 := by
    have : IsProbabilityMeasure (μ.map (Φ false)) :=
      (Measure.isProbabilityMeasure_map_iff (hΦ false).aemeasurable).2 inferInstance
    have : IsProbabilityMeasure (ν.map (Φ false)) :=
      (Measure.isProbabilityMeasure_map_iff (hΦ false).aemeasurable).2 inferInstance
    rw [← TauCeti.wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub hp,
      ← projectedWassersteinEDist_def, hg0,
      ENNReal.zero_rpow_of_pos (ENNReal.toReal_pos hp0 hp_top)]
  rw [h_lhs, lintegral_bool_bot_eq_zero_of_apply_false hq0] at heq
  exact ENNReal.top_ne_zero heq

end OneDimensionalRepresentations

section CramerWoldSeparation

/-- **Cramér–Wold separation for max-sliced Wasserstein distances.** On any separable real Banach
space `E` equipped with its Borel `σ`-algebra, for every `p ≠ 0` and all finite Borel measures
`μ, ν` on `E`, `maxSlicedWassersteinEDist p μ ν = 0 ↔ μ = ν`. -/
theorem maxSlicedWassersteinEDist_eq_zero_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {p : ℝ≥0∞} (hp : p ≠ 0) (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    maxSlicedWassersteinEDist p μ ν = 0 ↔ μ = ν := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ maxSlicedWassersteinEDist_self p μ⟩
  have : SecondCountableTopology E := UniformSpace.secondCountable_of_separable E
  have hmap : ∀ ℓ : StrongDual ℝ E, μ.map ℓ = ν.map ℓ := fun ℓ ↦ by
    by_cases hℓ0 : ‖ℓ‖ = 0
    · have hle1 : ‖ℓ‖ ≤ 1 := by linarith
      have hW0 : TauCeti.wassersteinEDist p (μ.map ℓ) (ν.map ℓ) = 0 :=
        nonpos_iff_eq_zero.mp ((le_maxSlicedWassersteinEDist hle1).trans_eq h0)
      exact TauCeti.eq_of_wassersteinEDist_eq_zero hp (μ.map ℓ) (ν.map ℓ) hW0
    · let ℓ' : StrongDual ℝ E := ‖ℓ‖⁻¹ • ℓ
      have hnorm' : ‖ℓ'‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hℓ0]
      have hW0 : TauCeti.wassersteinEDist p (μ.map ℓ') (ν.map ℓ') = 0 :=
        nonpos_iff_eq_zero.mp ((le_maxSlicedWassersteinEDist hnorm').trans_eq h0)
      have heq' : μ.map ℓ' = ν.map ℓ' :=
        TauCeti.eq_of_wassersteinEDist_eq_zero hp (μ.map ℓ') (ν.map ℓ') hW0
      have hscale : (fun r : ℝ ↦ ‖ℓ‖ * r) ∘ ℓ' = ℓ :=
        funext fun _ ↦ by simp [ℓ', mul_inv_cancel_left₀ hℓ0]
      have hm_scale : Measurable (fun r : ℝ ↦ ‖ℓ‖ * r) := by fun_prop
      rw [← hscale, ← Measure.map_map hm_scale ℓ'.continuous.measurable, heq',
        Measure.map_map hm_scale ℓ'.continuous.measurable]
  refine Measure.ext_of_charFunDual (funext fun ℓ ↦ ?_)
  rw [charFunDual_eq_charFun_map_one, charFunDual_eq_charFun_map_one, hmap ℓ]

end CramerWoldSeparation

section PlanarWitness

/-- On `EuclideanSpace ℝ (Fin 2)`, the distinct point masses `μ = δ_{(0, 0)}` and `ν = δ_{(0, 1)}`
satisfy `slicedWassersteinEDist p Φ σ μ ν = 0` along first-coordinate projection `x ↦ x 0`,
whereas `maxSlicedWassersteinEDist p μ ν = 1` for every `p ≠ 0`. -/
theorem planarFirstCoord_sliced_vs_maxSliced (p : ℝ≥0∞) :
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) := Measure.dirac 0
    let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      Measure.dirac (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
    let Φ : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ x ↦ x 0
    let σ : Measure Unit := Measure.dirac ()
    μ ≠ ν ∧ slicedWassersteinEDist p Φ σ μ ν = 0 ∧
      (p ≠ 0 → maxSlicedWassersteinEDist p μ ν = 1) := by
  intro μ ν Φ σ
  have hmΦ : Measurable (Φ ()) := Continuous.measurable (PiLp.continuous_apply 2 _ 0)
  refine ⟨?_, ?_, fun hp ↦ ?_⟩
  · intro hμν
    have h1 : μ {EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} = 1 := by
      rw [hμν, Measure.dirac_apply' _ (measurableSet_singleton _)]; simp
    rw [Measure.dirac_apply' _ (measurableSet_singleton _)] at h1
    have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈
        ({EuclideanSpace.single (1 : Fin 2) (1 : ℝ)} : Set _) := by
      by_contra hnot; simp [hnot] at h1
    simpa using congr_fun (congr_arg WithLp.ofLp (mem_singleton_iff.mp h0)) 1
  · have hproj : projectedWassersteinEDist p (Φ ()) μ ν = 0 := by
      have h0 : Φ () 0 = 0 := by simp [Φ]
      have h1 : Φ () (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = 0 := by simp [Φ]
      rw [projectedWassersteinEDist_def, Measure.map_dirac' hmΦ 0,
        Measure.map_dirac' hmΦ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)), h0, h1,
        TauCeti.wassersteinEDist_self]
    have hfun : (fun θ : Unit ↦ projectedWassersteinEDist p (Φ θ) μ ν) = 0 :=
      funext fun ⟨⟩ ↦ hproj
    simp [slicedWassersteinEDist, hfun]
  · rw [maxSlicedWassersteinEDist_dirac_dirac hp, edist_dist, dist_zero_left, PiLp.norm_single]
    simp

end PlanarWitness

end MeasureTheory
