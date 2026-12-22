module

public import PaperLib.Dynamics.Ergodic.ErgodicBasin
public import PaperLib.Dynamics.Ergodic.KolmogorovSinai.Bernoulli
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import PaperLib.Dynamics.Ergodic.ProductSpectrum
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Mathlib.Topology.MetricSpace.Holder
public import TauCeti.Geometry.Manifold.Instances.AddCircle.Torus
public import TauCeti.Geometry.Manifold.Riemannian.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus
public import TauCeti.Topology.Instances.AddCircle.UnitAddTorus

import PaperLib.Dynamics.Ergodic.MixingCriterion
import PaperLib.Dynamics.Torus.Automorphism
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.Topology.Metrizable.Urysohn
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.Riemannian.Distance
import TauCeti.Geometry.Manifold.Riemannian.MetricBridge
import TauCeti.Geometry.Manifold.Riemannian.Pullback.Basic
import TauCeti.Geometry.Manifold.Riemannian.Section
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Isometry
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total
import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# Riemannian Surface Regularity, Volume Doubling, and Manifold Lyapunov Exponents

Smooth-manifold and Riemannian infrastructure under standard Lean axioms for Pesin theory on compact
boundaryless manifolds and flat tori `UnitAddTorus ι`:

1. **`C^{1+ε}` regularity and locally bi-Lipschitz charts (`PaperLib.Manifold`)**:
   - `PaperLib.Manifold.ContMDiffHolder` (`C^{1+ε}` regularity of `f : M → M`) and `C² ⟹ C^{1+1}`
     (`PaperLib.Manifold.contMDiffHolder_one_of_contMDiff_two`).
   - `PaperLib.Manifold.IsChartBiLipschitz`: local bi-Lipschitz compatibility between the ambient
     metric on `M` and extended coordinate charts `extChartAt I x`, with canonical instances for
     Riemannian manifolds (`PaperLib.Manifold.instIsChartBiLipschitz_of_isRiemannianManifold`) and
     flat tori (`PaperLib.Manifold.instIsChartBiLipschitz_unitAddTorus`).
2. **Smooth flat Riemannian bundle and Haar probability measure on `UnitAddTorus ι`**:
   - `PaperLib.Manifold.unitTorusModel`, `PaperLib.Manifold.unitAddTorusFlatMetric`,
     `PaperLib.Manifold.instRiemannianBundleUnitAddTorus`,
     `PaperLib.Manifold.instIsContMDiffRiemannianBundleUnitAddTorus`,
     `PaperLib.Manifold.instIsContinuousRiemannianBundleUnitAddTorus`,
     `PaperLib.Manifold.inner_unitAddTorus_tangentSpace`,
     `PaperLib.Manifold.norm_unitAddTorus_tangentSpace_sq`,
     `PaperLib.Manifold.norm_pi_le_norm_unitAddTorus_tangentSpace`, and
     `PaperLib.Manifold.norm_unitAddTorus_tangentSpace_le`.
   - `PaperLib.MeasureTheory.instIsProbabilityMeasureVolumeUnitAddTorus`.
3. **Normalized Riemannian volume and uniform local doubling (`PaperLib.MeasureTheory`)**:
   - `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume`, supplying `IsProbabilityMeasure`,
     `Measure.IsOpenPosMeasure`, and `IsUnifLocDoublingMeasure` on compact boundaryless manifolds
     with locally bi-Lipschitz charts, together with existence on nonempty compact Riemannian
     manifolds (`PaperLib.MeasureTheory.isNormalizedRiemannianVolume_of_compact`) and verification
     for Haar `volume` on `UnitAddTorus ι`
     (`PaperLib.MeasureTheory.isNormalizedRiemannianVolume_volume_unitAddTorus`).
4. **Minimum stretching factor (conorm), surface Lyapunov observables, and non-uniform
   hyperbolicity (`PaperLib.Dynamics`)**:
   - `PaperLib.Dynamics.manifoldConorm`, `PaperLib.Dynamics.surfaceTopLyapunovExp`,
     `PaperLib.Dynamics.surfaceBotLyapunovExp`, `PaperLib.Dynamics.surfacePosLyapunovSum`
     (with nonnegativity and identity evaluation), and
     `PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic`.
5. **Base cases and hypothesis-sharpness counterexamples on `UnitAddCircle` and
   `UnitAddTorus (Fin 2)`**:
   - `PaperLib.MeasureTheory.hasPesinEntropyFormula_id_unitAddTorus`: Pesin entropy formula for
     `id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)`.
   - `PaperLib.MeasureTheory.not_isBernoulli_add_left_haarAddCircle`,
     `PaperLib.MeasureTheory.not_isBernoulli_add_left_volume_unitAddCircle`, and
     `PaperLib.MeasureTheory.isTotallyErgodic_and_not_isBernoulli_add_left_sqrt_two_unitAddCircle`:
     no circle rotation is Bernoulli, and the irrational `√2` circle rotation is totally ergodic
     yet neither weakly mixing nor Bernoulli.
   - `PaperLib.MeasureTheory.exists_totallyErgodic_not_isBernoulli_addLeft_unitAddTorus`: smooth
     conservative translation on `UnitAddTorus (Fin 2)` whose positive iterates are all ergodic yet
     which is neither non-uniformly hyperbolic nor Bernoulli, proving the indispensability of
     `PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic` in surface Bernoulli theorems.

## Main definitions

- `PaperLib.Manifold.ContMDiffHolder`: `C^{1+ε}` Hölder-derivative regularity of a self-map
  `f : M → M`.
- `PaperLib.Manifold.IsChartBiLipschitz`: local bi-Lipschitz compatibility of extended coordinate
  charts with the ambient metric.
- `PaperLib.Manifold.unitTorusModel`, `PaperLib.Manifold.unitAddTorusFlatMetric`: canonical
  product model with corners and smooth flat Euclidean Riemannian metric on `UnitAddTorus ι`.
- `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume`: normalized positive scalar multiple of
  `TauCeti.riemannianVolume I M`.
- `PaperLib.Dynamics.manifoldConorm`: unit-sphere minimum stretching factor (conorm) of a
  continuous linear map.
- `PaperLib.Dynamics.surfaceTopLyapunovExp`, `PaperLib.Dynamics.surfaceBotLyapunovExp`,
  `PaperLib.Dynamics.surfacePosLyapunovSum`: pointwise upper top, lower bottom, and positive-sum
  Lyapunov exponent observables.
- `PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic`: non-uniform hyperbolicity on a
  Riemannian manifold `(M, I)` with respect to `μ`.

## Main results

- `PaperLib.Manifold.contMDiffHolder_def`, `PaperLib.Manifold.contMDiffHolder_iff`,
  `PaperLib.Manifold.contMDiffHolder_one_of_contMDiff_two`.
- `PaperLib.Manifold.instIsChartBiLipschitz_of_isRiemannianManifold`,
  `PaperLib.Manifold.instRiemannianBundleUnitAddTorus`,
  `PaperLib.Manifold.instIsContMDiffRiemannianBundleUnitAddTorus`,
  `PaperLib.Manifold.instIsContinuousRiemannianBundleUnitAddTorus`,
  `PaperLib.Manifold.inner_unitAddTorus_tangentSpace`,
  `PaperLib.Manifold.norm_unitAddTorus_tangentSpace_sq`,
  `PaperLib.Manifold.norm_pi_le_norm_unitAddTorus_tangentSpace`,
  `PaperLib.Manifold.norm_unitAddTorus_tangentSpace_le`,
  `PaperLib.Manifold.instIsChartBiLipschitz_unitAddTorus`.
- `PaperLib.MeasureTheory.instIsProbabilityMeasureVolumeUnitAddTorus`,
  `PaperLib.MeasureTheory.isNormalizedRiemannianVolume_def`,
  `PaperLib.MeasureTheory.isNormalizedRiemannianVolume_iff`,
  `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume.isProbabilityMeasure`,
  `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume.isOpenPosMeasure`,
  `PaperLib.MeasureTheory.isNormalizedRiemannianVolume_of_compact`,
  `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume.isUnifLocDoublingMeasure`,
  `PaperLib.MeasureTheory.isNormalizedRiemannianVolume_volume_unitAddTorus`.
- `PaperLib.Dynamics.manifoldConorm_def`, `PaperLib.Dynamics.manifoldConorm_nonneg`,
  `PaperLib.Dynamics.manifoldConorm_id`, `PaperLib.Dynamics.manifoldConorm_id_le_one`,
  `PaperLib.Dynamics.manifoldConorm_mul_norm_le`, `PaperLib.Dynamics.manifoldConorm_le_opNorm`,
  `PaperLib.Dynamics.surfaceTopLyapunovExp_of_tendsto`,
  `PaperLib.Dynamics.surfaceBotLyapunovExp_of_tendsto`,
  `PaperLib.Dynamics.surfacePosLyapunovSum_of_tendsto`,
  `PaperLib.Dynamics.surfacePosLyapunovSum_nonneg`, `PaperLib.Dynamics.surfacePosLyapunovSum_id`,
  `PaperLib.Dynamics.isManifoldNonUniformlyHyperbolic_def`,
  `PaperLib.Dynamics.isManifoldNonUniformlyHyperbolic_iff`.
- `PaperLib.MeasureTheory.hasPesinEntropyFormula_id_unitAddTorus`,
  `PaperLib.MeasureTheory.not_isBernoulli_add_left_haarAddCircle`,
  `PaperLib.MeasureTheory.not_isBernoulli_add_left_volume_unitAddCircle`,
  `PaperLib.MeasureTheory.isTotallyErgodic_and_not_isBernoulli_add_left_sqrt_two_unitAddCircle`,
  `PaperLib.MeasureTheory.exists_totallyErgodic_not_isBernoulli_addLeft_unitAddTorus`.

## References

- Ya. B. Pesin (1977), *Characteristic Lyapunov exponents and smooth ergodic theory*,
  *Russian Mathematical Surveys* (DOI: `10.1070/rm1977v032n04abeh001639`).
- L. Barreira and Ya. B. Pesin (2002), *Lyapunov Exponents and Smooth Ergodic Theory*,
  University Lecture Series **23**, American Mathematical Society, Providence, RI
  (DOI: `10.1090/ulect/023`, ISBN `978-0-8218-2921-9`).
- L. Barreira and Ya. B. Pesin (2007), *Nonuniform Hyperbolicity*, Encyclopedia of Mathematics and
  its Applications **115**, Cambridge University Press, Cambridge
  (DOI: `10.1017/cbo9781107326026`, ISBN `978-0-521-83258-8`).
- M. Qian, J.-S. Xie, and S. Zhu (2009), *Smooth Ergodic Theory for Endomorphisms*,
  Lecture Notes in Mathematics **1978**, Springer-Verlag, Berlin
  (DOI: `10.1007/978-3-642-01954-8`, ISBN `978-0-642-01953-1`).
* Martin Andersson, Pablo D. Carrasco, Radu Saghin, *Non-uniformly hyperbolic endomorphisms*,
  arXiv:2206.08295 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Function MeasureTheory Metric Set Topology
open scoped Bundle ContDiff ENNReal Manifold NNReal RealInnerProductSpace Topology

namespace PaperLib

private local instance instFactZeroLtOne : Fact (0 < (1 : ℝ)) := ⟨one_pos⟩

/-! ### 1. `C^{1+ε}` regularity and locally bi-Lipschitz coordinate charts -/

namespace Manifold

open _root_.Manifold

section HolderAndBiLipschitz

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **`C^{1+ε}` regularity of a self-map `f : M → M` on a manifold `(M, I)`**: `0 < ε`, `f` is `C¹`
(`ContMDiff I I 1 f`), and at every `x : M` the local coordinate derivative
`fderiv ℝ (extChartAt I (f x) ∘ f ∘ (extChartAt I x).symm)` is `ε`-Hölder continuous on a
neighborhood of `extChartAt I x x`. -/
@[expose]
def ContMDiffHolder (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ε : ℝ) (f : M → M) : Prop :=
  0 < ε ∧ ContMDiff I I 1 f ∧
    ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ≥0,
      HolderOnWith C (Real.toNNReal ε)
        (fderiv ℝ (extChartAt I (f x) ∘ f ∘ (extChartAt I x).symm)) U

/-- Definitional unfolding of `PaperLib.Manifold.ContMDiffHolder`. -/
lemma contMDiffHolder_def (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] (ε : ℝ) (f : M → M) :
    ContMDiffHolder I ε f =
      (0 < ε ∧ ContMDiff I I 1 f ∧
        ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ≥0,
          HolderOnWith C (Real.toNNReal ε)
            (fderiv ℝ (extChartAt I (f x) ∘ f ∘ (extChartAt I x).symm)) U) := rfl

@[grind =]
lemma contMDiffHolder_iff {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ε : ℝ} {f : M → M} :
    ContMDiffHolder I ε f ↔
      0 < ε ∧ ContMDiff I I 1 f ∧
        ∀ x : M, ∃ U ∈ 𝓝 (extChartAt I x x), ∃ C : ℝ≥0,
          HolderOnWith C (Real.toNNReal ε)
            (fderiv ℝ (extChartAt I (f x) ∘ f ∘ (extChartAt I x).symm)) U := Iff.rfl

/-- Every `C²` map on a boundaryless manifold is `C^{1+1}` (`ContMDiffHolder I 1 f`). -/
theorem contMDiffHolder_one_of_contMDiff_two {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → M}
    (hf : ContMDiff I I 2 f) : ContMDiffHolder I 1 f := by
  refine ⟨one_pos, hf.of_le one_le_two, fun x ↦ ?_⟩
  have hcdw := (contMDiffAt_iff.mp (hf x)).2
  rw [I.range_eq_univ, contDiffWithinAt_univ] at hcdw
  have hcd1 : ContDiffAt ℝ 1 (fderiv ℝ (extChartAt I (f x) ∘ f ∘ (extChartAt I x).symm))
      (extChartAt I x x) :=
    hcdw.fderiv_right (by norm_num)
  obtain ⟨K, U, hU, hlip⟩ := hcd1.exists_lipschitzOnWith
  refine ⟨U, hU, K, fun y hy z hz ↦ ?_⟩
  simpa [Real.toNNReal_one] using hlip hy hz

/-- **Local bi-Lipschitz chart compatibility**: around every `x : M`, `extChartAt I x` and its
inverse `(extChartAt I x).symm` are `K`-Lipschitz (`K > 0`) with respect to the metric on `M` and
the norm on `E`. -/
class IsChartBiLipschitz (I : ModelWithCorners ℝ E H) (M : Type*) [PseudoMetricSpace M]
    [ChartedSpace H M] : Prop where
  /-- Existence of a neighborhood of each `x : M` inside `(chartAt H x).source` on which
  `extChartAt I x` and `(extChartAt I x).symm` are `K`-Lipschitz (`K > 0`). -/
  out : ∀ x : M, ∃ U ∈ 𝓝 x, U ⊆ (chartAt H x).source ∧
    ∃ K : ℝ≥0, 0 < K ∧ LipschitzOnWith K (extChartAt I x) U ∧
      LipschitzOnWith K (extChartAt I x).symm ((extChartAt I x) '' U)

section ForwardChartLipschitz

attribute [local instance] normedAddCommGroupTangentSpaceVectorSpace
  normedSpaceTangentSpaceVectorSpace

private lemma exists_lipschitzOnWith_extChartAt_ball {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (x : M) :
    ∃ (r₁ : ℝ) (K₁ : ℝ≥0), 0 < r₁ ∧ LipschitzOnWith K₁ (extChartAt I x) (Metric.ball x r₁) := by
  have hgood : {y | y ∈ (chartAt H x).source ∧
      ‖(trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x ∘L
        (trivializationAt E (fun z : M ↦ TangentSpace I z) x).continuousLinearMapAt ℝ y‖ < 2}
      ∈ 𝓝 x :=
    inter_mem (chart_source_mem_nhds H x)
      (eventually_norm_symmL_trivializationAt_self_comp_lt E
        (fun z : M ↦ TangentSpace I z) x one_lt_two)
  obtain ⟨c, hc_enn, hcu⟩ := setOfPred_riemannianEDist_lt_subset_nhds' I hgood
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ : ∃ r₁ : ℝ, 0 < r₁ ∧ ENNReal.ofReal (3 * r₁) < c := by
    rcases eq_or_ne c ⊤ with rfl | hc_top
    · exact ⟨1, one_pos, ENNReal.ofReal_lt_top⟩
    · have hc_real : 0 < c.toReal := ENNReal.toReal_pos hc_enn.ne' hc_top
      refine ⟨c.toReal / 6, by positivity, ?_⟩
      calc ENNReal.ofReal (3 * (c.toReal / 6))
          < ENNReal.ofReal c.toReal := (ENNReal.ofReal_lt_ofReal_iff hc_real).mpr (by linarith)
        _ = c := ENNReal.ofReal_toReal hc_top
  set ℓ : TangentSpace I x →L[ℝ] E := ContinuousLinearMap.id ℝ E
  set K₁ : ℝ≥0 := 2 * ‖ℓ‖₊ + 1
  refine ⟨r₁, K₁, hr₁_pos, fun z₁ hz₁ z₂ hz₂ ↦ ?_⟩
  have hz₁_ed : riemannianEDist I x z₁ < ENNReal.ofReal r₁ := by
    rw [← IsRiemannianManifold.out (I := I) x z₁, edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff hr₁_pos).mpr (mem_ball'.mp hz₁)
  have hz₂_ed : riemannianEDist I z₁ z₂ < ENNReal.ofReal (2 * r₁) := by
    rw [← IsRiemannianManifold.out (I := I) z₁ z₂, edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
    calc dist z₁ z₂ ≤ dist z₁ x + dist x z₂ := dist_triangle z₁ x z₂
      _ < r₁ + r₁ := add_lt_add (mem_ball.mp hz₁) (mem_ball'.mp hz₂)
      _ = 2 * r₁ := by ring
  have hδ : ∀ δ : ℝ≥0∞, riemannianEDist I z₁ z₂ < δ → δ ≤ ENNReal.ofReal (2 * r₁) →
      edist (extChartAt I x z₁) (extChartAt I x z₂) ≤ (K₁ : ℝ≥0∞) * δ := by
    intro δ hlt hle
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, -, -⟩ :=
      _root_.Manifold.exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
    have hmem : ∀ s ∈ Icc (0 : ℝ) 1, γ s ∈ (chartAt H x).source ∧
        ‖(trivializationAt E (fun z : M ↦ TangentSpace I z) x).symmL ℝ x ∘L
          (trivializationAt E (fun z : M ↦ TangentSpace I z) x).continuousLinearMapAt ℝ (γ s)‖ ≤
          2 := by
      intro s hs
      have hdist_s : riemannianEDist I x (γ s) < c :=
        calc riemannianEDist I x (γ s)
            ≤ riemannianEDist I x z₁ + pathELength I γ 0 s :=
              riemannianEDist_triangle.trans
                (add_le_add le_rfl (riemannianEDist_le_pathELength hγ.contMDiffOn hγ0 rfl hs.1))
          _ ≤ riemannianEDist I x z₁ + pathELength I γ 0 1 :=
              add_le_add le_rfl (pathELength_mono le_rfl hs.2)
          _ < ENNReal.ofReal r₁ + ENNReal.ofReal (2 * r₁) :=
              ENNReal.add_lt_add hz₁_ed (hlen.trans_le hle)
          _ = ENNReal.ofReal (3 * r₁) := by
              rw [← ENNReal.ofReal_add hr₁_pos.le (by positivity)]; ring_nf
          _ < c := hr₁_lt
      exact ⟨(hcu hdist_s).1, (hcu hdist_s).2.le⟩
    have key := ℓ.enorm_apply_extChartAt_sub_le_mul_pathELength zero_le_one hγ.contMDiffOn hmem
    rw [hγ0, hγ1] at key
    have heq_edist : edist (extChartAt I x z₁) (extChartAt I x z₂) =
        ‖ℓ (extChartAt I x z₂ - extChartAt I x z₁)‖ₑ := by
      rw [edist_comm, eDist_eq_eNorm_sub]; rfl
    rw [heq_edist]
    calc ‖ℓ (extChartAt I x z₂ - extChartAt I x z₁)‖ₑ
        ≤ ENNReal.ofReal 2 * ‖ℓ‖ₑ * pathELength I γ 0 1 := key
      _ ≤ (K₁ : ℝ≥0∞) * δ := by
          refine mul_le_mul ?_ hlen.le bot_le bot_le
          have h2 : ENNReal.ofReal 2 * ‖ℓ‖ₑ = ((2 * ‖ℓ‖₊ : ℝ≥0) : ℝ≥0∞) := by
            rw [show ENNReal.ofReal 2 = ((2 : ℝ≥0) : ℝ≥0∞) by norm_num, eNorm_eq_nnNorm,
              ENNReal.coe_mul]
          rw [h2]
          exact ENNReal.coe_le_coe.mpr (le_self_add : 2 * ‖ℓ‖₊ ≤ 2 * ‖ℓ‖₊ + 1)
  rw [IsRiemannianManifold.out (I := I) z₁ z₂]
  have : (𝓝[>] (riemannianEDist I z₁ z₂)).NeBot :=
    nhdsGT_neBot_of_exists_gt ⟨ENNReal.ofReal (2 * r₁), hz₂_ed⟩
  have hlim : Tendsto (fun δ ↦ (K₁ : ℝ≥0∞) * δ)
      (𝓝[>] (riemannianEDist I z₁ z₂))
      (𝓝 ((K₁ : ℝ≥0∞) * riemannianEDist I z₁ z₂)) :=
    (ENNReal.Tendsto.const_mul tendsto_id (Or.inr ENNReal.coe_ne_top)).mono_left
      nhdsWithin_le_nhds
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT hz₂_ed] with δ hδmem using hδ δ hδmem.1 hδmem.2.le

end ForwardChartLipschitz

private lemma exists_lipschitzOnWith_extChartAt_symm_ball {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] (x : M) :
    ∃ (r₂ : ℝ) (C₂ : ℝ≥0), 0 < r₂ ∧
      LipschitzOnWith C₂ (extChartAt I x).symm (Metric.ball (extChartAt I x x) r₂) := by
  set T := trivializationAt E (fun z : M ↦ TangentSpace I z) x
  obtain ⟨C, _, hC⟩ := eventually_norm_symmL_trivializationAt_lt E
    (fun z : M ↦ TangentSpace I z) x
  set C₂ : ℝ≥0 := Real.toNNReal C + 1
  have hcont_symm : ContinuousAt (extChartAt I x).symm (extChartAt I x x) :=
    (continuousOn_extChartAt_symm x).continuousAt (extChartAt_target_mem_nhds x)
  have hnhds_chart :
      (extChartAt I x).target ∩
        (extChartAt I x).symm ⁻¹'
          ((chartAt H x).source ∩ {z | ‖T.symmL ℝ z‖ < C}) ∈ 𝓝 (extChartAt I x x) := by
    refine inter_mem (extChartAt_target_mem_nhds x) (hcont_symm.preimage_mem_nhds ?_)
    rw [(extChartAt I x).left_inv (mem_extChartAt_source x)]
    exact inter_mem (chart_source_mem_nhds H x) hC
  obtain ⟨r₂, hr₂_pos, hr₂⟩ := Metric.mem_nhds_iff.mp hnhds_chart
  refine ⟨r₂, C₂, hr₂_pos, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
  rw [IsRiemannianManifold.out (I := I)]
  let η := ContinuousAffineMap.lineMap (R := ℝ) w₁ w₂
  set γ := (extChartAt I x).symm ∘ η
  have hη_ball : ∀ t ∈ Icc (0 : ℝ) 1, η t ∈ Metric.ball (extChartAt I x x) r₂ := fun t ht ↦ by
    have hmem : AffineMap.lineMap w₁ w₂ t ∈ segment ℝ w₁ w₂ := by
      rw [segment_eq_image_lineMap]
      exact mem_image_of_mem _ ht
    simpa [η, ContinuousAffineMap.coe_lineMap_eq] using
      (convex_ball _ _).segment_subset hw₁ hw₂ hmem
  have hη_tgt : MapsTo η (Icc (0 : ℝ) 1) (extChartAt I x).target :=
    fun t ht ↦ (hr₂ (hη_ball t ht)).1
  have η_smooth : CMDiff[Icc 0 1] 1 η := by
    apply ContMDiff.contMDiffOn
    rw [contMDiff_iff_contDiff]
    exact ContinuousAffineMap.contDiff _
  have γ_smooth : CMDiff[Icc 0 1] 1 γ :=
    (contMDiffOn_extChartAt_symm x).comp η_smooth hη_tgt
  have hle_len : riemannianEDist I ((extChartAt I x).symm w₁) ((extChartAt I x).symm w₂) ≤
      pathELength I γ 0 1 :=
    riemannianEDist_le_pathELength γ_smooth
      (congrArg (extChartAt I x).symm (by simp [η, ContinuousAffineMap.coe_lineMap_eq]))
      (congrArg (extChartAt I x).symm (by simp [η, ContinuousAffineMap.coe_lineMap_eq]))
      zero_le_one
  refine hle_len.trans ?_
  rw [← lintegral_fderiv_lineMap_eq_edist, pathELength_eq_lintegral_mfderivWithin_Icc,
    ← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
  refine setLIntegral_mono' measurableSet_Icc fun t ht ↦ ?_
  have hγ_src : γ t ∈ (chartAt H x).source := (hr₂ (hη_ball t ht)).2.1
  have hγ_base : γ t ∈ T.baseSet := by simpa [T] using hγ_src
  have hγ_norm : ‖T.symmL ℝ (γ t)‖ ≤ (C₂ : ℝ) :=
    (hr₂ (hη_ball t ht)).2.2.le.trans
      ((Real.le_coe_toNNReal C).trans (by exact_mod_cast (le_self_add : Real.toNNReal C ≤ C₂)))
  have hud_r : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have heq_on : EqOn ((extChartAt I x) ∘ γ) η (Icc (0 : ℝ) 1) :=
    fun s hs ↦ (extChartAt I x).right_inv (hη_tgt hs)
  have hvec : T.continuousLinearMapAt ℝ (γ t) (mfderiv[Icc 0 1] γ t 1) =
      fderivWithin ℝ η (Icc 0 1) t 1 := by
    have h1 : T.continuousLinearMapAt ℝ (γ t) (mfderiv[Icc 0 1] γ t 1) =
        (mfderiv I 𝓘(ℝ, E) (extChartAt I x) (γ t)) (mfderiv[Icc 0 1] γ t 1) := by
      rw [TangentBundle.continuousLinearMapAt_trivializationAt hγ_src]
      rfl
    have hmap := TauCeti.Manifold.curveVelocityWithin_map (mdifferentiableAt_extChartAt hγ_src)
      hud_r (γ_smooth.mdifferentiableOn one_ne_zero t ht)
    rw [TauCeti.Manifold.curveVelocityWithin_apply, TauCeti.Manifold.curveVelocityWithin_apply]
      at hmap
    have h2 : (mfderiv[Icc 0 1] ((extChartAt I x) ∘ γ) t) 1 =
        fderivWithin ℝ η (Icc 0 1) t 1 := by
      rw [mfderivWithin_congr heq_on (heq_on ht), mfderivWithin_eq_fderivWithin]
      rfl
    exact h1.trans (hmap.symm.trans h2)
  calc ‖mfderiv[Icc 0 1] γ t 1‖ₑ
      = ‖T.symmL ℝ (γ t) (T.continuousLinearMapAt ℝ (γ t) (mfderiv[Icc 0 1] γ t 1))‖ₑ := by
        rw [T.symmL_continuousLinearMapAt hγ_base]
    _ = ‖T.symmL ℝ (γ t) (fderivWithin ℝ η (Icc 0 1) t 1)‖ₑ := by rw [hvec]
    _ ≤ ‖T.symmL ℝ (γ t)‖ₑ * ‖fderivWithin ℝ η (Icc 0 1) t 1‖ₑ :=
        ContinuousLinearMap.le_opENorm _ _
    _ ≤ (C₂ : ℝ≥0∞) * ‖fderivWithin ℝ η (Icc 0 1) t 1‖ₑ := by
        gcongr
        rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal hγ_norm

/-- Every `C¹` boundaryless Riemannian manifold (`[IsRiemannianManifold I M]`) has locally
bi-Lipschitz extended charts. -/
instance instIsChartBiLipschitz_of_isRiemannianManifold {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [IsRiemannianManifold I M] : IsChartBiLipschitz I M := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨r₁, K₁, hr₁_pos, hlip_fwd⟩ := exists_lipschitzOnWith_extChartAt_ball (I := I) x
  obtain ⟨r₂, C₂, hr₂_pos, hlip_inv⟩ := exists_lipschitzOnWith_extChartAt_symm_ball (I := I) x
  let U : Set M := Metric.ball x r₁ ∩ (chartAt H x).source ∩
    (extChartAt I x) ⁻¹' Metric.ball (extChartAt I x x) r₂
  have hU_nhds : U ∈ 𝓝 x := by
    refine inter_mem (inter_mem (Metric.ball_mem_nhds x hr₁_pos) (chart_source_mem_nhds H x)) ?_
    exact (continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ hr₂_pos)
  set K : ℝ≥0 := max K₁ (C₂ + 1)
  have hK_pos : 0 < K := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  refine ⟨U, hU_nhds, inter_subset_left.trans inter_subset_right, K, hK_pos, ?_, ?_⟩
  · exact (hlip_fwd.mono (inter_subset_left.trans inter_subset_left)).weaken (le_max_left _ _)
  · refine (hlip_inv.mono ?_).weaken
      ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
    rintro _ ⟨y, hy, rfl⟩
    exact hy.2

end HolderAndBiLipschitz

/-! ### 2. Smooth flat Riemannian bundle and bi-Lipschitz charts on `UnitAddTorus` -/

section UnitAddTorusMetric

/-- Canonical product model with corners `ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)` for
`UnitAddTorus ι` (`ι → AddCircle (1 : ℝ)`). -/
abbrev unitTorusModel (ι : Type*) [Fintype ι] :
    ModelWithCorners ℝ (ι → ℝ) (ModelPi fun _ : ι ↦ ℝ) :=
  ModelWithCorners.pi fun _ : ι ↦ 𝓘(ℝ)

private def flatDot (ι : Type*) [Fintype ι] : (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun v ↦
        { toFun := fun w ↦ ∑ i, v i * w i
          map_add' := fun w₁ w₂ ↦ by simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c w ↦ by simp [mul_left_comm, Finset.mul_sum] }
      map_add' := fun v₁ v₂ ↦ by ext w; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c v ↦ by ext w; simp [mul_assoc, Finset.mul_sum] }
    (Fintype.card ι)
    (fun v w ↦ by
      rw [Real.norm_eq_abs]
      calc |∑ i, v i * w i|
          ≤ ∑ i, |v i * w i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ : ι, ‖v‖ * ‖w‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul]
            exact mul_le_mul (norm_le_pi_norm v i) (norm_le_pi_norm w i)
              (abs_nonneg _) (norm_nonneg _)
        _ = (Fintype.card ι : ℝ) * ‖v‖ * ‖w‖ := by
            simp [Finset.sum_const, nsmul_eq_mul, mul_assoc])

@[simp]
private lemma flatDot_apply {ι : Type*} [Fintype ι] (v w : ι → ℝ) :
    flatDot ι v w = ∑ i, v i * w i := rfl

private lemma hasMFDerivAt_add_left_addCircle {p : ℝ} [Fact (0 < p)] (a x : AddCircle p) :
    HasMFDerivAt 𝓘(ℝ) 𝓘(ℝ) (a + ·) x (ContinuousLinearMap.id ℝ ℝ) := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact AddCircle.hasMFDerivAt_of_comp_coe_eq (g := ((s : AddCircle p) + ·)) (f := (s + ·))
    (funext fun u ↦ (AddCircle.coe_add p s u).symm) ((hasFDerivAt_id t).const_add s)

private lemma hasMFDerivAt_addLeft_unitAddTorus {ι : Type*} [Fintype ι]
    (a x : UnitAddTorus ι) :
    HasMFDerivAt (unitTorusModel ι) (unitTorusModel ι) (a + ·) x
      (ContinuousLinearMap.id ℝ (ι → ℝ)) :=
  (TauCeti.hasMFDerivAt_pi (M := fun _ : ι ↦ AddCircle (1 : ℝ)) (I := fun _ ↦ 𝓘(ℝ))
    (f := fun y : UnitAddTorus ι ↦ a + y) fun i ↦
      (hasMFDerivAt_add_left_addCircle (a i) (x i)).comp x
        (TauCeti.hasMFDerivAt_apply (M := fun _ : ι ↦ AddCircle (1 : ℝ))
          (I := fun _ ↦ 𝓘(ℝ)) i x)).congr_mfderiv (by ext v i; rfl)

private lemma mfderiv_addLeft_unitAddTorus {ι : Type*} [Fintype ι]
    (a x : UnitAddTorus ι) :
    mfderiv (unitTorusModel ι) (unitTorusModel ι) (a + ·) x =
      ContinuousLinearMap.id ℝ (ι → ℝ) :=
  (hasMFDerivAt_addLeft_unitAddTorus a x).mfderiv

/-- Smooth flat Euclidean Riemannian metric `⟨v, w⟩ = ∑ i, v i * w i` on `UnitAddTorus ι`. -/
noncomputable def unitAddTorusFlatMetric (ι : Type*) [Fintype ι] :
    ContMDiffRiemannianMetric (unitTorusModel ι) ∞ (ι → ℝ)
      (fun x : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) x) := by
  refine ContMDiffRiemannianMetric.ofPositiveDefiniteSection
    ⟨fun _ ↦ flatDot ι, ?_⟩
    ((TauCeti.Manifold.mem_positiveDefiniteBilinearSections _).2
      ⟨(TauCeti.Manifold.mem_symmetricBilinearSections _).2 fun _ v w ↦ by
          change ∑ i, v i * w i = ∑ i, w i * v i
          exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _,
        fun _ v hv ↦ by
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
          exact Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (v j))
            ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩⟩)
  intro x₀
  have hpull :
      ContMDiffAt (unitTorusModel ι)
        ((unitTorusModel ι).prod 𝓘(ℝ, (ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)) ∞
        (fun x : UnitAddTorus ι ↦ TotalSpace.mk' ((ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
          (E := fun y : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) y →L[ℝ]
            TangentSpace (unitTorusModel ι) y →L[ℝ] ℝ) x
          ((ContinuousLinearMap.precomp ℝ
              (mfderiv (unitTorusModel ι) (unitTorusModel ι) (-x + ·) x)).comp
            ((flatDot ι).comp
              (mfderiv (unitTorusModel ι) (unitTorusModel ι) (-x + ·) x)))) x₀ := by
    refine contMDiffAt_bilinearForm_pullback_of_inTangentCoordinates
      (f := fun x : UnitAddTorus ι ↦ -x + x)
      (b := fun _ : UnitAddTorus ι ↦ flatDot ι) ?_ ?_
    · have hconst :
          (fun x : UnitAddTorus ι ↦ TotalSpace.mk' ((ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
            (E := fun y : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) y →L[ℝ]
              TangentSpace (unitTorusModel ι) y →L[ℝ] ℝ) (-x + x) (flatDot ι)) =
          fun _ ↦ TotalSpace.mk' ((ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
            (E := fun y : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) y →L[ℝ]
              TangentSpace (unitTorusModel ι) y →L[ℝ] ℝ) 0 (flatDot ι) := by
        funext x; rw [neg_add_cancel]
      rw [hconst]
      exact contMDiffAt_const
    · have hadd_neg : ContMDiff ((unitTorusModel ι).prod (unitTorusModel ι))
          (unitTorusModel ι) ∞ (fun p : UnitAddTorus ι × UnitAddTorus ι ↦ -p.1 + p.2) :=
        contMDiff_pi_iff.2 fun i ↦
          ((contMDiff_apply.comp contMDiff_fst).neg).add (contMDiff_apply.comp contMDiff_snd)
      exact ContMDiffAt.mfderiv (fun x y : UnitAddTorus ι ↦ -x + y) (fun x ↦ x)
        hadd_neg.contMDiffAt contMDiffAt_id (by simp)
  refine hpull.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ ?_)
  refine congrArg (TotalSpace.mk' ((ι → ℝ) →L[ℝ] (ι → ℝ) →L[ℝ] ℝ)
    (E := fun y : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) y →L[ℝ]
      TangentSpace (unitTorusModel ι) y →L[ℝ] ℝ) x) ?_
  change flatDot ι =
    (ContinuousLinearMap.precomp ℝ
        (mfderiv (unitTorusModel ι) (unitTorusModel ι) (-x + ·) x)).comp
      ((flatDot ι).comp
        (mfderiv (unitTorusModel ι) (unitTorusModel ι) (-x + ·) x))
  rw [mfderiv_addLeft_unitAddTorus]
  ext v w
  rfl

/-- Canonical `RiemannianBundle` instance on `UnitAddTorus ι` induced by
`unitAddTorusFlatMetric`. -/
noncomputable instance instRiemannianBundleUnitAddTorus (ι : Type*) [Fintype ι] :
    RiemannianBundle (fun x : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) x) :=
  ⟨(unitAddTorusFlatMetric ι).toRiemannianMetric⟩

/-- Canonical smooth (`∞`) `IsContMDiffRiemannianBundle` instance on `UnitAddTorus ι` (from which
Mathlib's `LEInfty` instance automatically derives `IsContMDiffRiemannianBundle` for all finite
smoothness orders `0, 1, 2, ...`). -/
instance instIsContMDiffRiemannianBundleUnitAddTorus (ι : Type*) [Fintype ι] :
    IsContMDiffRiemannianBundle (unitTorusModel ι) ∞ (ι → ℝ)
      (fun x : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) x) :=
  Bundle.instIsContMDiffRiemannianBundle (unitAddTorusFlatMetric ι)

/-- Canonical `IsContinuousRiemannianBundle` instance on `UnitAddTorus ι`. -/
instance instIsContinuousRiemannianBundleUnitAddTorus (ι : Type*) [Fintype ι] :
    IsContinuousRiemannianBundle (ι → ℝ)
      (fun x : UnitAddTorus ι ↦ TangentSpace (unitTorusModel ι) x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := unitTorusModel ι) (n := ∞)

@[simp]
theorem inner_unitAddTorus_tangentSpace {ι : Type*} [Fintype ι] (x : UnitAddTorus ι)
    (v w : TangentSpace (unitTorusModel ι) x) :
    inner ℝ v w = ∑ i, v i * w i :=
  ContMDiffRiemannianMetric.ofPositiveDefiniteSection_inner _ _ x v w

/-- Squared Riemannian fiber norm `‖v‖ ^ 2 = ∑ i, v i ^ 2` on
`TangentSpace (unitTorusModel ι) x`. -/
theorem norm_unitAddTorus_tangentSpace_sq {ι : Type*} [Fintype ι] (x : UnitAddTorus ι)
    (v : TangentSpace (unitTorusModel ι) x) :
    ‖v‖ ^ 2 = ∑ i, v i ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_unitAddTorus_tangentSpace]
  exact Finset.sum_congr rfl fun i _ ↦ (sq (v i)).symm

/-- Lower bound comparing the supremum norm on `ι → ℝ` to the flat Riemannian fiber norm on
`TangentSpace (unitTorusModel ι) x`. -/
theorem norm_pi_le_norm_unitAddTorus_tangentSpace {ι : Type*} [Fintype ι] (x : UnitAddTorus ι)
    (v : TangentSpace (unitTorusModel ι) x) :
    ‖fun i : ι ↦ v i‖ ≤ ‖v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun i ↦ ?_
  have hsq : |v i| ^ 2 ≤ ‖v‖ ^ 2 := by
    rw [sq_abs, norm_unitAddTorus_tangentSpace_sq]
    exact Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
  simpa [Real.norm_eq_abs] using (abs_le_of_sq_le_sq' hsq (norm_nonneg v)).2

/-- Upper bound comparing the flat Riemannian fiber norm on `TangentSpace (unitTorusModel ι) x` to
`√(Fintype.card ι)` times the supremum norm on `ι → ℝ`. -/
theorem norm_unitAddTorus_tangentSpace_le {ι : Type*} [Fintype ι] (x : UnitAddTorus ι)
    (v : TangentSpace (unitTorusModel ι) x) :
    ‖v‖ ≤ Real.sqrt (Fintype.card ι) * ‖fun i : ι ↦ v i‖ := by
  set vp : ι → ℝ := fun i ↦ v i
  have hsq : ‖v‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖vp‖) ^ 2 := by
    rw [norm_unitAddTorus_tangentSpace_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc ∑ i, v i ^ 2
        ≤ ∑ _ : ι, ‖vp‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            rw [← sq_abs (v i)]
            have hi : |v i| ≤ ‖vp‖ := by
              simpa [vp, Real.norm_eq_abs] using norm_le_pi_norm vp i
            exact pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = (Fintype.card ι : ℝ) * ‖vp‖ ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul]
  have hrhs : 0 ≤ Real.sqrt (Fintype.card ι) * ‖vp‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg vp)
  exact (abs_le_of_sq_le_sq' hsq hrhs).2

/-- On `UnitAddTorus ι`, extended charts are locally `1`-bi-Lipschitz (local isometries between the
supremum product metric on `UnitAddTorus ι` and the supremum norm on `ι → ℝ`). -/
instance instIsChartBiLipschitz_unitAddTorus (ι : Type*) [Fintype ι] :
    IsChartBiLipschitz (unitTorusModel ι) (UnitAddTorus ι) := by
  refine ⟨fun x ↦ ?_⟩
  let I₀ := unitTorusModel ι
  let U : Set (UnitAddTorus ι) :=
    (chartAt (ModelPi fun _ : ι ↦ ℝ) x).source ∩
      (extChartAt I₀ x) ⁻¹' Metric.ball (extChartAt I₀ x x) (1 / 4 : ℝ)
  have hU_nhds : U ∈ 𝓝 x :=
    inter_mem (chart_source_mem_nhds (ModelPi fun _ : ι ↦ ℝ) x)
      ((continuousAt_extChartAt x).preimage_mem_nhds (Metric.ball_mem_nhds _ (by positivity)))
  have hcoe_chart : ∀ y ∈ (chartAt (ModelPi fun _ : ι ↦ ℝ) x).source, ∀ i : ι,
      ((extChartAt I₀ x y i : ℝ) : AddCircle (1 : ℝ)) = y i := by
    intro y hy i
    have hyi : y i ∈ (chartAt ℝ (x i)).source := hy i trivial
    exact AddCircle.coe_apply_of_mem_atlas (chart_mem_atlas ℝ (x i)) hyi
  have hisom : ∀ y₁ ∈ U, ∀ y₂ ∈ U,
      dist (extChartAt I₀ x y₁) (extChartAt I₀ x y₂) = dist y₁ y₂ := by
    intro y₁ hy₁ y₂ hy₂
    have hcoord : ∀ i : ι,
        dist (extChartAt I₀ x y₁ i) (extChartAt I₀ x y₂ i) = dist (y₁ i) (y₂ i) := by
      intro i
      have ha : |extChartAt I₀ x y₁ i - extChartAt I₀ x x i| < 1 / 4 := by
        have h1 : |extChartAt I₀ x y₁ i - extChartAt I₀ x x i| ≤
            ‖extChartAt I₀ x y₁ - extChartAt I₀ x x‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (extChartAt I₀ x y₁ - extChartAt I₀ x x) i
        have hlt : ‖extChartAt I₀ x y₁ - extChartAt I₀ x x‖ < 1 / 4 := by
          simpa [dist_eq_norm] using hy₁.2
        exact h1.trans_lt hlt
      have hb : |extChartAt I₀ x y₂ i - extChartAt I₀ x x i| < 1 / 4 := by
        have h1 : |extChartAt I₀ x y₂ i - extChartAt I₀ x x i| ≤
            ‖extChartAt I₀ x y₂ - extChartAt I₀ x x‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_le_pi_norm (extChartAt I₀ x y₂ - extChartAt I₀ x x) i
        have hlt : ‖extChartAt I₀ x y₂ - extChartAt I₀ x x‖ < 1 / 4 := by
          simpa [dist_eq_norm] using hy₂.2
        exact h1.trans_lt hlt
      have hab : |extChartAt I₀ x y₁ i - extChartAt I₀ x y₂ i| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_of_pos one_pos]
        have hsub : extChartAt I₀ x y₁ i - extChartAt I₀ x y₂ i =
            (extChartAt I₀ x y₁ i - extChartAt I₀ x x i) -
              (extChartAt I₀ x y₂ i - extChartAt I₀ x x i) := by ring
        calc |extChartAt I₀ x y₁ i - extChartAt I₀ x y₂ i|
            ≤ |extChartAt I₀ x y₁ i - extChartAt I₀ x x i| +
                |extChartAt I₀ x y₂ i - extChartAt I₀ x x i| := by
              rw [hsub]; exact abs_sub _ _
          _ ≤ 1 / 4 + 1 / 4 := add_le_add ha.le hb.le
          _ = (1 : ℝ) / 2 := by norm_num
      rw [← hcoe_chart y₁ hy₁.1 i, ← hcoe_chart y₂ hy₂.1 i, dist_eq_norm, dist_eq_norm,
        ← QuotientAddGroup.mk_sub,
        (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).mpr hab, Real.norm_eq_abs]
    rw [dist_pi_def, dist_pi_def]
    exact congrArg NNReal.toReal (Finset.sup_congr rfl fun i _ ↦ NNReal.eq (hcoord i))
  refine ⟨U, hU_nhds, inter_subset_left, 1, one_pos, ?_, ?_⟩
  · intro y₁ hy₁ y₂ hy₂
    rw [edist_dist, edist_dist, hisom y₁ hy₁ y₂ hy₂, ENNReal.coe_one, one_mul]
  · rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    have h1 : (extChartAt I₀ x).symm (extChartAt I₀ x y₁) = y₁ :=
      (extChartAt I₀ x).left_inv (by simpa [extChartAt_source] using hy₁.1)
    have h2 : (extChartAt I₀ x).symm (extChartAt I₀ x y₂) = y₂ :=
      (extChartAt I₀ x).left_inv (by simpa [extChartAt_source] using hy₂.1)
    rw [edist_dist, edist_dist, h1, h2, hisom y₁ hy₁ y₂ hy₂, ENNReal.coe_one, one_mul]

end UnitAddTorusMetric

end Manifold

/-! ### 3. Normalized Riemannian volume and doubling measure instances -/

namespace MeasureTheory

/-- Scoped `IsProbabilityMeasure` instance on `(volume : Measure (UnitAddTorus ι))`. -/
scoped instance instIsProbabilityMeasureVolumeUnitAddTorus (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

section NormalizedRiemannianVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- **`IsNormalizedRiemannianVolume I μ`**: `μ` is a probability measure equal to a positive scalar
multiple `c • TauCeti.riemannianVolume I M` (`0 < c`) of the Riemannian volume measure. -/
@[expose]
def IsNormalizedRiemannianVolume (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure M) : Prop :=
  IsProbabilityMeasure μ ∧ ∃ c : ℝ≥0, 0 < c ∧ μ = c • TauCeti.riemannianVolume I M

/-- Definitional unfolding of `PaperLib.MeasureTheory.IsNormalizedRiemannianVolume`. -/
lemma isNormalizedRiemannianVolume_def (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    (μ : Measure M) :
    IsNormalizedRiemannianVolume I μ =
      (IsProbabilityMeasure μ ∧ ∃ c : ℝ≥0, 0 < c ∧ μ = c • TauCeti.riemannianVolume I M) := rfl

@[grind =]
lemma isNormalizedRiemannianVolume_iff {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {μ : Measure M} :
    IsNormalizedRiemannianVolume I μ ↔
      IsProbabilityMeasure μ ∧ ∃ c : ℝ≥0, 0 < c ∧ μ = c • TauCeti.riemannianVolume I M :=
  Iff.rfl

/-- `IsNormalizedRiemannianVolume I μ` supplies `IsProbabilityMeasure μ`. -/
theorem IsNormalizedRiemannianVolume.isProbabilityMeasure {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {μ : Measure M} (hμ : IsNormalizedRiemannianVolume I μ) : IsProbabilityMeasure μ :=
  hμ.1

/-- `IsNormalizedRiemannianVolume I μ` supplies `Measure.IsOpenPosMeasure μ`. -/
theorem IsNormalizedRiemannianVolume.isOpenPosMeasure {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [MeasurableSpace M] [BorelSpace M] [LindelofSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {μ : Measure M} (hμ : IsNormalizedRiemannianVolume I μ) : Measure.IsOpenPosMeasure μ := by
  obtain ⟨_, c, hc, rfl⟩ := hμ
  exact Measure.isOpenPosMeasure_smul _ (ENNReal.coe_ne_zero.mpr hc.ne')

/-- On any nonempty compact Riemannian manifold, normalizing `TauCeti.riemannianVolume I M` by its
total mass produces an `IsNormalizedRiemannianVolume` probability measure. -/
theorem isNormalizedRiemannianVolume_of_compact (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [CompactSpace M] [Nonempty M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] :
    ∃ μ : Measure M, IsNormalizedRiemannianVolume I μ := by
  have hpos : 0 < TauCeti.riemannianTotalVolume I M := by
    rw [TauCeti.riemannianTotalVolume_def]
    exact ENNReal.toReal_pos (IsOpen.measure_ne_zero _ isOpen_univ univ_nonempty) (by finiteness)
  set c : ℝ≥0 := (Real.toNNReal (TauCeti.riemannianTotalVolume I M))⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Real.toNNReal_pos.mpr hpos)
  refine ⟨c • TauCeti.riemannianVolume I M, ⟨?_⟩, c, hc_pos, rfl⟩
  rw [Measure.coe_nnreal_smul_apply, ← TauCeti.ofReal_riemannianTotalVolume]
  change (c : ℝ≥0∞) * (Real.toNNReal (TauCeti.riemannianTotalVolume I M) : ℝ≥0∞) = 1
  rw [← ENNReal.coe_mul, inv_mul_cancel₀ (Real.toNNReal_pos.mpr hpos).ne', ENNReal.coe_one]

private lemma exists_chart_biLipschitz_density_ball {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [Manifold.IsChartBiLipschitz I M] (α : M) :
    ∃ (R₀ r δE : ℝ) (K m Mhi : ℝ≥0),
      0 < R₀ ∧ 0 < r ∧ 0 < δE ∧ 3 * r ≤ R₀ ∧ (K : ℝ) * r < δE ∧
      1 ≤ K ∧ 0 < m ∧ m ≤ Mhi ∧
      Metric.ball α R₀ ⊆ (chartAt H α).source ∧
      Metric.ball (extChartAt I α α) (2 * δE) ⊆ (extChartAt I α) '' Metric.ball α R₀ ∧
      LipschitzOnWith K (extChartAt I α) (Metric.ball α R₀) ∧
      LipschitzOnWith K (extChartAt I α).symm ((extChartAt I α) '' Metric.ball α R₀) ∧
      (∀ z ∈ Metric.ball α R₀,
        (m : ℝ) ≤ TauCeti.chartVolumeDensity (I := I) α z ∧
        TauCeti.chartVolumeDensity (I := I) α z ≤ (Mhi : ℝ)) := by
  obtain ⟨U₁, hU₁_nhds, hU₁_src, K₀, _, hlip₁, hlip₂⟩ :=
    Manifold.IsChartBiLipschitz.out (I := I) α
  have hdens_pos : 0 < TauCeti.chartVolumeDensity (I := I) α α :=
    TauCeti.chartVolumeDensity_pos (I := I) α (mem_chart_source H α)
  have hcat : ContinuousAt (TauCeti.chartVolumeDensity (I := I) α) α := by
    have : IsManifold I (0 + 1) M := by simpa using (inferInstance : IsManifold I 1 M)
    have : IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x) :=
      IsContinuousRiemannianBundle.toIsContMDiffZero
    exact (TauCeti.contMDiffOn_chartVolumeDensity (I := I) (n := 0) α).continuousOn.continuousAt
      (by simpa [TangentBundle.trivializationAt_baseSet] using chart_source_mem_nhds H α)
  set d₀ := TauCeti.chartVolumeDensity (I := I) α α
  have hU₂_nhds : {z | d₀ / 2 < TauCeti.chartVolumeDensity (I := I) α z ∧
      TauCeti.chartVolumeDensity (I := I) α z < 2 * d₀} ∈ 𝓝 α :=
    hcat.preimage_mem_nhds (Ioo_mem_nhds (by linarith) (by linarith))
  obtain ⟨R₀, hR₀_pos, hR₀_sub⟩ := Metric.mem_nhds_iff.mp (inter_mem hU₁_nhds hU₂_nhds)
  have hR₀_src : Metric.ball α R₀ ⊆ (chartAt H α).source :=
    fun z hz ↦ hU₁_src (hR₀_sub hz).1
  have himg_nhds : (extChartAt I α) '' Metric.ball α R₀ ∈ 𝓝 (extChartAt I α α) := by
    have heq_img : (extChartAt I α) '' Metric.ball α R₀ =
        (extChartAt I α).target ∩ (extChartAt I α).symm ⁻¹' Metric.ball α R₀ := by
      ext w
      constructor
      · rintro ⟨z, hz, rfl⟩
        have hz_src : z ∈ (extChartAt I α).source := by
          simpa [extChartAt_source] using hR₀_src hz
        refine ⟨(extChartAt I α).map_source hz_src, ?_⟩
        rw [mem_preimage, (extChartAt I α).left_inv hz_src]
        exact hz
      · rintro ⟨hw_tgt, hw_pre⟩
        exact ⟨(extChartAt I α).symm w, hw_pre, (extChartAt I α).right_inv hw_tgt⟩
    rw [heq_img]
    refine inter_mem (extChartAt_target_mem_nhds α) ?_
    refine ((continuousOn_extChartAt_symm α).continuousAt
      (extChartAt_target_mem_nhds α)).preimage_mem_nhds ?_
    rw [(extChartAt I α).left_inv (mem_extChartAt_source α)]
    exact Metric.ball_mem_nhds α hR₀_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂_sub⟩ := Metric.mem_nhds_iff.mp himg_nhds
  set K := max K₀ 1
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le one_pos (by exact_mod_cast le_max_right K₀ 1)
  set δE := δ₂ / 2
  have hδE_pos : 0 < δE := half_pos hδ₂_pos
  set r := min (R₀ / 3) (δE / (2 * (K : ℝ)))
  have hr_pos : 0 < r := lt_min (by positivity) (by positivity)
  refine ⟨R₀, r, δE, K, Real.toNNReal (d₀ / 2), Real.toNNReal (2 * d₀),
    hR₀_pos, hr_pos, hδE_pos,
    by have := min_le_left (R₀ / 3) (δE / (2 * (K : ℝ))); linarith,
    by
      calc (K : ℝ) * r ≤ (K : ℝ) * (δE / (2 * (K : ℝ))) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) K.coe_nonneg
        _ = δE / 2 := by field_simp [hK_pos.ne']
        _ < δE := half_lt_self hδE_pos,
    le_max_right _ _, Real.toNNReal_pos.mpr (half_pos hdens_pos),
    Real.toNNReal_mono (by linarith), hR₀_src,
    by simpa [δE, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hδ₂_sub,
    (hlip₁.mono fun z hz ↦ (hR₀_sub hz).1).weaken (le_max_left _ _),
    (hlip₂.mono (image_mono fun z hz ↦ (hR₀_sub hz).1)).weaken (le_max_left _ _),
    fun z hz ↦ by
      rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
      exact ⟨(hR₀_sub hz).2.1.le, (hR₀_sub hz).2.2.le⟩⟩

private lemma riemannianVolume_closedBall_two_mul_le {I : ModelWithCorners ℝ E H}
    {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    {α x : M} {R₀ r δE ε : ℝ} {K m Mhi : ℝ≥0}
    (hR₀_pos : 0 < R₀) (hr_R₀ : 3 * r ≤ R₀) (hKr_δE : (K : ℝ) * r < δE)
    (hK_ge : 1 ≤ K) (hm_pos : 0 < m)
    (hsrc : Metric.ball α R₀ ⊆ (chartAt H α).source)
    (hball_img : Metric.ball (extChartAt I α α) (2 * δE) ⊆ (extChartAt I α) '' Metric.ball α R₀)
    (hlip : LipschitzOnWith K (extChartAt I α) (Metric.ball α R₀))
    (hlip_inv : LipschitzOnWith K (extChartAt I α).symm ((extChartAt I α) '' Metric.ball α R₀))
    (hdens : ∀ z ∈ Metric.ball α R₀,
      (m : ℝ) ≤ TauCeti.chartVolumeDensity (I := I) α z ∧
      TauCeti.chartVolumeDensity (I := I) α z ≤ (Mhi : ℝ))
    (hxα : x ∈ Metric.ball α r) (hε_pos : 0 < ε) (hε_lt_r : ε < r) (hε_lt_δE : ε < δE) :
    TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε)) ≤
      (((Mhi / m) * (2 * K ^ 2) ^ (Module.finrank ℝ E) : ℝ≥0) : ℝ≥0∞) *
        TauCeti.riemannianVolume I M (Metric.closedBall x ε) := by
  let _mE : MeasurableSpace E := TauCeti.extChartAtMeasurableSpaceE (E := E)
  have _hBE : BorelSpace E := TauCeti.extChartAtBorelSpaceE (E := E)
  have hK_one : (1 : ℝ) ≤ K := by exact_mod_cast hK_ge
  have hK_pos : (0 : ℝ) < K := lt_of_lt_of_le one_pos hK_one
  have hcb2_R₀ : Metric.closedBall x (2 * ε) ⊆ Metric.ball α R₀ := fun z hz ↦ by
    rw [mem_ball]
    calc dist z α ≤ dist z x + dist x α := dist_triangle z x α
      _ ≤ 2 * ε + dist x α := add_le_add_left (mem_closedBall.mp hz) _
      _ < 2 * r + r := by linarith [mem_ball.mp hxα]
      _ ≤ R₀ := by linarith
  have hcb1_R₀ : Metric.closedBall x ε ⊆ Metric.ball α R₀ :=
    (Metric.closedBall_subset_closedBall (by linarith)).trans hcb2_R₀
  set νE : Measure E := (Module.finBasis ℝ E).addHaar
  set y : E := extChartAt I α x
  have hx_R₀ : x ∈ Metric.ball α R₀ := hcb1_R₀ (mem_closedBall_self hε_pos.le)
  have himg_upper : extChartAt I α '' Metric.closedBall x (2 * ε) ⊆
      Metric.closedBall y (2 * (K : ℝ) * ε) := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_closedBall]
    calc dist (extChartAt I α z) y
        ≤ (K : ℝ) * dist z x := hlip.dist_le_mul z (hcb2_R₀ hz) x hx_R₀
      _ ≤ (K : ℝ) * (2 * ε) := mul_le_mul_of_nonneg_left (mem_closedBall.mp hz) K.coe_nonneg
      _ = 2 * (K : ℝ) * ε := by ring
  have hvol_upper : TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε)) ≤
      (Mhi : ℝ≥0∞) * νE (Metric.closedBall y (2 * (K : ℝ) * ε)) := by
    have hsub_src : Metric.closedBall x (2 * ε) ⊆ (chartAt H α).source := hcb2_R₀.trans hsrc
    have himg_meas : MeasurableSet (extChartAt I α '' Metric.closedBall x (2 * ε)) :=
      ((isCompact_closedBall x (2 * ε)).image_of_continuousOn
        ((continuousOn_extChartAt α).mono
          (by simpa [extChartAt_source] using hsub_src))).measurableSet
    have hlint := TauCeti.setLIntegral_riemannianVolume_of_subset (I := I) hsub_src
      isClosed_closedBall.measurableSet (fun _ ↦ 1)
    simp only [mul_one, setLIntegral_one] at hlint
    rw [hlint]
    calc ∫⁻ w in extChartAt I α '' Metric.closedBall x (2 * ε),
            ENNReal.ofReal (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm w)) ∂νE
        ≤ ∫⁻ _ in extChartAt I α '' Metric.closedBall x (2 * ε), (Mhi : ℝ≥0∞) ∂νE := by
          refine setLIntegral_mono' himg_meas fun w hw ↦ ?_
          obtain ⟨z, hz, rfl⟩ := hw
          rw [(extChartAt I α).left_inv (by simpa [extChartAt_source] using hsub_src hz),
            ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hdens z (hcb2_R₀ hz)).2
      _ = (Mhi : ℝ≥0∞) * νE (extChartAt I α '' Metric.closedBall x (2 * ε)) := by simp
      _ ≤ (Mhi : ℝ≥0∞) * νE (Metric.closedBall y (2 * (K : ℝ) * ε)) :=
          mul_le_mul_of_nonneg_left (measure_mono himg_upper) bot_le
  have himg_lower : Metric.closedBall y (ε / (K : ℝ)) ⊆
      extChartAt I α '' Metric.closedBall x ε := fun w hw ↦ by
    have hy_α : dist y (extChartAt I α α) < δE := by
      have hα_R₀ : α ∈ Metric.ball α R₀ := Metric.mem_ball_self hR₀_pos
      calc dist (extChartAt I α x) (extChartAt I α α)
          ≤ (K : ℝ) * dist x α := hlip.dist_le_mul x hx_R₀ α hα_R₀
        _ < (K : ℝ) * r := mul_lt_mul_of_pos_left (mem_ball.mp hxα) hK_pos
        _ < δE := hKr_δE
    have hw_δE : dist w y < δE := by
      calc dist w y ≤ ε / (K : ℝ) := mem_closedBall.mp hw
        _ ≤ ε / 1 := div_le_div_of_nonneg_left hε_pos.le zero_lt_one hK_one
        _ < δE := by simpa using hε_lt_δE
    have hw_ball : w ∈ Metric.ball (extChartAt I α α) (2 * δE) := by
      rw [mem_ball]
      calc dist w (extChartAt I α α) ≤ dist w y + dist y (extChartAt I α α) := dist_triangle w y _
        _ < δE + δE := add_lt_add hw_δE hy_α
        _ = 2 * δE := by ring
    obtain ⟨z, hz_R₀, rfl⟩ := hball_img hw_ball
    refine ⟨z, ?_, rfl⟩
    rw [mem_closedBall]
    have hz_src : z ∈ (extChartAt I α).source := by simpa [extChartAt_source] using hsrc hz_R₀
    have hx_src : x ∈ (extChartAt I α).source := by simpa [extChartAt_source] using hsrc hx_R₀
    calc dist z x
        = dist ((extChartAt I α).symm (extChartAt I α z))
            ((extChartAt I α).symm (extChartAt I α x)) := by
          rw [(extChartAt I α).left_inv hz_src, (extChartAt I α).left_inv hx_src]
      _ ≤ (K : ℝ) * dist (extChartAt I α z) y :=
          hlip_inv.dist_le_mul _ (mem_image_of_mem _ hz_R₀) _ (mem_image_of_mem _ hx_R₀)
      _ ≤ (K : ℝ) * (ε / (K : ℝ)) :=
          mul_le_mul_of_nonneg_left (mem_closedBall.mp hw) K.coe_nonneg
      _ = ε := mul_div_cancel₀ ε hK_pos.ne'
  have hvol_lower : (m : ℝ≥0∞) * νE (Metric.closedBall y (ε / (K : ℝ))) ≤
      TauCeti.riemannianVolume I M (Metric.closedBall x ε) := by
    have hsub_src : Metric.closedBall x ε ⊆ (chartAt H α).source := hcb1_R₀.trans hsrc
    have himg_meas : MeasurableSet (extChartAt I α '' Metric.closedBall x ε) :=
      ((isCompact_closedBall x ε).image_of_continuousOn
        ((continuousOn_extChartAt α).mono
          (by simpa [extChartAt_source] using hsub_src))).measurableSet
    have hlint := TauCeti.setLIntegral_riemannianVolume_of_subset (I := I) hsub_src
      isClosed_closedBall.measurableSet (fun _ ↦ 1)
    simp only [mul_one, setLIntegral_one] at hlint
    rw [hlint]
    calc (m : ℝ≥0∞) * νE (Metric.closedBall y (ε / (K : ℝ)))
        ≤ (m : ℝ≥0∞) * νE (extChartAt I α '' Metric.closedBall x ε) :=
          mul_le_mul_of_nonneg_left (measure_mono himg_lower) bot_le
      _ = ∫⁻ _ in extChartAt I α '' Metric.closedBall x ε, (m : ℝ≥0∞) ∂νE := by simp
      _ ≤ ∫⁻ w in extChartAt I α '' Metric.closedBall x ε,
            ENNReal.ofReal
              (TauCeti.chartVolumeDensity (I := I) α ((extChartAt I α).symm w)) ∂νE := by
          refine setLIntegral_mono' himg_meas fun w hw ↦ ?_
          obtain ⟨z, hz, rfl⟩ := hw
          rw [(extChartAt I α).left_inv (by simpa [extChartAt_source] using hsub_src hz),
            ← ENNReal.ofReal_coe_nnreal]
          exact ENNReal.ofReal_le_ofReal (hdens z (hcb1_R₀ hz)).1
  have hhaar_eq : νE (Metric.closedBall y (2 * (K : ℝ) * ε)) =
      (((2 * K ^ 2) ^ (Module.finrank ℝ E) : ℝ≥0) : ℝ≥0∞) *
        νE (Metric.closedBall y (ε / (K : ℝ))) := by
    rw [Measure.addHaar_closedBall νE y (by positivity : 0 ≤ 2 * (K : ℝ) * ε),
      Measure.addHaar_closedBall νE y (by positivity : 0 ≤ ε / (K : ℝ)), ← mul_assoc]
    congr 1
    have hpow : (2 * (K : ℝ) * ε) ^ Module.finrank ℝ E =
        ((2 * (K : ℝ) ^ 2) ^ Module.finrank ℝ E) * ((ε / (K : ℝ)) ^ Module.finrank ℝ E) := by
      rw [← mul_pow]; congr 1; field_simp [hK_pos.ne']
    rw [hpow, ENNReal.ofReal_mul (by positivity)]
    congr 1; norm_cast; exact ENNReal.ofReal_coe_nnreal
  have hm_ne : (m : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr hm_pos.ne'
  have hdiv : (Mhi : ℝ≥0∞) = (Mhi : ℝ≥0∞) / (m : ℝ≥0∞) * (m : ℝ≥0∞) :=
    (ENNReal.div_mul_cancel hm_ne ENNReal.coe_ne_top).symm
  calc TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε))
      ≤ (Mhi : ℝ≥0∞) * νE (Metric.closedBall y (2 * (K : ℝ) * ε)) := hvol_upper
    _ = (((Mhi / m) * (2 * K ^ 2) ^ (Module.finrank ℝ E) : ℝ≥0) : ℝ≥0∞) *
          ((m : ℝ≥0∞) * νE (Metric.closedBall y (ε / (K : ℝ)))) := by
        rw [hhaar_eq, ENNReal.coe_mul, ENNReal.coe_div hm_pos.ne']
        conv_lhs => rw [hdiv]
        ring
    _ ≤ (((Mhi / m) * (2 * K ^ 2) ^ (Module.finrank ℝ E) : ℝ≥0) : ℝ≥0∞) *
          TauCeti.riemannianVolume I M (Metric.closedBall x ε) :=
        mul_le_mul_of_nonneg_left hvol_lower bot_le

/-- **Uniform local doubling property of normalized Riemannian volume** on any compact boundaryless
manifold with locally bi-Lipschitz charts (`[PaperLib.Manifold.IsChartBiLipschitz I M]`). -/
theorem IsNormalizedRiemannianVolume.isUnifLocDoublingMeasure {I : ModelWithCorners ℝ E H}
    [I.Boundaryless] {M : Type*} [MetricSpace M] [CompactSpace M] [ChartedSpace H M]
    [IsManifold I 1 M] [MeasurableSpace M] [BorelSpace M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [Manifold.IsChartBiLipschitz I M]
    {μ : Measure M} (hμ : IsNormalizedRiemannianVolume I μ) :
    IsUnifLocDoublingMeasure μ := by
  rcases isEmpty_or_nonempty M with hEmpty | hNonempty
  · refine ⟨⟨1, Filter.Eventually.of_forall fun _ x ↦ False.elim (hEmpty.false x)⟩⟩
  obtain ⟨_, c, _, rfl⟩ := hμ
  choose R₀ r δE K m Mhi hR₀_pos hr_pos hδE_pos hr_R₀ hKr_δE hK_ge hm_pos _
    hsrc hball_img hlip hlip_inv hdens using exists_chart_biLipschitz_density_ball (I := I) (M := M)
  obtain ⟨F, _, hcover⟩ := isCompact_univ.elim_nhds_subcover (fun α ↦ Metric.ball α (r α))
    fun α _ ↦ Metric.ball_mem_nhds α (hr_pos α)
  have hF_ne : F.Nonempty := by
    obtain ⟨x₀⟩ := hNonempty
    obtain ⟨α, hαF, _⟩ := mem_iUnion₂.mp (hcover (mem_univ x₀))
    exact ⟨α, hαF⟩
  let ε₀ : ℝ := min (F.inf' hF_ne r) (F.inf' hF_ne δE)
  have hε₀_pos : 0 < ε₀ := lt_min
    ((Finset.lt_inf'_iff hF_ne).mpr fun α _ ↦ hr_pos α)
    ((Finset.lt_inf'_iff hF_ne).mpr fun α _ ↦ hδE_pos α)
  let ratio (α : M) : ℝ≥0 := (Mhi α / m α) * (2 * K α ^ 2) ^ (Module.finrank ℝ E)
  let C_max : ℝ≥0 := F.sup' hF_ne ratio + 1
  refine ⟨⟨C_max, ?_⟩⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀_pos] with ε ⟨hε_pos, hε_lt⟩ x
  obtain ⟨α, hαF, hxα⟩ := mem_iUnion₂.mp (hcover (mem_univ x))
  have hε_lt_r : ε < r α :=
    hε_lt.trans_le ((min_le_left _ _).trans (Finset.inf'_le r hαF))
  have hε_lt_δE : ε < δE α :=
    hε_lt.trans_le ((min_le_right _ _).trans (Finset.inf'_le δE hαF))
  have hratio_le : (ratio α : ℝ≥0∞) ≤ C_max := by
    exact_mod_cast (Finset.le_sup' ratio hαF).trans (le_add_of_nonneg_right zero_le_one)
  have hstep : TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε)) ≤
      (C_max : ℝ≥0∞) * TauCeti.riemannianVolume I M (Metric.closedBall x ε) :=
    (riemannianVolume_closedBall_two_mul_le (hR₀_pos α) (hr_R₀ α) (hKr_δE α) (hK_ge α) (hm_pos α)
      (hsrc α) (hball_img α) (hlip α) (hlip_inv α) (hdens α) hxα hε_pos hε_lt_r hε_lt_δE).trans
      (mul_le_mul_of_nonneg_right hratio_le bot_le)
  simp only [Measure.coe_nnreal_smul_apply]
  calc (c : ℝ≥0∞) * TauCeti.riemannianVolume I M (Metric.closedBall x (2 * ε))
      ≤ (c : ℝ≥0∞) * ((C_max : ℝ≥0∞) * TauCeti.riemannianVolume I M (Metric.closedBall x ε)) :=
        mul_le_mul_of_nonneg_left hstep bot_le
    _ = (C_max : ℝ≥0∞) * ((c : ℝ≥0∞) * TauCeti.riemannianVolume I M (Metric.closedBall x ε)) := by
        ring

/-- **Haar `volume` on `UnitAddTorus ι` is a normalized Riemannian volume measure** with respect to
`PaperLib.Manifold.unitTorusModel ι` and `PaperLib.Manifold.unitAddTorusFlatMetric ι`. -/
theorem isNormalizedRiemannianVolume_volume_unitAddTorus (ι : Type*) [Fintype ι] :
    IsNormalizedRiemannianVolume (Manifold.unitTorusModel ι)
      (volume : Measure (UnitAddTorus ι)) := by
  set ν := TauCeti.riemannianVolume (Manifold.unitTorusModel ι) (UnitAddTorus ι)
  have _hleft : Measure.IsAddLeftInvariant ν := by
    refine ⟨fun a ↦ ?_⟩
    have hmp := Homeomorph.measurePreserving_riemannianVolume
      (I := Manifold.unitTorusModel ι) (I' := Manifold.unitTorusModel ι)
      (Homeomorph.addLeft a)
      (fun x v w ↦ by
        have hmf : mfderiv (Manifold.unitTorusModel ι) (Manifold.unitTorusModel ι)
            (Homeomorph.addLeft a) x = ContinuousLinearMap.id ℝ (ι → ℝ) :=
          (Manifold.hasMFDerivAt_addLeft_unitAddTorus a x).mfderiv
        rw [hmf, Manifold.inner_unitAddTorus_tangentSpace,
          Manifold.inner_unitAddTorus_tangentSpace]
        rfl)
    exact hmp.map_eq
  have _hvol_haar : Measure.IsAddHaarMeasure (volume : Measure (UnitAddTorus ι)) := by
    rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
    infer_instance
  have _hν_haar : Measure.IsAddHaarMeasure ν := {}
  set s : ℝ≥0 := Measure.addHaarScalarFactor (volume : Measure (UnitAddTorus ι)) ν
  have hs_pos : 0 < s := Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _
  have heq : (volume : Measure (UnitAddTorus ι)) = s • ν :=
    Measure.isAddLeftInvariant_eq_smul_of_regular (volume : Measure (UnitAddTorus ι)) ν
  exact ⟨inferInstance, s, hs_pos, heq⟩

end NormalizedRiemannianVolume

end MeasureTheory

/-! ### 4. Conorm, surface Lyapunov observables, and non-uniform hyperbolicity -/

namespace Dynamics

section ManifoldLyapunov

/-- Unit-sphere minimum stretching factor (conorm) `m(L) := sInf {‖L v‖ | ‖v‖ = 1}` of a
continuous linear map `L : V →L[ℝ] W`. -/
@[expose]
noncomputable def manifoldConorm {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) : ℝ :=
  sInf ((fun v : V ↦ ‖L v‖) '' Metric.sphere (0 : V) 1)

/-- Definitional unfolding of `PaperLib.Dynamics.manifoldConorm`. -/
lemma manifoldConorm_def {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) :
    manifoldConorm L = sInf ((fun v : V ↦ ‖L v‖) '' Metric.sphere (0 : V) 1) := rfl

/-- `manifoldConorm L` is always nonnegative. -/
theorem manifoldConorm_nonneg {V W : Type*} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) :
    0 ≤ manifoldConorm L :=
  Real.sInf_nonneg fun _ ⟨v, _, hv⟩ ↦ hv ▸ norm_nonneg (L v)

/-- On any nontrivial real normed space `V`, `manifoldConorm (ContinuousLinearMap.id ℝ V) = 1`. -/
@[simp]
theorem manifoldConorm_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [Nontrivial V] :
    manifoldConorm (ContinuousLinearMap.id ℝ V) = 1 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hu_norm : ‖‖v₀‖⁻¹ • v₀‖ = 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  have himg : (fun v : V ↦ ‖ContinuousLinearMap.id ℝ V v‖) '' Metric.sphere (0 : V) 1 = {1} := by
    ext r
    simp only [mem_image, ContinuousLinearMap.id_apply, mem_sphere_zero_iff_norm,
      mem_singleton_iff]
    exact ⟨fun ⟨v, hv, hr⟩ ↦ hr.symm.trans hv, fun hr ↦ ⟨‖v₀‖⁻¹ • v₀, hu_norm, hr.symm ▸ hu_norm⟩⟩
  rw [manifoldConorm_def, himg, csInf_singleton]

/-- Unconditionally on any real normed space `V` (even trivial), `manifoldConorm id ≤ 1`. -/
theorem manifoldConorm_id_le_one {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] :
    manifoldConorm (ContinuousLinearMap.id ℝ V) ≤ 1 := by
  rcases subsingleton_or_nontrivial V with hsub | _
  · have hemp : Metric.sphere (0 : V) 1 = ∅ := by
      ext v
      simp [Subsingleton.elim v 0]
    simp [manifoldConorm_def, hemp]
  · exact le_of_eq manifoldConorm_id

/-- On any real normed space `V`, `manifoldConorm L * ‖v‖ ≤ ‖L v‖` for all `v : V`. -/
theorem manifoldConorm_mul_norm_le {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [SeminormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) (v : V) :
    manifoldConorm L * ‖v‖ ≤ ‖L v‖ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : V) 1 := by
    simp [norm_smul, inv_mul_cancel₀ hv_pos.ne']
  have hbdd : BddBelow ((fun w : V ↦ ‖L w‖) '' Metric.sphere (0 : V) 1) :=
    ⟨0, fun _ ⟨w, _, hw⟩ ↦ hw ▸ norm_nonneg (L w)⟩
  have hle : manifoldConorm L ≤ ‖L (‖v‖⁻¹ • v)‖ :=
    csInf_le hbdd ⟨‖v‖⁻¹ • v, hu, rfl⟩
  have hmul := mul_le_mul_of_nonneg_right hle hv_pos.le
  rwa [L.map_smul, norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
    inv_mul_eq_div, div_mul_cancel₀ _ hv_pos.ne'] at hmul

/-- On any nontrivial real normed space `V`, `manifoldConorm L ≤ ‖L‖`. -/
theorem manifoldConorm_le_opNorm {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Nontrivial V] [SeminormedAddCommGroup W] [NormedSpace ℝ W] (L : V →L[ℝ] W) :
    manifoldConorm L ≤ ‖L‖ := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  have hu : ‖‖v₀‖⁻¹ • v₀‖ = 1 := by
    simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀)]
  calc manifoldConorm L = manifoldConorm L * ‖‖v₀‖⁻¹ • v₀‖ := by rw [hu, mul_one]
    _ ≤ ‖L (‖v₀‖⁻¹ • v₀)‖ := manifoldConorm_mul_norm_le L _
    _ ≤ ‖L‖ * ‖‖v₀‖⁻¹ • v₀‖ := L.le_opNorm _
    _ = ‖L‖ := by rw [hu, mul_one]

section RiemannianSurfaceLyapunov

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Pointwise upper top Lyapunov exponent `χ₁(x) = limsup_{n → ∞} (1 / n) log ‖Df^n(x)‖`** on a
Riemannian manifold `(M, I)`. -/
@[expose]
noncomputable def surfaceTopLyapunovExp (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → M) (x : M) : ℝ :=
  Filter.limsup (fun n : ℕ ↦ Real.log ‖mfderiv I I (f^[n]) x‖ / (n : ℝ)) atTop

/-- **Pointwise lower bottom Lyapunov exponent `χ₂(x) = liminf_{n → ∞} (1 / n) log m(Df^n(x))`** on
a Riemannian manifold `(M, I)`. -/
@[expose]
noncomputable def surfaceBotLyapunovExp (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → M) (x : M) : ℝ :=
  Filter.liminf (fun n : ℕ ↦ Real.log (manifoldConorm (mfderiv I I (f^[n]) x)) / (n : ℝ)) atTop

/-- **Pointwise sum of positive Lyapunov exponents `χ₁⁺(x) + χ₂⁺(x)` on a 2-dimensional Riemannian
surface `(M, I)`**: defined via the singular-value exterior-power upper growth rate
`limsup_{n → ∞} (1 / n) log max(1, max(‖Df^n(x)‖, ‖Df^n(x)‖ * m(Df^n(x))))`, whose logarithm
argument is always `≥ 1` and which equals `max(0, χ₁(x), χ₁(x) + χ₂(x)) = χ₁⁺(x) + χ₂⁺(x)` at
every Oseledets regular point on a 2-dimensional surface. -/
@[expose]
noncomputable def surfacePosLyapunovSum (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → M) (x : M) : ℝ :=
  Filter.limsup (fun n : ℕ ↦
    Real.log (max 1 (max ‖mfderiv I I (f^[n]) x‖
      (‖mfderiv I I (f^[n]) x‖ * manifoldConorm (mfderiv I I (f^[n]) x)))) / (n : ℝ)) atTop

/-- Evaluation of `surfaceTopLyapunovExp` when `(1 / n) log ‖Df^n(x)‖` converges to `L`. -/
theorem surfaceTopLyapunovExp_of_tendsto {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → M} {x : M} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ Real.log ‖mfderiv I I (f^[n]) x‖ / (n : ℝ)) atTop (𝓝 L)) :
    surfaceTopLyapunovExp I f x = L :=
  h.limsup_eq

/-- Evaluation of `surfaceBotLyapunovExp` when `(1 / n) log m(Df^n(x))` converges to `L`. -/
theorem surfaceBotLyapunovExp_of_tendsto {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → M} {x : M} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦ Real.log (manifoldConorm (mfderiv I I (f^[n]) x)) / (n : ℝ))
      atTop (𝓝 L)) :
    surfaceBotLyapunovExp I f x = L :=
  h.liminf_eq

/-- Evaluation of `surfacePosLyapunovSum` when the singular-value growth sequence converges to
`L`. -/
theorem surfacePosLyapunovSum_of_tendsto {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → M} {x : M} {L : ℝ}
    (h : Tendsto (fun n : ℕ ↦
      Real.log (max 1 (max ‖mfderiv I I (f^[n]) x‖
        (‖mfderiv I I (f^[n]) x‖ * manifoldConorm (mfderiv I I (f^[n]) x)))) / (n : ℝ))
      atTop (𝓝 L)) :
    surfacePosLyapunovSum I f x = L :=
  h.limsup_eq

/-- `surfacePosLyapunovSum I f x` is nonnegative at every point `x : M`. -/
theorem surfacePosLyapunovSum_nonneg (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → M) (x : M) :
    0 ≤ surfacePosLyapunovSum I f x := by
  rw [surfacePosLyapunovSum, Filter.limsup_eq]
  refine Real.sInf_nonneg fun a ha ↦ ?_
  obtain ⟨n, hn⟩ := ha.exists
  exact (div_nonneg (Real.log_nonneg (le_max_left 1 _)) (Nat.cast_nonneg n)).trans hn

/-- For the identity map `id : M → M`, `surfacePosLyapunovSum I id x = 0` at every `x : M`. -/
@[simp]
theorem surfacePosLyapunovSum_id (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (x : M) :
    surfacePosLyapunovSum I (id : M → M) x = 0 := by
  refine surfacePosLyapunovSum_of_tendsto ?_
  have hterm : ∀ n : ℕ,
      Real.log (max 1 (max ‖mfderiv I I ((id : M → M)^[n]) x‖
        (‖mfderiv I I ((id : M → M)^[n]) x‖ *
          manifoldConorm (mfderiv I I ((id : M → M)^[n]) x)))) / (n : ℝ) = 0 := fun n ↦ by
    rw [Function.iterate_id, mfderiv_id]
    have hnorm : ‖ContinuousLinearMap.id ℝ (TangentSpace I x)‖ ≤ 1 :=
      ContinuousLinearMap.norm_id_le
    have hconorm : manifoldConorm (ContinuousLinearMap.id ℝ (TangentSpace I x)) ≤ 1 :=
      manifoldConorm_id_le_one
    have hmul : ‖ContinuousLinearMap.id ℝ (TangentSpace I x)‖ *
        manifoldConorm (ContinuousLinearMap.id ℝ (TangentSpace I x)) ≤ 1 := by
      nlinarith [manifoldConorm_nonneg (ContinuousLinearMap.id ℝ (TangentSpace I x))]
    have hmax : max 1 (max ‖ContinuousLinearMap.id ℝ (TangentSpace I x)‖
        (‖ContinuousLinearMap.id ℝ (TangentSpace I x)‖ *
          manifoldConorm (ContinuousLinearMap.id ℝ (TangentSpace I x)))) = 1 :=
      max_eq_left (max_le hnorm hmul)
    rw [hmax, Real.log_one, zero_div]
  simpa only [hterm] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))

/-- **Non-uniform hyperbolicity on a Riemannian manifold `(M, I)`**: `f` is differentiable
everywhere and `μ`-almost every point `x` admits nonzero tangent vectors
`vNeg, vPos : TangentSpace I x` with eventually nonzero forward derivatives having strictly
negative and strictly positive asymptotic Lyapunov growth rates in the Riemannian bundle norm. -/
@[expose]
def IsManifoldNonUniformlyHyperbolic [MeasurableSpace M] (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → M) (μ : Measure M) : Prop :=
  MDifferentiable I I f ∧
  ∀ᵐ x ∂μ,
    ∃ (vNeg vPos : TangentSpace I x) (cNeg cPos : ℝ),
      vNeg ≠ 0 ∧ vPos ≠ 0 ∧ cNeg < 0 ∧ 0 < cPos ∧
      (∀ᶠ n : ℕ in atTop,
        (mfderiv I I (f^[n]) x) vNeg ≠ 0 ∧ (mfderiv I I (f^[n]) x) vPos ≠ 0) ∧
      Tendsto (fun n : ℕ ↦ Real.log ‖(mfderiv I I (f^[n]) x) vNeg‖ / (n : ℝ))
        atTop (𝓝 cNeg) ∧
      Tendsto (fun n : ℕ ↦ Real.log ‖(mfderiv I I (f^[n]) x) vPos‖ / (n : ℝ))
        atTop (𝓝 cPos)

/-- Definitional unfolding of `PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic`. -/
lemma isManifoldNonUniformlyHyperbolic_def [MeasurableSpace M] (I : ModelWithCorners ℝ E H)
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] (f : M → M) (μ : Measure M) :
    IsManifoldNonUniformlyHyperbolic I f μ =
      (MDifferentiable I I f ∧
      ∀ᵐ x ∂μ,
        ∃ (vNeg vPos : TangentSpace I x) (cNeg cPos : ℝ),
          vNeg ≠ 0 ∧ vPos ≠ 0 ∧ cNeg < 0 ∧ 0 < cPos ∧
          (∀ᶠ n : ℕ in atTop,
            (mfderiv I I (f^[n]) x) vNeg ≠ 0 ∧ (mfderiv I I (f^[n]) x) vPos ≠ 0) ∧
          Tendsto (fun n : ℕ ↦ Real.log ‖(mfderiv I I (f^[n]) x) vNeg‖ / (n : ℝ))
            atTop (𝓝 cNeg) ∧
          Tendsto (fun n : ℕ ↦ Real.log ‖(mfderiv I I (f^[n]) x) vPos‖ / (n : ℝ))
            atTop (𝓝 cPos)) := rfl

@[grind =]
lemma isManifoldNonUniformlyHyperbolic_iff [MeasurableSpace M] {I : ModelWithCorners ℝ E H}
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)] {f : M → M} {μ : Measure M} :
    IsManifoldNonUniformlyHyperbolic I f μ ↔
      MDifferentiable I I f ∧
      ∀ᵐ x ∂μ,
        ∃ (vNeg vPos : TangentSpace I x) (cNeg cPos : ℝ),
          vNeg ≠ 0 ∧ vPos ≠ 0 ∧ cNeg < 0 ∧ 0 < cPos ∧
          (∀ᶠ n : ℕ in atTop,
            (mfderiv I I (f^[n]) x) vNeg ≠ 0 ∧ (mfderiv I I (f^[n]) x) vPos ≠ 0) ∧
          Tendsto (fun n : ℕ ↦ Real.log ‖(mfderiv I I (f^[n]) x) vNeg‖ / (n : ℝ))
            atTop (𝓝 cNeg) ∧
          Tendsto (fun n : ℕ ↦ Real.log ‖(mfderiv I I (f^[n]) x) vPos‖ / (n : ℝ))
            atTop (𝓝 cPos) := Iff.rfl

end RiemannianSurfaceLyapunov

end ManifoldLyapunov

end Dynamics

/-! ### 5. Base case and hypothesis-sharpness counterexample (under standard Lean axioms) on
  `UnitAddTorus (Fin 2)` -/

namespace MeasureTheory

/-- **Base case (under standard Lean axioms) of Pesin's entropy formula on `UnitAddTorus (Fin 2)`**:
the identity diffeomorphism `id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)` satisfies Pesin's
entropy formula against
`PaperLib.Dynamics.surfacePosLyapunovSum (PaperLib.Manifold.unitTorusModel (Fin 2)) id`. -/
theorem hasPesinEntropyFormula_id_unitAddTorus :
    kolmogorovSinaiEntropy (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2))
      (volume : Measure (UnitAddTorus (Fin 2))) =
      ENNReal.ofReal
        (∫ x,
          max (Dynamics.surfacePosLyapunovSum (Manifold.unitTorusModel (Fin 2))
            (id : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) x) 0
          ∂(volume : Measure (UnitAddTorus (Fin 2)))) := by
  rw [kolmogorovSinaiEntropy_id]
  simp

/-- **Hypothesis-sharpness counterexample on `UnitAddTorus (Fin 2)`**: there exists a smooth
conservative translation `f = (v + ·)` on the compact 2-torus `(UnitAddTorus (Fin 2), volume)`
satisfying every smoothness, local-diffeomorphism, normalized-Riemannian-volume, and all-iterates
ergodicity hypothesis of Ledrappier's surface Bernoulli theorem, yet failing
`PaperLib.Dynamics.IsManifoldNonUniformlyHyperbolic` and failing `IsBernoulli f volume`. -/
theorem exists_totallyErgodic_not_isBernoulli_addLeft_unitAddTorus :
    ∃ v : UnitAddTorus (Fin 2),
      ContMDiff (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2)) 2 (v + ·) ∧
      (∀ x : UnitAddTorus (Fin 2),
        Function.Bijective
          (mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
            (v + ·) x)) ∧
      MeasurePreserving (v + ·) (volume : Measure (UnitAddTorus (Fin 2)))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      IsNormalizedRiemannianVolume (Manifold.unitTorusModel (Fin 2))
        (volume : Measure (UnitAddTorus (Fin 2))) ∧
      (∀ n : ℕ, 1 ≤ n → Ergodic ((v + ·)^[n]) (volume : Measure (UnitAddTorus (Fin 2)))) ∧
      ¬ Dynamics.IsManifoldNonUniformlyHyperbolic (Manifold.unitTorusModel (Fin 2)) (v + ·)
          (volume : Measure (UnitAddTorus (Fin 2))) ∧
      ¬ IsBernoulli (v + ·) (volume : Measure (UnitAddTorus (Fin 2))) := by
  let lam : Measure UnitAddCircle := AddCircle.haarAddCircle
  have hhaar1 : (volume : Measure UnitAddCircle) = lam := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))]; simp [lam]
  let α₀ : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  have _ : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have hbad_cnt : {a : UnitAddCircle |
      ¬ IsTotallyErgodic (Prod.map (α₀ + ·) (a + ·)) (lam.prod lam)}.Countable :=
    isTotallyErgodic_add_left_sqrt_two_unitAddCircle.countable_not_isTotallyErgodic_prod_addLeft
  have hunc : ¬ (univ : Set UnitAddCircle).Countable := by
    intro hcnt
    have hIco : (Ico (0 : ℝ) 1).Countable := by
      have heq : Ico (0 : ℝ) 1 =
          (fun θ : UnitAddCircle ↦ (AddCircle.equivIco 1 0 θ : ℝ)) '' univ := by
        ext x
        exact ⟨fun hx ↦ ⟨x, trivial, AddCircle.equivIco_coe_of_mem (by simpa using hx)⟩,
          fun ⟨θ, _, hθ⟩ ↦ hθ ▸ by simpa using (AddCircle.equivIco 1 0 θ).property⟩
      rw [heq]
      exact hcnt.image _
    have hzero : volume (Ico (0 : ℝ) 1) = 0 := hIco.measure_zero volume
    rw [Real.volume_Ico] at hzero
    norm_num at hzero
  have hex_a : ∃ a : UnitAddCircle,
      IsTotallyErgodic (Prod.map (α₀ + ·) (a + ·)) (lam.prod lam) := by
    by_contra hall
    push Not at hall
    exact hunc (hbad_cnt.mono fun a _ ↦ hall a)
  obtain ⟨a, htot_prod⟩ := hex_a
  let v : UnitAddTorus (Fin 2) := ![α₀, a]
  have hvol2 : (volume : Measure (UnitAddTorus (Fin 2))) = Measure.pi fun _ : Fin 2 ↦ lam :=
    TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle
  have hmp_v : MeasurePreserving (v + ·) (volume : Measure (UnitAddTorus (Fin 2)))
      (volume : Measure (UnitAddTorus (Fin 2))) := by
    have _ : Measure.IsAddLeftInvariant (volume : Measure (UnitAddTorus (Fin 2))) := by
      rw [hvol2]; infer_instance
    exact measurePreserving_add_left volume v
  have hmp_equiv : MeasurePreserving (MeasurableEquiv.finTwoArrow.symm)
      (lam.prod lam) (volume : Measure (UnitAddTorus (Fin 2))) := by
    rw [hvol2]
    exact (measurePreserving_finTwoArrow lam).symm _
  have hsemi_equiv : ∀ n : ℕ,
      (MeasurableEquiv.finTwoArrow.symm :
        UnitAddCircle × UnitAddCircle → UnitAddTorus (Fin 2)) ∘
          (Prod.map (α₀ + ·) (a + ·))^[n] =
      ((v + ·)^[n]) ∘ MeasurableEquiv.finTwoArrow.symm := fun n ↦ by
    induction n with
    | zero => rfl
    | succ k ih =>
      funext p
      simp only [Function.comp_apply, Function.iterate_succ_apply']
      have hk := congrFun ih p
      simp only [Function.comp_apply] at hk
      rw [← hk]
      ext i
      fin_cases i <;> rfl
  have herg_iter : ∀ n : ℕ, 1 ≤ n →
      Ergodic ((v + ·)^[n]) (volume : Measure (UnitAddTorus (Fin 2))) := fun n hn ↦
    hmp_equiv.ergodic_of_ae_semiconj (isTotallyErgodic_iff.mp htot_prod n hn) (hmp_v.iterate n)
      (EventuallyEq.of_eq (hsemi_equiv n))
  have hnot_nuh : ¬ Dynamics.IsManifoldNonUniformlyHyperbolic
      (Manifold.unitTorusModel (Fin 2)) (v + ·)
      (volume : Measure (UnitAddTorus (Fin 2))) := by
    rintro ⟨_, hae⟩
    obtain ⟨x, _, vPos, _, cPos, _, hvPos, _, hcPos, _, _, htend⟩ := hae.exists
    have hiter_add : ∀ n : ℕ, ((v + ·)^[n] : UnitAddTorus (Fin 2) → UnitAddTorus (Fin 2)) =
        ((n • v) + ·) := fun n ↦ by
      induction n with
      | zero => funext y; simp
      | succ k ih =>
        funext y
        rw [Function.iterate_succ_apply', ih]
        dsimp only
        rw [← add_assoc, ← succ_nsmul']
    have hnorm_eq : ∀ n : ℕ,
        ‖(mfderiv (Manifold.unitTorusModel (Fin 2)) (Manifold.unitTorusModel (Fin 2))
          ((v + ·)^[n]) x) vPos‖ = ‖vPos‖ := fun n ↦ by
      rw [hiter_add n, Manifold.mfderiv_addLeft_unitAddTorus]
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [Manifold.norm_unitAddTorus_tangentSpace_sq, Manifold.norm_unitAddTorus_tangentSpace_sq]
      rfl
    simp only [hnorm_eq] at htend
    have hzero : Tendsto (fun n : ℕ ↦ Real.log ‖vPos‖ / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    linarith [tendsto_nhds_unique htend hzero]
  have hnot_bern : ¬ IsBernoulli (v + ·) (volume : Measure (UnitAddTorus (Fin 2))) := by
    intro hB
    have hmp_eval : MeasurePreserving (Function.eval (0 : Fin 2))
        (volume : Measure (UnitAddTorus (Fin 2))) (volume : Measure UnitAddCircle) := by
      rw [hvol2, hhaar1]
      exact measurePreserving_eval (μ := fun _ : Fin 2 ↦ lam) 0
    have hmp_α : MeasurePreserving (α₀ + ·) (volume : Measure UnitAddCircle)
        (volume : Measure UnitAddCircle) :=
      measurePreserving_add_left volume α₀
    have hsm : IsStronglyMixing (α₀ + ·) (volume : Measure UnitAddCircle) :=
      hmp_eval.isStronglyMixing_of_ae_semiconj hB.isStronglyMixing hmp_α
        (EventuallyEq.of_eq (funext fun _ ↦ rfl))
    exact AddCircle.not_isWeaklyMixing_add_left_volume α₀ hsm.isWeaklyMixing
  refine ⟨v, contMDiff_pi_iff.2 fun i ↦ contMDiff_const.add contMDiff_apply, fun x ↦ ?_, hmp_v,
    isNormalizedRiemannianVolume_volume_unitAddTorus (Fin 2), herg_iter, hnot_nuh, hnot_bern⟩
  rw [Manifold.mfderiv_addLeft_unitAddTorus]
  exact Function.bijective_id

/-- No left circle rotation `(α + ·)` on `(AddCircle p, AddCircle.haarAddCircle)` is Bernoulli. -/
theorem not_isBernoulli_add_left_haarAddCircle {p : ℝ} [Fact (0 < p)] (α : AddCircle p) :
    ¬ IsBernoulli (α + ·) (AddCircle.haarAddCircle : Measure (AddCircle p)) := fun hB ↦
  AddCircle.not_isWeaklyMixing_add_left α hB.isWeaklyMixing

/-- No left circle rotation `(α + ·)` on `(UnitAddCircle, volume)` is Bernoulli. -/
theorem not_isBernoulli_add_left_volume_unitAddCircle (α : UnitAddCircle) :
    ¬ IsBernoulli (α + ·) (volume : Measure UnitAddCircle) := fun hB ↦
  AddCircle.not_isWeaklyMixing_add_left_volume α hB.isWeaklyMixing

/-- The irrational `√2` circle rotation on `(UnitAddCircle, volume)` is totally ergodic yet
neither weakly mixing nor Bernoulli. -/
theorem isTotallyErgodic_and_not_isBernoulli_add_left_sqrt_two_unitAddCircle :
    IsTotallyErgodic ((((Real.sqrt 2 : ℝ) : UnitAddCircle)) + ·)
        (volume : Measure UnitAddCircle) ∧
      ¬ IsWeaklyMixing ((((Real.sqrt 2 : ℝ) : UnitAddCircle)) + ·)
          (volume : Measure UnitAddCircle) ∧
      ¬ IsBernoulli ((((Real.sqrt 2 : ℝ) : UnitAddCircle)) + ·)
          (volume : Measure UnitAddCircle) := by
  have hhaar :
      (volume : Measure UnitAddCircle) = (AddCircle.haarAddCircle : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))]; simp
  refine ⟨by rw [hhaar]; exact isTotallyErgodic_add_left_sqrt_two_unitAddCircle,
    AddCircle.not_isWeaklyMixing_add_left_volume _,
    not_isBernoulli_add_left_volume_unitAddCircle _⟩

end MeasureTheory

end PaperLib
