module

public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree
public import PaperLib.Probability.StochasticGeometry.RandomGeometricGraph

import PaperLib.Probability.Concentration.MultiplicativeChernoff
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Constructions.Pi

/-!
# Unit-Square Disk Areas, Translation Invariance, and Near-Diagonal Concentration

Planar random geometric graphs on `[-1/2, 1/2]^2 ⊂ EuclideanSpace ℝ (Fin 2)`
(`uniformSquareMeasure 1`), bridged by translation isometry to `[0, 1]^2`.

## Main declarations

- **Carriers & isometry**: `centeredUnitSquare`, `standardUnitSquare`, `standardUnitSquareMeasure`,
  `unitSquareShiftEquiv`, `measurePreserving_unitSquareShiftEquiv`,
  `map_geometricGraph_standardUnitSquareMeasure_eq`, `unitSquareSample`, `unitSquareDiskArea`,
  `unitSquareLinkProb`.
- **Disk-area bounds & homothety**: `unitSquareDiskArea_le_pi_mul_sq`,
  `quarter_pi_mul_min_sq_le_unitSquareDiskArea`, `div_six_unitSquareLinkProb_le_unitSquareDiskArea`,
  `unitSquareDiskArea_le_six_mul_unitSquareLinkProb`, `unitSquareDiskArea_eq_pi_mul_sq_of_interior`,
  `unitSquareDiskArea_le_of_edge_strip`, `unitSquareDiskArea_le_of_corner`,
  `unitSquareDiskArea_le_five_div_sixteen_pi_mul_sq_of_corner`,
  `interior_sq_mul_pi_mul_sq_le_unitSquareLinkProb`,
  `unitSquareLinkProb_le_one_sub_div_six_mul_pi_mul_sq`, `unitSquareDiskArea_second_moment_ge`,
  `one_add_mul_sq_unitSquareLinkProb_le_integral_sq`, `sq_unitSquareLinkProb_lt_integral_sq`,
  `unitSquareDiskArea_ge_sq_div_sqrt_two`, `tendsto_unitSquareLinkProb_one_of_near_diagonal`,
  `unitSquareLinkProb_half_mem_Ioo`.
- **Boundary laws & moments**: `measurable_geometricGraph`, `measurable_comp_geometricGraph`,
  `integrable_comp_geometricGraph`, `ae_injective_unitSquareSample`,
  `ae_geometricGraph_eq_bot_of_nonpos`, `ae_geometricGraph_eq_top_of_sqrt_two_le`,
  `unitSquareSample_real_adj`, `integral_comp_degree_unitSquareSample`,
  `integral_descFactorial_degree_unitSquareSample`, `integral_degree_unitSquareSample`,
  `integral_card_edgeFinset_unitSquareSample`, `integral_averageDegree_unitSquareSample`,
  `integral_sum_degree_sq_unitSquareSample`, `integral_sum_degree_cube_unitSquareSample`.
- **Extremal-degree concentration**: `measureReal_minDegree_le_one_sub_mul_unitSquareSample`,
  `measureReal_maxDegree_ge_one_add_mul_unitSquareSample`,
  `tendsto_pow_mul_measureReal_minDegree_lt_div_twelve`,
  `tendsto_pow_mul_measureReal_minDegree_eq_zero`, `tendsto_measureReal_one_le_minDegree`,
  `tendsto_pow_mul_measureReal_minDegree_lt_of_near_diagonal`,
  `tendsto_integral_maxDegree_div_averageDegree_of_near_diagonal`,
  `tendsto_integral_minDegree_div_averageDegree_of_near_diagonal`,
  `tendsto_integral_max_add_min_div_two_averageDegree_of_near_diagonal`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter
open Metric (closedBall)
open SimpleGraph (geometricGraph)
open scoped ENNReal NNReal unitInterval ProbabilityTheory Topology Finset Pointwise

namespace ProbabilityTheory

/-! ### 1. Unit-square carriers, translation isometry, and link probability -/

section UnitSquareCarriers

/-- The centered unit square $[-1/2, 1/2]^2 \subset \mathbb{R}^2$. -/
def centeredUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}

theorem centeredUnitSquare_def : centeredUnitSquare =
    {p : EuclideanSpace ℝ (Fin 2) |
      p 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} := rfl

@[simp, grind =] theorem mem_centeredUnitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ centeredUnitSquare ↔
      p 0 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) ∧ p 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2) := Iff.rfl

/-- The standard unit square $[0, 1]^2 \subset \mathbb{R}^2$. -/
def standardUnitSquare : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1}

theorem standardUnitSquare_def : standardUnitSquare =
    {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1} := rfl

@[simp, grind =] theorem mem_standardUnitSquare_iff (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ standardUnitSquare ↔ p 0 ∈ Icc (0 : ℝ) 1 ∧ p 1 ∈ Icc (0 : ℝ) 1 := Iff.rfl

/-- Lebesgue measure restricted to the standard unit square $[0, 1]^2$. -/
noncomputable def standardUnitSquareMeasure : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict standardUnitSquare

theorem standardUnitSquareMeasure_def : standardUnitSquareMeasure =
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict standardUnitSquare := rfl

/-- `uniformSquareMeasure 1` is a Borel probability measure. -/
instance instIsProbabilityMeasureUniformSquareMeasureOne :
    IsProbabilityMeasure (uniformSquareMeasure 1) :=
  isProbabilityMeasure_uniformSquareMeasure one_pos

private lemma measurableSet_box (a₀ b₀ a₁ b₁ : ℝ) :
    MeasurableSet {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} :=
  (measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 2)).continuous.measurable).inter
    (measurableSet_Icc.preimage (EuclideanSpace.proj (1 : Fin 2)).continuous.measurable)

private lemma volume_box (a₀ b₀ a₁ b₁ : ℝ) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {p | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} =
      ENNReal.ofReal (b₀ - a₀) * ENNReal.ofReal (b₁ - a₁) := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then Icc a₀ b₀ else Icc a₁ b₁
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} := by
    ext p; simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect :=
    MeasurableSet.univ_pi fun i ↦ by split_ifs <;> exact measurableSet_Icc
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi]; simp [Fin.prod_univ_two, Real.volume_Icc]

theorem measurableSet_centeredUnitSquare : MeasurableSet centeredUnitSquare :=
  measurableSet_box _ _ _ _

theorem measurableSet_standardUnitSquare : MeasurableSet standardUnitSquare :=
  measurableSet_box _ _ _ _

@[simp] theorem volume_centeredUnitSquare :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) centeredUnitSquare = 1 := by
  rw [centeredUnitSquare_def, volume_box]; norm_num

/-- `uniformSquareMeasure 1` equals `volume.restrict centeredUnitSquare`. -/
theorem uniformSquareMeasure_one_eq_restrict : uniformSquareMeasure 1 =
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).restrict centeredUnitSquare := by
  rw [uniformSquareMeasure_def]; norm_num; rfl

@[simp] theorem uniformSquareMeasure_one_real_centeredUnitSquare :
    (uniformSquareMeasure 1).real centeredUnitSquare = 1 := by
  rw [measureReal_def, uniformSquareMeasure_one_eq_restrict,
    Measure.restrict_apply measurableSet_centeredUnitSquare, inter_self,
    volume_centeredUnitSquare, ENNReal.toReal_one]

private lemma uniformSquareMeasure_one_real_box {a₀ b₀ a₁ b₁ : ℝ}
    (h0l : -(1 / 2 : ℝ) ≤ a₀) (h0u : b₀ ≤ 1 / 2) (h1l : -(1 / 2 : ℝ) ≤ a₁) (h1u : b₁ ≤ 1 / 2)
    (h0 : a₀ ≤ b₀) (h1 : a₁ ≤ b₁) : (uniformSquareMeasure 1).real
      {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} =
      (b₀ - a₀) * (b₁ - a₁) := by
  have hsub : {p : EuclideanSpace ℝ (Fin 2) | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} ⊆
      centeredUnitSquare := fun p hp ↦
    ⟨⟨h0l.trans hp.1.1, hp.1.2.trans h0u⟩, ⟨h1l.trans hp.2.1, hp.2.2.trans h1u⟩⟩
  rw [measureReal_def, uniformSquareMeasure_one_eq_restrict,
    Measure.restrict_apply (measurableSet_box _ _ _ _), inter_eq_left.mpr hsub, volume_box,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr h0),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1)]

/-- Any two points in `centeredUnitSquare` are at Euclidean distance at most $\sqrt{2}$. -/
theorem dist_le_sqrt_two_of_mem_centeredUnitSquare {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) (hy : y ∈ centeredUnitSquare) : dist x y ≤ Real.sqrt 2 := by
  rw [EuclideanSpace.dist_eq]; have ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hx; have ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hy
  exact Real.sqrt_le_sqrt (by simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]; nlinarith)

/-- Translation isometry sending `[-1/2, 1/2]^2` to `[0, 1]^2` by adding `(1/2, 1/2)`. -/
noncomputable def unitSquareShiftEquiv :
    EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) where
  toFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ p i + (1 / 2 : ℝ)
  invFun p := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ p i - (1 / 2 : ℝ)
  left_inv p := by ext i; simp
  right_inv p := by ext i; simp
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ by simp [Real.dist_eq]

@[simp, grind =] theorem unitSquareShiftEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    unitSquareShiftEquiv p i = p i + 1 / 2 := rfl

@[simp, grind =] theorem unitSquareShiftEquiv_symm_apply (p : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : unitSquareShiftEquiv.symm p i = p i - 1 / 2 := rfl

@[simp] theorem unitSquareShiftEquiv_preimage_standardUnitSquare :
    unitSquareShiftEquiv ⁻¹' standardUnitSquare = centeredUnitSquare := by
  ext p; simp only [mem_preimage, mem_standardUnitSquare_iff, mem_centeredUnitSquare_iff,
    unitSquareShiftEquiv_apply, mem_Icc]
  constructor <;> rintro ⟨⟨_, _⟩, ⟨_, _⟩⟩ <;>
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Translation by `(1/2, 1/2)` preserves measure from `uniformSquareMeasure 1` to
`standardUnitSquareMeasure`. -/
theorem measurePreserving_unitSquareShiftEquiv :
    MeasurePreserving unitSquareShiftEquiv (uniformSquareMeasure 1) standardUnitSquareMeasure := by
  let v : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun _ ↦ (1 / 2 : ℝ)
  have hvol : MeasurePreserving unitSquareShiftEquiv
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) volume := by
    rw [show (unitSquareShiftEquiv : EuclideanSpace ℝ (Fin 2) → _) = (· + v) by
      funext p; ext i; simp [v]]
    exact measurePreserving_add_right volume v
  refine ⟨unitSquareShiftEquiv.continuous.measurable, ?_⟩
  rw [uniformSquareMeasure_one_eq_restrict, standardUnitSquareMeasure_def]
  ext s hs; rw [Measure.map_apply unitSquareShiftEquiv.continuous.measurable hs,
    Measure.restrict_apply (unitSquareShiftEquiv.continuous.measurable hs),
    Measure.restrict_apply hs, ← unitSquareShiftEquiv_preimage_standardUnitSquare, ← preimage_inter]
  exact hvol.measure_preimage (hs.inter measurableSet_standardUnitSquare).nullMeasurableSet

/-- `standardUnitSquareMeasure` is a Borel probability measure. -/
instance instIsProbabilityMeasureStandardUnitSquareMeasure :
    IsProbabilityMeasure standardUnitSquareMeasure :=
  ⟨by rw [← measurePreserving_unitSquareShiftEquiv.map_eq,
      Measure.map_apply unitSquareShiftEquiv.continuous.measurable MeasurableSet.univ,
      preimage_univ, measure_univ]⟩

/-- `SimpleGraph.geometricGraph · ℓ` is measurable for any measurable space on `SimpleGraph V`. -/
theorem measurable_geometricGraph {V X : Type*} [Finite V] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    [MeasurableSpace (SimpleGraph V)] (ℓ : ℝ) :
    Measurable fun ω : V → X ↦ geometricGraph ω ℓ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  have hfiber (G : SimpleGraph V) : MeasurableSet {ω : V → X | geometricGraph ω ℓ = G} := by
    rw [show {ω : V → X | geometricGraph ω ℓ = G} = ⋂ u : V, ⋂ v : V,
      if G.Adj u v then {ω : V → X | u ≠ v ∧ dist (ω u) (ω v) ≤ ℓ}
      else {ω : V → X | ¬ (u ≠ v ∧ dist (ω u) (ω v) ≤ ℓ)} by
        ext ω; simp only [mem_ofPred_eq, mem_iInter, SimpleGraph.ext_iff, funext_iff, eq_iff_iff]
        refine forall₂_congr fun u v ↦ ?_
        by_cases ha : G.Adj u v <;> simp [ha, SimpleGraph.geometricGraph_adj]]
    refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun v ↦ ?_
    have hp : MeasurableSet {ω : V → X | u ≠ v ∧ dist (ω u) (ω v) ≤ ℓ} := by
      by_cases huv : u ≠ v
      · simpa [huv] using measurableSet_le (f := fun ω : V → X ↦ dist (ω u) (ω v))
          (by fun_prop) measurable_const
      · simp [huv]
    split_ifs <;> [exact hp; exact hp.compl]
  intro s _
  rw [show (fun ω : V → X ↦ geometricGraph ω ℓ) ⁻¹' s =
    ⋃ G ∈ (Finset.univ.filter (· ∈ s)), {ω : V → X | geometricGraph ω ℓ = G} by ext ω; simp]
  exact Finset.measurableSet_biUnion _ fun G _ ↦ hfiber G

/-- **Translation equivalence of geometric-graph laws**: the law of `geometricGraph · ℓ` under
`uniformSampleMeasure V (uniformSquareMeasure 1)` equals its law under
`uniformSampleMeasure V standardUnitSquareMeasure`. -/
theorem map_geometricGraph_standardUnitSquareMeasure_eq (V : Type*) [Fintype V]
    [MeasurableSpace (SimpleGraph V)] (ℓ : ℝ) :
    Measure.map (fun ω : V → EuclideanSpace ℝ (Fin 2) ↦ geometricGraph ω ℓ)
      (uniformSampleMeasure V (uniformSquareMeasure 1)) =
    Measure.map (fun ω : V → EuclideanSpace ℝ (Fin 2) ↦ geometricGraph ω ℓ)
      (uniformSampleMeasure V standardUnitSquareMeasure) := by
  have hmeas : Measurable (fun ω : V → EuclideanSpace ℝ (Fin 2) ↦
      fun v ↦ unitSquareShiftEquiv (ω v)) :=
    measurable_pi_iff.mpr fun v ↦
      unitSquareShiftEquiv.continuous.measurable.comp (measurable_pi_apply v)
  have hpi : (uniformSampleMeasure V (uniformSquareMeasure 1)).map
      (fun ω v ↦ unitSquareShiftEquiv (ω v)) =
      uniformSampleMeasure V standardUnitSquareMeasure := by
    rw [uniformSampleMeasure_def, uniformSampleMeasure_def,
      Measure.pi_map_pi fun _ ↦ unitSquareShiftEquiv.continuous.measurable.aemeasurable]
    simp_rw [measurePreserving_unitSquareShiftEquiv.map_eq]
  rw [← hpi, Measure.map_map (measurable_geometricGraph ℓ) hmeas]; congr 1; funext ω
  exact (SimpleGraph.geometricGraph_comp_isometry unitSquareShiftEquiv.isometry ω ℓ).symm

/-- The i.i.d. uniform sampling measure on `V → EuclideanSpace ℝ (Fin 2)` over `[-1/2, 1/2]^2`. -/
noncomputable def unitSquareSample (V : Type*) [Fintype V] :
    Measure (V → EuclideanSpace ℝ (Fin 2)) :=
  uniformSampleMeasure V (uniformSquareMeasure 1)

theorem unitSquareSample_def (V : Type*) [Fintype V] :
    unitSquareSample V = uniformSampleMeasure V (uniformSquareMeasure 1) := rfl

instance instIsProbabilityMeasureUnitSquareSample (V : Type*) [Fintype V] :
    IsProbabilityMeasure (unitSquareSample V) := by rw [unitSquareSample_def]; infer_instance

theorem ae_mem_centeredUnitSquare_unitSquareSample (V : Type*) [Fintype V] :
    ∀ᵐ ω ∂unitSquareSample V, ∀ v : V, ω v ∈ centeredUnitSquare :=
  ae_all_iff.mpr fun v ↦ (measurePreserving_eval_uniformSampleMeasure (uniformSquareMeasure 1)
    v).quasiMeasurePreserving.ae (uniformSquareMeasure_ae_mem_square 1)

/-- The disk area $a(x, \ell) = \mu_1(\overline{B}(x, \ell))$ inside `[-1/2, 1/2]^2`. -/
noncomputable def unitSquareDiskArea (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) : ℝ :=
  (closedBallProb (uniformSquareMeasure 1) ℓ x : ℝ)

theorem unitSquareDiskArea_def (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    unitSquareDiskArea x ℓ = (closedBallProb (uniformSquareMeasure 1) ℓ x : ℝ) := rfl

@[simp, grind =] theorem unitSquareDiskArea_eq_measureReal (x : EuclideanSpace ℝ (Fin 2))
    (ℓ : ℝ) : unitSquareDiskArea x ℓ = (uniformSquareMeasure 1).real (closedBall x ℓ) := by
  rw [unitSquareDiskArea_def, coe_closedBallProb]

/-- Evaluation of `unitSquareDiskArea x ℓ` as Lebesgue volume of the intersected ball. -/
theorem unitSquareDiskArea_eq_volume_real (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    unitSquareDiskArea x ℓ = (volume : Measure (EuclideanSpace ℝ (Fin 2))).real
      (closedBall x ℓ ∩ centeredUnitSquare) := by
  rw [unitSquareDiskArea_eq_measureReal, measureReal_def, uniformSquareMeasure_one_eq_restrict,
    Measure.restrict_apply Metric.isClosed_closedBall.measurableSet, measureReal_def]

theorem measurable_unitSquareDiskArea (ℓ : ℝ) :
    Measurable fun x : EuclideanSpace ℝ (Fin 2) ↦ unitSquareDiskArea x ℓ :=
  measurable_coe_closedBallProb (uniformSquareMeasure 1) ℓ

theorem unitSquareDiskArea_nonneg (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    0 ≤ unitSquareDiskArea x ℓ := by
  rw [unitSquareDiskArea_eq_measureReal]; exact measureReal_nonneg

theorem unitSquareDiskArea_le_one (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    unitSquareDiskArea x ℓ ≤ 1 := by
  rw [unitSquareDiskArea_eq_measureReal]; exact measureReal_le_one

private lemma integrable_pow_unitSquareDiskArea (ℓ : ℝ) (r : ℕ) :
    Integrable (fun x ↦ unitSquareDiskArea x ℓ ^ r) (uniformSquareMeasure 1) :=
  Integrable.of_bound ((measurable_unitSquareDiskArea ℓ).pow_const r).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_of_nonneg (pow_nonneg (unitSquareDiskArea_nonneg x ℓ) r)]
      exact pow_le_one₀ (unitSquareDiskArea_nonneg x ℓ) (unitSquareDiskArea_le_one x ℓ))

theorem integrable_unitSquareDiskArea (ℓ : ℝ) :
    Integrable (fun x ↦ unitSquareDiskArea x ℓ) (uniformSquareMeasure 1) := by
  simpa using integrable_pow_unitSquareDiskArea ℓ 1

theorem unitSquareDiskArea_mono (x : EuclideanSpace ℝ (Fin 2)) {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    unitSquareDiskArea x ℓ₁ ≤ unitSquareDiskArea x ℓ₂ := by
  simp_rw [unitSquareDiskArea_eq_measureReal]
  exact measureReal_mono (Metric.closedBall_subset_closedBall hℓ)

theorem unitSquareDiskArea_eq_zero_of_nonpos (x : EuclideanSpace ℝ (Fin 2)) {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    unitSquareDiskArea x ℓ = 0 := by
  have hz : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (closedBall x ℓ) = 0 := by
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.ofReal_eq_zero.mpr hℓ]; simp
  rw [unitSquareDiskArea_eq_volume_real, measureReal_def,
    measure_mono_null inter_subset_left hz, ENNReal.toReal_zero]

theorem unitSquareDiskArea_eq_one_of_sqrt_two_le {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) {ℓ : ℝ} (hℓ : Real.sqrt 2 ≤ ℓ) :
    unitSquareDiskArea x ℓ = 1 := by
  refine le_antisymm (unitSquareDiskArea_le_one x ℓ) ?_
  rw [unitSquareDiskArea_eq_measureReal]
  exact uniformSquareMeasure_one_real_centeredUnitSquare.symm.trans_le
    (measureReal_mono fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_comm]
      exact (dist_le_sqrt_two_of_mem_centeredUnitSquare hx hy).trans hℓ)

/-- Coordinate reflections and swaps preserve `unitSquareDiskArea`. -/
theorem unitSquareDiskArea_coordSignSwap (τ : Equiv.Perm (Fin 2)) (s : Fin 2 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    unitSquareDiskArea ((WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ s i * x (τ i)) ℓ =
      unitSquareDiskArea x ℓ := by
  have habs (i : Fin 2) : |s i| = 1 := by rcases hs i with h | h <;> simp [h]
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ s i * p (τ i)
  have hiso : Isometry f := Isometry.of_dist_eq fun p q ↦ by
    rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]; congr 1
    exact Fintype.sum_equiv τ _ _ fun i ↦ by
      simp only [f, Real.dist_eq, WithLp.equiv_symm_apply, ← mul_sub, abs_mul, habs, one_mul]
  rw [unitSquareDiskArea_eq_measureReal, unitSquareDiskArea_eq_measureReal, measureReal_def,
    measureReal_def]
  change (uniformSquareMeasure 1 (closedBall (f x) ℓ)).toReal = _
  rw [← show f ⁻¹' closedBall (f x) ℓ = closedBall x ℓ by ext y; simp [hiso.dist_eq],
    (measurePreserving_coordSignSwap_uniformSquareMeasure 1 τ s hs).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet]

/-- The **unit-square link probability** $p_{\mathrm{RG}}(\ell) = \int a(x, \ell)\,\mu_1(dx)$. -/
noncomputable def unitSquareLinkProb (ℓ : ℝ) : ℝ :=
  ∫ x, unitSquareDiskArea x ℓ ∂(uniformSquareMeasure 1)

theorem unitSquareLinkProb_def (ℓ : ℝ) :
    unitSquareLinkProb ℓ = ∫ x, unitSquareDiskArea x ℓ ∂(uniformSquareMeasure 1) := rfl

theorem unitSquareLinkProb_nonneg (ℓ : ℝ) : 0 ≤ unitSquareLinkProb ℓ :=
  integral_nonneg fun x ↦ unitSquareDiskArea_nonneg x ℓ

theorem unitSquareLinkProb_le_one (ℓ : ℝ) : unitSquareLinkProb ℓ ≤ 1 :=
  (integral_mono (integrable_unitSquareDiskArea ℓ) (integrable_const 1)
    fun x ↦ unitSquareDiskArea_le_one x ℓ).trans_eq (by simp)

theorem unitSquareLinkProb_mono {ℓ₁ ℓ₂ : ℝ} (hℓ : ℓ₁ ≤ ℓ₂) :
    unitSquareLinkProb ℓ₁ ≤ unitSquareLinkProb ℓ₂ :=
  integral_mono (integrable_unitSquareDiskArea ℓ₁) (integrable_unitSquareDiskArea ℓ₂)
    fun x ↦ unitSquareDiskArea_mono x hℓ

theorem unitSquareLinkProb_eq_zero_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) : unitSquareLinkProb ℓ = 0 := by
  rw [unitSquareLinkProb_def]; simp_rw [unitSquareDiskArea_eq_zero_of_nonpos _ hℓ, integral_zero]

theorem unitSquareLinkProb_eq_one_of_sqrt_two_le {ℓ : ℝ} (hℓ : Real.sqrt 2 ≤ ℓ) :
    unitSquareLinkProb ℓ = 1 := by
  rw [unitSquareLinkProb_def, integral_congr_ae (by
    filter_upwards [uniformSquareMeasure_ae_mem_square 1] with x hx
    exact unitSquareDiskArea_eq_one_of_sqrt_two_le (by simpa using hx) hℓ)]
  simp

end UnitSquareCarriers

/-! ### 2. Geometric disk-area bounds, comparability, variance, and homothety -/

section GeometricBounds

private lemma abs_sub_le_dist (y x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |y i - x i| ≤ dist y x := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (y - x) i

private lemma volume_real_closedBall_fin_two (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))).real (closedBall x r) = Real.pi * r ^ 2 := by
  rw [measureReal_def, EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_ofReal hr, ENNReal.toReal_ofReal Real.pi_pos.le, mul_comm]

private lemma volume_coord_axis_zero (i : Fin 2) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {z | z i = 0} = 0 :=
  Measure.addHaar_submodule volume (LinearMap.ker (EuclideanSpace.proj i).toLinearMap) fun ht ↦ by
    have : EuclideanSpace.single i (1 : ℝ) ∈
        LinearMap.ker (EuclideanSpace.proj i).toLinearMap := ht ▸ Submodule.mem_top
    simp at this

private lemma volume_inter_centeredUnitSquare_ne_top (s : Set (EuclideanSpace ℝ (Fin 2))) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) (s ∩ centeredUnitSquare) ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [volume_centeredUnitSquare]; exact ENNReal.one_ne_top)
    (measure_mono inter_subset_right)

private lemma volume_le_add3 {t s₁ s₂ s₃ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : t ⊆ s₁ ∪ s₂ ∪ s₃) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) t ≤ volume s₁ + volume s₂ + volume s₃ :=
  (measure_mono h).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))

private lemma volume_le_add4 {t s₁ s₂ s₃ s₄ : Set (EuclideanSpace ℝ (Fin 2))}
    (h : t ⊆ s₁ ∪ s₂ ∪ s₃ ∪ s₄) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) t ≤
      volume s₁ + volume s₂ + volume s₃ + volume s₄ :=
  (measure_mono h).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl)) le_rfl))

private lemma volume_closedBall_quadrant (x : EuclideanSpace ℝ (Fin 2)) {r : ℝ} (hr : 0 ≤ r)
    (s₀ s₁ : ℝ) (hs₀ : s₀ = 1 ∨ s₀ = -1) (hs₁ : s₁ = 1 ∨ s₁ = -1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2)))
      (closedBall x r ∩ {y | 0 ≤ s₀ * (y 0 - x 0) ∧ 0 ≤ s₁ * (y 1 - x 1)}) =
      ENNReal.ofReal ((Real.pi / 4) * r ^ 2) := by
  let B (a b : ℝ) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {z | 0 ≤ a * z 0 ∧ 0 ≤ b * z 1}
  let Bo (a b : ℝ) := closedBall (0 : EuclideanSpace ℝ (Fin 2)) r ∩ {z | 0 < a * z 0 ∧ 0 < b * z 1}
  let pm (i : Fin 2) : Measurable (fun z : EuclideanSpace ℝ (Fin 2) ↦ z i) :=
    (EuclideanSpace.proj i).continuous.measurable
  have hBm (a b : ℝ) : MeasurableSet (B a b) := Metric.isClosed_closedBall.measurableSet.inter
    ((measurableSet_le measurable_const (measurable_const.mul (pm 0))).inter
      (measurableSet_le measurable_const (measurable_const.mul (pm 1))))
  have hBom (a b : ℝ) : MeasurableSet (Bo a b) := Metric.isClosed_closedBall.measurableSet.inter
    ((measurableSet_lt measurable_const (measurable_const.mul (pm 0))).inter
      (measurableSet_lt measurable_const (measurable_const.mul (pm 1))))
  have hmp : MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x) volume volume := by
    simpa [sub_eq_add_neg] using
      measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin 2))) (-x)
  rw [show closedBall x r ∩ {y | 0 ≤ s₀ * (y 0 - x 0) ∧ 0 ≤ s₁ * (y 1 - x 1)} =
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ y - x) ⁻¹' B s₀ s₁ by ext y; simp [B, dist_eq_norm],
    hmp.measure_preimage (hBm s₀ s₁).nullMeasurableSet]
  have hsym (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (B a b) = volume (B 1 1) := by
    have hsqa : a * a = 1 := by rcases ha with rfl | rfl <;> norm_num
    have hsqb : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a * z 0, b * z 1]
        map_add' := fun u v ↦ by ext i; fin_cases i <;> simp [mul_add]
        map_smul' := fun c u ↦ by ext i; fin_cases i <;> simp [mul_left_comm]
        invFun := fun z ↦ (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![a * z 0, b * z 1]
        left_inv := fun z ↦ by ext i; fin_cases i <;> simp [← mul_assoc, hsqa, hsqb]
        right_inv := fun z ↦ by ext i; fin_cases i <;> simp [← mul_assoc, hsqa, hsqb]
        norm_map' := fun z ↦ by
          rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
          simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
          change (a * z 0) ^ 2 + (b * z 1) ^ 2 = z 0 ^ 2 + z 1 ^ 2
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> ring }
    rw [← show e ⁻¹' B 1 1 = B a b by
        ext z; simp only [B, mem_preimage, mem_inter_iff, Metric.mem_closedBall, dist_zero_right,
          e.norm_map z, mem_ofPred_eq, one_mul]
        change (‖z‖ ≤ r ∧ 0 ≤ a * z 0 ∧ 0 ≤ b * z 1) ↔ _; rfl,
      e.measurePreserving.measure_preimage (hBm 1 1).nullMeasurableSet]
  have hae (a b : ℝ) (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
      (volume : Measure (EuclideanSpace ℝ (Fin 2))) (Bo a b) = volume (B a b) := by
    refine le_antisymm (measure_mono fun z hz ↦ ⟨hz.1, hz.2.1.le, hz.2.2.le⟩) ?_
    have hax : volume ({z : EuclideanSpace ℝ (Fin 2) | z 0 = 0} ∪ {z | z 1 = 0}) = 0 :=
      measure_union_null (volume_coord_axis_zero 0) (volume_coord_axis_zero 1)
    have hsub : B a b ⊆ Bo a b ∪ ({z : EuclideanSpace ℝ (Fin 2) | z 0 = 0} ∪ {z | z 1 = 0}) := by
      rintro z ⟨h0, h1, h2⟩
      by_cases hz0 : z 0 = 0; · exact Or.inr (Or.inl hz0)
      by_cases hz1 : z 1 = 0; · exact Or.inr (Or.inr hz1)
      exact Or.inl ⟨h0, lt_of_le_of_ne h1 (Ne.symm (mul_ne_zero (by rcases ha with rfl | rfl <;>
        norm_num) hz0)), lt_of_le_of_ne h2 (Ne.symm (mul_ne_zero (by rcases hb with rfl | rfl <;>
        norm_num) hz1))⟩
    exact ((measure_mono hsub).trans (measure_union_le _ _)).trans_eq (by rw [hax, add_zero])
  set v : ℝ≥0∞ := volume (B 1 1)
  have h1m : volume (B 1 (-1)) = v := hsym 1 (-1) (Or.inl rfl) (Or.inr rfl)
  have hm1 : volume (B (-1) 1) = v := hsym (-1) 1 (Or.inr rfl) (Or.inl rfl)
  have hmm : volume (B (-1) (-1)) = v := hsym (-1) (-1) (Or.inr rfl) (Or.inr rfl)
  have hle : volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) ≤ 4 * v :=
    (volume_le_add4 (s₁ := B 1 1) (s₂ := B 1 (-1)) (s₃ := B (-1) 1) (s₄ := B (-1) (-1))
      (fun z hz ↦ by
        rcases le_total 0 (z 0) with h0 | h0 <;> rcases le_total 0 (z 1) with h1 | h1
        · exact Or.inl (Or.inl (Or.inl ⟨hz, by linarith, by linarith⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨hz, by linarith, by linarith⟩))
        · exact Or.inl (Or.inr ⟨hz, by linarith, by linarith⟩)
        · exact Or.inr ⟨hz, by linarith, by linarith⟩)).trans_eq
      (by rw [h1m, hm1, hmm]; change v + v + v + v = 4 * v; ring)
  have hge : 4 * v ≤ volume (closedBall (0 : EuclideanSpace ℝ (Fin 2)) r) := by
    have hd1 : Disjoint (Bo 1 1) (Bo 1 (-1)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.2]
    have hd2 : Disjoint (Bo (-1) 1) (Bo (-1) (-1)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2.2, h2.2.2]
    have hd12 : Disjoint (Bo 1 1 ∪ Bo 1 (-1)) (Bo (-1) 1 ∪ Bo (-1) (-1)) :=
      disjoint_left.mpr fun _ h1 h2 ↦ by
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith [h1.2.1, h2.2.1]
    calc 4 * v = volume ((Bo 1 1 ∪ Bo 1 (-1)) ∪ (Bo (-1) 1 ∪ Bo (-1) (-1))) := by
          rw [measure_union hd12 ((hBom (-1) 1).union (hBom (-1) (-1))),
            measure_union hd1 (hBom 1 (-1)), measure_union hd2 (hBom (-1) (-1)),
            hae 1 1 (Or.inl rfl) (Or.inl rfl), hae 1 (-1) (Or.inl rfl) (Or.inr rfl),
            hae (-1) 1 (Or.inr rfl) (Or.inl rfl), hae (-1) (-1) (Or.inr rfl) (Or.inr rfl),
            h1m, hm1, hmm]; change 4 * v = (v + v) + (v + v); ring
      _ ≤ volume (closedBall 0 r) := measure_mono (by rintro z ((h | h) | (h | h)) <;> exact h.1)
  rw [hsym s₀ s₁ hs₀ hs₁]
  refine (ENNReal.mul_right_inj (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num)).mp ?_
  rw [le_antisymm hge hle, EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hr,
    ← ENNReal.ofReal_mul (sq_nonneg r), show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4)]; congr 1; ring

/-- Disk-area upper bound: $a(x, \ell) \le \pi \ell^2$ for every `x` and `0 ≤ ℓ`. -/
theorem unitSquareDiskArea_le_pi_mul_sq (x : EuclideanSpace ℝ (Fin 2)) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    unitSquareDiskArea x ℓ ≤ Real.pi * ℓ ^ 2 := by
  rw [unitSquareDiskArea_eq_volume_real, ← volume_real_closedBall_fin_two x hℓ]
  exact measureReal_mono inter_subset_left (by
    rw [EuclideanSpace.volume_closedBall_fin_two]; exact ENNReal.mul_ne_top (by simp) (by simp))

/-- Link-probability upper bound: $p_{\mathrm{RG}}(\ell) \le \pi \ell^2$ for `0 ≤ ℓ`. -/
theorem unitSquareLinkProb_le_pi_mul_sq {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    unitSquareLinkProb ℓ ≤ Real.pi * ℓ ^ 2 :=
  (integral_mono (integrable_unitSquareDiskArea ℓ) (integrable_const _)
    fun x ↦ unitSquareDiskArea_le_pi_mul_sq x hℓ).trans_eq (by simp)

/-- Quarter-disk lower bound: $(\pi / 4) \min(\ell, 1/2)^2 \le a(x, \ell)$ on $Q_1$. -/
theorem quarter_pi_mul_min_sq_le_unitSquareDiskArea {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (Real.pi / 4) * (min ℓ (1 / 2)) ^ 2 ≤ unitSquareDiskArea x ℓ := by
  set r : ℝ := min ℓ (1 / 2)
  let s₀ : ℝ := if x 0 ≤ 0 then 1 else -1; let s₁ : ℝ := if x 1 ≤ 0 then 1 else -1
  have hsub : closedBall x r ∩ {y | 0 ≤ s₀ * (y 0 - x 0) ∧ 0 ≤ s₁ * (y 1 - x 1)} ⊆
      closedBall x ℓ ∩ centeredUnitSquare := fun y ⟨hyb, hy0, hy1⟩ ↦ by
    have := abs_le.mp ((abs_sub_le_dist y x 0).trans (Metric.mem_closedBall.mp hyb))
    have := abs_le.mp ((abs_sub_le_dist y x 1).trans (Metric.mem_closedBall.mp hyb))
    have : r ≤ 1 / 2 := min_le_right _ _; have ⟨⟨_, _⟩, ⟨_, _⟩⟩ := hx
    refine ⟨Metric.closedBall_subset_closedBall (min_le_left _ _) hyb, ?_, ?_⟩
    · dsimp only [s₀] at hy0; split_ifs at hy0 <;> exact ⟨by linarith, by linarith⟩
    · dsimp only [s₁] at hy1; split_ifs at hy1 <;> exact ⟨by linarith, by linarith⟩
  have hm := measure_mono (μ := (volume : Measure (EuclideanSpace ℝ (Fin 2)))) hsub
  rw [volume_closedBall_quadrant x (le_min hℓ (by norm_num)) s₀ s₁
    (by dsimp [s₀]; split_ifs <;> simp) (by dsimp [s₁]; split_ifs <;> simp)] at hm
  rw [unitSquareDiskArea_eq_volume_real, measureReal_def]
  exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
    (ENNReal.toReal_mono (volume_inter_centeredUnitSquare_ne_top _) hm)

theorem quarter_pi_mul_min_sq_le_unitSquareLinkProb {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (Real.pi / 4) * (min ℓ (1 / 2)) ^ 2 ≤ unitSquareLinkProb ℓ :=
  (show (Real.pi / 4) * (min ℓ (1 / 2)) ^ 2 =
      ∫ _x, (Real.pi / 4) * (min ℓ (1 / 2)) ^ 2 ∂(uniformSquareMeasure 1) by simp).trans_le
    (integral_mono_ae (integrable_const _) (integrable_unitSquareDiskArea ℓ) (by
      filter_upwards [uniformSquareMeasure_ae_mem_square 1] with x hx
      exact quarter_pi_mul_min_sq_le_unitSquareDiskArea (by simpa using hx) hℓ))

theorem unitSquareLinkProb_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < unitSquareLinkProb ℓ :=
  have : 0 < min ℓ (1 / 2) := lt_min hℓ (by norm_num)
  lt_of_lt_of_le (by positivity) (quarter_pi_mul_min_sq_le_unitSquareLinkProb hℓ.le)

/-- Global lower comparability pinch: $(1/6) p_{\mathrm{RG}}(\ell) \le a(x, \ell)$ on $Q_1$. -/
theorem div_six_unitSquareLinkProb_le_unitSquareDiskArea {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) (ℓ : ℝ) :
    (1 / 6 : ℝ) * unitSquareLinkProb ℓ ≤ unitSquareDiskArea x ℓ := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · rw [unitSquareLinkProb_eq_zero_of_nonpos hℓ, unitSquareDiskArea_eq_zero_of_nonpos x hℓ]; simp
  · have hq := quarter_pi_mul_min_sq_le_unitSquareDiskArea hx hℓ.le
    rcases le_or_gt ℓ (1 / 2) with h2 | h2
    · rw [min_eq_left h2] at hq
      linarith [unitSquareLinkProb_le_pi_mul_sq hℓ.le, show (0 : ℝ) ≤ Real.pi * ℓ ^ 2 by positivity]
    · rw [min_eq_right h2.le] at hq; linarith [unitSquareLinkProb_le_one ℓ, Real.pi_gt_three]

/-- Global upper comparability pinch: $a(x, \ell) \le 6 p_{\mathrm{RG}}(\ell)$ for all `x`. -/
theorem unitSquareDiskArea_le_six_mul_unitSquareLinkProb (x : EuclideanSpace ℝ (Fin 2)) (ℓ : ℝ) :
    unitSquareDiskArea x ℓ ≤ 6 * unitSquareLinkProb ℓ := by
  rcases le_or_gt ℓ 0 with hℓ | hℓ
  · rw [unitSquareDiskArea_eq_zero_of_nonpos x hℓ, unitSquareLinkProb_eq_zero_of_nonpos hℓ]; simp
  · have hq := quarter_pi_mul_min_sq_le_unitSquareLinkProb hℓ.le
    rcases le_or_gt ℓ (1 / 2) with h2 | h2
    · rw [min_eq_left h2] at hq
      linarith [unitSquareDiskArea_le_pi_mul_sq x hℓ.le,
        show (0 : ℝ) ≤ Real.pi * ℓ ^ 2 by positivity]
    · rw [min_eq_right h2.le] at hq; linarith [unitSquareDiskArea_le_one x ℓ, Real.pi_gt_three]

/-- Interior exactness: if `0 ≤ ℓ` and `|x 0|, |x 1| ≤ 1/2 - ℓ`, then $a(x, \ell) = \pi \ell^2$. -/
theorem unitSquareDiskArea_eq_pi_mul_sq_of_interior {x : EuclideanSpace ℝ (Fin 2)} {ℓ : ℝ}
    (hℓ : 0 ≤ ℓ) (hx0 : |x 0| ≤ 1 / 2 - ℓ) (hx1 : |x 1| ≤ 1 / 2 - ℓ) :
    unitSquareDiskArea x ℓ = Real.pi * ℓ ^ 2 := by
  have hsub : closedBall x ℓ ⊆ centeredUnitSquare := fun y hy ↦ by
    have := abs_le.mp ((abs_sub_le_dist y x 0).trans (Metric.mem_closedBall.mp hy))
    have := abs_le.mp ((abs_sub_le_dist y x 1).trans (Metric.mem_closedBall.mp hy))
    have := abs_le.mp hx0; have := abs_le.mp hx1
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  rw [unitSquareDiskArea_eq_volume_real, inter_eq_left.mpr hsub,
    volume_real_closedBall_fin_two x hℓ]

private lemma volume_box_ofReal {a₀ b₀ a₁ b₁ : ℝ} (h0 : a₀ ≤ b₀) :
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) {p | p 0 ∈ Icc a₀ b₀ ∧ p 1 ∈ Icc a₁ b₁} =
      ENNReal.ofReal ((b₀ - a₀) * (b₁ - a₁)) := by
  rw [volume_box, ← ENNReal.ofReal_mul (sub_nonneg.mpr h0)]

/-- Edge-strip upper bound: for `x ∈ Q_1`, `0 ≤ ℓ`, and `1/2 - δ ≤ x 0`,
$a(x, \ell) \le (\pi / 2) \ell^2 + 2 \delta \ell$. -/
theorem unitSquareDiskArea_le_of_edge_strip {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ) (hx0 : 1 / 2 - δ ≤ x 0) :
    unitSquareDiskArea x ℓ ≤ (Real.pi / 2) * ℓ ^ 2 + 2 * δ * ℓ := by
  let q1 := closedBall x ℓ ∩ {y | 0 ≤ (-1 : ℝ) * (y 0 - x 0) ∧ 0 ≤ (1 : ℝ) * (y 1 - x 1)}
  let q2 := closedBall x ℓ ∩ {y | 0 ≤ (-1 : ℝ) * (y 0 - x 0) ∧ 0 ≤ (-1 : ℝ) * (y 1 - x 1)}
  let s : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Icc (x 0) (1 / 2) ∧ y 1 ∈ Icc (x 1 - ℓ) (x 1 + ℓ)}
  have hle : volume (closedBall x ℓ ∩ centeredUnitSquare) ≤ volume q1 + volume q2 + volume s :=
    volume_le_add3 fun y ⟨hyb, hyc⟩ ↦ by
      rcases le_or_gt (y 0) (x 0) with h0 | h0
      · rcases le_total (x 1) (y 1) with h1 | h1
        · exact Or.inl (Or.inl ⟨hyb, by linarith, by linarith⟩)
        · exact Or.inl (Or.inr ⟨hyb, by linarith, by linarith⟩)
      · have := abs_le.mp ((abs_sub_le_dist y x 1).trans (Metric.mem_closedBall.mp hyb))
        exact Or.inr ⟨⟨h0.le, hyc.1.2⟩, ⟨by linarith, by linarith⟩⟩
  rw [volume_closedBall_quadrant x hℓ (-1) 1 (Or.inr rfl) (Or.inl rfl),
    volume_closedBall_quadrant x hℓ (-1) (-1) (Or.inr rfl) (Or.inr rfl),
    volume_box_ofReal hx.1.2, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (sub_nonneg.mpr hx.1.2) (by linarith))] at hle
  rw [unitSquareDiskArea_eq_volume_real, measureReal_def]
  have := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by nlinarith [hx.1.2, Real.pi_pos, sq_nonneg ℓ]))
  nlinarith

/-- Corner upper bound: for `x ∈ Q_1`, `0 ≤ ℓ`, `1/2 - δ ≤ x 0`, and `1/2 - δ ≤ x 1`,
$a(x, \ell) \le (\pi / 4) \ell^2 + 2 \delta \ell + \delta^2$. -/
theorem unitSquareDiskArea_le_of_corner {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) {ℓ δ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx0 : 1 / 2 - δ ≤ x 0) (hx1 : 1 / 2 - δ ≤ x 1) :
    unitSquareDiskArea x ℓ ≤ (Real.pi / 4) * ℓ ^ 2 + 2 * δ * ℓ + δ ^ 2 := by
  let q := closedBall x ℓ ∩ {y | 0 ≤ (-1 : ℝ) * (y 0 - x 0) ∧ 0 ≤ (-1 : ℝ) * (y 1 - x 1)}
  let s1 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Icc (x 0) (1 / 2) ∧ y 1 ∈ Icc (x 1 - ℓ) (x 1)}
  let s2 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Icc (x 0 - ℓ) (x 0) ∧ y 1 ∈ Icc (x 1) (1 / 2)}
  let s3 : Set (EuclideanSpace ℝ (Fin 2)) :=
    {y | y 0 ∈ Icc (x 0) (1 / 2) ∧ y 1 ∈ Icc (x 1) (1 / 2)}
  have hle : volume (closedBall x ℓ ∩ centeredUnitSquare) ≤
      volume q + volume s1 + volume s2 + volume s3 :=
    volume_le_add4 fun y ⟨hyb, hyc⟩ ↦ by
      have := abs_le.mp ((abs_sub_le_dist y x 0).trans (Metric.mem_closedBall.mp hyb))
      have := abs_le.mp ((abs_sub_le_dist y x 1).trans (Metric.mem_closedBall.mp hyb))
      rcases le_or_gt (y 0) (x 0) with h0 | h0 <;> rcases le_or_gt (y 1) (x 1) with h1 | h1
      · exact Or.inl (Or.inl (Or.inl ⟨hyb, by linarith, by linarith⟩))
      · exact Or.inl (Or.inr ⟨⟨by linarith, h0⟩, ⟨h1.le, hyc.2.2⟩⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨⟨h0.le, hyc.1.2⟩, ⟨by linarith, h1⟩⟩))
      · exact Or.inr ⟨⟨h0.le, hyc.1.2⟩, ⟨h1.le, hyc.2.2⟩⟩
  have hd0 : 0 ≤ 1 / 2 - x 0 := sub_nonneg.mpr hx.1.2
  have hd1 : 0 ≤ 1 / 2 - x 1 := sub_nonneg.mpr hx.2.2
  rw [volume_closedBall_quadrant x hℓ (-1) (-1) (Or.inr rfl) (Or.inr rfl),
    volume_box_ofReal hx.1.2, volume_box_ofReal (by linarith : x 0 - ℓ ≤ x 0),
    volume_box_ofReal hx.1.2,
    ← ENNReal.ofReal_add (by positivity) (mul_nonneg hd0 (by linarith)),
    ← ENNReal.ofReal_add (by nlinarith [Real.pi_pos, sq_nonneg ℓ])
      (mul_nonneg (by linarith) hd1),
    ← ENNReal.ofReal_add (by nlinarith [Real.pi_pos, sq_nonneg ℓ]) (mul_nonneg hd0 hd1)] at hle
  rw [unitSquareDiskArea_eq_volume_real, measureReal_def]
  have := (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by nlinarith [Real.pi_pos, sq_nonneg ℓ]))
  nlinarith [mul_le_mul (show 1 / 2 - x 0 ≤ δ by linarith) (show 1 / 2 - x 1 ≤ δ by linarith)
    hd1 (by linarith : 0 ≤ δ)]

/-- Explicit corner bound: for `x ∈ [1/2 - ℓ/16, 1/2]^2` and `0 ≤ ℓ`,
$a(x, \ell) \le \frac{5}{16} \pi \ell^2$. -/
theorem unitSquareDiskArea_le_five_div_sixteen_pi_mul_sq_of_corner {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hx0 : 1 / 2 - ℓ / 16 ≤ x 0) (hx1 : 1 / 2 - ℓ / 16 ≤ x 1) :
    unitSquareDiskArea x ℓ ≤ (5 / 16 : ℝ) * Real.pi * ℓ ^ 2 := by
  nlinarith [unitSquareDiskArea_le_of_corner hx hℓ hx0 hx1, Real.pi_gt_three, sq_nonneg ℓ]

private lemma diskArea_le_two_thirds_strip {x : EuclideanSpace ℝ (Fin 2)} {ℓ : ℝ}
    (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 2)
    (hx : x 0 ∈ Icc (1 / 2 - ℓ / 4) (1 / 2) ∧ x 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)) :
    unitSquareDiskArea x ℓ ≤ (2 / 3 : ℝ) * (Real.pi * ℓ ^ 2) := by
  nlinarith [unitSquareDiskArea_le_of_edge_strip ⟨⟨by linarith [hx.1.1], hx.1.2⟩, hx.2⟩
    hℓ0 hx.1.1, Real.pi_gt_three, sq_nonneg ℓ]

private lemma real_interior_square {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 2) :
    (uniformSquareMeasure 1).real {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (-(1 / 2 - ℓ)) (1 / 2 - ℓ) ∧ x 1 ∈ Icc (-(1 / 2 - ℓ)) (1 / 2 - ℓ)} =
      (1 - 2 * ℓ) ^ 2 := by
  rw [uniformSquareMeasure_one_real_box (by linarith) (by linarith) (by linarith) (by linarith)
    (by linarith) (by linarith)]; ring

private lemma real_right_strip {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 2) :
    (uniformSquareMeasure 1).real {x : EuclideanSpace ℝ (Fin 2) |
      x 0 ∈ Icc (1 / 2 - ℓ / 4) (1 / 2) ∧ x 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)} = ℓ / 4 := by
  rw [uniformSquareMeasure_one_real_box (by linarith) le_rfl le_rfl le_rfl (by linarith)
    (by norm_num)]; ring

/-- Interior-square lower bound: $(1 - 2\ell)^2 \pi \ell^2 \le p_{\mathrm{RG}}(\ell)$
for `0 ≤ ℓ ≤ 1/2`. -/
theorem interior_sq_mul_pi_mul_sq_le_unitSquareLinkProb {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 2) :
    (1 - 2 * ℓ) ^ 2 * (Real.pi * ℓ ^ 2) ≤ unitSquareLinkProb ℓ := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (-(1 / 2 - ℓ)) (1 / 2 - ℓ) ∧ x 1 ∈ Icc (-(1 / 2 - ℓ)) (1 / 2 - ℓ)}
  calc (1 - 2 * ℓ) ^ 2 * (Real.pi * ℓ ^ 2)
      = ∫ _x in S, Real.pi * ℓ ^ 2 ∂uniformSquareMeasure 1 := by
        rw [setIntegral_const, smul_eq_mul, real_interior_square hℓ0 hℓ1]
    _ = ∫ x in S, unitSquareDiskArea x ℓ ∂uniformSquareMeasure 1 :=
        setIntegral_congr_fun (measurableSet_box _ _ _ _) fun x hx ↦
          (unitSquareDiskArea_eq_pi_mul_sq_of_interior hℓ0 (abs_le.mpr hx.1)
            (abs_le.mpr hx.2)).symm
    _ ≤ _ := setIntegral_le_integral (integrable_unitSquareDiskArea ℓ)
        (ae_of_all _ fun x ↦ unitSquareDiskArea_nonneg x ℓ)

/-- Boundary-strip upper bound: $p_{\mathrm{RG}}(\ell) \le (1 - \ell / 6) \pi \ell^2$
for `0 ≤ ℓ ≤ 1/2`. -/
theorem unitSquareLinkProb_le_one_sub_div_six_mul_pi_mul_sq {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ)
    (hℓ1 : ℓ ≤ 1 / 2) : unitSquareLinkProb ℓ ≤ (1 - ℓ / 6) * (Real.pi * ℓ ^ 2) := by
  let μ := uniformSquareMeasure 1; set M : ℝ := Real.pi * ℓ ^ 2
  let E₁ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (1 / 2 - ℓ / 4) (1 / 2) ∧ x 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}
  let E₂ : Set (EuclideanSpace ℝ (Fin 2)) :=
    {x | x 0 ∈ Icc (-(1 / 2 : ℝ)) (-(1 / 2) + ℓ / 4) ∧ x 1 ∈ Icc (-(1 / 2 : ℝ)) (1 / 2)}
  have h1m := measurableSet_box (1 / 2 - ℓ / 4) (1 / 2) (-(1 / 2)) (1 / 2)
  have h2m := measurableSet_box (-(1 / 2)) (-(1 / 2) + ℓ / 4) (-(1 / 2)) (1 / 2)
  have hd : Disjoint E₁ E₂ := disjoint_left.mpr fun x h1 h2 ↦ by linarith [h1.1.1, h2.1.2]
  have hv2 : μ.real E₂ = ℓ / 4 := by
    rw [uniformSquareMeasure_one_real_box le_rfl (by linarith) le_rfl le_rfl (by linarith)
      (by norm_num)]; ring
  have hb₂ : ∀ x ∈ E₂, unitSquareDiskArea x ℓ ≤ (2 / 3 : ℝ) * M := fun x hx ↦ by
    let s : Fin 2 → ℝ := ![-1, 1]
    have hsw := unitSquareDiskArea_coordSignSwap (Equiv.refl _) s
      (fun i ↦ by fin_cases i <;> simp [s]) x ℓ
    let y : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm fun i ↦ s i * x i
    exact (by simpa [y] using hsw.symm : unitSquareDiskArea x ℓ = unitSquareDiskArea y ℓ).trans_le
      (diskArea_le_two_thirds_strip hℓ0 hℓ1
        ⟨⟨by simp [y, s]; linarith [hx.1.2], by simp [y, s]; linarith [hx.1.1]⟩,
          by simpa [y, s] using hx.2⟩)
  have hind : Integrable ((E₁ ∪ E₂).indicator fun _ ↦ (1 / 3 : ℝ) * M) μ :=
    (integrable_const _).indicator (h1m.union h2m)
  calc unitSquareLinkProb ℓ ≤ ∫ x, (M - (E₁ ∪ E₂).indicator (fun _ ↦ (1 / 3 : ℝ) * M) x) ∂μ :=
        integral_mono (integrable_unitSquareDiskArea ℓ) ((integrable_const M).sub hind) fun x ↦ by
          by_cases hx : x ∈ E₁ ∪ E₂
          · rw [indicator_of_mem hx]; rcases hx with h1 | h2
            · linarith [diskArea_le_two_thirds_strip hℓ0 hℓ1 h1]
            · linarith [hb₂ x h2]
          · rw [indicator_of_notMem hx, sub_zero]; exact unitSquareDiskArea_le_pi_mul_sq x hℓ0
    _ = M - μ.real (E₁ ∪ E₂) * ((1 / 3 : ℝ) * M) := by
        rw [integral_sub (integrable_const M) hind, integral_indicator (h1m.union h2m),
          integral_const, setIntegral_const, smul_eq_mul, smul_eq_mul,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]
    _ = (1 - ℓ / 6) * M := by rw [measureReal_union hd h2m, real_right_strip hℓ0 hℓ1, hv2]; ring

/-- Quantitative spatial second moment lower bound for `0 ≤ ℓ ≤ 1/3`:
$p_{\mathrm{RG}}(\ell)^2 + (\ell / 144)(\pi \ell^2)^2 \le \int a(x, \ell)^2\,\mu_1(dx)$. -/
theorem unitSquareDiskArea_second_moment_ge {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 3) :
    unitSquareLinkProb ℓ ^ 2 + (ℓ / 144) * (Real.pi * ℓ ^ 2) ^ 2 ≤
      ∫ x, unitSquareDiskArea x ℓ ^ 2 ∂(uniformSquareMeasure 1) := by
  let μ := uniformSquareMeasure 1; let p := unitSquareLinkProb ℓ; let M := Real.pi * ℓ ^ 2
  have ha1 := integrable_unitSquareDiskArea ℓ; have ha2 := integrable_pow_unitSquareDiskArea ℓ 2
  have h12 : Integrable (fun x ↦ unitSquareDiskArea x ℓ ^ 2 - (2 * p) * unitSquareDiskArea x ℓ) μ :=
    ha2.sub (ha1.const_mul (2 * p))
  have hvar_eq : ∫ x, (unitSquareDiskArea x ℓ - p) ^ 2 ∂μ =
      (∫ x, unitSquareDiskArea x ℓ ^ 2 ∂μ) - p ^ 2 := by
    rw [show (fun x ↦ (unitSquareDiskArea x ℓ - p) ^ 2) = fun x ↦
        (unitSquareDiskArea x ℓ ^ 2 - (2 * p) * unitSquareDiskArea x ℓ) + p ^ 2 from
        funext fun _ ↦ by ring, integral_add h12 (integrable_const _),
      integral_sub ha2 (ha1.const_mul _), integral_const_mul, integral_const, smul_eq_mul]
    change (∫ x, unitSquareDiskArea x ℓ ^ 2 ∂μ) - 2 * p * p + μ.real univ * p ^ 2 = _
    rw [measureReal_def, measure_univ, ENNReal.toReal_one, one_mul]; ring
  suffices (ℓ / 144) * M ^ 2 ≤ ∫ x, (unitSquareDiskArea x ℓ - p) ^ 2 ∂μ by linarith
  have hv : Integrable (fun x ↦ (unitSquareDiskArea x ℓ - p) ^ 2) μ :=
    (h12.add (integrable_const (p ^ 2))).congr (ae_of_all _ fun _ ↦ by simp; ring)
  have hstep {S : Set (EuclideanSpace ℝ (Fin 2))} (hm : MeasurableSet S)
      (hbd : ∀ x ∈ S, (M / 6) ^ 2 ≤ (unitSquareDiskArea x ℓ - p) ^ 2) :
      μ.real S * (M / 6) ^ 2 ≤ ∫ x, (unitSquareDiskArea x ℓ - p) ^ 2 ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrableOn_const (by simp)) hv.integrableOn hm hbd).trans
      (setIntegral_le_integral hv (ae_of_all _ fun _ ↦ sq_nonneg _))
  rcases le_or_gt p ((5 / 6 : ℝ) * M) with hp | hp
  · have := hstep (measurableSet_box (-(1 / 2 - ℓ)) (1 / 2 - ℓ) (-(1 / 2 - ℓ)) (1 / 2 - ℓ))
      fun x hx ↦ by
        rw [unitSquareDiskArea_eq_pi_mul_sq_of_interior hℓ0 (abs_le.mpr hx.1) (abs_le.mpr hx.2)]
        nlinarith [show (0 : ℝ) ≤ M by positivity]
    rw [real_interior_square hℓ0 (by linarith)] at this
    calc (ℓ / 144) * M ^ 2 = (ℓ / 4) * (M / 6) ^ 2 := by ring
      _ ≤ (1 - 2 * ℓ) ^ 2 * (M / 6) ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
      _ ≤ _ := this
  · have := hstep (measurableSet_box (1 / 2 - ℓ / 4) (1 / 2) (-(1 / 2)) (1 / 2)) fun x hx ↦ by
      have := diskArea_le_two_thirds_strip hℓ0 (by linarith) hx
      nlinarith [show (0 : ℝ) ≤ M by positivity]
    rw [real_right_strip hℓ0 (by linarith)] at this; linarith

/-- Multiplicative spatial variance lower bound for `0 ≤ ℓ ≤ 1/3`. -/
theorem one_add_mul_sq_unitSquareLinkProb_le_integral_sq {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1 / 3) :
    (1 + ℓ / 144) * unitSquareLinkProb ℓ ^ 2 ≤
      ∫ x, unitSquareDiskArea x ℓ ^ 2 ∂(uniformSquareMeasure 1) := by
  have := pow_le_pow_left₀ (unitSquareLinkProb_nonneg ℓ) (unitSquareLinkProb_le_pi_mul_sq hℓ0) 2
  nlinarith [unitSquareDiskArea_second_moment_ge hℓ0 hℓ1]

/-- Strict Jensen gap: $p_{\mathrm{RG}}(\ell)^2 < \int a(x, \ell)^2\,\mu_1(dx)$ (`0 < ℓ ≤ 1/3`). -/
theorem sq_unitSquareLinkProb_lt_integral_sq {ℓ : ℝ} (hℓ0 : 0 < ℓ) (hℓ1 : ℓ ≤ 1 / 3) :
    unitSquareLinkProb ℓ ^ 2 < ∫ x, unitSquareDiskArea x ℓ ^ 2 ∂(uniformSquareMeasure 1) := by
  nlinarith [one_add_mul_sq_unitSquareLinkProb_le_integral_sq hℓ0.le hℓ1,
    sq_pos_of_pos (unitSquareLinkProb_pos hℓ0)]

/-- Near-diagonal homothety lower bound: $\min(1, \ell / \sqrt{2})^2 \le a(x, \ell)$ on $Q_1$. -/
theorem unitSquareDiskArea_ge_sq_div_sqrt_two {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ centeredUnitSquare) {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (min 1 (ℓ / Real.sqrt 2)) ^ 2 ≤ unitSquareDiskArea x ℓ := by
  set t : ℝ := min 1 (ℓ / Real.sqrt 2)
  have ht0 : 0 ≤ t := le_min zero_le_one (div_nonneg hℓ (Real.sqrt_nonneg 2))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htℓ : t * Real.sqrt 2 ≤ ℓ := (mul_le_mul_of_nonneg_right (min_le_right _ _)
    (Real.sqrt_nonneg 2)).trans_eq (div_mul_cancel₀ ℓ (Real.sqrt_pos.mpr (by norm_num)).ne')
  let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun y ↦ (1 - t) • x + t • y
  have hsub : f '' centeredUnitSquare ⊆ closedBall x ℓ ∩ centeredUnitSquare := by
    rintro _ ⟨y, hy, rfl⟩; refine ⟨?_, ?_, ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm, show (1 - t) • x + t • y - x = t • (y - x) by
        module, norm_smul, Real.norm_of_nonneg ht0, ← dist_eq_norm]
      exact (mul_le_mul_of_nonneg_left
        (dist_le_sqrt_two_of_mem_centeredUnitSquare hy hx) ht0).trans htℓ
    · have ⟨⟨_, _⟩, _⟩ := hx; have ⟨⟨_, _⟩, _⟩ := hy
      exact ⟨by change -(1 / 2) ≤ (1 - t) * x 0 + t * y 0; nlinarith,
        by change (1 - t) * x 0 + t * y 0 ≤ 1 / 2; nlinarith⟩
    · have ⟨_, ⟨_, _⟩⟩ := hx; have ⟨_, ⟨_, _⟩⟩ := hy
      exact ⟨by change -(1 / 2) ≤ (1 - t) * x 1 + t * y 1; nlinarith,
        by change (1 - t) * x 1 + t * y 1 ≤ 1 / 2; nlinarith⟩
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin 2))) (f '' centeredUnitSquare) =
      ENNReal.ofReal (t ^ 2) := by
    have hc : f '' centeredUnitSquare = (fun z ↦ (1 - t) • x + z) '' (t • centeredUnitSquare) := by
      change ((fun z ↦ (1 - t) • x + z) ∘ (t • ·)) '' centeredUnitSquare = _; rw [image_comp]; rfl
    rw [hc, image_add_left, measure_preimage_add, Measure.addHaar_smul_of_nonneg volume ht0,
      volume_centeredUnitSquare, mul_one, finrank_euclideanSpace_fin]
  rw [unitSquareDiskArea_eq_volume_real, measureReal_def]
  exact (ENNReal.toReal_ofReal (sq_nonneg t)).symm.trans_le
    (hvol ▸ ENNReal.toReal_mono (volume_inter_centeredUnitSquare_ne_top _) (measure_mono hsub))

theorem unitSquareLinkProb_ge_sq_div_sqrt_two {ℓ : ℝ} (hℓ : 0 ≤ ℓ) :
    (min 1 (ℓ / Real.sqrt 2)) ^ 2 ≤ unitSquareLinkProb ℓ :=
  (show (min 1 (ℓ / Real.sqrt 2)) ^ 2 =
      ∫ _x, (min 1 (ℓ / Real.sqrt 2)) ^ 2 ∂(uniformSquareMeasure 1) by simp).trans_le
    (integral_mono_ae (integrable_const _) (integrable_unitSquareDiskArea ℓ) (by
      filter_upwards [uniformSquareMeasure_ae_mem_square 1] with x hx
      exact unitSquareDiskArea_ge_sq_div_sqrt_two (by simpa using hx) hℓ))

private lemma eventually_sq_min_of_near_diagonal {ℓ : ℕ → ℝ}
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, Real.sqrt 2 - ε ≤ ℓ n) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, 0 ≤ ℓ n ∧ 1 - ε / 2 ≤ (min 1 (ℓ n / Real.sqrt 2)) ^ 2 := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  filter_upwards [hℓ (min (Real.sqrt 2 / 2) (ε * Real.sqrt 2 / 4))
    (lt_min (by positivity) (by positivity))] with n hn
  refine ⟨by linarith [min_le_left (Real.sqrt 2 / 2) (ε * Real.sqrt 2 / 4)], ?_⟩
  have ht : 1 - ε / 4 ≤ min 1 (ℓ n / Real.sqrt 2) := le_min (by linarith) ((le_div_iff₀ hs2).mpr
    (by nlinarith [min_le_right (Real.sqrt 2 / 2) (ε * Real.sqrt 2 / 4)]))
  rcases le_or_gt ε 2 with _ | _
  · nlinarith [pow_le_pow_left₀ (by linarith : (0 : ℝ) ≤ 1 - ε / 4) ht 2]
  · nlinarith [sq_nonneg (min 1 (ℓ n / Real.sqrt 2))]

/-- In the near-diagonal regime $\liminf \ell_n \ge \sqrt{2}$, $p_{\mathrm{RG}}(\ell_n) \to 1$. -/
theorem tendsto_unitSquareLinkProb_one_of_near_diagonal {ℓ : ℕ → ℝ}
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, Real.sqrt 2 - ε ≤ ℓ n) :
    Tendsto (fun n ↦ unitSquareLinkProb (ℓ n)) atTop (nhds 1) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_sq_min_of_near_diagonal hℓ hε] with n ⟨h0, hsq⟩
  have := hsq.trans (unitSquareLinkProb_ge_sq_div_sqrt_two h0)
  rw [Real.dist_eq, abs_of_nonpos (by linarith [unitSquareLinkProb_le_one (ℓ n)])]; linarith

end GeometricBounds

/-! ### 3. Measurability, integrability, boundary laws, and exact degree moments -/

section MomentsAndBoundary

/-- Every composition `ω ↦ f (geometricGraph ω ℓ)` is measurable for finite `V`. -/
theorem measurable_comp_geometricGraph {V X Y : Type*} [Finite V] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X] [MeasurableSpace Y]
    (f : SimpleGraph V → Y) (ℓ : ℝ) : Measurable fun ω : V → X ↦ f (geometricGraph ω ℓ) := by
  let _ : MeasurableSpace (SimpleGraph V) := ⊤
  exact Measurable.comp (fun _ _ ↦ trivial) (measurable_geometricGraph ℓ)

/-- Every real-valued graph functional composed with `geometricGraph · ℓ` is Bochner integrable
under any finite measure on `V → X`. -/
theorem integrable_comp_geometricGraph {V X : Type*} [Finite V] [PseudoMetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [SecondCountableTopology X]
    {μ : Measure (V → X)} [IsFiniteMeasure μ] (f : SimpleGraph V → ℝ) (ℓ : ℝ) :
    Integrable (fun ω : V → X ↦ f (geometricGraph ω ℓ)) μ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  exact Integrable.of_bound (measurable_comp_geometricGraph f ℓ).aestronglyMeasurable
    (Finset.univ.sup' Finset.univ_nonempty fun G : SimpleGraph V ↦ ‖f G‖)
    (ae_of_all _ fun _ ↦ Finset.le_sup' (f := fun G : SimpleGraph V ↦ ‖f G‖) (Finset.mem_univ _))

variable {V : Type*} [Fintype V]

/-- Almost every sample under `unitSquareSample V` is injective. -/
theorem ae_injective_unitSquareSample : ∀ᵐ ω ∂unitSquareSample V, Function.Injective ω := by
  classical
  change ∀ᵐ ω ∂uniformSampleMeasure V (uniformSquareMeasure 1), ∀ u v : V, ω u = ω v → u = v
  simp_rw [ae_all_iff]; intro u v; by_cases huv : u = v
  · exact ae_of_all _ fun _ _ ↦ huv
  · rw [ae_iff]
    let bad : Set (EuclideanSpace ℝ (Fin 2) × ({w : V // w ≠ u} → EuclideanSpace ℝ (Fin 2))) :=
      {p | p.1 = p.2 ⟨v, Ne.symm huv⟩}
    have hbm : MeasurableSet bad := measurableSet_eq_fun measurable_fst (by fun_prop)
    rw [uniformSampleMeasure_def, show {ω : V → EuclideanSpace ℝ (Fin 2) |
        ¬ (ω u = ω v → u = v)} =
        (MeasurableEquiv.piSplitAt u fun _ : V ↦ EuclideanSpace ℝ (Fin 2)) ⁻¹' bad by
          ext ω; simp [bad, huv],
      (TauCeti.measurePreserving_piSplitAt (fun _ : V ↦ uniformSquareMeasure 1) u).measure_preimage
        hbm.nullMeasurableSet, Measure.prod_apply_symm hbm]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_right hbm)).2 (ae_of_all _ fun y ↦ ?_)
    dsimp only; rw [show (Prod.mk · y) ⁻¹' bad = {y ⟨v, Ne.symm huv⟩} by ext x; simp [bad]]
    exact uniformSquareMeasure_absolutelyContinuous_volume 1 (measure_singleton _)

/-- At nonpositive threshold `ℓ ≤ 0`, the random geometric graph is almost surely edgeless. -/
theorem ae_geometricGraph_eq_bot_of_nonpos {ℓ : ℝ} (hℓ : ℓ ≤ 0) :
    ∀ᵐ ω ∂unitSquareSample V, geometricGraph ω ℓ = ⊥ := by
  filter_upwards [ae_injective_unitSquareSample] with ω hinj
  ext u v; simp only [SimpleGraph.geometricGraph_adj, SimpleGraph.bot_adj, iff_false, not_and,
    not_le]
  exact fun huv ↦ lt_of_le_of_lt hℓ (dist_pos.mpr fun h ↦ huv (hinj h))

/-- At threshold `√2 ≤ ℓ`, the random geometric graph is almost surely complete. -/
theorem ae_geometricGraph_eq_top_of_sqrt_two_le {ℓ : ℝ} (hℓ : Real.sqrt 2 ≤ ℓ) :
    ∀ᵐ ω ∂unitSquareSample V, geometricGraph ω ℓ = ⊤ := by
  filter_upwards [ae_mem_centeredUnitSquare_unitSquareSample V] with ω hω
  ext u v; simp only [SimpleGraph.geometricGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  exact fun _ ↦ (dist_le_sqrt_two_of_mem_centeredUnitSquare (hω u) (hω v)).trans hℓ

/-- Pairwise adjacency probability: for `u ≠ v`, `P(Adj u v) = unitSquareLinkProb ℓ`. -/
theorem unitSquareSample_real_adj {u v : V} (huv : u ≠ v) (ℓ : ℝ) :
    (unitSquareSample V).real {ω | (geometricGraph ω ℓ).Adj u v} = unitSquareLinkProb ℓ := by
  classical
  let μ₁ := uniformSquareMeasure 1
  rw [show {ω : V → EuclideanSpace ℝ (Fin 2) | (geometricGraph ω ℓ).Adj u v} =
      {ω | dist (ω v) (ω u) ≤ ℓ} by ext ω; simp [SimpleGraph.geometricGraph_adj, huv, dist_comm],
    unitSquareSample_def, measureReal_def]
  let ev : Set (EuclideanSpace ℝ (Fin 2) × ({w : V // w ≠ u} → EuclideanSpace ℝ (Fin 2))) :=
    {p | dist (p.2 ⟨v, huv.symm⟩) p.1 ≤ ℓ}
  have hevm : MeasurableSet ev := measurableSet_le (by fun_prop) measurable_const
  have hm : uniformSampleMeasure V μ₁ {ω | dist (ω v) (ω u) ≤ ℓ} =
      ∫⁻ x, μ₁ (closedBall x ℓ) ∂μ₁ := by
    rw [uniformSampleMeasure_def, show {ω : V → EuclideanSpace ℝ (Fin 2) | dist (ω v) (ω u) ≤ ℓ} =
        (MeasurableEquiv.piSplitAt u fun _ : V ↦ EuclideanSpace ℝ (Fin 2)) ⁻¹' ev by
          ext ω; simp [ev],
      (TauCeti.measurePreserving_piSplitAt (fun _ : V ↦ μ₁) u).measure_preimage
        hevm.nullMeasurableSet, Measure.prod_apply hevm]
    refine lintegral_congr fun x ↦ ?_
    rw [show Prod.mk x ⁻¹' ev = (fun ω' : {w : V // w ≠ u} → _ ↦ ω' ⟨v, huv.symm⟩) ⁻¹'
      closedBall x ℓ by ext ω'; simp [ev, Metric.mem_closedBall]]
    exact (measurePreserving_eval (fun _ : {w : V // w ≠ u} ↦ μ₁) ⟨v, huv.symm⟩).measure_preimage
      Metric.isClosed_closedBall.measurableSet.nullMeasurableSet
  rw [hm, unitSquareLinkProb_def, show ∫⁻ x, μ₁ (closedBall x ℓ) ∂μ₁ =
      ∫⁻ x, ENNReal.ofReal (unitSquareDiskArea x ℓ) ∂μ₁ from lintegral_congr fun x ↦ by
        rw [unitSquareDiskArea_eq_measureReal, measureReal_def,
          ENNReal.ofReal_toReal (measure_ne_top _ _)],
    ← ofReal_integral_eq_lintegral_ofReal (integrable_unitSquareDiskArea ℓ)
      (ae_of_all _ fun x ↦ unitSquareDiskArea_nonneg x ℓ),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ unitSquareDiskArea_nonneg x ℓ)]

/-- Exact conditional-binomial formula for `E[φ (degree u)]`. -/
theorem integral_comp_degree_unitSquareSample (u : V) (ℓ : ℝ) (φ : ℕ → ℝ) :
    ∫ ω, φ ((geometricGraph ω ℓ).degree u) ∂unitSquareSample V =
      ∫ x, ∑ k ∈ Finset.Iic (Fintype.card V - 1),
        (((Fintype.card V - 1).choose k : ℝ) * unitSquareDiskArea x ℓ ^ k *
          (1 - unitSquareDiskArea x ℓ) ^ (Fintype.card V - 1 - k)) * φ k
        ∂uniformSquareMeasure 1 := by
  classical
  set m : ℕ := Fintype.card V - 1
  have hmk (k : ℕ) : MeasurableSet
      {ω : V → EuclideanSpace ℝ (Fin 2) | (geometricGraph ω ℓ).degree u = k} :=
    (measurableSet_singleton k).preimage
      (measurable_comp_geometricGraph (fun G : SimpleGraph V ↦ G.degree u) ℓ)
  have hd (ω : V → EuclideanSpace ℝ (Fin 2)) : φ ((geometricGraph ω ℓ).degree u) =
      ∑ k ∈ Finset.Iic m, {ω' | (geometricGraph ω' ℓ).degree u = k}.indicator (fun _ ↦ φ k) ω := by
    rw [Finset.sum_eq_single ((geometricGraph ω ℓ).degree u)]
    · simp
    · intro k _ hne; simp [indicator_of_notMem, Ne.symm hne]
    · exact fun h ↦ absurd (Finset.mem_Iic.mpr
        (Nat.le_sub_one_of_lt ((geometricGraph ω ℓ).degree_lt_card_verts u))) h
  simp_rw [hd]; rw [integral_finsetSum _ fun k _ ↦ (integrable_const (φ k)).indicator (hmk k)]
  have hterm : ∀ k ∈ Finset.Iic m,
      ∫ ω, {ω' | (geometricGraph ω' ℓ).degree u = k}.indicator (fun _ ↦ φ k) ω
        ∂unitSquareSample V = ∫ x, (((m.choose k : ℝ) * unitSquareDiskArea x ℓ ^ k *
        (1 - unitSquareDiskArea x ℓ) ^ (m - k)) * φ k) ∂uniformSquareMeasure 1 := fun k _ ↦ by
    rw [integral_indicator (hmk k), setIntegral_const, smul_eq_mul, unitSquareSample_def]
    have hm := measureReal_mem_and_degree_uniformSample (uniformSquareMeasure 1) u ℓ
      MeasurableSet.univ (· = k)
    simp only [Measure.restrict_univ, mem_univ, true_and] at hm; rw [hm, ← integral_mul_const]
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [show {j : ℕ | j = k} = {k} from by ext; simp, binomial_real_singleton]; rfl)
  rw [Finset.sum_congr rfl hterm, ← integral_finsetSum]; intro k _
  refine Integrable.of_bound
    ((((measurable_const.mul ((measurable_unitSquareDiskArea ℓ).pow_const k)).mul
      ((measurable_const.sub (measurable_unitSquareDiskArea ℓ)).pow_const (m - k))).mul
      measurable_const).aestronglyMeasurable) ((m.choose k : ℝ) * |φ k|) (ae_of_all _ fun x ↦ ?_)
  have ha0 := unitSquareDiskArea_nonneg x ℓ; have ha1 := unitSquareDiskArea_le_one x ℓ
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg (pow_nonneg (sub_nonneg.mpr ha1) _)]
  have : unitSquareDiskArea x ℓ ^ k * (1 - unitSquareDiskArea x ℓ) ^ (m - k) ≤ 1 :=
    (mul_le_mul (pow_le_one₀ ha0 ha1) (pow_le_one₀ (sub_nonneg.mpr ha1) (by linarith))
      (pow_nonneg (sub_nonneg.mpr ha1) _) zero_le_one).trans_eq (mul_one _)
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (m.choose k)) (abs_nonneg (φ k))]

private lemma sum_binomial_descFactorial (m r : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.Iic m, ((m.choose k : ℝ) * p ^ k * (1 - p) ^ (m - k)) * (k.descFactorial r : ℝ) =
      (m.descFactorial r : ℝ) * p ^ r := by
  induction r generalizing m with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, pow_zero]
    rw [show Finset.Iic m = Finset.range (m + 1) by ext k; simp]
    have h := add_pow p (1 - p) m; rw [add_sub_cancel, one_pow] at h
    exact (Finset.sum_congr rfl fun k _ ↦ by ring).trans h.symm
  | succ r ih =>
    cases m with
    | zero =>
      rw [show Finset.Iic 0 = {0} from rfl, Finset.sum_singleton,
        Nat.descFactorial_of_lt (Nat.succ_pos r)]; simp
    | succ m' =>
      rw [show Finset.Iic (m' + 1) = insert 0 ((Finset.Iic m').map
          ⟨Nat.succ, Nat.succ_injective⟩) by ext k; cases k <;> simp,
        Finset.sum_insert (by simp), Nat.descFactorial_of_lt (Nat.succ_pos r),
        Nat.cast_zero, mul_zero, zero_add, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk]
      rw [Finset.sum_congr rfl fun k _ ↦ show (((m' + 1).choose (k + 1) : ℝ) * p ^ (k + 1) *
            (1 - p) ^ (m' + 1 - (k + 1))) * ((k + 1).descFactorial (r + 1) : ℝ) =
            (m' + 1 : ℝ) * p * (((m'.choose k : ℝ) * p ^ k * (1 - p) ^ (m' - k)) *
              (k.descFactorial r : ℝ)) from by
          have hch : ((m' + 1).choose (k + 1) : ℝ) * (k + 1 : ℝ) =
              (m' + 1 : ℝ) * (m'.choose k : ℝ) := by
            exact_mod_cast (by linarith [Nat.add_one_mul_choose_eq m' k] :
              (m' + 1).choose (k + 1) * (k + 1) = (m' + 1) * m'.choose k)
          rw [Nat.succ_descFactorial_succ, pow_succ p k, show m' + 1 - (k + 1) = m' - k by omega]
          push_cast
          linear_combination (p ^ k * p * (1 - p) ^ (m' - k) * (k.descFactorial r : ℝ)) * hch,
        ← Finset.mul_sum, ih m', Nat.succ_descFactorial_succ, pow_succ]; push_cast; ring

/-- Exact `r`-th falling-factorial moment of `degree u` under `unitSquareSample V`. -/
theorem integral_descFactorial_degree_unitSquareSample (u : V) (ℓ : ℝ) (r : ℕ) :
    ∫ ω, (((geometricGraph ω ℓ).degree u).descFactorial r : ℝ) ∂unitSquareSample V =
      ((Fintype.card V - 1).descFactorial r : ℝ) *
        ∫ x, unitSquareDiskArea x ℓ ^ r ∂uniformSquareMeasure 1 := by
  rw [integral_comp_degree_unitSquareSample u ℓ (fun k ↦ (k.descFactorial r : ℝ))]
  simp_rw [sum_binomial_descFactorial, integral_const_mul]

/-- Expected degree of a vertex under `unitSquareSample V`: `E[deg u] = (|V| - 1) * p_RG(ℓ)`. -/
theorem integral_degree_unitSquareSample (u : V) (ℓ : ℝ) :
    ∫ ω, ((geometricGraph ω ℓ).degree u : ℝ) ∂unitSquareSample V =
      ((Fintype.card V - 1 : ℕ) : ℝ) * unitSquareLinkProb ℓ := by
  simpa [Nat.descFactorial_one, pow_one, unitSquareLinkProb_def] using
    integral_descFactorial_degree_unitSquareSample u ℓ 1

private lemma two_mul_choose_two_cast (m : ℕ) :
    (2 : ℝ) * (m.choose 2 : ℝ) = (m : ℝ) * ((m - 1 : ℕ) : ℝ) := by
  exact_mod_cast (by rw [Nat.choose_two_right,
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd] : 2 * m.choose 2 = m * (m - 1))

/-- Exact expected edge count: `E[#E] = choose |V| 2 * unitSquareLinkProb ℓ`. -/
theorem integral_card_edgeFinset_unitSquareSample (ℓ : ℝ) :
    ∫ ω, (#(geometricGraph ω ℓ).edgeFinset : ℝ) ∂unitSquareSample V =
      ((Fintype.card V).choose 2 : ℝ) * unitSquareLinkProb ℓ := by
  classical
  simp_rw [show ∀ ω : V → EuclideanSpace ℝ (Fin 2), (#(geometricGraph ω ℓ).edgeFinset : ℝ) =
      (1 / 2 : ℝ) * ∑ u : V, ((geometricGraph ω ℓ).degree u : ℝ) from fun ω ↦ by
        have h := congrArg (Nat.cast (R := ℝ)) (geometricGraph ω ℓ).sum_degrees_eq_twice_card_edges
        push_cast at h; linarith, integral_const_mul]
  rw [integral_finsetSum _ fun u _ ↦
    integrable_comp_geometricGraph (fun G : SimpleGraph V ↦ (G.degree u : ℝ)) ℓ]
  simp_rw [integral_degree_unitSquareSample, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linear_combination -(1 / 2 : ℝ) * unitSquareLinkProb ℓ * two_mul_choose_two_cast (Fintype.card V)

/-- Exact expected average degree: `E[averageDegree] = (|V| - 1) * unitSquareLinkProb ℓ`. -/
theorem integral_averageDegree_unitSquareSample [Nonempty V] (ℓ : ℝ) :
    ∫ ω, (geometricGraph ω ℓ).averageDegree ∂unitSquareSample V =
      ((Fintype.card V : ℝ) - 1) * unitSquareLinkProb ℓ := by
  simp_rw [show ∀ ω : V → EuclideanSpace ℝ (Fin 2), (geometricGraph ω ℓ).averageDegree =
      (2 / (Fintype.card V : ℝ)) * (#(geometricGraph ω ℓ).edgeFinset : ℝ) from fun ω ↦ by
        rw [SimpleGraph.averageDegree_def]; ring,
    integral_const_mul, integral_card_edgeFinset_unitSquareSample]
  have hc := two_mul_choose_two_cast (Fintype.card V)
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one] at hc
  field_simp [Nat.cast_ne_zero.mpr Fintype.card_ne_zero]
  linear_combination unitSquareLinkProb ℓ * hc

private lemma descFactorial_two_cast (m : ℕ) :
    (m.descFactorial 2 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) := by
  cases m <;> [simp; (rw [Nat.descFactorial_succ, Nat.descFactorial_one]; push_cast; ring)]

private lemma descFactorial_three_cast (m : ℕ) :
    (m.descFactorial 3 : ℝ) = (m : ℝ) * ((m : ℝ) - 1) * ((m : ℝ) - 2) := by
  rcases m with _ | _ | m <;> simp [Nat.descFactorial_succ]; ring

private lemma sum_eq_card_mul_of_eq {f : V → ℝ} {c : ℝ}
    (h : ∀ u, f u = c) : ∑ u : V, f u = (Fintype.card V : ℝ) * c := by simp [h]

/-- Exact second moment of vertex degrees under `unitSquareSample V`. -/
theorem integral_sum_degree_sq_unitSquareSample (ℓ : ℝ) :
    ∫ ω, ∑ u : V, ((geometricGraph ω ℓ).degree u : ℝ) ^ 2 ∂unitSquareSample V =
      (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 1) * unitSquareLinkProb ℓ +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) *
          ∫ x, unitSquareDiskArea x ℓ ^ 2 ∂uniformSquareMeasure 1) := by
  classical
  cases isEmpty_or_nonempty V; · simp
  refine (integral_finsetSum _ fun u _ ↦ integrable_comp_geometricGraph
    (fun G : SimpleGraph V ↦ (G.degree u : ℝ) ^ 2) ℓ).trans (sum_eq_card_mul_of_eq fun u ↦ ?_)
  rw [show (fun ω : V → EuclideanSpace ℝ (Fin 2) ↦ ((geometricGraph ω ℓ).degree u : ℝ) ^ 2) =
      fun ω ↦ ((geometricGraph ω ℓ).degree u : ℝ) +
        (((geometricGraph ω ℓ).degree u).descFactorial 2 : ℝ) from
      funext fun _ ↦ by rw [descFactorial_two_cast]; ring,
    integral_add (integrable_comp_geometricGraph (fun G : SimpleGraph V ↦ (G.degree u : ℝ)) ℓ)
      (integrable_comp_geometricGraph
        (fun G : SimpleGraph V ↦ ((G.degree u).descFactorial 2 : ℝ)) ℓ),
    integral_degree_unitSquareSample, integral_descFactorial_degree_unitSquareSample,
    descFactorial_two_cast, Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring

/-- Exact third moment of vertex degrees under `unitSquareSample V`. -/
theorem integral_sum_degree_cube_unitSquareSample (ℓ : ℝ) :
    ∫ ω, ∑ u : V, ((geometricGraph ω ℓ).degree u : ℝ) ^ 3 ∂unitSquareSample V =
      (Fintype.card V : ℝ) * (((Fintype.card V : ℝ) - 1) * unitSquareLinkProb ℓ +
        3 * ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) *
          (∫ x, unitSquareDiskArea x ℓ ^ 2 ∂uniformSquareMeasure 1) +
        ((Fintype.card V : ℝ) - 1) * ((Fintype.card V : ℝ) - 2) * ((Fintype.card V : ℝ) - 3) *
          ∫ x, unitSquareDiskArea x ℓ ^ 3 ∂uniformSquareMeasure 1) := by
  classical
  cases isEmpty_or_nonempty V; · simp
  refine (integral_finsetSum _ fun u _ ↦ integrable_comp_geometricGraph
    (fun G : SimpleGraph V ↦ (G.degree u : ℝ) ^ 3) ℓ).trans (sum_eq_card_mul_of_eq fun u ↦ ?_)
  let μ := unitSquareSample V
  have h1 := integrable_comp_geometricGraph (μ := μ) (fun G : SimpleGraph V ↦ (G.degree u : ℝ)) ℓ
  have h2 := integrable_comp_geometricGraph (μ := μ)
    (fun G : SimpleGraph V ↦ ((G.degree u).descFactorial 2 : ℝ)) ℓ
  have h3 := integrable_comp_geometricGraph (μ := μ)
    (fun G : SimpleGraph V ↦ ((G.degree u).descFactorial 3 : ℝ)) ℓ
  have h12 : Integrable (fun ω : V → EuclideanSpace ℝ (Fin 2) ↦
      ((geometricGraph ω ℓ).degree u : ℝ) +
        3 * (((geometricGraph ω ℓ).degree u).descFactorial 2 : ℝ)) μ := h1.add (h2.const_mul 3)
  rw [show (fun ω : V → EuclideanSpace ℝ (Fin 2) ↦ ((geometricGraph ω ℓ).degree u : ℝ) ^ 3) =
      fun ω ↦ (((geometricGraph ω ℓ).degree u : ℝ) +
        3 * (((geometricGraph ω ℓ).degree u).descFactorial 2 : ℝ)) +
        (((geometricGraph ω ℓ).degree u).descFactorial 3 : ℝ) from
      funext fun _ ↦ by rw [descFactorial_two_cast, descFactorial_three_cast]; ring,
    integral_add h12 h3, integral_add h1 (h2.const_mul 3), integral_const_mul,
    integral_degree_unitSquareSample, integral_descFactorial_degree_unitSquareSample u ℓ 2,
    integral_descFactorial_degree_unitSquareSample u ℓ 3,
    descFactorial_two_cast, descFactorial_three_cast,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]; ring

end MomentsAndBoundary

/-! ### 4. Extremal-degree concentration under `unitSquareSample` -/

section ExtremalConcentration

private lemma measureReal_union_bound {V : Type*} [Fintype V]
    {E : Set (V → EuclideanSpace ℝ (Fin 2))} {Ev : V → Set (V → EuclideanSpace ℝ (Fin 2))} {c : ℝ}
    (hsub : E ⊆ ⋃ v : V, Ev v) (hv : ∀ v, (unitSquareSample V).real (Ev v) ≤ c) :
    (unitSquareSample V).real E ≤ (Fintype.card V : ℝ) * c :=
  ((measureReal_mono hsub).trans (by
    simpa [Finset.mem_univ] using measureReal_biUnion_finset_le (Finset.univ : Finset V) Ev)).trans
    (by simpa [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
      Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) ↦ hv v)

private lemma measureReal_eq_and_mem_square {V : Type*} [Fintype V] (v : V)
    (P : (V → EuclideanSpace ℝ (Fin 2)) → Prop) :
    (unitSquareSample V).real {ω | P ω} =
      (uniformSampleMeasure V (uniformSquareMeasure 1)).real
        {ω | ω v ∈ centeredUnitSquare ∧ P ω} :=
  unitSquareSample_def V ▸ measureReal_congr (by
    filter_upwards [ae_mem_centeredUnitSquare_unitSquareSample V] with ω hω; simp [hω v])

private lemma card_sub_one_cast {V : Type*} [Fintype V] [Nonempty V] :
    ((Fintype.card V - 1 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 1 := by
  rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Union-bound multiplicative Chernoff lower tail for `minDegree`. -/
theorem measureReal_minDegree_le_one_sub_mul_unitSquareSample {V : Type*} [Fintype V] [Nonempty V]
    {ℓ a_lo δ : ℝ} (ha0 : 0 ≤ a_lo)
    (hlo : ∀ x ∈ centeredUnitSquare, a_lo ≤ unitSquareDiskArea x ℓ) (hδ : 0 ≤ δ) :
    (unitSquareSample V).real {ω | ((geometricGraph ω ℓ).minDegree : ℝ) ≤
        (1 - δ) * (((Fintype.card V : ℝ) - 1) * a_lo)} ≤
      (Fintype.card V : ℝ) * Real.exp (-(((Fintype.card V : ℝ) - 1) * a_lo) * δ ^ 2 / 2) := by
  let p_lo : I := ⟨a_lo, ha0, (hlo 0 (by norm_num [centeredUnitSquare])).trans
    (unitSquareDiskArea_le_one 0 ℓ)⟩
  set t : ℝ := (1 - δ) * (((Fintype.card V : ℝ) - 1) * a_lo)
  refine measureReal_union_bound (Ev := fun v ↦ {ω | ((geometricGraph ω ℓ).degree v : ℝ) ≤ t})
    (fun ω hω ↦ by obtain ⟨v, hv⟩ := (geometricGraph ω ℓ).exists_minimal_degree_vertex
                   exact mem_iUnion.mpr ⟨v, by simpa [hv] using hω⟩) fun v ↦ ?_
  rw [measureReal_eq_and_mem_square v]
  have hdom := measureReal_mem_and_degree_le_real_le_of_le_closedBallProb (ι := V)
    (uniformSquareMeasure 1) v ℓ measurableSet_centeredUnitSquare (p_lo := p_lo) hlo t
  rw [uniformSquareMeasure_one_real_centeredUnitSquare, one_mul] at hdom
  refine hdom.trans ?_
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic, show (Nat.cast : ℕ → ℝ) ⁻¹' Iic t =
    {k : ℕ | (k : ℝ) ≤ (1 - δ) * ((p_lo : ℝ) * (Fintype.card V - 1 : ℕ))} by
      ext k; simp only [mem_preimage, mem_Iic, mem_ofPred_eq, t, p_lo, card_sub_one_cast]; ring_nf]
  simpa only [card_sub_one_cast, p_lo, mul_comm] using
    binomial_real_le_one_sub_mul_le_exp (Fintype.card V - 1) p_lo hδ

/-- Union-bound multiplicative Chernoff upper tail for `maxDegree`. -/
theorem measureReal_maxDegree_ge_one_add_mul_unitSquareSample {V : Type*} [Fintype V] [Nonempty V]
    {ℓ a_hi δ : ℝ} (ha0 : 0 ≤ a_hi)
    (hhi : ∀ x ∈ centeredUnitSquare, unitSquareDiskArea x ℓ ≤ a_hi) (hδ : 0 ≤ δ) :
    (unitSquareSample V).real {ω | (1 + δ) * (((Fintype.card V : ℝ) - 1) * a_hi) ≤
        ((geometricGraph ω ℓ).maxDegree : ℝ)} ≤
      (Fintype.card V : ℝ) *
        Real.exp (-(((Fintype.card V : ℝ) - 1) * a_hi) * δ ^ 2 / (2 + 2 * δ / 3)) := by
  rcases le_or_gt a_hi 1 with ha1 | ha1
  · let p_hi : I := ⟨a_hi, ha0, ha1⟩; set t : ℝ := (1 + δ) * (((Fintype.card V : ℝ) - 1) * a_hi)
    refine measureReal_union_bound (Ev := fun v ↦ {ω | t ≤ ((geometricGraph ω ℓ).degree v : ℝ)})
      (fun ω hω ↦ by obtain ⟨v, hv⟩ := (geometricGraph ω ℓ).exists_maximal_degree_vertex
                     exact mem_iUnion.mpr ⟨v, by simpa [hv] using hω⟩) fun v ↦ ?_
    rw [measureReal_eq_and_mem_square v]
    have hdom := measureReal_mem_and_degree_ge_real_le_of_closedBallProb_le (ι := V)
      (uniformSquareMeasure 1) v ℓ measurableSet_centeredUnitSquare (p_hi := p_hi) hhi t
    rw [uniformSquareMeasure_one_real_centeredUnitSquare, one_mul] at hdom
    refine hdom.trans ?_
    rw [map_measureReal_apply (by fun_prop) measurableSet_Ici, show (Nat.cast : ℕ → ℝ) ⁻¹' Ici t =
      {k : ℕ | (1 + δ) * ((p_hi : ℝ) * (Fintype.card V - 1 : ℕ)) ≤ (k : ℝ)} by
        ext k; simp only [mem_preimage, mem_Ici, mem_ofPred_eq, t, p_hi, card_sub_one_cast]
        ring_nf]
    simpa only [card_sub_one_cast, p_hi, mul_comm] using
      binomial_real_ge_one_add_mul_le_exp (Fintype.card V - 1) p_hi hδ
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Fintype.card_pos (α := V))) with hc1 | hc2
    · rw [← hc1]; simp
    · rw [show {ω : V → EuclideanSpace ℝ (Fin 2) | (1 + δ) * (((Fintype.card V : ℝ) - 1) * a_hi) ≤
          ((geometricGraph ω ℓ).maxDegree : ℝ)} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
        obtain ⟨v, hv⟩ := (geometricGraph ω ℓ).exists_maximal_degree_vertex
        have hlt : ((geometricGraph ω ℓ).maxDegree : ℝ) ≤ (Fintype.card V : ℝ) - 1 := by
          rw [hv, ← card_sub_one_cast]
          exact Nat.cast_le.mpr (Nat.le_sub_one_of_lt ((geometricGraph ω ℓ).degree_lt_card_verts v))
        have : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hc2
        nlinarith [show (Fintype.card V : ℝ) - 1 < ((Fintype.card V : ℝ) - 1) * a_hi by nlinarith],
        measureReal_empty]; positivity

private lemma nonneg_pow_mul_real {n : ℕ} {s : Set (Fin n → EuclideanSpace ℝ (Fin 2))} (k : ℕ) :
    0 ≤ (n : ℝ) ^ k * (unitSquareSample (Fin n)).real s :=
  mul_nonneg (by positivity) measureReal_nonneg

/-- Under super-logarithmic average degree $n p_{\mathrm{RG}}(\ell_n) / \log n \to \infty$,
$n^k P(\delta(G_n) < \frac{1}{12}(n - 1)p_{\mathrm{RG}}(\ell_n)) \to 0$ for every `k : ℕ`. -/
theorem tendsto_pow_mul_measureReal_minDegree_lt_div_twelve {ℓ : ℕ → ℝ}
    (hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * unitSquareLinkProb (ℓ n) / Real.log (n : ℝ))
      atTop atTop) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (unitSquareSample (Fin n)).real
      {ω | ((geometricGraph ω (ℓ n)).minDegree : ℝ) <
        (1 / 12 : ℝ) * ((n : ℝ) - 1) * unitSquareLinkProb (ℓ n)}) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ nonneg_pow_mul_real k) ?_
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hlog.eventually_ge_atTop (96 * ((k : ℝ) + 2)), eventually_ge_atTop 3] with n hn h3
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hch := measureReal_minDegree_le_one_sub_mul_unitSquareSample (V := Fin n) (ℓ := ℓ n)
    (a_lo := (1 / 6 : ℝ) * unitSquareLinkProb (ℓ n)) (δ := 1 / 2)
    (by positivity [unitSquareLinkProb_nonneg (ℓ n)])
    (fun x hx ↦ div_six_unitSquareLinkProb_le_unitSquareDiskArea hx (ℓ n)) (by norm_num)
  simp only [Fintype.card_fin] at hch
  have hprob := (measureReal_mono (s₁ := {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
    ((geometricGraph ω (ℓ n)).minDegree : ℝ) <
      (1 / 12 : ℝ) * ((n : ℝ) - 1) * unitSquareLinkProb (ℓ n)})
    (fun _ hω ↦ by dsimp at hω ⊢; linarith)).trans hch
  have := (le_div_iff₀ hlog_pos).mp hn; have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h3
  have hexp : -(((n : ℝ) - 1) * ((1 / 6 : ℝ) * unitSquareLinkProb (ℓ n))) * (1 / 2 : ℝ) ^ 2 / 2 ≤
      -((k : ℝ) + 2) * Real.log (n : ℝ) := by nlinarith [unitSquareLinkProb_nonneg (ℓ n)]
  refine (mul_le_mul_of_nonneg_left (hprob.trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr hexp) (Nat.cast_nonneg n))) (by positivity)).trans_eq ?_
  rw [show -((k : ℝ) + 2) * Real.log (n : ℝ) = Real.log (((n : ℝ) ^ (k + 2))⁻¹) by
      rw [Real.log_inv, Real.log_pow]; push_cast; ring,
    Real.exp_log (inv_pos.mpr (pow_pos hn_pos _))]
  dsimp; field_simp [hn_pos.ne']; ring

/-- Under super-logarithmic average degree, $n^k P(\delta(G_n) = 0) \to 0$ for every `k : ℕ`. -/
theorem tendsto_pow_mul_measureReal_minDegree_eq_zero {ℓ : ℕ → ℝ}
    (hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * unitSquareLinkProb (ℓ n) / Real.log (n : ℝ))
      atTop atTop) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (unitSquareSample (Fin n)).real
      {ω | (geometricGraph ω (ℓ n)).minDegree = 0}) atTop (nhds 0) := by
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ nonneg_pow_mul_real k) ?_
    (tendsto_pow_mul_measureReal_minDegree_lt_div_twelve hlog k)
  filter_upwards [hlog.eventually_ge_atTop 1, eventually_ge_atTop 2] with n hn h2
  have hlp : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hp : 0 < unitSquareLinkProb (ℓ n) :=
    pos_of_mul_pos_right (lt_of_lt_of_le hlp (by linarith [(le_div_iff₀ hlp).mp hn]))
      (Nat.cast_nonneg n)
  have : (0 : ℝ) < (n : ℝ) - 1 := by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast h2]
  exact mul_le_mul_of_nonneg_left (measureReal_mono fun ω hω ↦ by
    simp only [mem_ofPred_eq] at hω ⊢; rw [hω, Nat.cast_zero]; positivity) (by positivity)

/-- Under super-logarithmic average degree, $P(\delta(G_n) \ge 1) \to 1$. -/
theorem tendsto_measureReal_one_le_minDegree {ℓ : ℕ → ℝ}
    (hlog : Tendsto (fun n : ℕ ↦ (n : ℝ) * unitSquareLinkProb (ℓ n) / Real.log (n : ℝ))
      atTop atTop) :
    Tendsto (fun n : ℕ ↦ (unitSquareSample (Fin n)).real
      {ω | 1 ≤ (geometricGraph ω (ℓ n)).minDegree}) atTop (nhds 1) := by
  classical
  have h0 : Tendsto (fun n : ℕ ↦ (unitSquareSample (Fin n)).real
      {ω | (geometricGraph ω (ℓ n)).minDegree = 0}) atTop (nhds 0) := by
    simpa using tendsto_pow_mul_measureReal_minDegree_eq_zero hlog 0
  have hsub : Tendsto (fun n : ℕ ↦ 1 - (unitSquareSample (Fin n)).real
      {ω | (geometricGraph ω (ℓ n)).minDegree = 0}) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub h0
  refine hsub.congr fun n ↦ ?_
  have hm : MeasurableSet {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
      (geometricGraph ω (ℓ n)).minDegree = 0} := (measurableSet_singleton 0).preimage
    (measurable_comp_geometricGraph (fun G : SimpleGraph (Fin n) ↦ G.minDegree) (ℓ n))
  rw [← probReal_compl_eq_one_sub hm]; congr 1; ext ω; simp; omega

/-- In the near-diagonal regime, $n^k P(\delta(G_n) < (1 - \varepsilon)(n - 1)) \to 0$. -/
theorem tendsto_pow_mul_measureReal_minDegree_lt_of_near_diagonal {ℓ : ℕ → ℝ}
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, Real.sqrt 2 - ε ≤ ℓ n) {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) ^ k * (unitSquareSample (Fin n)).real
      {ω | ((geometricGraph ω (ℓ n)).minDegree : ℝ) < (1 - ε) * ((n : ℝ) - 1)}) atTop (nhds 0) := by
  rcases le_or_gt 1 ε with hε1 | hε1
  · refine tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; simp [
      show {ω : Fin n → EuclideanSpace ℝ (Fin 2) | ((geometricGraph ω (ℓ n)).minDegree : ℝ) <
          (1 - ε) * ((n : ℝ) - 1)} = ∅ by
        ext ω; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_lt]
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans
          (Nat.cast_nonneg _)])
  · let a_lo : ℝ := 1 - ε / 2; have ha_pos : 0 < a_lo := by dsimp [a_lo]; linarith
    let c : ℝ := a_lo * (ε / 2) ^ 2 / 2; have hc : 0 < c := by dsimp [c]; positivity
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (k + 1) * Real.exp (-c * ((n : ℝ) - 1)))
        atTop (nhds 0) := by
      have h3 := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop hc)).const_mul
        (Real.exp c / c ^ (k + 1))
      rw [mul_zero] at h3; refine h3.congr fun n ↦ ?_; dsimp only [Function.comp_apply]
      rw [show -c * ((n : ℝ) - 1) = c + -(c * (n : ℝ)) by ring, Real.exp_add, mul_pow]
      field_simp [(pow_pos hc (k + 1)).ne']
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ nonneg_pow_mul_real k) ?_ hlim
    filter_upwards [eventually_sq_min_of_near_diagonal hℓ hε,
      eventually_ge_atTop 1] with n ⟨h0, hsq⟩ h1
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have hch := measureReal_minDegree_le_one_sub_mul_unitSquareSample (V := Fin n) (ℓ := ℓ n)
      (a_lo := a_lo) (δ := ε / 2) ha_pos.le
      (fun x hx ↦ hsq.trans (unitSquareDiskArea_ge_sq_div_sqrt_two hx h0)) (by linarith)
    simp only [Fintype.card_fin] at hch; have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
    have hprob := (measureReal_mono (s₁ := {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
        ((geometricGraph ω (ℓ n)).minDegree : ℝ) < (1 - ε) * ((n : ℝ) - 1)})
      (fun _ hω ↦ by dsimp [a_lo] at hω ⊢; nlinarith [sq_nonneg ε])).trans hch
    rw [show -(((n : ℝ) - 1) * a_lo) * (ε / 2) ^ 2 / 2 = -c * ((n : ℝ) - 1) by
      dsimp [c]; ring] at hprob
    exact (mul_le_mul_of_nonneg_left hprob (by positivity)).trans_eq (by rw [pow_succ]; ring)

private lemma minDegree_le_averageDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : (G.minDegree : ℝ) ≤ G.averageDegree := by
  rw [SimpleGraph.averageDegree_eq_sum_degrees_div, le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] :
    (G.minDegree : ℝ) * (Fintype.card V : ℝ) = _).trans_le
    (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree v))

private lemma averageDegree_le_maxDegree {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.averageDegree ≤ (G.maxDegree : ℝ) := by
  rw [SimpleGraph.averageDegree_eq_sum_degrees_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact (Finset.sum_le_sum fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v)).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm])

private lemma integral_averageDegree_fin {n : ℕ} (hn : 1 ≤ n) (r : ℝ) :
    ∫ ω, (geometricGraph ω r).averageDegree ∂unitSquareSample (Fin n) =
      ((n : ℝ) - 1) * unitSquareLinkProb r := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  simpa using integral_averageDegree_unitSquareSample (V := Fin n) r

/-- In the near-diagonal regime, $\mathbb{E}[\Delta(G_n)] / \mathbb{E}[\bar{d}(G_n)] \to 1$. -/
theorem tendsto_integral_maxDegree_div_averageDegree_of_near_diagonal {ℓ : ℕ → ℝ}
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, Real.sqrt 2 - ε ≤ ℓ n) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, ((geometricGraph ω (ℓ n)).maxDegree : ℝ) ∂unitSquareSample (Fin n)) /
        (∫ ω, (geometricGraph ω (ℓ n)).averageDegree ∂unitSquareSample (Fin n)))
      atTop (nhds 1) := by
  classical
  have hp := tendsto_unitSquareLinkProb_one_of_near_diagonal hℓ
  have hev := (hp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).and
    (eventually_ge_atTop 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hp.inv₀ one_ne_zero) ?_ ?_
  · filter_upwards [hev] with n ⟨hpn, h2⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    have hpos : 0 < ∫ ω, (geometricGraph ω (ℓ n)).averageDegree ∂unitSquareSample (Fin n) := by
      rw [integral_averageDegree_fin (by omega)]; exact mul_pos (by linarith) (by linarith [hpn])
    rw [le_div_iff₀ hpos, one_mul]
    exact integral_mono
      (integrable_comp_geometricGraph (fun G : SimpleGraph (Fin n) ↦ G.averageDegree) (ℓ n))
      (integrable_comp_geometricGraph (fun G : SimpleGraph (Fin n) ↦ (G.maxDegree : ℝ)) (ℓ n))
      fun _ ↦ averageDegree_le_maxDegree _
  · filter_upwards [hev] with n ⟨hpn, h2⟩
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
    have hpn_pos : 0 < unitSquareLinkProb (ℓ n) := by linarith
    rw [integral_averageDegree_fin (by omega), div_le_iff₀ (mul_pos (by linarith) hpn_pos)]
    refine (integral_mono
      (integrable_comp_geometricGraph (fun G : SimpleGraph (Fin n) ↦ (G.maxDegree : ℝ)) (ℓ n))
      (integrable_const ((n : ℝ) - 1)) fun ω ↦ by
        obtain ⟨v, hv⟩ := (geometricGraph ω (ℓ n)).exists_maximal_degree_vertex; rw [hv]
        have h := Nat.cast_le (α := ℝ).mpr (Nat.le_sub_one_of_lt
          (by simpa using (geometricGraph ω (ℓ n)).degree_lt_card_verts v))
        rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h).trans_eq
      (by simp only [integral_const, probReal_univ, one_smul]; field_simp [hpn_pos.ne'])

/-- In the near-diagonal regime, $\mathbb{E}[\delta(G_n)] / \mathbb{E}[\bar{d}(G_n)] \to 1$. -/
theorem tendsto_integral_minDegree_div_averageDegree_of_near_diagonal {ℓ : ℕ → ℝ}
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, Real.sqrt 2 - ε ≤ ℓ n) :
    Tendsto (fun n : ℕ ↦
      (∫ ω, ((geometricGraph ω (ℓ n)).minDegree : ℝ) ∂unitSquareSample (Fin n)) /
        (∫ ω, (geometricGraph ω (ℓ n)).averageDegree ∂unitSquareSample (Fin n)))
      atTop (nhds 1) := by
  classical
  have hp := tendsto_unitSquareLinkProb_one_of_near_diagonal hℓ
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := min (ε / 2) (1 / 2); have hδ0 : 0 < δ := lt_min (by linarith) (by norm_num)
  have htail : Tendsto (fun n : ℕ ↦ (unitSquareSample (Fin n)).real
      {ω | ((geometricGraph ω (ℓ n)).minDegree : ℝ) < (1 - δ) * ((n : ℝ) - 1)})
      atTop (nhds 0) := by
    simpa using tendsto_pow_mul_measureReal_minDegree_lt_of_near_diagonal hℓ hδ0 0
  filter_upwards [hp.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    htail.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 2)),
    eventually_ge_atTop 2] with n hpn htn h2
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩; have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
  let μ := unitSquareSample (Fin n)
  let G (ω : Fin n → EuclideanSpace ℝ (Fin 2)) := geometricGraph ω (ℓ n)
  have havg : ∫ ω, (G ω).averageDegree ∂μ = ((n : ℝ) - 1) * unitSquareLinkProb (ℓ n) :=
    integral_averageDegree_fin (by omega : 1 ≤ n) (ℓ n)
  have hdpos : 0 < ∫ ω, (G ω).averageDegree ∂μ := by
    rw [havg]; exact mul_pos (by linarith) (by linarith [hpn])
  have hi_min : Integrable (fun ω ↦ ((G ω).minDegree : ℝ)) μ :=
    integrable_comp_geometricGraph (fun H : SimpleGraph (Fin n) ↦ (H.minDegree : ℝ)) (ℓ n)
  have hle1 : (∫ ω, ((G ω).minDegree : ℝ) ∂μ) / (∫ ω, (G ω).averageDegree ∂μ) ≤ 1 :=
    (div_le_one hdpos).mpr <| integral_mono hi_min
      (integrable_comp_geometricGraph (fun H : SimpleGraph (Fin n) ↦ H.averageDegree) (ℓ n))
      fun _ ↦ minDegree_le_averageDegree _
  let bad := {ω : Fin n → EuclideanSpace ℝ (Fin 2) |
    ((G ω).minDegree : ℝ) < (1 - δ) * ((n : ℝ) - 1)}
  have hbm : MeasurableSet bad := measurableSet_lt
    (measurable_comp_geometricGraph (fun H : SimpleGraph (Fin n) ↦ (H.minDegree : ℝ)) (ℓ n))
    measurable_const
  have hmg : (1 - δ) * ((n : ℝ) - 1) * μ.real badᶜ ≤ ∫ ω, ((G ω).minDegree : ℝ) ∂μ := by
    rw [mul_comm _ (μ.real badᶜ), ← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrableOn_const (by simp)) hi_min.integrableOn hbm.compl
      fun _ hω ↦ not_lt.mp hω).trans (setIntegral_le_integral hi_min
        (ae_of_all _ fun _ ↦ Nat.cast_nonneg _))
  have hdle : ∫ ω, (G ω).averageDegree ∂μ ≤ (n : ℝ) - 1 := by
    rw [havg]; nlinarith [unitSquareLinkProb_le_one (ℓ n)]
  have hge : (1 - δ) * μ.real badᶜ ≤
      (∫ ω, ((G ω).minDegree : ℝ) ∂μ) / (∫ ω, (G ω).averageDegree ∂μ) :=
    (le_div_iff₀ hdpos).mpr <| (mul_le_mul_of_nonneg_left hdle
      (mul_nonneg (by linarith [min_le_right (ε / 2) (1 / 2)]) measureReal_nonneg)).trans
      (by linarith [hmg])
  have hlow : 1 - ε < (1 - δ) * μ.real badᶜ := by
    rw [probReal_compl_eq_one_sub hbm]; have : μ.real bad < ε / 2 := htn
    nlinarith [min_le_left (ε / 2) (1 / 2), min_le_right (ε / 2) (1 / 2),
      measureReal_nonneg (μ := μ) (s := bad)]
  change dist ((∫ ω, ((G ω).minDegree : ℝ) ∂μ) / (∫ ω, (G ω).averageDegree ∂μ)) 1 < ε
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith

/-- In the near-diagonal regime,
$(\mathbb{E}[\Delta(G_n)] + \mathbb{E}[\delta(G_n)]) / (2\,\mathbb{E}[\bar{d}(G_n)]) \to 1$. -/
theorem tendsto_integral_max_add_min_div_two_averageDegree_of_near_diagonal {ℓ : ℕ → ℝ}
    (hℓ : ∀ ε > 0, ∀ᶠ n in atTop, Real.sqrt 2 - ε ≤ ℓ n) :
    Tendsto (fun n : ℕ ↦
      ((∫ ω, ((geometricGraph ω (ℓ n)).maxDegree : ℝ) ∂unitSquareSample (Fin n)) +
        (∫ ω, ((geometricGraph ω (ℓ n)).minDegree : ℝ) ∂unitSquareSample (Fin n))) /
        (2 * ∫ ω, (geometricGraph ω (ℓ n)).averageDegree ∂unitSquareSample (Fin n)))
      atTop (nhds 1) := by
  have h := ((tendsto_integral_maxDegree_div_averageDegree_of_near_diagonal hℓ).add
    (tendsto_integral_minDegree_div_averageDegree_of_near_diagonal hℓ)).div_const 2
  rw [show ((1 : ℝ) + 1) / 2 = 1 by norm_num] at h; exact h.congr fun n ↦ by ring

end ExtremalConcentration

/-! ### 5. Concrete `[Nontrivial]` witness -/

section Witness

/-- Concrete `[Nontrivial]` witness: at threshold `ℓ = 1/2`, the unit-square link probability
lies strictly inside `(0, 1)` (in fact in `[π/16, π/4]`). -/
theorem unitSquareLinkProb_half_mem_Ioo :
    0 < unitSquareLinkProb (1 / 2) ∧ unitSquareLinkProb (1 / 2) < 1 :=
  ⟨unitSquareLinkProb_pos (by norm_num), by
    linarith [unitSquareLinkProb_le_pi_mul_sq (ℓ := 1 / 2) (by norm_num), Real.pi_lt_four]⟩

end Witness

end ProbabilityTheory
