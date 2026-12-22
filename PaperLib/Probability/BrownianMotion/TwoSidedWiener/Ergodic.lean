module

public import PaperLib.Analysis.LectureErgodicTransformations.Mixing
public import PaperLib.Dynamics.Birkhoff.FlowErgodic.Basic
public import PaperLib.Probability.BrownianMotion.TwoSidedWiener.OrnsteinUhlenbeck

import PaperLib.Dynamics.Birkhoff.FlowErgodic.ErgodicTheorem
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Strong Mixing, Stationary Gaussian Law, and Ergodic Tempered Wiener Space

This module establishes the ergodic and distributional properties of the two-sided Wiener shift
flow and the stationary Ornstein–Uhlenbeck process, culminating in the full-measure
shift-invariant ergodic tempered path space `PaperLib.ProbabilityTheory.ErgodicTemperedWienerPath`:

1. **Strong mixing and semiflow ergodicity
   (`PaperLib.ProbabilityTheory.isStronglyMixing_wienerShift`,
   `PaperLib.ProbabilityTheory.isErgodicSemiflow_wienerShift`)**: for every `t ≠ 0`, `wienerShift t`
   is strongly mixing (hence ergodic) with respect to `twoSidedWienerMeasure`, proved via the
   generating set-semiring of finite-dimensional cylinder preimages and exact independence of
   disjoint Gaussian increments; `wienerShift 0` is not ergodic (`not_ergodic_wienerShift_zero`);
   and strong mixing and forward/backward semiflow ergodicity descend to `temperedWienerShift` on
   `(TemperedWienerPath, temperedWienerMeasure)`.
2. **Stationary Gaussian law and $L^1$ moments of `ouVar`
   (`PaperLib.ProbabilityTheory.hasLaw_ouVar_temperedWienerMeasure`,
   `PaperLib.ProbabilityTheory.integral_abs_ouVar`)**:
   pathwise summation-by-parts approximation of `ouVar` by centered Gaussian increment sums shows
   `HasLaw ouVar (gaussianReal 0 (1 / 2)) temperedWienerMeasure`, yielding `Integrable ouVar`,
   `∫ ω, ouVar ω = 0`, and `∫ ω, |ouVar ω| = 1 / √π`.
3. **Full-measure shift-invariant ergodic tempered Wiener space
   (`PaperLib.ProbabilityTheory.ergodicTemperedWienerSet`,
   `PaperLib.ProbabilityTheory.ErgodicTemperedWienerPath`)**:
   the Borel measurable strictly shift-invariant subset of tempered paths satisfying
   `(∫ s in 0..t, |ouVar (temperedWienerShift s ω)|) / t → 1 / √π` as `t → ±∞` has full measure
   `1` under `temperedWienerMeasure` (by the continuous-time Birkhoff pointwise ergodic theorem
   applied to the forward and backward ergodic semiflows), excludes `0`
   (`zero_notMem_ergodicTemperedWienerSet`), and carries the restricted probability measure
   `ergodicTemperedWienerMeasure`, jointly continuous strongly mixing flow
   `ergodicTemperedWienerShift`, and stationary Ornstein–Uhlenbeck observable `ergodicOuVar`.

## Main declarations

* `wienerShift_iterate`, `temperedWienerShift_iterate`, `isStronglyMixing_wienerShift`,
  `ergodic_wienerShift`, `not_ergodic_wienerShift_zero`, `isErgodicSemiflow_wienerShift`,
  `isStronglyMixing_temperedWienerShift`, `ergodic_temperedWienerShift`,
  `isErgodicSemiflow_temperedWienerShift`, `isErgodicSemiflow_temperedWienerShift_neg`.
* `hasLaw_ouVar_temperedWienerMeasure`, `integrable_ouVar`, `integrable_abs_ouVar`,
  `integral_ouVar`, `integral_abs_ouVar`.
* `ergodicTemperedWienerSet`, `ergodicTemperedWienerSet_def`, `mem_ergodicTemperedWienerSet_iff`,
  `measurableSet_ergodicTemperedWienerSet`, `temperedWienerShift_mem_ergodicTemperedWienerSet`,
  `image_temperedWienerShift_ergodicTemperedWienerSet`, `ae_mem_ergodicTemperedWienerSet`,
  `temperedWienerMeasure_ergodicTemperedWienerSet`, `zero_notMem_ergodicTemperedWienerSet`.
* `ErgodicTemperedWienerPath`, `ErgodicTemperedWienerPath.ext`,
  `ErgodicTemperedWienerPath.coe_apply`, `ErgodicTemperedWienerPath.map_zero`,
  `ErgodicTemperedWienerPath.continuous_val`, `ErgodicTemperedWienerPath.measurable_val`,
  `ErgodicTemperedWienerPath.measurableEmbedding_val`, `ergodicTemperedWienerMeasure`,
  `ergodicTemperedWienerMeasure_def`, `ergodicTemperedWienerShift`,
  `ergodicTemperedWienerShift_def`, `ergodicTemperedWienerShift_apply`,
  `ergodicTemperedWienerShift_zero`, `ergodicTemperedWienerShift_add`,
  `ergodicTemperedWienerShift_iterate`, `continuous_ergodicTemperedWienerShift_uncurry`,
  `measurable_ergodicTemperedWienerShift_uncurry`, `measurable_ergodicTemperedWienerShift`,
  `measurePreserving_ergodicTemperedWienerShift`, `isStronglyMixing_ergodicTemperedWienerShift`,
  `ergodic_ergodicTemperedWienerShift`, `isErgodicSemiflow_ergodicTemperedWienerShift`.
* `ergodicOuVar`, `ergodicOuVar_def`, `measurable_ergodicOuVar`, `hasLaw_ergodicOuVar`,
  `continuous_ergodicOuVar_shift`, `ergodicOuVar_shift_sub_add_integral`,
  `tendsto_exp_neg_mul_abs_ergodicOuVar_shift_atTop`,
  `tendsto_exp_mul_abs_ergodicOuVar_shift_atBot`,
  `tendsto_integral_abs_ergodicOuVar_div_atTop`, `tendsto_integral_abs_ergodicOuVar_div_atBot`,
  `tendsto_integral_ergodicOuVar_div_atTop`, `tendsto_integral_ergodicOuVar_div_atBot`,
  `integrableOn_exp_add_ergodicOuVar_Iic`, `tendsto_exp_neg_mul_integral_exp_ergodicOuVar_atTop`.

## References

* Anhui Gu, Yangrong Li, *Sufficient Criteria for Existence of Pullback Attractors for
  Stochastic Lattice Dynamical Systems with Deterministic Non-autonomous Terms*, arXiv:1404.0488
  (2014) (source licensed under CC BY 3.0).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Strong Mixing and Semiflow Ergodicity of the Two-Sided Wiener Shift -/

/-- The `n`-th iterate of `wienerShift t` equals `wienerShift ((n : ℝ) * t)`. -/
@[simp]
theorem wienerShift_iterate (t : ℝ) (n : ℕ) :
    (wienerShift t)^[n] = wienerShift ((n : ℝ) * t) := by
  induction n with
  | zero => ext ω s; simp
  | succ n ih =>
    ext ω s
    rw [Function.iterate_succ_apply', ih, ← wienerShift_add]
    congr 2; push_cast; ring

/-- The `n`-th iterate of `temperedWienerShift t` equals `temperedWienerShift ((n : ℝ) * t)`. -/
@[simp]
theorem temperedWienerShift_iterate (t : ℝ) (n : ℕ) :
    (temperedWienerShift t)^[n] = temperedWienerShift ((n : ℝ) * t) := by
  induction n with
  | zero => ext ω s; simp
  | succ n ih =>
    ext ω s
    rw [Function.iterate_succ_apply', ih, ← temperedWienerShift_add]
    congr 2; push_cast; ring

private def wienerPathCylinders : Set (Set TwoSidedWienerPath) :=
  (Set.preimage fun ω : TwoSidedWienerPath ↦ (ω : ℝ → ℝ)) ''
    MeasureTheory.measurableCylinders (fun _ : ℝ ↦ ℝ)

private lemma isSetRing_wienerPathCylinders : IsSetRing wienerPathCylinders where
  empty_mem := ⟨∅, empty_mem_measurableCylinders _, Set.preimage_empty⟩
  union_mem := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A ∪ B, union_mem_measurableCylinders hA hB, Set.preimage_union⟩
  sdiff_mem := by
    rintro _ _ ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
    exact ⟨A \ B, sdiff_mem_measurableCylinders hA hB, rfl⟩

private lemma univ_mem_wienerPathCylinders : Set.univ ∈ wienerPathCylinders :=
  ⟨Set.univ, univ_mem_measurableCylinders _, Set.preimage_univ⟩

private lemma measurableSpace_eq_generateFrom_wienerPathCylinders :
    (inferInstance : MeasurableSpace TwoSidedWienerPath) =
      MeasurableSpace.generateFrom wienerPathCylinders := by
  have hm_coe : Measurable (fun ω : TwoSidedWienerPath ↦ (ω : ℝ → ℝ)) :=
    measurable_pi_iff.mpr measurable_twoSidedWienerPath_eval
  refine le_antisymm ?_ ?_
  · have hm_coe_gen :
        @Measurable TwoSidedWienerPath (ℝ → ℝ)
          (MeasurableSpace.generateFrom wienerPathCylinders) MeasurableSpace.pi
          (fun ω ↦ (ω : ℝ → ℝ)) := by
      rw [← generateFrom_measurableCylinders]
      exact @measurable_generateFrom TwoSidedWienerPath (ℝ → ℝ)
        (MeasurableSpace.generateFrom wienerPathCylinders) _ _ fun A hA ↦
        MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩
    have hm_id :
        @Measurable TwoSidedWienerPath TwoSidedWienerPath
          (MeasurableSpace.generateFrom wienerPathCylinders) inferInstance id := by
      rw [@TwoSidedWienerPath.measurable_iff_eval TwoSidedWienerPath
        (MeasurableSpace.generateFrom wienerPathCylinders) id]
      exact fun t _ hB ↦ hm_coe_gen (measurable_pi_apply t hB)
    exact fun s hs ↦ hm_id hs
  · refine MeasurableSpace.generateFrom_le ?_
    rintro _ ⟨A, hA, rfl⟩
    exact hm_coe (MeasurableSet.of_mem_measurableCylinders hA)

private lemma hasGaussianLaw_shifted_restrict_pair (I J : Finset ℝ) (u : ℝ) :
    HasGaussianLaw
      (fun ω : TwoSidedWienerPath ↦ (fun i : I ↦ ω (i.val + u) - ω u, fun j : J ↦ ω j.val))
      twoSidedWienerMeasure := by
  classical
  let F : Finset ℝ := I.image (· + u) ∪ {u} ∪ J
  have hi_mem (i : I) : i.val + u ∈ F :=
    Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.property))
  have hu_mem : u ∈ F :=
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self u))
  have hj_mem (j : J) : j.val ∈ F := Finset.mem_union_right _ j.property
  let L : (F → ℝ) →L[ℝ] (I → ℝ) × (J → ℝ) :=
    { toFun z := (fun i : I ↦ z ⟨i.val + u, hi_mem i⟩ - z ⟨u, hu_mem⟩,
        fun j : J ↦ z ⟨j.val, hj_mem j⟩)
      map_add' z w := by ext i <;> simp [sub_add_sub_comm]
      map_smul' c z := by ext i <;> simp [mul_sub]
      cont := by fun_prop }
  exact (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw F).map_fun L

private lemma covariance_shift_eval_eq_zero_of_lt {i j u : ℝ} (h : |i| + |j| < |u|) :
    cov[fun ω : TwoSidedWienerPath ↦ ω (i + u) - ω u,
      fun ω : TwoSidedWienerPath ↦ ω j; twoSidedWienerMeasure] = 0 := by
  have hm (r : ℝ) : MemLp (fun ω : TwoSidedWienerPath ↦ ω r) 2 twoSidedWienerMeasure :=
    (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval r).memLp_two
  rw [covariance_fun_sub_left (hm (i + u)) (hm u) (hm j),
    covariance_eval_twoSidedWienerMeasure, covariance_eval_twoSidedWienerMeasure]
  have hu0 : u ≠ 0 := by
    rintro rfl; linarith [abs_nonneg i, abs_nonneg j, (abs_zero : |(0 : ℝ)| = 0)]
  rcases lt_or_gt_of_ne hu0 with hu | hu
  · have habs_u : |u| = -u := abs_of_neg hu
    have h1 : i + u ≤ 0 := by linarith [le_abs_self i, abs_nonneg j]
    have h2 : i + u - j ≤ 0 := by linarith [le_abs_self i, neg_le_abs j]
    have h3 : u - j ≤ 0 := by linarith [neg_le_abs j, abs_nonneg i]
    rw [abs_of_nonpos h1, abs_of_nonpos hu.le, abs_of_nonpos h2, abs_of_nonpos h3]
    ring
  · have habs_u : |u| = u := abs_of_pos hu
    have h1 : 0 ≤ i + u := by linarith [neg_le_abs i, abs_nonneg j]
    have h2 : 0 ≤ i + u - j := by linarith [neg_le_abs i, le_abs_self j]
    have h3 : 0 ≤ u - j := by linarith [le_abs_self j, abs_nonneg i]
    rw [abs_of_nonneg h1, abs_of_nonneg hu.le, abs_of_nonneg h2, abs_of_nonneg h3]
    ring

private lemma indepFun_shifted_restrict_of_lt {I J : Finset ℝ} {u : ℝ}
    (hu : ∀ i ∈ I, ∀ j ∈ J, |i| + |j| < |u|) :
    IndepFun (fun (ω : TwoSidedWienerPath) (i : I) ↦ ω (i.val + u) - ω u)
      (fun (ω : TwoSidedWienerPath) (j : J) ↦ ω j.val) twoSidedWienerMeasure :=
  (hasGaussianLaw_shifted_restrict_pair I J u).indepFun_of_covariance_eval fun i j ↦
    covariance_shift_eval_eq_zero_of_lt (hu i.val i.property j.val j.property)

/-- **Strong mixing of the two-sided Wiener shift**: for every `t ≠ 0`, `wienerShift t` is
strongly mixing with respect to `twoSidedWienerMeasure`. -/
theorem isStronglyMixing_wienerShift {t : ℝ} (ht : t ≠ 0) :
    MeasureTheory.IsStronglyMixing (wienerShift t) twoSidedWienerMeasure := by
  refine MeasureTheory.IsStronglyMixing.of_generateFrom_isSetSemiring
    (measurePreserving_wienerShift t) isSetRing_wienerPathCylinders.isSetSemiring
    ⟨{Set.univ}, Set.countable_singleton _, Set.singleton_subset_iff.mpr
      univ_mem_wienerPathCylinders, by simp⟩
    measurableSpace_eq_generateFrom_wienerPathCylinders ?_
  rintro A B ⟨A₀, hA₀, rfl⟩ ⟨B₀, hB₀, rfl⟩
  rw [mem_measurableCylinders] at hA₀ hB₀
  rcases hA₀ with ⟨I, S, hS, rfl⟩
  rcases hB₀ with ⟨J, T, hT, rfl⟩
  let A_set : Set TwoSidedWienerPath :=
    (fun ω : TwoSidedWienerPath ↦ (ω : ℝ → ℝ)) ⁻¹' cylinder I S
  let B_set : Set TwoSidedWienerPath :=
    (fun ω : TwoSidedWienerPath ↦ (ω : ℝ → ℝ)) ⁻¹' cylinder J T
  have hA_meas : MeasurableSet A_set :=
    (measurable_pi_iff.mpr measurable_twoSidedWienerPath_eval) hS.cylinder
  let M : ℝ := (∑ i ∈ I, |i|) + (∑ j ∈ J, |j|) + 1
  have ht_pos : 0 < |t| := abs_pos.mpr ht
  obtain ⟨N, hN⟩ := exists_nat_ge (M / |t|)
  refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
  have hM_lt : ∀ i ∈ I, ∀ j ∈ J, |i| + |j| < |(n : ℝ) * t| := by
    intro i hi j hj
    have hi_le : |i| ≤ ∑ x ∈ I, |x| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hi
    have hj_le : |j| ≤ ∑ y ∈ J, |y| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hj
    have hMn : M ≤ (n : ℝ) * |t| :=
      ((div_le_iff₀ ht_pos).mp hN).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) ht_pos.le)
    rw [abs_mul (n : ℝ) t, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
    dsimp [M] at hMn; linarith
  have hind := indepFun_shifted_restrict_of_lt hM_lt
  have hpreA (u : ℝ) :
      wienerShift u ⁻¹' A_set =
        (fun (ω : TwoSidedWienerPath) (i : I) ↦ ω (i.val + u) - ω u) ⁻¹' S := by
    ext ω; simp [A_set, Finset.restrict_def]
  have hpreB : B_set = (fun (ω : TwoSidedWienerPath) (j : J) ↦ ω j.val) ⁻¹' T := by
    ext ω; simp [B_set, Finset.restrict_def]
  have hmeas_eq :
      twoSidedWienerMeasure ((wienerShift t)^[n] ⁻¹' A_set ∩ B_set) =
        twoSidedWienerMeasure A_set * twoSidedWienerMeasure B_set := by
    conv_lhs =>
      rw [wienerShift_iterate, hpreA, hpreB, hind.measure_inter_preimage_eq_mul S T hS hT,
        ← hpreA, ← hpreB, ← wienerShift_iterate,
        ((measurePreserving_wienerShift t).iterate n).measure_preimage hA_meas.nullMeasurableSet]
  change twoSidedWienerMeasure.real ((wienerShift t)^[n] ⁻¹' A_set ∩ B_set) *
      twoSidedWienerMeasure.real Set.univ =
    twoSidedWienerMeasure.real A_set * twoSidedWienerMeasure.real B_set
  rw [probReal_univ, mul_one, measureReal_def, hmeas_eq, ENNReal.toReal_mul, ← measureReal_def,
    ← measureReal_def]

/-- For every `t ≠ 0`, `wienerShift t` is ergodic with respect to `twoSidedWienerMeasure`. -/
theorem ergodic_wienerShift {t : ℝ} (ht : t ≠ 0) :
    Ergodic (wienerShift t) twoSidedWienerMeasure :=
  (isStronglyMixing_wienerShift ht).ergodic

/-- Sharpness at `t = 0`: `wienerShift 0` is not ergodic with respect to
`twoSidedWienerMeasure`. -/
theorem not_ergodic_wienerShift_zero : ¬ Ergodic (wienerShift 0) twoSidedWienerMeasure := by
  intro herg
  let A : Set TwoSidedWienerPath := {ω | 0 < ω 1}
  have hA_meas : MeasurableSet A :=
    measurableSet_Ioi.preimage (measurable_twoSidedWienerPath_eval 1)
  have hA_inv : wienerShift 0 ⁻¹' A = A := by ext ω; simp [A]
  have hlaw : twoSidedWienerMeasure.map (fun ω : TwoSidedWienerPath ↦ ω 1) =
      gaussianReal 0 (1 : ℝ≥0) :=
    (isBrownianReal_pos_twoSidedWienerMeasure.hasLaw_eval 1).map_eq
  have hneg_map : (gaussianReal 0 (1 : ℝ≥0)).map (fun x : ℝ ↦ -x) = gaussianReal 0 (1 : ℝ≥0) := by
    simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := (1 : ℝ≥0))
  have hIio_eq : gaussianReal 0 (1 : ℝ≥0) (Set.Iio 0) = gaussianReal 0 (1 : ℝ≥0) (Set.Ioi 0) := by
    conv_lhs => rw [← hneg_map, Measure.map_apply measurable_neg measurableSet_Iio]
    congr 1; ext x; simp
  have hpos_Ioi : gaussianReal 0 (1 : ℝ≥0) (Set.Ioi 0) ≠ 0 := by
    intro h0
    have h0_sing : gaussianReal 0 (1 : ℝ≥0) {(0 : ℝ)} = 0 := by
      have : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
        nullSingletonClass_gaussianReal one_ne_zero
      exact measure_singleton 0
    have huniv : (Set.univ : Set ℝ) = Set.Iio 0 ∪ {(0 : ℝ)} ∪ Set.Ioi 0 := by
      ext x
      simp only [Set.mem_univ, Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Ioi,
        true_iff]
      rcases lt_trichotomy x 0 with h | rfl | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr h
    have hle : (1 : ℝ≥0∞) ≤ 0 := by
      calc
        (1 : ℝ≥0∞) = gaussianReal 0 (1 : ℝ≥0) Set.univ := measure_univ.symm
        _ ≤ gaussianReal 0 (1 : ℝ≥0) (Set.Iio 0) + gaussianReal 0 (1 : ℝ≥0) {(0 : ℝ)} +
              gaussianReal 0 (1 : ℝ≥0) (Set.Ioi 0) := by
            rw [huniv]
            exact (measure_union_le _ _).trans (add_le_add_left (measure_union_le _ _) _)
        _ = 0 := by simp [hIio_eq, h0_sing, h0]
    exact one_ne_zero (nonpos_iff_eq_zero.mp hle)
  have hA_eq : twoSidedWienerMeasure A = gaussianReal 0 (1 : ℝ≥0) (Set.Ioi 0) := by
    rw [← hlaw, Measure.map_apply (measurable_twoSidedWienerPath_eval 1) measurableSet_Ioi]; rfl
  have hAc_ne : twoSidedWienerMeasure Aᶜ ≠ 0 := by
    have hsub : (fun ω : TwoSidedWienerPath ↦ ω 1) ⁻¹' Set.Iio 0 ⊆ Aᶜ := by
      intro ω (hω : ω 1 < 0); change ¬ 0 < ω 1; linarith
    have hpre_eq :
        twoSidedWienerMeasure ((fun ω : TwoSidedWienerPath ↦ ω 1) ⁻¹' Set.Iio 0) =
          gaussianReal 0 (1 : ℝ≥0) (Set.Ioi 0) := by
      rw [← Measure.map_apply (measurable_twoSidedWienerPath_eval 1) measurableSet_Iio, hlaw,
        hIio_eq]
    exact fun hAc0 ↦ hpos_Ioi (hpre_eq ▸ measure_mono_null hsub hAc0)
  rcases herg.measure_self_or_compl_eq_zero hA_meas.nullMeasurableSet
      (by rw [hA_inv]) with hA0 | hAc0
  · exact hpos_Ioi (hA_eq ▸ hA0)
  · exact hAc_ne hAc0

/-- The forward continuous-time shift semiflow `wienerShift` is ergodic with respect to
`twoSidedWienerMeasure`. -/
theorem isErgodicSemiflow_wienerShift :
    MeasureTheory.IsErgodicSemiflow wienerShift twoSidedWienerMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  exact (ergodic_wienerShift one_ne_zero).measure_self_or_compl_eq_zero
    hA.nullMeasurableSet (by rw [hinv 1 zero_le_one])

private lemma isStronglyMixing_of_measurableEmbedding_comap {X Y : Type*}
    [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {ν : Measure Y}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ι : Y → X} (hι : MeasurableEmbedding ι) (hν : ν = μ.comap ι)
    {T : X → X} (hmix : MeasureTheory.IsStronglyMixing T μ)
    {T' : Y → Y} (hT'_mp : MeasurePreserving T' ν ν)
    (hcomm : Function.Semiconj ι T' T) :
    MeasureTheory.IsStronglyMixing T' ν := by
  rw [MeasureTheory.isStronglyMixing_prob_iff]
  refine ⟨hT'_mp, fun A B hA hB ↦ ?_⟩
  have hlim := (MeasureTheory.isStronglyMixing_prob_iff.mp hmix).2
    (hι.measurableSet_image.mpr hA) (hι.measurableSet_image.mpr hB)
  have hreal {E : Set Y} (hE : MeasurableSet E) : ν.real E = μ.real (ι '' E) := by
    rw [measureReal_def, measureReal_def, hν,
      Measure.comap_apply ι hι.injective (fun _ ↦ hι.measurableSet_image.mpr) μ hE]
  have himg (n : ℕ) : ι '' (T'^[n] ⁻¹' A ∩ B) = T^[n] ⁻¹' (ι '' A) ∩ (ι '' B) := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
    constructor
    · rintro ⟨y, ⟨hyA, hyB⟩, rfl⟩
      exact ⟨⟨T'^[n] y, hyA, hcomm.iterate_right n y⟩, y, hyB, rfl⟩
    · rintro ⟨⟨y₁, hy₁A, hy₁_eq⟩, y₂, hy₂B, rfl⟩
      refine ⟨y₂, ⟨?_, hy₂B⟩, rfl⟩
      rwa [hι.injective ((hcomm.iterate_right n y₂).trans hy₁_eq.symm)]
  rw [hreal hA, hreal hB]
  exact hlim.congr fun n ↦ by rw [hreal (((hT'_mp.iterate n).measurable hA).inter hB), himg]

/-- For every `t ≠ 0`, `temperedWienerShift t` is strongly mixing with respect to
`temperedWienerMeasure`. -/
theorem isStronglyMixing_temperedWienerShift {t : ℝ} (ht : t ≠ 0) :
    MeasureTheory.IsStronglyMixing (temperedWienerShift t) temperedWienerMeasure :=
  isStronglyMixing_of_measurableEmbedding_comap
    TemperedWienerPath.measurableEmbedding_toTwoSided temperedWienerMeasure_def
    (isStronglyMixing_wienerShift ht) (measurePreserving_temperedWienerShift t)
    fun ω ↦ by rw [temperedWienerShift_def]

/-- For every `t ≠ 0`, `temperedWienerShift t` is ergodic with respect to
`temperedWienerMeasure`. -/
theorem ergodic_temperedWienerShift {t : ℝ} (ht : t ≠ 0) :
    Ergodic (temperedWienerShift t) temperedWienerMeasure :=
  (isStronglyMixing_temperedWienerShift ht).ergodic

/-- The forward continuous-time shift semiflow `temperedWienerShift` is ergodic with respect to
`temperedWienerMeasure`. -/
theorem isErgodicSemiflow_temperedWienerShift :
    MeasureTheory.IsErgodicSemiflow temperedWienerShift temperedWienerMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  exact (ergodic_temperedWienerShift one_ne_zero).measure_self_or_compl_eq_zero
    hA.nullMeasurableSet (by rw [hinv 1 zero_le_one])

/-- The time-reversed continuous-time shift semiflow `(t, ω) ↦ temperedWienerShift (-t) ω` is
ergodic with respect to `temperedWienerMeasure`. -/
theorem isErgodicSemiflow_temperedWienerShift_neg :
    MeasureTheory.IsErgodicSemiflow (fun t ω ↦ temperedWienerShift (-t) ω)
      temperedWienerMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  exact (ergodic_temperedWienerShift (neg_ne_zero.mpr one_ne_zero)).measure_self_or_compl_eq_zero
    hA.nullMeasurableSet (by rw [hinv 1 zero_le_one])

/-! ### 2. Stationary Gaussian Law and $L^1$ Moments of `ouVar` -/

private noncomputable def ouStep (m : ℕ) : ℝ := 1 / ((m : ℝ) + 1)

private lemma ouStep_pos (m : ℕ) : 0 < ouStep m := by
  rw [ouStep]; positivity

private lemma ouStep_le_one (m : ℕ) : ouStep m ≤ 1 := by
  rw [ouStep]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)

private noncomputable def ouApprox (m : ℕ) (ω : TwoSidedWienerPath) : ℝ :=
  ∑ k ∈ Finset.range ((m + 1) ^ 2),
    Real.exp (-(k : ℝ) * ouStep m) *
      (ω (-(k : ℝ) * ouStep m) - ω (-((k + 1 : ℕ) : ℝ) * ouStep m))

private lemma sum_mul_sub_succ (M : ℕ) (a b : ℕ → ℝ) (hb0 : b 0 = 0) :
    ∑ k ∈ Finset.range (M + 1), a k * (b k - b (k + 1)) =
      -a M * b (M + 1) + ∑ k ∈ Finset.range M, (a (k + 1) - a k) * b (k + 1) := by
  induction M with
  | zero => simp [hb0]
  | succ M ih => rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]; ring

private noncomputable def ouStepIntegrand (m : ℕ) (ω : TwoSidedWienerPath) (r : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m ^ 2 + 2 * m),
    (Set.Ioc (-((k + 1 : ℕ) : ℝ) * ouStep m) (-(k : ℝ) * ouStep m)).indicator
      (fun u ↦ Real.exp u * ω (-((k + 1 : ℕ) : ℝ) * ouStep m)) r

private lemma ouApprox_eq_sub_integral (m : ℕ) (ω : TwoSidedWienerPath) :
    ouApprox m ω =
      -Real.exp (-((m ^ 2 + 2 * m : ℕ) : ℝ) * ouStep m) *
          ω (-(((m + 1) ^ 2 : ℕ) : ℝ) * ouStep m) -
        ∫ r in Set.Iic (0 : ℝ), ouStepIntegrand m ω r := by
  let M : ℕ := m ^ 2 + 2 * m
  have hM : (m + 1) ^ 2 = M + 1 := by dsimp [M]; ring
  rw [ouApprox, hM, sum_mul_sub_succ M (fun k ↦ Real.exp (-(k : ℝ) * ouStep m))
    (fun k ↦ ω (-(k : ℝ) * ouStep m)) (by simp)]
  have hterm (k : ℕ) :
      (Real.exp (-((k + 1 : ℕ) : ℝ) * ouStep m) - Real.exp (-(k : ℝ) * ouStep m)) *
          ω (-((k + 1 : ℕ) : ℝ) * ouStep m) =
        -∫ r in Set.Iic (0 : ℝ),
          (Set.Ioc (-((k + 1 : ℕ) : ℝ) * ouStep m) (-(k : ℝ) * ouStep m)).indicator
            (fun u ↦ Real.exp u * ω (-((k + 1 : ℕ) : ℝ) * ouStep m)) r := by
    let a₁ : ℝ := -((k + 1 : ℕ) : ℝ) * ouStep m
    let b₁ : ℝ := -(k : ℝ) * ouStep m
    have hab : a₁ ≤ b₁ := by dsimp [a₁, b₁]; have := (ouStep_pos m).le; push_cast; nlinarith
    have hb0 : b₁ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) (ouStep_pos m).le
    rw [setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_self_of_subset_right (fun _ (hr : _ ∈ Set.Ioc a₁ b₁) ↦ hr.2.trans hb0),
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_mul_const, integral_exp]
    dsimp [a₁, b₁]; ring
  have hint_ind (k : ℕ) :
      IntegrableOn
        ((Set.Ioc (-((k + 1 : ℕ) : ℝ) * ouStep m) (-(k : ℝ) * ouStep m)).indicator
          (fun u ↦ Real.exp u * ω (-((k + 1 : ℕ) : ℝ) * ouStep m)))
        (Set.Iic (0 : ℝ)) volume :=
    ((integrableOn_exp_Iic 0).mul_const _).indicator measurableSet_Ioc
  simp_rw [hterm, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ fun k _ ↦ hint_ind k]
  rfl

private lemma disjoint_ouStep_Ioc (m : ℕ) {k j : ℕ} (hkj : k ≠ j) :
    Disjoint
      (Set.Ioc (-((k + 1 : ℕ) : ℝ) * ouStep m) (-(k : ℝ) * ouStep m))
      (Set.Ioc (-((j + 1 : ℕ) : ℝ) * ouStep m) (-(j : ℝ) * ouStep m)) := by
  rw [Set.disjoint_left]
  intro r hrk hrj
  have hh := ouStep_pos m
  rcases lt_or_gt_of_ne hkj with hlt | hgt
  · have hcast : ((k + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hlt
    have hmul : -(j : ℝ) * ouStep m ≤ -((k + 1 : ℕ) : ℝ) * ouStep m := by nlinarith
    linarith [hrk.1, hrj.2]
  · have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hgt
    have hmul : -(k : ℝ) * ouStep m ≤ -((j + 1 : ℕ) : ℝ) * ouStep m := by nlinarith
    linarith [hrj.1, hrk.2]

private lemma norm_ouStepIntegrand_le (ω : TemperedWienerPath) {C : ℝ} (hC : 0 ≤ C)
    (hCb : ∀ t : ℝ, |ω t| ≤ C * (1 + |t|)) (m : ℕ) {r : ℝ} (_hr : r ≤ 0) :
    ‖ouStepIntegrand m ω.toTwoSided r‖ ≤ (2 * C) * Real.exp ((1 / 2 : ℝ) * r) := by
  by_cases hex : ∃ k ∈ Finset.range (m ^ 2 + 2 * m),
      r ∈ Set.Ioc (-((k + 1 : ℕ) : ℝ) * ouStep m) (-(k : ℝ) * ouStep m)
  · rcases hex with ⟨k, hk_mem, hrk⟩
    have hsingle : ouStepIntegrand m ω.toTwoSided r =
        Real.exp r * ω (-((k + 1 : ℕ) : ℝ) * ouStep m) := by
      rw [ouStepIntegrand, Finset.sum_eq_single k]
      · exact Set.indicator_of_mem hrk _
      · intro j _ hjk
        exact Set.indicator_of_notMem
          (Set.disjoint_left.mp (disjoint_ouStep_Ioc m hjk.symm) hrk) _
      · exact fun hk_not ↦ False.elim (hk_not hk_mem)
    rw [hsingle, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos r)]
    have hk_abs : |-((k + 1 : ℕ) : ℝ) * ouStep m| ≤ 1 - r := by
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (ouStep_pos m).le)]
      have h1 : (k : ℝ) * ouStep m ≤ -r := by linarith [hrk.2]
      have h2 : ((k + 1 : ℕ) : ℝ) * ouStep m = (k : ℝ) * ouStep m + ouStep m := by push_cast; ring
      linarith [ouStep_le_one m]
    have hω_le : |ω (-((k + 1 : ℕ) : ℝ) * ouStep m)| ≤ C * (2 - r) :=
      (hCb _).trans (mul_le_mul_of_nonneg_left (by linarith) hC)
    have hexp_lin : 2 - r ≤ 2 * Real.exp (-r / 2) := by linarith [Real.add_one_le_exp (-r / 2)]
    have hexp_split : Real.exp r * Real.exp (-r / 2) = Real.exp ((1 / 2 : ℝ) * r) := by
      rw [← Real.exp_add]; congr 1; ring
    calc
      Real.exp r * |ω (-((k + 1 : ℕ) : ℝ) * ouStep m)|
          ≤ Real.exp r * (C * (2 * Real.exp (-r / 2))) :=
            mul_le_mul_of_nonneg_left
              (hω_le.trans (mul_le_mul_of_nonneg_left hexp_lin hC)) (Real.exp_pos r).le
      _ = (2 * C) * (Real.exp r * Real.exp (-r / 2)) := by ring
      _ = (2 * C) * Real.exp ((1 / 2 : ℝ) * r) := by rw [hexp_split]
  · push Not at hex
    rw [ouStepIntegrand, Finset.sum_eq_zero fun k hk ↦ Set.indicator_of_notMem (hex k hk) _,
      norm_zero]
    positivity

private lemma tendsto_ouStepIntegrand_of_neg (ω : TemperedWienerPath) {r : ℝ} (hr : r < 0) :
    Tendsto (fun m : ℕ ↦ ouStepIntegrand m ω.toTwoSided r) atTop (𝓝 (Real.exp r * ω r)) := by
  let k_fn (m : ℕ) : ℕ := ⌊-r / ouStep m⌋₊
  let t_fn (m : ℕ) : ℝ := -((k_fn m + 1 : ℕ) : ℝ) * ouStep m
  have ht_mem (m : ℕ) : r ∈ Set.Ioc (t_fn m) (-(k_fn m : ℝ) * ouStep m) := by
    have hh := ouStep_pos m
    have hlo : -r / ouStep m < ((k_fn m + 1 : ℕ) : ℝ) := by
      dsimp [k_fn]; push_cast; exact Nat.lt_floor_add_one _
    have hhi : (k_fn m : ℝ) ≤ -r / ouStep m := Nat.floor_le (div_nonneg (by linarith) hh.le)
    have h1 : -r < ((k_fn m + 1 : ℕ) : ℝ) * ouStep m := (div_lt_iff₀ hh).mp hlo
    have h2 : (k_fn m : ℝ) * ouStep m ≤ -r := (le_div_iff₀ hh).mp hhi
    exact ⟨by dsimp [t_fn]; linarith, by linarith⟩
  have ht_tendsto : Tendsto t_fn atTop (𝓝 r) := by
    have hstep_zero : Tendsto ouStep atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hstep_zero ε hε
    refine ⟨N, fun m hm ↦ ?_⟩
    obtain ⟨h_lt, h_le⟩ := ht_mem m
    have hdiff_le : r - t_fn m ≤ ouStep m := by dsimp [t_fn]; push_cast; linarith
    have hm_lt : ouStep m < ε := by
      simpa [Real.dist_eq, abs_of_pos (ouStep_pos m)] using hN m hm
    rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr h_lt)]
    exact hdiff_le.trans_lt hm_lt
  have hlim : Tendsto (fun m : ℕ ↦ Real.exp r * ω (t_fn m)) atTop (𝓝 (Real.exp r * ω r)) :=
    tendsto_const_nhds.mul ((map_continuous ω).continuousAt.tendsto.comp ht_tendsto)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (⌊-r⌋₊ + 1)] with m hm
  have hm_gt : -r < (m : ℝ) := by
    have h1 : -r < (⌊-r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (-r)
    have h2 : ((⌊-r⌋₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm
    push_cast at h2; linarith
  have hk_lt : k_fn m < m ^ 2 + 2 * m := by
    have hh := ouStep_pos m
    have hM_mul : ((m ^ 2 + 2 * m : ℕ) : ℝ) * ouStep m = (m : ℝ) + 1 - ouStep m := by
      rw [ouStep]; push_cast; field_simp; ring
    have hdiv_lt : -r / ouStep m < ((m ^ 2 + 2 * m : ℕ) : ℝ) :=
      (div_lt_iff₀ hh).mpr (hm_gt.trans_le (by linarith [ouStep_le_one m]))
    exact_mod_cast (Nat.floor_le (div_nonneg (by linarith) hh.le)).trans_lt hdiv_lt
  rw [ouStepIntegrand, Finset.sum_eq_single (k_fn m)]
  · exact (Set.indicator_of_mem (ht_mem m) (fun u ↦ Real.exp u * ω (t_fn m))).symm
  · intro j _ hjk
    exact Set.indicator_of_notMem
      (Set.disjoint_left.mp (disjoint_ouStep_Ioc m hjk.symm) (ht_mem m)) _
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hk_lt))

private lemma tendsto_ouApprox_ouVar (ω : TemperedWienerPath) :
    Tendsto (fun m : ℕ ↦ ouApprox m ω.toTwoSided) atTop (𝓝 (ouVar ω)) := by
  obtain ⟨C, hC, hCb⟩ := ω.exists_linear_bound
  have hbnd_lim : Tendsto
      (fun m : ℕ ↦
        -Real.exp (-((m ^ 2 + 2 * m : ℕ) : ℝ) * ouStep m) *
          ω (-(((m + 1) ^ 2 : ℕ) : ℝ) * ouStep m))
      atTop (𝓝 0) := by
    have hupper : Tendsto
        (fun m : ℕ ↦ C * (2 * Real.exp (-(m : ℝ)) + (m : ℝ) ^ 1 * Real.exp (-(m : ℝ))))
        atTop (𝓝 (C * (2 * 0 + 0))) :=
      tendsto_const_nhds.mul
        ((tendsto_const_nhds.mul
            (Real.tendsto_exp_atBot.comp
              (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))).add
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp tendsto_natCast_atTop_atTop))
    simp only [mul_zero, add_zero] at hupper
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) hupper)
    have hN_step : -(((m + 1) ^ 2 : ℕ) : ℝ) * ouStep m = -((m : ℝ) + 1) := by
      rw [ouStep]; push_cast; field_simp
    have hM_step : -((m ^ 2 + 2 * m : ℕ) : ℝ) * ouStep m ≤ -(m : ℝ) := by
      have heq : ((m ^ 2 + 2 * m : ℕ) : ℝ) * ouStep m = (m : ℝ) + 1 - ouStep m := by
        rw [ouStep]; push_cast; field_simp; ring
      linarith [ouStep_le_one m]
    rw [Real.norm_eq_abs, neg_mul (Real.exp _), abs_neg, abs_mul, abs_of_pos (Real.exp_pos _),
      hN_step]
    have hωm : |ω (-((m : ℝ) + 1))| ≤ C * (2 + (m : ℝ)) := by
      have habs : |-((m : ℝ) + 1)| = (m : ℝ) + 1 := by rw [abs_neg, abs_of_nonneg (by positivity)]
      exact (hCb _).trans_eq (by rw [habs]; ring)
    calc
      Real.exp (-((m ^ 2 + 2 * m : ℕ) : ℝ) * ouStep m) * |ω (-((m : ℝ) + 1))|
          ≤ Real.exp (-(m : ℝ)) * (C * (2 + (m : ℝ))) :=
            mul_le_mul (Real.exp_le_exp.mpr hM_step) hωm (abs_nonneg _) (Real.exp_pos _).le
      _ = C * (2 * Real.exp (-(m : ℝ)) + (m : ℝ) ^ 1 * Real.exp (-(m : ℝ))) := by
            rw [pow_one]; ring
  have hint_lim : Tendsto
      (fun m : ℕ ↦ ∫ r in Set.Iic (0 : ℝ), ouStepIntegrand m ω.toTwoSided r)
      atTop (𝓝 (∫ r in Set.Iic (0 : ℝ), Real.exp r * ω r)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun r : ℝ ↦ (2 * C) * Real.exp ((1 / 2 : ℝ) * r)) ?_ ?_ ?_ ?_
    · intro m
      exact (Finset.measurable_sum _ fun k _ ↦
        (Real.continuous_exp.mul continuous_const).measurable.indicator
          measurableSet_Ioc).aestronglyMeasurable
    · exact (integrableOn_exp_mul_Iic (by norm_num : (0 : ℝ) < 1 / 2) 0).const_mul (2 * C)
    · exact fun m ↦ (ae_restrict_iff' measurableSet_Iic).mpr
        (Eventually.of_forall fun r (hr : r ≤ 0) ↦ norm_ouStepIntegrand_le ω hC hCb m hr)
    · have hae_neg : ∀ᵐ r ∂volume.restrict (Set.Iic (0 : ℝ)), r < 0 := by
        rw [ae_restrict_iff' measurableSet_Iic]
        have h0 : ∀ᵐ r : ℝ ∂volume, r ≠ 0 := by rw [ae_iff]; simp
        filter_upwards [h0] with r hr_ne hr_le
        exact lt_of_le_of_ne hr_le hr_ne
      filter_upwards [hae_neg] with r hr
      exact tendsto_ouStepIntegrand_of_neg ω hr
  have hsub := hbnd_lim.sub hint_lim
  rw [zero_sub, ← ouVar_def] at hsub
  exact hsub.congr fun m ↦ (ouApprox_eq_sub_integral m ω.toTwoSided).symm

private noncomputable def ouApproxVarReal (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range ((m + 1) ^ 2), Real.exp (-2 * (k : ℝ) * ouStep m) * ouStep m

private noncomputable def ouApproxVar (m : ℕ) : ℝ≥0 :=
  ⟨ouApproxVarReal m,
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Real.exp_pos _).le (ouStep_pos m).le⟩

private lemma coe_ouApproxVar (m : ℕ) : (ouApproxVar m : ℝ) = ouApproxVarReal m := rfl

private lemma covariance_ouStep_increments (m : ℕ) (i j : ℕ) :
    cov[fun ω : TwoSidedWienerPath ↦
        ω (-(i : ℝ) * ouStep m) - ω (-((i + 1 : ℕ) : ℝ) * ouStep m),
      fun ω : TwoSidedWienerPath ↦
        ω (-(j : ℝ) * ouStep m) - ω (-((j + 1 : ℕ) : ℝ) * ouStep m);
      twoSidedWienerMeasure] = if i = j then ouStep m else 0 := by
  have hm (r : ℝ) : MemLp (fun ω : TwoSidedWienerPath ↦ ω r) 2 twoSidedWienerMeasure :=
    (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval r).memLp_two
  have hcov_nonpos {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) :
      cov[fun ω : TwoSidedWienerPath ↦ ω a, fun ω : TwoSidedWienerPath ↦ ω b;
        twoSidedWienerMeasure] = (-a + -b - |a - b|) / 2 := by
    rw [covariance_eval_twoSidedWienerMeasure, abs_of_nonpos ha, abs_of_nonpos hb]
  have hh := (ouStep_pos m).le
  have h_le (k : ℕ) : -(k : ℝ) * ouStep m ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg k)) hh
  rw [covariance_fun_sub_fun_sub (hm _) (hm _) (hm _) (hm _),
    hcov_nonpos (h_le i) (h_le j), hcov_nonpos (h_le i) (h_le (j + 1)),
    hcov_nonpos (h_le (i + 1)) (h_le j), hcov_nonpos (h_le (i + 1)) (h_le (j + 1))]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp only [hij.ne, ↓reduceIte]
    have hij1 : ((i + 1 : ℕ) : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
    rw [abs_of_nonneg (by push_cast at hij1; nlinarith),
      abs_of_nonneg (by push_cast at hij1 ⊢; nlinarith),
      abs_of_nonneg (by nlinarith),
      abs_of_nonneg (by push_cast at hij1 ⊢; nlinarith)]
    ring
  · simp only [↓reduceIte, sub_self, abs_zero]
    rw [abs_of_nonneg (by push_cast; nlinarith), abs_of_nonpos (by push_cast; nlinarith)]
    push_cast; ring
  · simp only [hji.ne', ↓reduceIte]
    have hji1 : ((j + 1 : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.mpr hji
    rw [abs_of_nonpos (by push_cast at hji1; nlinarith),
      abs_of_nonpos (by nlinarith),
      abs_of_nonpos (by push_cast at hji1 ⊢; nlinarith),
      abs_of_nonpos (by push_cast at hji1 ⊢; nlinarith)]
    ring

private lemma hasLaw_ouApprox_temperedWienerMeasure (m : ℕ) :
    HasLaw (fun ω : TemperedWienerPath ↦ ouApprox m ω.toTwoSided)
      (gaussianReal 0 (ouApproxVar m)) temperedWienerMeasure := by
  classical
  let N : ℕ := (m + 1) ^ 2
  let F : Finset ℝ := (Finset.range (N + 1)).image fun k : ℕ ↦ -(k : ℝ) * ouStep m
  have hk_mem {k : ℕ} (hk : k ∈ Finset.range N) : -(k : ℝ) * ouStep m ∈ F :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hk)))
  have hk1_mem {k : ℕ} (hk : k ∈ Finset.range N) : -((k + 1 : ℕ) : ℝ) * ouStep m ∈ F :=
    Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hk)))
  let L : (F → ℝ) →L[ℝ] ℝ :=
    { toFun z := ∑ k ∈ (Finset.range N).attach,
        Real.exp (-(k.val : ℝ) * ouStep m) *
          (z ⟨-(k.val : ℝ) * ouStep m, hk_mem k.property⟩ -
            z ⟨-((k.val + 1 : ℕ) : ℝ) * ouStep m, hk1_mem k.property⟩)
      map_add' z w := by
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      map_smul' c z := by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      cont := by fun_prop }
  have hgauss_L : HasGaussianLaw
      (fun ω : TwoSidedWienerPath ↦ L (fun r : F ↦ ω r.val)) twoSidedWienerMeasure :=
    (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw F).map_fun L
  have hL_eq : (fun ω : TwoSidedWienerPath ↦ L (fun r : F ↦ ω r.val)) = ouApprox m := by
    ext ω
    exact Finset.sum_attach (Finset.range N) fun k ↦
      Real.exp (-(k : ℝ) * ouStep m) *
        (ω (-(k : ℝ) * ouStep m) - ω (-((k + 1 : ℕ) : ℝ) * ouStep m))
  have hgauss : HasGaussianLaw (ouApprox m) twoSidedWienerMeasure := hL_eq ▸ hgauss_L
  have hmean : ∫ ω, ouApprox m ω ∂twoSidedWienerMeasure = 0 := by
    unfold ouApprox
    rw [integral_finsetSum (Finset.range ((m + 1) ^ 2)) fun k _ ↦ by
      refine Integrable.const_mul ?_ _
      exact (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).integrable.sub
        (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).integrable]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [integral_const_mul, integral_sub
      (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).integrable
      (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).integrable,
      integral_eval_twoSidedWienerMeasure, integral_eval_twoSidedWienerMeasure, sub_zero, mul_zero]
  have hvar : Var[ouApprox m; twoSidedWienerMeasure] = (ouApproxVar m : ℝ) := by
    let X (k : ℕ) (ω : TwoSidedWienerPath) : ℝ :=
      Real.exp (-(k : ℝ) * ouStep m) *
        (ω (-(k : ℝ) * ouStep m) - ω (-((k + 1 : ℕ) : ℝ) * ouStep m))
    have hX_lp (k : ℕ) : MemLp (X k) 2 twoSidedWienerMeasure :=
      ((isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).memLp_two.sub
        (isGaussianProcess_eval_twoSidedWienerMeasure.hasGaussianLaw_eval _).memLp_two).const_mul _
    change Var[fun ω ↦ ∑ k ∈ Finset.range N, X k ω; twoSidedWienerMeasure] = _
    rw [variance_fun_sum' fun k _ ↦ hX_lp k, coe_ouApproxVar, ouApproxVarReal]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single i]
    · dsimp [X]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_ouStep_increments m i i]
      simp only [↓reduceIte]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2; ring
    · intro j _ hji
      dsimp [X]
      rw [covariance_const_mul_left, covariance_const_mul_right,
        covariance_ouStep_increments m i j]
      simp [hji.symm]
    · exact fun hi_not ↦ False.elim (hi_not hi)
  have hmap_two : twoSidedWienerMeasure.map (ouApprox m) = gaussianReal 0 (ouApproxVar m) := by
    rw [hgauss.map_eq_gaussianReal, hmean, hvar, Real.toNNReal_coe]
  have hmeas_approx : Measurable (ouApprox m) :=
    Finset.measurable_sum _ fun _ _ ↦
      measurable_const.mul ((measurable_twoSidedWienerPath_eval _).sub
        (measurable_twoSidedWienerPath_eval _))
  have hmap_val :
      temperedWienerMeasure.map TemperedWienerPath.toTwoSided = twoSidedWienerMeasure := by
    rw [temperedWienerMeasure_def, TemperedWienerPath.measurableEmbedding_toTwoSided.map_comap,
      TemperedWienerPath.range_toTwoSided]
    exact Measure.restrict_eq_self_of_ae_mem ae_mem_temperedWienerSet
  refine ⟨(hmeas_approx.comp TemperedWienerPath.measurable_toTwoSided).aemeasurable, ?_⟩
  have hcomp : (fun ω : TemperedWienerPath ↦ ouApprox m ω.toTwoSided) =
      ouApprox m ∘ TemperedWienerPath.toTwoSided := rfl
  rw [hcomp, ← Measure.map_map hmeas_approx TemperedWienerPath.measurable_toTwoSided,
    hmap_val, hmap_two]

private lemma tendsto_ouApproxVar :
    Tendsto (fun m : ℕ ↦ (ouApproxVar m : ℝ)) atTop (𝓝 (1 / 2 : ℝ)) := by
  have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-2 * x)) 2 0 := by
    have h1 : HasDerivAt (fun x : ℝ ↦ Real.exp (-2 * x)) (Real.exp (-2 * 0) * (-2)) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_mul (-2 : ℝ)).congr_deriv (mul_one (-2))).exp
    convert (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub h1 using 1
    simp
  have hslope : Tendsto (fun x : ℝ ↦ (1 - Real.exp (-2 * x)) / x) (𝓝[≠] 0) (𝓝 2) := by
    simpa [div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp hderiv
  have hinv_slope : Tendsto (fun x : ℝ ↦ x / (1 - Real.exp (-2 * x))) (𝓝[≠] 0) (𝓝 (1 / 2)) := by
    simpa [one_div] using hslope.inv₀ (by norm_num : (2 : ℝ) ≠ 0)
  have hstep_nhds : Tendsto ouStep atTop (𝓝[≠] 0) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun m ↦ (ouStep_pos m).ne'⟩
  have htail : Tendsto (fun m : ℕ ↦ 1 - Real.exp (-2 * ((m : ℝ) + 1))) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub
      (Real.tendsto_exp_atBot.comp
        ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop_of_neg
          (by norm_num : (-2 : ℝ) < 0)))
  rw [sub_zero] at htail
  have hprod : Tendsto
      (fun m : ℕ ↦ (1 - Real.exp (-2 * ((m : ℝ) + 1))) *
        (ouStep m / (1 - Real.exp (-2 * ouStep m))))
      atTop (𝓝 (1 * (1 / 2))) := htail.mul (hinv_slope.comp hstep_nhds)
  rw [one_mul] at hprod
  refine hprod.congr fun m ↦ ?_
  rw [coe_ouApproxVar, ouApproxVarReal, ← Finset.sum_mul]
  have hpow : ∀ k : ℕ, Real.exp (-2 * (k : ℝ) * ouStep m) = (Real.exp (-2 * ouStep m)) ^ k :=
    fun k ↦ by rw [← Real.exp_natCast_mul]; congr 1; ring
  simp_rw [hpow]
  have hr_ne : Real.exp (-2 * ouStep m) ≠ 1 := by
    rw [Ne, Real.exp_eq_one_iff]; linarith [ouStep_pos m]
  have hN_mul : (((m + 1) ^ 2 : ℕ) : ℝ) * (-2 * ouStep m) = -2 * ((m : ℝ) + 1) := by
    rw [ouStep]; push_cast; field_simp
  rw [geom_sum_eq hr_ne, ← Real.exp_natCast_mul, hN_mul,
    show Real.exp (-2 * ((m : ℝ) + 1)) - 1 = -(1 - Real.exp (-2 * ((m : ℝ) + 1))) by ring,
    show Real.exp (-2 * ouStep m) - 1 = -(1 - Real.exp (-2 * ouStep m)) by ring,
    neg_div_neg_eq]
  ring

/-- **Stationary Gaussian law of the Ornstein–Uhlenbeck variable**: under `temperedWienerMeasure`,
`ouVar` has centered Gaussian law `gaussianReal 0 (1 / 2)`. -/
theorem hasLaw_ouVar_temperedWienerMeasure :
    HasLaw ouVar (gaussianReal 0 (1 / 2 : ℝ≥0)) temperedWienerMeasure := by
  refine ⟨measurable_ouVar.aemeasurable, Measure.ext_of_charFun <| funext fun t ↦ ?_⟩
  have hchar_lim : Tendsto
      (fun m : ℕ ↦ charFun (temperedWienerMeasure.map (fun ω ↦ ouApprox m ω.toTwoSided)) t)
      atTop (𝓝 (charFun (temperedWienerMeasure.map ouVar) t)) := by
    have hmeas_m (m : ℕ) : Measurable (fun ω : TemperedWienerPath ↦ ouApprox m ω.toTwoSided) :=
      (Finset.measurable_sum _ fun _ _ ↦
        measurable_const.mul ((measurable_twoSidedWienerPath_eval _).sub
          (measurable_twoSidedWienerPath_eval _))).comp TemperedWienerPath.measurable_toTwoSided
    have hlhs (m : ℕ) :
        charFun (temperedWienerMeasure.map (fun ω ↦ ouApprox m ω.toTwoSided)) t =
          ∫ ω, Complex.exp ((t : ℂ) * (ouApprox m ω.toTwoSided : ℂ) * Complex.I)
            ∂temperedWienerMeasure := by
      rw [charFun_apply_real, integral_map (hmeas_m m).aemeasurable (by fun_prop)]
    have hrhs :
        charFun (temperedWienerMeasure.map ouVar) t =
          ∫ ω, Complex.exp ((t : ℂ) * (ouVar ω : ℂ) * Complex.I) ∂temperedWienerMeasure := by
      rw [charFun_apply_real, integral_map measurable_ouVar.aemeasurable (by fun_prop)]
    simp_rw [hlhs, hrhs]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) ?_ (integrable_const 1)
      ?_ ?_
    · exact fun m ↦ (Complex.continuous_exp.comp
        ((continuous_const.mul (Complex.continuous_ofReal.comp continuous_id)).mul
          continuous_const)).measurable.comp (hmeas_m m) |>.aestronglyMeasurable
    · refine fun m ↦ Eventually.of_forall fun ω ↦ ?_
      have heq : (t : ℂ) * (ouApprox m ω.toTwoSided : ℂ) * Complex.I =
          ((t * ouApprox m ω.toTwoSided : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [heq, Complex.norm_exp_ofReal_mul_I]
    · refine Eventually.of_forall fun ω ↦ ?_
      have hcont : Continuous (fun x : ℝ ↦ Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)
      exact hcont.continuousAt.tendsto.comp (tendsto_ouApprox_ouVar ω)
  have hchar_gauss : Tendsto
      (fun m : ℕ ↦ charFun (gaussianReal 0 (ouApproxVar m)) t)
      atTop (𝓝 (charFun (gaussianReal 0 (1 / 2 : ℝ≥0)) t)) := by
    let g (v : ℝ) : ℂ := Complex.exp ((t : ℂ) * (0 : ℝ) * Complex.I - (v : ℂ) * (t : ℂ) ^ 2 / 2)
    have hg_cont : Continuous g :=
      Complex.continuous_exp.comp
        (continuous_const.sub ((Complex.continuous_ofReal.mul continuous_const).div_const 2))
    have hlim : Tendsto (fun m : ℕ ↦ g (ouApproxVar m : ℝ)) atTop (𝓝 (g (1 / 2 : ℝ))) :=
      hg_cont.continuousAt.tendsto.comp tendsto_ouApproxVar
    have htarget : g (1 / 2 : ℝ) = charFun (gaussianReal 0 (1 / 2 : ℝ≥0)) t := by
      simp [charFun_gaussianReal, g]
    rw [htarget] at hlim
    exact hlim.congr fun m ↦ (charFun_gaussianReal t).symm
  have heq_m :
      (fun m : ℕ ↦ charFun (temperedWienerMeasure.map (fun ω ↦ ouApprox m ω.toTwoSided)) t) =
      fun m : ℕ ↦ charFun (gaussianReal 0 (ouApproxVar m)) t := by
    ext m; rw [(hasLaw_ouApprox_temperedWienerMeasure m).map_eq]
  exact tendsto_nhds_unique (heq_m ▸ hchar_lim) hchar_gauss

/-- `ouVar` is integrable with respect to `temperedWienerMeasure`. -/
theorem integrable_ouVar : Integrable ouVar temperedWienerMeasure := by
  have hid : Integrable (id : ℝ → ℝ) (gaussianReal 0 (1 / 2 : ℝ≥0)) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  rwa [← hasLaw_ouVar_temperedWienerMeasure.map_eq,
    integrable_map_measure measurable_id.aestronglyMeasurable measurable_ouVar.aemeasurable] at hid

/-- `|ouVar|` is integrable with respect to `temperedWienerMeasure`. -/
theorem integrable_abs_ouVar : Integrable (fun ω ↦ |ouVar ω|) temperedWienerMeasure :=
  integrable_ouVar.abs

/-- `ouVar` has expectation `0` with respect to `temperedWienerMeasure`. -/
theorem integral_ouVar : ∫ ω, ouVar ω ∂temperedWienerMeasure = 0 := by
  have hmap := integral_map measurable_ouVar.aemeasurable
    (μ := temperedWienerMeasure) (f := fun x : ℝ ↦ x) measurable_id.aestronglyMeasurable
  rw [← hmap, hasLaw_ouVar_temperedWienerMeasure.map_eq]
  exact integral_id_gaussianReal

private lemma integral_mul_exp_neg_sq_Ioi :
    ∫ x : ℝ in Set.Ioi 0, x * Real.exp (-x ^ 2) = 1 / 2 := by
  have hderiv : ∀ x ∈ Set.Ici (0 : ℝ),
      HasDerivAt (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-u ^ 2)) (x * Real.exp (-x ^ 2)) x := by
    intro x _
    convert (((hasDerivAt_pow 2 x).fun_neg).exp).const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hint : IntegrableOn (fun x : ℝ ↦ x * Real.exp (-x ^ 2)) (Set.Ioi 0) volume := by
    simpa [neg_one_mul] using
      (integrable_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).integrableOn (s := Set.Ioi 0)
  have htop : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.exp (-u ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ ↦ -(1 / 2 : ℝ) * Real.exp ((-1 : ℝ) * u ^ 2))
        atTop (𝓝 (-(1 / 2 : ℝ) * 0)) :=
      tendsto_const_nhds.mul
        (Real.tendsto_exp_atBot.comp
          ((tendsto_pow_atTop two_ne_zero).const_mul_atTop_of_neg (by norm_num : (-1 : ℝ) < 0)))
    simpa [neg_one_mul] using h1
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htop]
  norm_num

/-- The first absolute moment of `ouVar` under `temperedWienerMeasure` equals `1 / √π`. -/
theorem integral_abs_ouVar :
    ∫ ω, |ouVar ω| ∂temperedWienerMeasure = 1 / Real.sqrt Real.pi := by
  have hv_ne : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  rw [← integral_map measurable_ouVar.aemeasurable continuous_abs.aestronglyMeasurable,
    hasLaw_ouVar_temperedWienerMeasure.map_eq, integral_gaussianReal_eq_integral_smul hv_ne]
  have hpdf : (fun x : ℝ ↦ gaussianPDFReal 0 (1 / 2 : ℝ≥0) x • |x|) =
      fun x : ℝ ↦ (Real.sqrt Real.pi)⁻¹ * (|x| * Real.exp (-x ^ 2)) := by
    ext x
    rw [gaussianPDFReal_def, smul_eq_mul]
    simp only [sub_zero, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    rw [show (2 : ℝ) * Real.pi * (1 / 2) = Real.pi by ring,
      show -(x ^ 2) / ((2 : ℝ) * (1 / 2)) = -x ^ 2 by ring]
    ring
  rw [hpdf, integral_const_mul]
  let f : ℝ → ℝ := fun x ↦ |x| * Real.exp (-x ^ 2)
  have hf_int : Integrable f volume := by
    have hg : Integrable (fun x : ℝ ↦ x ^ (1 : ℝ) * Real.exp (-1 * x ^ 2)) volume :=
      integrable_rpow_mul_exp_neg_mul_sq zero_lt_one (by norm_num : (-1 : ℝ) < 1)
    refine hg.norm.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp only [f]
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Real.rpow_one]
    ring_nf
  have hsplit := integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hf_int
  have hIic : ∫ x in (Set.Ioi (0 : ℝ))ᶜ, f x = ∫ x in Set.Ioi (0 : ℝ), f x := by
    have hneg := (integral_comp_neg_Ioi (0 : ℝ) f).symm
    rw [neg_zero] at hneg
    rw [Set.compl_Ioi, hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ by simp [f]
  have hIoi : ∫ x in Set.Ioi (0 : ℝ), f x = 1 / 2 := by
    rw [setIntegral_congr_fun (g := fun x ↦ x * Real.exp (-x ^ 2)) measurableSet_Ioi
      fun x (hx : 0 < x) ↦ by dsimp [f]; rw [abs_of_pos hx]]
    exact integral_mul_exp_neg_sq_Ioi
  have hfull : ∫ x : ℝ, |x| * Real.exp (-x ^ 2) = 1 := by
    change ∫ x : ℝ, f x = 1; linarith
  rw [hfull, mul_one, one_div]

/-! ### 3. Full-Measure Shift-Invariant Ergodic Tempered Wiener Subspace -/

/-- The subset of tempered Wiener paths whose forward and backward Cesàro averages of
`|ouVar (temperedWienerShift s ω)|` both converge to `1 / √π`. -/
def ergodicTemperedWienerSet : Set TemperedWienerPath :=
  {ω |
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|) / t)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) ∧
    Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|) / t)
      atBot (𝓝 (1 / Real.sqrt Real.pi))}

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ergodicTemperedWienerSet`. -/
theorem ergodicTemperedWienerSet_def :
    ergodicTemperedWienerSet =
      {ω : TemperedWienerPath |
        Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|) / t)
          atTop (𝓝 (1 / Real.sqrt Real.pi)) ∧
        Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|) / t)
          atBot (𝓝 (1 / Real.sqrt Real.pi))} := by rfl

/-- Membership characterization for `PaperLib.ProbabilityTheory.ergodicTemperedWienerSet`. -/
@[simp, grind =]
theorem mem_ergodicTemperedWienerSet_iff {ω : TemperedWienerPath} :
    ω ∈ ergodicTemperedWienerSet ↔
      Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|) / t)
        atTop (𝓝 (1 / Real.sqrt Real.pi)) ∧
      Tendsto (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|) / t)
        atBot (𝓝 (1 / Real.sqrt Real.pi)) := by rfl

private lemma tendsto_div_atTop_iff_rat {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Tendsto (fun t : ℝ ↦ f t / t) atTop (𝓝 c) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ (q : ℝ) →
        |f (q : ℝ) / (q : ℝ) - c| ≤ 1 / ((k : ℝ) + 1) := by
  constructor
  · intro h k
    obtain ⟨R, hR⟩ := Metric.tendsto_atTop.mp h (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_ge R
    exact ⟨N, fun q hq ↦ by simpa only [Real.dist_eq] using (hR (q : ℝ) (hN.trans hq)).le⟩
  · intro h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    obtain ⟨N, hN⟩ := h k
    let M : ℕ := max N 1
    refine ⟨(M : ℝ) + 1, fun t ht ↦ ?_⟩
    have ht_pos : 0 < t := by
      have hM : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right N 1
      linarith
    have hg_cont : ContinuousAt (fun u : ℝ ↦ |f u / u - c|) t :=
      ((hf.continuousAt.div continuousAt_id ht_pos.ne').sub continuousAt_const).abs
    obtain ⟨r, hr_pos, hr⟩ := Metric.continuousAt_iff.mp hg_cont (ε - 1 / ((k : ℝ) + 1))
      (sub_pos.mpr hk)
    obtain ⟨q, hq_lo, hq_hi⟩ :=
      exists_rat_btwn (max_lt (sub_lt_self t hr_pos) (by linarith : (M : ℝ) < t))
    have hNq : (N : ℝ) ≤ (q : ℝ) := by
      have hNM : (N : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_left N 1
      exact hNM.trans ((le_max_right (t - r) (M : ℝ)).trans hq_lo.le)
    have hdist : dist (q : ℝ) t < r := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      have htr : t - r < (q : ℝ) := (le_max_left (t - r) (M : ℝ)).trans_lt hq_lo
      exact ⟨by linarith, by linarith⟩
    have hgt_diff := hr hdist
    rw [Real.dist_eq] at hgt_diff ⊢
    have htri := abs_sub_abs_le_abs_sub (f t / t - c) (f q / q - c)
    rw [abs_sub_comm |f q / q - c|] at hgt_diff
    linarith [hN q hNq, le_abs_self (|f t / t - c| - |f q / q - c|)]

private lemma tendsto_div_atBot_iff_rat {f : ℝ → ℝ} (hf : Continuous f) (c : ℝ) :
    Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 c) ↔
      ∀ k : ℕ, ∃ N : ℕ, ∀ q : ℚ, (N : ℝ) ≤ (q : ℝ) →
        |f (-(q : ℝ)) / (-(q : ℝ)) - c| ≤ 1 / ((k : ℝ) + 1) := by
  have hiff : Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 c) ↔
      Tendsto (fun t : ℝ ↦ (-f (-t)) / t) atTop (𝓝 c) := by
    have h1 : Tendsto (fun t : ℝ ↦ f t / t) atBot (𝓝 c) ↔
        Tendsto (fun t : ℝ ↦ f (-t) / (-t)) atTop (𝓝 c) :=
      ⟨fun h ↦ h.comp tendsto_neg_atTop_atBot, fun h ↦ by
        simpa [Function.comp_def] using h.comp tendsto_neg_atBot_atTop⟩
    rw [h1]; simp_rw [div_neg, neg_div]
  have hf_neg : Continuous (fun t : ℝ ↦ -f (-t)) :=
    continuous_neg.comp (hf.comp continuous_neg)
  rw [hiff, tendsto_div_atTop_iff_rat hf_neg c]
  refine forall_congr' fun _ ↦ exists_congr fun _ ↦ forall_congr' fun q ↦
    imp_congr_right fun _ ↦ ?_
  rw [div_neg, neg_div]

private lemma measurable_intervalIntegral_abs_ouVar (a : ℝ) :
    Measurable (fun ω : TemperedWienerPath ↦
      ∫ s in (0 : ℝ)..a, |ouVar (temperedWienerShift s ω)|) := by
  have hjoint : StronglyMeasurable
      (fun p : ℝ × TemperedWienerPath ↦ |ouVar (temperedWienerShift p.1 p.2)|) :=
    (continuous_abs.measurable.comp measurable_ouVar_temperedWienerShift_uncurry).stronglyMeasurable
  rcases le_total 0 a with ha | ha
  · have heq : (fun ω : TemperedWienerPath ↦
        ∫ s in (0 : ℝ)..a, |ouVar (temperedWienerShift s ω)|) =
        fun ω ↦ ∫ s in Set.Ioc 0 a, |ouVar (temperedWienerShift s ω)| :=
      funext fun _ ↦ intervalIntegral.integral_of_le ha
    rw [heq]
    exact (hjoint.integral_prod_left' (μ := volume.restrict (Set.Ioc 0 a))).measurable
  · have heq : (fun ω : TemperedWienerPath ↦
        ∫ s in (0 : ℝ)..a, |ouVar (temperedWienerShift s ω)|) =
        fun ω ↦ -∫ s in Set.Ioc a 0, |ouVar (temperedWienerShift s ω)| :=
      funext fun _ ↦ intervalIntegral.integral_of_ge ha
    rw [heq]
    exact (hjoint.integral_prod_left' (μ := volume.restrict (Set.Ioc a 0))).measurable.neg

/-- `ergodicTemperedWienerSet` is a Borel measurable subset of `TemperedWienerPath`. -/
theorem measurableSet_ergodicTemperedWienerSet : MeasurableSet ergodicTemperedWienerSet := by
  let c : ℝ := 1 / Real.sqrt Real.pi
  let G (ω : TemperedWienerPath) (t : ℝ) : ℝ :=
    ∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)|
  have hG_cont (ω : TemperedWienerPath) : Continuous (G ω) :=
    (intervalIntegral.differentiable_integral_of_continuous
      (continuous_ouVar_temperedWienerShift ω).abs).continuous
  have heq : ergodicTemperedWienerSet =
      (⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : (N : ℝ) ≤ (q : ℝ)),
        {ω : TemperedWienerPath | |G ω (q : ℝ) / (q : ℝ) - c| ≤ 1 / ((k : ℝ) + 1)}) ∩
      (⋂ k : ℕ, ⋃ N : ℕ, ⋂ q : ℚ, ⋂ (_ : (N : ℝ) ≤ (q : ℝ)),
        {ω : TemperedWienerPath | |G ω (-(q : ℝ)) / (-(q : ℝ)) - c| ≤ 1 / ((k : ℝ) + 1)}) := by
    ext ω
    simp only [mem_ergodicTemperedWienerSet_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_iUnion, Set.mem_ofPred_eq]
    exact and_congr (tendsto_div_atTop_iff_rat (hG_cont ω) c)
      (tendsto_div_atBot_iff_rat (hG_cont ω) c)
  rw [heq]
  refine (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
    MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_).inter
    (MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iInter fun q ↦ MeasurableSet.iInter fun _ ↦ ?_)
  · exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp
        (((measurable_intervalIntegral_abs_ouVar (q : ℝ)).div_const _).sub measurable_const))
  · exact measurableSet_Iic.preimage
      (continuous_abs.measurable.comp
        (((measurable_intervalIntegral_abs_ouVar (-(q : ℝ))).div_const _).sub measurable_const))

/-- `ergodicTemperedWienerSet` is preserved under `temperedWienerShift r` for every `r : ℝ`. -/
theorem temperedWienerShift_mem_ergodicTemperedWienerSet (r : ℝ) {ω : TemperedWienerPath}
    (hω : ω ∈ ergodicTemperedWienerSet) :
    temperedWienerShift r ω ∈ ergodicTemperedWienerSet := by
  rcases mem_ergodicTemperedWienerSet_iff.mp hω with ⟨htop, hbot⟩
  let f (u : ℝ) : ℝ := |ouVar (temperedWienerShift u ω)|
  have hf_cont : Continuous f := (continuous_ouVar_temperedWienerShift ω).abs
  have hshift_int (t : ℝ) :
      ∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s (temperedWienerShift r ω))| =
        (∫ u in (0 : ℝ)..(t + r), f u) - ∫ u in (0 : ℝ)..r, f u := by
    have hcongr : ∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s (temperedWienerShift r ω))| =
        ∫ s in (0 : ℝ)..t, f (s + r) :=
      intervalIntegral.integral_congr fun s _ ↦ by
        dsimp [f]; rw [← temperedWienerShift_add, add_comm r s]
    have hcomp : ∫ s in (0 : ℝ)..t, f (s + r) = ∫ u in r..(t + r), f u := by
      simpa only [zero_add] using
        intervalIntegral.integral_comp_add_right f r (a := (0 : ℝ)) (b := t)
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable (μ := volume) 0 r)
      (hf_cont.intervalIntegrable (μ := volume) r (t + r))
    rw [hcongr, hcomp]; linarith
  let c : ℝ := 1 / Real.sqrt Real.pi
  refine ⟨?_, ?_⟩
  · have h_add : Tendsto (fun t : ℝ ↦ t + r) atTop atTop :=
      Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b - r, fun _ hx ↦ by linarith⟩
    have h2 : Tendsto (fun t : ℝ ↦ 1 + r / t) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
    rw [add_zero] at h2
    have hlim : Tendsto
        (fun t : ℝ ↦ ((∫ u in (0 : ℝ)..(t + r), f u) / (t + r)) * (1 + r / t) -
          (∫ u in (0 : ℝ)..r, f u) / t)
        atTop (𝓝 (c * 1 - 0)) :=
      ((htop.comp h_add).mul h2).sub (tendsto_const_nhds.div_atTop tendsto_id)
    rw [mul_one, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.Ici_mem_atTop (max 1 (1 - r))] with t (ht : max 1 (1 - r) ≤ t)
    have ht0 : t ≠ 0 := by linarith [le_max_left 1 (1 - r)]
    have htr0 : t + r ≠ 0 := by linarith [le_max_right 1 (1 - r)]
    rw [hshift_int t]; field_simp [ht0, htr0]
  · have h_add : Tendsto (fun t : ℝ ↦ t + r) atBot atBot :=
      Filter.tendsto_atBot.mpr fun b ↦ Filter.eventually_atBot.mpr ⟨b - r, fun _ hx ↦ by linarith⟩
    have h2 : Tendsto (fun t : ℝ ↦ 1 + r / t) atBot (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atBot tendsto_id)
    rw [add_zero] at h2
    have hlim : Tendsto
        (fun t : ℝ ↦ ((∫ u in (0 : ℝ)..(t + r), f u) / (t + r)) * (1 + r / t) -
          (∫ u in (0 : ℝ)..r, f u) / t)
        atBot (𝓝 (c * 1 - 0)) :=
      ((hbot.comp h_add).mul h2).sub (tendsto_const_nhds.div_atBot tendsto_id)
    rw [mul_one, sub_zero] at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.Iic_mem_atBot (min (-1) (-1 - r))] with t (ht : t ≤ min (-1) (-1 - r))
    have ht0 : t ≠ 0 := by linarith [min_le_left (-1) (-1 - r)]
    have htr0 : t + r ≠ 0 := by linarith [min_le_right (-1) (-1 - r)]
    rw [hshift_int t]; field_simp [ht0, htr0]

/-- `ergodicTemperedWienerSet` is strictly invariant under `temperedWienerShift t` for every
`t : ℝ`. -/
@[simp]
theorem image_temperedWienerShift_ergodicTemperedWienerSet (t : ℝ) :
    temperedWienerShift t '' ergodicTemperedWienerSet = ergodicTemperedWienerSet := by
  refine Set.Subset.antisymm ?_ fun ω hω ↦ ?_
  · rintro _ ⟨ω, hω, rfl⟩
    exact temperedWienerShift_mem_ergodicTemperedWienerSet t hω
  · refine ⟨temperedWienerShift (-t) ω,
      temperedWienerShift_mem_ergodicTemperedWienerSet (-t) hω, ?_⟩
    rw [← temperedWienerShift_add, neg_add_cancel, temperedWienerShift_zero]

/-- Almost every path in `TemperedWienerPath` under `temperedWienerMeasure` belongs to
`ergodicTemperedWienerSet`. -/
theorem ae_mem_ergodicTemperedWienerSet :
    ∀ᵐ ω ∂temperedWienerMeasure, ω ∈ ergodicTemperedWienerSet := by
  have hf_pos := isErgodicSemiflow_temperedWienerShift.ae_tendsto_flowBirkhoffAverage_integral
    temperedWienerShift_zero (fun s t _ _ ω ↦ temperedWienerShift_add s t ω)
    measurable_temperedWienerShift_uncurry (fun t _ ↦ measurePreserving_temperedWienerShift t)
    integrable_abs_ouVar
  have hf_neg := isErgodicSemiflow_temperedWienerShift_neg.ae_tendsto_flowBirkhoffAverage_integral
    (fun ω ↦ by simp) (fun s t _ _ ω ↦ by rw [neg_add, temperedWienerShift_add])
    (measurable_temperedWienerShift_uncurry.comp (measurable_fst.neg.prodMk measurable_snd))
    (fun t _ ↦ measurePreserving_temperedWienerShift (-t)) integrable_abs_ouVar
  rw [integral_abs_ouVar] at hf_pos hf_neg
  filter_upwards [hf_pos, hf_neg] with ω hpos hneg
  refine ⟨hpos.congr fun t ↦ by
    rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul, inv_mul_eq_div], ?_⟩
  refine (hneg.comp tendsto_neg_atBot_atTop).congr fun t ↦ ?_
  dsimp only [Function.comp_apply]
  rw [flowBirkhoffAverage_def, flowOrbitalIntegral_def, smul_eq_mul, inv_mul_eq_div]
  have hcomp : ∫ r in (0 : ℝ)..(-t), |ouVar (temperedWienerShift (-r) ω)| =
      -∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s ω)| := by
    have h1 := intervalIntegral.integral_comp_neg
      (fun s : ℝ ↦ |ouVar (temperedWienerShift s ω)|) (a := (0 : ℝ)) (b := -t)
    rw [neg_neg, neg_zero] at h1
    exact h1.trans (intervalIntegral.integral_symm 0 t)
  rw [hcomp, neg_div_neg_eq]

/-- `ergodicTemperedWienerSet` has full measure `1` under `temperedWienerMeasure`. -/
theorem temperedWienerMeasure_ergodicTemperedWienerSet :
    temperedWienerMeasure ergodicTemperedWienerSet = 1 :=
  (mem_ae_iff_prob_eq_one measurableSet_ergodicTemperedWienerSet).mp
    ae_mem_ergodicTemperedWienerSet

/-- Sharpness witness separating `ergodicTemperedWienerSet` from `temperedWienerSet`: the zero
tempered path does not belong to `ergodicTemperedWienerSet`. -/
theorem zero_notMem_ergodicTemperedWienerSet :
    (0 : TemperedWienerPath) ∉ ergodicTemperedWienerSet := by
  rintro ⟨htop, -⟩
  have hshift_zero (s : ℝ) : temperedWienerShift s 0 = 0 := by
    ext u
    rw [temperedWienerShift_apply]
    change (0 : TwoSidedWienerPath) (u + s) - (0 : TwoSidedWienerPath) s =
      (0 : TwoSidedWienerPath) u
    simp
  have h0 : Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ouVar (temperedWienerShift s 0)|) / t)
      atTop (𝓝 0) := by simp [hshift_zero]
  have heq : (0 : ℝ) = 1 / Real.sqrt Real.pi := tendsto_nhds_unique h0 htop
  have hpos : (0 : ℝ) < 1 / Real.sqrt Real.pi := by positivity
  linarith

/-- The full-measure strictly shift-invariant ergodic subspace of tempered two-sided Wiener
paths. -/
abbrev ErgodicTemperedWienerPath : Type :=
  {ω : TemperedWienerPath // ω ∈ ergodicTemperedWienerSet}

namespace ErgodicTemperedWienerPath

/-- Function-like coercion from `ErgodicTemperedWienerPath` to `ℝ → ℝ`. -/
instance instFunLike : FunLike ErgodicTemperedWienerPath ℝ ℝ where
  coe ω := ω.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

/-- Every `ω : ErgodicTemperedWienerPath` is continuous as a map `ℝ → ℝ`. -/
instance instContinuousMapClass : ContinuousMapClass ErgodicTemperedWienerPath ℝ ℝ where
  map_continuous ω := map_continuous ω.val

/-- Every `ω : ErgodicTemperedWienerPath` maps `0` to `0`. -/
instance instZeroHomClass : ZeroHomClass ErgodicTemperedWienerPath ℝ ℝ where
  map_zero ω := map_zero ω.val

/-- Extensionality for `ErgodicTemperedWienerPath`. -/
@[ext]
theorem ext {ω₁ ω₂ : ErgodicTemperedWienerPath} (h : ∀ t : ℝ, ω₁ t = ω₂ t) : ω₁ = ω₂ :=
  DFunLike.ext ω₁ ω₂ h

/-- Coercion of `ω.1 : TemperedWienerPath` applied at `t : ℝ` equals `ω t`. -/
@[simp, grind =]
theorem coe_apply (ω : ErgodicTemperedWienerPath) (t : ℝ) : ω.val t = ω t := rfl

/-- Every `ω : ErgodicTemperedWienerPath` vanishes at `0`. -/
@[simp, grind =]
theorem map_zero (ω : ErgodicTemperedWienerPath) : ω 0 = 0 := ω.val.map_zero

/-- The inclusion `Subtype.val : ErgodicTemperedWienerPath → TemperedWienerPath` is continuous. -/
@[continuity, fun_prop]
theorem continuous_val :
    Continuous (Subtype.val : ErgodicTemperedWienerPath → TemperedWienerPath) :=
  continuous_subtypeVal

/-- The inclusion `Subtype.val : ErgodicTemperedWienerPath → TemperedWienerPath` is measurable. -/
@[fun_prop]
theorem measurable_val :
    Measurable (Subtype.val : ErgodicTemperedWienerPath → TemperedWienerPath) :=
  measurable_subtypeVal

/-- The inclusion `Subtype.val : ErgodicTemperedWienerPath → TemperedWienerPath` is a measurable
embedding. -/
theorem measurableEmbedding_val :
    MeasurableEmbedding (Subtype.val : ErgodicTemperedWienerPath → TemperedWienerPath) :=
  MeasurableEmbedding.subtypeVal measurableSet_ergodicTemperedWienerSet

/-- `ErgodicTemperedWienerPath` has a second-countable topology induced from `C(ℝ, ℝ)`. -/
instance instSecondCountableTopology : SecondCountableTopology ErgodicTemperedWienerPath :=
  inferInstance

/-- `ErgodicTemperedWienerPath` is nonempty since `ergodicTemperedWienerSet` has measure `1`. -/
instance instNonempty : Nonempty ErgodicTemperedWienerPath :=
  (nonempty_of_measure_ne_zero
    (by rw [temperedWienerMeasure_ergodicTemperedWienerSet]; exact one_ne_zero)).to_subtype

end ErgodicTemperedWienerPath

/-- Canonical probability measure on `ErgodicTemperedWienerPath`, obtained by restricting
`temperedWienerMeasure` along `Subtype.val`. -/
noncomputable def ergodicTemperedWienerMeasure : Measure ErgodicTemperedWienerPath :=
  temperedWienerMeasure.comap Subtype.val

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ergodicTemperedWienerMeasure`. -/
theorem ergodicTemperedWienerMeasure_def :
    ergodicTemperedWienerMeasure = temperedWienerMeasure.comap Subtype.val := by rfl

/-- `ergodicTemperedWienerMeasure` is a probability measure on `ErgodicTemperedWienerPath`. -/
instance isProbabilityMeasure_ergodicTemperedWienerMeasure :
    IsProbabilityMeasure ergodicTemperedWienerMeasure := by
  rw [ergodicTemperedWienerMeasure_def]
  refine ErgodicTemperedWienerPath.measurableEmbedding_val.isProbabilityMeasure_comap ?_
  simpa only [Subtype.range_coe] using ae_mem_ergodicTemperedWienerSet

/-- Restricted Wiener shift dynamical system on `ErgodicTemperedWienerPath`. -/
def ergodicTemperedWienerShift (t : ℝ) (ω : ErgodicTemperedWienerPath) :
    ErgodicTemperedWienerPath :=
  ⟨temperedWienerShift t ω.val, temperedWienerShift_mem_ergodicTemperedWienerSet t ω.property⟩

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ergodicTemperedWienerShift`. -/
theorem ergodicTemperedWienerShift_def (t : ℝ) (ω : ErgodicTemperedWienerPath) :
    ergodicTemperedWienerShift t ω =
      ⟨temperedWienerShift t ω.val,
        temperedWienerShift_mem_ergodicTemperedWienerSet t ω.property⟩ := by
  rfl

/-- Pointwise evaluation of `ergodicTemperedWienerShift t ω` at `s : ℝ`. -/
@[simp, grind =]
theorem ergodicTemperedWienerShift_apply (t : ℝ) (ω : ErgodicTemperedWienerPath) (s : ℝ) :
    ergodicTemperedWienerShift t ω s = ω (s + t) - ω t :=
  temperedWienerShift_apply t ω.val s

/-- Shifting by `0` is the identity on `ErgodicTemperedWienerPath`. -/
@[simp]
theorem ergodicTemperedWienerShift_zero (ω : ErgodicTemperedWienerPath) :
    ergodicTemperedWienerShift 0 ω = ω := by ext s; simp

/-- Flow property of `ergodicTemperedWienerShift`. -/
theorem ergodicTemperedWienerShift_add (s t : ℝ) (ω : ErgodicTemperedWienerPath) :
    ergodicTemperedWienerShift (s + t) ω =
      ergodicTemperedWienerShift t (ergodicTemperedWienerShift s ω) := by
  ext u; exact DFunLike.congr_fun (temperedWienerShift_add s t ω.val) u

/-- The `n`-th iterate of `ergodicTemperedWienerShift t` equals
`ergodicTemperedWienerShift ((n : ℝ) * t)`. -/
@[simp]
theorem ergodicTemperedWienerShift_iterate (t : ℝ) (n : ℕ) :
    (ergodicTemperedWienerShift t)^[n] = ergodicTemperedWienerShift ((n : ℝ) * t) := by
  induction n with
  | zero => ext ω s; simp
  | succ n ih =>
    ext ω s
    rw [Function.iterate_succ_apply', ih, ← ergodicTemperedWienerShift_add]
    congr 2; push_cast; ring

/-- Joint continuity of `(t, ω) ↦ ergodicTemperedWienerShift t ω`. -/
@[continuity, fun_prop]
theorem continuous_ergodicTemperedWienerShift_uncurry :
    Continuous (fun p : ℝ × ErgodicTemperedWienerPath ↦ ergodicTemperedWienerShift p.1 p.2) :=
  continuous_induced_rng.mpr
    (continuous_temperedWienerShift_uncurry.comp
      (continuous_id.prodMap ErgodicTemperedWienerPath.continuous_val))

/-- Joint Borel measurability of `(t, ω) ↦ ergodicTemperedWienerShift t ω`. -/
@[fun_prop]
theorem measurable_ergodicTemperedWienerShift_uncurry :
    Measurable (fun p : ℝ × ErgodicTemperedWienerPath ↦ ergodicTemperedWienerShift p.1 p.2) :=
  continuous_ergodicTemperedWienerShift_uncurry.measurable

/-- Borel measurability of `ergodicTemperedWienerShift t` for each fixed `t : ℝ`. -/
@[fun_prop]
theorem measurable_ergodicTemperedWienerShift (t : ℝ) :
    Measurable (ergodicTemperedWienerShift t) :=
  measurable_ergodicTemperedWienerShift_uncurry.comp (measurable_const.prodMk measurable_id)

/-- For every `t : ℝ`, `ergodicTemperedWienerShift t` preserves `ergodicTemperedWienerMeasure`. -/
theorem measurePreserving_ergodicTemperedWienerShift (t : ℝ) :
    MeasurePreserving (ergodicTemperedWienerShift t) ergodicTemperedWienerMeasure
      ergodicTemperedWienerMeasure where
  measurable := measurable_ergodicTemperedWienerShift t
  map_eq := by
    let ι : ErgodicTemperedWienerPath → TemperedWienerPath := Subtype.val
    rw [← ErgodicTemperedWienerPath.measurableEmbedding_val.map_injective.eq_iff]
    have hmap_val : ergodicTemperedWienerMeasure.map ι = temperedWienerMeasure := by
      rw [ergodicTemperedWienerMeasure_def,
        map_comap_subtypeVal measurableSet_ergodicTemperedWienerSet]
      exact Measure.restrict_eq_self_of_ae_mem ae_mem_ergodicTemperedWienerSet
    have hcomm : ι ∘ ergodicTemperedWienerShift t = temperedWienerShift t ∘ ι := rfl
    rw [Measure.map_map ErgodicTemperedWienerPath.measurable_val
        (measurable_ergodicTemperedWienerShift t),
      hcomm,
      ← Measure.map_map (measurable_temperedWienerShift t)
        ErgodicTemperedWienerPath.measurable_val,
      hmap_val, (measurePreserving_temperedWienerShift t).map_eq]

/-- For every `t ≠ 0`, `ergodicTemperedWienerShift t` is strongly mixing with respect to
`ergodicTemperedWienerMeasure`. -/
theorem isStronglyMixing_ergodicTemperedWienerShift {t : ℝ} (ht : t ≠ 0) :
    MeasureTheory.IsStronglyMixing (ergodicTemperedWienerShift t) ergodicTemperedWienerMeasure :=
  isStronglyMixing_of_measurableEmbedding_comap
    ErgodicTemperedWienerPath.measurableEmbedding_val ergodicTemperedWienerMeasure_def
    (isStronglyMixing_temperedWienerShift ht) (measurePreserving_ergodicTemperedWienerShift t)
    fun _ ↦ rfl

/-- For every `t ≠ 0`, `ergodicTemperedWienerShift t` is ergodic with respect to
`ergodicTemperedWienerMeasure`. -/
theorem ergodic_ergodicTemperedWienerShift {t : ℝ} (ht : t ≠ 0) :
    Ergodic (ergodicTemperedWienerShift t) ergodicTemperedWienerMeasure :=
  (isStronglyMixing_ergodicTemperedWienerShift ht).ergodic

/-- The forward continuous-time shift semiflow `ergodicTemperedWienerShift` is ergodic with
respect to `ergodicTemperedWienerMeasure`. -/
theorem isErgodicSemiflow_ergodicTemperedWienerShift :
    MeasureTheory.IsErgodicSemiflow ergodicTemperedWienerShift ergodicTemperedWienerMeasure := by
  rw [MeasureTheory.isErgodicSemiflow_iff]
  intro A hA hinv
  exact (ergodic_ergodicTemperedWienerShift one_ne_zero).measure_self_or_compl_eq_zero
    hA.nullMeasurableSet (by rw [hinv 1 zero_le_one])

/-- Stationary Ornstein–Uhlenbeck random variable restricted to `ErgodicTemperedWienerPath`. -/
noncomputable def ergodicOuVar (ω : ErgodicTemperedWienerPath) : ℝ := ouVar ω.val

/-- Definitional expansion of `PaperLib.ProbabilityTheory.ergodicOuVar`. -/
theorem ergodicOuVar_def (ω : ErgodicTemperedWienerPath) : ergodicOuVar ω = ouVar ω.val := by rfl

/-- `ergodicOuVar` is Borel measurable on `ErgodicTemperedWienerPath`. -/
@[fun_prop]
theorem measurable_ergodicOuVar : Measurable ergodicOuVar :=
  measurable_ouVar.comp ErgodicTemperedWienerPath.measurable_val

/-- Under `ergodicTemperedWienerMeasure`, `ergodicOuVar` has centered Gaussian law
`gaussianReal 0 (1 / 2)`. -/
theorem hasLaw_ergodicOuVar :
    HasLaw ergodicOuVar (gaussianReal 0 (1 / 2 : ℝ≥0)) ergodicTemperedWienerMeasure := by
  refine ⟨measurable_ergodicOuVar.aemeasurable, ?_⟩
  have hmap_val : ergodicTemperedWienerMeasure.map Subtype.val = temperedWienerMeasure := by
    rw [ergodicTemperedWienerMeasure_def,
      map_comap_subtypeVal measurableSet_ergodicTemperedWienerSet]
    exact Measure.restrict_eq_self_of_ae_mem ae_mem_ergodicTemperedWienerSet
  have hcomp : ergodicOuVar = ouVar ∘ Subtype.val := rfl
  rw [hcomp, ← Measure.map_map measurable_ouVar ErgodicTemperedWienerPath.measurable_val,
    hmap_val, hasLaw_ouVar_temperedWienerMeasure.map_eq]

/-- For every `ω : ErgodicTemperedWienerPath`, the shifted Ornstein–Uhlenbeck trajectory
`t ↦ ergodicOuVar (ergodicTemperedWienerShift t ω)` is continuous on `ℝ`. -/
@[continuity, fun_prop]
theorem continuous_ergodicOuVar_shift (ω : ErgodicTemperedWienerPath) :
    Continuous (fun t : ℝ ↦ ergodicOuVar (ergodicTemperedWienerShift t ω)) :=
  continuous_ouVar_temperedWienerShift ω.val

/-- Pathwise integrated Langevin identity on `ErgodicTemperedWienerPath`. -/
theorem ergodicOuVar_shift_sub_add_integral (t : ℝ) (ω : ErgodicTemperedWienerPath) :
    ergodicOuVar (ergodicTemperedWienerShift t ω) - ergodicOuVar ω +
      ∫ s in (0 : ℝ)..t, ergodicOuVar (ergodicTemperedWienerShift s ω) = ω t :=
  ouVar_temperedWienerShift_sub_add_integral t ω.val

/-- Forward exponential temperedness of `ergodicOuVar` along `ergodicTemperedWienerShift`. -/
theorem tendsto_exp_neg_mul_abs_ergodicOuVar_shift_atTop
    (ω : ErgodicTemperedWienerPath) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ Real.exp (-γ * t) * |ergodicOuVar (ergodicTemperedWienerShift t ω)|)
      atTop (𝓝 0) :=
  tendsto_exp_neg_mul_abs_ouVar_temperedWienerShift_atTop ω.val hγ

/-- Backward exponential temperedness of `ergodicOuVar` along `ergodicTemperedWienerShift`. -/
theorem tendsto_exp_mul_abs_ergodicOuVar_shift_atBot
    (ω : ErgodicTemperedWienerPath) {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ Real.exp (γ * t) * |ergodicOuVar (ergodicTemperedWienerShift t ω)|)
      atBot (𝓝 0) :=
  tendsto_exp_mul_abs_ouVar_temperedWienerShift_atBot ω.val hγ

/-- Forward ergodic Cesàro limit of `|ergodicOuVar|` for every `ω : ErgodicTemperedWienerPath`. -/
theorem tendsto_integral_abs_ergodicOuVar_div_atTop (ω : ErgodicTemperedWienerPath) :
    Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ergodicOuVar (ergodicTemperedWienerShift s ω)|) / t)
      atTop (𝓝 (1 / Real.sqrt Real.pi)) :=
  (mem_ergodicTemperedWienerSet_iff.mp ω.property).1

/-- Backward ergodic Cesàro limit of `|ergodicOuVar|` for every `ω : ErgodicTemperedWienerPath`. -/
theorem tendsto_integral_abs_ergodicOuVar_div_atBot (ω : ErgodicTemperedWienerPath) :
    Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, |ergodicOuVar (ergodicTemperedWienerShift s ω)|) / t)
      atBot (𝓝 (1 / Real.sqrt Real.pi)) :=
  (mem_ergodicTemperedWienerSet_iff.mp ω.property).2

/-- Forward Cesàro limit of `ergodicOuVar` for every `ω : ErgodicTemperedWienerPath`. -/
theorem tendsto_integral_ergodicOuVar_div_atTop (ω : ErgodicTemperedWienerPath) :
    Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ergodicOuVar (ergodicTemperedWienerShift s ω)) / t)
      atTop (𝓝 0) :=
  tendsto_integral_ouVar_temperedWienerShift_div_atTop ω.val

/-- Backward Cesàro limit of `ergodicOuVar` for every `ω : ErgodicTemperedWienerPath`. -/
theorem tendsto_integral_ergodicOuVar_div_atBot (ω : ErgodicTemperedWienerPath) :
    Tendsto
      (fun t : ℝ ↦ (∫ s in (0 : ℝ)..t, ergodicOuVar (ergodicTemperedWienerShift s ω)) / t)
      atBot (𝓝 0) :=
  tendsto_integral_ouVar_temperedWienerShift_div_atBot ω.val

/-- Damped exponential tail integrability for `ergodicOuVar` on `Set.Iic T`. -/
theorem integrableOn_exp_add_ergodicOuVar_Iic (ω : ErgodicTemperedWienerPath) {c : ℝ}
    (hc : 0 < c) (a b T : ℝ) :
    IntegrableOn (fun s : ℝ ↦
      Real.exp (c * s + a * ergodicOuVar (ergodicTemperedWienerShift s ω) +
        b * ∫ r in s..0, ergodicOuVar (ergodicTemperedWienerShift r ω)))
      (Set.Iic T) volume :=
  integrableOn_exp_add_ouVar_Iic ω.val hc a b T

/-- Tempered exponential pullback tail decay for `ergodicOuVar` as `t → +∞`. -/
theorem tendsto_exp_neg_mul_integral_exp_ergodicOuVar_atTop (ω : ErgodicTemperedWienerPath)
    {γ c : ℝ} (hγ : 0 < γ) (hc : 0 < c) (a b : ℝ) :
    Tendsto (fun t : ℝ ↦
      Real.exp (-γ * t) * ∫ s in Set.Iic (0 : ℝ),
        Real.exp (c * s + a * ergodicOuVar (ergodicTemperedWienerShift (s - t) ω) +
          b * ∫ r in s..0, ergodicOuVar (ergodicTemperedWienerShift (r - t) ω)))
      atTop (𝓝 0) :=
  tendsto_exp_neg_mul_integral_exp_ouVar_atTop ω.val hγ hc a b

end PaperLib.ProbabilityTheory
