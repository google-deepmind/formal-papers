module

public import PaperLib.Dynamics.IteratedFunctionSystem.ExponentialSeparation
public import PaperLib.Dynamics.IteratedFunctionSystem.PostCriticallyFinite
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# Closed-Ball Metric Densities, Euclidean Similarity Scaling, and Self-Similar Measures

This module develops closed-ball metric $s$-densities
$\theta_\mu^s(x, r) := \mu(\overline{B}(x, r)) / (2 r)^s$, automatic bijectivity of positive-ratio
similarities on finite-dimensional real inner product spaces, similarity scaling of Hausdorff and
restricted measures, and the existence, uniqueness, and Markov fixed-point characterization of the
natural self-similar probability measure $\mu^* = \pi_* \nu$ of a contracting-similarity iterated
function system on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`):

1. **Closed-ball metric $s$-densities**: `PaperLib.MeasureTheory.closedBallDensity`,
   `PaperLib.MeasureTheory.closedBallDensity_zero`,
   `PaperLib.MeasureTheory.closedBallDensity_mono_measure`, and
   `PaperLib.MeasureTheory.closedBallDensity_smul`.
2. **Euclidean similarity bijectivity and restricted measure scaling**:
   `PaperLib.Metric.exists_linearIsometryEquiv_of_dist_eq_mul`,
   `PaperLib.Metric.bijective_of_dist_eq_mul`,
   `PaperLib.Metric.image_closedBall_of_bijective_similarity`,
   `PaperLib.MeasureTheory.restrict_image_apply_of_image_inter`,
   `PaperLib.MeasureTheory.restrict_image_apply_image`, and
   `PaperLib.MeasureTheory.closedBallDensity_restrict_image_similarity`.
3. **Natural self-similar measure at Moran's similarity dimension**:
   `PaperLib.Dynamics.sum_rpow_similarityDim`, `PaperLib.Dynamics.ifsNaturalMeasure`,
   `PaperLib.Dynamics.isProbabilityMeasure_ifsNaturalMeasure`,
   `PaperLib.Dynamics.ifsNaturalMeasure_eq_sum_map`,
   `PaperLib.Dynamics.eq_sum_wordsOfLengthFinset_map`,
   `PaperLib.Dynamics.eq_ifsNaturalMeasure_of_eq_sum_map`, and
   `PaperLib.Dynamics.ifsNaturalMeasure_ifsCell_ge`.

## Main definitions

- `PaperLib.MeasureTheory.closedBallDensity`, `PaperLib.MeasureTheory.closedBallDensity_def`
- `PaperLib.Dynamics.simStepPMF`, `PaperLib.Dynamics.simStepPMF_def`
- `PaperLib.Dynamics.simBernoulliMeasure`, `PaperLib.Dynamics.simBernoulliMeasure_def`
- `PaperLib.Dynamics.ifsNaturalMeasure`, `PaperLib.Dynamics.ifsNaturalMeasure_def`

## Main results

- `PaperLib.MeasureTheory.closedBallDensity_zero`,
  `PaperLib.MeasureTheory.closedBallDensity_mono_measure`,
  `PaperLib.MeasureTheory.closedBallDensity_smul`
- `PaperLib.Metric.exists_linearIsometryEquiv_of_dist_eq_mul`,
  `PaperLib.Metric.bijective_of_dist_eq_mul`,
  `PaperLib.Metric.image_closedBall_of_bijective_similarity`
- `PaperLib.MeasureTheory.restrict_image_apply_of_image_inter`,
  `PaperLib.MeasureTheory.restrict_image_apply_image`,
  `PaperLib.MeasureTheory.closedBallDensity_restrict_image_similarity`
- `PaperLib.Dynamics.sum_rpow_similarityDim`,
  `PaperLib.Dynamics.isProbabilityMeasure_simBernoulliMeasure`,
  `PaperLib.Dynamics.isProbabilityMeasure_ifsNaturalMeasure`,
  `PaperLib.Dynamics.ifsNaturalMeasure_attractor_compl`,
  `PaperLib.Dynamics.ifsNaturalMeasure_attractor`,
  `PaperLib.Dynamics.ifsNaturalMeasure_bernoulli_prefix`,
  `PaperLib.Dynamics.ifsNaturalMeasure_eq_sum_map`,
  `PaperLib.Dynamics.eq_sum_wordsOfLengthFinset_map`,
  `PaperLib.Dynamics.eq_ifsNaturalMeasure_of_eq_sum_map`,
  `PaperLib.Dynamics.ifsNaturalMeasure_ifsCell_ge`

## References

- J. E. Hutchinson, *Fractals and self similarity*, Indiana Univ. Math. J. **30** (1981), 713–747.
- P. Mattila, *Geometry of Sets and Measures in Euclidean Spaces*, Cambridge Univ. Press, 1995,
  `doi:10.1017/cbo9780511623813`, ISBN 0-521-46576-1.
- K. Falconer, *Fractal Geometry: Mathematical Foundations and Applications*, 3rd ed., Wiley, 2014,
  ISBN 978-1-119-94239-9.
- H. Federer, *Geometric Measure Theory*, Springer, 1969/1996, `doi:10.1007/978-3-642-62010-2`.
* Marta Llorente, María Eugenia Mera, Manuel Morán, *On the Centred Hausdorff Measure of the
  Sierpinski Gasket*, arXiv:2301.08298 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set TopologicalSpace
open scoped ENNReal MeasureTheory NNReal Topology

/-! ### Section 1: Closed-Ball Metric $s$-Densities -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section ClosedBallDensity

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- The closed-ball $s$-density $\theta_\mu^s(x, r) := \mu(\overline{B}(x, r)) / (2 r)^s \in
[0, \infty]$ of a measure $\mu$ at center $x$ and radius $r$. -/
noncomputable def closedBallDensity (μ : Measure X) (s : ℝ) (x : X) (r : ℝ) : ℝ≥0∞ :=
  μ (Metric.closedBall x r) / ENNReal.ofReal (2 * r) ^ s

/-- Definitional unfolding of `PaperLib.MeasureTheory.closedBallDensity`. -/
theorem closedBallDensity_def (μ : Measure X) (s : ℝ) (x : X) (r : ℝ) :
    closedBallDensity μ s x r = μ (Metric.closedBall x r) / ENNReal.ofReal (2 * r) ^ s := by rfl

/-- The zero measure has zero closed-ball $s$-density everywhere. -/
@[simp] theorem closedBallDensity_zero (s : ℝ) (x : X) (r : ℝ) :
    closedBallDensity (0 : Measure X) s x r = 0 := by simp [closedBallDensity]

/-- Monotonicity of `PaperLib.MeasureTheory.closedBallDensity` with respect to the measure. -/
theorem closedBallDensity_mono_measure {μ ν : Measure X} (hμν : μ ≤ ν) (s : ℝ) (x : X) (r : ℝ) :
    closedBallDensity μ s x r ≤ closedBallDensity ν s x r :=
  ENNReal.div_le_div_right (hμν (Metric.closedBall x r)) _

/-- Scaling a measure by a constant $c \in [0, \infty]$ scales
`PaperLib.MeasureTheory.closedBallDensity` by $c$. -/
theorem closedBallDensity_smul (μ : Measure X) (c : ℝ≥0∞) (s : ℝ) (x : X) (r : ℝ) :
    closedBallDensity (c • μ) s x r = c * closedBallDensity μ s x r := by
  simp only [closedBallDensity, smul_apply, smul_eq_mul, mul_div_assoc]

end ClosedBallDensity

end PaperLib.MeasureTheory

/-! ### Section 2: Similarity Bijectivity and Metric $s$-Measure Scaling -/

namespace PaperLib.Metric

section InnerProductSimilarity

/-- Decomposition of a positive-ratio similarity $h : V \to V$ on a finite-dimensional real inner
product space as $h(x) = r\,L(x) + h(0)$ for a linear isometry equivalence $L : V \simeq_{li} V$. -/
theorem exists_linearIsometryEquiv_of_dist_eq_mul {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {h : V → V} {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) :
    ∃ L : V ≃ₗᵢ[ℝ] V, ∀ x : V, h x = r • L x + h 0 := by
  let L0 : V → V := fun x ↦ r⁻¹ • (h x - h 0)
  have hL0_norm_sub : ∀ x y : V, ‖L0 x - L0 y‖ = ‖x - y‖ := fun x y ↦ by
    dsimp [L0]
    rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le,
      ← dist_eq_norm, ← dist_eq_norm, hdist x y, inv_mul_cancel_left₀ hr.ne']
  have hL0_zero : L0 0 = 0 := by simp [L0]
  have hL0_norm : ∀ x : V, ‖L0 x‖ = ‖x‖ := fun x ↦ by simpa [hL0_zero] using hL0_norm_sub x 0
  have hL0_inner : ∀ x y : V, inner ℝ (L0 x) (L0 y) = inner ℝ x y := fun x y ↦ by
    have h1 := norm_sub_sq_real (L0 x) (L0 y)
    have h2 := norm_sub_sq_real x y
    rw [hL0_norm_sub x y, hL0_norm x, hL0_norm y] at h1
    linarith
  have hL0_add : ∀ x y : V, L0 (x + y) = L0 x + L0 y := fun x y ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    have h1 := norm_sub_sq_real (L0 (x + y)) (L0 x + L0 y)
    have h2 := norm_add_sq_real (L0 x) (L0 y)
    have h3 := norm_add_sq_real x y
    rw [inner_add_right, hL0_norm, hL0_inner, hL0_inner, inner_add_left, inner_add_left,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x y] at h1
    rw [hL0_norm, hL0_norm, hL0_inner] at h2
    linarith
  have hL0_smul : ∀ (a : ℝ) (x : V), L0 (a • x) = a • L0 x := fun a x ↦ by
    rw [← sub_eq_zero, ← norm_eq_zero, ← sq_eq_zero_iff]
    have h1 := norm_sub_sq_real (L0 (a • x)) (a • L0 x)
    rw [hL0_norm, inner_smul_right, hL0_inner, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h1
    have h2 : ‖a • L0 x‖ ^ 2 = a ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_smul, hL0_norm, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [h2] at h1
    ring_nf at h1
    exact h1
  let Lmap : V →ₗ[ℝ] V := { toFun := L0, map_add' := hL0_add, map_smul' := hL0_smul }
  have hL_inj : Function.Injective Lmap := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx; rw [LinearMap.mem_ker] at hx
    exact norm_eq_zero.mp ((hL0_norm x).symm.trans (norm_eq_zero.mpr hx))
  refine ⟨{ LinearEquiv.ofBijective Lmap ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩ with
    norm_map' := hL0_norm }, fun x ↦ ?_⟩
  change h x = r • (r⁻¹ • (h x - h 0)) + h 0
  rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- Every positive-ratio similarity $h : V \to V$ on a finite-dimensional real inner product space
is bijective. -/
theorem bijective_of_dist_eq_mul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {h : V → V} {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) :
    Function.Bijective h := by
  obtain ⟨L, hL⟩ := exists_linearIsometryEquiv_of_dist_eq_mul hr hdist
  refine ⟨fun x y hxy ↦ L.injective (smul_right_injective V hr.ne'
      (add_right_cancel (by rw [← hL x, ← hL y, hxy]))),
    fun z ↦ ⟨L.symm (r⁻¹ • (z - h 0)), ?_⟩⟩
  rw [hL, L.apply_symm_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul, sub_add_cancel]

/-- Image of a closed ball under a bijective similarity of ratio $r > 0$:
$h(\overline{B}(x, d)) = \overline{B}(h(x), r d)$. -/
theorem image_closedBall_of_bijective_similarity {X Y : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y] {h : X → Y} (hbij : Function.Bijective h) {r : ℝ} (hr : 0 < r)
    (hdist : ∀ x y, dist (h x) (h y) = r * dist x y) (x : X) (d : ℝ) :
    h '' Metric.closedBall x d = Metric.closedBall (h x) (r * d) := by
  ext y; constructor
  · rintro ⟨z, hz, rfl⟩; rw [Metric.mem_closedBall, hdist]
    exact mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hz) hr.le
  · intro hy; obtain ⟨z, rfl⟩ := hbij.2 y
    refine ⟨z, Metric.mem_closedBall.mpr ?_, rfl⟩
    have h1 := Metric.mem_closedBall.mp hy; rw [hdist] at h1; exact le_of_mul_le_mul_left h1 hr

end InnerProductSimilarity

end PaperLib.Metric

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

section SimilarityScaling

/-- Restricted-measure similarity scaling under the invariant-intersection condition
$h(A \cap E) = h(A) \cap E$. -/
theorem restrict_image_apply_of_image_inter {X : Type*} [MeasurableSpace X]
    {α : Measure X} {h : X → X} {c : ℝ≥0∞}
    (hα : ∀ B : Set X, α (h '' B) = c * α B) {E A : Set X} (hE : MeasurableSet E)
    (hAE : h '' (A ∩ E) = (h '' A) ∩ E) :
    (α.restrict E) (h '' A) = c * (α.restrict E) A := by
  rw [Measure.restrict_apply' hE, Measure.restrict_apply' hE, ← hAE, hα]

/-- Restricted-measure similarity scaling across $E \mapsto h(E)$ for injective maps $h$:
$(\alpha\lfloor_{h(E)})(h(A)) = c\,(\alpha\lfloor_E)(A)$. -/
theorem restrict_image_apply_image {X : Type*} [MeasurableSpace X]
    {α : Measure X} {h : X → X} (hinj : Function.Injective h) {c : ℝ≥0∞}
    (hα : ∀ B : Set X, α (h '' B) = c * α B) {E A : Set X}
    (hE : MeasurableSet E) (hEh : MeasurableSet (h '' E)) :
    (α.restrict (h '' E)) (h '' A) = c * (α.restrict E) A := by
  rw [Measure.restrict_apply' hEh, Measure.restrict_apply' hE, ← Set.image_inter hinj, hα]

/-- Closed-ball $s$-density invariance under bijective positive-ratio similarities:
$\theta_{\alpha\lfloor_{h(E)}}^s(h(x), r d) = \theta_{\alpha\lfloor_E}^s(x, d)$. -/
theorem closedBallDensity_restrict_image_similarity {X : Type*} [PseudoMetricSpace X]
    [MeasurableSpace X] {α : Measure X} {h : X → X} (hbij : Function.Bijective h)
    {r : ℝ} (hr : 0 < r) (hdist : ∀ x y, dist (h x) (h y) = r * dist x y)
    {s : ℝ} (hα : ∀ B : Set X, α (h '' B) = ENNReal.ofReal r ^ s * α B)
    {E : Set X} (hE : MeasurableSet E) (hEh : MeasurableSet (h '' E))
    (x : X) (d : ℝ) :
    closedBallDensity (α.restrict (h '' E)) s (h x) (r * d) =
      closedBallDensity (α.restrict E) s x d := by
  rw [closedBallDensity_def, closedBallDensity_def,
    ← PaperLib.Metric.image_closedBall_of_bijective_similarity hbij hr hdist x d,
    restrict_image_apply_image hbij.1 hα hE hEh]
  have hrpow : ENNReal.ofReal (2 * (r * d)) ^ s =
      ENNReal.ofReal r ^ s * ENNReal.ofReal (2 * d) ^ s := by
    rcases lt_or_ge 0 d with hd | hd
    · rw [show 2 * (r * d) = r * (2 * d) by ring,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < r * (2 * d)),
        ENNReal.ofReal_rpow_of_pos hr,
        ENNReal.ofReal_rpow_of_pos (by positivity : 0 < 2 * d),
        Real.mul_rpow hr.le (by positivity : 0 ≤ 2 * d),
        ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]
    · have h1 : 2 * (r * d) ≤ 0 := by nlinarith
      have h2 : 2 * d ≤ 0 := by linarith
      rw [ENNReal.ofReal_of_nonpos h1, ENNReal.ofReal_of_nonpos h2]
      rcases lt_trichotomy s 0 with hs | rfl | hs
      · rw [ENNReal.zero_rpow_of_neg hs,
          ENNReal.mul_top (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne']
      · simp
      · rw [ENNReal.zero_rpow_of_pos hs, mul_zero]
  rw [hrpow]
  exact ENNReal.mul_div_mul_left _ _
    (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hr) ENNReal.ofReal_ne_top).ne'
    (ENNReal.rpow_ne_top_of_ne_zero (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top)

end SimilarityScaling

end PaperLib.MeasureTheory

/-! ### Section 3: Similarity Dimension and Natural Self-Similar Measure -/

section DynamicsScope

open _root_.MeasureTheory _root_.Dynamics PaperLib.MeasureTheory

namespace PaperLib.Dynamics

section SimilarityDim

/-- Moran's equation $\sum_{i \in \iota} r_i^s = 1$ for `Dynamics.similarityDim` when
$|\iota| \ge 2$. -/
theorem sum_rpow_similarityDim {ι : Type*} [Fintype ι] (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    ∑ i : ι, r i ^ similarityDim r = 1 := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  exact sum_rpow_similarityDim_eq_one hr0 hr1

end SimilarityDim

section NaturalSelfSimilarMeasure

variable {ι : Type*} [Fintype ι] [MeasurableSpace ι]

/-- One-step symbol probability mass function $p(i) = r_i^s$ ($s = \dim_{\mathrm{sim}}$). -/
noncomputable def simStepPMF (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) : PMF ι :=
  PMF.ofFintype (fun i ↦ ENNReal.ofReal (r i ^ similarityDim r)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hr0 i).le _,
      sum_rpow_similarityDim hcard hr0 hr1, ENNReal.ofReal_one])

omit [MeasurableSpace ι] in
/-- Definitional unfolding of `PaperLib.Dynamics.simStepPMF`. -/
theorem simStepPMF_def (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    simStepPMF hcard hr0 hr1 =
      PMF.ofFintype (fun i ↦ ENNReal.ofReal (r i ^ similarityDim r)) (by
        rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hr0 i).le _,
          sum_rpow_similarityDim hcard hr0 hr1, ENNReal.ofReal_one]) := by rfl

/-- Bernoulli product probability measure $\nu = \bigotimes_{k \in \mathbb{N}} p$ on
$\iota^{\mathbb{N}}$. -/
noncomputable def simBernoulliMeasure (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) : Measure (ℕ → ι) :=
  Measure.infinitePi (fun _ : ℕ ↦ (simStepPMF hcard hr0 hr1).toMeasure)

/-- Definitional unfolding of `PaperLib.Dynamics.simBernoulliMeasure`. -/
theorem simBernoulliMeasure_def (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    simBernoulliMeasure hcard hr0 hr1 =
      Measure.infinitePi (fun _ : ℕ ↦ (simStepPMF hcard hr0 hr1).toMeasure) := by rfl

/-- `PaperLib.Dynamics.simBernoulliMeasure` is a probability measure. -/
theorem isProbabilityMeasure_simBernoulliMeasure (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    IsProbabilityMeasure (simBernoulliMeasure hcard hr0 hr1) := by
  dsimp [simBernoulliMeasure]; infer_instance

/-- The natural self-similar Borel probability measure $\mu^* = \pi_* \nu$ on
`EuclideanSpace ℝ (Fin n)` associated with a finite contracting-similarity IFS ($|\iota| \ge 2$),
obtained by pushing forward the Bernoulli product measure with weights $r_i^s$ along the coding
map. -/
noncomputable def ifsNaturalMeasure [Nonempty ι] {n : ℕ} (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    Measure (EuclideanSpace ℝ (Fin n)) :=
  (simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).map
    (existsUnique_codingMap (isHyperbolicIFSWith_of_isContractingSimilarity hsim)).choose

/-- Definitional unfolding of `PaperLib.Dynamics.ifsNaturalMeasure`. -/
theorem ifsNaturalMeasure_def [Nonempty ι] {n : ℕ} (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    ifsNaturalMeasure hcard hsim =
      (simBernoulliMeasure hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one)).map
        (existsUnique_codingMap (isHyperbolicIFSWith_of_isContractingSimilarity hsim)).choose := by
  rfl

private lemma seqRestrict_getElem {α : Type*} (ω : ℕ → α) (n k : ℕ) (hk : k < n) :
    (seqRestrict ω n)[k]'(by rw [length_seqRestrict]; exact hk) = ω k := by
  induction n generalizing ω k with
  | zero => omega
  | succ n ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih (seqShift ω) k (Nat.succ_lt_succ_iff.mp hk)

private lemma seqRestrict_eq_of_forall {α : Type*} (ω : ℕ → α) (w : Word α)
    (hω : ∀ k (hk : k < w.length), ω k = w[k]) :
    seqRestrict ω w.length = w := by
  induction w generalizing ω with
  | nil => rfl
  | cons a u ih =>
    rw [List.length_cons, seqRestrict_succ]
    congr 1
    · exact hω 0 (Nat.zero_lt_succ _)
    · exact ih (seqShift ω) fun k hk ↦ hω (k + 1) (Nat.succ_lt_succ hk)

variable [MeasurableSingletonClass ι]

private lemma measurable_codingMap_of_sim [Nonempty ι] {n : ℕ}
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    Measurable
      (existsUnique_codingMap (isHyperbolicIFSWith_of_isContractingSimilarity hsim)).choose := by
  classical
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  let x₀ : EuclideanSpace ℝ (Fin n) := hifs.attractor.nonempty.some
  let approx : ℕ → (ℕ → ι) → EuclideanSpace ℝ (Fin n) := fun k ω ↦ wordMap f (seqRestrict ω k) x₀
  have hmeas_approx : ∀ k : ℕ, Measurable (approx k) := fun k ↦ by
    have hcomp : approx k = (fun a : Fin k → ι ↦ wordMap f (List.ofFn a) x₀) ∘
        (fun ω (m : Fin k) ↦ ω m.val) := by
      funext ω; simp only [Function.comp_apply, approx]
      refine congr_arg (fun w ↦ wordMap f w x₀) ?_
      apply List.ext_getElem
      · simp [length_seqRestrict]
      · intro idx h1 h2
        have hidx : idx < k := by simpa [length_seqRestrict] using h1
        rw [List.getElem_ofFn, seqRestrict_getElem ω k idx hidx]
    rw [hcomp]
    exact (measurable_of_countable _).comp
      (Measurable.of_eval fun m ↦ measurable_pi_apply m.val)
  let rmax : ℝ := Finset.univ.sup' hne r
  have hrmax0 : 0 ≤ rmax := (hsim hne.choose).pos.le.trans (Finset.le_sup' r hne.choose_spec)
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hsim i).lt_one
  have hlim : Tendsto
      (fun k : ℕ ↦ rmax ^ k * Metric.diam (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))))
      atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const
      (Metric.diam (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))))
  refine measurable_of_tendsto_metrizable' atTop hmeas_approx (tendsto_pi_nhds.mpr fun ω ↦ ?_)
  rw [Metric.tendsto_nhds]; intro ε hε
  obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hlim).2 ε hε)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  have hω_eq : π ω = wordMap f (seqRestrict ω k) (π (seqShift^[k] ω)) := by
    conv_lhs => rw [← seqAppendWord_seqRestrict_seqShift ω k]
    exact hπ.map_seqAppendWord _ _
  have hdist_eq : ∀ (w : Word ι) (u v : EuclideanSpace ℝ (Fin n)),
      dist (wordMap f w u) (wordMap f w v) = wordProd r w * dist u v := fun w u v ↦ by
    induction w with
    | nil => simp
    | cons i u' ih =>
      rw [wordMap_cons, Function.comp_apply, Function.comp_apply,
        wordProd_cons, (hsim i).dist_eq, ih, mul_assoc]
  have hwp_le : wordProd r (seqRestrict ω k) ≤ rmax ^ k := by
    have h1 : ∀ w : Word ι, wordProd r w ≤ rmax ^ w.length := fun w ↦ by
      induction w with
      | nil => simp
      | cons i u' ih =>
        rw [wordProd_cons, List.length_cons, pow_succ']
        exact mul_le_mul (Finset.le_sup' r (Finset.mem_univ i)) ih
          (wordProd_nonneg (fun j ↦ (hsim j).pos.le) u') hrmax0
    simpa [length_seqRestrict] using h1 (seqRestrict ω k)
  change dist (approx k ω) (π ω) < ε
  rw [hω_eq, hdist_eq]
  calc wordProd r (seqRestrict ω k) * dist x₀ (π (seqShift^[k] ω))
      ≤ rmax ^ k * Metric.diam (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))) :=
        mul_le_mul hwp_le (Metric.dist_le_diam_of_mem hifs.attractor.isCompact.isBounded
          hifs.attractor.nonempty.some_mem (hπ.mem_attractor _)) dist_nonneg (pow_nonneg hrmax0 k)
    _ < ε := hK k hk

/-- `PaperLib.Dynamics.ifsNaturalMeasure` is a Borel probability measure. -/
theorem isProbabilityMeasure_ifsNaturalMeasure [Nonempty ι] {n : ℕ}
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    IsProbabilityMeasure (ifsNaturalMeasure hcard hsim) := by
  have := isProbabilityMeasure_simBernoulliMeasure hcard (fun i ↦ (hsim i).pos)
    (fun i ↦ (hsim i).lt_one)
  exact ⟨by
    rw [ifsNaturalMeasure_def, Measure.map_apply (measurable_codingMap_of_sim hsim)
      MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- Support containment: the complement of the attractor has zero
`PaperLib.Dynamics.ifsNaturalMeasure`. -/
theorem ifsNaturalMeasure_attractor_compl [Nonempty ι] {n : ℕ}
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    ifsNaturalMeasure hcard hsim
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n)))ᶜ = 0 := by
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  rw [ifsNaturalMeasure_def,
    Measure.map_apply (measurable_codingMap_of_sim hsim)
      hifs.attractor.isCompact.isClosed.measurableSet.compl]
  have hemp : π ⁻¹' ((hifs.attractor : Set (EuclideanSpace ℝ (Fin n)))ᶜ) = ∅ := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false, not_not]
    exact hπ.mem_attractor ω
  rw [hemp, measure_empty]

/-- Total measure of the attractor equals $1$ under `PaperLib.Dynamics.ifsNaturalMeasure`. -/
theorem ifsNaturalMeasure_attractor [Nonempty ι] {n : ℕ}
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    ifsNaturalMeasure hcard hsim
      ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
        Set (EuclideanSpace ℝ (Fin n))) = 1 := by
  have := isProbabilityMeasure_ifsNaturalMeasure hcard hsim
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  have hcomp := ifsNaturalMeasure_attractor_compl hcard hsim
  rw [prob_compl_eq_zero_iff hifs.attractor.isCompact.isClosed.measurableSet] at hcomp
  exact hcomp

/-- Cylinder prefix probability under the Bernoulli product measure on $\iota^{\mathbb{N}}$. -/
theorem ifsNaturalMeasure_bernoulli_prefix (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) (w : Word ι) :
    simBernoulliMeasure hcard hr0 hr1 {ω : ℕ → ι | ∀ k (hk : k < w.length), ω k = w[k]} =
      ENNReal.ofReal (wordProd r w ^ similarityDim r) := by
  classical
  have hset : {ω : ℕ → ι | ∀ k (hk : k < w.length), ω k = w[k]} =
      Set.pi (Finset.range w.length)
        (fun k ↦ if hk : k < w.length then ({w[k]} : Set ι) else Set.univ) := by
    ext ω; simp only [Set.mem_ofPred_eq, Set.mem_pi]
    exact ⟨fun h k hk ↦ by have hk' := Finset.mem_range.mp hk; simp [hk', h k hk'],
      fun h k hk ↦ by simpa [hk] using h k (Finset.mem_range.mpr hk)⟩
  rw [hset, simBernoulliMeasure, Measure.infinitePi_pi _ (fun _ _ ↦ by measurability)]
  clear hset
  induction w with
  | nil => simp
  | cons a u ih =>
    simp only [List.length_cons]
    rw [Finset.prod_range_succ', wordProd_cons,
      Real.mul_rpow (hr0 a).le (wordProd_nonneg (fun i ↦ (hr0 i).le) u),
      ENNReal.ofReal_mul (Real.rpow_nonneg (hr0 a).le _), mul_comm]
    congr 1
    · simp [simStepPMF]
    · simpa [Nat.add_lt_add_iff_right] using ih

private lemma measure_finset_sum_apply {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) (E : Set β) :
    (∑ i ∈ s, μ i) E = ∑ i ∈ s, μ i E := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma measure_map_finset_sum {α β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {g : β → γ} (hg : Measurable g) (s : Finset α) (μ : α → Measure β) :
    (∑ i ∈ s, μ i).map g = ∑ i ∈ s, (μ i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Measure.map_add _ _ hg, ih]

private lemma simBernoulliMeasure_eq_sum_map_seqPrepend (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} (hr0 : ∀ i, 0 < r i) (hr1 : ∀ i, r i < 1) :
    simBernoulliMeasure hcard hr0 hr1 =
      ∑ i : ι, ENNReal.ofReal (r i ^ similarityDim r) •
        (simBernoulliMeasure hcard hr0 hr1).map (seqPrepend i) := by
  classical
  let s := similarityDim r
  let p := simStepPMF hcard hr0 hr1
  let ν := simBernoulliMeasure hcard hr0 hr1
  have hprep_meas : ∀ i : ι, Measurable (seqPrepend i) := fun i ↦ by
    refine Measurable.of_eval fun k ↦ ?_
    cases k with | zero => exact measurable_const | succ m => exact measurable_pi_apply m
  have hsum_one : ∑ i : ι, ENNReal.ofReal (r i ^ s) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ Real.rpow_nonneg (hr0 i).le _,
      sum_rpow_similarityDim hcard hr0 hr1, ENNReal.ofReal_one]
  refine (Measure.eq_infinitePi (fun _ : ℕ ↦ p.toMeasure) fun I t ht ↦ ?_).symm
  rw [measure_finset_sum_apply]
  simp only [smul_apply, smul_eq_mul,
    Measure.map_apply (hprep_meas _) (MeasurableSet.pi I.countable_toSet fun i hi ↦ ht i hi)]
  by_cases h0 : (0 : ℕ) ∈ I
  · let J : Finset ℕ := (I.erase 0).image Nat.pred
    have hpre : ∀ i : ι, (seqPrepend i) ⁻¹' (Set.pi I t) =
        if i ∈ t 0 then Set.pi J (fun k ↦ t (k + 1)) else ∅ := fun i ↦ by
      ext ω; split_ifs with hi
      · simp only [Set.mem_preimage, Set.mem_pi]
        constructor
        · intro h k hk
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
          have h1 := h m (Finset.mem_erase.mp hm).2
          rw [← hm1, seqPrepend_succ] at h1
          simpa [Nat.pred_eq_sub_one, hm1] using h1
        · intro h m hmI
          rcases eq_or_ne m 0 with rfl | hm0
          · simpa [seqPrepend_zero] using hi
          · have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
            have hkJ : m - 1 ∈ J := Finset.mem_image.mpr ⟨m, Finset.mem_erase.mpr ⟨hm0, hmI⟩, rfl⟩
            have h1 := h (m - 1) hkJ
            rw [hm1] at h1
            rw [← hm1, seqPrepend_succ, hm1]
            exact h1
      · simp only [Set.mem_preimage, Set.mem_pi, Set.mem_empty_iff_false, iff_false, not_forall]
        exact ⟨0, h0, by simpa [seqPrepend_zero] using hi⟩
    have hνJ : ν (Set.pi J (fun k ↦ t (k + 1))) = ∏ m ∈ I.erase 0, p.toMeasure (t m) := by
      rw [show ν = Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) from rfl,
        Measure.infinitePi_pi _ (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
          exact ht m (Finset.mem_erase.mp hm).2)]
      refine Finset.prod_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨m, hm, rfl⟩
          have hm0 : m ≠ 0 := (Finset.mem_erase.mp hm).1
          rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
          exact hm)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun m hm ↦ ⟨m - 1, Finset.mem_image.mpr ⟨m, hm, rfl⟩,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finset.mem_erase.mp hm).1)⟩)
        (fun _ _ ↦ rfl)
    have hp0 : ∑ i : ι, ENNReal.ofReal (r i ^ s) * (if i ∈ t 0 then (1 : ℝ≥0∞) else 0) =
        p.toMeasure (t 0) := by
      rw [p.toMeasure_apply (ht 0 h0), tsum_eq_sum (s := Finset.univ)
        (fun i hi ↦ absurd (Finset.mem_univ i) hi)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi <;> simp [hi, p, simStepPMF, s]
    calc (∑ i : ι, ENNReal.ofReal (r i ^ s) * ν ((seqPrepend i) ⁻¹' Set.pi I t))
        = ∑ i : ι, (ENNReal.ofReal (r i ^ s) * (if i ∈ t 0 then (1 : ℝ≥0∞) else 0)) *
            (∏ m ∈ I.erase 0, p.toMeasure (t m)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [hpre i]; split_ifs <;> simp [hνJ]
      _ = (∑ i : ι, ENNReal.ofReal (r i ^ s) * (if i ∈ t 0 then (1 : ℝ≥0∞) else 0)) *
            (∏ m ∈ I.erase 0, p.toMeasure (t m)) := (Finset.sum_mul _ _ _).symm
      _ = p.toMeasure (t 0) * (∏ m ∈ I.erase 0, p.toMeasure (t m)) := by rw [hp0]
      _ = ∏ m ∈ I, p.toMeasure (t m) := Finset.mul_prod_erase I (fun m ↦ p.toMeasure (t m)) h0
  · let J : Finset ℕ := I.image Nat.pred
    have hpre : ∀ i : ι, (seqPrepend i) ⁻¹' (Set.pi I t) = Set.pi J (fun k ↦ t (k + 1)) :=
      fun i ↦ by
      ext ω; simp only [Set.mem_preimage, Set.mem_pi]
      constructor
      · intro h k hk
        rcases Finset.mem_image.mp hk with ⟨m, hmI, rfl⟩
        have hm0 : m ≠ 0 := fun hm ↦ h0 (hm ▸ hmI)
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
        have h1 := h m hmI
        rw [← hm1, seqPrepend_succ] at h1
        simpa [Nat.pred_eq_sub_one, hm1] using h1
      · intro h m hmI
        have hm0 : m ≠ 0 := fun hm ↦ h0 (hm ▸ hmI)
        have hm1 : m - 1 + 1 = m := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)
        have hkJ : m - 1 ∈ J := Finset.mem_image.mpr ⟨m, hmI, rfl⟩
        have h1 := h (m - 1) hkJ
        rw [hm1] at h1
        rw [← hm1, seqPrepend_succ, hm1]
        exact h1
    have hνJ : ν (Set.pi J (fun k ↦ t (k + 1))) = ∏ m ∈ I, p.toMeasure (t m) := by
      rw [show ν = Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) from rfl,
        Measure.infinitePi_pi _ (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨m, hmI, rfl⟩
          have hm0 : m ≠ 0 := fun hm ↦ h0 (hm ▸ hmI)
          rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
          exact ht m hmI)]
      refine Finset.prod_bij (fun k _ ↦ k + 1)
        (fun k hk ↦ by
          rcases Finset.mem_image.mp hk with ⟨m, hmI, rfl⟩
          have hm0 : m ≠ 0 := fun hm ↦ h0 (hm ▸ hmI)
          rw [Nat.pred_eq_sub_one, Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hm0)]
          exact hmI)
        (fun _ _ _ _ h ↦ Nat.succ.inj h)
        (fun m hmI ↦ ⟨m - 1, Finset.mem_image.mpr ⟨m, hmI, rfl⟩,
          Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr fun hm ↦ h0 (hm ▸ hmI))⟩)
        (fun _ _ ↦ rfl)
    calc (∑ i : ι, ENNReal.ofReal (r i ^ s) * ν ((seqPrepend i) ⁻¹' Set.pi I t))
        = (∑ i : ι, ENNReal.ofReal (r i ^ s)) * (∏ m ∈ I, p.toMeasure (t m)) := by
          simp_rw [hpre, hνJ]; exact (Finset.sum_mul _ _ _).symm
      _ = ∏ m ∈ I, p.toMeasure (t m) := by rw [hsum_one, one_mul]

/-- Markov fixed-point identity for `PaperLib.Dynamics.ifsNaturalMeasure`:
$\mu^* = \sum_{i \in \iota} r_i^s (f_i)_* \mu^*$. -/
theorem ifsNaturalMeasure_eq_sum_map [Nonempty ι] {n : ℕ} (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) :
    ifsNaturalMeasure hcard hsim =
      ∑ i : ι, ENNReal.ofReal (r i ^ similarityDim r) •
        (ifsNaturalMeasure hcard hsim).map (f i) := by
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  have hπ_meas : Measurable π := measurable_codingMap_of_sim hsim
  have hprep_meas : ∀ i : ι, Measurable (seqPrepend i) := fun i ↦ by
    refine Measurable.of_eval fun k ↦ ?_
    cases k with | zero => exact measurable_const | succ m => exact measurable_pi_apply m
  have hf_meas : ∀ i : ι, Measurable (f i) := fun i ↦ (hsim i).continuous.measurable
  conv_lhs =>
    rw [ifsNaturalMeasure_def,
      simBernoulliMeasure_eq_sum_map_seqPrepend hcard (fun i ↦ (hsim i).pos)
        (fun i ↦ (hsim i).lt_one),
      measure_map_finset_sum hπ_meas (Finset.univ : Finset ι)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc (ENNReal.ofReal (r i ^ similarityDim r) •
        (simBernoulliMeasure hcard (fun j ↦ (hsim j).pos)
          (fun j ↦ (hsim j).lt_one)).map (seqPrepend i)).map π
      = ENNReal.ofReal (r i ^ similarityDim r) •
          ((simBernoulliMeasure hcard (fun j ↦ (hsim j).pos)
            (fun j ↦ (hsim j).lt_one)).map (seqPrepend i)).map π :=
        Measure.map_smul (hf := hπ_meas.aemeasurable) _
    _ = ENNReal.ofReal (r i ^ similarityDim r) •
          (simBernoulliMeasure hcard (fun j ↦ (hsim j).pos)
            (fun j ↦ (hsim j).lt_one)).map (π ∘ seqPrepend i) := by
          rw [Measure.map_map hπ_meas (hprep_meas i)]
    _ = ENNReal.ofReal (r i ^ similarityDim r) •
          (simBernoulliMeasure hcard (fun j ↦ (hsim j).pos)
            (fun j ↦ (hsim j).lt_one)).map (f i ∘ π) := by
          rw [show π ∘ seqPrepend i = f i ∘ π from funext (hπ.map_seqPrepend i)]
    _ = ENNReal.ofReal (r i ^ similarityDim r) • (ifsNaturalMeasure hcard hsim).map (f i) := by
          rw [← Measure.map_map (hf_meas i) hπ_meas, ← ifsNaturalMeasure_def]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma wordsOfLengthFinset_succ_eq_biUnion [DecidableEq ι] (k : ℕ) :
    wordsOfLengthFinset ι (k + 1) =
      (wordsOfLengthFinset ι k).biUnion fun w ↦ Finset.univ.image fun i : ι ↦ w ++ [i] := by
  rw [Finset.ext_iff]; intro u
  simp only [mem_wordsOfLengthFinset_iff, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_univ, true_and]
  constructor
  · intro hu
    have hne : u ≠ [] := fun h ↦ by simp [h] at hu
    refine ⟨u.dropLast, ?_, u.getLast hne, List.dropLast_append_getLast hne⟩
    rw [List.length_dropLast, hu]; simp
  · rintro ⟨w, hw, i, rfl⟩; simp [hw]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
/-- Iterated Markov expansion of any solution to $\mu = \sum_{i \in \iota} r_i^s (f_i)_* \mu$
across words of length $k$. -/
theorem eq_sum_wordsOfLengthFinset_map {n : ℕ} {r : ι → ℝ}
    {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) {s : ℝ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))}
    (hfix : μ = ∑ i : ι, ENNReal.ofReal (r i ^ s) • μ.map (f i)) (k : ℕ) :
    μ = ∑ w ∈ wordsOfLengthFinset ι k,
      ENNReal.ofReal (wordProd r w ^ s) • μ.map (wordMap f w) := by
  classical
  have hf_meas : ∀ i : ι, Measurable (f i) := fun i ↦ (hsim i).continuous.measurable
  have hw_meas : ∀ w : Word ι, Measurable (wordMap f w) := fun w ↦ by
    induction w with
    | nil => exact measurable_id
    | cons i u ih => rw [wordMap_cons]; exact (hf_meas i).comp ih
  induction k with
  | zero => simp [wordsOfLengthFinset_zero]
  | succ k ih =>
    rw [wordsOfLengthFinset_succ_eq_biUnion, Finset.sum_biUnion]
    · conv_lhs => rw [ih]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      conv_lhs => rw [hfix, measure_map_finset_sum (hw_meas w) (Finset.univ : Finset ι),
        Finset.smul_sum]
      rw [Finset.sum_image (fun i _ j _ h ↦ by
        simpa using congr_arg (fun l : Word ι ↦ l.getLast?) h)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Measure.map_smul (hf := (hw_meas w).aemeasurable), smul_smul,
        mul_comm (ENNReal.ofReal (wordProd r w ^ s)),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg (hsim i).pos.le _),
        ← Real.mul_rpow (hsim i).pos.le (wordProd_nonneg (fun j ↦ (hsim j).pos.le) w),
        mul_comm (r i), ← wordProd_singleton r i, ← wordProd_append,
        Measure.map_map (hw_meas w) (hf_meas i), ← wordMap_singleton f i, ← wordMap_append]
    · intro w₁ _ w₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]; intro u hu₁ hu₂
      rcases Finset.mem_image.mp hu₁ with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp hu₂ with ⟨_, _, heq⟩
      exact hne (List.append_inj_left' heq rfl).symm

private lemma integrable_finset_sum_measure' {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) (g : β → ℝ) (hg : ∀ i ∈ s, Integrable g (μ i)) :
    Integrable g (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hg a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_measure' {α β : Type*} [MeasurableSpace β] (s : Finset α)
    (μ : α → Measure β) (g : β → ℝ) (hg : ∀ i ∈ s, Integrable g (μ i)) :
    ∫ x, g x ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫ x, g x ∂(μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      integral_add_measure (hg a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure' s μ g fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]

/-- Uniqueness of the Markov fixed-point probability measure: any Borel probability measure $\mu$
on `EuclideanSpace ℝ (Fin n)` satisfying $\mu = \sum_{i \in \iota} r_i^s (f_i)_* \mu$ equals
`PaperLib.Dynamics.ifsNaturalMeasure`. -/
theorem eq_ifsNaturalMeasure_of_eq_sum_map [Nonempty ι] {n : ℕ}
    (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i))
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ]
    (hfix : μ = ∑ i : ι, ENNReal.ofReal (r i ^ similarityDim r) • μ.map (f i)) :
    μ = ifsNaturalMeasure hcard hsim := by
  classical
  have := isProbabilityMeasure_ifsNaturalMeasure hcard hsim
  let s := similarityDim r
  let μ' := ifsNaturalMeasure hcard hsim
  have hfix' := ifsNaturalMeasure_eq_sum_map hcard hsim
  have hne : (Finset.univ : Finset ι).Nonempty := Finset.univ_nonempty
  let rmax : ℝ := Finset.univ.sup' hne r
  have hrmax0 : 0 ≤ rmax := (hsim hne.choose).pos.le.trans (Finset.le_sup' r hne.choose_spec)
  have hrmax1 : rmax < 1 := (Finset.sup'_lt_iff hne).mpr fun i _ ↦ (hsim i).lt_one
  have hw_meas : ∀ w : Word ι, Measurable (wordMap f w) := fun w ↦ by
    induction w with
    | nil => exact measurable_id
    | cons i u ih => rw [wordMap_cons]; exact (hsim i).continuous.measurable.comp ih
  have hw_univ : ∀ w : Word ι, (μ.map (wordMap f w)) Set.univ = 1 := fun w ↦ by
    rw [Measure.map_apply (hw_meas w) MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hsum_w : ∀ k : ℕ, ∑ w ∈ wordsOfLengthFinset ι k, ENNReal.ofReal (wordProd r w ^ s) = 1 :=
    fun k ↦ by
      have huniv := congr_arg (fun m : Measure (EuclideanSpace ℝ (Fin n)) ↦ m Set.univ)
        (eq_sum_wordsOfLengthFinset_map hsim hfix k)
      rw [measure_univ, measure_finset_sum_apply] at huniv
      simp only [smul_apply, smul_eq_mul, hw_univ, mul_one] at huniv
      exact huniv.symm
  have hword_dist : ∀ (w : Word ι) (x y : EuclideanSpace ℝ (Fin n)),
      dist (wordMap f w x) (wordMap f w y) ≤ rmax ^ w.length * dist x y := fun w x y ↦ by
    induction w with
    | nil => simp
    | cons i u ih =>
      rw [wordMap_cons, Function.comp_apply, Function.comp_apply, List.length_cons, pow_succ,
        (hsim i).dist_eq]
      calc r i * dist (wordMap f u x) (wordMap f u y)
          ≤ rmax * (rmax ^ u.length * dist x y) :=
            mul_le_mul (Finset.le_sup' r (Finset.mem_univ i)) ih dist_nonneg hrmax0
        _ = rmax ^ u.length * rmax * dist x y := by ring
  refine Measure.ext_of_integral_eq_on_compactlySupported fun g ↦ ?_
  have hg_cont : Continuous g := g.continuous
  have hg_supp : HasCompactSupport g := g.hasCompactSupport
  obtain ⟨M0, hM0⟩ := hg_supp.exists_bound_of_continuous hg_cont
  let M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right M0 1)
  have hM_bd : ∀ x, |g x| ≤ M := fun x ↦ (hM0 x).trans (le_max_left M0 1)
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Real.dist_eq]
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp
    (hg_supp.uniformContinuous_of_continuous hg_cont) (ε / 4) (by linarith)
  have hball_tendsto : Tendsto (fun m : ℕ ↦ μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)))
      atTop (𝓝 (μ (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)))) :=
    tendsto_measure_iUnion_atTop fun a b hab ↦ Metric.ball_subset_ball (Nat.cast_le.mpr hab)
  have hball_tendsto' :
      Tendsto (fun m : ℕ ↦ μ' (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)))
        atTop (𝓝 (μ' (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)))) :=
    tendsto_measure_iUnion_atTop fun a b hab ↦ Metric.ball_subset_ball (Nat.cast_le.mpr hab)
  have hiUnion_ball : (⋃ m : ℕ, Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (m : ℝ)) = Set.univ := by
    ext x; simp only [Set.mem_iUnion, Metric.mem_ball, dist_zero_right, Set.mem_univ, iff_true]
    exact exists_nat_gt ‖x‖
  rw [hiUnion_ball, measure_univ] at hball_tendsto hball_tendsto'
  let η : ℝ := ε / (16 * M)
  have hη_pos : 0 < η := by positivity
  have hsub_lt : 1 - ENNReal.ofReal η < 1 :=
    ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.mpr hη_pos).ne'
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hball_tendsto).1 (1 - ENNReal.ofReal η) hsub_lt)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    ((tendsto_order.mp hball_tendsto').1 (1 - ENNReal.ofReal η) hsub_lt)
  let R : ℝ := max (max (N₁ : ℝ) (N₂ : ℝ)) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hcompl_le : μ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ≤ ENNReal.ofReal η := by
    rw [prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet, tsub_le_iff_right, add_comm]
    exact (tsub_le_iff_right.mp (hN₁ N₁ le_rfl).le).trans (add_le_add_left
      (measure_mono (Metric.ball_subset_ball ((le_max_left _ _).trans (le_max_left _ _)))) _)
  have hcompl_le' : μ' (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ≤ ENNReal.ofReal η := by
    rw [prob_compl_eq_one_sub Metric.isOpen_ball.measurableSet, tsub_le_iff_right, add_comm]
    exact (tsub_le_iff_right.mp (hN₂ N₂ le_rfl).le).trans (add_le_add_left
      (measure_mono (Metric.ball_subset_ball ((le_max_right _ _).trans (le_max_left _ _)))) _)
  have hpow_lim : Tendsto (fun k : ℕ ↦ rmax ^ k * (2 * R)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hrmax0 hrmax1).mul_const (2 * R)
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp ((tendsto_order.mp hpow_lim).2 δ hδ_pos)
  have hk' : rmax ^ k * (2 * R) < δ := hk k le_rfl
  let x₀ : EuclideanSpace ℝ (Fin n) := 0
  have hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R := by simp [x₀, hR_pos]
  have hstep : ∀ (ν : Measure (EuclideanSpace ℝ (Fin n))), IsProbabilityMeasure ν →
      ν = ∑ w ∈ wordsOfLengthFinset ι k,
        ENNReal.ofReal (wordProd r w ^ s) • ν.map (wordMap f w) →
      ν (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ ≤ ENNReal.ofReal η →
      |∫ x, g x ∂ν - ∑ w ∈ wordsOfLengthFinset ι k,
        (wordProd r w ^ s) * g (wordMap f w x₀)| ≤ ε / 2 := fun ν hν_prob hν_eq hν_compl ↦ by
    have := hν_prob
    have hint_eq : ∫ x, g x ∂ν = ∑ w ∈ wordsOfLengthFinset ι k,
        (wordProd r w ^ s) * ∫ y, g (wordMap f w y) ∂ν := by
      conv_lhs => rw [hν_eq]
      rw [integral_finset_sum_measure']
      · refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [integral_smul_measure, smul_eq_mul,
          ENNReal.toReal_ofReal (Real.rpow_nonneg (wordProd_nonneg
            (fun i ↦ (hsim i).pos.le) w) _),
          integral_map (hw_meas w).aemeasurable hg_cont.aestronglyMeasurable]
      · intro w _
        exact (Integrable.of_bound hg_cont.aestronglyMeasurable M
          (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hM_bd x)).smul_measure
          ENNReal.ofReal_ne_top
    rw [hint_eq, ← Finset.sum_sub_distrib]
    calc |∑ w ∈ wordsOfLengthFinset ι k,
          ((wordProd r w ^ s) * ∫ y, g (wordMap f w y) ∂ν -
            (wordProd r w ^ s) * g (wordMap f w x₀))|
        ≤ ∑ w ∈ wordsOfLengthFinset ι k,
            |(wordProd r w ^ s) * ∫ y, g (wordMap f w y) ∂ν -
              (wordProd r w ^ s) * g (wordMap f w x₀)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ w ∈ wordsOfLengthFinset ι k, (wordProd r w ^ s) * (ε / 2) := by
          refine Finset.sum_le_sum fun w hw ↦ ?_
          have hwp : 0 ≤ wordProd r w ^ s :=
            Real.rpow_nonneg (wordProd_nonneg (fun i ↦ (hsim i).pos.le) w) _
          rw [← mul_sub, abs_mul, abs_of_nonneg hwp]
          refine mul_le_mul_of_nonneg_left ?_ hwp
          have hg_comp_cont : Continuous (fun y ↦ g (wordMap f w y)) :=
            hg_cont.comp (continuous_wordMap (fun i ↦ (hsim i).continuous) w)
          have hg_comp_int : Integrable (fun y ↦ g (wordMap f w y)) ν :=
            Integrable.of_bound hg_comp_cont.aestronglyMeasurable M
              (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM_bd _)
          have hconst_int : ∫ _ : EuclideanSpace ℝ (Fin n), g (wordMap f w x₀) ∂ν =
              g (wordMap f w x₀) := by simp [integral_const]
          rw [← hconst_int, ← integral_sub hg_comp_int (integrable_const _)]
          calc |∫ y, (g (wordMap f w y) - g (wordMap f w x₀)) ∂ν|
              ≤ ∫ y, |g (wordMap f w y) - g (wordMap f w x₀)| ∂ν := abs_integral_le_integral_abs
            _ ≤ ∫ y, (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R).indicator
                  (fun _ ↦ ε / 4) y +
                (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ.indicator
                  (fun _ ↦ 2 * M) y ∂ν := by
                refine integral_mono (hg_comp_int.sub (integrable_const _)).abs
                  ((integrable_const _).indicator Metric.isOpen_ball.measurableSet |>.add
                    ((integrable_const _).indicator Metric.isOpen_ball.measurableSet.compl))
                  fun y ↦ ?_
                by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R
                · rw [Set.indicator_of_mem hy,
                    Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hy), add_zero]
                  have hd_yx : dist y x₀ ≤ 2 * R := by
                    calc dist y x₀ ≤ dist y 0 + dist 0 x₀ := dist_triangle y 0 x₀
                      _ ≤ R + R := add_le_add (Metric.mem_ball.mp hy).le
                          (by rw [dist_comm]; exact (Metric.mem_ball.mp hx₀).le)
                      _ = 2 * R := by ring
                  have hdist_w : dist (wordMap f w y) (wordMap f w x₀) < δ := by
                    calc dist (wordMap f w y) (wordMap f w x₀)
                        ≤ rmax ^ w.length * dist y x₀ := hword_dist w y x₀
                      _ ≤ rmax ^ k * (2 * R) := by
                          rw [mem_wordsOfLengthFinset_iff.mp hw]
                          exact mul_le_mul_of_nonneg_left hd_yx (pow_nonneg hrmax0 k)
                      _ < δ := hk'
                  simpa [Real.dist_eq] using (hδ hdist_w).le
                · rw [Set.indicator_of_notMem hy,
                    Set.indicator_of_mem (Set.mem_compl hy), zero_add]
                  calc |g (wordMap f w y) - g (wordMap f w x₀)|
                      ≤ |g (wordMap f w y)| + |g (wordMap f w x₀)| := abs_sub _ _
                    _ ≤ M + M := add_le_add (hM_bd _) (hM_bd _)
                    _ = 2 * M := by ring
            _ = (ε / 4) * ν.real (Metric.ball 0 R) + (2 * M) * ν.real (Metric.ball 0 R)ᶜ := by
                rw [integral_add ((integrable_const _).indicator Metric.isOpen_ball.measurableSet)
                    ((integrable_const _).indicator Metric.isOpen_ball.measurableSet.compl),
                  integral_indicator_const _ Metric.isOpen_ball.measurableSet,
                  integral_indicator_const _ Metric.isOpen_ball.measurableSet.compl,
                  smul_eq_mul, smul_eq_mul, mul_comm (ε / 4), mul_comm (2 * M)]
            _ ≤ (ε / 4) * 1 + (2 * M) * η := by
                have hreal1 : ν.real (Metric.ball 0 R) ≤ 1 := by
                  have hle1 : ν (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ≤ 1 :=
                    (measure_mono (Set.subset_univ _)).trans_eq measure_univ
                  rw [Measure.real, ← ENNReal.toReal_one]
                  exact ENNReal.toReal_mono ENNReal.one_ne_top hle1
                have hreal2 : ν.real (Metric.ball 0 R)ᶜ ≤ η := by
                  rw [Measure.real, ← ENNReal.toReal_ofReal hη_pos.le]
                  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hν_compl
                nlinarith
            _ ≤ ε / 2 := by dsimp [η]; field_simp [hM_pos.ne']; linarith
      _ = (∑ w ∈ wordsOfLengthFinset ι k, wordProd r w ^ s) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ = 1 * (ε / 2) := by
          congr 1
          have h1 := congr_arg ENNReal.toReal (hsum_w k)
          rw [ENNReal.toReal_sum (fun _ _ ↦ ENNReal.ofReal_ne_top), ENNReal.toReal_one] at h1
          simpa [ENNReal.toReal_ofReal (Real.rpow_nonneg (wordProd_nonneg
            (fun i ↦ (hsim i).pos.le) _) _)] using h1
      _ = ε / 2 := one_mul _
  have h1 := hstep μ inferInstance (eq_sum_wordsOfLengthFinset_map hsim hfix k) hcompl_le
  have h2 := hstep μ' inferInstance (eq_sum_wordsOfLengthFinset_map hsim hfix' k) hcompl_le'
  rw [abs_sub_comm (∫ x, g x ∂μ') _] at h2
  calc |∫ x, g x ∂μ - ∫ x, g x ∂μ'|
      ≤ |∫ x, g x ∂μ - ∑ w ∈ wordsOfLengthFinset ι k,
          (wordProd r w ^ s) * g (wordMap f w x₀)| +
        |∑ w ∈ wordsOfLengthFinset ι k,
          (wordProd r w ^ s) * g (wordMap f w x₀) - ∫ x, g x ∂μ'| :=
        abs_sub_le (∫ x, g x ∂μ)
          (∑ w ∈ wordsOfLengthFinset ι k, (wordProd r w ^ s) * g (wordMap f w x₀))
          (∫ x, g x ∂μ')
    _ ≤ ε / 2 + ε / 2 := add_le_add h1 h2
    _ = ε := add_halves ε

/-- Lower bound $\mu^*(f_w(E)) \ge r_w^s$ on cylinder sets under
`PaperLib.Dynamics.ifsNaturalMeasure`. -/
theorem ifsNaturalMeasure_ifsCell_ge [Nonempty ι] {n : ℕ} (hcard : 2 ≤ Fintype.card ι)
    {r : ι → ℝ} {f : ι → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hsim : ∀ i, IsContractingSimilarity (r i) (f i)) (w : Word ι) :
    ENNReal.ofReal (wordProd r w ^ similarityDim r) ≤
      ifsNaturalMeasure hcard hsim
        (ifsCell f ((isHyperbolicIFSWith_of_isContractingSimilarity hsim).attractor :
          Set (EuclideanSpace ℝ (Fin n))) w) := by
  let hifs := isHyperbolicIFSWith_of_isContractingSimilarity hsim
  let π := (existsUnique_codingMap hifs).choose
  have hπ := (existsUnique_codingMap hifs).choose_spec.1
  have hcell_comp : IsCompact (ifsCell f (hifs.attractor : Set (EuclideanSpace ℝ (Fin n))) w) :=
    isCompact_ifsCell hifs.continuous hifs.attractor.isCompact w
  rw [ifsNaturalMeasure_def, Measure.map_apply (measurable_codingMap_of_sim hsim)
    hcell_comp.isClosed.measurableSet,
    ← ifsNaturalMeasure_bernoulli_prefix hcard (fun i ↦ (hsim i).pos) (fun i ↦ (hsim i).lt_one) w]
  refine measure_mono fun ω hω ↦ ?_
  rw [Set.mem_preimage, ifsCell_def]
  have hω_eq : seqAppendWord w (seqShift^[w.length] ω) = ω := by
    conv_lhs => arg 1; rw [← seqRestrict_eq_of_forall ω w hω]
    exact seqAppendWord_seqRestrict_seqShift ω w.length
  rw [← hω_eq, hπ.map_seqAppendWord w (seqShift^[w.length] ω)]
  exact ⟨π (seqShift^[w.length] ω), hπ.mem_attractor _, rfl⟩

end NaturalSelfSimilarMeasure

end PaperLib.Dynamics

end DynamicsScope
