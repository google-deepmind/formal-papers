module

public import PaperLib.Geometry.Riemannian.ProductCurvature
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import PaperLib.InformationTheory.FisherInformation.FisherRao.Basic
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonBounds
public import PaperLib.InformationTheory.KullbackLeibler.JensenShannonExpansion
public import TauCeti.Geometry.Manifold.Riemannian.Induced
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Local
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Radius

import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Manifold.MFDeriv.IsInvertible
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Pullback
import TauCeti.Geometry.Manifold.Riemannian.Scaling
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Polarization

/-!
# Fisher–Rao Geodesic Geometry, Radius-2 Sphere Isometry, and Constant Curvature

Geometric realization of the finite probability simplex $\Delta_\iota$ and its open interior
$\Delta_{k+1}^\circ$ inside the sphere via the square-root map $p \mapsto (\sqrt{p_i})$:

1. **Bhattacharyya angle and Fisher–Rao geodesic distance**: `InformationTheory.sqrtUnitSphere`
   embeds $\Delta_\iota$ injectively into the unit sphere of `EuclideanSpace ℝ ι`, realizing the
   Bhattacharyya coefficient as the Euclidean inner product and identifying
   `InformationTheory.bhattacharyyaAngle` and `InformationTheory.fisherRaoDist` with the unit-sphere
   and radius-$2$ geodesic distances via `Metric.sphericalDist`.
2. **Smooth radius-$2$ sphere isometry and Fisher–Rao Riemannian bundle metric**: on
   $\Delta_{k+1}^\circ$, `InformationTheory.openSqrtUnitEmbed` gives an analytic bijection onto
   `InformationTheory.PositiveOrthantSphere`, whose differential identifies
   `InformationTheory.fisherRaoRiemannianMetric` with the metric induced by the radius-$2$
   immersion `InformationTheory.openSqrtRadiusTwoEmbed` and with the pullback of
   `TauCeti.sphereRoundMetricOfRadius 2 two_pos`.
3. **Constant sectional curvature and Jensen–Shannon compatibility**:
   `InformationTheory.fisherRaoRiemannianMetric` has constant sectional curvature $1/4$, while its
   base-$2$ Jensen–Shannon rescaling `InformationTheory.jsdBase2RiemannianMetric` has constant
   sectional curvature $2 \log 2$ and matches both the infinitesimal metric speed of
   `InformationTheory.finiteJSDistBase2` and the mixed Hessian of
   `InformationTheory.finiteJSDBase2`.

## Main declarations

* `InformationTheory.sqrtUnitSphere`, `InformationTheory.bhattacharyyaAngle`,
  `InformationTheory.fisherRaoDist`: square-root unit-sphere embedding, Bhattacharyya angle, and
  Fisher–Rao geodesic distance with full metric axioms.
* `InformationTheory.PositiveOrthantSphere`,
  `InformationTheory.openProbSimplexEquivPositiveOrthant`,
  `InformationTheory.openSqrtUnitEmbed`, `InformationTheory.openSqrtRadiusTwoEmbed`,
  `InformationTheory.sqrtTangentMap`: positive orthant sphere equivalence and differential map.
* `InformationTheory.fisherRaoRiemannianMetric`, `InformationTheory.jsdBase2RiemannianMetric`:
  smooth Fisher–Rao and base-$2$ Jensen–Shannon Riemannian metrics on $\Delta_{k+1}^\circ$.
* `InformationTheory.isLocalRiemannianIsometry_openSqrtUnitEmbed`,
  `InformationTheory.isConstantCurvatureTensor_fisherRaoRiemannianMetric`,
  `InformationTheory.sectionalCurvature_fisherRiemannianMetric`,
  `InformationTheory.isConstantCurvatureTensor_jsdBase2RiemannianMetric`,
  `InformationTheory.sectionalCurvature_jsdBase2RiemannianMetric`: local Riemannian isometry to
  the radius-$2$ sphere and constant sectional curvatures $1/4$ and $2 \log 2$.
* `InformationTheory.tendsto_finiteJSDistBase2_sq_div_sq`,
  `InformationTheory.mixed_hessian_finiteJSDBase2_eq_jsdBase2RiemannianMetric`: metric speed and
  mixed Hessian compatibility between `jsdBase2RiemannianMetric` and `finiteJSDistBase2` /
  `finiteJSDBase2`.

## References

* Brian Keith-Norambuena, *An Information-Geometric Justification for Composite Coherence in
  Event-Based Narrative Extraction*, arXiv:2606.29118 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Bundle Filter Finset Manifold Metric Set Topology
open scoped ContDiff Manifold RealInnerProductSpace Topology

namespace InformationTheory

/-! ### Section 1: Square-Root Unit-Sphere Embedding and Fisher–Rao Geodesic Distance -/

section GeodesicDistance

/-- Square-root map $p \mapsto (\sqrt{p_i})_{i \in \iota}$ embedding `ProbSimplex ι` into the
unit sphere of `EuclideanSpace ℝ ι`. -/
def sqrtUnitSphere {ι : Type*} [Fintype ι] (p : ProbSimplex ι) :
    Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
  ⟨WithLp.toLp 2 (fun i ↦ √(p.weights i)), by
    rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
    simp [Real.norm_eq_abs, sq_abs, Real.sq_sqrt (probSimplex_weights_nonneg p _)]⟩

lemma sqrtUnitSphere_def {ι : Type*} [Fintype ι] (p : ProbSimplex ι) :
    (sqrtUnitSphere p : EuclideanSpace ℝ ι) = WithLp.toLp 2 (fun i ↦ √(p.weights i)) := by rfl

@[simp, grind =]
theorem sqrtUnitSphere_apply {ι : Type*} [Fintype ι] (p : ProbSimplex ι) (i : ι) :
    (sqrtUnitSphere p : EuclideanSpace ℝ ι) i = √(p.weights i) := by rfl

/-- Injectivity of `sqrtUnitSphere` on `ProbSimplex ι`. -/
theorem sqrtUnitSphere_injective {ι : Type*} [Fintype ι] :
    Function.Injective (sqrtUnitSphere (ι := ι)) := by
  intro p q hpq
  refine ProbSimplex.ext fun i ↦ ?_
  have hi : √(p.weights i) = √(q.weights i) :=
    congrArg (fun x : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
      (x : EuclideanSpace ℝ ι) i) hpq
  exact (Real.sqrt_inj (probSimplex_weights_nonneg p i) (probSimplex_weights_nonneg q i)).mp hi

/-- Positive orthant characterization: `sqrtUnitSphere p` has strictly positive coordinates if and
only if every weight of `p` is strictly positive. -/
theorem forall_pos_sqrtUnitSphere_iff {ι : Type*} [Fintype ι] (p : ProbSimplex ι) :
    (∀ i, 0 < (sqrtUnitSphere p : EuclideanSpace ℝ ι) i) ↔ ∀ i, 0 < p.weights i := by
  refine ⟨fun h i ↦ ?_, fun h i ↦ Real.sqrt_pos.mpr (h i)⟩
  have hsq : 0 < (√(p.weights i)) ^ 2 := sq_pos_of_pos (h i)
  rwa [Real.sq_sqrt (probSimplex_weights_nonneg p i)] at hsq

/-- Every point of `OpenProbSimplex ι` maps into the strictly positive orthant of the unit sphere.
-/
theorem forall_pos_of_openProbSimplex {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) (i : ι) :
    0 < (sqrtUnitSphere p.toProbSimplex : EuclideanSpace ℝ ι) i :=
  (forall_pos_sqrtUnitSphere_iff p.toProbSimplex).mpr p.pos i

/-- The Euclidean inner product of `sqrtUnitSphere p` and `sqrtUnitSphere q` equals the
Bhattacharyya coefficient $B(p, q)$. -/
@[simp, grind =]
theorem inner_sqrtUnitSphere_eq_simplexBhattacharyya {ι : Type*} [Fintype ι]
    (p q : ProbSimplex ι) :
    inner ℝ (sqrtUnitSphere p : EuclideanSpace ℝ ι) (sqrtUnitSphere q : EuclideanSpace ℝ ι) =
      simplexBhattacharyya p q := by
  rw [PiLp.inner_apply, simplexBhattacharyya_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, sqrtUnitSphere_apply]
  rw [mul_comm, ← Real.sqrt_mul (probSimplex_weights_nonneg p i)]

/-- Bhattacharyya angle $\arccos B(p, q) \in [0, \pi / 2]$ on `ProbSimplex ι`, equal to the
unit-sphere geodesic distance between $\sqrt{p}$ and $\sqrt{q}$. -/
def bhattacharyyaAngle {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) : ℝ :=
  Real.arccos (simplexBhattacharyya p q)

lemma bhattacharyyaAngle_def {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    bhattacharyyaAngle p q = Real.arccos (simplexBhattacharyya p q) := by rfl

/-- Fisher–Rao geodesic distance $d_{\mathrm{FR}}(p, q) = 2 \arccos B(p, q) \in [0, \pi]$ on
`ProbSimplex ι`, equal to the geodesic arc length on the sphere of radius $2$. -/
def fisherRaoDist {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) : ℝ :=
  2 * bhattacharyyaAngle p q

lemma fisherRaoDist_def {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    fisherRaoDist p q = 2 * bhattacharyyaAngle p q := by rfl

/-- Cosine recovery $\cos(\mathrm{bhattacharyyaAngle}\ p\ q) = B(p, q)$. -/
@[simp]
theorem cos_bhattacharyyaAngle {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    Real.cos (bhattacharyyaAngle p q) = simplexBhattacharyya p q :=
  Real.cos_arccos (by linarith [simplexBhattacharyya_nonneg p q])
    (simplexBhattacharyya_le_one p q)

/-- `bhattacharyyaAngle` coincides with `Metric.sphericalDist` under `sqrtUnitSphere`. -/
theorem bhattacharyyaAngle_eq_sphericalDist {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    bhattacharyyaAngle p q = Metric.sphericalDist (sqrtUnitSphere p) (sqrtUnitSphere q) := by
  rw [bhattacharyyaAngle_def, Metric.sphericalDist_def,
    ← inner_sqrtUnitSphere_eq_simplexBhattacharyya]

/-- `fisherRaoDist` equals twice `Metric.sphericalDist` under `sqrtUnitSphere`. -/
theorem fisherRaoDist_eq_two_mul_sphericalDist {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    fisherRaoDist p q = 2 * Metric.sphericalDist (sqrtUnitSphere p) (sqrtUnitSphere q) := by
  rw [fisherRaoDist_def, bhattacharyyaAngle_eq_sphericalDist]

theorem bhattacharyyaAngle_nonneg {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    0 ≤ bhattacharyyaAngle p q :=
  Real.arccos_nonneg _

theorem bhattacharyyaAngle_le_pi_div_two {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    bhattacharyyaAngle p q ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (simplexBhattacharyya_nonneg p q)

@[simp, grind =]
theorem bhattacharyyaAngle_self {ι : Type*} [Fintype ι] (p : ProbSimplex ι) :
    bhattacharyyaAngle p p = 0 := by
  simp [bhattacharyyaAngle_def]

theorem bhattacharyyaAngle_comm {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    bhattacharyyaAngle p q = bhattacharyyaAngle q p := by
  rw [bhattacharyyaAngle_def, bhattacharyyaAngle_def, simplexBhattacharyya_comm]

@[simp, grind =]
theorem bhattacharyyaAngle_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    bhattacharyyaAngle p q = 0 ↔ p = q := by
  rw [bhattacharyyaAngle_eq_sphericalDist, Metric.sphericalDist_eq_zero_iff,
    sqrtUnitSphere_injective.eq_iff]

theorem bhattacharyyaAngle_triangle {ι : Type*} [Fintype ι] (p q r : ProbSimplex ι) :
    bhattacharyyaAngle p r ≤ bhattacharyyaAngle p q + bhattacharyyaAngle q r := by
  simpa only [bhattacharyyaAngle_eq_sphericalDist] using
    Metric.sphericalDist_triangle (sqrtUnitSphere p) (sqrtUnitSphere q) (sqrtUnitSphere r)

theorem fisherRaoDist_nonneg {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    0 ≤ fisherRaoDist p q :=
  mul_nonneg zero_le_two (bhattacharyyaAngle_nonneg p q)

theorem fisherRaoDist_le_pi {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    fisherRaoDist p q ≤ Real.pi := by
  rw [fisherRaoDist_def]; linarith [bhattacharyyaAngle_le_pi_div_two p q]

@[simp, grind =]
theorem fisherRaoDist_self {ι : Type*} [Fintype ι] (p : ProbSimplex ι) :
    fisherRaoDist p p = 0 := by
  simp [fisherRaoDist_def]

theorem fisherRaoDist_comm {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    fisherRaoDist p q = fisherRaoDist q p := by
  rw [fisherRaoDist_def, fisherRaoDist_def, bhattacharyyaAngle_comm]

@[simp, grind =]
theorem fisherRaoDist_eq_zero_iff {ι : Type*} [Fintype ι] (p q : ProbSimplex ι) :
    fisherRaoDist p q = 0 ↔ p = q := by
  rw [fisherRaoDist_def, mul_eq_zero, or_iff_right two_ne_zero, bhattacharyyaAngle_eq_zero_iff]

theorem fisherRaoDist_triangle {ι : Type*} [Fintype ι] (p q r : ProbSimplex ι) :
    fisherRaoDist p r ≤ fisherRaoDist p q + fisherRaoDist q r := by
  rw [fisherRaoDist_def, fisherRaoDist_def, fisherRaoDist_def, ← mul_add]
  exact mul_le_mul_of_nonneg_left (bhattacharyyaAngle_triangle p q r) zero_le_two

theorem continuous_sqrtUnitSphere {ι : Type*} [Fintype ι] :
    Continuous (sqrtUnitSphere (ι := ι)) := by
  refine continuous_induced_rng.2 ?_
  have hpi : Continuous (fun p : ProbSimplex ι ↦ fun i : ι ↦ √(p.weights i)) :=
    continuous_pi fun i ↦
      Real.continuous_sqrt.comp (Convexity.StdSimplex.continuous_weights_apply ℝ i)
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι ↦ ℝ)).symm.continuous.comp hpi

theorem continuous_bhattacharyyaAngle {ι : Type*} [Fintype ι] :
    Continuous (fun pq : ProbSimplex ι × ProbSimplex ι ↦ bhattacharyyaAngle pq.1 pq.2) := by
  have heq : (fun pq : ProbSimplex ι × ProbSimplex ι ↦ bhattacharyyaAngle pq.1 pq.2) =
      fun pq ↦ Real.arccos (∑ i : ι, √(pq.1.weights i * pq.2.weights i)) := by
    ext pq; rw [bhattacharyyaAngle_def, simplexBhattacharyya_def]
  rw [heq]
  exact Real.continuous_arccos.comp <| continuous_finsetSum Finset.univ fun i _ ↦
    Real.continuous_sqrt.comp <|
      ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).mul
        ((Convexity.StdSimplex.continuous_weights_apply ℝ i).comp continuous_snd)

theorem continuous_fisherRaoDist {ι : Type*} [Fintype ι] :
    Continuous (fun pq : ProbSimplex ι × ProbSimplex ι ↦ fisherRaoDist pq.1 pq.2) := by
  have heq : (fun pq : ProbSimplex ι × ProbSimplex ι ↦ fisherRaoDist pq.1 pq.2) =
      fun pq ↦ 2 * bhattacharyyaAngle pq.1 pq.2 := by
    ext pq; rw [fisherRaoDist_def]
  rw [heq]
  exact continuous_const.mul continuous_bhattacharyyaAngle

end GeodesicDistance

/-! ### Section 2: Smooth Embedding, Radius-2 Sphere Isometry, and Fisher–Rao Bundle Metric -/

section SphereIsometry

/-- Smooth unit-sphere embedding $\Delta_{k+1}^\circ \to S^k$ via coordinatewise square roots. -/
def openSqrtUnitEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 :=
  sqrtUnitSphere p.toProbSimplex

lemma openSqrtUnitEmbed_def (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    openSqrtUnitEmbed k p = sqrtUnitSphere p.toProbSimplex := by rfl

@[simp, grind =]
theorem openSqrtUnitEmbed_apply (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) (i : Fin (k + 1)) :
    (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1))) i = √(p.toProbSimplex.weights i) := by
  rfl

/-- Ambient radius-$2$ square-root embedding $\Delta_{k+1}^\circ \to \mathbb{R}^{k+1}$ sending
$p \mapsto (2\sqrt{p_i})$. -/
def openSqrtRadiusTwoEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    EuclideanSpace ℝ (Fin (k + 1)) :=
  (2 : ℝ) • (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1)))

lemma openSqrtRadiusTwoEmbed_def (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    openSqrtRadiusTwoEmbed k p =
      (2 : ℝ) • (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1))) := by rfl

@[simp, grind =]
theorem openSqrtRadiusTwoEmbed_apply (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (i : Fin (k + 1)) :
    openSqrtRadiusTwoEmbed k p i = 2 * √(p.toProbSimplex.weights i) := by
  simp [openSqrtRadiusTwoEmbed_def]

/-- The image of `openSqrtRadiusTwoEmbed k` lies on the sphere of radius $2$. -/
theorem norm_openSqrtRadiusTwoEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    ‖openSqrtRadiusTwoEmbed k p‖ = 2 := by
  rw [openSqrtRadiusTwoEmbed_def, norm_smul, Real.norm_eq_abs, abs_of_pos two_pos,
    mem_sphere_zero_iff_norm.mp (openSqrtUnitEmbed k p).property, mul_one]

/-- Strictly positive orthant of the unit $k$-sphere in `EuclideanSpace ℝ (Fin (k + 1))`. -/
abbrev PositiveOrthantSphere (k : ℕ) : Type :=
  { x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 //
    ∀ i, 0 < (x : EuclideanSpace ℝ (Fin (k + 1))) i }

/-- The positive orthant is an open subset of the unit sphere. -/
theorem isOpen_positiveOrthantSphere (k : ℕ) :
    IsOpen { x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
      ∀ i, 0 < (x : EuclideanSpace ℝ (Fin (k + 1))) i } := by
  have hset : { x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
      ∀ i, 0 < (x : EuclideanSpace ℝ (Fin (k + 1))) i } =
      ⋂ i : Fin (k + 1), { x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 |
        0 < (x : EuclideanSpace ℝ (Fin (k + 1))) i } := by
    ext x; simp
  rw [hset]
  exact isOpen_iInter_of_finite fun i ↦
    isOpen_Ioi.preimage ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp continuous_subtypeVal)

/-- Canonical bijection between $\Delta_{k+1}^\circ$ and `PositiveOrthantSphere k` with inverse
$x \mapsto (x_i^2)$. -/
def openProbSimplexEquivPositiveOrthant (k : ℕ) :
    OpenProbSimplex (Fin (k + 1)) ≃ PositiveOrthantSphere k where
  toFun p := ⟨openSqrtUnitEmbed k p, forall_pos_of_openProbSimplex p⟩
  invFun x := OpenProbSimplex.ofFun
    (fun i ↦ (x.val : EuclideanSpace ℝ (Fin (k + 1))) i ^ 2)
    (fun i ↦ sq_pos_of_pos (x.property i))
    (by
      have hn := mem_sphere_zero_iff_norm.mp x.val.property
      have hsq : ‖(x.val : EuclideanSpace ℝ (Fin (k + 1)))‖ ^ 2 = 1 := by rw [hn, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq)
  left_inv p := OpenProbSimplex.ext fun i ↦ by
    simp only [OpenProbSimplex.ofFun_weights, openSqrtUnitEmbed_apply]
    exact Real.sq_sqrt (openProbSimplex_nonneg p i)
  right_inv x := Subtype.ext <| Subtype.ext <| by
    ext i
    simp only [openSqrtUnitEmbed_apply, OpenProbSimplex.ofFun_weights]
    exact Real.sqrt_sq (x.property i).le

@[simp, grind =]
theorem openProbSimplexEquivPositiveOrthant_apply (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    ((openProbSimplexEquivPositiveOrthant k p).val : EuclideanSpace ℝ (Fin (k + 1))) =
      (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1))) := by rfl

@[simp, grind =]
theorem openProbSimplexEquivPositiveOrthant_symm_weights (k : ℕ) (x : PositiveOrthantSphere k)
    (i : Fin (k + 1)) :
    ((openProbSimplexEquivPositiveOrthant k).symm x).toProbSimplex.weights i =
      (x.val : EuclideanSpace ℝ (Fin (k + 1))) i ^ 2 := by
  simp [openProbSimplexEquivPositiveOrthant]

/-- Homeomorphism between $\Delta_{k+1}^\circ$ and `PositiveOrthantSphere k`. -/
def openProbSimplexHomeomorphPositiveOrthant (k : ℕ) :
    OpenProbSimplex (Fin (k + 1)) ≃ₜ PositiveOrthantSphere k where
  toEquiv := openProbSimplexEquivPositiveOrthant k
  continuous_toFun :=
    continuous_induced_rng.2 (continuous_sqrtUnitSphere.comp continuous_toProbSimplex)
  continuous_invFun := by
    rw [(isOpenEmbedding_openSimplexCoordProj k).isEmbedding.continuous_iff]
    change Continuous (openSimplexCoordProj k ∘ (openProbSimplexEquivPositiveOrthant k).symm)
    have hpi : Continuous (fun x : PositiveOrthantSphere k ↦
        fun a : Fin k ↦ ((x.val : EuclideanSpace ℝ (Fin (k + 1))) (Fin.castSucc a)) ^ 2) :=
      continuous_pi fun a ↦
        ((EuclideanSpace.proj (𝕜 := ℝ) (Fin.castSucc a)).continuous.comp
          (continuous_subtypeVal.comp continuous_subtypeVal)).pow 2
    have hcomp : openSimplexCoordProj k ∘ (openProbSimplexEquivPositiveOrthant k).symm =
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm ∘
          fun x : PositiveOrthantSphere k ↦
            fun a : Fin k ↦ ((x.val : EuclideanSpace ℝ (Fin (k + 1))) (Fin.castSucc a)) ^ 2 := by
      ext x a
      simp only [Function.comp_apply, openSimplexCoordProj_apply,
        openProbSimplexEquivPositiveOrthant_symm_weights,
        PiLp.coe_symm_continuousLinearEquiv, WithLp.ofLp_toLp]
    rw [hcomp]
    exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin k ↦ ℝ)).symm.continuous.comp hpi

/-- Analyticity of the coordinatewise square-root map into `EuclideanSpace ℝ (Fin (k + 1))`. -/
theorem contMDiff_coe_openSqrtUnitEmbed (k : ℕ) {m : ℕ∞ω} :
    ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) m
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦
        (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1)))) := by
  have hpi : ContMDiff (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ) m
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦
        fun i : Fin (k + 1) ↦ √(p.toProbSimplex.weights i)) := by
    rw [contMDiff_pi_module_iff]
    intro i p
    have hw : ContMDiffAt (𝓡 k) 𝓘(ℝ) m
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦ q.toProbSimplex.weights i) p :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
        i).contMDiff.contMDiffAt.comp p (contMDiff_openProbSimplex_weights k p)
    exact (Real.contDiffAt_sqrt (openProbSimplex_ne_zero p i)).contMDiffAt.comp p hw
  have htoLp : (fun p : OpenProbSimplex (Fin (k + 1)) ↦
      (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1)))) =
      (WithLp.toLp 2 : (Fin (k + 1) → ℝ) → EuclideanSpace ℝ (Fin (k + 1))) ∘
        fun p : OpenProbSimplex (Fin (k + 1)) ↦
          fun i : Fin (k + 1) ↦ √(p.toProbSimplex.weights i) := by
    ext p i; rfl
  rw [htoLp]
  exact (PiLp.contDiff_toLp (p := 2) (𝕜 := ℝ) (ι := Fin (k + 1))
    (E := fun _ ↦ ℝ) (n := m)).contMDiff.comp hpi

/-- Analyticity of `openSqrtUnitEmbed k` into the unit sphere. -/
theorem contMDiff_openSqrtUnitEmbed (k : ℕ) {m : ℕ∞ω} :
    ContMDiff (𝓡 k) (𝓡 k) m (openSqrtUnitEmbed k) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  exact (contMDiff_coe_openSqrtUnitEmbed k).codRestrict_sphere fun p ↦
      (openSqrtUnitEmbed k p).property

/-- Analyticity of the radius-$2$ embedding `openSqrtRadiusTwoEmbed k`. -/
theorem contMDiff_openSqrtRadiusTwoEmbed (k : ℕ) {m : ℕ∞ω} :
    ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) m (openSqrtRadiusTwoEmbed k) := by
  have heq : openSqrtRadiusTwoEmbed k =
      ((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))) ∘
        fun p : OpenProbSimplex (Fin (k + 1)) ↦
          (openSqrtUnitEmbed k p : EuclideanSpace ℝ (Fin (k + 1))) := by
    ext p i; simp [openSqrtRadiusTwoEmbed_def]
  rw [heq]
  exact (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))).contMDiff).comp
    (contMDiff_coe_openSqrtUnitEmbed k)

/-- Tangent-level Fisher–Rao isometric embedding $v \mapsto (v_i / \sqrt{p_i})$ from
`simplexTangent ι` to `EuclideanSpace ℝ ι`. -/
def sqrtTangentMap {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    simplexTangent ι →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun v := WithLp.toLp 2 (fun i ↦ v.val i / √(p.toProbSimplex.weights i))
  map_add' u v := by ext i; simp [add_div]
  map_smul' c v := by ext i; simp [mul_div_assoc]

lemma sqrtTangentMap_def {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) (v : simplexTangent ι) :
    sqrtTangentMap p v = WithLp.toLp 2 (fun i ↦ v.val i / √(p.toProbSimplex.weights i)) := by rfl

@[simp, grind =]
theorem sqrtTangentMap_apply {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (v : simplexTangent ι) (i : ι) :
    sqrtTangentMap p v i = v.val i / √(p.toProbSimplex.weights i) := by rfl

/-- `sqrtTangentMap p` is an isometric embedding from `(simplexTangent ι, fisherRaoInner p)` into
`EuclideanSpace ℝ ι`. -/
@[simp]
theorem inner_sqrtTangentMap_eq_fisherRaoInner {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι)
    (u v : simplexTangent ι) :
    inner ℝ (sqrtTangentMap p u) (sqrtTangentMap p v) = fisherRaoInner p u v := by
  rw [PiLp.inner_apply, fisherRaoInner_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, sqrtTangentMap_apply]
  have hp : 0 < p.toProbSimplex.weights i := openProbSimplex_pos p i
  field_simp [hp.ne', (Real.sqrt_pos.mpr hp).ne']
  rw [Real.sq_sqrt hp.le]; ring

theorem sqrtTangentMap_injective {ι : Type*} [Fintype ι] (p : OpenProbSimplex ι) :
    Function.Injective (sqrtTangentMap p) := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  ext i
  have hi := congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) hu
  simp only [sqrtTangentMap_apply, PiLp.zero_apply, div_eq_zero_iff] at hi
  rcases hi with h0 | hrt
  · exact h0
  · exact absurd hrt (Real.sqrt_pos.mpr (openProbSimplex_pos p i)).ne'

/-- Explicit differential of `openSqrtRadiusTwoEmbed k` at `p`:
`mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p u = sqrtTangentMap p (openSimplexTangentEquiv k p u)`.
-/
theorem mvfderiv_openSqrtRadiusTwoEmbed_apply (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace (𝓡 k) p) :
    mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p u =
      sqrtTangentMap p (openSimplexTangentEquiv k p u) := by
  let L : (Fin (k + 1) → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin (k + 1)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (k + 1) ↦ ℝ)).symm.toContinuousLinearMap
  have hcomp : openSqrtRadiusTwoEmbed k = L ∘ fun q : OpenProbSimplex (Fin (k + 1)) ↦
      fun i : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights i) := by
    ext q i; simp [L]
  have hdiff_coord : ∀ i : Fin (k + 1),
      MDifferentiableAt (𝓡 k) 𝓘(ℝ)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦ 2 * √(q.toProbSimplex.weights i))
        p := fun i ↦ by
    have hw : MDifferentiableAt (𝓡 k) 𝓘(ℝ)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦ q.toProbSimplex.weights i) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
        i).contMDiff.comp (contMDiff_openProbSimplex_weights k)).mdifferentiableAt one_ne_zero
    have hsqrt : DifferentiableAt ℝ (fun x : ℝ ↦ 2 * √x) (p.toProbSimplex.weights i) :=
      ((Real.hasDerivAt_sqrt (openProbSimplex_ne_zero p i)).const_mul (2 : ℝ)).differentiableAt
    exact MDifferentiableAt.comp (g := fun x : ℝ ↦ 2 * √x) p hsqrt.mdifferentiableAt hw
  have hdiff_pi : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦
        fun i : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights i))
      p := by
    rw [mdifferentiableAt_pi_space]; exact hdiff_coord
  rw [hcomp, L.mvfderiv_comp_apply hdiff_pi u]
  ext i
  have hproj := TauCeti.mvfderiv_apply hdiff_pi i
  have hmvf : mvfderiv (𝓡 k)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦ 2 * √(q.toProbSimplex.weights i)) p u =
      (openSimplexTangentEquiv k p u).val i / √(p.toProbSimplex.weights i) := by
    have houter : DifferentiableAt ℝ (fun x : ℝ ↦ 2 * √x) (p.toProbSimplex.weights i) :=
      (differentiableAt_const (2 : ℝ)).mul
        ((Real.contDiffAt_sqrt (openProbSimplex_ne_zero p i)).differentiableAt one_ne_zero)
    have hd_outer :
        HasDerivAt (fun x : ℝ ↦ 2 * √x) (1 / √(p.toProbSimplex.weights i))
          (p.toProbSimplex.weights i) := by
      have hsq := Real.hasDerivAt_sqrt (openProbSimplex_ne_zero p i)
      refine (hsq.const_mul (2 : ℝ)).congr_deriv ?_
      have hpos : √(p.toProbSimplex.weights i) ≠ 0 :=
        (Real.sqrt_pos.mpr (openProbSimplex_pos p i)).ne'
      field_simp [hpos]
    have hw_md : MDifferentiableAt (𝓡 k) 𝓘(ℝ)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦ q.toProbSimplex.weights i) p :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
        i).contMDiff.comp (contMDiff_openProbSimplex_weights k)).mdifferentiableAt one_ne_zero
    have hw_all : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦
          (q.toProbSimplex.weights : Fin (k + 1) → ℝ)) p :=
      (contMDiff_openProbSimplex_weights k p).mdifferentiableAt one_ne_zero
    have hchain := TauCeti.mvfderiv_scalar_comp hw_md houter
    rw [show (fun x : ℝ ↦ 2 * √x) ∘
          (fun q : OpenProbSimplex (Fin (k + 1)) ↦ q.toProbSimplex.weights i) =
        fun q : OpenProbSimplex (Fin (k + 1)) ↦ 2 * √(q.toProbSimplex.weights i)
        from rfl] at hchain
    rw [hchain, smul_apply, hd_outer.deriv,
      TauCeti.mvfderiv_apply hw_all i, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, mvfderiv_openProbSimplex_weights_apply]
    simp [smul_eq_mul, div_eq_inv_mul]
  have hL : (L (mvfderiv (𝓡 k)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦
        fun j : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights j))
      p u)) i =
      mvfderiv (𝓡 k)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦
          fun j : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights j))
        p u i := rfl
  change (L (mvfderiv (𝓡 k)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦
        fun j : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights j))
      p u)) i = sqrtTangentMap p (openSimplexTangentEquiv k p u) i
  rw [hL, show mvfderiv (𝓡 k)
      (fun q : OpenProbSimplex (Fin (k + 1)) ↦
        fun j : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights j))
      p u i =
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ) i).comp
        (mvfderiv (𝓡 k)
          (fun q : OpenProbSimplex (Fin (k + 1)) ↦
            fun j : Fin (k + 1) ↦ 2 * √(q.toProbSimplex.weights j))
          p)) u from rfl, ← hproj, hmvf, sqrtTangentMap_apply]

/-- Pullback identity: the Euclidean inner product of the differentials of `openSqrtRadiusTwoEmbed`
coincides with `fisherRaoInner` via `openSimplexTangentEquiv`. -/
theorem inner_mvfderiv_openSqrtRadiusTwoEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    inner ℝ (mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p u)
      (mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p v) =
      fisherRaoInner p (openSimplexTangentEquiv k p u) (openSimplexTangentEquiv k p v) := by
  rw [mvfderiv_openSqrtRadiusTwoEmbed_apply, mvfderiv_openSqrtRadiusTwoEmbed_apply,
    inner_sqrtTangentMap_eq_fisherRaoInner]

/-- Injectivity of the differential of `openSqrtRadiusTwoEmbed k` at every point `p`. -/
theorem injective_mvfderiv_openSqrtRadiusTwoEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    Function.Injective (mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p) := by
  intro u v huv
  have h1 : sqrtTangentMap p (openSimplexTangentEquiv k p u) =
      sqrtTangentMap p (openSimplexTangentEquiv k p v) := by
    rwa [← mvfderiv_openSqrtRadiusTwoEmbed_apply, ← mvfderiv_openSqrtRadiusTwoEmbed_apply]
  exact (openSimplexTangentEquiv k p).injective (sqrtTangentMap_injective p h1)

/-- Injectivity of the differential of `openSqrtUnitEmbed k` at every point `p`. -/
theorem injective_mfderiv_openSqrtUnitEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    Function.Injective (mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  intro u v huv
  apply injective_mvfderiv_openSqrtRadiusTwoEmbed k p
  have hr2 : openSqrtRadiusTwoEmbed k =
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        (2 : ℝ) • (q : EuclideanSpace ℝ (Fin (k + 1)))) ∘ openSqrtUnitEmbed k := by
    ext q i; rfl
  have hsmul : MDifferentiableAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        (2 : ℝ) • (q : EuclideanSpace ℝ (Fin (k + 1)))) (openSqrtUnitEmbed k p) := by
    have hcoe : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 1
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
          EuclideanSpace ℝ (Fin (k + 1))) := contMDiff_coe_sphere
    exact (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))).contMDiff.comp
      hcoe).mdifferentiableAt one_ne_zero
  have hemb : MDifferentiableAt (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p :=
    (contMDiff_openSqrtUnitEmbed k (m := 1) p).mdifferentiableAt one_ne_zero
  have hcomp : ∀ w : TangentSpace (𝓡 k) p,
      mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p w =
        mvfderiv (𝓡 k) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
          (2 : ℝ) • (q : EuclideanSpace ℝ (Fin (k + 1)))) (openSqrtUnitEmbed k p)
          (mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p w) := fun w ↦ by
    rw [hr2, mvfderiv_comp_apply p hsmul hemb w]
  rw [hcomp u, hcomp v, huv]

/-- Invertibility of the differential of `openSqrtUnitEmbed k` at every point `p`. -/
theorem isInvertible_mfderiv_openSqrtUnitEmbed (k : ℕ) (p : OpenProbSimplex (Fin (k + 1))) :
    (mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p).IsInvertible :=
  (TauCeti.isInvertible_mfderiv_iff_injective rfl).mpr (injective_mfderiv_openSqrtUnitEmbed k p)

/-- Smooth Fisher–Rao Riemannian metric on `OpenProbSimplex (Fin (k + 1))`, induced by the
radius-$2$ sphere immersion `openSqrtRadiusTwoEmbed k`. -/
def fisherRaoRiemannianMetric (k : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
  TauCeti.inducedRiemannianMetric (n := ∞) (openSqrtRadiusTwoEmbed k)
    ((contMDiff_openSqrtRadiusTwoEmbed k (m := ω)).of_le le_top)
    (injective_mvfderiv_openSqrtRadiusTwoEmbed k)

/-- Explicit inner product formula for `fisherRaoRiemannianMetric k`. -/
@[simp]
theorem fisherRaoRiemannianMetric_inner (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (fisherRaoRiemannianMetric k).inner p u v =
      fisherRaoInner p (openSimplexTangentEquiv k p u) (openSimplexTangentEquiv k p v) := by
  rw [fisherRaoRiemannianMetric, TauCeti.inducedRiemannianMetric_inner,
    inner_mvfderiv_openSqrtRadiusTwoEmbed]

/-- Pullback of `TauCeti.sphereRoundMetricOfRadius 2 two_pos` along `openSqrtUnitEmbed k` equals
`fisherRaoRiemannianMetric k` pointwise on tangent vectors. -/
theorem sphereRoundMetricOfRadius_pullback_eq_fisherRao (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (@TauCeti.sphereRoundMetricOfRadius (EuclideanSpace ℝ (Fin (k + 1))) _ _ k
        ⟨finrank_euclideanSpace_fin⟩ 2 two_pos).inner (openSqrtUnitEmbed k p)
        (mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p u)
        (mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p v) =
      (fisherRaoRiemannianMetric k).inner p u v := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  rw [TauCeti.sphereRoundMetricOfRadius_inner_eq_inner_mvfderiv_smul two_pos]
  have hr2 : openSqrtRadiusTwoEmbed k =
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        (2 : ℝ) • (q : EuclideanSpace ℝ (Fin (k + 1)))) ∘ openSqrtUnitEmbed k := by
    ext q i; rfl
  have hsmul : MDifferentiableAt (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1)))
      (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        (2 : ℝ) • (q : EuclideanSpace ℝ (Fin (k + 1)))) (openSqrtUnitEmbed k p) := by
    have hcoe : ContMDiff (𝓡 k) 𝓘(ℝ, EuclideanSpace ℝ (Fin (k + 1))) 1
        ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 →
          EuclideanSpace ℝ (Fin (k + 1))) := contMDiff_coe_sphere
    exact (((2 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (k + 1)))).contMDiff.comp
      hcoe).mdifferentiableAt one_ne_zero
  have hemb : MDifferentiableAt (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p :=
    (contMDiff_openSqrtUnitEmbed k (m := 1) p).mdifferentiableAt one_ne_zero
  have hcomp : ∀ w : TangentSpace (𝓡 k) p,
      mvfderiv (𝓡 k) (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
        (2 : ℝ) • (q : EuclideanSpace ℝ (Fin (k + 1)))) (openSqrtUnitEmbed k p)
        (mfderiv (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) p w) =
      mvfderiv (𝓡 k) (openSqrtRadiusTwoEmbed k) p w := fun w ↦ by
    rw [hr2, mvfderiv_comp_apply p hsmul hemb w]
  rw [hcomp u, hcomp v, fisherRaoRiemannianMetric, TauCeti.inducedRiemannianMetric_inner]

/-- Bundled metric equality: `fisherRaoRiemannianMetric k` is the pullback of
`TauCeti.sphereRoundMetricOfRadius 2 two_pos` along `openSqrtUnitEmbed k`. -/
theorem pullback_sphereRoundMetricOfRadius_eq_fisherRao (k : ℕ) :
    (@TauCeti.sphereRoundMetricOfRadius (EuclideanSpace ℝ (Fin (k + 1))) _ _ k
        ⟨finrank_euclideanSpace_fin⟩ 2 two_pos).pullback (openSqrtUnitEmbed k)
        ((contMDiff_openSqrtUnitEmbed k (m := ω)).of_le le_top)
        (injective_mfderiv_openSqrtUnitEmbed k) =
      fisherRaoRiemannianMetric k := by
  ext p u v
  rw [Bundle.ContMDiffRiemannianMetric.pullback_inner,
    sphereRoundMetricOfRadius_pullback_eq_fisherRao]

/-- `openSqrtUnitEmbed k` is a local Riemannian isometry from `(OpenProbSimplex (Fin (k + 1)),
fisherRaoRiemannianMetric k)` to `(S^k, sphereRoundMetricOfRadius 2 two_pos)`. -/
theorem isLocalRiemannianIsometry_openSqrtUnitEmbed (k : ℕ) :
    let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
      ⟨(fisherRaoRiemannianMetric k).toRiemannianMetric⟩
    let _ : RiemannianBundle
        (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ TangentSpace (𝓡 k) x) :=
      ⟨(@TauCeti.sphereRoundMetricOfRadius (EuclideanSpace ℝ (Fin (k + 1))) _ _ k
        ⟨finrank_euclideanSpace_fin⟩ 2 two_pos).toRiemannianMetric⟩
    TauCeti.IsLocalRiemannianIsometry (𝓡 k) (𝓡 k) (openSqrtUnitEmbed k) :=
  let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
    ⟨(fisherRaoRiemannianMetric k).toRiemannianMetric⟩
  let _ : RiemannianBundle
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ TangentSpace (𝓡 k) x) :=
    ⟨(@TauCeti.sphereRoundMetricOfRadius (EuclideanSpace ℝ (Fin (k + 1))) _ _ k
      ⟨finrank_euclideanSpace_fin⟩ 2 two_pos).toRiemannianMetric⟩
  { contMDiff := (contMDiff_openSqrtUnitEmbed k (m := ω)).of_le le_top
    isInvertible_mfderiv := isInvertible_mfderiv_openSqrtUnitEmbed k
    inner_mfderiv := fun p u v ↦ sphereRoundMetricOfRadius_pullback_eq_fisherRao k p u v }

end SphereIsometry

/-! ### Section 3: Constant Sectional Curvature and Base-2 Jensen–Shannon Compatibility -/

section CurvatureAndJSD

/-- Constant curvature tensor property for `fisherRaoRiemannianMetric k` with sectional curvature
$\kappa = 1 / 4$. -/
theorem isConstantCurvatureTensor_fisherRaoRiemannianMetric (k : ℕ) :
    (fisherRaoRiemannianMetric k).IsConstantCurvatureTensor (1 / 4) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (k + 1))) = k + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have hisom := isLocalRiemannianIsometry_openSqrtUnitEmbed k
  let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
    ⟨(fisherRaoRiemannianMetric k).toRiemannianMetric⟩
  let _ : RiemannianBundle
      (fun x : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ TangentSpace (𝓡 k) x) :=
    ⟨(TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k) 2
      two_pos).toRiemannianMetric⟩
  have hcurv : (TauCeti.sphereRoundMetricOfRadius (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k) 2
      two_pos).IsConstantCurvatureTensor (1 / 4) := by
    have h := TauCeti.isConstantCurvatureTensor_sphereRoundMetricOfRadius
      (E := EuclideanSpace ℝ (Fin (k + 1))) (n := k) two_pos
    simpa [show ((2 : ℝ) ^ 2)⁻¹ = 1 / 4 by norm_num] using h
  rw [Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_iff]
  intro p w u v
  apply hisom.mfderiv_injective p
  rw [hisom.mfderiv_curvatureTensor,
    Bundle.ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _ hcurv]
  simp only [map_smul, map_sub]
  rw [hisom.inner_mfderiv p u v, hisom.inner_mfderiv p w v]

/-- Constant sectional curvature $1 / 4$ for the Levi-Civita connection of
`fisherRaoRiemannianMetric k`. -/
theorem hasConstantSectionalCurvature_fisherRaoRiemannianMetric (k : ℕ) :
    let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
      ⟨(fisherRaoRiemannianMetric k).toRiemannianMetric⟩
    CovariantDerivative.HasConstantSectionalCurvature
      (CovariantDerivative.leviCivitaConnection (𝓡 k) (OpenProbSimplex (Fin (k + 1))))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 k)) (1 / 4) :=
  let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
    ⟨(fisherRaoRiemannianMetric k).toRiemannianMetric⟩
  CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub _ _ _
    (Bundle.ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _
      (isConstantCurvatureTensor_fisherRaoRiemannianMetric k))

/-- Every tangent two-plane of `(OpenProbSimplex (Fin (k + 1)), fisherRaoRiemannianMetric k)` has
sectional curvature `1 / 4`. -/
theorem sectionalCurvature_fisherRaoRiemannianMetric (k : ℕ)
    (p : OpenProbSimplex (Fin (k + 1))) {u v : TangentSpace (𝓡 k) p}
    (huv : LinearIndependent ℝ ![u, v]) :
    (fisherRaoRiemannianMetric k).sectionalCurvature p u v = 1 / 4 := by
  let _ : RiemannianBundle (fun q : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) q) :=
    ⟨(fisherRaoRiemannianMetric k).toRiemannianMetric⟩
  rw [Bundle.ContMDiffRiemannianMetric.sectionalCurvature_def]
  exact ((hasConstantSectionalCurvature_fisherRaoRiemannianMetric
    k).hasSectionalCurvatureAt p).sectionalCurvature_eq u v huv

/-- Base-$2$ Jensen–Shannon Riemannian metric on $\Delta_{k+1}^\circ$, defined by rescaling
`fisherRaoRiemannianMetric k` by $(8 \log 2)^{-1}$. -/
def jsdBase2RiemannianMetric (k : ℕ) :
    Bundle.ContMDiffRiemannianMetric (𝓡 k) ∞ (EuclideanSpace ℝ (Fin k))
      (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
  (fisherRaoRiemannianMetric k).rescale (fun _ ↦ (8 * Real.log 2)⁻¹) contMDiff_const
    fun _ ↦ inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos one_lt_two))

@[simp]
theorem jsdBase2RiemannianMetric_inner (k : ℕ) (p : OpenProbSimplex (Fin (k + 1)))
    (u v : TangentSpace (𝓡 k) p) :
    (jsdBase2RiemannianMetric k).inner p u v =
      (1 / (8 * Real.log 2)) * (fisherRaoRiemannianMetric k).inner p u v := by
  rw [jsdBase2RiemannianMetric, Bundle.ContMDiffRiemannianMetric.rescale_inner, one_div]

/-- Constant curvature tensor property for `jsdBase2RiemannianMetric k` with sectional curvature
$\kappa = 2 \log 2$. -/
theorem isConstantCurvatureTensor_jsdBase2RiemannianMetric (k : ℕ) :
    (jsdBase2RiemannianMetric k).IsConstantCurvatureTensor (2 * Real.log 2) := by
  have hc : 0 < (8 * Real.log 2)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  rw [jsdBase2RiemannianMetric,
    Bundle.ContMDiffRiemannianMetric.isConstantCurvatureTensor_rescale_const_iff _ hc]
  have hval : (8 * Real.log 2)⁻¹ * (2 * Real.log 2) = 1 / 4 := by
    field_simp [(Real.log_pos one_lt_two).ne']; ring
  rw [hval]
  exact isConstantCurvatureTensor_fisherRaoRiemannianMetric k

/-- Constant sectional curvature $2 \log 2$ for the Levi-Civita connection of
`jsdBase2RiemannianMetric k`. -/
theorem hasConstantSectionalCurvature_jsdBase2RiemannianMetric (k : ℕ) :
    let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
      ⟨(jsdBase2RiemannianMetric k).toRiemannianMetric⟩
    CovariantDerivative.HasConstantSectionalCurvature
      (CovariantDerivative.leviCivitaConnection (𝓡 k) (OpenProbSimplex (Fin (k + 1))))
      (CovariantDerivative.isMetricCompatible_leviCivitaConnection (𝓡 k)) (2 * Real.log 2) :=
  let _ : RiemannianBundle (fun p : OpenProbSimplex (Fin (k + 1)) ↦ TangentSpace (𝓡 k) p) :=
    ⟨(jsdBase2RiemannianMetric k).toRiemannianMetric⟩
  CovariantDerivative.hasConstantSectionalCurvature_of_curvatureTensor_eq_smul_inner_sub _ _ _
    (Bundle.ContMDiffRiemannianMetric.IsConstantCurvatureTensor.curvatureTensor_eq _ _
      (isConstantCurvatureTensor_jsdBase2RiemannianMetric k))

/-- Every tangent two-plane of `(OpenProbSimplex (Fin (k + 1)), jsdBase2RiemannianMetric k)` has
sectional curvature $2 \log 2$. -/
theorem sectionalCurvature_jsdBase2RiemannianMetric (k : ℕ)
    (p : OpenProbSimplex (Fin (k + 1))) {u v : TangentSpace (𝓡 k) p}
    (huv : LinearIndependent ℝ ![u, v]) :
    (jsdBase2RiemannianMetric k).sectionalCurvature p u v = 2 * Real.log 2 := by
  have hc : 0 < (8 * Real.log 2)⁻¹ :=
    inv_pos.mpr (mul_pos (by norm_num) (Real.log_pos one_lt_two))
  rw [jsdBase2RiemannianMetric,
    Bundle.ContMDiffRiemannianMetric.sectionalCurvature_rescale_const _ hc,
    sectionalCurvature_fisherRaoRiemannianMetric k p huv]
  field_simp [(Real.log_pos one_lt_two).ne']; ring

/-- Infinitesimal metric speed compatibility: for any curve `γ` in `ProbSimplex (Fin (k + 1))`
passing through `p.toProbSimplex` with velocity `(openSimplexTangentEquiv k p u).1`, the base-$2$
JSD speed $d_{\mathrm{JS}, 2}(p, \gamma(t)) / |t|$ converges to the Riemannian norm
$\sqrt{g^{\mathrm{JS}, 2}_p(u, u)}$. -/
theorem tendsto_finiteJSDistBase2_div_abs_eq_norm {k : ℕ} (p : OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace (𝓡 k) p) {γ : ℝ → ProbSimplex (Fin (k + 1))} (hγ0 : γ 0 = p.toProbSimplex)
    (hγu : ∀ i : Fin (k + 1),
      HasDerivAt (fun t : ℝ ↦ (γ t).weights i) ((openSimplexTangentEquiv k p u).val i) 0) :
    Tendsto (fun t : ℝ ↦ finiteJSDistBase2 p.toProbSimplex (γ t) / |t|) (𝓝[≠] 0)
      (𝓝 (√((jsdBase2RiemannianMetric k).inner p u u))) := by
  have h := tendsto_finiteJSDistBase2_div_abs p.pos hγ0 hγu
  simpa only [jsdBase2RiemannianMetric_inner, fisherRaoRiemannianMetric_inner,
    fisherRaoInner_def, ← sq] using h

/-- Squared infinitesimal metric speed compatibility:
$\lim_{t \to 0} d_{\mathrm{JS}, 2}(p, \gamma(t))^2 / t^2 = g^{\mathrm{JS}, 2}_p(u, u)$. -/
theorem tendsto_finiteJSDistBase2_sq_div_sq {k : ℕ} (p : OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace (𝓡 k) p) {γ : ℝ → ProbSimplex (Fin (k + 1))} (hγ0 : γ 0 = p.toProbSimplex)
    (hγu : ∀ i : Fin (k + 1),
      HasDerivAt (fun t : ℝ ↦ (γ t).weights i) ((openSimplexTangentEquiv k p u).val i) 0) :
    Tendsto (fun t : ℝ ↦ finiteJSDistBase2 p.toProbSimplex (γ t) ^ 2 / t ^ 2) (𝓝[≠] 0)
      (𝓝 ((jsdBase2RiemannianMetric k).inner p u u)) := by
  have hsp := (tendsto_finiteJSDistBase2_div_abs_eq_norm p u hγ0 hγu).pow 2
  have hnn : 0 ≤ (jsdBase2RiemannianMetric k).inner p u u := by
    rw [jsdBase2RiemannianMetric_inner, fisherRaoRiemannianMetric_inner]
    exact mul_nonneg (one_div_nonneg.mpr (mul_nonneg (by norm_num) (Real.log_pos one_lt_two).le))
      (fisherRaoInner_nonneg p _)
  rw [Real.sq_sqrt hnn] at hsp
  refine hsp.congr fun t ↦ ?_
  rw [div_pow, sq_abs]

/-- Manifold-curve metric speed compatibility for differentiable curves
`γ : ℝ → OpenProbSimplex (Fin (k + 1))` with `γ 0 = p` and tangent velocity `u`. -/
theorem tendsto_finiteJSDistBase2_sq_div_sq_manifold {k : ℕ} (p : OpenProbSimplex (Fin (k + 1)))
    (γ : ℝ → OpenProbSimplex (Fin (k + 1))) (hγ0 : γ 0 = p)
    (hγ : MDifferentiableAt 𝓘(ℝ) (𝓡 k) γ 0) :
    Tendsto (fun t : ℝ ↦ finiteJSDistBase2 p.toProbSimplex (γ t).toProbSimplex ^ 2 / t ^ 2)
      (𝓝[≠] 0) (𝓝 ((jsdBase2RiemannianMetric k).inner p (mfderiv 𝓘(ℝ) (𝓡 k) γ 0 1)
        (mfderiv 𝓘(ℝ) (𝓡 k) γ 0 1))) := by
  subst hγ0
  have hγu : ∀ i : Fin (k + 1),
      HasDerivAt (fun t : ℝ ↦ (γ t).toProbSimplex.weights i)
        ((openSimplexTangentEquiv k (γ 0) (mfderiv 𝓘(ℝ) (𝓡 k) γ 0 1)).val i) 0 := by
    intro i
    have hw : MDifferentiableAt (𝓡 k) 𝓘(ℝ)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦ q.toProbSimplex.weights i) (γ 0) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 1) ↦ ℝ)
        i).contMDiff.comp (contMDiff_openProbSimplex_weights k)).mdifferentiableAt one_ne_zero
    have hw_all : MDifferentiableAt (𝓡 k) 𝓘(ℝ, Fin (k + 1) → ℝ)
        (fun q : OpenProbSimplex (Fin (k + 1)) ↦
          (q.toProbSimplex.weights : Fin (k + 1) → ℝ)) (γ 0) :=
      (contMDiff_openProbSimplex_weights k (γ 0)).mdifferentiableAt one_ne_zero
    have hcomp := (hw.comp (0 : ℝ) hγ).differentiableAt.hasDerivAt
    have hderiv_val :
        deriv (fun t : ℝ ↦ (γ t).toProbSimplex.weights i) 0 =
          (openSimplexTangentEquiv k (γ 0) (mfderiv 𝓘(ℝ) (𝓡 k) γ 0 1)).val i := by
      have hmvf : mvfderiv 𝓘(ℝ) (fun t : ℝ ↦ (γ t).toProbSimplex.weights i) 0 1 =
          deriv (fun t : ℝ ↦ (γ t).toProbSimplex.weights i) 0 := by
        rw [mvfderiv_eq_fderiv, ContinuousLinearMap.comp_apply, fderiv_eq_smul_deriv]
        change (1 : ℝ) • deriv (fun t : ℝ ↦ (γ t).toProbSimplex.weights i) 0 =
          deriv (fun t : ℝ ↦ (γ t).toProbSimplex.weights i) 0
        exact one_smul ℝ _
      rw [← hmvf,
        show (fun t : ℝ ↦ (γ t).toProbSimplex.weights i) =
          (fun q : OpenProbSimplex (Fin (k + 1)) ↦ q.toProbSimplex.weights i) ∘ γ from rfl,
        mvfderiv_comp_apply 0 hw hγ 1, TauCeti.mvfderiv_apply hw_all i,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        mvfderiv_openProbSimplex_weights_apply]
    rwa [← hderiv_val]
  exact tendsto_finiteJSDistBase2_sq_div_sq (γ 0) (mfderiv 𝓘(ℝ) (𝓡 k) γ 0 1) rfl hγu

/-- Mixed Hessian compatibility: the JSD Riemannian bilinear form equals $-\frac{1}{2}$ times the
mixed second derivative of base-$2$ finite Jensen–Shannon divergence at $0$. -/
theorem mixed_hessian_finiteJSDBase2_eq_jsdBase2RiemannianMetric {k : ℕ}
    (p : OpenProbSimplex (Fin (k + 1))) (u v : TangentSpace (𝓡 k) p)
    {γ₁ γ₂ : ℝ → ProbSimplex (Fin (k + 1))}
    (hγ₁0 : γ₁ 0 = p.toProbSimplex) (hγ₂0 : γ₂ 0 = p.toProbSimplex)
    (hγ₁u : ∀ i : Fin (k + 1),
      HasDerivAt (fun s : ℝ ↦ (γ₁ s).weights i) ((openSimplexTangentEquiv k p u).val i) 0)
    (hγ₂v : ∀ i : Fin (k + 1),
      HasDerivAt (fun t : ℝ ↦ (γ₂ t).weights i) ((openSimplexTangentEquiv k p v).val i) 0) :
    -(1 / 2) * deriv (fun s : ℝ ↦ deriv (fun t : ℝ ↦ finiteJSDBase2 (γ₁ s) (γ₂ t)) 0) 0 =
      (jsdBase2RiemannianMetric k).inner p u v := by
  have hm := mixed_hessian_finiteJSDBase2_at_zero p.pos hγ₁0 hγ₂0 hγ₁u hγ₂v
  rw [jsdBase2RiemannianMetric_inner, fisherRaoRiemannianMetric_inner, fisherRaoInner_def, ← hm]
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog]; ring

/-- Infinitesimal metric speed compatibility for `fisherRaoDist` and `fisherRaoRiemannianMetric`:
$d_{\mathrm{FR}}(p, \gamma(t)) / |t| \to \sqrt{g^{\mathrm{FR}}_p(u, u)}$. -/
theorem tendsto_fisherRaoDist_div_abs_eq_norm {k : ℕ} (p : OpenProbSimplex (Fin (k + 1)))
    (u : TangentSpace (𝓡 k) p) {γ : ℝ → ProbSimplex (Fin (k + 1))} (hγ0 : γ 0 = p.toProbSimplex)
    (hγu : ∀ i : Fin (k + 1),
      HasDerivAt (fun t : ℝ ↦ (γ t).weights i) ((openSimplexTangentEquiv k p u).val i) 0) :
    Tendsto (fun t : ℝ ↦ fisherRaoDist p.toProbSimplex (γ t) / |t|) (𝓝[≠] 0)
      (𝓝 (√((fisherRaoRiemannianMetric k).inner p u u))) := by
  have h := (tendsto_arccos_simplexBhattacharyya_div_abs p.pos hγ0 hγu).const_mul 2
  refine (h.congr fun t ↦ ?_).trans_eq ?_
  · rw [fisherRaoDist_def, bhattacharyyaAngle_def, mul_div_assoc]
  rw [fisherRaoRiemannianMetric_inner, fisherRaoInner_def]
  have hhalf : √((1 : ℝ) / 4) = 1 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  rw [Real.sqrt_mul (by norm_num), hhalf, ← mul_assoc,
    show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul]
  simp_rw [sq]

end CurvatureAndJSD

end InformationTheory

end
