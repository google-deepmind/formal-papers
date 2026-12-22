module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic
public import TauCeti.Topology.MetricSpace.Thickening
import TauCeti.Probability.Distributions.Beta.Uniform
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Light Cones, the 3D Wave Fundamental Solution Measure, and Its Fourier Transform

This module provides the foundational geometric and measure-theoretic objects for the three-
dimensional linear wave equation $\partial_t^2 u - \Delta u = 0$, proved under standard Lean
axioms:

1. **Closed neighborhoods and past light cones** (`PaperLib.Metric.closedNeighborhood`,
   `PaperLib.Metric.pastLightCone`): defined in arbitrary pseudometric spaces via `Metric.infDist`,
   with closedness, monotonicity, exact identification with `Metric.cthickening`, backward
   light-cone propagation under vector shifts (`PaperLib.Metric.sub_mem_pastLightCone_of_norm_le`),
   and guarded boundedness and compactness for nonempty bounded sets `D` in proper spaces.
2. **Three-dimensional wave fundamental solution measure**
   (`PaperLib.MeasureTheory.waveFundSolMeasure`): defined directly on
   `TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))` by pushing forward under
   `u ↦ r • u` and scaling by `ENNReal.ofReal r` (total mass `r` for `0 ≤ r` and `0` for `r ≤ 0`),
   together with sphere-supported convolutions `PaperLib.MeasureTheory.waveKernelConv` and
   `PaperLib.MeasureTheory.waveSphereConv` and time-integrated scaling identities.
3. **Explicit 3D Fourier transform** (`PaperLib.MeasureTheory.waveFundSolFourier`,
   `PaperLib.MeasureTheory.integral_cexp_waveFundSolMeasure`): the exact identity
   $\int_{\mathbb{R}^3} e^{-i \langle \xi, z \rangle}\, dG_t(z) = \sin(t \|\xi\|) / \|\xi\|$
   (extended continuously by $t$ at $\xi = 0$) for all $t \ge 0$ and $\xi \in \mathbb{R}^3$, proved
   via `TauCeti.Probability.map_inner_uniformSphereMeasure` and
   `TauCeti.Probability.betaMeasure_one_one`, together with the sharp pointwise and $L^2$ bounds
   $|\widehat{G}_t(\xi)| \le \min(|t|, \|\xi\|^{-1})$ and
   $|\widehat{G}_t(\xi)|^2 \le \min(t^2, \|\xi\|^{-2})$.

## Main definitions

* `PaperLib.Metric.closedNeighborhood`, `PaperLib.Metric.pastLightCone`: closed $a$-neighborhood
  $D^a$ and past light cone $K_a^D(T, t)$ on arbitrary pseudometric spaces.
* `PaperLib.MeasureTheory.waveFundSolMeasure`: fundamental solution measure $G_r$ of the 3D wave
  operator.
* `PaperLib.MeasureTheory.waveKernelConv`, `PaperLib.MeasureTheory.waveSphereConv`: convolution
  $(G_r * \phi)(x)$ and signed spherical mean operator
  $\mathcal{S}_r(\phi)(x) = r \int_{S^2} \phi(x - r u)\, d\sigma(u)$.
* `PaperLib.MeasureTheory.waveFundSolFourier`: explicit Fourier transform symbol $\widehat{G}_t$
  of $G_t$.

## Main results

* `PaperLib.Metric.isClosed_closedNeighborhood`, `PaperLib.Metric.isBounded_closedNeighborhood`,
  `PaperLib.Metric.isCompact_closedNeighborhood`, `PaperLib.Metric.isClosed_pastLightCone`,
  `PaperLib.Metric.isBounded_pastLightCone`, `PaperLib.Metric.isCompact_pastLightCone`:
  topological closedness, boundedness, and compactness of closed neighborhoods and past light cones.
* `PaperLib.Metric.sub_mem_pastLightCone_of_norm_le_mul`,
  `PaperLib.Metric.sub_mem_pastLightCone_of_norm_le`: finite speed of propagation for spatial
  increments inside the past light cone.
* `PaperLib.MeasureTheory.integral_waveFundSolMeasure`,
  `PaperLib.MeasureTheory.waveKernelConv_eq_waveSphereConv`,
  `PaperLib.MeasureTheory.integral_waveKernelConv_time_eq`,
  `PaperLib.MeasureTheory.waveKernelConv_eq_of_eqOn_pastLightCone`: spherical integral reduction,
  time-integrated scaling, and cone locality for `PaperLib.MeasureTheory.waveKernelConv`.
* `PaperLib.MeasureTheory.integral_cexp_waveFundSolMeasure`,
  `PaperLib.MeasureTheory.abs_waveFundSolFourier_le`,
  `PaperLib.MeasureTheory.abs_waveFundSolFourier_le_inv_norm`,
  `PaperLib.MeasureTheory.waveFundSolFourier_sq_le`: explicit 3D Fourier transform of $G_t$ and
  its Dalang–Sanz-Solé upper bounds.

## References

* R. C. Dalang and M. Sanz-Solé, *Hölder-Sobolev regularity of the solution to the stochastic wave
  equation in dimension three*, Mem. Amer. Math. Soc. **199** (2009), no. 931,
  doi:10.1090/memo/0931.
* L. C. Evans, *Partial Differential Equations*, 2nd ed., Grad. Stud. Math. **19**, Amer. Math.
  Soc., Providence, RI, 2010, doi:10.1090/gsm/019.
* F. John, *Partial Differential Equations*, Appl. Math. Sci. **1**, Springer, New York, 1971,
  doi:10.1007/978-1-4615-9966-1.
* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, Classics in
  Mathematics, Springer, Berlin, 2003, doi:10.1007/978-3-642-61497-2.
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal NNReal InnerProductSpace

namespace PaperLib

/-! ### Closed neighborhoods and past light cones in pseudometric spaces -/

namespace Metric

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- Closed `a`-neighborhood of a subset `D` in a pseudometric space: the set of points whose
infimum distance to `D` is at most `a`. -/
@[expose] def closedNeighborhood (D : Set X) (a : ℝ) : Set X :=
  {z | _root_.Metric.infDist z D ≤ a}

/-- Definitional formula for `PaperLib.Metric.closedNeighborhood`. -/
theorem closedNeighborhood_def (D : Set X) (a : ℝ) :
    closedNeighborhood D a = {z | _root_.Metric.infDist z D ≤ a} := rfl

/-- Membership characterization for `PaperLib.Metric.closedNeighborhood`. -/
@[simp, grind =]
theorem mem_closedNeighborhood_iff {D : Set X} {a : ℝ} {z : X} :
    z ∈ closedNeighborhood D a ↔ _root_.Metric.infDist z D ≤ a := Iff.rfl

/-- For nonempty `D` and nonnegative radius `a`, `closedNeighborhood D a` coincides with
Mathlib's closed thickening `Metric.cthickening a D`. -/
theorem closedNeighborhood_eq_cthickening {D : Set X} (hD : D.Nonempty) {a : ℝ} (ha : 0 ≤ a) :
    closedNeighborhood D a = _root_.Metric.cthickening a D := by
  ext z
  exact (TauCeti.mem_cthickening_iff_infDist_le hD ha).symm

/-- For negative radius `a`, `closedNeighborhood D a` is empty. -/
theorem closedNeighborhood_of_neg {D : Set X} {a : ℝ} (ha : a < 0) :
    closedNeighborhood D a = ∅ := by
  ext z
  simp only [mem_closedNeighborhood_iff, Set.mem_empty_iff_false, iff_false, not_le]
  exact ha.trans_le _root_.Metric.infDist_nonneg

/-- Every closed neighborhood `closedNeighborhood D a` is a closed set. -/
theorem isClosed_closedNeighborhood (D : Set X) (a : ℝ) :
    IsClosed (closedNeighborhood D a) :=
  IsClosed.preimage (_root_.Metric.continuous_infDist_pt D) isClosed_Iic

/-- For `0 ≤ a`, every set `D` is contained in `closedNeighborhood D a`. -/
theorem subset_closedNeighborhood (D : Set X) {a : ℝ} (ha : 0 ≤ a) :
    D ⊆ closedNeighborhood D a := fun z hz ↦ by
  rw [mem_closedNeighborhood_iff, _root_.Metric.infDist_zero_of_mem hz]
  exact ha

/-- Monotonicity of `closedNeighborhood` in the radius. -/
theorem closedNeighborhood_mono (D : Set X) {a b : ℝ} (hab : a ≤ b) :
    closedNeighborhood D a ⊆ closedNeighborhood D b := fun _ hz ↦
  le_trans hz hab

/-- Monotonicity of `closedNeighborhood` in the base set, guarded by nonemptiness of the
smaller set so totalized `infDist _ ∅ = 0` cannot invert the inclusion. -/
theorem closedNeighborhood_subset_of_subset {D₁ D₂ : Set X} (hD₁ : D₁.Nonempty)
    (h : D₁ ⊆ D₂) (a : ℝ) :
    closedNeighborhood D₁ a ⊆ closedNeighborhood D₂ a := fun _ hz ↦
  (_root_.Metric.infDist_le_infDist_of_subset h hD₁).trans hz

/-- A point at distance at most `a` from some point of `D` belongs to `closedNeighborhood D a`. -/
theorem mem_closedNeighborhood_of_dist_le {D : Set X} {a : ℝ} {y z : X}
    (hy : y ∈ D) (hyz : dist z y ≤ a) : z ∈ closedNeighborhood D a :=
  (_root_.Metric.infDist_le_dist_of_mem hy).trans hyz

/-- Boundedness of `closedNeighborhood D a` for bounded nonempty sets `D`. -/
theorem isBounded_closedNeighborhood {D : Set X}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) (a : ℝ) :
    Bornology.IsBounded (closedNeighborhood D a) := by
  rcases lt_or_ge a 0 with ha | ha
  · rw [closedNeighborhood_of_neg ha]
    exact Bornology.isBounded_empty
  · rw [closedNeighborhood_eq_cthickening hD ha]
    exact hDbdd.cthickening

/-- Compactness of `closedNeighborhood D a` for bounded nonempty sets `D` in a proper space. -/
theorem isCompact_closedNeighborhood [ProperSpace X] {D : Set X}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) (a : ℝ) :
    IsCompact (closedNeighborhood D a) :=
  _root_.Metric.isCompact_of_isClosed_isBounded (isClosed_closedNeighborhood D a)
    (isBounded_closedNeighborhood hDbdd hD a)

/-- Past light cone `K_a^D(t) = {y | infDist y D ≤ a * (T - t)}` associated with a spatial region
`D`, propagation speed `a`, horizon `T`, and time `t`. -/
@[expose] def pastLightCone (D : Set X) (a T t : ℝ) : Set X :=
  {y | _root_.Metric.infDist y D ≤ a * (T - t)}

/-- Definitional formula for `PaperLib.Metric.pastLightCone`. -/
theorem pastLightCone_def (D : Set X) (a T t : ℝ) :
    pastLightCone D a T t = {y | _root_.Metric.infDist y D ≤ a * (T - t)} := rfl

/-- Membership characterization for `PaperLib.Metric.pastLightCone`. -/
@[simp, grind =]
theorem mem_pastLightCone_iff {D : Set X} {a T t : ℝ} {y : X} :
    y ∈ pastLightCone D a T t ↔ _root_.Metric.infDist y D ≤ a * (T - t) := Iff.rfl

/-- Every past light cone is a closed neighborhood with radius `a * (T - t)`. -/
theorem pastLightCone_eq_closedNeighborhood (D : Set X) (a T t : ℝ) :
    pastLightCone D a T t = closedNeighborhood D (a * (T - t)) := rfl

/-- For nonempty `D`, `0 ≤ a`, and `t ≤ T`, the past light cone equals
`Metric.cthickening (a * (T - t)) D`. -/
theorem pastLightCone_eq_cthickening {D : Set X} (hD : D.Nonempty) {a T t : ℝ}
    (ha : 0 ≤ a) (ht : t ≤ T) :
    pastLightCone D a T t = _root_.Metric.cthickening (a * (T - t)) D :=
  closedNeighborhood_eq_cthickening hD (mul_nonneg ha (sub_nonneg.mpr ht))

/-- Every past light cone is closed. -/
theorem isClosed_pastLightCone (D : Set X) (a T t : ℝ) :
    IsClosed (pastLightCone D a T t) :=
  isClosed_closedNeighborhood D (a * (T - t))

/-- For `0 ≤ a` and `t ≤ T`, `D` is contained in `pastLightCone D a T t`. -/
theorem subset_pastLightCone (D : Set X) {a T t : ℝ} (ha : 0 ≤ a) (ht : t ≤ T) :
    D ⊆ pastLightCone D a T t :=
  subset_closedNeighborhood D (mul_nonneg ha (sub_nonneg.mpr ht))

/-- Past light cones expand as time decreases when `0 ≤ a`. -/
theorem pastLightCone_mono_time (D : Set X) {a T s t : ℝ} (ha : 0 ≤ a) (hst : s ≤ t) :
    pastLightCone D a T t ⊆ pastLightCone D a T s :=
  closedNeighborhood_mono D (mul_le_mul_of_nonneg_left (sub_le_sub_left hst T) ha)

/-- Past light cones expand with increasing speed `a` for `t ≤ T`. -/
theorem pastLightCone_mono_speed (D : Set X) {a₁ a₂ T t : ℝ} (ha : a₁ ≤ a₂) (ht : t ≤ T) :
    pastLightCone D a₁ T t ⊆ pastLightCone D a₂ T t :=
  closedNeighborhood_mono D (mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr ht))

/-- Monotonicity of `pastLightCone` in the base set `D`, guarded by nonemptiness of `D₁`. -/
theorem pastLightCone_subset_of_subset {D₁ D₂ : Set X} (hD₁ : D₁.Nonempty)
    (h : D₁ ⊆ D₂) (a T t : ℝ) :
    pastLightCone D₁ a T t ⊆ pastLightCone D₂ a T t :=
  closedNeighborhood_subset_of_subset hD₁ h (a * (T - t))

/-- For `0 ≤ a` and `0 ≤ t`, every past light cone slice `pastLightCone D a T t` is contained in
`closedNeighborhood D (a * T)`. -/
theorem pastLightCone_subset_closedNeighborhood (D : Set X) {a T t : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) :
    pastLightCone D a T t ⊆ closedNeighborhood D (a * T) :=
  closedNeighborhood_mono D (mul_le_mul_of_nonneg_left (sub_le_self T ht) ha)

/-- Boundedness of `pastLightCone D a T t` for bounded nonempty `D`. -/
theorem isBounded_pastLightCone {D : Set X}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) (a T t : ℝ) :
    Bornology.IsBounded (pastLightCone D a T t) :=
  isBounded_closedNeighborhood hDbdd hD (a * (T - t))

/-- Compactness of `pastLightCone D a T t` for bounded nonempty `D` in a proper space. -/
theorem isCompact_pastLightCone [ProperSpace X] {D : Set X}
    (hDbdd : Bornology.IsBounded D) (hD : D.Nonempty) (a T t : ℝ) :
    IsCompact (pastLightCone D a T t) :=
  isCompact_closedNeighborhood hDbdd hD (a * (T - t))

end PseudoMetric

section NormedGroup

variable {E : Type*} [NormedAddCommGroup E]

/-- Shifting a point in `closedNeighborhood D r` by a vector of norm at most `a` keeps it inside
`closedNeighborhood D (r + a)`. -/
theorem add_mem_closedNeighborhood_of_norm_le {D : Set E} {r a : ℝ} {x z : E}
    (hx : x ∈ closedNeighborhood D r) (hz : ‖z‖ ≤ a) :
    x + z ∈ closedNeighborhood D (r + a) := by
  rw [mem_closedNeighborhood_iff] at hx ⊢
  calc
    _root_.Metric.infDist (x + z) D ≤ _root_.Metric.infDist x D + dist (x + z) x :=
      _root_.Metric.infDist_le_infDist_add_dist
    _ ≤ r + ‖z‖ := by
      rw [dist_eq_norm, add_sub_cancel_left]
      exact add_le_add hx le_rfl
    _ ≤ r + a := add_le_add le_rfl hz

/-- Subtracting a vector of norm at most `a` from a point of `closedNeighborhood D r` keeps it
inside `closedNeighborhood D (r + a)`. -/
theorem sub_mem_closedNeighborhood_of_norm_le {D : Set E} {r a : ℝ} {x z : E}
    (hx : x ∈ closedNeighborhood D r) (hz : ‖z‖ ≤ a) :
    x - z ∈ closedNeighborhood D (r + a) := by
  rw [sub_eq_add_neg]
  exact add_mem_closedNeighborhood_of_norm_le hx (by simpa using hz)

/-- For `x ∈ D` and `‖z‖ ≤ a`, `x - z ∈ closedNeighborhood D a`. -/
theorem sub_mem_closedNeighborhood_of_mem_of_norm_le {D : Set E} {a : ℝ} {x z : E}
    (hx : x ∈ D) (hz : ‖z‖ ≤ a) :
    x - z ∈ closedNeighborhood D a :=
  mem_closedNeighborhood_of_dist_le hx (by simpa [dist_eq_norm] using hz)

/-- Backward light-cone propagation under spatial increments bounded by `a * (t - s)`: if
`x ∈ pastLightCone D a T t` and `‖z‖ ≤ a * (t - s)`, then `x - z ∈ pastLightCone D a T s`. -/
theorem sub_mem_pastLightCone_of_norm_le_mul {D : Set E} {a T t s : ℝ} {x z : E}
    (hx : x ∈ pastLightCone D a T t) (hz : ‖z‖ ≤ a * (t - s)) :
    x - z ∈ pastLightCone D a T s := by
  have hsub := sub_mem_closedNeighborhood_of_norm_le hx hz
  rw [mem_closedNeighborhood_iff] at hsub
  rw [mem_pastLightCone_iff]
  linarith

/-- Forward-shift light-cone propagation under spatial increments bounded by `a * (t - s)`. -/
theorem add_mem_pastLightCone_of_norm_le_mul {D : Set E} {a T t s : ℝ} {x z : E}
    (hx : x ∈ pastLightCone D a T t) (hz : ‖z‖ ≤ a * (t - s)) :
    x + z ∈ pastLightCone D a T s := by
  simpa using sub_mem_pastLightCone_of_norm_le_mul hx (z := -z) (by simpa using hz)

/-- Backward light-cone propagation for speed `a ≥ 1`: if `x ∈ pastLightCone D a T t` and
`‖z‖ ≤ t - s`, then `x - z ∈ pastLightCone D a T s`. -/
theorem sub_mem_pastLightCone_of_norm_le {D : Set E} {a T t s : ℝ} (ha : 1 ≤ a) {x z : E}
    (hx : x ∈ pastLightCone D a T t) (hz : ‖z‖ ≤ t - s) :
    x - z ∈ pastLightCone D a T s := by
  have hts : 0 ≤ t - s := (norm_nonneg z).trans hz
  exact sub_mem_pastLightCone_of_norm_le_mul hx (hz.trans (le_mul_of_one_le_left hts ha))

/-- Forward-shift light-cone propagation for speed `a ≥ 1`. -/
theorem add_mem_pastLightCone_of_norm_le {D : Set E} {a T t s : ℝ} (ha : 1 ≤ a) {x z : E}
    (hx : x ∈ pastLightCone D a T t) (hz : ‖z‖ ≤ t - s) :
    x + z ∈ pastLightCone D a T s := by
  simpa using sub_mem_pastLightCone_of_norm_le ha hx (z := -z) (by simpa using hz)

end NormedGroup

end Metric

/-! ### The 3D wave fundamental solution measure and spherical convolutions -/

namespace MeasureTheory

/-- Fundamental solution measure `G(r)` of the three-dimensional wave equation at radius `r`:
the normalized uniform measure on the sphere of radius `r` scaled by `ENNReal.ofReal r` (so its
total mass is `r` for `0 ≤ r`, and it is `0` for `r ≤ 0`). -/
@[expose] def waveFundSolMeasure (r : ℝ) : Measure (EuclideanSpace ℝ (Fin 3)) :=
  ENNReal.ofReal r • ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
    fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      r • (u : EuclideanSpace ℝ (Fin 3)))

/-- Definitional formula for `PaperLib.MeasureTheory.waveFundSolMeasure`. -/
theorem waveFundSolMeasure_def (r : ℝ) :
    waveFundSolMeasure r = ENNReal.ofReal r •
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
        fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          r • (u : EuclideanSpace ℝ (Fin 3))) := rfl

private theorem measurable_scaleUnitSphere (r : ℝ) :
    Measurable fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      r • (u : EuclideanSpace ℝ (Fin 3)) :=
  ((continuous_const_smul r).comp continuous_subtypeVal).measurable

/-- For `r ≤ 0`, `waveFundSolMeasure r` is the zero measure. -/
theorem waveFundSolMeasure_of_nonpos {r : ℝ} (hr : r ≤ 0) : waveFundSolMeasure r = 0 := by
  rw [waveFundSolMeasure_def, ENNReal.ofReal_of_nonpos hr, zero_smul]

/-- At radius `0`, `waveFundSolMeasure 0` is the zero measure. -/
@[simp, grind =]
theorem waveFundSolMeasure_zero : waveFundSolMeasure 0 = 0 :=
  waveFundSolMeasure_of_nonpos le_rfl

/-- Total `ℝ≥0∞`-mass of `waveFundSolMeasure r` is `ENNReal.ofReal r`. -/
@[simp, grind =]
theorem waveFundSolMeasure_univ (r : ℝ) :
    waveFundSolMeasure r Set.univ = ENNReal.ofReal r := by
  rw [waveFundSolMeasure_def, smul_apply, smul_eq_mul, measure_univ, mul_one]

/-- Real total mass of `waveFundSolMeasure r` is `max r 0`. -/
@[simp, grind =]
theorem waveFundSolMeasure_real_univ (r : ℝ) :
    (waveFundSolMeasure r).real Set.univ = max r 0 := by
  rw [Measure.real, waveFundSolMeasure_univ, ENNReal.toReal_ofReal']

/-- Real total mass of `waveFundSolMeasure r` for `0 ≤ r` equals `r`. -/
theorem waveFundSolMeasure_real_univ_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    (waveFundSolMeasure r).real Set.univ = r := by
  rw [waveFundSolMeasure_real_univ, max_eq_left hr]

/-- `waveFundSolMeasure r` is a finite measure for every `r : ℝ`. -/
instance isFiniteMeasure_waveFundSolMeasure (r : ℝ) :
    IsFiniteMeasure (waveFundSolMeasure r) where
  measure_univ_lt_top := by
    rw [waveFundSolMeasure_univ]
    exact ENNReal.ofReal_lt_top

/-- For `0 ≤ r`, `waveFundSolMeasure r` assigns zero mass to the complement of
`Metric.sphere 0 r`. -/
theorem waveFundSolMeasure_compl_sphere_eq_zero {r : ℝ} (hr : 0 ≤ r) :
    waveFundSolMeasure r (_root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r)ᶜ = 0 := by
  rw [waveFundSolMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply (measurable_scaleUnitSphere r)
      _root_.Metric.isClosed_sphere.measurableSet.compl]
  have hempty :
      (fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
        r • (u : EuclideanSpace ℝ (Fin 3))) ⁻¹'
          (_root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r)ᶜ = ∅ := by
    ext u
    simp [norm_smul, Real.norm_of_nonneg hr, norm_eq_of_mem_sphere]
  rw [hempty, measure_empty, mul_zero]

/-- `waveFundSolMeasure r` assigns zero mass to the complement of `Metric.closedBall 0 r` for
every `r : ℝ`. -/
theorem waveFundSolMeasure_compl_closedBall_eq_zero (r : ℝ) :
    waveFundSolMeasure r (_root_.Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) r)ᶜ = 0 := by
  rcases le_total r 0 with hr | hr
  · simp [waveFundSolMeasure_of_nonpos hr]
  · exact measure_mono_null (Set.compl_subset_compl.mpr _root_.Metric.sphere_subset_closedBall)
      (waveFundSolMeasure_compl_sphere_eq_zero hr)

/-- Almost every point with respect to `waveFundSolMeasure r` (`0 ≤ r`) lies on
`Metric.sphere 0 r`. -/
theorem ae_mem_sphere_waveFundSolMeasure {r : ℝ} (hr : 0 ≤ r) :
    ∀ᵐ z ∂(waveFundSolMeasure r), z ∈ _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) r :=
  ae_iff.mpr (waveFundSolMeasure_compl_sphere_eq_zero hr)

/-- Almost every point with respect to `waveFundSolMeasure r` has norm at most `r`. -/
theorem ae_norm_le_waveFundSolMeasure (r : ℝ) :
    ∀ᵐ z ∂(waveFundSolMeasure r), ‖z‖ ≤ r := by
  simpa [_root_.Metric.mem_closedBall, dist_zero_right] using
    ae_iff.mpr (waveFundSolMeasure_compl_closedBall_eq_zero r)

/-- Integration of a continuous (or more generally `AEStronglyMeasurable`) function against
`waveFundSolMeasure r` reduces to `r • ∫ u, f (r • u) ∂uniformSphereMeasure` for `0 ≤ r`. -/
theorem integral_waveFundSolMeasure {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℝ} (hr : 0 ≤ r) {f : EuclideanSpace ℝ (Fin 3) → F}
    (hf : AEStronglyMeasurable f (waveFundSolMeasure r)) :
    ∫ z, f z ∂(waveFundSolMeasure r) =
      r • ∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        f (r • (u : EuclideanSpace ℝ (Fin 3)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  rcases hr.eq_or_lt with rfl | hrpos
  · simp
  · have hfmap : AEStronglyMeasurable f
        ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))).map
          fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
            r • (u : EuclideanSpace ℝ (Fin 3))) := by
      rw [waveFundSolMeasure_def] at hf
      exact hf.mono_ac (Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr hrpos).ne')
    rw [waveFundSolMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal hr,
      integral_map (measurable_scaleUnitSphere r).aemeasurable hfmap]

/-- Convolution of the wave fundamental solution measure `waveFundSolMeasure r` with a scalar
function `φ : EuclideanSpace ℝ (Fin 3) → ℝ` at `x`. -/
@[expose] def waveKernelConv (r : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ z, φ (x - z) ∂(waveFundSolMeasure r)

/-- Definitional formula for `PaperLib.MeasureTheory.waveKernelConv`. -/
theorem waveKernelConv_def (r : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveKernelConv r φ x = ∫ z, φ (x - z) ∂(waveFundSolMeasure r) := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.waveKernelConv`. -/
@[grind =]
theorem waveKernelConv_apply (r : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveKernelConv r φ x = ∫ z, φ (x - z) ∂(waveFundSolMeasure r) := rfl

/-- For `r ≤ 0`, `waveKernelConv r φ x = 0`. -/
theorem waveKernelConv_of_nonpos {r : ℝ} (hr : r ≤ 0) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : waveKernelConv r φ x = 0 := by
  simp [waveKernelConv_apply, waveFundSolMeasure_of_nonpos hr]

/-- Signed spherical convolution operator `S_r(φ)(x) = r * ∫_{S²} φ(x - r u) dσ(u)`, smooth in `r`
across `r = 0`. -/
@[expose] def waveSphereConv (r : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  r * ∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
    φ (x - r • (u : EuclideanSpace ℝ (Fin 3)))
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

/-- Definitional formula for `PaperLib.MeasureTheory.waveSphereConv`. -/
theorem waveSphereConv_def (r : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveSphereConv r φ x = r * ∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ (x - r • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := rfl

/-- Evaluation lemma for `PaperLib.MeasureTheory.waveSphereConv`. -/
@[grind =]
theorem waveSphereConv_apply (r : ℝ) (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveSphereConv r φ x = r * ∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      φ (x - r • (u : EuclideanSpace ℝ (Fin 3)))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := rfl

/-- At `r = 0`, `waveSphereConv 0 φ x = 0`. -/
theorem waveSphereConv_zero (φ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : waveSphereConv 0 φ x = 0 := by
  simp [waveSphereConv_apply]

/-- For `0 ≤ r` and continuous `φ`, `waveKernelConv r φ x` coincides with `waveSphereConv r φ x`. -/
theorem waveKernelConv_eq_waveSphereConv {r : ℝ} (hr : 0 ≤ r)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : Continuous φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveKernelConv r φ x = waveSphereConv r φ x := by
  rw [waveKernelConv_def, waveSphereConv_def]
  exact integral_waveFundSolMeasure hr
    (hφ.comp (continuous_const.sub continuous_id)).aestronglyMeasurable

/-- General measurable form of `waveKernelConv_eq_waveSphereConv` when `z ↦ φ (x - z)` is
`AEStronglyMeasurable` with respect to `waveFundSolMeasure r`. -/
theorem waveKernelConv_eq_waveSphereConv_of_aestronglyMeasurable {r : ℝ} (hr : 0 ≤ r)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hφ : AEStronglyMeasurable (fun z ↦ φ (x - z)) (waveFundSolMeasure r)) :
    waveKernelConv r φ x = waveSphereConv r φ x := by
  rw [waveKernelConv_def, waveSphereConv_def]
  exact integral_waveFundSolMeasure hr hφ

/-- Rescaling identity writing `waveKernelConv r φ x` for `0 ≤ r` as `r` times an integral
against the unit-radius measure `waveFundSolMeasure 1`. -/
theorem waveKernelConv_eq_mul_integral_unit {r : ℝ} (hr : 0 ≤ r)
    {φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hφ : Continuous φ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    waveKernelConv r φ x = r * ∫ z, φ (x - r • z) ∂(waveFundSolMeasure 1) := by
  have hun : ∫ z, φ (x - r • z) ∂(waveFundSolMeasure 1) =
      ∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        φ (x - r • (u : EuclideanSpace ℝ (Fin 3)))
          ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
    have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦ φ (x - r • z) :=
      hφ.comp (continuous_const.sub (continuous_const_smul r))
    simpa only [one_smul] using integral_waveFundSolMeasure (r := 1) zero_le_one
      hcont.aestronglyMeasurable
  rw [waveKernelConv_eq_waveSphereConv hr hφ, waveSphereConv_def, hun]

/-- Time-integrated scaling identity for `waveKernelConv`: for `0 ≤ t` and continuous space-time
integrands `s ↦ f s`,
`∫ s in 0..t, waveKernelConv (t - s) (f s) x =`
`∫ s in 0..t, (t - s) * ∫ z, f s (x - (t - s) • z) ∂(waveFundSolMeasure 1)`. -/
theorem integral_waveKernelConv_time_eq {t : ℝ} (ht : 0 ≤ t)
    {f : ℝ → EuclideanSpace ℝ (Fin 3) → ℝ} (hf : ∀ s ∈ Set.Icc 0 t, Continuous (f s))
    (x : EuclideanSpace ℝ (Fin 3)) :
    ∫ s in (0 : ℝ)..t, waveKernelConv (t - s) (f s) x =
      ∫ s in (0 : ℝ)..t, (t - s) * ∫ z, f s (x - (t - s) • z) ∂(waveFundSolMeasure 1) := by
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [Set.uIcc_of_le ht] at hs
  exact waveKernelConv_eq_mul_integral_unit (sub_nonneg.mpr hs.2) (hf s hs) x

/-- Uniform sphere-convolution bound on a closed ball: if `|φ y| ≤ M` on `closedBall x r`
(`0 ≤ r`), then `|waveSphereConv r φ x| ≤ r * M`. -/
theorem abs_waveSphereConv_le {r : ℝ} (hr : 0 ≤ r) {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} {M : ℝ}
    (hφ : ∀ y ∈ _root_.Metric.closedBall x r, |φ y| ≤ M) :
    |waveSphereConv r φ x| ≤ r * M := by
  rw [waveSphereConv_def, abs_mul, abs_of_nonneg hr]
  refine mul_le_mul_of_nonneg_left ?_ hr
  have hbound : ∀ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ‖φ (x - r • (u : EuclideanSpace ℝ (Fin 3)))‖ ≤ M := fun u ↦ by
    rw [Real.norm_eq_abs]
    refine hφ _ ?_
    rw [_root_.Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hr, norm_eq_of_mem_sphere u, mul_one]
  refine (norm_integral_le_of_norm_le_const (Filter.Eventually.of_forall hbound)).trans ?_
  simp

/-- Locality of `waveKernelConv`: if `φ₁` and `φ₂` agree on `closedNeighborhood D r` and
`x ∈ D` with `0 ≤ r`, or more simply if they agree on `Metric.closedBall x r`, then
`waveKernelConv r φ₁ x = waveKernelConv r φ₂ x`. -/
theorem waveKernelConv_eq_of_eqOn_closedBall {r : ℝ}
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (h : Set.EqOn φ₁ φ₂ (_root_.Metric.closedBall x r)) :
    waveKernelConv r φ₁ x = waveKernelConv r φ₂ x := by
  rw [waveKernelConv_def, waveKernelConv_def]
  refine integral_congr_ae ?_
  filter_upwards [ae_norm_le_waveFundSolMeasure r] with z hz
  refine h ?_
  rw [_root_.Metric.mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg]
  exact hz

/-- Locality of `waveKernelConv` inside a past light cone: if `x ∈ pastLightCone D 1 T t`,
`0 ≤ t - s`, and `f = g` on `pastLightCone D 1 T s`, then
`waveKernelConv (t - s) f x = waveKernelConv (t - s) g x`. -/
theorem waveKernelConv_eq_of_eqOn_pastLightCone {D : Set (EuclideanSpace ℝ (Fin 3))}
    {T t s : ℝ} {f g : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ PaperLib.Metric.pastLightCone D 1 T t)
    (hfg : Set.EqOn f g (PaperLib.Metric.pastLightCone D 1 T s)) :
    waveKernelConv (t - s) f x = waveKernelConv (t - s) g x := by
  refine waveKernelConv_eq_of_eqOn_closedBall fun y hy ↦ hfg ?_
  rw [_root_.Metric.mem_closedBall, dist_eq_norm] at hy
  have hy_eq : y = x - (x - y) := by simp
  rw [hy_eq]
  exact PaperLib.Metric.sub_mem_pastLightCone_of_norm_le le_rfl hx
    (by simpa [norm_sub_rev] using hy)

/-! ### Explicit 3D Fourier transform of `waveFundSolMeasure` -/

/-- The 3D wave kernel symbol `ξ ↦ sin (t * ‖ξ‖) / ‖ξ‖` (extended continuously by `t` at `ξ = 0`),
which equals the spatial Fourier transform of `waveFundSolMeasure t` for `0 ≤ t`. -/
@[expose] def waveFundSolFourier (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  if ξ = 0 then t else Real.sin (t * ‖ξ‖) / ‖ξ‖

/-- Definitional formula for `PaperLib.MeasureTheory.waveFundSolFourier`. -/
theorem waveFundSolFourier_def (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFundSolFourier t ξ = if ξ = 0 then t else Real.sin (t * ‖ξ‖) / ‖ξ‖ := rfl

/-- At `t = 0`, `waveFundSolFourier 0 ξ = 0`. -/
@[simp, grind =]
theorem waveFundSolFourier_zero_time (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFundSolFourier 0 ξ = 0 := by
  simp [waveFundSolFourier_def]

/-- At `ξ = 0`, `waveFundSolFourier t 0 = t`. -/
@[simp, grind =]
theorem waveFundSolFourier_zero_freq (t : ℝ) :
    waveFundSolFourier t 0 = t := by
  simp [waveFundSolFourier_def]

/-- Formula for `waveFundSolFourier t ξ` at nonzero frequency `ξ ≠ 0`. -/
theorem waveFundSolFourier_of_ne_zero (t : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    waveFundSolFourier t ξ = Real.sin (t * ‖ξ‖) / ‖ξ‖ := by
  simp [waveFundSolFourier_def, hξ]

/-- `waveFundSolFourier t ξ` agrees everywhere with `t * Real.sinc (t * ‖ξ‖)`. -/
theorem waveFundSolFourier_eq_mul_sinc (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    waveFundSolFourier t ξ = t * Real.sinc (t * ‖ξ‖) := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [waveFundSolFourier_of_ne_zero t hξ]
    by_cases ht : t = 0
    · simp [ht]
    · have hmul : t * ‖ξ‖ ≠ 0 := mul_ne_zero ht (norm_ne_zero_iff.mpr hξ)
      rw [Real.sinc_of_ne_zero hmul]
      field_simp

/-- Complex interval integral evaluating the directional average of `exp (-I * r * (-1 + 2 x))`
over `[0, 1]` to `sin r / r` for `r ≠ 0`. -/
private lemma intervalIntegral_cexp_affine_eq_sin_div {r : ℝ} (hr : r ≠ 0) :
    (∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * ↑r * (-1 + 2 * ↑x))) =
      ((Real.sin r / r : ℝ) : ℂ) := by
  set c : ℂ := -2 * Complex.I * ↑r
  have hc : c ≠ 0 := by
    simp [c, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hr]
  have hfn : (fun x : ℝ ↦ Complex.exp (-Complex.I * ↑r * (-1 + 2 * ↑x))) =
      fun x : ℝ ↦ Complex.exp (Complex.I * ↑r) * Complex.exp (c * ↑x) := by
    funext x
    rw [← Complex.exp_add]
    congr 1
    simp only [c]
    ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, Complex.ofReal_zero]
  have hmul : Complex.exp (Complex.I * ↑r) * ((Complex.exp (c * 1) - Complex.exp (c * 0)) / c) =
      (Complex.exp (-Complex.I * ↑r) - Complex.exp (Complex.I * ↑r)) / c := by
    have he1 : Complex.exp (Complex.I * ↑r) * Complex.exp (c * 1) =
        Complex.exp (-Complex.I * ↑r) := by
      rw [← Complex.exp_add]
      congr 1
      simp only [c]
      ring
    have he0 : Complex.exp (Complex.I * ↑r) * Complex.exp (c * 0) =
        Complex.exp (Complex.I * ↑r) := by
      simp
    rw [mul_div_assoc', mul_sub, he1, he0]
  have hneg : Complex.exp (-Complex.I * ↑r) = ↑(Real.cos r) - ↑(Real.sin r) * Complex.I := by
    rw [show (-Complex.I * ↑r : ℂ) = ↑(-r) * Complex.I by push_cast; ring, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast
    ring
  have hpos : Complex.exp (Complex.I * ↑r) = ↑(Real.cos r) + ↑(Real.sin r) * Complex.I := by
    rw [mul_comm Complex.I ↑r, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hmul, hneg, hpos]
  have hnum : (↑(Real.cos r) - ↑(Real.sin r) * Complex.I) -
      (↑(Real.cos r) + ↑(Real.sin r) * Complex.I) = -2 * Complex.I * ↑(Real.sin r) := by ring
  rw [hnum]
  simp only [c]
  push_cast
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  field_simp

/-- **3D Fourier transform of the wave fundamental solution measure.** For every `t ≥ 0` and
every `ξ : EuclideanSpace ℝ (Fin 3)`,
`∫ z, Complex.exp (-Complex.I * ↑⟪ξ, z⟫_ℝ) ∂(waveFundSolMeasure t) = waveFundSolFourier t ξ`. -/
theorem integral_cexp_waveFundSolMeasure {t : ℝ} (ht : 0 ≤ t)
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    ∫ z, Complex.exp (-Complex.I * ↑⟪ξ, z⟫_ℝ) ∂(waveFundSolMeasure t) =
      (waveFundSolFourier t ξ : ℂ) := by
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * ↑⟪ξ, z⟫_ℝ) := by fun_prop
  rw [integral_waveFundSolMeasure ht hcont.aestronglyMeasurable, Complex.real_smul]
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hξ : ξ = 0
  · subst hξ
    simp [integral_const]
  · set σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))
    have hinner :
        (∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Complex.exp (-Complex.I * ↑⟪ξ, t • (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∂σ) =
        ∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Complex.exp (-Complex.I * ↑t * ↑⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∂σ := by
      refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
      simp only [inner_smul_right]
      push_cast
      ring_nf
    have hd : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
      rw [finrank_euclideanSpace_fin]
      norm_num
    have hmap_law : σ.map (fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) =
        (TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map (fun x ↦ ‖ξ‖ * (-1 + 2 * x)) := by
      have hcoord := TauCeti.Probability.map_inner_uniformSphereMeasure hd ξ
      have hdim : ((Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) : ℝ) - 1) / 2 = 1 := by
        rw [finrank_euclideanSpace_fin]
        norm_num
      rw [hdim, TauCeti.Probability.betaMeasure_one_one] at hcoord
      exact hcoord
    set g : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * ↑t * ↑y)
    have hg_cont : Continuous g := by fun_prop
    have hmeas1 : AEMeasurable
        (fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
          ⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) σ :=
      (continuous_const.inner continuous_subtypeVal).measurable.aemeasurable
    have hmeas2 : AEMeasurable (fun x : ℝ ↦ ‖ξ‖ * (-1 + 2 * x))
        (TauCeti.Probability.uniformMeasure (0 : ℝ) 1) := by fun_prop
    have hsph :
        (∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          Complex.exp (-Complex.I * ↑t * ↑⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) ∂σ) =
        ∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * ↑(t * ‖ξ‖) * (-1 + 2 * ↑x)) := by
      calc
        (∫ u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
            g ⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ ∂σ) =
            ∫ y, g y ∂(σ.map fun u : _root_.Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
              ⟪ξ, (u : EuclideanSpace ℝ (Fin 3))⟫_ℝ) :=
          (integral_map hmeas1 hg_cont.aestronglyMeasurable).symm
        _ = ∫ y, g y ∂((TauCeti.Probability.uniformMeasure (0 : ℝ) 1).map
              fun x ↦ ‖ξ‖ * (-1 + 2 * x)) := by rw [hmap_law]
        _ = ∫ x, g (‖ξ‖ * (-1 + 2 * x)) ∂(TauCeti.Probability.uniformMeasure (0 : ℝ) 1) :=
          integral_map hmeas2 hg_cont.aestronglyMeasurable
        _ = ∫ x in (0 : ℝ)..1, Complex.exp (-Complex.I * ↑(t * ‖ξ‖) * (-1 + 2 * ↑x)) := by
          rw [TauCeti.Probability.integral_uniformMeasure zero_le_one]
          simp only [sub_zero, inv_one, one_smul]
          refine intervalIntegral.integral_congr fun x _ ↦ ?_
          simp only [g]
          push_cast
          ring_nf
    rw [hinner, hsph,
      intervalIntegral_cexp_affine_eq_sin_div (mul_ne_zero htpos.ne' (norm_ne_zero_iff.mpr hξ)),
      waveFundSolFourier_of_ne_zero t hξ]
    norm_cast
    field_simp [ht0]

/-- Pointwise bound `|waveFundSolFourier t ξ| ≤ |t|`. -/
theorem abs_waveFundSolFourier_le (t : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    |waveFundSolFourier t ξ| ≤ |t| := by
  by_cases hξ : ξ = 0
  · simp [hξ]
  · rw [waveFundSolFourier_of_ne_zero t hξ, abs_div, abs_of_pos (norm_pos_iff.mpr hξ)]
    refine (div_le_div_of_nonneg_right (Real.abs_sin_le_abs) (norm_nonneg ξ)).trans ?_
    rw [abs_mul, abs_of_nonneg (norm_nonneg ξ), mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hξ)]

/-- Frequency decay bound `|waveFundSolFourier t ξ| ≤ ‖ξ‖⁻¹` for `ξ ≠ 0`. -/
theorem abs_waveFundSolFourier_le_inv_norm (t : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    |waveFundSolFourier t ξ| ≤ ‖ξ‖⁻¹ := by
  rw [waveFundSolFourier_of_ne_zero t hξ, abs_div, abs_of_pos (norm_pos_iff.mpr hξ), div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg ξ)) (Real.abs_sin_le_one _)

/-- Combined squared Fourier bound `waveFundSolFourier t ξ ^ 2 ≤ min (t ^ 2) (‖ξ‖ ^ (-2 : ℝ))` for
nonzero frequencies `ξ ≠ 0`. -/
theorem waveFundSolFourier_sq_le (t : ℝ) {ξ : EuclideanSpace ℝ (Fin 3)} (hξ : ξ ≠ 0) :
    waveFundSolFourier t ξ ^ 2 ≤ min (t ^ 2) (‖ξ‖ ^ (-2 : ℝ)) := by
  refine le_min ?_ ?_
  · calc
      waveFundSolFourier t ξ ^ 2 = |waveFundSolFourier t ξ| ^ 2 := (sq_abs _).symm
      _ ≤ |t| ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (abs_waveFundSolFourier_le t ξ) 2
      _ = t ^ 2 := sq_abs t
  · calc
      waveFundSolFourier t ξ ^ 2 = |waveFundSolFourier t ξ| ^ 2 := (sq_abs _).symm
      _ ≤ (‖ξ‖⁻¹) ^ 2 := pow_le_pow_left₀ (abs_nonneg _)
        (abs_waveFundSolFourier_le_inv_norm t hξ) 2
      _ = ‖ξ‖ ^ (-2 : ℝ) := by
        rw [Real.rpow_neg (norm_nonneg ξ), inv_pow]
        norm_cast

end MeasureTheory

end PaperLib
