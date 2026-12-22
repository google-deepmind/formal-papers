module

public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import TauCeti.Probability.Distributions.Beta.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Coordinate

/-!
# Centered Regular Grids and Half-Space Discrepancy on the Hypercube

This module develops the geometric and measure-theoretic foundations of half-space discrepancy for
centered regular grids inside the $d$-dimensional cube $[-1, 1]^d \subseteq \mathbb{R}^d$
(`EuclideanSpace ℝ (Fin d)`), together with directional $L^1$ integration over the unit sphere
$\mathbb{S}^{d-1}$ equipped with `TauCeti.Probability.uniformSphereMeasure`:

1. **Centered hypercube (`centeredCube`)**: $[-1, 1]^d$ in `EuclideanSpace ℝ (Fin d)`, its
   compactness, closedness, measurability, Euclidean diameter bound $\|x\| \le \sqrt{d}$, central
   symmetry, and Lebesgue measure $2^d$.
2. **Centered regular subcube grid (`centeredGridPt`, `centeredGrid`)**: the $(2M + 1)^d$ centers
   $h j$ ($h = 2 / (2M + 1)$, $j \in \{-M, \dots, M\}^d$) of the congruent subcubes tiling
   $[-1, 1]^d$, injectivity of the index map, cardinality $(2M + 1)^d$, containment in
   `centeredCube d`, central symmetry, and reindexed summation.
3. **Half-space slices (`halfSpaceCube`) and signed half-space discrepancy
   (`halfSpaceDiscrepancy`)**: $P_{\theta, t} = \{x \in [-1, 1]^d \mid \langle \theta, x \rangle
   \le t\}$, complementary volume identity $\mathrm{vol}(P_{\theta, -t}) +
   \mathrm{vol}(P_{\theta, t}) = 2^d$, uniform bound $|D_{d, M}(\theta, t)| \le (2M + 1)^d$,
   vanishing for $t < -\sqrt{d}$ and $t \ge \sqrt{d}$, joint measurability on
   $\mathbb{S}^{d-1} \times \mathbb{R}$, and $L^1$ integrability on $\mathbb{S}^{d-1}$.
4. **Threshold negation symmetry (`integral_abs_halfSpaceDiscrepancy_neg`)**: for $d \ge 2$ and
   $t > 0$, atomlessness of directional linear observables on $\mathbb{S}^{d-1}$ implies that
   $D_{d, M}(\theta, -t) = -D_{d, M}(\theta, t)$ for $\sigma_d$-almost every $\theta$, whence the
   spherical $L^1$ discrepancy is even in $t$.
5. **Unconditional one-dimensional bound and sharpness witnesses** (under standard Lean axioms):
   in dimension $d = 1$, $|D_{1, M}(\theta, t)| \le 1 / 2$ everywhere and the spherical $L^1$
   norm is bounded by $\frac{1}{2} \log(2M + 1)$ for $M \ge 1$; at $M = 0$ and $t = 0$, the
   spherical $L^1$ norm equals $1 / 2$ for all $d \ge 1$ (showing necessity of $M \ge 1$ in
   polylogarithmic bounds); and along coordinate axes at $t = 0$,
   $|D_{d, M}(e_0, 0)| = (2M + 1)^{d-1} / 2$ (showing necessity of spherical averaging).

## Main declarations

- `NumberTheory.Discrepancy.centeredCube`, `NumberTheory.Discrepancy.volume_centeredCube`,
  `NumberTheory.Discrepancy.volume_real_centeredCube`
- `NumberTheory.Discrepancy.centeredGridPt`, `NumberTheory.Discrepancy.centeredGrid`,
  `NumberTheory.Discrepancy.card_centeredGrid`
- `NumberTheory.Discrepancy.halfSpaceCube`, `NumberTheory.Discrepancy.halfSpaceDiscrepancy`,
  `NumberTheory.Discrepancy.measurable_uncurry_halfSpaceDiscrepancy`,
  `NumberTheory.Discrepancy.integrable_abs_halfSpaceDiscrepancy`
- `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_neg`
- `NumberTheory.Discrepancy.abs_halfSpaceDiscrepancy_one_le_half`,
  `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_one_le`
- `NumberTheory.Discrepancy.integral_abs_halfSpaceDiscrepancy_zero_zero`,
  `NumberTheory.Discrepancy.exists_theta_abs_halfSpaceDiscrepancy_ge`

## References

* Jonathan Niles-Weed, Jacob Shkrob, *Nearly sharp comparison results for sliced and max-sliced
  Wasserstein distances*, arXiv:2608.13374 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Metric Set
open scoped BigOperators ENNReal InnerProductSpace

namespace NumberTheory.Discrepancy

/-! ### 1. The Centered Hypercube $[-1, 1]^d$ -/

/-- The centered hypercube $[-1, 1]^d$ in `EuclideanSpace ℝ (Fin d)`. -/
def centeredCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional equation for `centeredCube`. -/
theorem centeredCube_def (d : ℕ) :
    centeredCube d = {x | ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1} := by rw [centeredCube]

@[simp, grind =]
theorem mem_centeredCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ centeredCube d ↔ ∀ i, x i ∈ Set.Icc (-1 : ℝ) 1 := by rw [centeredCube]; rfl

/-- The origin belongs to `centeredCube d`. -/
theorem zero_mem_centeredCube (d : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ centeredCube d :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- `centeredCube d` is nonempty in every dimension `d`. -/
theorem centeredCube_nonempty (d : ℕ) : (centeredCube d).Nonempty :=
  ⟨0, zero_mem_centeredCube d⟩

/-- `centeredCube d` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_centeredCube (d : ℕ) : IsClosed (centeredCube d) := by
  have heq : centeredCube d =
      ⋂ i : Fin d, (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; simp [centeredCube]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i)

/-- `centeredCube d` is Borel measurable. -/
@[measurability]
theorem measurableSet_centeredCube (d : ℕ) : MeasurableSet (centeredCube d) :=
  (isClosed_centeredCube d).measurableSet

/-- Every point of `centeredCube d` has Euclidean norm at most $\sqrt{d}$. -/
theorem norm_le_sqrt_of_mem_centeredCube {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ centeredCube d) : ‖x‖ ≤ Real.sqrt d := by
  rw [EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc ∑ i : Fin d, ‖x i‖ ^ 2
      ≤ ∑ _ : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        obtain ⟨h1, h2⟩ := hx i
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith
    _ = d := by simp

/-- `centeredCube d` is compact in `EuclideanSpace ℝ (Fin d)`. -/
theorem isCompact_centeredCube (d : ℕ) : IsCompact (centeredCube d) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_centeredCube d)
    (isBounded_iff_forall_norm_le.mpr ⟨Real.sqrt d, fun _ hx ↦ norm_le_sqrt_of_mem_centeredCube hx⟩)

/-- Central symmetry of `centeredCube d` under negation. -/
theorem neg_mem_centeredCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    -x ∈ centeredCube d ↔ x ∈ centeredCube d := by
  simp only [mem_centeredCube_iff, PiLp.neg_apply, Set.mem_Icc]
  exact forall_congr' fun _ ↦ ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩

/-- The Lebesgue measure of `centeredCube d` is $2^d$. -/
@[simp, grind =]
theorem volume_centeredCube (d : ℕ) : volume (centeredCube d) = (2 : ℝ≥0∞) ^ d := by
  let e : EuclideanSpace ℝ (Fin d) ≃ᵐ (Fin d → ℝ) := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)
  have hpre : e.symm ⁻¹' centeredCube d = Set.pi Set.univ fun _ : Fin d ↦ Set.Icc (-1 : ℝ) 1 := by
    ext x
    simp only [Set.mem_preimage, mem_centeredCube_iff, Set.mem_univ_pi]
    rfl
  rw [← hmp.symm.measure_preimage (measurableSet_centeredCube d).nullMeasurableSet, hpre,
    volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Real-valued Lebesgue measure of `centeredCube d`. -/
theorem volume_real_centeredCube (d : ℕ) : (volume (centeredCube d)).toReal = (2 : ℝ) ^ d := by
  rw [volume_centeredCube, ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-! ### 2. Centered Regular Subcube Grid -/

/-- The grid point $h j \in \mathbb{R}^d$ with mesh $h = 2 / (2M + 1)$ associated to an integer
multi-index $j : \mathrm{Fin}\,d \to \mathbb{Z}$. -/
def centeredGridPt (d M : ℕ) (j : Fin d → ℤ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i ↦ (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ))

/-- Definitional equation for `centeredGridPt`. -/
theorem centeredGridPt_def (d M : ℕ) (j : Fin d → ℤ) :
    centeredGridPt d M j = WithLp.toLp 2 (fun i ↦ (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ)) := by
  rw [centeredGridPt]

@[simp, grind =]
theorem centeredGridPt_apply (d M : ℕ) (j : Fin d → ℤ) (i : Fin d) :
    centeredGridPt d M j i = (2 / (2 * (M : ℝ) + 1)) * (j i : ℝ) := by
  rw [centeredGridPt]

@[simp, grind =]
theorem centeredGridPt_zero (d M : ℕ) : centeredGridPt d M 0 = 0 := by
  ext i; simp [centeredGridPt]

@[simp, grind =]
theorem centeredGridPt_neg (d M : ℕ) (j : Fin d → ℤ) :
    centeredGridPt d M (-j) = -centeredGridPt d M j := by
  ext i; simp [centeredGridPt]

/-- Injectivity of the grid parametrization `centeredGridPt d M`. -/
theorem centeredGridPt_injective (d M : ℕ) : Function.Injective (centeredGridPt d M) := by
  intro j₁ j₂ h
  have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hh : (2 / (2 * (M : ℝ) + 1)) ≠ 0 := div_ne_zero two_ne_zero hden.ne'
  funext i
  have hi : centeredGridPt d M j₁ i = centeredGridPt d M j₂ i := congrArg (fun v ↦ v i) h
  simp only [centeredGridPt_apply] at hi
  exact Int.cast_injective (mul_left_cancel₀ hh hi)

/-- The finite centered regular grid $\Lambda_M = \{h j \mid j \in \{-M, \dots, M\}^d\}$ of
$(2M + 1)^d$ subcube centers in `centeredCube d`. -/
def centeredGrid (d M : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M).image (centeredGridPt d M)

/-- Definitional equation for `centeredGrid`. -/
theorem centeredGrid_def (d M : ℕ) :
    centeredGrid d M =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M).image (centeredGridPt d M) := by
  rw [centeredGrid]

/-- Membership characterization for `centeredGrid d M`. -/
theorem mem_centeredGrid_iff {d M : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    y ∈ centeredGrid d M ↔
      ∃ j : Fin d → ℤ, (∀ i, j i ∈ Finset.Icc (-(M : ℤ)) M) ∧ centeredGridPt d M j = y := by
  simp only [centeredGrid_def, Finset.mem_image, Fintype.mem_piFinset]

/-- The origin belongs to `centeredGrid d M` for every `d` and `M`. -/
@[simp]
theorem zero_mem_centeredGrid (d M : ℕ) : (0 : EuclideanSpace ℝ (Fin d)) ∈ centeredGrid d M := by
  rw [mem_centeredGrid_iff]
  exact ⟨0, fun _ ↦ Finset.mem_Icc.mpr ⟨by simp, by simp⟩, centeredGridPt_zero d M⟩

/-- `centeredGrid d M` is nonempty for all `d` and `M`. -/
theorem centeredGrid_nonempty (d M : ℕ) : (centeredGrid d M).Nonempty :=
  ⟨0, zero_mem_centeredGrid d M⟩

/-- Exact cardinality `(centeredGrid d M).card = (2 * M + 1) ^ d`. -/
@[simp, grind =]
theorem card_centeredGrid (d M : ℕ) : (centeredGrid d M).card = (2 * M + 1) ^ d := by
  rw [centeredGrid_def, Finset.card_image_of_injective _ (centeredGridPt_injective d M),
    Fintype.card_piFinset_const, Int.card_Icc]
  have hbase : ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 := by omega
  rw [hbase]

/-- Every point of `centeredGrid d M` lies inside `centeredCube d`. -/
theorem centeredGrid_subset_centeredCube (d M : ℕ) :
    (centeredGrid d M : Set (EuclideanSpace ℝ (Fin d))) ⊆ centeredCube d := by
  intro y hy
  rcases mem_centeredGrid_iff.mp hy with ⟨j, hj, rfl⟩
  intro i
  obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hj i)
  have h1R : -(M : ℝ) ≤ (j i : ℝ) := by exact_mod_cast h1
  have h2R : (j i : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
  have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  simp only [centeredGridPt_apply, Set.mem_Icc]
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hden]; linarith
  · rw [div_mul_eq_mul_div, div_le_iff₀ hden]; linarith

/-- Central symmetry of `centeredGrid d M` under negation. -/
@[simp, grind =]
theorem neg_mem_centeredGrid_iff {d M : ℕ} {y : EuclideanSpace ℝ (Fin d)} :
    -y ∈ centeredGrid d M ↔ y ∈ centeredGrid d M := by
  have haux : ∀ z : EuclideanSpace ℝ (Fin d), z ∈ centeredGrid d M → -z ∈ centeredGrid d M := by
    intro z hz
    rcases mem_centeredGrid_iff.mp hz with ⟨j, hj, rfl⟩
    rw [← centeredGridPt_neg, mem_centeredGrid_iff]
    refine ⟨-j, fun i ↦ ?_, rfl⟩
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hj i)
    exact Finset.mem_Icc.mpr ⟨by simp; omega, by simp; omega⟩
  exact ⟨fun h ↦ neg_neg y ▸ haux (-y) h, haux y⟩

/-- Reindexing finite sums over `centeredGrid d M` as sums over $\{-M, \dots, M\}^d$. -/
theorem sum_centeredGrid (d M : ℕ) {β : Type*} [AddCommMonoid β]
    (f : EuclideanSpace ℝ (Fin d) → β) :
    ∑ y ∈ centeredGrid d M, f y =
      ∑ j ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M),
        f (centeredGridPt d M j) :=
  Finset.sum_image fun _ _ _ _ h ↦ centeredGridPt_injective d M h

/-! ### 3. Half-Space Slices and Signed Half-Space Discrepancy -/

/-- Intersection $P_{\theta, t} = \{x \in [-1, 1]^d \mid \langle \theta, x \rangle \le t\}$ of
`centeredCube d` with a closed half-space in direction $\theta \in \mathbb{S}^{d-1}$. -/
def halfSpaceCube (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  centeredCube d ∩ {x | ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ ≤ t}

/-- Definitional equation for `halfSpaceCube`. -/
theorem halfSpaceCube_def (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    halfSpaceCube d θ t =
      centeredCube d ∩ {x | ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ ≤ t} := by
  rw [halfSpaceCube]

@[simp, grind =]
theorem mem_halfSpaceCube_iff {d : ℕ} {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ halfSpaceCube d θ t ↔
      x ∈ centeredCube d ∧ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ ≤ t := by
  rw [halfSpaceCube]; rfl

/-- Every half-space slice `halfSpaceCube d θ t` is contained in `centeredCube d`. -/
theorem halfSpaceCube_subset_centeredCube (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    halfSpaceCube d θ t ⊆ centeredCube d := by
  rw [halfSpaceCube]; exact Set.inter_subset_left

/-- `halfSpaceCube d θ t` is closed in `EuclideanSpace ℝ (Fin d)`. -/
theorem isClosed_halfSpaceCube (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) : IsClosed (halfSpaceCube d θ t) := by
  rw [halfSpaceCube]
  exact (isClosed_centeredCube d).inter
    (isClosed_le (continuous_const.inner continuous_id) continuous_const)

/-- `halfSpaceCube d θ t` is Borel measurable. -/
@[measurability]
theorem measurableSet_halfSpaceCube (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) : MeasurableSet (halfSpaceCube d θ t) :=
  (isClosed_halfSpaceCube d θ t).measurableSet

/-- Volume upper bound `volume (halfSpaceCube d θ t) ≤ 2^d`. -/
theorem volume_halfSpaceCube_le (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) : volume (halfSpaceCube d θ t) ≤ (2 : ℝ≥0∞) ^ d :=
  (measure_mono (halfSpaceCube_subset_centeredCube d θ t)).trans_eq (volume_centeredCube d)

/-- `halfSpaceCube d θ t` has finite Lebesgue measure. -/
theorem volume_halfSpaceCube_ne_top (d : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) : volume (halfSpaceCube d θ t) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top (by norm_num))
    (volume_halfSpaceCube_le d θ t)

/-- For $t < -\sqrt{d}$, the half-space slice `halfSpaceCube d θ t` is empty. -/
theorem halfSpaceCube_eq_empty_of_lt {d : ℕ} (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    {t : ℝ} (ht : t < -Real.sqrt d) : halfSpaceCube d θ t = ∅ := by
  ext x
  simp only [mem_halfSpaceCube_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx hle
  have habs : |⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ| ≤ Real.sqrt d :=
    calc |⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ|
        ≤ ‖(θ : EuclideanSpace ℝ (Fin d))‖ * ‖x‖ := abs_real_inner_le_norm _ _
      _ = ‖x‖ := by rw [norm_eq_of_mem_sphere θ, one_mul]
      _ ≤ Real.sqrt d := norm_le_sqrt_of_mem_centeredCube hx
  linarith [(abs_le.mp habs).1]

/-- For $t \ge \sqrt{d}$, the half-space slice `halfSpaceCube d θ t` equals `centeredCube d`. -/
theorem halfSpaceCube_eq_centeredCube_of_le {d : ℕ}
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : Real.sqrt d ≤ t) :
    halfSpaceCube d θ t = centeredCube d := by
  ext x
  simp only [mem_halfSpaceCube_iff, and_iff_left_iff_imp]
  intro hx
  calc ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ
      ≤ ‖(θ : EuclideanSpace ℝ (Fin d))‖ * ‖x‖ := real_inner_le_norm _ _
    _ = ‖x‖ := by rw [norm_eq_of_mem_sphere θ, one_mul]
    _ ≤ Real.sqrt d := norm_le_sqrt_of_mem_centeredCube hx
    _ ≤ t := ht

/-- Antipodal direction symmetry of half-space volume:
`volume (halfSpaceCube d (-θ) t) = volume (halfSpaceCube d θ t)`. -/
theorem volume_halfSpaceCube_neg_left (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    volume (halfSpaceCube d (-θ) t) = volume (halfSpaceCube d θ t) := by
  have hpre : (Neg.neg : EuclideanSpace ℝ (Fin d) → _) ⁻¹' halfSpaceCube d θ t =
      halfSpaceCube d (-θ) t := by
    ext x
    simp only [Set.mem_preimage, mem_halfSpaceCube_iff, neg_mem_centeredCube_iff]
    exact and_congr_right fun _ ↦ by
      change ⟪(θ : EuclideanSpace ℝ (Fin d)), -x⟫_ℝ ≤ t ↔
        ⟪-(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ ≤ t
      rw [inner_neg_right, inner_neg_left]
  rw [← hpre, (Measure.measurePreserving_neg volume).measure_preimage
    (measurableSet_halfSpaceCube d θ t).nullMeasurableSet]

private lemma volume_hyperplane_eq_zero (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ = t} = 0 := by
  let v : EuclideanSpace ℝ (Fin d) := θ.val
  have hv_norm : ‖v‖ = 1 := norm_eq_of_mem_sphere θ
  let K : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := (Submodule.span ℝ {v})ᗮ
  have hK_ne_top : K ≠ ⊤ := by
    intro htop
    have hvK : v ∈ K := htop ▸ Submodule.mem_top
    have h0 : ⟪v, v⟫_ℝ = 0 := (Submodule.mem_orthogonal_singleton_iff_inner_left.mp hvK)
    rw [real_inner_self_eq_norm_sq, hv_norm] at h0
    norm_num at h0
  have hK_vol : volume (K : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
    Measure.addHaar_submodule volume K hK_ne_top
  let x₀ : EuclideanSpace ℝ (Fin d) := t • v
  have hset : {x : EuclideanSpace ℝ (Fin d) | ⟪v, x⟫_ℝ = t} =
      (fun x ↦ x + (-x₀)) ⁻¹' (K : Set (EuclideanSpace ℝ (Fin d))) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, SetLike.mem_coe, K,
      Submodule.mem_orthogonal_singleton_iff_inner_right, ← sub_eq_add_neg, inner_sub_right, x₀,
      real_inner_smul_right, real_inner_self_eq_norm_sq, hv_norm, one_pow, mul_one, sub_eq_zero]
  rw [hset, measure_preimage_add_right, hK_vol]

/-- Complementary volume identity under threshold negation:
`(volume (halfSpaceCube d θ (-t))).toReal + (volume (halfSpaceCube d θ t)).toReal = 2^d`. -/
theorem volume_real_halfSpaceCube_neg_add (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    (volume (halfSpaceCube d θ (-t))).toReal + (volume (halfSpaceCube d θ t)).toReal =
      (2 : ℝ) ^ d := by
  have hpre : (Neg.neg : EuclideanSpace ℝ (Fin d) → _) ⁻¹' halfSpaceCube d θ (-t) =
      centeredCube d ∩ {x | t ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ} := by
    ext x
    simp only [Set.mem_preimage, mem_halfSpaceCube_iff, neg_mem_centeredCube_iff, inner_neg_right,
      Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hm_neg : volume (halfSpaceCube d θ (-t)) =
      volume (centeredCube d ∩ {x | t ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ}) := by
    rw [← hpre, (Measure.measurePreserving_neg volume).measure_preimage
      (measurableSet_halfSpaceCube d θ (-t)).nullMeasurableSet]
  let S_gt : Set (EuclideanSpace ℝ (Fin d)) :=
    centeredCube d ∩ {x | t < ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ}
  let S_eq : Set (EuclideanSpace ℝ (Fin d)) :=
    centeredCube d ∩ {x | ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ = t}
  have hS_eq_null : volume S_eq = 0 :=
    measure_mono_null Set.inter_subset_right (volume_hyperplane_eq_zero d θ t)
  have hge_union : centeredCube d ∩ {x | t ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ} =
      S_eq ∪ S_gt := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_union, S_gt, S_eq]
    exact ⟨fun ⟨hx, hle⟩ ↦ (eq_or_lt_of_le hle).imp (fun h ↦ ⟨hx, h.symm⟩) (fun h ↦ ⟨hx, h⟩),
      fun h ↦ h.elim (fun ⟨hx, heq⟩ ↦ ⟨hx, heq.symm.le⟩) (fun ⟨hx, hlt⟩ ↦ ⟨hx, hlt.le⟩)⟩
  have hm_ge : volume (centeredCube d ∩ {x | t ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ}) =
      volume S_gt := by
    rw [hge_union]
    exact le_antisymm ((measure_union_le S_eq S_gt).trans (by simp [hS_eq_null]))
      (measure_mono Set.subset_union_right)
  have hS_gt_meas : MeasurableSet S_gt :=
    (measurableSet_centeredCube d).inter
      (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet
  have hdisj : Disjoint (halfSpaceCube d θ t) S_gt :=
    Set.disjoint_left.mpr fun x hx₁ hx₂ ↦
      not_lt_of_ge (mem_halfSpaceCube_iff.mp hx₁).2 (Set.mem_ofPred_eq.mp hx₂.2)
  have hunion : halfSpaceCube d θ t ∪ S_gt = centeredCube d := by
    ext x
    simp only [Set.mem_union, mem_halfSpaceCube_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, S_gt]
    exact ⟨fun h ↦ h.elim And.left And.left,
      fun hx ↦ (le_or_gt ⟪(θ : EuclideanSpace ℝ (Fin d)), x⟫_ℝ t).imp (⟨hx, ·⟩) (⟨hx, ·⟩)⟩
  have hsum : volume (halfSpaceCube d θ (-t)) + volume (halfSpaceCube d θ t) =
      (2 : ℝ≥0∞) ^ d := by
    rw [hm_neg, hm_ge, add_comm, ← measure_union hdisj hS_gt_meas, hunion, volume_centeredCube]
  have hreal := congrArg ENNReal.toReal hsum
  rwa [ENNReal.toReal_add (volume_halfSpaceCube_ne_top d θ (-t))
    (volume_halfSpaceCube_ne_top d θ t), ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hreal

/-- At $t = 0$, every half-space through the origin bisects `centeredCube d` into equal halves of
Lebesgue measure $2^d / 2$. -/
theorem volume_real_halfSpaceCube_zero (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    (volume (halfSpaceCube d θ 0)).toReal = (2 : ℝ) ^ d / 2 := by
  have h := volume_real_halfSpaceCube_neg_add d θ 0
  rw [neg_zero] at h
  linarith

/-- Signed half-space discrepancy of `centeredGrid d M` in direction $\theta \in \mathbb{S}^{d-1}$
at threshold $t \in \mathbb{R}$:
$$D_{d, M}(\theta, t) = \mathrm{card}(\Lambda_M \cap P_{\theta, t}) -
\Bigl(\frac{2M + 1}{2}\Bigr)^d \mathrm{vol}(P_{\theta, t}).$$ -/
def halfSpaceDiscrepancy (d M : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) : ℝ :=
  (((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) -
    ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal

/-- Definitional equation for `halfSpaceDiscrepancy`. -/
theorem halfSpaceDiscrepancy_def (d M : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) :
    halfSpaceDiscrepancy d M θ t =
      (((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) -
        ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal := by
  rw [halfSpaceDiscrepancy]

/-- Uniform pointwise bound $|D_{d, M}(\theta, t)| \le (2M + 1)^d$. -/
theorem abs_halfSpaceDiscrepancy_le (d M : ℕ) (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1)
    (t : ℝ) : |halfSpaceDiscrepancy d M θ t| ≤ ((2 * M + 1 : ℕ) ^ d : ℝ) := by
  rw [halfSpaceDiscrepancy_def]
  set N : ℝ := ((2 * M + 1 : ℕ) ^ d : ℝ)
  have hN_eq : N = (2 * (M : ℝ) + 1) ^ d := by dsimp [N]; push_cast; ring
  have hc0 : (0 : ℝ) ≤
      (((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) :=
    Nat.cast_nonneg _
  have hc1 : (((centeredGrid d M).filter fun y ↦
      ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) ≤ N := by
    have hnat : ((centeredGrid d M).filter fun y ↦
        ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card ≤ (2 * M + 1) ^ d :=
      (Finset.card_filter_le _ _).trans_eq (card_centeredGrid d M)
    exact ((Nat.cast_le (α := ℝ)).mpr hnat).trans_eq (by dsimp [N]; push_cast; rfl)
  have hv0 : 0 ≤ ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal := by
    positivity
  have hv1 : ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal ≤ N := by
    have hvol : (volume (halfSpaceCube d θ t)).toReal ≤ (2 : ℝ) ^ d := by
      have hle := ENNReal.toReal_mono (ENNReal.pow_ne_top (by norm_num : (2 : ℝ≥0∞) ≠ ∞))
        (volume_halfSpaceCube_le d θ t)
      rwa [ENNReal.toReal_pow, ENNReal.toReal_ofNat] at hle
    calc ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal
        ≤ ((2 * (M : ℝ) + 1) / 2) ^ d * (2 : ℝ) ^ d :=
          mul_le_mul_of_nonneg_left hvol (by positivity)
      _ = (2 * (M : ℝ) + 1) ^ d := by rw [div_pow, div_mul_cancel₀ _ (by positivity)]
      _ = N := hN_eq.symm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For $t < -\sqrt{d}$, `halfSpaceDiscrepancy d M θ t` vanishes identically. -/
theorem halfSpaceDiscrepancy_eq_zero_of_lt (d M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : t < -Real.sqrt d) :
    halfSpaceDiscrepancy d M θ t = 0 := by
  rw [halfSpaceDiscrepancy_def, halfSpaceCube_eq_empty_of_lt θ ht]
  have hfilt : ((centeredGrid d M).filter fun y ↦
      ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro y hy hle
    have hmem : y ∈ halfSpaceCube d θ t := ⟨centeredGrid_subset_centeredCube d M hy, hle⟩
    rw [halfSpaceCube_eq_empty_of_lt θ ht] at hmem
    exact hmem
  simp [hfilt]

/-- For $t \ge \sqrt{d}$, `halfSpaceDiscrepancy d M θ t` vanishes identically. -/
theorem halfSpaceDiscrepancy_eq_zero_of_le (d M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) {t : ℝ} (ht : Real.sqrt d ≤ t) :
    halfSpaceDiscrepancy d M θ t = 0 := by
  rw [halfSpaceDiscrepancy_def, halfSpaceCube_eq_centeredCube_of_le θ ht, volume_real_centeredCube]
  have hfilt : ((centeredGrid d M).filter fun y ↦
      ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t) = centeredGrid d M := by
    rw [Finset.filter_eq_self]
    intro y hy
    have hmem : y ∈ centeredCube d := centeredGrid_subset_centeredCube d M hy
    rw [← halfSpaceCube_eq_centeredCube_of_le θ ht] at hmem
    exact hmem.2
  rw [hfilt, card_centeredGrid, div_pow, div_mul_cancel₀ _ (by positivity)]
  push_cast
  ring

/-- Antipodal direction invariance: $D_{d, M}(-\theta, t) = D_{d, M}(\theta, t)$. -/
@[simp, grind =]
theorem halfSpaceDiscrepancy_neg_left (d M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (t : ℝ) :
    halfSpaceDiscrepancy d M (-θ) t = halfSpaceDiscrepancy d M θ t := by
  rw [halfSpaceDiscrepancy_def, halfSpaceDiscrepancy_def, volume_halfSpaceCube_neg_left]
  congr 2
  refine Finset.card_bij (fun y _ ↦ -y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
    fun y hy ↦ ⟨-y, ?_, neg_neg y⟩
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨neg_mem_centeredGrid_iff.mpr hy.1, by simpa [inner_neg_left, inner_neg_right] using hy.2⟩
  · rw [Finset.mem_filter] at hy ⊢
    exact ⟨neg_mem_centeredGrid_iff.mpr hy.1, by simpa [inner_neg_left, inner_neg_right] using hy.2⟩

/-- Joint measurability of $(\theta, t) \mapsto D_{d, M}(\theta, t)$ on
$\mathbb{S}^{d-1} \times \mathbb{R}$. -/
theorem measurable_uncurry_halfSpaceDiscrepancy (d M : ℕ) :
    Measurable (Function.uncurry (halfSpaceDiscrepancy d M)) := by
  have hcount_eq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      (((centeredGrid d M).filter fun y ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ p.2).card :
        ℝ)) =
      fun p ↦ ∑ y ∈ centeredGrid d M,
        if ⟪(p.1 : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ p.2 then (1 : ℝ) else 0 := by
    ext p
    rw [Finset.card_filter]
    push_cast
    rfl
  have hcount_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      (((centeredGrid d M).filter fun y ↦ ⟪(p.1 : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ p.2).card :
        ℝ)) := by
    rw [hcount_eq]
    refine Finset.measurable_sum (centeredGrid d M) fun y _ ↦ ?_
    have hclosed : IsClosed {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ |
        ⟪(p.1 : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ p.2} :=
      isClosed_le ((continuous_subtypeVal.comp continuous_fst).inner continuous_const)
        continuous_snd
    exact Measurable.ite hclosed.measurableSet measurable_const measurable_const
  let S : Set ((Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) × EuclideanSpace ℝ (Fin d)) :=
    (Prod.snd ⁻¹' centeredCube d) ∩
      {q | ⟪(q.1.1 : EuclideanSpace ℝ (Fin d)), q.2⟫_ℝ ≤ q.1.2}
  have hS_meas : MeasurableSet S := by
    refine ((measurableSet_centeredCube d).preimage measurable_snd).inter ?_
    exact (isClosed_le
      ((continuous_subtypeVal.comp (continuous_fst.comp continuous_fst)).inner continuous_snd)
      (continuous_snd.comp continuous_fst)).measurableSet
  have hvol_eq : (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      volume (halfSpaceCube d p.1 p.2)) =
      fun p ↦ ∫⁻ x, S.indicator
        (fun _ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ≥0∞)) (p, x) ∂volume := by
    ext p
    have hind : (fun x ↦ S.indicator
        (fun _ : (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ) × EuclideanSpace ℝ (Fin d) ↦
          (1 : ℝ≥0∞)) (p, x)) =
        (halfSpaceCube d p.1 p.2).indicator (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ≥0∞)) := by
      ext x
      by_cases hx : x ∈ halfSpaceCube d p.1 p.2
      · have hpx : (p, x) ∈ S := hx
        rw [Set.indicator_of_mem hpx, Set.indicator_of_mem hx]
      · have hpx : (p, x) ∉ S := hx
        rw [Set.indicator_of_notMem hpx, Set.indicator_of_notMem hx]
    rw [hind]
    exact (lintegral_indicator_one (measurableSet_halfSpaceCube d p.1 p.2)).symm
  have hvol_meas : Measurable (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 × ℝ ↦
      (volume (halfSpaceCube d p.1 p.2)).toReal) := by
    refine ENNReal.measurable_toReal.comp ?_
    rw [hvol_eq]
    exact (measurable_const.indicator hS_meas).lintegral_prod_right'
  have hfn : Function.uncurry (halfSpaceDiscrepancy d M) =
      fun p ↦ (((centeredGrid d M).filter fun y ↦
        ⟪(p.1 : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ p.2).card : ℝ) -
        ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d p.1 p.2)).toReal := rfl
  rw [hfn]
  exact hcount_meas.sub (measurable_const.mul hvol_meas)

/-- Directional measurability of $\theta \mapsto D_{d, M}(\theta, t)$ for fixed
$t \in \mathbb{R}$. -/
theorem measurable_halfSpaceDiscrepancy_left (d M : ℕ) (t : ℝ) :
    Measurable (fun θ ↦ halfSpaceDiscrepancy d M θ t) :=
  (measurable_uncurry_halfSpaceDiscrepancy d M).of_uncurry_right

/-- Threshold measurability of $t \mapsto D_{d, M}(\theta, t)$ for fixed $\theta \in
\mathbb{S}^{d-1}$. -/
theorem measurable_halfSpaceDiscrepancy_right (d M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    Measurable (halfSpaceDiscrepancy d M θ) :=
  (measurable_uncurry_halfSpaceDiscrepancy d M).of_uncurry_left

/-- Integrability of $\theta \mapsto D_{d, M}(\theta, t)$ with respect to
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem integrable_halfSpaceDiscrepancy (d M : ℕ) (t : ℝ) :
    Integrable (fun θ ↦ halfSpaceDiscrepancy d M θ t)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  Integrable.of_bound (measurable_halfSpaceDiscrepancy_left d M t).aestronglyMeasurable
    ((2 * M + 1 : ℕ) ^ d : ℝ)
    (.of_forall fun θ ↦ by
      rw [Real.norm_eq_abs]; exact abs_halfSpaceDiscrepancy_le d M θ t)

/-- Integrability of $\theta \mapsto |D_{d, M}(\theta, t)|$ with respect to
`TauCeti.Probability.uniformSphereMeasure`. -/
theorem integrable_abs_halfSpaceDiscrepancy (d M : ℕ) (t : ℝ) :
    Integrable (fun θ ↦ |halfSpaceDiscrepancy d M θ t|)
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) :=
  (integrable_halfSpaceDiscrepancy d M t).abs

/-- The family of spherical $L^1$ discrepancies $t \mapsto \int |D_{d, M}(\theta, t)|\,d\sigma_d$
is bounded above on $\mathbb{R}$. -/
theorem bddAbove_range_integral_abs_halfSpaceDiscrepancy (d M : ℕ) :
    BddAbove (Set.range fun t : ℝ ↦
      ∫ θ, |halfSpaceDiscrepancy d M θ t|
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  refine ⟨((2 * M + 1 : ℕ) ^ d : ℝ) * (σ Set.univ).toReal, ?_⟩
  rintro _ ⟨t, rfl⟩
  calc ∫ θ, |halfSpaceDiscrepancy d M θ t| ∂σ
      ≤ ∫ _, ((2 * M + 1 : ℕ) ^ d : ℝ) ∂σ :=
        integral_mono (integrable_abs_halfSpaceDiscrepancy d M t) (integrable_const _)
          fun θ ↦ abs_halfSpaceDiscrepancy_le d M θ t
    _ = ((2 * M + 1 : ℕ) ^ d : ℝ) * (σ Set.univ).toReal := by
        rw [integral_const, measureReal_def, smul_eq_mul, mul_comm]

/-! ### 4. Threshold Negation Symmetry ($d \ge 2$) -/

/-- In dimension $d \ge 2$, for every nonzero vector $y \in \mathbb{R}^d$ and threshold
$t \in \mathbb{R}$, the great/small sphere $\{\theta \in \mathbb{S}^{d-1} \mid \langle \theta, y
\rangle = t\}$ has `uniformSphereMeasure` zero. -/
theorem uniformSphereMeasure_inner_eq_zero {d : ℕ} (hd : 2 ≤ d)
    {y : EuclideanSpace ℝ (Fin d)} (hy : y ≠ 0) (t : ℝ) :
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
      {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
        ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = t} = 0 := by
  have hfin : 2 ≤ Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    simpa [finrank_euclideanSpace_fin] using hd
  have hset : {θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 |
      ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ = t} =
      (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        ⟪y, (θ : EuclideanSpace ℝ (Fin d))⟫_ℝ) ⁻¹' {t} := by
    ext θ; simp [real_inner_comm]
  rw [hset, ← Measure.map_apply (by fun_prop) (measurableSet_singleton t),
    TauCeti.Probability.map_inner_uniformSphereMeasure hfin y,
    Measure.map_apply (by fun_prop) (measurableSet_singleton t),
    TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
  have hynorm : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
  let x₀ : ℝ := (t / ‖y‖ + 1) / 2
  have hsub : (fun x : ℝ ↦ ‖y‖ * (-1 + 2 * x)) ⁻¹' {t} ⊆ {x₀} := by
    intro x hx
    simp only [Set.mem_preimage, Set.mem_singleton_iff, x₀] at hx ⊢
    have hx' : -1 + 2 * x = t / ‖y‖ := (eq_div_iff hynorm).mpr (by linarith)
    linarith
  refine measure_mono_null hsub ?_
  rw [withDensity_apply _ (measurableSet_singleton x₀)]
  exact setLIntegral_measure_zero _ _ (measure_singleton x₀)

/-- For $d \ge 2$ and $t > 0$, $D_{d, M}(\theta, -t) = -D_{d, M}(\theta, t)$ holds for
`uniformSphereMeasure`-almost every $\theta \in \mathbb{S}^{d-1}$. -/
theorem ae_halfSpaceDiscrepancy_neg {d : ℕ} (hd : 2 ≤ d) (M : ℕ) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ θ ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)),
      halfSpaceDiscrepancy d M θ (-t) = -halfSpaceDiscrepancy d M θ t := by
  let σ : Measure (Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d))
  have hae_avoid : ∀ y ∈ centeredGrid d M,
      ∀ᵐ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂σ,
        ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≠ t := by
    intro y _
    by_cases hy0 : y = 0
    · subst hy0
      exact .of_forall fun θ ↦ by rw [inner_zero_right]; exact ht.ne
    · rw [ae_iff]
      simpa only [Classical.not_not] using uniformSphereMeasure_inner_eq_zero hd hy0 t
  have hae_all : ∀ᵐ (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) ∂σ,
      ∀ y ∈ centeredGrid d M, ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≠ t :=
    (ae_ball_iff (Finset.countable_toSet (centeredGrid d M))).mpr hae_avoid
  filter_upwards [hae_all] with θ hθ
  have hbij : ((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ -t).card =
      ((centeredGrid d M).filter fun y ↦ t ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ).card := by
    refine Finset.card_bij (fun y _ ↦ -y) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ neg_inj.mp h)
      fun y hy ↦ ⟨-y, ?_, neg_neg y⟩
    · rw [Finset.mem_filter] at hy ⊢
      have hin : ⟪(θ : EuclideanSpace ℝ (Fin d)), -y⟫_ℝ =
          -⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ := inner_neg_right _ _
      exact ⟨neg_mem_centeredGrid_iff.mpr hy.1, by linarith [hin, hy.2]⟩
    · rw [Finset.mem_filter] at hy ⊢
      have hin : ⟪(θ : EuclideanSpace ℝ (Fin d)), -y⟫_ℝ =
          -⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ := inner_neg_right _ _
      exact ⟨neg_mem_centeredGrid_iff.mpr hy.1, by linarith [hin, hy.2]⟩
  have hfilt_eq : ((centeredGrid d M).filter fun y ↦ t ≤ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ) =
      (centeredGrid d M).filter fun y ↦ ¬ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t := by
    ext y
    simp only [Finset.mem_filter, not_le]
    exact and_congr_right fun hy ↦
      ⟨fun hle ↦ lt_of_le_of_ne hle (hθ y hy).symm, le_of_lt⟩
  have hcard_sum :
      (((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ -t).card : ℝ) +
        (((centeredGrid d M).filter fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t).card : ℝ) =
        (2 * (M : ℝ) + 1) ^ d := by
    rw [hbij, hfilt_eq]
    have hnat := Finset.card_filter_add_card_filter_not (s := centeredGrid d M)
      (fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t)
    rw [add_comm] at hnat
    have hcast : (((centeredGrid d M).filter
          (fun y ↦ ¬ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t)).card : ℝ) +
        (((centeredGrid d M).filter
          (fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ t)).card : ℝ) =
        ((centeredGrid d M).card : ℝ) := by exact_mod_cast hnat
    rw [hcast, card_centeredGrid]
    push_cast
    ring
  have hvol := volume_real_halfSpaceCube_neg_add d θ t
  have hnorm_vol :
      ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ (-t))).toReal +
        ((2 * (M : ℝ) + 1) / 2) ^ d * (volume (halfSpaceCube d θ t)).toReal =
        (2 * (M : ℝ) + 1) ^ d := by
    rw [← mul_add, hvol, div_pow, div_mul_cancel₀ _ (by positivity)]
  rw [halfSpaceDiscrepancy_def, halfSpaceDiscrepancy_def]
  linarith

/-- **Threshold negation symmetry of the spherical $L^1$ half-space discrepancy ($d \ge 2$).** For
every $d \ge 2$, $M \in \mathbb{N}$, and $t > 0$,
$$\int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, -t)|\,d\sigma_d(\theta)
  = \int_{\mathbb{S}^{d-1}} |D_{d, M}(\theta, t)|\,d\sigma_d(\theta).$$ -/
theorem integral_abs_halfSpaceDiscrepancy_neg {d : ℕ} (hd : 2 ≤ d) (M : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ θ, |halfSpaceDiscrepancy d M θ (-t)|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) =
    ∫ θ, |halfSpaceDiscrepancy d M θ t|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) :=
  integral_congr_ae <| (ae_halfSpaceDiscrepancy_neg hd M ht).mono fun _ hθ ↦ by
    dsimp; rw [hθ, abs_neg]

/-! ### 5. Unconditional One-Dimensional Base Case ($d = 1$) -/

private def finOneUnitPos : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1 :=
  ⟨EuclideanSpace.single 0 1, by simp⟩

private lemma finOne_sphere_eq_or_neg (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    θ = finOneUnitPos ∨ θ = -finOneUnitPos := by
  have hnorm : ‖(θ : EuclideanSpace ℝ (Fin 1))‖ = 1 := norm_eq_of_mem_sphere θ
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
    Real.sqrt_sq_eq_abs] at hnorm
  rcases eq_or_eq_neg_of_abs_eq hnorm with hpos | hneg
  · left
    apply Subtype.ext; ext i; fin_cases i
    simpa [finOneUnitPos] using hpos
  · right
    apply Subtype.ext; ext i; fin_cases i
    simpa [finOneUnitPos] using hneg

private lemma abs_halfSpaceDiscrepancy_one_pos_le_half (M : ℕ) (t : ℝ) :
    |halfSpaceDiscrepancy 1 M finOneUnitPos t| ≤ 1 / 2 := by
  rcases lt_or_ge t (-1) with ht_lt | ht_ge
  · have ht' : t < -Real.sqrt (1 : ℕ) := by simpa using ht_lt
    rw [halfSpaceDiscrepancy_eq_zero_of_lt 1 M finOneUnitPos ht', abs_zero]
    norm_num
  · rcases le_or_gt 1 t with ht_ge1 | ht_lt1
    · have ht' : Real.sqrt (1 : ℕ) ≤ t := by simpa using ht_ge1
      rw [halfSpaceDiscrepancy_eq_zero_of_le 1 M finOneUnitPos ht', abs_zero]
      norm_num
    · set L : ℝ := 2 * (M : ℝ) + 1
      have hL : 0 < L := by dsimp [L]; positivity
      let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
        (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)
      have hmp : MeasurePreserving e volume volume :=
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)).trans
          (volume_preserving_funUnique (Fin 1) ℝ)
      have hpre : e.symm ⁻¹' halfSpaceCube 1 finOneUnitPos t = Set.Icc (-1 : ℝ) t := by
        ext u
        simp only [Set.mem_preimage, mem_halfSpaceCube_iff, mem_centeredCube_iff,
          Fin.forall_fin_one, Set.mem_Icc, e, MeasurableEquiv.trans_symm,
          MeasurableEquiv.symm_symm, MeasurableEquiv.trans_apply,
          MeasurableEquiv.funUnique_symm_apply, MeasurableEquiv.toLp_apply, finOneUnitPos,
          EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial]
        exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨⟨h1, h3.trans ht_lt1.le⟩, h3⟩⟩
      have hvol : (volume (halfSpaceCube 1 finOneUnitPos t)).toReal = t + 1 := by
        rw [← hmp.symm.measure_preimage (measurableSet_halfSpaceCube 1 finOneUnitPos t
          ).nullMeasurableSet, hpre, Real.volume_Icc,
          ENNReal.toReal_ofReal (by linarith), sub_neg_eq_add]
      set m : ℤ := Int.floor ((L / 2) * t)
      have hm_ge : -(M : ℤ) - 1 ≤ m := by
        have hltR : -(M : ℝ) - 3 / 2 < (m : ℝ) := by
          have h1 : -(L / 2) ≤ (L / 2) * t := by nlinarith
          have h2 : (L / 2) * t - 1 < (m : ℝ) := Int.sub_one_lt_floor _
          dsimp [L] at h1 h2; linarith
        have hltZ : -(M : ℤ) - 2 < m := by
          exact_mod_cast (by push_cast; linarith : ((-(M : ℤ) - 2 : ℤ) : ℝ) < (m : ℝ))
        omega
      have hm_le : m ≤ (M : ℤ) := by
        have hltR : (m : ℝ) < (M : ℝ) + 1 := by
          have h1 : (m : ℝ) ≤ (L / 2) * t := Int.floor_le _
          have h2 : (L / 2) * t < L / 2 := by nlinarith
          dsimp [L] at h1 h2; linarith
        have hltZ : m < (M : ℤ) + 1 := by exact_mod_cast hltR
        omega
      have hcard : ((centeredGrid 1 M).filter fun y ↦
          ⟪(finOneUnitPos : EuclideanSpace ℝ (Fin 1)), y⟫_ℝ ≤ t).card =
          (Finset.Icc (-(M : ℤ)) m).card := by
        rw [centeredGrid_def, Finset.filter_image,
          Finset.card_image_of_injective _ (centeredGridPt_injective 1 M)]
        refine Finset.card_bij (fun j _ ↦ j 0) (fun j hj ↦ ?_)
          (fun j₁ _ j₂ _ h ↦ funext fun i ↦ by fin_cases i; exact h)
          fun k hk ↦ ⟨fun _ ↦ k, ?_, rfl⟩
        · rw [Finset.mem_filter, Fintype.mem_piFinset] at hj
          obtain ⟨hjm, hjt⟩ := hj
          have h1 : -(M : ℤ) ≤ j 0 := (Finset.mem_Icc.mp (hjm 0)).1
          simp only [finOneUnitPos, EuclideanSpace.inner_single_left, centeredGridPt_apply,
            one_mul, starRingEnd_apply, star_trivial] at hjt
          have hkR : (j 0 : ℝ) ≤ (L / 2) * t := by
            have h2 : 2 * (j 0 : ℝ) ≤ t * L := by
              rwa [div_mul_eq_mul_div, div_le_iff₀ hL] at hjt
            linarith
          exact Finset.mem_Icc.mpr ⟨h1, Int.le_floor.mpr hkR⟩
        · obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
          rw [Finset.mem_filter, Fintype.mem_piFinset]
          refine ⟨fun _ ↦ Finset.mem_Icc.mpr ⟨hk1, hk2.trans hm_le⟩, ?_⟩
          simp only [finOneUnitPos, EuclideanSpace.inner_single_left, centeredGridPt_apply,
            one_mul, starRingEnd_apply, star_trivial]
          have hkR : (k : ℝ) ≤ (L / 2) * t :=
            (show (k : ℝ) ≤ (m : ℝ) by exact_mod_cast hk2).trans (Int.floor_le _)
          rw [div_mul_eq_mul_div, div_le_iff₀ hL]
          dsimp [L] at hkR ⊢; linarith
      have hcard_R : (((Finset.Icc (-(M : ℤ)) m).card : ℕ) : ℝ) = (m : ℝ) + (M : ℝ) + 1 := by
        have hnat : (Finset.Icc (-(M : ℤ)) m).card = (m + 1 - -(M : ℤ)).toNat := Int.card_Icc _ _
        have hnn : 0 ≤ m + 1 - -(M : ℤ) := by omega
        rw [hnat]
        exact_mod_cast (by rw [Int.toNat_of_nonneg hnn]; omega :
          ((m + 1 - -(M : ℤ)).toNat : ℤ) = m + (M : ℤ) + 1)
      rw [halfSpaceDiscrepancy_def, hcard, hcard_R, hvol, pow_one]
      have hdiff : (m : ℝ) + (M : ℝ) + 1 - (L / 2) * (t + 1) =
          (m : ℝ) - (L / 2) * t + 1 / 2 := by dsimp [L]; ring
      rw [hdiff, abs_le]
      exact ⟨by linarith [Int.sub_one_lt_floor ((L / 2) * t)],
        by linarith [Int.floor_le ((L / 2) * t)]⟩

/-- **Exact one-dimensional uniform discrepancy bound ($d = 1$).** For every $M \in \mathbb{N}$,
$\theta \in \mathbb{S}^0$, and $t \in \mathbb{R}$, $|D_{1, M}(\theta, t)| \le 1 / 2$. -/
theorem abs_halfSpaceDiscrepancy_one_le_half (M : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) (t : ℝ) :
    |halfSpaceDiscrepancy 1 M θ t| ≤ 1 / 2 := by
  rcases finOne_sphere_eq_or_neg θ with rfl | rfl
  · exact abs_halfSpaceDiscrepancy_one_pos_le_half M t
  · rw [halfSpaceDiscrepancy_neg_left]
    exact abs_halfSpaceDiscrepancy_one_pos_le_half M t

/-- **Unconditional one-dimensional $L^1$ half-space discrepancy bound ($d = 1$).** For every
$M \ge 1$ and $t \in \mathbb{R}$,
$$\int_{\mathbb{S}^0} |D_{1, M}(\theta, t)|\,d\sigma_1(\theta)
  \le \frac{1}{2} \log\bigl((2M + 1)^1\bigr).$$ -/
theorem integral_abs_halfSpaceDiscrepancy_one_le {M : ℕ} (hM : 1 ≤ M) (t : ℝ) :
    ∫ θ, |halfSpaceDiscrepancy 1 M θ t|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1)) ≤
      (1 / 2) * Real.log (((2 * M + 1 : ℕ) ^ 1 : ℕ) : ℝ) := by
  let σ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 1))
  have : Nontrivial (EuclideanSpace ℝ (Fin 1)) := inferInstance
  have hint_le : ∫ θ, |halfSpaceDiscrepancy 1 M θ t| ∂σ ≤ 1 / 2 := by
    calc ∫ θ, |halfSpaceDiscrepancy 1 M θ t| ∂σ
        ≤ ∫ _, (1 / 2 : ℝ) ∂σ :=
          integral_mono (integrable_abs_halfSpaceDiscrepancy 1 M t) (integrable_const _)
            fun θ ↦ abs_halfSpaceDiscrepancy_one_le_half M θ t
      _ = 1 / 2 := by simp [σ]
  have hlog : 1 ≤ Real.log (((2 * M + 1 : ℕ) ^ 1 : ℕ) : ℝ) := by
    have hexp : Real.exp 1 ≤ (((2 * M + 1 : ℕ) ^ 1 : ℕ) : ℝ) := by
      have h3 : (3 : ℝ) ≤ (((2 * M + 1 : ℕ) ^ 1 : ℕ) : ℝ) := by
        have hn : 3 ≤ (2 * M + 1) ^ 1 := by rw [pow_one]; omega
        exact_mod_cast hn
      have he3 : Real.exp 1 ≤ 3 := le_trans Real.exp_one_lt_d9.le (by norm_num)
      exact he3.trans h3
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 1) hexp
  linarith

/-! ### 6. Hypothesis-Sharpness Witnesses -/

/-- At $M = 0$ and $t = 0$, the half-space discrepancy equals $1 / 2$ identically on
$\mathbb{S}^{d-1}$. -/
theorem halfSpaceDiscrepancy_zero_zero (d : ℕ)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    halfSpaceDiscrepancy d 0 θ 0 = 1 / 2 := by
  have hgrid0 : centeredGrid d 0 = {0} := by
    ext y
    simp only [mem_centeredGrid_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩
      have hj0 : j = 0 := funext fun i ↦ by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp (hj i)
        simp only [CharP.cast_eq_zero, neg_zero] at h1 h2
        exact le_antisymm h2 h1
      rw [hj0, centeredGridPt_zero]
    · rintro rfl
      exact ⟨0, fun _ ↦ by simp, centeredGridPt_zero d 0⟩
  rw [halfSpaceDiscrepancy_def, hgrid0, volume_real_halfSpaceCube_zero]
  have hfilt : (({0} : Finset (EuclideanSpace ℝ (Fin d))).filter
      fun y ↦ ⟪(θ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ 0) = {0} := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_singleton, and_iff_left_iff_imp]
    rintro rfl
    simp
  rw [hfilt, Finset.card_singleton]
  push_cast
  have hcancel : (1 / 2 : ℝ) ^ d * ((2 : ℝ) ^ d / 2) = 1 / 2 := by
    rw [mul_div_assoc', ← mul_pow]
    norm_num
  linarith

/-- **Sharpness of the hypothesis $M \ge 1$.** At $M = 0$ ($N = 1$, where $(\log N)^d = 0$), for
every $d \ge 1$ the spherical $L^1$ discrepancy at $t = 0$ equals $1 / 2 > 0$. -/
theorem integral_abs_halfSpaceDiscrepancy_zero_zero {d : ℕ} (hd : 1 ≤ d) :
    ∫ θ, |halfSpaceDiscrepancy d 0 θ 0|
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin d)) = 1 / 2 := by
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp hd
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := inferInstance
  simp_rw [halfSpaceDiscrepancy_zero_zero]
  norm_num

/-- **Sharpness of spherical $L^1$ averaging over $\mathbb{S}^{d-1}$.** For every $d \ge 1$ and
$M \in \mathbb{N}$, along the coordinate unit vector $e_0 \in \mathbb{S}^{d-1}$ at threshold
$t = 0$, the half-space discrepancy has magnitude at least $(2M + 1)^{d - 1} / 2$. -/
theorem exists_theta_abs_halfSpaceDiscrepancy_ge {d : ℕ} (hd : 1 ≤ d) (M : ℕ) :
    ∃ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      ((2 * (M : ℝ) + 1) ^ (d - 1)) / 2 ≤ |halfSpaceDiscrepancy d M θ 0| := by
  let i₀ : Fin d := ⟨0, hd⟩
  let θ₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 :=
    ⟨EuclideanSpace.single i₀ 1, by simp⟩
  refine ⟨θ₀, ?_⟩
  have hden : (0 : ℝ) < 2 * (M : ℝ) + 1 := by positivity
  have hfilt : ((centeredGrid d M).filter fun y ↦
      ⟪(θ₀ : EuclideanSpace ℝ (Fin d)), y⟫_ℝ ≤ 0).card =
      (M + 1) * (2 * M + 1) ^ (d - 1) := by
    rw [centeredGrid_def, Finset.filter_image,
      Finset.card_image_of_injective _ (centeredGridPt_injective d M)]
    have heq : ((Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(M : ℤ)) M).filter fun j ↦
        ⟪(θ₀ : EuclideanSpace ℝ (Fin d)), centeredGridPt d M j⟫_ℝ ≤ 0) =
        Fintype.piFinset fun i : Fin d ↦
          if i = i₀ then Finset.Icc (-(M : ℤ)) 0 else Finset.Icc (-(M : ℤ)) M := by
      ext j
      simp only [Finset.mem_filter, Fintype.mem_piFinset, θ₀,
        EuclideanSpace.inner_single_left, centeredGridPt_apply, one_mul, starRingEnd_apply,
        star_trivial]
      constructor
      · rintro ⟨hj, hj0⟩ i
        split_ifs with hi
        · subst hi
          have hnonpos : (j i₀ : ℝ) ≤ 0 := by
            have hmul : (2 / (2 * (M : ℝ) + 1)) * (j i₀ : ℝ) ≤
                (2 / (2 * (M : ℝ) + 1)) * 0 := by simpa using hj0
            exact le_of_mul_le_mul_left hmul (by positivity)
          exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hj i₀)).1, by exact_mod_cast hnonpos⟩
        · exact hj i
      · intro hj
        refine ⟨fun i ↦ ?_, ?_⟩
        · specialize hj i
          split_ifs at hj with hi
          · obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hj
            exact Finset.mem_Icc.mpr ⟨h1, h2.trans (by omega)⟩
          · exact hj
        · have hj0 := hj i₀
          simp only [ ↓reduceIte, Finset.mem_Icc] at hj0
          have hnonpos : (j i₀ : ℝ) ≤ 0 := by exact_mod_cast hj0.2
          exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hnonpos
    rw [heq, Fintype.card_piFinset,
      Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ i₀)]
    simp only [↓reduceIte]
    have hc1 : (Finset.Icc (-(M : ℤ)) 0).card = M + 1 := by rw [Int.card_Icc]; omega
    have hc2 : (∏ x ∈ Finset.univ \ {i₀},
        (if x = i₀ then Finset.Icc (-(M : ℤ)) 0 else Finset.Icc (-(M : ℤ)) M).card) =
        (2 * M + 1) ^ (d - 1) := by
      have hcongr : ∏ x ∈ Finset.univ \ {i₀},
          (if x = i₀ then Finset.Icc (-(M : ℤ)) 0 else Finset.Icc (-(M : ℤ)) M).card =
          ∏ _ ∈ Finset.univ \ {i₀}, (2 * M + 1) := by
        refine Finset.prod_congr rfl fun x hx ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_singleton] at hx
        simp only [hx.2, ↓reduceIte, Int.card_Icc]; omega
      rw [hcongr, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, Finset.card_singleton]
    rw [hc1, hc2]
  rw [halfSpaceDiscrepancy_def, hfilt, volume_real_halfSpaceCube_zero]
  have hd_eq : d = (d - 1) + 1 := (Nat.sub_add_cancel hd).symm
  have hval : (((M + 1) * (2 * M + 1) ^ (d - 1) : ℕ) : ℝ) -
      ((2 * (M : ℝ) + 1) / 2) ^ d * ((2 : ℝ) ^ d / 2) =
      ((2 * (M : ℝ) + 1) ^ (d - 1)) / 2 := by
    have hnorm_vol : ((2 * (M : ℝ) + 1) / 2) ^ d * ((2 : ℝ) ^ d / 2) =
        (2 * (M : ℝ) + 1) ^ d / 2 := by
      rw [div_pow, mul_div_assoc', div_mul_cancel₀ _ (by positivity)]
    rw [hnorm_vol]
    conv_lhs => rw [hd_eq, pow_succ]
    push_cast
    ring
  rw [hval, abs_of_nonneg (by positivity)]

end NumberTheory.Discrepancy
