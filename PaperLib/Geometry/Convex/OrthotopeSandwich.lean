module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Geometry
public import PaperLib.Geometry.Convex.NonSymmetricJohn

import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Axis-Aligned Orthotopes and John's Rigid Orthotope Sandwich Theorem

This module develops the topological, convex, metric, and volumetric calculus of symmetric
axis-aligned open and closed orthotopes in `EuclideanSpace ℝ (Fin n)`, establishes regular-openness
`interior (closure U) = U` for open convex sets in arbitrary real normed spaces, and proves John's
rigid orthotope sandwich theorem (F. John, *Extremum problems with inequalities as subsidiary
conditions*, 1948) in both compact-body and open-domain forms.

Given any compact convex body `K ⊆ ℝ^n` (`1 ≤ n`) with nonempty interior, normalizing `K` via the
non-symmetric John ellipsoid theorem (`Convex.exists_affineEquiv_john_ellipsoid`) and orthogonally
diagonalizing the positive-definite quadratic form of the John ellipsoid produces an affine
Euclidean isometry `e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)` and positive
semi-axes `a : Fin n → ℝ` sandwiching `e '' K` between the concentric orthotopes with semi-axes
`aᵢ / √n` and `aᵢ * n`. Passing to closures and taking interiors yields the analogous rigid
orthotope sandwich for every nonempty, bounded, open convex domain `Ω : Opens (EuclideanSpace ℝ
(Fin n))`.

## Main declarations

- `Convex.orthotopeOpen`, `Convex.orthotopeClosed`: symmetric axis-aligned open and closed
  orthotopes `{x | ∀ i, |x i| < a i}` (bundled as `TopologicalSpace.Opens`) and
  `{x | ∀ i, |x i| ≤ a i}` in `EuclideanSpace ℝ (Fin n)`, with definitional and membership API
  (`orthotopeOpen_def`, `orthotopeClosed_def`, `mem_orthotopeOpen_iff`, `mem_orthotopeClosed_iff`,
  `coe_orthotopeOpen_subset_orthotopeClosed`).
- `Convex.zero_mem_orthotopeOpen`, `Convex.nonempty_orthotopeOpen`,
  `Convex.nonempty_orthotopeClosed`, `Convex.convex_orthotopeOpen`,
  `Convex.convex_orthotopeClosed`, `Convex.isBounded_orthotopeOpen`,
  `Convex.isClosed_orthotopeClosed`, `Convex.isCompact_orthotopeClosed`: nonemptiness, convexity,
  boundedness, closedness, and compactness of orthotopes.
- `Convex.closure_orthotopeOpen`, `Convex.interior_orthotopeClosed`,
  `Convex.scaleOpen_orthotopeOpen`, `Convex.orthotopeOpen_mono`: topological closure and interior
  identities, positive dilation under `TauCeti.PDE.scaleOpen`, and coordinatewise monotonicity.
- `Convex.volume_real_orthotopeOpen`, `Convex.diam_orthotopeClosed_eq`,
  `Convex.diam_orthotopeOpen_le`, `Convex.diam_orthotopeOpen_eq`: exact Lebesgue volume
  `∏ i, (2 * a i)` and Euclidean diameter `2 * √(∑ i, a i ^ 2)`.
- `Convex.interior_closure_eq_of_isOpen`: `interior (closure U) = U` for open convex subsets of
  real normed vector spaces.
- `Convex.exists_affineIsometryEquiv_orthotopeClosed_sandwich`,
  `Convex.exists_affineIsometryEquiv_orthotopeOpen_sandwich`: rigid affine-isometric orthotope
  sandwiching for compact convex bodies with nonempty interior and for nonempty bounded open convex
  domains in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`).

## References

* Kei Funano, *A note on the distribution of Neumann eigenvalues of the Laplacian on a Euclidean
  convex domain*, arXiv:2603.16135 (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open InnerProductSpace MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal InnerProductSpace RealInnerProductSpace Topology

namespace Convex

/-! ### Symmetric Axis-Aligned Orthotopes in `EuclideanSpace ℝ (Fin n)` -/

section Orthotopes

/-- The symmetric axis-aligned open orthotope `{x ∈ ℝ^n | ∀ i, |x i| < a i}`, bundled as an open
subset of `EuclideanSpace ℝ (Fin n)`. -/
def orthotopeOpen {n : ℕ} (a : Fin n → ℝ) : Opens (EuclideanSpace ℝ (Fin n)) :=
  ⟨{x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| < a i}, by
    have heq : {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| < a i} =
        ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i|) ⁻¹' Iio (a i) := by
      ext x
      simp
    rw [heq]
    exact isOpen_iInter_of_finite fun i ↦
      isOpen_Iio.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ i))⟩

/-- The symmetric axis-aligned closed orthotope `{x ∈ ℝ^n | ∀ i, |x i| ≤ a i}` in
`EuclideanSpace ℝ (Fin n)`. -/
def orthotopeClosed {n : ℕ} (a : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ a i}

/-- Definitional expansion of the underlying set of `Convex.orthotopeOpen`. -/
theorem orthotopeOpen_def {n : ℕ} (a : Fin n → ℝ) :
    (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| < a i} := by
  rfl

/-- Definitional expansion of `Convex.orthotopeClosed`. -/
theorem orthotopeClosed_def {n : ℕ} (a : Fin n → ℝ) :
    orthotopeClosed a = {x : EuclideanSpace ℝ (Fin n) | ∀ i : Fin n, |x i| ≤ a i} := by
  rfl

@[simp, grind =]
theorem mem_orthotopeOpen_iff {n : ℕ} {a : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ orthotopeOpen a ↔ ∀ i, |x i| < a i := by
  rfl

@[simp, grind =]
theorem mem_orthotopeClosed_iff {n : ℕ} {a : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ orthotopeClosed a ↔ ∀ i, |x i| ≤ a i := by
  rfl

@[simp]
theorem coe_orthotopeOpen_subset_orthotopeClosed {n : ℕ} (a : Fin n → ℝ) :
    (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) ⊆ orthotopeClosed a := by
  exact fun _ hx i ↦ (hx i).le

/-- The origin belongs to `orthotopeOpen a` whenever all semi-axes `a i` are strictly positive. -/
theorem zero_mem_orthotopeOpen {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ orthotopeOpen a := by
  simp [ha]

/-- The open orthotope `orthotopeOpen a` is nonempty whenever all semi-axes `a i` are strictly
positive. -/
theorem nonempty_orthotopeOpen {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))).Nonempty :=
  ⟨0, zero_mem_orthotopeOpen ha⟩

/-- The closed orthotope `orthotopeClosed a` is nonempty whenever all semi-axes `a i` are
nonnegative. -/
theorem nonempty_orthotopeClosed {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    (orthotopeClosed a).Nonempty :=
  ⟨0, by simp [ha]⟩

/-- Every symmetric axis-aligned open orthotope is convex. -/
theorem convex_orthotopeOpen {n : ℕ} (a : Fin n → ℝ) :
    Convex ℝ (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) := by
  have heq : (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      ⋂ i : Fin n, (EuclideanSpace.proj i).toLinearMap ⁻¹' Ioo (-a i) (a i) := by
    ext x
    simp [abs_lt]
  rw [heq]
  exact convex_iInter fun i ↦ (convex_Ioo (-a i) (a i)).linear_preimage _

/-- Every symmetric axis-aligned closed orthotope is convex. -/
theorem convex_orthotopeClosed {n : ℕ} (a : Fin n → ℝ) : Convex ℝ (orthotopeClosed a) := by
  have heq : orthotopeClosed a =
      ⋂ i : Fin n, (EuclideanSpace.proj i).toLinearMap ⁻¹' Icc (-a i) (a i) := by
    ext x
    simp [abs_le]
  rw [heq]
  exact convex_iInter fun i ↦ (convex_Icc (-a i) (a i)).linear_preimage _

/-- Every symmetric axis-aligned closed orthotope is closed in `EuclideanSpace ℝ (Fin n)`. -/
theorem isClosed_orthotopeClosed {n : ℕ} (a : Fin n → ℝ) : IsClosed (orthotopeClosed a) := by
  have heq : orthotopeClosed a =
      ⋂ i : Fin n, (fun x : EuclideanSpace ℝ (Fin n) ↦ |x i|) ⁻¹' Iic (a i) := by
    ext x
    simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_Iic.preimage (continuous_abs.comp (PiLp.continuous_apply 2 _ i))

/-- Every symmetric axis-aligned closed orthotope is compact in `EuclideanSpace ℝ (Fin n)`. -/
theorem isCompact_orthotopeClosed {n : ℕ} (a : Fin n → ℝ) : IsCompact (orthotopeClosed a) := by
  refine (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n))
    (Real.sqrt (∑ i : Fin n, max (a i) 0 ^ 2))).of_isClosed_subset (isClosed_orthotopeClosed a) ?_
  intro x hx
  rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [Real.norm_eq_abs]
  exact sq_le_sq₀ (abs_nonneg _) (le_max_right _ _) |>.mpr
    (by
      have hle : |x i| ≤ max (a i) 0 := (hx i).trans (le_max_left _ _)
      exact sq_le_sq₀ (abs_nonneg _) (le_max_right _ _) |>.mp
        (pow_le_pow_left₀ (abs_nonneg _) hle 2))

/-- Every symmetric axis-aligned open orthotope is bounded in `EuclideanSpace ℝ (Fin n)`. -/
theorem isBounded_orthotopeOpen {n : ℕ} (a : Fin n → ℝ) :
    Bornology.IsBounded (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) :=
  (isCompact_orthotopeClosed a).isBounded.subset (coe_orthotopeOpen_subset_orthotopeClosed a)

/-- When all semi-axes `a i` are strictly positive, the closure of `orthotopeOpen a` is
`orthotopeClosed a`. -/
theorem closure_orthotopeOpen {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    closure (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) = orthotopeClosed a := by
  refine Subset.antisymm
    (closure_minimal (coe_orthotopeOpen_subset_orthotopeClosed a) (isClosed_orthotopeClosed a)) ?_
  intro x hx
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hden : 0 < 2 * (‖x‖ + 1) := by positivity
  set δ : ℝ := min (1 / 2) (ε / (2 * (‖x‖ + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε hden)
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1δ_pos : 0 < 1 - δ := sub_pos.2 hδ_lt_one
  refine ⟨(1 - δ) • x, ?_, ?_⟩
  · rw [SetLike.mem_coe, mem_orthotopeOpen_iff]
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos h1δ_pos]
    calc
      (1 - δ) * |x i| ≤ (1 - δ) * a i := mul_le_mul_of_nonneg_left (hx i) h1δ_pos.le
      _ < 1 * a i := mul_lt_mul_of_pos_right (sub_lt_self 1 hδ_pos) (ha i)
      _ = a i := one_mul (a i)
  · have hsub : x - (1 - δ) • x = δ • x := by
      calc
        x - (1 - δ) • x = (1 : ℝ) • x - (1 - δ) • x := by rw [one_smul]
        _ = (1 - (1 - δ)) • x := (sub_smul 1 (1 - δ) x).symm
        _ = δ • x := by ring_nf
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have hδ_le : δ ≤ ε / (2 * (‖x‖ + 1)) := min_le_right _ _
    calc
      δ * ‖x‖ ≤ ε / (2 * (‖x‖ + 1)) * ‖x‖ := mul_le_mul_of_nonneg_right hδ_le (norm_nonneg x)
      _ = ε * (‖x‖ / (2 * (‖x‖ + 1))) := by ring
      _ < ε * 1 := by
        refine mul_lt_mul_of_pos_left ?_ hε
        rw [div_lt_one hden]
        linarith [norm_nonneg x]
      _ = ε := mul_one ε

/-- The interior of `orthotopeClosed a` is `(orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n)))` for
every tuple `a : Fin n → ℝ`. -/
theorem interior_orthotopeClosed {n : ℕ} (a : Fin n → ℝ) :
    interior (orthotopeClosed a) = (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) := by
  refine Subset.antisymm ?_
    (interior_maximal (coe_orthotopeOpen_subset_orthotopeClosed a) (orthotopeOpen a).isOpen)
  intro x hx
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hx)
  rw [SetLike.mem_coe, mem_orthotopeOpen_iff]
  intro i
  set δ : ℝ := r / 2
  have hδ : 0 < δ := half_pos hr
  have hδ_lt : δ < r := half_lt_self hr
  have hnorm_e : ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by simp
  have hpos_mem : x + δ • EuclideanSpace.single i (1 : ℝ) ∈ orthotopeClosed a := by
    apply hball
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ.le,
      hnorm_e, mul_one]
    exact hδ_lt
  have hneg_mem : x - δ • EuclideanSpace.single i (1 : ℝ) ∈ orthotopeClosed a := by
    apply hball
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hδ.le, hnorm_e, mul_one]
    exact hδ_lt
  have h1 : |x i + δ| ≤ a i := by
    simpa using hpos_mem i
  have h2 : |x i - δ| ≤ a i := by
    simpa using hneg_mem i
  rw [abs_le] at h1 h2
  rw [abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Positive dilation of `orthotopeOpen a` by `c > 0` scales every semi-axis by `c`. -/
theorem scaleOpen_orthotopeOpen {n : ℕ} (c : ℝ) (hc : 0 < c) (a : Fin n → ℝ) :
    TauCeti.PDE.scaleOpen c hc (orthotopeOpen a) = orthotopeOpen (fun i ↦ c * a i) := by
  ext y
  change y ∈ (TauCeti.PDE.scaleOpen c hc (orthotopeOpen a) : Set _) ↔ y ∈ orthotopeOpen _
  rw [TauCeti.PDE.coe_scaleOpen, mem_orthotopeOpen_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩ i
    rw [SetLike.mem_coe, mem_orthotopeOpen_iff] at hx
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
    exact mul_lt_mul_of_pos_left (hx i) hc
  · intro hy
    refine ⟨c⁻¹ • y, ?_, smul_inv_smul₀ hc.ne' y⟩
    rw [SetLike.mem_coe, mem_orthotopeOpen_iff]
    intro i
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.2 hc)]
    exact (inv_mul_lt_iff₀ hc).2 (hy i)

/-- Coordinatewise monotonicity of symmetric open orthotopes. -/
theorem orthotopeOpen_mono {n : ℕ} {a b : Fin n → ℝ} (hab : ∀ i, a i ≤ b i) :
    orthotopeOpen a ≤ orthotopeOpen b := by
  exact fun _ hx i ↦ (hx i).trans_le (hab i)

/-- The `n`-dimensional Lebesgue volume of `orthotopeOpen a` with positive semi-axes `a i > 0` is
`∏ i : Fin n, (2 * a i)`. -/
theorem volume_real_orthotopeOpen {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    volume.real (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) = ∏ i : Fin n, (2 * a i) := by
  have hpre : (@WithLp.toLp 2 (Fin n → ℝ)) ⁻¹'
      (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      Set.univ.pi (fun i : Fin n ↦ Ioo (-a i) (a i)) := by
    ext x
    simp [abs_lt]
  have hvol : volume (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      ∏ i : Fin n, ENNReal.ofReal (2 * a i) := by
    rw [← (PiLp.volume_preserving_toLp (Fin n)).measure_preimage
      (orthotopeOpen a).isOpen.measurableSet.nullMeasurableSet, hpre, Real.volume_pi_Ioo]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    ring_nf
  rw [Measure.real, hvol, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (by linarith [ha i])

/-- The Euclidean diameter of `orthotopeClosed a` with nonnegative semi-axes `a i ≥ 0` is
`2 * √(∑ i, a i ^ 2)`. -/
theorem diam_orthotopeClosed_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Metric.diam (orthotopeClosed a) = 2 * Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy ↦ ?_
    have hsum_nonneg : 0 ≤ ∑ i : Fin n, a i ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg (a i)
    have h2 : 2 * Real.sqrt (∑ i : Fin n, a i ^ 2) =
        Real.sqrt (∑ i : Fin n, (2 * a i) ^ 2) := by
      have hsq : ∑ i : Fin n, (2 * a i) ^ 2 = (2 : ℝ) ^ 2 * ∑ i : Fin n, a i ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsq, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [dist_eq_norm, EuclideanSpace.norm_eq, h2]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
    rw [PiLp.sub_apply, Real.norm_eq_abs]
    have hxy : |x i - y i| ≤ 2 * a i := by
      calc
        |x i - y i| ≤ |x i| + |y i| := abs_sub (x i) (y i)
        _ ≤ a i + a i := add_le_add (hx i) (hy i)
        _ = 2 * a i := ( two_mul (a i) ).symm
    exact pow_le_pow_left₀ (abs_nonneg _) hxy 2
  · set v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 a
    have hv : v ∈ orthotopeClosed a := by
      intro i
      simp [v, abs_of_nonneg (ha i)]
    have hnv : -v ∈ orthotopeClosed a := by
      intro i
      simp [v, abs_of_nonneg (ha i)]
    have hdist : dist v (-v) = 2 * Real.sqrt (∑ i : Fin n, a i ^ 2) := by
      have htwo : v - -v = (2 : ℝ) • v := by
        rw [sub_neg_eq_add, ← two_smul ℝ v]
      rw [dist_eq_norm, htwo, norm_smul, Real.norm_of_nonneg (by norm_num), EuclideanSpace.norm_eq]
      congr 2
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [v]
    rw [← hdist]
    exact Metric.dist_le_diam_of_mem (isCompact_orthotopeClosed a).isBounded hv hnv

/-- The Euclidean diameter of `orthotopeOpen a` with nonnegative semi-axes `a i ≥ 0` is at most
`2 * √(∑ i, a i ^ 2)`. -/
theorem diam_orthotopeOpen_le {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 ≤ a i) :
    Metric.diam (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) ≤
      2 * Real.sqrt (∑ i : Fin n, a i ^ 2) :=
  (Metric.diam_mono (coe_orthotopeOpen_subset_orthotopeClosed a)
    (isCompact_orthotopeClosed a).isBounded).trans_eq (diam_orthotopeClosed_eq ha)

/-- The Euclidean diameter of `orthotopeOpen a` with strictly positive semi-axes `a i > 0` equals
`2 * √(∑ i, a i ^ 2)`. -/
theorem diam_orthotopeOpen_eq {n : ℕ} {a : Fin n → ℝ} (ha : ∀ i, 0 < a i) :
    Metric.diam (orthotopeOpen a : Set (EuclideanSpace ℝ (Fin n))) =
      2 * Real.sqrt (∑ i : Fin n, a i ^ 2) := by
  rw [← Metric.diam_closure, closure_orthotopeOpen ha,
    diam_orthotopeClosed_eq fun i ↦ (ha i).le]

end Orthotopes

/-! ### Regular-Openness of Open Convex Sets -/

section InteriorClosure

/-- Every open convex subset `U` of a real normed vector space satisfies
`interior (closure U) = U`. -/
theorem interior_closure_eq_of_isOpen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hconv : Convex ℝ U) (hopen : IsOpen U) :
    interior (closure U) = U := by
  refine Subset.antisymm ?_ (interior_maximal subset_closure hopen)
  intro y hy
  rcases U.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp at hy
  let g : ℝ → E := fun t ↦ y + t • (y - x₀)
  have hg_cont : Continuous g :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hg_open : IsOpen (g ⁻¹' interior (closure U)) := isOpen_interior.preimage hg_cont
  have hg0 : (0 : ℝ) ∈ g ⁻¹' interior (closure U) := by
    simpa [g] using hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hg_open 0 hg0
  set t : ℝ := r / 2
  have ht : 0 < t := half_pos hr
  have hz_int : g t ∈ interior (closure U) := by
    apply hball
    rw [Metric.mem_ball, Real.dist_0_eq_abs, abs_of_pos ht]
    exact half_lt_self hr
  have hz : g t ∈ closure U := interior_subset hz_int
  have h1t : 0 < 1 + t := by linarith
  have hcomb : (t / (1 + t)) • x₀ + (1 / (1 + t)) • g t ∈ interior U :=
    hconv.combo_interior_closure_mem_interior (by rwa [hopen.interior_eq]) hz
      (div_pos ht h1t) (div_nonneg zero_le_one h1t.le) (by field_simp; ring)
  have heq : (t / (1 + t)) • x₀ + (1 / (1 + t)) • g t = y := by
    dsimp [g]
    rw [smul_add, smul_smul, smul_sub]
    have h1 : (1 / (1 + t)) * t = t / (1 + t) := by ring
    have h2 : (1 / (1 + t)) + (t / (1 + t)) = 1 := by field_simp
    rw [h1]
    calc
      (t / (1 + t)) • x₀ + ((1 / (1 + t)) • y + ((t / (1 + t)) • y - (t / (1 + t)) • x₀)) =
          ((1 / (1 + t)) • y + (t / (1 + t)) • y) := by abel
      _ = ((1 / (1 + t)) + (t / (1 + t))) • y := (add_smul _ _ y).symm
      _ = y := by rw [h2, one_smul]
  rw [heq, hopen.interior_eq] at hcomb
  exact hcomb

end InteriorClosure

/-! ### John's Rigid Orthotope Sandwich Theorem -/

section OrthotopeSandwich

/-- **John's rigid orthotope sandwich theorem (compact form).** Every compact convex body `K` with
nonempty interior in `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) admits an affine Euclidean isometry `e`
and strictly positive semi-axes `a : Fin n → ℝ` such that
`orthotopeClosed (fun i ↦ a i / √n) ⊆ e '' K ⊆ orthotopeClosed (fun i ↦ a i * n)`. -/
theorem exists_affineIsometryEquiv_orthotopeClosed_sandwich {n : ℕ} (hn : 1 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK_conv : Convex ℝ K) (hK_comp : IsCompact K)
    (hK_int : (interior K).Nonempty) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
      orthotopeClosed (fun i ↦ a i / Real.sqrt n) ⊆ e '' K ∧
      e '' K ⊆ orthotopeClosed (fun i ↦ a i * (n : ℝ)) := by
  have hn_lt : 0 < n := hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn_lt
  have hsqrt_pos : 0 < Real.sqrt n := Real.sqrt_pos.2 hn_pos
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    ⟨⟨0, EuclideanSpace.single ⟨0, hn_lt⟩ 1, fun h ↦ by
      have := congrFun (congrArg WithLp.ofLp h) ⟨0, hn_lt⟩
      norm_num at this⟩⟩
  obtain ⟨e₀, hball, houter, _⟩ := exists_affineEquiv_john_ellipsoid hK_conv hK_comp hK_int
  rw [finrank_euclideanSpace_fin] at houter
  set c : EuclideanSpace ℝ (Fin n) := e₀.symm 0
  set L : EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) := e₀.linear
  have he₀_apply : ∀ x : EuclideanSpace ℝ (Fin n), e₀ x = L (x - c) := fun x ↦ by
    have hvsub := (e₀.toAffineMap.linear_apply_vsub x c).symm
    have hc0 : e₀ c = 0 := e₀.apply_symm_apply 0
    simpa [L, hc0, vsub_eq_sub] using hvsub
  set Q : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    LinearMap.adjoint L.toLinearMap ∘ₗ L.toLinearMap
  have hQ_inner : ∀ x y : EuclideanSpace ℝ (Fin n), ⟪Q x, y⟫_ℝ = ⟪L x, L y⟫_ℝ := fun x y ↦ by
    simp [Q, LinearMap.adjoint_inner_left]
  have hQ : Q.IsSymmetric := fun x y ↦ by
    rw [hQ_inner, LinearMap.comp_apply, LinearMap.adjoint_inner_right]
    rfl
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := finrank_euclideanSpace_fin
  set b : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) := hQ.eigenvectorBasis hfin
  set μ : Fin n → ℝ := hQ.eigenvalues hfin
  have hμ_pos : ∀ i : Fin n, 0 < μ i := fun i ↦ by
    have hb_norm : ‖b i‖ = 1 := b.orthonormal.1 i
    have hb_ne : b i ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hb_norm
      norm_num at hb_norm
    have hLb_ne : L (b i) ≠ 0 := L.map_ne_zero_iff.2 hb_ne
    have hLb_pos : 0 < ‖L (b i)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hLb_ne)
    have hμ_eq : ‖L (b i)‖ ^ 2 = μ i := by
      calc
        ‖L (b i)‖ ^ 2 = ⟪L (b i), L (b i)⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Q (b i), b i⟫_ℝ := (hQ_inner (b i) (b i)).symm
        _ = ⟪μ i • b i, b i⟫_ℝ := by
          rw [hQ.apply_eigenvectorBasis hfin i]
          rfl
        _ = μ i * ⟪b i, b i⟫_ℝ := real_inner_smul_left _ _ _
        _ = μ i * ‖b i‖ ^ 2 := by rw [real_inner_self_eq_norm_sq]
        _ = μ i := by rw [hb_norm, one_pow, mul_one]
    exact hμ_eq ▸ hLb_pos
  set a : Fin n → ℝ := fun i ↦ (Real.sqrt (μ i))⁻¹
  have ha_pos : ∀ i : Fin n, 0 < a i := fun i ↦ inv_pos.2 (Real.sqrt_pos.2 (hμ_pos i))
  set U : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) := b.repr
  set e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin n)) (-c)).trans
      U.toAffineIsometryEquiv
  have he_apply : ∀ x : EuclideanSpace ℝ (Fin n), e x = U (x - c) := fun x ↦ by
    simp [e, sub_eq_neg_add]
  have hnorm_sq : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖e₀ x‖ ^ 2 = ∑ i : Fin n, (e x i / a i) ^ 2 := fun x ↦ by
    set v : EuclideanSpace ℝ (Fin n) := x - c
    have hv_norm : ‖e₀ x‖ ^ 2 = ⟪U v, U (Q v)⟫_ℝ := by
      calc
        ‖e₀ x‖ ^ 2 = ‖L v‖ ^ 2 := by rw [he₀_apply]
        _ = ⟪L v, L v⟫_ℝ := (real_inner_self_eq_norm_sq _).symm
        _ = ⟪Q v, v⟫_ℝ := (hQ_inner v v).symm
        _ = ⟪v, Q v⟫_ℝ := real_inner_comm _ _
        _ = ⟪U v, U (Q v)⟫_ℝ := (U.inner_map_map v (Q v)).symm
    rw [hv_norm, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hQi : U (Q v) i = μ i * U v i := hQ.eigenvectorBasis_apply_self_apply hfin v i
    have hUvi : U v i = e x i := by rw [he_apply]
    have ha_sq : (a i)⁻¹ ^ 2 = μ i := by
      simp [a, Real.sq_sqrt (hμ_pos i).le]
    rw [hQi, hUvi, div_eq_mul_inv, mul_pow, ha_sq]
    ring
  refine ⟨e, a, ha_pos, ?_, ?_⟩
  · intro z hz
    set x : EuclideanSpace ℝ (Fin n) := e.symm z
    have hex : e x = z := e.apply_symm_apply z
    have hsq_le : ‖e₀ x‖ ^ 2 ≤ 1 := by
      rw [hnorm_sq x, hex]
      calc
        ∑ i : Fin n, (z i / a i) ^ 2 ≤ ∑ _i : Fin n, (1 / (n : ℝ)) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hzi : |z i| ≤ a i / Real.sqrt n := hz i
          have hdiv : |z i / a i| ≤ 1 / Real.sqrt n := by
            rw [abs_div, abs_of_pos (ha_pos i), div_le_iff₀ (ha_pos i)]
            calc
              |z i| ≤ a i / Real.sqrt n := hzi
              _ = 1 / Real.sqrt n * a i := by ring
          calc
            (z i / a i) ^ 2 = |z i / a i| ^ 2 := (sq_abs _).symm
            _ ≤ (1 / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hdiv 2
            _ = 1 / (n : ℝ) := by
              rw [div_pow, one_pow, Real.sq_sqrt hn_pos.le]
        _ = 1 := by
          simp [hn_pos.ne']
    have he₀_mem : e₀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 := by
      rw [mem_closedBall_zero_iff]
      nlinarith [norm_nonneg (e₀ x)]
    obtain ⟨y, hyK, hy_eq⟩ := hball he₀_mem
    have hyx : y = x := e₀.injective hy_eq
    exact ⟨x, hyx ▸ hyK, hex⟩
  · rintro z ⟨x, hxK, rfl⟩
    rw [mem_orthotopeClosed_iff]
    intro i
    have he₀_le : ‖e₀ x‖ ≤ (n : ℝ) := mem_closedBall_zero_iff.1 (houter ⟨x, hxK, rfl⟩)
    have hterm_le : (|e x i| / a i) ^ 2 ≤ (n : ℝ) ^ 2 := by
      calc
        (|e x i| / a i) ^ 2 = |e x i / a i| ^ 2 := by
          rw [abs_div, abs_of_pos (ha_pos i)]
        _ = (e x i / a i) ^ 2 := sq_abs _
        _ ≤ ∑ j : Fin n, (e x j / a j) ^ 2 :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (e x j / a j) ^ 2)
            (fun j _ ↦ sq_nonneg _) (Finset.mem_univ i)
        _ = ‖e₀ x‖ ^ 2 := (hnorm_sq x).symm
        _ ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) he₀_le 2
    have hdiv_le : |e x i| / a i ≤ (n : ℝ) := by
      nlinarith [div_nonneg (abs_nonneg (e x i)) (ha_pos i).le, hn_pos]
    have hmul_le : |e x i| ≤ (n : ℝ) * a i := (div_le_iff₀ (ha_pos i)).1 hdiv_le
    linarith

/-- **John's rigid orthotope sandwich theorem (open-domain form).** Every nonempty, bounded, open
convex domain `Ω : Opens (EuclideanSpace ℝ (Fin n))` (`1 ≤ n`) admits an affine Euclidean isometry
`e` and strictly positive semi-axes `a : Fin n → ℝ` such that
`orthotopeOpen (fun i ↦ a i / √n) ≤ TauCeti.PDE.mapOpen e Ω` and
`TauCeti.PDE.mapOpen e Ω ≤ orthotopeOpen (fun i ↦ a i * n)`. -/
theorem exists_affineIsometryEquiv_orthotopeOpen_sandwich {n : ℕ} (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hconv : Convex ℝ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    ∃ (e : EuclideanSpace ℝ (Fin n) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin n)) (a : Fin n → ℝ),
      (∀ i, 0 < a i) ∧
      orthotopeOpen (fun i ↦ a i / Real.sqrt n) ≤ TauCeti.PDE.mapOpen e Ω ∧
      TauCeti.PDE.mapOpen e Ω ≤ orthotopeOpen (fun i ↦ a i * (n : ℝ)) := by
  set K : Set (EuclideanSpace ℝ (Fin n)) := closure (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hK_conv : Convex ℝ K := hconv.closure
  have hK_comp : IsCompact K := hb.isCompact_closure
  have hΩ_sub_int : (Ω : Set (EuclideanSpace ℝ (Fin n))) ⊆ interior K :=
    interior_maximal subset_closure Ω.isOpen
  have hK_int : (interior K).Nonempty := hne.mono hΩ_sub_int
  obtain ⟨e, a, ha, hinner, houter⟩ :=
    exists_affineIsometryEquiv_orthotopeClosed_sandwich hn hK_conv hK_comp hK_int
  refine ⟨e, a, ha, ?_, ?_⟩
  · rw [← SetLike.coe_subset_coe]
    calc
      (orthotopeOpen (fun i ↦ a i / Real.sqrt n) : Set (EuclideanSpace ℝ (Fin n))) =
          interior (orthotopeClosed (fun i ↦ a i / Real.sqrt n)) :=
        (interior_orthotopeClosed _).symm
      _ ⊆ interior (e '' K) := interior_mono hinner
      _ = e '' interior K := (e.toHomeomorph.image_interior K).symm
      _ = e '' (Ω : Set (EuclideanSpace ℝ (Fin n))) := by
        rw [interior_closure_eq_of_isOpen hconv Ω.isOpen]
      _ = (TauCeti.PDE.mapOpen e Ω : Set (EuclideanSpace ℝ (Fin n))) :=
        (TauCeti.PDE.coe_mapOpen e Ω).symm
  · rw [← SetLike.coe_subset_coe, ← interior_orthotopeClosed]
    refine interior_maximal ?_ (TauCeti.PDE.mapOpen e Ω).isOpen
    rw [TauCeti.PDE.coe_mapOpen]
    exact (Set.image_mono subset_closure).trans houter

end OrthotopeSandwich

end Convex

end
