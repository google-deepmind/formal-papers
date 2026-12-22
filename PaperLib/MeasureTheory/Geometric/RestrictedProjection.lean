module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.RestrictedProjectionCovering
import PaperLib.MeasureTheory.Geometric.RestrictedProjectionDecoupling
import Mathlib.MeasureTheory.Group.Measure

/-!
# Käenmäki–Orponen–Venieri Restricted Projection Theorem in ℝ³

This module formalizes orthogonal projections onto lines in real inner product spaces, the
non-planar cone curve $\gamma(\theta) = \frac{1}{\sqrt{2}}(\cos\theta, \sin\theta, 1)$ in
`EuclideanSpace ℝ (Fin 3)`, unconditional Hausdorff dimension upper bounds, nontrivial base cases,
sharpness counterexamples, and the restricted projection theorem of Käenmäki, Orponen, and Venieri
together with its full-line and compact-interval almost-everywhere corollaries:

1. **Canonical line orthogonal projections** (`MeasureTheory.lineOrthoProj`):
   `Submodule.starProjection` onto `Submodule.span ℝ ({v} : Set E)`, together with explicit
   inner-product formulas (`lineOrthoProj_apply`, `lineOrthoProj_apply_unit`), scaling invariance
   (`lineOrthoProj_smul`), `1`-Lipschitz continuity (`lipschitzWith_one_lineOrthoProj`), and
   equivariance under linear isometries (`lineOrthoProj_map_isometry`).
2. **Käenmäki–Orponen–Venieri cone curve** (`MeasureTheory.kovConeCurve`):
   coordinate evaluation, unit norm (`norm_kovConeCurve`), $2\pi$-periodicity
   (`kovConeCurve_periodic`), and continuity (`continuous_kovConeCurve`).
3. **Unconditional bounds, base cases, and sharpness witnesses**:
   `dimH_lineOrthoProj_image_le` ($\dim_{\mathrm{H}}(\pi_v(s)) \le \min(\dim_{\mathrm{H}} s, 1)$),
   `dimH_lineOrthoProj_image_eq_zero_of_dimH_eq_zero`, the $z$-axis unit segment
   `dimH_lineOrthoProj_kovConeCurve_zAxisUnit` (exact equality for every $\theta \in \mathbb{R}$),
   `not_forall_theta_dimH_lineOrthoProj_kovConeCurve` (showing exceptional $\theta$ can exist),
   and `not_planarCircle_restrictedProjection_ae` (showing the theorem fails for the planar great
   circle $\gamma_0(\theta) = (\cos\theta, \sin\theta, 0)$).
4. **Restricted projection theorem and corollaries** (proved via Frostman–dyadic covering
   reduction, high–low frequency decomposition, Frostman mollifier $L^6$ duality, and
   $\ell^2(L^6(\mathbb{R}^3))$ light-cone decoupling):
   `MeasureTheory.kaenmaki_orponen_venieri_restricted_projection` (Theorem 1.2 of A. Käenmäki,
   T. Orponen, and L. Venieri, *A Marstrand-type restricted projection theorem in ℝ³*,
   Int. Math. Res. Not. IMRN 2023 (2023), no. 1, 795–831) on $[0, 2\pi)$, together with its
   extensions to all of $\mathbb{R}$ and arbitrary compact intervals $[u, v]$.

## Main declarations

- `MeasureTheory.lineOrthoProj`, `MeasureTheory.lineOrthoProj_def`,
  `MeasureTheory.lineOrthoProj_zero`, `MeasureTheory.lineOrthoProj_apply`,
  `MeasureTheory.lineOrthoProj_apply_unit`, `MeasureTheory.lineOrthoProj_apply_mem_span`,
  `MeasureTheory.lineOrthoProj_apply_eq_zero_of_inner_eq_zero`, `MeasureTheory.lineOrthoProj_smul`,
  `MeasureTheory.lipschitzWith_one_lineOrthoProj`, `MeasureTheory.lineOrthoProj_map_isometry`
- `MeasureTheory.kovConeCurve`, `MeasureTheory.kovConeCurve_def`,
  `MeasureTheory.kovConeCurve_apply`, `MeasureTheory.kovConeCurve_apply_zero`,
  `MeasureTheory.kovConeCurve_apply_one`, `MeasureTheory.kovConeCurve_apply_two`,
  `MeasureTheory.norm_kovConeCurve`, `MeasureTheory.kovConeCurve_ne_zero`,
  `MeasureTheory.kovConeCurve_periodic`, `MeasureTheory.continuous_kovConeCurve`
- `MeasureTheory.dimH_lineOrthoProj_image_le`,
  `MeasureTheory.dimH_lineOrthoProj_image_eq_zero_of_dimH_eq_zero`,
  `MeasureTheory.dimH_lineOrthoProj_kovConeCurve_zAxisUnit`,
  `MeasureTheory.not_forall_theta_dimH_lineOrthoProj_kovConeCurve`,
  `MeasureTheory.not_planarCircle_restrictedProjection_ae`
- `MeasureTheory.kaenmaki_orponen_venieri_restricted_projection`,
  `MeasureTheory.kaenmaki_orponen_venieri_restricted_projection_ae`,
  `MeasureTheory.kaenmaki_orponen_venieri_restricted_projection_ae_Icc`

## References

* Jiayin Liu, *On the dimension of Kakeya sets in the first Heisenberg group*, arXiv:2106.11937
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Set
open scoped ENNReal NNReal

namespace MeasureTheory

/-! ### 1. Canonical orthogonal projection onto a line -/

section LineOrthoProj

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- Orthogonal projection onto the line spanned by `v` in a real inner product space `E`,
defined via `Submodule.starProjection` onto `Submodule.span ℝ ({v} : Set E)`. -/
@[expose] noncomputable def lineOrthoProj (v : E) : E →L[ℝ] E :=
  (Submodule.span ℝ ({v} : Set E)).starProjection

/-- Definitional unfolding of `MeasureTheory.lineOrthoProj`. -/
theorem lineOrthoProj_def (v : E) :
    lineOrthoProj v = (Submodule.span ℝ ({v} : Set E)).starProjection :=
  rfl

/-- Orthogonal projection onto the span of `0` is the zero operator. -/
@[simp]
theorem lineOrthoProj_zero : lineOrthoProj (0 : E) = 0 := by
  ext x
  rw [lineOrthoProj_def, Submodule.starProjection_singleton]
  simp

/-- Explicit inner-product formula for `MeasureTheory.lineOrthoProj v` when `v ≠ 0`. -/
theorem lineOrthoProj_apply {v : E} (hv : v ≠ 0) (x : E) :
    lineOrthoProj v x = (inner ℝ v x / ‖v‖ ^ 2) • v := by
  have hv_sq : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hsmul := Submodule.smul_starProjection_singleton ℝ (v := v) x
  rw [← lineOrthoProj_def] at hsmul
  have key : (‖v‖ ^ 2)⁻¹ • (‖v‖ ^ 2 • lineOrthoProj v x) =
      (‖v‖ ^ 2)⁻¹ • (inner ℝ v x • v) := congrArg ((‖v‖ ^ 2)⁻¹ • ·) hsmul
  rwa [smul_smul, inv_mul_cancel₀ hv_sq, one_smul, smul_smul,
    inv_mul_eq_div] at key

/-- Explicit inner-product formula for `MeasureTheory.lineOrthoProj v` on unit vectors. -/
theorem lineOrthoProj_apply_unit {v : E} (hv : ‖v‖ = 1) (x : E) :
    lineOrthoProj v x = inner ℝ v x • v := by
  rw [lineOrthoProj_def]
  exact Submodule.starProjection_unit_singleton ℝ hv x

/-- Every vector in the range of `MeasureTheory.lineOrthoProj v` lies in `Submodule.span ℝ {v}`. -/
theorem lineOrthoProj_apply_mem_span (v x : E) :
    lineOrthoProj v x ∈ Submodule.span ℝ ({v} : Set E) := by
  rw [lineOrthoProj_def]
  exact Submodule.starProjection_apply_mem _ x

/-- If `x` is orthogonal to `v`, then `MeasureTheory.lineOrthoProj v x = 0`. -/
theorem lineOrthoProj_apply_eq_zero_of_inner_eq_zero {v x : E} (h : inner ℝ v x = 0) :
    lineOrthoProj v x = 0 := by
  rw [lineOrthoProj_def, Submodule.starProjection_singleton, h, zero_div, zero_smul]

/-- Scaling the direction vector by a nonzero scalar preserves `MeasureTheory.lineOrthoProj`. -/
@[simp]
theorem lineOrthoProj_smul {c : ℝ} (hc : c ≠ 0) (v : E) :
    lineOrthoProj (c • v) = lineOrthoProj v := by
  ext x
  by_cases hv : v = 0
  · subst hv
    simp
  · have hcv : c • v ≠ 0 := smul_ne_zero hc hv
    have hv_norm : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    rw [lineOrthoProj_apply hcv, lineOrthoProj_apply hv, inner_smul_left, RCLike.conj_to_real,
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, smul_smul]
    congr 1
    field_simp [hc, hv_norm]

/-- `MeasureTheory.lineOrthoProj v` is `1`-Lipschitz for every vector `v`. -/
theorem lipschitzWith_one_lineOrthoProj (v : E) : LipschitzWith 1 (lineOrthoProj v) := by
  rw [lineOrthoProj_def]
  exact Submodule.lipschitzWith_starProjection _

/-- Linear isometries intertwine `MeasureTheory.lineOrthoProj`. -/
theorem lineOrthoProj_map_isometry (L : E ≃ₗᵢ[ℝ] F) (v x : E) :
    L (lineOrthoProj v x) = lineOrthoProj (L v) (L x) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hLv : L v ≠ 0 := fun h ↦ hv (L.injective (h.trans (map_zero L).symm))
    rw [lineOrthoProj_apply hv, lineOrthoProj_apply hLv, map_smul, L.inner_map_map, L.norm_map]

end LineOrthoProj

/-! ### 2. Käenmäki–Orponen–Venieri cone curve in ℝ³ -/

section ConeCurve

/-- The Käenmäki–Orponen–Venieri non-planar cone curve
$\gamma(\theta) = \frac{1}{\sqrt{2}}(\cos\theta, \sin\theta, 1)$ in
`EuclideanSpace ℝ (Fin 3)`. -/
@[expose] noncomputable def kovConeCurve (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦
    match i with
    | 0 => Real.cos θ / √2
    | 1 => Real.sin θ / √2
    | 2 => 1 / √2)

/-- Definitional unfolding of `MeasureTheory.kovConeCurve`. -/
theorem kovConeCurve_def (θ : ℝ) :
    kovConeCurve θ =
      WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => Real.cos θ / √2
        | 1 => Real.sin θ / √2
        | 2 => 1 / √2) :=
  rfl

/-- Coordinate expression for `MeasureTheory.kovConeCurve θ i`. -/
theorem kovConeCurve_apply (θ : ℝ) (i : Fin 3) :
    kovConeCurve θ i =
      match i with
      | 0 => Real.cos θ / √2
      | 1 => Real.sin θ / √2
      | 2 => 1 / √2 :=
  rfl

/-- Zeroth coordinate of `MeasureTheory.kovConeCurve θ`. -/
@[simp]
theorem kovConeCurve_apply_zero (θ : ℝ) : kovConeCurve θ 0 = Real.cos θ / √2 :=
  rfl

/-- First coordinate of `MeasureTheory.kovConeCurve θ`. -/
@[simp]
theorem kovConeCurve_apply_one (θ : ℝ) : kovConeCurve θ 1 = Real.sin θ / √2 :=
  rfl

/-- Second coordinate of `MeasureTheory.kovConeCurve θ`. -/
@[simp]
theorem kovConeCurve_apply_two (θ : ℝ) : kovConeCurve θ 2 = 1 / √2 :=
  rfl

/-- `MeasureTheory.kovConeCurve θ` lies on the unit sphere in `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem norm_kovConeCurve (θ : ℝ) : ‖kovConeCurve θ‖ = 1 := by
  have hsq : ‖kovConeCurve θ‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs, kovConeCurve_apply_zero, kovConeCurve_apply_one,
      kovConeCurve_apply_two, div_pow, Real.sq_sqrt zero_le_two, one_pow]
    have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    linarith
  nlinarith [norm_nonneg (kovConeCurve θ)]

/-- `MeasureTheory.kovConeCurve θ` is nonzero for every `θ : ℝ`. -/
theorem kovConeCurve_ne_zero (θ : ℝ) : kovConeCurve θ ≠ 0 := by
  intro h
  have hnorm := norm_kovConeCurve θ
  rw [h, norm_zero] at hnorm
  exact zero_ne_one hnorm

/-- `MeasureTheory.kovConeCurve` is `2 * Real.pi`-periodic. -/
theorem kovConeCurve_periodic (θ : ℝ) : kovConeCurve (θ + 2 * Real.pi) = kovConeCurve θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- `MeasureTheory.kovConeCurve` is continuous on `ℝ`. -/
theorem continuous_kovConeCurve : Continuous kovConeCurve := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact Real.continuous_cos.div_const √2
  · exact Real.continuous_sin.div_const √2
  · exact continuous_const

end ConeCurve

/-! ### 3. Unconditional upper bounds, base cases, and sharpness counterexamples -/

section Unconditional

private lemma dimH_Icc_zero_one : dimH (Set.Icc (0 : ℝ) 1) = 1 := by
  rw [← segment_eq_Icc (zero_le_one' ℝ)]
  exact Real.dimH_segment zero_ne_one

private lemma isClosed_coordSlice_Icc {i₀ i₁ i₂ : Fin 3} :
    IsClosed {x : EuclideanSpace ℝ (Fin 3) |
      x i₀ ∈ Set.Icc (0 : ℝ) 1 ∧ x i₁ = 0 ∧ x i₂ = 0} := by
  have heq :
      {x : EuclideanSpace ℝ (Fin 3) | x i₀ ∈ Set.Icc (0 : ℝ) 1 ∧ x i₁ = 0 ∧ x i₂ = 0} =
        ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i₀) ⁻¹' Set.Icc (0 : ℝ) 1) ∩
          ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i₁) ⁻¹' {0}) ∩
            ((fun x : EuclideanSpace ℝ (Fin 3) ↦ x i₂) ⁻¹' {0}) := by
    ext x
    simp [Set.mem_Icc, Set.mem_singleton_iff, and_assoc]
  rw [heq]
  exact ((isClosed_Icc.preimage (PiLp.continuous_apply 2 _ i₀)).inter
    (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i₁))).inter
      (isClosed_singleton.preimage (PiLp.continuous_apply 2 _ i₂))

private lemma zAxisUnit_measurable_dimH :
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ∈ Set.Icc (0 : ℝ) 1}
    MeasurableSet K ∧ dimH K = 1 := by
  intro K
  have hK_eq : K = {x : EuclideanSpace ℝ (Fin 3) |
      x 2 ∈ Set.Icc (0 : ℝ) 1 ∧ x 0 = 0 ∧ x 1 = 0} := by
    ext x
    simp only [K, Set.mem_ofPred_eq]
    tauto
  have hclosed : IsClosed K := by
    rw [hK_eq]
    exact isClosed_coordSlice_Icc
  let emb : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | 0 => 0
      | 1 => 0
      | 2 => t)
  have hemb_iso : Isometry emb := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖emb t₁ - emb t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [emb, Real.norm_eq_abs]
    nlinarith [norm_nonneg (emb t₁ - emb t₂), abs_nonneg (t₁ - t₂)]
  have hemb_img : emb '' Set.Icc (0 : ℝ) 1 = K := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, K]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨rfl, rfl, ht⟩
    · rintro ⟨hx0, hx1, hx2⟩
      refine ⟨x 2, hx2, ?_⟩
      ext i
      fin_cases i
      · exact hx0.symm
      · exact hx1.symm
      · rfl
  refine ⟨hclosed.measurableSet, ?_⟩
  rw [← hemb_img, hemb_iso.dimH_image, dimH_Icc_zero_one]

/-- **Universal Hausdorff dimension upper bound for line projections**: in any real inner product
space `E`, orthogonal projection onto any line satisfies
$\dim_{\mathrm{H}}(\pi_v(s)) \le \min(\dim_{\mathrm{H}} s, 1)$. -/
theorem dimH_lineOrthoProj_image_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (s : Set E) :
    dimH (lineOrthoProj v '' s) ≤ min (dimH s) 1 := by
  refine le_min ((lipschitzWith_one_lineOrthoProj v).dimH_image_le s) ?_
  let φ : ℝ → E := fun t ↦ t • v
  have hlip : LipschitzWith ‖v‖₊ φ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq, ← sub_smul, norm_smul, Real.norm_eq_abs, mul_comm]
    rfl
  have hsub : lineOrthoProj v '' s ⊆ Set.range φ := by
    rintro y ⟨x, _, rfl⟩
    have hmem : lineOrthoProj v x ∈ Submodule.span ℝ ({v} : Set E) :=
      lineOrthoProj_apply_mem_span v x
    rcases Submodule.mem_span_singleton.mp hmem with ⟨t, ht⟩
    exact ⟨t, ht⟩
  calc dimH (lineOrthoProj v '' s)
      ≤ dimH (Set.range φ) := dimH_mono hsub
    _ ≤ dimH (Set.univ : Set ℝ) := hlip.dimH_range_le
    _ = 1 := Real.dimH_univ

/-- **Zero-dimensional base case**: if $\dim_{\mathrm{H}} s = 0$, then
$\dim_{\mathrm{H}}(\pi_v(s)) = \min(\dim_{\mathrm{H}} s, 1) = 0$ for every direction `v`. -/
theorem dimH_lineOrthoProj_image_eq_zero_of_dimH_eq_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (v : E) {s : Set E} (hs : dimH s = 0) :
    dimH (lineOrthoProj v '' s) = min (dimH s) 1 := by
  have hle := dimH_lineOrthoProj_image_le v s
  rw [hs, min_eq_left zero_le_one] at hle ⊢
  exact nonpos_iff_eq_zero.mp hle

/-- **Nontrivial base case ($z$-axis unit segment)**: for
$K = \{0\} \times \{0\} \times [0, 1] \subseteq \mathbb{R}^3$, $K$ is Borel measurable with
$\dim_{\mathrm{H}} K = 1$, and
$\dim_{\mathrm{H}}(\pi_{\gamma(\theta)}(K)) = \min(\dim_{\mathrm{H}} K, 1)$
holds for **every** $\theta \in \mathbb{R}$ without exception. -/
theorem dimH_lineOrthoProj_kovConeCurve_zAxisUnit :
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ∈ Set.Icc (0 : ℝ) 1}
    MeasurableSet K ∧ dimH K = 1 ∧
      ∀ θ : ℝ, dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1 := by
  intro K
  obtain ⟨hmeas, hdim⟩ := zAxisUnit_measurable_dimH
  refine ⟨hmeas, hdim, fun θ ↦ ?_⟩
  have hupper : dimH (lineOrthoProj (kovConeCurve θ) '' K) ≤ min (dimH K) 1 :=
    dimH_lineOrthoProj_image_le (kovConeCurve θ) K
  let ψ : EuclideanSpace ℝ (Fin 3) → ℝ := fun y ↦ 2 * y 2
  have hlip : LipschitzWith 2 ψ := by
    refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    have hmul : 2 * y₁ 2 - 2 * y₂ 2 = 2 * (y₁ - y₂) 2 := by
      change 2 * y₁ 2 - 2 * y₂ 2 = 2 * (y₁ 2 - y₂ 2)
      ring
    rw [hmul, abs_mul, abs_of_pos zero_lt_two]
    have hcoord : |(y₁ - y₂) 2| ≤ ‖y₁ - y₂‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (y₁ - y₂) 2
    exact mul_le_mul_of_nonneg_left hcoord zero_le_two
  have hcover : Set.Icc (0 : ℝ) 1 ⊆ ψ '' (lineOrthoProj (kovConeCurve θ) '' K) := by
    intro t ht
    let x : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => 0
        | 1 => 0
        | 2 => t)
    have hxK : x ∈ K := ⟨rfl, rfl, ht⟩
    have hinner : inner ℝ (kovConeCurve θ) x = t / √2 := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [x, kovConeCurve_apply_two, div_eq_mul_inv]
    have hproj : lineOrthoProj (kovConeCurve θ) x = (t / √2) • kovConeCurve θ := by
      rw [lineOrthoProj_apply_unit (norm_kovConeCurve θ) x, hinner]
    refine ⟨lineOrthoProj (kovConeCurve θ) x, ⟨x, hxK, rfl⟩, ?_⟩
    simp only [ψ, hproj, PiLp.smul_apply, smul_eq_mul, kovConeCurve_apply_two]
    have hsq2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
    calc 2 * (t / √2 * (1 / √2))
        = 2 * (t / (√2 * √2)) := by ring
      _ = 2 * (t / 2) := by rw [hsq2]
      _ = t := by ring
  have hlower : min (dimH K) 1 ≤ dimH (lineOrthoProj (kovConeCurve θ) '' K) := by
    rw [hdim, min_self]
    calc (1 : ℝ≥0∞) = dimH (Set.Icc (0 : ℝ) 1) := dimH_Icc_zero_one.symm
      _ ≤ dimH (ψ '' (lineOrthoProj (kovConeCurve θ) '' K)) := dimH_mono hcover
      _ ≤ dimH (lineOrthoProj (kovConeCurve θ) '' K) := hlip.dimH_image_le _
  exact le_antisymm hupper hlower

/-- **Sharpness of "almost every `θ`"** for `kovConeCurve`: the $x$-axis unit segment
$K = [0, 1] \times \{0\} \times \{0\}$ is Borel measurable with $\dim_{\mathrm{H}} K = 1$, yet
$\pi_{\gamma(\pi/2)}(K) = \{0\}$ has dimension $0$, so the equality fails at $\theta = \pi / 2$. -/
theorem not_forall_theta_dimH_lineOrthoProj_kovConeCurve :
    let K : Set (EuclideanSpace ℝ (Fin 3)) :=
      {x | x 0 ∈ Set.Icc (0 : ℝ) 1 ∧ x 1 = 0 ∧ x 2 = 0}
    MeasurableSet K ∧ dimH K = 1 ∧
      dimH (lineOrthoProj (kovConeCurve (Real.pi / 2)) '' K) = 0 ∧
      ¬ (∀ θ : ℝ, dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1) := by
  intro K
  have hclosed : IsClosed K := isClosed_coordSlice_Icc
  let emb : ℝ → EuclideanSpace ℝ (Fin 3) := fun t ↦
    WithLp.toLp 2 (fun i : Fin 3 ↦
      match i with
      | 0 => t
      | 1 => 0
      | 2 => 0)
  have hemb_iso : Isometry emb := by
    refine Isometry.of_dist_eq fun t₁ t₂ ↦ ?_
    rw [dist_eq_norm, Real.dist_eq]
    have hsq : ‖emb t₁ - emb t₂‖ ^ 2 = |t₁ - t₂| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [emb, Real.norm_eq_abs]
    nlinarith [norm_nonneg (emb t₁ - emb t₂), abs_nonneg (t₁ - t₂)]
  have hemb_img : emb '' Set.Icc (0 : ℝ) 1 = K := by
    ext x
    simp only [Set.mem_image, Set.mem_Icc, Set.mem_ofPred_eq, K]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ⟨ht, rfl, rfl⟩
    · rintro ⟨hx0, hx1, hx2⟩
      refine ⟨x 0, hx0, ?_⟩
      ext i
      fin_cases i
      · rfl
      · exact hx1.symm
      · exact hx2.symm
  have hdim : dimH K = 1 := by
    rw [← hemb_img, hemb_iso.dimH_image, dimH_Icc_zero_one]
  have hproj_sub :
      lineOrthoProj (kovConeCurve (Real.pi / 2)) '' K ⊆ {(0 : EuclideanSpace ℝ (Fin 3))} := by
    rintro y ⟨x, hxK, rfl⟩
    rw [Set.mem_singleton_iff]
    apply lineOrthoProj_apply_eq_zero_of_inner_eq_zero
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [kovConeCurve_apply_zero, Real.cos_pi_div_two, hxK.2.1, hxK.2.2]
  have hdim0 : dimH (lineOrthoProj (kovConeCurve (Real.pi / 2)) '' K) = 0 :=
    nonpos_iff_eq_zero.mp ((dimH_mono hproj_sub).trans_eq (dimH_singleton 0))
  refine ⟨hclosed.measurableSet, hdim, hdim0, fun hAll ↦ ?_⟩
  have hpi := hAll (Real.pi / 2)
  rw [hdim0, hdim, min_self] at hpi
  exact zero_ne_one hpi

/-- **Sharpness of the non-planar curve hypothesis**: for the planar great circle
$\gamma_0(\theta) = (\cos\theta, \sin\theta, 0)$, the $z$-axis unit segment
$K = \{0\} \times \{0\} \times [0, 1]$ has $\dim_{\mathrm{H}} K = 1$ yet
$\dim_{\mathrm{H}}(\pi_{\gamma_0(\theta)}(K)) = 0 \ne 1$ for **every** $\theta \in \mathbb{R}$. -/
theorem not_planarCircle_restrictedProjection_ae :
    let γ₀ : ℝ → EuclideanSpace ℝ (Fin 3) := fun θ ↦
      WithLp.toLp 2 (fun i : Fin 3 ↦
        match i with
        | 0 => Real.cos θ
        | 1 => Real.sin θ
        | 2 => 0)
    ∃ K : Set (EuclideanSpace ℝ (Fin 3)),
      MeasurableSet K ∧ dimH K = 1 ∧
        ∀ θ : ℝ, dimH (lineOrthoProj (γ₀ θ) '' K) ≠ min (dimH K) 1 := by
  intro γ₀
  let K : Set (EuclideanSpace ℝ (Fin 3)) :=
    {x | x 0 = 0 ∧ x 1 = 0 ∧ x 2 ∈ Set.Icc (0 : ℝ) 1}
  obtain ⟨hmeas, hdim⟩ := zAxisUnit_measurable_dimH
  refine ⟨K, hmeas, hdim, fun θ ↦ ?_⟩
  have hproj_sub : lineOrthoProj (γ₀ θ) '' K ⊆ {(0 : EuclideanSpace ℝ (Fin 3))} := by
    rintro y ⟨x, hxK, rfl⟩
    rw [Set.mem_singleton_iff]
    apply lineOrthoProj_apply_eq_zero_of_inner_eq_zero
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    have h0 : x 0 = 0 := hxK.1
    have h1 : x 1 = 0 := hxK.2.1
    have hγ2 : γ₀ θ 2 = 0 := rfl
    simp [h0, h1, hγ2]
  have hdim0 : dimH (lineOrthoProj (γ₀ θ) '' K) = 0 :=
    nonpos_iff_eq_zero.mp ((dimH_mono hproj_sub).trans_eq (dimH_singleton 0))
  rw [hdim0, hdim, min_self]
  exact zero_ne_one

end Unconditional

/-! ### 4. Käenmäki–Orponen–Venieri restricted projection theorem and corollaries -/

section RestrictedProjectionTheorem

/-- **Käenmäki–Orponen–Venieri restricted projection theorem**: for every Borel set
$K \subseteq \mathbb{R}^3$ (`MeasurableSet K`) and Lebesgue-almost every $\theta \in [0, 2\pi)$,
the orthogonal projection of $K$ onto the line spanned by
`kovConeCurve θ` $= \frac{1}{\sqrt{2}}(\cos\theta, \sin\theta, 1)$ satisfies
$\dim_{\mathrm{H}}(\pi_{\gamma(\theta)}(K)) = \min(\dim_{\mathrm{H}} K, 1)$.

Proved via Frostman–dyadic covering reduction, high–low Littlewood–Paley frequency decomposition,
Frostman mollifier $L^6$ duality, and $\ell^2(L^6(\mathbb{R}^3))$ light-cone decoupling.

Reference:
- A. Käenmäki, T. Orponen, and L. Venieri, *A Marstrand-type restricted projection theorem in
  $\mathbb{R}^3$*, Int. Math. Res. Not. IMRN 2023 (2023), no. 1, 795–831, Theorem 1.2. -/
theorem kaenmaki_orponen_venieri_restricted_projection
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : MeasurableSet K) :
    ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))),
      dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1 := by
  have hγ : ∀ θ : ℝ, kovConeCurve θ 0 = Real.cos θ / √2 ∧
      kovConeCurve θ 1 = Real.sin θ / √2 ∧ kovConeCurve θ 2 = 1 / √2 :=
    fun θ ↦ ⟨kovConeCurve_apply_zero θ, kovConeCurve_apply_one θ, kovConeCurve_apply_two θ⟩
  have hmain := PaperLib.MeasureTheory.ae_dimH_image_lineOrthoProj_eq_of_badProjCoveringSet_bound
    continuous_kovConeCurve norm_kovConeCurve
    (fun ht0 hts hs1 μ _ _ hCF_top hsupp hμ ↦
      PaperLib.MeasureTheory.badProjCoveringSet_kovCone_measure_le hγ ht0 hts hs1 μ hCF_top
        hsupp hμ)
    hK
  filter_upwards [hmain] with θ hθ
  simpa only [lineOrthoProj_def] using hθ

private lemma kovConeCurve_add_int_mul_two_pi (θ : ℝ) (k : ℤ) :
    kovConeCurve (θ + (k : ℝ) * (2 * Real.pi)) = kovConeCurve θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma volume_image_add_right_null {s : Set ℝ} (hs : volume s = 0) (c : ℝ) :
    volume ((fun θ : ℝ ↦ θ + c) '' s) = 0 := by
  obtain ⟨t, hst, htm, ht0⟩ := exists_measurable_superset_of_null hs
  have himg_sub : (fun θ : ℝ ↦ θ + c) '' s ⊆ (fun θ : ℝ ↦ θ + (-c)) ⁻¹' t := by
    rintro _ ⟨θ, hθ, rfl⟩
    simp only [Set.mem_preimage, add_neg_cancel_right]
    exact hst hθ
  have hpre0 : volume ((fun θ : ℝ ↦ θ + (-c)) ⁻¹' t) = 0 := by
    have hmp := measurePreserving_add_right (volume : Measure ℝ) (-c)
    rw [hmp.measure_preimage htm.nullMeasurableSet, ht0]
  exact measure_mono_null himg_sub hpre0

/-- **Full-line Käenmäki–Orponen–Venieri restricted projection theorem**: for every Borel set
$K \subseteq \mathbb{R}^3$,
$\dim_{\mathrm{H}}(\pi_{\gamma(\theta)}(K)) = \min(\dim_{\mathrm{H}} K, 1)$
holds for Lebesgue-almost every $\theta \in \mathbb{R}$. -/
theorem kaenmaki_orponen_venieri_restricted_projection_ae
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : MeasurableSet K) :
    ∀ᵐ θ ∂volume, dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1 := by
  let P : ℝ → Prop := fun θ ↦ dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1
  have hIco : ∀ᵐ θ ∂(volume.restrict (Set.Ico (0 : ℝ) (2 * Real.pi))), P θ :=
    kaenmaki_orponen_venieri_restricted_projection hK
  have hnull_Ico : volume ({θ | ¬ P θ} ∩ Set.Ico (0 : ℝ) (2 * Real.pi)) = 0 := by
    rw [← Measure.restrict_apply' measurableSet_Ico]
    exact ae_iff.mp hIco
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  have hsub : {θ : ℝ | ¬ P θ} ⊆
      ⋃ k : ℤ, (fun θ₀ : ℝ ↦ θ₀ + (k : ℝ) * (2 * Real.pi)) ''
        ({θ | ¬ P θ} ∩ Set.Ico (0 : ℝ) (2 * Real.pi)) := by
    intro θ hθ
    let k : ℤ := ⌊θ / (2 * Real.pi)⌋
    let θ₀ : ℝ := θ - (k : ℝ) * (2 * Real.pi)
    have hk_le : (k : ℝ) ≤ θ / (2 * Real.pi) := Int.floor_le _
    have hlt_k : θ / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
    have hθ₀_ge : 0 ≤ θ₀ := by
      have hmul : (k : ℝ) * (2 * Real.pi) ≤ θ := (le_div_iff₀ h2pi_pos).mp hk_le
      dsimp [θ₀]
      linarith
    have hθ₀_lt : θ₀ < 2 * Real.pi := by
      have hmul : θ < ((k : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi_pos).mp hlt_k
      dsimp [θ₀]
      linarith
    have hθ_eq : θ₀ + (k : ℝ) * (2 * Real.pi) = θ := sub_add_cancel _ _
    have hP_eq : P θ₀ ↔ P θ := by
      simp only [P]
      rw [← hθ_eq, kovConeCurve_add_int_mul_two_pi]
    refine Set.mem_iUnion.mpr ⟨k, θ₀, ⟨fun hP₀ ↦ hθ (hP_eq.mp hP₀), ⟨hθ₀_ge, hθ₀_lt⟩⟩, hθ_eq⟩
  rw [ae_iff]
  exact measure_mono_null hsub
    (measure_iUnion_null fun k ↦ volume_image_add_right_null hnull_Ico _)

/-- **Compact-interval Käenmäki–Orponen–Venieri restricted projection theorem**: for every Borel
set $K \subseteq \mathbb{R}^3$ and every interval $[u, v] \subseteq \mathbb{R}$,
$\dim_{\mathrm{H}}(\pi_{\gamma(\theta)}(K)) = \min(\dim_{\mathrm{H}} K, 1)$ holds for
Lebesgue-almost every $\theta \in [u, v]$. -/
theorem kaenmaki_orponen_venieri_restricted_projection_ae_Icc
    {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : MeasurableSet K) (u v : ℝ) :
    ∀ᵐ θ ∂(volume.restrict (Set.Icc u v)),
      dimH (lineOrthoProj (kovConeCurve θ) '' K) = min (dimH K) 1 :=
  ae_restrict_of_ae (kaenmaki_orponen_venieri_restricted_projection_ae hK)

end RestrictedProjectionTheorem

end MeasureTheory
