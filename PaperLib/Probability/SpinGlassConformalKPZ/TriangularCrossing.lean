module

public import PaperLib.Combinatorics.Grid.TriangularLattice
public import PaperLib.Probability.Percolation.GraphPercolation
public import TauCeti.Analysis.Complex.Conformal.Jordan.Domain

import PaperLib.Probability.Percolation.CorrelationInequality
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Equilateral Triangle Geometry, Eisenstein Voronoi Tiling, and Triangular Crossing Laws

Foundational geometric, combinatorial, and probabilistic definitions and theorems in Lean with
standard axioms for
site percolation on `SimpleGraph.triangularLatticeGraph`, used by Smirnov's Cardy formula.

## Main declarations

* Equilateral triangle geometry: `equilateralTopVertex`, `equilateralTriangle`,
  `norm_lt_one_of_mem_equilateralTriangle`, `isJordanDomain_equilateralTriangle`,
  `closure_equilateralTriangle`, `closure_equilateralTriangle_eq_convexHull`,
  `equilateralReflection`.
* Eisenstein embedding and Voronoi tiling: `triangularEmbed`, `triangularConj`,
  `triangularVoronoiCell`, `triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one`,
  `iUnion_triangularVoronoiCell`, `finite_triangularVoronoiCell_inter_of_isBounded`.
* Crossing events and laws: `triangularOpenRegion`, `triangularCrossingEvent`,
  `triangularCrossingProb`, `criticalTriangularSiteProb`, `isUpperSet_triangularCrossingEvent`,
  `measurableSet_triangularCrossingEvent`, `triangularCrossingProb_mono_prob`,
  `triangularCrossingProb_mono_arcs`, `triangularCrossingProb_scale`, `triangularCrossingProb_conj`.
* Base cases (under standard Lean axioms), sharpness counterexamples, and conjugation transfer
  lemmas.
-/

@[expose] public section
noncomputable section

open Complex Filter MeasureTheory Set Topology

namespace ProbabilityTheory

/-! ### 1. Canonical Unit Equilateral Triangle and Jordan-Domain Geometry -/

section EquilateralTriangleGeometry
private lemma sqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)

private lemma sqrt3_sq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- Top vertex $\tau = \frac{1}{2} + \frac{\sqrt{3}}{2}\mathrm{i}$ of the unit equilateral
triangle with base $[0, 1] \subset \mathbb{C}$. -/
def equilateralTopVertex : ℂ := ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩

/-- Definitional expansion of `equilateralTopVertex`. -/
theorem equilateralTopVertex_def : equilateralTopVertex = ⟨(1 : ℝ) / 2, Real.sqrt 3 / 2⟩ := rfl

/-- Real part of `equilateralTopVertex`. -/
@[simp, grind =] theorem re_equilateralTopVertex : equilateralTopVertex.re = (1 : ℝ) / 2 := rfl

/-- Imaginary part of `equilateralTopVertex`. -/
@[simp, grind =] theorem im_equilateralTopVertex : equilateralTopVertex.im = Real.sqrt 3 / 2 := rfl

/-- The top vertex $\tau$ has unit modulus. -/
theorem norm_equilateralTopVertex : ‖equilateralTopVertex‖ = 1 := by
  have hsq : ‖equilateralTopVertex‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_apply]; simp only [re_equilateralTopVertex, im_equilateralTopVertex]
    nlinarith [sqrt3_sq]
  nlinarith [norm_nonneg equilateralTopVertex]

/-- The top vertex $\tau$ is at unit distance from $1$. -/
theorem dist_equilateralTopVertex_one : dist equilateralTopVertex 1 = 1 := by
  have hsq : ‖equilateralTopVertex - 1‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, normSq_apply]; simp only [sub_re, re_equilateralTopVertex, one_re,
      sub_im, im_equilateralTopVertex, one_im]; nlinarith [sqrt3_sq]
  rw [dist_eq]; nlinarith [norm_nonneg (equilateralTopVertex - 1)]

/-- Open unit equilateral triangle with vertices $0$, $1$, and `equilateralTopVertex`. -/
def equilateralTriangle : Set ℂ :=
  {z : ℂ | 0 < z.im ∧ 0 < z.re - z.im / Real.sqrt 3 ∧ z.re + z.im / Real.sqrt 3 < 1}

/-- Definitional expansion of `equilateralTriangle`. -/
theorem equilateralTriangle_def : equilateralTriangle =
    {z : ℂ | 0 < z.im ∧ 0 < z.re - z.im / Real.sqrt 3 ∧ z.re + z.im / Real.sqrt 3 < 1} := rfl

/-- Membership characterization for `equilateralTriangle` by three strict linear inequalities. -/
@[simp, grind =] theorem mem_equilateralTriangle {z : ℂ} : z ∈ equilateralTriangle ↔
    0 < z.im ∧ 0 < z.re - z.im / Real.sqrt 3 ∧ z.re + z.im / Real.sqrt 3 < 1 := Iff.rfl

/-- `equilateralTriangle` is open in $\mathbb{C}$. -/
theorem isOpen_equilateralTriangle : IsOpen equilateralTriangle := by
  simpa only [equilateralTriangle_def, Set.ofPred_and, Pi.sub_apply, Pi.add_apply] using
    (isOpen_lt continuous_const continuous_im).inter
      ((isOpen_lt continuous_const (continuous_re.sub (continuous_im.div_const _))).inter
        (isOpen_lt (continuous_re.add (continuous_im.div_const _)) continuous_const))

private lemma mem_equilateralTriangle_smul_add {x y : ℂ} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b)
    (hab : a + b = 1) (hx1 : 0 ≤ x.im) (hx2 : 0 ≤ x.re - x.im / Real.sqrt 3)
    (hx3 : x.re + x.im / Real.sqrt 3 ≤ 1) (hy : y ∈ equilateralTriangle) :
    a • x + b • y ∈ equilateralTriangle := by
  simp only [mem_equilateralTriangle, add_re, add_im, real_smul, mul_re, mul_im, ofReal_re,
    ofReal_im, zero_mul, sub_zero, add_zero]
  refine ⟨by nlinarith [hy.1], ?_, ?_⟩
  · have h1 : a * x.re + b * y.re - (a * x.im + b * y.im) / Real.sqrt 3 =
        a * (x.re - x.im / Real.sqrt 3) + b * (y.re - y.im / Real.sqrt 3) := by ring
    nlinarith [hy.2.1]
  · have h2 : a * x.re + b * y.re + (a * x.im + b * y.im) / Real.sqrt 3 =
        a * (x.re + x.im / Real.sqrt 3) + b * (y.re + y.im / Real.sqrt 3) := by ring
    nlinarith [hy.2.2]

/-- `equilateralTriangle` is convex over $\mathbb{R}$. -/
theorem convex_equilateralTriangle : Convex ℝ equilateralTriangle := fun _ hx _ hy a _ ha hb hab ↦
  (eq_or_lt_of_le hb).elim (fun hb0 ↦ by subst hb0; simpa [show a = 1 by linarith] using hx)
    (fun hb' ↦ mem_equilateralTriangle_smul_add ha hb' hab hx.1.le hx.2.1.le hx.2.2.le hy)

/-- The barycenter $\frac{1}{2} + \frac{\sqrt{3}}{6}\mathrm{i}$ lies in `equilateralTriangle`. -/
theorem nonempty_equilateralTriangle : equilateralTriangle.Nonempty := by
  have hdiv : Real.sqrt 3 / 6 / Real.sqrt 3 = (1 : ℝ) / 6 := by field_simp [sqrt3_pos.ne']
  refine ⟨⟨1 / 2, Real.sqrt 3 / 6⟩, by positivity, ?_, ?_⟩ <;> simp [hdiv] <;> norm_num

/-- Every point of `equilateralTriangle` lies in the open unit disk ($\|z\| < 1$). -/
theorem norm_lt_one_of_mem_equilateralTriangle {z : ℂ} (hz : z ∈ equilateralTriangle) :
    ‖z‖ < 1 := by
  set u := z.re; set v := z.im / Real.sqrt 3
  have hv0 : 0 < v := div_pos hz.1 sqrt3_pos; have hsum : 0 < u + v := by linarith [hz.2.1]
  have hprod : 0 < 2 * v * (u - v) := mul_pos (by linarith) hz.2.1
  have hsq : ‖z‖ ^ 2 < 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply, ← div_mul_cancel₀ z.im sqrt3_pos.ne']
    nlinarith [sqrt3_sq, hz.2.2, hsum, hprod,
      show u * u + v * Real.sqrt 3 * (v * Real.sqrt 3) = (u + v) ^ 2 - 2 * v * (u - v) by
        nlinarith [sqrt3_sq]]
  nlinarith [norm_nonneg z]

/-- `equilateralTriangle` is bounded in $\mathbb{C}$. -/
theorem isBounded_equilateralTriangle : Bornology.IsBounded equilateralTriangle :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨1, fun _ hz ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using
      (norm_lt_one_of_mem_equilateralTriangle hz).le⟩

/-- `equilateralTriangle` is a Jordan domain in $\mathbb{C}$. -/
theorem isJordanDomain_equilateralTriangle : TauCeti.IsJordanDomain equilateralTriangle :=
  TauCeti.isJordanDomain_of_convex convex_equilateralTriangle isOpen_equilateralTriangle
    nonempty_equilateralTriangle isBounded_equilateralTriangle

/-- Explicit closed half-plane description of `closure equilateralTriangle`. -/
theorem closure_equilateralTriangle : closure equilateralTriangle =
    {z : ℂ | 0 ≤ z.im ∧ 0 ≤ z.re - z.im / Real.sqrt 3 ∧ z.re + z.im / Real.sqrt 3 ≤ 1} := by
  have hK : IsClosed
      {z : ℂ | 0 ≤ z.im ∧ 0 ≤ z.re - z.im / Real.sqrt 3 ∧ z.re + z.im / Real.sqrt 3 ≤ 1} := by
    simpa only [Set.ofPred_and, Pi.sub_apply, Pi.add_apply] using
      (isClosed_le continuous_const continuous_im).inter
        ((isClosed_le continuous_const (continuous_re.sub (continuous_im.div_const _))).inter
          (isClosed_le (continuous_re.add (continuous_im.div_const _)) continuous_const))
  refine Set.Subset.antisymm (closure_minimal (fun _ hz ↦ ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hK)
    fun z hz ↦ ?_
  obtain ⟨c, hc⟩ := nonempty_equilateralTriangle; rw [mem_closure_iff_seq_limit]
  refine ⟨fun n : ℕ ↦ (1 - (1 / ((n : ℝ) + 2))) • z + (1 / ((n : ℝ) + 2)) • c, fun n ↦
    mem_equilateralTriangle_smul_add (sub_nonneg.mpr ((div_le_one (by positivity)).mpr
      (by linarith))) (by positivity) (sub_add_cancel 1 _) hz.1 hz.2.1 hz.2.2 hc, ?_⟩
  have ht0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
  simpa using (((tendsto_const_nhds (x := (1 : ℝ)).sub ht0).smul_const z).add (ht0.smul_const c))

/-- The top vertex $\tau$ lies in `closure equilateralTriangle`. -/
theorem equilateralTopVertex_mem_closure :
    equilateralTopVertex ∈ closure equilateralTriangle := by
  have hd : Real.sqrt 3 / 2 / Real.sqrt 3 = (1 : ℝ) / 2 := by field_simp [sqrt3_pos.ne']
  rw [closure_equilateralTriangle]
  exact ⟨by simp only [im_equilateralTopVertex]; positivity, by simp [hd], by simp [hd]; norm_num⟩

/-- The closure `closure equilateralTriangle` equals the real convex hull of $\{0, 1, \tau\}$. -/
theorem closure_equilateralTriangle_eq_convexHull :
    closure equilateralTriangle = convexHull ℝ ({0, 1, equilateralTopVertex} : Set ℂ) := by
  let S : Set ℂ := {0, 1, equilateralTopVertex}
  refine Subset.antisymm (fun z hz ↦ ?_) (convexHull_min ?_ convex_equilateralTriangle.closure)
  · rw [closure_equilateralTriangle] at hz
    have hcvx := convex_convexHull ℝ S; have hm := subset_convexHull ℝ S
    set w₀ : ℝ := 1 - (z.re + z.im / Real.sqrt 3); set w₁ : ℝ := z.re - z.im / Real.sqrt 3
    set w₂ : ℝ := 2 * z.im / Real.sqrt 3
    have hw₀ : 0 ≤ w₀ := sub_nonneg.mpr hz.2.2; have hw₁ : 0 ≤ w₁ := hz.2.1
    have hw₂ : 0 ≤ w₂ := div_nonneg (by linarith [hz.1]) sqrt3_pos.le
    have hz_eq : z = w₁ • (1 : ℂ) + w₂ • equilateralTopVertex := by
      apply Complex.ext <;> [simp [w₁, w₂, real_smul]; simp [w₁, w₂, real_smul]]
      · ring
      · field_simp [sqrt3_pos.ne']
    by_cases h12 : w₁ + w₂ = 0
    · simpa [hz_eq, show w₁ = 0 by linarith, show w₂ = 0 by linarith] using
        hm (a := 0) (by simp [S])
    · have hp : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
      have hu := hcvx (hm (a := 1) (by simp [S])) (hm (a := equilateralTopVertex) (by simp [S]))
        (div_nonneg hw₁ hp.le) (div_nonneg hw₂ hp.le) (by rw [← add_div, div_self hp.ne'])
      have hc := hcvx (hm (a := 0) (by simp [S])) hu hw₀ hp.le (by simp only [w₀, w₁, w₂]; ring)
      rwa [show w₀ • (0 : ℂ) + (w₁ + w₂) • _ = z by
        rw [smul_zero, zero_add, smul_add, smul_smul, smul_smul,
          mul_div_cancel₀ _ hp.ne', mul_div_cancel₀ _ hp.ne', hz_eq]] at hc
  · rintro z (rfl | rfl | rfl)
    · rw [closure_equilateralTriangle]; simp
    · rw [closure_equilateralTriangle]; simp
    · exact equilateralTopVertex_mem_closure

/-- The bottom side $[0, 1]$ lies in `closure equilateralTriangle`. -/
theorem segment_zero_one_subset_closure_equilateralTriangle :
    segment ℝ (0 : ℂ) 1 ⊆ closure equilateralTriangle :=
  convex_equilateralTriangle.closure.segment_subset (by rw [closure_equilateralTriangle]; simp)
    (by rw [closure_equilateralTriangle]; simp)

/-- The right side $[1, \tau]$ lies in `closure equilateralTriangle`. -/
theorem segment_one_top_subset_closure_equilateralTriangle :
    segment ℝ (1 : ℂ) equilateralTopVertex ⊆ closure equilateralTriangle :=
  convex_equilateralTriangle.closure.segment_subset (by rw [closure_equilateralTriangle]; simp)
    equilateralTopVertex_mem_closure

/-- The left side $[0, \tau]$ lies in `closure equilateralTriangle`. -/
theorem segment_zero_top_subset_closure_equilateralTriangle :
    segment ℝ (0 : ℂ) equilateralTopVertex ⊆ closure equilateralTriangle :=
  convex_equilateralTriangle.closure.segment_subset (by rw [closure_equilateralTriangle]; simp)
    equilateralTopVertex_mem_closure

/-- For $x \in (0, 1)$, a linear path connects $[0, 1]$ to $[(1 - x)\tau, \tau]$ inside
`equilateralTriangle`. -/
theorem exists_linear_path_equilateralTriangle {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 ∈ segment ℝ (0 : ℂ) 1 ∧
      γ 1 ∈ segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ closure equilateralTriangle) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ equilateralTriangle) := by
  let a : ℂ := (1 / 2 : ℂ); let b : ℂ := ((1 - x / 2 : ℝ) : ℂ) * equilateralTopVertex
  let γ : ℝ → ℂ := fun t ↦ (1 - t) • a + t • b
  have ha : a ∈ segment ℝ (0 : ℂ) 1 :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by simp [a, real_smul]⟩
  have hb : b ∈ closure equilateralTriangle := segment_zero_top_subset_closure_equilateralTriangle
    ⟨x / 2, 1 - x / 2, by linarith [hx.1], by linarith [hx.2], by ring, by simp [b, real_smul]⟩
  refine ⟨γ, ((continuous_const.sub continuous_id).smul continuous_const |>.add
      (continuous_id.smul continuous_const)).continuousOn, by simpa [γ] using ha,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num,
      by simp only [γ, b, real_smul]; push_cast; ring⟩,
    fun t ht ↦ convex_equilateralTriangle.closure
      (segment_zero_one_subset_closure_equilateralTriangle ha) hb (sub_nonneg.mpr ht.2) ht.1
      (sub_add_cancel 1 t), fun t ht ↦ ?_⟩
  have hre : (γ t).re = (1 - t) / 2 + t * ((1 - x / 2) / 2) := by simp [γ, a, b]; ring
  have him : (γ t).im = t * ((1 - x / 2) * (Real.sqrt 3 / 2)) := by simp [γ, a, b]
  have hdiv : (γ t).im / Real.sqrt 3 = t * ((1 - x / 2) / 2) := by
    rw [him]; field_simp [sqrt3_pos.ne']
  exact ⟨by rw [him]; exact mul_pos ht.1 (mul_pos (by linarith [hx.2]) (by positivity)),
    by rw [hre, hdiv]; linarith [ht.2], by rw [hre, hdiv]; nlinarith [ht.1, ht.2, hx.1]⟩

/-- Anti-holomorphic altitude reflection of `equilateralTriangle` fixing $1$ and swapping
$0 \leftrightarrow \tau$. -/
def equilateralReflection (z : ℂ) : ℂ :=
  1 + (starRingEnd ℂ equilateralTopVertex) * (starRingEnd ℂ (z - 1))

/-- Definitional expansion of `equilateralReflection`. -/
theorem equilateralReflection_def (z : ℂ) : equilateralReflection z =
    1 + (starRingEnd ℂ equilateralTopVertex) * (starRingEnd ℂ (z - 1)) := rfl

/-- `equilateralReflection` fixes the right base vertex `1`. -/
@[simp, grind =] theorem equilateralReflection_one : equilateralReflection 1 = 1 := by
  simp [equilateralReflection_def]

/-- Action of `equilateralReflection` along the left edge $[0, \tau]$, reversing
$(1 - x)\tau \mapsto x\tau$. -/
@[grind =] theorem equilateralReflection_one_sub_mul_top (x : ℝ) :
    equilateralReflection (((1 - x : ℝ) : ℂ) * equilateralTopVertex) =
      (x : ℂ) * equilateralTopVertex := by
  apply Complex.ext
  · simp [equilateralReflection_def, Complex.mul_re]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
  · simp [equilateralReflection_def, Complex.mul_im]; ring

/-- `equilateralReflection` maps the origin `0` to `equilateralTopVertex`. -/
@[simp, grind =] theorem equilateralReflection_zero :
    equilateralReflection 0 = equilateralTopVertex := by
  simpa using equilateralReflection_one_sub_mul_top 1

/-- `equilateralReflection` maps `equilateralTopVertex` to `0`. -/
@[simp, grind =] theorem equilateralReflection_top :
    equilateralReflection equilateralTopVertex = 0 := by
  simpa using equilateralReflection_one_sub_mul_top 0

/-- `equilateralReflection` is an involution on $\mathbb{C}$. -/
theorem equilateralReflection_involutive : Function.Involutive equilateralReflection := fun _ ↦ by
  have hmul : (starRingEnd ℂ equilateralTopVertex) * equilateralTopVertex = 1 := by
    apply Complex.ext <;> [simp [Complex.mul_re]; simp [Complex.mul_im]]
    · nlinarith [sqrt3_sq]
    · ring
  simp only [equilateralReflection_def, add_sub_cancel_left, map_mul, RingHomCompTriple.comp_apply,
    RingHom.id_apply, ← mul_assoc, hmul, one_mul, add_sub_cancel]

/-- `equilateralReflection` is an isometry of $\mathbb{C}$. -/
theorem isometry_equilateralReflection : Isometry equilateralReflection :=
  isometry_iff_dist_eq.mpr fun _ _ ↦ by
    rw [Complex.dist_eq, Complex.dist_eq, equilateralReflection_def, equilateralReflection_def,
      add_sub_add_left_eq_sub, ← mul_sub, ← map_sub, sub_sub_sub_cancel_right, norm_mul,
      Complex.norm_conj, Complex.norm_conj, norm_equilateralTopVertex, one_mul]

private lemma equilateralReflection_coords (z : ℂ) :
    (equilateralReflection z).im = Real.sqrt 3 / 2 * (1 - (z.re + z.im / Real.sqrt 3)) ∧
    (equilateralReflection z).re - (equilateralReflection z).im / Real.sqrt 3 =
      z.re - z.im / Real.sqrt 3 ∧
    1 - ((equilateralReflection z).re + (equilateralReflection z).im / Real.sqrt 3) =
      2 / Real.sqrt 3 * z.im := by
  have hre : (equilateralReflection z).re = (1 + z.re) / 2 - Real.sqrt 3 / 2 * z.im := by
    rw [equilateralReflection_def]; simp [Complex.mul_re]; ring
  have him : (equilateralReflection z).im = Real.sqrt 3 / 2 * (1 - z.re) - z.im / 2 := by
    rw [equilateralReflection_def]; simp [Complex.mul_im]; ring
  have hne : Real.sqrt 3 ≠ 0 := sqrt3_pos.ne'
  exact ⟨by rw [him]; field_simp; ring,
    by rw [hre, him]; field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring,
    by rw [hre, him]; field_simp; ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring⟩

/-- `equilateralReflection` preserves and reflects membership in `equilateralTriangle`. -/
@[grind =] theorem equilateralReflection_mem_equilateralTriangle_iff (z : ℂ) :
    equilateralReflection z ∈ equilateralTriangle ↔ z ∈ equilateralTriangle := by
  obtain ⟨h1, h2, h3⟩ := equilateralReflection_coords z
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 ∧ (0 : ℝ) < 2 / Real.sqrt 3 :=
    ⟨by positivity, by positivity⟩
  simp only [mem_equilateralTriangle]; constructor <;> rintro ⟨_, _, _⟩ <;> exact ⟨by nlinarith,
    by nlinarith, by nlinarith⟩

/-- `equilateralReflection` preserves and reflects membership in `closure equilateralTriangle`. -/
@[simp, grind =] theorem equilateralReflection_mem_closure_equilateralTriangle_iff (z : ℂ) :
    equilateralReflection z ∈ closure equilateralTriangle ↔ z ∈ closure equilateralTriangle := by
  obtain ⟨h1, h2, h3⟩ := equilateralReflection_coords z
  have hpos : (0 : ℝ) < Real.sqrt 3 / 2 ∧ (0 : ℝ) < 2 / Real.sqrt 3 :=
    ⟨by positivity, by positivity⟩
  simp only [closure_equilateralTriangle, Set.mem_ofPred_eq]
  constructor <;> rintro ⟨_, _, _⟩ <;> exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

private lemma bijOn_equilateralReflection_of_iff {S : Set ℂ}
    (hS : ∀ z, equilateralReflection z ∈ S ↔ z ∈ S) : Set.BijOn equilateralReflection S S :=
  ⟨fun z hz ↦ (hS z).mpr hz, equilateralReflection_involutive.injective.injOn,
    fun z hz ↦ ⟨equilateralReflection z, (hS z).mpr hz, equilateralReflection_involutive z⟩⟩

/-- `equilateralReflection` maps `equilateralTriangle` bijectively onto itself. -/
theorem bijOn_equilateralReflection_equilateralTriangle :
    Set.BijOn equilateralReflection equilateralTriangle equilateralTriangle :=
  bijOn_equilateralReflection_of_iff equilateralReflection_mem_equilateralTriangle_iff

/-- `equilateralReflection` maps `closure equilateralTriangle` bijectively onto itself. -/
theorem bijOn_equilateralReflection_closure_equilateralTriangle :
    Set.BijOn equilateralReflection (closure equilateralTriangle) (closure equilateralTriangle) :=
  bijOn_equilateralReflection_of_iff equilateralReflection_mem_closure_equilateralTriangle_iff

/-- `equilateralReflection` maps any real line segment onto the reflected segment. -/
theorem image_equilateralReflection_segment (x y : ℂ) :
    equilateralReflection '' segment ℝ x y =
      segment ℝ (equilateralReflection x) (equilateralReflection y) := by
  have haff : ∀ {a b : ℝ}, a + b = 1 → equilateralReflection (a • x + b • y) =
      a • equilateralReflection x + b • equilateralReflection y := fun {a b} hab ↦ by
    have h1 : (a : ℂ) + (b : ℂ) = 1 := by exact_mod_cast hab
    simp only [equilateralReflection_def, Complex.real_smul, map_sub, map_add, map_mul,
      Complex.conj_ofReal, map_one]
    linear_combination (starRingEnd ℂ equilateralTopVertex - 1) * h1
  exact Set.ext fun _ ↦
    ⟨fun ⟨_, ⟨a, b, ha, hb, hab, rfl⟩, hz⟩ ↦ ⟨a, b, ha, hb, hab, (haff hab).symm.trans hz⟩,
      fun ⟨a, b, ha, hb, hab, hz⟩ ↦ ⟨a • x + b • y, ⟨a, b, ha, hb, hab, rfl⟩, (haff hab).trans hz⟩⟩

/-- `equilateralReflection` maps $[0, 1]$ onto $[1, \tau]$. -/
theorem image_equilateralReflection_segment_zero_one :
    equilateralReflection '' segment ℝ (0 : ℂ) 1 = segment ℝ (1 : ℂ) equilateralTopVertex := by
  rw [image_equilateralReflection_segment, equilateralReflection_zero, equilateralReflection_one,
    segment_symm]

/-- `equilateralReflection` maps $[x\tau, \tau]$ onto $[0, (1 - x)\tau]$. -/
theorem image_equilateralReflection_segment_mul_top (x : ℝ) :
    equilateralReflection '' segment ℝ ((x : ℂ) * equilateralTopVertex) equilateralTopVertex =
      segment ℝ (0 : ℂ) (((1 - x : ℝ) : ℂ) * equilateralTopVertex) := by
  rw [image_equilateralReflection_segment, equilateralReflection_top,
    show equilateralReflection ((x : ℂ) * equilateralTopVertex) =
      ((1 - x : ℝ) : ℂ) * equilateralTopVertex by
        simpa only [sub_sub_cancel] using equilateralReflection_one_sub_mul_top (1 - x),
    segment_symm]
end EquilateralTriangleGeometry

/-! ### 2. Canonical Eisenstein Embedding and Hexagonal Voronoi Tiling -/

section EisensteinEmbeddingAndVoronoi
/-- Canonical Eisenstein embedding $(m, n) \mapsto (m - n / 2) + (\sqrt{3} / 2) n\,\mathrm{i}$. -/
def triangularEmbed (p : ℤ × ℤ) : ℂ := ⟨(p.1 : ℝ) - (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ)⟩

/-- Definitional expansion of `triangularEmbed`. -/
theorem triangularEmbed_def (p : ℤ × ℤ) :
    triangularEmbed p = ⟨(p.1 : ℝ) - (p.2 : ℝ) / 2, Real.sqrt 3 / 2 * (p.2 : ℝ)⟩ := rfl

/-- Real part of `triangularEmbed p`. -/
@[simp, grind =] theorem re_triangularEmbed (p : ℤ × ℤ) :
    (triangularEmbed p).re = (p.1 : ℝ) - (p.2 : ℝ) / 2 := rfl

/-- Imaginary part of `triangularEmbed p`. -/
@[simp, grind =] theorem im_triangularEmbed (p : ℤ × ℤ) :
    (triangularEmbed p).im = Real.sqrt 3 / 2 * (p.2 : ℝ) := rfl

/-- `triangularEmbed` maps the lattice origin `0` to `0 : ℂ`. -/
@[simp, grind =] theorem triangularEmbed_zero : triangularEmbed 0 = 0 := by
  apply Complex.ext <;> simp

/-- Additivity of `triangularEmbed` on `ℤ × ℤ`. -/
@[simp, grind =] theorem triangularEmbed_add (p q : ℤ × ℤ) :
    triangularEmbed (p + q) = triangularEmbed p + triangularEmbed q := by
  apply Complex.ext <;> simp <;> ring

/-- Subtraction compatibility of `triangularEmbed` on `ℤ × ℤ`. -/
@[simp, grind =] theorem triangularEmbed_sub (p q : ℤ × ℤ) :
    triangularEmbed (p - q) = triangularEmbed p - triangularEmbed q := by
  apply Complex.ext <;> simp <;> ring

/-- Negation compatibility of `triangularEmbed` on `ℤ × ℤ`. -/
@[simp, grind =] theorem triangularEmbed_neg (p : ℤ × ℤ) :
    triangularEmbed (-p) = -triangularEmbed p := by apply Complex.ext <;> simp; ring

/-- The Eisenstein embedding `triangularEmbed` is injective. -/
theorem triangularEmbed_injective : Function.Injective triangularEmbed := fun p q hpq ↦ by
  have h2r : (p.2 : ℝ) = (q.2 : ℝ) := mul_left_cancel₀ (by positivity)
    (by simpa only [im_triangularEmbed] using congrArg Complex.im hpq :
      Real.sqrt 3 / 2 * (p.2 : ℝ) = Real.sqrt 3 / 2 * (q.2 : ℝ))
  have hre : (p.1 : ℝ) - (p.2 : ℝ) / 2 = (q.1 : ℝ) - (q.2 : ℝ) / 2 := by
    simpa only [re_triangularEmbed] using congrArg Complex.re hpq
  exact Prod.ext (Int.cast_injective (show (p.1 : ℝ) = (q.1 : ℝ) by linarith))
    (Int.cast_injective h2r)

/-- Eisenstein quadratic norm identity for `triangularEmbed`: $p_1^2 - p_1 p_2 + p_2^2$. -/
theorem norm_sq_triangularEmbed (p : ℤ × ℤ) :
    ‖triangularEmbed p‖ ^ 2 = (p.1 : ℝ) ^ 2 - (p.1 : ℝ) * (p.2 : ℝ) + (p.2 : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, re_triangularEmbed, im_triangularEmbed]
  nlinarith [sqrt3_sq]

/-- Two vertices are adjacent in `SimpleGraph.triangularLatticeGraph` iff their Eisenstein
embeddings lie at unit Euclidean distance. -/
theorem triangularLatticeGraph_adj_iff_dist_triangularEmbed_eq_one (p q : ℤ × ℤ) :
    SimpleGraph.triangularLatticeGraph.Adj p q ↔
      dist (triangularEmbed p) (triangularEmbed q) = 1 := by
  rw [SimpleGraph.triangularLatticeGraph_adj, Combinatorics.Grid.triangularDist_def,
    Combinatorics.Grid.triangularNorm_def, Complex.dist_eq, ← triangularEmbed_sub]
  generalize p - q = d; rcases d with ⟨x, y⟩
  have hnorm : ‖triangularEmbed (x, y)‖ = 1 ↔ ‖triangularEmbed (x, y)‖ ^ 2 = 1 :=
    ⟨fun h ↦ by rw [h, one_pow], fun h ↦ by nlinarith [norm_nonneg (triangularEmbed (x, y))]⟩
  have hcast : ((x : ℝ) ^ 2 - (x : ℝ) * (y : ℝ) + (y : ℝ) ^ 2 = 1) ↔
      (x ^ 2 - x * y + y ^ 2 = (1 : ℤ)) :=
    ⟨fun h ↦ by exact_mod_cast h, fun h ↦ by exact_mod_cast h⟩
  have hbdd : (-1 ≤ x ∧ x ≤ 1) ∧ (-1 ≤ y ∧ y ≤ 1) →
      (max (max x.natAbs y.natAbs) (x - y).natAbs = 1 ↔ x ^ 2 - x * y + y ^ 2 = 1) := fun ⟨_, _⟩ ↦
    by rcases (show x = -1 ∨ x = 0 ∨ x = 1 by omega) with rfl | rfl | rfl <;>
         rcases (show y = -1 ∨ y = 0 ∨ y = 1 by omega) with rfl | rfl | rfl <;> omega
  rw [hnorm, norm_sq_triangularEmbed, hcast]
  refine ⟨fun h ↦ (hbdd ⟨by omega, by omega⟩).mp h, fun h ↦ ?_⟩
  have hsum : x ^ 2 + y ^ 2 + (x - y) ^ 2 = 2 := by linarith
  exact (hbdd ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩).mpr h

/-- Every nonzero Eisenstein lattice vector has Euclidean norm at least $1$. -/
theorem one_le_norm_triangularEmbed_of_ne_zero {p : ℤ × ℤ} (hp : p ≠ 0) :
    1 ≤ ‖triangularEmbed p‖ := by
  have hint : (1 : ℤ) ≤ p.1 ^ 2 - p.1 * p.2 + p.2 ^ 2 := by
    by_contra hlt; push Not at hlt
    have hsum : p.1 ^ 2 + p.2 ^ 2 + (p.1 - p.2) ^ 2 ≤ 0 := by nlinarith
    exact hp (Prod.ext (show p.1 = 0 by nlinarith) (show p.2 = 0 by nlinarith))
  have hsq : (1 : ℝ) ≤ ‖triangularEmbed p‖ ^ 2 := by
    rw [norm_sq_triangularEmbed]; exact_mod_cast hint
  nlinarith [norm_nonneg (triangularEmbed p)]

/-- Lattice involution on $\mathbb{Z} \times \mathbb{Z}$ intertwining with complex conjugation. -/
def triangularConj (p : ℤ × ℤ) : ℤ × ℤ := (p.1 - p.2, -p.2)

/-- Definitional expansion of `triangularConj`. -/
theorem triangularConj_def (p : ℤ × ℤ) : triangularConj p = (p.1 - p.2, -p.2) := rfl

/-- `triangularEmbed` intertwines `triangularConj` with complex conjugation. -/
@[simp, grind =] theorem triangularEmbed_triangularConj (p : ℤ × ℤ) :
    triangularEmbed (triangularConj p) = starRingEnd ℂ (triangularEmbed p) := by
  apply Complex.ext <;> simp [triangularConj_def]; ring

/-- `triangularConj` is an involution on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem triangularConj_involutive : Function.Involutive triangularConj := fun ⟨_, _⟩ ↦ by
  simp [triangularConj_def]

/-- Closed hexagonal Voronoi cell centered at $\delta \cdot \mathrm{triangularEmbed}(v)$. -/
def triangularVoronoiCell (δ : ℝ) (v : ℤ × ℤ) : Set ℂ :=
  {z : ℂ | ∀ u : ℤ × ℤ,
    dist z ((δ : ℂ) * triangularEmbed v) ≤ dist z ((δ : ℂ) * triangularEmbed u)}

/-- Definitional expansion of `triangularVoronoiCell`. -/
theorem triangularVoronoiCell_def (δ : ℝ) (v : ℤ × ℤ) : triangularVoronoiCell δ v =
    {z : ℂ | ∀ u : ℤ × ℤ,
      dist z ((δ : ℂ) * triangularEmbed v) ≤ dist z ((δ : ℂ) * triangularEmbed u)} := rfl

/-- Membership characterization for `triangularVoronoiCell δ v` as nearest scaled lattice center. -/
@[simp, grind =] theorem mem_triangularVoronoiCell {δ : ℝ} {v : ℤ × ℤ} {z : ℂ} :
    z ∈ triangularVoronoiCell δ v ↔ ∀ u : ℤ × ℤ,
      dist z ((δ : ℂ) * triangularEmbed v) ≤ dist z ((δ : ℂ) * triangularEmbed u) := Iff.rfl

private lemma exists_dist_scaled_triangularEmbed_le {δ : ℝ} (hδ : 0 < δ) (z : ℂ) :
    ∃ v : ℤ × ℤ, dist z ((δ : ℂ) * triangularEmbed v) ≤ δ := by
  let w : ℂ := z / (δ : ℂ); let b : ℤ := round (w.im / (Real.sqrt 3 / 2))
  let a : ℤ := round (w.re + (b : ℝ) / 2); have hp : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  have him : |w.im - Real.sqrt 3 / 2 * (b : ℝ)| ≤ Real.sqrt 3 / 4 := by
    have hb : |w.im / (Real.sqrt 3 / 2) - (b : ℝ)| ≤ 1 / 2 := abs_sub_round _
    rw [show w.im - Real.sqrt 3 / 2 * (b : ℝ) =
        Real.sqrt 3 / 2 * (w.im / (Real.sqrt 3 / 2) - (b : ℝ)) by field_simp [hp.ne'],
      abs_mul, abs_of_pos hp]; nlinarith
  have hre : |w.re - ((a : ℝ) - (b : ℝ) / 2)| ≤ 1 / 2 := by
    simpa [sub_sub, add_sub_assoc, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      abs_sub_round (w.re + (b : ℝ) / 2)
  have hw1 : ‖w - triangularEmbed (a, b)‖ ≤ 1 := by
    have hsq : ‖w - triangularEmbed (a, b)‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp only [sub_re, re_triangularEmbed, sub_im,
        im_triangularEmbed]; nlinarith [abs_le.mp hre, abs_le.mp him, sqrt3_sq]
    nlinarith [norm_nonneg (w - triangularEmbed (a, b))]
  refine ⟨(a, b), ?_⟩
  rw [Complex.dist_eq, show z - (δ : ℂ) * triangularEmbed (a, b) =
      (δ : ℂ) * (w - triangularEmbed (a, b)) by
        simp only [w]; field_simp [Complex.ofReal_ne_zero.mpr hδ.ne'],
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]; nlinarith

/-- Only finitely many lattice sites have `‖triangularEmbed v‖ ≤ R`. -/
theorem finite_norm_triangularEmbed_le (R : ℝ) :
    {v : ℤ × ℤ | ‖triangularEmbed v‖ ≤ R}.Finite := by
  let M : ℤ := max 0 ⌈2 * R⌉
  refine ((Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M).finite_toSet).subset fun v hv ↦ ?_
  have hv' : ‖triangularEmbed v‖ ≤ R := hv; have hR : 0 ≤ R := (norm_nonneg _).trans hv'
  have hsq : (v.1 : ℝ) ^ 2 + (v.2 : ℝ) ^ 2 ≤ 2 * R ^ 2 := by
    have hle : ‖triangularEmbed v‖ ^ 2 ≤ R ^ 2 := by nlinarith [norm_nonneg (triangularEmbed v)]
    rw [norm_sq_triangularEmbed] at hle; nlinarith [sq_nonneg ((v.1 : ℝ) - (v.2 : ℝ))]
  have hM : 2 * R ≤ (M : ℝ) := (Int.le_ceil (2 * R)).trans (by exact_mod_cast le_max_right 0 _)
  have h1 : |(v.1 : ℝ)| ≤ (M : ℝ) := (abs_le_of_sq_le_sq (by nlinarith) (by linarith)).trans hM
  have h2 : |(v.2 : ℝ)| ≤ (M : ℝ) := (abs_le_of_sq_le_sq (by nlinarith) (by linarith)).trans hM
  rw [abs_le] at h1 h2; simp only [Finset.coe_product, Set.mem_prod, Finset.coe_Icc, Set.mem_Icc]
  exact ⟨⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩,
    ⟨by exact_mod_cast h2.1, by exact_mod_cast h2.2⟩⟩

/-- For $\delta > 0$, every point in `triangularVoronoiCell δ v` lies within $\delta$ of its
center. -/
theorem dist_le_of_mem_triangularVoronoiCell {δ : ℝ} (hδ : 0 < δ) {v : ℤ × ℤ} {z : ℂ}
    (hz : z ∈ triangularVoronoiCell δ v) : dist z ((δ : ℂ) * triangularEmbed v) ≤ δ :=
  let ⟨w, hw⟩ := exists_dist_scaled_triangularEmbed_le hδ z; (hz w).trans hw

private lemma norm_triangularEmbed_le_of_dist {δ R : ℝ} (hδ : 0 < δ) {z : ℂ} {v : ℤ × ℤ}
    (hz : ‖z‖ ≤ R) (hd : dist z ((δ : ℂ) * triangularEmbed v) ≤ δ) :
    ‖triangularEmbed v‖ ≤ R / δ + 1 := by
  have htri : ‖(δ : ℂ) * triangularEmbed v‖ ≤ R + δ := by
    have h1 := norm_le_insert' ((δ : ℂ) * triangularEmbed v) z
    rw [← Complex.dist_eq, dist_comm] at h1; linarith
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le] at htri
  rw [show R / δ + 1 = (R + δ) / δ by field_simp [hδ.ne']]; exact (le_div_iff₀' hδ).mpr htri

/-- For every $\delta > 0$, the hexagonal Voronoi cells cover $\mathbb{C}$. -/
theorem iUnion_triangularVoronoiCell {δ : ℝ} (hδ : 0 < δ) :
    ⋃ v : ℤ × ℤ, triangularVoronoiCell δ v = Set.univ := by
  refine Set.eq_univ_of_forall fun z ↦ ?_
  obtain ⟨w₀, hw₀⟩ := exists_dist_scaled_triangularEmbed_le hδ z
  let S : Set (ℤ × ℤ) := {u : ℤ × ℤ | dist z ((δ : ℂ) * triangularEmbed u) ≤ δ}
  have hS : S.Finite := (finite_norm_triangularEmbed_le (‖z‖ / δ + 1)).subset fun _ hu ↦
    norm_triangularEmbed_le_of_dist hδ le_rfl hu
  obtain ⟨v, hvS, hv_min⟩ := hS.toFinset.exists_min_image
    (fun u ↦ dist z ((δ : ℂ) * triangularEmbed u)) ⟨w₀, hS.mem_toFinset.mpr hw₀⟩
  exact Set.mem_iUnion.mpr ⟨v, fun u ↦ if hu : u ∈ S then hv_min u (hS.mem_toFinset.mpr hu)
    else (hS.mem_toFinset.mp hvS).trans (lt_of_not_ge hu).le⟩

/-- For $\delta > 0$ and bounded $B \subseteq \mathbb{C}$, only finitely many Voronoi cells meet
$B$. -/
theorem finite_triangularVoronoiCell_inter_of_isBounded {δ : ℝ} (hδ : 0 < δ) {B : Set ℂ}
    (hB : Bornology.IsBounded B) :
    {v : ℤ × ℤ | (triangularVoronoiCell δ v ∩ B).Nonempty}.Finite := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hB
  exact (finite_norm_triangularEmbed_le (R / δ + 1)).subset fun _ ⟨_, hzv, hzB⟩ ↦
    norm_triangularEmbed_le_of_dist hδ
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hzB)
      (dist_le_of_mem_triangularVoronoiCell hδ hzv)

/-- Positive real scaling equivariance of Voronoi cell membership. -/
theorem mem_triangularVoronoiCell_scale {c : ℝ} (hc : 0 < c) (δ : ℝ) (v : ℤ × ℤ) (z : ℂ) :
    (c : ℂ) * z ∈ triangularVoronoiCell (c * δ) v ↔ z ∈ triangularVoronoiCell δ v := by
  simp only [mem_triangularVoronoiCell, Complex.dist_eq, Complex.ofReal_mul]
  refine forall_congr' fun u ↦ ?_
  rw [show (c : ℂ) * z - (c : ℂ) * (δ : ℂ) * triangularEmbed v =
        (c : ℂ) * (z - (δ : ℂ) * triangularEmbed v) by ring,
    show (c : ℂ) * z - (c : ℂ) * (δ : ℂ) * triangularEmbed u =
        (c : ℂ) * (z - (δ : ℂ) * triangularEmbed u) by ring,
    norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le, mul_le_mul_iff_right₀ hc]

/-- Positive real scaling equivariance of hexagonal Voronoi cells. -/
theorem triangularVoronoiCell_scale {c : ℝ} (hc : 0 < c) (δ : ℝ) (v : ℤ × ℤ) :
    triangularVoronoiCell (c * δ) v = (fun z : ℂ ↦ (c : ℂ) * z) '' triangularVoronoiCell δ v := by
  have hne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  exact Set.ext fun z ↦ ⟨fun hz ↦ ⟨(c : ℂ)⁻¹ * z, (mem_triangularVoronoiCell_scale hc δ v _).mp
      (by simpa [mul_inv_cancel_left₀ hne] using hz), mul_inv_cancel_left₀ hne z⟩,
    fun ⟨w, hw, hwEq⟩ ↦ hwEq ▸ (mem_triangularVoronoiCell_scale hc δ v w).mpr hw⟩

private lemma dist_conj_triangularEmbed (δ : ℝ) (u : ℤ × ℤ) (z : ℂ) :
    dist (starRingEnd ℂ z) ((δ : ℂ) * triangularEmbed (triangularConj u)) =
      dist z ((δ : ℂ) * triangularEmbed u) := by
  conv_lhs => rw [Complex.dist_eq, triangularEmbed_triangularConj, ← Complex.conj_ofReal δ,
    ← map_mul, ← map_sub, Complex.norm_conj]
  exact (Complex.dist_eq _ _).symm

/-- Conjugation equivariance of Voronoi cell membership. -/
theorem mem_triangularVoronoiCell_conj (δ : ℝ) (v : ℤ × ℤ) (z : ℂ) :
    starRingEnd ℂ z ∈ triangularVoronoiCell δ (triangularConj v) ↔
      z ∈ triangularVoronoiCell δ v := by
  simp only [mem_triangularVoronoiCell]
  exact ⟨fun h u ↦ by simpa only [dist_conj_triangularEmbed] using h (triangularConj u),
    fun h u ↦ by
      have hu := h (triangularConj u)
      rwa [← dist_conj_triangularEmbed δ v z, ← dist_conj_triangularEmbed δ (triangularConj u) z,
        triangularConj_involutive u] at hu⟩

/-- Complex conjugation maps `triangularVoronoiCell δ v` onto
`triangularVoronoiCell δ (triangularConj v)`. -/
theorem triangularVoronoiCell_conj (δ : ℝ) (v : ℤ × ℤ) :
    triangularVoronoiCell δ (triangularConj v) = starRingEnd ℂ '' triangularVoronoiCell δ v :=
  Set.ext fun z ↦ ⟨fun hz ↦ ⟨starRingEnd ℂ z,
      (mem_triangularVoronoiCell_conj δ v (starRingEnd ℂ z)).mp (by simpa using hz), by simp⟩,
    fun ⟨w, hw, hwEq⟩ ↦ hwEq ▸ (mem_triangularVoronoiCell_conj δ v w).mpr hw⟩

end EisensteinEmbeddingAndVoronoi

/-! ### 3. Triangular Site-Percolation Crossing Events and Probabilities -/

section TriangularCrossingEvents
/-- Union of open hexagonal Voronoi cells at mesh scale $\delta$ for a site configuration. -/
def triangularOpenRegion (δ : ℝ) (σ : (ℤ × ℤ) → Bool) : Set ℂ :=
  ⋃ (v : ℤ × ℤ) (_ : σ v = true), triangularVoronoiCell δ v

/-- Definitional expansion of `triangularOpenRegion`. -/
theorem triangularOpenRegion_def (δ : ℝ) (σ : (ℤ × ℤ) → Bool) :
    triangularOpenRegion δ σ = ⋃ (v : ℤ × ℤ) (_ : σ v = true), triangularVoronoiCell δ v := rfl

/-- Membership characterization for `triangularOpenRegion δ σ`. -/
@[simp, grind =] theorem mem_triangularOpenRegion {δ : ℝ} {σ : (ℤ × ℤ) → Bool} {z : ℂ} :
    z ∈ triangularOpenRegion δ σ ↔ ∃ v : ℤ × ℤ, σ v = true ∧ z ∈ triangularVoronoiCell δ v := by
  simp [triangularOpenRegion_def]

/-- `triangularOpenRegion δ` is monotone in $\sigma$. -/
theorem triangularOpenRegion_mono (δ : ℝ) : Monotone (triangularOpenRegion δ) := fun _ _ hle _ hz ↦
  let ⟨v, hv, hzv⟩ := mem_triangularOpenRegion.mp hz
  mem_triangularOpenRegion.mpr ⟨v, Bool.le_iff_imp.mp (hle v) hv, hzv⟩

/-- The all-closed configuration yields an empty open Voronoi region. -/
@[simp] theorem triangularOpenRegion_false (δ : ℝ) :
    triangularOpenRegion δ (fun _ ↦ false) = ∅ := by ext z; simp

/-- When $\delta > 0$, the all-open configuration fills $\mathbb{C}$. -/
theorem triangularOpenRegion_true {δ : ℝ} (hδ : 0 < δ) :
    triangularOpenRegion δ (fun _ ↦ true) = Set.univ := by
  rw [← iUnion_triangularVoronoiCell hδ]; ext z; simp

/-- Crossing event that a path $\gamma : [0, 1] \to \mathbb{C}$ joins $A_1$ to $A_2$ with
$\gamma((0, 1)) \subseteq \Omega \cap \mathcal{O}_\delta(\sigma)$. -/
def triangularCrossingEvent (Ω A₁ A₂ : Set ℂ) (δ : ℝ) : Set ((ℤ × ℤ) → Bool) :=
  {σ | ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 ∈ A₁ ∧ γ 1 ∈ A₂ ∧
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Ω ∩ triangularOpenRegion δ σ}

/-- Definitional expansion of `triangularCrossingEvent`. -/
theorem triangularCrossingEvent_def (Ω A₁ A₂ : Set ℂ) (δ : ℝ) :
    triangularCrossingEvent Ω A₁ A₂ δ = {σ | ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧
      γ 0 ∈ A₁ ∧ γ 1 ∈ A₂ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Ω ∩ triangularOpenRegion δ σ} := rfl

/-- Membership characterization for `triangularCrossingEvent Ω A₁ A₂ δ`. -/
@[simp, grind =] theorem mem_triangularCrossingEvent {Ω A₁ A₂ : Set ℂ} {δ : ℝ}
    {σ : (ℤ × ℤ) → Bool} : σ ∈ triangularCrossingEvent Ω A₁ A₂ δ ↔
      ∃ γ : ℝ → ℂ, ContinuousOn γ (Set.Icc 0 1) ∧ γ 0 ∈ A₁ ∧ γ 1 ∈ A₂ ∧
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, γ t ∈ Ω ∩ triangularOpenRegion δ σ := Iff.rfl

/-- Positive witness for `triangularCrossingEvent`: for `x ∈ (0, 1)` and `δ > 0`, the all-open
configuration crosses `equilateralTriangle` from `[0, 1]` to `[(1 - x)τ, τ]`. -/
theorem allTrue_mem_triangularCrossingEvent_equilateralTriangle
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    (fun _ : ℤ × ℤ ↦ true) ∈ triangularCrossingEvent equilateralTriangle (segment ℝ (0 : ℂ) 1)
      (segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex) δ :=
  let ⟨γ, hc, h0, h1, _, hIoo⟩ := exists_linear_path_equilateralTriangle hx
  ⟨γ, hc, h0, h1, fun t ht ↦ ⟨hIoo t ht, by rw [triangularOpenRegion_true hδ]; trivial⟩⟩

/-- Negative witness for `triangularCrossingEvent`: the all-closed configuration never belongs to
`triangularCrossingEvent Ω A₁ A₂ δ`. -/
theorem allFalse_notMem_triangularCrossingEvent (Ω A₁ A₂ : Set ℂ) (δ : ℝ) :
    (fun _ : ℤ × ℤ ↦ false) ∉ triangularCrossingEvent Ω A₁ A₂ δ := fun ⟨_, _, _, _, hm⟩ ↦ by
  have h := (hm (1 / 2) (by norm_num)).2
  rw [triangularOpenRegion_false] at h
  exact h

/-- Site-percolation crossing probability of $\Omega$ between $A_1$ and $A_2$ at scale $\delta$
and site density $p \in [0, 1]$. -/
def triangularCrossingProb (Ω A₁ A₂ : Set ℂ) (δ : ℝ) (p : unitInterval) : ℝ :=
  (SimpleGraph.triangularLatticeGraph.siteMeasure p).real (triangularCrossingEvent Ω A₁ A₂ δ)

/-- Definitional expansion of `triangularCrossingProb`. -/
theorem triangularCrossingProb_def (Ω A₁ A₂ : Set ℂ) (δ : ℝ) (p : unitInterval) :
    triangularCrossingProb Ω A₁ A₂ δ p = (SimpleGraph.triangularLatticeGraph.siteMeasure p).real
      (triangularCrossingEvent Ω A₁ A₂ δ) := rfl

/-- `triangularCrossingEvent Ω A₁ A₂ δ` is an increasing (upper) event in $\sigma$. -/
theorem isUpperSet_triangularCrossingEvent (Ω A₁ A₂ : Set ℂ) (δ : ℝ) :
    IsUpperSet (triangularCrossingEvent Ω A₁ A₂ δ) := fun _ _ hle ⟨γ, hcont, h0, h1, hmem⟩ ↦
  ⟨γ, hcont, h0, h1, fun t ht ↦ ⟨(hmem t ht).1, triangularOpenRegion_mono δ hle (hmem t ht).2⟩⟩

/-- For bounded $\Omega \subseteq \mathbb{C}$ and $\delta > 0$, `triangularCrossingEvent` is
measurable. -/
theorem measurableSet_triangularCrossingEvent {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω)
    (A₁ A₂ : Set ℂ) {δ : ℝ} (hδ : 0 < δ) : MeasurableSet (triangularCrossingEvent Ω A₁ A₂ δ) := by
  let F : Set (ℤ × ℤ) := {v | (triangularVoronoiCell δ v ∩ Ω).Nonempty}
  have : Finite F := (finite_triangularVoronoiCell_inter_of_isBounded hδ hΩ).to_subtype
  have hpre : triangularCrossingEvent Ω A₁ A₂ δ =
      F.domRestrict ⁻¹' (F.domRestrict '' triangularCrossingEvent Ω A₁ A₂ δ) :=
    Set.ext fun σ ↦ ⟨fun hσ ↦ ⟨σ, hσ, rfl⟩, fun ⟨σ', hσ', hEq⟩ ↦ by
      have hreg : Ω ∩ triangularOpenRegion δ σ' = Ω ∩ triangularOpenRegion δ σ := by
        ext z; simp only [Set.mem_inter_iff, mem_triangularOpenRegion]
        refine and_congr_right fun hzΩ ↦ exists_congr fun v ↦ and_congr_left fun hzv ↦ ?_
        have hv : σ' v = σ v := congrFun hEq ⟨v, ⟨z, hzv, hzΩ⟩⟩; rw [hv]
      simpa only [mem_triangularCrossingEvent, hreg] using hσ'⟩
  rw [hpre]; exact (Measurable.of_eval fun v : F ↦ measurable_pi_apply v.val)
    (Set.Countable.measurableSet (Set.to_countable _))

/-- Every crossing probability lies in $[0, 1]$. -/
theorem triangularCrossingProb_mem_Icc (Ω A₁ A₂ : Set ℂ) (δ : ℝ) (p : unitInterval) :
    triangularCrossingProb Ω A₁ A₂ δ p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨measureReal_nonneg, by rw [triangularCrossingProb_def, measureReal_def]; exact
    ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)⟩

/-- Stochastic monotonicity of `triangularCrossingProb` in $p \in [0, 1]$ on bounded domains. -/
theorem triangularCrossingProb_mono_prob {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω) (A₁ A₂ : Set ℂ)
    {δ : ℝ} (hδ : 0 < δ) {p q : unitInterval} (hpq : p ≤ q) :
    triangularCrossingProb Ω A₁ A₂ δ p ≤ triangularCrossingProb Ω A₁ A₂ δ q :=
  bernoulliHomMeasure_real_mono_of_isUpperSet hpq (isUpperSet_triangularCrossingEvent Ω A₁ A₂ δ)
    (measurableSet_triangularCrossingEvent hΩ A₁ A₂ hδ)

/-- Monotonicity of `triangularCrossingProb` under enlarging $\Omega$, $A_1$, and $A_2$. -/
theorem triangularCrossingProb_mono_arcs {Ω Ω' A₁ A₁' A₂ A₂' : Set ℂ} (hΩ : Ω ⊆ Ω')
    (hA₁ : A₁ ⊆ A₁') (hA₂ : A₂ ⊆ A₂') (δ : ℝ) (p : unitInterval) :
    triangularCrossingProb Ω A₁ A₂ δ p ≤ triangularCrossingProb Ω' A₁' A₂' δ p :=
  measureReal_mono fun _ ⟨γ, hcont, h0, h1, hmem⟩ ↦
    ⟨γ, hcont, hA₁ h0, hA₂ h1, fun t ht ↦ ⟨hΩ (hmem t ht).1, (hmem t ht).2⟩⟩

private lemma mem_triangularCrossingEvent_map {Ω A₁ A₂ : Set ℂ} {δ δ' : ℝ}
    {σ σ' : (ℤ × ℤ) → Bool} {f : ℂ → ℂ} (hf : Continuous f)
    (hreg : ∀ z ∈ triangularOpenRegion δ σ, f z ∈ triangularOpenRegion δ' σ')
    (h : σ ∈ triangularCrossingEvent Ω A₁ A₂ δ) :
    σ' ∈ triangularCrossingEvent (f '' Ω) (f '' A₁) (f '' A₂) δ' :=
  let ⟨γ, hc, h0, h1, hm⟩ := h
  ⟨f ∘ γ, hf.continuousOn.comp hc (Set.mapsTo_univ _ _), ⟨γ 0, h0, rfl⟩, ⟨γ 1, h1, rfl⟩,
    fun t ht ↦ ⟨⟨γ t, (hm t ht).1, rfl⟩, hreg (γ t) (hm t ht).2⟩⟩

/-- Scaling invariance of `triangularCrossingProb` under positive dilations $z \mapsto c z$. -/
theorem triangularCrossingProb_scale {Ω A₁ A₂ : Set ℂ} {c δ : ℝ} (hc : 0 < c) (p : unitInterval) :
    triangularCrossingProb ((fun z : ℂ ↦ (c : ℂ) * z) '' Ω)
        ((fun z : ℂ ↦ (c : ℂ) * z) '' A₁) ((fun z : ℂ ↦ (c : ℂ) * z) '' A₂) (c * δ) p =
      triangularCrossingProb Ω A₁ A₂ δ p := by
  have hne : (c : ℂ) ≠ 0 := ofReal_ne_zero.mpr hc.ne'
  rw [triangularCrossingProb_def, triangularCrossingProb_def]; congr 1; ext σ
  refine ⟨fun h ↦ ?_, mem_triangularCrossingEvent_map (f := fun z : ℂ ↦ (c : ℂ) * z)
    (continuous_const.mul continuous_id) fun _ hz ↦
      let ⟨v, hv, hzv⟩ := mem_triangularOpenRegion.mp hz
      mem_triangularOpenRegion.mpr ⟨v, hv, (mem_triangularVoronoiCell_scale hc δ v _).mpr hzv⟩⟩
  have himg : ∀ S : Set ℂ, (fun z : ℂ ↦ (c : ℂ)⁻¹ * z) '' ((fun z : ℂ ↦ (c : ℂ) * z) '' S) = S :=
    fun _ ↦ by ext _; simp [inv_mul_cancel_left₀ hne]
  simpa only [himg] using mem_triangularCrossingEvent_map (f := fun z : ℂ ↦ (c : ℂ)⁻¹ * z)
    (continuous_const.mul continuous_id) (fun _ hz ↦ by
      obtain ⟨v, hv, hzv⟩ := mem_triangularOpenRegion.mp hz
      exact mem_triangularOpenRegion.mpr ⟨v, hv, (mem_triangularVoronoiCell_scale hc δ v _).mp
        (by simpa [mul_inv_cancel_left₀ hne] using hzv)⟩) h

/-- Conjugation symmetry of `triangularCrossingProb` on bounded domains for $\delta > 0$. -/
theorem triangularCrossingProb_conj {Ω : Set ℂ} (hΩ : Bornology.IsBounded Ω) (A₁ A₂ : Set ℂ)
    {δ : ℝ} (hδ : 0 < δ) (p : unitInterval) :
    triangularCrossingProb (starRingEnd ℂ '' Ω) (starRingEnd ℂ '' A₁) (starRingEnd ℂ '' A₂) δ p =
      triangularCrossingProb Ω A₁ A₂ δ p := by
  let pb : ((ℤ × ℤ) → Bool) → ((ℤ × ℤ) → Bool) := fun σ v ↦ σ (triangularConj v)
  have hreg : ∀ (σ : (ℤ × ℤ) → Bool) (z : ℂ), z ∈ triangularOpenRegion δ σ →
      starRingEnd ℂ z ∈ triangularOpenRegion δ (pb σ) := fun _ z hz ↦
    let ⟨v, hv, hzv⟩ := mem_triangularOpenRegion.mp hz
    mem_triangularOpenRegion.mpr ⟨triangularConj v, by simpa [pb, triangularConj_involutive v] using
      hv, (mem_triangularVoronoiCell_conj δ v z).mpr hzv⟩
  have hpre : triangularCrossingEvent (starRingEnd ℂ '' Ω) (starRingEnd ℂ '' A₁)
      (starRingEnd ℂ '' A₂) δ = pb ⁻¹' triangularCrossingEvent Ω A₁ A₂ δ := Set.ext fun σ ↦
    ⟨fun h ↦ by
      have himg : ∀ S : Set ℂ, starRingEnd ℂ '' (starRingEnd ℂ '' S) = S := fun _ ↦ by ext _; simp
      simpa only [Set.mem_preimage, himg] using
        mem_triangularCrossingEvent_map continuous_conj (hreg σ) h,
    fun h ↦ by
      have hpb : pb (pb σ) = σ := funext fun v ↦ by simp [pb, triangularConj_involutive v]
      simpa only [hpb] using mem_triangularCrossingEvent_map continuous_conj (hreg _) h⟩
  rw [triangularCrossingProb_def, triangularCrossingProb_def, SimpleGraph.siteMeasure_def, hpre,
    ← map_measureReal_apply (Measurable.of_eval fun v ↦ measurable_pi_apply (triangularConj v))
      (measurableSet_triangularCrossingEvent hΩ A₁ A₂ hδ),
    SimpleGraph.map_precomp_bernoulliHomMeasure triangularConj_involutive.injective p]

/-- The critical site-percolation probability $p_c = 1 / 2 \in [0, 1]$ on the planar triangular
lattice. -/
def criticalTriangularSiteProb : unitInterval := ⟨(1 : ℝ) / 2, by norm_num⟩

/-- Definitional expansion of `criticalTriangularSiteProb`. -/
theorem criticalTriangularSiteProb_def :
    criticalTriangularSiteProb = ⟨(1 : ℝ) / 2, by norm_num⟩ := rfl

/-- Real coercion value `(criticalTriangularSiteProb : ℝ) = 1 / 2`. -/
@[simp, grind =] theorem criticalTriangularSiteProb_coe :
    (criticalTriangularSiteProb : ℝ) = 1 / 2 := rfl
end TriangularCrossingEvents

/-! ### 4. Base Cases (under standard Lean axioms) and Hypothesis-Sharpness Counterexamples -/

section StandardAxiomsBaseCasesAndSharpness
/-- **Base Case (under standard Lean axioms) 1**: Crossing into an empty target arc has probability
$0$. -/
@[simp] theorem triangularCrossingProb_empty_right (Ω A₁ : Set ℂ) (δ : ℝ) (p : unitInterval) :
    triangularCrossingProb Ω A₁ ∅ δ p = 0 := by
  rw [triangularCrossingProb_def, Set.eq_empty_of_forall_notMem
    (s := triangularCrossingEvent Ω A₁ ∅ δ) fun _ ⟨_, _, _, h1, _⟩ ↦ h1, measureReal_empty]

/-- **Base Case (under standard Lean axioms) 1 (scaling limit)**: Empty-arc crossing probabilities
tend to $0$. -/
theorem tendsto_triangularCrossingProb_empty_right (Ω A₁ : Set ℂ) (p : unitInterval) :
    Tendsto (fun δ : ℝ ↦ triangularCrossingProb Ω A₁ ∅ δ p) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  simp_rw [triangularCrossingProb_empty_right]; exact tendsto_const_nhds

/-- **Base Case (under standard Lean axioms) 2**: At coarse mesh $\delta = 3$, `equilateralTriangle`
lies strictly
inside the origin Voronoi cell, so the crossing probability equals $p$ (and $1 / 2$ at
criticality). -/
theorem triangularCrossingProb_coarse_equilateralTriangle {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1)
    (p : unitInterval) :
    triangularCrossingProb equilateralTriangle (segment ℝ (0 : ℂ) 1)
      (segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex) 3 p =
      (p : ℝ) := by
  have hge2 : ∀ {z : ℂ}, ‖z‖ ≤ 1 → ∀ {u : ℤ × ℤ}, u ≠ 0 →
      2 ≤ dist z (((3 : ℝ) : ℂ) * triangularEmbed u) := fun {z} hz {u} hu ↦ by
    rw [Complex.dist_eq, norm_sub_rev]
    have h3 : 3 ≤ ‖((3 : ℝ) : ℂ) * triangularEmbed u‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
      linarith [one_le_norm_triangularEmbed_of_ne_zero hu]
    linarith [norm_sub_norm_le (((3 : ℝ) : ℂ) * triangularEmbed u) z]
  have hcell : ∀ z ∈ equilateralTriangle, ∀ u : ℤ × ℤ, z ∈ triangularVoronoiCell 3 u ↔ u = 0 := by
    intro z hz u; have hz1 := (norm_lt_one_of_mem_equilateralTriangle hz).le
    have h0 : dist z (((3 : ℝ) : ℂ) * triangularEmbed 0) ≤ 1 := by simpa [dist_zero_right] using hz1
    exact ⟨fun hzu ↦ by_contra fun hu0 ↦ by linarith [hzu 0, hge2 hz1 hu0], fun hu w ↦ by
      subst hu; exact if hw : w = 0 then by subst hw; exact le_rfl else by linarith [hge2 hz1 hw]⟩
  have hev : triangularCrossingEvent equilateralTriangle (segment ℝ (0 : ℂ) 1)
      (segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex) equilateralTopVertex) 3 =
      {σ : (ℤ × ℤ) → Bool | σ 0 = true} := Set.ext fun σ ↦
    ⟨fun ⟨γ, _, _, _, hm⟩ ↦ let ⟨hT, hR⟩ := hm (1 / 2) (by norm_num)
      let ⟨v, hv, hzv⟩ := mem_triangularOpenRegion.mp hR; (hcell (γ (1 / 2)) hT v).mp hzv ▸ hv,
    fun hσ0 ↦ let ⟨γ, hc, h0, h1, _, hIoo⟩ := exists_linear_path_equilateralTriangle hx
      ⟨γ, hc, h0, h1, fun t ht ↦ ⟨hIoo t ht, mem_triangularOpenRegion.mpr
        ⟨0, hσ0, (hcell (γ t) (hIoo t ht) 0).mpr rfl⟩⟩⟩⟩
  rw [triangularCrossingProb_def, SimpleGraph.siteMeasure_def, bernoulliHomMeasure_def, hev,
    bernoulliProdMeasure_real_eval_true]

/-- **Base Case (under standard Lean axioms) 3a**: At $p = 0$, every crossing probability vanishes
identically. -/
@[simp] theorem triangularCrossingProb_zero (Ω A₁ A₂ : Set ℂ) (δ : ℝ) :
    triangularCrossingProb Ω A₁ A₂ δ 0 = 0 := by
  have hsub : triangularCrossingEvent Ω A₁ A₂ δ ⊆
      ⋃ v : ℤ × ℤ, {σ : (ℤ × ℤ) → Bool | σ v = true} := fun _ ⟨_, _, _, _, hm⟩ ↦
    let ⟨v, hv, _⟩ := mem_triangularOpenRegion.mp (hm (1 / 2) (by norm_num)).2
    Set.mem_iUnion.mpr ⟨v, hv⟩
  rw [triangularCrossingProb_def, measureReal_def, Measure.mono_null hsub (measure_iUnion_null
    fun _ ↦ by rw [SimpleGraph.siteMeasure_def, bernoulliHomMeasure_def,
      bernoulliProdMeasure_eval_true]; simp), ENNReal.toReal_zero]

/-- **Base Case (under standard Lean axioms) 3b**: At $p = 1$, every conformal Jordan quadrilateral
has crossing
probability identically $1$ for all $\delta > 0$. -/
theorem triangularCrossingProb_one_of_conformal {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {δ : ℝ} (hδ : 0 < δ) :
    triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
      (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
        equilateralTopVertex) δ 1 = 1 := by
  have : CompactSpace (closure Ω) := isCompact_iff_compactSpace.mp hΩ.isCompact_closure
  let e : closure Ω ≃ₜ closure equilateralTriangle :=
    Continuous.homeoOfEquivCompactToT2 (f := hφ_cl.equiv φ) (hφ_cont.mapsToRestrict hφ_cl.mapsTo)
  obtain ⟨γ₀, hγ₀_c, hγ₀_0, hγ₀_1, hγ₀_cl, hγ₀_Ioo⟩ := exists_linear_path_equilateralTriangle hx
  let cl : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hcm : ∀ t, cl t ∈ Set.Icc (0 : ℝ) 1 := fun _ ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let γ : ℝ → ℂ := fun t ↦ (e.symm ⟨γ₀ (cl t), hγ₀_cl (cl t) (hcm t)⟩ : ℂ)
  have hφ_γ : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ (γ t) = γ₀ t := fun t ht ↦ by
    have hv : φ (γ t) = γ₀ (cl t) := congrArg Subtype.val (e.apply_symm_apply _)
    rwa [show cl t = t by simp [cl, min_eq_right ht.2, max_eq_right ht.1]] at hv
  have hmem : (fun _ : ℤ × ℤ ↦ true) ∈ triangularCrossingEvent Ω
      (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
      (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
        equilateralTopVertex) δ :=
    ⟨γ, (continuous_subtypeVal.comp (e.symm.continuous.comp (Continuous.subtype_mk
        (hγ₀_c.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hcm)
        _))).continuousOn,
      ⟨(e.symm _).property, by simpa [hφ_γ 0 ⟨le_rfl, zero_le_one⟩] using hγ₀_0⟩,
      ⟨(e.symm _).property, by simpa [hφ_γ 1 ⟨zero_le_one, le_rfl⟩] using hγ₀_1⟩, fun t ht ↦
      ⟨by obtain ⟨z, hzΩ, hzEq⟩ := hφ_bij.surjOn (hγ₀_Ioo t ht)
          have hEq : γ t = z := hφ_cl.injOn (e.symm _).property (subset_closure hzΩ)
            ((hφ_γ t ⟨ht.1.le, ht.2.le⟩).trans hzEq.symm)
          exact hEq ▸ hzΩ, by rw [triangularOpenRegion_true hδ]; trivial⟩⟩
  rw [triangularCrossingProb_def, SimpleGraph.siteMeasure_def, bernoulliHomMeasure_one,
    measureReal_def, Measure.dirac_apply' _ (measurableSet_triangularCrossingEvent hΩ.isBounded
      _ _ hδ), Set.indicator_of_mem hmem, Pi.one_apply, ENNReal.toReal_one]

/-- **Sharpness (under standard Lean axioms) Counterexample 1**: At $p = 0$, the crossing
  probability
cannot tend to
any nonzero $x \ne 0$. -/
theorem not_tendsto_triangularCrossingProb_zero (Ω A₁ A₂ : Set ℂ) {x : ℝ} (hx : x ≠ 0) :
    ¬ Tendsto (fun δ : ℝ ↦ triangularCrossingProb Ω A₁ A₂ δ 0) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun h ↦ by
  simp_rw [triangularCrossingProb_zero] at h; exact hx (tendsto_nhds_unique h tendsto_const_nhds)

/-- **Sharpness (under standard Lean axioms) Counterexample 2**: At $p = 1$, a conformal Jordan
quadrilateral crossing
probability cannot tend to any $x \in (0, 1)$. -/
theorem not_tendsto_triangularCrossingProb_one {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω)
    {φ : ℂ → ℂ} (hφ_cont : ContinuousOn φ (closure Ω)) (hφ_bij : Set.BijOn φ Ω equilateralTriangle)
    (hφ_cl : Set.BijOn φ (closure Ω) (closure equilateralTriangle))
    {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ Tendsto (fun δ : ℝ ↦
      triangularCrossingProb Ω (closure Ω ∩ φ ⁻¹' segment ℝ (0 : ℂ) 1)
        (closure Ω ∩ φ ⁻¹' segment ℝ (((1 - x : ℝ) : ℂ) * equilateralTopVertex)
          equilateralTopVertex) δ 1) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun h ↦ by
  have h1 := (tendsto_const_nhds (x := (1 : ℝ)) (f := 𝓝[>] (0 : ℝ))).congr'
    (Filter.eventually_of_mem self_mem_nhdsWithin fun _ hδ ↦
      (triangularCrossingProb_one_of_conformal hΩ hφ_cont hφ_bij hφ_cl hx hδ).symm)
  linarith [tendsto_nhds_unique h h1, hx.2]

/-- **Sharpness (under standard Lean axioms) Counterexample 3**: No crossing probability can tend to
$x \notin [0, 1]$. -/
theorem not_tendsto_triangularCrossingProb_of_notMem_Icc (Ω A₁ A₂ : Set ℂ) (p : unitInterval)
    {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    ¬ Tendsto (fun δ : ℝ ↦ triangularCrossingProb Ω A₁ A₂ δ p) (𝓝[>] (0 : ℝ)) (𝓝 x) := fun h ↦
  hx (isClosed_Icc.mem_of_tendsto h (Filter.Eventually.of_forall fun δ ↦
    triangularCrossingProb_mem_Icc Ω A₁ A₂ δ p))
end StandardAxiomsBaseCasesAndSharpness

/-! ### 5. standard Lean axioms Conjugation Bridge for Complementary Crossings -/

section ConjugationHelpers
/-- Complex conjugation preserves `TauCeti.IsJordanDomain`. -/
theorem isJordanDomain_conj {Ω : Set ℂ} (hΩ : TauCeti.IsJordanDomain Ω) :
    TauCeti.IsJordanDomain (starRingEnd ℂ '' Ω) := by
  let e : ℂ ≃ₜ ℂ := Complex.conjCLE.toHomeomorph
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mp hΩ.isBounded
  exact ⟨e.isOpenMap Ω hΩ.isOpen, hΩ.isConnected.image _ Complex.continuous_conj.continuousOn,
    (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).mpr ⟨R, fun _ ⟨_, hz, hzEq⟩ ↦
      hzEq ▸ by simpa [Metric.mem_closedBall, dist_zero_right] using hR hz⟩,
    by rw [show starRingEnd ℂ '' Ω = e '' Ω from rfl, ← e.image_frontier]
       exact hΩ.isJordanCurve_frontier.image_homeomorph e⟩

/-- Conjugating a holomorphic map with `equilateralReflection` on the left and complex
conjugation on the right preserves holomorphicity. -/
theorem differentiableOn_equilateralReflection_comp_conj {Ω : Set ℂ} (hΩ : IsOpen Ω)
    {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ Ω) :
    DifferentiableOn ℂ (fun z : ℂ ↦ equilateralReflection (φ (starRingEnd ℂ z)))
      (starRingEnd ℂ '' Ω) := by
  rintro _ ⟨w₀, hw₀, rfl⟩
  let z₀ := starRingEnd ℂ w₀; let c := deriv φ (starRingEnd ℂ z₀)
  have hconj : HasDerivAt (fun z : ℂ ↦ starRingEnd ℂ (φ (starRingEnd ℂ z)))
      (starRingEnd ℂ c) z₀ := by
    have hφd := (show DifferentiableAt ℂ φ (starRingEnd ℂ z₀) by
      simpa [z₀] using hφ.differentiableAt (hΩ.mem_nhds hw₀)).hasDerivAt
    rw [hasDerivAt_iff_tendsto] at hφd ⊢
    refine (hφd.comp (Complex.continuous_conj.tendsto z₀)).congr fun z ↦ ?_
    have hsub : starRingEnd ℂ (φ (starRingEnd ℂ z)) - starRingEnd ℂ (φ (starRingEnd ℂ z₀)) -
        (z - z₀) • starRingEnd ℂ c = starRingEnd ℂ (φ (starRingEnd ℂ z) - φ (starRingEnd ℂ z₀) -
          (starRingEnd ℂ z - starRingEnd ℂ z₀) • c) := by simp [smul_eq_mul]
    simp only [Function.comp_apply, hsub, Complex.norm_conj,
      show ‖starRingEnd ℂ z - starRingEnd ℂ z₀‖ = ‖z - z₀‖ by rw [← map_sub, Complex.norm_conj]]
    rfl
  rw [show (fun z : ℂ ↦ equilateralReflection (φ (starRingEnd ℂ z))) =
      fun z : ℂ ↦ 1 + starRingEnd ℂ equilateralTopVertex * (starRingEnd ℂ (φ (starRingEnd ℂ z)) -
        1) by ext z; simp [equilateralReflection_def]]
  exact ((differentiableAt_const _).add ((differentiableAt_const _).mul
    (hconj.differentiableAt.sub (differentiableAt_const _)))).differentiableWithinAt

/-- Pulling back a boundary arc along `equilateralReflection ∘ φ ∘ conj` conjugates the preimage
of the reflected arc. -/
theorem conj_preimage_reflection_arc (Ω S T : Set ℂ) (φ : ℂ → ℂ)
    (hST : equilateralReflection '' S = T) :
    closure (starRingEnd ℂ '' Ω) ∩
        (fun z ↦ equilateralReflection (φ (starRingEnd ℂ z))) ⁻¹' S =
      starRingEnd ℂ '' (closure Ω ∩ φ ⁻¹' T) := by
  have hcl : closure (starRingEnd ℂ '' Ω) = starRingEnd ℂ '' closure Ω :=
    (Complex.conjCLE.toHomeomorph.image_closure Ω).symm
  ext z; rw [hcl, ← hST]; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_image]
  exact ⟨fun ⟨⟨w, hw, hwEq⟩, hseg⟩ ↦ ⟨w, ⟨hw, equilateralReflection (φ w),
      by simpa [← hwEq] using hseg, equilateralReflection_involutive (φ w)⟩, hwEq⟩,
    fun ⟨w, ⟨hw, y, hy, hyEq⟩, hwEq⟩ ↦ ⟨⟨w, hw, hwEq⟩, by
      simpa [← hwEq, ← hyEq, equilateralReflection_involutive y] using hy⟩⟩
end ConjugationHelpers

end ProbabilityTheory
