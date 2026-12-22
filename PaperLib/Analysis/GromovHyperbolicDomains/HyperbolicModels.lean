module

public import PaperLib.Analysis.GromovHyperbolicDomains.GromovHyperbolic
public import PaperLib.Analysis.GromovHyperbolicDomains.QuasihyperbolicMetric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import TauCeti.Analysis.Complex.Conformal.Poincare.MetricSpace

import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Geometry.Euclidean.Inversion.Basic

/-!
# Hilbert Hyperbolic Model Domains and Hästö's Distance-Ratio Dichotomy

Global metric geometry and Gromov hyperbolicity of the Hilbert upper half-space
$\mathbb{H}(E) \subseteq E \times_{\ell^2} \mathbb{R}$ and Poincaré ball $B_E(0, 1) \subseteq E$
over any real inner product space $E$, linked via the inverse stereographic hemisphere lift;
specialization to Mathlib's `UpperHalfPlane` and TauCeti's `TauCeti.PoincareDisc`; sharp
$2$-bi-Lipschitz `Metric.distRatio` comparison on $\mathbb{H}(E)$; and Hästö's distance-ratio
dichotomy between single-puncture spaces and multi-boundary-point domains.

## Main declarations

- `Metric.upperHalfSpaceSet`, `Metric.upperHalfSpaceReflect`, `Metric.PoincareHalfSpace`,
  `Metric.PoincareBall`, `Metric.poincareBallLift`, `Metric.dist_poincareBallLift`:
  Hilbert upper half-space $\mathbb{H}(E)$, Poincaré unit ball $B_E(0, 1)$, and hemisphere lift.
- `Metric.isDeltaHyperbolic_poincareHalfSpace`, `Metric.isDeltaHyperbolic_poincareBall`,
  `Metric.upperHalfPlaneIsoPoincareHalfSpace`, `Metric.isDeltaHyperbolic_upperHalfPlane`,
  `Metric.hyperbolicDist_eq_arsinh`, `Metric.poincareDiscIsoPoincareBall`,
  `Metric.isDeltaHyperbolic_poincareDisc`: $(\log 8)$- and $(\frac{1}{2}\log 8)$-hyperbolicity.
- `Metric.boundaryDist_upperHalfSpaceSet`, `Metric.distRatio_le_dist_poincareHalfSpace`,
  `Metric.half_distRatio_le_dist_poincareHalfSpace`,
  `Metric.dist_poincareHalfSpace_le_two_mul_distRatio`: sharp $2$-bi-Lipschitz `distRatio` bounds.
- `Metric.abs_log_dist_sub_le_distRatio_compl_singleton`,
  `Metric.distRatio_compl_singleton_le_abs_log_dist_sub_add_log_three`,
  `Metric.isDeltaHyperbolic_compl_singleton_distRatio`,
  `Metric.not_isDeltaHyperbolic_upperHalfSpace_real_distRatio`,
  `Metric.upperHalfSpace_real_biLipschitz_not_isGromovHyperbolicSpace`,
  `Metric.doublyPuncturedPlane`, `Metric.not_isDeltaHyperbolic_doublyPuncturedPlane_distRatio`:
  Hästö's $(\log 3)$-hyperbolicity vs. multi-boundary non-hyperbolicity.
-/

@[expose] public section

namespace Metric

open Set
open scoped ComplexConjugate InnerProductSpace

/-! ### Hilbert upper half-space and boundary reflection -/

/-- Open upper half-space $\mathbb{H}(E)$ of points $(x, t)$ with $t > 0$. -/
def upperHalfSpaceSet (E : Type*) : Set (WithLp 2 (E × ℝ)) := {p | 0 < p.snd}

lemma upperHalfSpaceSet_def (E : Type*) :
    upperHalfSpaceSet E = {p : WithLp 2 (E × ℝ) | 0 < p.snd} := rfl

@[simp, grind =] lemma mem_upperHalfSpaceSet_iff {E : Type*} {p : WithLp 2 (E × ℝ)} :
    p ∈ upperHalfSpaceSet E ↔ 0 < p.snd := Iff.rfl

/-- The upper half-space $\mathbb{H}(E)$ is open in $E \times_{\ell^2} \mathbb{R}$. -/
theorem isOpen_upperHalfSpaceSet {E : Type*} [TopologicalSpace E] :
    IsOpen (upperHalfSpaceSet E) := isOpen_lt continuous_const (WithLp.continuous_snd 2 E ℝ)

/-- Whenever $E$ is nonempty, $\mathbb{H}(E)$ is nonempty. -/
theorem upperHalfSpaceSet_nonempty {E : Type*} [Nonempty E] : (upperHalfSpaceSet E).Nonempty :=
  let ⟨x⟩ := ‹Nonempty E›; ⟨WithLp.toLp 2 (x, 1), by simp⟩

/-- Whenever $E$ is nonempty, $(\mathbb{H}(E))^c$ is nonempty. -/
theorem upperHalfSpaceSet_compl_nonempty {E : Type*} [Nonempty E] :
    (upperHalfSpaceSet E)ᶜ.Nonempty := let ⟨x⟩ := ‹Nonempty E›; ⟨WithLp.toLp 2 (x, 0), by simp⟩

/-- Reflection $\bar{p} = (x, -t)$ across $E \times \{0\}$ in `WithLp 2 (E × ℝ)`. -/
def upperHalfSpaceReflect {E : Type*} (p : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (p.fst, -p.snd)

lemma upperHalfSpaceReflect_def {E : Type*} (p : WithLp 2 (E × ℝ)) :
    upperHalfSpaceReflect p = WithLp.toLp 2 (p.fst, -p.snd) := rfl

@[simp, grind =] lemma upperHalfSpaceReflect_fst {E : Type*} (p : WithLp 2 (E × ℝ)) :
    (upperHalfSpaceReflect p).fst = p.fst := rfl

@[simp, grind =] lemma upperHalfSpaceReflect_snd {E : Type*} (p : WithLp 2 (E × ℝ)) :
    (upperHalfSpaceReflect p).snd = -p.snd := rfl

@[simp, grind =] lemma upperHalfSpaceReflect_involutive {E : Type*} (p : WithLp 2 (E × ℝ)) :
    upperHalfSpaceReflect (upperHalfSpaceReflect p) = p :=
  WithLp.ofLp_injective 2 (Prod.ext rfl (neg_neg p.snd))

private lemma dist_upperHalfSpaceReflect_comm {E : Type*} [SeminormedAddCommGroup E]
    (p q : WithLp 2 (E × ℝ)) :
    dist (upperHalfSpaceReflect p) q = dist p (upperHalfSpaceReflect q) := by
  simp only [WithLp.prod_dist_eq_of_L2, upperHalfSpaceReflect_fst, upperHalfSpaceReflect_snd,
    Real.dist_eq, sq_abs]; congr 1; ring

private lemma dist_upperHalfSpaceReflect_both {E : Type*} [SeminormedAddCommGroup E]
    (p q : WithLp 2 (E × ℝ)) :
    dist (upperHalfSpaceReflect p) (upperHalfSpaceReflect q) = dist p q := by
  simp only [WithLp.prod_dist_eq_of_L2, upperHalfSpaceReflect_fst, upperHalfSpaceReflect_snd,
    Real.dist_eq, sq_abs]; congr 1; ring

private lemma dist_self_upperHalfSpaceReflect {E : Type*} [SeminormedAddCommGroup E]
    (p : WithLp 2 (E × ℝ)) : dist p (upperHalfSpaceReflect p) = 2 * |p.snd| := by
  simp only [WithLp.prod_dist_eq_of_L2, upperHalfSpaceReflect_fst, upperHalfSpaceReflect_snd,
    dist_self, Real.dist_eq, sub_neg_eq_add]
  have hsq : (0 : ℝ) ^ 2 + |p.snd + p.snd| ^ 2 = (2 * |p.snd|) ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs]; ring
  rw [hsq, Real.sqrt_sq (by positivity)]

private lemma dist_upperHalfSpaceReflect_sq {E : Type*} [SeminormedAddCommGroup E]
    (p q : WithLp 2 (E × ℝ)) :
    dist p (upperHalfSpaceReflect q) ^ 2 = dist p q ^ 2 + 4 * p.snd * q.snd := by
  rw [WithLp.prod_dist_eq_of_L2, WithLp.prod_dist_eq_of_L2, upperHalfSpaceReflect_fst,
    upperHalfSpaceReflect_snd, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]; ring

private lemma dist_le_dist_upperHalfSpaceReflect {E : Type*} [SeminormedAddCommGroup E]
    {p q : WithLp 2 (E × ℝ)} (hp : 0 ≤ p.snd) (hq : 0 ≤ q.snd) :
    dist p q ≤ dist p (upperHalfSpaceReflect q) := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, dist_upperHalfSpaceReflect_sq]
  linarith [mul_nonneg (mul_nonneg (by positivity : (0 : ℝ) ≤ 4) hp) hq]

/-! ### Poincaré upper half-space model and its $(\log 8)$-Gromov hyperbolicity -/

/-- Hilbert upper half-space $\mathbb{H}(E)$ as a type synonym for `Metric.upperHalfSpaceSet E`. -/
def PoincareHalfSpace (E : Type*) : Type _ := upperHalfSpaceSet E

namespace PoincareHalfSpace

/-- Reinterpret an element of `Metric.upperHalfSpaceSet E` in `Metric.PoincareHalfSpace E`. -/
def ofSubtype {E : Type*} : upperHalfSpaceSet E ≃ PoincareHalfSpace E := Equiv.refl _

/-- Reinterpret a point of `Metric.PoincareHalfSpace E` in `Metric.upperHalfSpaceSet E`. -/
def toSubtype {E : Type*} : PoincareHalfSpace E ≃ upperHalfSpaceSet E := Equiv.refl _

lemma ofSubtype_def {E : Type*} :
    (ofSubtype : upperHalfSpaceSet E ≃ PoincareHalfSpace E) = Equiv.refl _ := rfl

lemma toSubtype_def {E : Type*} :
    (toSubtype : PoincareHalfSpace E ≃ upperHalfSpaceSet E) = Equiv.refl _ := rfl

@[simp, grind =] lemma toSubtype_ofSubtype {E : Type*} (p : upperHalfSpaceSet E) :
    toSubtype (ofSubtype p) = p := rfl

@[simp, grind =] lemma ofSubtype_toSubtype {E : Type*} (p : PoincareHalfSpace E) :
    ofSubtype (toSubtype p) = p := rfl

@[simp] lemma toSubtype_symm {E : Type*} : (toSubtype (E := E)).symm = ofSubtype := rfl

@[simp] lemma ofSubtype_symm {E : Type*} : (ofSubtype (E := E)).symm = toSubtype := rfl

@[simp, grind =] lemma val_ofSubtype {E : Type*} (p : upperHalfSpaceSet E) :
    (ofSubtype p).val = p.val := rfl

@[simp, grind =] lemma val_toSubtype {E : Type*} (p : PoincareHalfSpace E) :
    (toSubtype p).val = p.val := rfl

/-- The vertical height coordinate $t > 0$ of $(x, t) \in \mathbb{H}(E)$. -/
def height {E : Type*} (p : PoincareHalfSpace E) : ℝ := p.val.snd

lemma height_def {E : Type*} (p : PoincareHalfSpace E) : p.height = p.val.snd := rfl

@[simp, grind =] lemma height_ofSubtype {E : Type*} (p : upperHalfSpaceSet E) :
    (ofSubtype p).height = p.val.snd := rfl

/-- Every point of `Metric.PoincareHalfSpace E` has strictly positive vertical height. -/
theorem height_pos {E : Type*} (p : PoincareHalfSpace E) : 0 < p.height := p.property

/-- Whenever $E$ is nonempty, $\mathbb{H}(E)$ contains at least two distinct points. -/
instance instNontrivial {E : Type*} [Nonempty E] : Nontrivial (PoincareHalfSpace E) := by
  obtain ⟨x⟩ := ‹Nonempty E›
  refine ⟨ofSubtype ⟨WithLp.toLp 2 (x, 1), by simp⟩,
    ofSubtype ⟨WithLp.toLp 2 (x, 2), by simp⟩, fun h ↦ ?_⟩
  have hsnd := congrArg (fun q : PoincareHalfSpace E ↦ q.val.snd) h; norm_num at hsnd

section Dist

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Global hyperbolic distance $2\,\mathrm{arsinh}(\mathrm{dist}(p, q) / (2\sqrt{p_2 q_2}))$. -/
noncomputable instance instDist : Dist (PoincareHalfSpace E) where
  dist p q := 2 * Real.arsinh (dist p.val q.val / (2 * Real.sqrt (p.val.snd * q.val.snd)))

/-- Explicit formula for hyperbolic distance on `Metric.PoincareHalfSpace`. -/
@[simp, grind =] theorem dist_eq (p q : PoincareHalfSpace E) :
    dist p q = 2 * Real.arsinh (dist p.val q.val / (2 * Real.sqrt (p.val.snd * q.val.snd))) := rfl

/-- Formula for $\sinh(d_{\mathbb{H}(E)}(p, q) / 2)$ via chordal distance and heights. -/
theorem sinh_half_dist (p q : PoincareHalfSpace E) :
    Real.sinh (dist p q / 2) = dist p.val q.val / (2 * Real.sqrt (p.val.snd * q.val.snd)) := by
  rw [dist_eq, mul_div_cancel_left₀ _ two_ne_zero, Real.sinh_arsinh]

/-- Formula for $\cosh(d_{\mathbb{H}(E)}(p, q) / 2)$ via `Metric.upperHalfSpaceReflect`. -/
theorem cosh_half_dist (p q : PoincareHalfSpace E) :
    Real.cosh (dist p q / 2) =
      dist p.val (upperHalfSpaceReflect q.val) / (2 * Real.sqrt (p.val.snd * q.val.snd)) := by
  have hp : 0 < p.val.snd := p.property; have hq : 0 < q.val.snd := q.property
  rw [← sq_eq_sq₀ (Real.cosh_pos _).le (by positivity), Real.cosh_sq', sinh_half_dist, div_pow,
    div_pow, one_add_div (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    dist_upperHalfSpaceReflect_sq]; ring_nf

/-- Formula for $\exp(d_{\mathbb{H}(E)}(p, q) / 2)$ via chordal and reflected distances. -/
theorem exp_half_dist (p q : PoincareHalfSpace E) :
    Real.exp (dist p q / 2) =
      (dist p.val q.val + dist p.val (upperHalfSpaceReflect q.val)) /
        (2 * Real.sqrt (p.val.snd * q.val.snd)) := by
  rw [← Real.sinh_add_cosh, sinh_half_dist, cosh_half_dist, add_div]

end Dist

/-- Poincaré hyperbolic `MetricSpace` on $\mathbb{H}(E)$ for a real inner product space $E$. -/
noncomputable instance instMetricSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : MetricSpace (PoincareHalfSpace E) where
  dist := dist
  dist_self p := by simp [dist_eq]
  dist_comm p q := by simp only [dist_eq, dist_comm p.val q.val, mul_comm p.val.snd q.val.snd]
  dist_triangle a b c := by
    have ha : 0 < a.val.snd := a.property; have hb : 0 < b.val.snd :=
        b.property; have hc : 0 < c.val.snd := c.property
    have hle_sinh : Real.sinh (dist a c / 2) ≤ Real.sinh ((dist a b + dist b c) / 2) := by
      rw [add_div, Real.sinh_add, sinh_half_dist, sinh_half_dist, cosh_half_dist, sinh_half_dist,
        cosh_half_dist, div_mul_div_comm, div_mul_div_comm, ← add_div]
      have hden_eq :
          2 * Real.sqrt (a.val.snd * b.val.snd) * (2 * Real.sqrt (b.val.snd * c.val.snd)) =
            (2 * Real.sqrt (a.val.snd * c.val.snd)) * (2 * b.val.snd) := by
        rw [Real.sqrt_mul ha.le, Real.sqrt_mul hb.le, Real.sqrt_mul ha.le]
        linear_combination
          4 * (Real.sqrt a.val.snd * Real.sqrt c.val.snd) * Real.mul_self_sqrt hb.le
      have hptol := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
        a.val b.val c.val (upperHalfSpaceReflect b.val)
      rw [dist_self_upperHalfSpaceReflect, abs_of_pos hb,
        dist_comm c.val (upperHalfSpaceReflect b.val),
        dist_upperHalfSpaceReflect_comm b.val c.val] at hptol
      rw [hden_eq, ← mul_div_mul_right (dist a.val c.val) _ (by positivity : (2 * b.val.snd) ≠ 0)]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith [Real.sinh_le_sinh.mp hle_sinh]
  eq_of_dist_eq_zero {p q} h := by
    have hp : 0 < p.val.snd := p.property; have hq : 0 < q.val.snd := q.property
    have hden : (2 * Real.sqrt (p.val.snd * q.val.snd)) ≠ 0 := by positivity
    rw [dist_eq, mul_eq_zero, or_iff_right two_ne_zero, Real.arsinh_eq_zero_iff,
      div_eq_zero_iff, or_iff_left hden, dist_eq_zero] at h
    exact Subtype.ext h

end PoincareHalfSpace

/-- For every real inner product space $E$, $\mathbb{H}(E)$ is $(\log 8)$-Gromov hyperbolic. -/
theorem isDeltaHyperbolic_poincareHalfSpace (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsDeltaHyperbolic (PoincareHalfSpace E) (Real.log 8) := by
  rw [isDeltaHyperbolic_iff_four_point]
  refine ⟨Real.log_nonneg (by norm_num), fun p₁ p₂ p₃ p₄ ↦ ?_⟩
  have hexp_lo : ∀ p q : PoincareHalfSpace E, dist p.val (upperHalfSpaceReflect q.val) ≤
      2 * Real.sqrt (p.val.snd * q.val.snd) * Real.exp (dist p q / 2) := fun p q ↦ by
    have hp : 0 < p.val.snd := p.property; have hq : 0 < q.val.snd := q.property
    rw [PoincareHalfSpace.exp_half_dist, mul_div_cancel₀ _ (by positivity)]
    linarith [(dist_nonneg : 0 ≤ dist p.val q.val)]
  have hexp_hi : ∀ p q : PoincareHalfSpace E,
      Real.sqrt (p.val.snd * q.val.snd) * Real.exp (dist p q / 2) ≤
        dist p.val (upperHalfSpaceReflect q.val) := fun p q ↦ by
    have hp : 0 < p.val.snd := p.property; have hq : 0 < q.val.snd := q.property
    have hsum : 2 * Real.sqrt (p.val.snd * q.val.snd) * Real.exp (dist p q / 2) =
        dist p.val q.val + dist p.val (upperHalfSpaceReflect q.val) := by
      rw [PoincareHalfSpace.exp_half_dist, mul_div_cancel₀ _ (by positivity)]
    linarith [dist_le_dist_upperHalfSpaceReflect hp.le hq.le]
  have ht₁ : 0 < p₁.val.snd := p₁.property; have ht₂ : 0 < p₂.val.snd := p₂.property
  have ht₃ : 0 < p₃.val.snd := p₃.property; have ht₄ : 0 < p₄.val.snd := p₄.property
  let S : ℝ := Real.sqrt p₁.val.snd * Real.sqrt p₂.val.snd * Real.sqrt p₃.val.snd * Real.sqrt
      p₄.val.snd
  have hS_pos : 0 < S := by positivity
  have hlhs : S * Real.exp ((dist p₁ p₃ + dist p₂ p₄) / 2) ≤
      dist p₁.val (upperHalfSpaceReflect p₃.val) * dist p₂.val (upperHalfSpaceReflect p₄.val) := by
    refine le_trans ?_ (mul_le_mul (hexp_hi p₁ p₃) (hexp_hi p₂ p₄) (by positivity) (by positivity))
    rw [Real.sqrt_mul ht₁.le, Real.sqrt_mul ht₂.le, add_div, Real.exp_add]; exact le_of_eq (by ring)
  have hptol : dist p₁.val (upperHalfSpaceReflect p₃.val) * dist p₂.val
      (upperHalfSpaceReflect p₄.val) ≤
      dist p₁.val (upperHalfSpaceReflect p₂.val) * dist p₃.val (upperHalfSpaceReflect p₄.val) +
        dist p₁.val (upperHalfSpaceReflect p₄.val) * dist p₂.val
            (upperHalfSpaceReflect p₃.val) := by
    have hp := EuclideanGeometry.mul_dist_le_mul_dist_add_mul_dist
      p₁.val (upperHalfSpaceReflect p₂.val) (upperHalfSpaceReflect p₃.val) p₄.val
    rw [dist_upperHalfSpaceReflect_comm p₂.val p₄.val, dist_upperHalfSpaceReflect_comm p₃.val
        p₄.val,
      dist_upperHalfSpaceReflect_both p₂.val p₃.val] at hp
    have hmul_le : dist p₂.val p₃.val * dist p₁.val p₄.val ≤
        dist p₁.val (upperHalfSpaceReflect p₄.val) * dist p₂.val
            (upperHalfSpaceReflect p₃.val) := by
      rw [mul_comm (dist p₂.val p₃.val) (dist p₁.val p₄.val)]
      exact mul_le_mul (dist_le_dist_upperHalfSpaceReflect ht₁.le ht₄.le)
        (dist_le_dist_upperHalfSpaceReflect ht₂.le ht₃.le) dist_nonneg dist_nonneg
    linarith
  have hrhs₁ : dist p₁.val (upperHalfSpaceReflect p₂.val) * dist p₃.val
      (upperHalfSpaceReflect p₄.val) ≤
      4 * S * Real.exp ((dist p₁ p₂ + dist p₃ p₄) / 2) := by
    refine (mul_le_mul (hexp_lo p₁ p₂) (hexp_lo p₃ p₄) dist_nonneg (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul ht₁.le, Real.sqrt_mul ht₃.le, add_div, Real.exp_add]; ring
  have hrhs₂ : dist p₁.val (upperHalfSpaceReflect p₄.val) * dist p₂.val
      (upperHalfSpaceReflect p₃.val) ≤
      4 * S * Real.exp ((dist p₁ p₄ + dist p₂ p₃) / 2) := by
    refine (mul_le_mul (hexp_lo p₁ p₄) (hexp_lo p₂ p₃) dist_nonneg (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul ht₁.le, Real.sqrt_mul ht₂.le, add_div, Real.exp_add]; ring
  let M : ℝ := max (dist p₁ p₂ + dist p₃ p₄) (dist p₁ p₄ + dist p₂ p₃)
  have hexp₁ : Real.exp ((dist p₁ p₂ + dist p₃ p₄) / 2) ≤ Real.exp (M / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_left _ _) zero_le_two)
  have hexp₂ : Real.exp ((dist p₁ p₄ + dist p₂ p₃) / 2) ≤ Real.exp (M / 2) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right _ _) zero_le_two)
  have hS_ineq : S * Real.exp ((dist p₁ p₃ + dist p₂ p₄) / 2) ≤ S * (8 * Real.exp (M / 2)) := by
    nlinarith [hlhs.trans (hptol.trans (add_le_add hrhs₁ hrhs₂))]
  have hexp_bound : Real.exp ((dist p₁ p₃ + dist p₂ p₄) / 2) ≤ Real.exp (M / 2 + Real.log 8) := by
    rw [Real.exp_add, Real.exp_log (by norm_num), mul_comm _ (8 : ℝ)]
    exact le_of_mul_le_mul_left hS_ineq hS_pos
  linarith [Real.exp_le_exp.mp hexp_bound]

/-- The Hilbert upper half-space $\mathbb{H}(E)$ is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpacePoincareHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsGromovHyperbolicSpace (PoincareHalfSpace E) :=
  (isDeltaHyperbolic_poincareHalfSpace E).isGromovHyperbolicSpace

/-! ### Poincaré unit ball, hemisphere lift, and $(\frac{1}{2}\log 8)$-hyperbolicity -/

/-- Poincaré open unit ball $B_E(0, 1)$ as a type synonym for `Metric.ball (0 : E) 1`. -/
def PoincareBall (E : Type*) [SeminormedAddCommGroup E] : Type _ := ball (0 : E) 1

namespace PoincareBall

section Basic

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Reinterpret a point of `Metric.ball (0 : E) 1` in `Metric.PoincareBall E`. -/
def ofBall : ball (0 : E) 1 ≃ PoincareBall E := Equiv.refl _

/-- Reinterpret a point of `Metric.PoincareBall E` in `Metric.ball (0 : E) 1`. -/
def toBall : PoincareBall E ≃ ball (0 : E) 1 := Equiv.refl _

lemma ofBall_def : (ofBall : ball (0 : E) 1 ≃ PoincareBall E) = Equiv.refl _ := rfl

lemma toBall_def : (toBall : PoincareBall E ≃ ball (0 : E) 1) = Equiv.refl _ := rfl

@[simp, grind =] lemma toBall_ofBall (x : ball (0 : E) 1) : toBall (ofBall x) = x := rfl

@[simp, grind =] lemma ofBall_toBall (x : PoincareBall E) : ofBall (toBall x) = x := rfl

@[simp] lemma toBall_symm : (toBall (E := E)).symm = ofBall := rfl

@[simp] lemma ofBall_symm : (ofBall (E := E)).symm = toBall := rfl

@[simp, grind =] lemma val_ofBall (x : ball (0 : E) 1) : (ofBall x).val = x.val := rfl

@[simp, grind =] lemma val_toBall (x : PoincareBall E) : (toBall x).val = x.val := rfl

/-- Every point of `Metric.PoincareBall E` has norm strictly less than $1$. -/
theorem norm_lt_one (x : PoincareBall E) : ‖x.val‖ < 1 := mem_ball_zero_iff.mp x.property

/-- On `Metric.PoincareBall E`, the hyperbolic defect $1 - \|x\|^2$ is strictly positive. -/
theorem one_sub_norm_sq_pos (x : PoincareBall E) : 0 < 1 - ‖x.val‖ ^ 2 := by
  have hx := x.norm_lt_one; nlinarith [norm_nonneg x.val]

/-- Global Poincaré distance on $B_E(0, 1)$. -/
noncomputable instance instDist : Dist (PoincareBall E) where
  dist x y := Real.arsinh (dist x.val y.val / Real.sqrt ((1 - ‖x.val‖ ^ 2) * (1 - ‖y.val‖ ^ 2)))

/-- Explicit formula for Poincaré distance on `Metric.PoincareBall`. -/
@[simp, grind =] theorem dist_eq (x y : PoincareBall E) :
    dist x y = Real.arsinh (dist x.val y.val / Real.sqrt ((1 - ‖x.val‖ ^ 2) * (1 -
        ‖y.val‖ ^ 2))) := rfl

end Basic

/-- Whenever $E$ is a nontrivial real normed space, $B_E(0, 1)$ contains at least two points. -/
instance instNontrivial {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E] :
    Nontrivial (PoincareBall E) := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let w : E := (2 * ‖v‖)⁻¹ • v
  have hw_norm : ‖w‖ = 2⁻¹ := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (by positivity)]
    field_simp [hnorm_pos.ne']
  refine ⟨ofBall ⟨0, by simp⟩, ofBall ⟨w, by rw [mem_ball_zero_iff, hw_norm]; norm_num⟩, fun h ↦ ?_⟩
  have hval : (0 : E) = w := congrArg (fun z : PoincareBall E ↦ z.val) h
  rw [← hval, norm_zero] at hw_norm; norm_num at hw_norm

end PoincareBall

section LiftAndMetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The **inverse stereographic hemisphere lift** $S : B_E(0, 1) \to \mathbb{H}(E)$ sending
$x \in B_E(0, 1)$ to $\bigl(\frac{2}{1 + \|x\|^2} x, \frac{1 - \|x\|^2}{1 + \|x\|^2}\bigr)$. -/
noncomputable def poincareBallLift (x : PoincareBall E) : PoincareHalfSpace E :=
  PoincareHalfSpace.ofSubtype
    ⟨WithLp.toLp 2 ((2 / (1 + ‖x.val‖ ^ 2)) • x.val, (1 - ‖x.val‖ ^ 2) / (1 + ‖x.val‖ ^ 2)), by
      rw [mem_upperHalfSpaceSet_iff, WithLp.toLp_snd]
      exact div_pos x.one_sub_norm_sq_pos (by positivity)⟩

lemma poincareBallLift_def (x : PoincareBall E) : (poincareBallLift x).val =
    WithLp.toLp 2 ((2 / (1 + ‖x.val‖ ^ 2)) • x.val, (1 - ‖x.val‖ ^ 2) / (1 + ‖x.val‖ ^ 2)) := rfl

@[simp, grind =] lemma poincareBallLift_fst (x : PoincareBall E) :
    (poincareBallLift x).val.fst = (2 / (1 + ‖x.val‖ ^ 2)) • x.val := rfl

@[simp, grind =] lemma poincareBallLift_snd (x : PoincareBall E) :
    (poincareBallLift x).val.snd = (1 - ‖x.val‖ ^ 2) / (1 + ‖x.val‖ ^ 2) := rfl

@[simp, grind =] lemma poincareBallLift_height (x : PoincareBall E) :
    (poincareBallLift x).height = (1 - ‖x.val‖ ^ 2) / (1 + ‖x.val‖ ^ 2) := rfl

/-- Every point of `Metric.poincareBallLift` has unit norm in $E \times_{\ell^2} \mathbb{R}$. -/
@[simp, grind =] theorem norm_poincareBallLift (x : PoincareBall E) :
    ‖(poincareBallLift x).val‖ = 1 := by
  have hden : 0 < 1 + ‖x.val‖ ^ 2 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, WithLp.prod_norm_sq_eq_of_L2, poincareBallLift_fst,
    poincareBallLift_snd, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, mul_pow, sq_abs]
  field_simp [hden.ne']; ring

/-- Distance-doubling law $d_{\mathbb{H}(E)}(S(x), S(y)) = 2\,d_{B_E(0, 1)}(x, y)$. -/
theorem dist_poincareBallLift (x y : PoincareBall E) :
    dist (poincareBallLift x) (poincareBallLift y) = 2 * dist x y := by
  have hax : 0 < 1 + ‖x.val‖ ^ 2 := by positivity
  have hay : 0 < 1 + ‖y.val‖ ^ 2 := by positivity
  have hcx := x.one_sub_norm_sq_pos; have hcy := y.one_sub_norm_sq_pos
  have hchord_sq : dist (poincareBallLift x).val (poincareBallLift y).val ^ 2 =
      4 * dist x.val y.val ^ 2 / ((1 + ‖x.val‖ ^ 2) * (1 + ‖y.val‖ ^ 2)) := by
    rw [WithLp.prod_dist_eq_of_L2, Real.sq_sqrt (by positivity), dist_eq_norm,
      poincareBallLift_fst, poincareBallLift_fst, norm_sub_sq_real, norm_smul, norm_smul,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left,
      real_inner_smul_right, Real.dist_eq, sq_abs, poincareBallLift_snd, poincareBallLift_snd,
      dist_eq_norm x.val y.val, norm_sub_sq_real]
    field_simp [hax.ne', hay.ne']; ring
  have hchord : dist (poincareBallLift x).val (poincareBallLift y).val =
      2 * dist x.val y.val / Real.sqrt ((1 + ‖x.val‖ ^ 2) * (1 + ‖y.val‖ ^ 2)) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), hchord_sq, div_pow, mul_pow,
      Real.sq_sqrt (by positivity)]; norm_num
  have hden : 2 * Real.sqrt ((poincareBallLift x).val.snd * (poincareBallLift y).val.snd) =
      2 * Real.sqrt ((1 - ‖x.val‖ ^ 2) * (1 - ‖y.val‖ ^ 2)) /
        Real.sqrt ((1 + ‖x.val‖ ^ 2) * (1 + ‖y.val‖ ^ 2)) := by
    rw [poincareBallLift_snd, poincareBallLift_snd, div_mul_div_comm,
      Real.sqrt_div (by positivity), mul_div_assoc]
  rw [PoincareHalfSpace.dist_eq, PoincareBall.dist_eq, hchord, hden,
    div_div_div_cancel_right₀ (by positivity), mul_div_mul_left _ _ two_ne_zero]

/-- Poincaré `MetricSpace` on $B_E(0, 1)$, deduced via `Metric.dist_poincareBallLift`. -/
noncomputable instance PoincareBall.instMetricSpace : MetricSpace (PoincareBall E) where
  dist := dist
  dist_self x := by simp [PoincareBall.dist_eq]
  dist_comm x y := by
    have h := dist_comm (poincareBallLift x) (poincareBallLift y)
    rw [dist_poincareBallLift, dist_poincareBallLift] at h; linarith
  dist_triangle x y z := by
    have h := dist_triangle (poincareBallLift x) (poincareBallLift y) (poincareBallLift z)
    rw [dist_poincareBallLift, dist_poincareBallLift, dist_poincareBallLift] at h; linarith
  eq_of_dist_eq_zero {x y} h := by
    have hcx := x.one_sub_norm_sq_pos; have hcy := y.one_sub_norm_sq_pos
    have hden : Real.sqrt ((1 - ‖x.val‖ ^ 2) * (1 - ‖y.val‖ ^ 2)) ≠ 0 := by positivity
    rw [PoincareBall.dist_eq, Real.arsinh_eq_zero_iff, div_eq_zero_iff, or_iff_left hden,
      dist_eq_zero] at h
    exact Subtype.ext h

end LiftAndMetric

/-- `Metric.poincareBallLift` is a $(2, 0)$-rough similarity into $\mathbb{H}(E)$. -/
theorem isRoughSimilarity_poincareBallLift (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsRoughSimilarity (poincareBallLift (E := E)) 2 0 :=
  isRoughSimilarity_iff.mpr ⟨zero_lt_two, le_rfl, fun x y ↦ by
    rw [dist_poincareBallLift, sub_self, abs_zero]⟩

/-- For every real inner product space $E$, $B_E(0, 1)$ is $(\frac{1}{2}\log 8)$-hyperbolic. -/
theorem isDeltaHyperbolic_poincareBall (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    IsDeltaHyperbolic (PoincareBall E) (Real.log 8 / 2) := by
  simpa using (isRoughSimilarity_poincareBallLift E).isDeltaHyperbolic
    (isDeltaHyperbolic_poincareHalfSpace E)

/-- The Poincaré open unit ball $B_E(0, 1)$ is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpacePoincareBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsGromovHyperbolicSpace (PoincareBall E) :=
  (isDeltaHyperbolic_poincareBall E).isGromovHyperbolicSpace

/-! ### Classical complex models: `UpperHalfPlane` and `TauCeti.PoincareDisc` -/

/-- Isometric equivalence between Mathlib's `UpperHalfPlane` and `Metric.PoincareHalfSpace ℝ`. -/
noncomputable def upperHalfPlaneIsoPoincareHalfSpace :
    UpperHalfPlane ≃ᵢ PoincareHalfSpace ℝ where
  toFun z := PoincareHalfSpace.ofSubtype ⟨WithLp.toLp 2 (z.re, z.im), by simp [z.im_pos]⟩
  invFun p := ⟨⟨p.val.fst, p.val.snd⟩, p.property⟩
  left_inv z := UpperHalfPlane.ext_re_im rfl rfl
  right_inv p := Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext rfl rfl))
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    rw [PoincareHalfSpace.dist_eq, UpperHalfPlane.dist_eq]
    congr 3
    rw [PoincareHalfSpace.val_ofSubtype, PoincareHalfSpace.val_ofSubtype, WithLp.prod_dist_eq_of_L2,
      Complex.dist_eq, ← sq_eq_sq₀ (by positivity) (norm_nonneg _), Real.sq_sqrt (by positivity),
      Complex.sq_norm, Complex.normSq_apply]
    simp only [WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs, Complex.sub_re,
      Complex.sub_im, UpperHalfPlane.coe_re, UpperHalfPlane.coe_im]; ring

lemma upperHalfPlaneIsoPoincareHalfSpace_def (z : UpperHalfPlane) :
    (upperHalfPlaneIsoPoincareHalfSpace z).val = WithLp.toLp 2 (z.re, z.im) := rfl

@[simp, grind =] lemma upperHalfPlaneIsoPoincareHalfSpace_apply_fst (z : UpperHalfPlane) :
    (upperHalfPlaneIsoPoincareHalfSpace z).val.fst = z.re := rfl

@[simp, grind =] lemma upperHalfPlaneIsoPoincareHalfSpace_apply_snd (z : UpperHalfPlane) :
    (upperHalfPlaneIsoPoincareHalfSpace z).val.snd = z.im := rfl

@[simp, grind =] lemma upperHalfPlaneIsoPoincareHalfSpace_symm_apply_re (p : PoincareHalfSpace ℝ) :
    (upperHalfPlaneIsoPoincareHalfSpace.symm p).re = p.val.fst := rfl

@[simp, grind =] lemma upperHalfPlaneIsoPoincareHalfSpace_symm_apply_im (p : PoincareHalfSpace ℝ) :
    (upperHalfPlaneIsoPoincareHalfSpace.symm p).im = p.val.snd := rfl

/-- Mathlib's complex upper half-plane `UpperHalfPlane` is $(\log 8)$-Gromov hyperbolic. -/
theorem isDeltaHyperbolic_upperHalfPlane : IsDeltaHyperbolic UpperHalfPlane (Real.log 8) :=
  upperHalfPlaneIsoPoincareHalfSpace.isometry.isDeltaHyperbolic
    (isDeltaHyperbolic_poincareHalfSpace ℝ)

/-- Mathlib's complex upper half-plane `UpperHalfPlane` is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpaceUpperHalfPlane : IsGromovHyperbolicSpace UpperHalfPlane :=
  isDeltaHyperbolic_upperHalfPlane.isGromovHyperbolicSpace

/-- On the open unit disc $\|z\| < 1$, $\|w\| < 1$, `TauCeti.hyperbolicDist z w` coincides with
$\mathrm{arsinh}(\|z - w\| / \sqrt{(1 - \|z\|^2)(1 - \|w\|^2)})$. -/
theorem hyperbolicDist_eq_arsinh {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    TauCeti.hyperbolicDist z w =
      Real.arsinh (dist z w / Real.sqrt ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2))) := by
  have hmem : TauCeti.pseudoHyperbolicExpr z w ∈ Ioo (-1 : ℝ) 1 :=
    TauCeti.pseudoHyperbolicExpr_mem_Ioo_of_norm_lt_one hz hw
  have hden_pos : 0 < ‖(1 : ℂ) - conj w * z‖ :=
    TauCeti.norm_one_sub_conj_mul_pos_of_norm_le_one_of_norm_lt_one hz.le hw
  have hdefect := TauCeti.norm_sq_one_sub_conj_mul_sub_norm_sq_sub z w
  have hcx := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz
  have hcy := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hw
  rw [← Real.arsinh_sinh (TauCeti.hyperbolicDist z w), TauCeti.hyperbolicDist_def,
    Real.sinh_artanh hmem, TauCeti.pseudoHyperbolicExpr_eq_norm_div_norm, dist_eq_norm]
  congr 1
  have h1_sub : 1 - (‖z - w‖ / ‖(1 : ℂ) - conj w * z‖) ^ 2 =
      ((1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2)) / ‖(1 : ℂ) - conj w * z‖ ^ 2 := by
    rw [div_pow, one_sub_div (by positivity), hdefect]
  rw [h1_sub, Real.sqrt_div (by positivity), Real.sqrt_sq hden_pos.le,
    div_div_div_cancel_right₀ hden_pos.ne']

/-- Isometric equivalence between TauCeti's `TauCeti.PoincareDisc` and `Metric.PoincareBall ℂ`. -/
noncomputable def poincareDiscIsoPoincareBall :
    TauCeti.PoincareDisc ≃ᵢ PoincareBall ℂ where
  toFun z := PoincareBall.ofBall
    ⟨(TauCeti.PoincareDisc.toUnitDisc z : ℂ), TauCeti.PoincareDisc.coe_mem_ball z⟩
  invFun w := Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk w.val w.norm_lt_one)
  left_inv z := by
    apply TauCeti.PoincareDisc.toUnitDisc.injective
    rw [TauCeti.PoincareDisc.toUnitDisc_toPoincare]; exact Complex.UnitDisc.coe_injective rfl
  right_inv w := Subtype.ext <| by
    change (TauCeti.PoincareDisc.toUnitDisc
      (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk w.val w.norm_lt_one)) : ℂ) = w.val
    rw [TauCeti.PoincareDisc.toUnitDisc_toPoincare]; rfl
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    rw [PoincareBall.dist_eq, PoincareBall.val_ofBall, PoincareBall.val_ofBall,
      TauCeti.PoincareDisc.dist_eq,
      hyperbolicDist_eq_arsinh (TauCeti.PoincareDisc.toUnitDisc z).norm_lt_one
        (TauCeti.PoincareDisc.toUnitDisc w).norm_lt_one]

lemma poincareDiscIsoPoincareBall_def (z : TauCeti.PoincareDisc) :
    poincareDiscIsoPoincareBall z =
      PoincareBall.ofBall
        ⟨(TauCeti.PoincareDisc.toUnitDisc z : ℂ), TauCeti.PoincareDisc.coe_mem_ball z⟩ := rfl

@[simp, grind =] lemma val_poincareDiscIsoPoincareBall (z : TauCeti.PoincareDisc) :
    (poincareDiscIsoPoincareBall z).val = (TauCeti.PoincareDisc.toUnitDisc z : ℂ) := rfl

@[simp, grind =] lemma coe_toUnitDisc_poincareDiscIsoPoincareBall_symm (w : PoincareBall ℂ) :
    (TauCeti.PoincareDisc.toUnitDisc (poincareDiscIsoPoincareBall.symm w) : ℂ) = w.val := by
  change (TauCeti.PoincareDisc.toUnitDisc
    (Complex.UnitDisc.toPoincare (Complex.UnitDisc.mk w.val w.norm_lt_one)) : ℂ) = w.val
  rw [TauCeti.PoincareDisc.toUnitDisc_toPoincare]; rfl

/-- TauCeti's complex Poincaré disc `TauCeti.PoincareDisc` is $(\frac{1}{2}\log 8)$-hyperbolic. -/
theorem isDeltaHyperbolic_poincareDisc : IsDeltaHyperbolic TauCeti.PoincareDisc (Real.log 8 / 2) :=
  poincareDiscIsoPoincareBall.isometry.isDeltaHyperbolic (isDeltaHyperbolic_poincareBall ℂ)

/-- TauCeti's complex Poincaré disc `TauCeti.PoincareDisc` is a Gromov hyperbolic space. -/
instance instIsGromovHyperbolicSpacePoincareDisc : IsGromovHyperbolicSpace TauCeti.PoincareDisc :=
  isDeltaHyperbolic_poincareDisc.isGromovHyperbolicSpace

/-! ### Boundary distance and sharp $2$-bi-Lipschitz distance-ratio comparison on $\mathbb{H}(E)$ -/

/-- At every point $p = (x, t) \in \mathbb{H}(E)$, $\delta_{\mathbb{H}(E)}(p) = t$. -/
theorem boundaryDist_upperHalfSpaceSet {E : Type*} [SeminormedAddCommGroup E]
    {p : WithLp 2 (E × ℝ)} (hp : p ∈ upperHalfSpaceSet E) :
    boundaryDist (upperHalfSpaceSet E) p = p.snd := by
  rw [mem_upperHalfSpaceSet_iff] at hp
  let q : WithLp 2 (E × ℝ) := WithLp.toLp 2 (p.fst, 0)
  have hq_notMem : q ∉ upperHalfSpaceSet E := by simp [q]
  have hpq_dist : dist p q = p.snd := by
    rw [WithLp.prod_dist_eq_of_L2]
    simp only [q, WithLp.toLp_fst, WithLp.toLp_snd, dist_self, Real.dist_eq, sub_zero,
      abs_of_pos hp]
    rw [zero_pow two_ne_zero, zero_add, Real.sqrt_sq hp.le]
  refine le_antisymm ((boundaryDist_le_dist_of_notMem hq_notMem).trans_eq hpq_dist) ?_
  rw [boundaryDist_def, le_infDist ⟨q, hq_notMem⟩]
  intro r hr
  rw [mem_compl_iff, mem_upperHalfSpaceSet_iff, not_lt] at hr
  have hsnd_le : p.snd ≤ dist p.snd r.snd := by
    rw [Real.dist_eq]; exact (by linarith : p.snd ≤ p.snd - r.snd).trans (le_abs_self _)
  rw [WithLp.prod_dist_eq_of_L2]
  exact hsnd_le.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (dist p.fst r.fst)]))

/-- Sharp lower bound on $\mathbb{H}(E)$: $j_{\mathbb{H}(E)}(p, q) \le d_{\mathbb{H}(E)}(p, q)$. -/
theorem distRatio_le_dist_poincareHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : PoincareHalfSpace E) :
    distRatio (upperHalfSpaceSet E) p.val q.val ≤ dist p q := by
  wlog hpq : p.val.snd ≤ q.val.snd generalizing p q
  · rw [distRatio_comm, dist_comm]; exact this q p (le_of_not_ge hpq)
  have hs : 0 < p.val.snd := p.property; have ht : 0 < q.val.snd := q.property
  let R : ℝ := dist p.val q.val
  have hR_nonneg : 0 ≤ R := dist_nonneg
  have hR_ge : q.val.snd - p.val.snd ≤ R := by
    have hsnd : q.val.snd - p.val.snd ≤ dist p.val.snd q.val.snd := by
      rw [Real.dist_eq, abs_sub_comm]; exact le_abs_self _
    rw [show R = dist p.val q.val from rfl, WithLp.prod_dist_eq_of_L2]
    exact hsnd.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg (dist p.val.fst q.val.fst)]))
  let u : ℝ := R / (2 * Real.sqrt (p.val.snd * q.val.snd))
  rw [distRatio_eq_log, boundaryDist_upperHalfSpaceSet p.property, boundaryDist_upperHalfSpaceSet
      q.property,
    min_eq_left hpq, PoincareHalfSpace.dist_eq, ← Real.exp_le_exp, Real.exp_log (by positivity),
    two_mul, Real.exp_add, Real.exp_arsinh, ← sq]
  have hrad : 2 * q.val.snd - R ≤ Real.sqrt (4 * p.val.snd * q.val.snd + R ^ 2) := by
    rcases le_or_gt (2 * q.val.snd - R) 0 with hle | hgt
    · exact hle.trans (Real.sqrt_nonneg _)
    · rw [← sq_le_sq₀ hgt.le (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]; nlinarith
  have hclear : 4 * p.val.snd * q.val.snd * (1 + R / p.val.snd) ≤
      (2 * Real.sqrt (p.val.snd * q.val.snd) * (u + Real.sqrt (1 + u ^ 2))) ^ 2 := by
    have hden_pos : 0 < 2 * Real.sqrt (p.val.snd * q.val.snd) := by positivity
    have hinner : 2 * Real.sqrt (p.val.snd * q.val.snd) * (u + Real.sqrt (1 + u ^ 2)) =
        R + Real.sqrt (4 * p.val.snd * q.val.snd + R ^ 2) := by
      rw [mul_add, mul_div_cancel₀ R hden_pos.ne', ← Real.sqrt_sq hden_pos.le,
        ← Real.sqrt_mul (by positivity)]
      congr 2; simp only [u]; field_simp [hden_pos.ne']; rw [Real.sq_sqrt (by positivity)]; ring
    rw [hinner, show 4 * p.val.snd * q.val.snd * (1 + R / p.val.snd) =
      4 * p.val.snd * q.val.snd + 4 * R * q.val.snd by field_simp [hs.ne'],
      add_sq, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hrad hR_nonneg]
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), show (2 : ℝ) ^ 2 * (p.val.snd * q.val.snd) =
    4 * p.val.snd * q.val.snd by ring] at hclear
  exact le_of_mul_le_mul_left hclear (by positivity)

/-- Lower $2$-bi-Lipschitz bound $\frac{1}{2} j_{\mathbb{H}(E)} \le d_{\mathbb{H}(E)}$. -/
theorem half_distRatio_le_dist_poincareHalfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : PoincareHalfSpace E) :
    distRatio (upperHalfSpaceSet E) p.val q.val / 2 ≤ dist p q :=
  (half_le_self (distRatio_nonneg isOpen_upperHalfSpaceSet upperHalfSpaceSet_compl_nonempty
    p.property q.property)).trans (distRatio_le_dist_poincareHalfSpace p q)

/-- Upper $2$-bi-Lipschitz bound $d_{\mathbb{H}(E)}(p, q) \le 2\,j_{\mathbb{H}(E)}(p, q)$. -/
theorem dist_poincareHalfSpace_le_two_mul_distRatio {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (p q : PoincareHalfSpace E) :
    dist p q ≤ 2 * distRatio (upperHalfSpaceSet E) p.val q.val := by
  wlog hpq : p.val.snd ≤ q.val.snd generalizing p q
  · rw [dist_comm, distRatio_comm]; exact this q p (le_of_not_ge hpq)
  have hs : 0 < p.val.snd := p.property; have ht : 0 < q.val.snd := q.property
  rw [PoincareHalfSpace.dist_eq, mul_le_mul_iff_right₀ zero_lt_two, distRatio_eq_log,
    boundaryDist_upperHalfSpaceSet p.property, boundaryDist_upperHalfSpaceSet q.property,
        min_eq_left hpq,
    ← Real.exp_le_exp, Real.exp_arsinh, Real.exp_log (by positivity)]
  let u : ℝ := dist p.val q.val / (2 * Real.sqrt (p.val.snd * q.val.snd))
  have hu_nonneg : 0 ≤ u := by positivity
  have hsqrt_u : Real.sqrt (1 + u ^ 2) ≤ 1 + u := by
    rw [Real.sqrt_le_left (by positivity)]; nlinarith
  have hs_le_sqrt : p.val.snd ≤ Real.sqrt (p.val.snd * q.val.snd) :=
      Real.le_sqrt_of_sq_le (by nlinarith)
  have h2u_le : 2 * u ≤ dist p.val q.val / p.val.snd := by
    rw [show 2 * u =
        dist p.val q.val / Real.sqrt (p.val.snd * q.val.snd) by simp only [u]; field_simp]
    exact div_le_div_of_nonneg_left dist_nonneg hs hs_le_sqrt
  linarith

/-! ### Hästö's distance-ratio dichotomy -/

/-- Lower distance-ratio sandwich on $X \setminus \{p\}$:
$|\log \mathrm{dist}(x, p) - \log \mathrm{dist}(y, p)| \le j_{X \setminus \{p\}}(x, y)$. -/
theorem abs_log_dist_sub_le_distRatio_compl_singleton {X : Type*} [MetricSpace X] (p : X)
    {x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    |Real.log (dist x p) - Real.log (dist y p)| ≤ distRatio ({p}ᶜ : Set X) x y := by
  simpa only [boundaryDist_compl_singleton] using
    abs_log_boundaryDist_sub_le_distRatio isOpen_compl_singleton (by simp)
      (mem_compl_singleton_iff.mpr hx) (mem_compl_singleton_iff.mpr hy)

/-- Upper distance-ratio sandwich on $X \setminus \{p\}$:
$j_{X \setminus \{p\}}(x, y) \le |\log \mathrm{dist}(x, p) - \log \mathrm{dist}(y, p)| + \log 3$. -/
theorem distRatio_compl_singleton_le_abs_log_dist_sub_add_log_three {X : Type*} [MetricSpace X]
    (p : X) {x y : X} (hx : x ≠ p) (hy : y ≠ p) :
    distRatio ({p}ᶜ : Set X) x y ≤
      |Real.log (dist x p) - Real.log (dist y p)| + Real.log 3 := by
  wlog hle : dist x p ≤ dist y p generalizing x y
  · rw [distRatio_comm, abs_sub_comm]; exact this hy hx (le_of_not_ge hle)
  have hdx : 0 < dist x p := dist_pos.mpr hx; have hdy : 0 < dist y p := dist_pos.mpr hy
  have hlog_le : Real.log (dist x p) ≤ Real.log (dist y p) := Real.log_le_log hdx hle
  rw [distRatio_eq_log, boundaryDist_compl_singleton, boundaryDist_compl_singleton,
    min_eq_left hle, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hlog_le),
    ← Real.log_div hdy.ne' hdx.ne', ← Real.log_mul (div_pos hdy hdx).ne' (by norm_num)]
  refine Real.log_le_log (by positivity) ?_
  have htri : dist x y ≤ 2 * dist y p := by linarith [dist_triangle x p y, dist_comm p y]
  have h1 : (1 : ℝ) ≤ dist y p / dist x p := (one_le_div hdx).mpr hle
  have h2 : dist x y / dist x p ≤ 2 * dist y p / dist x p :=
    div_le_div_of_nonneg_right htri hdx.le
  linarith [show dist y p / dist x p + 2 * dist y p / dist x p = dist y p / dist x p * 3 by ring]

/-- Hästö's single-puncture theorem: $(X \setminus \{p\}, j)$ is $(\log 3)$-Gromov hyperbolic. -/
theorem isDeltaHyperbolic_compl_singleton_distRatio {X : Type*} [MetricSpace X] (p : X) :
    @IsDeltaHyperbolic ({p}ᶜ : Set X)
      (distRatioMetricSpace isOpen_compl_singleton (by simp)).toPseudoMetricSpace (Real.log 3) := by
  simpa only [zero_add] using
    @isDeltaHyperbolic_of_dist_sandwich ({p}ᶜ : Set X) ℝ
      (distRatioMetricSpace isOpen_compl_singleton (by simp)).toPseudoMetricSpace inferInstance
      (fun x ↦ Real.log (dist x.val p)) (Real.log 3) 0 (Real.log_nonneg (by norm_num))
      (fun x y ↦ by
        rw [Real.dist_eq, distRatioMetricSpace_dist]
        exact abs_log_dist_sub_le_distRatio_compl_singleton p
          (mem_compl_singleton_iff.mp x.property) (mem_compl_singleton_iff.mp y.property))
      (fun x y ↦ by
        rw [Real.dist_eq, distRatioMetricSpace_dist]
        exact distRatio_compl_singleton_le_abs_log_dist_sub_add_log_three p
          (mem_compl_singleton_iff.mp x.property) (mem_compl_singleton_iff.mp y.property))
      isDeltaHyperbolic_real_zero

/-- Every single-puncture space $(X \setminus \{p\}, j)$ is Gromov hyperbolic. -/
theorem isGromovHyperbolicSpace_compl_singleton_distRatio {X : Type*} [MetricSpace X] (p : X) :
    @IsGromovHyperbolicSpace ({p}ᶜ : Set X)
      (distRatioMetricSpace isOpen_compl_singleton (by simp)).toPseudoMetricSpace :=
  @IsDeltaHyperbolic.isGromovHyperbolicSpace ({p}ᶜ : Set X)
    (distRatioMetricSpace isOpen_compl_singleton (by simp)).toPseudoMetricSpace (Real.log 3)
    (isDeltaHyperbolic_compl_singleton_distRatio p)

private lemma not_isDeltaHyperbolic_distRatio_of_rect {X : Type*} [MetricSpace X] {s : Set X}
    (hs : IsOpen s) (hne : sᶜ.Nonempty) {δ : ℝ}
    (hδ : @IsDeltaHyperbolic s (distRatioMetricSpace hs hne).toPseudoMetricSpace δ)
    (p₁ p₂ p₃ p₄ : s) (y₁ y₂ w : ℝ) (hy₁ : 0 < y₁) (hy₂ : 0 < y₂)
    (hb₁ : boundaryDist s p₁.val = y₁) (hb₂ : boundaryDist s p₂.val = y₁)
    (hb₃ : boundaryDist s p₃.val = y₂) (hb₄ : boundaryDist s p₄.val = y₂)
    (hdiag₁ : w ≤ dist p₁.val p₃.val) (hdiag₂ : w ≤ dist p₂.val p₄.val)
    (hhor₁ : dist p₁.val p₂.val = w) (hhor₂ : dist p₃.val p₄.val = w)
    (hvert₁ : dist p₁.val p₄.val = y₂ - y₁) (hvert₂ : dist p₂.val p₃.val = y₂ - y₁)
    (hratio₁ : w / y₁ = (4 * Real.exp (2 * δ + 1)) ^ 2)
    (hratio₂ : w / y₂ = 4 * Real.exp (2 * δ + 1)) : False := by
  let ms := distRatioMetricSpace hs hne
  have hδ₀ : 0 ≤ δ := @IsDeltaHyperbolic.nonneg _ ms.toPseudoMetricSpace _ hδ
  let L : ℝ := 4 * Real.exp (2 * δ + 1)
  have hL_ge : 4 ≤ L := by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * δ + 1)]
  have hL_pos : 0 < L := by linarith
  have hy₂_eq : y₂ = L * y₁ := by
    have hw₁ : w = L ^ 2 * y₁ := (div_eq_iff hy₁.ne').mp hratio₁
    have hw₂ : w = L * y₂ := (div_eq_iff hy₂.ne').mp hratio₂; nlinarith
  have hy_le : y₁ ≤ y₂ := by nlinarith
  have hfp := @IsDeltaHyperbolic.four_point _ ms.toPseudoMetricSpace _ hδ p₁ p₂ p₃ p₄
  simp only [ms, distRatioMetricSpace_dist] at hfp
  have hlog_sq : Real.log (L ^ 2) = 2 * Real.log L := by rw [Real.log_pow]; ring
  have hdiag_bound : ∀ {a b : s}, boundaryDist s a.val = y₁ → boundaryDist s b.val = y₂ →
      w ≤ dist a.val b.val → 2 * Real.log L < distRatio s a.val b.val := fun ha hb hge ↦ by
    rw [distRatio_eq_log, ha, hb, min_eq_left hy_le, ← hlog_sq]
    exact Real.log_lt_log (by positivity)
      (by linarith [hratio₁ ▸ div_le_div_of_nonneg_right hge hy₁.le])
  have hd13 := hdiag_bound hb₁ hb₃ hdiag₁; have hd24 := hdiag_bound hb₂ hb₄ hdiag₂
  have hd12 : distRatio s p₁.val p₂.val ≤ Real.log 2 + 2 * Real.log L := by
    rw [distRatio_eq_log, hb₁, hb₂, min_self, hhor₁, hratio₁, ← hlog_sq,
      ← Real.log_mul two_ne_zero (by positivity)]
    exact Real.log_le_log (by positivity) (by nlinarith)
  have hd34 : distRatio s p₃.val p₄.val ≤ Real.log 2 + Real.log L := by
    rw [distRatio_eq_log, hb₃, hb₄, min_self, hhor₂, hratio₂,
      ← Real.log_mul two_ne_zero hL_pos.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have hvert_val : 1 + (y₂ - y₁) / y₁ = L := by rw [hy₂_eq]; field_simp [hy₁.ne']; ring
  have hd14 : distRatio s p₁.val p₄.val = Real.log L := by
    rw [distRatio_eq_log, hb₁, hb₄, min_eq_left hy_le, hvert₁, hvert_val]
  have hd23 : distRatio s p₂.val p₃.val = Real.log L := by
    rw [distRatio_eq_log, hb₂, hb₃, min_eq_left hy_le, hvert₂, hvert_val]
  have hlogL : Real.log L = 2 * Real.log 2 + (2 * δ + 1) := by
    rw [show L = 2 * (2 * Real.exp (2 * δ + 1)) by simp only [L]; ring,
      Real.log_mul two_ne_zero (by positivity),
      Real.log_mul two_ne_zero (Real.exp_pos _).ne', Real.log_exp]; ring
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hmax : max (distRatio s p₁.val p₂.val + distRatio s p₃.val p₄.val)
      (distRatio s p₁.val p₄.val + distRatio s p₂.val p₃.val) ≤ 3 * Real.log L + 2 * Real.log 2 :=
    max_le (by linarith) (by linarith)
  linarith

private lemma dist_toLp_real_pair (x₁ t₁ x₂ t₂ : ℝ) :
    dist (WithLp.toLp 2 (x₁, t₁)) (WithLp.toLp 2 (x₂, t₂)) =
      Real.sqrt ((x₁ - x₂) ^ 2 + (t₁ - t₂) ^ 2) := by
  simp only [WithLp.prod_dist_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd, Real.dist_eq, sq_abs]

/-- **Failure of Gromov hyperbolicity for $(\mathbb{H}(\mathbb{R}), j_{\mathbb{H}(\mathbb{R})})$**:
for every $\delta \in \mathbb{R}$, the planar upper half-plane under `Metric.distRatio` is not
$\delta$-Gromov hyperbolic. -/
theorem not_isDeltaHyperbolic_upperHalfSpace_real_distRatio (δ : ℝ) :
    ¬ @IsDeltaHyperbolic (upperHalfSpaceSet ℝ)
      (distRatioMetricSpace isOpen_upperHalfSpaceSet
        upperHalfSpaceSet_compl_nonempty).toPseudoMetricSpace δ := by
  intro hδ
  have hδ₀ : 0 ≤ δ := @IsDeltaHyperbolic.nonneg _
    (distRatioMetricSpace (isOpen_upperHalfSpaceSet (E := ℝ))
      upperHalfSpaceSet_compl_nonempty).toPseudoMetricSpace _ hδ
  let L : ℝ := 4 * Real.exp (2 * δ + 1)
  have hL_ge : 4 ≤ L := by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * δ + 1)]
  have hL_pos : 0 < L := by linarith
  let p₁ : upperHalfSpaceSet ℝ := ⟨WithLp.toLp 2 (0, 1), by simp⟩
  let p₂ : upperHalfSpaceSet ℝ := ⟨WithLp.toLp 2 (L ^ 2, 1), by simp⟩
  let p₃ : upperHalfSpaceSet ℝ := ⟨WithLp.toLp 2 (L ^ 2, L), by simp [hL_pos]⟩
  let p₄ : upperHalfSpaceSet ℝ := ⟨WithLp.toLp 2 (0, L), by simp [hL_pos]⟩
  refine not_isDeltaHyperbolic_distRatio_of_rect isOpen_upperHalfSpaceSet
    upperHalfSpaceSet_compl_nonempty hδ p₁ p₂ p₃ p₄ 1 L (L ^ 2) zero_lt_one hL_pos
    (boundaryDist_upperHalfSpaceSet p₁.property) (boundaryDist_upperHalfSpaceSet p₂.property)
    (boundaryDist_upperHalfSpaceSet p₃.property) (boundaryDist_upperHalfSpaceSet p₄.property)
    ?_ ?_ ?_ ?_ ?_ ?_ (div_one (L ^ 2)) (by rw [sq, mul_div_cancel_right₀ _ hL_pos.ne'])
  · rw [dist_toLp_real_pair]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 - L)])
  · rw [dist_toLp_real_pair]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (1 - L)])
  · rw [dist_toLp_real_pair, show (0 - L ^ 2) ^ 2 + (1 - 1) ^ 2 = (L ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · rw [dist_toLp_real_pair, show (L ^ 2 - 0) ^ 2 + (L - L) ^ 2 = (L ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  · rw [dist_toLp_real_pair, show (0 - 0) ^ 2 + (1 - L) ^ 2 = (L - 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
  · rw [dist_toLp_real_pair, show (L ^ 2 - L ^ 2) ^ 2 + (1 - L) ^ 2 = (L - 1) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]

/-- $(\mathbb{H}(\mathbb{R}), j_{\mathbb{H}(\mathbb{R})})$ is not a Gromov hyperbolic space. -/
theorem not_isGromovHyperbolicSpace_upperHalfSpace_real_distRatio :
    ¬ @IsGromovHyperbolicSpace (upperHalfSpaceSet ℝ)
      (distRatioMetricSpace isOpen_upperHalfSpaceSet
        upperHalfSpaceSet_compl_nonempty).toPseudoMetricSpace := fun h ↦ by
  obtain ⟨δ, hδ⟩ := (@isGromovHyperbolicSpace_iff (upperHalfSpaceSet ℝ)
    (distRatioMetricSpace isOpen_upperHalfSpaceSet
      upperHalfSpaceSet_compl_nonempty).toPseudoMetricSpace).mp h
  exact not_isDeltaHyperbolic_upperHalfSpace_real_distRatio δ hδ

/-- **Non-invariance of Gromov hyperbolicity under non-geodesic bi-Lipschitz maps**: the identity
bijection between $(\mathbb{H}(\mathbb{R}), j_{\mathbb{H}(\mathbb{R})})$ and
`Metric.PoincareHalfSpace ℝ` is $2$-bi-Lipschitz onto a $(\log 8)$-hyperbolic space, yet
$(\mathbb{H}(\mathbb{R}), j_{\mathbb{H}(\mathbb{R})})$ fails to be Gromov hyperbolic. -/
theorem upperHalfSpace_real_biLipschitz_not_isGromovHyperbolicSpace :
    (∀ p q : upperHalfSpaceSet ℝ,
      distRatio (upperHalfSpaceSet ℝ) p.val q.val / 2 ≤
        dist (PoincareHalfSpace.ofSubtype p) (PoincareHalfSpace.ofSubtype q) ∧
      dist (PoincareHalfSpace.ofSubtype p) (PoincareHalfSpace.ofSubtype q) ≤
        2 * distRatio (upperHalfSpaceSet ℝ) p.val q.val) ∧
    IsDeltaHyperbolic (PoincareHalfSpace ℝ) (Real.log 8) ∧
    ¬ @IsGromovHyperbolicSpace (upperHalfSpaceSet ℝ)
      (distRatioMetricSpace isOpen_upperHalfSpaceSet
        upperHalfSpaceSet_compl_nonempty).toPseudoMetricSpace :=
  ⟨fun p q ↦ ⟨half_distRatio_le_dist_poincareHalfSpace
        (PoincareHalfSpace.ofSubtype p) (PoincareHalfSpace.ofSubtype q),
      dist_poincareHalfSpace_le_two_mul_distRatio
        (PoincareHalfSpace.ofSubtype p) (PoincareHalfSpace.ofSubtype q)⟩,
    isDeltaHyperbolic_poincareHalfSpace ℝ,
    not_isGromovHyperbolicSpace_upperHalfSpace_real_distRatio⟩

/-- The **doubly punctured Euclidean plane** $\mathbb{R}^2 \setminus \{(0, 0), (1, 0)\}$. -/
noncomputable def doublyPuncturedPlane : Set (EuclideanSpace ℝ (Fin 2)) :=
  ({0, EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ

lemma doublyPuncturedPlane_def :
    doublyPuncturedPlane = ({0, EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin 2)))ᶜ := rfl

@[simp, grind =] lemma mem_doublyPuncturedPlane_iff {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ doublyPuncturedPlane ↔ x ≠ 0 ∧ x ≠ EuclideanSpace.single 0 1 := by
  simp [doublyPuncturedPlane_def, not_or]

/-- The doubly punctured plane $\mathbb{R}^2 \setminus \{(0, 0), (1, 0)\}$ is open. -/
theorem isOpen_doublyPuncturedPlane : IsOpen doublyPuncturedPlane :=
  (({0, EuclideanSpace.single 0 1} : Set (EuclideanSpace ℝ (Fin 2))).toFinite.isClosed).isOpen_compl

/-- The complement of `Metric.doublyPuncturedPlane` is nonempty. -/
theorem doublyPuncturedPlane_compl_nonempty : doublyPuncturedPlaneᶜ.Nonempty :=
  ⟨0, by simp [doublyPuncturedPlane_def]⟩

private lemma infDist_pair {X : Type*} [PseudoMetricSpace X] (a b x : X) :
    infDist x ({a, b} : Set X) = min (dist x a) (dist x b) := by
  refine le_antisymm
    (le_min (infDist_le_dist_of_mem (by simp)) (infDist_le_dist_of_mem (by simp))) ?_
  rw [le_infDist ⟨a, by simp⟩]; intro z hz
  rcases mem_insert_iff.mp hz with rfl | hzb
  · exact min_le_left _ _
  · rw [mem_singleton_iff.mp hzb]; exact min_le_right _ _

/-- Boundary distance on `Metric.doublyPuncturedPlane` as minimum distance to $0$ and $e_0$. -/
theorem boundaryDist_doublyPuncturedPlane (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryDist doublyPuncturedPlane x =
      min (dist x 0) (dist x (EuclideanSpace.single 0 1)) := by
  rw [boundaryDist_def, doublyPuncturedPlane_def, compl_compl]; exact infDist_pair _ _ x

private lemma dist_piLp_fin_two (x₁ y₁ x₂ y₂ : ℝ) :
    dist (!₂[x₁, y₁] : EuclideanSpace ℝ (Fin 2)) !₂[x₂, y₂] =
      Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Real.dist_eq,
    sq_abs]

private lemma single_zero_one_fin_two :
    (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = !₂[1, 0] := by
  ext i; fin_cases i <;> simp

private lemma boundaryDist_doublyPuncturedPlane_zero_one {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    boundaryDist doublyPuncturedPlane !₂[0, t] = t ∧
      boundaryDist doublyPuncturedPlane !₂[1, t] = t := by
  have hzero : (0 : EuclideanSpace ℝ (Fin 2)) = !₂[0, 0] := by ext i; fin_cases i <;> simp
  have hge : t ≤ Real.sqrt (1 + t ^ 2) :=
    ht₁.trans (Real.le_sqrt_of_sq_le (by linarith [sq_nonneg t]))
  simp only [boundaryDist_doublyPuncturedPlane, hzero, single_zero_one_fin_two, dist_piLp_fin_two,
    sub_zero, zero_pow two_ne_zero, zero_add, sub_self, zero_sub, neg_sq, one_pow,
    Real.sqrt_sq ht₀, min_eq_left hge, min_eq_right hge, and_self]

/-- **Failure of Gromov hyperbolicity for $(\mathbb{R}^2 \setminus \{(0, 0), (1, 0)\}, j)$**: for
every $\delta \in \mathbb{R}$, the doubly punctured plane under `Metric.distRatio` is not
$\delta$-Gromov hyperbolic. -/
theorem not_isDeltaHyperbolic_doublyPuncturedPlane_distRatio (δ : ℝ) :
    ¬ @IsDeltaHyperbolic doublyPuncturedPlane
      (distRatioMetricSpace isOpen_doublyPuncturedPlane
        doublyPuncturedPlane_compl_nonempty).toPseudoMetricSpace δ := by
  intro hδ
  have hδ₀ : 0 ≤ δ := @IsDeltaHyperbolic.nonneg _
    (distRatioMetricSpace isOpen_doublyPuncturedPlane
      doublyPuncturedPlane_compl_nonempty).toPseudoMetricSpace _ hδ
  let L : ℝ := 4 * Real.exp (2 * δ + 1)
  have hL_ge : 4 ≤ L := by linarith [Real.one_le_exp (by positivity : 0 ≤ 2 * δ + 1)]
  have hL_pos : 0 < L := by linarith
  let ε : ℝ := L⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hL_pos
  have hε_sq_pos : 0 < ε ^ 2 := by positivity
  have hε_le : ε ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hε_sq_le_one : ε ^ 2 ≤ 1 := by nlinarith
  have hmem_of_pos : ∀ (x t : ℝ), 0 < t →
      (!₂[x, t] : EuclideanSpace ℝ (Fin 2)) ∈ doublyPuncturedPlane := fun x t ht ↦ by
    rw [mem_doublyPuncturedPlane_iff, single_zero_one_fin_two]; constructor <;> intro h <;>
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 1) h <;>
      simp only [PiLp.zero_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h1 <;> linarith
  let q₁ : doublyPuncturedPlane := ⟨!₂[0, ε ^ 2], hmem_of_pos 0 (ε ^ 2) hε_sq_pos⟩
  let q₂ : doublyPuncturedPlane := ⟨!₂[1, ε ^ 2], hmem_of_pos 1 (ε ^ 2) hε_sq_pos⟩
  let q₃ : doublyPuncturedPlane := ⟨!₂[1, ε], hmem_of_pos 1 ε hε_pos⟩
  let q₄ : doublyPuncturedPlane := ⟨!₂[0, ε], hmem_of_pos 0 ε hε_pos⟩
  obtain ⟨hb₁, hb₂⟩ := boundaryDist_doublyPuncturedPlane_zero_one hε_sq_pos.le hε_sq_le_one
  obtain ⟨hb₄, hb₃⟩ := boundaryDist_doublyPuncturedPlane_zero_one hε_pos.le hε_le
  refine not_isDeltaHyperbolic_distRatio_of_rect isOpen_doublyPuncturedPlane
    doublyPuncturedPlane_compl_nonempty hδ q₁ q₂ q₃ q₄ (ε ^ 2) ε 1 hε_sq_pos hε_pos
    hb₁ hb₂ hb₃ hb₄ ?_ ?_ ?_ ?_ ?_ ?_ (by simp [ε]; rfl) (by simp [ε]; rfl)
  · rw [dist_piLp_fin_two]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε ^ 2 - ε)])
  · rw [dist_piLp_fin_two]; exact Real.le_sqrt_of_sq_le (by nlinarith [sq_nonneg (ε ^ 2 - ε)])
  · rw [dist_piLp_fin_two]; norm_num
  · rw [dist_piLp_fin_two]; norm_num
  · rw [dist_piLp_fin_two, show (0 - 0) ^ 2 + (ε ^ 2 - ε) ^ 2 = (ε - ε ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by nlinarith)]
  · rw [dist_piLp_fin_two, show (1 - 1) ^ 2 + (ε ^ 2 - ε) ^ 2 = (ε - ε ^ 2) ^ 2 by ring,
      Real.sqrt_sq (by nlinarith)]

/-- $(\mathbb{R}^2 \setminus \{(0, 0), (1, 0)\}, j)$ is not a Gromov hyperbolic space. -/
theorem not_isGromovHyperbolicSpace_doublyPuncturedPlane_distRatio :
    ¬ @IsGromovHyperbolicSpace doublyPuncturedPlane
      (distRatioMetricSpace isOpen_doublyPuncturedPlane
        doublyPuncturedPlane_compl_nonempty).toPseudoMetricSpace := fun h ↦ by
  obtain ⟨δ, hδ⟩ := (@isGromovHyperbolicSpace_iff doublyPuncturedPlane
    (distRatioMetricSpace isOpen_doublyPuncturedPlane
      doublyPuncturedPlane_compl_nonempty).toPseudoMetricSpace).mp h
  exact not_isDeltaHyperbolic_doublyPuncturedPlane_distRatio δ hδ

end Metric
