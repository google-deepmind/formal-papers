module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Geometry.Metric.FirmlyNonexpansive
public import PaperLib.Geometry.Metric.HadamardProximal.Resolvent
public import TauCeti.Analysis.GradientFlow.MoreauYosida.Convex

/-!
# Jost's Resolvent on Complete $\mathrm{CAT}(0)$ Metric Spaces

This module develops Jost's convex Moreau--Yosida resolvent
$J_{\gamma f}(x) = \mathrm{argmin}_{y \in X} \bigl(f(y) + \frac{1}{2\gamma} d(x, y)^2\bigr)$
for proper, geodesically convex, lower semicontinuous functionals
$f : X \to (-\infty, +\infty]$ on complete $\mathrm{CAT}(0)$ metric spaces (following Jost,
Ariza-Ruiz--Leu\c{s}tean--L\'opez-Acedo, and Leu\c{s}tean--Nicolae--Sipo\c{s}), factored over
the canonical `Metric.hadamardResolvent` carrier in
`PaperLib.Geometry.Metric.HadamardProximal.Resolvent`:

- **Definition and totalized-value guards** (`Metric.jostResolvent`, `Metric.jostResolvent_def`,
  `Metric.jostResolvent_of_nonpos`, `Metric.jostResolvent_of_empty`,
  `Metric.jostResolvent_mem_of_nonempty`, `Metric.jostResolvent_eq_of_eq_singleton`) on
  arbitrary pseudo-extended metric spaces.
- **Coercivity, existence, uniqueness, and discrete variational inequality** on complete
  $\mathrm{CAT}(0)$ metric spaces: sublevel geodesic convexity, boundedness below on closed balls,
  global Lipschitz affine minorization, finiteness of the Moreau--Yosida envelope, unique
  attainment of the resolvent, and the discrete variational inequality
  (`Metric.existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace`,
  `Metric.jostResolvent_variational_ineq`).
- **Fixed points, geodesic resolvent identity, and joint contractive geometry**: identification of
  fixed points (and common fixed points across positive step families) with global minimizers of
  $f$, the geodesic resolvent identity `Metric.jostResolvent_geodesic_eq`, joint $(P_2)$, joint
  $W$-hyperbolic firm nonexpansiveness, $1$-Lipschitzness, condition `(C1)`, and agreement with
  `TauCeti.proximalMap` on real Hilbert spaces.
- **Positive and sharpness witnesses**: the quadratic energy $y \mapsto \|y\|^2 / 2$ on any
  nontrivial real Hilbert space, together with sharp counterexamples on $\mathbb{R}$ showing that
  both lower semicontinuity (for existence) and geodesic convexity (for uniqueness) are essential.

## Main declarations

- `Metric.jostResolvent`, `Metric.jostResolvent_def`, `Metric.jostResolvent_of_nonpos`,
  `Metric.jostResolvent_of_empty`, `Metric.jostResolvent_mem_of_nonempty`,
  `Metric.jostResolvent_eq_of_eq_singleton`, `Metric.jostResolvent_apply_ne_bot`
- `Metric.convexAlongGeodesics_of_geodesicallyConvex`,
  `Metric.isGeodesicallyConvex_sublevel_of_geodesicallyConvex`,
  `Metric.exists_lower_bound_closedBall_of_isProper_geodesicallyConvex`,
  `Metric.exists_affine_lower_bound_of_isProper_geodesicallyConvex`,
  `Metric.moreauYosida_ne_bot_of_isCATZeroSpace`,
  `Metric.moreauYosida_ne_top_of_isCATZeroSpace`
- `Metric.existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace`,
  `Metric.jostResolvent_mem_moreauYosidaResolvent`,
  `Metric.moreauYosidaResolvent_eq_singleton_jostResolvent`,
  `Metric.eq_jostResolvent_iff_mem_moreauYosidaResolvent`,
  `Metric.jostResolvent_apply_ne_top`, `Metric.jostResolvent_variational_ineq`,
  `Metric.jostResolvent_eq_proximalMap`
- `Metric.isFixedPt_jostResolvent_iff_isMinOn`, `Metric.fixedPoints_jostResolvent`,
  `Metric.iInter_fixedPoints_jostResolvent`, `Metric.jostResolvent_geodesic_eq`,
  `Metric.isJointlyP2_jostResolvent`, `Metric.isP2_jostResolvent`,
  `Metric.lipschitzWith_one_jostResolvent`, `Metric.isJointlyFirmlyNonexpansive_jostResolvent`,
  `Metric.isFirmlyNonexpansive_jostResolvent`, `Metric.isConditionC1_jostResolvent`
- `Metric.geodesicallyConvex_half_norm_sq`, `Metric.jostResolvent_half_norm_sq`,
  `Metric.exists_empty_moreauYosidaResolvent_of_not_lsc`,
  `Metric.exists_nonunique_moreauYosidaResolvent_of_not_convex`

## References

* Horaţiu Cheval, Laurenţiu Leuştean, *Linear rates of asymptotic regularity for Halpern-type
  iterations*, arXiv:2303.05406 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Metric

/-! ### 1. Definition and Totalized-Value Guards -/

section PseudoEMetric

variable {X : Type*} [PseudoEMetricSpace X]

/-- Jost's resolvent $J_{\gamma f}(x)$ of an extended-real functional $f : X \to (-\infty, +\infty]$
with real step parameter $\gamma$ on a pseudo-extended metric space, factored over
`Metric.hadamardResolvent`. -/
@[expose] def jostResolvent (f : X → EReal) (γ : ℝ) (x : X) : X :=
  hadamardResolvent f γ x

/-- Definitional `dite` formula for `Metric.jostResolvent`. -/
theorem jostResolvent_def (f : X → EReal) (γ : ℝ) (x : X) :
    jostResolvent f γ x =
      @dite X (0 < γ ∧ (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty)
        (Classical.propDecidable _) (fun h ↦ h.2.some) (fun _ ↦ x) := by
  rw [jostResolvent, hadamardResolvent_def]

/-- Totalized-value guard: for any nonpositive step parameter `γ ≤ 0`, `jostResolvent f γ x`
returns the fallback point `x`. -/
@[simp, grind =]
theorem jostResolvent_of_nonpos (f : X → EReal) {γ : ℝ} (hγ : γ ≤ 0) (x : X) :
    jostResolvent f γ x = x :=
  hadamardResolvent_of_nonpos hγ x

/-- Totalized-value guard: whenever `TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = ∅`,
`jostResolvent f γ x` returns the fallback point `x`. -/
@[simp, grind =]
theorem jostResolvent_of_empty (f : X → EReal) (γ : ℝ) {x : X}
    (hempty : TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = ∅) :
    jostResolvent f γ x = x :=
  hadamardResolvent_of_empty f γ hempty

/-- Whenever `0 < γ` and `TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` is nonempty,
`jostResolvent f γ x` belongs to it. -/
theorem jostResolvent_mem_of_nonempty {f : X → EReal} {γ : ℝ} {x : X} (hγ : 0 < γ)
    (hne : (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty) :
    jostResolvent f γ x ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x :=
  hadamardResolvent_mem_of_nonempty hγ hne

/-- Whenever `0 < γ` and `TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = {p}`,
`jostResolvent f γ x` equals `p`. -/
theorem jostResolvent_eq_of_eq_singleton {f : X → EReal} {γ : ℝ} {x p : X} (hγ : 0 < γ)
    (h : TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = {p}) :
    jostResolvent f γ x = p :=
  hadamardResolvent_eq_of_eq_singleton hγ h

/-- For any proper functional `f` on a pseudo-extended metric space, `f (jostResolvent f γ x)` is
never `⊥`. -/
theorem jostResolvent_apply_ne_bot {f : X → EReal} (hf : TauCeti.IsProper f) (γ : ℝ) (x : X) :
    f (jostResolvent f γ x) ≠ ⊥ :=
  apply_hadamardResolvent_ne_bot hf γ x

end PseudoEMetric

/-! ### 2. Coercivity, Existence, Uniqueness, and Variational Inequality on Complete
$\mathrm{CAT}(0)$ Spaces -/

section PseudoMetric

variable {X : Type*} [PseudoMetricSpace X]

/-- On any pseudometric space, for a proper functional `f` and positive step `0 < τ`, the
Moreau--Yosida approximation `TauCeti.moreauYosida f τ x` is never `⊤`. -/
theorem moreauYosida_ne_top_of_isCATZeroSpace {f : X → EReal} (hf : TauCeti.IsProper f)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : X) : TauCeti.moreauYosida f τ x ≠ ⊤ :=
  moreauYosida_ne_top_of_isProper hf hτ x

end PseudoMetric

section CATZeroMetric

variable {X : Type*} [MetricSpace X] [TauCeti.IsCATZeroSpace X]

/-- On a $\mathrm{CAT}(0)$ metric space, geodesic segments between any two points are unique, so
`TauCeti.GeodesicallyConvex m f` implies `TauCeti.ConvexAlongGeodesics m f` for any `m : ℝ`. -/
theorem convexAlongGeodesics_of_geodesicallyConvex {m : ℝ} {f : X → EReal}
    (h : TauCeti.GeodesicallyConvex m f) : TauCeti.ConvexAlongGeodesics m f := by
  rw [TauCeti.convexAlongGeodesics_def]
  intro x y hx hy γ hγ
  obtain ⟨σ, hσ, hconv⟩ := TauCeti.geodesicallyConvex_def.1 h hx hy
  rw [TauCeti.convexAlong_def]
  intro t ht
  have heq : EqOn γ σ (Icc 0 1) := hγ.eqOn hσ
  rw [heq ht, heq (left_mem_Icc.2 zero_le_one), heq (right_mem_Icc.2 zero_le_one)]
  exact TauCeti.convexAlong_def.1 hconv t ht

private lemma coe_one_sub_mul_add_mul_sub_zero (t a b d : ℝ) :
    ((1 - t : ℝ) : EReal) * (a : EReal) + (t : EReal) * (b : EReal) -
      ((0 / 2 * t * (1 - t) * d ^ 2 : ℝ) : EReal) = (((1 - t) * a + t * b : ℝ) : EReal) := by
  rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

/-- On a $\mathrm{CAT}(0)$ metric space, every sublevel set `{y : X | f y ≤ c}` of a
$0$-geodesically convex functional `f : X → EReal` is geodesically convex. -/
theorem isGeodesicallyConvex_sublevel_of_geodesicallyConvex {f : X → EReal}
    (hconv : TauCeti.GeodesicallyConvex 0 f) (c : EReal) :
    IsGeodesicallyConvex {y : X | f y ≤ c} := by
  induction c using EReal.rec with
  | top => simpa only [le_top, ofPred_true] using isGeodesicallyConvex_univ (X := X)
  | bot =>
    rw [isGeodesicallyConvex_iff]
    intro γ x y hγ hx hy t ht
    have hx_bot : f x = ⊥ := le_bot_iff.1 hx
    have hy_bot : f y = ⊥ := le_bot_iff.1 hy
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simpa [hγ.source] using hx
    rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simpa [hγ.target] using hy
    have hγc := TauCeti.convexAlong_def.1
      (TauCeti.convexAlongGeodesics_def.1 (convexAlongGeodesics_of_geodesicallyConvex hconv)
        (hx_bot ▸ bot_ne_top) (hy_bot ▸ bot_ne_top) hγ) t ht
    rw [hγ.source, hγ.target, hx_bot, hy_bot,
      EReal.coe_mul_bot_of_pos (sub_pos.2 ht1), EReal.coe_mul_bot_of_pos ht0] at hγc
    rw [mem_ofPred_eq]
    simpa only [zero_div, zero_mul, EReal.coe_zero, sub_zero, EReal.bot_add] using hγc
  | coe r =>
    rw [isGeodesicallyConvex_iff]
    intro γ x y hγ hx hy t ht
    have hγc := TauCeti.convexAlong_def.1
      (TauCeti.convexAlongGeodesics_def.1 (convexAlongGeodesics_of_geodesicallyConvex hconv)
        (ne_top_of_le_ne_top (EReal.coe_ne_top r) hx)
        (ne_top_of_le_ne_top (EReal.coe_ne_top r) hy) hγ) t ht
    rw [hγ.source, hγ.target] at hγc
    have hbound :=
      hγc.trans (EReal.coe_mul_add_coe_mul_sub_le_of_le hx hy (sub_nonneg.2 ht.2) ht.1 _)
    exact hbound.trans_eq (by rw [coe_one_sub_mul_add_mul_sub_zero]; congr 1; ring)

end CATZeroMetric

section CompleteCATZero

variable {X : Type*} [MetricSpace X] [CompleteSpace X] [TauCeti.IsCATZeroSpace X]

/-- On a complete $\mathrm{CAT}(0)$ metric space, a proper, $0$-geodesically convex, lower
semicontinuous functional `f : X → EReal` admits a global Lipschitz affine minorant
`A - B * dist x₀ y ≤ f y` with `0 ≤ B` about any basepoint `x₀ : X`. -/
theorem exists_affine_lower_bound_of_isProper_geodesicallyConvex {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) (x₀ : X) :
    ∃ A B : ℝ, 0 ≤ B ∧ ∀ y : X, ((A - B * dist x₀ y : ℝ) : EReal) ≤ f y := by
  let _ := ‹CompleteSpace X›
  let _ := ‹TauCeti.IsCATZeroSpace X›
  obtain ⟨z₀, A, B, _, hB, haff⟩ := exists_affine_dist_le_of_geodesicallyConvex hf hconv hlsc
  refine ⟨A - B * dist z₀ x₀, B, hB, fun y ↦ ?_⟩
  have htri : dist z₀ y ≤ dist z₀ x₀ + dist x₀ y := dist_triangle z₀ x₀ y
  exact (EReal.coe_le_coe_iff.2 (by nlinarith [hB, htri])).trans (haff y)

/-- On a complete $\mathrm{CAT}(0)$ metric space, a proper, $0$-geodesically convex, lower
semicontinuous functional `f : X → EReal` is bounded below on every closed ball `closedBall x₀ R`.
-/
theorem exists_lower_bound_closedBall_of_isProper_geodesicallyConvex {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) (x₀ : X) (R : ℝ) :
    ∃ m : ℝ, ∀ y ∈ closedBall x₀ R, (m : EReal) ≤ f y := by
  obtain ⟨A, B, hB, haff⟩ :=
    exists_affine_lower_bound_of_isProper_geodesicallyConvex hf hconv hlsc x₀
  refine ⟨A - B * max R 0, fun y hy ↦ ?_⟩
  have hdy : dist x₀ y ≤ max R 0 := (mem_closedBall'.1 hy).trans (le_max_left R 0)
  exact (EReal.coe_le_coe_iff.2 (by nlinarith [hB, hdy])).trans (haff y)

/-- On a complete $\mathrm{CAT}(0)$ metric space, for a proper, $0$-geodesically convex, lower
semicontinuous functional `f` and positive step `0 < τ`, the Moreau--Yosida approximation
`TauCeti.moreauYosida f τ x` is never `⊥`. -/
theorem moreauYosida_ne_bot_of_isCATZeroSpace {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {τ : ℝ≥0} (hτ : 0 < τ) (x : X) : TauCeti.moreauYosida f τ x ≠ ⊥ := by
  let _ := ‹CompleteSpace X›
  let _ := ‹TauCeti.IsCATZeroSpace X›
  exact moreauYosida_ne_bot_of_geodesicallyConvex hf hconv hlsc hτ x

/-- **Existence and uniqueness of Jost's resolvent on complete $\mathrm{CAT}(0)$ spaces.** If `X`
is a complete $\mathrm{CAT}(0)$ metric space and `f : X → EReal` is proper, $0$-geodesically
convex, and lower semicontinuous, then for every positive step `0 < τ` and every `x : X`, there
exists a unique minimizer `p ∈ TauCeti.moreauYosidaResolvent f τ x`. -/
theorem existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) {τ : ℝ≥0} (hτ : 0 < τ) (x : X) :
    ∃! p : X, p ∈ TauCeti.moreauYosidaResolvent f τ x :=
  existsUnique_mem_moreauYosidaResolvent_of_hadamard hf hconv hlsc hτ x

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ x` belongs to
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` for `0 < γ`. -/
theorem jostResolvent_mem_moreauYosidaResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    jostResolvent f γ x ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x :=
  hadamardResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x

/-- Characterization of `jostResolvent f γ x` as the unique element of
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x`. -/
theorem eq_jostResolvent_iff_mem_moreauYosidaResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) {x p : X} :
    p = jostResolvent f γ x ↔ p ∈ TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x :=
  eq_hadamardResolvent_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ

/-- On a complete $\mathrm{CAT}(0)$ metric space, the resolvent set
`TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x` is `{jostResolvent f γ x}` for `0 < γ`. -/
theorem moreauYosidaResolvent_eq_singleton_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x = {jostResolvent f γ x} :=
  moreauYosidaResolvent_eq_singleton_hadamardResolvent hf hconv hlsc hγ x

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ x` lands in the effective
domain of `f` (`f (jostResolvent f γ x) ≠ ⊤`) whenever `0 < γ`. -/
theorem jostResolvent_apply_ne_top {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) : f (jostResolvent f γ x) ≠ ⊤ :=
  apply_hadamardResolvent_ne_top hf hconv hlsc hγ x

/-- **Discrete variational inequality for Jost's resolvent.** On a complete $\mathrm{CAT}(0)$ metric
space, for proper, $0$-geodesically convex, lower semicontinuous `f`, `0 < γ`, and all `x v : X`,
`f (J_{γ f} x) + d(x, J_{γ f} x)² / (2γ) + d(J_{γ f} x, v)² / (2γ) ≤ f v + d(x, v)² / (2γ)`. -/
theorem jostResolvent_variational_ineq {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x v : X) :
    f (jostResolvent f γ x) +
        ((dist x (jostResolvent f γ x) ^ 2 / (2 * γ) +
          dist (jostResolvent f γ x) v ^ 2 / (2 * γ) : ℝ) : EReal) ≤
      f v + ((dist x v ^ 2 / (2 * γ) : ℝ) : EReal) := by
  rcases eq_or_ne (f v) ⊤ with hv | hv
  · rw [hv, EReal.top_add_coe]; exact le_top
  have hvi := hconv.penalizedConvex.apply_add_le_of_mem_moreauYosidaResolvent
    (Real.toNNReal_pos.2 hγ) (jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x) hv
  simpa only [Real.coe_toNNReal γ hγ.le, zero_div, zero_mul, add_zero] using hvi

/-! ### 3. Fixed Points, Geodesic Resolvent Identity, Joint $(P_2)$, and Joint Firm
Nonexpansiveness -/

/-- **Fixed points equal global minimizers.** On a complete $\mathrm{CAT}(0)$ metric space, for
proper, $0$-geodesically convex, lower semicontinuous `f` and `0 < γ`, a point `x : X` is a fixed
point of `jostResolvent f γ` if and only if it is a global minimizer of `f`. -/
theorem isFixedPt_jostResolvent_iff_isMinOn {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : X) :
    Function.IsFixedPt (jostResolvent f γ) x ↔ IsMinOn f univ x :=
  (isFixedPt_hadamardResolvent_iff hf hconv hlsc hγ).trans (mem_minimizersOn_univ_iff_isMinOn hf)

/-- The fixed-point set of `jostResolvent f γ` (for `0 < γ`) coincides with the set of global
minimizers `{x : X | IsMinOn f univ x}`. -/
theorem fixedPoints_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) :
    Function.fixedPoints (jostResolvent f γ) = {x : X | IsMinOn f univ x} := by
  ext x; exact isFixedPt_jostResolvent_iff_isMinOn hf hconv hlsc hγ x

/-- For any nonempty family of positive parameters `γ : ι → ℝ`, the common fixed-point set of the
Jost resolvent family `fun i ↦ jostResolvent f (γ i)` equals the set of global minimizers of `f`.
-/
theorem iInter_fixedPoints_jostResolvent {ι : Type*} [Nonempty ι] {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    ⋂ i, Function.fixedPoints (jostResolvent f (γ i)) = {x : X | IsMinOn f univ x} := by
  simp only [fixedPoints_jostResolvent hf hconv hlsc (hγ _), iInter_const]

/-- **Geodesic resolvent identity.** On a complete $\mathrm{CAT}(0)$ metric space, for `0 < γ` and
`α ∈ [0, 1)`, evaluating `jostResolvent f ((1 - α) * γ)` at the point
`(WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f γ x) α` along the geodesic from `x` to
`jostResolvent f γ x` recovers `jostResolvent f γ x`. -/
theorem jostResolvent_geodesic_eq {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ α : ℝ} (hγ : 0 < γ) (hα : α ∈ Ico (0 : ℝ) 1) (x : X) :
    jostResolvent f ((1 - α) * γ)
        ((WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f γ x) α) =
      jostResolvent f γ x := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · simp [WHyperbolicSpace.apply_zero]
  · set η : ℝ := (1 - α) * γ
    have hη : 0 < η := mul_pos (sub_pos.2 hα.2) hγ
    have hηγ : η < γ := mul_lt_of_lt_one_left hγ (sub_lt_self 1 hα0)
    have hpar : (γ - η) / γ = α := by dsimp only [η]; field_simp [hγ.ne']; ring
    rw [WHyperbolicSpace.ofCATZeroSpace_apply, ← hpar]
    exact (hadamardResolvent_resolvent_identity_symm hf hconv hlsc hη hηγ x).symm

/-- **Jointly $(P_2)$ property of Jost's resolvent family.** On a complete $\mathrm{CAT}(0)$ metric
space, for any family of positive parameters `γ : ι → ℝ`, the family
`fun i ↦ jostResolvent f (γ i)` is jointly $(P_2)$ with respect to `γ`. -/
theorem isJointlyP2_jostResolvent {ι : Type*} {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    IsJointlyP2 (fun i ↦ jostResolvent f (γ i)) γ := by
  refine ⟨hγ, fun {n m x y} ↦ ?_⟩
  set u : X := jostResolvent f (γ n) x
  set v : X := jostResolvent f (γ m) y
  have hgn : 0 < γ n := hγ n
  have hgm : 0 < γ m := hγ m
  have h1 : f u + ((dist x u ^ 2 / (2 * γ n) + dist u v ^ 2 / (2 * γ n) : ℝ) : EReal) ≤
      f v + ((dist x v ^ 2 / (2 * γ n) : ℝ) : EReal) :=
    jostResolvent_variational_ineq hf hconv hlsc hgn x v
  have h2 : f v + ((dist y v ^ 2 / (2 * γ m) + dist v u ^ 2 / (2 * γ m) : ℝ) : EReal) ≤
      f u + ((dist y u ^ 2 / (2 * γ m) : ℝ) : EReal) :=
    jostResolvent_variational_ineq hf hconv hlsc hgm y u
  have hfu : f u = ((f u).toReal : EReal) :=
    (EReal.coe_toReal (jostResolvent_apply_ne_top hf hconv hlsc hgn x) (hf.ne_bot u)).symm
  have hfv : f v = ((f v).toReal : EReal) :=
    (EReal.coe_toReal (jostResolvent_apply_ne_top hf hconv hlsc hgm y) (hf.ne_bot v)).symm
  rw [hfu, hfv, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [dist_comm v u] at h2
  field_simp [hgn.ne', hgm.ne'] at h1 h2
  change (γ n + γ m) * dist u v ^ 2 ≤
    γ m * (dist x v ^ 2 - dist x u ^ 2) + γ n * (dist y u ^ 2 - dist y v ^ 2)
  linarith [mul_le_mul_of_nonneg_left h1 hgm.le, mul_le_mul_of_nonneg_left h2 hgn.le]

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ` satisfies property $(P_2)$
for every `0 < γ`. -/
theorem isP2_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) : IsP2 (jostResolvent f γ) :=
  (isJointlyP2_jostResolvent hf hconv hlsc (γ := fun _ : Unit ↦ γ) fun _ ↦ hγ).isP2 ()

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ` is $1$-Lipschitz
(nonexpansive) for every `0 < γ`. -/
theorem lipschitzWith_one_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) : LipschitzWith 1 (jostResolvent f γ) := by
  let _ := hγ
  exact lipschitzWith_one_hadamardResolvent hf hconv hlsc γ

/-- **Joint firm nonexpansiveness of Jost's resolvent family.** On a complete $\mathrm{CAT}(0)$
metric space, for any family of positive step parameters `γ : ι → ℝ`, the family
`fun i ↦ jostResolvent f (γ i)` is jointly firmly nonexpansive with respect to the canonical
$W$-hyperbolic structure `WHyperbolicSpace.ofCATZeroSpace X`. -/
theorem isJointlyFirmlyNonexpansive_jostResolvent {ι : Type*} {f : X → EReal}
    (hf : TauCeti.IsProper f) (hconv : TauCeti.GeodesicallyConvex 0 f)
    (hlsc : LowerSemicontinuous f) {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    (WHyperbolicSpace.ofCATZeroSpace X).IsJointlyFirmlyNonexpansive
      (fun i ↦ jostResolvent f (γ i)) γ := by
  refine ⟨hγ, fun {n m x y α β} hα hβ heq ↦ ?_⟩
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · have hβ1 : β = 1 :=
      (sub_eq_zero.1 ((mul_eq_zero.1 (by linarith : (1 - β) * γ m = 0)).resolve_right
        (hγ m).ne')).symm
    simp only [hβ1, WHyperbolicSpace.apply_one, le_rfl]
  · have hμ : 0 < (1 - α) * γ n := mul_pos (sub_pos.2 hα1) (hγ n)
    have hβ1 : β < 1 := sub_pos.1 (pos_of_mul_pos_left (heq ▸ hμ) (hγ m).le)
    have hleft := jostResolvent_geodesic_eq hf hconv hlsc (hγ n) ⟨hα.1, hα1⟩ x
    have hright := jostResolvent_geodesic_eq hf hconv hlsc (hγ m) ⟨hβ.1, hβ1⟩ y
    rw [← heq] at hright
    calc dist (jostResolvent f (γ n) x) (jostResolvent f (γ m) y)
        = dist (jostResolvent f ((1 - α) * γ n)
              ((WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f (γ n) x) α))
            (jostResolvent f ((1 - α) * γ n)
              ((WHyperbolicSpace.ofCATZeroSpace X) y (jostResolvent f (γ m) y) β)) := by
          rw [hleft, hright]
      _ ≤ dist ((WHyperbolicSpace.ofCATZeroSpace X) x (jostResolvent f (γ n) x) α)
            ((WHyperbolicSpace.ofCATZeroSpace X) y (jostResolvent f (γ m) y) β) := by
          simpa only [NNReal.coe_one, one_mul] using
            (lipschitzWith_one_jostResolvent hf hconv hlsc hμ).dist_le_mul _ _

/-- On a complete $\mathrm{CAT}(0)$ metric space, `jostResolvent f γ` is firmly nonexpansive with
respect to `WHyperbolicSpace.ofCATZeroSpace X` for every `0 < γ`. -/
theorem isFirmlyNonexpansive_jostResolvent {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) :
    (WHyperbolicSpace.ofCATZeroSpace X).IsFirmlyNonexpansive (jostResolvent f γ) :=
  (isJointlyFirmlyNonexpansive_jostResolvent hf hconv hlsc
    (γ := fun _ : Unit ↦ γ) fun _ ↦ hγ).isFirmlyNonexpansive ()

/-- On a complete $\mathrm{CAT}(0)$ metric space, for any family of positive parameters
`γ : ι → ℝ`, the Jost resolvent family `fun i ↦ jostResolvent f (γ i)` satisfies condition
`(C1)`. -/
theorem isConditionC1_jostResolvent {ι : Type*} {f : X → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ι → ℝ} (hγ : ∀ i, 0 < γ i) :
    IsConditionC1 (fun i ↦ jostResolvent f (γ i)) γ :=
  (isJointlyP2_jostResolvent hf hconv hlsc hγ).isConditionC1

end CompleteCATZero

section HilbertAgreement

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a real Hilbert space `H`, for any proper, $0$-geodesically convex, lower semicontinuous
functional `f : H → EReal` and `0 < γ`, Jost's resolvent `jostResolvent f γ x` coincides with
the Hilbert proximal operator `TauCeti.proximalMap f (Real.toNNReal γ) x`. -/
theorem jostResolvent_eq_proximalMap {f : H → EReal} (hf : TauCeti.IsProper f)
    (hconv : TauCeti.GeodesicallyConvex 0 f) (hlsc : LowerSemicontinuous f)
    {γ : ℝ} (hγ : 0 < γ) (x : H) :
    jostResolvent f γ x = TauCeti.proximalMap f (Real.toNNReal γ) x := by
  have hne : (TauCeti.moreauYosidaResolvent f (Real.toNNReal γ) x).Nonempty :=
    ⟨jostResolvent f γ x, jostResolvent_mem_moreauYosidaResolvent hf hconv hlsc hγ x⟩
  exact ((eq_jostResolvent_iff_mem_moreauYosidaResolvent hf hconv hlsc hγ).2
    (TauCeti.proximalMap_mem_of_nonempty hne)).symm

end HilbertAgreement

/-! ### 4. Positive and Sharpness Witnesses -/

section Witnesses

/-- On any real inner product space `E`, the quadratic energy `y ↦ ‖y‖ ^ 2 / 2` is $0$-geodesically
convex. -/
theorem geodesicallyConvex_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    TauCeti.GeodesicallyConvex 0 (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
  have h1 := ((TauCeti.convexAlongGeodesics_dist_sq (0 : E)).const_mul
    (c := (1 / 2 : ℝ)) (by norm_num)).mono (by norm_num : (0 : ℝ) ≤ 1 / 2 * 2)
  have hfun : (fun y : E ↦ ((1 / 2 : ℝ) : EReal) * ((dist y 0 ^ 2 : ℝ) : EReal)) =
      (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) := by
    funext y; rw [← EReal.coe_mul, dist_zero_right]; congr 1; ring
  rw [hfun] at h1
  exact h1.geodesicallyConvex

/-- On any real inner product space `E`, for `0 < γ`, Jost's resolvent of the quadratic energy
`y ↦ ‖y‖ ^ 2 / 2` is the scalar contraction `x ↦ (1 + γ)⁻¹ • x`. -/
@[simp, grind =]
theorem jostResolvent_half_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ} (hγ : 0 < γ) (x : E) :
    jostResolvent (fun y : E ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)) γ x = (1 + γ)⁻¹ • x := by
  have h := jostResolvent_eq_of_eq_singleton hγ
    (TauCeti.moreauYosidaResolvent_half_norm_sq (Real.toNNReal γ) x)
  rwa [Real.coe_toNNReal γ hγ.le] at h

-- Positive witness on any nontrivial real Hilbert space `E`: the quadratic energy
-- `f y = ‖y‖ ^ 2 / 2` is proper, $0$-geodesically convex, and lower semicontinuous, with explicit
-- resolvent `(1 + γ)⁻¹ • x`, unique fixed point and global minimizer `0`, a nontrivial displaced
-- point `v ≠ 0` with `jostResolvent f 1 v ≠ v`, and a jointly firmly nonexpansive resolvent family
-- for `γ n = (n + 2) / (n + 1)`.
private theorem exists_jostResolvent_half_norm_sq_witness (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [Nontrivial E] :
    let f : E → EReal := fun y ↦ ((‖y‖ ^ 2 / 2 : ℝ) : EReal)
    let γ : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2) / ((n : ℝ) + 1)
    TauCeti.IsProper f ∧
      TauCeti.GeodesicallyConvex 0 f ∧
      LowerSemicontinuous f ∧
      (∀ (t : ℝ), 0 < t → ∀ x : E, jostResolvent f t x = (1 + t)⁻¹ • x) ∧
      (∀ (t : ℝ), 0 < t → Function.fixedPoints (jostResolvent f t) = {(0 : E)} ∧
        {x : E | IsMinOn f univ x} = {(0 : E)}) ∧
      (∃ v : E, v ≠ 0 ∧ jostResolvent f 1 v ≠ v) ∧
      (WHyperbolicSpace.ofCATZeroSpace E).IsJointlyFirmlyNonexpansive
        (fun n ↦ jostResolvent f (γ n)) γ := by
  intro f γ
  have hf : TauCeti.IsProper f := TauCeti.isProper_half_norm_sq
  have hconv : TauCeti.GeodesicallyConvex 0 f := geodesicallyConvex_half_norm_sq
  have hlsc : LowerSemicontinuous f := TauCeti.lowerSemicontinuous_half_norm_sq
  have hmin : {x : E | IsMinOn f univ x} = {(0 : E)} := by
    ext x; simp only [mem_ofPred_eq, isMinOn_univ_iff, mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx z ↦ ?_⟩
    · have h0 := hx 0
      simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_le_coe_iff] at h0
      exact norm_eq_zero.1 (by nlinarith [norm_nonneg x])
    · subst hx; simp only [f, norm_zero, zero_pow two_ne_zero, zero_div, EReal.coe_le_coe_iff]
      positivity
  have hdisp : ∃ v : E, v ≠ 0 ∧ jostResolvent f 1 v ≠ v := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    refine ⟨v, hv, fun heq ↦ hv ?_⟩
    rw [jostResolvent_half_norm_sq zero_lt_one] at heq
    have hsub : (((1 + 1 : ℝ)⁻¹ - 1 : ℝ) • v) = 0 := by rw [sub_smul, one_smul, heq, sub_self]
    exact (smul_eq_zero.1 hsub).resolve_left (by norm_num)
  exact ⟨hf, hconv, hlsc, fun t ht x ↦ jostResolvent_half_norm_sq ht x,
    fun t ht ↦ ⟨(fixedPoints_jostResolvent hf hconv hlsc ht).trans hmin, hmin⟩, hdisp,
    isJointlyFirmlyNonexpansive_jostResolvent hf hconv hlsc (fun n ↦ by dsimp only [γ]; positivity)⟩

/-- Sharpness witness (lower semicontinuity is essential for existence): on `ℝ`, the open-ray
indicator `f x = if 0 < x then 0 else ⊤` is proper and $0$-geodesically convex, yet fails lower
semicontinuity and has empty resolvent set `TauCeti.moreauYosidaResolvent f 1 0 = ∅`. -/
theorem exists_empty_moreauYosidaResolvent_of_not_lsc :
    let f : ℝ → EReal := fun x ↦ if 0 < x then (0 : EReal) else ⊤
    TauCeti.IsProper f ∧ TauCeti.GeodesicallyConvex 0 f ∧
      ¬ LowerSemicontinuous f ∧ TauCeti.moreauYosidaResolvent f 1 0 = ∅ := by
  intro f
  have hf : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [f]; split_ifs <;> simp, 1, by simp [f]⟩
  have hconv : TauCeti.GeodesicallyConvex 0 f := by
    rw [TauCeti.geodesicallyConvex_def]
    intro x y hx hy
    have hx_pos : 0 < x := by by_contra hle; exact hx (by simp [f, hle])
    have hy_pos : 0 < y := by by_contra hle; exact hy (by simp [f, hle])
    refine ⟨AffineMap.lineMap x y, TauCeti.isGeodesicSegment_lineMap x y,
      TauCeti.convexAlong_def.2 fun t ht ↦ ?_⟩
    have hline_pos : 0 < AffineMap.lineMap x y t := by
      rw [AffineMap.lineMap_apply_ring']
      nlinarith [lt_min hx_pos hy_pos, min_le_left x y, min_le_right x y, ht.1, ht.2]
    have h0 : AffineMap.lineMap x y (0 : ℝ) = x := AffineMap.lineMap_apply_zero x y
    have h1 : AffineMap.lineMap x y (1 : ℝ) = y := AffineMap.lineMap_apply_one x y
    simp only [f, hline_pos, h0, h1, hx_pos, hy_pos, ite_true, mul_zero, add_zero, zero_div,
      zero_mul, EReal.coe_zero, sub_zero, le_rfl]
  have hempty : TauCeti.moreauYosidaResolvent f 1 0 = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro y hy
    have h1 := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent zero_lt_one hy 1
    have hy_top : f y ≠ ⊤ := fun hft ↦ by
      rw [hft, EReal.top_add_coe] at h1
      have hlt : f 1 + ((dist (0 : ℝ) 1 ^ 2 / (2 * (1 : ℝ≥0)) : ℝ) : EReal) < ⊤ := by
        simp only [f, zero_lt_one, ite_true, zero_add]; exact EReal.coe_lt_top _
      exact not_lt_of_ge h1 hlt
    have hy_pos : 0 < y := by by_contra hle; exact hy_top (by simp [f, hle])
    have hhalf := TauCeti.apply_add_le_apply_add_of_mem_moreauYosidaResolvent zero_lt_one hy (y / 2)
    have hhy : 0 < y / 2 := half_pos hy_pos
    simp only [f, hy_pos, hhy, ite_true, zero_add, NNReal.coe_one, mul_one, Real.dist_eq, zero_sub,
      abs_neg, sq_abs, EReal.coe_le_coe_iff] at hhalf
    nlinarith
  have hnot_lsc : ¬ LowerSemicontinuous f := fun hlsc ↦ by
    obtain ⟨_, hp, -⟩ := existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace hf hconv hlsc
      zero_lt_one 0
    rw [hempty] at hp; exact hp
  exact ⟨hf, hconv, hnot_lsc, hempty⟩

/-- Sharpness witness (geodesic convexity is essential for uniqueness): on `ℝ`, the two-point
indicator `f x = if x = -1 ∨ x = 1 then 0 else ⊤` is proper and lower semicontinuous, yet fails
$0$-geodesic convexity and admits two distinct resolvent points `-1` and `1` in
`TauCeti.moreauYosidaResolvent f 1 0`. -/
theorem exists_nonunique_moreauYosidaResolvent_of_not_convex :
    let f : ℝ → EReal := fun x ↦ if x = -1 ∨ x = 1 then (0 : EReal) else ⊤
    TauCeti.IsProper f ∧ LowerSemicontinuous f ∧ ¬ TauCeti.GeodesicallyConvex 0 f ∧
      (-1 : ℝ) ∈ TauCeti.moreauYosidaResolvent f 1 0 ∧
      (1 : ℝ) ∈ TauCeti.moreauYosidaResolvent f 1 0 := by
  intro f
  have hf : TauCeti.IsProper f :=
    TauCeti.isProper_iff.2 ⟨fun x ↦ by dsimp only [f]; split_ifs <;> simp, 1, by simp [f]⟩
  have hlsc : LowerSemicontinuous f := by
    rw [lowerSemicontinuous_iff_isClosed_preimage]
    intro c
    by_cases hc_top : c = ⊤
    · subst hc_top; simpa only [Iic_top, preimage_univ] using isClosed_univ
    by_cases hc0 : (0 : EReal) ≤ c
    · have hpre : f ⁻¹' Iic c = ({(-1 : ℝ), (1 : ℝ)} : Set ℝ) := by
        ext x; simp only [mem_preimage, mem_Iic, mem_insert_iff, mem_singleton_iff, f]
        split_ifs with hx
        · exact ⟨fun _ ↦ hx, fun _ ↦ hc0⟩
        · exact ⟨fun h ↦ absurd (top_le_iff.1 h) hc_top, fun h ↦ absurd h hx⟩
      rw [hpre]; exact (toFinite ({(-1 : ℝ), (1 : ℝ)} : Set ℝ)).isClosed
    · have hpre : f ⁻¹' Iic c = ∅ := by
        ext x; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, f]
        split_ifs
        · exact hc0
        · exact fun h ↦ hc_top (top_le_iff.1 h)
      rw [hpre]; exact isClosed_empty
  have hmem : ∀ y : ℝ, y = -1 ∨ y = 1 → y ∈ TauCeti.moreauYosidaResolvent f 1 0 := by
    intro y hy
    rw [TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
    intro z
    simp only [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div zero_lt_one]
    by_cases hz : z = -1 ∨ z = 1
    · simp only [f, hy, hz, ite_true, zero_add, NNReal.coe_one, mul_one, Real.dist_eq, zero_sub,
        abs_neg, sq_abs, EReal.coe_le_coe_iff]
      rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;> norm_num
    · simp only [f, hz, ite_false, EReal.top_add_coe, le_top]
  have hneg1 := hmem (-1) (Or.inl rfl)
  have hpos1 := hmem 1 (Or.inr rfl)
  have hnot_conv : ¬ TauCeti.GeodesicallyConvex 0 f := fun hconv ↦ by
    obtain ⟨_, -, huniq⟩ := existsUnique_mem_moreauYosidaResolvent_of_isCATZeroSpace hf hconv hlsc
      zero_lt_one 0
    have heq : (-1 : ℝ) = 1 := (huniq (-1) hneg1).trans (huniq 1 hpos1).symm
    norm_num at heq
  exact ⟨hf, hlsc, hnot_conv, hneg1, hpos1⟩

end Witnesses

end Metric
