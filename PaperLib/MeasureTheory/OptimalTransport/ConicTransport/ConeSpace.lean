/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.MeasureTheory.OptimalTransport.ConicTransport.ConeKernel

/-!
# Metric, Borel, and Polish Structure on Generalized Metric Cones

Equips `MeasureTheory.ConeSpace δ Ω X` (the generalized cone $\{o\} \sqcup (X \times (0, \infty))$
with cone distance `MeasureTheory.genConeDist δ Ω`) with its canonical `MetricSpace`,
`MeasurableSpace` / `BorelSpace`, `SecondCountableTopology`, `CompleteSpace`, and `PolishSpace`
instances whenever `(δ, Ω)` satisfies `MeasureTheory.IsMetricConeKernel δ Ω` and `Ω` is continuous
on `[0, ∞)`, together with continuity and measurability of `ConeSpace.mkPoint`, `ConeSpace.rad`,
and `ConeSpace.dir`. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

- `MeasureTheory.ConeSpace`, `MeasureTheory.ConeSpace.vertex`, `MeasureTheory.ConeSpace.ray`,
  `MeasureTheory.ConeSpace.rad`, `MeasureTheory.ConeSpace.mkPoint`,
  `MeasureTheory.ConeSpace.dir`: metric cone carrier and coordinate maps over `X`.
- `MeasureTheory.ConeSpace.instPseudoMetricSpace`, `MeasureTheory.ConeSpace.instMetricSpace`,
  `MeasureTheory.ConeSpace.instMeasurableSpace`, `MeasureTheory.ConeSpace.instBorelSpace`:
  canonical metric and Borel measurable-space instances on `ConeSpace δ Ω X`.

## Main results

- `MeasureTheory.ConeSpace.dist_def`, `MeasureTheory.ConeSpace.dist_mkPoint_sq`,
  `MeasureTheory.ConeSpace.abs_sub_rad_le_dist`: cone distance identities and radial Lipschitz
  lower bound.
- `MeasureTheory.ConeSpace.continuousOn_mkPoint`, `MeasureTheory.ConeSpace.continuous_mkPoint`,
  `MeasureTheory.ConeSpace.measurable_mkPoint`, `MeasureTheory.ConeSpace.continuous_rad`,
  `MeasureTheory.ConeSpace.measurable_rad`, `MeasureTheory.ConeSpace.continuousOn_dir`,
  `MeasureTheory.ConeSpace.measurable_dir`: continuity and Borel measurability of cone maps.
- `MeasureTheory.ConeSpace.instSeparableSpace`,
  `MeasureTheory.ConeSpace.instSecondCountableTopology`,
  `MeasureTheory.ConeSpace.instCompleteSpace`, `MeasureTheory.ConeSpace.instPolishSpace`:
  separability, second countability, completeness, and the Polish property for `ConeSpace δ Ω X`.
- `MeasureTheory.coneSpace_witness_real`: concrete witness on `ConeSpace 1 truncCosKernel ℝ`.

## References

* M. Liero, A. Mielke, and G. Savaré, *Optimal Entropy-Transport problems and a new
  Hellinger–Kantorovich distance between positive measures*, Invent. Math. **211** (2018),
  969–1117, `doi:10.1007/s00222-017-0759-8`, `arXiv:1508.07941`.
* S. Kondratyev, L. Monsaingeon, and D. Vorotnikov, *A new optimal transport distance on the space
  of finite Radon measures*, Adv. Differential Equations **21** (2016), 1117–1164,
  `doi:10.57262/ade/1476369298`.
* Mary Chriselda Antony Oliver, Emmanuel Hartman, Tom Needham, *Conic Formulations of Transport
  Metrics for Unbalanced Measure Networks and Hypernetworks*, arXiv:2508.10888 (2026) (source
  licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Metric Set
open scoped Topology

namespace MeasureTheory

/-! ### 1. Bundled Cone Metric Space -/

/-- The metric cone over `X` with scale parameter `δ` and attenuation kernel `Ω`, carrying
metric, Polish, and Borel instances when `(δ, Ω)` is a metric cone kernel. -/
@[expose] def ConeSpace (_δ : ℝ) (_Ω : ℝ → ℝ) (X : Type*) : Type _ :=
  GenMetricCone X

namespace ConeSpace

variable {δ : ℝ} {Ω : ℝ → ℝ} {X : Type*}

/-- Cone vertex constructor on `ConeSpace δ Ω X`. -/
@[match_pattern, expose]
def vertex : ConeSpace δ Ω X := GenMetricCone.vertex

/-- Positive-radius ray constructor on `ConeSpace δ Ω X`. -/
@[match_pattern, expose]
def ray (x : X) (r : ℝ) (hr : 0 < r) : ConeSpace δ Ω X := GenMetricCone.ray x r hr

/-- Radial coordinate on `ConeSpace δ Ω X`. -/
@[expose] def rad (p : ConeSpace δ Ω X) : ℝ := GenMetricCone.rad p

/-- Lift `(x, r) : X × ℝ` into `ConeSpace δ Ω X`, mapping `r ≤ 0` to `vertex`. -/
@[expose] def mkPoint (x : X) (r : ℝ) : ConeSpace δ Ω X := GenMetricCone.mkPoint x r

/-- Base-space direction coordinate on `ConeSpace δ Ω X`, returning `x₀` at `vertex`. -/
@[expose] def dir (x₀ : X) : ConeSpace δ Ω X → X
  | .vertex => x₀
  | .ray x _ _ => x

/-- Radial coordinate of `vertex` is `0`. -/
@[simp]
lemma rad_vertex : (vertex : ConeSpace δ Ω X).rad = 0 := rfl

/-- Radial coordinate of `ray x r hr` is `r`. -/
@[simp]
lemma rad_ray (x : X) (r : ℝ) (hr : 0 < r) : (ray x r hr : ConeSpace δ Ω X).rad = r := rfl

/-- Nonnegativity of the radial coordinate `rad` on `ConeSpace δ Ω X`. -/
lemma rad_nonneg (p : ConeSpace δ Ω X) : 0 ≤ p.rad := GenMetricCone.rad_nonneg p

/-- Lifting `(x, 0)` yields `vertex`. -/
@[simp]
lemma mkPoint_zero (x : X) : (mkPoint x 0 : ConeSpace δ Ω X) = vertex :=
  GenMetricCone.mkPoint_zero x

/-- Lifting `(x, r)` for `0 < r` yields `ray x r hr`. -/
@[simp]
lemma mkPoint_of_pos {x : X} {r : ℝ} (hr : 0 < r) :
    (mkPoint x r : ConeSpace δ Ω X) = ray x r hr := by
  change GenMetricCone.mkPoint x r = GenMetricCone.ray x r hr
  simp [GenMetricCone.mkPoint_def, hr]

/-- Radial coordinate of `mkPoint x r` for `0 ≤ r`. -/
@[simp]
lemma rad_mkPoint {x : X} {r : ℝ} (hr : 0 ≤ r) : (mkPoint x r : ConeSpace δ Ω X).rad = r :=
  GenMetricCone.rad_mkPoint hr

/-- Direction coordinate of `vertex` is the fallback point `x₀`. -/
@[simp]
lemma dir_vertex (x₀ : X) : dir x₀ (vertex : ConeSpace δ Ω X) = x₀ := rfl

/-- Direction coordinate of `ray x r hr` is `x`. -/
@[simp]
lemma dir_ray (x₀ x : X) (r : ℝ) (hr : 0 < r) :
    dir x₀ (ray x r hr : ConeSpace δ Ω X) = x := rfl

/-- Evaluation of `dir x₀` on `mkPoint x r` for `0 < r`. -/
lemma dir_mkPoint_of_pos (x₀ : X) {x : X} {r : ℝ} (hr : 0 < r) :
    dir x₀ (mkPoint x r : ConeSpace δ Ω X) = x := by
  rw [mkPoint_of_pos hr, dir_ray]

/-- Reconstructing a cone point from its direction and radial coordinates. -/
@[simp]
lemma mkPoint_dir_rad (x₀ : X) (p : ConeSpace δ Ω X) :
    mkPoint (dir x₀ p) p.rad = p := by
  cases p with
  | vertex => exact mkPoint_zero x₀
  | ray x r hr => exact mkPoint_of_pos hr

/-- `ConeSpace δ Ω X` is inhabited by `vertex`. -/
instance instNonempty : Nonempty (ConeSpace δ Ω X) := ⟨vertex⟩

/-- `PseudoMetricSpace` instance on `ConeSpace δ Ω X` for any `IsMetricConeKernel δ Ω`. -/
instance instPseudoMetricSpace [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)] :
    PseudoMetricSpace (ConeSpace δ Ω X) where
  dist p q := genConeDist δ Ω p q
  dist_self p := genConeDist_self (Fact.out : IsMetricConeKernel δ Ω).isConeKernel p
  dist_comm p q := genConeDist_comm p q
  dist_triangle p q r := (Fact.out : IsMetricConeKernel δ Ω).triangle p q r

/-- `MetricSpace` instance on `ConeSpace δ Ω X` when `X` is a `MetricSpace` and
`IsMetricConeKernel δ Ω` holds. -/
instance instMetricSpace [MetricSpace X] [Fact (IsMetricConeKernel δ Ω)] :
    MetricSpace (ConeSpace δ Ω X) where
  eq_of_dist_eq_zero {p q} hpq := by
    have h : IsMetricConeKernel δ Ω := Fact.out
    change genConeDist δ Ω p q = 0 at hpq
    have hδ := h.delta_pos
    cases p with
    | vertex =>
      cases q with
      | vertex => rfl
      | ray y s hs =>
        rw [genConeDist_vertex_ray] at hpq
        have hpos : 0 < 2 * δ * s := by positivity
        exact absurd hpq hpos.ne'
    | ray x r hr =>
      cases q with
      | vertex =>
        rw [genConeDist_ray_vertex] at hpq
        have hpos : 0 < 2 * δ * r := by positivity
        exact absurd hpq hpos.ne'
      | ray y s hs =>
        rw [genConeDist_ray_ray, mul_eq_zero] at hpq
        rcases hpq with h2δ | hsqrt
        · have hpos : 0 < 2 * δ := by positivity
          exact absurd h2δ hpos.ne'
        · have hquad : r ^ 2 + s ^ 2 - 2 * r * s * Ω (dist x y / (2 * δ)) = 0 := by
            by_contra hne
            have hpos := lt_of_le_of_ne
              (h.isConeKernel.coneQuad_nonneg hr.le hs.le _) (Ne.symm hne)
            exact (Real.sqrt_pos.2 hpos).ne' hsqrt
          obtain ⟨rfl, h0 | hle⟩ :=
            (h.isConeKernel.coneQuad_eq_zero_iff hr.le hs.le _).1 hquad
          · exact False.elim (hr.ne' h0)
          · have hxy0 : dist x y ≤ 0 := by
              by_contra! hpos
              have : 0 < dist x y / (2 * δ) := div_pos hpos (by positivity)
              linarith
            obtain rfl := eq_of_dist_eq_zero (le_antisymm hxy0 dist_nonneg)
            rfl

/-- Definitional characterization of the distance on `ConeSpace δ Ω X`. -/
theorem dist_def [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)] (p q : ConeSpace δ Ω X) :
    dist p q = genConeDist δ Ω p q :=
  rfl

/-- Squared cone distance between `mkPoint x r` and `mkPoint y s` for `r, s ≥ 0`. -/
theorem dist_mkPoint_sq [PseudoMetricSpace X] [h : Fact (IsMetricConeKernel δ Ω)]
    (x y : X) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    dist (mkPoint x r : ConeSpace δ Ω X) (mkPoint y s) ^ 2 =
      4 * δ ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * Ω (dist x y / (2 * δ))) :=
  genConeDist_mkPoint_sq h.out.isConeKernel δ x y hr hs

/-- Reverse-triangle-type lower bound `2 * δ * |p.rad - q.rad| ≤ dist p q` on `ConeSpace δ Ω X`. -/
lemma abs_sub_rad_le_dist [PseudoMetricSpace X] [h : Fact (IsMetricConeKernel δ Ω)]
    (p q : ConeSpace δ Ω X) :
    2 * δ * |p.rad - q.rad| ≤ dist p q := by
  have hδ := h.out.delta_pos
  cases p with
  | vertex =>
    cases q with
    | vertex =>
      change 2 * δ * |(0 : ℝ) - 0| ≤ genConeDist δ Ω .vertex .vertex
      simp
    | ray y s hs =>
      change 2 * δ * |0 - s| ≤ genConeDist δ Ω .vertex (.ray y s hs)
      rw [genConeDist_vertex_ray, zero_sub, abs_neg, abs_of_pos hs]
  | ray x r hr =>
    cases q with
    | vertex =>
      change 2 * δ * |r - 0| ≤ genConeDist δ Ω (.ray x r hr) .vertex
      rw [genConeDist_ray_vertex, sub_zero, abs_of_pos hr]
    | ray y s hs =>
      change 2 * δ * |r - s| ≤ genConeDist δ Ω (.ray x r hr) (.ray y s hs)
      rw [genConeDist_ray_ray]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [← Real.sqrt_sq_eq_abs]
      refine Real.sqrt_le_sqrt ?_
      have hle := h.out.isConeKernel.le_one (dist x y / (2 * δ))
      have hmul : 0 ≤ 2 * r * s := by positivity
      nlinarith [show (r - s) ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s by ring]

/-! ### 2. Continuity, Borel Structure, and Polish Property -/

private lemma dist_mkPoint_vertex [PseudoMetricSpace X] [h : Fact (IsMetricConeKernel δ Ω)]
    (x : X) {r : ℝ} (hr : 0 ≤ r) :
    dist (mkPoint x r : ConeSpace δ Ω X) vertex = 2 * δ * r := by
  have hδ := h.out.delta_pos
  have hsq : dist (mkPoint x r : ConeSpace δ Ω X) vertex ^ 2 = (2 * δ * r) ^ 2 := by
    rw [← mkPoint_zero x, dist_mkPoint_sq x x hr le_rfl]
    ring
  rw [← Real.sqrt_sq dist_nonneg, hsq, Real.sqrt_sq (by positivity)]

private lemma lipschitzWith_rad [PseudoMetricSpace X] [h : Fact (IsMetricConeKernel δ Ω)] :
    LipschitzWith ⟨(2 * δ)⁻¹, inv_nonneg.2 (by positivity [h.out.delta_pos])⟩
      (rad : ConeSpace δ Ω X → ℝ) := by
  have hδ := h.out.delta_pos
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [Real.dist_eq]
  have hle := abs_sub_rad_le_dist p q
  calc |p.rad - q.rad| = (2 * δ)⁻¹ * (2 * δ * |p.rad - q.rad|) := by field_simp [hδ.ne']
    _ ≤ (2 * δ)⁻¹ * dist p q := mul_le_mul_of_nonneg_left hle (by positivity)

private lemma dist_lt_of_dist_mkPoint_sq_lt [PseudoMetricSpace X]
    [h : Fact (IsMetricConeKernel δ Ω)] {x y : X} {r s a ε : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (ha : 0 < a) (har : a ≤ r * s)
    (hdist : dist (mkPoint x r : ConeSpace δ Ω X) (mkPoint y s) ^ 2 <
      8 * δ ^ 2 * a * (1 - Ω (ε / (2 * δ)))) :
    dist x y < ε := by
  have hδ := h.out.delta_pos
  rw [dist_mkPoint_sq x y hr hs] at hdist
  have hident :
      4 * δ ^ 2 * (r ^ 2 + s ^ 2 - 2 * r * s * Ω (dist x y / (2 * δ))) =
        4 * δ ^ 2 * (r - s) ^ 2 +
          8 * δ ^ 2 * (r * s) * (1 - Ω (dist x y / (2 * δ))) := by ring
  rw [hident] at hdist
  have h1_sub_nn : 0 ≤ 1 - Ω (dist x y / (2 * δ)) :=
    sub_nonneg.2 (h.out.isConeKernel.le_one _)
  have har_le : 8 * δ ^ 2 * a * (1 - Ω (dist x y / (2 * δ))) ≤
      8 * δ ^ 2 * (r * s) * (1 - Ω (dist x y / (2 * δ))) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left har (by positivity)) h1_sub_nn
  have hsq_nn : 0 ≤ 4 * δ ^ 2 * (r - s) ^ 2 := by positivity
  have hmul_lt : 8 * δ ^ 2 * a * (1 - Ω (dist x y / (2 * δ))) <
      8 * δ ^ 2 * a * (1 - Ω (ε / (2 * δ))) := by linarith
  have h1_sub_lt : 1 - Ω (dist x y / (2 * δ)) < 1 - Ω (ε / (2 * δ)) :=
    lt_of_mul_lt_mul_left hmul_lt (by positivity)
  have hΩ_lt : Ω (ε / (2 * δ)) < Ω (dist x y / (2 * δ)) := by linarith
  have hz_lt : dist x y / (2 * δ) < ε / (2 * δ) := by
    by_contra! hge
    exact hΩ_lt.not_ge (h.out.isConeKernel.antitone hge)
  rwa [div_lt_div_iff_of_pos_right (by positivity)] at hz_lt

private lemma subsingleton_of_isEmpty [IsEmpty X] : Subsingleton (ConeSpace δ Ω X) :=
  ⟨fun a b ↦ by
    cases a with
    | vertex => cases b with
      | vertex => rfl
      | ray y _ _ => exact IsEmpty.elim ‹_› y
    | ray x _ _ => exact IsEmpty.elim ‹_› x⟩

/-- Continuity of `mkPoint` on `X × {r : ℝ | 0 ≤ r}` when `Ω` is continuous on `[0, ∞)`. -/
theorem continuousOn_mkPoint [PseudoMetricSpace X] [h : Fact (IsMetricConeKernel δ Ω)]
    (hΩc : ContinuousOn Ω (Ici 0)) :
    ContinuousOn (fun z : X × ℝ ↦ (mkPoint z.1 z.2 : ConeSpace δ Ω X))
      (univ ×ˢ Ici 0) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨x₀, r₀⟩ ⟨_, hr₀ : 0 ≤ r₀⟩ ε hε
  have hδ := h.out.delta_pos
  rcases hr₀.eq_or_lt with rfl | hr₀pos
  · -- Step 1: continuity at the vertex `(x₀, 0)`
    refine ⟨ε / (2 * δ), by positivity, ?_⟩
    rintro ⟨x, r⟩ ⟨_, hr : 0 ≤ r⟩ hdist
    have hr_lt : r < ε / (2 * δ) := by
      have h2 : dist r (0 : ℝ) ≤ dist (x, r) (x₀, (0 : ℝ)) := le_max_right _ _
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hr] at h2
      exact h2.trans_lt hdist
    rw [mkPoint_zero, dist_mkPoint_vertex x hr]
    calc 2 * δ * r < 2 * δ * (ε / (2 * δ)) := mul_lt_mul_of_pos_left hr_lt (by positivity)
      _ = ε := by field_simp [hδ.ne']
  · -- Step 2: continuity at positive-radius points `(x₀, r₀)`
    obtain ⟨η₁, hη₁, hΩ_lip⟩ := Metric.continuousWithinAt_iff.1
      (hΩc 0 le_rfl) (ε ^ 2 / (32 * δ ^ 2 * r₀ ^ 2)) (by positivity)
    set η := min (2 * δ * η₁) (ε / (4 * δ))
    refine ⟨η, by positivity, ?_⟩
    rintro ⟨x, r⟩ ⟨_, hr : 0 ≤ r⟩ hdist
    have hx_lt : dist x x₀ < 2 * δ * η₁ :=
      (le_max_left (dist x x₀) (dist r r₀)).trans_lt (hdist.trans_le (min_le_left _ _))
    have hr_lt : |r - r₀| < ε / (4 * δ) := by
      rw [← Real.dist_eq]
      exact (le_max_right (dist x x₀) (dist r r₀)).trans_lt (hdist.trans_le (min_le_right _ _))
    have hz_nonneg : 0 ≤ dist x x₀ / (2 * δ) := div_nonneg dist_nonneg (by positivity)
    have hz_lt : dist x x₀ / (2 * δ) < η₁ := by
      rw [div_lt_iff₀ (by positivity)]
      simpa [mul_comm] using hx_lt
    have hΩ_lt : |Ω (dist x x₀ / (2 * δ)) - 1| < ε ^ 2 / (32 * δ ^ 2 * r₀ ^ 2) := by
      have hsub := hΩ_lip hz_nonneg (by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg hz_nonneg]
        exact hz_lt)
      rw [Real.dist_eq, h.out.isConeKernel.apply_zero] at hsub
      exact hsub
    have h1_sub : 1 - Ω (dist x x₀ / (2 * δ)) < ε ^ 2 / (32 * δ ^ 2 * r₀ ^ 2) := by
      linarith [(abs_lt.1 hΩ_lt).1]
    have hang_sq : dist (mkPoint x r₀ : ConeSpace δ Ω X) (mkPoint x₀ r₀) ^ 2 < (ε / 2) ^ 2 := by
      rw [dist_mkPoint_sq x x₀ hr₀pos.le hr₀pos.le]
      have hfactor : 4 * δ ^ 2 * (r₀ ^ 2 + r₀ ^ 2 - 2 * r₀ * r₀ * Ω (dist x x₀ / (2 * δ))) =
          8 * δ ^ 2 * r₀ ^ 2 * (1 - Ω (dist x x₀ / (2 * δ))) := by ring
      rw [hfactor]
      calc 8 * δ ^ 2 * r₀ ^ 2 * (1 - Ω (dist x x₀ / (2 * δ)))
          < 8 * δ ^ 2 * r₀ ^ 2 * (ε ^ 2 / (32 * δ ^ 2 * r₀ ^ 2)) :=
            mul_lt_mul_of_pos_left h1_sub (by positivity)
        _ = (ε / 2) ^ 2 := by field_simp [hδ.ne', hr₀pos.ne']; ring
    have hang : dist (mkPoint x r₀ : ConeSpace δ Ω X) (mkPoint x₀ r₀) < ε / 2 :=
      lt_of_pow_lt_pow_left₀ 2 (by positivity) hang_sq
    have hrad_dist : dist (mkPoint x r : ConeSpace δ Ω X) (mkPoint x r₀) < ε / 2 := by
      change genConeDist δ Ω (GenMetricCone.mkPoint x r) (GenMetricCone.mkPoint x r₀) < ε / 2
      rw [genConeDist_same_fiber h.out.isConeKernel hδ.le x hr hr₀pos.le]
      calc 2 * δ * |r - r₀| < 2 * δ * (ε / (4 * δ)) :=
            mul_lt_mul_of_pos_left hr_lt (by positivity)
        _ = ε / 2 := by field_simp [hδ.ne']; ring
    have htri := dist_triangle (mkPoint x r : ConeSpace δ Ω X) (mkPoint x r₀) (mkPoint x₀ r₀)
    exact htri.trans_lt (by simpa [add_halves] using add_lt_add hrad_dist hang)

private lemma mkPoint_eq_mkPoint_max (x : X) (r : ℝ) :
    (mkPoint x r : ConeSpace δ Ω X) = mkPoint x (max r 0) := by
  by_cases hr : 0 < r
  · rw [max_eq_left hr.le]
  · have hr0 : r ≤ 0 := not_lt.1 hr
    rw [max_eq_right hr0, mkPoint_zero]
    change GenMetricCone.mkPoint x r = GenMetricCone.vertex
    simp [GenMetricCone.mkPoint_def, hr]

/-- Global continuity of `mkPoint : X × ℝ → ConeSpace δ Ω X` when `Ω` is continuous on
`[0, ∞)`. -/
theorem continuous_mkPoint [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)]
    (hΩc : ContinuousOn Ω (Ici 0)) :
    Continuous (fun z : X × ℝ ↦ (mkPoint z.1 z.2 : ConeSpace δ Ω X)) := by
  have hcomp : Continuous (fun z : X × ℝ ↦ (mkPoint z.1 (max z.2 0) : ConeSpace δ Ω X)) :=
    (continuousOn_mkPoint hΩc).comp_continuous
      (continuous_fst.prodMk (continuous_snd.max continuous_const))
      (fun z ↦ ⟨mem_univ z.1, le_max_right z.2 0⟩)
  simpa only [← mkPoint_eq_mkPoint_max] using hcomp

/-- Canonical Borel `MeasurableSpace` on `ConeSpace δ Ω X`. -/
instance instMeasurableSpace [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)] :
    MeasurableSpace (ConeSpace δ Ω X) :=
  borel (ConeSpace δ Ω X)

/-- `ConeSpace δ Ω X` is a `BorelSpace`. -/
instance instBorelSpace [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)] :
    BorelSpace (ConeSpace δ Ω X) :=
  ⟨rfl⟩

/-- Borel measurability of `mkPoint : X × ℝ → ConeSpace δ Ω X` when `Ω` is continuous on
`[0, ∞)`. -/
theorem measurable_mkPoint [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fact (IsMetricConeKernel δ Ω)] (hΩc : ContinuousOn Ω (Ici 0)) :
    Measurable (fun z : X × ℝ ↦ (mkPoint z.1 z.2 : ConeSpace δ Ω X)) :=
  (continuous_mkPoint hΩc).measurable

/-- Continuity of `rad : ConeSpace δ Ω X → ℝ`. -/
theorem continuous_rad [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)] :
    Continuous (rad : ConeSpace δ Ω X → ℝ) :=
  lipschitzWith_rad.continuous

/-- Borel measurability of `rad : ConeSpace δ Ω X → ℝ`. -/
theorem measurable_rad [PseudoMetricSpace X] [Fact (IsMetricConeKernel δ Ω)] :
    Measurable (rad : ConeSpace δ Ω X → ℝ) :=
  continuous_rad.measurable

/-- Continuity of `dir x₀ : ConeSpace δ Ω X → X` on the open complement `{vertex}ᶜ`. -/
theorem continuousOn_dir [PseudoMetricSpace X] [h : Fact (IsMetricConeKernel δ Ω)] (x₀ : X) :
    ContinuousOn (dir x₀ : ConeSpace δ Ω X → X) ({vertex}ᶜ) := by
  have hδ := h.out.delta_pos
  rw [Metric.continuousOn_iff]
  intro p hp ε hε
  cases p with
  | vertex => exact False.elim (hp (mem_singleton vertex))
  | ray x r hr =>
    set c : ℝ := 1 - Ω (ε / (2 * δ))
    have hc : 0 < c := sub_pos.2 (h.out.isConeKernel.lt_one_of_pos (by positivity))
    have hη_sq : 0 < 4 * δ ^ 2 * r ^ 2 * c := by positivity
    refine ⟨min (δ * r) (Real.sqrt (4 * δ ^ 2 * r ^ 2 * c)),
      lt_min (by positivity) (Real.sqrt_pos.2 hη_sq), ?_⟩
    intro q _hq hdist
    have hd_rad : 2 * δ * |q.rad - r| < δ * r :=
      (abs_sub_rad_le_dist q (ray x r hr)).trans_lt (hdist.trans_le (min_le_left _ _))
    have hqr_half : r / 2 < q.rad := by
      have habs : |q.rad - r| < r / 2 := by
        have h1 : 2 * δ * |q.rad - r| < 2 * δ * (r / 2) := by linarith
        exact lt_of_mul_lt_mul_left h1 (by positivity)
      linarith [(abs_lt.1 habs).1]
    cases q with
    | vertex =>
      change r / 2 < 0 at hqr_half
      linarith
    | ray y s hs =>
      change r / 2 < s at hqr_half
      change dist y x < ε
      have hd_sq : dist (mkPoint y s : ConeSpace δ Ω X) (mkPoint x r) ^ 2 <
          8 * δ ^ 2 * (r ^ 2 / 2) * (1 - Ω (ε / (2 * δ))) := by
        rw [mkPoint_of_pos hs, mkPoint_of_pos hr]
        have hlt : dist (ray y s hs : ConeSpace δ Ω X) (ray x r hr) <
            Real.sqrt (4 * δ ^ 2 * r ^ 2 * c) :=
          hdist.trans_le (min_le_right _ _)
        have hsq := pow_lt_pow_left₀ hlt dist_nonneg two_ne_zero
        rw [Real.sq_sqrt hη_sq.le] at hsq
        simpa [c, show 8 * δ ^ 2 * (r ^ 2 / 2) = 4 * δ ^ 2 * r ^ 2 by ring] using hsq
      exact dist_lt_of_dist_mkPoint_sq_lt hs.le hr.le (by positivity) (by nlinarith) hd_sq

/-- Borel measurability of `dir x₀ : ConeSpace δ Ω X → X`. -/
theorem measurable_dir [PseudoMetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [Fact (IsMetricConeKernel δ Ω)] (x₀ : X) :
    Measurable (dir x₀ : ConeSpace δ Ω X → X) := by
  have hclosed : IsClosed ({vertex} : Set (ConeSpace δ Ω X)) := by
    have hset : ({vertex} : Set (ConeSpace δ Ω X)) = rad ⁻¹' {0} := by
      ext p
      simp only [mem_singleton_iff, mem_preimage]
      cases p with
      | vertex => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      | ray x r hr => exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h hr.ne'⟩
    rw [hset]
    exact isClosed_singleton.preimage continuous_rad
  have h1 : Measurable (({vertex} : Set (ConeSpace δ Ω X)).domRestrict (dir x₀)) := by
    have heq : ({vertex} : Set (ConeSpace δ Ω X)).domRestrict (dir x₀) = fun _ ↦ x₀ :=
      funext fun ⟨p, hp⟩ ↦ by
        rw [mem_singleton_iff] at hp
        subst hp
        rfl
    rw [heq]
    exact measurable_const
  have h2 : Measurable (({vertex} : Set (ConeSpace δ Ω X))ᶜ.domRestrict (dir x₀)) :=
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_dir x₀)).measurable
  exact measurable_of_restrict_of_restrict_compl hclosed.measurableSet h1 h2

/-- `ConeSpace δ Ω X` is separable whenever `X` is separable and `Ω` is continuous on
`[0, ∞)`. -/
instance instSeparableSpace [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [Fact (IsMetricConeKernel δ Ω)] [Fact (ContinuousOn Ω (Ici 0))] :
    TopologicalSpace.SeparableSpace (ConeSpace δ Ω X) := by
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · have := subsingleton_of_isEmpty (δ := δ) (Ω := Ω) (X := X)
    infer_instance
  · have hcont := continuous_mkPoint (δ := δ) (Ω := Ω) (X := X) Fact.out
    have hD_univ : range (fun z : X × ℝ ↦ (mkPoint z.1 z.2 : ConeSpace δ Ω X)) = univ := by
      ext p
      simp only [mem_range, Prod.exists, mem_univ, iff_true]
      cases p with
      | vertex => exact ⟨x₀, 0, mkPoint_zero x₀⟩
      | ray x r hr => exact ⟨x, r, mkPoint_of_pos hr⟩
    exact TopologicalSpace.isSeparable_univ_iff.1
      (hD_univ ▸ TopologicalSpace.isSeparable_range hcont)

/-- `ConeSpace δ Ω X` is second countable whenever `X` is separable and `Ω` is continuous on
`[0, ∞)`. -/
instance instSecondCountableTopology [PseudoMetricSpace X] [TopologicalSpace.SeparableSpace X]
    [Fact (IsMetricConeKernel δ Ω)] [Fact (ContinuousOn Ω (Ici 0))] :
    SecondCountableTopology (ConeSpace δ Ω X) :=
  UniformSpace.secondCountable_of_separable (ConeSpace δ Ω X)

/-- `ConeSpace δ Ω X` is complete whenever `X` is a complete metric space and `Ω` is continuous on
`[0, ∞)`. -/
instance instCompleteSpace [MetricSpace X] [CompleteSpace X]
    [Fact (IsMetricConeKernel δ Ω)] [Fact (ContinuousOn Ω (Ici 0))] :
    CompleteSpace (ConeSpace δ Ω X) := by
  have h : IsMetricConeKernel δ Ω := Fact.out
  have hδ := h.delta_pos
  rcases isEmpty_or_nonempty X with _ | ⟨⟨x₀⟩⟩
  · have := subsingleton_of_isEmpty (δ := δ) (Ω := Ω) (X := X)
    infer_instance
  · refine Metric.complete_of_cauchySeq_tendsto fun p hp ↦ ?_
    let r : ℕ → ℝ := fun n ↦ (p n).rad
    let x : ℕ → X := fun n ↦ dir x₀ (p n)
    have hpr : ∀ n, p n = mkPoint (x n) (r n) := fun n ↦ (mkPoint_dir_rad x₀ (p n)).symm
    -- Step 1: radial coordinates converge to `r₀ ≥ 0`
    have hr_cauchy : CauchySeq r := lipschitzWith_rad.uniformContinuous.comp_cauchySeq hp
    obtain ⟨r₀, hr₀⟩ := cauchySeq_tendsto_of_complete hr_cauchy
    have hr₀_nonneg : 0 ≤ r₀ :=
      ge_of_tendsto hr₀ (Eventually.of_forall fun n ↦ (p n).rad_nonneg)
    rcases hr₀_nonneg.eq_or_lt with rfl | hr₀_pos
    · -- Step 2a: if `r₀ = 0`, then `p n → vertex`
      refine ⟨vertex, ?_⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hr₀ (ε / (2 * δ)) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hpr n, dist_mkPoint_vertex (x n) (p n).rad_nonneg]
      have hrn : r n < ε / (2 * δ) := by
        have := hN n hn
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (p n).rad_nonneg] at this
      calc 2 * δ * r n < 2 * δ * (ε / (2 * δ)) := mul_lt_mul_of_pos_left hrn (by positivity)
        _ = ε := by field_simp [hδ.ne']
    · -- Step 2b: if `0 < r₀`, then directions `x n` are Cauchy and `p n → mkPoint x₀' r₀`
      have hx_cauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        set c : ℝ := 1 - Ω (ε / (2 * δ))
        have hc : 0 < c := sub_pos.2 (h.isConeKernel.lt_one_of_pos (by positivity))
        obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hr₀ (r₀ / 2) (by positivity)
        have hη : 0 < 2 * δ ^ 2 * r₀ ^ 2 * c := by positivity
        obtain ⟨N₂, hN₂⟩ := Metric.cauchySeq_iff.1 hp (Real.sqrt (2 * δ ^ 2 * r₀ ^ 2 * c))
          (Real.sqrt_pos.2 hη)
        refine ⟨max N₁ N₂, fun m hm n hn ↦ ?_⟩
        have hrm : r₀ / 2 ≤ r m := by
          have := hN₁ m ((le_max_left N₁ N₂).trans hm)
          rw [Real.dist_eq] at this
          linarith [(abs_lt.1 this).1]
        have hrn : r₀ / 2 ≤ r n := by
          have := hN₁ n ((le_max_left N₁ N₂).trans hn)
          rw [Real.dist_eq] at this
          linarith [(abs_lt.1 this).1]
        have hd_lt : dist (mkPoint (x m) (r m) : ConeSpace δ Ω X) (mkPoint (x n) (r n)) ^ 2 <
            8 * δ ^ 2 * (r₀ ^ 2 / 4) * (1 - Ω (ε / (2 * δ))) := by
          have h1 := hN₂ m ((le_max_right N₁ N₂).trans hm) n ((le_max_right N₁ N₂).trans hn)
          have h2 : dist (p m) (p n) ^ 2 < Real.sqrt (2 * δ ^ 2 * r₀ ^ 2 * c) ^ 2 :=
            sq_lt_sq' (by linarith [dist_nonneg (x := p m) (y := p n)]) h1
          rw [Real.sq_sqrt hη.le] at h2
          rw [← hpr m, ← hpr n]
          simpa [c, show 8 * δ ^ 2 * (r₀ ^ 2 / 4) = 2 * δ ^ 2 * r₀ ^ 2 by ring] using h2
        exact dist_lt_of_dist_mkPoint_sq_lt (p m).rad_nonneg (p n).rad_nonneg
          (by positivity) (by nlinarith) hd_lt
      obtain ⟨x₀', hx₀'⟩ := cauchySeq_tendsto_of_complete hx_cauchy
      refine ⟨mkPoint x₀' r₀, ?_⟩
      have hpair : Tendsto (fun n ↦ (x n, r n)) atTop (𝓝 (x₀', r₀)) :=
        hx₀'.prodMk_nhds hr₀
      have hcont_at : ContinuousAt (fun z : X × ℝ ↦ (mkPoint z.1 z.2 : ConeSpace δ Ω X))
          (x₀', r₀) :=
        (continuous_mkPoint Fact.out).continuousAt
      simpa only [Function.comp_def, ← hpr] using hcont_at.tendsto.comp hpair

/-- `ConeSpace δ Ω X` is a `PolishSpace` whenever `X` is a complete separable metric space and
`Ω` is continuous on `[0, ∞)`. -/
instance instPolishSpace [MetricSpace X] [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    [Fact (IsMetricConeKernel δ Ω)] [Fact (ContinuousOn Ω (Ici 0))] :
    PolishSpace (ConeSpace δ Ω X) :=
  inferInstance

end ConeSpace

/-! ### 3. Concrete Witness on `ConeSpace` -/

/-- Non-vacuity and scale-factor witness on `ConeSpace 1 truncCosKernel ℝ`: two positive-radius
points on the same ray have distance `2 * 1 * |r - s|` (not `|r - s|`), and distinct rays satisfy
`IsMetricConeKernel 1 truncCosKernel`. -/
theorem coneSpace_witness_real :
    ∃ (h : Fact (IsMetricConeKernel 1 truncCosKernel)),
      let _ := h
      dist (ConeSpace.mkPoint (0 : ℝ) 1 : ConeSpace 1 truncCosKernel ℝ)
        (ConeSpace.mkPoint (0 : ℝ) 3) = 4 := by
  refine ⟨⟨isMetricConeKernel_truncCos zero_lt_one⟩, ?_⟩
  change genConeDist 1 truncCosKernel (GenMetricCone.mkPoint (0 : ℝ) 1)
    (GenMetricCone.mkPoint (0 : ℝ) 3) = 4
  rw [genConeDist_same_fiber isConeKernel_truncCos zero_le_one (0 : ℝ) zero_le_one (by norm_num)]
  norm_num

end MeasureTheory
