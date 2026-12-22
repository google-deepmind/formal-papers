module

public import PaperLib.Geometry.DiscreteConformal.EuclideanTriangle
public import PaperLib.Geometry.HyperbolicPolyhedra.PrismVolume
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

import Mathlib.Analysis.Calculus.Monotone
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.SpecialFunctions.Integrability.Log

/-!
# Euclidean Vertex-Scaling Admissibility and Luo--Bobenko--Pinkall--Springborn Triangle Energy

This module specializes the Euclidean single-triangle discrete conformal geometry of
`PaperLib.Geometry.DiscreteConformal.EuclideanTriangle` to Luo's vertex scaling
($\varepsilon = (0, 0, 0)$ and $\eta_k = \overline{l}_k^2 / 2$), establishes the global continuity
and symmetry laws of Milnor's Lobachevsky function `HyperbolicSurface.lobachevsky`, proves that the
admissible vertex-scaling domain $\Omega(\overline{l})$ is homeomorphic to the open convex metric
triangle cone (hence contractible and simply connected), constructs Luo's explicit single-triangle
energy $F_{\overline{l}}$ alongside the Bobenko--Pinkall--Springborn logarithmic cone
$\Omega_{\mathrm{log}}$, potential $f_{\mathrm{BPS}}$, and building block $h_{\overline{l}}$,
computes $\nabla F_{\overline{l}}(u) = -\Theta(\overline{l}, u)$ and the $C^1$ path-integral
representation, and establishes Kou\v{r}imsk\'{a}-type single-triangle degeneration exclusions,
uniform energy bounds, and corner-angle limits.

## Main declarations

- `DiscreteConformal.continuous_lobachevsky`, `DiscreteConformal.lobachevsky_pi_div_two`,
  `DiscreteConformal.lobachevsky_pi`, `DiscreteConformal.lobachevsky_add_pi`,
  `DiscreteConformal.lobachevsky_pi_sub`: global continuity, special values, $\pi$-periodicity, and
  reflection symmetry of Milnor's Lobachevsky function.
- `DiscreteConformal.vertexScalingWeight`, `DiscreteConformal.IsVertexScalingAdmissible`,
  `DiscreteConformal.vertexScalingAngle`, `DiscreteConformal.luoTriangleEnergy`,
  `DiscreteConformal.IsLogEdgeAdmissible`, `DiscreteConformal.logEdgeAngle`,
  `DiscreteConformal.bpsTrianglePotential`, `DiscreteConformal.bpsScaledLogSqLen`,
  `DiscreteConformal.bpsVertexScalingBlock`: vertex-scaling weights, admissibility, Luo's
  single-triangle energy, and Bobenko--Pinkall--Springborn potentials with permutation equivariance.
- `DiscreteConformal.MetricTriangleCone`, `DiscreteConformal.vertexScalingHomeomorph`,
  `DiscreteConformal.admissibleHomeomorphMetricCone`,
  `DiscreteConformal.contractibleSpace_vertexScalingAdmissible`,
  `DiscreteConformal.simplyConnectedSpace_vertexScalingAdmissible`: homeomorphism with the open
  convex metric triangle cone, contractibility, and simple connectivity of $\Omega(\overline{l})$.
- `DiscreteConformal.luoTriangleEnergy_zero`, `DiscreteConformal.hasFDerivAt_luoTriangleEnergy`,
  `DiscreteConformal.contDiffOn_luoTriangleEnergy`,
  `DiscreteConformal.luoTriangleEnergy_add_const`,
  `DiscreteConformal.bpsVertexScalingBlock_sub_luoTriangleEnergy`,
  `DiscreteConformal.luoTriangleEnergy_eq_neg_integral_along_path`: smoothness, gradient
  $-\Theta(\overline{l}, u)$, shift identity, constant difference with $h_{\overline{l}}$, and
  path-integral formula.
- `DiscreteConformal.not_isVertexScalingAdmissible_of_one_bdd_two_atTop`,
  `DiscreteConformal.abs_luoTriangleEnergy_le_of_two_bounded`,
  `DiscreteConformal.tendsto_vertexScalingAngle_zero_and_mul_zero_of_atTop`,
  `DiscreteConformal.tendsto_luoTriangleEnergy_of_two_tendsto_and_atTop`: single-triangle
  degeneration exclusion, uniform boundedness of $F_{\overline{l}}$, and limit behavior when two
  corners converge and one diverges to $+\infty$.

## References

* Xu Xu, Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
  arXiv:2110.12326 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace DiscreteConformal

open Filter Set HyperbolicSurface
open scoped ContDiff Matrix Topology

/-! ### Global Continuity and Symmetries of Milnor's Lobachevsky Function -/

private lemma intervalIntegrable_log_abs_two_sin (a b : ℝ) :
    IntervalIntegrable (fun t ↦ Real.log |2 * Real.sin t|) MeasureTheory.volume a b := by
  rw [show (fun t ↦ Real.log |2 * Real.sin t|) = fun t ↦ Real.log (2 * Real.sin t) from
    funext fun _ ↦ Real.log_abs _]
  exact ((analyticOnNhd_const (v := (2 : ℝ))).mul
    Real.analyticOnNhd_sin).meromorphicOn.intervalIntegrable_log

/-- Milnor's Lobachevsky function `HyperbolicSurface.lobachevsky` is globally continuous on `ℝ`. -/
theorem continuous_lobachevsky : Continuous lobachevsky := by
  rw [show lobachevsky = fun θ ↦ -∫ t in (0 : ℝ)..θ, Real.log |2 * Real.sin t| from
    funext lobachevsky_def]
  exact (intervalIntegral.continuous_primitive intervalIntegrable_log_abs_two_sin 0).neg

/-- Special value $\Lambda(\pi / 2) = 0$ of Milnor's Lobachevsky function. -/
@[simp]
theorem lobachevsky_pi_div_two : lobachevsky (Real.pi / 2) = 0 := by
  set g : ℝ → ℝ := fun t ↦ Real.log |2 * Real.sin t|
  set I : ℝ := ∫ t in (0 : ℝ)..(Real.pi / 2), g t
  have hg_pi_sub : ∀ t : ℝ, g (Real.pi - t) = g t := fun t ↦ by
    dsimp [g]; rw [Real.sin_pi_sub]
  have hrefl_pi : ∫ t in (Real.pi / 2)..Real.pi, g t = I := by
    have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
    calc ∫ t in (Real.pi / 2)..Real.pi, g t
        = ∫ t in (0 : ℝ)..(Real.pi / 2), g (Real.pi - t) := hc.symm
      _ = I := intervalIntegral.integral_congr fun t _ ↦ hg_pi_sub t
  have hsum_pi : ∫ t in (0 : ℝ)..Real.pi, g t = 2 * I := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (intervalIntegrable_log_abs_two_sin 0 (Real.pi / 2))
      (intervalIntegrable_log_abs_two_sin (Real.pi / 2) Real.pi), hrefl_pi]
    ring
  have hmul2 : ∫ t in (0 : ℝ)..(Real.pi / 2), g (2 * t) = I := by
    have hm := intervalIntegral.integral_comp_mul_left (c := (2 : ℝ)) g two_ne_zero
      (a := 0) (b := Real.pi / 2)
    rw [mul_zero, show (2 : ℝ) * (Real.pi / 2) = Real.pi by ring, smul_eq_mul] at hm
    linarith
  have hrefl_half : ∫ t in (0 : ℝ)..(Real.pi / 2), g (Real.pi / 2 - t) = I := by
    have hc := intervalIntegral.integral_comp_sub_left g (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    rw [sub_zero, sub_self] at hc
    exact hc
  have hae : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc (0 : ℝ) (Real.pi / 2) → g (2 * t) = g t + g (Real.pi / 2 - t) := by
    have h0 : ({0, Real.pi / 2} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume := by
      rw [MeasureTheory.compl_mem_ae_iff]
      exact (Set.Finite.insert 0 (Set.finite_singleton (Real.pi / 2))).measure_zero _
    filter_upwards [h0] with t ht hmem
    rw [Set.uIoc_of_le (by positivity)] at hmem
    have ht0 : 0 < t := hmem.1
    have htpi2 : t < Real.pi / 2 := lt_of_le_of_ne hmem.2 (fun h ↦ ht (by simp [h]))
    have hsin_pos : 0 < 2 * Real.sin t :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi ht0 (by linarith [Real.pi_pos]))
    have hcos_pos : 0 < 2 * Real.cos t :=
      mul_pos two_pos (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], htpi2⟩)
    dsimp [g]
    rw [Real.sin_pi_div_two_sub, Real.sin_two_mul,
      show 2 * (2 * Real.sin t * Real.cos t) = (2 * Real.sin t) * (2 * Real.cos t) by ring,
      abs_of_pos (mul_pos hsin_pos hcos_pos), abs_of_pos hsin_pos, abs_of_pos hcos_pos,
      Real.log_mul hsin_pos.ne' hcos_pos.ne']
  have h2I : ∫ t in (0 : ℝ)..(Real.pi / 2), g (2 * t) = 2 * I := by
    have hcongr := intervalIntegral.integral_congr_ae hae
    have hint2 : IntervalIntegrable (fun t ↦ g (Real.pi / 2 - t)) MeasureTheory.volume
        0 (Real.pi / 2) := by
      have hsub := (intervalIntegrable_log_abs_two_sin 0 (Real.pi / 2)).comp_sub_left (Real.pi / 2)
      rw [sub_zero, sub_self] at hsub
      exact hsub.symm
    rw [hcongr, intervalIntegral.integral_add
      (intervalIntegrable_log_abs_two_sin 0 (Real.pi / 2)) hint2, hrefl_half]
    dsimp [I]; ring
  have hI0 : I = 0 := by linarith
  rw [lobachevsky_def]
  exact neg_eq_zero.mpr hI0

/-- Special value $\Lambda(\pi) = 0$ of Milnor's Lobachevsky function. -/
@[simp]
theorem lobachevsky_pi : lobachevsky Real.pi = 0 := by
  set g : ℝ → ℝ := fun t ↦ Real.log |2 * Real.sin t|
  have hc := intervalIntegral.integral_comp_sub_left g Real.pi (a := 0) (b := Real.pi / 2)
  rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hc
  have hg_pi_sub : ∫ t in (0 : ℝ)..(Real.pi / 2), g (Real.pi - t) =
      ∫ t in (0 : ℝ)..(Real.pi / 2), g t :=
    intervalIntegral.integral_congr fun t _ ↦ by dsimp [g]; rw [Real.sin_pi_sub]
  have h0 : ∫ t in (0 : ℝ)..(Real.pi / 2), g t = 0 := by
    have := lobachevsky_pi_div_two; rw [lobachevsky_def, neg_eq_zero] at this; exact this
  rw [lobachevsky_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_abs_two_sin 0 (Real.pi / 2))
    (intervalIntegrable_log_abs_two_sin (Real.pi / 2) Real.pi), ← hc, hg_pi_sub, h0]
  simp

/-- Milnor's Lobachevsky function is $\pi$-periodic: $\Lambda(\theta + \pi) = \Lambda(\theta)$. -/
theorem lobachevsky_add_pi (θ : ℝ) : lobachevsky (θ + Real.pi) = lobachevsky θ := by
  set g : ℝ → ℝ := fun t ↦ Real.log |2 * Real.sin t|
  have hpi : ∫ t in (0 : ℝ)..Real.pi, g t = 0 := by
    have := lobachevsky_pi; rw [lobachevsky_def, neg_eq_zero] at this; exact this
  have hshift := intervalIntegral.integral_comp_add_right g Real.pi (a := 0) (b := θ)
  rw [zero_add] at hshift
  have hper : ∫ t in (0 : ℝ)..θ, g (t + Real.pi) = ∫ t in (0 : ℝ)..θ, g t :=
    intervalIntegral.integral_congr fun t _ ↦ by
      dsimp [g]; rw [Real.sin_add_pi, mul_neg, abs_neg]
  rw [lobachevsky_def, ← intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_log_abs_two_sin 0 Real.pi)
    (intervalIntegrable_log_abs_two_sin Real.pi (θ + Real.pi)),
    hpi, zero_add, ← hshift, hper, ← lobachevsky_def]

/-- Reflection symmetry $\Lambda(\pi - \theta) = -\Lambda(\theta)$ of Milnor's Lobachevsky
function. -/
theorem lobachevsky_pi_sub (θ : ℝ) : lobachevsky (Real.pi - θ) = -lobachevsky θ := by
  rw [show Real.pi - θ = -θ + Real.pi by ring, lobachevsky_add_pi, lobachevsky_neg]

/-! ### Vertex-Scaling Weights, Admissibility, and the Metric Triangle Cone -/

private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl

private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl

private lemma fin3_eq_zero_or_one_or_two (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

/-- `Fin 3` index helper for vertex-scaling calculations. -/
private lemma fin3_sum_other (u : Fin 3 → ℝ) (k : Fin 3) :
    u (k + 1) + u (k + 2) = ∑ m : Fin 3, u m - u k := by
  rw [Fin.sum_univ_three]
  rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
  · change u 1 + u 2 = u 0 + u 1 + u 2 - u 0; ring
  · change u 2 + u 0 = u 0 + u 1 + u 2 - u 1; ring
  · change u 0 + u 1 = u 0 + u 1 + u 2 - u 2; ring

/-- The edge-weight specialization $\eta_k^{\mathrm{vs}}(\overline{l}) = \overline{l}_k^2 / 2$
recovering Luo's vertex scaling at $\varepsilon = 0$. -/
noncomputable def vertexScalingWeight (l : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  l k ^ 2 / 2

@[simp]
lemma vertexScalingWeight_apply (l : Fin 3 → ℝ) (k : Fin 3) :
    vertexScalingWeight l k = l k ^ 2 / 2 := by rfl

lemma euclidEdgeLenSq_vertexScaling (l u : Fin 3 → ℝ) (k : Fin 3) :
    euclidEdgeLenSq (fun _ ↦ 0) (vertexScalingWeight l) u k =
      (l k * Real.exp ((u (k + 1) + u (k + 2)) / 2)) ^ 2 := by
  rw [euclidEdgeLenSq_def, vertexScalingWeight_apply]
  have hexp : Real.exp (u (k + 1) + u (k + 2)) =
      Real.exp ((u (k + 1) + u (k + 2)) / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

lemma euclidEdgeLen_vertexScaling {l : Fin 3 → ℝ} (hl : ∀ k, 0 ≤ l k) (u : Fin 3 → ℝ)
    (k : Fin 3) :
    euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u k =
      l k * Real.exp ((u (k + 1) + u (k + 2)) / 2) := by
  rw [euclidEdgeLen_def, euclidEdgeLenSq_vertexScaling,
    Real.sqrt_sq (mul_nonneg (hl k) (Real.exp_pos _).le)]

lemma euclidTriStructCond_vertexScaling {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k) :
    EuclidTriStructCond (fun _ ↦ 0) (vertexScalingWeight l) := by
  refine ⟨fun _ ↦ Or.inl rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [zero_mul, zero_add, vertexScalingWeight_apply]
    have := hl k; positivity
  · simp only [zero_mul, zero_add, vertexScalingWeight_apply]
    positivity

/-- A conformal factor `u : Fin 3 → ℝ` is vertex-scaling admissible for initial side lengths
`l : Fin 3 → ℝ` if every `l k > 0` and `u` is Euclidean-admissible for
`(0, vertexScalingWeight l)`. -/
def IsVertexScalingAdmissible (l u : Fin 3 → ℝ) : Prop :=
  (∀ k : Fin 3, 0 < l k) ∧ IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u

@[simp]
lemma isVertexScalingAdmissible_iff {l u : Fin 3 → ℝ} :
    IsVertexScalingAdmissible l u ↔
      (∀ k : Fin 3, 0 < l k) ∧
        IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u := by rfl

lemma IsVertexScalingAdmissible.len_pos {l u : Fin 3 → ℝ}
    (hu : IsVertexScalingAdmissible l u) (k : Fin 3) : 0 < l k := hu.1 k

lemma IsVertexScalingAdmissible.euclidAdmissible {l u : Fin 3 → ℝ}
    (hu : IsVertexScalingAdmissible l u) :
    IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u := hu.2

/-- Explicit triangle-inequality characterization of `IsVertexScalingAdmissible`. -/
theorem isVertexScalingAdmissible_iff_tri {l u : Fin 3 → ℝ} :
    IsVertexScalingAdmissible l u ↔
      (∀ k : Fin 3, 0 < l k) ∧
        ∀ k : Fin 3,
          l k * Real.exp ((u (k + 1) + u (k + 2)) / 2) <
            l (k + 1) * Real.exp ((u (k + 2) + u k) / 2) +
              l (k + 2) * Real.exp ((u k + u (k + 1)) / 2) := by
  constructor
  · rintro ⟨hl, hadm⟩
    refine ⟨hl, fun k ↦ ?_⟩
    have htri := hadm.2 k
    rwa [euclidEdgeLen_vertexScaling (fun m ↦ (hl m).le),
      euclidEdgeLen_vertexScaling (fun m ↦ (hl m).le),
      euclidEdgeLen_vertexScaling (fun m ↦ (hl m).le),
      fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two] at htri
  · rintro ⟨hl, htri⟩
    refine ⟨hl, (euclidTriStructCond_vertexScaling hl).edgeLenSq_pos u, fun k ↦ ?_⟩
    rw [euclidEdgeLen_vertexScaling (fun m ↦ (hl m).le),
      euclidEdgeLen_vertexScaling (fun m ↦ (hl m).le),
      euclidEdgeLen_vertexScaling (fun m ↦ (hl m).le),
      fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one,
      fin3_add_two_add_two]
    exact htri k

lemma isOpen_vertexScalingAdmissible (l : Fin 3 → ℝ) :
    IsOpen {u : Fin 3 → ℝ | IsVertexScalingAdmissible l u} := by
  by_cases hl : ∀ k : Fin 3, 0 < l k
  · have heq : {u : Fin 3 → ℝ | IsVertexScalingAdmissible l u} =
        {u : Fin 3 → ℝ | IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u} := by
      ext u; simp [IsVertexScalingAdmissible, hl]
    rw [heq]; exact isOpen_euclidTriAdmissible _ _
  · have heq : {u : Fin 3 → ℝ | IsVertexScalingAdmissible l u} = ∅ := by
      ext u; simp [IsVertexScalingAdmissible, hl]
    rw [heq]; exact isOpen_empty

lemma isVertexScalingAdmissible_add_const_iff (l u : Fin 3 → ℝ) (c : ℝ) :
    IsVertexScalingAdmissible l (fun i ↦ u i + c) ↔ IsVertexScalingAdmissible l u := by
  simp only [IsVertexScalingAdmissible, isEuclidTriAdmissible_add_const_iff]

lemma isVertexScalingAdmissible_comp_perm_iff (l u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    IsVertexScalingAdmissible (l ∘ σ) (u ∘ σ) ↔ IsVertexScalingAdmissible l u := by
  have hw : vertexScalingWeight (l ∘ σ) = vertexScalingWeight l ∘ σ := rfl
  have heuc : IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l ∘ σ) (u ∘ σ) ↔
      IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u :=
    isEuclidTriAdmissible_comp_perm_iff (fun _ ↦ 0) (vertexScalingWeight l) u σ
  rw [IsVertexScalingAdmissible, IsVertexScalingAdmissible, hw, heuc]
  exact and_congr ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩ Iff.rfl

/-- The open convex cone $\mathcal{C}_{\triangle} \subseteq \mathbb{R}_{>0}^3$ of positive triples
satisfying the three strict Euclidean triangle inequalities. -/
def MetricTriangleCone : Set (Fin 3 → ℝ) :=
  {x : Fin 3 → ℝ | (∀ k : Fin 3, 0 < x k) ∧ ∀ k : Fin 3, x k < x (k + 1) + x (k + 2)}

@[simp]
lemma mem_metricTriangleCone_iff {x : Fin 3 → ℝ} :
    x ∈ MetricTriangleCone ↔
      (∀ k : Fin 3, 0 < x k) ∧ ∀ k : Fin 3, x k < x (k + 1) + x (k + 2) := by rfl

lemma isVertexScalingAdmissible_zero_iff {l : Fin 3 → ℝ} :
    IsVertexScalingAdmissible l 0 ↔ l ∈ MetricTriangleCone := by
  rw [isVertexScalingAdmissible_iff_tri, mem_metricTriangleCone_iff]
  simp

/-- The open Euclidean metric triangle cone `MetricTriangleCone` is convex over `ℝ`. -/
theorem convex_metricTriangleCone : Convex ℝ MetricTriangleCone := by
  intro x hx y hy a b ha hb hab
  have hpos_ab : 0 < a ∨ 0 < b := by
    by_contra h; push Not at h; linarith
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hpos_ab with ha' | hb'
    · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx.1 k)) (mul_nonneg hb (hy.1 k).le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha (hx.1 k).le) (mul_pos hb' (hy.1 k))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases hpos_ab with ha' | hb'
    · have h1 : a * x k < a * (x (k + 1) + x (k + 2)) := mul_lt_mul_of_pos_left (hx.2 k) ha'
      have h2 : b * y k ≤ b * (y (k + 1) + y (k + 2)) :=
        mul_le_mul_of_nonneg_left (hy.2 k).le hb
      linarith
    · have h1 : a * x k ≤ a * (x (k + 1) + x (k + 2)) :=
        mul_le_mul_of_nonneg_left (hx.2 k).le ha
      have h2 : b * y k < b * (y (k + 1) + y (k + 2)) := mul_lt_mul_of_pos_left (hy.2 k) hb'
      linarith

/-- The open Euclidean metric triangle cone `MetricTriangleCone` is nonempty (witnessed by the unit
equilateral triple `fun _ ↦ 1`). -/
theorem nonempty_metricTriangleCone : MetricTriangleCone.Nonempty :=
  ⟨fun _ ↦ 1, fun _ ↦ one_pos, fun _ ↦ by norm_num⟩

/-- Homeomorphism $\Psi_{\overline{l}} : \mathbb{R}^3 \xrightarrow{\sim} \mathbb{R}_{>0}^3$ sending
$u$ to $k \mapsto \overline{l}_k e^{(u_{k+1} + u_{k+2}) / 2}$. -/
noncomputable def vertexScalingHomeomorph {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k) :
    (Fin 3 → ℝ) ≃ₜ {x : Fin 3 → ℝ // ∀ k : Fin 3, 0 < x k} where
  toFun u := ⟨fun k ↦ l k * Real.exp ((u (k + 1) + u (k + 2)) / 2),
    fun k ↦ mul_pos (hl k) (Real.exp_pos _)⟩
  invFun x := fun k ↦
    Real.log (x.val (k + 1) * x.val (k + 2) * l k / (x.val k * l (k + 1) * l (k + 2)))
  left_inv u := by
    ext k
    have hl0 := (hl 0).ne'; have hl1 := (hl 1).ne'; have hl2 := (hl 2).ne'
    have he1 := (Real.exp_pos ((u 1 + u 2) / 2)).ne'
    have he2 := (Real.exp_pos ((u 2 + u 0) / 2)).ne'
    have he3 := (Real.exp_pos ((u 0 + u 1) / 2)).ne'
    rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
    · change Real.log ((l 1 * Real.exp ((u 2 + u 0) / 2)) *
        (l 2 * Real.exp ((u 0 + u 1) / 2)) * l 0 /
        ((l 0 * Real.exp ((u 1 + u 2) / 2)) * l 1 * l 2)) = u 0
      rw [show (l 1 * Real.exp ((u 2 + u 0) / 2)) * (l 2 * Real.exp ((u 0 + u 1) / 2)) * l 0 /
            ((l 0 * Real.exp ((u 1 + u 2) / 2)) * l 1 * l 2) =
            Real.exp ((u 2 + u 0) / 2) * Real.exp ((u 0 + u 1) / 2) /
              Real.exp ((u 1 + u 2) / 2) by field_simp,
          ← Real.exp_add, ← Real.exp_sub,
          show (u 2 + u 0) / 2 + (u 0 + u 1) / 2 - (u 1 + u 2) / 2 = u 0 by ring,
          Real.log_exp]
    · change Real.log ((l 2 * Real.exp ((u 0 + u 1) / 2)) *
        (l 0 * Real.exp ((u 1 + u 2) / 2)) * l 1 /
        ((l 1 * Real.exp ((u 2 + u 0) / 2)) * l 2 * l 0)) = u 1
      rw [show (l 2 * Real.exp ((u 0 + u 1) / 2)) * (l 0 * Real.exp ((u 1 + u 2) / 2)) * l 1 /
            ((l 1 * Real.exp ((u 2 + u 0) / 2)) * l 2 * l 0) =
            Real.exp ((u 0 + u 1) / 2) * Real.exp ((u 1 + u 2) / 2) /
              Real.exp ((u 2 + u 0) / 2) by field_simp,
          ← Real.exp_add, ← Real.exp_sub,
          show (u 0 + u 1) / 2 + (u 1 + u 2) / 2 - (u 2 + u 0) / 2 = u 1 by ring,
          Real.log_exp]
    · change Real.log ((l 0 * Real.exp ((u 1 + u 2) / 2)) *
        (l 1 * Real.exp ((u 2 + u 0) / 2)) * l 2 /
        ((l 2 * Real.exp ((u 0 + u 1) / 2)) * l 0 * l 1)) = u 2
      rw [show (l 0 * Real.exp ((u 1 + u 2) / 2)) * (l 1 * Real.exp ((u 2 + u 0) / 2)) * l 2 /
            ((l 2 * Real.exp ((u 0 + u 1) / 2)) * l 0 * l 1) =
            Real.exp ((u 1 + u 2) / 2) * Real.exp ((u 2 + u 0) / 2) /
              Real.exp ((u 0 + u 1) / 2) by field_simp,
          ← Real.exp_add, ← Real.exp_sub,
          show (u 1 + u 2) / 2 + (u 2 + u 0) / 2 - (u 0 + u 1) / 2 = u 2 by ring,
          Real.log_exp]
  right_inv x := by
    apply Subtype.ext; ext k
    have hx0 := x.property 0; have hx1 := x.property 1; have hx2 := x.property 2
    have hl0 := hl 0; have hl1 := hl 1; have hl2 := hl 2
    rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
    · change l 0 * Real.exp ((Real.log (x.val 2 * x.val 0 * l 1 / (x.val 1 * l 2 * l 0)) +
        Real.log (x.val 0 * x.val 1 * l 2 / (x.val 2 * l 0 * l 1))) / 2) = x.val 0
      have h1 : 0 < x.val 2 * x.val 0 * l 1 / (x.val 1 * l 2 * l 0) := by positivity
      have h2 : 0 < x.val 0 * x.val 1 * l 2 / (x.val 2 * l 0 * l 1) := by positivity
      have hprod : x.val 2 * x.val 0 * l 1 / (x.val 1 * l 2 * l 0) *
          (x.val 0 * x.val 1 * l 2 / (x.val 2 * l 0 * l 1)) = (x.val 0 / l 0) ^ 2 := by
        field_simp
      rw [← Real.log_mul h1.ne' h2.ne', hprod, Real.log_pow,
        show ((2 : ℕ) : ℝ) * Real.log (x.val 0 / l 0) / 2 = Real.log (x.val 0 / l 0) by
          push_cast; ring,
        Real.exp_log (div_pos hx0 hl0), mul_div_cancel₀ _ hl0.ne']
    · change l 1 * Real.exp ((Real.log (x.val 0 * x.val 1 * l 2 / (x.val 2 * l 0 * l 1)) +
        Real.log (x.val 1 * x.val 2 * l 0 / (x.val 0 * l 1 * l 2))) / 2) = x.val 1
      have h1 : 0 < x.val 0 * x.val 1 * l 2 / (x.val 2 * l 0 * l 1) := by positivity
      have h2 : 0 < x.val 1 * x.val 2 * l 0 / (x.val 0 * l 1 * l 2) := by positivity
      have hprod : x.val 0 * x.val 1 * l 2 / (x.val 2 * l 0 * l 1) *
          (x.val 1 * x.val 2 * l 0 / (x.val 0 * l 1 * l 2)) = (x.val 1 / l 1) ^ 2 := by
        field_simp
      rw [← Real.log_mul h1.ne' h2.ne', hprod, Real.log_pow,
        show ((2 : ℕ) : ℝ) * Real.log (x.val 1 / l 1) / 2 = Real.log (x.val 1 / l 1) by
          push_cast; ring,
        Real.exp_log (div_pos hx1 hl1), mul_div_cancel₀ _ hl1.ne']
    · change l 2 * Real.exp ((Real.log (x.val 1 * x.val 2 * l 0 / (x.val 0 * l 1 * l 2)) +
        Real.log (x.val 2 * x.val 0 * l 1 / (x.val 1 * l 2 * l 0))) / 2) = x.val 2
      have h1 : 0 < x.val 1 * x.val 2 * l 0 / (x.val 0 * l 1 * l 2) := by positivity
      have h2 : 0 < x.val 2 * x.val 0 * l 1 / (x.val 1 * l 2 * l 0) := by positivity
      have hprod : x.val 1 * x.val 2 * l 0 / (x.val 0 * l 1 * l 2) *
          (x.val 2 * x.val 0 * l 1 / (x.val 1 * l 2 * l 0)) = (x.val 2 / l 2) ^ 2 := by
        field_simp
      rw [← Real.log_mul h1.ne' h2.ne', hprod, Real.log_pow,
        show ((2 : ℕ) : ℝ) * Real.log (x.val 2 / l 2) / 2 = Real.log (x.val 2 / l 2) by
          push_cast; ring,
        Real.exp_log (div_pos hx2 hl2), mul_div_cancel₀ _ hl2.ne']
  continuous_toFun :=
    (continuous_pi fun k ↦ continuous_const.mul
      (Real.continuous_exp.comp
        ((((continuous_apply (k + 1) : Continuous fun u : Fin 3 → ℝ ↦ u (k + 1)).add
          (continuous_apply (k + 2) : Continuous fun u : Fin 3 → ℝ ↦ u (k + 2)))).div_const
          2))).subtype_mk _
  continuous_invFun := by
    refine continuous_pi fun k ↦ continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hnum_cont : Continuous fun y : {x : Fin 3 → ℝ // ∀ m, 0 < x m} ↦
        y.val (k + 1) * y.val (k + 2) * l k :=
      (((continuous_apply (k + 1)).comp continuous_subtypeVal).mul
        ((continuous_apply (k + 2)).comp continuous_subtypeVal)).mul continuous_const
    have hden_cont : Continuous fun y : {x : Fin 3 → ℝ // ∀ m, 0 < x m} ↦
        y.val k * l (k + 1) * l (k + 2) :=
      (((continuous_apply k).comp continuous_subtypeVal).mul continuous_const).mul
        continuous_const
    have hden_pos : 0 < x.val k * l (k + 1) * l (k + 2) :=
      mul_pos (mul_pos (x.property k) (hl (k + 1))) (hl (k + 2))
    have hquo_pos : 0 < x.val (k + 1) * x.val (k + 2) * l k / (x.val k * l (k + 1) * l (k + 2)) :=
      div_pos (mul_pos (mul_pos (x.property (k + 1)) (x.property (k + 2))) (hl k)) hden_pos
    exact (hnum_cont.continuousAt.div hden_cont.continuousAt hden_pos.ne').log hquo_pos.ne'

@[simp]
lemma vertexScalingHomeomorph_apply_val {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    (vertexScalingHomeomorph hl u).val k =
      l k * Real.exp ((u (k + 1) + u (k + 2)) / 2) := by rfl

/-- Restriction of `vertexScalingHomeomorph` to a homeomorphism between the admissible domain
`{u // IsVertexScalingAdmissible l u}` and `MetricTriangleCone`. -/
noncomputable def admissibleHomeomorphMetricCone {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k) :
    {u : Fin 3 → ℝ // IsVertexScalingAdmissible l u} ≃ₜ MetricTriangleCone where
  toFun u := ⟨(vertexScalingHomeomorph hl u.val).val,
    ⟨(vertexScalingHomeomorph hl u.val).property, fun k ↦ by
      simp only [vertexScalingHomeomorph_apply_val, fin3_add_one_add_one, fin3_add_one_add_two,
        fin3_add_two_add_one, fin3_add_two_add_two]
      exact (isVertexScalingAdmissible_iff_tri.mp u.property).2 k⟩⟩
  invFun x := ⟨(vertexScalingHomeomorph hl).symm ⟨x.val, x.property.1⟩, by
    rw [isVertexScalingAdmissible_iff_tri]
    refine ⟨hl, fun k ↦ ?_⟩
    have h := (vertexScalingHomeomorph hl).apply_symm_apply ⟨x.val, x.property.1⟩
    have hk : ∀ m, (vertexScalingHomeomorph hl
        ((vertexScalingHomeomorph hl).symm ⟨x.val, x.property.1⟩)).val m = x.val m :=
      fun m ↦ congrFun (congrArg Subtype.val h) m
    have hk0 := hk k
    have hk1 := hk (k + 1)
    have hk2 := hk (k + 2)
    simp only [vertexScalingHomeomorph_apply_val] at hk0 hk1 hk2
    rw [fin3_add_one_add_one, fin3_add_one_add_two] at hk1
    rw [fin3_add_two_add_one, fin3_add_two_add_two] at hk2
    rw [hk0, hk1, hk2]
    exact x.property.2 k⟩
  left_inv u := Subtype.ext ((vertexScalingHomeomorph hl).left_inv u.val)
  right_inv x := by
    ext k
    exact congrFun (congrArg Subtype.val
      ((vertexScalingHomeomorph hl).apply_symm_apply ⟨x.val, x.property.1⟩)) k
  continuous_toFun :=
    (((vertexScalingHomeomorph hl).continuous.comp continuous_subtypeVal).subtypeVal).subtype_mk _
  continuous_invFun :=
    ((vertexScalingHomeomorph hl).symm.continuous.comp
      (continuous_subtypeVal.subtype_mk _)).subtype_mk _

/-- For any positive initial side lengths `l`, the admissible vertex-scaling domain
`{u // IsVertexScalingAdmissible l u}` is contractible. -/
theorem contractibleSpace_vertexScalingAdmissible {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k) :
    ContractibleSpace {u : Fin 3 → ℝ // IsVertexScalingAdmissible l u} :=
  have : ContractibleSpace MetricTriangleCone :=
    Convex.contractibleSpace convex_metricTriangleCone nonempty_metricTriangleCone
  (admissibleHomeomorphMetricCone hl).contractibleSpace

/-- For any positive initial side lengths `l`, the admissible vertex-scaling domain
`{u // IsVertexScalingAdmissible l u}` is simply connected. -/
theorem simplyConnectedSpace_vertexScalingAdmissible {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k) :
    SimplyConnectedSpace {u : Fin 3 → ℝ // IsVertexScalingAdmissible l u} :=
  have : ContractibleSpace {u : Fin 3 → ℝ // IsVertexScalingAdmissible l u} :=
    contractibleSpace_vertexScalingAdmissible hl
  inferInstance

/-! ### Luo's Triangle Energy and Bobenko--Pinkall--Springborn Potentials -/

/-- The inner Euclidean angle $\Theta_k(\overline{l}, u)$ opposite edge $l_k(u)$ under vertex
scaling. -/
noncomputable def vertexScalingAngle (l u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  euclidAngle (fun _ ↦ 0) (vertexScalingWeight l) u k

lemma vertexScalingAngle_def (l u : Fin 3 → ℝ) (k : Fin 3) :
    vertexScalingAngle l u k = euclidAngle (fun _ ↦ 0) (vertexScalingWeight l) u k := by rfl

lemma vertexScalingAngle_pos {l u : Fin 3 → ℝ} (hu : IsVertexScalingAdmissible l u) (k : Fin 3) :
    0 < vertexScalingAngle l u k := euclidAngle_pos hu.2 k

lemma vertexScalingAngle_lt_pi {l u : Fin 3 → ℝ} (hu : IsVertexScalingAdmissible l u) (k : Fin 3) :
    vertexScalingAngle l u k < Real.pi := euclidAngle_lt_pi hu.2 k

lemma sum_vertexScalingAngle_eq_pi {l u : Fin 3 → ℝ} (hu : IsVertexScalingAdmissible l u) :
    ∑ k : Fin 3, vertexScalingAngle l u k = Real.pi := euclidAngleSum_eq_pi hu.2

lemma vertexScalingAngle_add_const (l u : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) :
    vertexScalingAngle l (fun i ↦ u i + c) k = vertexScalingAngle l u k :=
  congrFun (euclidAngle_add_const (fun _ ↦ 0) (vertexScalingWeight l) u c) k

lemma vertexScalingAngle_comp_perm (l u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    vertexScalingAngle (l ∘ σ) (u ∘ σ) k = vertexScalingAngle l u (σ k) :=
  euclidAngle_comp_perm (fun _ ↦ 0) (vertexScalingWeight l) u σ k

/-- Luo's explicit single-triangle vertex-scaling energy $F_{\overline{l}}(u)$. -/
noncomputable def luoTriangleEnergy (l u : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3,
    (-vertexScalingAngle l u k * u k +
      2 * lobachevsky (vertexScalingAngle l u k) -
      2 * lobachevsky (vertexScalingAngle l 0 k) +
      2 * (vertexScalingAngle l u k - vertexScalingAngle l 0 k) * Real.log (l k))

lemma luoTriangleEnergy_def (l u : Fin 3 → ℝ) :
    luoTriangleEnergy l u =
      ∑ k : Fin 3,
        (-vertexScalingAngle l u k * u k +
          2 * lobachevsky (vertexScalingAngle l u k) -
          2 * lobachevsky (vertexScalingAngle l 0 k) +
          2 * (vertexScalingAngle l u k - vertexScalingAngle l 0 k) * Real.log (l k)) := by rfl

/-- Luo's single-triangle energy `luoTriangleEnergy l u` vanishes at the unscaled origin `u = 0`. -/
@[simp]
theorem luoTriangleEnergy_zero (l : Fin 3 → ℝ) : luoTriangleEnergy l 0 = 0 := by
  simp [luoTriangleEnergy_def]

/-- Permutation invariance of `luoTriangleEnergy`. -/
theorem luoTriangleEnergy_comp_perm (l u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    luoTriangleEnergy (l ∘ σ) (u ∘ σ) = luoTriangleEnergy l u := by
  have hz : (0 : Fin 3 → ℝ) = (0 : Fin 3 → ℝ) ∘ σ := rfl
  simp only [luoTriangleEnergy_def]
  refine Equiv.sum_comp σ
    (fun k ↦ -vertexScalingAngle l u k * u k + 2 * lobachevsky (vertexScalingAngle l u k) -
      2 * lobachevsky (vertexScalingAngle l 0 k) +
      2 * (vertexScalingAngle l u k - vertexScalingAngle l 0 k) * Real.log (l k)) ▸ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h0 : vertexScalingAngle (l ∘ σ) 0 k = vertexScalingAngle l 0 (σ k) := by
    simpa using vertexScalingAngle_comp_perm l 0 σ k
  simp [vertexScalingAngle_comp_perm, h0]

/-- Uniform shift identity $F_{\overline{l}}(u + t\mathbf{1}) = F_{\overline{l}}(u) - \pi t$ on
`IsVertexScalingAdmissible l u`. -/
theorem luoTriangleEnergy_add_const {l u : Fin 3 → ℝ} (hu : IsVertexScalingAdmissible l u)
    (t : ℝ) :
    luoTriangleEnergy l (fun k ↦ u k + t) = luoTriangleEnergy l u - Real.pi * t := by
  have hdiff : luoTriangleEnergy l (fun k ↦ u k + t) - luoTriangleEnergy l u =
      -(∑ k : Fin 3, vertexScalingAngle l u k) * t := by
    simp only [luoTriangleEnergy_def, vertexScalingAngle_add_const, ← Finset.sum_sub_distrib,
      neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [sum_vertexScalingAngle_eq_pi hu] at hdiff
  linarith

private lemma fin3_perm_other_two :
    ∀ (σ : Equiv.Perm (Fin 3)) (k : Fin 3),
      (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
        (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) := by decide

/-- The logarithmic edge-length cone $\Omega_{\mathrm{log}} = \{x \in \mathbb{R}^3 :
e^{x_k} < e^{x_{k+1}} + e^{x_{k+2}}\}$. -/
def IsLogEdgeAdmissible (x : Fin 3 → ℝ) : Prop :=
  ∀ k : Fin 3, Real.exp (x k) < Real.exp (x (k + 1)) + Real.exp (x (k + 2))

/-- Definitional unfolding of `IsLogEdgeAdmissible`. -/
theorem isLogEdgeAdmissible_def (x : Fin 3 → ℝ) :
    IsLogEdgeAdmissible x =
      ∀ k : Fin 3, Real.exp (x k) < Real.exp (x (k + 1)) + Real.exp (x (k + 2)) := by rfl

@[simp, grind =]
theorem isLogEdgeAdmissible_iff {x : Fin 3 → ℝ} :
    IsLogEdgeAdmissible x ↔
      ∀ k : Fin 3, Real.exp (x k) < Real.exp (x (k + 1)) + Real.exp (x (k + 2)) := by rfl

/-- Logarithmic edge admissibility `IsLogEdgeAdmissible x` holds iff the exponentiated triple
`fun k ↦ Real.exp (x k)` belongs to `MetricTriangleCone`. -/
theorem isLogEdgeAdmissible_iff_exp_mem_metricTriangleCone {x : Fin 3 → ℝ} :
    IsLogEdgeAdmissible x ↔ (fun k ↦ Real.exp (x k)) ∈ MetricTriangleCone := by
  simp [isLogEdgeAdmissible_iff, mem_metricTriangleCone_iff, Real.exp_pos]

/-- Permutation invariance of `IsLogEdgeAdmissible`. -/
theorem isLogEdgeAdmissible_comp_perm_iff (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    IsLogEdgeAdmissible (x ∘ σ) ↔ IsLogEdgeAdmissible x := by
  rw [isLogEdgeAdmissible_iff, isLogEdgeAdmissible_iff]
  constructor
  · intro h k
    have hk := h (σ.symm k)
    dsimp only [Function.comp_apply] at hk
    rcases fin3_perm_other_two σ (σ.symm k) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [Equiv.apply_symm_apply] at hk h1 h2
    · rwa [h1, h2] at hk
    · rw [h1, h2] at hk; linarith
  · intro h k
    have hk := h (σ k)
    dsimp only [Function.comp_apply]
    rcases fin3_perm_other_two σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    · exact hk
    · linarith

/-- Positive `[Nontrivial (Fin 3 → ℝ)]` witness for `IsLogEdgeAdmissible`: the zero vector `0`
corresponds to unit equilateral side lengths `(1, 1, 1)`. -/
theorem isLogEdgeAdmissible_zero : IsLogEdgeAdmissible 0 := by
  intro k
  simp only [Pi.zero_apply, Real.exp_zero]
  norm_num

/-- Negative `[Nontrivial (Fin 3 → ℝ)]` witness for `IsLogEdgeAdmissible`: `![2, 0, 0]` violates the
exponential triangle inequality at index `0` (`e^2 > 2 = e^0 + e^0`). -/
theorem not_isLogEdgeAdmissible_witness : ¬ IsLogEdgeAdmissible ![2, 0, 0] := by
  intro h
  have h0 := h 0
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  rw [h01, h02] at h0
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Real.exp_zero] at h0
  have hexp2 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
  linarith

/-- Interior Euclidean angle opposite side $e^{x_k}$ for logarithmic edge lengths `x`. -/
noncomputable def logEdgeAngle (x : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  Real.arccos ((Real.exp (x (k + 1)) ^ 2 + Real.exp (x (k + 2)) ^ 2 - Real.exp (x k) ^ 2) /
    (2 * Real.exp (x (k + 1)) * Real.exp (x (k + 2))))

/-- Definitional unfolding of `logEdgeAngle`. -/
theorem logEdgeAngle_def (x : Fin 3 → ℝ) (k : Fin 3) :
    logEdgeAngle x k =
      Real.arccos ((Real.exp (x (k + 1)) ^ 2 + Real.exp (x (k + 2)) ^ 2 - Real.exp (x k) ^ 2) /
        (2 * Real.exp (x (k + 1)) * Real.exp (x (k + 2)))) := by rfl

/-- Permutation equivariance of `logEdgeAngle`. -/
theorem logEdgeAngle_comp_perm (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    logEdgeAngle (x ∘ σ) k = logEdgeAngle x (σ k) := by
  rw [logEdgeAngle_def, logEdgeAngle_def]
  dsimp only [Function.comp_apply]
  rcases fin3_perm_other_two σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; congr 1; ring

/-- Bobenko--Pinkall--Springborn single-triangle potential
$f_{\mathrm{BPS}}(x) = \sum_k (\alpha_k(x) x_k + \Lambda(\alpha_k(x)))$. -/
noncomputable def bpsTrianglePotential (x : Fin 3 → ℝ) : ℝ :=
  ∑ k : Fin 3, (logEdgeAngle x k * x k + lobachevsky (logEdgeAngle x k))

/-- Definitional unfolding of `bpsTrianglePotential`. -/
theorem bpsTrianglePotential_def (x : Fin 3 → ℝ) :
    bpsTrianglePotential x =
      ∑ k : Fin 3, (logEdgeAngle x k * x k + lobachevsky (logEdgeAngle x k)) := by rfl

/-- Permutation invariance of `bpsTrianglePotential`. -/
theorem bpsTrianglePotential_comp_perm (x : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    bpsTrianglePotential (x ∘ σ) = bpsTrianglePotential x := by
  simp only [bpsTrianglePotential_def, Function.comp_apply, logEdgeAngle_comp_perm]
  exact Equiv.sum_comp σ fun k ↦ logEdgeAngle x k * x k + lobachevsky (logEdgeAngle x k)

/-- Logarithmic squared scaled edge length
$\widetilde{\lambda}_k(u) = 2 \log \overline{l}_k + u_{k+1} + u_{k+2}$. -/
noncomputable def bpsScaledLogSqLen (l u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  2 * Real.log (l k) + u (k + 1) + u (k + 2)

/-- Definitional unfolding of `bpsScaledLogSqLen`. -/
theorem bpsScaledLogSqLen_def (l u : Fin 3 → ℝ) :
    bpsScaledLogSqLen l u = fun k ↦ 2 * Real.log (l k) + u (k + 1) + u (k + 2) := by rfl

@[simp, grind =]
theorem bpsScaledLogSqLen_apply (l u : Fin 3 → ℝ) (k : Fin 3) :
    bpsScaledLogSqLen l u k = 2 * Real.log (l k) + u (k + 1) + u (k + 2) := by rfl

/-- Permutation equivariance of `bpsScaledLogSqLen`. -/
theorem bpsScaledLogSqLen_comp_perm (l u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    bpsScaledLogSqLen (l ∘ σ) (u ∘ σ) k = bpsScaledLogSqLen l u (σ k) := by
  simp only [bpsScaledLogSqLen_apply, Function.comp_apply]
  rcases fin3_perm_other_two σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring

/-- For positive initial side lengths `l`, logarithmic half-squared scaled edge lengths
`fun k ↦ bpsScaledLogSqLen l u k / 2` satisfy `IsLogEdgeAdmissible` iff
`IsVertexScalingAdmissible l u`. -/
theorem isLogEdgeAdmissible_bpsScaledLogSqLen_div_two_iff {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k)
    {u : Fin 3 → ℝ} :
    IsLogEdgeAdmissible (fun k ↦ bpsScaledLogSqLen l u k / 2) ↔
      IsVertexScalingAdmissible l u := by
  have hexp : ∀ m : Fin 3, Real.exp (bpsScaledLogSqLen l u m / 2) =
      l m * Real.exp ((u (m + 1) + u (m + 2)) / 2) := fun m ↦ by
    rw [bpsScaledLogSqLen_apply,
      show (2 * Real.log (l m) + u (m + 1) + u (m + 2)) / 2 =
        Real.log (l m) + (u (m + 1) + u (m + 2)) / 2 by ring,
      Real.exp_add, Real.exp_log (hl m)]
  rw [isLogEdgeAdmissible_iff, isVertexScalingAdmissible_iff_tri]
  refine ⟨fun h ↦ ⟨hl, fun k ↦ ?_⟩, fun ⟨_, h⟩ k ↦ ?_⟩
  · have hk := h k
    rwa [hexp k, hexp (k + 1), hexp (k + 2),
      fin3_add_one_add_one, fin3_add_one_add_two,
      fin3_add_two_add_one, fin3_add_two_add_two] at hk
  · rw [hexp k, hexp (k + 1), hexp (k + 2),
      fin3_add_one_add_one, fin3_add_one_add_two,
      fin3_add_two_add_one, fin3_add_two_add_two]
    exact h k

/-- Every vertex-scaling admissible `u` maps into `IsLogEdgeAdmissible` under half-squared
logarithmic edge lengths `fun k ↦ bpsScaledLogSqLen l u k / 2`. -/
theorem IsVertexScalingAdmissible.isLogEdgeAdmissible_bpsScaledLogSqLen_div_two {l u : Fin 3 → ℝ}
    (hu : IsVertexScalingAdmissible l u) :
    IsLogEdgeAdmissible (fun k ↦ bpsScaledLogSqLen l u k / 2) :=
  (isLogEdgeAdmissible_bpsScaledLogSqLen_div_two_iff hu.1).mpr hu

/-- Bobenko--Pinkall--Springborn vertex-scaling building block
$h_{\overline{l}}(u) = 2 f_{\mathrm{BPS}}(\widetilde{\lambda}(u) / 2)
- \frac{\pi}{2}\sum_k \widetilde{\lambda}_k(u)$. -/
noncomputable def bpsVertexScalingBlock (l u : Fin 3 → ℝ) : ℝ :=
  2 * bpsTrianglePotential (fun k ↦ bpsScaledLogSqLen l u k / 2) -
    Real.pi / 2 * ∑ k : Fin 3, bpsScaledLogSqLen l u k

/-- Definitional unfolding of `bpsVertexScalingBlock`. -/
theorem bpsVertexScalingBlock_def (l u : Fin 3 → ℝ) :
    bpsVertexScalingBlock l u =
      2 * bpsTrianglePotential (fun k ↦ bpsScaledLogSqLen l u k / 2) -
        Real.pi / 2 * ∑ k : Fin 3, bpsScaledLogSqLen l u k := by rfl

/-- Permutation invariance of `bpsVertexScalingBlock`. -/
theorem bpsVertexScalingBlock_comp_perm (l u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    bpsVertexScalingBlock (l ∘ σ) (u ∘ σ) = bpsVertexScalingBlock l u := by
  rw [bpsVertexScalingBlock_def, bpsVertexScalingBlock_def]
  have hhalf : (fun k ↦ bpsScaledLogSqLen (l ∘ σ) (u ∘ σ) k / 2) =
      (fun k ↦ bpsScaledLogSqLen l u k / 2) ∘ σ :=
    funext fun k ↦ congrArg (· / 2) (bpsScaledLogSqLen_comp_perm l u σ k)
  rw [hhalf, bpsTrianglePotential_comp_perm]
  simp only [bpsScaledLogSqLen_comp_perm]
  rw [Equiv.sum_comp σ (bpsScaledLogSqLen l u)]

lemma logEdgeAngle_bpsScaledLogSqLen_div_two {l u : Fin 3 → ℝ}
    (hu : IsVertexScalingAdmissible l u) (k : Fin 3) :
    logEdgeAngle (fun m ↦ bpsScaledLogSqLen l u m / 2) k = vertexScalingAngle l u k := by
  have hexp : ∀ m : Fin 3, Real.exp (bpsScaledLogSqLen l u m / 2) =
      euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u m := fun m ↦ by
    rw [euclidEdgeLen_vertexScaling (fun j ↦ (hu.1 j).le) u m, bpsScaledLogSqLen_apply,
      show (2 * Real.log (l m) + u (m + 1) + u (m + 2)) / 2 =
        Real.log (l m) + (u (m + 1) + u (m + 2)) / 2 by ring,
      Real.exp_add, Real.exp_log (hu.1 m)]
  rw [vertexScalingAngle_def, euclidAngle_eq_arccos hu.2 k, logEdgeAngle_def,
    hexp k, hexp (k + 1), hexp (k + 2)]

/-- On the admissible domain $\Omega(\overline{l})$, the Bobenko--Pinkall--Springborn building block
$h_{\overline{l}}(u)$ and Luo's energy $F_{\overline{l}}(u)$ differ by the explicit constant
$\sum_k \bigl(2 \Lambda(\overline{\Theta}_k) +
  (2 \overline{\Theta}_k - \pi)\log \overline{l}_k\bigr)$. -/
theorem bpsVertexScalingBlock_sub_luoTriangleEnergy {l u : Fin 3 → ℝ}
    (hu : IsVertexScalingAdmissible l u) :
    bpsVertexScalingBlock l u - luoTriangleEnergy l u =
      ∑ k : Fin 3, (2 * lobachevsky (vertexScalingAngle l 0 k) +
        (2 * vertexScalingAngle l 0 k - Real.pi) * Real.log (l k)) := by
  have hang : ∀ k : Fin 3,
      logEdgeAngle (fun m ↦ bpsScaledLogSqLen l u m / 2) k = vertexScalingAngle l u k :=
    logEdgeAngle_bpsScaledLogSqLen_div_two hu
  have hsum_θ := sum_vertexScalingAngle_eq_pi hu
  unfold bpsVertexScalingBlock bpsTrianglePotential luoTriangleEnergy
  simp only [hang]
  unfold bpsScaledLogSqLen
  simp only [Fin.sum_univ_three] at hsum_θ ⊢
  have h01 : (0 : Fin 3) + 1 = 1 := rfl
  have h02 : (0 : Fin 3) + 2 = 2 := rfl
  have h11 : (1 : Fin 3) + 1 = 2 := rfl
  have h12 : (1 : Fin 3) + 2 = 0 := rfl
  have h21 : (2 : Fin 3) + 1 = 0 := rfl
  have h22 : (2 : Fin 3) + 2 = 1 := rfl
  rw [h01, h02, h11, h12, h21, h22]
  linear_combination (u 0 + u 1 + u 2) * hsum_θ

/-! ### Fréchet Gradient, Smoothness, and $C^1$ Path-Integral Formula -/

private lemma circumradius_log_term_const {l u : Fin 3 → ℝ} (hu : IsVertexScalingAdmissible l u)
    (k : Fin 3) :
    -u k - 2 * Real.log (2 * Real.sin (vertexScalingAngle l u k)) + 2 * Real.log (l k) =
      2 * Real.log (Real.exp (-(u 0 + u 1 + u 2) / 2) *
        (euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u 0 *
          euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u 1 *
          euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u 2) /
        (2 * Real.sqrt (euclidHeronSq (fun _ ↦ 0) (vertexScalingWeight l) u))) := by
  set L := euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u
  set A := Real.sqrt (euclidHeronSq (fun _ ↦ 0) (vertexScalingWeight l) u)
  have hlk_pos : 0 < l k := hu.1 k
  have hsin_pos : 0 < 2 * Real.sin (vertexScalingAngle l u k) :=
    mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi
      (vertexScalingAngle_pos hu k) (vertexScalingAngle_lt_pi hu k))
  have hlhs : -u k - 2 * Real.log (2 * Real.sin (vertexScalingAngle l u k)) + 2 * Real.log (l k) =
      2 * Real.log (l k * Real.exp (-u k / 2) / (2 * Real.sin (vertexScalingAngle l u k))) := by
    rw [Real.log_div (mul_pos hlk_pos (Real.exp_pos _)).ne' hsin_pos.ne',
      Real.log_mul hlk_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  rw [hlhs]; congr 2
  rw [vertexScalingAngle_def, sin_euclidAngle hu.2 k]
  change l k * Real.exp (-u k / 2) / (2 * (A / (L (k + 1) * L (k + 2)))) =
    Real.exp (-(u 0 + u 1 + u 2) / 2) * (L 0 * L 1 * L 2) / (2 * A)
  have hA : A ≠ 0 := (Real.sqrt_pos.mpr hu.2.heronSq_pos).ne'
  have hL0 : L 0 ≠ 0 := (hu.2.edgeLen_pos 0).ne'
  have hL1 : L 1 ≠ 0 := (hu.2.edgeLen_pos 1).ne'
  have hL2 : L 2 ≠ 0 := (hu.2.edgeLen_pos 2).ne'
  have hLk : L k = l k * Real.exp ((u (k + 1) + u (k + 2)) / 2) :=
    euclidEdgeLen_vertexScaling (fun m ↦ (hu.1 m).le) u k
  have hexp_k : l k * Real.exp (-u k / 2) = Real.exp (-(u 0 + u 1 + u 2) / 2) * L k := by
    rw [hLk, show Real.exp (-(u 0 + u 1 + u 2) / 2) *
        (l k * Real.exp ((u (k + 1) + u (k + 2)) / 2)) =
      l k * (Real.exp (-(u 0 + u 1 + u 2) / 2) * Real.exp ((u (k + 1) + u (k + 2)) / 2)) by ring,
      ← Real.exp_add]
    congr 2
    have hs := fin3_sum_other u k
    rw [Fin.sum_univ_three] at hs
    linarith
  rw [hexp_k]
  rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
  · change Real.exp (-(u 0 + u 1 + u 2) / 2) * L 0 / (2 * (A / (L 1 * L 2))) =
      Real.exp (-(u 0 + u 1 + u 2) / 2) * (L 0 * L 1 * L 2) / (2 * A)
    field_simp
  · change Real.exp (-(u 0 + u 1 + u 2) / 2) * L 1 / (2 * (A / (L 2 * L 0))) =
      Real.exp (-(u 0 + u 1 + u 2) / 2) * (L 0 * L 1 * L 2) / (2 * A)
    field_simp
  · change Real.exp (-(u 0 + u 1 + u 2) / 2) * L 2 / (2 * (A / (L 0 * L 1))) =
      Real.exp (-(u 0 + u 1 + u 2) / 2) * (L 0 * L 1 * L 2) / (2 * A)
    field_simp

/-- At every admissible conformal factor `u ∈ Ω(l)`, Luo's single-triangle energy has Fréchet
derivative `h ↦ -∑ k, vertexScalingAngle l u k * h k` (i.e., gradient $-\Theta(\overline{l}, u)$).
-/
theorem hasFDerivAt_luoTriangleEnergy {l u : Fin 3 → ℝ} (hu : IsVertexScalingAdmissible l u) :
    HasFDerivAt (luoTriangleEnergy l)
      (-(∑ k : Fin 3, vertexScalingAngle l u k •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k)) u := by
  have hterm : ∀ k : Fin 3, HasFDerivAt
      (fun v : Fin 3 → ℝ ↦
        -vertexScalingAngle l v k * v k +
          2 * lobachevsky (vertexScalingAngle l v k) -
          2 * lobachevsky (vertexScalingAngle l 0 k) +
          2 * (vertexScalingAngle l v k - vertexScalingAngle l 0 k) * Real.log (l k))
      ((-vertexScalingAngle l u k) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k +
        (-u k - 2 * Real.log (2 * Real.sin (vertexScalingAngle l u k)) + 2 * Real.log (l k)) •
          (-(∑ j : Fin 3, euclidTriJacobian (fun _ ↦ 0) (vertexScalingWeight l) u k j •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j))) u := by
    intro k
    set dθ := -(∑ j : Fin 3, euclidTriJacobian (fun _ ↦ 0) (vertexScalingWeight l) u k j •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)
    have hθ : HasFDerivAt (fun v ↦ vertexScalingAngle l v k) dθ u :=
      hasFDerivAt_euclidAngle hu.2 k
    have hproj : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v k)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k) u :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt
    have hlob : HasFDerivAt (fun v ↦ lobachevsky (vertexScalingAngle l v k))
        ((-Real.log (2 * Real.sin (vertexScalingAngle l u k))) • dθ) u := by
      have hd : HasDerivAt lobachevsky (-Real.log (2 * Real.sin (vertexScalingAngle l u k)))
          (vertexScalingAngle l u k) :=
        hasDerivAt_lobachevsky ⟨vertexScalingAngle_pos hu k, vertexScalingAngle_lt_pi hu k⟩
      refine (hd.comp_hasFDerivAt u hθ).congr_fderiv ?_
      ext v
      simp only [smul_apply, smul_eq_mul]
    have h1 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ -vertexScalingAngle l v k * v k)
        ((-vertexScalingAngle l u k) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) k + u k • -dθ) u :=
      hθ.neg.mul hproj
    have h2 := hlob.const_mul (2 : ℝ)
    have h3 : HasFDerivAt (fun _ : Fin 3 → ℝ ↦ 2 * lobachevsky (vertexScalingAngle l 0 k))
        (0 : (Fin 3 → ℝ) →L[ℝ] ℝ) u :=
      hasFDerivAt_const _ _
    have h4 : HasFDerivAt
        (fun v : Fin 3 → ℝ ↦ 2 * (vertexScalingAngle l v k - vertexScalingAngle l 0 k) *
          Real.log (l k))
        ((2 * Real.log (l k)) • dθ) u :=
      ((hθ.sub_const (vertexScalingAngle l 0 k)).const_mul
        (2 * Real.log (l k))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun v ↦ by ring)
    refine (((h1.add h2).sub h3).add h4).congr_fderiv ?_
    ext h
    simp only [add_apply, sub_apply, neg_apply, smul_apply, zero_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul]
    ring
  have hsum := HasFDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦ hterm k
  refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
    simp [luoTriangleEnergy_def])).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul]
  set C := 2 * Real.log (Real.exp (-(u 0 + u 1 + u 2) / 2) *
    (euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u 0 *
      euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u 1 *
      euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) u 2) /
    (2 * Real.sqrt (euclidHeronSq (fun _ ↦ 0) (vertexScalingWeight l) u)))
  have hc_eq : ∀ k : Fin 3,
      -u k - 2 * Real.log (2 * Real.sin (vertexScalingAngle l u k)) + 2 * Real.log (l k) = C :=
    fun k ↦ circumradius_log_term_const hu k
  simp only [hc_eq]
  set M := euclidTriJacobian (fun _ ↦ 0) (vertexScalingWeight l) u
  have hcol : ∀ j : Fin 3, ∑ k : Fin 3, M k j = 0 := fun j ↦ by
    have hsym := euclidTriJacobian_isSymm (fun _ ↦ 0) (vertexScalingWeight l) u
    have hmv := congrFun (euclidTriJacobian_mulVec_one (fun _ ↦ 0) (vertexScalingWeight l) u) j
    simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply] at hmv
    calc ∑ k : Fin 3, M k j = ∑ k : Fin 3, M j k :=
          Finset.sum_congr rfl fun k _ ↦ by
            have := congrFun (congrFun hsym j) k; simpa [Matrix.transpose_apply] using this
      _ = 0 := hmv
  have hvanish : ∑ k : Fin 3, C * -(∑ j : Fin 3, M k j * h j) = 0 := by
    calc ∑ k : Fin 3, C * -(∑ j : Fin 3, M k j * h j)
        = -C * ∑ k : Fin 3, ∑ j : Fin 3, M k j * h j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ = -C * ∑ j : Fin 3, (∑ k : Fin 3, M k j) * h j := by
          rw [Finset.sum_comm]
          congr 1; exact Finset.sum_congr rfl fun j _ ↦ (Finset.sum_mul _ _ _).symm
      _ = 0 := by simp [hcol]
  rw [Finset.sum_add_distrib, hvanish, add_zero]
  simp [Finset.sum_neg_distrib]

/-- Smoothness ($C^\infty$, i.e., `ContDiffOn ℝ n` for all `n : ℕ∞`) of `luoTriangleEnergy l` on
the admissible domain `{u | IsVertexScalingAdmissible l u}`. -/
theorem contDiffOn_luoTriangleEnergy (l : Fin 3 → ℝ) {n : ℕ∞} :
    ContDiffOn ℝ (n : ℕ∞ω) (luoTriangleEnergy l) {u | IsVertexScalingAdmissible l u} := by
  by_cases hl : ∀ k : Fin 3, 0 < l k
  · have hdom : {u | IsVertexScalingAdmissible l u} =
        {u | IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u} := by
      ext u; simp [IsVertexScalingAdmissible, hl]
    rw [hdom]
    set Ω := {u : Fin 3 → ℝ | IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) u}
    have hopen : IsOpen Ω := isOpen_euclidTriAdmissible _ _
    have hinfty : ContDiffOn ℝ ((⊤ : ℕ∞) : ℕ∞ω) (luoTriangleEnergy l) Ω := by
      rw [contDiffOn_infty_iff_fderiv_of_isOpen hopen]
      refine ⟨fun u hu ↦
        (hasFDerivAt_luoTriangleEnergy ⟨hl, hu⟩).differentiableAt.differentiableWithinAt, ?_⟩
      refine ContDiffOn.congr ?_ (fun u hu ↦ (hasFDerivAt_luoTriangleEnergy ⟨hl, hu⟩).fderiv)
      exact (ContDiffOn.sum fun k _ ↦
        ((contDiffOn_pi.mp
          (contDiffOn_euclidAngle (fun _ ↦ 0) (vertexScalingWeight l)
            (n := ((⊤ : ℕ∞) : ℕ∞ω))) k).smul contDiffOn_const)).neg
    exact hinfty.of_le (WithTop.coe_le_coe.mpr le_top)
  · have hdom : {u | IsVertexScalingAdmissible l u} = ∅ := by
      ext u; simp [IsVertexScalingAdmissible, hl]
    rw [hdom]; exact contDiffOn_empty

/-- Path-integral representation of `luoTriangleEnergy l u` along any $C^1$ path `γ : ℝ → ℝ³`
in `Ω(l)` from `0` to `u`:
$F_{\overline{l}}(u) = -\int_0^1 \sum_k \Theta_k(\overline{l}, \gamma(t)) \gamma_k'(t)\, dt$. -/
theorem luoTriangleEnergy_eq_neg_integral_along_path {l u : Fin 3 → ℝ}
    {γ γ' : ℝ → (Fin 3 → ℝ)}
    (hγ_adm : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsVertexScalingAdmissible l (γ t))
    (hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' t) t)
    (hγ'_cont : ContinuousOn γ' (Set.Icc (0 : ℝ) 1))
    (h0 : γ 0 = 0) (h1 : γ 1 = u) :
    luoTriangleEnergy l u =
      -∫ t in (0 : ℝ)..1, ∑ k : Fin 3, vertexScalingAngle l (γ t) k * γ' t k := by
  have hγ_cont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hγ_deriv t ht).continuousAt.continuousWithinAt
  have hchain : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ luoTriangleEnergy l (γ s))
        (-(∑ k : Fin 3, vertexScalingAngle l (γ t) k * γ' t k)) t := by
    intro t ht
    rw [Set.uIcc_of_le zero_le_one] at ht
    have hf := (hasFDerivAt_luoTriangleEnergy (hγ_adm t ht)).comp_hasDerivAt t (hγ_deriv t ht)
    refine hf.congr_deriv ?_
    simp [ContinuousLinearMap.proj_apply, smul_eq_mul]
  have hterm_cont : ∀ k : Fin 3,
      ContinuousOn (fun t ↦ vertexScalingAngle l (γ t) k * γ' t k) (Set.Icc (0 : ℝ) 1) := by
    intro k
    have hadm_maps : Set.MapsTo γ (Set.Icc (0 : ℝ) 1)
        {v | IsEuclidTriAdmissible (fun _ ↦ 0) (vertexScalingWeight l) v} :=
      fun t ht ↦ (hγ_adm t ht).2
    have hθ_cont : ContinuousOn (fun t ↦ vertexScalingAngle l (γ t) k) (Set.Icc (0 : ℝ) 1) :=
      (contDiffOn_pi.mp
        (contDiffOn_euclidAngle (fun _ ↦ 0) (vertexScalingWeight l) (n := 0)) k).continuousOn.comp
        hγ_cont hadm_maps
    exact hθ_cont.mul ((continuous_apply k).comp_continuousOn hγ'_cont)
  have hint_cont : ContinuousOn
      (fun t ↦ -(∑ k : Fin 3, vertexScalingAngle l (γ t) k * γ' t k)) (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    simp only [Fin.sum_univ_three]
    exact (((hterm_cont 0).add (hterm_cont 1)).add (hterm_cont 2)).neg
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hchain hint_cont.intervalIntegrable
  rw [h0, h1, luoTriangleEnergy_zero, sub_zero, intervalIntegral.integral_neg] at hftc
  linarith

/-! ### Single-Triangle Degeneration Exclusions, Uniform Energy Bounds, and Angle Limits -/

private lemma sq_div_two_pi_sq_le_one_sub_cos {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    θ ^ 2 / (2 * Real.pi ^ 2) ≤ 1 - Real.cos θ := by
  by_cases hle : θ ≤ Real.pi / 3
  · have hsin_ge : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 3), 0 ≤ Real.sin x - x / 2 := by
      have hcont : ContinuousOn (fun x ↦ Real.sin x - x / 2) (Set.Icc 0 (Real.pi / 3)) :=
        (Real.continuous_sin.sub (continuous_id.div_const 2)).continuousOn
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 3)) hcont
        (fun x _ ↦ ((Real.hasDerivAt_sin x).sub
          ((hasDerivAt_id x).div_const 2)).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          have hcos : Real.cos (Real.pi / 3) ≤ Real.cos x :=
            Real.strictAntiOn_cos.antitoneOn ⟨hx.1.le, by linarith [Real.pi_pos, hx.2]⟩
              ⟨by positivity, by linarith [Real.pi_pos]⟩ hx.2.le
          rw [Real.cos_pi_div_three] at hcos
          linarith)
      intro x hx
      have := hmono ⟨le_rfl, by positivity⟩ hx hx.1
      simpa using this
    have hcos_ge : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 3), 0 ≤ 1 - Real.cos x - x ^ 2 / 4 := by
      have hcont : ContinuousOn (fun x ↦ 1 - Real.cos x - x ^ 2 / 4) (Set.Icc 0 (Real.pi / 3)) :=
        ((continuous_const.sub Real.continuous_cos).sub
          ((continuous_id.pow 2).div_const 4)).continuousOn
      have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (Real.pi / 3)) hcont
        (fun x _ ↦ (((hasDerivAt_const x 1).sub (Real.hasDerivAt_cos x)).sub
          (((hasDerivAt_id x).pow 2).div_const 4)).hasDerivWithinAt)
        (fun x hx ↦ by
          rw [interior_Icc] at hx
          have hs := hsin_ge x ⟨hx.1.le, hx.2.le⟩
          simp only [id_eq, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one, mul_one]
          linarith)
      intro x hx
      have := hmono ⟨le_rfl, by positivity⟩ hx hx.1
      simpa using this
    have hquarter : θ ^ 2 / 4 ≤ 1 - Real.cos θ := by
      have := hcos_ge θ ⟨h0, hle⟩; linarith
    have hpi2 : 4 ≤ 2 * Real.pi ^ 2 := by nlinarith [Real.two_le_pi]
    have hdiv : θ ^ 2 / (2 * Real.pi ^ 2) ≤ θ ^ 2 / 4 :=
      div_le_div_of_nonneg_left (sq_nonneg θ) (by positivity) hpi2
    linarith
  · push Not at hle
    have hcos_le : Real.cos θ ≤ Real.cos (Real.pi / 3) :=
      Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [Real.pi_pos]⟩
        ⟨h0, hpi⟩ hle.le
    rw [Real.cos_pi_div_three] at hcos_le
    have hsq : θ ^ 2 ≤ Real.pi ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg h0, abs_of_pos Real.pi_pos]; exact hpi)
    have hdiv : θ ^ 2 / (2 * Real.pi ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    linarith

private lemma mul_exp_neg_half_le_two (x : ℝ) :
    x * Real.exp (-x / 2) ≤ 2 := by
  have hexp : x / 2 ≤ Real.exp (x / 2) := by linarith [Real.add_one_le_exp (x / 2)]
  rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_iff₀ (Real.exp_pos _)]
  linarith

private lemma mul_exp_neg_half_le_sixteen_div {x : ℝ} (hx : 0 < x) :
    x * Real.exp (-x / 2) ≤ 16 / x := by
  have h4 : x / 4 ≤ Real.exp (x / 4) := by linarith [Real.add_one_le_exp (x / 4)]
  have hsq : (x / 4) ^ 2 ≤ Real.exp (x / 2) := by
    calc (x / 4) ^ 2
        ≤ Real.exp (x / 4) ^ 2 := pow_le_pow_left₀ (by positivity) h4 2
      _ = Real.exp (x / 4) * Real.exp (x / 4) := sq _
      _ = Real.exp (x / 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [show -x / 2 = -(x / 2) by ring, Real.exp_neg, ← div_eq_mul_inv,
    div_le_div_iff₀ (Real.exp_pos _) hx]
  nlinarith

/-- Upper bound on the corner angle at a positive coordinate $w_k > 0$ when the other two
coordinates satisfy $w_{k+1}, w_{k+2} \le M$:
$\Theta_k(\overline{l}, w) \le
  \pi \frac{\overline{l}_k}{\sqrt{\overline{l}_{k+1}\overline{l}_{k+2}}}
  e^{M/2} e^{-w_k/2}$. -/
lemma vertexScalingAngle_le_const_mul_exp_neg_half {l w : Fin 3 → ℝ}
    (hw : IsVertexScalingAdmissible l w) {M : ℝ} (k : Fin 3)
    (hw1 : w (k + 1) ≤ M) (hw2 : w (k + 2) ≤ M) :
    vertexScalingAngle l w k ≤
      Real.pi * l k / Real.sqrt (l (k + 1) * l (k + 2)) * Real.exp (M / 2) *
        Real.exp (-w k / 2) := by
  set θ := vertexScalingAngle l w k
  have hθ0 : 0 < θ := vertexScalingAngle_pos hw k
  have hθpi : θ < Real.pi := vertexScalingAngle_lt_pi hw k
  have hlow := sq_div_two_pi_sq_le_one_sub_cos hθ0.le hθpi.le
  set L := euclidEdgeLen (fun _ ↦ 0) (vertexScalingWeight l) w
  have hL_pos : ∀ m, 0 < L m := fun m ↦ hw.2.edgeLen_pos m
  have hL_eq : ∀ m, L m = l m * Real.exp ((w (m + 1) + w (m + 2)) / 2) :=
    fun m ↦ euclidEdgeLen_vertexScaling (fun j ↦ (hw.1 j).le) w m
  have hcos : 1 - Real.cos θ ≤ L k ^ 2 / (2 * L (k + 1) * L (k + 2)) := by
    have hden : 0 < 2 * L (k + 1) * L (k + 2) := by
      have := hL_pos (k + 1); have := hL_pos (k + 2); positivity
    have hL1_ne : L (k + 1) ≠ 0 := (hL_pos (k + 1)).ne'
    have hL2_ne : L (k + 2) ≠ 0 := (hL_pos (k + 2)).ne'
    have htri0 : L k < L (k + 1) + L (k + 2) := hw.2.2 k
    have htri1 : L (k + 1) < L (k + 2) + L k := by
      simpa [fin3_add_one_add_one, fin3_add_one_add_two] using hw.2.2 (k + 1)
    have htri2 : L (k + 2) < L k + L (k + 1) := by
      simpa [fin3_add_two_add_one, fin3_add_two_add_two] using hw.2.2 (k + 2)
    have hcos_eq : Real.cos θ =
        (L (k + 1) ^ 2 + L (k + 2) ^ 2 - L k ^ 2) / (2 * L (k + 1) * L (k + 2)) := by
      rw [show θ = euclidAngle (fun _ ↦ 0) (vertexScalingWeight l) w k from rfl,
        euclidAngle_eq_arccos hw.2 k]
      refine Real.cos_arccos ((le_div_iff₀ hden).mpr ?_) ((div_le_one hden).mpr ?_)
      · nlinarith [mul_self_lt_mul_self (hL_pos k).le htri0]
      · have hdiff : |L (k + 1) - L (k + 2)| < L k := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
        have hsq := mul_self_lt_mul_self (abs_nonneg _) hdiff
        rw [← sq, ← sq, sq_abs] at hsq
        nlinarith
    rw [hcos_eq, show 1 - (L (k + 1) ^ 2 + L (k + 2) ^ 2 - L k ^ 2) / (2 * L (k + 1) * L (k + 2)) =
      (L k ^ 2 - (L (k + 1) - L (k + 2)) ^ 2) / (2 * L (k + 1) * L (k + 2)) by
      field_simp; ring]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (L (k + 1) - L (k + 2))]) hden.le
  have hratio : L k ^ 2 / (2 * L (k + 1) * L (k + 2)) =
      l k ^ 2 / (2 * l (k + 1) * l (k + 2)) * Real.exp ((w (k + 1) + w (k + 2)) / 2 - w k) := by
    rw [hL_eq k, hL_eq (k + 1), hL_eq (k + 2), fin3_add_one_add_one, fin3_add_one_add_two,
      fin3_add_two_add_one, fin3_add_two_add_two]
    have hl1 := (hw.1 (k + 1)).ne'; have hl2 := (hw.1 (k + 2)).ne'
    have he1 := (Real.exp_pos ((w (k + 2) + w k) / 2)).ne'
    have he2 := (Real.exp_pos ((w k + w (k + 1)) / 2)).ne'
    rw [mul_pow, sq (Real.exp _), ← Real.exp_add,
      show (w (k + 1) + w (k + 2)) / 2 + (w (k + 1) + w (k + 2)) / 2 = w (k + 1) + w (k + 2) by
        ring,
      show l k ^ 2 * Real.exp (w (k + 1) + w (k + 2)) /
        (2 * (l (k + 1) * Real.exp ((w (k + 2) + w k) / 2)) *
          (l (k + 2) * Real.exp ((w k + w (k + 1)) / 2))) =
        l k ^ 2 / (2 * l (k + 1) * l (k + 2)) *
          (Real.exp (w (k + 1) + w (k + 2)) /
            (Real.exp ((w (k + 2) + w k) / 2) * Real.exp ((w k + w (k + 1)) / 2))) by field_simp,
      ← Real.exp_add, ← Real.exp_sub]
    congr 2; ring
  have hexp_le : Real.exp ((w (k + 1) + w (k + 2)) / 2 - w k) ≤
      (Real.exp (M / 2) * Real.exp (-w k / 2)) ^ 2 := by
    rw [mul_pow, sq, sq, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hθ_sq : θ ^ 2 ≤
      (Real.pi * l k / Real.sqrt (l (k + 1) * l (k + 2)) *
        Real.exp (M / 2) * Real.exp (-w k / 2)) ^ 2 := by
    have hl12_pos : 0 < l (k + 1) * l (k + 2) := mul_pos (hw.1 (k + 1)) (hw.1 (k + 2))
    have hsqrt_sq : Real.sqrt (l (k + 1) * l (k + 2)) ^ 2 = l (k + 1) * l (k + 2) :=
      Real.sq_sqrt hl12_pos.le
    have hbound : θ ^ 2 / (2 * Real.pi ^ 2) ≤
        l k ^ 2 / (2 * l (k + 1) * l (k + 2)) *
          (Real.exp (M / 2) * Real.exp (-w k / 2)) ^ 2 := by
      calc θ ^ 2 / (2 * Real.pi ^ 2)
          ≤ 1 - Real.cos θ := hlow
        _ ≤ L k ^ 2 / (2 * L (k + 1) * L (k + 2)) := hcos
        _ = l k ^ 2 / (2 * l (k + 1) * l (k + 2)) *
              Real.exp ((w (k + 1) + w (k + 2)) / 2 - w k) := hratio
        _ ≤ l k ^ 2 / (2 * l (k + 1) * l (k + 2)) *
              (Real.exp (M / 2) * Real.exp (-w k / 2)) ^ 2 :=
            mul_le_mul_of_nonneg_left hexp_le
              (by have := hw.1 (k + 1); have := hw.1 (k + 2); positivity)
    have hrhs_eq : 2 * Real.pi ^ 2 * (l k ^ 2 / (2 * l (k + 1) * l (k + 2)) *
        (Real.exp (M / 2) * Real.exp (-w k / 2)) ^ 2) =
        (Real.pi * l k / Real.sqrt (l (k + 1) * l (k + 2)) *
          Real.exp (M / 2) * Real.exp (-w k / 2)) ^ 2 := by
      have hsq_ne : Real.sqrt (l (k + 1) * l (k + 2)) ≠ 0 := (Real.sqrt_pos.mpr hl12_pos).ne'
      have hl1_ne := (hw.1 (k + 1)).ne'; have hl2_ne := (hw.1 (k + 2)).ne'
      field_simp; rw [hsqrt_sq]; ring
    rw [← hrhs_eq]
    exact (div_le_iff₀' (by positivity)).mp hbound
  have hrhs_pos : 0 ≤ Real.pi * l k / Real.sqrt (l (k + 1) * l (k + 2)) *
      Real.exp (M / 2) * Real.exp (-w k / 2) := by
    have := hw.1 k; positivity
  nlinarith [sq_nonneg θ]

/-- **Single-triangle degeneration exclusion**: along a sequence $w^{(n)} \in \Omega(\overline{l})$
on a metric triangle, it is impossible that one coordinate is bounded above while the other two
diverge to $+\infty$. -/
theorem not_isVertexScalingAdmissible_of_one_bdd_two_atTop {l : Fin 3 → ℝ}
    {w : ℕ → Fin 3 → ℝ} (hw : ∀ n, IsVertexScalingAdmissible l (w n)) (k : Fin 3)
    {M : ℝ} (hbdd : ∀ n, w n k ≤ M)
    (h1 : Tendsto (fun n ↦ w n (k + 1)) atTop atTop)
    (h2 : Tendsto (fun n ↦ w n (k + 2)) atTop atTop) : False := by
  have hl0 : 0 < l k := (hw 0).1 k
  have ht1 : Tendsto (fun n ↦ l (k + 1) * Real.exp (M / 2) * Real.exp (-w n (k + 1) / 2))
      atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp h1).atBot_div_const two_pos))
  have ht2 : Tendsto (fun n ↦ l (k + 2) * Real.exp (M / 2) * Real.exp (-w n (k + 2) / 2))
      atTop (𝓝 0) := by
    simpa [mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp h2).atBot_div_const two_pos))
  have hsum := ht1.add ht2
  rw [add_zero] at hsum
  have hev := (tendsto_order.mp hsum).2 (l k) hl0
  obtain ⟨n, hn⟩ := hev.exists
  have htri := (isVertexScalingAdmissible_iff_tri.mp (hw n)).2 k
  have hexp_pos : 0 < Real.exp ((w n (k + 1) + w n (k + 2)) / 2) := Real.exp_pos _
  have hdiv : l k < l (k + 1) * Real.exp ((w n k - w n (k + 1)) / 2) +
      l (k + 2) * Real.exp ((w n k - w n (k + 2)) / 2) := by
    have hm : l k * Real.exp ((w n (k + 1) + w n (k + 2)) / 2) <
        (l (k + 1) * Real.exp ((w n k - w n (k + 1)) / 2) +
          l (k + 2) * Real.exp ((w n k - w n (k + 2)) / 2)) *
          Real.exp ((w n (k + 1) + w n (k + 2)) / 2) := by
      rw [add_mul, mul_assoc, mul_assoc, ← Real.exp_add, ← Real.exp_add,
        show (w n k - w n (k + 1)) / 2 + (w n (k + 1) + w n (k + 2)) / 2 =
          (w n (k + 2) + w n k) / 2 by ring,
        show (w n k - w n (k + 2)) / 2 + (w n (k + 1) + w n (k + 2)) / 2 =
          (w n k + w n (k + 1)) / 2 by ring]
      exact htri
    exact lt_of_mul_lt_mul_right hm hexp_pos.le
  have hle1 : l (k + 1) * Real.exp ((w n k - w n (k + 1)) / 2) ≤
      l (k + 1) * Real.exp (M / 2) * Real.exp (-w n (k + 1) / 2) := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hbdd n]))
      ((hw n).1 (k + 1)).le
  have hle2 : l (k + 2) * Real.exp ((w n k - w n (k + 2)) / 2) ≤
      l (k + 2) * Real.exp (M / 2) * Real.exp (-w n (k + 2) / 2) := by
    rw [mul_assoc, ← Real.exp_add]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hbdd n]))
      ((hw n).1 (k + 2)).le
  linarith

/-- **Uniform single-triangle energy bound**: for every positive `l` and bound `M ≥ 0`, there is an
explicit constant `B ≥ 0` such that `|luoTriangleEnergy l w| ≤ B` whenever `w ∈ Ω(l)` has two
coordinates bounded in `[-M, M]` and the third coordinate bounded below by `-M`. -/
theorem abs_luoTriangleEnergy_le_of_two_bounded {l : Fin 3 → ℝ} (hl : ∀ k, 0 < l k)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (w : Fin 3 → ℝ) (k : Fin 3),
      IsVertexScalingAdmissible l w →
        |w (k + 1)| ≤ M → |w (k + 2)| ≤ M → -M ≤ w k →
          |luoTriangleEnergy l w| ≤ B := by
  obtain ⟨Lmax, hLmax⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := Real.pi)).exists_bound_of_continuousOn
      continuous_lobachevsky.continuousOn
  set Ck := fun k : Fin 3 ↦
    Real.pi * l k / Real.sqrt (l (k + 1) * l (k + 2)) * Real.exp (M / 2)
  set Cmax := ∑ k : Fin 3, Ck k
  set LogMax := ∑ k : Fin 3, |Real.log (l k)|
  refine ⟨3 * Real.pi * M + 2 * Cmax + 12 * max Lmax 0 + 2 * Real.pi * LogMax, ?_, ?_⟩
  · have hC : 0 ≤ Cmax := Finset.sum_nonneg fun k _ ↦ by dsimp [Ck]; have := hl k; positivity
    have hLog : 0 ≤ LogMax := Finset.sum_nonneg fun k _ ↦ abs_nonneg _
    positivity
  · intro w k hw hw1 hw2 hwk_low
    have hL_bound : ∀ θ ∈ Set.Icc (0 : ℝ) Real.pi, |lobachevsky θ| ≤ max Lmax 0 := fun θ hθ ↦
      (Real.norm_eq_abs _ ▸ hLmax θ hθ).trans (le_max_left _ _)
    have hθ_Icc : ∀ m : Fin 3, vertexScalingAngle l w m ∈ Set.Icc (0 : ℝ) Real.pi :=
      fun m ↦ ⟨(vertexScalingAngle_pos hw m).le, (vertexScalingAngle_lt_pi hw m).le⟩
    have hθ0_Icc : ∀ m : Fin 3, vertexScalingAngle l 0 m ∈ Set.Icc (0 : ℝ) Real.pi :=
      fun m ↦ ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
    have hprod_k : |vertexScalingAngle l w k * w k| ≤ Real.pi * M + 2 * Ck k := by
      have hCk_nonneg : 0 ≤ Ck k := by dsimp [Ck]; have := hl k; positivity
      by_cases hwk0 : w k ≤ 0
      · have habs_wk : |w k| ≤ M := abs_le.mpr ⟨hwk_low, hwk0.trans hM⟩
        calc |vertexScalingAngle l w k * w k|
            = vertexScalingAngle l w k * |w k| := by
              rw [abs_mul, abs_of_pos (vertexScalingAngle_pos hw k)]
          _ ≤ Real.pi * M :=
              mul_le_mul (vertexScalingAngle_lt_pi hw k).le habs_wk (abs_nonneg _) Real.pi_pos.le
          _ ≤ Real.pi * M + 2 * Ck k := by linarith
      · push Not at hwk0
        have h1_le : w (k + 1) ≤ M := (abs_le.mp hw1).2
        have h2_le : w (k + 2) ≤ M := (abs_le.mp hw2).2
        have hθ_le := vertexScalingAngle_le_const_mul_exp_neg_half hw k h1_le h2_le
        calc |vertexScalingAngle l w k * w k|
            = vertexScalingAngle l w k * w k :=
              abs_of_pos (mul_pos (vertexScalingAngle_pos hw k) hwk0)
          _ ≤ Ck k * Real.exp (-w k / 2) * w k :=
              mul_le_mul_of_nonneg_right hθ_le hwk0.le
          _ = Ck k * (w k * Real.exp (-w k / 2)) := by ring
          _ ≤ Ck k * 2 :=
              mul_le_mul_of_nonneg_left (mul_exp_neg_half_le_two (w k)) hCk_nonneg
          _ ≤ Real.pi * M + 2 * Ck k := by nlinarith [Real.pi_pos]
    have hCk_le : Ck k ≤ Cmax :=
      Finset.single_le_sum (fun m _ ↦ by dsimp [Ck]; have := hl m; positivity) (Finset.mem_univ k)
    have hprod_1 : |vertexScalingAngle l w (k + 1) * w (k + 1)| ≤ Real.pi * M := by
      rw [abs_mul, abs_of_pos (vertexScalingAngle_pos hw _)]
      exact mul_le_mul (vertexScalingAngle_lt_pi hw _).le hw1 (abs_nonneg _) Real.pi_pos.le
    have hprod_2 : |vertexScalingAngle l w (k + 2) * w (k + 2)| ≤ Real.pi * M := by
      rw [abs_mul, abs_of_pos (vertexScalingAngle_pos hw _)]
      exact mul_le_mul (vertexScalingAngle_lt_pi hw _).le hw2 (abs_nonneg _) Real.pi_pos.le
    have hsum_prod : ∑ m : Fin 3, |vertexScalingAngle l w m * w m| ≤
        3 * Real.pi * M + 2 * Cmax := by
      have hreindex : ∑ m : Fin 3, |vertexScalingAngle l w m * w m| =
          |vertexScalingAngle l w k * w k| +
            |vertexScalingAngle l w (k + 1) * w (k + 1)| +
            |vertexScalingAngle l w (k + 2) * w (k + 2)| := by
        rw [Fin.sum_univ_three]
        rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl
        · change _ = |vertexScalingAngle l w 0 * w 0| +
            |vertexScalingAngle l w 1 * w 1| + |vertexScalingAngle l w 2 * w 2|; ring
        · change _ = |vertexScalingAngle l w 1 * w 1| +
            |vertexScalingAngle l w 2 * w 2| + |vertexScalingAngle l w 0 * w 0|; ring
        · change _ = |vertexScalingAngle l w 2 * w 2| +
            |vertexScalingAngle l w 0 * w 0| + |vertexScalingAngle l w 1 * w 1|; ring
      linarith
    have hterm_le : ∀ m : Fin 3,
        |-vertexScalingAngle l w m * w m +
          2 * lobachevsky (vertexScalingAngle l w m) -
          2 * lobachevsky (vertexScalingAngle l 0 m) +
          2 * (vertexScalingAngle l w m - vertexScalingAngle l 0 m) * Real.log (l m)| ≤
        |vertexScalingAngle l w m * w m| + 4 * max Lmax 0 + 2 * Real.pi * |Real.log (l m)| := by
      intro m
      have hL1 := hL_bound _ (hθ_Icc m)
      have hL2 := hL_bound _ (hθ0_Icc m)
      have hdiff_θ : |vertexScalingAngle l w m - vertexScalingAngle l 0 m| ≤ Real.pi := by
        have h1 := hθ_Icc m; have h2 := hθ0_Icc m
        rw [abs_le]
        exact ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩
      have hlog_m : |2 * (vertexScalingAngle l w m - vertexScalingAngle l 0 m) * Real.log (l m)| ≤
          2 * Real.pi * |Real.log (l m)| := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hdiff_θ (abs_nonneg _)) two_pos.le
      have habs1 : |-vertexScalingAngle l w m * w m| = |vertexScalingAngle l w m * w m| := by
        rw [neg_mul, abs_neg]
      have habs2 : |2 * lobachevsky (vertexScalingAngle l w m)| =
          2 * |lobachevsky (vertexScalingAngle l w m)| := by
        rw [abs_mul, abs_of_pos two_pos]
      have habs3 : |2 * lobachevsky (vertexScalingAngle l 0 m)| =
          2 * |lobachevsky (vertexScalingAngle l 0 m)| := by
        rw [abs_mul, abs_of_pos two_pos]
      calc |-vertexScalingAngle l w m * w m +
            2 * lobachevsky (vertexScalingAngle l w m) -
            2 * lobachevsky (vertexScalingAngle l 0 m) +
            2 * (vertexScalingAngle l w m - vertexScalingAngle l 0 m) * Real.log (l m)|
          ≤ |-vertexScalingAngle l w m * w m +
              2 * lobachevsky (vertexScalingAngle l w m) -
              2 * lobachevsky (vertexScalingAngle l 0 m)| +
            |2 * (vertexScalingAngle l w m - vertexScalingAngle l 0 m) * Real.log (l m)| :=
            abs_add_le _ _
        _ ≤ (|-vertexScalingAngle l w m * w m + 2 * lobachevsky (vertexScalingAngle l w m)| +
              |2 * lobachevsky (vertexScalingAngle l 0 m)|) +
            2 * Real.pi * |Real.log (l m)| := by
            linarith [abs_sub (-vertexScalingAngle l w m * w m +
              2 * lobachevsky (vertexScalingAngle l w m))
              (2 * lobachevsky (vertexScalingAngle l 0 m))]
        _ ≤ ((|-vertexScalingAngle l w m * w m| + |2 * lobachevsky (vertexScalingAngle l w m)|) +
              |2 * lobachevsky (vertexScalingAngle l 0 m)|) +
            2 * Real.pi * |Real.log (l m)| := by
            linarith [abs_add_le (-vertexScalingAngle l w m * w m)
              (2 * lobachevsky (vertexScalingAngle l w m))]
        _ ≤ |vertexScalingAngle l w m * w m| + 4 * max Lmax 0 +
            2 * Real.pi * |Real.log (l m)| := by
            linarith
    calc |luoTriangleEnergy l w|
        ≤ ∑ m : Fin 3,
            |-vertexScalingAngle l w m * w m +
              2 * lobachevsky (vertexScalingAngle l w m) -
              2 * lobachevsky (vertexScalingAngle l 0 m) +
              2 * (vertexScalingAngle l w m - vertexScalingAngle l 0 m) * Real.log (l m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m : Fin 3, (|vertexScalingAngle l w m * w m| + 4 * max Lmax 0 +
            2 * Real.pi * |Real.log (l m)|) :=
          Finset.sum_le_sum fun m _ ↦ hterm_le m
      _ = (∑ m : Fin 3, |vertexScalingAngle l w m * w m|) + 12 * max Lmax 0 +
            2 * Real.pi * LogMax := by
          simp [Finset.sum_add_distrib, Finset.mul_sum, LogMax]; ring
      _ ≤ 3 * Real.pi * M + 2 * Cmax + 12 * max Lmax 0 + 2 * Real.pi * LogMax := by linarith

/-- When two corner factors of $w^{(n)} \in \Omega(\overline{l})$ are bounded above and the third
diverges to $+\infty$, both $\Theta_k(\overline{l}, w^{(n)}) \to 0$ and
$\Theta_k(\overline{l}, w^{(n)})\, w_k^{(n)} \to 0$. -/
theorem tendsto_vertexScalingAngle_zero_and_mul_zero_of_atTop {l : Fin 3 → ℝ}
    {w : ℕ → Fin 3 → ℝ} (hw : ∀ n, IsVertexScalingAdmissible l (w n)) (k : Fin 3)
    {M : ℝ} (hw1 : ∀ n, w n (k + 1) ≤ M) (hw2 : ∀ n, w n (k + 2) ≤ M)
    (hwk : Tendsto (fun n ↦ w n k) atTop atTop) :
    Tendsto (fun n ↦ vertexScalingAngle l (w n) k) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ vertexScalingAngle l (w n) k * w n k) atTop (𝓝 0) := by
  set C := Real.pi * l k / Real.sqrt (l (k + 1) * l (k + 2)) * Real.exp (M / 2)
  have hC_nonneg : 0 ≤ C := by dsimp [C]; have := (hw 0).1 k; positivity
  have hθ_lim : Tendsto (fun n ↦ vertexScalingAngle l (w n) k) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ (vertexScalingAngle_pos (hw n) k).le)
      (fun n ↦ vertexScalingAngle_le_const_mul_exp_neg_half (hw n) k (hw1 n) (hw2 n)) ?_
    simpa [mul_zero] using tendsto_const_nhds.mul
      (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hwk).atBot_div_const two_pos))
  refine ⟨hθ_lim, ?_⟩
  have hpos_ev : ∀ᶠ n in atTop, 0 < w n k := hwk.eventually_gt_atTop 0
  have hinv : Tendsto (fun n ↦ C * (16 / w n k)) atTop (𝓝 0) := by
    simpa [mul_zero, div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hwk))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv ?_ ?_
  · filter_upwards [hpos_ev] with n hn
    exact mul_nonneg (vertexScalingAngle_pos (hw n) k).le hn.le
  · filter_upwards [hpos_ev] with n hn
    calc vertexScalingAngle l (w n) k * w n k
        ≤ C * Real.exp (-w n k / 2) * w n k :=
          mul_le_mul_of_nonneg_right
            (vertexScalingAngle_le_const_mul_exp_neg_half (hw n) k (hw1 n) (hw2 n)) hn.le
      _ = C * (w n k * Real.exp (-w n k / 2)) := by ring
      _ ≤ C * (16 / w n k) :=
          mul_le_mul_of_nonneg_left (mul_exp_neg_half_le_sixteen_div hn) hC_nonneg

/-- When two corner factors of $w^{(n)} \in \Omega(\overline{l})$ converge in $\mathbb{R}$, the
third diverges to $+\infty$, and all three corner angles converge, Luo's single-triangle energy
$F_{\overline{l}}(w^{(n)})$ converges in $\mathbb{R}$. -/
theorem tendsto_luoTriangleEnergy_of_two_tendsto_and_atTop {l : Fin 3 → ℝ}
    {w : ℕ → Fin 3 → ℝ} (hw : ∀ n, IsVertexScalingAdmissible l (w n)) (k : Fin 3)
    {c1 c2 : ℝ} {α : Fin 3 → ℝ}
    (hw1 : Tendsto (fun n ↦ w n (k + 1)) atTop (𝓝 c1))
    (hw2 : Tendsto (fun n ↦ w n (k + 2)) atTop (𝓝 c2))
    (hwk : Tendsto (fun n ↦ w n k) atTop atTop)
    (hα : ∀ m : Fin 3, Tendsto (fun n ↦ vertexScalingAngle l (w n) m) atTop (𝓝 (α m))) :
    α k = 0 ∧ ∃ L : ℝ, Tendsto (fun n ↦ luoTriangleEnergy l (w n)) atTop (𝓝 L) := by
  obtain ⟨B1, hB1⟩ := hw1.bddAbove_range
  obtain ⟨B2, hB2⟩ := hw2.bddAbove_range
  set M := max B1 B2
  have hle1 : ∀ n, w n (k + 1) ≤ M :=
    fun n ↦ (hB1 ⟨n, rfl⟩).trans (le_max_left _ _)
  have hle2 : ∀ n, w n (k + 2) ≤ M :=
    fun n ↦ (hB2 ⟨n, rfl⟩).trans (le_max_right _ _)
  obtain ⟨hθ0, hmul0⟩ :=
    tendsto_vertexScalingAngle_zero_and_mul_zero_of_atTop hw k hle1 hle2 hwk
  have hαk : α k = 0 := tendsto_nhds_unique (hα k) hθ0
  refine ⟨hαk, ?_⟩
  have hterm_conv : ∀ m : Fin 3, ∃ Lm : ℝ,
      Tendsto (fun n ↦
        -vertexScalingAngle l (w n) m * w n m +
          2 * lobachevsky (vertexScalingAngle l (w n) m) -
          2 * lobachevsky (vertexScalingAngle l 0 m) +
          2 * (vertexScalingAngle l (w n) m - vertexScalingAngle l 0 m) * Real.log (l m))
        atTop (𝓝 Lm) := by
    intro m
    have hprod_m : ∃ P : ℝ,
        Tendsto (fun n ↦ -vertexScalingAngle l (w n) m * w n m) atTop (𝓝 P) := by
      by_cases hmk : m = k
      · subst hmk
        exact ⟨0, by simpa [neg_mul] using hmul0.neg⟩
      · have hm_or : m = k + 1 ∨ m = k + 2 := by
          rcases fin3_eq_zero_or_one_or_two k with rfl | rfl | rfl <;>
            rcases fin3_eq_zero_or_one_or_two m with rfl | rfl | rfl <;> simp_all
        rcases hm_or with rfl | rfl
        · exact ⟨-α (k + 1) * c1, ((hα (k + 1)).neg).mul hw1⟩
        · exact ⟨-α (k + 2) * c2, ((hα (k + 2)).neg).mul hw2⟩
    obtain ⟨P, hP⟩ := hprod_m
    refine ⟨_, (((hP.add ((continuous_lobachevsky.tendsto _).comp (hα m) |>.const_mul 2)).sub
      tendsto_const_nhds).add
      ((((hα m).sub tendsto_const_nhds).const_mul 2).mul_const (Real.log (l m))))⟩
  choose Lf hLf using hterm_conv
  exact ⟨Lf 0 + Lf 1 + Lf 2, by
    simpa [luoTriangleEnergy_def, Fin.sum_univ_three] using ((hLf 0).add (hLf 1)).add (hLf 2)⟩

end DiscreteConformal
