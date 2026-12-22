/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Domain-Restricted Smoothness, General Metric Projections, and Block Projected Ascent

Reusable first-order projected ascent infrastructure on real inner product spaces, complex unit
tori, and three-block $L^2$ product spaces:

1. **Domain-restricted `L`-smoothness (`Optimization.IsSmoothOn`)**:
   coordinate-free Fréchet differentiability and `L`-Lipschitz gradient field on a subset
   `C : Set E`, monotonicity in `L`, negation, subset restriction, continuity on `C`, and the
   convex-domain Taylor sandwich and quadratic ascent/descent bounds via `MeanValue`.
2. **General nearest-point projections (`Optimization.IsMetricProjOf`)**:
   convexity-free variational characterization of nearest points on arbitrary sets `S : Set E`,
   giving the general proximal ascent inequality `(1 / (2 * μ)) * ‖x' - x‖ ^ 2 ≤ ⟪g, x' - x⟫_ℝ`
   without convexity, filter/cluster-point fixed-point stability on closed sets, convex first-order
   variational criticality, and equivalence with `Optimization.metricProj` on closed convex sets.
3. **Complex unit-torus and layered-torus projections (`Optimization.complexTorusSet`,
   `Optimization.complexTorusProj`, `Optimization.layeredTorusSet`,
   `Optimization.layeredTorusProj`)**:
   compactness, coordinatewise normalization projection onto the unit torus in `EuclideanSpace ℂ ι`
   and layered tori `PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)`, nearest-point optimality, and
   Riemannian torus criticality `(star (g i) * z i).im = 0`.
4. **Three-block projected gradient ascent (`Optimization.BlockState`,
   `Optimization.IsThreeBlockProjAscent`, `Optimization.threeBlockProjAscent_convergence`,
   `Optimization.exists_armijo_backtrack_threeBlock`)**:
   `WithLp 2 (E₁ × WithLp 2 (E₂ × E₃))` block calculus, one-step sufficient ascent, monotone
   objective convergence, square-summable vanishing increments, cluster-point proximal criticality
   under uniform step bounds `0 < μMin ≤ μ_q n ≤ μMax` with `L * μMax < 1`, finite termination of
   Armijo–Goldstein backtracking, and positive/negative sharpness witnesses.

## Main declarations

- **Domain-restricted `L`-smoothness**: `Optimization.IsSmoothOn`,
  `Optimization.isSmoothOn_def`, `Optimization.isSmoothOn_iff`,
  `Optimization.IsSmoothOn.nonneg`, `Optimization.IsSmoothOn.mono`,
  `Optimization.IsSmoothOn.neg`, `Optimization.IsSmoothOn.subset`,
  `Optimization.IsSmoothOn.abs_sub_sub_inner_le`,
  `Optimization.IsSmoothOn.apply_ge_add_inner_sub_div_norm_sq`.
- **General nearest-point projection**: `Optimization.IsMetricProjOf`,
  `Optimization.isMetricProjOf_def`, `Optimization.isMetricProjOf_iff`,
  `Optimization.IsMetricProjOf.inner_sub_ge_div_norm_sq`,
  `Optimization.IsMetricProjOf.of_tendsto`,
  `Optimization.IsMetricProjOf.inner_sub_le_zero_of_convex`,
  `Optimization.isMetricProjOf_metricProj`.
- **Complex unit-torus and layered-torus projections**: `Optimization.complexTorusSet`,
  `Optimization.complexTorusProj`, `Optimization.isCompact_complexTorusSet`,
  `Optimization.complexTorusProj_mem`, `Optimization.isMetricProjOf_complexTorusProj`,
  `Optimization.im_star_mul_eq_zero_of_isMetricProjOf_complexTorusSet`,
  `Optimization.layeredTorusSet`, `Optimization.layeredTorusProj`,
  `Optimization.isCompact_layeredTorusSet`, `Optimization.isMetricProjOf_layeredTorusProj`,
  `Optimization.im_star_mul_eq_zero_of_isMetricProjOf_layeredTorusSet`.
- **Three-block projected ascent & Armijo backtracking**: `Optimization.BlockState`,
  `Optimization.mkBlock`, `Optimization.block₁`, `Optimization.block₂`, `Optimization.block₃`,
  `Optimization.blockProdSet`, `Optimization.IsThreeBlockProjAscent`,
  `Optimization.threeBlockProjAscent_step_le`, `Optimization.threeBlockProjAscent_convergence`,
  `Optimization.exists_armijo_backtrack_threeBlock`.
- **Non-vacuity and sharpness witnesses**: `Optimization.threeBlockProjAscent_box_witness`,
  `Optimization.complexTorusProj_criticality_witness`,
  `Optimization.not_critical_of_vanishing_stepsize_witness`.

## References

* Anastasios Papazafeiropoulos, Jiancheng An, Pandelis Kourtessis, Tharmalingam Ratnarajah,
  Symeon Chatzinotas, *Achievable Rate Optimization for Stacked Intelligent Metasurface-Assisted
  Holographic MIMO Communications*, arXiv:2402.16415 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace

namespace Optimization

/-! ### Domain-restricted `L`-smoothness and convex-domain Taylor bounds -/

section SmoothnessOn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Domain-restricted `L`-smoothness on `C : Set E`: `0 ≤ L`, `f` has Fréchet derivative
`innerSL ℝ (g x)` at every `x ∈ C`, and `‖g x - g y‖ ≤ L * ‖x - y‖` for all `x, y ∈ C`. -/
def IsSmoothOn (C : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) : Prop :=
  0 ≤ L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
    ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖

/-- Definitional unfolding of `Optimization.IsSmoothOn`. -/
theorem isSmoothOn_def (C : Set E) (L : ℝ) (f : E → ℝ) (g : E → E) :
    IsSmoothOn C L f g =
      (0 ≤ L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖) := rfl

/-- Characterization of `Optimization.IsSmoothOn`. -/
@[simp, grind =]
theorem isSmoothOn_iff {C : Set E} {L : ℝ} {f : E → ℝ} {g : E → E} :
    IsSmoothOn C L f g ↔
      0 ≤ L ∧ (∀ x ∈ C, HasFDerivAt f (innerSL ℝ (g x)) x) ∧
        ∀ x ∈ C, ∀ y ∈ C, ‖g x - g y‖ ≤ L * ‖x - y‖ := Iff.rfl

namespace IsSmoothOn

variable {C C' : Set E} {L L' : ℝ} {f : E → ℝ} {g : E → E}

/-- The smoothness constant `L` is nonnegative. -/
theorem nonneg (h : IsSmoothOn C L f g) : 0 ≤ L := h.1

/-- At every `x ∈ C`, `f` has Fréchet derivative `innerSL ℝ (g x)`. -/
theorem hasFDerivAt (h : IsSmoothOn C L f g) {x : E} (hx : x ∈ C) :
    HasFDerivAt f (innerSL ℝ (g x)) x := h.2.1 x hx

/-- The gradient field `g` is `L`-Lipschitz on `C`. -/
theorem lipschitz (h : IsSmoothOn C L f g) {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    ‖g x - g y‖ ≤ L * ‖x - y‖ := h.2.2 x hx y hy

/-- Monotonicity of `IsSmoothOn` in the smoothness constant `L ≤ L'`. -/
theorem mono (h : IsSmoothOn C L f g) (hLL' : L ≤ L') :
    IsSmoothOn C L' f g :=
  ⟨h.nonneg.trans hLL', fun _ hx ↦ h.hasFDerivAt hx, fun _ hx _ hy ↦
    (h.lipschitz hx hy).trans (mul_le_mul_of_nonneg_right hLL' (norm_nonneg _))⟩

/-- Negating an `L`-smooth pair on `C` preserves `IsSmoothOn`. -/
theorem neg (h : IsSmoothOn C L f g) :
    IsSmoothOn C L (-f) (-g) := by
  refine ⟨h.nonneg, fun x hx ↦ ?_, fun x hx y hy ↦ ?_⟩
  · simpa only [Pi.neg_apply, map_neg] using (h.hasFDerivAt hx).neg
  · rw [Pi.neg_apply, Pi.neg_apply, neg_sub_neg, norm_sub_rev]
    exact h.lipschitz hx hy

/-- Restricting `IsSmoothOn` to a subset `C' ⊆ C`. -/
theorem subset (h : IsSmoothOn C L f g) (hC' : C' ⊆ C) :
    IsSmoothOn C' L f g :=
  ⟨h.nonneg, fun _ hx ↦ h.hasFDerivAt (hC' hx),
    fun _ hx _ hy ↦ h.lipschitz (hC' hx) (hC' hy)⟩

/-- Global `TauCeti.HasLipschitzGrad` implies `IsSmoothOn` on any domain `C`. -/
theorem of_hasLipschitzGrad (h : TauCeti.HasLipschitzGrad L f g) :
    IsSmoothOn C L f g :=
  ⟨h.nonneg, fun x _ ↦ h.hasFDerivAt x, fun x _ y _ ↦ h.lipschitz x y⟩

/-- Continuity of `f` at every point `x ∈ C`. -/
theorem continuousAt (h : IsSmoothOn C L f g) {x : E} (hx : x ∈ C) :
    ContinuousAt f x :=
  (h.hasFDerivAt hx).continuousAt

/-- Continuity of `f` on `C`. -/
theorem continuousOn (h : IsSmoothOn C L f g) : ContinuousOn f C :=
  fun _ hx ↦ (h.continuousAt hx).continuousWithinAt

/-- Continuity of the gradient field `g` on `C`. -/
theorem continuousOn_grad (h : IsSmoothOn C L f g) : ContinuousOn g C := by
  rw [Metric.continuousOn_iff]
  intro x hx ε hε
  rcases h.nonneg.eq_or_lt with hL0 | hLpos
  · refine ⟨1, zero_lt_one, fun y hy _ ↦ ?_⟩
    have h0 := h.lipschitz hy hx
    rw [← hL0, zero_mul, norm_le_zero_iff] at h0
    simpa [dist_eq_norm, h0] using hε
  · refine ⟨ε / L, div_pos hε hLpos, fun y hy hdist ↦ ?_⟩
    rw [dist_eq_norm] at hdist ⊢
    exact (h.lipschitz hy hx).trans_lt
      ((mul_lt_mul_of_pos_left hdist hLpos).trans_eq (mul_div_cancel₀ ε hLpos.ne'))

/-- Convex-domain descent lemma: on a convex set `C`, `IsSmoothOn C L f g` yields
`f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ C`. -/
theorem apply_le_add_inner_add_div_norm_sq (h : IsSmoothOn C L f g) (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f y ≤ f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by
  let φ : ℝ → ℝ := f ∘ AffineMap.lineMap (k := ℝ) x y
  let B : ℝ → ℝ := fun t ↦ f x + t * ⟪g x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * (t * t / 2)
  have hline : ∀ t ∈ Icc (0 : ℝ) 1, AffineMap.lineMap (k := ℝ) x y t ∈ C := fun t ht ↦ by
    rw [AffineMap.lineMap_apply_module', add_comm]
    exact hC.add_smul_sub_mem hx hy ht
  have hφ : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ t := fun t ht ↦
    HasFDerivAt.comp_hasDerivAt (𝕜 := ℝ) (F := E) (E := ℝ) t
      (h.hasFDerivAt (hline t ht)) AffineMap.hasDerivAt_lineMap
  have hB : ∀ t : ℝ, HasDerivAt B (⟪g x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t) t := fun t ↦ by
    have hid := (hasDerivAt_id' t).mul_const ⟪g x, y - x⟫_ℝ
    rw [one_mul] at hid
    have hss : HasDerivAt ((fun s : ℝ ↦ s) * (fun s : ℝ ↦ s)) (1 * t + t * 1) t :=
      HasDerivAt.mul (hasDerivAt_id' t) (hasDerivAt_id' t)
    change HasDerivAt (fun s : ℝ ↦ s * s) (1 * t + t * 1) t at hss
    have hcm := (hss.div_const (2 : ℝ)).const_mul (L * ‖y - x‖ ^ 2)
    rw [show L * ‖y - x‖ ^ 2 * ((1 * t + t * 1) / 2) = L * ‖y - x‖ ^ 2 * t by ring] at hcm
    exact (hid.const_add (f x)).add hcm
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1,
      ⟪g (AffineMap.lineMap (k := ℝ) x y t), y - x⟫_ℝ ≤
        ⟪g x, y - x⟫_ℝ + L * ‖y - x‖ ^ 2 * t := by
    intro t ht
    have hcs := real_inner_le_norm (g (AffineMap.lineMap (k := ℝ) x y t) - g x) (y - x)
    rw [inner_sub_left] at hcs
    have hlip := h.lipschitz (hline t (Ico_subset_Icc_self ht)) hx
    have hsub : AffineMap.lineMap (k := ℝ) x y t - x = t • (y - x) := by
      rw [AffineMap.lineMap_apply_module', add_sub_cancel_right]
    have hmul : ‖g (AffineMap.lineMap (k := ℝ) x y t) - g x‖ * ‖y - x‖ ≤
        L * ‖y - x‖ ^ 2 * t := by
      rw [hsub, norm_smul, Real.norm_of_nonneg ht.1] at hlip
      nlinarith [mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))]
    linarith
  have hle := image_le_of_deriv_right_le_deriv_boundary
    (fun t ht ↦ (hφ t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hφ t (Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [φ, B])
    (fun t _ ↦ (hB t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hB t).hasDerivWithinAt) hbound (right_mem_Icc.2 zero_le_one)
  have hφ1 : φ 1 = f y := by simp [φ]
  have hB1 : B 1 = f x + ⟪g x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2 := by simp [B]; ring
  rwa [hφ1, hB1] at hle

/-- Convex-domain two-sided Taylor sandwich: on a convex set `C`,
`|f y - f x - ⟪g x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2` for all `x, y ∈ C`. -/
theorem abs_sub_sub_inner_le (h : IsSmoothOn C L f g) (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    |f y - f x - ⟪g x, y - x⟫_ℝ| ≤ (L / 2) * ‖y - x‖ ^ 2 := by
  refine abs_le.2 ⟨?_, ?_⟩
  · have hneg := h.neg.apply_le_add_inner_add_div_norm_sq hC hx hy
    simp only [Pi.neg_apply, inner_neg_left] at hneg
    linarith
  · linarith [h.apply_le_add_inner_add_div_norm_sq hC hx hy]

/-- Convex-domain quadratic ascent lower bound: on a convex set `C`,
`f x + ⟪g x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 ≤ f y` for all `x, y ∈ C`. -/
theorem apply_ge_add_inner_sub_div_norm_sq (h : IsSmoothOn C L f g) (hC : Convex ℝ C)
    {x y : E} (hx : x ∈ C) (hy : y ∈ C) :
    f x + ⟪g x, y - x⟫_ℝ - (L / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  linarith [(abs_le.1 (h.abs_sub_sub_inner_le hC hx hy)).1]

end IsSmoothOn

end SmoothnessOn

/-! ### Nearest-point projection on general sets and cluster-point stability -/

section MetricProjOf

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Nearest-point relation on a general set `S : Set E` (without assuming convexity): `p ∈ S`
and `‖p - u‖ ≤ ‖y - u‖` for every `y ∈ S`. -/
def IsMetricProjOf (S : Set E) (u p : E) : Prop :=
  p ∈ S ∧ ∀ y ∈ S, ‖p - u‖ ≤ ‖y - u‖

/-- Definitional unfolding of `Optimization.IsMetricProjOf`. -/
theorem isMetricProjOf_def (S : Set E) (u p : E) :
    IsMetricProjOf S u p = (p ∈ S ∧ ∀ y ∈ S, ‖p - u‖ ≤ ‖y - u‖) := rfl

/-- Equivalence characterizing `Optimization.IsMetricProjOf`. -/
@[simp, grind =]
theorem isMetricProjOf_iff {S : Set E} {u p : E} :
    IsMetricProjOf S u p ↔ p ∈ S ∧ ∀ y ∈ S, ‖p - u‖ ≤ ‖y - u‖ := Iff.rfl

namespace IsMetricProjOf

/-- Membership in `S` from `IsMetricProjOf S u p`. -/
theorem mem {S : Set E} {u p : E} (h : IsMetricProjOf S u p) : p ∈ S := h.1

/-- Distance minimality from `IsMetricProjOf S u p`. -/
theorem le {S : Set E} {u p : E} (h : IsMetricProjOf S u p) {y : E} (hy : y ∈ S) :
    ‖p - u‖ ≤ ‖y - u‖ := h.2 y hy

/-- Every point `x ∈ S` is a nearest point of `S` to itself. -/
theorem self {S : Set E} {x : E} (hx : x ∈ S) : IsMetricProjOf S x x :=
  ⟨hx, fun _ _ ↦ by rw [sub_self, norm_zero]; exact norm_nonneg _⟩

/-- Closed-set filter stability of `IsMetricProjOf` under convergent targets `uₙ → u*` and
projections `pₙ → p*`. -/
theorem of_tendsto {α : Type*} {l : Filter α} [NeBot l] {S : Set E} (hS : IsClosed S)
    {u p : α → E} {uStar pStar : E} (hu : Tendsto u l (𝓝 uStar)) (hp : Tendsto p l (𝓝 pStar))
    (hproj : ∀ᶠ n in l, IsMetricProjOf S (u n) (p n)) :
    IsMetricProjOf S uStar pStar := by
  refine ⟨hS.mem_of_tendsto hp (hproj.mono fun _ hn ↦ hn.mem), fun y hy ↦ ?_⟩
  exact le_of_tendsto_of_tendsto ((hp.sub hu).norm) ((tendsto_const_nhds.sub hu).norm)
    (hproj.mono fun _ hn ↦ hn.le hy)

/-- Cluster-point fixed-point stability for projected ascent updates on a closed set `S`:
if `xₙ → x*`, `xₙ' → x*`, `μₙ → μ*`, `gₙ → g*`, and `IsMetricProjOf S (xₙ + μₙ • gₙ) xₙ'`,
then `IsMetricProjOf S (x* + μ* • g*) x*`. -/
theorem of_tendsto_ascent [NormedSpace ℝ E] {α : Type*} {l : Filter α} [NeBot l] {S : Set E}
    (hS : IsClosed S) {x x' g : α → E} {μ : α → ℝ} {xStar gStar : E} {μStar : ℝ}
    (hx : Tendsto x l (𝓝 xStar)) (hx' : Tendsto x' l (𝓝 xStar))
    (hμ : Tendsto μ l (𝓝 μStar)) (hg : Tendsto g l (𝓝 gStar))
    (hproj : ∀ᶠ n in l, IsMetricProjOf S (x n + μ n • g n) (x' n)) :
    IsMetricProjOf S (xStar + μStar • gStar) xStar :=
  of_tendsto hS (hx.add (hμ.smul hg)) hx' hproj

end IsMetricProjOf

end Seminormed

section InnerProduct

variable {E : Type*} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

namespace IsMetricProjOf

/-- **General proximal ascent inequality** (no convexity required): if `x ∈ S`, `0 < μ`, and
`IsMetricProjOf S (x + μ • g) x'`, then `(1 / (2 * μ)) * ‖x' - x‖ ^ 2 ≤ ⟪g, x' - x⟫_ℝ`. -/
theorem inner_sub_ge_div_norm_sq {S : Set E} {x x' g : E} {μ : ℝ} (hx : x ∈ S) (hμ : 0 < μ)
    (hproj : IsMetricProjOf S (x + μ • g) x') :
    (1 / (2 * μ)) * ‖x' - x‖ ^ 2 ≤ ⟪g, x' - x⟫_ℝ := by
  have hle := hproj.le hx
  have hsq : ‖(x' - x) - μ • g‖ ^ 2 ≤ ‖μ • g‖ ^ 2 := by
    have h1 : ‖x' - (x + μ • g)‖ ^ 2 ≤ ‖x - (x + μ • g)‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (x' - (x + μ • g)), norm_nonneg (x - (x + μ • g))]) hle
    simpa only [show x' - (x + μ • g) = (x' - x) - μ • g by abel,
      show x - (x + μ • g) = -(μ • g) by abel, norm_neg] using h1
  rw [norm_sub_sq_real (x' - x) (μ • g), real_inner_smul_right, real_inner_comm] at hsq
  have hmul : ‖x' - x‖ ^ 2 ≤ (2 * μ) * ⟪g, x' - x⟫_ℝ := by linarith
  calc (1 / (2 * μ)) * ‖x' - x‖ ^ 2
      ≤ (1 / (2 * μ)) * ((2 * μ) * ⟪g, x' - x⟫_ℝ) :=
        mul_le_mul_of_nonneg_left hmul (by positivity)
    _ = ⟪g, x' - x⟫_ℝ := by field_simp [hμ.ne']

/-- Variational inequality for `IsMetricProjOf` on a convex set `S`:
`⟪u - p, y - p⟫_ℝ ≤ 0` for all `y ∈ S`. -/
theorem inner_proj_sub_le_zero_of_convex {S : Set E} (hS : Convex ℝ S) {u p : E}
    (hproj : IsMetricProjOf S u p) {y : E} (hy : y ∈ S) :
    ⟪u - p, y - p⟫_ℝ ≤ 0 := by
  have hbound : ∀ t ∈ Ioo (0 : ℝ) 1, 2 * ⟪u - p, y - p⟫_ℝ ≤ t * ‖y - p‖ ^ 2 := by
    intro t ht
    have hmem : p + t • (y - p) ∈ S := hS.add_smul_sub_mem hproj.mem hy ⟨ht.1.le, ht.2.le⟩
    have hle := hproj.le hmem
    have hsq : ‖p - u‖ ^ 2 ≤ ‖(p - u) + t • (y - p)‖ ^ 2 := by
      have h1 : ‖p - u‖ ^ 2 ≤ ‖(p + t • (y - p)) - u‖ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (p - u), norm_nonneg (p + t • (y - p) - u)]) hle
      simpa only [show (p + t • (y - p)) - u = (p - u) + t • (y - p) by abel] using h1
    rw [norm_add_sq_real (p - u) (t • (y - p)), real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg ht.1.le, mul_pow] at hsq
    have hneg : ⟪p - u, y - p⟫_ℝ = -⟪u - p, y - p⟫_ℝ := by
      rw [show p - u = -(u - p) by abel, inner_neg_left]
    rw [hneg] at hsq
    have hmul : t * (2 * ⟪u - p, y - p⟫_ℝ) ≤ t * (t * ‖y - p‖ ^ 2) := by linarith
    exact le_of_mul_le_mul_left hmul ht.1
  have hlim : Tendsto (fun t : ℝ ↦ t * ‖y - p‖ ^ 2) (𝓝[>] 0) (𝓝 (0 * ‖y - p‖ ^ 2)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 2 * ⟪u - p, y - p⟫_ℝ ≤ t * ‖y - p‖ ^ 2 :=
    Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun _ ht ↦ hbound _ ht
  have hle0 : 2 * ⟪u - p, y - p⟫_ℝ ≤ 0 := by
    simpa using ge_of_tendsto hlim hev
  linarith

/-- Convex first-order stationarity from a projected-ascent fixed point: if `Convex ℝ S`,
`0 < μ`, and `IsMetricProjOf S (x + μ • g) x`, then `∀ y ∈ S, ⟪g, y - x⟫_ℝ ≤ 0`. -/
theorem inner_sub_le_zero_of_convex {S : Set E} (hS : Convex ℝ S) {x g : E} {μ : ℝ} (hμ : 0 < μ)
    (hproj : IsMetricProjOf S (x + μ • g) x) {y : E} (hy : y ∈ S) :
    ⟪g, y - x⟫_ℝ ≤ 0 := by
  have hvi := hproj.inner_proj_sub_le_zero_of_convex hS hy
  rw [add_sub_cancel_left, real_inner_smul_left] at hvi
  exact nonpos_of_mul_nonpos_right hvi hμ

end IsMetricProjOf

section CompleteConvexBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- On a nonempty closed convex set `S` in a Hilbert space, `Optimization.metricProj S u`
satisfies `IsMetricProjOf S u (metricProj S u)`. -/
theorem isMetricProjOf_metricProj {S : Set H} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (u : H) : IsMetricProjOf S u (metricProj S u) := by
  refine ⟨metricProj_mem hne hclosed hconv u, fun y hy ↦ ?_⟩
  have hvi := inner_sub_metricProj_le_zero hne hclosed hconv u hy
  set p := metricProj S u
  have hexp : ‖y - u‖ ^ 2 = ‖y - p‖ ^ 2 + 2 * ⟪y - p, p - u⟫_ℝ + ‖p - u‖ ^ 2 := by
    simpa only [sub_add_sub_cancel] using norm_add_sq_real (y - p) (p - u)
  have hge : 0 ≤ ⟪y - p, p - u⟫_ℝ := by
    rw [show p - u = -(u - p) by abel, inner_neg_right, real_inner_comm]
    linarith
  have hsq : ‖p - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by linarith [sq_nonneg ‖y - p‖]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- On a nonempty closed convex set `S` in a Hilbert space, `IsMetricProjOf S u p` holds if and
only if `p = Optimization.metricProj S u`. -/
theorem isMetricProjOf_iff_eq_metricProj {S : Set H} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) {u p : H} : IsMetricProjOf S u p ↔ p = metricProj S u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ isMetricProjOf_metricProj hne hclosed hconv u⟩
  rw [eq_metricProj_iff hne hclosed hconv]
  exact ⟨h.mem, fun _ hy ↦ IsMetricProjOf.inner_proj_sub_le_zero_of_convex hconv h hy⟩

end CompleteConvexBridge

end InnerProduct

end MetricProjOf

/-! ### Complex unit-torus and layered-torus projections and Riemannian criticality -/

section ComplexTorus

/-- The complex unit torus `{z : EuclideanSpace ℂ ι | ∀ i, ‖z i‖ = 1}`. -/
def complexTorusSet (ι : Type*) : Set (EuclideanSpace ℂ ι) :=
  {z | ∀ i, ‖z i‖ = 1}

/-- Definitional unfolding of `Optimization.complexTorusSet`. -/
theorem complexTorusSet_def (ι : Type*) :
    complexTorusSet ι = {z : EuclideanSpace ℂ ι | ∀ i, ‖z i‖ = 1} := rfl

/-- Membership characterization for `Optimization.complexTorusSet`. -/
@[simp, grind =]
theorem mem_complexTorusSet_iff {ι : Type*} {z : EuclideanSpace ℂ ι} :
    z ∈ complexTorusSet ι ↔ ∀ i, ‖z i‖ = 1 := Iff.rfl

/-- `Optimization.complexTorusSet ι` is always nonempty (witnessed by the all-ones vector). -/
theorem nonempty_complexTorusSet (ι : Type*) : (complexTorusSet ι).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ (1 : ℂ)), fun _ ↦ by simp⟩

/-- For any index type `ι`, `Optimization.complexTorusSet ι` is compact. -/
theorem isCompact_complexTorusSet (ι : Type*) :
    IsCompact (complexTorusSet ι) := by
  have hpi : IsCompact (Set.pi univ fun _ : ι ↦ Metric.sphere (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1
  have himg := hpi.image (PiLp.continuous_toLp 2 (fun _ : ι ↦ ℂ))
  convert himg using 1
  ext z
  simp only [mem_complexTorusSet_iff, mem_image, Set.mem_pi, mem_univ, mem_sphere_zero_iff_norm,
    forall_true_left]
  exact ⟨fun hz ↦ ⟨z.ofLp, hz, rfl⟩, fun ⟨w, hw, hwz⟩ i ↦ by rw [← hwz]; exact hw i⟩

/-- For any index type `ι`, `Optimization.complexTorusSet ι` is closed. -/
theorem isClosed_complexTorusSet (ι : Type*) :
    IsClosed (complexTorusSet ι) :=
  (isCompact_complexTorusSet ι).isClosed

/-- Coordinatewise projection onto `complexTorusSet ι`: divides `u i` by `‖u i‖` when
`u i ≠ 0`, and falls back to `defaultVal i` when `u i = 0`. -/
def complexTorusProj {ι : Type*} (defaultVal : ι → ℂ) (u : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ ι :=
  WithLp.toLp 2 fun i ↦ if u i = 0 then defaultVal i else u i / (‖u i‖ : ℂ)

/-- Definitional unfolding of `Optimization.complexTorusProj`. -/
theorem complexTorusProj_def {ι : Type*} (defaultVal : ι → ℂ) (u : EuclideanSpace ℂ ι) :
    complexTorusProj defaultVal u =
      WithLp.toLp 2 fun i ↦ if u i = 0 then defaultVal i else u i / (‖u i‖ : ℂ) := rfl

/-- Coordinatewise formula for `Optimization.complexTorusProj`. -/
@[simp, grind =]
theorem complexTorusProj_apply {ι : Type*} (defaultVal : ι → ℂ) (u : EuclideanSpace ℂ ι)
    (i : ι) :
    complexTorusProj defaultVal u i = if u i = 0 then defaultVal i else u i / (‖u i‖ : ℂ) := rfl

/-- When `∀ i, ‖defaultVal i‖ = 1`, `complexTorusProj defaultVal u` lies in `complexTorusSet ι`. -/
theorem complexTorusProj_mem {ι : Type*} {defaultVal : ι → ℂ} (hd : ∀ i, ‖defaultVal i‖ = 1)
    (u : EuclideanSpace ℂ ι) : complexTorusProj defaultVal u ∈ complexTorusSet ι := by
  intro i
  rw [complexTorusProj_apply]
  split_ifs with h0
  · exact hd i
  · have hpos : 0 < ‖u i‖ := norm_pos_iff.2 h0
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']

/-- Points on `complexTorusSet ι` are fixed by `complexTorusProj defaultVal`. -/
theorem complexTorusProj_eq_self_of_mem {ι : Type*} (defaultVal : ι → ℂ)
    {z : EuclideanSpace ℂ ι} (hz : z ∈ complexTorusSet ι) :
    complexTorusProj defaultVal z = z := by
  ext i
  rw [complexTorusProj_apply]
  have h1 : ‖z i‖ = 1 := hz i
  have hne : z i ≠ 0 := fun h0 ↦ by simp [h0] at h1
  rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 hne, h1, Complex.ofReal_one, div_one]

/-- Every `complexTorusProj defaultVal u` (with unit-norm defaults) is a Euclidean nearest point of
`complexTorusSet ι` to `u`. -/
theorem isMetricProjOf_complexTorusProj {ι : Type*} [Fintype ι] {defaultVal : ι → ℂ}
    (hd : ∀ i, ‖defaultVal i‖ = 1) (u : EuclideanSpace ℂ ι) :
    IsMetricProjOf (complexTorusSet ι) u (complexTorusProj defaultVal u) := by
  refine ⟨complexTorusProj_mem hd u, fun y hy ↦ ?_⟩
  have hsq : ‖complexTorusProj defaultVal u - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hcoord : ‖complexTorusProj defaultVal u i - u i‖ ≤ ‖y i - u i‖ := by
      rw [complexTorusProj_apply]
      split_ifs with h0
      · rw [h0, sub_zero, sub_zero, hd i, hy i]
      · have hpos : 0 < ‖u i‖ := norm_pos_iff.2 h0
        have hfac : u i / (‖u i‖ : ℂ) - u i =
            ((1 - ‖u i‖ : ℝ) : ℂ) * (u i / (‖u i‖ : ℂ)) := by
          push_cast; field_simp [hpos.ne']
        have hunit : ‖u i / (‖u i‖ : ℂ)‖ = 1 := by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
        rw [hfac, norm_mul, hunit, mul_one, Complex.norm_real, Real.norm_eq_abs, ← hy i]
        exact abs_norm_sub_norm_le (y i) (u i)
    exact pow_le_pow_left₀ (norm_nonneg _) hcoord 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- **Riemannian torus criticality:** if `0 < μ` and `z` is a nearest point of `complexTorusSet ι`
to `z + μ • g`, then `(star (g i) * z i).im = 0` at every coordinate `i : ι`. -/
theorem im_star_mul_eq_zero_of_isMetricProjOf_complexTorusSet {ι : Type*} [Fintype ι]
    {z g : EuclideanSpace ℂ ι} {μ : ℝ} (hμ : 0 < μ)
    (hproj : IsMetricProjOf (complexTorusSet ι) (z + μ • g) z) (i : ι) :
    (star (g i) * z i).im = 0 := by
  classical
  let φ : ℝ → ℝ := fun t ↦
    ‖Complex.exp ((t : ℂ) * Complex.I) * z i - (z i + μ • g i)‖ ^ 2
  have hmin : IsLocalMin φ 0 := by
    refine Filter.Eventually.of_forall fun t ↦ ?_
    let y : EuclideanSpace ℂ ι :=
      WithLp.toLp 2 (Function.update (z.ofLp : ι → ℂ) i
        (Complex.exp ((t : ℂ) * Complex.I) * z i))
    have hy_mem : y ∈ complexTorusSet ι := fun j ↦ by
      dsimp [y]
      by_cases hj : j = i
      · subst hj
        rw [Function.update_self, norm_mul, Complex.norm_exp_ofReal_mul_I, hproj.mem j,
          mul_one]
      · rw [Function.update_of_ne hj]; exact hproj.mem j
    have hsq : ‖z - (z + μ • g)‖ ^ 2 ≤ ‖y - (z + μ • g)‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hproj.le hy_mem) 2
    simp only [PiLp.norm_sq_eq_of_L2, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply] at hsq
    have hsplit_z := (Finset.add_sum_erase Finset.univ
      (fun j ↦ ‖z j - (z j + μ • g j)‖ ^ 2) (Finset.mem_univ i)).symm
    have hsplit_y := (Finset.add_sum_erase Finset.univ
      (fun j ↦ ‖y j - (z j + μ • g j)‖ ^ 2) (Finset.mem_univ i)).symm
    have hrest : ∑ j ∈ Finset.univ.erase i, ‖y j - (z j + μ • g j)‖ ^ 2 =
        ∑ j ∈ Finset.univ.erase i, ‖z j - (z j + μ • g j)‖ ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hyj : y j = z j := Function.update_of_ne (Finset.mem_erase.1 hj).1 _ z.ofLp
        rw [hyj]
    have h0 : φ 0 = ‖z i - (z i + μ • g i)‖ ^ 2 := by simp [φ]
    have ht_eq : φ t = ‖y i - (z i + μ • g i)‖ ^ 2 := by
      have hyi : y i = Complex.exp ((t : ℂ) * Complex.I) * z i := Function.update_self _ _ _
      simp [φ, hyi]
    rw [hsplit_z, hsplit_y, hrest] at hsq
    linarith
  have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * Complex.I) Complex.I 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const Complex.I
  have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I)) Complex.I 0 := by
    have hc := Complex.hasDerivAt_exp (((0 : ℝ) : ℂ) * Complex.I)
    simpa [Function.comp_def] using hc.scomp 0 hline
  have hcurve :
      HasDerivAt (fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I) * z i - (z i + μ • g i))
        (Complex.I * z i) 0 := by
    simpa using (hexp.mul_const (z i)).sub_const (z i + μ • g i)
  have hnorm : HasDerivAt φ (2 * ⟪z i - (z i + μ • g i), Complex.I * z i⟫_ℝ) 0 := by
    simpa [φ] using hcurve.norm_sq
  have hderiv0 := hmin.hasDerivAt_eq_zero hnorm
  have hinner :
      ⟪z i - (z i + μ • g i), Complex.I * z i⟫_ℝ = μ * (star (g i) * z i).im := by
    rw [show z i - (z i + μ • g i) = -(μ • g i) by abel, inner_neg_left, real_inner_smul_left]
    simp only [Complex.inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.conj_re, Complex.conj_im, Complex.star_def]
    ring
  rw [hinner] at hderiv0
  have hmul0 : (2 * μ) * (star (g i) * z i).im = 0 := by linarith
  exact (mul_eq_zero.1 hmul0).resolve_left (mul_ne_zero two_ne_zero hμ.ne')

section LayeredTorus

/-- Layered complex unit torus in `PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)`. -/
def layeredTorusSet (κ ι : Type*) : Set (PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)) :=
  {z | ∀ k, z k ∈ complexTorusSet ι}

/-- Definitional unfolding of `Optimization.layeredTorusSet`. -/
theorem layeredTorusSet_def (κ ι : Type*) :
    layeredTorusSet κ ι =
      {z : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι) | ∀ k, z k ∈ complexTorusSet ι} := rfl

/-- Membership characterization for `Optimization.layeredTorusSet`. -/
@[simp, grind =]
theorem mem_layeredTorusSet_iff {κ ι : Type*}
    {z : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)} :
    z ∈ layeredTorusSet κ ι ↔ ∀ k i, ‖z k i‖ = 1 := Iff.rfl

/-- `Optimization.layeredTorusSet κ ι` is always nonempty. -/
theorem nonempty_layeredTorusSet (κ ι : Type*) : (layeredTorusSet κ ι).Nonempty :=
  ⟨WithLp.toLp 2 (fun _ ↦ WithLp.toLp 2 fun _ ↦ (1 : ℂ)), fun _ _ ↦ by simp⟩

/-- For any index types `κ` and `ι`, `Optimization.layeredTorusSet κ ι` is compact. -/
theorem isCompact_layeredTorusSet (κ ι : Type*) :
    IsCompact (layeredTorusSet κ ι) := by
  have hpi : IsCompact (Set.pi univ fun _ : κ ↦ complexTorusSet ι) :=
    isCompact_univ_pi fun _ ↦ isCompact_complexTorusSet ι
  have himg := hpi.image (PiLp.continuous_toLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι))
  convert himg using 1
  ext z
  simp only [layeredTorusSet_def, Set.mem_ofPred_eq, mem_image, Set.mem_pi, mem_univ,
    forall_true_left]
  exact ⟨fun hz ↦ ⟨z.ofLp, hz, rfl⟩, fun ⟨w, hw, hwz⟩ k ↦ by rw [← hwz]; exact hw k⟩

/-- For any index types `κ` and `ι`, `Optimization.layeredTorusSet κ ι` is closed. -/
theorem isClosed_layeredTorusSet (κ ι : Type*) :
    IsClosed (layeredTorusSet κ ι) :=
  (isCompact_layeredTorusSet κ ι).isClosed

/-- Layerwise complex torus projection onto `layeredTorusSet κ ι`. -/
def layeredTorusProj {κ ι : Type*} (defaultVal : κ → ι → ℂ)
    (u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)) :
    PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι) :=
  WithLp.toLp 2 fun k ↦ complexTorusProj (defaultVal k) (u k)

/-- Definitional unfolding of `Optimization.layeredTorusProj`. -/
theorem layeredTorusProj_def {κ ι : Type*} (defaultVal : κ → ι → ℂ)
    (u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)) :
    layeredTorusProj defaultVal u =
      WithLp.toLp 2 fun k ↦ complexTorusProj (defaultVal k) (u k) := rfl

/-- Layer evaluation of `Optimization.layeredTorusProj`. -/
@[simp, grind =]
theorem layeredTorusProj_apply {κ ι : Type*} (defaultVal : κ → ι → ℂ)
    (u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)) (k : κ) :
    layeredTorusProj defaultVal u k = complexTorusProj (defaultVal k) (u k) := rfl

/-- When `∀ k i, ‖defaultVal k i‖ = 1`, `layeredTorusProj defaultVal u ∈ layeredTorusSet κ ι`. -/
theorem layeredTorusProj_mem {κ ι : Type*} {defaultVal : κ → ι → ℂ}
    (hd : ∀ k i, ‖defaultVal k i‖ = 1) (u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)) :
    layeredTorusProj defaultVal u ∈ layeredTorusSet κ ι := fun k ↦
  complexTorusProj_mem (hd k) (u k)

/-- Nearest-point optimality of `layeredTorusProj` on `layeredTorusSet κ ι`. -/
theorem isMetricProjOf_layeredTorusProj {κ ι : Type*} [Fintype κ] [Fintype ι]
    {defaultVal : κ → ι → ℂ} (hd : ∀ k i, ‖defaultVal k i‖ = 1)
    (u : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)) :
    IsMetricProjOf (layeredTorusSet κ ι) u (layeredTorusProj defaultVal u) := by
  refine ⟨layeredTorusProj_mem hd u, fun y hy ↦ ?_⟩
  have hsq : ‖layeredTorusProj defaultVal u - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, layeredTorusProj_apply]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    exact pow_le_pow_left₀ (norm_nonneg _)
      ((isMetricProjOf_complexTorusProj (hd k) (u k)).le (hy k)) 2
  exact le_of_sq_le_sq hsq (norm_nonneg _)

/-- Restriction of a layered-torus projection condition to each layer `k : κ`. -/
theorem isMetricProjOf_layeredTorusSet_apply {κ ι : Type*} [Fintype κ] [Fintype ι]
    {u p : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)}
    (hproj : IsMetricProjOf (layeredTorusSet κ ι) u p) (k : κ) :
    IsMetricProjOf (complexTorusSet ι) (u k) (p k) := by
  classical
  refine ⟨hproj.mem k, fun yk hyk ↦ ?_⟩
  let y : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι) :=
    WithLp.toLp 2 (Function.update (p.ofLp : κ → EuclideanSpace ℂ ι) k yk)
  have hy_mem : y ∈ layeredTorusSet κ ι := fun j ↦ by
    dsimp [y]
    by_cases hj : j = k
    · subst hj; simpa using hyk
    · simpa [hj] using hproj.mem j
  have hsq : ‖p - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hproj.le hy_mem) 2
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2] at hsq
  simp only [PiLp.sub_apply] at hsq
  have hsplit_p := (Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖p j - u j‖ ^ 2) (Finset.mem_univ k)).symm
  have hsplit_y := (Finset.add_sum_erase Finset.univ
    (fun j ↦ ‖y j - u j‖ ^ 2) (Finset.mem_univ k)).symm
  have hrest : ∑ j ∈ Finset.univ.erase k, ‖y j - u j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase k, ‖p j - u j‖ ^ 2 :=
    Finset.sum_congr rfl fun j hj ↦ by
      have hyj : y j = p j := Function.update_of_ne (Finset.mem_erase.1 hj).1 _ p.ofLp
      rw [hyj]
  have hyk_eq : y k = yk := Function.update_self _ _ _
  rw [hsplit_p, hsplit_y, hrest, hyk_eq] at hsq
  exact le_of_sq_le_sq (by linarith) (norm_nonneg _)

/-- **Layered Riemannian torus criticality:** if `0 < μ` and
`IsMetricProjOf (layeredTorusSet κ ι) (z + μ • g) z`, then `(star (g k i) * z k i).im = 0` for
every layer `k : κ` and coordinate `i : ι`. -/
theorem im_star_mul_eq_zero_of_isMetricProjOf_layeredTorusSet {κ ι : Type*} [Fintype κ] [Fintype ι]
    {z g : PiLp 2 (fun _ : κ ↦ EuclideanSpace ℂ ι)} {μ : ℝ} (hμ : 0 < μ)
    (hproj : IsMetricProjOf (layeredTorusSet κ ι) (z + μ • g) z) (k : κ) (i : ι) :
    (star (g k i) * z k i).im = 0 := by
  have hk := isMetricProjOf_layeredTorusSet_apply hproj k
  simp only [PiLp.add_apply, PiLp.smul_apply] at hk
  exact im_star_mul_eq_zero_of_isMetricProjOf_complexTorusSet hμ hk i

end LayeredTorus

end ComplexTorus

/-! ### Three-block projected gradient ascent and Armijo backtracking -/

section ThreeBlock

/-- Three-block $L^2$ product state space `WithLp 2 (E₁ × WithLp 2 (E₂ × E₃))`. -/
abbrev BlockState (E₁ E₂ E₃ : Type*) : Type _ :=
  WithLp 2 (E₁ × WithLp 2 (E₂ × E₃))

section BlockStateAPI

variable {E₁ E₂ E₃ : Type*}

/-- Constructor for `Optimization.BlockState`. -/
def mkBlock (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) : BlockState E₁ E₂ E₃ :=
  WithLp.toLp 2 (x₁, WithLp.toLp 2 (x₂, x₃))

/-- First block projection from `Optimization.BlockState`. -/
def block₁ (x : BlockState E₁ E₂ E₃) : E₁ := (WithLp.ofLp x).1

/-- Second block projection from `Optimization.BlockState`. -/
def block₂ (x : BlockState E₁ E₂ E₃) : E₂ := (WithLp.ofLp (WithLp.ofLp x).2).1

/-- Third block projection from `Optimization.BlockState`. -/
def block₃ (x : BlockState E₁ E₂ E₃) : E₃ := (WithLp.ofLp (WithLp.ofLp x).2).2

/-- Definitional unfolding of `Optimization.mkBlock`. -/
theorem mkBlock_def (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) :
    mkBlock x₁ x₂ x₃ = WithLp.toLp 2 (x₁, WithLp.toLp 2 (x₂, x₃)) := rfl

/-- First block of `mkBlock x₁ x₂ x₃`. -/
@[simp, grind =]
theorem block₁_mkBlock (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) : block₁ (mkBlock x₁ x₂ x₃) = x₁ := rfl

/-- Second block of `mkBlock x₁ x₂ x₃`. -/
@[simp, grind =]
theorem block₂_mkBlock (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) : block₂ (mkBlock x₁ x₂ x₃) = x₂ := rfl

/-- Third block of `mkBlock x₁ x₂ x₃`. -/
@[simp, grind =]
theorem block₃_mkBlock (x₁ : E₁) (x₂ : E₂) (x₃ : E₃) : block₃ (mkBlock x₁ x₂ x₃) = x₃ := rfl

/-- Reconstructing `x` from its three blocks. -/
@[simp]
theorem mkBlock_eta (x : BlockState E₁ E₂ E₃) :
    mkBlock (block₁ x) (block₂ x) (block₃ x) = x := rfl

/-- Extensionality for `Optimization.BlockState`. -/
@[ext]
theorem blockState_ext {x y : BlockState E₁ E₂ E₃}
    (h₁ : block₁ x = block₁ y) (h₂ : block₂ x = block₂ y) (h₃ : block₃ x = block₃ y) :
    x = y := by
  rw [← mkBlock_eta x, ← mkBlock_eta y, h₁, h₂, h₃]

section Algebra

variable [AddCommGroup E₁] [AddCommGroup E₂] [AddCommGroup E₃]

@[simp] theorem block₁_zero : block₁ (0 : BlockState E₁ E₂ E₃) = 0 := rfl

@[simp] theorem block₂_zero : block₂ (0 : BlockState E₁ E₂ E₃) = 0 := rfl

@[simp] theorem block₃_zero : block₃ (0 : BlockState E₁ E₂ E₃) = 0 := rfl

@[simp] theorem block₁_add (x y : BlockState E₁ E₂ E₃) :
    block₁ (x + y) = block₁ x + block₁ y := rfl

@[simp] theorem block₂_add (x y : BlockState E₁ E₂ E₃) :
    block₂ (x + y) = block₂ x + block₂ y := rfl

@[simp] theorem block₃_add (x y : BlockState E₁ E₂ E₃) :
    block₃ (x + y) = block₃ x + block₃ y := rfl

@[simp] theorem block₁_sub (x y : BlockState E₁ E₂ E₃) :
    block₁ (x - y) = block₁ x - block₁ y := rfl

@[simp] theorem block₂_sub (x y : BlockState E₁ E₂ E₃) :
    block₂ (x - y) = block₂ x - block₂ y := rfl

@[simp] theorem block₃_sub (x y : BlockState E₁ E₂ E₃) :
    block₃ (x - y) = block₃ x - block₃ y := rfl

@[simp] theorem block₁_neg (x : BlockState E₁ E₂ E₃) : block₁ (-x) = -block₁ x := rfl

@[simp] theorem block₂_neg (x : BlockState E₁ E₂ E₃) : block₂ (-x) = -block₂ x := rfl

@[simp] theorem block₃_neg (x : BlockState E₁ E₂ E₃) : block₃ (-x) = -block₃ x := rfl

variable [Module ℝ E₁] [Module ℝ E₂] [Module ℝ E₃]

@[simp] theorem block₁_smul (c : ℝ) (x : BlockState E₁ E₂ E₃) :
    block₁ (c • x) = c • block₁ x := rfl

@[simp] theorem block₂_smul (c : ℝ) (x : BlockState E₁ E₂ E₃) :
    block₂ (c • x) = c • block₂ x := rfl

@[simp] theorem block₃_smul (c : ℝ) (x : BlockState E₁ E₂ E₃) :
    block₃ (c • x) = c • block₃ x := rfl

end Algebra

section NormInner

variable [NormedAddCommGroup E₁] [NormedAddCommGroup E₂] [NormedAddCommGroup E₃]

/-- $L^2$ squared norm splitting across the three blocks of `BlockState`. -/
theorem blockState_norm_sq_eq (x : BlockState E₁ E₂ E₃) :
    ‖x‖ ^ 2 = ‖block₁ x‖ ^ 2 + ‖block₂ x‖ ^ 2 + ‖block₃ x‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖block₁ x‖ ^ 2 + (‖block₂ x‖ ^ 2 + ‖block₃ x‖ ^ 2) = _
  ring

/-- Inner product splitting across the three blocks of `BlockState`. -/
theorem blockState_inner_eq [InnerProductSpace ℝ E₁] [InnerProductSpace ℝ E₂]
    [InnerProductSpace ℝ E₃] (x y : BlockState E₁ E₂ E₃) :
    ⟪x, y⟫_ℝ = ⟪block₁ x, block₁ y⟫_ℝ + ⟪block₂ x, block₂ y⟫_ℝ + ⟪block₃ x, block₃ y⟫_ℝ := by
  rw [WithLp.prod_inner_apply, WithLp.prod_inner_apply]
  change ⟪block₁ x, block₁ y⟫_ℝ + (⟪block₂ x, block₂ y⟫_ℝ + ⟪block₃ x, block₃ y⟫_ℝ) = _
  ring

end NormInner

/-- Three-block Cartesian product set inside `BlockState E₁ E₂ E₃`. -/
def blockProdSet (X₁ : Set E₁) (X₂ : Set E₂) (X₃ : Set E₃) : Set (BlockState E₁ E₂ E₃) :=
  {x | block₁ x ∈ X₁ ∧ block₂ x ∈ X₂ ∧ block₃ x ∈ X₃}

/-- Definitional unfolding of `Optimization.blockProdSet`. -/
theorem blockProdSet_def (X₁ : Set E₁) (X₂ : Set E₂) (X₃ : Set E₃) :
    blockProdSet X₁ X₂ X₃ = {x | block₁ x ∈ X₁ ∧ block₂ x ∈ X₂ ∧ block₃ x ∈ X₃} := rfl

/-- Membership characterization for `Optimization.blockProdSet`. -/
@[simp, grind =]
theorem mem_blockProdSet_iff {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    {x : BlockState E₁ E₂ E₃} :
    x ∈ blockProdSet X₁ X₂ X₃ ↔ block₁ x ∈ X₁ ∧ block₂ x ∈ X₂ ∧ block₃ x ∈ X₃ := Iff.rfl

section TopologyAndProdSet

variable [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace E₃]

/-- Continuity of `block₁`. -/
@[continuity, fun_prop]
theorem continuous_block₁ : Continuous (block₁ (E₁ := E₁) (E₂ := E₂) (E₃ := E₃)) :=
  continuous_fst.comp (WithLp.prod_continuous_ofLp 2 E₁ (WithLp 2 (E₂ × E₃)))

/-- Continuity of `block₂`. -/
@[continuity, fun_prop]
theorem continuous_block₂ : Continuous (block₂ (E₁ := E₁) (E₂ := E₂) (E₃ := E₃)) :=
  continuous_fst.comp ((WithLp.prod_continuous_ofLp 2 E₂ E₃).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ (WithLp 2 (E₂ × E₃)))))

/-- Continuity of `block₃`. -/
@[continuity, fun_prop]
theorem continuous_block₃ : Continuous (block₃ (E₁ := E₁) (E₂ := E₂) (E₃ := E₃)) :=
  continuous_snd.comp ((WithLp.prod_continuous_ofLp 2 E₂ E₃).comp
    (continuous_snd.comp (WithLp.prod_continuous_ofLp 2 E₁ (WithLp 2 (E₂ × E₃)))))

/-- Continuity of the block constructor `(p : E₁ × E₂ × E₃) ↦ mkBlock p.1 p.2.1 p.2.2`. -/
@[continuity, fun_prop]
theorem continuous_mkBlock :
    Continuous (fun p : E₁ × E₂ × E₃ ↦ mkBlock p.1 p.2.1 p.2.2) :=
  (WithLp.prod_continuous_toLp 2 E₁ (WithLp 2 (E₂ × E₃))).comp
    (continuous_fst.prodMk ((WithLp.prod_continuous_toLp 2 E₂ E₃).comp continuous_snd))

/-- Convergence in `BlockState` is equivalent to convergence of all three blocks. -/
theorem tendsto_blockState_iff {α : Type*} {l : Filter α} {x : α → BlockState E₁ E₂ E₃}
    {y : BlockState E₁ E₂ E₃} :
    Tendsto x l (𝓝 y) ↔
      Tendsto (fun n ↦ block₁ (x n)) l (𝓝 (block₁ y)) ∧
      Tendsto (fun n ↦ block₂ (x n)) l (𝓝 (block₂ y)) ∧
      Tendsto (fun n ↦ block₃ (x n)) l (𝓝 (block₃ y)) := by
  refine ⟨fun h ↦ ⟨(continuous_block₁.tendsto y).comp h, (continuous_block₂.tendsto y).comp h,
    (continuous_block₃.tendsto y).comp h⟩, fun ⟨h₁, h₂, h₃⟩ ↦ ?_⟩
  have hp := h₁.prodMk_nhds (h₂.prodMk_nhds h₃)
  simpa only [Function.comp_def, mkBlock_eta] using
    (continuous_mkBlock.tendsto (block₁ y, block₂ y, block₃ y)).comp hp

/-- Closedness of `blockProdSet X₁ X₂ X₃` when each factor set is closed. -/
theorem isClosed_blockProdSet {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    (h₁ : IsClosed X₁) (h₂ : IsClosed X₂) (h₃ : IsClosed X₃) :
    IsClosed (blockProdSet X₁ X₂ X₃) :=
  (h₁.preimage continuous_block₁).inter
    ((h₂.preimage continuous_block₂).inter (h₃.preimage continuous_block₃))

/-- Compactness of `blockProdSet X₁ X₂ X₃` when each factor set is compact. -/
theorem isCompact_blockProdSet {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    (h₁ : IsCompact X₁) (h₂ : IsCompact X₂) (h₃ : IsCompact X₃) :
    IsCompact (blockProdSet X₁ X₂ X₃) := by
  have himg : (fun p : E₁ × E₂ × E₃ ↦ mkBlock p.1 p.2.1 p.2.2) '' (X₁ ×ˢ (X₂ ×ˢ X₃)) =
      blockProdSet X₁ X₂ X₃ := by
    ext x
    simp only [mem_image, mem_prod, mem_blockProdSet_iff, Prod.exists]
    exact ⟨fun ⟨a, b, c, ⟨ha, hb, hc⟩, heq⟩ ↦ by subst heq; exact ⟨ha, hb, hc⟩,
      fun ⟨hx₁, hx₂, hx₃⟩ ↦ ⟨block₁ x, block₂ x, block₃ x, ⟨hx₁, hx₂, hx₃⟩, mkBlock_eta x⟩⟩
  rw [← himg]
  exact (h₁.prod (h₂.prod h₃)).image continuous_mkBlock

end TopologyAndProdSet

end BlockStateAPI

section AscentConvergence

variable {E₁ E₂ E₃ : Type*}
  [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
  [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
  [NormedAddCommGroup E₃] [InnerProductSpace ℝ E₃]

/-- Three-block projected gradient ascent trajectory: at every step `n`, each block `q = 1, 2, 3`
satisfies `IsMetricProjOf X_q (block_q (x n) + μ_q n • block_q (g (x n))) (block_q (x (n + 1)))`.
-/
def IsThreeBlockProjAscent (X₁ : Set E₁) (X₂ : Set E₂) (X₃ : Set E₃)
    (g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃)
    (μ : ℕ → ℝ × ℝ × ℝ) (x : ℕ → BlockState E₁ E₂ E₃) : Prop :=
  ∀ n : ℕ,
    IsMetricProjOf X₁ (block₁ (x n) + (μ n).1 • block₁ (g (x n))) (block₁ (x (n + 1))) ∧
    IsMetricProjOf X₂ (block₂ (x n) + (μ n).2.1 • block₂ (g (x n))) (block₂ (x (n + 1))) ∧
    IsMetricProjOf X₃ (block₃ (x n) + (μ n).2.2 • block₃ (g (x n))) (block₃ (x (n + 1)))

/-- Definitional unfolding of `Optimization.IsThreeBlockProjAscent`. -/
theorem isThreeBlockProjAscent_def (X₁ : Set E₁) (X₂ : Set E₂) (X₃ : Set E₃)
    (g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃)
    (μ : ℕ → ℝ × ℝ × ℝ) (x : ℕ → BlockState E₁ E₂ E₃) :
    IsThreeBlockProjAscent X₁ X₂ X₃ g μ x =
      ∀ n : ℕ,
        IsMetricProjOf X₁ (block₁ (x n) + (μ n).1 • block₁ (g (x n))) (block₁ (x (n + 1))) ∧
        IsMetricProjOf X₂ (block₂ (x n) + (μ n).2.1 • block₂ (g (x n))) (block₂ (x (n + 1))) ∧
        IsMetricProjOf X₃ (block₃ (x n) + (μ n).2.2 • block₃ (g (x n))) (block₃ (x (n + 1))) :=
  rfl

/-- Unfolding equivalence for `Optimization.IsThreeBlockProjAscent`. -/
@[simp, grind =]
theorem isThreeBlockProjAscent_iff {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    {g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃}
    {μ : ℕ → ℝ × ℝ × ℝ} {x : ℕ → BlockState E₁ E₂ E₃} :
    IsThreeBlockProjAscent X₁ X₂ X₃ g μ x ↔
      ∀ n : ℕ,
        IsMetricProjOf X₁ (block₁ (x n) + (μ n).1 • block₁ (g (x n))) (block₁ (x (n + 1))) ∧
        IsMetricProjOf X₂ (block₂ (x n) + (μ n).2.1 • block₂ (g (x n))) (block₂ (x (n + 1))) ∧
        IsMetricProjOf X₃ (block₃ (x n) + (μ n).2.2 • block₃ (g (x n))) (block₃ (x (n + 1))) :=
  Iff.rfl

/-- Feasibility invariance: along `IsThreeBlockProjAscent`, `x 0 ∈ blockProdSet X₁ X₂ X₃` implies
`x n ∈ blockProdSet X₁ X₂ X₃` for every `n : ℕ`. -/
theorem IsThreeBlockProjAscent.mem {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    {g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃}
    {μ : ℕ → ℝ × ℝ × ℝ} {x : ℕ → BlockState E₁ E₂ E₃}
    (hasc : IsThreeBlockProjAscent X₁ X₂ X₃ g μ x) (hx0 : x 0 ∈ blockProdSet X₁ X₂ X₃)
    (n : ℕ) : x n ∈ blockProdSet X₁ X₂ X₃ := by
  cases n with
  | zero => exact hx0
  | succ m => exact ⟨(hasc m).1.mem, (hasc m).2.1.mem, (hasc m).2.2.mem⟩

/-- **One-step three-block projected ascent inequality** (no convexity of `X₁, X₂, X₃` required):
when `(f, g)` satisfies `IsSmoothOn C L f g` on a convex set `C ⊇ blockProdSet X₁ X₂ X₃`,
`x ∈ blockProdSet X₁ X₂ X₃`, `0 < μ₁, μ₂, μ₃`, and `block_q x'` projects
`block_q x + μ_q • block_q (g x)` onto `X_q`, the objective gain is at least
`∑_q (1 / (2 * μ_q) - L / 2) * ‖block_q x' - block_q x‖ ^ 2`. -/
theorem threeBlockProjAscent_step_le {C : Set (BlockState E₁ E₂ E₃)} {L : ℝ}
    {f : BlockState E₁ E₂ E₃ → ℝ} {g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃}
    (hsmooth : IsSmoothOn C L f g) (hC : Convex ℝ C)
    {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃} (hXC : blockProdSet X₁ X₂ X₃ ⊆ C)
    {x x' : BlockState E₁ E₂ E₃} (hx : x ∈ blockProdSet X₁ X₂ X₃)
    {μ₁ μ₂ μ₃ : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hμ₃ : 0 < μ₃)
    (hp₁ : IsMetricProjOf X₁ (block₁ x + μ₁ • block₁ (g x)) (block₁ x'))
    (hp₂ : IsMetricProjOf X₂ (block₂ x + μ₂ • block₂ (g x)) (block₂ x'))
    (hp₃ : IsMetricProjOf X₃ (block₃ x + μ₃ • block₃ (g x)) (block₃ x')) :
    f x + (1 / (2 * μ₁) - L / 2) * ‖block₁ x' - block₁ x‖ ^ 2 +
        (1 / (2 * μ₂) - L / 2) * ‖block₂ x' - block₂ x‖ ^ 2 +
        (1 / (2 * μ₃) - L / 2) * ‖block₃ x' - block₃ x‖ ^ 2 ≤ f x' := by
  have hx' : x' ∈ blockProdSet X₁ X₂ X₃ := ⟨hp₁.mem, hp₂.mem, hp₃.mem⟩
  have hlow := hsmooth.apply_ge_add_inner_sub_div_norm_sq hC (hXC hx) (hXC hx')
  have h1 := hp₁.inner_sub_ge_div_norm_sq hx.1 hμ₁
  have h2 := hp₂.inner_sub_ge_div_norm_sq hx.2.1 hμ₂
  have h3 := hp₃.inner_sub_ge_div_norm_sq hx.2.2 hμ₃
  rw [blockState_inner_eq, blockState_norm_sq_eq] at hlow
  simp only [block₁_sub, block₂_sub, block₃_sub] at hlow
  linarith

/-- **Global convergence of three-block projected gradient ascent on compact sets:**
assuming `IsCompact X₁`, `IsCompact X₂`, `IsCompact X₃`, `IsSmoothOn C L f g` on convex
`C ⊇ blockProdSet X₁ X₂ X₃`, `x 0 ∈ blockProdSet X₁ X₂ X₃`, `IsThreeBlockProjAscent`, and uniform
step bounds `0 < μMin ≤ μ_q n ≤ μMax` with `L * μMax < 1` (covering `L = 0`):
1. every step satisfies the quadratic ascent inequality and `f (x n)` is monotone nondecreasing;
2. `f (x n)` converges to some finite `fStar`;
3. `∑ n, ‖x (n + 1) - x n‖ ^ 2 < ∞` and `‖x (n + 1) - x n‖ → 0`;
4. `x` admits at least one cluster point in `blockProdSet X₁ X₂ X₃`, and every cluster point
   `xStar` belongs to `blockProdSet X₁ X₂ X₃` and satisfies blockwise proximal criticality with
   limiting step sizes `μStar_q ∈ [μMin, μMax]`. -/
theorem threeBlockProjAscent_convergence {C : Set (BlockState E₁ E₂ E₃)} {L : ℝ}
    {f : BlockState E₁ E₂ E₃ → ℝ} {g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃}
    (hsmooth : IsSmoothOn C L f g) (hC : Convex ℝ C)
    {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃}
    (hX₁ : IsCompact X₁) (hX₂ : IsCompact X₂) (hX₃ : IsCompact X₃)
    (hXC : blockProdSet X₁ X₂ X₃ ⊆ C)
    {μ : ℕ → ℝ × ℝ × ℝ} {x : ℕ → BlockState E₁ E₂ E₃}
    (hx0 : x 0 ∈ blockProdSet X₁ X₂ X₃)
    (hasc : IsThreeBlockProjAscent X₁ X₂ X₃ g μ x)
    {μMin μMax : ℝ} (hμMin : 0 < μMin)
    (hμ_bounds : ∀ n,
      (μMin ≤ (μ n).1 ∧ (μ n).1 ≤ μMax) ∧
      (μMin ≤ (μ n).2.1 ∧ (μ n).2.1 ≤ μMax) ∧
      (μMin ≤ (μ n).2.2 ∧ (μ n).2.2 ≤ μMax))
    (hLμ : L * μMax < 1) :
    (∀ n,
      f (x n) +
        (1 / (2 * (μ n).1) - L / 2) * ‖block₁ (x (n + 1)) - block₁ (x n)‖ ^ 2 +
        (1 / (2 * (μ n).2.1) - L / 2) * ‖block₂ (x (n + 1)) - block₂ (x n)‖ ^ 2 +
        (1 / (2 * (μ n).2.2) - L / 2) * ‖block₃ (x (n + 1)) - block₃ (x n)‖ ^ 2 ≤
          f (x (n + 1))) ∧
    Monotone (fun n ↦ f (x n)) ∧
    (∃ fStar : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 fStar)) ∧
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
    Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) ∧
    (∃ xStar ∈ blockProdSet X₁ X₂ X₃,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar)) ∧
    (∀ xStar, MapClusterPt xStar atTop x →
      xStar ∈ blockProdSet X₁ X₂ X₃ ∧
      ∃ μStar₁ μStar₂ μStar₃ : ℝ,
        (μMin ≤ μStar₁ ∧ μStar₁ ≤ μMax) ∧
        (μMin ≤ μStar₂ ∧ μStar₂ ≤ μMax) ∧
        (μMin ≤ μStar₃ ∧ μStar₃ ≤ μMax) ∧
        IsMetricProjOf X₁ (block₁ xStar + μStar₁ • block₁ (g xStar)) (block₁ xStar) ∧
        IsMetricProjOf X₂ (block₂ xStar + μStar₂ • block₂ (g xStar)) (block₂ xStar) ∧
        IsMetricProjOf X₃ (block₃ xStar + μStar₃ • block₃ (g xStar)) (block₃ xStar)) := by
  have hmem : ∀ n, x n ∈ blockProdSet X₁ X₂ X₃ := hasc.mem hx0
  have hμMax_pos : 0 < μMax := hμMin.trans_le ((hμ_bounds 0).1.1.trans (hμ_bounds 0).1.2)
  set c : ℝ := (1 - L * μMax) / (2 * μMax)
  have hc_pos : 0 < c := div_pos (sub_pos.2 hLμ) (mul_pos two_pos hμMax_pos)
  have hstep : ∀ n,
      f (x n) +
        (1 / (2 * (μ n).1) - L / 2) * ‖block₁ (x (n + 1)) - block₁ (x n)‖ ^ 2 +
        (1 / (2 * (μ n).2.1) - L / 2) * ‖block₂ (x (n + 1)) - block₂ (x n)‖ ^ 2 +
        (1 / (2 * (μ n).2.2) - L / 2) * ‖block₃ (x (n + 1)) - block₃ (x n)‖ ^ 2 ≤
          f (x (n + 1)) := fun n ↦
    threeBlockProjAscent_step_le hsmooth hC hXC (hmem n)
      (hμMin.trans_le (hμ_bounds n).1.1) (hμMin.trans_le (hμ_bounds n).2.1.1)
      (hμMin.trans_le (hμ_bounds n).2.2.1) (hasc n).1 (hasc n).2.1 (hasc n).2.2
  have hc_le : ∀ {m : ℝ}, 0 < m → m ≤ μMax → c ≤ 1 / (2 * m) - L / 2 := fun {m} hm hmMax ↦ by
    have hdiv : 1 / (2 * μMax) ≤ 1 / (2 * m) :=
      one_div_le_one_div_of_le (mul_pos two_pos hm) (mul_le_mul_of_nonneg_left hmMax two_pos.le)
    have hEq : c = 1 / (2 * μMax) - L / 2 := by dsimp [c]; field_simp [hμMax_pos.ne']
    linarith
  have hgap : ∀ n, c * ‖x (n + 1) - x n‖ ^ 2 ≤ f (x (n + 1)) - f (x n) := fun n ↦ by
    have h1 := hc_le (hμMin.trans_le (hμ_bounds n).1.1) (hμ_bounds n).1.2
    have h2 := hc_le (hμMin.trans_le (hμ_bounds n).2.1.1) (hμ_bounds n).2.1.2
    have h3 := hc_le (hμMin.trans_le (hμ_bounds n).2.2.1) (hμ_bounds n).2.2.2
    have hstepn := hstep n
    have ht1 := mul_le_mul_of_nonneg_right h1 (sq_nonneg ‖block₁ (x (n + 1)) - block₁ (x n)‖)
    have ht2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖block₂ (x (n + 1)) - block₂ (x n)‖)
    have ht3 := mul_le_mul_of_nonneg_right h3 (sq_nonneg ‖block₃ (x (n + 1)) - block₃ (x n)‖)
    rw [blockState_norm_sq_eq]; simp only [block₁_sub, block₂_sub, block₃_sub]; linarith
  have hmono : Monotone (fun n ↦ f (x n)) := monotone_nat_of_le_succ fun n ↦ by
    linarith [hgap n, mul_nonneg hc_pos.le (sq_nonneg ‖x (n + 1) - x n‖)]
  have hX_compact : IsCompact (blockProdSet X₁ X₂ X₃) := isCompact_blockProdSet hX₁ hX₂ hX₃
  have hX_closed : IsClosed (blockProdSet X₁ X₂ X₃) := hX_compact.isClosed
  obtain ⟨M, hM⟩ := (hX_compact.image_of_continuousOn (hsmooth.continuousOn.mono hXC)).bddAbove
  have hseq_bdd : BddAbove (range (fun n ↦ f (x n))) :=
    ⟨M, by rintro _ ⟨n, rfl⟩; exact hM (mem_image_of_mem f (hmem n))⟩
  have hlim_f : ∃ fStar : ℝ, Tendsto (fun n ↦ f (x n)) atTop (𝓝 fStar) :=
    ⟨⨆ n, f (x n), tendsto_atTop_ciSup hmono hseq_bdd⟩
  have hsum_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ ^ 2 ≤ (M - f (x 0)) / c := fun N ↦ by
    have htel := Finset.sum_range_sub (fun n ↦ f (x n)) N
    have hsum_c : c * ∑ n ∈ Finset.range N, ‖x (n + 1) - x n‖ ^ 2 ≤ f (x N) - f (x 0) := by
      rw [Finset.mul_sum, ← htel]; exact Finset.sum_le_sum fun n _ ↦ hgap n
    have hfN : f (x N) ≤ M := hM (mem_image_of_mem f (hmem N))
    rw [le_div_iff₀ hc_pos]; linarith
  have hsummable : Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ sq_nonneg _) hsum_le
  have hvanish : Tendsto (fun n ↦ ‖x (n + 1) - x n‖) atTop (𝓝 0) := by
    have hsqrt : Tendsto (fun n ↦ √(‖x (n + 1) - x n‖ ^ 2)) atTop (𝓝 √0) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hsummable.tendsto_atTop_zero
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  have hexists_cluster : ∃ xStar ∈ blockProdSet X₁ X₂ X₃,
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (x ∘ φ) atTop (𝓝 xStar) :=
    hX_compact.tendsto_subseq hmem
  have hcluster_crit : ∀ xStar, MapClusterPt xStar atTop x →
      xStar ∈ blockProdSet X₁ X₂ X₃ ∧
      ∃ μStar₁ μStar₂ μStar₃ : ℝ,
        (μMin ≤ μStar₁ ∧ μStar₁ ≤ μMax) ∧
        (μMin ≤ μStar₂ ∧ μStar₂ ≤ μMax) ∧
        (μMin ≤ μStar₃ ∧ μStar₃ ≤ μMax) ∧
        IsMetricProjOf X₁ (block₁ xStar + μStar₁ • block₁ (g xStar)) (block₁ xStar) ∧
        IsMetricProjOf X₂ (block₂ xStar + μStar₂ • block₂ (g xStar)) (block₂ xStar) ∧
        IsMetricProjOf X₃ (block₃ xStar + μStar₃ • block₃ (g xStar)) (block₃ xStar) := by
    intro xStar hxStar
    obtain ⟨φ, hφ_mono, hφ_lim⟩ := hxStar.tendsto_subseq
    have hxStar_mem : xStar ∈ blockProdSet X₁ X₂ X₃ :=
      hX_closed.mem_of_tendsto hφ_lim (Eventually.of_forall fun k ↦ hmem (φ k))
    have hbox_compact : IsCompact (Icc μMin μMax ×ˢ (Icc μMin μMax ×ˢ Icc μMin μMax)) :=
      isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
    have hμ_in : ∀ k, μ (φ k) ∈ Icc μMin μMax ×ˢ (Icc μMin μMax ×ˢ Icc μMin μMax) := fun k ↦
      ⟨(hμ_bounds (φ k)).1, (hμ_bounds (φ k)).2.1, (hμ_bounds (φ k)).2.2⟩
    obtain ⟨⟨μStar₁, μStar₂, μStar₃⟩, hμStar_mem, ψ, hψ_mono, hψ_lim⟩ :=
      hbox_compact.tendsto_subseq hμ_in
    let χ : ℕ → ℕ := φ ∘ ψ
    have hχ_mono : StrictMono χ := hφ_mono.comp hψ_mono
    have hχ_lim : Tendsto (x ∘ χ) atTop (𝓝 xStar) := hφ_lim.comp hψ_mono.tendsto_atTop
    have hdiff_lim : Tendsto (fun j ↦ x (χ j + 1) - x (χ j)) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.2 (hvanish.comp hχ_mono.tendsto_atTop)
    have hsucc_lim : Tendsto (fun j ↦ x (χ j + 1)) atTop (𝓝 xStar) := by
      simpa using hdiff_lim.add hχ_lim
    have hg_cont : ContinuousWithinAt g C xStar :=
      hsmooth.continuousOn_grad.continuousWithinAt (hXC hxStar_mem)
    have hχ_within : Tendsto (fun j ↦ x (χ j)) atTop (𝓝[C] xStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun j ↦ x (χ j)) hχ_lim
        (Eventually.of_forall fun j ↦ hXC (hmem (χ j)))
    have hg_lim : Tendsto (fun j ↦ g (x (χ j))) atTop (𝓝 (g xStar)) :=
      hg_cont.tendsto.comp hχ_within
    have hμ1_lim : Tendsto (fun j ↦ (μ (χ j)).1) atTop (𝓝 μStar₁) :=
      (continuous_fst.tendsto _).comp hψ_lim
    have hμ2_lim : Tendsto (fun j ↦ (μ (χ j)).2.1) atTop (𝓝 μStar₂) :=
      (continuous_fst.comp continuous_snd |>.tendsto _).comp hψ_lim
    have hμ3_lim : Tendsto (fun j ↦ (μ (χ j)).2.2) atTop (𝓝 μStar₃) :=
      (continuous_snd.comp continuous_snd |>.tendsto _).comp hψ_lim
    have hp1 := IsMetricProjOf.of_tendsto_ascent hX₁.isClosed
      ((continuous_block₁.tendsto _).comp hχ_lim) ((continuous_block₁.tendsto _).comp hsucc_lim)
      hμ1_lim ((continuous_block₁.tendsto _).comp hg_lim)
      (Eventually.of_forall fun j ↦ (hasc (χ j)).1)
    have hp2 := IsMetricProjOf.of_tendsto_ascent hX₂.isClosed
      ((continuous_block₂.tendsto _).comp hχ_lim) ((continuous_block₂.tendsto _).comp hsucc_lim)
      hμ2_lim ((continuous_block₂.tendsto _).comp hg_lim)
      (Eventually.of_forall fun j ↦ (hasc (χ j)).2.1)
    have hp3 := IsMetricProjOf.of_tendsto_ascent hX₃.isClosed
      ((continuous_block₃.tendsto _).comp hχ_lim) ((continuous_block₃.tendsto _).comp hsucc_lim)
      hμ3_lim ((continuous_block₃.tendsto _).comp hg_lim)
      (Eventually.of_forall fun j ↦ (hasc (χ j)).2.2)
    exact ⟨hxStar_mem, μStar₁, μStar₂, μStar₃,
      hμStar_mem.1, hμStar_mem.2.1, hμStar_mem.2.2, hp1, hp2, hp3⟩
  exact ⟨hstep, hmono, hlim_f, hsummable, hvanish, hexists_cluster, hcluster_crit⟩

/-- **Finite termination of Armijo–Goldstein backtracking for three-block projected ascent:**
given `IsSmoothOn C L f g` on convex `C ⊇ blockProdSet X₁ X₂ X₃`,
`x ∈ blockProdSet X₁ X₂ X₃`, initial step scales `L₁, L₂, L₃ > 0`, contraction factor
`ρ ∈ Ioo 0 1`, and sufficient-ascent parameters `δ₁, δ₂, δ₃ > 0`, there exists a backtrack
exponent `κ : ℕ` such that for `μ_q = L_q * ρ ^ κ` (`q = 1, 2, 3`) and any block-projected
update `x'` of `x`, `f x + δ₁ * ‖block₁ x' - block₁ x‖ ^ 2 + δ₂ * ‖block₂ x' - block₂ x‖ ^ 2 +
  δ₃ * ‖block₃ x' - block₃ x‖ ^ 2 ≤ f x'`. -/
theorem exists_armijo_backtrack_threeBlock {C : Set (BlockState E₁ E₂ E₃)} {L : ℝ}
    {f : BlockState E₁ E₂ E₃ → ℝ} {g : BlockState E₁ E₂ E₃ → BlockState E₁ E₂ E₃}
    (hsmooth : IsSmoothOn C L f g) (hC : Convex ℝ C)
    {X₁ : Set E₁} {X₂ : Set E₂} {X₃ : Set E₃} (hXC : blockProdSet X₁ X₂ X₃ ⊆ C)
    {x : BlockState E₁ E₂ E₃} (hx : x ∈ blockProdSet X₁ X₂ X₃)
    {L₁ L₂ L₃ ρ δ₁ δ₂ δ₃ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (hL₃ : 0 < L₃)
    (hρ : ρ ∈ Ioo 0 1) (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) (hδ₃ : 0 < δ₃) :
    ∃ κ : ℕ,
      let μ₁ : ℝ := L₁ * ρ ^ κ
      let μ₂ : ℝ := L₂ * ρ ^ κ
      let μ₃ : ℝ := L₃ * ρ ^ κ
      ∀ x' : BlockState E₁ E₂ E₃,
        IsMetricProjOf X₁ (block₁ x + μ₁ • block₁ (g x)) (block₁ x') →
        IsMetricProjOf X₂ (block₂ x + μ₂ • block₂ (g x)) (block₂ x') →
        IsMetricProjOf X₃ (block₃ x + μ₃ • block₃ (g x)) (block₃ x') →
        f x + δ₁ * ‖block₁ x' - block₁ x‖ ^ 2 + δ₂ * ‖block₂ x' - block₂ x‖ ^ 2 +
          δ₃ * ‖block₃ x' - block₃ x‖ ^ 2 ≤ f x' := by
  have hL0 : 0 ≤ L := hsmooth.nonneg
  set ε : ℝ := min (1 / (L₁ * (L + 2 * δ₁)))
    (min (1 / (L₂ * (L + 2 * δ₂))) (1 / (L₃ * (L + 2 * δ₃))))
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hpow : Tendsto (fun k : ℕ ↦ ρ ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hρ.1.le hρ.2
  obtain ⟨κ, hκ⟩ := (hpow.eventually (eventually_lt_nhds hε_pos)).exists
  refine ⟨κ, ?_⟩
  intro μ₁ μ₂ μ₃ x' hp₁ hp₂ hp₃
  have hρk_pos : 0 < ρ ^ κ := pow_pos hρ.1 κ
  have hstep := threeBlockProjAscent_step_le hsmooth hC hXC hx (mul_pos hL₁ hρk_pos)
    (mul_pos hL₂ hρk_pos) (mul_pos hL₃ hρk_pos) hp₁ hp₂ hp₃
  have hbound_coeff : ∀ {Lq δq μq : ℝ}, 0 < Lq → 0 < δq → μq = Lq * ρ ^ κ →
      ρ ^ κ ≤ 1 / (Lq * (L + 2 * δq)) → δq ≤ 1 / (2 * μq) - L / 2 := by
    intro Lq δq μq hLq hδq hμq hle
    have hden_pos : 0 < Lq * (L + 2 * δq) := mul_pos hLq (by linarith)
    have hmul : 2 * μq * (δq + L / 2) ≤ 1 := by
      have h1 : Lq * (L + 2 * δq) * ρ ^ κ ≤ 1 := by
        calc Lq * (L + 2 * δq) * ρ ^ κ
            ≤ Lq * (L + 2 * δq) * (1 / (Lq * (L + 2 * δq))) :=
              mul_le_mul_of_nonneg_left hle hden_pos.le
          _ = 1 := mul_one_div_cancel hden_pos.ne'
      rw [hμq]; linarith
    have hμq_pos : 0 < μq := hμq ▸ mul_pos hLq hρk_pos
    have hdiv : δq + L / 2 ≤ 1 / (2 * μq) := by rw [le_div_iff₀ (mul_pos two_pos hμq_pos)]; linarith
    linarith
  have hd₁ := hbound_coeff hL₁ hδ₁ rfl (hκ.le.trans (min_le_left _ _))
  have hd₂ := hbound_coeff hL₂ hδ₂ rfl (hκ.le.trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hd₃ := hbound_coeff hL₃ hδ₃ rfl (hκ.le.trans ((min_le_right _ _).trans (min_le_right _ _)))
  have ht1 := mul_le_mul_of_nonneg_right hd₁ (sq_nonneg ‖block₁ x' - block₁ x‖)
  have ht2 := mul_le_mul_of_nonneg_right hd₂ (sq_nonneg ‖block₂ x' - block₂ x‖)
  have ht3 := mul_le_mul_of_nonneg_right hd₃ (sq_nonneg ‖block₃ x' - block₃ x‖)
  linarith

end AscentConvergence

end ThreeBlock

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private lemma real_isMetricProjOf_Icc_of_le_left {a b u : ℝ} (hab : a ≤ b) (hu : u ≤ a) :
    IsMetricProjOf (Icc a b) u a := by
  refine ⟨left_mem_Icc.2 hab, fun y hy ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 hu),
    abs_of_nonneg (sub_nonneg.2 (hu.trans hy.1))]
  linarith [hy.1]

private lemma real_isMetricProjOf_Icc_of_right_le {a b u : ℝ} (hab : a ≤ b) (hu : b ≤ u) :
    IsMetricProjOf (Icc a b) u b := by
  refine ⟨right_mem_Icc.2 hab, fun y hy ↦ ?_⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.2 hu),
    abs_of_nonpos (sub_nonpos.2 (hy.2.trans hu))]
  linarith [hy.2]

/-- Positive non-vacuity witness on `BlockState ℝ ℝ ℝ` maximizing
`f x = -(1 / 2) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ` (`c = mkBlock 2 (1 / 2) (-1)`, `L = 1`) over `[0, 1]³`
with constant step size `μ = (1 / 2, 1 / 2, 1 / 2)` from `mkBlock 0 0 0`: the trajectory exercises
upper-boundary clamping, interior geometric convergence, and lower-boundary clamping, satisfies all
hypotheses of `threeBlockProjAscent_convergence`, and converges to the critical point
`mkBlock 1 (1 / 2) 0`. -/
theorem threeBlockProjAscent_box_witness :
    let X₁ : Set ℝ := Icc 0 1
    let X₂ : Set ℝ := Icc 0 1
    let X₃ : Set ℝ := Icc 0 1
    let c : BlockState ℝ ℝ ℝ := mkBlock 2 (1 / 2) (-1)
    let f : BlockState ℝ ℝ ℝ → ℝ := fun x ↦ -(1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪c, x⟫_ℝ
    let g : BlockState ℝ ℝ ℝ → BlockState ℝ ℝ ℝ := fun x ↦ c - x
    let μ : ℕ → ℝ × ℝ × ℝ := fun _ ↦ (1 / 2, 1 / 2, 1 / 2)
    let x : ℕ → BlockState ℝ ℝ ℝ := fun n ↦
      mkBlock (if n = 0 then 0 else 1) (1 / 2 - (1 / 2) ^ (n + 1)) 0
    let xStar : BlockState ℝ ℝ ℝ := mkBlock 1 (1 / 2) 0
    IsSmoothOn univ 1 f g ∧
    IsThreeBlockProjAscent X₁ X₂ X₃ g μ x ∧
    x 0 ∈ blockProdSet X₁ X₂ X₃ ∧
    Monotone (fun n ↦ f (x n)) ∧
    Summable (fun n ↦ ‖x (n + 1) - x n‖ ^ 2) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    IsMetricProjOf X₁ (block₁ xStar + (1 / 2 : ℝ) • block₁ (g xStar)) (block₁ xStar) ∧
    IsMetricProjOf X₂ (block₂ xStar + (1 / 2 : ℝ) • block₂ (g xStar)) (block₂ xStar) ∧
    IsMetricProjOf X₃ (block₃ xStar + (1 / 2 : ℝ) • block₃ (g xStar)) (block₃ xStar) := by
  intro X₁ X₂ X₃ c f g μ x xStar
  have hsmooth_global : TauCeti.HasLipschitzGrad 1 f g := by
    refine ⟨zero_le_one, fun z ↦ ?_, fun u v ↦ ?_⟩
    · have h1 := (TauCeti.hasLipschitzGrad_half_norm_sq (E := BlockState ℝ ℝ ℝ)).hasFDerivAt z
      have h1' : HasFDerivAt (fun w : BlockState ℝ ℝ ℝ ↦ -(1 / 2 : ℝ) * ‖w‖ ^ 2)
          (innerSL ℝ (-z)) z :=
        ((h1.neg).congr_fderiv (by ext w; simp)).congr_of_eventuallyEq
          (Eventually.of_forall fun w ↦ by dsimp; ring)
      have h2 : HasFDerivAt (fun w : BlockState ℝ ℝ ℝ ↦ ⟪c, w⟫_ℝ) (innerSL ℝ c) z :=
        (innerSL ℝ c).hasFDerivAt
      refine (h1'.add h2).congr_fderiv ?_
      ext w; simp [g]; ring
    · simp only [g, sub_sub_sub_cancel_left, norm_sub_rev, one_mul, le_refl]
  have hsmooth : IsSmoothOn univ 1 f g :=
    IsSmoothOn.of_hasLipschitzGrad hsmooth_global
  have hx0 : x 0 ∈ blockProdSet X₁ X₂ X₃ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [x, X₁, X₂, X₃]
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n ↦ by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.succ_pos n)
  have hasc : IsThreeBlockProjAscent X₁ X₂ X₃ g μ x := fun n ↦ by
    have hx2 : 0 ≤ 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) ∧ 1 / 2 - (1 / 2 : ℝ) ^ (n + 1) ≤ 1 := by
      have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)
      have hle := hpow_le n
      constructor <;> linarith
    refine ⟨?_, ?_, ?_⟩
    · by_cases hn : n = 0
      · subst hn
        have hu : block₁ (x 0) + (μ 0).1 • block₁ (g (x 0)) = 1 := by simp [x, μ, g, c]
        rw [hu]; exact IsMetricProjOf.self (by simp [X₁])
      · have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
        have hu : block₁ (x n) + (μ n).1 • block₁ (g (x n)) = 3 / 2 := by
          simp [x, μ, g, c, hn]; norm_num
        rw [hu]
        simpa [x, hne, X₁] using real_isMetricProjOf_Icc_of_right_le
          (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) ≤ 3 / 2)
    · have hu : block₂ (x n) + (μ n).2.1 • block₂ (g (x n)) = 1 / 2 - (1 / 2 : ℝ) ^ (n + 2) := by
        simp [x, μ, g, c, pow_succ]; ring
      rw [hu]
      have hx2' : 1 / 2 - (1 / 2 : ℝ) ^ (n + 2) ∈ X₂ := by
        have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)
        have hle := hpow_le (n + 1)
        exact ⟨by linarith, by linarith⟩
      simpa [x] using IsMetricProjOf.self hx2'
    · have hu : block₃ (x n) + (μ n).2.2 • block₃ (g (x n)) = -(1 / 2 : ℝ) := by
        simp [x, μ, g, c]
      rw [hu]
      simpa [x, X₃] using real_isMetricProjOf_Icc_of_le_left
        (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : -(1 / 2 : ℝ) ≤ 0)
  have hconv := threeBlockProjAscent_convergence hsmooth convex_univ isCompact_Icc isCompact_Icc
    isCompact_Icc (subset_univ _) hx0 hasc (μMin := 1 / 2) (μMax := 1 / 2) (by norm_num)
    (fun _ ↦ ⟨⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩, ⟨le_rfl, le_rfl⟩⟩) (by norm_num)
  have hlim_x : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_blockState_iff]
    refine ⟨?_, ?_, ?_⟩
    · refine tendsto_atTop_of_eventually_const (i₀ := 1) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by omega
      simp [x, xStar, hn0]
    · have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa [x, xStar] using tendsto_const_nhds.sub hpow0
    · simp [x, xStar]
  obtain ⟨_, μ₁, μ₂, μ₃, hμ1, hμ2, hμ3, hp1, hp2, hp3⟩ :=
    hconv.2.2.2.2.2.2 xStar hlim_x.mapClusterPt
  rw [le_antisymm hμ1.2 hμ1.1] at hp1
  rw [le_antisymm hμ2.2 hμ2.1] at hp2
  rw [le_antisymm hμ3.2 hμ3.1] at hp3
  exact ⟨hsmooth, hasc, hx0, hconv.2.1, hconv.2.2.2.1, hlim_x, hp1, hp2, hp3⟩

/-- Concrete witness on `complexTorusSet (Fin 2)` and `layeredTorusSet (Fin 1) (Fin 2)` verifying
nearest-point projection and Riemannian torus criticality at a non-real unit-torus point. -/
theorem complexTorusProj_criticality_witness :
    let d : Fin 2 → ℂ := fun _ ↦ 1
    let u : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(-2 : ℂ), 3 * Complex.I]
    let z : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(-1 : ℂ), Complex.I]
    let g : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(-1 : ℂ), 2 * Complex.I]
    complexTorusProj d u = z ∧
    IsMetricProjOf (complexTorusSet (Fin 2)) u z ∧
    IsMetricProjOf (complexTorusSet (Fin 2)) (z + (1 : ℝ) • g) z ∧
    ∀ i : Fin 2, (star (g i) * z i).im = 0 := by
  intro d u z g
  have hproj_eq : complexTorusProj d u = z := by
    ext i
    fin_cases i
    · have hn : ‖u 0‖ = 2 := by simp [u]
      dsimp [complexTorusProj]; split_ifs with h
      · exfalso; simp [u] at h
      · change u 0 / (‖u 0‖ : ℂ) = z 0; rw [hn]; norm_num [u, z]
    · have hn : ‖u 1‖ = 3 := by simp [u]
      dsimp [complexTorusProj]; split_ifs with h
      · exfalso; simp [u, Complex.I_ne_zero] at h
      · change u 1 / (‖u 1‖ : ℂ) = z 1; rw [hn]; simp [u, z]
  have hd : ∀ i : Fin 2, ‖d i‖ = 1 := fun _ ↦ by simp [d]
  have hpu : IsMetricProjOf (complexTorusSet (Fin 2)) u z := by
    rw [← hproj_eq]; exact isMetricProjOf_complexTorusProj hd u
  have hzg_eq : z + (1 : ℝ) • g = u := by
    ext i; fin_cases i <;> simp [z, g, u] <;> [norm_num; ring]
  have hpzg : IsMetricProjOf (complexTorusSet (Fin 2)) (z + (1 : ℝ) • g) z := by
    rw [hzg_eq]; exact hpu
  exact ⟨hproj_eq, hpu, hpzg, im_star_mul_eq_zero_of_isMetricProjOf_complexTorusSet one_pos hpzg⟩

/-- **Sharpness counterexample for the uniform step-size lower bound `0 < μMin`:**
maximizing `f x = block₁ x` (`L = 1`) over `[0, 1]³` from `mkBlock 0 0 0` with vanishing step sizes
`μ_q n = (1 / 2) ^ (n + 2)` satisfies `0 < μ_q n ≤ 1 / 4 < 1 / L`, yet the iterates converge to
`xStar = mkBlock (1 / 2) 0 0`, which is NOT a critical point for any `μStar₁ > 0`. -/
theorem not_critical_of_vanishing_stepsize_witness :
    let X₁ : Set ℝ := Icc 0 1
    let X₂ : Set ℝ := Icc 0 1
    let X₃ : Set ℝ := Icc 0 1
    let f : BlockState ℝ ℝ ℝ → ℝ := block₁
    let g : BlockState ℝ ℝ ℝ → BlockState ℝ ℝ ℝ := fun _ ↦ mkBlock 1 0 0
    let μ : ℕ → ℝ × ℝ × ℝ := fun n ↦
      ((1 / 2) ^ (n + 2), (1 / 2) ^ (n + 2), (1 / 2) ^ (n + 2))
    let x : ℕ → BlockState ℝ ℝ ℝ := fun n ↦
      mkBlock (1 / 2 - (1 / 2) ^ (n + 1)) 0 0
    let xStar : BlockState ℝ ℝ ℝ := mkBlock (1 / 2) 0 0
    IsSmoothOn univ 1 f g ∧
    IsThreeBlockProjAscent X₁ X₂ X₃ g μ x ∧
    x 0 ∈ blockProdSet X₁ X₂ X₃ ∧
    (∀ n, 0 < (μ n).1 ∧ (μ n).1 ≤ 1 / 4 ∧ 0 < (μ n).2.1 ∧ (μ n).2.1 ≤ 1 / 4 ∧
      0 < (μ n).2.2 ∧ (μ n).2.2 ≤ 1 / 4) ∧
    Tendsto x atTop (𝓝 xStar) ∧
    ∀ μStar₁ : ℝ, 0 < μStar₁ →
      ¬ IsMetricProjOf X₁ (block₁ xStar + μStar₁ • block₁ (g xStar)) (block₁ xStar) := by
  intro X₁ X₂ X₃ f g μ x xStar
  have hsmooth : IsSmoothOn univ 1 f g := by
    refine ⟨zero_le_one, fun z _ ↦ ?_, fun _ _ _ _ ↦ by simp [g]⟩
    refine ((WithLp.fstL 2 ℝ ℝ (WithLp 2 (ℝ × ℝ))).hasFDerivAt).congr_fderiv ?_
    ext w; change block₁ w = ⟪g z, w⟫_ℝ; rw [blockState_inner_eq]; simp [g]
  have hx0 : x 0 ∈ blockProdSet X₁ X₂ X₃ := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [x, X₁, X₂, X₃]
  have hpow_le : ∀ n : ℕ, (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 2 := fun n ↦ by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.succ_pos n)
  have hasc : IsThreeBlockProjAscent X₁ X₂ X₃ g μ x := fun n ↦ by
    have hx1_next : 1 / 2 - (1 / 2 : ℝ) ^ (n + 2) ∈ X₁ := by
      have hp := pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 2)
      have hle := hpow_le (n + 1)
      exact ⟨by linarith, by linarith⟩
    refine ⟨?_, ?_, ?_⟩
    · have hu : block₁ (x n) + (μ n).1 • block₁ (g (x n)) =
          1 / 2 - (1 / 2 : ℝ) ^ (n + 2) := by simp [x, μ, g, pow_succ]; ring
      rw [hu]; simpa [x] using IsMetricProjOf.self hx1_next
    · simpa [x, g] using IsMetricProjOf.self (show (0 : ℝ) ∈ X₂ from left_mem_Icc.2 zero_le_one)
    · simpa [x, g] using IsMetricProjOf.self (show (0 : ℝ) ∈ X₃ from left_mem_Icc.2 zero_le_one)
  have hbounds : ∀ n, 0 < (μ n).1 ∧ (μ n).1 ≤ 1 / 4 ∧ 0 < (μ n).2.1 ∧ (μ n).2.1 ≤ 1 / 4 ∧
      0 < (μ n).2.2 ∧ (μ n).2.2 ≤ 1 / 4 := fun n ↦ by
    have hp : 0 < (1 / 2 : ℝ) ^ (n + 2) := pow_pos (by norm_num) (n + 2)
    have hle : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
      have h2 := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        (show 2 ≤ n + 2 by omega)
      linarith
    exact ⟨hp, hle, hp, hle, hp, hle⟩
  have hlim : Tendsto x atTop (𝓝 xStar) := by
    rw [tendsto_blockState_iff]
    refine ⟨?_, ?_, ?_⟩
    · have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
          (tendsto_add_atTop_nat 1)
      simpa [x, xStar] using tendsto_const_nhds.sub hpow0
    · simp [x, xStar]
    · simp [x, xStar]
  refine ⟨hsmooth, hasc, hx0, hbounds, hlim, fun μStar₁ hμStar₁ hcrit ↦ ?_⟩
  have hvi := IsMetricProjOf.inner_sub_le_zero_of_convex (convex_Icc (0 : ℝ) 1) hμStar₁ hcrit
    (right_mem_Icc.2 (by norm_num : (0 : ℝ) ≤ 1))
  simp [xStar, g] at hvi
  linarith

end Witnesses

end Optimization

end
