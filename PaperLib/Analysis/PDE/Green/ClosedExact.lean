module

public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import TauCeti.Analysis.Calculus.DifferentialForm.Poincare
public import TauCeti.Analysis.Contour.Cycle.Basic
public import TauCeti.Analysis.Green.Basic

import PaperLib.Analysis.PDE.Green.FluxDivergence
import Mathlib.Analysis.Calculus.AddTorsor.AffineMap
import TauCeti.Analysis.Calculus.DifferentialForm.Basic
import TauCeti.Analysis.Contour.Winding.Number.Circle.Basic
import TauCeti.Analysis.Contour.Winding.Number.Reparam
import TauCeti.Analysis.Convex.Segment
import TauCeti.Analysis.Green.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Reparam
import TauCeti.Topology.Algebra.Module.Alternating.TopDegree

/-!
# Closed and Exact Planar 1-Forms, Homology Invariance, and the Star-Convex Poincaré Equivalence

This module develops potentials, exactness, closedness, line-integral calculus, homology
deformation invariance, and the star-convex Poincaré equivalence for real planar $1$-forms
$P\,dx + Q\,dy$ (`TauCeti.Green.oneForm P Q`) on open subsets of $\mathbb{C}$, guarding
`PaperLib.Green.IsClosedOneFormOn` with explicit pointwise $\mathbb{R}$-differentiability of $P, Q$
and concluding with the punctured-plane angular $1$-form non-exactness witness.

## Main declarations

- `PaperLib.Green.HasPlanarPotentialOn`, `PaperLib.Green.IsExactOneFormOn`,
  `PaperLib.Green.IsClosedOneFormOn`, `PaperLib.Green.planarPoincarePotential`,
  `PaperLib.Green.poincareHomotopy_oneForm_eq_planarPoincarePotential`,
  `PaperLib.Green.planarPoincarePotential_eq_poincareHomotopy`.
- `PaperLib.Green.integral_circulationFun_eq_sub_of_hasPlanarPotentialOn`,
  `PaperLib.Green.integral_circulationFun_eq_of_isExactOneFormOn`,
  `PaperLib.Green.integral_circulationFun_eq_zero_of_isExactOneFormOn`,
  `PaperLib.Contour.Cycle.integral_circulationFun_eq_zero_of_isExactOneFormOn`.
- `PaperLib.Green.HasPlanarPotentialOn.isClosedOneFormOn`,
  `PaperLib.Green.IsExactOneFormOn.isClosedOneFormOn`,
  `PaperLib.Green.integral_circulationFun_eq_zero_of_isClosedOneFormOn`,
  `PaperLib.Green.integral_circulationFun_eq_of_windingNumber_eq`,
  `PaperLib.Contour.Cycle.circulation_eq_of_windingNumber_eq`.
- `PaperLib.Green.isClosedOneFormOn_of_forall_circleMap_circulation_eq_zero`,
  `PaperLib.Green.isClosedOneFormOn_of_forall_closed_ac_eq_zero`,
  `PaperLib.StarConvex.hasPlanarPotentialOn_planarPoincarePotential`,
  `PaperLib.StarConvex.closed_exact_conservative_tfae`.
- `PaperLib.Green.angularP`, `PaperLib.Green.angularQ`,
  `PaperLib.Green.isClosedOneFormOn_angular`,
  `PaperLib.Green.integral_circulationFun_angular_circleMap`,
  `PaperLib.Green.not_isExactOneFormOn_angular`.
-/

public section

noncomputable section

open AffineMap Filter MeasureTheory Metric Set TauCeti TauCeti.Green
open scoped Topology ContDiff

namespace PaperLib

namespace Green

/-! ### Part 1: Potentials, exactness, closedness, and the radial Poincaré potential -/

section Definitions

/-- A real-valued function $f : \mathbb{C} \to \mathbb{R}$ is a planar potential for the $1$-form
$P\,dx + Q\,dy$ on $U \subseteq \mathbb{C}$ when $f$ has real Fréchet derivative `oneForm P Q z` at
every point $z \in U$. -/
def HasPlanarPotentialOn (P Q : ℂ → ℝ) (f : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z ∈ U, HasFDerivAt f (oneForm P Q z) z

/-- Defining equality for `HasPlanarPotentialOn`. -/
theorem hasPlanarPotentialOn_def (P Q : ℂ → ℝ) (f : ℂ → ℝ) (U : Set ℂ) :
    HasPlanarPotentialOn P Q f U = ∀ z ∈ U, HasFDerivAt f (oneForm P Q z) z := by rfl

/-- Simplification equivalence for `HasPlanarPotentialOn`. -/
@[grind =]
theorem hasPlanarPotentialOn_iff {P Q : ℂ → ℝ} {f : ℂ → ℝ} {U : Set ℂ} :
    HasPlanarPotentialOn P Q f U ↔ ∀ z ∈ U, HasFDerivAt f (oneForm P Q z) z := Iff.rfl

/-- Coordinate characterization of a planar potential on $U$: $f$ has Fréchet derivative
`oneForm P Q z` on $U$ if and only if at every $z \in U$, $f$ is $\mathbb{R}$-differentiable and
its directional derivatives along $1$ and $i$ equal $P(z)$ and $Q(z)$. -/
theorem hasPlanarPotentialOn_iff_fderiv_apply {P Q : ℂ → ℝ} {f : ℂ → ℝ} {U : Set ℂ} :
    HasPlanarPotentialOn P Q f U ↔
      ∀ z ∈ U, DifferentiableAt ℝ f z ∧ fderiv ℝ f z 1 = P z ∧ fderiv ℝ f z Complex.I = Q z := by
  refine forall₂_congr fun z _ ↦ ⟨fun hf ↦ ⟨hf.differentiableAt, ?_, ?_⟩, ?_⟩
  · simpa [oneForm_apply] using DFunLike.congr_fun hf.fderiv (1 : ℂ)
  · simpa [oneForm_apply] using DFunLike.congr_fun hf.fderiv Complex.I
  · rintro ⟨hf, h1, hI⟩
    have heq : fderiv ℝ f z = oneForm P Q z := by
      ext v
      have hv : v = v.re • (1 : ℂ) + v.im • Complex.I := by simp [Complex.real_smul]
      conv_lhs => rw [hv]
      rw [map_add, map_smul, map_smul, h1, hI, oneForm_apply]; ring
    exact heq ▸ hf.hasFDerivAt

/-- Restriction of a planar potential on $U$ to any subset $V \subseteq U$. -/
theorem HasPlanarPotentialOn.mono {P Q f : ℂ → ℝ} {U V : Set ℂ}
    (h : HasPlanarPotentialOn P Q f U) (hVU : V ⊆ U) : HasPlanarPotentialOn P Q f V :=
  fun z hz ↦ h z (hVU hz)

/-- Every constant function $z \mapsto c$ is a planar potential for the zero $1$-form on $U$. -/
theorem hasPlanarPotentialOn_zero (c : ℝ) (U : Set ℂ) :
    HasPlanarPotentialOn 0 0 (fun _ ↦ c) U := by
  intro z _
  have h0 : oneForm (0 : ℂ → ℝ) 0 z = 0 := by ext v; simp [oneForm_apply]
  rw [h0]; exact hasFDerivAt_const c z

private lemma oneForm_add_pointwise (P₁ Q₁ P₂ Q₂ : ℂ → ℝ) (z : ℂ) :
    oneForm (P₁ + P₂) (Q₁ + Q₂) z = oneForm P₁ Q₁ z + oneForm P₂ Q₂ z := by
  ext v; simp [oneForm_apply]; ring

private lemma oneForm_sub_pointwise (P₁ Q₁ P₂ Q₂ : ℂ → ℝ) (z : ℂ) :
    oneForm (P₁ - P₂) (Q₁ - Q₂) z = oneForm P₁ Q₁ z - oneForm P₂ Q₂ z := by
  ext v; simp [oneForm_apply]; ring

private lemma oneForm_neg_pointwise (P Q : ℂ → ℝ) (z : ℂ) :
    oneForm (-P) (-Q) z = -oneForm P Q z := by
  ext v; simp [oneForm_apply]; ring

private lemma oneForm_const_mul_pointwise (c : ℝ) (P Q : ℂ → ℝ) (z : ℂ) :
    oneForm (fun w ↦ c * P w) (fun w ↦ c * Q w) z = c • oneForm P Q z := by
  ext v; simp [oneForm_apply]; ring

/-- Pointwise sum of two planar potentials on $U$ is a planar potential for the sum $1$-form. -/
theorem HasPlanarPotentialOn.add {P₁ Q₁ f₁ P₂ Q₂ f₂ : ℂ → ℝ} {U : Set ℂ}
    (h₁ : HasPlanarPotentialOn P₁ Q₁ f₁ U) (h₂ : HasPlanarPotentialOn P₂ Q₂ f₂ U) :
    HasPlanarPotentialOn (P₁ + P₂) (Q₁ + Q₂) (f₁ + f₂) U := by
  intro z hz; rw [oneForm_add_pointwise]; exact (h₁ z hz).add (h₂ z hz)

/-- Pointwise difference of two planar potentials on $U$ is a planar potential for the difference
$1$-form. -/
theorem HasPlanarPotentialOn.sub {P₁ Q₁ f₁ P₂ Q₂ f₂ : ℂ → ℝ} {U : Set ℂ}
    (h₁ : HasPlanarPotentialOn P₁ Q₁ f₁ U) (h₂ : HasPlanarPotentialOn P₂ Q₂ f₂ U) :
    HasPlanarPotentialOn (P₁ - P₂) (Q₁ - Q₂) (f₁ - f₂) U := by
  intro z hz; rw [oneForm_sub_pointwise]; exact (h₁ z hz).sub (h₂ z hz)

/-- Negating a planar potential on $U$ yields a planar potential for the negated $1$-form. -/
theorem HasPlanarPotentialOn.neg {P Q f : ℂ → ℝ} {U : Set ℂ}
    (h : HasPlanarPotentialOn P Q f U) : HasPlanarPotentialOn (-P) (-Q) (-f) U := by
  intro z hz; rw [oneForm_neg_pointwise]; exact (h z hz).neg

/-- Scaling a planar potential on $U$ by a real constant $c$ scales the corresponding $1$-form. -/
theorem HasPlanarPotentialOn.const_mul {P Q f : ℂ → ℝ} {U : Set ℂ}
    (h : HasPlanarPotentialOn P Q f U) (c : ℝ) :
    HasPlanarPotentialOn (fun z ↦ c * P z) (fun z ↦ c * Q z) (fun z ↦ c * f z) U := by
  intro z hz; rw [oneForm_const_mul_pointwise]; exact (h z hz).const_smul c

/-- Shifting a planar potential on $U$ by a real constant $c$ preserves the $1$-form. -/
theorem HasPlanarPotentialOn.add_const {P Q f : ℂ → ℝ} {U : Set ℂ}
    (h : HasPlanarPotentialOn P Q f U) (c : ℝ) :
    HasPlanarPotentialOn P Q (fun z ↦ f z + c) U :=
  fun z hz ↦ (h z hz).add_const c

/-- A planar $1$-form $P\,dx + Q\,dy$ is exact on $U \subseteq \mathbb{C}$ when it admits a
real-valued potential $f : \mathbb{C} \to \mathbb{R}$ on $U$. -/
def IsExactOneFormOn (P Q : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∃ f : ℂ → ℝ, HasPlanarPotentialOn P Q f U

/-- Defining equality for `IsExactOneFormOn`. -/
theorem isExactOneFormOn_def (P Q : ℂ → ℝ) (U : Set ℂ) :
    IsExactOneFormOn P Q U = ∃ f : ℂ → ℝ, HasPlanarPotentialOn P Q f U := by rfl

/-- Simplification equivalence for `IsExactOneFormOn`. -/
@[grind =]
theorem isExactOneFormOn_iff {P Q : ℂ → ℝ} {U : Set ℂ} :
    IsExactOneFormOn P Q U ↔ ∃ f : ℂ → ℝ, HasPlanarPotentialOn P Q f U := Iff.rfl

/-- Restriction of an exact planar $1$-form on $U$ to any subset $V \subseteq U$. -/
theorem IsExactOneFormOn.mono {P Q : ℂ → ℝ} {U V : Set ℂ}
    (h : IsExactOneFormOn P Q U) (hVU : V ⊆ U) : IsExactOneFormOn P Q V :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono hVU⟩

/-- The zero planar $1$-form is exact on every set $U \subseteq \mathbb{C}$. -/
theorem isExactOneFormOn_zero (U : Set ℂ) : IsExactOneFormOn 0 0 U :=
  ⟨fun _ ↦ 0, hasPlanarPotentialOn_zero 0 U⟩

/-- Sum of two exact planar $1$-forms on $U$ is exact on $U$. -/
theorem IsExactOneFormOn.add {P₁ Q₁ P₂ Q₂ : ℂ → ℝ} {U : Set ℂ}
    (h₁ : IsExactOneFormOn P₁ Q₁ U) (h₂ : IsExactOneFormOn P₂ Q₂ U) :
    IsExactOneFormOn (P₁ + P₂) (Q₁ + Q₂) U :=
  let ⟨f₁, hf₁⟩ := h₁; let ⟨f₂, hf₂⟩ := h₂; ⟨f₁ + f₂, hf₁.add hf₂⟩

/-- Difference of two exact planar $1$-forms on $U$ is exact on $U$. -/
theorem IsExactOneFormOn.sub {P₁ Q₁ P₂ Q₂ : ℂ → ℝ} {U : Set ℂ}
    (h₁ : IsExactOneFormOn P₁ Q₁ U) (h₂ : IsExactOneFormOn P₂ Q₂ U) :
    IsExactOneFormOn (P₁ - P₂) (Q₁ - Q₂) U :=
  let ⟨f₁, hf₁⟩ := h₁; let ⟨f₂, hf₂⟩ := h₂; ⟨f₁ - f₂, hf₁.sub hf₂⟩

/-- Negation of an exact planar $1$-form on $U$ is exact on $U$. -/
theorem IsExactOneFormOn.neg {P Q : ℂ → ℝ} {U : Set ℂ} (h : IsExactOneFormOn P Q U) :
    IsExactOneFormOn (-P) (-Q) U :=
  let ⟨f, hf⟩ := h; ⟨-f, hf.neg⟩

/-- Constant real multiple of an exact planar $1$-form on $U$ is exact on $U$. -/
theorem IsExactOneFormOn.const_mul {P Q : ℂ → ℝ} {U : Set ℂ}
    (h : IsExactOneFormOn P Q U) (c : ℝ) :
    IsExactOneFormOn (fun z ↦ c * P z) (fun z ↦ c * Q z) U :=
  let ⟨f, hf⟩ := h; ⟨fun z ↦ c * f z, hf.const_mul c⟩

/-- A planar $1$-form $P\,dx + Q\,dy$ is differentiably closed on $U \subseteq \mathbb{C}$ when
both $P$ and $Q$ are real Fréchet differentiable at every point of $U$ and `curl P Q` vanishes on
$U$. Requiring pointwise $\mathbb{R}$-differentiability explicitly guards against Mathlib's
totalized `fderiv = 0` default on non-differentiable functions. -/
def IsClosedOneFormOn (P Q : ℂ → ℝ) (U : Set ℂ) : Prop :=
  (∀ z ∈ U, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z) ∧ ∀ z ∈ U, curl P Q z = 0

/-- Defining equality for `IsClosedOneFormOn`. -/
theorem isClosedOneFormOn_def (P Q : ℂ → ℝ) (U : Set ℂ) :
    IsClosedOneFormOn P Q U =
      ((∀ z ∈ U, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z) ∧ ∀ z ∈ U, curl P Q z = 0) := by
  rfl

/-- Simplification equivalence for `IsClosedOneFormOn`. -/
@[grind =]
theorem isClosedOneFormOn_iff {P Q : ℂ → ℝ} {U : Set ℂ} :
    IsClosedOneFormOn P Q U ↔
      (∀ z ∈ U, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z) ∧ ∀ z ∈ U, curl P Q z = 0 :=
  Iff.rfl

/-- Pointwise $\mathbb{R}$-differentiability of the first component $P$ of a closed $1$-form on
$U$. -/
theorem IsClosedOneFormOn.differentiableAt_left {P Q : ℂ → ℝ} {U : Set ℂ}
    (h : IsClosedOneFormOn P Q U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ P z := (h.1 z hz).1

/-- Pointwise $\mathbb{R}$-differentiability of the second component $Q$ of a closed $1$-form on
$U$. -/
theorem IsClosedOneFormOn.differentiableAt_right {P Q : ℂ → ℝ} {U : Set ℂ}
    (h : IsClosedOneFormOn P Q U) {z : ℂ} (hz : z ∈ U) : DifferentiableAt ℝ Q z := (h.1 z hz).2

/-- Vanishing of `curl P Q` at every point $z \in U$ for a closed planar $1$-form on $U$. -/
theorem IsClosedOneFormOn.curl_eq_zero {P Q : ℂ → ℝ} {U : Set ℂ}
    (h : IsClosedOneFormOn P Q U) {z : ℂ} (hz : z ∈ U) : curl P Q z = 0 := h.2 z hz

/-- Restriction of a closed planar $1$-form on $U$ to any subset $V \subseteq U$. -/
theorem IsClosedOneFormOn.mono {P Q : ℂ → ℝ} {U V : Set ℂ}
    (h : IsClosedOneFormOn P Q U) (hVU : V ⊆ U) : IsClosedOneFormOn P Q V :=
  ⟨fun z hz ↦ h.1 z (hVU hz), fun z hz ↦ h.2 z (hVU hz)⟩

/-- Every constant planar $1$-form $c_1\,dx + c_2\,dy$ is closed on $U \subseteq \mathbb{C}$. -/
theorem isClosedOneFormOn_const (c₁ c₂ : ℝ) (U : Set ℂ) :
    IsClosedOneFormOn (fun _ ↦ c₁) (fun _ ↦ c₂) U := by
  refine ⟨fun z _ ↦ ⟨differentiableAt_const c₁, differentiableAt_const c₂⟩, fun z _ ↦ ?_⟩
  change fderiv ℝ (fun _ : ℂ ↦ c₂) z 1 - fderiv ℝ (fun _ : ℂ ↦ c₁) z Complex.I = 0
  simp

/-- The zero planar $1$-form is closed on every set $U \subseteq \mathbb{C}$. -/
theorem isClosedOneFormOn_zero (U : Set ℂ) : IsClosedOneFormOn 0 0 U :=
  isClosedOneFormOn_const 0 0 U

/-- Sum of two closed planar $1$-forms on $U$ is closed on $U$. -/
theorem IsClosedOneFormOn.add {P₁ Q₁ P₂ Q₂ : ℂ → ℝ} {U : Set ℂ}
    (h₁ : IsClosedOneFormOn P₁ Q₁ U) (h₂ : IsClosedOneFormOn P₂ Q₂ U) :
    IsClosedOneFormOn (P₁ + P₂) (Q₁ + Q₂) U := by
  refine ⟨fun z hz ↦ ⟨(h₁.differentiableAt_left hz).add (h₂.differentiableAt_left hz),
    (h₁.differentiableAt_right hz).add (h₂.differentiableAt_right hz)⟩, fun z hz ↦ ?_⟩
  rw [curl_add (h₁.differentiableAt_left hz) (h₁.differentiableAt_right hz)
    (h₂.differentiableAt_left hz) (h₂.differentiableAt_right hz),
    h₁.curl_eq_zero hz, h₂.curl_eq_zero hz, add_zero]

/-- Constant real multiple of a closed planar $1$-form on $U$ is closed on $U$. -/
theorem IsClosedOneFormOn.const_mul {P Q : ℂ → ℝ} {U : Set ℂ}
    (h : IsClosedOneFormOn P Q U) (c : ℝ) :
    IsClosedOneFormOn (fun z ↦ c * P z) (fun z ↦ c * Q z) U := by
  refine ⟨fun z hz ↦ ⟨(h.differentiableAt_left hz).const_mul c,
    (h.differentiableAt_right hz).const_mul c⟩, fun z hz ↦ ?_⟩
  rw [curl_const_mul c (h.differentiableAt_left hz) (h.differentiableAt_right hz),
    h.curl_eq_zero hz, mul_zero]

/-- Negation of a closed planar $1$-form on $U$ is closed on $U$. -/
theorem IsClosedOneFormOn.neg {P Q : ℂ → ℝ} {U : Set ℂ} (h : IsClosedOneFormOn P Q U) :
    IsClosedOneFormOn (-P) (-Q) U := by
  have hc := h.const_mul (-1)
  have hP : (fun z ↦ -1 * P z) = -P := by ext z; simp
  have hQ : (fun z ↦ -1 * Q z) = -Q := by ext z; simp
  rwa [hP, hQ] at hc

/-- Difference of two closed planar $1$-forms on $U$ is closed on $U$. -/
theorem IsClosedOneFormOn.sub {P₁ Q₁ P₂ Q₂ : ℂ → ℝ} {U : Set ℂ}
    (h₁ : IsClosedOneFormOn P₁ Q₁ U) (h₂ : IsClosedOneFormOn P₂ Q₂ U) :
    IsClosedOneFormOn (P₁ - P₂) (Q₁ - Q₂) U := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

/-- The radial Poincaré potential centered at $z_0 \in \mathbb{C}$, integrating the planar $1$-form
`oneForm P Q` radially along the straight segment $[z_0, z]$. -/
def planarPoincarePotential (z₀ : ℂ) (P Q : ℂ → ℝ) (z : ℂ) : ℝ :=
  ∫ t in (0 : ℝ)..1, oneForm P Q (AffineMap.lineMap z₀ z t) (z - z₀)

/-- Defining formula for `planarPoincarePotential`. -/
theorem planarPoincarePotential_def (z₀ : ℂ) (P Q : ℂ → ℝ) (z : ℂ) :
    planarPoincarePotential z₀ P Q z =
      ∫ t in (0 : ℝ)..1, oneForm P Q (AffineMap.lineMap z₀ z t) (z - z₀) := by rfl

/-- The radial Poincaré potential vanishes at its star center $z_0$. -/
@[simp, grind =]
theorem planarPoincarePotential_self (z₀ : ℂ) (P Q : ℂ → ℝ) :
    planarPoincarePotential z₀ P Q z₀ = 0 := by simp [planarPoincarePotential_def]

/-- The radial Poincaré potential at $z$ depends only on the values of $P$ and $Q$ along the
segment $[z_0, z]$. -/
theorem planarPoincarePotential_congr {z₀ z : ℂ} {P₁ Q₁ P₂ Q₂ : ℂ → ℝ}
    (hP : EqOn P₁ P₂ (segment ℝ z₀ z)) (hQ : EqOn Q₁ Q₂ (segment ℝ z₀ z)) :
    planarPoincarePotential z₀ P₁ Q₁ z = planarPoincarePotential z₀ P₂ Q₂ z := by
  rw [planarPoincarePotential_def, planarPoincarePotential_def]
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  have hmem : AffineMap.lineMap z₀ z t ∈ segment ℝ z₀ z :=
    lineMap_mem_segment ℝ z₀ z (by rwa [uIcc_of_le zero_le_one] at ht)
  simp [oneForm_apply, hP hmem, hQ hmem]

/-- The radial Poincaré potential of the zero $1$-form is identically zero. -/
@[simp]
theorem planarPoincarePotential_zero (z₀ : ℂ) : planarPoincarePotential z₀ 0 0 = 0 := by
  ext z; simp [planarPoincarePotential_def, oneForm_apply]

/-- Bridge from `TauCeti.poincareHomotopy` in degree $0$ to `planarPoincarePotential`: contracting
the alternating $1$-form encoding of `oneForm P Q` from $z_0$ produces the $0$-form with constant
value `planarPoincarePotential z₀ P Q z`. -/
theorem poincareHomotopy_oneForm_eq_planarPoincarePotential (z₀ : ℂ) (P Q : ℂ → ℝ) (z : ℂ) :
    TauCeti.poincareHomotopy z₀
      (fun w ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (oneForm P Q w)) z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0) (planarPoincarePotential z₀ P Q z) := by
  let e := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℝ (Fin 0)).toContinuousLinearEquiv
  have heq : (fun t : ℝ ↦ t ^ 0 •
      (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)
        (oneForm P Q (AffineMap.lineMap z₀ z t))).curryLeft (z - z₀)) =
      fun t : ℝ ↦ e (oneForm P Q (AffineMap.lineMap z₀ z t) (z - z₀)) := by
    ext t v; simp [e, oneForm_apply]; ring
  rw [TauCeti.poincareHomotopy_apply, planarPoincarePotential_def, heq,
    intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  exact e.integral_comp_comm _

/-- Evaluating `TauCeti.poincareHomotopy` on the alternating $1$-form encoding of `oneForm P Q`
recovers `planarPoincarePotential z₀ P Q z`. -/
theorem planarPoincarePotential_eq_poincareHomotopy (z₀ : ℂ) (P Q : ℂ → ℝ) (z : ℂ)
    (v : Fin 0 → ℂ) :
    planarPoincarePotential z₀ P Q z =
      TauCeti.poincareHomotopy z₀
        (fun w ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (oneForm P Q w)) z
        v := by
  rw [poincareHomotopy_oneForm_eq_planarPoincarePotential]; simp

end Definitions

/-! ### Part 2: Fundamental theorem of line integrals along absolutely continuous curves -/

section FundamentalTheorem

/-- **Fundamental theorem of line integrals along absolutely continuous curves.**
If $P, Q : \mathbb{C} \to \mathbb{R}$ are continuous on an open set $U \subseteq \mathbb{C}$ and
admit a potential $f$ on $U$, then along every absolutely continuous curve $\gamma : \mathbb{R} \to
\mathbb{C}$ on $uIcc(a, b)$ (for arbitrary $a, b \in \mathbb{R}$) whose trace lies in $U$, the
circulation integrand `circulationFun P Q γ` is interval-integrable on $a..b$ and integrates to
$f(\gamma(b)) - f(\gamma(a))$. -/
theorem integral_circulationFun_eq_sub_of_hasPlanarPotentialOn
    {U : Set ℂ} {P Q f : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hpot : HasPlanarPotentialOn P Q f U)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (htrace : γ '' uIcc a b ⊆ U) :
    IntervalIntegrable (circulationFun P Q γ) volume a b ∧
      (∫ t in a..b, circulationFun P Q γ t) = f (γ b) - f (γ a) := by
  have hint : IntervalIntegrable (circulationFun P Q γ) volume a b :=
    hγ.intervalIntegrable_circulationFun (hP.mono htrace) (hQ.mono htrace)
  have hf_cd : ∀ z ∈ γ '' uIcc a b, ContDiffAt ℝ 1 f z := by
    intro z hz
    have hzU : z ∈ U := htrace hz
    simpa using (contDiffAt_succ_iff_hasFDerivAt (𝕜 := ℝ) (f := f) (x := z) (n := 0)).2
      ⟨oneForm P Q, ⟨U, hU.mem_nhds hzU, fun w hw ↦ hpot w hw⟩,
        contDiffAt_zero.2 ⟨U, hU.mem_nhds hzU, by
          rw [oneForm_eq_clm]
          exact (hP.smul continuousOn_const).add (hQ.smul continuousOn_const)⟩⟩
  have hfγ : AbsolutelyContinuousOnInterval (f ∘ γ) a b := hγ.comp_of_contDiffAt hf_cd
  refine ⟨hint, ?_⟩
  change (∫ t in a..b, circulationFun P Q γ t) = (f ∘ γ) b - (f ∘ γ) a
  rw [← hfγ.integral_deriv_eq_sub]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hγ.boundedVariationOn.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  have ht_uIcc : t ∈ uIcc a b := uIoc_subset_uIcc hmem
  rw [circulationFun_eq_oneForm]
  exact ((hpot (γ t) (htrace ⟨t, ht_uIcc, rfl⟩)).comp_hasDerivAt t
    (ht ht_uIcc).hasDerivAt).deriv.symm

/-- **Path independence of line integrals for exact planar $1$-forms.**
Two absolutely continuous curves in an open set $U$ with matching initial and terminal endpoints
have equal circulation integrals for any continuous exact planar $1$-form on $U$. -/
theorem integral_circulationFun_eq_of_isExactOneFormOn
    {U : Set ℂ} {P Q : ℂ → ℝ} {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hexact : IsExactOneFormOn P Q U)
    (hγ₁ : AbsolutelyContinuousOnInterval γ₁ a₁ b₁) (htr₁ : γ₁ '' uIcc a₁ b₁ ⊆ U)
    (hγ₂ : AbsolutelyContinuousOnInterval γ₂ a₂ b₂) (htr₂ : γ₂ '' uIcc a₂ b₂ ⊆ U)
    (ha : γ₁ a₁ = γ₂ a₂) (hb : γ₁ b₁ = γ₂ b₂) :
    (∫ t in a₁..b₁, circulationFun P Q γ₁ t) = ∫ t in a₂..b₂, circulationFun P Q γ₂ t := by
  obtain ⟨f, hf⟩ := hexact
  rw [(integral_circulationFun_eq_sub_of_hasPlanarPotentialOn hU hP hQ hf hγ₁ htr₁).2,
    (integral_circulationFun_eq_sub_of_hasPlanarPotentialOn hU hP hQ hf hγ₂ htr₂).2, ha, hb]

/-- **Conservative vanishing of circulation for exact planar $1$-forms.**
If $P\,dx + Q\,dy$ is continuous and exact on an open set $U \subseteq \mathbb{C}$, its circulation
around every closed absolutely continuous curve in $U$ vanishes unconditionally (with no
null-homology requirement). -/
theorem integral_circulationFun_eq_zero_of_isExactOneFormOn
    {U : Set ℂ} {P Q : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hexact : IsExactOneFormOn P Q U)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (htrace : γ '' uIcc a b ⊆ U) :
    IntervalIntegrable (circulationFun P Q γ) volume a b ∧
      (∫ t in a..b, circulationFun P Q γ t) = 0 := by
  obtain ⟨f, hf⟩ := hexact
  obtain ⟨hint, heq⟩ :=
    integral_circulationFun_eq_sub_of_hasPlanarPotentialOn hU hP hQ hf hγ htrace
  exact ⟨hint, by rw [heq, hclosed, sub_self]⟩

end FundamentalTheorem

end Green

/-- **Conservative vanishing of cycle circulation for exact planar $1$-forms.**
For any contour cycle $C$ supported in an open set $U \subseteq \mathbb{C}$ (with no null-homology
hypothesis), the weighted circulation of any continuous exact planar $1$-form on $U$ vanishes. -/
theorem Contour.Cycle.integral_circulationFun_eq_zero_of_isExactOneFormOn
    (C : Contour.Cycle) {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (htrace : Contour.Cycle.IsIn C U)
    (hP : ContinuousOn P U) (hQ : ContinuousOn Q U)
    (hexact : Green.IsExactOneFormOn P Q U) :
    (∀ γ ∈ FreeAddCommGroup.support C,
      IntervalIntegrable (circulationFun P Q γ) volume γ.a γ.b) ∧
      (∑ γ ∈ FreeAddCommGroup.support C, (FreeAddCommGroup.coeff γ C : ℝ) *
        ∫ t in γ.a..γ.b, circulationFun P Q γ t) = 0 := by
  have htr : ∀ γ ∈ FreeAddCommGroup.support C, γ '' uIcc γ.a γ.b ⊆ U := fun γ hγ z hz ↦
    (Contour.Cycle.isIn_iff.mp htrace) (Contour.Cycle.mem_trace_iff.mpr ⟨γ, hγ, hz⟩)
  refine ⟨fun γ hγ ↦
    (Green.integral_circulationFun_eq_zero_of_isExactOneFormOn hU hP hQ hexact
      γ.absolutelyContinuousOnInterval γ.source_eq_target (htr γ hγ)).1, ?_⟩
  refine Finset.sum_eq_zero fun γ hγ ↦ ?_
  rw [(Green.integral_circulationFun_eq_zero_of_isExactOneFormOn hU hP hQ hexact
    γ.absolutelyContinuousOnInterval γ.source_eq_target (htr γ hγ)).2, mul_zero]

namespace Green

/-! ### Part 3: Pointwise Schwarz symmetry (exact implies closed) and homology invariance -/

section ExactImpliesClosedAndHomology

/-- **Pointwise Schwarz symmetry for planar potentials without $C^2$.**
If $f$ is a planar potential for $P\,dx + Q\,dy$ on an open set $U \subseteq \mathbb{C}$ and $P, Q$
are pointwise $\mathbb{R}$-differentiable on $U$, then $P\,dx + Q\,dy$ is closed on $U$. No
continuity of the second derivative of $f$ is required. -/
theorem HasPlanarPotentialOn.isClosedOneFormOn
    {U : Set ℂ} {P Q f : ℂ → ℝ} (hpot : HasPlanarPotentialOn P Q f U) (hU : IsOpen U)
    (hPQ : ∀ z ∈ U, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z) :
    IsClosedOneFormOn P Q U := by
  refine ⟨hPQ, fun z hz ↦ ?_⟩
  obtain ⟨hPz, hQz⟩ := hPQ z hz
  have hf' : ∀ᶠ y in 𝓝 z, HasFDerivAt f (oneForm P Q y) y := by
    filter_upwards [hU.mem_nhds hz] with y hy using hpot y hy
  have hlin : DifferentiableAt ℝ (oneForm P Q) z := by
    rw [oneForm_eq_clm]
    exact (hPz.smul_const Complex.reCLM).add (hQz.smul_const Complex.imCLM)
  have hsymm := second_derivative_symmetric_of_eventually_of_real hf' hlin.hasFDerivAt
    (1 : ℂ) Complex.I
  let evI : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ Complex.I
  let ev1 : (ℂ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ 1
  have hQ_eq : fderiv ℝ Q z = evI.comp (fderiv ℝ (oneForm P Q) z) := by
    have hfun : Q = evI ∘ oneForm P Q := by ext y; simp [evI, oneForm_apply]
    conv_lhs => rw [hfun]
    exact (evI.hasFDerivAt.comp z hlin.hasFDerivAt).fderiv
  have hP_eq : fderiv ℝ P z = ev1.comp (fderiv ℝ (oneForm P Q) z) := by
    have hfun : P = ev1 ∘ oneForm P Q := by ext y; simp [ev1, oneForm_apply]
    conv_lhs => rw [hfun]
    exact (ev1.hasFDerivAt.comp z hlin.hasFDerivAt).fderiv
  change fderiv ℝ Q z 1 - fderiv ℝ P z Complex.I = 0
  rw [hQ_eq, hP_eq]
  simpa [evI, ev1, sub_eq_zero] using hsymm

/-- **Exact planar $1$-forms with differentiable coefficients are closed.**
If $P\,dx + Q\,dy$ is exact on an open set $U \subseteq \mathbb{C}$ and $P, Q$ are pointwise
$\mathbb{R}$-differentiable on $U$, then `IsClosedOneFormOn P Q U` holds without any $C^2$
regularity assumption. -/
theorem IsExactOneFormOn.isClosedOneFormOn
    {U : Set ℂ} {P Q : ℂ → ℝ} (hexact : IsExactOneFormOn P Q U) (hU : IsOpen U)
    (hPQ : ∀ z ∈ U, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z) :
    IsClosedOneFormOn P Q U :=
  let ⟨_, hf⟩ := hexact; hf.isClosedOneFormOn hU hPQ

/-- **Homology deformation invariance for closed $C^1$ planar $1$-forms.**
If $P, Q$ are $C^1$ on an open set $U \subseteq \mathbb{C}$ and `IsClosedOneFormOn P Q U` holds,
then any two closed absolutely continuous curves $\gamma_1$ on $uIcc(a_1, b_1)$ and $\gamma_2$ on
$uIcc(a_2, b_2)$ in $U$ (for arbitrary $a_1, b_1, a_2, b_2 \in \mathbb{R}$) having equal exterior
winding numbers outside $U$ have equal circulation integrals. -/
theorem integral_circulationFun_eq_of_windingNumber_eq
    {U : Set ℂ} {P Q : ℂ → ℝ} {γ₁ γ₂ : ℝ → ℂ} {a₁ b₁ a₂ b₂ : ℝ}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hclosed_form : IsClosedOneFormOn P Q U)
    (hγ₁ : AbsolutelyContinuousOnInterval γ₁ a₁ b₁) (hcl₁ : γ₁ a₁ = γ₁ b₁)
    (htr₁ : γ₁ '' uIcc a₁ b₁ ⊆ U)
    (hγ₂ : AbsolutelyContinuousOnInterval γ₂ a₂ b₂) (hcl₂ : γ₂ a₂ = γ₂ b₂)
    (htr₂ : γ₂ '' uIcc a₂ b₂ ⊆ U)
    (hwind : ∀ z ∉ U, Contour.windingNumber γ₁ a₁ b₁ z = Contour.windingNumber γ₂ a₂ b₂ z) :
    (∫ t in a₁..b₁, circulationFun P Q γ₁ t) = ∫ t in a₂..b₂, circulationFun P Q γ₂ t := by
  let η₁ : ℝ → ℂ := γ₁ ∘ AffineMap.lineMap a₁ b₁
  let η₂ : ℝ → ℂ := γ₂ ∘ AffineMap.lineMap a₂ b₂
  have him₁ : η₁ '' uIcc (0 : ℝ) 1 = γ₁ '' uIcc a₁ b₁ :=
    Set.image_comp_lineMap_uIcc_zero_one γ₁ a₁ b₁
  have him₂ : η₂ '' uIcc (0 : ℝ) 1 = γ₂ '' uIcc a₂ b₂ :=
    Set.image_comp_lineMap_uIcc_zero_one γ₂ a₂ b₂
  have hidx : ∀ z ∉ U, ∑ i : Fin 2,
      ((![(1 : ℤ), -1] i : ℤ) : ℂ) * Contour.windingNumber (![η₁, η₂] i) 0 1 z = 0 := by
    intro z hz
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg, one_mul,
      neg_one_mul]
    rw [Contour.windingNumber_comp_lineMap, Contour.windingNumber_comp_lineMap, hwind z hz,
      add_neg_cancel]
  have hsum := (green_ac_winding_sum (s := Finset.univ)
    (γ := ![η₁, η₂]) (a := fun _ ↦ (0 : ℝ)) (b := fun _ ↦ (1 : ℝ)) (w := ![(1 : ℤ), -1])
    (fun _ _ ↦ zero_lt_one)
    (fun i _ ↦ by
      fin_cases i <;>
        [exact absolutelyContinuousOnInterval_comp_lineMap_iff.2 hγ₁;
         exact absolutelyContinuousOnInterval_comp_lineMap_iff.2 hγ₂])
    (fun i _ ↦ by fin_cases i <;> simpa [η₁, η₂, Function.comp_apply] using (by assumption))
    hU
    (fun i _ ↦ by
      fin_cases i
      · change η₁ '' uIcc (0 : ℝ) 1 ⊆ U; rw [him₁]; exact htr₁
      · change η₂ '' uIcc (0 : ℝ) 1 ⊆ U; rw [him₂]; exact htr₂)
    hP hQ hidx).2.2
  have hrhs : (∫ z in U, (∑ i : Fin 2, ((![(1 : ℤ), -1] i : ℤ) : ℝ) *
      windingWeight (![η₁, η₂] i) 0 1 z) * curl P Q z) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by rw [hclosed_form.curl_eq_zero hz, mul_zero]
  rw [hrhs, Fin.sum_univ_two] at hsum
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one, Int.cast_neg, one_mul,
    neg_one_mul, η₁, η₂, integral_circulationFun_comp_lineMap] at hsum
  linarith

/-- **Null-homologous vanishing for closed $C^1$ planar $1$-forms.**
If $P, Q$ are $C^1$ on an open set $U \subseteq \mathbb{C}$ and `IsClosedOneFormOn P Q U` holds,
then the circulation of $P\,dx + Q\,dy$ along every closed absolutely continuous curve $\gamma$ in
$U$ whose exterior winding number vanishes outside $U$ is zero (for all $a, b \in \mathbb{R}$). -/
theorem integral_circulationFun_eq_zero_of_isClosedOneFormOn
    {U : Set ℂ} {P Q : ℂ → ℝ} {γ : ℝ → ℂ} {a b : ℝ}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hclosed_form : IsClosedOneFormOn P Q U)
    (hγ : AbsolutelyContinuousOnInterval γ a b) (hclosed : γ a = γ b)
    (htrace : γ '' uIcc a b ⊆ U)
    (hindex : ∀ z ∉ U, Contour.windingNumber γ a b z = 0) :
    IntervalIntegrable (circulationFun P Q γ) volume a b ∧
      (∫ t in a..b, circulationFun P Q γ t) = 0 := by
  refine ⟨hγ.intervalIntegrable_circulationFun
      (hP.continuousOn.mono htrace) (hQ.continuousOn.mono htrace), ?_⟩
  have hconst_tr : (fun _ : ℝ ↦ γ a) '' uIcc (0 : ℝ) 0 ⊆ U := by
    rintro _ ⟨_, -, rfl⟩; exact htrace ⟨a, left_mem_uIcc, rfl⟩
  have heq := integral_circulationFun_eq_of_windingNumber_eq hU hP hQ hclosed_form
    hγ hclosed htrace
    ((LipschitzWith.const (γ a)).lipschitzOnWith.absolutelyContinuousOnInterval) rfl hconst_tr
    (fun z hz ↦ by rw [hindex z hz, Contour.windingNumber_same])
  simpa using heq

end ExactImpliesClosedAndHomology

end Green

/-- **Homology invariance of contour-cycle circulation for closed $C^1$ planar $1$-forms.**
Two contour cycles $C_1, C_2$ supported in an open set $U \subseteq \mathbb{C}$ with equal cycle
winding numbers outside $U$ have equal circulations for any closed $C^1$ planar $1$-form on $U$. -/
theorem Contour.Cycle.circulation_eq_of_windingNumber_eq
    (C₁ C₂ : Contour.Cycle) {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (htr₁ : Contour.Cycle.IsIn C₁ U) (htr₂ : Contour.Cycle.IsIn C₂ U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hclosed_form : Green.IsClosedOneFormOn P Q U)
    (hwind : ∀ z ∉ U, Contour.Cycle.windingNumber z C₁ = Contour.Cycle.windingNumber z C₂) :
    (∑ γ ∈ FreeAddCommGroup.support C₁, (FreeAddCommGroup.coeff γ C₁ : ℝ) *
        ∫ t in γ.a..γ.b, circulationFun P Q γ t) =
      ∑ γ ∈ FreeAddCommGroup.support C₂, (FreeAddCommGroup.coeff γ C₂ : ℝ) *
        ∫ t in γ.a..γ.b, circulationFun P Q γ t := by
  let circ : Contour.Cycle →+ ℝ :=
    FreeAddCommGroup.lift fun γ : Contour.AbsolutelyContinuousClosedCurve ↦
      ∫ t in γ.a..γ.b, circulationFun P Q γ t
  have hcirc_eq : ∀ D : Contour.Cycle,
      circ D = ∑ γ ∈ FreeAddCommGroup.support D,
        (FreeAddCommGroup.coeff γ D : ℝ) * ∫ t in γ.a..γ.b, circulationFun P Q γ t := by
    intro D; conv_lhs => rw [FreeAddCommGroup.eq_sum_support_coeff_smul_of D]
    simp [circ, ← Int.cast_smul_eq_zsmul ℝ]
  rw [← hcirc_eq C₁, ← hcirc_eq C₂, ← sub_eq_zero, ← map_sub, hcirc_eq (C₁ - C₂)]
  have htr_sub : Contour.Cycle.IsIn (C₁ - C₂) U :=
    sub_eq_add_neg C₁ C₂ ▸ htr₁.add (Contour.Cycle.isIn_neg_iff.mpr htr₂)
  have hnull_sub : Contour.Cycle.IsNullHomologous (C₁ - C₂) U :=
    Contour.Cycle.isNullHomologous_iff.mpr fun z hz ↦ by rw [map_sub, hwind z hz, sub_self]
  rw [(Contour.Cycle.green_winding (C₁ - C₂) hU htr_sub hP hQ hnull_sub).2.2]
  exact setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
    rw [hclosed_form.curl_eq_zero hz, mul_zero]

/-! ### Part 4: Morera converse and star-convex Poincaré TFAE -/

section StarConvexPoincare

namespace Green

/-- **Morera-type converse from circle circulations on open sets.**
If $P, Q$ are $C^1$ on an open set $U \subseteq \mathbb{C}$ and the circulation of $P\,dx + Q\,dy$
vanishes around every positively oriented circle `circleMap z₁ r` whose closed disc lies in $U$,
then `IsClosedOneFormOn P Q U` holds. -/
theorem isClosedOneFormOn_of_forall_circleMap_circulation_eq_zero
    {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hcirc : ∀ z₁ ∈ U, ∀ r > 0, closedBall z₁ r ⊆ U →
      (∫ t in (0 : ℝ)..(2 * Real.pi), circulationFun P Q (circleMap z₁ r) t) = 0) :
    IsClosedOneFormOn P Q U := by
  have hPQ_diff : ∀ z ∈ U, DifferentiableAt ℝ P z ∧ DifferentiableAt ℝ Q z := fun z hz ↦
    ⟨((hP z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero,
      ((hQ z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero⟩
  have hcurl_cont : ContinuousOn (curl P Q) U := by
    have hQ' : ContinuousOn (fun z ↦ fderiv ℝ Q z 1) U :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℂ)).continuous.comp_continuousOn
        (hQ.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl)).congr fun z hz ↦ by
        simp [fderivWithin_of_isOpen hU hz]
    have hP' : ContinuousOn (fun z ↦ fderiv ℝ P z Complex.I) U :=
      ((ContinuousLinearMap.apply ℝ ℝ Complex.I).continuous.comp_continuousOn
        (hP.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl)).congr fun z hz ↦ by
        simp [fderivWithin_of_isOpen hU hz]
    exact hQ'.sub hP'
  refine ⟨hPQ_diff, fun z₁ hz₁ ↦ ?_⟩
  have h_ball_int : ∀ r > 0, closedBall z₁ r ⊆ U → (∫ z in ball z₁ r, curl P Q z) = 0 := by
    intro r hr hcb_U
    have htr : circleMap z₁ r '' uIcc 0 (2 * Real.pi) ⊆ U := by
      rintro _ ⟨θ, -, rfl⟩; exact hcb_U (circleMap_mem_closedBall z₁ hr.le θ)
    have hidx : ∀ z ∉ U, Contour.windingNumber (circleMap z₁ r) 0 (2 * Real.pi) z = 0 :=
      fun z hz ↦ Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le
        (not_le.mp fun hle ↦ hz (hcb_U (mem_closedBall.mpr hle)))
    have hgreen := green_ac_winding (by positivity : (0 : ℝ) < 2 * Real.pi)
      (absolutelyContinuousOnInterval_circleMap z₁ r 0 (2 * Real.pi))
      (by simpa using (periodic_circleMap z₁ r 0).symm) hU htr hP hQ hidx
    have hae_sph : ∀ᵐ z ∂volume, z ∉ sphere z₁ r :=
      measure_eq_zero_iff_ae_notMem.1 (Measure.addHaar_sphere volume z₁ r)
    have hae_eq : (fun z ↦ windingWeight (circleMap z₁ r) 0 (2 * Real.pi) z * curl P Q z)
        =ᵐ[volume.restrict U] (ball z₁ r).indicator (curl P Q) := by
      filter_upwards [ae_restrict_of_ae hae_sph] with z hnot_sph
      by_cases hzb : z ∈ ball z₁ r
      · have hnot_tr : z ∉ circleMap z₁ r '' uIcc 0 (2 * Real.pi) := by
          rintro ⟨θ, -, rfl⟩; exact circleMap_notMem_ball z₁ r θ hzb
        rw [indicator_of_mem hzb, windingWeight_eq_of_notMem hnot_tr,
          Contour.windingNumber_circleMap_eq_one_of_dist_lt (mem_ball.mp hzb),
          Complex.one_re, one_mul]
      · rw [indicator_of_notMem hzb]
        have hgt : r < dist z z₁ := lt_of_le_of_ne (not_lt.mp (mt mem_ball.mpr hzb))
          (fun heq ↦ hnot_sph (mem_sphere.mpr heq.symm))
        have hnot_tr : z ∉ circleMap z₁ r '' uIcc 0 (2 * Real.pi) := by
          rintro ⟨θ, -, rfl⟩; exact hnot_sph (circleMap_mem_sphere z₁ hr.le θ)
        rw [windingWeight_eq_of_notMem hnot_tr,
          Contour.windingNumber_circleMap_eq_zero_of_lt_dist hr.le hgt, Complex.zero_re, zero_mul]
    have hint_eq : (∫ z in U, windingWeight (circleMap z₁ r) 0 (2 * Real.pi) z * curl P Q z) =
        ∫ z in ball z₁ r, curl P Q z := by
      rw [integral_congr_ae hae_eq, setIntegral_indicator measurableSet_ball,
        inter_eq_self_of_subset_right (ball_subset_closedBall.trans hcb_U)]
    rw [← hint_eq, ← hgreen.2.2]
    exact hcirc z₁ hz₁ r hr hcb_U
  by_contra hne
  have hpos_abs : 0 < |curl P Q z₁| / 2 := by positivity
  have hcont_at : ContinuousAt (curl P Q) z₁ := (hcurl_cont z₁ hz₁).continuousAt (hU.mem_nhds hz₁)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Metric.tendsto_nhds.mp hcont_at (|curl P Q z₁| / 2) hpos_abs).and (hU.mem_nhds hz₁))
  let r : ℝ := ε / 2
  have hr : 0 < r := half_pos hε
  have hcb_sub : closedBall z₁ r ⊆ ball z₁ ε := closedBall_subset_ball (half_lt_self hε)
  have hcb_U : closedBall z₁ r ⊆ U := fun z hz ↦ (hball z (hcb_sub hz)).2
  have hint_c : IntegrableOn (curl P Q) (ball z₁ r) :=
    ((hcurl_cont.mono hcb_U).integrableOn_compact (isCompact_closedBall z₁ r)).mono_set
      ball_subset_closedBall
  have hconst_int : IntegrableOn (fun _ : ℂ ↦ curl P Q z₁ / 2) (ball z₁ r) :=
    integrableOn_const (hs := isBounded_ball.measure_lt_top.ne)
  have hvol : 0 < volume.real (ball z₁ r) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos volume z₁ hr).ne' isBounded_ball.measure_lt_top.ne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hle : (∫ z in ball z₁ r, curl P Q z) ≤ ∫ _ in ball z₁ r, (curl P Q z₁ / 2) := by
      refine setIntegral_mono_on hint_c hconst_int measurableSet_ball fun z hz ↦ ?_
      have hd := Real.dist_eq (curl P Q z) (curl P Q z₁) ▸
        (hball z (ball_subset_closedBall.trans hcb_sub hz)).1
      rw [abs_of_neg hneg] at hd; linarith [abs_lt.mp hd]
    rw [h_ball_int r hr hcb_U, setIntegral_const, smul_eq_mul] at hle; nlinarith
  · have hge : (∫ _ in ball z₁ r, (curl P Q z₁ / 2)) ≤ ∫ z in ball z₁ r, curl P Q z := by
      refine setIntegral_mono_on hconst_int hint_c measurableSet_ball fun z hz ↦ ?_
      have hd := Real.dist_eq (curl P Q z) (curl P Q z₁) ▸
        (hball z (ball_subset_closedBall.trans hcb_sub hz)).1
      rw [abs_of_pos hpos] at hd; linarith [abs_lt.mp hd]
    rw [h_ball_int r hr hcb_U, setIntegral_const, smul_eq_mul] at hge; nlinarith

/-- **Morera-type converse from closed absolutely continuous curves on open sets.**
If $P, Q$ are $C^1$ on an open set $U \subseteq \mathbb{C}$ and every closed absolutely continuous
curve in $U$ on a nondegenerate interval $a < b$ has zero circulation, then
`IsClosedOneFormOn P Q U` holds. -/
theorem isClosedOneFormOn_of_forall_closed_ac_eq_zero
    {U : Set ℂ} {P Q : ℂ → ℝ}
    (hU : IsOpen U) (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hzero : ∀ (γ : ℝ → ℂ) (a b : ℝ), a < b →
      AbsolutelyContinuousOnInterval γ a b → γ a = γ b → γ '' uIcc a b ⊆ U →
      (∫ t in a..b, circulationFun P Q γ t) = 0) :
    IsClosedOneFormOn P Q U := by
  refine isClosedOneFormOn_of_forall_circleMap_circulation_eq_zero hU hP hQ
    fun z₁ _ r hr hcb_U ↦ hzero (circleMap z₁ r) 0 (2 * Real.pi) (by positivity)
      (absolutelyContinuousOnInterval_circleMap z₁ r 0 (2 * Real.pi))
      (by simpa using (periodic_circleMap z₁ r 0).symm) ?_
  rintro _ ⟨θ, -, rfl⟩; exact hcb_U (circleMap_mem_closedBall z₁ hr.le θ)

end Green

/-- **Planar Poincaré lemma on open star-convex sets.**
On an open set $U \subseteq \mathbb{C}$ star-convex with respect to $z_0$ (including
$U = \emptyset$), every closed $C^1$ planar $1$-form $P\,dx + Q\,dy$ admits
`Green.planarPoincarePotential z₀ P Q` as an explicit potential on $U$. -/
theorem StarConvex.hasPlanarPotentialOn_planarPoincarePotential
    {z₀ : ℂ} {U : Set ℂ} {P Q : ℂ → ℝ}
    (hs : StarConvex ℝ z₀ U) (hU : IsOpen U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U)
    (hclosed_form : Green.IsClosedOneFormOn P Q U) :
    Green.HasPlanarPotentialOn P Q (Green.planarPoincarePotential z₀ P Q) U := by
  intro z hz
  let α : ℂ → ℂ [⋀^Fin 1]→L[ℝ] ℝ :=
    fun w ↦ ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1) (oneForm P Q w)
  let e0 := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ ℂ ℝ (Fin 0)).toContinuousLinearEquiv
  let e1 := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := ℂ) (F := ℝ)
    (0 : Fin 1)).toContinuousLinearEquiv
  have hα_cd : ContDiffOn ℝ 1 α U := by
    have hlin : ContDiffOn ℝ 1 (oneForm P Q) U := by
      rw [oneForm_eq_clm]; exact (hP.smul contDiffOn_const).add (hQ.smul contDiffOn_const)
    exact e1.contDiff.comp_contDiffOn hlin
  have hclosed_α : ∀ y ∈ U, extDeriv α y = 0 := by
    intro y hy
    have hαy : DifferentiableAt ℝ α y := by
      have hlin : DifferentiableAt ℝ (oneForm P Q) y := by
        rw [oneForm_eq_clm]
        exact ((hclosed_form.differentiableAt_left hy).smul_const Complex.reCLM).add
          ((hclosed_form.differentiableAt_right hy).smul_const Complex.imCLM)
      exact e1.differentiableAt.comp y hlin
    rw [← ContinuousAlternatingMap.map_basis_eq_zero_iff (extDeriv α y) Complex.basisOneI,
      Complex.coe_basisOneI, TauCeti.extDeriv_apply_pair_of_differentiableAt hαy]
    have hQ1 : (fun w ↦ α w fun _ ↦ Complex.I) = Q := by ext w; simp [α, oneForm_apply]
    have hP1 : (fun w ↦ α w fun _ ↦ (1 : ℂ)) = P := by ext w; simp [α, oneForm_apply]
    rw [hQ1, hP1]; exact hclosed_form.curl_eq_zero hy
  have hpoinc_eq :
      TauCeti.poincareHomotopy z₀ α = fun w ↦ e0 (Green.planarPoincarePotential z₀ P Q w) :=
    funext (Green.poincareHomotopy_oneForm_eq_planarPoincarePotential z₀ P Q)
  have hdiff_pot : DifferentiableAt ℝ (Green.planarPoincarePotential z₀ P Q) z := by
    have hK_cd : ContDiffOn ℝ (1 : ℕ∞) (TauCeti.poincareHomotopy z₀ α) U :=
      hs.contDiffOn_poincareHomotopy hU hα_cd
    have hK_diff : DifferentiableAt ℝ (TauCeti.poincareHomotopy z₀ α) z :=
      ((hK_cd z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero
    simpa [Function.comp_def, hpoinc_eq] using e0.symm.differentiableAt.comp z hK_diff
  have hd : extDeriv (TauCeti.poincareHomotopy z₀ α) z = α z :=
    hs.extDeriv_poincareHomotopy hU hα_cd hclosed_α hz
  rw [hpoinc_eq] at hd
  change extDeriv (fun w ↦ ContinuousAlternatingMap.constOfIsEmpty ℝ ℂ (Fin 0)
    (Green.planarPoincarePotential z₀ P Q w)) z = α z at hd
  rw [extDeriv_constOfIsEmpty] at hd
  have hfderiv : fderiv ℝ (Green.planarPoincarePotential z₀ P Q) z = oneForm P Q z :=
    (ContinuousAlternatingMap.ofSubsingleton ℝ ℂ ℝ (0 : Fin 1)).injective hd
  exact hfderiv ▸ hdiff_pot.hasFDerivAt

/-- **Four-way Star-Convex Poincaré Equivalence (`List.TFAE`).**
On an open set $U \subseteq \mathbb{C}$ star-convex with respect to $z_0$, for any $C^1$ planar
field $P, Q : \mathbb{C} \to \mathbb{R}$ on $U$, the following four conditions are equivalent:
1. `Green.IsClosedOneFormOn P Q U` ($P\,dx + Q\,dy$ is closed on $U$);
2. `Green.HasPlanarPotentialOn P Q (Green.planarPoincarePotential z₀ P Q) U` (the radial Poincaré
   integral is a potential on $U$);
3. `Green.IsExactOneFormOn P Q U` ($P\,dx + Q\,dy$ admits a potential on $U$);
4. every closed absolutely continuous curve $\gamma$ on $uIcc(a, b)$ ($a < b$) with trace in $U$
   has zero circulation. -/
theorem StarConvex.closed_exact_conservative_tfae
    {z₀ : ℂ} {U : Set ℂ} {P Q : ℂ → ℝ}
    (hs : StarConvex ℝ z₀ U) (hU : IsOpen U)
    (hP : ContDiffOn ℝ 1 P U) (hQ : ContDiffOn ℝ 1 Q U) :
    List.TFAE [
      Green.IsClosedOneFormOn P Q U,
      Green.HasPlanarPotentialOn P Q (Green.planarPoincarePotential z₀ P Q) U,
      Green.IsExactOneFormOn P Q U,
      ∀ (γ : ℝ → ℂ) (a b : ℝ), a < b →
        AbsolutelyContinuousOnInterval γ a b → γ a = γ b → γ '' uIcc a b ⊆ U →
        (∫ t in a..b, circulationFun P Q γ t) = 0] := by
  tfae_have 1 → 2 := StarConvex.hasPlanarPotentialOn_planarPoincarePotential hs hU hP hQ
  tfae_have 2 → 3 := fun hpot ↦ ⟨Green.planarPoincarePotential z₀ P Q, hpot⟩
  tfae_have 3 → 4 := fun hexact γ a b _ hγ hcl htr ↦
    (Green.integral_circulationFun_eq_zero_of_isExactOneFormOn hU hP.continuousOn hQ.continuousOn
      hexact hγ hcl htr).2
  tfae_have 4 → 1 := Green.isClosedOneFormOn_of_forall_closed_ac_eq_zero hU hP hQ
  tfae_finish

end StarConvexPoincare

namespace Green

/-! ### Part 5: Punctured-plane angular 1-form non-exactness and non-vacuity witnesses -/

section AngularFormAndWitnesses

/-- Horizontal component $P(x + iy) = -y / (x^2 + y^2)$ of the punctured-plane angular $1$-form
$d\theta$. At $z = 0$ it takes the value $0$. -/
def angularP (z : ℂ) : ℝ := -z.im / Complex.normSq z

/-- Vertical component $Q(x + iy) = x / (x^2 + y^2)$ of the punctured-plane angular $1$-form
$d\theta$. At $z = 0$ it takes the value $0$. -/
def angularQ (z : ℂ) : ℝ := z.re / Complex.normSq z

/-- Evaluation formula for `angularP`. -/
@[simp, grind =]
theorem angularP_apply (z : ℂ) : angularP z = -z.im / Complex.normSq z := by rfl

/-- Evaluation formula for `angularQ`. -/
@[simp, grind =]
theorem angularQ_apply (z : ℂ) : angularQ z = z.re / Complex.normSq z := by rfl

/-- Value of `angularP` at the origin $0 \in \mathbb{C}$. -/
theorem angularP_zero : angularP 0 = 0 := by simp

/-- Value of `angularQ` at the origin $0 \in \mathbb{C}$. -/
theorem angularQ_zero : angularQ 0 = 0 := by simp

private lemma angularP_eq_im_inv (z : ℂ) : angularP z = (z⁻¹).im := by
  rw [angularP_apply, Complex.inv_im]

private lemma angularQ_eq_re_inv (z : ℂ) : angularQ z = (z⁻¹).re := by
  rw [angularQ_apply, Complex.inv_re]

/-- The horizontal component `angularP` is $C^n$ (in particular $C^\infty$) on the punctured plane
$\mathbb{C} \setminus \{0\}$. -/
theorem contDiffOn_angularP {n : WithTop ℕ∞} : ContDiffOn ℝ n angularP {0}ᶜ := by
  have heq : angularP = Complex.imCLM ∘ Inv.inv := funext angularP_eq_im_inv
  rw [heq]; exact Complex.imCLM.contDiff.comp_contDiffOn ((contDiffOn_inv ℂ).restrict_scalars ℝ)

/-- The vertical component `angularQ` is $C^n$ (in particular $C^\infty$) on the punctured plane
$\mathbb{C} \setminus \{0\}$. -/
theorem contDiffOn_angularQ {n : WithTop ℕ∞} : ContDiffOn ℝ n angularQ {0}ᶜ := by
  have heq : angularQ = Complex.reCLM ∘ Inv.inv := funext angularQ_eq_re_inv
  rw [heq]; exact Complex.reCLM.contDiff.comp_contDiffOn ((contDiffOn_inv ℂ).restrict_scalars ℝ)

/-- The angular $1$-form `angularP dx + angularQ dy` is differentiably closed on the punctured
plane $\mathbb{C} \setminus \{0\}$ (as the imaginary and real parts of the holomorphic Cauchy kernel
$z^{-1}$). -/
theorem isClosedOneFormOn_angular : IsClosedOneFormOn angularP angularQ {0}ᶜ := by
  have hU : IsOpen ({0}ᶜ : Set ℂ) := isOpen_compl_singleton
  refine ⟨fun z hz ↦
    ⟨((contDiffOn_angularP (n := 1) z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero,
      ((contDiffOn_angularQ (n := 1) z hz).contDiffAt
        (hU.mem_nhds hz)).differentiableAt one_ne_zero⟩,
    fun z hz ↦ ?_⟩
  have hfderiv : HasFDerivAt (Inv.inv : ℂ → ℂ)
      ((ContinuousLinearMap.id ℂ ℂ).smulRight (-(z ^ 2)⁻¹) |>.restrictScalars ℝ) z :=
    (hasDerivAt_inv (mem_compl_singleton_iff.mp hz)).hasFDerivAt.restrictScalars ℝ
  have hQ : HasFDerivAt angularQ
      (Complex.reCLM.comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (-(z ^ 2)⁻¹) |>.restrictScalars ℝ)) z :=
    (funext angularQ_eq_re_inv : angularQ = Complex.reCLM ∘ Inv.inv) ▸
      Complex.reCLM.hasFDerivAt.comp z hfderiv
  have hP : HasFDerivAt angularP
      (Complex.imCLM.comp
        ((ContinuousLinearMap.id ℂ ℂ).smulRight (-(z ^ 2)⁻¹) |>.restrictScalars ℝ)) z :=
    (funext angularP_eq_im_inv : angularP = Complex.imCLM ∘ Inv.inv) ▸
      Complex.imCLM.hasFDerivAt.comp z hfderiv
  change fderiv ℝ angularQ z 1 - fderiv ℝ angularP z Complex.I = 0
  rw [hQ.fderiv, hP.fderiv]; simp

/-- Around every circle `circleMap 0 R` of positive radius $R > 0$, the circulation of the angular
$1$-form over $[0, 2\pi]$ equals $2\pi$. -/
theorem integral_circulationFun_angular_circleMap {R : ℝ} (hR : 0 < R) :
    (∫ t in (0 : ℝ)..(2 * Real.pi), circulationFun angularP angularQ (circleMap 0 R) t) =
      2 * Real.pi := by
  have hint : ∀ t : ℝ, circulationFun angularP angularQ (circleMap 0 R) t = 1 := by
    intro t
    rw [circulationFun_eq_oneForm, oneForm_apply, deriv_circleMap, angularP_eq_im_inv,
      angularQ_eq_re_inv]
    set w := circleMap 0 R t
    have hw : w ≠ 0 := circleMap_ne_center hR.ne'
    have him : w⁻¹.im * (w * Complex.I).re + w⁻¹.re * (w * Complex.I).im =
        (w⁻¹ * (w * Complex.I)).im := by
      rw [add_comm, ← Complex.mul_im]
    rw [him, inv_mul_cancel_left₀ hw, Complex.I_im]
  simp_rw [hint]; simp

/-- **Topological obstruction to exactness on the punctured plane.**
Although `angularP dx + angularQ dy` is smooth and closed on $\mathbb{C} \setminus \{0\}$, it is
not exact on $\mathbb{C} \setminus \{0\}$ because its circulation around the unit circle is
$2\pi \ne 0$. -/
theorem not_isExactOneFormOn_angular : ¬ IsExactOneFormOn angularP angularQ {0}ᶜ := by
  intro hexact
  have htr : circleMap 0 1 '' uIcc 0 (2 * Real.pi) ⊆ ({0}ᶜ : Set ℂ) := by
    rintro _ ⟨θ, -, rfl⟩; exact mem_compl_singleton_iff.mpr (circleMap_ne_center one_ne_zero)
  have hzero := (integral_circulationFun_eq_zero_of_isExactOneFormOn isOpen_compl_singleton
    (contDiffOn_angularP (n := 0)).continuousOn (contDiffOn_angularQ (n := 0)).continuousOn
    hexact (absolutelyContinuousOnInterval_circleMap 0 1 0 (2 * Real.pi))
    (by simpa using (periodic_circleMap 0 1 0).symm) htr).2
  rw [integral_circulationFun_angular_circleMap zero_lt_one] at hzero
  linarith [Real.pi_pos]

/-- Positive non-vacuity witness on $\mathbb{C}$: the nontrivial $1$-form $dx$ (`P = 1`, `Q = 0`)
admits `Complex.re` as a global planar potential on `Set.univ`. -/
theorem exists_hasPlanarPotentialOn_univ :
    ∃ P Q f : ℂ → ℝ, P ≠ 0 ∧ HasPlanarPotentialOn P Q f univ := by
  refine ⟨fun _ ↦ 1, 0, Complex.re, fun h0 ↦ one_ne_zero (congrFun h0 0), fun z _ ↦ ?_⟩
  have heq : oneForm (fun _ : ℂ ↦ (1 : ℝ)) 0 z = Complex.reCLM := by ext v; simp [oneForm_apply]
  rw [heq]; exact Complex.reCLM.hasFDerivAt

/-- Negative non-vacuity witness on $\mathbb{C} \setminus \{0\}$: no function $f : \mathbb{C} \to
\mathbb{R}$ is a planar potential for the angular $1$-form on `{0}ᶜ`. -/
theorem exists_not_hasPlanarPotentialOn :
    ∃ (P Q : ℂ → ℝ) (U : Set ℂ), U.Nonempty ∧ ∀ f : ℂ → ℝ, ¬ HasPlanarPotentialOn P Q f U :=
  ⟨angularP, angularQ, {0}ᶜ, ⟨1, mem_compl_singleton_iff.mpr one_ne_zero⟩,
    fun f hf ↦ not_isExactOneFormOn_angular ⟨f, hf⟩⟩

/-- Positive non-vacuity witness for `IsExactOneFormOn` on `Set.univ : Set ℂ`. -/
theorem exists_isExactOneFormOn_univ : ∃ P Q : ℂ → ℝ, P ≠ 0 ∧ IsExactOneFormOn P Q univ :=
  let ⟨P, Q, f, hP, hf⟩ := exists_hasPlanarPotentialOn_univ; ⟨P, Q, hP, f, hf⟩

/-- Negative non-vacuity witness for `IsExactOneFormOn`: a smooth closed $1$-form on `{0}ᶜ` that
fails to be exact. -/
theorem exists_isClosedOneFormOn_and_not_isExactOneFormOn :
    ∃ (P Q : ℂ → ℝ) (U : Set ℂ),
      IsOpen U ∧ U.Nonempty ∧ IsClosedOneFormOn P Q U ∧ ¬ IsExactOneFormOn P Q U :=
  ⟨angularP, angularQ, {0}ᶜ, isOpen_compl_singleton,
    ⟨1, mem_compl_singleton_iff.mpr one_ne_zero⟩,
    isClosedOneFormOn_angular, not_isExactOneFormOn_angular⟩

/-- Negative non-vacuity witness for `IsClosedOneFormOn` on `Set.univ : Set ℂ`: the smooth area
$1$-form $0\,dx + x\,dy$ has constant curl $1 \ne 0$, hence is not closed on `Set.univ`. -/
theorem exists_not_isClosedOneFormOn_univ :
    ∃ P Q : ℂ → ℝ, ContDiff ℝ ∞ P ∧ ContDiff ℝ ∞ Q ∧ ¬ IsClosedOneFormOn P Q univ := by
  refine ⟨0, Complex.re, contDiff_const, Complex.reCLM.contDiff, fun hcl ↦ ?_⟩
  have h0 := hcl.curl_eq_zero (mem_univ (0 : ℂ))
  have hc : curl (0 : ℂ → ℝ) Complex.re 0 = 1 := by
    change fderiv ℝ (Complex.reCLM : ℂ → ℝ) 0 1 - fderiv ℝ (fun _ : ℂ ↦ (0 : ℝ)) 0 Complex.I = 1
    simp
  linarith

end AngularFormAndWitnesses

end Green

end PaperLib

end
