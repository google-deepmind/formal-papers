/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.HopfRinow
public import PaperLib.Geometry.Metric.MorseStability
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Complex.Conformal.Poincare.Geodesic

/-!
# The Kobayashi Pseudodistance on Domains in Complex Banach Spaces

This module develops the intrinsic Kobayashi pseudodistance on subsets of complex normed and
Banach spaces entirely under standard Lean axioms (zero custom axioms or megatheorems):

1. **Holomorphic discs, the Lempert function, and Kobayashi analytic chains**:
   `Complex.IsHolomorphicDisc`, `Complex.lempertDistOn` (with hyperbolic-distance equivalence
   `Complex.lempertDistOn_eq_sInf_hyperbolicDist`), `Complex.KobayashiStep`,
   `Complex.KobayashiChain`, and `Complex.kobayashiDistOn`.
2. **Pseudometric axioms, Schwarz–Pick contraction, and unit-disc evaluation**:
   nonnegativity, reflexivity, symmetry via `unitDiscMoebiusFormula`, triangle inequality,
   $k_D \le \delta_D$, holomorphic contraction (`Complex.kobayashiDistOn_map_le`), and exact
   unit-disc evaluation `Complex.kobayashiDistOn_unitDisc`.
3. **Ball comparison, metric space structure, and norm-topology equivalence**:
   local upper bound (`Complex.kobayashiDistOn_le_artanh_div`), Hahn–Banach global lower bound
   (`Complex.artanh_div_le_kobayashiDistOn`), and `Complex.KobayashiDomain D` with its
   `MetricSpace` and homeomorphism `Complex.KobayashiDomain.homeomorphSubtype`.
4. **Condition (C) (convex-combination distance contraction)**:
   standard Lean axioms chain-refinement proof of `Complex.kobayashiDistOn_convex_comb_le` on any
   convex open
   domain $D \subseteq V$.
5. **Boundary divergence and completeness on bounded convex domains**:
   `Complex.tendsto_kobayashiDistOn_atTop_of_mem_frontier` via geometric Hahn–Banach and
   complexification, yielding `Complex.KobayashiDomain.completeSpace` when `[CompleteSpace V]`.
6. **$(1, \varepsilon)$-quasi-geodesics, length-space property, and geodesicity**:
   unit-speed piecewise radial curves yield `Complex.KobayashiDomain.exists_isQuasiGeodesic`,
   `Complex.KobayashiDomain.isLengthSpace`, and for `[FiniteDimensional ℂ V]`,
   `Complex.KobayashiDomain.properSpace` and `Complex.KobayashiDomain.isGeodesicSpace`.
7. **Nontrivial positive and negative witnesses**:
   `Complex.kobayashiDistOn_unitDisc_zero_half` and `Complex.kobayashiDistOn_univ_zero_one`.

## Main declarations

- `Complex.IsHolomorphicDisc`, `Complex.lempertDistOn`,
  `Complex.lempertDistOn_eq_sInf_hyperbolicDist`, `Complex.KobayashiStep`,
  `Complex.KobayashiChain`, `Complex.kobayashiDistOn`.
- `Complex.kobayashiDistOn_nonneg`, `Complex.kobayashiDistOn_self`,
  `Complex.kobayashiDistOn_comm`, `Complex.kobayashiDistOn_triangle`,
  `Complex.kobayashiDistOn_le_lempertDistOn`, `Complex.kobayashiDistOn_map_le`,
  `Complex.kobayashiDistOn_unitDisc`.
- `Complex.kobayashiDistOn_le_artanh_div`, `Complex.artanh_div_le_kobayashiDistOn`,
  `Complex.KobayashiDomain`, `Complex.KobayashiDomain.metricSpace`,
  `Complex.KobayashiDomain.homeomorphSubtype`.
- `Complex.kobayashiDistOn_convex_comb_le`.
- `Complex.tendsto_kobayashiDistOn_atTop_of_mem_frontier`,
  `Complex.KobayashiDomain.completeSpace`.
- `Complex.KobayashiDomain.exists_isQuasiGeodesic`, `Complex.KobayashiDomain.isLengthSpace`,
  `Complex.KobayashiDomain.properSpace`, `Complex.KobayashiDomain.isGeodesicSpace`.
- `Complex.kobayashiDistOn_unitDisc_zero_half`, `Complex.kobayashiDistOn_univ_zero_one`.

## References

* Aleksandra Huczek, Andrzej Wiśnicki, *Wolff-Denjoy theorems in geodesic spaces*,
  arXiv:2105.05509 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Metric Set Topology
open scoped ComplexConjugate

namespace Complex

/-! ### 1. Holomorphic Discs, Lempert Function, and Kobayashi Analytic Chains -/

section KobayashiDomainCarrier

variable {V : Type*}

/-- Type synonym wrapping `{x : V // x ∈ D}` to carry the Kobayashi metric space structure without
conflicting with the ambient norm subspace metric on `{x : V // x ∈ D}`. -/
@[ext]
structure KobayashiDomain (D : Set V) where
  /-- Wraps a point of `{x : V // x ∈ D}` as a point of `Complex.KobayashiDomain D`. -/
  ofSubtype ::
  /-- Underlying point in the subtype `{x : V // x ∈ D}`. -/
  toSubtype : {x : V // x ∈ D}

namespace KobayashiDomain

/-- Underlying ambient vector in $V$ of a point in `Complex.KobayashiDomain D`. -/
def val {D : Set V} (x : KobayashiDomain D) : V := x.toSubtype.val

/-- Membership proof in $D$ for a point of `Complex.KobayashiDomain D`. -/
lemma property {D : Set V} (x : KobayashiDomain D) : x.val ∈ D := x.toSubtype.property

@[simp] lemma toSubtype_ofSubtype {D : Set V} (x : {x : V // x ∈ D}) :
    (ofSubtype x).toSubtype = x := rfl

@[simp] lemma ofSubtype_toSubtype {D : Set V} (x : KobayashiDomain D) :
    ofSubtype x.toSubtype = x := rfl

@[simp] lemma val_ofSubtype {D : Set V} (x : {x : V // x ∈ D}) :
    (ofSubtype x).val = x.val := rfl

/-- Underlying bijection between `Complex.KobayashiDomain D` and `{x : V // x ∈ D}`. -/
def equivSubtype (D : Set V) : KobayashiDomain D ≃ {x : V // x ∈ D} where
  toFun := toSubtype
  invFun := ofSubtype
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] lemma equivSubtype_apply {D : Set V} (x : KobayashiDomain D) :
    equivSubtype D x = x.toSubtype := rfl

@[simp] lemma equivSubtype_symm_apply {D : Set V} (x : {x : V // x ∈ D}) :
    (equivSubtype D).symm x = ofSubtype x := rfl

end KobayashiDomain

end KobayashiDomainCarrier

section DiscsAndChains

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [NormedAddCommGroup W] [NormedSpace ℂ W]

/-- A holomorphic disc into $D \subseteq V$ is a map $\varphi : \mathbb{C} \to V$ that is
complex-differentiable on `Metric.ball (0 : ℂ) 1` and maps it into $D$. -/
def IsHolomorphicDisc (D : Set V) (φ : ℂ → V) : Prop :=
  DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧ Set.MapsTo φ (Metric.ball (0 : ℂ) 1) D

/-- Definitional unfolding of `Complex.IsHolomorphicDisc`. -/
lemma isHolomorphicDisc_def (D : Set V) (φ : ℂ → V) :
    IsHolomorphicDisc D φ =
      (DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo φ (Metric.ball (0 : ℂ) 1) D) := rfl

@[simp, grind =]
lemma isHolomorphicDisc_iff {D : Set V} {φ : ℂ → V} :
    IsHolomorphicDisc D φ ↔
      DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) ∧
        Set.MapsTo φ (Metric.ball (0 : ℂ) 1) D := Iff.rfl

/-- A constant map at $z \in D$ is a holomorphic disc into $D$. -/
lemma isHolomorphicDisc_const {D : Set V} {z : V} (hz : z ∈ D) :
    IsHolomorphicDisc D (fun _ : ℂ ↦ z) := ⟨differentiableOn_const z, fun _ _ ↦ hz⟩

/-- Precomposition of a holomorphic disc with a holomorphic self-map of the unit disc. -/
lemma IsHolomorphicDisc.comp_unitDisc {D : Set V} {φ : ℂ → V} (hφ : IsHolomorphicDisc D φ)
    {g : ℂ → ℂ} (hg : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) 1))
    (hgm : Set.MapsTo g (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1)) :
    IsHolomorphicDisc D (φ ∘ g) := ⟨hφ.1.comp hg hgm, hφ.2.comp hgm⟩

/-- Postcomposition of a holomorphic disc with a holomorphic map $f : D_1 \to D_2$. -/
lemma IsHolomorphicDisc.comp_map {D₁ : Set V} {D₂ : Set W} {φ : ℂ → V}
    (hφ : IsHolomorphicDisc D₁ φ) {f : V → W} (hf : DifferentiableOn ℂ f D₁)
    (hfm : Set.MapsTo f D₁ D₂) :
    IsHolomorphicDisc D₂ (f ∘ φ) := ⟨hf.comp hφ.1 hφ.2, hfm.comp hφ.2⟩

/-- Real convex combination of two holomorphic discs into a convex set $D$. -/
lemma IsHolomorphicDisc.convex_comb {D : Set V} (hD : Convex ℝ D) {φ₁ φ₂ : ℂ → V}
    (h₁ : IsHolomorphicDisc D φ₁) (h₂ : IsHolomorphicDisc D φ₂) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    IsHolomorphicDisc D (fun ζ : ℂ ↦ s • φ₁ ζ + (1 - s) • φ₂ ζ) := by
  have h1c : DifferentiableOn ℂ (fun ζ : ℂ ↦ (s : ℂ) • φ₁ ζ) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const (s : ℂ)).smul h₁.1
  have h2c : DifferentiableOn ℂ (fun ζ : ℂ ↦ ((1 - s : ℝ) : ℂ) • φ₂ ζ) (Metric.ball (0 : ℂ) 1) :=
    (differentiableOn_const ((1 - s : ℝ) : ℂ)).smul h₂.1
  have hsum : DifferentiableOn ℂ (fun ζ : ℂ ↦ (s : ℂ) • φ₁ ζ + ((1 - s : ℝ) : ℂ) • φ₂ ζ)
      (Metric.ball (0 : ℂ) 1) := fun ζ hζ ↦ (h1c ζ hζ).add (h2c ζ hζ)
  refine ⟨?_, fun ζ hζ ↦ hD (h₁.2 hζ) (h₂.2 hζ) hs.1 (sub_nonneg.2 hs.2) (by ring)⟩
  simpa only [Complex.coe_smul] using hsum

/-- The Lempert function $\delta_D(z, w)$ on $D \subseteq V$, defined as the infimum of
$\mathrm{artanh}(r)$ over holomorphic discs $\varphi : \mathbb{D} \to D$ and $r \in [0, 1)$
with $\varphi(0) = z$ and $\varphi(r) = w$. -/
noncomputable def lempertDistOn (D : Set V) (z w : V) : ℝ :=
  sInf {d : ℝ | ∃ (φ : ℂ → V) (r : ℝ), IsHolomorphicDisc D φ ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧
    φ 0 = z ∧ φ (r : ℂ) = w ∧ d = Real.artanh r}

/-- Definitional unfolding of `Complex.lempertDistOn`. -/
lemma lempertDistOn_def (D : Set V) (z w : V) :
    lempertDistOn D z w =
      sInf {d : ℝ | ∃ (φ : ℂ → V) (r : ℝ), IsHolomorphicDisc D φ ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧
        φ 0 = z ∧ φ (r : ℂ) = w ∧ d = Real.artanh r} := rfl

/-- The Lempert function equals the infimum of `TauCeti.hyperbolicDist 0 ζ` over holomorphic
discs $\varphi : \mathbb{D} \to D$ and $\zeta \in \mathbb{D}$ with $\varphi(0) = z$ and
$\varphi(\zeta) = w$. -/
theorem lempertDistOn_eq_sInf_hyperbolicDist (D : Set V) (z w : V) :
    lempertDistOn D z w =
      sInf {d : ℝ | ∃ (φ : ℂ → V) (ζ : ℂ), IsHolomorphicDisc D φ ∧ ζ ∈ Metric.ball (0 : ℂ) 1 ∧
        φ 0 = z ∧ φ ζ = w ∧ d = TauCeti.hyperbolicDist 0 ζ} := by
  rw [lempertDistOn_def]; congr 1; ext d; simp only [Set.mem_ofPred_eq]; constructor
  · rintro ⟨φ, r, hφ, ⟨hr0, hr1⟩, h0, hr, rfl⟩
    refine ⟨φ, (r : ℂ), hφ, ?_, h0, hr, ?_⟩
    · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1
    · rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hr0]
  · rintro ⟨φ, ζ, hφ, hζ, h0, hζw, rfl⟩
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ
    by_cases hζ0 : ζ = 0
    · subst hζ0; exact ⟨φ, 0, hφ, ⟨le_rfl, zero_lt_one⟩, h0, by simpa using hζw, by simp⟩
    · set u : ℂ := ζ / (‖ζ‖ : ℂ)
      have hnorm_pos : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      have hnorm_ne : (‖ζ‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm_pos.ne'
      have hu : ‖u‖ = 1 := by
        rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hnorm_pos,
          div_self hnorm_pos.ne']
      have hrot_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1) :=
        ((differentiable_const u).mul differentiable_id).differentiableOn
      have hrot_maps : Set.MapsTo (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1)
          (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
        rw [mem_ball_zero_iff] at hξ ⊢; rwa [norm_mul, hu, one_mul]
      refine ⟨φ ∘ (fun ξ : ℂ ↦ u * ξ), ‖ζ‖, hφ.comp_unitDisc hrot_diff hrot_maps,
        ⟨norm_nonneg ζ, hζ_lt⟩, by simp [h0], ?_, ?_⟩
      · simp only [Function.comp_apply, u, div_mul_cancel₀ _ hnorm_ne, hζw]
      · rw [TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right]

/-- A single analytic step in a Kobayashi chain inside $D \subseteq V$: a holomorphic disc
$\varphi : \mathbb{D} \to D$ together with a radial parameter $r \in [0, 1)$. -/
structure KobayashiStep (D : Set V) where
  /-- The underlying holomorphic disc into $D$. -/
  φ : ℂ → V
  /-- The real radial parameter $r \in [0, 1)$. -/
  r : ℝ
  /-- Proof that `φ` is a holomorphic disc into $D$. -/
  hφ : IsHolomorphicDisc D φ
  /-- Nonnegativity of `r`. -/
  hr0 : 0 ≤ r
  /-- Strict upper bound `r < 1`. -/
  hr1 : r < 1

namespace KobayashiStep

/-- Starting point $\varphi(0)$ of a Kobayashi step. -/
def start {D : Set V} (s : KobayashiStep D) : V := s.φ 0

/-- Ending point $\varphi(r)$ of a Kobayashi step. -/
def stop {D : Set V} (s : KobayashiStep D) : V := s.φ (s.r : ℂ)

/-- Hyperbolic length $\mathrm{artanh}(r)$ of a Kobayashi step. -/
noncomputable def length {D : Set V} (s : KobayashiStep D) : ℝ := Real.artanh s.r

lemma start_def {D : Set V} (s : KobayashiStep D) : s.start = s.φ 0 := rfl

lemma stop_def {D : Set V} (s : KobayashiStep D) : s.stop = s.φ (s.r : ℂ) := rfl

lemma length_def {D : Set V} (s : KobayashiStep D) :
    s.length = Real.artanh s.r := rfl

lemma length_nonneg {D : Set V} (s : KobayashiStep D) : 0 ≤ s.length := Real.artanh_nonneg s.hr0

lemma r_mem_ball {D : Set V} (s : KobayashiStep D) : (s.r : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.hr0]; exact s.hr1

lemma start_mem {D : Set V} (s : KobayashiStep D) : s.start ∈ D :=
  s.hφ.2 (Metric.mem_ball_self zero_lt_one)

lemma stop_mem {D : Set V} (s : KobayashiStep D) : s.stop ∈ D := s.hφ.2 s.r_mem_ball

/-- Constant step at $z \in D$ of arbitrary prescribed radial parameter $r \in [0, 1)$. -/
def const {D : Set V} {z : V} (hz : z ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    KobayashiStep D := ⟨fun _ ↦ z, r, isHolomorphicDisc_const hz, hr0, hr1⟩

@[simp] lemma const_start {D : Set V} {z : V} (hz : z ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (const hz hr0 hr1).start = z := rfl

@[simp] lemma const_stop {D : Set V} {z : V} (hz : z ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (const hz hr0 hr1).stop = z := rfl

@[simp] lemma const_length {D : Set V} {z : V} (hz : z ∈ D) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    (const hz hr0 hr1).length = Real.artanh r := rfl

/-- Reversal of a Kobayashi step via $\zeta \mapsto -(\zeta - r) / (1 - r \zeta)$. -/
noncomputable def reverse {D : Set V} (s : KobayashiStep D) : KobayashiStep D where
  φ := s.φ ∘ (fun ζ : ℂ ↦ -((ζ - (s.r : ℂ)) / (1 - starRingEnd ℂ (s.r : ℂ) * ζ)))
  r := s.r
  hφ := by
    have hr_norm : ‖(s.r : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.hr0]; exact s.hr1
    have hdiff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hr_norm
    refine s.hφ.comp_unitDisc hdiff.neg fun ζ hζ ↦ ?_
    have hm := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hr_norm hζ
    rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.mp hm
  hr0 := s.hr0
  hr1 := s.hr1

@[simp] lemma reverse_start {D : Set V} (s : KobayashiStep D) : s.reverse.start = s.stop := by
  simp [reverse, start, stop]

@[simp] lemma reverse_stop {D : Set V} (s : KobayashiStep D) : s.reverse.stop = s.start := by
  simp [reverse, start, stop]

@[simp] lemma reverse_length {D : Set V} (s : KobayashiStep D) : s.reverse.length = s.length := rfl

/-- Pushforward of a Kobayashi step along a holomorphic map $f : D_1 \to D_2$. -/
def map {D₁ : Set V} {D₂ : Set W} (s : KobayashiStep D₁) {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) : KobayashiStep D₂ :=
  ⟨f ∘ s.φ, s.r, s.hφ.comp_map hf hfm, s.hr0, s.hr1⟩

@[simp] lemma map_start {D₁ : Set V} {D₂ : Set W} (s : KobayashiStep D₁) {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) :
    (s.map hf hfm).start = f s.start := rfl

@[simp] lemma map_stop {D₁ : Set V} {D₂ : Set W} (s : KobayashiStep D₁) {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) :
    (s.map hf hfm).stop = f s.stop := rfl

@[simp] lemma map_length {D₁ : Set V} {D₂ : Set W} (s : KobayashiStep D₁) {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) :
    (s.map hf hfm).length = s.length := rfl

/-- Subdividing a Kobayashi step into two consecutive steps of lengths $a, b \ge 0$ using
$\varphi_1 = \varphi$ and $\varphi_2(\zeta) = \varphi((\zeta + c) / (1 + c \zeta))$ with
$c = \tanh a$. -/
noncomputable def split {D : Set V} (s : KobayashiStep D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    KobayashiStep D × KobayashiStep D :=
  let c : ℝ := Real.tanh a
  let d : ℝ := Real.tanh b
  have hc0 : 0 ≤ c := Real.tanh_nonneg_iff.2 ha
  have hc1 : c < 1 := Real.tanh_lt_one a
  have hnegc : ‖(-(c : ℂ))‖ < 1 := by
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc0]; exact hc1
  (⟨s.φ, c, s.hφ, hc0, hc1⟩,
    ⟨s.φ ∘ (fun ζ : ℂ ↦ (ζ - (-(c : ℂ))) / (1 - starRingEnd ℂ (-(c : ℂ)) * ζ)), d,
      s.hφ.comp_unitDisc
        (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegc)
        (TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnegc),
      Real.tanh_nonneg_iff.2 hb, Real.tanh_lt_one b⟩)

lemma split_fst_start {D : Set V} (s : KobayashiStep D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (s.split ha hb).1.start = s.start := rfl

lemma split_fst_length {D : Set V} (s : KobayashiStep D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (s.split ha hb).1.length = a := by simp [split, length_def, Real.artanh_tanh]

lemma split_snd_length {D : Set V} (s : KobayashiStep D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (s.split ha hb).2.length = b := by simp [split, length_def, Real.artanh_tanh]

lemma split_mid {D : Set V} (s : KobayashiStep D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (s.split ha hb).2.start = (s.split ha hb).1.stop := by simp [split, start, stop]

lemma split_snd_stop {D : Set V} (s : KobayashiStep D) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = s.length) : (s.split ha hb).2.stop = s.stop := by
  have hr_eq : Real.tanh (a + b) = s.r := by
    rw [hab, length_def, Real.tanh_artanh ⟨by linarith [s.hr0], s.hr1⟩]
  have hcast :
      ((Real.tanh b : ℂ) - -((Real.tanh a : ℂ))) /
        (1 - starRingEnd ℂ (-((Real.tanh a : ℂ))) * (Real.tanh b : ℂ)) = (s.r : ℂ) := by
    rw [map_neg, Complex.conj_ofReal, sub_neg_eq_add, neg_mul, sub_neg_eq_add, ← hr_eq,
      Real.tanh_add a b]
    push_cast; ring
  simp only [split, stop, Function.comp_apply, hcast]

/-- Real convex combination of two Kobayashi steps in a convex domain. -/
noncomputable def convexComb {D : Set V} (hD : Convex ℝ D) (s₁ s₂ : KobayashiStep D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : KobayashiStep D :=
  ⟨fun ζ ↦ t • s₁.φ ζ + (1 - t) • s₂.φ ζ, s₁.r, s₁.hφ.convex_comb hD s₂.hφ ht, s₁.hr0, s₁.hr1⟩

@[simp] lemma convexComb_start {D : Set V} (hD : Convex ℝ D) (s₁ s₂ : KobayashiStep D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (convexComb hD s₁ s₂ ht).start = t • s₁.start + (1 - t) • s₂.start := rfl

lemma convexComb_stop {D : Set V} (hD : Convex ℝ D) (s₁ s₂ : KobayashiStep D)
    (hr : s₁.r = s₂.r) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (convexComb hD s₁ s₂ ht).stop = t • s₁.stop + (1 - t) • s₂.stop := by
  simp only [convexComb, stop, hr]

@[simp] lemma convexComb_length {D : Set V} (hD : Convex ℝ D) (s₁ s₂ : KobayashiStep D)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (convexComb hD s₁ s₂ ht).length = s₁.length := rfl

end KobayashiStep

/-- Contiguity predicate for a list of Kobayashi steps from `z` to `w`. -/
def IsKobayashiChainList {D : Set V} : List (KobayashiStep D) → V → V → Prop
  | [], z, w => z = w
  | s :: l, z, w => s.start = z ∧ IsKobayashiChainList l s.stop w

lemma isKobayashiChainList_append {D : Set V} :
    ∀ {l₁ l₂ : List (KobayashiStep D)} {x y z : V},
      IsKobayashiChainList l₁ x y → IsKobayashiChainList l₂ y z →
        IsKobayashiChainList (l₁ ++ l₂) x z
  | [], _, _, _, _, h₁, h₂ => h₁ ▸ h₂
  | _ :: _, _, _, _, _, ⟨hs, h₁⟩, h₂ => ⟨hs, isKobayashiChainList_append h₁ h₂⟩

lemma isKobayashiChainList_reverse {D : Set V} :
    ∀ {l : List (KobayashiStep D)} {x y : V},
      IsKobayashiChainList l x y →
        IsKobayashiChainList (l.reverse.map KobayashiStep.reverse) y x
  | [], _, _, h => h.symm
  | s :: _, _, _, ⟨hs, hl⟩ => by
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil]
    exact isKobayashiChainList_append (isKobayashiChainList_reverse hl)
      ⟨s.reverse_start, by rw [s.reverse_stop, hs]; rfl⟩

lemma isKobayashiChainList_map {D₁ : Set V} {D₂ : Set W} {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) :
    ∀ {l : List (KobayashiStep D₁)} {x y : V},
      IsKobayashiChainList l x y →
        IsKobayashiChainList (l.map (fun s ↦ s.map hf hfm)) (f x) (f y)
  | [], _, _, h => congrArg f h
  | s :: _, _, _, ⟨hs, hl⟩ => ⟨by rw [s.map_start, hs], isKobayashiChainList_map hf hfm hl⟩

/-- A finite analytic Kobayashi chain from `z` to `w` inside $D \subseteq V$. -/
structure KobayashiChain (D : Set V) (z w : V) where
  /-- The finite sequence of holomorphic disc steps. -/
  steps : List (KobayashiStep D)
  /-- Contiguity of endpoints along the chain. -/
  valid : IsKobayashiChainList steps z w

namespace KobayashiChain

/-- Total hyperbolic length $\sum_i \mathrm{artanh}(r_i)$ of a Kobayashi chain. -/
noncomputable def totalLength {D : Set V} {z w : V} (c : KobayashiChain D z w) : ℝ :=
  (c.steps.map KobayashiStep.length).sum

lemma totalLength_def {D : Set V} {z w : V} (c : KobayashiChain D z w) :
    c.totalLength = (c.steps.map KobayashiStep.length).sum := rfl

lemma totalLength_nonneg {D : Set V} {z w : V} (c : KobayashiChain D z w) :
    0 ≤ c.totalLength :=
  List.sum_nonneg fun _ hx ↦ by rcases List.mem_map.mp hx with ⟨s, -, rfl⟩; exact s.length_nonneg

/-- Empty chain from a point to itself, of total length $0$. -/
def nil (D : Set V) (z : V) : KobayashiChain D z z := ⟨[], rfl⟩

@[simp] lemma nil_steps (D : Set V) (z : V) : (nil D z).steps = [] := rfl

@[simp] lemma nil_totalLength (D : Set V) (z : V) : (nil D z).totalLength = 0 := by
  simp [totalLength_def, nil]

/-- Single-step chain from `s.start` to `s.stop`. -/
def single {D : Set V} (s : KobayashiStep D) : KobayashiChain D s.start s.stop :=
  ⟨[s], ⟨rfl, rfl⟩⟩

@[simp] lemma single_steps {D : Set V} (s : KobayashiStep D) : (single s).steps = [s] := rfl

@[simp] lemma single_totalLength {D : Set V} (s : KobayashiStep D) :
    (single s).totalLength = s.length := by simp [totalLength_def, single]

/-- Concatenation of two contiguous Kobayashi chains. -/
def append {D : Set V} {x y z : V} (c₁ : KobayashiChain D x y) (c₂ : KobayashiChain D y z) :
    KobayashiChain D x z :=
  ⟨c₁.steps ++ c₂.steps, isKobayashiChainList_append c₁.valid c₂.valid⟩

@[simp] lemma append_steps {D : Set V} {x y z : V} (c₁ : KobayashiChain D x y)
    (c₂ : KobayashiChain D y z) : (c₁.append c₂).steps = c₁.steps ++ c₂.steps := rfl

@[simp] lemma append_totalLength {D : Set V} {x y z : V} (c₁ : KobayashiChain D x y)
    (c₂ : KobayashiChain D y z) :
    (c₁.append c₂).totalLength = c₁.totalLength + c₂.totalLength := by
  rw [totalLength_def, totalLength_def, totalLength_def]; simp [append]

/-- Reversal of a Kobayashi chain via Möbius involution on each step. -/
noncomputable def reverse {D : Set V} {x y : V} (c : KobayashiChain D x y) :
    KobayashiChain D y x :=
  ⟨c.steps.reverse.map KobayashiStep.reverse, isKobayashiChainList_reverse c.valid⟩

@[simp] lemma reverse_totalLength {D : Set V} {x y : V} (c : KobayashiChain D x y) :
    c.reverse.totalLength = c.totalLength := by
  rw [totalLength_def, totalLength_def]
  have hcomp : KobayashiStep.length ∘ KobayashiStep.reverse =
      (KobayashiStep.length : KobayashiStep D → ℝ) := funext fun _ ↦ rfl
  simp only [reverse, List.map_map, hcomp]
  rw [List.map_reverse, List.sum_reverse]

/-- Pushforward of a Kobayashi chain along a holomorphic map $f : D_1 \to D_2$. -/
def map {D₁ : Set V} {D₂ : Set W} {x y : V} (c : KobayashiChain D₁ x y) {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) :
    KobayashiChain D₂ (f x) (f y) :=
  ⟨c.steps.map (fun s ↦ s.map hf hfm), isKobayashiChainList_map hf hfm c.valid⟩

@[simp] lemma map_totalLength {D₁ : Set V} {D₂ : Set W} {x y : V} (c : KobayashiChain D₁ x y)
    {f : V → W} (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) :
    (c.map hf hfm).totalLength = c.totalLength := by
  rw [totalLength_def, totalLength_def]
  have hcomp : (KobayashiStep.length ∘ fun s : KobayashiStep D₁ ↦ s.map hf hfm) =
      KobayashiStep.length := funext fun _ ↦ rfl
  simp only [map, List.map_map, hcomp]

/-- Padding a chain ending at $w \in D$ to length $L \ge c.\mathrm{totalLength}$ by appending a
constant disc at $w$ of radius $\tanh(L - c.\mathrm{totalLength})$. -/
noncomputable def pad {D : Set V} {z w : V} (c : KobayashiChain D z w) (hw : w ∈ D) (L : ℝ)
    (hL : c.totalLength ≤ L) : KobayashiChain D z w :=
  let s : KobayashiStep D :=
    KobayashiStep.const hw (Real.tanh_nonneg_iff.2 (sub_nonneg.2 hL)) (Real.tanh_lt_one _)
  let cs : KobayashiChain D w w := ⟨[s], ⟨rfl, rfl⟩⟩
  c.append cs

@[simp] lemma pad_totalLength {D : Set V} {z w : V} (c : KobayashiChain D z w) (hw : w ∈ D)
    (L : ℝ) (hL : c.totalLength ≤ L) : (c.pad hw L hL).totalLength = L := by
  simp only [pad, append_totalLength]
  change c.totalLength + ([KobayashiStep.const hw (Real.tanh_nonneg_iff.2 (sub_nonneg.2 hL))
    (Real.tanh_lt_one _)].map KobayashiStep.length).sum = L
  rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    KobayashiStep.const_length, Real.artanh_tanh]
  ring

end KobayashiChain

/-- The Kobayashi pseudodistance $k_D(z, w)$ on $D \subseteq V$, defined as the infimum of total
hyperbolic lengths over all finite analytic chains from $z$ to $w$ in $D$. -/
noncomputable def kobayashiDistOn (D : Set V) (z w : V) : ℝ :=
  sInf {L : ℝ | ∃ c : KobayashiChain D z w, c.totalLength = L}

lemma kobayashiDistOn_def (D : Set V) (z w : V) :
    kobayashiDistOn D z w = sInf {L : ℝ | ∃ c : KobayashiChain D z w, c.totalLength = L} := rfl

private lemma kobayashiDistOn_bddBelow (D : Set V) (z w : V) :
    BddBelow {L : ℝ | ∃ c : KobayashiChain D z w, c.totalLength = L} :=
  ⟨0, by rintro L ⟨c, rfl⟩; exact c.totalLength_nonneg⟩

lemma kobayashiDistOn_le_totalLength {D : Set V} {z w : V} (c : KobayashiChain D z w) :
    kobayashiDistOn D z w ≤ c.totalLength :=
  csInf_le (kobayashiDistOn_bddBelow D z w) ⟨c, rfl⟩

lemma le_kobayashiDistOn {D : Set V} {z w : V} (hne : Nonempty (KobayashiChain D z w)) {M : ℝ}
    (hM : ∀ c : KobayashiChain D z w, M ≤ c.totalLength) : M ≤ kobayashiDistOn D z w := by
  obtain ⟨c₀⟩ := hne
  exact le_csInf ⟨c₀.totalLength, c₀, rfl⟩ fun _ ⟨c, hc⟩ ↦ hc ▸ hM c

lemma exists_kobayashiChain_lt {D : Set V} {z w : V} (hne : Nonempty (KobayashiChain D z w))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : KobayashiChain D z w, c.totalLength < kobayashiDistOn D z w + ε := by
  obtain ⟨c₀⟩ := hne
  have hneS : {L : ℝ | ∃ c : KobayashiChain D z w, c.totalLength = L}.Nonempty :=
    ⟨c₀.totalLength, c₀, rfl⟩
  have hlt : sInf {L : ℝ | ∃ c : KobayashiChain D z w, c.totalLength = L} <
      kobayashiDistOn D z w + ε := by rw [← kobayashiDistOn_def]; linarith
  obtain ⟨_, ⟨c, rfl⟩, hc⟩ := exists_lt_of_csInf_lt hneS hlt
  exact ⟨c, hc⟩

/-! ### 2. Pseudometric Axioms, Schwarz–Pick Contraction, and Unit-Disc Evaluation -/

/-- Nonnegativity of `Complex.kobayashiDistOn`. -/
theorem kobayashiDistOn_nonneg (D : Set V) (z w : V) : 0 ≤ kobayashiDistOn D z w :=
  Real.sInf_nonneg fun _ ⟨c, hc⟩ ↦ hc ▸ c.totalLength_nonneg

/-- Reflexivity of `Complex.kobayashiDistOn`: $k_D(z, z) = 0$. -/
@[simp]
theorem kobayashiDistOn_self (D : Set V) (z : V) : kobayashiDistOn D z z = 0 :=
  le_antisymm
    ((kobayashiDistOn_le_totalLength (KobayashiChain.nil D z)).trans_eq
      (KobayashiChain.nil_totalLength D z))
    (kobayashiDistOn_nonneg D z z)

/-- Symmetry of `Complex.kobayashiDistOn`: $k_D(z, w) = k_D(w, z)$. -/
theorem kobayashiDistOn_comm (D : Set V) (z w : V) :
    kobayashiDistOn D z w = kobayashiDistOn D w z := by
  rw [kobayashiDistOn_def, kobayashiDistOn_def]; congr 1; ext L; simp only [Set.mem_ofPred_eq]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c.reverse, by rw [c.reverse_totalLength, hc]⟩,
    fun ⟨c, hc⟩ ↦ ⟨c.reverse, by rw [c.reverse_totalLength, hc]⟩⟩

/-- Triangle inequality for `Complex.kobayashiDistOn` whenever chains exist between the pairs. -/
theorem kobayashiDistOn_triangle {D : Set V} {x y z : V}
    (hxy : Nonempty (KobayashiChain D x y)) (hyz : Nonempty (KobayashiChain D y z)) :
    kobayashiDistOn D x z ≤ kobayashiDistOn D x y + kobayashiDistOn D y z := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c₁, hc₁⟩ := exists_kobayashiChain_lt hxy (half_pos hε)
  obtain ⟨c₂, hc₂⟩ := exists_kobayashiChain_lt hyz (half_pos hε)
  have hle := kobayashiDistOn_le_totalLength (c₁.append c₂)
  rw [KobayashiChain.append_totalLength] at hle; linarith

/-- The Kobayashi pseudodistance is bounded above by the Lempert function whenever a single
holomorphic disc joins $z$ to $w$. -/
theorem kobayashiDistOn_le_lempertDistOn {D : Set V} {z w : V}
    (hne : ∃ (φ : ℂ → V) (r : ℝ), IsHolomorphicDisc D φ ∧ r ∈ Set.Ico (0 : ℝ) 1 ∧
      φ 0 = z ∧ φ (r : ℂ) = w) :
    kobayashiDistOn D z w ≤ lempertDistOn D z w := by
  rcases hne with ⟨φ₀, r₀, hφ₀, hr₀, h0, hr0w⟩
  rw [lempertDistOn_def]
  refine le_csInf ⟨Real.artanh r₀, φ₀, r₀, hφ₀, hr₀, h0, hr0w, rfl⟩ ?_
  rintro _ ⟨φ, r, hφ, ⟨hr0, hr1⟩, hφ0, hφr, rfl⟩
  let s : KobayashiStep D := ⟨φ, r, hφ, hr0, hr1⟩
  have hle := kobayashiDistOn_le_totalLength (KobayashiChain.single s)
  rw [KobayashiChain.single_totalLength, KobayashiStep.length_def] at hle
  simpa only [s, KobayashiStep.start_def, KobayashiStep.stop_def, hφ0, hφr] using hle

/-- **Holomorphic contraction (Schwarz–Pick property)** for the Kobayashi pseudodistance. -/
theorem kobayashiDistOn_map_le {D₁ : Set V} {D₂ : Set W} {f : V → W}
    (hf : DifferentiableOn ℂ f D₁) (hfm : Set.MapsTo f D₁ D₂) {z w : V}
    (hne : Nonempty (KobayashiChain D₁ z w)) :
    kobayashiDistOn D₂ (f z) (f w) ≤ kobayashiDistOn D₁ z w :=
  le_kobayashiDistOn hne fun c ↦
    (kobayashiDistOn_le_totalLength (c.map hf hfm)).trans_eq (c.map_totalLength hf hfm)

private lemma hyperbolicDist_le_chainList_sum :
    ∀ {l : List (KobayashiStep (Metric.ball (0 : ℂ) 1))} {z w : ℂ},
      z ∈ Metric.ball (0 : ℂ) 1 → w ∈ Metric.ball (0 : ℂ) 1 →
      IsKobayashiChainList l z w →
        TauCeti.hyperbolicDist z w ≤ (l.map KobayashiStep.length).sum
  | [], _, _, _, _, h => by subst h; simp
  | s :: l, z, w, hz, hw, ⟨hs, hl⟩ => by
    have hstep : TauCeti.hyperbolicDist s.start s.stop ≤ s.length := by
      have hsp := TauCeti.hyperbolicDist_map_le s.hφ.1 s.hφ.2
        (Metric.mem_ball_self zero_lt_one) s.r_mem_ball
      rw [TauCeti.hyperbolicDist_comm 0 (s.r : ℂ), TauCeti.hyperbolicDist_zero_right,
        Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg s.hr0] at hsp
      exact hsp
    have hrest := hyperbolicDist_le_chainList_sum s.stop_mem hw hl
    have htri := TauCeti.hyperbolicDist_triangle hz hw s.stop_mem
    rw [List.map_cons, List.sum_cons]; rw [hs] at hstep; linarith

/-- On the unit disc $\mathbb{D} \subseteq \mathbb{C}$, any two points are joined by a chain of
length `TauCeti.hyperbolicDist z w`. -/
lemma exists_kobayashiChain_unitDisc {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    ∃ c : KobayashiChain (Metric.ball (0 : ℂ) 1) z w,
      c.totalLength = TauCeti.hyperbolicDist z w := by
  have hz_norm : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let g : ℂ → ℂ := fun ζ ↦ (ζ - (-z)) / (1 - starRingEnd ℂ (-z) * ζ)
  have hnegz_norm : ‖-z‖ < 1 := by simpa using hz_norm
  have hg_diff := TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnegz_norm
  have hg_maps := TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnegz_norm
  have hg0 : g 0 = z := by simp [g]
  set ζ₀ : ℂ := (w - z) / (1 - starRingEnd ℂ z * w)
  have hζ₀_ball : ζ₀ ∈ Metric.ball (0 : ℂ) 1 :=
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hz_norm hw
  have hζ₀_norm : ‖ζ₀‖ = TauCeti.pseudoHyperbolicExpr w z :=
    (TauCeti.pseudoHyperbolicExpr_def w z).symm
  have hgζ₀ : g ζ₀ = w := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hz_norm hw
  by_cases hζ0 : ζ₀ = 0
  · have hzw : z = w := by
      have := hζ₀_norm; rw [hζ0, norm_zero] at this
      exact ((TauCeti.pseudoHyperbolicExpr_eq_zero_iff_of_mem_ball hw hz).mp this.symm).symm
    subst hzw; exact ⟨KobayashiChain.nil _ z, by simp⟩
  · set u : ℂ := ζ₀ / (‖ζ₀‖ : ℂ)
    have hpos : 0 < ‖ζ₀‖ := norm_pos_iff.mpr hζ0
    have hne : (‖ζ₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
    have hu : ‖u‖ = 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos, div_self hpos.ne']
    have hrot_diff : DifferentiableOn ℂ (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1) :=
      ((differentiable_const u).mul differentiable_id).differentiableOn
    have hrot_maps : Set.MapsTo (fun ξ : ℂ ↦ u * ξ) (Metric.ball (0 : ℂ) 1)
        (Metric.ball (0 : ℂ) 1) := fun ξ hξ ↦ by
      rw [mem_ball_zero_iff] at hξ ⊢; rwa [norm_mul, hu, one_mul]
    let s : KobayashiStep (Metric.ball (0 : ℂ) 1) :=
      ⟨g ∘ (fun ξ : ℂ ↦ u * ξ), ‖ζ₀‖,
        ⟨hg_diff.comp hrot_diff hrot_maps, hg_maps.comp hrot_maps⟩,
        norm_nonneg ζ₀, mem_ball_zero_iff.mp hζ₀_ball⟩
    have hs_start : s.start = z := by simp [s, KobayashiStep.start, hg0]
    have hs_stop : s.stop = w := by
      simp only [s, KobayashiStep.stop, Function.comp_apply, u, div_mul_cancel₀ _ hne, hgζ₀]
    refine ⟨⟨[s], ⟨hs_start, by rw [hs_stop]; rfl⟩⟩, ?_⟩
    rw [KobayashiChain.totalLength_def]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      KobayashiStep.length_def, s, hζ₀_norm, TauCeti.pseudoHyperbolicExpr_comm w z,
      TauCeti.hyperbolicDist_def]

/-- **Exact evaluation on the unit disc**: for all $z, w \in \mathbb{D}$,
$k_{\mathbb{D}}(z, w) = d_{\mathrm{hyp}}(z, w)$. -/
theorem kobayashiDistOn_unitDisc {z w : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
    (hw : w ∈ Metric.ball (0 : ℂ) 1) :
    kobayashiDistOn (Metric.ball (0 : ℂ) 1) z w = TauCeti.hyperbolicDist z w := by
  obtain ⟨c₀, hc₀⟩ := exists_kobayashiChain_unitDisc hz hw
  exact le_antisymm ((kobayashiDistOn_le_totalLength c₀).trans_eq hc₀)
    (le_kobayashiDistOn ⟨c₀⟩ fun c ↦ hyperbolicDist_le_chainList_sum hz hw c.valid)

/-! ### 3. Ball Comparison, Metric Space Structure, and Norm-Topology Equivalence -/

/-- Single-step chain joining $z$ to $w \in \mathrm{ball}(z, r) \subseteq D$ of length
$\mathrm{artanh}(\|w - z\| / r)$. -/
lemma exists_kobayashiChain_of_ball_subset {D : Set V} {z w : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball z r ⊆ D) (hw : w ∈ Metric.ball z r) :
    ∃ c : KobayashiChain D z w, c.totalLength = Real.artanh (‖w - z‖ / r) := by
  by_cases hzw : w = z
  · subst hzw; exact ⟨KobayashiChain.nil D w, by simp⟩
  · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    have hlt : ‖w - z‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    let v : V := (r / ‖w - z‖) • (w - z)
    have hv_norm : ‖v‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hr hpos), div_mul_cancel₀ _ hpos.ne']
    let φ : ℂ → V := fun ζ ↦ z + ζ • v
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) :=
      ((differentiable_const z).add (differentiable_id.smul_const v)).differentiableOn
    have hφ_maps : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) D := fun ζ hζ ↦ by
      apply hball; rw [Metric.mem_ball, dist_eq_norm]
      simp only [φ, add_sub_cancel_left, norm_smul, hv_norm]
      have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ; nlinarith
    let s : KobayashiStep D :=
      ⟨φ, ‖w - z‖ / r, ⟨hφ_diff, hφ_maps⟩, div_nonneg hpos.le hr.le, (div_lt_one hr).mpr hlt⟩
    have hs_start : s.start = z := by simp [s, KobayashiStep.start, φ]
    have hs_stop : s.stop = w := by
      simp only [s, KobayashiStep.stop, φ, Complex.coe_smul, v, smul_smul]
      rw [show ‖w - z‖ / r * (r / ‖w - z‖) = 1 by field_simp [hr.ne', hpos.ne'], one_smul,
        add_sub_cancel]
    refine ⟨⟨[s], ⟨hs_start, by rw [hs_stop]; rfl⟩⟩, ?_⟩
    simp [KobayashiChain.totalLength_def, KobayashiStep.length_def, s]

/-- Local upper bound on an open ball: if `Metric.ball z r ⊆ D` ($0 < r$) and
$w \in \mathrm{ball}(z, r)$, then $k_D(z, w) \le \mathrm{artanh}(\|w - z\| / r)$. -/
theorem kobayashiDistOn_le_artanh_div {D : Set V} {z w : V} {r : ℝ} (hr : 0 < r)
    (hball : Metric.ball z r ⊆ D) (hw : w ∈ Metric.ball z r) :
    kobayashiDistOn D z w ≤ Real.artanh (‖w - z‖ / r) := by
  obtain ⟨c, hc⟩ := exists_kobayashiChain_of_ball_subset hr hball hw
  exact (kobayashiDistOn_le_totalLength c).trans_eq hc

/-- On any open convex set $D \subseteq V$, every pair of points $z, w \in D$ is joined by a
finite Kobayashi chain. -/
theorem nonempty_kobayashiChain_of_isOpen_convex {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) {z w : V} (hz : z ∈ D) (hw : w ∈ D) :
    Nonempty (KobayashiChain D z w) := by
  have hseg_sub : segment ℝ z w ⊆ D := hD_conv.segment_subset hz hw
  have hseg_comp : IsCompact (segment ℝ z w) := by
    rw [segment_eq_image']; exact isCompact_Icc.image (by fun_prop)
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric hseg_comp
    (c := fun _ : Unit ↦ D) (fun _ ↦ hD_open) (by rw [Set.iUnion_const]; exact hseg_sub)
  have hball_seg : ∀ u ∈ segment ℝ z w, Metric.ball u δ ⊆ D := fun u hu ↦
    let ⟨(), hsub⟩ := hδ u hu; hsub
  set N : ℕ := ⌊‖w - z‖ / δ⌋₊ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  let p : ℕ → V := fun k ↦ z + ((k : ℝ) / (N : ℝ)) • (w - z)
  have hp_seg : ∀ k ≤ N, p k ∈ segment ℝ z w := fun k hk ↦ by
    rw [segment_eq_image']
    exact ⟨(k : ℝ) / (N : ℝ),
      ⟨div_nonneg (Nat.cast_nonneg k) hN_pos.le, (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)⟩, rfl⟩
  have hstep : ∀ k < N, Nonempty (KobayashiChain D (p k) (p (k + 1))) := fun k hk ↦ by
    have hmem : p (k + 1) ∈ Metric.ball (p k) δ := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hdiff : p (k + 1) - p k = ((1 : ℝ) / (N : ℝ)) • (w - z) := by
        simp only [p, Nat.cast_add, Nat.cast_one]
        rw [add_sub_add_left_eq_sub, ← sub_smul]; congr 1; ring
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hN_pos),
        one_div_mul_eq_div, div_lt_iff₀ hN_pos]
      have hfloor : ‖w - z‖ / δ < (N : ℝ) := by
        simp only [N, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one _
      exact (div_lt_iff₀ hδ_pos).mp hfloor |>.trans_eq (mul_comm _ _)
    obtain ⟨c, -⟩ := exists_kobayashiChain_of_ball_subset hδ_pos
      (hball_seg (p k) (hp_seg k hk.le)) hmem
    exact ⟨c⟩
  have hchain : ∀ k ≤ N, Nonempty (KobayashiChain D z (p k)) := fun k ↦ by
    induction k with
    | zero => intro _; rw [show p 0 = z by simp [p]]; exact ⟨KobayashiChain.nil D z⟩
    | succ k ih =>
      intro hk; obtain ⟨c₁⟩ := ih (Nat.le_of_succ_le hk); obtain ⟨c₂⟩ := hstep k hk
      exact ⟨c₁.append c₂⟩
  have hpN : p N = w := by simp [p]
  rw [← hpN]; exact hchain N le_rfl

/-- **Global lower bound on bounded domains**: if every point $u \in D$ satisfies
$\|u - z\| < R$ ($0 < R$), and `KobayashiChain D z w` is nonempty, then
$\mathrm{artanh}(\|z - w\| / R) \le k_D(z, w)$. -/
theorem artanh_div_le_kobayashiDistOn {D : Set V} {z w : V} {R : ℝ} (hR : 0 < R)
    (hD_bdd : ∀ u ∈ D, ‖u - z‖ < R) (hz : z ∈ D) (hw : w ∈ D)
    (hne : Nonempty (KobayashiChain D z w)) :
    Real.artanh (‖z - w‖ / R) ≤ kobayashiDistOn D z w := by
  by_cases hzw : w = z
  · subst hzw; simp
  · have hpos : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hzw)
    obtain ⟨L, hL_norm, hL_val⟩ := exists_dual_vector ℂ (w - z) hpos.ne'
    let f : V → ℂ := fun u ↦ ((R : ℂ)⁻¹) * L (u - z)
    have hf_diff : DifferentiableOn ℂ f D :=
      (differentiable_const ((R : ℂ)⁻¹) |>.mul
        (L.differentiable.comp (differentiable_id.sub_const z))).differentiableOn
    have hf_maps : Set.MapsTo f D (Metric.ball (0 : ℂ) 1) := fun u hu ↦ by
      rw [mem_ball_zero_iff]
      simp only [f, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
      have hLu : ‖L (u - z)‖ ≤ ‖u - z‖ := by simpa [hL_norm] using L.le_opNorm (u - z)
      calc R⁻¹ * ‖L (u - z)‖ ≤ R⁻¹ * ‖u - z‖ := mul_le_mul_of_nonneg_left hLu (inv_nonneg.mpr hR.le)
        _ < R⁻¹ * R := mul_lt_mul_of_pos_left (hD_bdd u hu) (inv_pos.mpr hR)
        _ = 1 := inv_mul_cancel₀ hR.ne'
    have hcontr := kobayashiDistOn_map_le hf_diff hf_maps hne
    rw [kobayashiDistOn_unitDisc (hf_maps hz) (hf_maps hw)] at hcontr
    have hfz : f z = 0 := by simp [f]
    have hfw : f w = ((‖w - z‖ / R : ℝ) : ℂ) := by
      simp only [f, hL_val]
      rw [Complex.ofReal_div, div_eq_inv_mul]
      rfl
    rw [hfz, TauCeti.hyperbolicDist_comm, TauCeti.hyperbolicDist_zero_right, hfw,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hpos.le hR.le),
      norm_sub_rev] at hcontr
    exact hcontr

namespace KobayashiDomain

/-- Explicit `MetricSpace` structure on `Complex.KobayashiDomain D` for any bounded open convex
domain $D \subseteq V$. -/
@[instance_reducible]
noncomputable def metricSpace {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) : MetricSpace (KobayashiDomain D) where
  dist x y := kobayashiDistOn D x.val y.val
  dist_self x := kobayashiDistOn_self D x.val
  dist_comm x y := kobayashiDistOn_comm D x.val y.val
  dist_triangle x y z := kobayashiDistOn_triangle
    (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv x.property y.property)
    (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv y.property z.property)
  eq_of_dist_eq_zero {x y} h := by
    obtain ⟨C, hC⟩ := hD_bdd.subset_closedBall x.val
    let R : ℝ := max C 0 + 1
    have hR : 0 < R := by positivity
    have hD_R : ∀ u ∈ D, ‖u - x.val‖ < R := fun u hu ↦ by
      have hmem : ‖u - x.val‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hu
      linarith [le_max_left C 0]
    have hlow := artanh_div_le_kobayashiDistOn hR hD_R x.property y.property
      (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv x.property y.property)
    rw [h] at hlow
    have hdiv_lt : ‖x.val - y.val‖ / R < 1 :=
      (div_lt_one hR).mpr (by rw [norm_sub_rev]; exact hD_R y.val y.property)
    have hnorm_le : ‖x.val - y.val‖ / R ≤ 0 :=
      (Real.self_le_artanh (div_nonneg (norm_nonneg _) hR.le) hdiv_lt).trans hlow
    have hnorm0 : ‖x.val - y.val‖ = 0 :=
      le_antisymm (by nlinarith [hR, (div_le_iff₀ hR).mp hnorm_le]) (norm_nonneg _)
    exact KobayashiDomain.ext (Subtype.ext (sub_eq_zero.mp (norm_eq_zero.mp hnorm0)))

/-- Distance in `Complex.KobayashiDomain D` (with `metricSpace`) is `Complex.kobayashiDistOn`. -/
lemma dist_eq_kobayashiDistOn {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) (x y : KobayashiDomain D) :
    @dist _ (metricSpace hD_open hD_conv hD_bdd).toDist x y = kobayashiDistOn D x.val y.val := rfl

/-- The identity bijection `Complex.KobayashiDomain D ≃ₜ {x : V // x ∈ D}` is a homeomorphism
between the Kobayashi metric topology and the ambient norm subspace topology for any bounded open
convex domain $D \subseteq V$. -/
noncomputable def homeomorphSubtype {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) :
    let _ : MetricSpace (KobayashiDomain D) := metricSpace hD_open hD_conv hD_bdd
    KobayashiDomain D ≃ₜ {x : V // x ∈ D} := by
  let _ : MetricSpace (KobayashiDomain D) := metricSpace hD_open hD_conv hD_bdd
  refine { toEquiv := equivSubtype D, continuous_toFun := ?_, continuous_invFun := ?_ }
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨C, hC⟩ := hD_bdd.subset_closedBall x.val
    let R : ℝ := max C 0 + 1
    have hR : 0 < R := by positivity
    have hD_R : ∀ u ∈ D, ‖u - x.val‖ < R := fun u hu ↦ by
      have hmem : ‖u - x.val‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hu
      linarith [le_max_left C 0]
    refine ⟨ε / R, div_pos hε hR, fun y hy ↦ ?_⟩
    have hlow := artanh_div_le_kobayashiDistOn hR hD_R x.property y.property
      (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv x.property y.property)
    have hdiv_lt : ‖x.val - y.val‖ / R < 1 :=
      (div_lt_one hR).mpr (by rw [norm_sub_rev]; exact hD_R y.val y.property)
    have hle : ‖x.val - y.val‖ / R ≤ dist y x := by
      rw [dist_comm]
      exact (Real.self_le_artanh (div_nonneg (norm_nonneg _) hR.le) hdiv_lt).trans hlow
    have hnorm_lt : ‖y.val - x.val‖ < ε := by
      rw [norm_sub_rev]; exact (div_lt_div_iff_of_pos_right hR).mp (hle.trans_lt hy)
    simpa [Subtype.dist_eq, dist_eq_norm, val] using hnorm_lt
  · refine Metric.continuous_iff.mpr fun x ε hε ↦ ?_
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hD_open x.val x.property
    let δ : ℝ := r * Real.tanh (min ε 1) / 2
    have htanh_pos : 0 < Real.tanh (min ε 1) := by
      rw [← Real.tanh_zero]; exact Real.tanh_strictMono (lt_min hε zero_lt_one)
    refine ⟨δ, by positivity, fun y hy ↦ ?_⟩
    have hy_norm : ‖y.val - x.val‖ < δ := by simpa [Subtype.dist_eq, dist_eq_norm] using hy
    have htanh_lt : Real.tanh (min ε 1) < 1 := Real.tanh_lt_one _
    have hy_ball : y.val ∈ Metric.ball x.val r := by
      rw [Metric.mem_ball, dist_eq_norm]; exact hy_norm.trans (by simp only [δ]; nlinarith)
    have hup := kobayashiDistOn_le_artanh_div hr_pos hr_sub hy_ball
    have hdiv_lt : ‖y.val - x.val‖ / r < Real.tanh (min ε 1) := by
      rw [div_lt_iff₀ hr_pos]
      exact hy_norm.trans (by simp only [δ]; nlinarith [mul_pos hr_pos htanh_pos])
    have hart : Real.artanh (‖y.val - x.val‖ / r) < min ε 1 := by
      have h1 : ‖y.val - x.val‖ / r ∈ Set.Ioo (-1 : ℝ) 1 :=
        ⟨by linarith [div_nonneg (norm_nonneg (y.val - x.val)) hr_pos.le], hdiv_lt.trans htanh_lt⟩
      have hlt := (Real.artanh_lt_artanh_iff h1 ⟨Real.neg_one_lt_tanh _, htanh_lt⟩).mpr hdiv_lt
      rwa [Real.artanh_tanh] at hlt
    change kobayashiDistOn D y.val x.val < ε
    rw [kobayashiDistOn_comm]
    exact hup.trans_lt (hart.trans_le (min_le_left ε 1))

@[simp]
lemma homeomorphSubtype_apply {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) (x : KobayashiDomain D) :
    (homeomorphSubtype hD_open hD_conv hD_bdd) x = x.toSubtype := rfl

@[simp]
lemma homeomorphSubtype_symm_apply {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    (hD_bdd : Bornology.IsBounded D) (x : {x : V // x ∈ D}) :
    (@Homeomorph.symm _ _ (metricSpace hD_open hD_conv hD_bdd).toUniformSpace.toTopologicalSpace _
      (homeomorphSubtype hD_open hD_conv hD_bdd)) x = ofSubtype x := rfl

end KobayashiDomain

/-! ### 4. Proof (under standard Lean axioms) of Condition (C) on Convex Open Domains -/

private lemma step_stop_eq_start_of_length_zero {D : Set V} (s : KobayashiStep D)
    (h0 : s.length = 0) : s.stop = s.start := by
  rw [KobayashiStep.length_def, Real.artanh_eq_zero_iff] at h0
  have hr : s.r = 0 := by
    rcases h0 with h | h | h
    · linarith [s.hr0]
    · exact h
    · linarith [s.hr1]
  rw [KobayashiStep.stop_def, hr, Complex.ofReal_zero, KobayashiStep.start_def]

/-- Strong-induction chain-combination lemma: in a convex domain $D \subseteq V$, given two
Kobayashi chains $c_1$ from $x$ to $z$ and $c_2$ from $y$ to $z$ of equal total length $L$, and
any $s \in [0, 1]$, there exists a Kobayashi chain from $s x + (1 - s) y$ to $z$ of total length
equal to $L$. -/
lemma exists_kobayashiChain_convex_comb {D : Set V} (hD : Convex ℝ D) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    ∀ (n : ℕ) {x y z : V} (c₁ : KobayashiChain D x z) (c₂ : KobayashiChain D y z),
      c₁.steps.length + c₂.steps.length ≤ n →
      c₁.totalLength = c₂.totalLength →
      ∃ c : KobayashiChain D (s • x + (1 - s) • y) z, c.totalLength = c₁.totalLength := by
  intro n
  induction n with
  | zero =>
    intro x y z c₁ c₂ hlen _
    have h1 : c₁.steps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have h2 : c₂.steps = [] := List.eq_nil_of_length_eq_zero (by omega)
    have hxz : x = z := by have := c₁.valid; rw [h1] at this; exact this
    have hyz : y = z := by have := c₂.valid; rw [h2] at this; exact this
    subst hxz; subst hyz
    rw [show s • y + (1 - s) • y = y by rw [← add_smul, add_sub_cancel, one_smul]]
    exact ⟨KobayashiChain.nil D y, by
      rw [KobayashiChain.nil_totalLength, KobayashiChain.totalLength_def, h1]; simp⟩
  | succ n ih =>
    intro x y z c₁ c₂ hlen hEq
    rcases c₁ with ⟨steps₁, val₁⟩
    rcases c₂ with ⟨steps₂, val₂⟩
    cases steps₁ with
    | nil =>
      have hxz : x = z := val₁
      cases steps₂ with
      | nil =>
        have hyz : y = z := val₂
        subst hxz; subst hyz
        rw [show s • y + (1 - s) • y = y by rw [← add_smul, add_sub_cancel, one_smul]]
        exact ⟨KobayashiChain.nil D y, by simp [KobayashiChain.totalLength_def]⟩
      | cons s₂ l₂ =>
        rcases val₂ with ⟨hs2_start, hl2⟩
        let c₂' : KobayashiChain D s₂.stop z := ⟨l₂, hl2⟩
        have hc1_len : (KobayashiChain.mk [] val₁).totalLength = 0 := by
          simp [KobayashiChain.totalLength_def]
        have hsum0 : s₂.length + c₂'.totalLength = 0 := by
          have h2len : (KobayashiChain.mk (s₂ :: l₂) ⟨hs2_start, hl2⟩).totalLength =
              s₂.length + c₂'.totalLength := by simp [KobayashiChain.totalLength_def, c₂']
          linarith
        have hs2_0 : s₂.length = 0 :=
          le_antisymm (by linarith [c₂'.totalLength_nonneg]) s₂.length_nonneg
        have hstop_y : s₂.stop = y := (step_stop_eq_start_of_length_zero s₂ hs2_0).trans hs2_start
        let c₂y : KobayashiChain D y z := ⟨l₂, hstop_y ▸ hl2⟩
        have hlen' : ([] : List (KobayashiStep D)).length + c₂y.steps.length ≤ n := by
          simp [c₂y] at hlen ⊢; omega
        have hc2y_len : c₂y.totalLength = 0 := by
          have : c₂y.totalLength = c₂'.totalLength := rfl; linarith
        exact ih ⟨[], val₁⟩ c₂y hlen' (by linarith)
    | cons s₁ l₁ =>
      cases steps₂ with
      | nil =>
        rcases val₁ with ⟨hs1_start, hl1⟩
        let c₁' : KobayashiChain D s₁.stop z := ⟨l₁, hl1⟩
        have hc2_len : (KobayashiChain.mk [] val₂).totalLength = 0 := by
          simp [KobayashiChain.totalLength_def]
        have hsum0 : s₁.length + c₁'.totalLength = 0 := by
          have h1len : (KobayashiChain.mk (s₁ :: l₁) ⟨hs1_start, hl1⟩).totalLength =
              s₁.length + c₁'.totalLength := by simp [KobayashiChain.totalLength_def, c₁']
          linarith
        have hs1_0 : s₁.length = 0 :=
          le_antisymm (by linarith [c₁'.totalLength_nonneg]) s₁.length_nonneg
        have hstop_x : s₁.stop = x := (step_stop_eq_start_of_length_zero s₁ hs1_0).trans hs1_start
        let c₁x : KobayashiChain D x z := ⟨l₁, hstop_x ▸ hl1⟩
        have hlen' : c₁x.steps.length + ([] : List (KobayashiStep D)).length ≤ n := by
          simp [c₁x] at hlen ⊢; omega
        have hc1x_len : c₁x.totalLength = 0 := by
          have : c₁x.totalLength = c₁'.totalLength := rfl; linarith
        obtain ⟨c, hc⟩ := ih c₁x ⟨[], val₂⟩ hlen' (by linarith)
        exact ⟨c, by rw [hc, hc1x_len, ← hc2_len, hEq]⟩
      | cons s₂ l₂ =>
        rcases val₁ with ⟨hs1_start, hl1⟩
        rcases val₂ with ⟨hs2_start, hl2⟩
        let tail₁ : KobayashiChain D s₁.stop z := ⟨l₁, hl1⟩
        let tail₂ : KobayashiChain D s₂.stop z := ⟨l₂, hl2⟩
        have hc1_eq : (KobayashiChain.mk (s₁ :: l₁) ⟨hs1_start, hl1⟩).totalLength =
            s₁.length + tail₁.totalLength := by simp [KobayashiChain.totalLength_def, tail₁]
        have hc2_eq : (KobayashiChain.mk (s₂ :: l₂) ⟨hs2_start, hl2⟩).totalLength =
            s₂.length + tail₂.totalLength := by simp [KobayashiChain.totalLength_def, tail₂]
        rcases le_total s₁.length s₂.length with hle | hle
        · have hsub_nn : 0 ≤ s₂.length - s₁.length := sub_nonneg.2 hle
          have hsum_s2 : s₁.length + (s₂.length - s₁.length) = s₂.length := by ring
          let p := s₂.split s₁.length_nonneg hsub_nn
          let s₂a := p.1; let s₂b := p.2
          have hs2a_len : s₂a.length = s₁.length := s₂.split_fst_length s₁.length_nonneg hsub_nn
          have hs2b_len : s₂b.length = s₂.length - s₁.length :=
            s₂.split_snd_length s₁.length_nonneg hsub_nn
          have hs2a_start : s₂a.start = y :=
            (s₂.split_fst_start s₁.length_nonneg hsub_nn).trans hs2_start
          have hs2_mid : s₂b.start = s₂a.stop := s₂.split_mid s₁.length_nonneg hsub_nn
          have hs2b_stop : s₂b.stop = s₂.stop :=
            s₂.split_snd_stop s₁.length_nonneg hsub_nn hsum_s2
          have hr_eq : s₁.r = s₂a.r := Real.artanh_injOn
            ⟨by linarith [s₁.hr0], s₁.hr1⟩ ⟨by linarith [s₂a.hr0], s₂a.hr1⟩ hs2a_len.symm
          let sComb := KobayashiStep.convexComb hD s₁ s₂a hs
          let tail₂' : KobayashiChain D s₂a.stop z :=
            ⟨s₂b :: l₂, ⟨hs2_mid, by rw [hs2b_stop]; exact hl2⟩⟩
          have htail2'_len : tail₂'.totalLength = s₂b.length + tail₂.totalLength := by
            simp [KobayashiChain.totalLength_def, tail₂', tail₂]
          have hlen' : tail₁.steps.length + tail₂'.steps.length ≤ n := by
            simp [tail₁, tail₂'] at hlen ⊢; omega
          obtain ⟨cTail, hcTail⟩ := ih tail₁ tail₂' hlen' (by linarith)
          refine ⟨⟨sComb :: cTail.steps,
            ⟨by rw [KobayashiStep.convexComb_start, hs1_start, hs2a_start],
              by rw [KobayashiStep.convexComb_stop hD s₁ s₂a hr_eq hs]; exact cTail.valid⟩⟩, ?_⟩
          rw [KobayashiChain.totalLength_def]
          simp only [List.map_cons, List.sum_cons, sComb, KobayashiStep.convexComb_length]
          rw [← KobayashiChain.totalLength_def, hcTail, hc1_eq]
        · have hsub_nn : 0 ≤ s₁.length - s₂.length := sub_nonneg.2 hle
          have hsum_s1 : s₂.length + (s₁.length - s₂.length) = s₁.length := by ring
          let p := s₁.split s₂.length_nonneg hsub_nn
          let s₁a := p.1; let s₁b := p.2
          have hs1a_len : s₁a.length = s₂.length := s₁.split_fst_length s₂.length_nonneg hsub_nn
          have hs1b_len : s₁b.length = s₁.length - s₂.length :=
            s₁.split_snd_length s₂.length_nonneg hsub_nn
          have hs1a_start : s₁a.start = x :=
            (s₁.split_fst_start s₂.length_nonneg hsub_nn).trans hs1_start
          have hs1_mid : s₁b.start = s₁a.stop := s₁.split_mid s₂.length_nonneg hsub_nn
          have hs1b_stop : s₁b.stop = s₁.stop :=
            s₁.split_snd_stop s₂.length_nonneg hsub_nn hsum_s1
          have hr_eq : s₁a.r = s₂.r := Real.artanh_injOn
            ⟨by linarith [s₁a.hr0], s₁a.hr1⟩ ⟨by linarith [s₂.hr0], s₂.hr1⟩ hs1a_len
          let sComb := KobayashiStep.convexComb hD s₁a s₂ hs
          let tail₁' : KobayashiChain D s₁a.stop z :=
            ⟨s₁b :: l₁, ⟨hs1_mid, by rw [hs1b_stop]; exact hl1⟩⟩
          have htail1'_len : tail₁'.totalLength = s₁b.length + tail₁.totalLength := by
            simp [KobayashiChain.totalLength_def, tail₁', tail₁]
          have hlen' : tail₁'.steps.length + tail₂.steps.length ≤ n := by
            simp [tail₁', tail₂] at hlen ⊢; omega
          obtain ⟨cTail, hcTail⟩ := ih tail₁' tail₂ hlen' (by linarith)
          refine ⟨⟨sComb :: cTail.steps,
            ⟨by rw [KobayashiStep.convexComb_start, hs1a_start, hs2_start],
              by rw [KobayashiStep.convexComb_stop hD s₁a s₂ hr_eq hs]; exact cTail.valid⟩⟩, ?_⟩
          rw [KobayashiChain.totalLength_def]
          simp only [List.map_cons, List.sum_cons, sComb, KobayashiStep.convexComb_length]
          rw [← KobayashiChain.totalLength_def, hcTail, htail1'_len, hs1a_len, hs1b_len, hc1_eq]
          ring

/-- **Condition (C) (convex-combination distance contraction)**: on any open convex domain
$D \subseteq V$, for all $x, y, z \in D$ and $s \in [0, 1]$,
$k_D(s x + (1 - s) y, z) \le \max(k_D(x, z), k_D(y, z))$. -/
theorem kobayashiDistOn_convex_comb_le {D : Set V} (hD_open : IsOpen D) (hD_conv : Convex ℝ D)
    {x y z : V} (hx : x ∈ D) (hy : y ∈ D) (hz : z ∈ D) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    kobayashiDistOn D (s • x + (1 - s) • y) z ≤
      max (kobayashiDistOn D x z) (kobayashiDistOn D y z) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨c₁, hc₁⟩ := exists_kobayashiChain_lt
    (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv hx hz) hε
  obtain ⟨c₂, hc₂⟩ := exists_kobayashiChain_lt
    (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv hy hz) hε
  set L : ℝ := max c₁.totalLength c₂.totalLength
  let c₁' := c₁.pad hz L (le_max_left c₁.totalLength c₂.totalLength)
  let c₂' := c₂.pad hz L (le_max_right c₁.totalLength c₂.totalLength)
  have hlenEq : c₁'.totalLength = c₂'.totalLength := by
    rw [KobayashiChain.pad_totalLength, KobayashiChain.pad_totalLength]
  obtain ⟨c, hc⟩ := exists_kobayashiChain_convex_comb hD_conv hs
    (c₁'.steps.length + c₂'.steps.length) c₁' c₂' le_rfl hlenEq
  have hle := kobayashiDistOn_le_totalLength c
  rw [hc, KobayashiChain.pad_totalLength] at hle
  have hL_lt : L < max (kobayashiDistOn D x z) (kobayashiDistOn D y z) + ε := by
    simp only [L, max_lt_iff]
    exact ⟨by linarith [le_max_left (kobayashiDistOn D x z) (kobayashiDistOn D y z)],
      by linarith [le_max_right (kobayashiDistOn D x z) (kobayashiDistOn D y z)]⟩
  linarith

/-! ### 5. Boundary Divergence and Completeness on Bounded Convex Domains -/

private noncomputable def complexifyRealFunctional (ℓ : StrongDual ℝ V) : StrongDual ℂ V where
  toFun v := (ℓ v : ℂ) - Complex.I * (ℓ (Complex.I • v) : ℂ)
  map_add' u v := by simp only [smul_add, map_add, Complex.ofReal_add]; ring
  map_smul' c v := by
    have hsmul : c • v = c.re • v + c.im • (Complex.I • v) := by
      conv_lhs => rw [← Complex.re_add_im c]
      rw [add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
    have hIsmul : Complex.I • (c • v) = (-c.im) • v + c.re • (Complex.I • v) := by
      rw [← smul_assoc, smul_eq_mul]
      have hIc : Complex.I * c = (((-c.im : ℝ) : ℂ)) + (c.re : ℂ) * Complex.I := by
        apply Complex.ext <;> simp
      rw [hIc, add_smul, Complex.coe_smul, mul_smul, Complex.coe_smul]
    have h1 : ℓ (c • v) = c.re * ℓ v + c.im * ℓ (Complex.I • v) := by
      rw [hsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h2 : ℓ (Complex.I • (c • v)) = (-c.im) * ℓ v + c.re * ℓ (Complex.I • v) := by
      rw [hIsmul, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [RingHom.id_apply, smul_eq_mul, h1, h2]
    apply Complex.ext <;> simp
  cont := (Complex.continuous_ofReal.comp ℓ.continuous).sub
    (continuous_const.mul
      (Complex.continuous_ofReal.comp (ℓ.continuous.comp (continuous_const.smul continuous_id))))

private lemma complexifyRealFunctional_re (ℓ : StrongDual ℝ V) (v : V) :
    (complexifyRealFunctional ℓ v).re = ℓ v := by simp [complexifyRealFunctional]

/-- **Boundary divergence of the Kobayashi distance on open convex domains**: if $D \subseteq V$
is open and convex, $\xi \in \partial D$, $w \in D$, and $x_n \in D$ converges to $\xi$, then
$k_D(x_n, w) \to +\infty$. -/
theorem tendsto_kobayashiDistOn_atTop_of_mem_frontier {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) {ξ w : V} (hξ : ξ ∈ frontier D) (hw : w ∈ D) {x : ℕ → V}
    (hx_mem : ∀ n, x n ∈ D) (hx_lim : Tendsto x atTop (𝓝 ξ)) :
    Tendsto (fun n ↦ kobayashiDistOn D (x n) w) atTop atTop := by
  have hξ_not : ξ ∉ D := fun hmem ↦ by
    have := hξ.2; rw [hD_open.interior_eq] at this; exact this hmem
  obtain ⟨ℓ, hℓ⟩ := geometric_hahn_banach_open_point hD_conv hD_open hξ_not
  let L := complexifyRealFunctional ℓ
  let h : V → ℂ := fun v ↦ Complex.exp (L v - L ξ)
  have hh_diff : DifferentiableOn ℂ h D :=
    (Complex.differentiable_exp.comp (L.differentiable.sub_const (L ξ))).differentiableOn
  have hh_norm : ∀ v : V, ‖h v‖ = Real.exp (ℓ v - ℓ ξ) := fun v ↦ by
    simp only [h, Complex.norm_exp, Complex.sub_re, L, complexifyRealFunctional_re]
  have hh_maps : Set.MapsTo h D (Metric.ball (0 : ℂ) 1) := fun v hv ↦ by
    rw [mem_ball_zero_iff, hh_norm]; exact Real.exp_lt_one_iff.mpr (sub_neg.mpr (hℓ v hv))
  have hh_lim : Tendsto (fun n ↦ ‖h (x n)‖) atTop (𝓝 1) := by
    have hℓ_lim : Tendsto (fun n ↦ ℓ (x n) - ℓ ξ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ ℓ (x n)) atTop (𝓝 (ℓ ξ)) := (ℓ.continuous.tendsto ξ).comp hx_lim
      simpa only [sub_self] using h1.sub_const (ℓ ξ)
    have hexp : Tendsto (fun n ↦ Real.exp (ℓ (x n) - ℓ ξ)) atTop (𝓝 (Real.exp 0)) :=
      (Real.continuous_exp.tendsto 0).comp hℓ_lim
    simpa only [hh_norm, Real.exp_zero] using hexp
  have hhyp_zero : Tendsto (fun n ↦ TauCeti.hyperbolicDist (h (x n)) 0) atTop atTop := by
    have hlog_top : Tendsto (fun n ↦ Real.log ((1 + ‖h (x n)‖) / (1 - ‖h (x n)‖))) atTop atTop := by
      refine Real.tendsto_log_atTop.comp ?_
      have hnum : Tendsto (fun n ↦ 1 + ‖h (x n)‖) atTop (𝓝 2) := by
        simpa only [show (1 : ℝ) + 1 = 2 by norm_num] using
          (tendsto_const_nhds (x := (1 : ℝ))).add hh_lim
      have hden0 : Tendsto (fun n ↦ 1 - ‖h (x n)‖) atTop (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨by simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub hh_lim,
          Eventually.of_forall fun n ↦ sub_pos.mpr (mem_ball_zero_iff.mp (hh_maps (hx_mem n)))⟩
      exact (Filter.Tendsto.pos_mul_atTop (by norm_num : (0 : ℝ) < 2) hnum
        (tendsto_inv_nhdsGT_zero.comp hden0)).congr fun n ↦ (div_eq_mul_inv _ _).symm
    have hhalf := Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2) hlog_top
    refine hhalf.congr fun n ↦ ?_
    rw [TauCeti.hyperbolicDist_zero_right]
    have hlt1 : ‖h (x n)‖ < 1 := mem_ball_zero_iff.mp (hh_maps (hx_mem n))
    exact (Real.artanh_eq_half_log ⟨by linarith [norm_nonneg (h (x n))], hlt1.le⟩).symm
  have hhyp_w : Tendsto (fun n ↦ TauCeti.hyperbolicDist (h (x n)) (h w)) atTop atTop := by
    refine tendsto_atTop_mono (fun n ↦ ?_)
      (hhyp_zero.atTop_add (tendsto_const_nhds (x := -TauCeti.hyperbolicDist (h w) 0)))
    have htri := TauCeti.hyperbolicDist_triangle (hh_maps (hx_mem n))
      (Metric.mem_ball_self zero_lt_one) (hh_maps hw)
    linarith [htri]
  refine tendsto_atTop_mono (fun n ↦ ?_) hhyp_w
  have hcontr := kobayashiDistOn_map_le hh_diff hh_maps
    (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv (hx_mem n) hw)
  rwa [kobayashiDistOn_unitDisc (hh_maps (hx_mem n)) (hh_maps hw)] at hcontr

/-- **Completeness of bounded convex domains in complex Banach spaces**: for any bounded open
convex domain $D$ in a complex Banach space $V$, `Complex.KobayashiDomain D` is a complete
metric space. -/
theorem KobayashiDomain.completeSpace [CompleteSpace V] {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) :
    let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
    CompleteSpace (KobayashiDomain D) := by
  let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  obtain ⟨C, hC⟩ := hD_bdd.subset_closedBall (u 0).val
  let R : ℝ := max C 0 + 1
  have hR : 0 < R := by positivity
  have hD_R : ∀ z ∈ D, ∀ w ∈ D, ‖z - w‖ < 2 * R := fun z hz w hw ↦ by
    have hz' : ‖z - (u 0).val‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hz
    have hw' : ‖w - (u 0).val‖ ≤ C := by simpa [Metric.mem_closedBall, dist_eq_norm] using hC hw
    have htri : ‖z - w‖ ≤ ‖z - (u 0).val‖ + ‖(u 0).val - w‖ := by
      simpa using norm_sub_le_norm_sub_add_norm_sub z (u 0).val w
    rw [norm_sub_rev (u 0).val w] at htri
    linarith [le_max_left C 0]
  have hu_norm_cauchy : CauchySeq (fun n ↦ (u n).val) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (ε / (2 * R)) (div_pos hε (by positivity))
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hlow := artanh_div_le_kobayashiDistOn (by positivity : 0 < 2 * R)
      (fun v hv ↦ by rw [norm_sub_rev]; exact hD_R (u m).val (u m).property v hv)
      (u m).property (u n).property
      (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv (u m).property (u n).property)
    have hdiv_lt : ‖(u m).val - (u n).val‖ / (2 * R) < 1 :=
      (div_lt_one (by positivity)).mpr (hD_R (u m).val (u m).property (u n).val (u n).property)
    have hself := Real.self_le_artanh (div_nonneg (norm_nonneg _) (by positivity)) hdiv_lt
    have hle : ‖(u m).val - (u n).val‖ / (2 * R) < ε / (2 * R) :=
      (hself.trans hlow).trans_lt (hN m hm n hn)
    rw [dist_eq_norm]
    exact (div_lt_div_iff_of_pos_right (by positivity : 0 < 2 * R)).mp hle
  obtain ⟨ξ, hξ_lim⟩ := cauchySeq_tendsto_of_complete hu_norm_cauchy
  have hξ_cl : ξ ∈ closure D :=
    mem_closure_of_tendsto hξ_lim (Eventually.of_forall fun n ↦ (u n).property)
  have hξ_mem : ξ ∈ D := by
    by_contra hξ_not
    have hξ_front : ξ ∈ frontier D := ⟨hξ_cl, by rwa [hD_open.interior_eq]⟩
    have hdiv := tendsto_kobayashiDistOn_atTop_of_mem_frontier hD_open hD_conv hξ_front
      (u 0).property (fun n ↦ (u n).property) hξ_lim
    obtain ⟨M, hM⟩ := hu.isBounded_range.subset_closedBall (u 0)
    have hev : ∀ᶠ n in atTop, M + 1 ≤ kobayashiDistOn D (u n).val (u 0).val :=
      (Filter.tendsto_atTop.mp hdiv) (M + 1)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
    have hle : dist (u N) (u 0) ≤ M := by
      simpa [Metric.mem_closedBall] using hM (Set.mem_range_self N)
    have hge : M + 1 ≤ dist (u N) (u 0) := hN N le_rfl
    linarith
  let ξD : KobayashiDomain D := KobayashiDomain.ofSubtype ⟨ξ, hξ_mem⟩
  refine ⟨ξD, ?_⟩
  let e := KobayashiDomain.homeomorphSubtype hD_open hD_conv hD_bdd
  have hsub_lim : Tendsto (fun n ↦ (u n).toSubtype) atTop (𝓝 ⟨ξ, hξ_mem⟩) :=
    tendsto_subtype_rng.mpr hξ_lim
  have hcomp := (e.symm.continuous.tendsto ⟨ξ, hξ_mem⟩).comp hsub_lim
  exact hcomp.congr fun _ ↦ rfl

/-! ### 6. $(1, \varepsilon)$-Quasi-Geodesics, Length Space, and Finite-Dimensional Geodesicity -/

private noncomputable def evalChainList {D : Set V} :
    List (KobayashiStep D) → V → ℝ → V
  | [], w, _ => w
  | s :: l, w, t =>
    if t ≤ s.length then s.φ (Real.tanh (max 0 t) : ℂ)
    else evalChainList l w (t - s.length)

private lemma evalChainList_mem {D : Set V} :
    ∀ (l : List (KobayashiStep D)) {x w : V},
      w ∈ D → IsKobayashiChainList l x w → ∀ t : ℝ, evalChainList l w t ∈ D
  | [], _, _, hw, _, _ => hw
  | s :: l, _, _, hw, ⟨_, hl⟩, t => by
    simp only [evalChainList]
    split_ifs
    · refine s.hφ.2 ?_
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
      exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    · exact evalChainList_mem l hw hl (t - s.length)

private lemma evalChainList_zero {D : Set V} :
    ∀ (l : List (KobayashiStep D)) {x w : V},
      IsKobayashiChainList l x w → evalChainList l w 0 = x
  | [], _, _, h => h.symm
  | s :: _, _, _, ⟨hs, _⟩ => by
    simp only [evalChainList, s.length_nonneg, ↓reduceIte, max_self, Real.tanh_zero,
      Complex.ofReal_zero]
    exact hs

private lemma chainList_eq_of_sum_zero {D : Set V} :
    ∀ (l : List (KobayashiStep D)) {x w : V},
      IsKobayashiChainList l x w → (l.map KobayashiStep.length).sum = 0 → x = w
  | [], _, _, h, _ => h
  | u :: l, _, _, ⟨hu, hl⟩, hsum => by
    simp only [List.map_cons, List.sum_cons] at hsum
    have hl_nn : 0 ≤ (l.map KobayashiStep.length).sum :=
      List.sum_nonneg fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨v, -, rfl⟩; exact v.length_nonneg
    have hu0 : u.length = 0 := le_antisymm (by linarith) u.length_nonneg
    have hl0 : (l.map KobayashiStep.length).sum = 0 := by linarith
    exact hu.symm.trans ((step_stop_eq_start_of_length_zero u hu0).symm.trans
      (chainList_eq_of_sum_zero l hl hl0))

private lemma evalChainList_ge_sum {D : Set V} :
    ∀ (l : List (KobayashiStep D)) {x w : V},
      IsKobayashiChainList l x w →
      ∀ {t : ℝ}, (l.map KobayashiStep.length).sum ≤ t → evalChainList l w t = w
  | [], _, _, _, _, _ => rfl
  | s :: l, _, _, ⟨_, hl⟩, t, ht => by
    simp only [List.map_cons, List.sum_cons] at ht
    simp only [evalChainList]
    have hsum_nn : 0 ≤ (l.map KobayashiStep.length).sum :=
      List.sum_nonneg fun _ hx ↦ by
        rcases List.mem_map.mp hx with ⟨u, -, rfl⟩; exact u.length_nonneg
    split_ifs with hle
    · have hts : t = s.length := le_antisymm hle (by linarith)
      have hrest0 : (l.map KobayashiStep.length).sum = 0 := by linarith
      rw [hts, max_eq_right s.length_nonneg, KobayashiStep.length_def,
        Real.tanh_artanh ⟨by linarith [s.hr0], s.hr1⟩]
      exact chainList_eq_of_sum_zero l hl hrest0
    · exact evalChainList_ge_sum l hl (by linarith)

private lemma kobayashiDistOn_evalChainList_step {D : Set V} (s : KobayashiStep D) (a b : ℝ) :
    kobayashiDistOn D (s.φ (Real.tanh a : ℂ)) (s.φ (Real.tanh b : ℂ)) ≤ |a - b| := by
  have ha_ball : (Real.tanh a : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  have hb_ball : (Real.tanh b : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  obtain ⟨c₀, -⟩ := exists_kobayashiChain_unitDisc ha_ball hb_ball
  have hcontr := kobayashiDistOn_map_le s.hφ.1 s.hφ.2 ⟨c₀⟩
  rw [kobayashiDistOn_unitDisc ha_ball hb_ball] at hcontr
  have hhyp : TauCeti.hyperbolicDist (Real.tanh a : ℂ) (Real.tanh b : ℂ) = |a - b| := by
    simpa only [one_mul] using
      TauCeti.hyperbolicDist_mul_tanh_of_norm_eq_one (u := (1 : ℂ)) (by simp) a b
  rwa [hhyp] at hcontr

private lemma kobayashiDistOn_evalChainList_le {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) :
    ∀ (l : List (KobayashiStep D)) {x w : V},
      w ∈ D → IsKobayashiChainList l x w →
      ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
        kobayashiDistOn D (evalChainList l w s) (evalChainList l w t) ≤ t - s
  | [], _, _, _, _, _, _, _, hst => by simp only [evalChainList, kobayashiDistOn_self]; linarith
  | u :: l, _, w, hw, ⟨_, hl⟩, s, t, hs, hst => by
    simp only [evalChainList]
    by_cases hs_le : s ≤ u.length
    · by_cases ht_le : t ≤ u.length
      · simp only [hs_le, ht_le, ↓reduceIte, max_eq_right hs, max_eq_right (hs.trans hst)]
        have h := kobayashiDistOn_evalChainList_step u s t
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at h
      · simp only [hs_le, ht_le, ↓reduceIte, max_eq_right hs]
        have h1 := kobayashiDistOn_evalChainList_step u s u.length
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs_le)] at h1
        have hmid_eq : u.φ (Real.tanh u.length : ℂ) = evalChainList l w 0 := by
          rw [KobayashiStep.length_def, Real.tanh_artanh ⟨by linarith [u.hr0], u.hr1⟩,
            evalChainList_zero l hl]; rfl
        have h2 := kobayashiDistOn_evalChainList_le hD_open hD_conv l hw hl
          le_rfl (by linarith : 0 ≤ t - u.length)
        have hmem_s : u.φ (Real.tanh s : ℂ) ∈ D := u.hφ.2 (by
          rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
          exact abs_lt.mpr ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩)
        have htri := kobayashiDistOn_triangle
          (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv hmem_s
            (evalChainList_mem l hw hl 0))
          (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv
            (evalChainList_mem l hw hl 0) (evalChainList_mem l hw hl (t - u.length)))
        rw [hmid_eq] at h1; linarith
    · have ht_gt : ¬ t ≤ u.length := by linarith
      simp only [hs_le, ht_gt, ↓reduceIte]
      have h := kobayashiDistOn_evalChainList_le hD_open hD_conv l hw hl
        (by linarith : 0 ≤ s - u.length) (by linarith : s - u.length ≤ t - u.length)
      linarith

/-- **Existence of $(1, \varepsilon)$-quasi-geodesics in `Complex.KobayashiDomain D`**: on any
bounded open convex domain $D \subseteq V$, for every $\varepsilon > 0$ and all
$x, y \in \mathrm{KobayashiDomain}\; D$, there exist $L \ge 0$ and a curve
$\gamma : \mathbb{R} \to \mathrm{KobayashiDomain}\; D$ on $[0, L]$ with $\gamma(0) = x$,
$\gamma(L) = y$, and `Metric.IsQuasiGeodesic 1 ε γ 0 L`. -/
theorem KobayashiDomain.exists_isQuasiGeodesic {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) (x y : KobayashiDomain D)
    {ε : ℝ} (hε : 0 < ε) :
    let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
    ∃ (L : ℝ) (γ : ℝ → KobayashiDomain D),
      0 ≤ L ∧ γ 0 = x ∧ γ L = y ∧
      Metric.IsQuasiGeodesic 1 ε γ 0 L := by
  let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
  obtain ⟨c, hc_lt⟩ := exists_kobayashiChain_lt
    (nonempty_kobayashiChain_of_isOpen_convex hD_open hD_conv x.property y.property) hε
  let L : ℝ := c.totalLength
  let γ : ℝ → KobayashiDomain D := fun t ↦
    KobayashiDomain.ofSubtype ⟨evalChainList c.steps y.val t,
      evalChainList_mem c.steps y.property c.valid t⟩
  have hγ0 : γ 0 = x := KobayashiDomain.ext (Subtype.ext (evalChainList_zero c.steps c.valid))
  have hγL : γ L = y :=
    KobayashiDomain.ext (Subtype.ext (evalChainList_ge_sum c.steps c.valid le_rfl))
  have hlip : ∀ s ∈ Set.Icc (0 : ℝ) L, ∀ t ∈ Set.Icc (0 : ℝ) L, dist (γ s) (γ t) ≤ |s - t| := by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact kobayashiDistOn_evalChainList_le hD_open hD_conv c.steps y.property c.valid hs.1 hst
    · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact kobayashiDistOn_evalChainList_le hD_open hD_conv c.steps y.property c.valid ht.1 hts
  refine ⟨L, γ, c.totalLength_nonneg, hγ0, hγL,
    ⟨c.totalLength_nonneg, le_rfl, hε.le, fun s hs t ht ↦ ?_⟩⟩
  refine ⟨?_, by simpa using (hlip s hs t ht).trans (by linarith)⟩
  rw [inv_one, one_mul]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t ht s hs (le_of_not_ge hst)
  have h0s : dist (γ 0) (γ s) ≤ s := by
    have := hlip 0 (left_mem_Icc.mpr c.totalLength_nonneg) s hs
    rwa [zero_sub, abs_neg, abs_of_nonneg hs.1] at this
  have htL : dist (γ t) (γ L) ≤ L - t := by
    have := hlip t ht L (right_mem_Icc.mpr c.totalLength_nonneg)
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at this
  have htri : dist x y ≤ dist (γ 0) (γ s) + dist (γ s) (γ t) + dist (γ t) (γ L) := by
    rw [← hγ0, ← hγL]; exact dist_triangle4 _ _ _ _
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  have hL_lt : L < dist x y + ε := hc_lt
  linarith

/-- **Length-space property of `Complex.KobayashiDomain D`**: every bounded open convex domain
in a complex Banach space is a length space for its Kobayashi metric. -/
theorem KobayashiDomain.isLengthSpace [CompleteSpace V] {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) :
    let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
    TauCeti.IsLengthSpace (KobayashiDomain D) := by
  let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
  have _ : CompleteSpace (KobayashiDomain D) :=
    KobayashiDomain.completeSpace hD_open hD_conv hD_bdd
  rw [TauCeti.isLengthSpace_iff_exists_isApproxMidpoint]
  intro x y ε hε
  obtain ⟨L, γ, hL_nn, hγ0, hγL, hqg⟩ :=
    KobayashiDomain.exists_isQuasiGeodesic hD_open hD_conv hD_bdd x y (half_pos hε)
  have hL_lt : L ≤ dist x y + ε / 2 := by
    have hlow := hqg.le_dist (left_mem_Icc.mpr hL_nn) (right_mem_Icc.mpr hL_nn)
    rw [hγ0, hγL, inv_one, one_mul, zero_sub, abs_neg, abs_of_nonneg hL_nn] at hlow
    linarith
  have hmid_mem : L / 2 ∈ Set.Icc (0 : ℝ) L := ⟨by linarith, by linarith⟩
  refine ⟨γ (L / 2), Metric.isApproxMidpoint_iff.mpr ⟨?_, ?_⟩⟩
  · have h1 := hqg.dist_le (left_mem_Icc.mpr hL_nn) hmid_mem
    rw [hγ0, one_mul, zero_sub, abs_neg, abs_of_nonneg hmid_mem.1] at h1; linarith
  · have h2 := hqg.dist_le hmid_mem (right_mem_Icc.mpr hL_nn)
    rw [hγL, one_mul, show L / 2 - L = -(L / 2) by ring, abs_neg, abs_of_nonneg hmid_mem.1] at h2
    linarith

/-- **Properness in finite dimensions**: for any bounded open convex domain $D$ in a
finite-dimensional complex normed space $V$, `Complex.KobayashiDomain D` is a proper metric
space (via Hopf–Rinow). -/
theorem KobayashiDomain.properSpace [FiniteDimensional ℂ V] {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) :
    let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
    ProperSpace (KobayashiDomain D) := by
  let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
  have _ : ProperSpace V := FiniteDimensional.proper ℂ V
  have _ : CompleteSpace (KobayashiDomain D) :=
    KobayashiDomain.completeSpace hD_open hD_conv hD_bdd
  have _ : TauCeti.IsLengthSpace (KobayashiDomain D) :=
    KobayashiDomain.isLengthSpace hD_open hD_conv hD_bdd
  have _ : LocallyCompactSpace {x : V // x ∈ D} := hD_open.locallyCompactSpace
  have hhomeo := KobayashiDomain.homeomorphSubtype hD_open hD_conv hD_bdd
  have _ : LocallyCompactSpace (KobayashiDomain D) :=
    hhomeo.isOpenEmbedding.locallyCompactSpace
  exact TauCeti.IsLengthSpace.properSpace_of_locallyCompactSpace

/-- **Finite-dimensional geodesicity**: for any bounded open convex domain $D$ in a
finite-dimensional complex normed space $V$, `Complex.KobayashiDomain D` is a geodesic metric
space (via Hopf–Rinow). -/
theorem KobayashiDomain.isGeodesicSpace [FiniteDimensional ℂ V] {D : Set V} (hD_open : IsOpen D)
    (hD_conv : Convex ℝ D) (hD_bdd : Bornology.IsBounded D) :
    let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
    TauCeti.IsGeodesicSpace (KobayashiDomain D) := by
  let _ : MetricSpace (KobayashiDomain D) := KobayashiDomain.metricSpace hD_open hD_conv hD_bdd
  have _ : ProperSpace V := FiniteDimensional.proper ℂ V
  have _ : TauCeti.IsLengthSpace (KobayashiDomain D) :=
    KobayashiDomain.isLengthSpace hD_open hD_conv hD_bdd
  have _ : ProperSpace (KobayashiDomain D) :=
    KobayashiDomain.properSpace hD_open hD_conv hD_bdd
  exact TauCeti.IsLengthSpace.isGeodesicSpace_of_properSpace

end DiscsAndChains

/-! ### 7. Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- **Positive witness**: on the open unit disc $\mathbb{D} \subseteq \mathbb{C}$,
$k_{\mathbb{D}}(0, 1/2) = \mathrm{artanh}(1/2) > 0$. -/
theorem kobayashiDistOn_unitDisc_zero_half :
    kobayashiDistOn (Metric.ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) = Real.artanh (1 / 2) ∧
      0 < kobayashiDistOn (Metric.ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) := by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hh : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have heq : kobayashiDistOn (Metric.ball (0 : ℂ) 1) 0 (1 / 2 : ℂ) = Real.artanh (1 / 2) := by
    rw [kobayashiDistOn_unitDisc h0 hh, TauCeti.hyperbolicDist_comm,
      TauCeti.hyperbolicDist_zero_right]
    norm_num
  exact ⟨heq, heq ▸ Real.artanh_pos ⟨by norm_num, by norm_num⟩⟩

/-- **Negative (degeneracy) witness**: on the entire complex plane $\mathbb{C}$, the Kobayashi
pseudodistance vanishes identically; in particular, $k_{\mathbb{C}}(0, 1) = 0$. -/
theorem kobayashiDistOn_univ_zero_one :
    kobayashiDistOn (Set.univ : Set ℂ) 0 1 = 0 := by
  refine le_antisymm ?_ (kobayashiDistOn_nonneg Set.univ 0 1)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  rw [zero_add]
  let r : ℝ := Real.tanh (min ε 1) / 2
  have htanh_pos : 0 < Real.tanh (min ε 1) := by
    rw [← Real.tanh_zero]; exact Real.tanh_strictMono (lt_min hε zero_lt_one)
  have hr_pos : 0 < r := half_pos htanh_pos
  have hr_lt1 : r < 1 := by have := Real.tanh_lt_one (min ε 1); simp only [r]; linarith
  have h1_mem : (1 : ℂ) ∈ Metric.ball (0 : ℂ) (1 / r) := by
    rw [mem_ball_zero_iff, norm_one]; exact (one_lt_div hr_pos).mpr hr_lt1
  have hup := kobayashiDistOn_le_artanh_div (one_div_pos.mpr hr_pos) (Set.subset_univ _) h1_mem
  have hdiv : ‖(1 : ℂ) - 0‖ / (1 / r) = r := by rw [sub_zero, norm_one, one_div_one_div]
  rw [hdiv] at hup
  have hlt : Real.artanh r < Real.artanh (Real.tanh (min ε 1)) :=
    (Real.artanh_lt_artanh_iff ⟨by linarith, hr_lt1⟩
      ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩).mpr (by simp only [r]; linarith)
  rw [Real.artanh_tanh] at hlt
  exact (hup.trans_lt hlt).le.trans (min_le_left ε 1)

/-- Positive witness for `Complex.IsHolomorphicDisc`: the identity map is a holomorphic disc into
the open unit disc `Metric.ball (0 : ℂ) 1`. -/
theorem isHolomorphicDisc_id_unitDisc :
    IsHolomorphicDisc (Metric.ball (0 : ℂ) 1) (id : ℂ → ℂ) :=
  ⟨differentiable_id.differentiableOn, fun _ h ↦ h⟩

/-- Negative witness for `Complex.IsHolomorphicDisc`: $z \mapsto 2 z$ is not a holomorphic disc
into `Metric.ball (0 : ℂ) 1` (since it sends $1/2 \in \mathbb{D}$ to $1 \notin \mathbb{D}$). -/
theorem not_isHolomorphicDisc_two_mul_unitDisc :
    ¬ IsHolomorphicDisc (Metric.ball (0 : ℂ) 1) (fun z : ℂ ↦ 2 * z) := by
  intro h
  have hmem : (1 / 2 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  have h1 := h.2 hmem
  rw [mem_ball_zero_iff] at h1
  norm_num at h1

end Witnesses

end Complex
