/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.ConformalGreen
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Star
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Homotopy.Contractible

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Spiral-Like Planar Domains, Circle Arc Measure, and Spiral Harmonic Models

Develops planar spiral-like and star-like sets (`Complex.IsSpirallike`, `Complex.IsStarlike`),
their contractibility and simple connectivity via explicit logarithmic-spiral deformations, the
maximum circle angular arc measure `Complex.maxAngularArcMeasure` and asymptotic arc measure
`Complex.asymptoticArcMeasure`, antitonicity along inward spirals, exact evaluations on angular
sectors, the unit disc, and $\{\mathrm{Re}\,z > -1\}$, connected-component decomposition and
attainment of the maximal arc length, and harmonicity of rotated logarithmic-spiral sector models,
all under standard Lean axioms.

## Main declarations

* `Complex.IsSpirallike`, `Complex.IsStarlike`: invariance under inward logarithmic spirals
  $z \mapsto a + (z - a) \exp(t e^{-i\sigma})$ ($t \le 0$) and the $\sigma = 0$ star-like case.
* `Complex.contractibleSpace_of_isSpirallike_of_mem`,
  `Complex.isSimplyConnected_of_isSpirallike_of_mem`: contractibility and simple connectivity for
  $|\sigma| < \pi / 2$ when the center lies in the set.
* `Complex.circleAngleSet`, `Complex.maxAngularArcMeasure`, `Complex.asymptoticArcMeasure`:
  circle angle preimages, maximum angular arc measure $\mathcal{A}_{r, W} \in [0, 2\pi]$, and
  asymptotic arc measure $\mathcal{A}_W = \inf_{r > 0} \mathcal{A}_{r, W}$.
* `Complex.maxAngularArcMeasure_antitone`,
  `Complex.tendsto_maxAngularArcMeasure_asymptoticArcMeasure`: antitonicity on $(0, \infty)$ for
  spiral-like sets and convergence $\mathcal{A}_{r, W} \to \mathcal{A}_W$.
* `Complex.maxAngularArcMeasure_openAngleSector`, `Complex.asymptoticArcMeasure_openAngleSector`,
  `Complex.asymptoticArcMeasure_eq_zero_of_isBounded`, `Complex.maxAngularArcMeasure_ball_zero`,
  `Complex.maxAngularArcMeasure_re_gt_neg_one`, `Complex.asymptoticArcMeasure_re_gt_neg_one`:
  exact arc-measure formulas on sectors, bounded sets, the disc, and $\{\mathrm{Re}\,z > -1\}$.
* `Complex.arcCompLeft`, `Complex.arcCompRight`, `Complex.arcComponentMidOffset`,
  `Complex.exists_component_Ioo_of_mem_circleAngleSet`,
  `Complex.exists_max_Ioo_subset_circleAngleSet`: connected components and attainment of
  `Complex.maxAngularArcMeasure`.
* `Complex.spiralSectorModel_eq_re_exp`, `Complex.harmonicAt_spiralSectorModel`: exponential
  real-part identity and harmonicity of the rotated logarithmic-spiral sector model.

## References

* Greg Markowsky, Clayton McDonald, *Complex analytic proofs of two probabilistic theorems*,
  arXiv:2511.03872 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace Metric Set Topology
open scoped Real

namespace Complex

/-! ### Section 1: Spiral-Like and Star-Like Domains -/

/-- A subset `W ⊆ ℂ` is spiral-like of order `σ` with center `a` if it is invariant under the
inward logarithmic spiral semigroup $z \mapsto a + (z - a) \exp(t e^{-i\sigma})$ for all $t \le 0$.
The center `a` is not required to belong to `W`. -/
def IsSpirallike (W : Set ℂ) (a : ℂ) (σ : ℝ) : Prop :=
  ∀ z ∈ W, ∀ t : ℝ, t ≤ 0 →
    a + (z - a) * Complex.exp ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I)) ∈ W

/-- Definitional characterization of `Complex.IsSpirallike`. -/
theorem isSpirallike_def (W : Set ℂ) (a : ℂ) (σ : ℝ) :
    IsSpirallike W a σ ↔ ∀ z ∈ W, ∀ t : ℝ, t ≤ 0 →
      a + (z - a) * Complex.exp ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I)) ∈ W := by rfl

/-- Membership-style characterization of `Complex.IsSpirallike`. -/
@[simp, grind =]
theorem isSpirallike_iff {W : Set ℂ} {a : ℂ} {σ : ℝ} :
    IsSpirallike W a σ ↔ ∀ z ∈ W, ∀ t : ℝ, t ≤ 0 →
      a + (z - a) * Complex.exp ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I)) ∈ W := by rfl

/-- A subset `W ⊆ ℂ` is star-like with center `a` if it is spiral-like of order `0` with
center `a`. -/
def IsStarlike (W : Set ℂ) (a : ℂ) : Prop := IsSpirallike W a 0

/-- Definitional characterization of `Complex.IsStarlike`. -/
theorem isStarlike_def (W : Set ℂ) (a : ℂ) : IsStarlike W a ↔ IsSpirallike W a 0 := by rfl

/-- Real-scaling characterization of `Complex.IsStarlike`. -/
theorem isStarlike_iff_smul {W : Set ℂ} {a : ℂ} :
    IsStarlike W a ↔ ∀ z ∈ W, ∀ s : ℝ, 0 < s → s ≤ 1 → a + (s : ℂ) * (z - a) ∈ W :=
  ⟨fun h z hz s hs0 hs1 ↦ by
    simpa [← Complex.ofReal_exp, Real.exp_log hs0, mul_comm] using
      h z hz (Real.log s) (Real.log_nonpos hs0.le hs1),
   fun h z hz t ht ↦ by
    simpa [← Complex.ofReal_exp, mul_comm] using
      h z hz (Real.exp t) (Real.exp_pos t) (Real.exp_le_one_iff.mpr ht)⟩

/-- When `a ∈ W`, `Complex.IsStarlike W a` is equivalent to `StarConvex ℝ a W`. -/
theorem isStarlike_iff_starConvex_of_mem {W : Set ℂ} {a : ℂ} (ha : a ∈ W) :
    IsStarlike W a ↔ StarConvex ℝ a W := by
  rw [isStarlike_iff_smul]
  refine ⟨fun h z hz u v hu hv huv ↦ ?_, fun h z hz s hs0 hs1 ↦ ?_⟩
  · rcases hv.eq_or_lt with rfl | hv_pos
    · simpa [show u = 1 by linarith] using ha
    · have hcomb : u • a + v • z = a + (v : ℂ) * (z - a) := by
        rw [show u = 1 - v by linarith, Complex.real_smul, Complex.real_smul]; push_cast; ring
      exact hcomb ▸ h z hz v hv_pos (by linarith)
  · have hcomb : a + (s : ℂ) * (z - a) = (1 - s) • a + s • z := by
      rw [Complex.real_smul, Complex.real_smul]; push_cast; ring
    exact hcomb ▸ h hz (by linarith) hs0.le (by ring)

/-- Every convex subset of `ℂ` containing `a` is star-like with center `a`. -/
theorem isStarlike_of_convex {W : Set ℂ} {a : ℂ} (hW : Convex ℝ W) (ha : a ∈ W) :
    IsStarlike W a :=
  (isStarlike_iff_starConvex_of_mem ha).mpr (hW.starConvex ha)

/-- Every open angular sector `Complex.openAngleSector θ₁ θ₂` is star-like with center `0`. -/
theorem isStarlike_openAngleSector (θ₁ θ₂ : ℝ) : IsStarlike (openAngleSector θ₁ θ₂) 0 := by
  rw [isStarlike_iff_smul]
  intro z hz s hs0 _
  rw [mem_openAngleSector_iff] at hz ⊢
  rw [show (0 : ℂ) + (s : ℂ) * (z - 0) = (s : ℂ) * z by ring, Complex.arg_ofReal_mul hs0 z]
  exact ⟨mul_ne_zero (Complex.ofReal_ne_zero.mpr hs0.ne') hz.1, hz.2⟩

private lemma cos_pos_of_abs_lt_pi_div_two {σ : ℝ} (hσ : |σ| < Real.pi / 2) : 0 < Real.cos σ :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp hσ)

private lemma exp_neg_mul_I_eq (σ : ℝ) :
    Complex.exp (-(σ : ℂ) * Complex.I) = (Real.cos σ : ℂ) - (Real.sin σ : ℂ) * Complex.I := by
  rw [show -(σ : ℂ) * Complex.I = ((-σ : ℝ) : ℂ) * Complex.I by push_cast; rfl,
    Complex.exp_ofReal_mul_I]
  simp only [Real.cos_neg, Real.sin_neg, ofReal_neg, neg_mul, sub_eq_add_neg]

private lemma norm_exp_spiral (t σ : ℝ) :
    ‖Complex.exp ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I))‖ = Real.exp (t * Real.cos σ) := by
  rw [Complex.norm_exp, exp_neg_mul_I_eq]
  simp only [mul_re, ofReal_re, ofReal_im, sub_re, sub_im, I_re, I_im, mul_zero, mul_one,
    zero_mul, sub_zero]

/-- Every open disc `Metric.ball (0 : ℂ) R` is spiral-like of order `σ` with center `0` whenever
`|σ| < π / 2`. -/
theorem isSpirallike_ball_zero (R : ℝ) {σ : ℝ} (hσ : |σ| < Real.pi / 2) :
    IsSpirallike (Metric.ball (0 : ℂ) R) 0 σ := fun z hz t ht ↦ by
  rw [mem_ball_zero_iff] at hz ⊢
  have hexp_le : Real.exp (t * Real.cos σ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg ht (cos_pos_of_abs_lt_pi_div_two hσ).le)
  rw [zero_add, sub_zero, norm_mul, norm_exp_spiral]
  exact (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg z)).trans_lt (by linarith)

/-- The intersection of two sets spiral-like of the same order and center is again spiral-like. -/
theorem isSpirallike_inter {W₁ W₂ : Set ℂ} {a : ℂ} {σ : ℝ}
    (h₁ : IsSpirallike W₁ a σ) (h₂ : IsSpirallike W₂ a σ) : IsSpirallike (W₁ ∩ W₂) a σ :=
  fun z hz t ht ↦ ⟨h₁ z hz.1 t ht, h₂ z hz.2 t ht⟩

/-- Translation by `a` relates spiral-likeness around `0` to spiral-likeness around `a`. -/
theorem isSpirallike_translate_iff {W : Set ℂ} {a : ℂ} {σ : ℝ} :
    IsSpirallike ((· + a) '' W) a σ ↔ IsSpirallike W 0 σ := by
  constructor
  · intro h z hz t ht
    obtain ⟨w, hw, heq⟩ := h (z + a) ⟨z, hz, rfl⟩ t ht
    have hzw : w =
        (0 : ℂ) + (z - 0) * Complex.exp ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I)) :=
      add_right_cancel (b := a) (by linear_combination heq)
    rwa [← hzw]
  · intro h z' hz' t ht
    rcases hz' with ⟨z, hz, rfl⟩
    exact ⟨(0 : ℂ) + (z - 0) * Complex.exp ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I)),
      h z hz t ht, by ring⟩

private def spiralContractionFactor (σ s : ℝ) : ℂ :=
  if s ≤ 0 then 0
  else Complex.exp (((Real.log s / Real.cos σ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I))

private lemma continuous_spiralContractionFactor {σ : ℝ} (hσ : |σ| < Real.pi / 2) :
    Continuous (spiralContractionFactor σ) := by
  have hcos := cos_pos_of_abs_lt_pi_div_two hσ
  rw [continuous_iff_continuousAt]
  intro s
  rcases lt_trichotomy s 0 with hs | rfl | hs
  · refine (continuousAt_const (y := (0 : ℂ))).congr ?_
    filter_upwards [Iio_mem_nhds hs] with u hu
    simp only [spiralContractionFactor, le_of_lt hu, ↓reduceIte]
  · refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε, hε, fun u hu ↦ ?_⟩
    rw [Real.dist_eq, sub_zero] at hu
    simp only [spiralContractionFactor, le_rfl, ↓reduceIte, dist_zero_right]
    by_cases hu0 : u ≤ 0
    · simpa only [hu0, ↓reduceIte, norm_zero] using hε
    · simp only [hu0, ↓reduceIte]
      rw [norm_exp_spiral, div_mul_cancel₀ _ hcos.ne', Real.exp_log (lt_of_not_ge hu0)]
      exact (le_abs_self u).trans_lt hu
  · have hcont : ContinuousAt (fun u : ℝ ↦ Complex.exp
        (((Real.log u / Real.cos σ : ℝ) : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I))) s :=
      Complex.continuous_exp.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp
          ((Real.continuousAt_log hs.ne').div_const (Real.cos σ))).mul continuousAt_const)
    refine hcont.congr ?_
    filter_upwards [Ioi_mem_nhds hs] with u hu
    simp only [spiralContractionFactor, not_le.mpr hu, ↓reduceIte]

/-- Every spiral-like subset of `ℂ` of order `|σ| < π / 2` containing its center `a` is
contractible via the explicit logarithmic-spiral deformation to `a`. -/
theorem contractibleSpace_of_isSpirallike_of_mem {W : Set ℂ} {a : ℂ} {σ : ℝ}
    (ha : a ∈ W) (hσ : |σ| < Real.pi / 2) (hW : IsSpirallike W a σ) :
    ContractibleSpace W := by
  have hcos := cos_pos_of_abs_lt_pi_div_two hσ
  refine (contractible_iff_id_nullhomotopic W).mpr ⟨⟨a, ha⟩, ⟨⟨⟨fun p : unitInterval × W ↦
    ⟨a + (p.2.val - a) * spiralContractionFactor σ (1 - p.1.val), ?_⟩, ?_⟩, ?_, ?_⟩⟩⟩
  · by_cases h1 : 1 - p.1.val ≤ 0
    · simpa only [spiralContractionFactor, h1, ↓reduceIte, mul_zero, add_zero] using ha
    · have ht : Real.log (1 - p.1.val) / Real.cos σ ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg
          (Real.log_nonpos (lt_of_not_ge h1).le (by linarith [p.1.property.1])) hcos.le
      simpa only [spiralContractionFactor, h1, ↓reduceIte] using hW p.2.val p.2.property _ ht
  · exact (continuous_const.add (((continuous_subtypeVal.comp continuous_snd).sub
      continuous_const).mul ((continuous_spiralContractionFactor hσ).comp
        (continuous_const.sub (continuous_subtypeVal.comp continuous_fst))))).subtype_mk _
  · intro x; ext; simp [spiralContractionFactor, show ¬((1 : ℝ) ≤ 0) by norm_num]
  · intro x; ext; simp [spiralContractionFactor]

/-- Every spiral-like subset of `ℂ` of order `|σ| < π / 2` containing its center `a` is simply
connected. -/
theorem isSimplyConnected_of_isSpirallike_of_mem {W : Set ℂ} {a : ℂ} {σ : ℝ}
    (ha : a ∈ W) (hσ : |σ| < Real.pi / 2) (hW : IsSpirallike W a σ) : IsSimplyConnected W := by
  let _ : ContractibleSpace W := contractibleSpace_of_isSpirallike_of_mem ha hσ hW
  exact SimplyConnectedSpace.ofContractible W

/-! ### Section 2: Circle Angle Sets, Maximum Arc Measure, and Asymptotic Arc Measure -/

/-- The set of angles `θ ∈ ℝ` such that `circleMap 0 r θ = r e^{iθ}` lies in `W`. -/
def circleAngleSet (r : ℝ) (W : Set ℂ) : Set ℝ := {θ : ℝ | circleMap 0 r θ ∈ W}

/-- Definitional expansion of `Complex.circleAngleSet`. -/
theorem circleAngleSet_def (r : ℝ) (W : Set ℂ) :
    circleAngleSet r W = {θ : ℝ | circleMap 0 r θ ∈ W} := by rfl

/-- Membership characterization for `Complex.circleAngleSet`. -/
@[simp, grind =]
theorem mem_circleAngleSet_iff {r : ℝ} {W : Set ℂ} {θ : ℝ} :
    θ ∈ circleAngleSet r W ↔ circleMap 0 r θ ∈ W := by rfl

/-- For open `W ⊆ ℂ`, `Complex.circleAngleSet r W` is an open subset of `ℝ`. -/
theorem isOpen_circleAngleSet {r : ℝ} {W : Set ℂ} (hW : IsOpen W) : IsOpen (circleAngleSet r W) :=
  hW.preimage (continuous_circleMap 0 r)

/-- `Complex.circleAngleSet r W` is invariant under shifts by `2π`. -/
theorem circleAngleSet_periodic (r : ℝ) (W : Set ℂ) (θ : ℝ) :
    θ + 2 * Real.pi ∈ circleAngleSet r W ↔ θ ∈ circleAngleSet r W := by
  simp only [mem_circleAngleSet_iff, periodic_circleMap 0 r θ]

/-- `Complex.circleAngleSet r W` is invariant under integer multiples of `2π`. -/
theorem circleAngleSet_add_int_mul_two_pi (r : ℝ) (W : Set ℂ) (θ : ℝ) (k : ℤ) :
    θ + k * (2 * Real.pi) ∈ circleAngleSet r W ↔ θ ∈ circleAngleSet r W := by
  simp only [mem_circleAngleSet_iff, (periodic_circleMap 0 r).int_mul k θ]

/-- The maximum angular arc measure $\mathcal{A}_{r, W} \in [0, 2\pi]$ of a planar set `W` on the
circle of radius `r`, defined as the supremum of lengths `b - a ≤ 2π` of open intervals
`Set.Ioo a b ⊆ circleAngleSet r W`. -/
def maxAngularArcMeasure (r : ℝ) (W : Set ℂ) : ℝ :=
  sSup {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
    Set.Ioo a b ⊆ circleAngleSet r W ∧ L = b - a}

/-- Definitional formula for `Complex.maxAngularArcMeasure`. -/
theorem maxAngularArcMeasure_def (r : ℝ) (W : Set ℂ) :
    maxAngularArcMeasure r W = sSup {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
      Set.Ioo a b ⊆ circleAngleSet r W ∧ L = b - a} := by rfl

private lemma maxAngularArcMeasure_set_nonempty (r : ℝ) (W : Set ℂ) :
    ({L : ℝ | L = 0 ∨ ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
      Set.Ioo a b ⊆ circleAngleSet r W ∧ L = b - a}).Nonempty := ⟨0, Or.inl rfl⟩

private lemma maxAngularArcMeasure_set_bddAbove (r : ℝ) (W : Set ℂ) :
    BddAbove {L : ℝ | L = 0 ∨ ∃ a b : ℝ, a ≤ b ∧ b - a ≤ 2 * Real.pi ∧
      Set.Ioo a b ⊆ circleAngleSet r W ∧ L = b - a} := by
  refine ⟨2 * Real.pi, fun _ hL ↦ ?_⟩
  rcases hL with rfl | ⟨_, _, _, hlen, _, rfl⟩
  · positivity
  · exact hlen

/-- `Complex.maxAngularArcMeasure r W` is always nonnegative. -/
theorem maxAngularArcMeasure_nonneg (r : ℝ) (W : Set ℂ) : 0 ≤ maxAngularArcMeasure r W :=
  le_csSup (maxAngularArcMeasure_set_bddAbove r W) (Or.inl rfl)

/-- `Complex.maxAngularArcMeasure r W` is always bounded above by `2π`. -/
theorem maxAngularArcMeasure_le_two_pi (r : ℝ) (W : Set ℂ) :
    maxAngularArcMeasure r W ≤ 2 * Real.pi :=
  csSup_le (maxAngularArcMeasure_set_nonempty r W) fun _ hL ↦ by
    rcases hL with rfl | ⟨_, _, _, hlen, _, rfl⟩
    · positivity
    · exact hlen

/-- Any open angular arc `Set.Ioo a b ⊆ circleAngleSet r W` of length `b - a ≤ 2π` gives a lower
bound on `Complex.maxAngularArcMeasure r W`. -/
theorem le_maxAngularArcMeasure_of_Ioo_subset {r : ℝ} {W : Set ℂ} {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi) (hsub : Set.Ioo a b ⊆ circleAngleSet r W) :
    b - a ≤ maxAngularArcMeasure r W :=
  le_csSup (maxAngularArcMeasure_set_bddAbove r W) (Or.inr ⟨a, b, hab, hlen, hsub, rfl⟩)

/-- Upper-bound characterization for `Complex.maxAngularArcMeasure`. -/
theorem maxAngularArcMeasure_le_iff {r : ℝ} {W : Set ℂ} {M : ℝ} (hM : 0 ≤ M) :
    maxAngularArcMeasure r W ≤ M ↔
      ∀ a b : ℝ, a ≤ b → b - a ≤ 2 * Real.pi → Set.Ioo a b ⊆ circleAngleSet r W → b - a ≤ M :=
  ⟨fun h _ _ hab hlen hsub ↦ (le_maxAngularArcMeasure_of_Ioo_subset hab hlen hsub).trans h,
   fun h ↦ csSup_le (maxAngularArcMeasure_set_nonempty r W) fun _ hL ↦ by
     rcases hL with rfl | ⟨a, b, hab, hlen, hsub, rfl⟩
     · exact hM
     · exact h a b hab hlen hsub⟩

/-- Monotonicity of `Complex.maxAngularArcMeasure` with respect to set inclusion. -/
theorem maxAngularArcMeasure_mono {r : ℝ} {W₁ W₂ : Set ℂ} (hsub : W₁ ⊆ W₂) :
    maxAngularArcMeasure r W₁ ≤ maxAngularArcMeasure r W₂ :=
  (maxAngularArcMeasure_le_iff (maxAngularArcMeasure_nonneg r W₂)).mpr fun _ _ hab hlen hIoo ↦
    le_maxAngularArcMeasure_of_Ioo_subset hab hlen (hIoo.trans fun _ hθ ↦ hsub hθ)

/-- If `W` is disjoint from the circle `Metric.sphere 0 r` (`r ≥ 0`), then
`Complex.maxAngularArcMeasure r W = 0`. -/
theorem maxAngularArcMeasure_eq_zero_of_disjoint {r : ℝ} {W : Set ℂ} (hr : 0 ≤ r)
    (hdisj : Disjoint (Metric.sphere (0 : ℂ) r) W) : maxAngularArcMeasure r W = 0 := by
  refine le_antisymm ((maxAngularArcMeasure_le_iff le_rfl).mpr fun a b hab _ hsub ↦ ?_)
    (maxAngularArcMeasure_nonneg r W)
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  · exact (Set.disjoint_left.mp hdisj (circleMap_mem_sphere 0 hr ((a + b) / 2))
      (hsub ⟨by linarith, by linarith⟩)).elim

/-- If the circle `Metric.sphere 0 r` (`r ≥ 0`) is contained in `W`, then
`Complex.maxAngularArcMeasure r W = 2π`. -/
theorem maxAngularArcMeasure_eq_two_pi_of_sphere_subset {r : ℝ} {W : Set ℂ} (hr : 0 ≤ r)
    (hsub : Metric.sphere (0 : ℂ) r ⊆ W) : maxAngularArcMeasure r W = 2 * Real.pi := by
  refine le_antisymm (maxAngularArcMeasure_le_two_pi r W) ?_
  simpa using le_maxAngularArcMeasure_of_Ioo_subset (r := r) (W := W) (a := 0) (b := 2 * Real.pi)
    (by positivity) (by linarith) fun θ _ ↦ hsub (circleMap_mem_sphere 0 hr θ)

/-- The asymptotic angular arc measure $\mathcal{A}_W = \inf_{r > 0} \mathcal{A}_{r, W}$ of a
planar set `W`. -/
def asymptoticArcMeasure (W : Set ℂ) : ℝ :=
  sInf ((fun r ↦ maxAngularArcMeasure r W) '' Set.Ioi (0 : ℝ))

/-- Definitional formula for `Complex.asymptoticArcMeasure`. -/
theorem asymptoticArcMeasure_def (W : Set ℂ) :
    asymptoticArcMeasure W = sInf ((fun r ↦ maxAngularArcMeasure r W) '' Set.Ioi (0 : ℝ)) := by rfl

private lemma asymptoticArcMeasure_set_nonempty (W : Set ℂ) :
    ((fun r ↦ maxAngularArcMeasure r W) '' Set.Ioi (0 : ℝ)).Nonempty :=
  ⟨maxAngularArcMeasure 1 W, 1, zero_lt_one, rfl⟩

private lemma asymptoticArcMeasure_set_bddBelow (W : Set ℂ) :
    BddBelow ((fun r ↦ maxAngularArcMeasure r W) '' Set.Ioi (0 : ℝ)) :=
  ⟨0, by rintro _ ⟨r, _, rfl⟩; exact maxAngularArcMeasure_nonneg r W⟩

/-- `Complex.asymptoticArcMeasure W` is always nonnegative. -/
theorem asymptoticArcMeasure_nonneg (W : Set ℂ) : 0 ≤ asymptoticArcMeasure W :=
  le_csInf (asymptoticArcMeasure_set_nonempty W) fun _ ⟨_, _, hr⟩ ↦
    hr ▸ maxAngularArcMeasure_nonneg _ W

/-- For every `r > 0`, `Complex.asymptoticArcMeasure W ≤ Complex.maxAngularArcMeasure r W`. -/
theorem asymptoticArcMeasure_le_maxAngularArcMeasure {r : ℝ} (hr : 0 < r) (W : Set ℂ) :
    asymptoticArcMeasure W ≤ maxAngularArcMeasure r W :=
  csInf_le (asymptoticArcMeasure_set_bddBelow W) ⟨r, hr, rfl⟩

/-- `Complex.asymptoticArcMeasure W` is always bounded above by `2π`. -/
theorem asymptoticArcMeasure_le_two_pi (W : Set ℂ) : asymptoticArcMeasure W ≤ 2 * Real.pi :=
  (asymptoticArcMeasure_le_maxAngularArcMeasure zero_lt_one W).trans
    (maxAngularArcMeasure_le_two_pi 1 W)

/-- Monotonicity of `Complex.asymptoticArcMeasure` with respect to set inclusion. -/
theorem asymptoticArcMeasure_mono {W₁ W₂ : Set ℂ} (hsub : W₁ ⊆ W₂) :
    asymptoticArcMeasure W₁ ≤ asymptoticArcMeasure W₂ :=
  le_csInf (asymptoticArcMeasure_set_nonempty W₂) fun _ ⟨_, hr, h⟩ ↦
    h ▸ (asymptoticArcMeasure_le_maxAngularArcMeasure hr W₁).trans (maxAngularArcMeasure_mono hsub)

/-- Exact action of the inward logarithmic spiral contraction on the circle parametrization
`circleMap 0 r₂ θ`. -/
theorem circleMap_mul_spiralExp {r₁ r₂ σ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hσ : |σ| < Real.pi / 2) (θ : ℝ) :
    circleMap 0 r₂ θ *
        Complex.exp (((Real.log (r₁ / r₂) / Real.cos σ : ℝ) : ℂ) *
          Complex.exp (-(σ : ℂ) * Complex.I)) =
      circleMap 0 r₁ (θ - Real.log (r₁ / r₂) / Real.cos σ * Real.sin σ) := by
  have hcos := cos_pos_of_abs_lt_pi_div_two hσ
  set t : ℝ := Real.log (r₁ / r₂) / Real.cos σ
  have hprod : ((t : ℂ) * Complex.exp (-(σ : ℂ) * Complex.I)) =
      ((Real.log (r₁ / r₂) : ℝ) : ℂ) + ((-(t * Real.sin σ) : ℝ) : ℂ) * Complex.I := by
    rw [exp_neg_mul_I_eq]
    have htcos : t * Real.cos σ = Real.log (r₁ / r₂) := div_mul_cancel₀ _ hcos.ne'
    apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, sub_re, sub_im, add_re, I_re, I_im, mul_zero,
        mul_one, zero_mul, sub_zero, add_zero, htcos]
    · simp only [mul_im, ofReal_re, ofReal_im, sub_re, sub_im, add_im, I_re, I_im, mul_zero,
        mul_one, zero_mul, zero_sub, zero_add, add_zero, mul_neg]
  rw [circleMap_zero, circleMap_zero, hprod, Complex.exp_add, ← Complex.ofReal_exp,
    Real.exp_log (div_pos hr₁ hr₂)]
  have hmul_r : (r₂ : ℂ) * ((r₁ / r₂ : ℝ) : ℂ) = (r₁ : ℂ) := by
    rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hr₂.ne']
  calc
    (r₂ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
        (((r₁ / r₂ : ℝ) : ℂ) * Complex.exp (((-(t * Real.sin σ) : ℝ) : ℂ) * Complex.I))
        = ((r₂ : ℂ) * ((r₁ / r₂ : ℝ) : ℂ)) *
            (Complex.exp ((θ : ℂ) * Complex.I) *
              Complex.exp (((-(t * Real.sin σ) : ℝ) : ℂ) * Complex.I)) := by ring
    _ = (r₁ : ℂ) * Complex.exp (((θ - t * Real.sin σ : ℝ) : ℂ) * Complex.I) := by
          rw [hmul_r, ← Complex.exp_add]; congr 2; push_cast; ring

/-- Inward spiral transport of angles in `Complex.circleAngleSet` from radius `r₂` to `r₁ ≤ r₂`. -/
theorem mem_circleAngleSet_of_isSpirallike {W : Set ℂ} {σ r₁ r₂ θ : ℝ}
    (hσ : |σ| < Real.pi / 2) (hW : IsSpirallike W 0 σ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂)
    (hθ : θ ∈ circleAngleSet r₂ W) :
    θ - Real.log (r₁ / r₂) / Real.cos σ * Real.sin σ ∈ circleAngleSet r₁ W := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr₁₂
  have ht : Real.log (r₁ / r₂) / Real.cos σ ≤ 0 := div_nonpos_of_nonpos_of_nonneg
    (Real.log_nonpos (div_pos hr₁ hr₂).le ((div_le_one hr₂).mpr hr₁₂))
    (cos_pos_of_abs_lt_pi_div_two hσ).le
  have hmem := hW (circleMap 0 r₂ θ) hθ (Real.log (r₁ / r₂) / Real.cos σ) ht
  rwa [zero_add, sub_zero, circleMap_mul_spiralExp hr₁ hr₂ hσ θ] at hmem

/-- For any spiral-like set `W` of order `|σ| < π / 2` centered at `0`, the maximum angular arc
measure $r \mapsto \mathcal{A}_{r, W}$ is antitone on $(0, \infty)$. -/
theorem maxAngularArcMeasure_antitone {W : Set ℂ} {σ r₁ r₂ : ℝ}
    (hσ : |σ| < Real.pi / 2) (hW : IsSpirallike W 0 σ) (hr₁ : 0 < r₁) (hr₁₂ : r₁ ≤ r₂) :
    maxAngularArcMeasure r₂ W ≤ maxAngularArcMeasure r₁ W := by
  rw [maxAngularArcMeasure_le_iff (maxAngularArcMeasure_nonneg r₁ W)]
  intro a b hab hlen hsub
  let δ : ℝ := Real.log (r₁ / r₂) / Real.cos σ * Real.sin σ
  have hsub' : Set.Ioo (a - δ) (b - δ) ⊆ circleAngleSet r₁ W := fun φ hφ ↦ by
    have hθ : φ + δ ∈ circleAngleSet r₂ W := hsub ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
    have hres := mem_circleAngleSet_of_isSpirallike hσ hW hr₁ hr₁₂ hθ
    rwa [show φ + δ - Real.log (r₁ / r₂) / Real.cos σ * Real.sin σ = φ by dsimp [δ]; ring] at hres
  linarith [le_maxAngularArcMeasure_of_Ioo_subset (a := a - δ) (b := b - δ)
    (by linarith) (by linarith) hsub']

/-- For any spiral-like set `W` of order `|σ| < π / 2` centered at `0`,
$\mathcal{A}_{r, W} \to \mathcal{A}_W$ as $r \to +\infty$. -/
theorem tendsto_maxAngularArcMeasure_asymptoticArcMeasure {W : Set ℂ} {σ : ℝ}
    (hσ : |σ| < Real.pi / 2) (hW : IsSpirallike W 0 σ) :
    Filter.Tendsto (fun r ↦ maxAngularArcMeasure r W) Filter.atTop
      (𝓝 (asymptoticArcMeasure W)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨_, ⟨r₀, hr₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (asymptoticArcMeasure_set_nonempty W) (lt_add_of_pos_right (asymptoticArcMeasure W) hε)
  refine ⟨r₀, fun r hr ↦ ?_⟩
  have hlow := asymptoticArcMeasure_le_maxAngularArcMeasure (hr₀.trans_le hr) W
  have hhigh := maxAngularArcMeasure_antitone hσ hW hr₀ hr
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlow)]
  linarith

/-! ### Section 3: Exact Evaluations on Sectors, Bounded Sets, the Disc, and a Half-Plane -/

private lemma exists_shift_Ico (c x : ℝ) :
    ∃ k : ℤ, c ≤ x - k * (2 * Real.pi) ∧ x - k * (2 * Real.pi) < c + 2 * Real.pi := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  exact ⟨⌊(x - c) / (2 * Real.pi)⌋,
    by linarith [(le_div_iff₀ h2pi).mp (Int.floor_le ((x - c) / (2 * Real.pi)))],
    by linarith [(div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one ((x - c) / (2 * Real.pi)))]⟩

private lemma arg_circleMap_zero {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    (circleMap 0 r θ).arg = θ := by
  rw [circleMap_zero, Complex.exp_mul_I]
  exact Complex.arg_mul_cos_add_sin_mul_I hr hθ

private lemma mem_circleAngleSet_openAngleSector_iff_of_mem_Ioc {α r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ioc (-Real.pi) Real.pi) :
    θ ∈ circleAngleSet r (openAngleSector (-(α / 2)) (α / 2)) ↔ -(α / 2) < θ ∧ θ < α / 2 := by
  rw [mem_circleAngleSet_iff, mem_openAngleSector_iff, arg_circleMap_zero hr hθ]
  exact and_iff_right (circleMap_ne_center hr.ne')

/-- For `0 < α ≤ 2π` and `r > 0`, the symmetric open sector `openAngleSector (-(α / 2)) (α / 2)`
has maximum angular arc measure equal to `α` at every radius `r`. -/
theorem maxAngularArcMeasure_openAngleSector {α r : ℝ} (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi)
    (hr : 0 < r) : maxAngularArcMeasure r (openAngleSector (-(α / 2)) (α / 2)) = α := by
  refine le_antisymm ?_ ?_
  · rw [maxAngularArcMeasure_le_iff hα0.le]
    intro a b hab _ hsub
    rcases hab.eq_or_lt with rfl | hlt
    · linarith
    · obtain ⟨k, ha'_low, ha'_high⟩ := exists_shift_Ico (-Real.pi) a
      have ha'_lt_pi : a - k * (2 * Real.pi) < Real.pi := by linarith
      have hsub' : Set.Ioo (a - k * (2 * Real.pi)) (b - k * (2 * Real.pi)) ⊆
          circleAngleSet r (openAngleSector (-(α / 2)) (α / 2)) := fun θ hθ ↦
        (circleAngleSet_add_int_mul_two_pi r _ θ k).mp
          (hsub ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
      have hcontra : ∀ c : ℝ, a - k * (2 * Real.pi) < c → c ≤ Real.pi →
          (c ≤ -(α / 2) ∨ α / 2 ≤ a - k * (2 * Real.pi)) → False := fun c hc hc_pi hdisj ↦ by
        have hmin_gt : a - k * (2 * Real.pi) < min (b - k * (2 * Real.pi)) c :=
          lt_min (by linarith) hc
        have hmin_l := min_le_left (b - k * (2 * Real.pi)) c
        have hmin_r := min_le_right (b - k * (2 * Real.pi)) c
        let m : ℝ := (a - k * (2 * Real.pi) + min (b - k * (2 * Real.pi)) c) / 2
        have hm := (mem_circleAngleSet_openAngleSector_iff_of_mem_Ioc hr
          (⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩ : m ∈ Set.Ioc (-Real.pi) Real.pi)).mp
          (hsub' ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩)
        dsimp [m] at hm; rcases hdisj with h | h <;> linarith
      by_cases h1 : a - k * (2 * Real.pi) < -(α / 2)
      · exact (hcontra (-(α / 2)) h1 (by linarith) (Or.inl le_rfl)).elim
      · by_cases h2 : a - k * (2 * Real.pi) < α / 2
        · have hnot : α / 2 ∉ circleAngleSet r (openAngleSector (-(α / 2)) (α / 2)) := by
            rw [mem_circleAngleSet_openAngleSector_iff_of_mem_Ioc hr ⟨by linarith, by linarith⟩]
            exact fun h ↦ lt_irrefl _ h.2
          have hb'_le : b - k * (2 * Real.pi) ≤ α / 2 :=
            by_contra fun hb'_gt ↦ hnot (hsub' ⟨h2, lt_of_not_ge hb'_gt⟩)
          linarith
        · exact (hcontra Real.pi ha'_lt_pi le_rfl (Or.inr (le_of_not_gt h2))).elim
  · have hIoo : Set.Ioo (-(α / 2)) (α / 2) ⊆
        circleAngleSet r (openAngleSector (-(α / 2)) (α / 2)) := fun θ hθ ↦
      (mem_circleAngleSet_openAngleSector_iff_of_mem_Ioc hr
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩).mpr hθ
    linarith [le_maxAngularArcMeasure_of_Ioo_subset (a := -(α / 2)) (b := α / 2)
      (by linarith) (by linarith) hIoo]

/-- For `0 < α ≤ 2π`, the asymptotic arc measure of `openAngleSector (-(α / 2)) (α / 2)` is `α`. -/
theorem asymptoticArcMeasure_openAngleSector {α : ℝ} (hα0 : 0 < α) (hα : α ≤ 2 * Real.pi) :
    asymptoticArcMeasure (openAngleSector (-(α / 2)) (α / 2)) = α := by
  have heq : (fun r ↦ maxAngularArcMeasure r (openAngleSector (-(α / 2)) (α / 2))) ''
      Set.Ioi (0 : ℝ) = {α} := by
    ext x
    constructor
    · rintro ⟨_, hr, rfl⟩; exact maxAngularArcMeasure_openAngleSector hα0 hα hr
    · rintro rfl; exact ⟨1, zero_lt_one, maxAngularArcMeasure_openAngleSector hα0 hα zero_lt_one⟩
  rw [asymptoticArcMeasure_def, heq, csInf_singleton]

/-- Every bounded planar set has asymptotic angular arc measure `0`. -/
theorem asymptoticArcMeasure_eq_zero_of_isBounded {W : Set ℂ} (hW : Bornology.IsBounded W) :
    asymptoticArcMeasure W = 0 := by
  obtain ⟨R, hR⟩ := hW.subset_ball (0 : ℂ)
  have hr : 0 < max R 1 := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hdisj : Disjoint (Metric.sphere (0 : ℂ) (max R 1)) W :=
    Set.disjoint_left.mpr fun z hz hzW ↦ by
      have hball := hR hzW
      rw [mem_sphere_zero_iff_norm] at hz; rw [mem_ball_zero_iff] at hball
      linarith [le_max_left R 1]
  exact le_antisymm ((asymptoticArcMeasure_le_maxAngularArcMeasure hr W).trans_eq
    (maxAngularArcMeasure_eq_zero_of_disjoint hr.le hdisj)) (asymptoticArcMeasure_nonneg W)

/-- Exact maximum angular arc measure of the unit disc `Metric.ball (0 : ℂ) 1` at any radius `r`. -/
theorem maxAngularArcMeasure_ball_zero (r : ℝ) :
    maxAngularArcMeasure r (Metric.ball (0 : ℂ) 1) = if |r| < 1 then 2 * Real.pi else 0 := by
  by_cases hr : |r| < 1
  · simp only [hr, ↓reduceIte]
    refine le_antisymm (maxAngularArcMeasure_le_two_pi r _) ?_
    simpa using le_maxAngularArcMeasure_of_Ioo_subset (r := r) (W := Metric.ball (0 : ℂ) 1)
      (a := 0) (b := 2 * Real.pi) (by positivity) (by linarith) fun θ _ ↦ by
        simpa [mem_circleAngleSet_iff, mem_ball_zero_iff, norm_circleMap_zero] using hr
  · simp only [hr, ↓reduceIte]
    refine le_antisymm ((maxAngularArcMeasure_le_iff le_rfl).mpr fun a b hab _ hsub ↦ ?_)
      (maxAngularArcMeasure_nonneg r _)
    rcases hab.eq_or_lt with rfl | hlt
    · simp
    · exfalso
      have hmem := hsub (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Set.Ioo a b)
      rw [mem_circleAngleSet_iff, mem_ball_zero_iff, norm_circleMap_zero] at hmem
      exact hr hmem

/-- Positive-radius specialization of `Complex.maxAngularArcMeasure_ball_zero`. -/
theorem maxAngularArcMeasure_ball_zero_of_pos {r : ℝ} (hr : 0 < r) :
    maxAngularArcMeasure r (Metric.ball (0 : ℂ) 1) = if r < 1 then 2 * Real.pi else 0 := by
  rw [maxAngularArcMeasure_ball_zero, abs_of_pos hr]

/-- The asymptotic angular arc measure of the open unit disc is `0`. -/
theorem asymptoticArcMeasure_ball_zero : asymptoticArcMeasure (Metric.ball (0 : ℂ) 1) = 0 :=
  asymptoticArcMeasure_eq_zero_of_isBounded Metric.isBounded_ball

/-- Exact maximum angular arc measure of the half-plane `{z : ℂ | -1 < z.re}` for all `r > 0`:
it equals `2π` for `0 < r ≤ 1` and `2 * Real.arccos (-(1 / r))` for `r > 1`. -/
theorem maxAngularArcMeasure_re_gt_neg_one {r : ℝ} (hr : 0 < r) :
    maxAngularArcMeasure r {z : ℂ | -1 < z.re} =
      if r ≤ 1 then 2 * Real.pi else 2 * Real.arccos (-(1 / r)) := by
  by_cases hr1 : r ≤ 1
  · simp only [hr1, ↓reduceIte]
    refine le_antisymm (maxAngularArcMeasure_le_two_pi r _) ?_
    have hIoo : Set.Ioo (-Real.pi) Real.pi ⊆ circleAngleSet r {z : ℂ | -1 < z.re} := fun θ hθ ↦ by
      rw [mem_circleAngleSet_iff, Set.mem_ofPred_eq, circleMap_zero_re]
      have habs : |θ| < Real.pi := abs_lt.mpr hθ
      have hcos_gt : -1 < Real.cos θ := by
        simpa [Real.cos_abs, Real.cos_pi] using
          Real.strictAntiOn_cos ⟨abs_nonneg θ, habs.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ habs
      nlinarith
    linarith [le_maxAngularArcMeasure_of_Ioo_subset (a := -Real.pi) (b := Real.pi)
      (by linarith [Real.pi_pos]) (by linarith) hIoo]
  · simp only [hr1, ↓reduceIte]
    have hr_gt : 1 < r := lt_of_not_ge hr1
    set θ₀ : ℝ := Real.arccos (-(1 / r))
    have hneg_gt : -1 < -(1 / r) := by linarith [(div_lt_one hr).mpr hr_gt]
    have hneg_lt : -(1 / r) < 0 := by linarith [one_div_pos.mpr hr]
    have hθ₀_pos : 0 < θ₀ := by
      have h1 : Real.pi / 2 < θ₀ :=
        Real.arccos_zero ▸ Real.arccos_lt_arccos hneg_gt.le hneg_lt zero_le_one
      linarith [Real.pi_pos]
    have hθ₀_le : θ₀ ≤ Real.pi := Real.arccos_le_pi _
    have hset : circleAngleSet r {z : ℂ | -1 < z.re} =
        circleAngleSet r (openAngleSector (-θ₀) θ₀) := by
      ext θ
      obtain ⟨k, hφ_low, hφ_high⟩ := exists_shift_Ico (-Real.pi) θ
      set φ : ℝ := θ - k * (2 * Real.pi)
      have hφ_lt_pi : φ < Real.pi := by linarith
      have hshift₁ : θ ∈ circleAngleSet r {z : ℂ | -1 < z.re} ↔
          φ ∈ circleAngleSet r {z : ℂ | -1 < z.re} := by
        simpa [φ] using circleAngleSet_add_int_mul_two_pi r {z : ℂ | -1 < z.re} φ k
      have hshift₂ : θ ∈ circleAngleSet r (openAngleSector (-θ₀) θ₀) ↔
          φ ∈ circleAngleSet r (openAngleSector (-θ₀) θ₀) := by
        simpa [φ] using circleAngleSet_add_int_mul_two_pi r (openAngleSector (-θ₀) θ₀) φ k
      rw [hshift₁, hshift₂]
      by_cases hφ_eq : φ = -Real.pi
      · rw [hφ_eq]
        have h1 : ¬(-1 < r * Real.cos (-Real.pi)) := by rw [Real.cos_neg, Real.cos_pi]; linarith
        have h2 : (-Real.pi) ∉ circleAngleSet r (openAngleSector (-θ₀) θ₀) := by
          rw [← circleAngleSet_periodic, show -Real.pi + 2 * Real.pi = Real.pi by ring,
            mem_circleAngleSet_iff, mem_openAngleSector_iff,
            arg_circleMap_zero hr ⟨by linarith [Real.pi_pos], le_rfl⟩]
          intro h; linarith [h.2.2]
        simpa only [mem_circleAngleSet_iff, Set.mem_ofPred_eq, circleMap_zero_re] using
          iff_of_false h1 h2
      · have hφ_Ioc : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
          ⟨lt_of_le_of_ne hφ_low (Ne.symm hφ_eq), hφ_lt_pi.le⟩
        have hhalf : (2 * θ₀) / 2 = θ₀ := by ring
        rw [mem_circleAngleSet_iff, Set.mem_ofPred_eq, circleMap_zero_re, ← hhalf,
          mem_circleAngleSet_openAngleSector_iff_of_mem_Ioc hr hφ_Ioc, hhalf]
        have hcos_eq : Real.cos θ₀ = -(1 / r) := Real.cos_arccos hneg_gt.le (by linarith)
        have habs_le : |φ| ≤ Real.pi := abs_le.mpr ⟨hφ_low, hφ_lt_pi.le⟩
        have hr_inv : r * (1 / r) = 1 := mul_one_div_cancel hr.ne'
        refine ⟨fun hlt ↦ abs_lt.mp <|
          (Real.strictAntiOn_cos.lt_iff_gt ⟨hθ₀_pos.le, hθ₀_le⟩ ⟨abs_nonneg φ, habs_le⟩).mp
            (by rw [hcos_eq, Real.cos_abs]; nlinarith),
          fun hlt ↦ ?_⟩
        have hcos_lt := Real.strictAntiOn_cos ⟨abs_nonneg φ, habs_le⟩ ⟨hθ₀_pos.le, hθ₀_le⟩
          (abs_lt.mpr hlt)
        rw [hcos_eq, Real.cos_abs] at hcos_lt; nlinarith
    have hhalf : (2 * θ₀) / 2 = θ₀ := by ring
    rw [show maxAngularArcMeasure r {z : ℂ | -1 < z.re} =
      maxAngularArcMeasure r (openAngleSector (-θ₀) θ₀) by
        simp only [maxAngularArcMeasure_def, hset]]
    simpa [hhalf] using maxAngularArcMeasure_openAngleSector (α := 2 * θ₀)
      (by linarith) (by linarith) hr

/-- At radius `r = 1`, `{z : ℂ | -1 < z.re}` has maximum angular arc measure `2π`. -/
theorem maxAngularArcMeasure_re_gt_neg_one_one :
    maxAngularArcMeasure 1 {z : ℂ | -1 < z.re} = 2 * Real.pi := by
  simp [maxAngularArcMeasure_re_gt_neg_one zero_lt_one]

/-- At radius `r = 2`, `{z : ℂ | -1 < z.re}` has maximum angular arc measure `4π / 3`. -/
theorem maxAngularArcMeasure_re_gt_neg_one_two :
    maxAngularArcMeasure 2 {z : ℂ | -1 < z.re} = 4 * Real.pi / 3 := by
  rw [maxAngularArcMeasure_re_gt_neg_one (by norm_num)]
  simp only [show ¬((2 : ℝ) ≤ 1) by norm_num, ↓reduceIte]
  rw [Real.arccos_neg, ← Real.cos_pi_div_three,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  ring

/-- The half-plane `{z : ℂ | -1 < z.re}` has asymptotic angular arc measure `π`. -/
theorem asymptoticArcMeasure_re_gt_neg_one :
    asymptoticArcMeasure {z : ℂ | -1 < z.re} = Real.pi := by
  have hconv : Convex ℝ {z : ℂ | -1 < z.re} := fun x hx y hy a b ha hb hab ↦ by
    simp only [Set.mem_ofPred_eq, add_re, Complex.real_smul, mul_re, ofReal_re, ofReal_im,
      zero_mul, sub_zero] at hx hy ⊢
    rcases ha.eq_or_lt with rfl | ha'
    · rw [zero_add] at hab; subst hab; simp [hy]
    · nlinarith
  have htend1 := tendsto_maxAngularArcMeasure_asymptoticArcMeasure (by simp [Real.pi_pos])
    (isStarlike_of_convex hconv (by simp))
  have hev : (fun r : ℝ ↦ maxAngularArcMeasure r {z : ℂ | -1 < z.re}) =ᶠ[Filter.atTop]
      (fun r : ℝ ↦ 2 * Real.arccos (-(1 / r))) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    rw [maxAngularArcMeasure_re_gt_neg_one (zero_lt_one.trans hr)]
    simp only [not_le.mpr hr, ↓reduceIte]
  have hinv : Filter.Tendsto (fun r : ℝ ↦ -(1 / r)) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ)).div_atTop tendsto_id).neg
  have htend2 :
      Filter.Tendsto (fun r : ℝ ↦ 2 * Real.arccos (-(1 / r))) Filter.atTop (𝓝 Real.pi) := by
    have h := (Real.continuous_arccos.continuousAt.tendsto.comp hinv).const_mul 2
    rwa [Real.arccos_zero, mul_div_cancel₀ _ two_ne_zero] at h
  exact tendsto_nhds_unique htend1 (htend2.congr' hev.symm)

/-! ### Section 4: Connected Components of `circleAngleSet` and Attainment of Maximum Arc Length -/

/-- Left endpoint of the maximal open interval in `Complex.circleAngleSet r W` containing `θ`. -/
def arcCompLeft (r : ℝ) (W : Set ℂ) (θ : ℝ) : ℝ := sSup {x : ℝ | x ≤ θ ∧ x ∉ circleAngleSet r W}

/-- Definitional formula for `Complex.arcCompLeft`. -/
theorem arcCompLeft_def (r : ℝ) (W : Set ℂ) (θ : ℝ) :
    arcCompLeft r W θ = sSup {x : ℝ | x ≤ θ ∧ x ∉ circleAngleSet r W} := by rfl

/-- Right endpoint of the maximal open interval in `Complex.circleAngleSet r W` containing `θ`. -/
def arcCompRight (r : ℝ) (W : Set ℂ) (θ : ℝ) : ℝ := sInf {x : ℝ | θ ≤ x ∧ x ∉ circleAngleSet r W}

/-- Definitional formula for `Complex.arcCompRight`. -/
theorem arcCompRight_def (r : ℝ) (W : Set ℂ) (θ : ℝ) :
    arcCompRight r W θ = sInf {x : ℝ | θ ≤ x ∧ x ∉ circleAngleSet r W} := by rfl

/-- Signed angular offset of `θ` from the midpoint of its maximal open interval component in
`Complex.circleAngleSet r W`. -/
def arcComponentMidOffset (r : ℝ) (W : Set ℂ) (θ : ℝ) : ℝ :=
  θ - (arcCompLeft r W θ + arcCompRight r W θ) / 2

/-- Definitional formula for `Complex.arcComponentMidOffset`. -/
theorem arcComponentMidOffset_def (r : ℝ) (W : Set ℂ) (θ : ℝ) :
    arcComponentMidOffset r W θ = θ - (arcCompLeft r W θ + arcCompRight r W θ) / 2 := by rfl

private lemma exists_notMem_le_and_ge {r : ℝ} {W : Set ℂ}
    (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) :
    ∃ x : ℝ, x ≤ θ ∧ θ < x + 2 * Real.pi ∧
      x ∉ circleAngleSet r W ∧ x + 2 * Real.pi ∉ circleAngleSet r W := by
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hne
  obtain ⟨k, hlo, hhi⟩ := exists_shift_Ico x₀ θ
  have hx_not : x₀ + k * (2 * Real.pi) ∉ circleAngleSet r W :=
    mt (circleAngleSet_add_int_mul_two_pi r W x₀ k).mp hx₀
  exact ⟨x₀ + k * (2 * Real.pi), by linarith, by linarith, hx_not,
    mt (circleAngleSet_periodic r W _).mp hx_not⟩

private lemma arcCompLeft_set_nonempty {r : ℝ} {W : Set ℂ}
    (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) :
    ({x : ℝ | x ≤ θ ∧ x ∉ circleAngleSet r W}).Nonempty :=
  let ⟨x, hx_le, _, hx_not, _⟩ := exists_notMem_le_and_ge hne θ; ⟨x, hx_le, hx_not⟩

private lemma arcCompLeft_set_bddAbove (r : ℝ) (W : Set ℂ) (θ : ℝ) :
    BddAbove {x : ℝ | x ≤ θ ∧ x ∉ circleAngleSet r W} := ⟨θ, fun _ hx ↦ hx.1⟩

private lemma arcCompRight_set_nonempty {r : ℝ} {W : Set ℂ}
    (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) :
    ({x : ℝ | θ ≤ x ∧ x ∉ circleAngleSet r W}).Nonempty :=
  let ⟨x, _, hx_gt, _, hx2_not⟩ := exists_notMem_le_and_ge hne θ
  ⟨x + 2 * Real.pi, hx_gt.le, hx2_not⟩

private lemma arcCompRight_set_bddBelow (r : ℝ) (W : Set ℂ) (θ : ℝ) :
    BddBelow {x : ℝ | θ ≤ x ∧ x ∉ circleAngleSet r W} := ⟨θ, fun _ hx ↦ hx.1⟩

/-- For open `W` with `circleAngleSet r W ≠ univ`, `arcCompLeft r W θ < θ` whenever
`θ ∈ circleAngleSet r W`. -/
theorem arcCompLeft_lt {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W) :
    arcCompLeft r W θ < θ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_circleAngleSet hW) θ hθ
  have hle : arcCompLeft r W θ ≤ θ - δ := csSup_le (arcCompLeft_set_nonempty hne θ) fun x hx ↦
    by_contra fun hgt ↦ hx.2 (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1]))
  linarith

/-- For open `W` with `circleAngleSet r W ≠ univ`, `θ < arcCompRight r W θ` whenever
`θ ∈ circleAngleSet r W`. -/
theorem lt_arcCompRight {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W) :
    θ < arcCompRight r W θ := by
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp (isOpen_circleAngleSet hW) θ hθ
  have hge : θ + δ ≤ arcCompRight r W θ := le_csInf (arcCompRight_set_nonempty hne θ) fun x hx ↦
    by_contra fun hlt ↦ hx.2 (hball (by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1]))
  linarith

/-- For open `W` with `circleAngleSet r W ≠ univ`, `arcCompLeft r W θ ∉ circleAngleSet r W`. -/
theorem arcCompLeft_notMem {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) : arcCompLeft r W θ ∉ circleAngleSet r W :=
  ((isClosed_Iic.inter (isOpen_circleAngleSet hW).isClosed_compl).csSup_mem
    (arcCompLeft_set_nonempty hne θ) (arcCompLeft_set_bddAbove r W θ)).2

/-- For open `W` with `circleAngleSet r W ≠ univ`, `arcCompRight r W θ ∉ circleAngleSet r W`. -/
theorem arcCompRight_notMem {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) : arcCompRight r W θ ∉ circleAngleSet r W :=
  ((isClosed_Ici.inter (isOpen_circleAngleSet hW).isClosed_compl).csInf_mem
    (arcCompRight_set_nonempty hne θ) (arcCompRight_set_bddBelow r W θ)).2

/-- The open interval `(arcCompLeft r W θ, arcCompRight r W θ)` lies in `circleAngleSet r W`. -/
theorem Ioo_arcComp_subset {r θ : ℝ} {W : Set ℂ} :
    Set.Ioo (arcCompLeft r W θ) (arcCompRight r W θ) ⊆ circleAngleSet r W := fun x hx ↦
  by_contra fun hx_not ↦ (le_total x θ).elim
    (fun hle ↦ not_lt_of_ge (le_csSup (arcCompLeft_set_bddAbove r W θ) ⟨hle, hx_not⟩) hx.1)
    (fun hge ↦ not_lt_of_ge (csInf_le (arcCompRight_set_bddBelow r W θ) ⟨hge, hx_not⟩) hx.2)

/-- When `circleAngleSet r W ≠ univ`, every component interval has width at most `2π`. -/
theorem arcCompRight_sub_arcCompLeft_le_two_pi {r θ : ℝ} {W : Set ℂ}
    (hne : circleAngleSet r W ≠ Set.univ) :
    arcCompRight r W θ - arcCompLeft r W θ ≤ 2 * Real.pi := by
  obtain ⟨x, hx_le, hx_gt, hx_not, hx2_not⟩ := exists_notMem_le_and_ge hne θ
  have hL : x ≤ arcCompLeft r W θ := le_csSup (arcCompLeft_set_bddAbove r W θ) ⟨hx_le, hx_not⟩
  have hR : arcCompRight r W θ ≤ x + 2 * Real.pi :=
    csInf_le (arcCompRight_set_bddBelow r W θ) ⟨hx_gt.le, hx2_not⟩
  linarith

/-- For open `W` with `circleAngleSet r W ≠ univ` and `θ ∈ circleAngleSet r W`, the component
width is bounded above by `Complex.maxAngularArcMeasure r W`. -/
theorem arcCompRight_sub_arcCompLeft_le {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W) :
    arcCompRight r W θ - arcCompLeft r W θ ≤ maxAngularArcMeasure r W :=
  le_maxAngularArcMeasure_of_Ioo_subset
    ((arcCompLeft_lt hW hne hθ).trans (lt_arcCompRight hW hne hθ)).le
    (arcCompRight_sub_arcCompLeft_le_two_pi hne) Ioo_arcComp_subset

/-- Local constancy of `Complex.arcCompLeft` across the component interval. -/
theorem arcCompLeft_eq_of_mem_Ioo {r θ θ' : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W)
    (hθ' : θ' ∈ Set.Ioo (arcCompLeft r W θ) (arcCompRight r W θ)) :
    arcCompLeft r W θ' = arcCompLeft r W θ := by
  have ha_lt := arcCompLeft_lt hW hne hθ
  have hlt_b := lt_arcCompRight hW hne hθ
  have hset : {x : ℝ | x ≤ θ' ∧ x ∉ circleAngleSet r W} =
      {x : ℝ | x ≤ θ ∧ x ∉ circleAngleSet r W} := by
    ext x; simp only [Set.mem_ofPred_eq, and_congr_left_iff]
    intro hx_not
    exact ⟨fun hle ↦ by_contra fun hgt ↦ hx_not
        (Ioo_arcComp_subset ⟨ha_lt.trans (lt_of_not_ge hgt), hle.trans_lt hθ'.2⟩),
      fun hle ↦ by_contra fun hgt ↦ hx_not
        (Ioo_arcComp_subset ⟨hθ'.1.trans (lt_of_not_ge hgt), hle.trans_lt hlt_b⟩)⟩
  simp only [arcCompLeft_def, hset]

/-- Local constancy of `Complex.arcCompRight` across the component interval. -/
theorem arcCompRight_eq_of_mem_Ioo {r θ θ' : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W)
    (hθ' : θ' ∈ Set.Ioo (arcCompLeft r W θ) (arcCompRight r W θ)) :
    arcCompRight r W θ' = arcCompRight r W θ := by
  have ha_lt := arcCompLeft_lt hW hne hθ
  have hlt_b := lt_arcCompRight hW hne hθ
  have hset : {x : ℝ | θ' ≤ x ∧ x ∉ circleAngleSet r W} =
      {x : ℝ | θ ≤ x ∧ x ∉ circleAngleSet r W} := by
    ext x; simp only [Set.mem_ofPred_eq, and_congr_left_iff]
    intro hx_not
    exact ⟨fun hge ↦ by_contra fun hlt ↦ hx_not
        (Ioo_arcComp_subset ⟨hθ'.1.trans_le hge, (lt_of_not_ge hlt).trans hlt_b⟩),
      fun hge ↦ by_contra fun hlt ↦ hx_not
        (Ioo_arcComp_subset ⟨ha_lt.trans_le hge, (lt_of_not_ge hlt).trans hθ'.2⟩)⟩
  simp only [arcCompRight_def, hset]

/-- `2π`-equivariance of `Complex.arcCompLeft`. -/
theorem arcCompLeft_add_two_pi {r : ℝ} {W : Set ℂ} (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) :
    arcCompLeft r W (θ + 2 * Real.pi) = arcCompLeft r W θ + 2 * Real.pi := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (arcCompLeft_set_nonempty hne (θ + 2 * Real.pi)) fun x ⟨hx_le, hx_not⟩ ↦ ?_
    have h := circleAngleSet_periodic r W (x - 2 * Real.pi); rw [sub_add_cancel] at h
    have hle : x - 2 * Real.pi ≤ arcCompLeft r W θ :=
      le_csSup (arcCompLeft_set_bddAbove r W θ) ⟨by linarith, mt h.mpr hx_not⟩
    linarith
  · rw [← le_sub_iff_add_le]
    refine csSup_le (arcCompLeft_set_nonempty hne θ) fun x ⟨hx_le, hx_not⟩ ↦ ?_
    have hle : x + 2 * Real.pi ≤ arcCompLeft r W (θ + 2 * Real.pi) :=
      le_csSup (arcCompLeft_set_bddAbove r W (θ + 2 * Real.pi))
        ⟨by linarith, mt (circleAngleSet_periodic r W x).mp hx_not⟩
    linarith

/-- `2π`-equivariance of `Complex.arcCompRight`. -/
theorem arcCompRight_add_two_pi {r : ℝ} {W : Set ℂ} (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) :
    arcCompRight r W (θ + 2 * Real.pi) = arcCompRight r W θ + 2 * Real.pi := by
  refine le_antisymm ?_ ?_
  · rw [← sub_le_iff_le_add]
    refine le_csInf (arcCompRight_set_nonempty hne θ) fun x ⟨hx_ge, hx_not⟩ ↦ ?_
    have hle : arcCompRight r W (θ + 2 * Real.pi) ≤ x + 2 * Real.pi :=
      csInf_le (arcCompRight_set_bddBelow r W (θ + 2 * Real.pi))
        ⟨by linarith, mt (circleAngleSet_periodic r W x).mp hx_not⟩
    linarith
  · refine le_csInf (arcCompRight_set_nonempty hne (θ + 2 * Real.pi)) fun x ⟨hx_ge, hx_not⟩ ↦ ?_
    have h := circleAngleSet_periodic r W (x - 2 * Real.pi); rw [sub_add_cancel] at h
    have hle : arcCompRight r W θ ≤ x - 2 * Real.pi :=
      csInf_le (arcCompRight_set_bddBelow r W θ) ⟨by linarith, mt h.mpr hx_not⟩
    linarith

/-- `2π`-periodicity of `Complex.arcComponentMidOffset`. -/
theorem arcComponentMidOffset_add_two_pi {r : ℝ} {W : Set ℂ}
    (hne : circleAngleSet r W ≠ Set.univ) (θ : ℝ) :
    arcComponentMidOffset r W (θ + 2 * Real.pi) = arcComponentMidOffset r W θ := by
  rw [arcComponentMidOffset_def, arcCompLeft_add_two_pi hne θ, arcCompRight_add_two_pi hne θ,
    arcComponentMidOffset_def]; ring

/-- The midpoint offset lies strictly within half the width of the component interval. -/
theorem abs_arcComponentMidOffset_lt_half_width {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W) :
    |arcComponentMidOffset r W θ| < (arcCompRight r W θ - arcCompLeft r W θ) / 2 := by
  have ha := arcCompLeft_lt hW hne hθ; have hb := lt_arcCompRight hW hne hθ
  rw [arcComponentMidOffset_def, abs_lt]; constructor <;> linarith

/-- The midpoint offset lies strictly within `maxAngularArcMeasure r W / 2`. -/
theorem abs_arcComponentMidOffset_lt {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W) :
    |arcComponentMidOffset r W θ| < maxAngularArcMeasure r W / 2 :=
  (abs_arcComponentMidOffset_lt_half_width hW hne hθ).trans_le
    (div_le_div_of_nonneg_right (arcCompRight_sub_arcCompLeft_le hW hne hθ) zero_le_two)

/-- Local linearity of `Complex.arcComponentMidOffset` on the component interval containing `θ`. -/
theorem arcComponentMidOffset_eq_of_mem_Ioo {r θ θ' : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W)
    (hθ' : θ' ∈ Set.Ioo (arcCompLeft r W θ) (arcCompRight r W θ)) :
    arcComponentMidOffset r W θ' = θ' - (arcCompLeft r W θ + arcCompRight r W θ) / 2 := by
  rw [arcComponentMidOffset_def, arcCompLeft_eq_of_mem_Ioo hW hne hθ hθ',
    arcCompRight_eq_of_mem_Ioo hW hne hθ hθ']

/-- Connected-component decomposition for any `θ ∈ circleAngleSet r W` when `W` is open and
`circleAngleSet r W ≠ univ`. -/
theorem exists_component_Ioo_of_mem_circleAngleSet {r θ : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hθ : θ ∈ circleAngleSet r W) :
    ∃ a b : ℝ, a < θ ∧ θ < b ∧ a ∉ circleAngleSet r W ∧ b ∉ circleAngleSet r W ∧
      Set.Ioo a b ⊆ circleAngleSet r W ∧ b - a ≤ maxAngularArcMeasure r W :=
  ⟨arcCompLeft r W θ, arcCompRight r W θ, arcCompLeft_lt hW hne hθ, lt_arcCompRight hW hne hθ,
    arcCompLeft_notMem hW hne, arcCompRight_notMem hW hne, Ioo_arcComp_subset,
    arcCompRight_sub_arcCompLeft_le hW hne hθ⟩

/-- Attainment of `Complex.maxAngularArcMeasure`: when `W` is open, `circleAngleSet r W ≠ univ`,
and `0 < maxAngularArcMeasure r W`, some open interval `(a, b) ⊆ circleAngleSet r W` has length
exactly `maxAngularArcMeasure r W`. -/
theorem exists_max_Ioo_subset_circleAngleSet {r : ℝ} {W : Set ℂ} (hW : IsOpen W)
    (hne : circleAngleSet r W ≠ Set.univ) (hpos : 0 < maxAngularArcMeasure r W) :
    ∃ a b : ℝ, a < b ∧ b - a = maxAngularArcMeasure r W ∧
      Set.Ioo a b ⊆ circleAngleSet r W := by
  classical
  obtain ⟨x₀, hx₀⟩ := Set.nonempty_compl.mpr hne
  have hx₀2 : x₀ + 2 * Real.pi ∉ circleAngleSet r W := mt (circleAngleSet_periodic r W x₀).mp hx₀
  set M : ℝ := maxAngularArcMeasure r W
  let ε : ℝ := M / 2
  have hε : 0 < ε := by dsimp [ε]; positivity
  set C : Set (ℝ × ℝ) := {p | ∃ θ ∈ circleAngleSet r W ∩ Set.Ioo x₀ (x₀ + 2 * Real.pi),
    p = (arcCompLeft r W θ, arcCompRight r W θ) ∧ ε ≤ p.2 - p.1}
  have hC_bounds : ∀ p ∈ C, x₀ ≤ p.1 ∧ p.2 ≤ x₀ + 2 * Real.pi ∧ ε ≤ p.2 - p.1 ∧
      Set.Ioo p.1 p.2 ⊆ circleAngleSet r W ∧ p.2 - p.1 ≤ M := by
    rintro p ⟨θ, ⟨hθS, hθ_lo, hθ_hi⟩, rfl, hlen⟩
    exact ⟨le_csSup (arcCompLeft_set_bddAbove r W θ) ⟨hθ_lo.le, hx₀⟩,
      csInf_le (arcCompRight_set_bddBelow r W θ) ⟨hθ_hi.le, hx₀2⟩, hlen, Ioo_arcComp_subset,
      arcCompRight_sub_arcCompLeft_le hW hne hθS⟩
  have hC_disj : ∀ p₁ ∈ C, ∀ p₂ ∈ C, ∀ y : ℝ,
      y ∈ Set.Ioo p₁.1 p₁.2 → y ∈ Set.Ioo p₂.1 p₂.2 → p₁ = p₂ := by
    rintro p₁ ⟨θ₁, ⟨hθ₁S, _⟩, rfl, _⟩ p₂ ⟨θ₂, ⟨hθ₂S, _⟩, rfl, _⟩ y hy₁ hy₂
    ext
    · rw [← arcCompLeft_eq_of_mem_Ioo hW hne hθ₁S hy₁, arcCompLeft_eq_of_mem_Ioo hW hne hθ₂S hy₂]
    · rw [← arcCompRight_eq_of_mem_Ioo hW hne hθ₁S hy₁, arcCompRight_eq_of_mem_Ioo hW hne hθ₂S hy₂]
  have hC_finite : C.Finite := by
    let δ : ℝ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let f : ℝ × ℝ → ℕ := fun p ↦ Nat.floor ((p.1 - x₀) / δ) + 1
    have hf_mem : ∀ p ∈ C, x₀ + (f p : ℝ) * δ ∈ Set.Ioo p.1 p.2 := fun p hp ↦ by
      obtain ⟨hx_lo, _, hlen, _, _⟩ := hC_bounds p hp
      have h1 : p.1 - x₀ < (f p : ℝ) * δ :=
        (div_lt_iff₀ hδ).mp (by simpa [f] using Nat.lt_floor_add_one ((p.1 - x₀) / δ))
      have h2 : ((Nat.floor ((p.1 - x₀) / δ) : ℕ) : ℝ) * δ ≤ p.1 - x₀ :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr hx_lo) hδ.le))
      have hcast : (f p : ℝ) * δ = ((Nat.floor ((p.1 - x₀) / δ) : ℕ) : ℝ) * δ + δ := by
        simp [f, add_mul]
      have hδ_lt : δ < ε := by dsimp [δ]; linarith
      exact ⟨by linarith, by linarith⟩
    have hmaps : Set.MapsTo f C (Set.Iio (Nat.floor (2 * Real.pi / δ) + 1)) := fun p hp ↦ by
      have hpt := (hf_mem p hp).2; have hhi := (hC_bounds p hp).2.1
      have hdiv : (f p : ℝ) < 2 * Real.pi / δ := (lt_div_iff₀ hδ).mpr (by linarith)
      exact_mod_cast hdiv.trans (Nat.lt_floor_add_one _)
    have hinj : Set.InjOn f C := fun p₁ hp₁ p₂ hp₂ hfeq ↦
      hC_disj p₁ hp₁ p₂ hp₂ _ (hf_mem p₁ hp₁) (hfeq ▸ hf_mem p₂ hp₂)
    exact Set.Finite.of_injOn hmaps hinj (Set.finite_Iio _)
  have hlift : ∀ t : ℝ, ε ≤ t → t < M → ∃ p ∈ C, t < p.2 - p.1 := fun t htε htM ↦ by
    obtain ⟨L, hL, htL⟩ := exists_lt_of_lt_csSup (maxAngularArcMeasure_set_nonempty r W) htM
    rcases hL with rfl | ⟨a, b, _, _, hsub, rfl⟩
    · linarith
    · obtain ⟨k, hθ_lo_le, hθ_hi⟩ := exists_shift_Ico x₀ ((a + b) / 2)
      let θ : ℝ := (a + b) / 2 - k * (2 * Real.pi)
      have hθS : θ ∈ circleAngleSet r W := by
        have h := circleAngleSet_add_int_mul_two_pi r W θ k
        rw [show θ + k * (2 * Real.pi) = (a + b) / 2 by dsimp [θ]; ring] at h
        exact h.mp (hsub ⟨by linarith, by linarith⟩)
      have hsub_shift : Set.Ioo (a - k * (2 * Real.pi)) (b - k * (2 * Real.pi)) ⊆
          circleAngleSet r W := fun u hu ↦
        (circleAngleSet_add_int_mul_two_pi r W u k).mp
          (hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      have hL_le : arcCompLeft r W θ ≤ a - k * (2 * Real.pi) := by_contra fun hgt ↦
        arcCompLeft_notMem hW hne (hsub_shift ⟨lt_of_not_ge hgt,
          (arcCompLeft_lt hW hne hθS).trans (by dsimp [θ]; linarith)⟩)
      have hR_ge : b - k * (2 * Real.pi) ≤ arcCompRight r W θ := by_contra fun hlt ↦
        arcCompRight_notMem hW hne (hsub_shift
          ⟨(by dsimp [θ]; linarith : a - k * (2 * Real.pi) < θ).trans
            (lt_arcCompRight hW hne hθS), lt_of_not_ge hlt⟩)
      exact ⟨(arcCompLeft r W θ, arcCompRight r W θ),
        ⟨θ, ⟨hθS, lt_of_le_of_ne hθ_lo_le fun heq ↦ hx₀ (heq.symm ▸ hθS), hθ_hi⟩,
          rfl, by linarith⟩, by linarith⟩
  have hC_ne : C.Nonempty := let ⟨p, hp, _⟩ := hlift ε le_rfl (by dsimp [ε]; linarith); ⟨p, hp⟩
  obtain ⟨p, hpC, hp_max⟩ := Finset.exists_max_image hC_finite.toFinset
    (fun q : ℝ × ℝ ↦ q.2 - q.1) (hC_finite.toFinset_nonempty.mpr hC_ne)
  obtain ⟨_, _, hplen_ge, hp_sub, hp_le⟩ := hC_bounds p (hC_finite.mem_toFinset.mp hpC)
  have hp_eq : p.2 - p.1 = M := le_antisymm hp_le <| by_contra fun hlt ↦ by
    obtain ⟨q, hqC, hq_gt⟩ := hlift (p.2 - p.1) hplen_ge (lt_of_not_ge hlt)
    linarith [hp_max q (hC_finite.mem_toFinset.mpr hqC)]
  exact ⟨p.1, p.2, by linarith, hp_eq, hp_sub⟩

/-! ### Section 5: Spiral-Coordinate Harmonic Sector Model -/

/-- Exact real-part exponential identity for the rotated logarithmic-spiral sector model:
whenever `Complex.exp w = z / R` with `R > 0` and `|σ| < π / 2`, the real-variable model agrees
pointwise with the real part of the holomorphic exponential
`Complex.exp ((β * Real.cos σ : ℝ) * Complex.exp (σ * I) * (w - θ₀ * I))`. -/
theorem spiralSectorModel_eq_re_exp {R σ β θ₀ : ℝ} {z w : ℂ} (hR : 0 < R)
    (hσ : |σ| < Real.pi / 2) (hw : Complex.exp w = z / (R : ℂ)) :
    (‖z‖ / R) ^ β *
        Real.exp (-β * (w.im + w.re * Real.tan σ - θ₀) * Real.sin σ * Real.cos σ) *
        Real.cos (β * (w.im + w.re * Real.tan σ - θ₀) * (Real.cos σ) ^ 2) =
      (Complex.exp (((β * Real.cos σ : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) *
        (w - (θ₀ : ℂ) * Complex.I))).re := by
  have hcos := cos_pos_of_abs_lt_pi_div_two hσ
  have hnorm : Real.exp w.re = ‖z‖ / R := by
    simpa [Complex.norm_exp, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le] using
      congrArg norm hw
  have hrpow : (‖z‖ / R) ^ β = Real.exp (β * w.re) := by
    rw [← hnorm, Real.rpow_def_of_pos (Real.exp_pos w.re), Real.log_exp, mul_comm]
  set ζ : ℂ := ((β * Real.cos σ : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I) *
    (w - (θ₀ : ℂ) * Complex.I)
  set Δ : ℝ := w.im + w.re * Real.tan σ - θ₀
  have hζ_re : ζ.re = β * w.re + (-β * Δ * Real.sin σ * Real.cos σ) := by
    have hre : ζ.re = β * Real.cos σ * (Real.cos σ * w.re - Real.sin σ * (w.im - θ₀)) := by
      simp only [ζ, Complex.exp_ofReal_mul_I, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im,
        add_re, add_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]; ring
    rw [hre]; simp only [Δ, Real.tan_eq_sin_div_cos σ]; field_simp [hcos.ne']
    have hmul : β * w.re * ((Real.sin σ) ^ 2 + (Real.cos σ) ^ 2) = β * w.re := by
      rw [Real.sin_sq_add_cos_sq σ, mul_one]
    linarith [hmul]
  have hζ_im : ζ.im = β * Δ * (Real.cos σ) ^ 2 := by
    have him : ζ.im = β * Real.cos σ * (Real.cos σ * (w.im - θ₀) + Real.sin σ * w.re) := by
      simp only [ζ, Complex.exp_ofReal_mul_I, mul_re, mul_im, ofReal_re, ofReal_im, sub_re, sub_im,
        add_re, add_im, I_re, I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]; ring
    rw [him]; simp only [Δ, Real.tan_eq_sin_div_cos σ]; field_simp [hcos.ne']; ring
  rw [hrpow, ← Real.exp_add, ← hζ_re, ← hζ_im, ← Complex.exp_re]

/-- Harmonicity of the rotated logarithmic-spiral sector model at any point `z₀ ∈ U` where
`L : ℂ → ℂ` is a local holomorphic branch of `log (z / R)`. -/
theorem harmonicAt_spiralSectorModel {R σ β θ₀ : ℝ} {U : Set ℂ} {L : ℂ → ℂ} {z₀ : ℂ}
    (hR : 0 < R) (hσ : |σ| < Real.pi / 2) (hU : IsOpen U) (hz₀ : z₀ ∈ U)
    (hL : DifferentiableOn ℂ L U) (hLexp : ∀ z ∈ U, Complex.exp (L z) = z / (R : ℂ)) :
    HarmonicAt (fun z ↦
      (‖z‖ / R) ^ β *
        Real.exp (-β * ((L z).im + (L z).re * Real.tan σ - θ₀) * Real.sin σ * Real.cos σ) *
        Real.cos (β * ((L z).im + (L z).re * Real.tan σ - θ₀) * (Real.cos σ) ^ 2)) z₀ := by
  let c : ℂ := ((β * Real.cos σ : ℝ) : ℂ) * Complex.exp ((σ : ℂ) * Complex.I)
  let h : ℂ → ℂ := fun z ↦ c * (L z - (θ₀ : ℂ) * Complex.I)
  have hg_an : AnalyticAt ℂ (fun z ↦ Complex.exp (h z)) z₀ :=
    (analyticAt_cexp (z := h z₀)).comp
      (analyticAt_const.mul ((hL.analyticAt (hU.mem_nhds hz₀)).sub analyticAt_const))
  have heq : (fun z ↦
      (‖z‖ / R) ^ β *
        Real.exp (-β * ((L z).im + (L z).re * Real.tan σ - θ₀) * Real.sin σ * Real.cos σ) *
        Real.cos (β * ((L z).im + (L z).re * Real.tan σ - θ₀) * (Real.cos σ) ^ 2)) =ᶠ[𝓝 z₀]
      fun z ↦ (Complex.exp (h z)).re := by
    filter_upwards [hU.mem_nhds hz₀] with z hz
    exact spiralSectorModel_eq_re_exp hR hσ (hLexp z hz)
  exact (harmonicAt_congr_nhds heq).mpr hg_an.harmonicAt_re

end Complex
