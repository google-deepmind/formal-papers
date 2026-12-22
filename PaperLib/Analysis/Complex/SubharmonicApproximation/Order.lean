/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SeveralComplexVariables.Plurisubharmonic.MaximumPrinciple
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Analysis.Normed.Group.Tannery
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Subharmonic Growth Order, Exceptional Disc Tails, Base Cases, and Sharpness

This module establishes the standard Lean axioms for Yulmukhametov's subharmonic atomization
theorem in the complex plane:

* **Planar subharmonicity, growth order, tail-radius decay, and Yulmukhametov approximation
  (`def:subharmonic-order-and-tail`)**:
  * `Complex.IsPlanarSubharmonic u`: subharmonic on `ℂ` (`Complex.IsPlurisubharmonicOn u Set.univ`)
    and not identically `-∞` (`∃ z₀ : ℂ, ⊥ < u z₀`).
  * `Complex.SubharmonicOrderLe u ρ`: finite subharmonic growth order `0 ≤ ρ` with
    `u z ≤ C + ‖z‖ ^ (ρ + ε)` for every `ε > 0`.
  * `Complex.IsTailRadiusLittleO z r γ`: nonnegative summable disc-radius sequence `(r_j)` whose
    exterior tail `(∑' j : {j // R < ‖z j‖}, r j) / R ^ γ` tends to `0` as `R → +∞` (explicitly
    guarding against Mathlib's `tsum = 0` default on unsummable subseries and negative-radius
    cancellation).
  * `Complex.HasYulmukhametovApprox u F β ρ`: logarithmic approximation
    `|Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖` with `1 < ‖w‖`, `⊥ < u w`, `u w < ⊤`,
    and `F w ≠ 0` everywhere outside `⋃ j, Metric.ball (z j) (r j)` for an `o(R ^ (ρ - β))`
    disc covering.
* **Cone permanence, planar circle averages, and exponent monotonicity
  (`prop:subharmonic-approx-basic`)**:
  * Order monotonicity and closure under constants, `⊥`, sums, `sup`/`max`, nonnegative scaling,
    compact-complement domination, and radial power potentials `c * ‖z‖ ^ α`.
  * `Complex.isPlurisubharmonicOn_coe_univ_iff` and `Complex.isPlanarSubharmonic_coe_iff`:
    rotation-invariant equivalences between subharmonicity on `ℂ` and the radial circle-average
    inequality `φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r` (`r > 0`) for continuous
    `φ : ℂ → ℝ`.
  * Monotonicity of `IsTailRadiusLittleO` in `γ` and antitonicity of `HasYulmukhametovApprox` in
    the target accuracy exponent `β`.
* **Unconditional base cases (under standard Lean axioms) (`prop:subharmonic-approx-base-cases`)**:
  * `Complex.isPlanarSubharmonic_coe_re_mul_add_const` and
    `Complex.hasYulmukhametovApprox_re_affine`: closed-form exponential approximation
    `F z = Complex.exp (a * z + b)` of any real-affine harmonic potential `(a * z).re + b` at
    every `(β, ρ)` with `1 ≤ ρ`.
  * `Complex.isPlanarSubharmonic_log_norm_polynomial` and
    `Complex.hasYulmukhametovApprox_log_norm_polynomial`: closed-form approximation `F z = P.eval z`
    of `ENNReal.log (ENNReal.ofReal ‖P.eval z‖)` for any nonzero polynomial `P : Polynomial ℂ` at
    order `ρ = 0` and every `β : ℝ`.
* **Hypothesis-sharpness counterexamples (under standard Lean axioms)
  (`prop:subharmonic-approx-sharpness`)**:
  * `Complex.not_isPlanarSubharmonic_bot` and `Complex.not_exists_hasYulmukhametovApprox_bot`:
    failure of planar subharmonicity and planar Lebesgue area refutation of Yulmukhametov
    approximation for the identically `-∞` function `u ≡ ⊥`.
  * `Complex.isPlurisubharmonicOn_exp_norm`, `Complex.isPlanarSubharmonic_exp_norm`, and
    `Complex.not_subharmonicOrderLe_exp_norm`: continuous planar subharmonic witness
    `z ↦ Real.exp ‖z‖` of infinite order.
  * `Complex.isTailRadiusLittleO_inv_sq_zero` and
    `Complex.not_isTailRadiusLittleO_inv_sq_neg_one`: explicit disc family `z j = j + 2`,
    `r j = ((j : ℝ) + 2)⁻¹ ^ 2` satisfying `o(R ^ 0)` tail decay while failing `o(R ^ (-1))`.

## Main declarations

* `Complex.IsPlanarSubharmonic`, `Complex.SubharmonicOrderLe`, `Complex.IsTailRadiusLittleO`,
  `Complex.HasYulmukhametovApprox`
* `Complex.isPlurisubharmonicOn_coe_univ_iff`, `Complex.isPlanarSubharmonic_coe_iff`
* `Complex.isPlanarSubharmonic_coe_re_mul_add_const`, `Complex.hasYulmukhametovApprox_re_affine`,
  `Complex.isPlanarSubharmonic_log_norm_polynomial`,
  `Complex.hasYulmukhametovApprox_log_norm_polynomial`
* `Complex.not_isPlanarSubharmonic_bot`, `Complex.not_exists_hasYulmukhametovApprox_bot`,
  `Complex.isPlanarSubharmonic_exp_norm`, `Complex.not_subharmonicOrderLe_exp_norm`,
  `Complex.not_isTailRadiusLittleO_inv_sq_neg_one`
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped Topology NNReal ENNReal

namespace Complex

/-! ### 1. Subharmonic growth order, tail-radius decay, and Yulmukhametov approximation -/

section Defs

/-- A function `u : ℂ → EReal` is **planar subharmonic** if it is plurisubharmonic on `Set.univ`
and not identically `⊥` (`∃ z₀ : ℂ, ⊥ < u z₀`). -/
def IsPlanarSubharmonic (u : ℂ → EReal) : Prop :=
  IsPlurisubharmonicOn u univ ∧ ∃ z₀ : ℂ, ⊥ < u z₀

/-- Explicit unfolding of `Complex.IsPlanarSubharmonic`. -/
theorem isPlanarSubharmonic_def (u : ℂ → EReal) :
    IsPlanarSubharmonic u = (IsPlurisubharmonicOn u univ ∧ ∃ z₀ : ℂ, ⊥ < u z₀) :=
  rfl

/-- Equivalence characterization of `Complex.IsPlanarSubharmonic`. -/
@[simp, grind =]
theorem isPlanarSubharmonic_iff {u : ℂ → EReal} :
    IsPlanarSubharmonic u ↔ IsPlurisubharmonicOn u univ ∧ ∃ z₀ : ℂ, ⊥ < u z₀ :=
  Iff.rfl

/-- A planar subharmonic function is plurisubharmonic on `Set.univ`. -/
theorem IsPlanarSubharmonic.isPlurisubharmonicOn {u : ℂ → EReal}
    (hu : IsPlanarSubharmonic u) : IsPlurisubharmonicOn u univ :=
  hu.1

/-- A planar subharmonic function is not identically `⊥`. -/
theorem IsPlanarSubharmonic.exists_bot_lt {u : ℂ → EReal}
    (hu : IsPlanarSubharmonic u) : ∃ z₀ : ℂ, ⊥ < u z₀ :=
  hu.2

/-- A function `u : ℂ → EReal` has **subharmonic growth order at most `ρ`** if `0 ≤ ρ` and for
every `ε > 0` there exists `C : ℝ` such that `u z ≤ C + ‖z‖ ^ (ρ + ε)` for all `z : ℂ`. -/
def SubharmonicOrderLe (u : ℂ → EReal) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, u z ≤ ((C + ‖z‖ ^ (ρ + ε) : ℝ) : EReal)

/-- Explicit unfolding of `Complex.SubharmonicOrderLe`. -/
theorem subharmonicOrderLe_def (u : ℂ → EReal) (ρ : ℝ) :
    SubharmonicOrderLe u ρ =
      (0 ≤ ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, u z ≤ ((C + ‖z‖ ^ (ρ + ε) : ℝ) : EReal)) :=
  rfl

/-- Equivalence characterization of `Complex.SubharmonicOrderLe`. -/
@[simp, grind =]
theorem subharmonicOrderLe_iff {u : ℂ → EReal} {ρ : ℝ} :
    SubharmonicOrderLe u ρ ↔
      0 ≤ ρ ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ z : ℂ, u z ≤ ((C + ‖z‖ ^ (ρ + ε) : ℝ) : EReal) :=
  Iff.rfl

/-- Nonnegativity of the growth order `ρ`. -/
theorem SubharmonicOrderLe.nonneg {u : ℂ → EReal} {ρ : ℝ} (h : SubharmonicOrderLe u ρ) :
    0 ≤ ρ :=
  h.1

/-- Upper growth bound for any `ε > 0`. -/
theorem SubharmonicOrderLe.exists_bound {u : ℂ → EReal} {ρ : ℝ} (h : SubharmonicOrderLe u ρ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, ∀ z : ℂ, u z ≤ ((C + ‖z‖ ^ (ρ + ε) : ℝ) : EReal) :=
  h.2 ε hε

/-- A countable disc family `(Metric.ball (z j) (r j))_{j ∈ ℕ}` has **tail radius sum `o(R ^ γ)`**
as `R → +∞` if every `r j ≥ 0`, `r` is summable, and `(∑' j : {j // R < ‖z j‖}, r j) / R ^ γ → 0`
as `R → +∞`. -/
def IsTailRadiusLittleO (z : ℕ → ℂ) (r : ℕ → ℝ) (γ : ℝ) : Prop :=
  (∀ j : ℕ, 0 ≤ r j) ∧ Summable r ∧
    Tendsto (fun R : ℝ ↦ (∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ) atTop (𝓝 0)

/-- Explicit unfolding of `Complex.IsTailRadiusLittleO`. -/
theorem isTailRadiusLittleO_def (z : ℕ → ℂ) (r : ℕ → ℝ) (γ : ℝ) :
    IsTailRadiusLittleO z r γ =
      ((∀ j : ℕ, 0 ≤ r j) ∧ Summable r ∧
        Tendsto (fun R : ℝ ↦ (∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ) atTop (𝓝 0)) :=
  rfl

/-- Equivalence characterization of `Complex.IsTailRadiusLittleO`. -/
@[simp, grind =]
theorem isTailRadiusLittleO_iff {z : ℕ → ℂ} {r : ℕ → ℝ} {γ : ℝ} :
    IsTailRadiusLittleO z r γ ↔
      (∀ j : ℕ, 0 ≤ r j) ∧ Summable r ∧
        Tendsto (fun R : ℝ ↦ (∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ) atTop (𝓝 0) :=
  Iff.rfl

/-- Nonnegativity of all radii in an `IsTailRadiusLittleO` disc family. -/
theorem IsTailRadiusLittleO.nonneg {z : ℕ → ℂ} {r : ℕ → ℝ} {γ : ℝ}
    (h : IsTailRadiusLittleO z r γ) (j : ℕ) : 0 ≤ r j :=
  h.1 j

/-- Summability of the radii in an `IsTailRadiusLittleO` disc family. -/
theorem IsTailRadiusLittleO.summable {z : ℕ → ℂ} {r : ℕ → ℝ} {γ : ℝ}
    (h : IsTailRadiusLittleO z r γ) : Summable r :=
  h.2.1

/-- Asymptotic `o(R ^ γ)` decay of the exterior radius sum. -/
theorem IsTailRadiusLittleO.tendsto {z : ℕ → ℂ} {r : ℕ → ℝ} {γ : ℝ}
    (h : IsTailRadiusLittleO z r γ) :
    Tendsto (fun R : ℝ ↦ (∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ) atTop (𝓝 0) :=
  h.2.2

/-- A function `F : ℂ → ℂ` **approximates `u : ℂ → EReal` in the Yulmukhametov sense at `(β, ρ)`**
if there exist `C > 0` and an `o(R ^ (ρ - β))` countable open-disc covering `(z_j, r_j)` outside
which `1 < ‖w‖`, `⊥ < u w`, `u w < ⊤`, `F w ≠ 0`, and
`|Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖`. -/
def HasYulmukhametovApprox (u : ℂ → EReal) (F : ℂ → ℂ) (β ρ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
    IsTailRadiusLittleO z r (ρ - β) ∧
      ∀ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) →
        1 < ‖w‖ ∧ ⊥ < u w ∧ u w < ⊤ ∧ F w ≠ 0 ∧
          |Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖

/-- Explicit unfolding of `Complex.HasYulmukhametovApprox`. -/
theorem hasYulmukhametovApprox_def (u : ℂ → EReal) (F : ℂ → ℂ) (β ρ : ℝ) :
    HasYulmukhametovApprox u F β ρ =
      (∃ C : ℝ, 0 < C ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
        IsTailRadiusLittleO z r (ρ - β) ∧
          ∀ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) →
            1 < ‖w‖ ∧ ⊥ < u w ∧ u w < ⊤ ∧ F w ≠ 0 ∧
              |Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖) :=
  rfl

/-- Equivalence characterization of `Complex.HasYulmukhametovApprox`. -/
@[simp, grind =]
theorem hasYulmukhametovApprox_iff {u : ℂ → EReal} {F : ℂ → ℂ} {β ρ : ℝ} :
    HasYulmukhametovApprox u F β ρ ↔
      ∃ C : ℝ, 0 < C ∧ ∃ (z : ℕ → ℂ) (r : ℕ → ℝ),
        IsTailRadiusLittleO z r (ρ - β) ∧
          ∀ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) →
            1 < ‖w‖ ∧ ⊥ < u w ∧ u w < ⊤ ∧ F w ≠ 0 ∧
              |Real.log ‖F w‖ - (u w).toReal| ≤ C * Real.log ‖w‖ :=
  Iff.rfl

end Defs

/-! ### 2. Permanence, planar circle averages, and exponent monotonicity -/

section Permanence

private lemma rpow_le_one_add_rpow_of_le {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 < a) (hab : a ≤ b) :
    x ^ a ≤ 1 + x ^ b := by
  rcases le_or_gt x 1 with hx1 | hx1
  · have hxa : x ^ a ≤ 1 := Real.rpow_le_one hx hx1 ha.le
    have hxb : 0 ≤ x ^ b := Real.rpow_nonneg hx b
    linarith
  · have hxb : x ^ a ≤ x ^ b := Real.rpow_le_rpow_of_exponent_le hx1.le hab
    linarith

private lemma exists_const_add_rpow_dominates {c p q : ℝ} (hc : 0 ≤ c) (hp : 0 ≤ p) (hpq : p < q) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x : ℝ, 0 ≤ x → c * x ^ p ≤ A + x ^ q := by
  have hqp : 0 < q - p := sub_pos.2 hpq
  have htend : Tendsto (fun x : ℝ ↦ x ^ (q - p)) atTop atTop := tendsto_rpow_atTop hqp
  obtain ⟨R, hR⟩ := (tendsto_atTop.1 htend (max c 1)).exists_forall_of_atTop
  let R₀ : ℝ := max R 1
  have hR₀_one : 1 ≤ R₀ := le_max_right R 1
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le hR₀_one
  refine ⟨c * R₀ ^ p, mul_nonneg hc (Real.rpow_nonneg hR₀_pos.le p), fun x hx ↦ ?_⟩
  rcases le_or_gt x R₀ with hxR | hxR
  · have hxp : x ^ p ≤ R₀ ^ p := Real.rpow_le_rpow hx hxR hp
    have hxq : 0 ≤ x ^ q := Real.rpow_nonneg hx q
    nlinarith
  · have hx_pos : 0 < x := hR₀_pos.trans hxR
    have hx_ge_R : R ≤ x := (le_max_left R 1).trans hxR.le
    have hpow : c ≤ x ^ (q - p) := (le_max_left c 1).trans (hR x hx_ge_R)
    have hmul : c * x ^ p ≤ x ^ q := by
      calc
        c * x ^ p ≤ x ^ (q - p) * x ^ p :=
          mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hx_pos.le p)
        _ = x ^ (q - p + p) := (Real.rpow_add hx_pos (q - p) p).symm
        _ = x ^ q := by ring_nf
    have hA : 0 ≤ c * R₀ ^ p := mul_nonneg hc (Real.rpow_nonneg hR₀_pos.le p)
    linarith

/-- `SubharmonicOrderLe` is monotone in the exponent `ρ`. -/
theorem SubharmonicOrderLe.mono {u : ℂ → EReal} {ρ₁ ρ₂ : ℝ}
    (hu : SubharmonicOrderLe u ρ₁) (hρ : ρ₁ ≤ ρ₂) :
    SubharmonicOrderLe u ρ₂ := by
  refine ⟨hu.nonneg.trans hρ, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hu.exists_bound hε
  refine ⟨C + 1, fun z ↦ (hC z).trans (EReal.coe_le_coe_iff.2 ?_)⟩
  have hpow := rpow_le_one_add_rpow_of_le (norm_nonneg z)
    (add_pos_of_nonneg_of_pos hu.nonneg hε) (add_le_add_left hρ ε)
  linarith

/-- The constant `-∞` function `z ↦ ⊥` has subharmonic growth order at most `ρ` for every
`0 ≤ ρ`. -/
theorem subharmonicOrderLe_bot {ρ : ℝ} (hρ : 0 ≤ ρ) :
    SubharmonicOrderLe (fun _ : ℂ ↦ (⊥ : EReal)) ρ :=
  ⟨hρ, fun _ _ ↦ ⟨0, fun _ ↦ bot_le⟩⟩

/-- Every real constant `z ↦ (c : EReal)` has subharmonic growth order at most `ρ` (`0 ≤ ρ`). -/
theorem subharmonicOrderLe_coe_const (c : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    SubharmonicOrderLe (fun _ : ℂ ↦ (c : EReal)) ρ :=
  ⟨hρ, fun ε _ ↦ ⟨c, fun z ↦ EReal.coe_le_coe_iff.2
    (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg z) (ρ + ε)))⟩⟩

/-- Pointwise sums preserve `SubharmonicOrderLe`. -/
theorem SubharmonicOrderLe.add {u₁ u₂ : ℂ → EReal} {ρ : ℝ}
    (hu₁ : SubharmonicOrderLe u₁ ρ) (hu₂ : SubharmonicOrderLe u₂ ρ) :
    SubharmonicOrderLe (u₁ + u₂) ρ := by
  refine ⟨hu₁.nonneg, fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨C₁, hC₁⟩ := hu₁.exists_bound hε2
  obtain ⟨C₂, hC₂⟩ := hu₂.exists_bound hε2
  obtain ⟨A, _, hA⟩ := exists_const_add_rpow_dominates (c := 2) (by norm_num)
    (add_nonneg hu₁.nonneg hε2.le) (show ρ + ε / 2 < ρ + ε by linarith)
  refine ⟨C₁ + C₂ + A, fun z ↦ ?_⟩
  calc
    (u₁ + u₂) z = u₁ z + u₂ z := rfl
    _ ≤ ((C₁ + ‖z‖ ^ (ρ + ε / 2) : ℝ) : EReal) + ((C₂ + ‖z‖ ^ (ρ + ε / 2) : ℝ) : EReal) :=
      add_le_add (hC₁ z) (hC₂ z)
    _ = (((C₁ + ‖z‖ ^ (ρ + ε / 2)) + (C₂ + ‖z‖ ^ (ρ + ε / 2)) : ℝ) : EReal) :=
      (EReal.coe_add _ _).symm
    _ ≤ ((C₁ + C₂ + A + ‖z‖ ^ (ρ + ε) : ℝ) : EReal) := by
      refine EReal.coe_le_coe_iff.2 ?_
      have hz := hA ‖z‖ (norm_nonneg z)
      linarith

/-- Pointwise suprema `u₁ ⊔ u₂` preserve `SubharmonicOrderLe`. -/
theorem SubharmonicOrderLe.sup {u₁ u₂ : ℂ → EReal} {ρ : ℝ}
    (hu₁ : SubharmonicOrderLe u₁ ρ) (hu₂ : SubharmonicOrderLe u₂ ρ) :
    SubharmonicOrderLe (u₁ ⊔ u₂) ρ := by
  refine ⟨hu₁.nonneg, fun ε hε ↦ ?_⟩
  obtain ⟨C₁, hC₁⟩ := hu₁.exists_bound hε
  obtain ⟨C₂, hC₂⟩ := hu₂.exists_bound hε
  refine ⟨max C₁ C₂, fun z ↦ sup_le ?_ ?_⟩
  · exact (hC₁ z).trans (EReal.coe_le_coe_iff.2 (by linarith [le_max_left C₁ C₂]))
  · exact (hC₂ z).trans (EReal.coe_le_coe_iff.2 (by linarith [le_max_right C₁ C₂]))

/-- Scaling by a nonnegative constant `0 ≤ c` preserves `SubharmonicOrderLe`. -/
theorem SubharmonicOrderLe.const_mul {u : ℂ → EReal} {ρ : ℝ}
    (hu : SubharmonicOrderLe u ρ) {c : ℝ} (hc : 0 ≤ c) :
    SubharmonicOrderLe (fun z ↦ (c : EReal) * u z) ρ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simpa using subharmonicOrderLe_coe_const 0 hu.nonneg
  · refine ⟨hu.nonneg, fun ε hε ↦ ?_⟩
    have hε2 : 0 < ε / 2 := half_pos hε
    obtain ⟨C, hC⟩ := hu.exists_bound hε2
    obtain ⟨A, _, hA⟩ := exists_const_add_rpow_dominates hc
      (add_nonneg hu.nonneg hε2.le) (show ρ + ε / 2 < ρ + ε by linarith)
    refine ⟨c * C + A, fun z ↦ ?_⟩
    calc
      (c : EReal) * u z ≤ (c : EReal) * ((C + ‖z‖ ^ (ρ + ε / 2) : ℝ) : EReal) :=
        mul_le_mul_of_nonneg_left (hC z) (EReal.coe_nonneg.2 hc)
      _ = ((c * (C + ‖z‖ ^ (ρ + ε / 2)) : ℝ) : EReal) := (EReal.coe_mul _ _).symm
      _ ≤ ((c * C + A + ‖z‖ ^ (ρ + ε) : ℝ) : EReal) := by
        refine EReal.coe_le_coe_iff.2 ?_
        have hz := hA ‖z‖ (norm_nonneg z)
        linarith

/-- Domination outside a closed disc transfers `SubharmonicOrderLe` whenever the target function is
bounded above on that closed disc. -/
theorem SubharmonicOrderLe.of_le_outside_closedBall {u₁ u₂ : ℂ → EReal} {ρ R M : ℝ}
    (hu₁ : SubharmonicOrderLe u₁ ρ)
    (h_in : ∀ z ∈ closedBall (0 : ℂ) R, u₂ z ≤ (M : EReal))
    (h_out : ∀ z : ℂ, R < ‖z‖ → u₂ z ≤ u₁ z) :
    SubharmonicOrderLe u₂ ρ := by
  refine ⟨hu₁.nonneg, fun ε hε ↦ ?_⟩
  obtain ⟨C, hC⟩ := hu₁.exists_bound hε
  refine ⟨max M C, fun z ↦ ?_⟩
  rcases le_or_gt ‖z‖ R with hz | hz
  · have hM : u₂ z ≤ (M : EReal) := h_in z (mem_closedBall_zero_iff.2 hz)
    refine hM.trans (EReal.coe_le_coe_iff.2 ?_)
    have hpow : 0 ≤ ‖z‖ ^ (ρ + ε) := Real.rpow_nonneg (norm_nonneg z) (ρ + ε)
    have hmax : M ≤ max M C := le_max_left M C
    linarith
  · exact (h_out z hz).trans ((hC z).trans
      (EReal.coe_le_coe_iff.2 (by linarith [le_max_right M C])))

/-- Any radial power potential `z ↦ ((c * ‖z‖ ^ α : ℝ) : EReal)` with `0 ≤ c` and `0 ≤ α` has
subharmonic growth order at most `α`. -/
theorem subharmonicOrderLe_norm_rpow {c α : ℝ} (hc : 0 ≤ c) (hα : 0 ≤ α) :
    SubharmonicOrderLe (fun z : ℂ ↦ ((c * ‖z‖ ^ α : ℝ) : EReal)) α := by
  refine ⟨hα, fun ε hε ↦ ?_⟩
  obtain ⟨A, _, hA⟩ := exists_const_add_rpow_dominates hc hα (lt_add_of_pos_right α hε)
  exact ⟨A, fun z ↦ EReal.coe_le_coe_iff.2 (hA ‖z‖ (norm_nonneg z))⟩

/-- **Planar circle-average equivalence.** For a continuous function `φ : ℂ → ℝ`, the coerced map
`z ↦ (φ z : EReal)` is plurisubharmonic (subharmonic) on `ℂ` if and only if
`φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r` for all `z : ℂ` and `0 < r`. -/
theorem isPlurisubharmonicOn_coe_univ_iff {φ : ℂ → ℝ} (hφ : Continuous φ) :
    IsPlurisubharmonicOn (fun z ↦ (φ z : EReal)) univ ↔
      ∀ z : ℂ, ∀ r : ℝ, 0 < r → φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r := by
  rw [isPlurisubharmonicOn_coe_iff hφ.continuousOn]
  constructor
  · intro h z r hr
    have h1 := h z (mem_univ z) (r : ℂ) (subset_univ _)
    rw [Real.circleAverage_eq_circleAverage_zero_one]
    have hfn : (fun ζ : ℂ ↦ φ (z + ((r : ℂ) * ζ + 0))) =
        fun ζ : ℂ ↦ φ (z + ζ • (r : ℂ)) := by
      funext ζ
      simp [smul_eq_mul, mul_comm]
    rwa [hfn]
  · intro h z _ v _
    by_cases hv : v = 0
    · subst hv
      have hfn : (fun ζ : ℂ ↦ φ (z + ζ • (0 : ℂ))) = fun _ : ℂ ↦ φ z := by
        funext ζ
        simp
      rw [hfn, Real.circleAverage_const]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hrot : ∀ θ : ℝ, circleMap 0 1 θ • v = circleMap 0 ‖v‖ (θ + arg v) := fun θ ↦ by
        simp only [circleMap, zero_add, smul_eq_mul, ofReal_one, one_mul, ofReal_add]
        calc
          exp (↑θ * I) * v = exp (↑θ * I) * (‖v‖ * exp (↑(arg v) * I)) := by
            rw [norm_mul_exp_arg_mul_I v]
          _ = ↑‖v‖ * (exp (↑θ * I) * exp (↑(arg v) * I)) := by ring
          _ = ↑‖v‖ * exp ((↑θ + ↑(arg v)) * I) := by rw [← exp_add, add_mul]
      have havg_eq : Real.circleAverage (fun ζ ↦ φ (z + ζ • v)) 0 1 =
          Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 ‖v‖ := by
        rw [Real.circleAverage_eq_integral_add (f := fun ζ ↦ φ (z + ζ))
          (c := 0) (R := ‖v‖) (arg v), Real.circleAverage_def]
        simp_rw [hrot]
      rw [havg_eq]
      exact h z ‖v‖ hv_pos

/-- **Planar subharmonicity of continuous potentials.** For a continuous function `φ : ℂ → ℝ`, the
coerced map `z ↦ (φ z : EReal)` is planar subharmonic on `ℂ` if and only if
`φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r` for all `z : ℂ` and `0 < r`. -/
theorem isPlanarSubharmonic_coe_iff {φ : ℂ → ℝ} (hφ : Continuous φ) :
    IsPlanarSubharmonic (fun z : ℂ ↦ (φ z : EReal)) ↔
      ∀ z : ℂ, ∀ r : ℝ, 0 < r → φ z ≤ Real.circleAverage (fun ζ ↦ φ (z + ζ)) 0 r := by
  refine ⟨fun h ↦ (isPlurisubharmonicOn_coe_univ_iff hφ).1 h.1, fun h ↦ ?_⟩
  exact ⟨(isPlurisubharmonicOn_coe_univ_iff hφ).2 h, 0, EReal.bot_lt_coe (φ 0)⟩

/-- Monotonicity of `IsTailRadiusLittleO` in the comparison exponent `γ`. -/
theorem IsTailRadiusLittleO.mono {z : ℕ → ℂ} {r : ℕ → ℝ} {γ₁ γ₂ : ℝ}
    (h : IsTailRadiusLittleO z r γ₁) (hγ : γ₁ ≤ γ₂) :
    IsTailRadiusLittleO z r γ₂ := by
  refine ⟨h.nonneg, h.summable, squeeze_zero' ?_ ?_ h.tendsto⟩
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    exact div_nonneg (tsum_nonneg fun j ↦ h.nonneg j.val)
      (Real.rpow_nonneg (zero_le_one.trans hR) γ₂)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR
    have hR0 : 0 < R := zero_lt_one.trans_le hR
    exact div_le_div_of_nonneg_left (tsum_nonneg fun j ↦ h.nonneg j.val)
      (Real.rpow_pos_of_pos hR0 γ₁) (Real.rpow_le_rpow_of_exponent_le hR hγ)

/-- Any nonnegative radius sequence vanishing outside a finite index set `s : Finset ℕ` has tail
radius sum `o(R ^ γ)` for every `γ : ℝ`. -/
theorem isTailRadiusLittleO_of_finite_support (z : ℕ → ℂ) {r : ℕ → ℝ}
    (hr_nonneg : ∀ j : ℕ, 0 ≤ r j) (s : Finset ℕ) (hs : ∀ j : ℕ, j ∉ s → r j = 0) (γ : ℝ) :
    IsTailRadiusLittleO z r γ := by
  refine ⟨hr_nonneg, summable_of_ne_finset_zero hs, ?_⟩
  let B : ℝ := ∑ j ∈ s, ‖z j‖
  have h_ev : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[atTop]
      fun R : ℝ ↦ (∑' j : {j : ℕ // R < ‖z j‖}, r j) / R ^ γ := by
    filter_upwards [eventually_gt_atTop B] with R hR
    have hterm : ∀ j : {j : ℕ // R < ‖z j‖}, r j.val = 0 := fun j ↦ by
      refine hs j.val fun hj ↦ ?_
      have hle : ‖z j.val‖ ≤ B :=
        Finset.single_le_sum (fun k _ ↦ norm_nonneg (z k)) hj
      linarith [j.property]
    simp [hterm]
  exact tendsto_const_nhds.congr' h_ev

/-- Antitonicity of `HasYulmukhametovApprox` in the target exponent `β`: if `F` approximates `u` at
`(β₂, ρ)` and `β₁ ≤ β₂`, then `F` also approximates `u` at `(β₁, ρ)`. -/
theorem HasYulmukhametovApprox.mono_exponent {u : ℂ → EReal} {F : ℂ → ℂ} {β₁ β₂ ρ : ℝ}
    (h : HasYulmukhametovApprox u F β₂ ρ) (hβ : β₁ ≤ β₂) :
    HasYulmukhametovApprox u F β₁ ρ := by
  obtain ⟨C, hC, z, r, htail, hout⟩ := h
  exact ⟨C, hC, z, r, htail.mono (sub_le_sub_left hβ ρ), hout⟩

end Permanence

/-! ### 3. Unconditional base cases (under standard Lean axioms) -/

section BaseCases

private lemma circleAverage_re_mul_zero (a : ℂ) (r : ℝ) :
    Real.circleAverage (fun ζ : ℂ ↦ (a * ζ).re) 0 r = 0 := by
  rw [Real.circleAverage_def, smul_eq_mul]
  have hfn : (fun θ : ℝ ↦ (a * circleMap 0 r θ).re) =
      fun θ : ℝ ↦ (a.re * r) * Real.cos θ - (a.im * r) * Real.sin θ := by
    funext θ
    simp only [circleMap, zero_add, mul_re, mul_im, ofReal_re, ofReal_im,
      exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
    ring
  have hint_cos : IntervalIntegrable (fun θ : ℝ ↦ (a.re * r) * Real.cos θ)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ (a.im * r) * Real.sin θ)
      volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  rw [hfn, intervalIntegral.integral_sub hint_cos hint_sin,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_cos, integral_sin]
  simp

/-- Every real-affine harmonic function `z ↦ (((a * z).re + b : ℝ) : EReal)` is plurisubharmonic on
`ℂ`. -/
theorem isPlurisubharmonicOn_coe_re_mul_add_const (a : ℂ) (b : ℝ) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ (((a * z).re + b : ℝ) : EReal)) univ := by
  have hcont : Continuous fun z : ℂ ↦ (a * z).re + b := by fun_prop
  refine (isPlurisubharmonicOn_coe_univ_iff hcont).2 fun z r _ ↦ ?_
  let f₁ : ℂ → ℝ := fun _ ↦ (a * z).re + b
  let f₂ : ℂ → ℝ := fun ζ ↦ (a * ζ).re
  have hlin : (fun ζ : ℂ ↦ (a * (z + ζ)).re + b) = f₁ + f₂ := by
    funext ζ
    dsimp [f₁, f₂]
    simp only [mul_add, add_re]
    ring
  have hint1 : CircleIntegrable f₁ 0 r := circleIntegrable_const _ 0 r
  have hint2 : CircleIntegrable f₂ 0 r :=
    (by fun_prop : Continuous f₂).continuousOn.circleIntegrable'
  rw [hlin, Real.circleAverage_add hint1 hint2, Real.circleAverage_const,
    circleAverage_re_mul_zero, add_zero]

/-- Every real-affine harmonic function `z ↦ (((a * z).re + b : ℝ) : EReal)` is planar
subharmonic on `ℂ`. -/
theorem isPlanarSubharmonic_coe_re_mul_add_const (a : ℂ) (b : ℝ) :
    IsPlanarSubharmonic (fun z : ℂ ↦ (((a * z).re + b : ℝ) : EReal)) :=
  ⟨isPlurisubharmonicOn_coe_re_mul_add_const a b, 0, EReal.bot_lt_coe _⟩

/-- Every real-affine harmonic function `z ↦ (((a * z).re + b : ℝ) : EReal)` has subharmonic growth
order at most `ρ` for every `1 ≤ ρ`. -/
theorem subharmonicOrderLe_re_mul_add_const (a : ℂ) (b : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) :
    SubharmonicOrderLe (fun z : ℂ ↦ (((a * z).re + b : ℝ) : EReal)) ρ := by
  refine SubharmonicOrderLe.mono ?_ hρ
  have hdom : SubharmonicOrderLe (fun z : ℂ ↦ ((‖a‖ * ‖z‖ ^ (1 : ℝ) + |b| : ℝ) : EReal)) 1 := by
    have h1 := subharmonicOrderLe_norm_rpow (norm_nonneg a) zero_le_one
    have h2 := subharmonicOrderLe_coe_const |b| zero_le_one
    exact SubharmonicOrderLe.of_le_outside_closedBall (R := -1) (M := 0) (h1.add h2)
      (fun z hz ↦ False.elim (by linarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz]))
      fun z _ ↦ by simp [EReal.coe_add]
  refine SubharmonicOrderLe.of_le_outside_closedBall (R := -1) (M := 0) hdom
    (fun z hz ↦ False.elim (by linarith [norm_nonneg z, mem_closedBall_zero_iff.1 hz]))
    fun z _ ↦ EReal.coe_le_coe_iff.2 ?_
  have hre : (a * z).re ≤ ‖a‖ * ‖z‖ :=
    (le_abs_self _).trans ((abs_re_le_norm (a * z)).trans_eq (norm_mul a z))
  have hb : b ≤ |b| := le_abs_self b
  rw [Real.rpow_one]
  linarith

/-- **Base case (under standard Lean axioms) (real-affine harmonic potentials)**: for any `a : ℂ`,
  `b : ℝ`, `1 ≤ ρ`,
and `β : ℝ`, the entire function `F z = Complex.exp (a * z + b)` approximates
`u z = ((a * z).re + b : EReal)` in the Yulmukhametov sense at `(β, ρ)`. -/
theorem hasYulmukhametovApprox_re_affine (a : ℂ) (b : ℝ) {ρ : ℝ} (hρ : 1 ≤ ρ) (β : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ exp (a * z + b)) ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦ (((a * z).re + b : ℝ) : EReal)) univ ∧
      SubharmonicOrderLe (fun z : ℂ ↦ (((a * z).re + b : ℝ) : EReal)) ρ ∧
      HasYulmukhametovApprox (fun z : ℂ ↦ (((a * z).re + b : ℝ) : EReal))
        (fun z : ℂ ↦ exp (a * z + b)) β ρ := by
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ exp (a * z + b)) := by fun_prop
  refine ⟨hdiff, isPlurisubharmonicOn_coe_re_mul_add_const a b,
    subharmonicOrderLe_re_mul_add_const a b hρ, 1, zero_lt_one, fun _ ↦ 0,
    fun j ↦ if j = 0 then 2 else 0, ?_, ?_⟩
  · refine isTailRadiusLittleO_of_finite_support _ (fun j ↦ by positivity) {0}
      (fun j hj ↦ ite_eq_right_iff.2 fun h0 ↦ False.elim (hj (Finset.mem_singleton.2 h0)))
      (ρ - β)
  · intro w hw
    have hw_not_ball : w ∉ ball (0 : ℂ) 2 := fun hmem ↦
      hw (mem_iUnion.2 ⟨0, by simpa using hmem⟩)
    have hw_norm : 2 ≤ ‖w‖ := by simpa [mem_ball_zero_iff] using hw_not_ball
    have hw_gt1 : 1 < ‖w‖ := by linarith
    refine ⟨hw_gt1, EReal.bot_lt_coe _, EReal.coe_lt_top _, exp_ne_zero _, ?_⟩
    rw [norm_exp, add_re, ofReal_re, Real.log_exp, EReal.toReal_coe, sub_self, abs_zero, one_mul]
    exact Real.log_nonneg hw_gt1.le

/-- Plurisubharmonicity of the logarithmic polynomial potential
`z ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)`. -/
theorem isPlurisubharmonicOn_log_norm_polynomial (P : Polynomial ℂ) :
    IsPlurisubharmonicOn (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)) univ :=
  isPlurisubharmonicOn_log_ofReal_norm isOpen_univ (Polynomial.differentiable P).differentiableOn

/-- For any nonzero polynomial `P : Polynomial ℂ`, `z ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)`
is planar subharmonic on `ℂ`. -/
theorem isPlanarSubharmonic_log_norm_polynomial {P : Polynomial ℂ} (hP : P ≠ 0) :
    IsPlanarSubharmonic (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)) := by
  have hex_nz : ∃ z₀ : ℂ, P.eval z₀ ≠ 0 := by
    by_contra! hall
    exact hP (Polynomial.funext fun z ↦ by simp [hall z])
  obtain ⟨z₀, hz₀⟩ := hex_nz
  refine ⟨isPlurisubharmonicOn_log_norm_polynomial P, z₀, ?_⟩
  dsimp only
  rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hz₀)]
  exact EReal.bot_lt_coe _

private lemma polynomial_eval_norm_bound (P : Polynomial ℂ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ z : ℂ, ‖P.eval z‖ ≤ A * (1 + ‖z‖) ^ P.natDegree := by
  let S : ℝ := ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun i _ ↦ norm_nonneg _
  refine ⟨1 + S, by linarith, fun z ↦ ?_⟩
  have h1 : 1 ≤ 1 + ‖z‖ := le_add_of_nonneg_right (norm_nonneg z)
  calc
    ‖P.eval z‖ = ‖∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i * z ^ i‖ := by
      rw [P.eval_eq_sum_range]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i * z ^ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * ‖z‖ ^ i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_mul, norm_pow]
    _ ≤ ∑ i ∈ Finset.range (P.natDegree + 1), ‖P.coeff i‖ * (1 + ‖z‖) ^ P.natDegree := by
      refine Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hi_le : i ≤ P.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      calc
        ‖z‖ ^ i ≤ (1 + ‖z‖) ^ i :=
          pow_le_pow_left₀ (norm_nonneg z) (le_add_of_nonneg_left zero_le_one) i
        _ ≤ (1 + ‖z‖) ^ P.natDegree := pow_le_pow_right₀ h1 hi_le
    _ = S * (1 + ‖z‖) ^ P.natDegree := (Finset.sum_mul _ _ _).symm
    _ ≤ (1 + S) * (1 + ‖z‖) ^ P.natDegree := by
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

/-- Every polynomial logarithmic potential `z ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)` has
subharmonic growth order at most `0`. -/
theorem subharmonicOrderLe_log_norm_polynomial (P : Polynomial ℂ) :
    SubharmonicOrderLe (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)) 0 := by
  refine ⟨le_rfl, fun ε hε ↦ ?_⟩
  obtain ⟨A, _, hP⟩ := polynomial_eval_norm_bound P
  have hlog_o := isLittleO_log_rpow_atTop hε
  obtain ⟨R₀, hR₀⟩ := (Filter.Eventually.and (eventually_ge_atTop (1 : ℝ))
    (hlog_o.bound (show (0 : ℝ) < ((P.natDegree : ℝ) + 1)⁻¹ by positivity))).exists_forall_of_atTop
  let R : ℝ := max R₀ 1
  have hR1 : 1 ≤ R := le_max_right R₀ 1
  let C₀ : ℝ := Real.log A + (P.natDegree : ℝ) * Real.log (2 * R)
  refine ⟨C₀, fun z ↦ ?_⟩
  dsimp only
  by_cases hPz : P.eval z = 0
  · simp [hPz]
  · rw [ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hPz), zero_add, EReal.coe_le_coe_iff]
    have hPz_le : Real.log ‖P.eval z‖ ≤ Real.log A + (P.natDegree : ℝ) * Real.log (1 + ‖z‖) := by
      calc
        Real.log ‖P.eval z‖ ≤ Real.log (A * (1 + ‖z‖) ^ P.natDegree) :=
          Real.log_le_log (norm_pos_iff.2 hPz) (hP z)
        _ = Real.log A + Real.log ((1 + ‖z‖) ^ P.natDegree) :=
          Real.log_mul (by positivity) (by positivity)
        _ = Real.log A + (P.natDegree : ℝ) * Real.log (1 + ‖z‖) := by rw [Real.log_pow]
    rcases le_or_gt ‖z‖ R with hzR | hzR
    · have h1z : 1 + ‖z‖ ≤ 2 * R := by linarith
      have hlog_le : Real.log (1 + ‖z‖) ≤ Real.log (2 * R) :=
        Real.log_le_log (by positivity) h1z
      have hpow_nonneg : 0 ≤ ‖z‖ ^ ε := Real.rpow_nonneg (norm_nonneg z) ε
      have hmul_le : (P.natDegree : ℝ) * Real.log (1 + ‖z‖) ≤
          (P.natDegree : ℝ) * Real.log (2 * R) :=
        mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg _)
      linarith
    · obtain ⟨hz1_le, hbound⟩ := hR₀ ‖z‖ ((le_max_left R₀ 1).trans hzR.le)
      have hz1 : 1 < ‖z‖ := hR1.trans_lt hzR
      have h1z : 1 + ‖z‖ ≤ 2 * ‖z‖ := by linarith
      have hlog_1z : Real.log (1 + ‖z‖) ≤ Real.log 2 + Real.log ‖z‖ := by
        calc
          Real.log (1 + ‖z‖) ≤ Real.log (2 * ‖z‖) := Real.log_le_log (by positivity) h1z
          _ = Real.log 2 + Real.log ‖z‖ := Real.log_mul two_ne_zero (by positivity)
      have hlog_pos : 0 ≤ Real.log ‖z‖ := Real.log_nonneg hz1.le
      rw [Real.norm_of_nonneg hlog_pos,
        Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg z) ε)] at hbound
      have hdeg_log : (P.natDegree : ℝ) * Real.log ‖z‖ ≤ ‖z‖ ^ ε := by
        have hpos_d : (0 : ℝ) < (P.natDegree : ℝ) + 1 := by positivity
        have hmul := mul_le_mul_of_nonneg_left hbound hpos_d.le
        rw [← mul_assoc, mul_inv_cancel₀ hpos_d.ne', one_mul] at hmul
        nlinarith
      have hlog2R : Real.log 2 ≤ Real.log (2 * R) :=
        Real.log_le_log zero_lt_two (by linarith)
      have hdeg_log2 : (P.natDegree : ℝ) * Real.log 2 ≤ (P.natDegree : ℝ) * Real.log (2 * R) :=
        mul_le_mul_of_nonneg_left hlog2R (Nat.cast_nonneg _)
      nlinarith

/-- **Base case (under standard Lean axioms) (logarithmic polynomial potentials)**: for any nonzero
  polynomial
`P : Polynomial ℂ` and any `β : ℝ`, `u z = ENNReal.log (ENNReal.ofReal ‖P.eval z‖)` is
plurisubharmonic on `ℂ`, not identically `⊥`, and of order at most `0`, and `F z = P.eval z`
approximates `u` in the Yulmukhametov sense at `(β, 0)`. -/
theorem hasYulmukhametovApprox_log_norm_polynomial {P : Polynomial ℂ} (hP : P ≠ 0) (β : ℝ) :
    Differentiable ℂ (fun z : ℂ ↦ P.eval z) ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)) univ ∧
      (∃ z₀ : ℂ, ⊥ < ENNReal.log (ENNReal.ofReal ‖P.eval z₀‖)) ∧
      SubharmonicOrderLe (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)) 0 ∧
      HasYulmukhametovApprox (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖))
        (fun z : ℂ ↦ P.eval z) β 0 := by
  have hps : IsPlanarSubharmonic (fun z : ℂ ↦ ENNReal.log (ENNReal.ofReal ‖P.eval z‖)) :=
    isPlanarSubharmonic_log_norm_polynomial hP
  let M : ℝ := max 2 ((∑ ζ ∈ P.roots.toFinset, ‖ζ‖) + 1)
  have hM_ge2 : 2 ≤ M := le_max_left 2 _
  refine ⟨Polynomial.differentiable P, hps.isPlurisubharmonicOn, hps.exists_bot_lt,
    subharmonicOrderLe_log_norm_polynomial P, 1, zero_lt_one, fun _ ↦ 0,
    fun j ↦ if j = 0 then M else 0, ?_, ?_⟩
  · refine isTailRadiusLittleO_of_finite_support _
      (fun j ↦ by split_ifs <;> linarith) {0}
      (fun j hj ↦ ite_eq_right_iff.2 fun h0 ↦ False.elim (hj (Finset.mem_singleton.2 h0)))
      (0 - β)
  · intro w hw
    have hw_not_ball : w ∉ ball (0 : ℂ) M := fun hmem ↦
      hw (mem_iUnion.2 ⟨0, by simpa using hmem⟩)
    have hw_norm : M ≤ ‖w‖ := by simpa [mem_ball_zero_iff] using hw_not_ball
    have hw_gt1 : 1 < ‖w‖ := by linarith
    have hPw : P.eval w ≠ 0 := by
      intro hroot
      have hmem : w ∈ P.roots.toFinset :=
        Multiset.mem_toFinset.2 ((Polynomial.mem_roots hP).2 hroot)
      have hle : ‖w‖ ≤ ∑ ζ ∈ P.roots.toFinset, ‖ζ‖ :=
        Finset.single_le_sum (fun ζ _ ↦ norm_nonneg ζ) hmem
      have hlt_M : ‖w‖ < M := by
        have h2 : (∑ ζ ∈ P.roots.toFinset, ‖ζ‖) + 1 ≤ M := le_max_right 2 _
        linarith
      linarith
    have hu_eq : ENNReal.log (ENNReal.ofReal ‖P.eval w‖) = (Real.log ‖P.eval w‖ : EReal) :=
      ENNReal.log_ofReal_of_pos (norm_pos_iff.2 hPw)
    dsimp only
    rw [hu_eq]
    refine ⟨hw_gt1, EReal.bot_lt_coe _, EReal.coe_lt_top _, hPw, ?_⟩
    rw [EReal.toReal_coe, sub_self, abs_zero, one_mul]
    exact Real.log_nonneg hw_gt1.le

end BaseCases

/-! ### 4. Hypothesis-sharpness counterexamples (under standard Lean axioms) -/

section Sharpness

/-- **Planar area non-covering lemma**: for any countable family of open discs in `ℂ` with
nonnegative summable radii `(r_j)`, the union `⋃ j, Metric.ball (z j) (r j)` has finite planar
Lebesgue measure and therefore misses at least one point `w ∈ ℂ`. -/
theorem exists_notMem_iUnion_ball_of_summable (z : ℕ → ℂ) {r : ℕ → ℝ}
    (hr_nonneg : ∀ j : ℕ, 0 ≤ r j) (hr_sum : Summable r) :
    ∃ w : ℂ, w ∉ ⋃ j : ℕ, ball (z j) (r j) := by
  let S : ℝ := ∑' j : ℕ, r j
  have hr2_sum : Summable (fun j : ℕ ↦ r j ^ 2) := by
    have hle : ∀ j : ℕ, r j ≤ S := fun j ↦
      Summable.le_tsum hr_sum j (fun k _ ↦ hr_nonneg k)
    refine Summable.of_nonneg_of_le (fun j ↦ sq_nonneg (r j))
      (fun j ↦ ?_) (hr_sum.mul_left S)
    rw [sq]
    exact mul_le_mul_of_nonneg_right (hle j) (hr_nonneg j)
  have hvol_lt_top : volume (⋃ j : ℕ, ball (z j) (r j)) < ⊤ := by
    calc
      volume (⋃ j : ℕ, ball (z j) (r j)) ≤ ∑' j : ℕ, volume (ball (z j) (r j)) :=
        measure_iUnion_le _
      _ = ∑' j : ℕ, ENNReal.ofReal (r j) ^ 2 * ↑NNReal.pi := by
        simp_rw [Complex.volume_ball]
      _ = ∑' j : ℕ, ENNReal.ofReal (r j ^ 2 * Real.pi) := by
        refine tsum_congr fun j ↦ ?_
        rw [← ENNReal.ofReal_pow (hr_nonneg j),
          ENNReal.ofReal_mul (sq_nonneg (r j)), ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
      _ = ENNReal.ofReal (∑' j : ℕ, r j ^ 2 * Real.pi) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (sq_nonneg _) Real.pi_pos.le)
          (hr2_sum.mul_right Real.pi)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  by_contra! hall
  have huniv : (⋃ j : ℕ, ball (z j) (r j)) = univ := eq_univ_of_forall hall
  rw [huniv] at hvol_lt_top
  have hvol_ge : ∀ R : ℝ, 0 ≤ R → ENNReal.ofReal R ^ 2 * ↑NNReal.pi ≤ volume (univ : Set ℂ) :=
    fun R _ ↦ by
      rw [← Complex.volume_ball (0 : ℂ) R]
      exact measure_mono (subset_univ _)
  let B : ℝ := (volume (univ : Set ℂ)).toReal
  have hB : ENNReal.ofReal B = volume (univ : Set ℂ) :=
    ENNReal.ofReal_toReal hvol_lt_top.ne
  have hpi_pos : (0 : ℝ) < Real.pi := Real.pi_pos
  let R : ℝ := Real.sqrt ((B + 1) / Real.pi)
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hR_vol := hvol_ge R hR_nonneg
  have hB_nonneg : 0 ≤ B := ENNReal.toReal_nonneg
  have hpi_coe : (↑NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
    rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  have hcalc : ENNReal.ofReal R ^ 2 * ↑NNReal.pi = ENNReal.ofReal (B + 1) := by
    rw [hpi_coe, ← ENNReal.ofReal_pow hR_nonneg, ← ENNReal.ofReal_mul (sq_nonneg R)]
    congr 1
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hpi_pos.ne']
  rw [hcalc, ← hB] at hR_vol
  have hle_real : B + 1 ≤ B :=
    (ENNReal.ofReal_le_ofReal_iff hB_nonneg).1 hR_vol
  linarith

/-- The identically `-∞` function `z ↦ (⊥ : EReal)` is not planar subharmonic. -/
theorem not_isPlanarSubharmonic_bot : ¬ IsPlanarSubharmonic (fun _ : ℂ ↦ (⊥ : EReal)) := by
  rintro ⟨_, z₀, hz₀⟩
  exact lt_irrefl (⊥ : EReal) hz₀

/-- **Sharpness of `∃ z₀, ⊥ < u z₀`**: although `u ≡ ⊥` is plurisubharmonic on `ℂ` and satisfies
`SubharmonicOrderLe (fun _ ↦ ⊥) ρ` for every `0 ≤ ρ`, no function `F : ℂ → ℂ` approximates
`u ≡ ⊥` in the Yulmukhametov sense at any `(β, ρ)`. -/
theorem not_exists_hasYulmukhametovApprox_bot (β ρ : ℝ) :
    IsPlurisubharmonicOn (fun _ : ℂ ↦ (⊥ : EReal)) univ ∧
      (0 ≤ ρ → SubharmonicOrderLe (fun _ : ℂ ↦ (⊥ : EReal)) ρ) ∧
      ¬ ∃ F : ℂ → ℂ, HasYulmukhametovApprox (fun _ : ℂ ↦ (⊥ : EReal)) F β ρ := by
  refine ⟨isPlurisubharmonicOn_bot univ, subharmonicOrderLe_bot, ?_⟩
  rintro ⟨F, C, _, z, r, htail, hout⟩
  obtain ⟨w, hw⟩ := exists_notMem_iUnion_ball_of_summable z htail.nonneg htail.summable
  exact lt_irrefl (⊥ : EReal) (hout w hw).2.1

/-- The exponential norm potential `z ↦ (Real.exp ‖z‖ : EReal)` is continuous and plurisubharmonic
on `ℂ`. -/
theorem isPlurisubharmonicOn_exp_norm :
    Continuous (fun z : ℂ ↦ Real.exp ‖z‖) ∧
      IsPlurisubharmonicOn (fun z : ℂ ↦ (Real.exp ‖z‖ : EReal)) univ := by
  have hnorm_psh : IsPlurisubharmonicOn (fun z : ℂ ↦ ((‖z‖ ^ (1 : ℝ) : ℝ) : EReal)) univ :=
    isPlurisubharmonicOn_norm_rpow isOpen_univ differentiableOn_id zero_lt_one
  have hnorm_eq : (fun z : ℂ ↦ (‖z‖ : EReal)) = fun z : ℂ ↦ ((‖z‖ ^ (1 : ℝ) : ℝ) : EReal) := by
    funext z
    rw [Real.rpow_one]
  rw [← hnorm_eq] at hnorm_psh
  have hcomp := IsPlurisubharmonicOn.comp_convexOn_monotone
    continuous_norm.continuousOn hnorm_psh convexOn_exp Real.exp_monotone
  exact ⟨Real.continuous_exp.comp continuous_norm, hcomp.2⟩

/-- The exponential norm potential `z ↦ (Real.exp ‖z‖ : EReal)` is planar subharmonic on `ℂ`. -/
theorem isPlanarSubharmonic_exp_norm :
    IsPlanarSubharmonic (fun z : ℂ ↦ (Real.exp ‖z‖ : EReal)) :=
  ⟨isPlurisubharmonicOn_exp_norm.2, 0, EReal.bot_lt_coe _⟩

/-- **Sharpness of finite growth order**: `z ↦ (Real.exp ‖z‖ : EReal)` is plurisubharmonic and
strictly greater than `⊥` everywhere on `ℂ`, yet satisfies `SubharmonicOrderLe` for no `ρ : ℝ`. -/
theorem not_subharmonicOrderLe_exp_norm (ρ : ℝ) :
    ¬ SubharmonicOrderLe (fun z : ℂ ↦ (Real.exp ‖z‖ : EReal)) ρ := by
  rintro ⟨hρ, hbound⟩
  obtain ⟨C, hC⟩ := hbound 1 zero_lt_one
  have htend := tendsto_exp_div_rpow_atTop (ρ + 1)
  obtain ⟨R, hR⟩ := (Filter.Eventually.and (eventually_ge_atTop (max 1 |C|))
    (tendsto_atTop.1 htend 3)).exists_forall_of_atTop
  obtain ⟨hR_max, hdiv⟩ := hR R le_rfl
  have hR1 : 1 ≤ R := (le_max_left 1 |C|).trans hR_max
  have hR_pos : 0 < R := zero_lt_one.trans_le hR1
  have hCR : C ≤ R ^ (ρ + 1) := by
    calc
      C ≤ |C| := le_abs_self C
      _ ≤ R := (le_max_right 1 |C|).trans hR_max
      _ = R ^ (1 : ℝ) := (Real.rpow_one R).symm
      _ ≤ R ^ (ρ + 1) := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hz := EReal.coe_le_coe_iff.1 (hC (R : ℂ))
  rw [Complex.norm_of_nonneg hR_pos.le] at hz
  have hrpow_pos : 0 < R ^ (ρ + 1) := Real.rpow_pos_of_pos hR_pos (ρ + 1)
  have hexp_ge : 3 * R ^ (ρ + 1) ≤ Real.exp R := (le_div_iff₀ hrpow_pos).1 hdiv
  linarith

/-- At comparison exponent `γ = 0`, the explicit disc family `z j = j + 2`,
`r j = ((j : ℝ) + 2)⁻¹ ^ 2` satisfies `IsTailRadiusLittleO`. -/
theorem isTailRadiusLittleO_inv_sq_zero :
    IsTailRadiusLittleO (fun j : ℕ ↦ ((j : ℂ) + 2))
      (fun j : ℕ ↦ (((j : ℝ) + 2)⁻¹) ^ 2) 0 := by
  have hr_nonneg : ∀ j : ℕ, 0 ≤ (((j : ℝ) + 2)⁻¹) ^ 2 := fun _ ↦ sq_nonneg _
  have hr_sum : Summable (fun j : ℕ ↦ (((j : ℝ) + 2)⁻¹) ^ 2) := by
    have hbase : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.2 one_lt_two
    simpa [inv_pow] using (summable_nat_add_iff 2).2 hbase
  refine ⟨hr_nonneg, hr_sum, ?_⟩
  let f : ℝ → ℕ → ℝ := fun R j ↦
    ({k : ℕ | R < ‖((k : ℂ) + 2)‖}).indicator (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹) ^ 2) j
  have htsum_eq : ∀ R : ℝ, (∑' j : {j : ℕ // R < ‖((j : ℂ) + 2)‖}, (((j.val : ℝ) + 2)⁻¹) ^ 2) /
      R ^ (0 : ℝ) = ∑' j : ℕ, f R j := fun R ↦ by
    rw [Real.rpow_zero, div_one]
    exact tsum_subtype {k : ℕ | R < ‖((k : ℂ) + 2)‖} (fun k : ℕ ↦ (((k : ℝ) + 2)⁻¹) ^ 2)
  simp_rw [htsum_eq]
  have hlim : ∀ j : ℕ, Tendsto (fun R : ℝ ↦ f R j) atTop (𝓝 0) := fun j ↦ by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ‖((j : ℂ) + 2)‖] with R hR
    exact (indicator_of_notMem (by simp [not_lt.2 hR]) _).symm
  have hbound : ∀ᶠ R : ℝ in atTop, ∀ j : ℕ, ‖f R j‖ ≤ (((j : ℝ) + 2)⁻¹) ^ 2 :=
    Eventually.of_forall fun R j ↦ by
      dsimp [f]
      by_cases hmem : R < ‖((j : ℂ) + 2)‖
      · rw [indicator_of_mem hmem]
        exact le_of_eq (abs_of_nonneg (sq_nonneg _))
      · rw [indicator_of_notMem hmem]
        simp [sq_nonneg]
  simpa using tendsto_tsum_of_dominated_convergence hr_sum hlim hbound

/-- **Sharpness of tail-decay exponent**: the explicit disc family `z j = j + 2`,
`r j = ((j : ℝ) + 2)⁻¹ ^ 2` satisfies `o(R ^ 0)` tail decay (`isTailRadiusLittleO_inv_sq_zero`),
yet fails `o(R ^ (-1))` tail decay. -/
theorem not_isTailRadiusLittleO_inv_sq_neg_one :
    ¬ IsTailRadiusLittleO (fun j : ℕ ↦ ((j : ℂ) + 2))
      (fun j : ℕ ↦ (((j : ℝ) + 2)⁻¹) ^ 2) (-1) := by
  intro h
  have htend := h.tendsto.comp tendsto_natCast_atTop_atTop
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 htend (1 / 4) (by norm_num)
  let N : ℕ := max N₀ 2
  have hN_ge2 : 2 ≤ N := le_max_right N₀ 2
  have hdist := hN₀ N (le_max_left N₀ 2)
  dsimp [Function.comp] at hdist
  rw [dist_zero_right] at hdist
  let r : ℕ → ℝ := fun j ↦ (((j : ℝ) + 2)⁻¹) ^ 2
  have hnorm_z : ∀ j : ℕ, ‖((j : ℂ) + 2)‖ = (j : ℝ) + 2 := fun j ↦ by
    have hcast : ((j : ℂ) + 2) = (((j : ℝ) + 2 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, Complex.norm_of_nonneg (by positivity)]
  have hN_ge1 : 1 ≤ N := le_trans (by decide) hN_ge2
  have hemb_gt : ∀ k : ℕ, (N : ℝ) < ‖(((N - 1 + k : ℕ) : ℂ) + 2)‖ := fun k ↦ by
    rw [hnorm_z]
    have hN1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
      rw [Nat.cast_sub hN_ge1, Nat.cast_one]
    push_cast [hN1]
    linarith
  have hemb_inj : Function.Injective (fun k : ℕ ↦ (⟨N - 1 + k, hemb_gt k⟩ :
      {j : ℕ // (N : ℝ) < ‖((j : ℂ) + 2)‖})) :=
    fun _ _ hab ↦ Nat.add_left_cancel (congrArg Subtype.val hab)
  let S : Finset {j : ℕ // (N : ℝ) < ‖((j : ℂ) + 2)‖} :=
    (Finset.range N).map ⟨_, hemb_inj⟩
  have hsum_le : ∑ x ∈ S, r x.val ≤ ∑' j : {j : ℕ // (N : ℝ) < ‖((j : ℂ) + 2)‖}, r j.val :=
    (h.summable.subtype _).sum_le_tsum S (fun j _ ↦ h.nonneg j.val)
  have htel_le : ∑ k ∈ Finset.range N,
      ((((N : ℝ) + (k : ℝ) + 1)⁻¹) - (((N : ℝ) + (k : ℝ) + 2)⁻¹)) ≤ ∑ x ∈ S, r x.val := by
    have hS_sum : ∑ x ∈ S, r x.val = ∑ k ∈ Finset.range N, r (N - 1 + k) :=
      Finset.sum_map _ _ _
    rw [hS_sum]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    dsimp [r]
    have hN1 : ((N - 1 + k : ℕ) : ℝ) + 2 = (N : ℝ) + (k : ℝ) + 1 := by
      have hsub : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
        rw [Nat.cast_sub hN_ge1, Nat.cast_one]
      push_cast [hsub]
      ring
    rw [hN1]
    have ha : 0 < (N : ℝ) + (k : ℝ) + 1 := by positivity
    have hb : 0 < (N : ℝ) + (k : ℝ) + 2 := by positivity
    rw [inv_sub_inv ha.ne' hb.ne']
    have hnum : ((N : ℝ) + (k : ℝ) + 2) - ((N : ℝ) + (k : ℝ) + 1) = 1 := by ring
    rw [hnum, one_div]
    have hprod : ((N : ℝ) + (k : ℝ) + 1) ^ 2 ≤
        ((N : ℝ) + (k : ℝ) + 1) * ((N : ℝ) + (k : ℝ) + 2) := by nlinarith
    rw [inv_pow]
    exact inv_anti₀ (by positivity) hprod
  have htel_eq : ∑ k ∈ Finset.range N,
      ((((N : ℝ) + (k : ℝ) + 1)⁻¹) - (((N : ℝ) + (k : ℝ) + 2)⁻¹)) =
      ((N : ℝ) + 1)⁻¹ - (2 * (N : ℝ) + 1)⁻¹ := by
    let g : ℕ → ℝ := fun k ↦ ((N : ℝ) + (k : ℝ) + 1)⁻¹
    have hfg : ∀ k : ℕ, (((N : ℝ) + (k : ℝ) + 1)⁻¹) - (((N : ℝ) + (k : ℝ) + 2)⁻¹) =
        g k - g (k + 1) := fun k ↦ by
      dsimp [g]
      push_cast
      ring_nf
    simp_rw [hfg]
    rw [Finset.sum_range_sub' g N]
    dsimp [g]
    congr 1 <;> ring_nf
  rw [htel_eq] at htel_le
  have hN_real : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge2
  have htail_lb : ((N : ℝ) + 1)⁻¹ - (2 * (N : ℝ) + 1)⁻¹ ≤
      ∑' j : {j : ℕ // (N : ℝ) < ‖((j : ℂ) + 2)‖}, r j.val :=
    htel_le.trans hsum_le
  have hquarter : (1 : ℝ) / 4 ≤
      (N : ℝ) * (((N : ℝ) + 1)⁻¹ - (2 * (N : ℝ) + 1)⁻¹) := by
    have hden1 : 0 < (N : ℝ) + 1 := by positivity
    have hden2 : 0 < 2 * (N : ℝ) + 1 := by positivity
    have hrew : (N : ℝ) * (((N : ℝ) + 1)⁻¹ - (2 * (N : ℝ) + 1)⁻¹) =
        (N : ℝ) ^ 2 / (((N : ℝ) + 1) * (2 * (N : ℝ) + 1)) := by
      field_simp
      ring
    rw [hrew, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have hquot_ge : (1 : ℝ) / 4 ≤
      (∑' j : {j : ℕ // (N : ℝ) < ‖((j : ℂ) + 2)‖}, r j.val) / (N : ℝ) ^ (-1 : ℝ) := by
    rw [Real.rpow_neg_one, div_inv_eq_mul, mul_comm]
    exact hquarter.trans (mul_le_mul_of_nonneg_left htail_lb (by positivity))
  have hnorm_ge : (1 : ℝ) / 4 ≤
      ‖(∑' j : {j : ℕ // (N : ℝ) < ‖((j : ℂ) + 2)‖}, r j.val) / (N : ℝ) ^ (-1 : ℝ)‖ :=
    hquot_ge.trans (Real.le_norm_self _)
  linarith

end Sharpness

end Complex
