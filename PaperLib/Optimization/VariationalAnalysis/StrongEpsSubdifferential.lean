/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.BrondstedRockafellar
public import PaperLib.Analysis.Convex.PolyhedralProximal
public import Mathlib.Analysis.Convex.Strong.Basic
public import Mathlib.Analysis.Convex.Strong.InnerProductSpace

import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Strong Convexity Modulus, Quadratic Regularization of `ε`-Subdifferentials, and DC Descent

On a real inner product space `E`, an extended-real functional `Φ : E → EReal` is `ρ`-strongly
convex (`Optimization.IsStronglyConvexEReal Φ ρ`) when `0 ≤ ρ` and the quadratically shifted
functional `x ↦ Φ x - (ρ / 2 * ‖x‖ ^ 2 : EReal)` has a convex real epigraph. Its supremal modulus
`Optimization.strongConvexityModulus Φ` is unconditionally attained whenever `Φ` has convex real
epigraph, and is finite whenever the effective domain contains two distinct points. Combining strong
convexity with approximate subdifferentials gives the parametric `ε`-subgradient inequality, exact
and bounded-domain quadratic regularization transfer bounds for `∂_ε(Φ + ρ/2 * ‖·‖^2)`, and the
one-step descent, telescoping, and strong criticality calculus for DC optimization.

## Main declarations

* **Extended-real strong convexity & modulus**: `Optimization.IsStronglyConvexEReal`,
  `Optimization.isStronglyConvexEReal_def`, `Optimization.isStronglyConvexEReal_iff`,
  `Optimization.IsStronglyConvexEReal.nonneg`,
  `Optimization.IsStronglyConvexEReal.convex_sub_half_norm_sq`,
  `Optimization.IsStronglyConvexEReal.convex_epigraph`,
  `Optimization.isStronglyConvexEReal_zero_iff`, `Optimization.IsStronglyConvexEReal.mono`,
  `Optimization.isStronglyConvexEReal_add_half_sq`, `Optimization.isStronglyConvexEReal_coe_iff`,
  `Optimization.isStronglyConvexEReal_coe_iff_of_nonneg`,
  `Optimization.IsStronglyConvexEReal.strongConvexOn_toReal`,
  `Optimization.IsStronglyConvexEReal.le_coe_sub_mul_norm_sq`,
  `Optimization.IsStronglyConvexEReal.toReal_le_sub_mul_norm_sq`,
  `Optimization.strongConvexityModulus`, `Optimization.strongConvexityModulus_def`,
  `Optimization.strongConvexityModulus_nonneg`,
  `Optimization.isStronglyConvexEReal_strongConvexityModulus`,
  `Optimization.bddAbove_isStronglyConvexEReal_of_exists_ne`,
  `Optimization.le_strongConvexityModulus_of_exists_ne`.
* **Strongly convex `ε`-subgradient inequality**:
  `Optimization.epsSubdifferential_stronglyConvex_ineq`,
  `Optimization.toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex`,
  `Optimization.epsSubdifferential_stronglyConvexModulus_ineq`,
  `Optimization.toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvexModulus`,
  `Optimization.subdifferential_stronglyConvex_ineq`,
  `Optimization.toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex`.
* **Quadratic regularization `ε`-subdifferential transfer**:
  `Optimization.epsSubdifferential_add_half_sq`,
  `Optimization.epsSubdifferential_sub_smul_of_add_half_sq`,
  `Optimization.subdifferential_add_half_sq_iff`.
* **DC criticality, local optimality, and step calculus**: `Optimization.IsCriticalPoint`,
  `Optimization.isCriticalPoint_def`, `Optimization.isCriticalPoint_iff`,
  `Optimization.IsCriticalPoint.mono`, `Optimization.IsStrongCriticalPoint`,
  `Optimization.isStrongCriticalPoint_def`, `Optimization.isStrongCriticalPoint_iff`,
  `Optimization.IsStrongCriticalPoint.mono`,
  `Optimization.IsStrongCriticalPoint.isCriticalPoint`,
  `Optimization.IsStrongCriticalPoint.isCriticalPoint_of_nonneg`,
  `Optimization.toReal_sub_le_of_mem_epsSubdifferential_inter`,
  `Optimization.IsStrongCriticalPoint.toReal_sub_le_of_inter_subdifferential`,
  `Optimization.dcStepGap`, `Optimization.dcStepGap_def`, `Optimization.dcStepGap_apply`,
  `Optimization.dcStepGap_sub_dcStepGap`,
  `Optimization.le_dcStepGap_of_mem_epsSubdifferential_stronglyConvex`,
  `Optimization.neg_le_dcStepGap_of_mem_epsSubdifferential`,
  `Optimization.dcStepGap_le_of_mem_epsSubdifferential_stronglyConvex`,
  `Optimization.dcStepGap_le_of_mem_epsSubdifferential`,
  `Optimization.dcStepGap_le_of_mem_epsSubdifferential_fenchelConjugate`,
  `Optimization.dcStepGap_le_of_mem_epsSubdifferential_fenchelConjugate_of_inGamma0`,
  `Optimization.neg_le_dcStepGap_of_mem_epsSubdifferential_next`,
  `Optimization.dcStep_descent_stronglyConvex`, `Optimization.dcStep_descent_stronglyConvex_exact`,
  `Optimization.mem_epsSubdifferential_of_dcStepGap_le`,
  `Optimization.mem_epsSubdifferential_of_neg_le_dcStepGap`,
  `Optimization.isCriticalPoint_of_dcStep_descent_le`,
  `Optimization.norm_sub_sq_le_of_dcStep_descent_le`, `Optimization.dcStep_sum_norm_sub_sq_le`,
  `Optimization.dcStep_min'_norm_sub_sq_le`, `Optimization.exists_lt_dcStep_norm_sub_sq_le`,
  `Optimization.dcStep_sum_norm_sub_sq_le_exact`,
  `Optimization.exists_lt_dcStep_norm_sub_sq_le_exact`,
  `Optimization.exists_lt_isCriticalPoint_of_dcStep`,
  `Optimization.isStrongCriticalPoint_of_mem_epsSubdifferential_fenchelConjugate`,
  `Optimization.mem_epsSubdifferential_fenchelConjugate_of_isStrongCriticalPoint`,
  `Optimization.isStrongCriticalPoint_iff_mem_epsSubdifferential_fenchelConjugate_of_isMinOn`,
  `Optimization.exists_mem_subdifferential_fenchelConjugate_of_isStrongCriticalPoint`,
  `Optimization.isStrongCriticalPoint_iff_exists_mem_epsSubdifferential_fenchelConjugate`.
* **Witnesses**: `Optimization.strongConvexityModulus_mul_half_norm_sq`,
  `Optimization.strongConvexityModulus_half_norm_sq_eq_one`,
  `Optimization.not_isStronglyConvexEReal_half_norm_sq_of_gt`,
  `Optimization.epsSubdifferential_sub_smul_sharpness_euclideanTwo`,
  `Optimization.exists_isCriticalPoint_not_isStrongCriticalPoint_euclideanTwo`.

## References

* Marwa El Halabi, George Orfanides, Tim Hoheisel, *Difference of Submodular Minimization via DC
  Programming*, arXiv:2305.11046 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section
noncomputable section

open Filter Set Topology TauCeti
open scoped BigOperators Pointwise RealInnerProductSpace

namespace Optimization

/-! ### Private `EReal` and inner-product quadratic helpers -/
section PrivateHelpers

private lemma ereal_sub_coe_le_coe_iff {u : EReal} {c d : ℝ} :
    u - (c : EReal) ≤ (d : EReal) ↔ u ≤ ((d + c : ℝ) : EReal) := by
  induction u with
  | bot => simp
  | coe r =>
    rw [← EReal.coe_sub, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff, sub_le_iff_le_add]
  | top => simp

private lemma ereal_sub_coe_sub_coe {u : EReal} {a b : ℝ} :
    u - (a : EReal) - (b : EReal) = u - ((a + b : ℝ) : EReal) := by
  induction u with
  | bot => simp
  | coe r => rw [← EReal.coe_sub, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring
  | top => simp only [EReal.top_sub_coe]

private lemma ereal_add_coe_sub_coe {u : EReal} {a b : ℝ} :
    u + (a : EReal) - (b : EReal) = u - ((b - a : ℝ) : EReal) := by
  induction u with
  | bot => simp
  | coe r => rw [← EReal.coe_add, ← EReal.coe_sub, ← EReal.coe_sub]; congr 1; ring
  | top => simp only [EReal.top_add_coe, EReal.top_sub_coe]

private lemma ereal_sub_coe_ne_top {u : EReal} (hu : u ≠ ⊤) (r : ℝ) : u - (r : EReal) ≠ ⊤ := by
  induction u with
  | bot => simp
  | coe s => rw [← EReal.coe_sub]; exact EReal.coe_ne_top _
  | top => exact (hu rfl).elim

private lemma toReal_sub_coe_eq {u : EReal} (hu_bot : u ≠ ⊥) (hu_top : u ≠ ⊤) (r : ℝ) :
    (u - (r : EReal)).toReal = u.toReal - r := by
  conv_lhs => rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_sub, EReal.toReal_coe]

private lemma toReal_add_coe_eq {u : EReal} (hu_bot : u ≠ ⊥) (hu_top : u ≠ ⊤) (r : ℝ) :
    (u + (r : EReal)).toReal = u.toReal + r := by
  conv_lhs => rw [← EReal.coe_toReal hu_top hu_bot, ← EReal.coe_add, EReal.toReal_coe]

private lemma strongConvex_quad_combo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {a b m s t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (x y : E) :
    a * (s - m / 2 * ‖x‖ ^ 2) + b * (t - m / 2 * ‖y‖ ^ 2) + m / 2 * ‖a • x + b • y‖ ^ 2 =
      a * s + b * t - m / 2 * a * b * ‖x - y‖ ^ 2 := by
  rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    inner_smul_right, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb, mul_pow, mul_pow]
  obtain rfl := eq_sub_of_add_eq hab
  ring_nf

private lemma convex_epigraph_of_convex_sub_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Ψ : E → EReal} {δ : ℝ} (hδ : 0 ≤ δ)
    (hconv : Convex ℝ {p : E × ℝ | Ψ p.1 - ((δ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}) :
    Convex ℝ {p : E × ℝ | Ψ p.1 ≤ p.2} := by
  intro p hp q hq a b ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hp hq ⊢
  have hp' : Ψ p.1 - ((δ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤
      ((p.2 - δ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub hp le_rfl
  have hq' : Ψ q.1 - ((δ / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤
      ((q.2 - δ / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) := by
    rw [EReal.coe_sub]; exact EReal.sub_le_sub hq le_rfl
  have hcomb := hconv (x := (p.1, p.2 - δ / 2 * ‖p.1‖ ^ 2))
    (y := (q.1, q.2 - δ / 2 * ‖q.1‖ ^ 2)) hp' hq' ha hb hab
  simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
    smul_eq_mul] at hcomb
  rw [ereal_sub_coe_le_coe_iff] at hcomb
  refine hcomb.trans (EReal.coe_le_coe_iff.2 ?_)
  rw [strongConvex_quad_combo ha hb hab p.1 q.1]
  have hpen : 0 ≤ δ / 2 * a * b * ‖p.1 - q.1‖ ^ 2 := by positivity
  linarith

private lemma half_norm_sq_sub_eq_inner_add {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ρ : ℝ) (x z : E) :
    ρ / 2 * ‖z‖ ^ 2 - ρ / 2 * ‖x‖ ^ 2 = ρ * ⟪z - x, x⟫ + ρ / 2 * ‖z - x‖ ^ 2 := by
  have hz : z = (z - x) + x := by abel
  conv_lhs => rw [hz, norm_add_sq_real]
  ring

private lemma quad_reg_data_of_mem_epsSubdifferential {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {Φ : E → EReal} {ρ ε : ℝ} {x y : E}
    (hy : y ∈ epsSubdifferential (innerₗ E)
      (fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x) :
    Φ x ≠ ⊥ ∧ Φ x ≠ ⊤ ∧ ∀ z : E, Φ z ≠ ⊥ := by
  refine ⟨fun hxb ↦ ?_, fun hxt ↦ ?_, fun z hzb ↦ ?_⟩
  · exact ne_bot_of_mem_epsSubdifferential (innerₗ E) hy (by dsimp; rw [hxb, EReal.bot_add])
  · exact ne_top_of_mem_epsSubdifferential (innerₗ E) hy
      (by dsimp; rw [hxt, ← EReal.coe_mul, EReal.top_add_coe])
  · exact apply_ne_bot_of_mem_epsSubdifferential (innerₗ E) hy z
      (by dsimp; rw [hzb, EReal.bot_add])

end PrivateHelpers

/-! ### Extended-real strong convexity and modulus -/
section StrongConvexEReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An extended-real functional `Φ : E → EReal` is `ρ`-strongly convex (`IsStronglyConvexEReal Φ ρ`)
when `0 ≤ ρ` and `x ↦ Φ x - (ρ / 2 * ‖x‖ ^ 2 : EReal)` has a convex real epigraph. -/
def IsStronglyConvexEReal (Φ : E → EReal) (ρ : ℝ) : Prop :=
  0 ≤ ρ ∧ Convex ℝ {p : E × ℝ | Φ p.1 - ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2}

/-- Definitional unfolding of `Optimization.IsStronglyConvexEReal`. -/
theorem isStronglyConvexEReal_def (Φ : E → EReal) (ρ : ℝ) :
    IsStronglyConvexEReal Φ ρ ↔
      0 ≤ ρ ∧ Convex ℝ {p : E × ℝ | Φ p.1 - ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
  Iff.rfl

/-- Simp characterization of `Optimization.IsStronglyConvexEReal`. -/
@[simp, grind =]
theorem isStronglyConvexEReal_iff {Φ : E → EReal} {ρ : ℝ} :
    IsStronglyConvexEReal Φ ρ ↔
      0 ≤ ρ ∧ Convex ℝ {p : E × ℝ | Φ p.1 - ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
  Iff.rfl

/-- Any strong convexity modulus `ρ` of `IsStronglyConvexEReal Φ ρ` is nonnegative. -/
theorem IsStronglyConvexEReal.nonneg {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) : 0 ≤ ρ :=
  hΦ.1

/-- The quadratically shifted epigraph `{p : E × ℝ | Φ p.1 - (ρ / 2 * ‖p.1‖ ^ 2) ≤ p.2}` is
convex. -/
theorem IsStronglyConvexEReal.convex_sub_half_norm_sq {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) :
    Convex ℝ {p : E × ℝ | Φ p.1 - ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} :=
  hΦ.2

/-- Every strongly convex extended-real functional has a convex real epigraph. -/
theorem IsStronglyConvexEReal.convex_epigraph {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2} :=
  convex_epigraph_of_convex_sub_half_norm_sq hΦ.nonneg hΦ.convex_sub_half_norm_sq

/-- `0`-strong convexity in `EReal` coincides with convexity of the real epigraph. -/
theorem isStronglyConvexEReal_zero_iff {Φ : E → EReal} :
    IsStronglyConvexEReal Φ 0 ↔ Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2} := by
  simp only [isStronglyConvexEReal_iff, le_refl, zero_div, zero_mul, EReal.coe_zero, sub_zero,
    true_and]

/-- Antitonicity of `IsStronglyConvexEReal` in the modulus (`0 ≤ ρ₁ ≤ ρ₂`). -/
theorem IsStronglyConvexEReal.mono {Φ : E → EReal} {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 ≤ ρ₁) (hρ : ρ₁ ≤ ρ₂)
    (hΦ : IsStronglyConvexEReal Φ ρ₂) : IsStronglyConvexEReal Φ ρ₁ := by
  refine ⟨hρ₁, convex_epigraph_of_convex_sub_half_norm_sq
    (Ψ := fun x ↦ Φ x - ((ρ₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) (sub_nonneg.2 hρ) ?_⟩
  convert hΦ.2 using 3 with p
  rw [ereal_sub_coe_sub_coe, show ρ₁ / 2 * ‖p.1‖ ^ 2 + (ρ₂ - ρ₁) / 2 * ‖p.1‖ ^ 2 =
    ρ₂ / 2 * ‖p.1‖ ^ 2 by ring]

/-- Adding `(ρ / 2 * ‖x‖ ^ 2 : EReal)` (`0 ≤ ρ`) to a `ρ₀`-strongly convex functional increases
its strong convexity modulus to `ρ₀ + ρ`. -/
theorem isStronglyConvexEReal_add_half_sq {Φ : E → EReal} {ρ₀ ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ₀) (hρ : 0 ≤ ρ) :
    IsStronglyConvexEReal (fun x ↦ Φ x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) (ρ₀ + ρ) := by
  refine ⟨add_nonneg hΦ.nonneg hρ, ?_⟩
  convert hΦ.2 using 3 with p
  rw [ereal_add_coe_sub_coe]
  ring_nf

/-- For a real-valued function `f : E → ℝ`, `IsStronglyConvexEReal` reduces to `0 ≤ ρ` and
Mathlib's `StrongConvexOn Set.univ ρ f`. -/
theorem isStronglyConvexEReal_coe_iff {f : E → ℝ} {ρ : ℝ} :
    IsStronglyConvexEReal (fun x ↦ (f x : EReal)) ρ ↔ 0 ≤ ρ ∧ StrongConvexOn Set.univ ρ f := by
  classical
  rw [isStronglyConvexEReal_iff, strongConvexOn_iff_convex, convexOn_iff_convex_epigraph_ite]
  refine and_congr_right fun _ ↦ ?_
  congr! 3 with p

/-- For `0 ≤ ρ`, `IsStronglyConvexEReal (fun x ↦ (f x : EReal)) ρ` is equivalent to
`StrongConvexOn Set.univ ρ f`. -/
theorem isStronglyConvexEReal_coe_iff_of_nonneg {f : E → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsStronglyConvexEReal (fun x ↦ (f x : EReal)) ρ ↔ StrongConvexOn Set.univ ρ f := by
  rw [isStronglyConvexEReal_coe_iff, and_iff_right hρ]

/-- Convex-combination inequality for an extended-real `ρ`-strongly convex functional avoiding `⊥`:
for `Φ x ≠ ⊤`, `Φ y ≠ ⊤`, and `a, b ≥ 0` with `a + b = 1`,
`Φ (a • x + b • y) ≤ (a * (Φ x).toReal + b * (Φ y).toReal - ρ / 2 * a * b * ‖x - y‖ ^ 2)`. -/
theorem IsStronglyConvexEReal.le_coe_sub_mul_norm_sq {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) (hbot : ∀ z : E, Φ z ≠ ⊥) {x y : E}
    (hx : Φ x ≠ ⊤) (hy : Φ y ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    Φ (a • x + b • y) ≤
      ((a * (Φ x).toReal + b * (Φ y).toReal - ρ / 2 * a * b * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  let Ψ : E → EReal := fun z ↦ Φ z - ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hcomb := le_coe_of_convex_epigraph (f := Ψ) hΦ.2 (ereal_sub_coe_ne_top hx _)
    (ereal_sub_coe_ne_top hy _) ha hb hab
  dsimp only [Ψ] at hcomb
  rw [toReal_sub_coe_eq (hbot x) hx, toReal_sub_coe_eq (hbot y) hy,
    ereal_sub_coe_le_coe_iff] at hcomb
  rwa [strongConvex_quad_combo ha hb hab x y] at hcomb

/-- Real-representative convex-combination inequality for an extended-real `ρ`-strongly convex
functional avoiding `⊥`. -/
theorem IsStronglyConvexEReal.toReal_le_sub_mul_norm_sq {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) (hbot : ∀ z : E, Φ z ≠ ⊥) {x y : E}
    (hx : Φ x ≠ ⊤) (hy : Φ y ≠ ⊤) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (Φ (a • x + b • y)).toReal ≤
      a * (Φ x).toReal + b * (Φ y).toReal - ρ / 2 * a * b * ‖x - y‖ ^ 2 := by
  simpa only [EReal.toReal_coe] using
    EReal.toReal_le_toReal (hΦ.le_coe_sub_mul_norm_sq hbot hx hy ha hb hab) (hbot _)
      (EReal.coe_ne_top _)

/-- The real representative `x ↦ (Φ x).toReal` of an extended-real `ρ`-strongly convex functional
avoiding `⊥` satisfies `StrongConvexOn {z | Φ z ≠ ⊤} ρ`. -/
theorem IsStronglyConvexEReal.strongConvexOn_toReal {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) (hbot : ∀ z : E, Φ z ≠ ⊥) :
    StrongConvexOn {z : E | Φ z ≠ ⊤} ρ (fun z ↦ (Φ z).toReal) := by
  refine ⟨convex_setOf_ne_top hΦ.convex_epigraph, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  linarith [hΦ.toReal_le_sub_mul_norm_sq hbot hx hy ha hb hab]

/-- The *strong convexity modulus* `strongConvexityModulus Φ` of `Φ : E → EReal`, defined as
`sSup {ρ : ℝ | IsStronglyConvexEReal Φ ρ}`. -/
def strongConvexityModulus (Φ : E → EReal) : ℝ :=
  sSup {ρ : ℝ | IsStronglyConvexEReal Φ ρ}

/-- Definitional formula for `Optimization.strongConvexityModulus`. -/
theorem strongConvexityModulus_def (Φ : E → EReal) :
    strongConvexityModulus Φ = sSup {ρ : ℝ | IsStronglyConvexEReal Φ ρ} :=
  rfl

/-- The strong convexity modulus of any extended-real functional is nonnegative. -/
theorem strongConvexityModulus_nonneg (Φ : E → EReal) : 0 ≤ strongConvexityModulus Φ :=
  Real.sSup_nonneg fun _ hρ ↦ hρ.nonneg

/-- For any functional with convex real epigraph, `strongConvexityModulus Φ` is itself a valid
strong convexity modulus (unconditionally, whether the modulus set is bounded above or not). -/
theorem isStronglyConvexEReal_strongConvexityModulus {Φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2}) :
    IsStronglyConvexEReal Φ (strongConvexityModulus Φ) := by
  let S : Set ℝ := {ρ : ℝ | IsStronglyConvexEReal Φ ρ}
  have h0S : (0 : ℝ) ∈ S := isStronglyConvexEReal_zero_iff.2 hconv
  by_cases hbdd : BddAbove S
  · change IsStronglyConvexEReal Φ (sSup S)
    set μ : ℝ := sSup S
    have hμ_nonneg : 0 ≤ μ := le_csSup hbdd h0S
    rcases eq_or_lt_of_le hμ_nonneg with hμ0 | hμ_pos
    · rw [← hμ0]; exact h0S
    · refine ⟨hμ_nonneg, fun p hp q hq a b ha hb hab ↦ ?_⟩
      simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
        smul_eq_mul] at hp hq ⊢
      have hpx_le : Φ p.1 ≤ ((p.2 + μ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) :=
        ereal_sub_coe_le_coe_iff.1 hp
      have hqy_le : Φ q.1 ≤ ((q.2 + μ / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) :=
        ereal_sub_coe_le_coe_iff.1 hq
      have hcomb_top : Φ (a • p.1 + b • q.1) ≠ ⊤ := by
        have h0 := hconv (x := (p.1, p.2 + μ / 2 * ‖p.1‖ ^ 2))
          (y := (q.1, q.2 + μ / 2 * ‖q.1‖ ^ 2)) hpx_le hqy_le ha hb hab
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul] at h0
        exact ne_top_of_le_ne_top (EReal.coe_ne_top _) h0
      induction hz : Φ (a • p.1 + b • q.1) with
      | bot => simp
      | top => exact (hcomb_top hz).elim
      | coe r =>
        rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
        refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
        set C : ℝ := a * b * ‖p.1 - q.1‖ ^ 2 + 1
        have hC_pos : 0 < C := by positivity
        set ρ : ℝ := max 0 (μ - δ / C)
        have hρ_nonneg : 0 ≤ ρ := le_max_left _ _
        have hρ_lt : ρ < μ := max_lt hμ_pos (sub_lt_self μ (div_pos hδ hC_pos))
        obtain ⟨ρ', hρ'S, hρ_lt'⟩ := (lt_csSup_iff hbdd ⟨0, h0S⟩).1 hρ_lt
        have hΦρ : IsStronglyConvexEReal Φ ρ := hρ'S.mono hρ_nonneg hρ_lt'.le
        have hpρ : Φ p.1 - ((ρ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤
            ((p.2 + (μ - ρ) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) :=
          ereal_sub_coe_le_coe_iff.2 (hpx_le.trans (EReal.coe_le_coe_iff.2 (by linarith)))
        have hqρ : Φ q.1 - ((ρ / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) ≤
            ((q.2 + (μ - ρ) / 2 * ‖q.1‖ ^ 2 : ℝ) : EReal) :=
          ereal_sub_coe_le_coe_iff.2 (hqy_le.trans (EReal.coe_le_coe_iff.2 (by linarith)))
        have hcombρ := hΦρ.2 (x := (p.1, p.2 + (μ - ρ) / 2 * ‖p.1‖ ^ 2))
          (y := (q.1, q.2 + (μ - ρ) / 2 * ‖q.1‖ ^ 2)) hpρ hqρ ha hb hab
        simp only [mem_ofPred_eq, Prod.fst_add, Prod.smul_fst, Prod.snd_add, Prod.smul_snd,
          smul_eq_mul] at hcombρ
        rw [hz, ereal_sub_coe_le_coe_iff, EReal.coe_le_coe_iff] at hcombρ
        have hid2 : a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 - ‖a • p.1 + b • q.1‖ ^ 2 =
            a * b * ‖p.1 - q.1‖ ^ 2 := by
          have hq' := strongConvex_quad_combo ha hb hab (m := (2 : ℝ)) (s := 0) (t := 0) p.1 q.1
          norm_num at hq'; linarith
        have hid : r - μ / 2 * ‖a • p.1 + b • q.1‖ ^ 2 ≤
            a * p.2 + b * q.2 + (μ - ρ) / 2 * (a * b * ‖p.1 - q.1‖ ^ 2) := by
          have h1 : a * (p.2 + (μ - ρ) / 2 * ‖p.1‖ ^ 2) +
              b * (q.2 + (μ - ρ) / 2 * ‖q.1‖ ^ 2) +
              ρ / 2 * ‖a • p.1 + b • q.1‖ ^ 2 - μ / 2 * ‖a • p.1 + b • q.1‖ ^ 2 =
              a * p.2 + b * q.2 + (μ - ρ) / 2 * (a * ‖p.1‖ ^ 2 + b * ‖q.1‖ ^ 2 -
                ‖a • p.1 + b • q.1‖ ^ 2) := by ring
          rw [hid2] at h1; linarith
        have hμρ_le : μ - ρ ≤ δ / C := by
          have := le_max_right (0 : ℝ) (μ - δ / C); dsimp only [ρ]; linarith
        have hC_le : 0 ≤ a * b * ‖p.1 - q.1‖ ^ 2 := by positivity
        have hrem : (μ - ρ) / 2 * (a * b * ‖p.1 - q.1‖ ^ 2) ≤ δ := by
          calc (μ - ρ) / 2 * (a * b * ‖p.1 - q.1‖ ^ 2)
              ≤ (δ / C) / 2 * C := by gcongr; linarith
            _ = δ / 2 := by field_simp [hC_pos.ne']
            _ ≤ δ := by linarith
        linarith
  · rw [strongConvexityModulus_def, Real.sSup_of_not_bddAbove hbdd]
    exact h0S

/-- If `Φ : E → EReal` avoids `⊥` and is finite at two distinct points `x ≠ y`, then the set of
strong convexity moduli `{ρ : ℝ | IsStronglyConvexEReal Φ ρ}` is bounded above. -/
theorem bddAbove_isStronglyConvexEReal_of_exists_ne {Φ : E → EReal} {x y : E} (hne : x ≠ y)
    (hx : Φ x ≠ ⊤) (hy : Φ y ≠ ⊤) (hbot : ∀ z : E, Φ z ≠ ⊥) :
    BddAbove {ρ : ℝ | IsStronglyConvexEReal Φ ρ} := by
  have hxy_pos : 0 < ‖x - y‖ ^ 2 / 8 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne); positivity
  refine ⟨((1 / 2 : ℝ) * (Φ x).toReal + (1 / 2 : ℝ) * (Φ y).toReal -
    (Φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)).toReal) / (‖x - y‖ ^ 2 / 8), fun ρ hρ ↦ ?_⟩
  have hmid := hρ.toReal_le_sub_mul_norm_sq hbot hx hy (a := 1 / 2) (b := 1 / 2) (by norm_num)
    (by norm_num) (by norm_num)
  rw [le_div_iff₀ hxy_pos]
  linarith

/-- Whenever `Φ` avoids `⊥`, is finite at two distinct points `x ≠ y`, and is `ρ`-strongly convex,
`ρ ≤ strongConvexityModulus Φ`. -/
theorem le_strongConvexityModulus_of_exists_ne {Φ : E → EReal} {ρ : ℝ}
    (hΦ : IsStronglyConvexEReal Φ ρ) {x y : E} (hne : x ≠ y) (hx : Φ x ≠ ⊤) (hy : Φ y ≠ ⊤)
    (hbot : ∀ z : E, Φ z ≠ ⊥) : ρ ≤ strongConvexityModulus Φ :=
  le_csSup (bddAbove_isStronglyConvexEReal_of_exists_ne hne hx hy hbot) hΦ

end StrongConvexEReal

/-! ### Strongly convex `ε`-subgradient inequality -/
section StronglyConvexEpsSubdifferential

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Approximate `ε`-subgradient inequality for strongly convex functions**: if `Φ` is
`ρ`-strongly convex, `0 < t ≤ 1`, and `y ∈ ∂_ε Φ(x)`, then for every `z : E`,
`Φ x + (⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t) ≤ Φ z`. -/
theorem epsSubdifferential_stronglyConvex_ineq {Φ : E → EReal} {ρ ε t : ℝ} {x y : E}
    (hΦ : IsStronglyConvexEReal Φ ρ) (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hy : y ∈ epsSubdifferential (innerₗ E) Φ ε x) (z : E) :
    Φ x + ((⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t : ℝ) : EReal) ≤ Φ z := by
  rcases eq_or_ne (Φ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  have hbot : ∀ w : E, Φ w ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential (innerₗ E) hy
  have hx_top : Φ x ≠ ⊤ := ne_top_of_mem_epsSubdifferential (innerₗ E) hy
  let w : E := (1 - t) • x + t • z
  have hconv := hΦ.le_coe_sub_mul_norm_sq hbot hx_top hz (sub_nonneg.2 ht₁) ht₀.le
    (sub_add_cancel 1 t)
  have hsub := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy
    (ne_top_of_le_ne_top (EReal.coe_ne_top _) hconv)
  have hw_inner : (innerₗ E) (w - x) y = t * ⟪y, z - x⟫ := by
    have hw_sub : w - x = t • (z - x) := by dsimp only [w]; module
    rw [innerₗ_apply_apply, hw_sub, real_inner_smul_left, real_inner_comm]
  rw [hw_inner] at hsub
  have hconv_real : (Φ w).toReal ≤ (1 - t) * (Φ x).toReal + t * (Φ z).toReal -
      ρ / 2 * (1 - t) * t * ‖x - z‖ ^ 2 := by
    simpa only [w, EReal.toReal_coe] using
      EReal.toReal_le_toReal hconv (hbot w) (EReal.coe_ne_top _)
  rw [norm_sub_rev x z] at hconv_real
  have hmul : t * ((Φ x).toReal + ⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t) ≤
      t * (Φ z).toReal := by
    have hdiv : t * (ε / t) = ε := mul_div_cancel₀ ε ht₀.ne'
    nlinarith
  have hreal : (Φ x).toReal + ⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t ≤
      (Φ z).toReal :=
    le_of_mul_le_mul_left hmul ht₀
  rw [← EReal.coe_toReal hx_top (hbot x), ← EReal.coe_toReal hz (hbot z), ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

/-- Real-representative approximate `ε`-subgradient inequality for strongly convex functions. -/
theorem toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex {Φ : E → EReal}
    {ρ ε t : ℝ} {x y : E} (hΦ : IsStronglyConvexEReal Φ ρ) (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hy : y ∈ epsSubdifferential (innerₗ E) Φ ε x) {z : E} (hz : Φ z ≠ ⊤) :
    (Φ x).toReal + ⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t ≤ (Φ z).toReal := by
  have hbot : ∀ w : E, Φ w ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential (innerₗ E) hy
  have h := epsSubdifferential_stronglyConvex_ineq hΦ ht₀ ht₁ hy z
  rw [← EReal.coe_toReal (ne_top_of_mem_epsSubdifferential (innerₗ E) hy) (hbot x),
    ← EReal.coe_toReal hz (hbot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

/-- Specialization of `epsSubdifferential_stronglyConvex_ineq` using `strongConvexityModulus Φ`. -/
theorem epsSubdifferential_stronglyConvexModulus_ineq {Φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2}) {ε t : ℝ} {x y : E} (ht₀ : 0 < t)
    (ht₁ : t ≤ 1) (hy : y ∈ epsSubdifferential (innerₗ E) Φ ε x) (z : E) :
    Φ x + ((⟪y, z - x⟫ + strongConvexityModulus Φ * (1 - t) / 2 * ‖z - x‖ ^ 2 -
      ε / t : ℝ) : EReal) ≤ Φ z :=
  epsSubdifferential_stronglyConvex_ineq (isStronglyConvexEReal_strongConvexityModulus hconv)
    ht₀ ht₁ hy z

/-- Real-representative specialization using `strongConvexityModulus Φ`. -/
theorem toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvexModulus {Φ : E → EReal}
    (hconv : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2}) {ε t : ℝ} {x y : E} (ht₀ : 0 < t)
    (ht₁ : t ≤ 1) (hy : y ∈ epsSubdifferential (innerₗ E) Φ ε x) {z : E} (hz : Φ z ≠ ⊤) :
    (Φ x).toReal + ⟪y, z - x⟫ + strongConvexityModulus Φ * (1 - t) / 2 * ‖z - x‖ ^ 2 - ε / t ≤
      (Φ z).toReal :=
  toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex
    (isStronglyConvexEReal_strongConvexityModulus hconv) ht₀ ht₁ hy hz

/-- Exact (`ε = 0`) subgradient inequality for `ρ`-strongly convex functions:
`Φ x + (⟪y, z - x⟫ + ρ / 2 * ‖z - x‖ ^ 2) ≤ Φ z`. -/
theorem subdifferential_stronglyConvex_ineq {Φ : E → EReal} {ρ : ℝ} {x y : E}
    (hΦ : IsStronglyConvexEReal Φ ρ) (hy : y ∈ subdifferential (innerₗ E) Φ x) (z : E) :
    Φ x + ((⟪y, z - x⟫ + ρ / 2 * ‖z - x‖ ^ 2 : ℝ) : EReal) ≤ Φ z := by
  rcases eq_or_ne (Φ z) ⊤ with hz | hz
  · rw [hz]; exact le_top
  have hbot : ∀ w : E, Φ w ≠ ⊥ := apply_ne_bot_of_mem_subdifferential (innerₗ E) hy
  have hx_top : Φ x ≠ ⊤ := ne_top_of_mem_subdifferential (innerₗ E) hy
  have hy0 : y ∈ epsSubdifferential (innerₗ E) Φ 0 x := by rwa [epsSubdifferential_zero]
  have hlim : (Φ x).toReal + ⟪y, z - x⟫ + ρ / 2 * ‖z - x‖ ^ 2 ≤ (Φ z).toReal := by
    have hcont : Continuous (fun t : ℝ ↦ (Φ x).toReal + ⟪y, z - x⟫ +
        ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - 0 / t) := by
      simp only [zero_div, sub_zero]; fun_prop
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0,
        (Φ x).toReal + ⟪y, z - x⟫ + ρ * (1 - t) / 2 * ‖z - x‖ ^ 2 - 0 / t ≤ (Φ z).toReal := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex hΦ ht.1 ht.2.le hy0 hz
    simpa only [sub_zero, zero_div, mul_one] using le_of_tendsto hcont.continuousWithinAt hev
  rw [← EReal.coe_toReal hx_top (hbot x), ← EReal.coe_toReal hz (hbot z), ← EReal.coe_add,
    EReal.coe_le_coe_iff]
  linarith

/-- Real-representative exact subgradient inequality for `ρ`-strongly convex functions. -/
theorem toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex {Φ : E → EReal} {ρ : ℝ}
    {x y : E} (hΦ : IsStronglyConvexEReal Φ ρ) (hy : y ∈ subdifferential (innerₗ E) Φ x)
    {z : E} (hz : Φ z ≠ ⊤) :
    (Φ x).toReal + ⟪y, z - x⟫ + ρ / 2 * ‖z - x‖ ^ 2 ≤ (Φ z).toReal := by
  have hbot : ∀ w : E, Φ w ≠ ⊥ := apply_ne_bot_of_mem_subdifferential (innerₗ E) hy
  have h := subdifferential_stronglyConvex_ineq hΦ hy z
  rw [← EReal.coe_toReal (ne_top_of_mem_subdifferential (innerₗ E) hy) (hbot x),
    ← EReal.coe_toReal hz (hbot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at h
  linarith

end StronglyConvexEpsSubdifferential

/-! ### Quadratic regularization `ε`-subdifferential transfer -/
section QuadraticRegularizationTransfer

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Adding a quadratic regularizer `z ↦ (ρ / 2 * ‖z‖ ^ 2 : EReal)` (`0 ≤ ρ`) shifts `ε`-subgradients
by `+ρ • x`: if `y - ρ • x ∈ ∂_ε Φ(x)`, then `y ∈ ∂_ε (Φ + ρ / 2 * ‖·‖ ^ 2)(x)`. -/
theorem epsSubdifferential_add_half_sq {Φ : E → EReal} {ρ ε : ℝ} (hρ : 0 ≤ ρ) {x y : E}
    (hy : y - ρ • x ∈ epsSubdifferential (innerₗ E) Φ ε x) :
    y ∈ epsSubdifferential (innerₗ E) (fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x := by
  have hx_bot : Φ x ≠ ⊥ := ne_bot_of_mem_epsSubdifferential (innerₗ E) hy
  have hx_top : Φ x ≠ ⊤ := ne_top_of_mem_epsSubdifferential (innerₗ E) hy
  have hbot : ∀ z : E, Φ z ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential (innerₗ E) hy
  refine (mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ E)
    (fun z ↦ EReal.add_ne_bot_iff.2 ⟨hbot z, EReal.coe_ne_bot _⟩)
    (EReal.add_ne_top hx_top (EReal.coe_ne_top _))).2 fun z hz ↦ ?_
  have hz_top : Φ z ≠ ⊤ := fun hzt ↦ hz (by rw [hzt, EReal.top_add_coe])
  have hsub := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy hz_top
  rw [innerₗ_apply_apply, inner_sub_right, inner_smul_right] at hsub
  have hquad := half_norm_sq_sub_eq_inner_add ρ x z
  have hnonneg : 0 ≤ ρ / 2 * ‖z - x‖ ^ 2 := by positivity
  rw [toReal_add_coe_eq hx_bot hx_top, toReal_add_coe_eq (hbot z) hz_top, innerₗ_apply_apply]
  linarith

/-- Bounded-domain reverse transfer for quadratic regularization: if `Φ` has convex real epigraph
whose effective domain has diameter at most `D ≥ 0` and `0 ≤ ρ`, then every `ε`-subgradient
`y ∈ ∂_ε (Φ + ρ / 2 * ‖·‖ ^ 2)(x)` yields `y - ρ • x ∈ ∂_{ε'} Φ(x)` with
`ε' = if ε ≤ ρ * D ^ 2 / 2 then Real.sqrt (2 * ρ * ε) * D else ρ * D ^ 2 / 2 + ε`. -/
theorem epsSubdifferential_sub_smul_of_add_half_sq {Φ : E → EReal} {ρ D ε : ℝ}
    (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (hconv : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2})
    (hdiam : ∀ u v : E, Φ u ≠ ⊤ → Φ v ≠ ⊤ → ‖u - v‖ ≤ D) {x y : E}
    (hy : y ∈ epsSubdifferential (innerₗ E)
      (fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x) :
    y - ρ • x ∈ epsSubdifferential (innerₗ E) Φ
      (if ε ≤ ρ * D ^ 2 / 2 then Real.sqrt (2 * ρ * ε) * D else ρ * D ^ 2 / 2 + ε) x := by
  let Ψ : E → EReal := fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  obtain ⟨hx_bot, hx_top, hbot⟩ := quad_reg_data_of_mem_epsSubdifferential hy
  have hε_nonneg : 0 ≤ ε := nonneg_of_mem_epsSubdifferential (innerₗ E) hy
  have hΨ_sc : IsStronglyConvexEReal Ψ ρ := by
    simpa only [Ψ, zero_add] using
      isStronglyConvexEReal_add_half_sq (isStronglyConvexEReal_zero_iff.2 hconv) hρ
  refine (mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ E) hbot hx_top).2
    fun z hz_top ↦ ?_
  have hΨz_top : Ψ z ≠ ⊤ := EReal.add_ne_top hz_top (EReal.coe_ne_top _)
  have hstep (t : ℝ) (ht₀ : 0 < t) (ht₁ : t ≤ 1) :
      (Φ x).toReal + ⟪z - x, y - ρ • x⟫ - (t * (ρ * D ^ 2 / 2) + ε / t) ≤ (Φ z).toReal := by
    have hineq := toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex hΨ_sc ht₀ ht₁ hy
      hΨz_top
    rw [toReal_add_coe_eq hx_bot hx_top, toReal_add_coe_eq (hbot z) hz_top,
      real_inner_comm (z - x) y] at hineq
    have hquad := half_norm_sq_sub_eq_inner_add ρ x z
    have hzx_sq : ‖z - x‖ ^ 2 ≤ D ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hdiam z x hz_top hx_top) 2
    have hmul_sq : t * (ρ * ‖z - x‖ ^ 2 / 2) ≤ t * (ρ * D ^ 2 / 2) := by gcongr
    rw [inner_sub_right, inner_smul_right]
    linarith
  split_ifs with hcond
  · rcases eq_or_lt_of_le hε_nonneg with rfl | hε_pos
    · simp only [mul_zero, Real.sqrt_zero, zero_mul, sub_zero, innerₗ_apply_apply]
      refine le_of_forall_pos_le_add fun η hη ↦ ?_
      set A : ℝ := ρ * D ^ 2 / 2
      have hA_nonneg : 0 ≤ A := by positivity
      set t : ℝ := min 1 (η / (A + 1))
      have ht₀ : 0 < t := lt_min zero_lt_one (div_pos hη (by linarith))
      have htA : t * A ≤ η := by
        calc t * A ≤ (η / (A + 1)) * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA_nonneg
          _ = η * (A / (A + 1)) := by ring
          _ ≤ η * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hη.le
          _ = η := mul_one η
      have hs := hstep t ht₀ (min_le_left _ _)
      simp only [zero_div, add_zero] at hs
      linarith
    · set A : ℝ := ρ * D ^ 2 / 2
      have hA_pos : 0 < A := hε_pos.trans_le hcond
      set t : ℝ := Real.sqrt (ε / A)
      have ht₀ : 0 < t := Real.sqrt_pos.2 (div_pos hε_pos hA_pos)
      have ht₁ : t ≤ 1 := Real.sqrt_le_one.2 ((div_le_one hA_pos).2 hcond)
      have h1 : t * A = Real.sqrt (ε * A) := by
        calc t * A = Real.sqrt (ε / A) * Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hA_pos.le]
          _ = Real.sqrt ((ε / A) * A ^ 2) := (Real.sqrt_mul (div_pos hε_pos hA_pos).le _).symm
          _ = Real.sqrt (ε * A) := by congr 1; field_simp [hA_pos.ne']
      have h2 : ε / t = Real.sqrt (ε * A) := by
        calc ε / t = Real.sqrt (ε ^ 2) / Real.sqrt (ε / A) := by rw [Real.sqrt_sq hε_pos.le]
          _ = Real.sqrt (ε ^ 2 / (ε / A)) := (Real.sqrt_div (sq_nonneg ε) _).symm
          _ = Real.sqrt (ε * A) := by congr 1; field_simp [hε_pos.ne', hA_pos.ne']
      have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hsum : t * A + ε / t = Real.sqrt (2 * ρ * ε) * D := by
        conv_lhs => rw [h1, h2, ← two_mul, h2_eq, ← Real.sqrt_mul (by norm_num)]
        conv_rhs => rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (by positivity)]
        congr 1; dsimp only [A]; ring
      have hs := hstep t ht₀ ht₁
      rw [hsum] at hs
      rw [innerₗ_apply_apply]
      exact hs
  · simpa only [one_mul, div_one, innerₗ_apply_apply] using hstep 1 zero_lt_one le_rfl

/-- Exact (`ε = 0`) subdifferential transfer for quadratic regularization on any convex functional:
for `0 ≤ ρ` and `Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2}`,
`y ∈ ∂(Φ + ρ / 2 * ‖·‖ ^ 2)(x) ↔ y - ρ • x ∈ ∂Φ(x)`. -/
theorem subdifferential_add_half_sq_iff {Φ : E → EReal} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hconv : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2}) {x y : E} :
    y ∈ subdifferential (innerₗ E) (fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x ↔
      y - ρ • x ∈ subdifferential (innerₗ E) Φ x := by
  constructor
  · intro hy
    rw [← epsSubdifferential_zero] at hy ⊢
    let Ψ : E → EReal := fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
    obtain ⟨hx_bot, hx_top, hbot⟩ := quad_reg_data_of_mem_epsSubdifferential hy
    have hΨ_sc : IsStronglyConvexEReal Ψ ρ := by
      simpa only [Ψ, zero_add] using
        isStronglyConvexEReal_add_half_sq (isStronglyConvexEReal_zero_iff.2 hconv) hρ
    refine (mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ E) hbot hx_top).2
      fun z hz_top ↦ ?_
    have hΨz_top : Ψ z ≠ ⊤ := EReal.add_ne_top hz_top (EReal.coe_ne_top _)
    have hy' : y ∈ subdifferential (innerₗ E) Ψ x := by rwa [epsSubdifferential_zero] at hy
    have hineq := toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex hΨ_sc hy' hΨz_top
    rw [toReal_add_coe_eq hx_bot hx_top, toReal_add_coe_eq (hbot z) hz_top,
      real_inner_comm (z - x) y] at hineq
    have hquad := half_norm_sq_sub_eq_inner_add ρ x z
    rw [innerₗ_apply_apply, inner_sub_right, inner_smul_right]
    linarith
  · intro hy
    rw [← epsSubdifferential_zero] at hy ⊢
    exact epsSubdifferential_add_half_sq hρ hy

end QuadraticRegularizationTransfer

/-! ### DC criticality, local optimality, and step calculus -/
section DCCriticalityAndDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A point `x` is an `(ε₁, ε₂)`-*critical point* of the DC pair `(g, h)` when
`∂_{ε₁} g(x) ∩ ∂_{ε₂} h(x)` is nonempty. -/
def IsCriticalPoint (g h : E → EReal) (ε₁ ε₂ : ℝ) (x : E) : Prop :=
  (epsSubdifferential (innerₗ E) g ε₁ x ∩ epsSubdifferential (innerₗ E) h ε₂ x).Nonempty

/-- Definitional unfolding of `Optimization.IsCriticalPoint`. -/
theorem isCriticalPoint_def (g h : E → EReal) (ε₁ ε₂ : ℝ) (x : E) :
    IsCriticalPoint g h ε₁ ε₂ x ↔
      (epsSubdifferential (innerₗ E) g ε₁ x ∩ epsSubdifferential (innerₗ E) h ε₂ x).Nonempty :=
  Iff.rfl

/-- Simp characterization of `Optimization.IsCriticalPoint`. -/
@[simp, grind =]
theorem isCriticalPoint_iff {g h : E → EReal} {ε₁ ε₂ : ℝ} {x : E} :
    IsCriticalPoint g h ε₁ ε₂ x ↔
      (epsSubdifferential (innerₗ E) g ε₁ x ∩ epsSubdifferential (innerₗ E) h ε₂ x).Nonempty :=
  Iff.rfl

/-- Monotonicity of `IsCriticalPoint` in both tolerances (`ε₁ ≤ ε₁'`, `ε₂ ≤ ε₂'`). -/
theorem IsCriticalPoint.mono {g h : E → EReal} {ε₁ ε₁' ε₂ ε₂' : ℝ} {x : E}
    (h₁ : ε₁ ≤ ε₁') (h₂ : ε₂ ≤ ε₂') (hx : IsCriticalPoint g h ε₁ ε₂ x) :
    IsCriticalPoint g h ε₁' ε₂' x :=
  let ⟨y, hy⟩ := hx
  ⟨y, epsSubdifferential_mono (innerₗ E) h₁ hy.1, epsSubdifferential_mono (innerₗ E) h₂ hy.2⟩

/-- A point `x` is an `ε`-*strong critical point* (d-stationary up to `ε`) of the DC pair `(g, h)`
when `∂h(x) ⊆ ∂_ε g(x)`. -/
def IsStrongCriticalPoint (g h : E → EReal) (ε : ℝ) (x : E) : Prop :=
  subdifferential (innerₗ E) h x ⊆ epsSubdifferential (innerₗ E) g ε x

/-- Definitional unfolding of `Optimization.IsStrongCriticalPoint`. -/
theorem isStrongCriticalPoint_def (g h : E → EReal) (ε : ℝ) (x : E) :
    IsStrongCriticalPoint g h ε x ↔
      subdifferential (innerₗ E) h x ⊆ epsSubdifferential (innerₗ E) g ε x :=
  Iff.rfl

/-- Simp characterization of `Optimization.IsStrongCriticalPoint`. -/
@[simp, grind =]
theorem isStrongCriticalPoint_iff {g h : E → EReal} {ε : ℝ} {x : E} :
    IsStrongCriticalPoint g h ε x ↔
      subdifferential (innerₗ E) h x ⊆ epsSubdifferential (innerₗ E) g ε x :=
  Iff.rfl

/-- Monotonicity of `IsStrongCriticalPoint` in the tolerance (`ε₁ ≤ ε₂`). -/
theorem IsStrongCriticalPoint.mono {g h : E → EReal} {ε₁ ε₂ : ℝ} {x : E}
    (hε : ε₁ ≤ ε₂) (hx : IsStrongCriticalPoint g h ε₁ x) :
    IsStrongCriticalPoint g h ε₂ x :=
  hx.trans (epsSubdifferential_mono (innerₗ E) hε)

/-- When `∂h(x)` is nonempty, every `ε`-strong critical point is an `(ε, 0)`-critical point. -/
theorem IsStrongCriticalPoint.isCriticalPoint {g h : E → EReal} {ε : ℝ} {x : E}
    (hx : IsStrongCriticalPoint g h ε x) (hne : (subdifferential (innerₗ E) h x).Nonempty) :
    IsCriticalPoint g h ε 0 x :=
  let ⟨y, hy⟩ := hne
  ⟨y, hx hy, by rwa [epsSubdifferential_zero]⟩

/-- When `∂h(x)` is nonempty and `0 ≤ ε₂`, every `ε`-strong critical point is an
`(ε, ε₂)`-critical point. -/
theorem IsStrongCriticalPoint.isCriticalPoint_of_nonneg {g h : E → EReal} {ε ε₂ : ℝ} {x : E}
    (hx : IsStrongCriticalPoint g h ε x) (hne : (subdifferential (innerₗ E) h x).Nonempty)
    (hε₂ : 0 ≤ ε₂) : IsCriticalPoint g h ε ε₂ x :=
  (hx.isCriticalPoint hne).mono le_rfl hε₂

/-- Approximate local optimality bound from a shared `ε`-subgradient: if `y ∈ ∂_{ε₁} g(x̂)` and
`y ∈ ∂_{ε₂} h(x)` with `h x̂ ≠ ⊤` and `g x ≠ ⊤`, then
`(g x̂).toReal - (h x̂).toReal ≤ (g x).toReal - (h x).toReal + (ε₁ + ε₂)`. -/
theorem toReal_sub_le_of_mem_epsSubdifferential_inter {g h : E → EReal} {ε₁ ε₂ : ℝ}
    {xHat x y : E} (hyg : y ∈ epsSubdifferential (innerₗ E) g ε₁ xHat)
    (hyh : y ∈ epsSubdifferential (innerₗ E) h ε₂ x) (hxHat_h : h xHat ≠ ⊤) (hx_g : g x ≠ ⊤) :
    (g xHat).toReal - (h xHat).toReal ≤ (g x).toReal - (h x).toReal + (ε₁ + ε₂) := by
  have h1 := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hyg hx_g
  have h2 := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hyh hxHat_h
  rw [innerₗ_apply_apply] at h1 h2
  rw [← neg_sub x xHat, inner_neg_left] at h2
  linarith

/-- Strong criticality optimality bound: if `IsStrongCriticalPoint g h ε x̂`,
`(∂h(x̂) ∩ ∂h(x)).Nonempty`, and `g x ≠ ⊤`, then
`(g x̂).toReal - (h x̂).toReal ≤ (g x).toReal - (h x).toReal + ε`. -/
theorem IsStrongCriticalPoint.toReal_sub_le_of_inter_subdifferential {g h : E → EReal} {ε : ℝ}
    {xHat x : E} (hcrit : IsStrongCriticalPoint g h ε xHat)
    (hne : (subdifferential (innerₗ E) h xHat ∩ subdifferential (innerₗ E) h x).Nonempty)
    (hx_g : g x ≠ ⊤) :
    (g xHat).toReal - (h xHat).toReal ≤ (g x).toReal - (h x).toReal + ε := by
  obtain ⟨y, hyHat, hy⟩ := hne
  have hy' : y ∈ epsSubdifferential (innerₗ E) h 0 x := by rwa [epsSubdifferential_zero]
  simpa only [add_zero] using toReal_sub_le_of_mem_epsSubdifferential_inter (hcrit hyHat) hy'
    (ne_top_of_mem_subdifferential (innerₗ E) hyHat) hx_g

/-- The directional DC step gap `(Φ x).toReal - (Φ xNext).toReal - ⟪y, x - xNext⟫`. -/
def dcStepGap (Φ : E → EReal) (x xNext y : E) : ℝ :=
  (Φ x).toReal - (Φ xNext).toReal - ⟪y, x - xNext⟫

/-- Definitional formula for `Optimization.dcStepGap`. -/
theorem dcStepGap_def (Φ : E → EReal) (x xNext y : E) :
    dcStepGap Φ x xNext y = (Φ x).toReal - (Φ xNext).toReal - ⟪y, x - xNext⟫ :=
  rfl

/-- Simp formula for `Optimization.dcStepGap`. -/
@[simp, grind =]
theorem dcStepGap_apply (Φ : E → EReal) (x xNext y : E) :
    dcStepGap Φ x xNext y = (Φ x).toReal - (Φ xNext).toReal - ⟪y, x - xNext⟫ :=
  rfl

/-- The difference of DC step gaps cancels the inner-product pairing and yields the exact
one-step objective drop `((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal)`. -/
theorem dcStepGap_sub_dcStepGap (g h : E → EReal) (x xNext y : E) :
    dcStepGap g x xNext y - dcStepGap h x xNext y =
      ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) := by
  simp only [dcStepGap_def]; ring

/-- One-step lower bound on `dcStepGap g x xNext y` under strong convexity of `g`. -/
theorem le_dcStepGap_of_mem_epsSubdifferential_stronglyConvex {g : E → EReal} {ρ ε t : ℝ}
    {x xNext y : E} (hg : IsStronglyConvexEReal g ρ) (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hy : y ∈ epsSubdifferential (innerₗ E) g ε xNext) (hx : g x ≠ ⊤) :
    ρ * (1 - t) / 2 * ‖x - xNext‖ ^ 2 - ε / t ≤ dcStepGap g x xNext y := by
  have h := toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex hg ht₀ ht₁ hy hx
  rw [dcStepGap_def]; linarith

/-- Unconditional (`t = 1`) one-step lower bound on `dcStepGap g x xNext y`. -/
theorem neg_le_dcStepGap_of_mem_epsSubdifferential {g : E → EReal} {ε : ℝ} {x xNext y : E}
    (hy : y ∈ epsSubdifferential (innerₗ E) g ε xNext) (hx : g x ≠ ⊤) :
    -ε ≤ dcStepGap g x xNext y := by
  have h := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy hx
  rw [innerₗ_apply_apply, real_inner_comm] at h
  rw [dcStepGap_def]; linarith

/-- One-step upper bound on `dcStepGap h x xNext y` under strong convexity of `h`. -/
theorem dcStepGap_le_of_mem_epsSubdifferential_stronglyConvex {h : E → EReal} {ρ ε t : ℝ}
    {x xNext y : E} (hh : IsStronglyConvexEReal h ρ) (ht₀ : 0 < t) (ht₁ : t ≤ 1)
    (hy : y ∈ epsSubdifferential (innerₗ E) h ε x) (hxNext : h xNext ≠ ⊤) :
    dcStepGap h x xNext y ≤ ε / t - ρ * (1 - t) / 2 * ‖x - xNext‖ ^ 2 := by
  have h := toReal_add_le_toReal_of_mem_epsSubdifferential_stronglyConvex hh ht₀ ht₁ hy hxNext
  rw [← neg_sub x xNext, inner_neg_right, norm_neg] at h
  rw [dcStepGap_def]; linarith

/-- Unconditional (`t = 1`) one-step upper bound on `dcStepGap h x xNext y`. -/
theorem dcStepGap_le_of_mem_epsSubdifferential {h : E → EReal} {ε : ℝ} {x xNext y : E}
    (hy : y ∈ epsSubdifferential (innerₗ E) h ε x) (hxNext : h xNext ≠ ⊤) :
    dcStepGap h x xNext y ≤ ε := by
  have h := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy hxNext
  rw [innerₗ_apply_apply, real_inner_comm, ← neg_sub x xNext, inner_neg_right] at h
  rw [dcStepGap_def]; linarith

/-- Dual converse bound on `dcStepGap g`: if `g⋆⋆ x = g x`, `x ∈ ∂_{ε + ε_x} g⋆(y)`, and
`g xNext ≠ ⊤`, then `dcStepGap g x xNext y ≤ ε_x + ε`. -/
theorem dcStepGap_le_of_mem_epsSubdifferential_fenchelConjugate {g : E → EReal}
    {ε ε_x : ℝ} {x xNext y : E}
    (hbiconj : fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) g) x = g x)
    (hx_dual : x ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) (ε + ε_x) y)
    (hxNext : g xNext ≠ ⊤) :
    dcStepGap g x xNext y ≤ ε_x + ε := by
  have hx_dual' : x ∈ epsSubdifferential (innerₗ E).flip
      (fenchelConjugate (innerₗ E) g) (ε + ε_x) y := by
    simpa only [flip_innerₗ] using hx_dual
  have hy_primal : y ∈ epsSubdifferential (innerₗ E) g (ε + ε_x) x :=
    (mem_epsSubdifferential_fenchelConjugate_iff (innerₗ E)
      (by simpa only [flip_innerₗ] using hbiconj)).1 hx_dual'
  have h := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy_primal hxNext
  rw [innerₗ_apply_apply, real_inner_comm, ← neg_sub x xNext, inner_neg_right] at h
  rw [dcStepGap_def]; linarith

/-- Hilbert-space converse bound on `dcStepGap g` for `InGamma0 g`: if `InGamma0 g`,
`x ∈ ∂_{ε + ε_x} g⋆(y)`, and `g xNext ≠ ⊤`, then `dcStepGap g x xNext y ≤ ε_x + ε`. -/
theorem dcStepGap_le_of_mem_epsSubdifferential_fenchelConjugate_of_inGamma0 [CompleteSpace E]
    {g : E → EReal} (hg : InGamma0 g) {ε ε_x : ℝ} {x xNext y : E}
    (hx_dual : x ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) (ε + ε_x) y)
    (hxNext : g xNext ≠ ⊤) :
    dcStepGap g x xNext y ≤ ε_x + ε :=
  dcStepGap_le_of_mem_epsSubdifferential_fenchelConjugate
    (congr_fun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg.convex_epigraph
      hg.lowerSemicontinuous hg.isProper.ne_bot) x)
    hx_dual hxNext

/-- Converse lower bound on `dcStepGap h`: if `y ∈ ∂_{ε + ε_y} h(xNext)` and `h x ≠ ⊤`, then
`-(ε_y + ε) ≤ dcStepGap h x xNext y`. -/
theorem neg_le_dcStepGap_of_mem_epsSubdifferential_next {h : E → EReal} {ε ε_y : ℝ}
    {x xNext y : E} (hy_next : y ∈ epsSubdifferential (innerₗ E) h (ε + ε_y) xNext)
    (hx : h x ≠ ⊤) : -(ε_y + ε) ≤ dcStepGap h x xNext y := by
  have hsub := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy_next hx
  rw [innerₗ_apply_apply, real_inner_comm] at hsub
  rw [dcStepGap_def]; linarith

/-- **One-step inexact DCA objective descent** under strong convexity of `g` and `h`:
`(ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖x - xNext‖ ^ 2 - (εg / tg + εh / th) ≤
  ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal)`. -/
theorem dcStep_descent_stronglyConvex {g h : E → EReal} {ρg ρh εg εh tg th : ℝ}
    {x xNext y : E} (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (htg₀ : 0 < tg) (htg₁ : tg ≤ 1) (hth₀ : 0 < th) (hth₁ : th ≤ 1)
    (hy_h : y ∈ epsSubdifferential (innerₗ E) h εh x)
    (hy_g : y ∈ epsSubdifferential (innerₗ E) g εg xNext)
    (hx_g : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤) :
    (ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖x - xNext‖ ^ 2 - (εg / tg + εh / th) ≤
      ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) := by
  have h1 := le_dcStepGap_of_mem_epsSubdifferential_stronglyConvex hg htg₀ htg₁ hy_g hx_g
  have h2 := dcStepGap_le_of_mem_epsSubdifferential_stronglyConvex hh hth₀ hth₁ hy_h hxNext_h
  rw [← dcStepGap_sub_dcStepGap g h x xNext y]
  linarith

/-- **One-step exact DCA objective descent** (`εg = εh = 0`):
`(ρg + ρh) / 2 * ‖x - xNext‖ ^ 2 ≤
  ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal)`. -/
theorem dcStep_descent_stronglyConvex_exact {g h : E → EReal} {ρg ρh : ℝ} {x xNext y : E}
    (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (hy_h : y ∈ subdifferential (innerₗ E) h x)
    (hy_g : y ∈ subdifferential (innerₗ E) g xNext)
    (hx_g : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤) :
    (ρg + ρh) / 2 * ‖x - xNext‖ ^ 2 ≤
      ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) := by
  have h1 := toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex hg hy_g hx_g
  have h2 := toReal_add_le_toReal_of_mem_subdifferential_stronglyConvex hh hy_h hxNext_h
  rw [← neg_sub x xNext, inner_neg_right, norm_neg] at h2
  linarith

/-- Propagating `ε`-subgradient membership backward from `xNext` to `x` via an upper bound
`dcStepGap g x xNext y ≤ δ`. -/
theorem mem_epsSubdifferential_of_dcStepGap_le {g : E → EReal} {ε_x δ : ℝ} {x xNext y : E}
    (hy : y ∈ epsSubdifferential (innerₗ E) g ε_x xNext) (hgap : dcStepGap g x xNext y ≤ δ)
    (hx_top : g x ≠ ⊤) : y ∈ epsSubdifferential (innerₗ E) g (δ + ε_x) x := by
  have hbot : ∀ z : E, g z ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential (innerₗ E) hy
  refine (mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ E) hbot hx_top).2
    fun z hz_top ↦ ?_
  have hz := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy hz_top
  rw [dcStepGap_def] at hgap
  rw [innerₗ_apply_apply] at hz ⊢
  have h1 : z - x = (z - xNext) - (x - xNext) := by abel
  rw [h1, inner_sub_left, real_inner_comm y (x - xNext)]
  linarith

/-- Propagating `ε`-subgradient membership forward from `x` to `xNext` via a lower bound
`-δ ≤ dcStepGap h x xNext y`. -/
theorem mem_epsSubdifferential_of_neg_le_dcStepGap {h : E → EReal} {ε_y δ : ℝ} {x xNext y : E}
    (hy : y ∈ epsSubdifferential (innerₗ E) h ε_y x) (hgap : -δ ≤ dcStepGap h x xNext y)
    (hxNext_top : h xNext ≠ ⊤) : y ∈ epsSubdifferential (innerₗ E) h (δ + ε_y) xNext := by
  have hbot : ∀ z : E, h z ≠ ⊥ := apply_ne_bot_of_mem_epsSubdifferential (innerₗ E) hy
  refine (mem_epsSubdifferential_iff_forall_toReal_add_sub_le (innerₗ E) hbot hxNext_top).2
    fun z hz_top ↦ ?_
  have hz := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hy hz_top
  rw [dcStepGap_def] at hgap
  rw [innerₗ_apply_apply] at hz ⊢
  have h1 : z - xNext = (z - x) + (x - xNext) := by abel
  rw [h1, inner_add_left, real_inner_comm y (x - xNext)]
  linarith

/-- **One-step descent criticality at `(x, xNext)`**: if `y ∈ ∂_{εh} h(x)`, `y ∈ ∂_{εg} g(xNext)`,
`g x ≠ ⊤`, `h xNext ≠ ⊤`, and the objective drop is at most `ε`, then `x` is
`(ε + εg + εh, εh)`-critical and `xNext` is `(εg, ε + εg + εh)`-critical, witnessed by `y`. -/
theorem isCriticalPoint_of_dcStep_descent_le {g h : E → EReal} {ε εg εh : ℝ} {x xNext y : E}
    (hy_h : y ∈ epsSubdifferential (innerₗ E) h εh x)
    (hy_g : y ∈ epsSubdifferential (innerₗ E) g εg xNext)
    (hx_g : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤)
    (hdesc : ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ ε) :
    IsCriticalPoint g h (ε + εg + εh) εh x ∧
      IsCriticalPoint g h εg (ε + εg + εh) xNext ∧
      y ∈ epsSubdifferential (innerₗ E) g (ε + εg + εh) x ∧
      y ∈ epsSubdifferential (innerₗ E) h (ε + εg + εh) xNext := by
  have hg_gap : dcStepGap g x xNext y ≤ ε + εh := by
    have hh_ub := dcStepGap_le_of_mem_epsSubdifferential hy_h hxNext_h
    rw [← dcStepGap_sub_dcStepGap g h x xNext y] at hdesc
    linarith
  have hh_gap : -(ε + εg) ≤ dcStepGap h x xNext y := by
    have hg_lb := neg_le_dcStepGap_of_mem_epsSubdifferential hy_g hx_g
    rw [← dcStepGap_sub_dcStepGap g h x xNext y] at hdesc
    linarith
  have hy_gx : y ∈ epsSubdifferential (innerₗ E) g (ε + εg + εh) x := by
    simpa only [add_assoc, add_comm εh εg] using
      mem_epsSubdifferential_of_dcStepGap_le hy_g hg_gap hx_g
  have hy_hxNext : y ∈ epsSubdifferential (innerₗ E) h (ε + εg + εh) xNext := by
    simpa only [add_assoc] using
      mem_epsSubdifferential_of_neg_le_dcStepGap hy_h hh_gap hxNext_h
  exact ⟨⟨y, hy_gx, hy_h⟩, ⟨y, hy_g, hy_hxNext⟩, hy_gx, hy_hxNext⟩

/-- Step-length bound from bounded objective drop under strong convexity. -/
theorem norm_sub_sq_le_of_dcStep_descent_le {g h : E → EReal} {ρg ρh εg εh tg th ε : ℝ}
    {x xNext y : E} (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (htg₀ : 0 < tg) (htg₁ : tg ≤ 1) (hth₀ : 0 < th) (hth₁ : th ≤ 1)
    (hy_h : y ∈ epsSubdifferential (innerₗ E) h εh x)
    (hy_g : y ∈ epsSubdifferential (innerₗ E) g εg xNext)
    (hx_g : g x ≠ ⊤) (hxNext_h : h xNext ≠ ⊤)
    (hdesc : ((g x).toReal - (h x).toReal) - ((g xNext).toReal - (h xNext).toReal) ≤ ε) :
    (ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖x - xNext‖ ^ 2 ≤ ε + (εg / tg + εh / th) := by
  have hd := dcStep_descent_stronglyConvex hg hh htg₀ htg₁ hth₀ hth₁ hy_h hy_g hx_g hxNext_h
  linarith

/-- **Telescoping sum bound** for inexact DCA iterates `{xSeq k}` under strong convexity:
`∑ k ∈ Finset.range K, (ρBar / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2) ≤
  ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) - ((g (xSeq K)).toReal - (h (xSeq K)).toReal) +
  ∑ k ∈ Finset.range K, (εg k / tg + εh k / th)`. -/
theorem dcStep_sum_norm_sub_sq_le {g h : E → EReal} {ρg ρh tg th : ℝ}
    (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (htg₀ : 0 < tg) (htg₁ : tg ≤ 1) (hth₀ : 0 < th) (hth₁ : th ≤ 1)
    (xSeq ySeq : ℕ → E) (εg εh : ℕ → ℝ) (K : ℕ)
    (hy_h : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) h (εh k) (xSeq k))
    (hy_g : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) g (εg k) (xSeq (k + 1)))
    (hx_g : ∀ k < K, g (xSeq k) ≠ ⊤) (hxNext_h : ∀ k < K, h (xSeq (k + 1)) ≠ ⊤) :
    ∑ k ∈ Finset.range K, ((ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) - ((g (xSeq K)).toReal - (h (xSeq K)).toReal) +
        ∑ k ∈ Finset.range K, (εg k / tg + εh k / th) := by
  let F : ℕ → ℝ := fun k ↦ (g (xSeq k)).toReal - (h (xSeq k)).toReal
  have hterm : ∀ k ∈ Finset.range K,
      (ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤
        (F k - F (k + 1)) + (εg k / tg + εh k / th) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have h1 := dcStep_descent_stronglyConvex hg hh htg₀ htg₁ hth₀ hth₁
      (hy_h k hk) (hy_g k hk) (hx_g k hk) (hxNext_h k hk)
    dsimp only [F]; linarith
  calc ∑ k ∈ Finset.range K,
        ((ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2)
      ≤ ∑ k ∈ Finset.range K, ((F k - F (k + 1)) + (εg k / tg + εh k / th)) :=
        Finset.sum_le_sum hterm
    _ = (F 0 - F K) + ∑ k ∈ Finset.range K, (εg k / tg + εh k / th) := by
        rw [Finset.sum_add_distrib, Finset.sum_range_sub' F K]

/-- **`Finset.min'` step-norm bound** for `0 < K` inexact DCA iterates. -/
theorem dcStep_min'_norm_sub_sq_le {g h : E → EReal} {ρg ρh tg th : ℝ}
    (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (htg₀ : 0 < tg) (htg₁ : tg ≤ 1) (hth₀ : 0 < th) (hth₁ : th ≤ 1)
    (xSeq ySeq : ℕ → E) (εg εh : ℕ → ℝ) {K : ℕ} (hK : 0 < K)
    (hy_h : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) h (εh k) (xSeq k))
    (hy_g : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) g (εg k) (xSeq (k + 1)))
    (hx_g : ∀ k < K, g (xSeq k) ≠ ⊤) (hxNext_h : ∀ k < K, h (xSeq (k + 1)) ≠ ⊤) :
    (K : ℝ) * (((Finset.range K).image
        (fun k ↦ (ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2)).min'
        ((Finset.nonempty_range_iff.2 hK.ne').image _)) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) - ((g (xSeq K)).toReal - (h (xSeq K)).toReal) +
        ∑ k ∈ Finset.range K, (εg k / tg + εh k / th) := by
  let f : ℕ → ℝ := fun k ↦ (ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2
  have hne : ((Finset.range K).image f).Nonempty :=
    (Finset.nonempty_range_iff.2 hK.ne').image f
  have hle_sum : (K : ℝ) * ((Finset.range K).image f).min' hne ≤
      ∑ k ∈ Finset.range K, f k := by
    rw [show (K : ℝ) * ((Finset.range K).image f).min' hne =
        ∑ _k ∈ Finset.range K, ((Finset.range K).image f).min' hne by
      simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]]
    exact Finset.sum_le_sum fun k hk ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem f hk)
  exact hle_sum.trans (dcStep_sum_norm_sub_sq_le hg hh htg₀ htg₁ hth₀ hth₁ xSeq ySeq εg εh K
    hy_h hy_g hx_g hxNext_h)

/-- **Existence of a small-step iterate `k < K`** from telescoping DCA descent when
`0 < ρg * (1 - tg) + ρh * (1 - th)`. -/
theorem exists_lt_dcStep_norm_sub_sq_le {g h : E → EReal} {ρg ρh tg th : ℝ}
    (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (htg₀ : 0 < tg) (htg₁ : tg ≤ 1) (hth₀ : 0 < th) (hth₁ : th ≤ 1)
    (hρ_pos : 0 < ρg * (1 - tg) + ρh * (1 - th))
    (xSeq ySeq : ℕ → E) (εg εh : ℕ → ℝ) {K : ℕ} (hK : 0 < K)
    (hy_h : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) h (εh k) (xSeq k))
    (hy_g : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) g (εg k) (xSeq (k + 1)))
    (hx_g : ∀ k < K, g (xSeq k) ≠ ⊤) (hxNext_h : ∀ k < K, h (xSeq (k + 1)) ≠ ⊤) :
    ∃ k < K, ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤
      2 * (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) -
        ((g (xSeq K)).toReal - (h (xSeq K)).toReal) +
        ∑ j ∈ Finset.range K, (εg j / tg + εh j / th)) /
        ((ρg * (1 - tg) + ρh * (1 - th)) * (K : ℝ)) := by
  let f : ℕ → ℝ := fun k ↦ (ρg * (1 - tg) + ρh * (1 - th)) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2
  have hne : ((Finset.range K).image f).Nonempty :=
    (Finset.nonempty_range_iff.2 hK.ne').image f
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.1 (Finset.min'_mem ((Finset.range K).image f) hne)
  have hmin := dcStep_min'_norm_sub_sq_le hg hh htg₀ htg₁ hth₀ hth₁ xSeq ySeq εg εh hK
    hy_h hy_g hx_g hxNext_h
  rw [← hk_eq] at hmin
  refine ⟨k, Finset.mem_range.1 hk_mem, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  dsimp only [f] at hmin; linarith

/-- **Telescoping criticality existence** over finite sequences `{xSeq k}` (`0 < K`): there exists
`k < K` at which `xSeq k` and `xSeq (k + 1)` satisfy the averaged criticality tolerance
`δ_avg := (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) -
  ((g (xSeq K)).toReal - (h (xSeq K)).toReal) + ∑ j ∈ range K, (εg j + εh j)) / K`. -/
theorem exists_lt_isCriticalPoint_of_dcStep {g h : E → EReal}
    (xSeq ySeq : ℕ → E) (εg εh : ℕ → ℝ) {K : ℕ} (hK : 0 < K)
    (hy_h : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) h (εh k) (xSeq k))
    (hy_g : ∀ k < K, ySeq k ∈ epsSubdifferential (innerₗ E) g (εg k) (xSeq (k + 1)))
    (hx_g : ∀ k < K, g (xSeq k) ≠ ⊤) (hxNext_h : ∀ k < K, h (xSeq (k + 1)) ≠ ⊤) :
    ∃ k < K,
      let δ_avg : ℝ :=
        (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) -
          ((g (xSeq K)).toReal - (h (xSeq K)).toReal) +
          ∑ j ∈ Finset.range K, (εg j + εh j)) / (K : ℝ)
      IsCriticalPoint g h δ_avg (εh k) (xSeq k) ∧
        IsCriticalPoint g h (εg k) δ_avg (xSeq (k + 1)) := by
  let F : ℕ → ℝ := fun k ↦ (g (xSeq k)).toReal - (h (xSeq k)).toReal
  let gap : ℕ → ℝ := fun k ↦ (F k - F (k + 1)) + (εg k + εh k)
  have hne : ((Finset.range K).image gap).Nonempty :=
    (Finset.nonempty_range_iff.2 hK.ne').image gap
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.1 (Finset.min'_mem ((Finset.range K).image gap) hne)
  have hk_lt : k < K := Finset.mem_range.1 hk_mem
  have hsum_le : (K : ℝ) * gap k ≤ (F 0 - F K) + ∑ j ∈ Finset.range K, (εg j + εh j) := by
    rw [show (K : ℝ) * gap k = ∑ _j ∈ Finset.range K, gap k by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul],
      hk_eq, ← Finset.sum_range_sub' F K, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun j hj ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem gap hj)
  set δ_avg : ℝ :=
    (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) -
      ((g (xSeq K)).toReal - (h (xSeq K)).toReal) +
      ∑ j ∈ Finset.range K, (εg j + εh j)) / (K : ℝ)
  have hgap_le : gap k ≤ δ_avg := by
    rw [le_div_iff₀ (Nat.cast_pos.2 hK), mul_comm]; exact hsum_le
  set ε : ℝ := δ_avg - (εg k + εh k)
  have hcrit := isCriticalPoint_of_dcStep_descent_le (hy_h k hk_lt) (hy_g k hk_lt)
    (hx_g k hk_lt) (hxNext_h k hk_lt)
    (show F k - F (k + 1) ≤ ε by dsimp [ε, gap] at hgap_le ⊢; linarith)
  rw [show ε + εg k + εh k = δ_avg by dsimp only [ε]; ring] at hcrit
  exact ⟨k, hk_lt, hcrit.1, hcrit.2.1⟩

/-- **Exact telescoping sum bound** (`εg = εh = 0`) for DCA iterates under strong convexity:
`∑ k ∈ Finset.range K, ((ρg + ρh) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2) ≤
  ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) - ((g (xSeq K)).toReal - (h (xSeq K)).toReal)`. -/
theorem dcStep_sum_norm_sub_sq_le_exact {g h : E → EReal} {ρg ρh : ℝ}
    (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh)
    (xSeq ySeq : ℕ → E) (K : ℕ)
    (hy_h : ∀ k < K, ySeq k ∈ subdifferential (innerₗ E) h (xSeq k))
    (hy_g : ∀ k < K, ySeq k ∈ subdifferential (innerₗ E) g (xSeq (k + 1)))
    (hx_g : ∀ k < K, g (xSeq k) ≠ ⊤) (hxNext_h : ∀ k < K, h (xSeq (k + 1)) ≠ ⊤) :
    ∑ k ∈ Finset.range K, ((ρg + ρh) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2) ≤
      ((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) -
        ((g (xSeq K)).toReal - (h (xSeq K)).toReal) := by
  let F : ℕ → ℝ := fun k ↦ (g (xSeq k)).toReal - (h (xSeq k)).toReal
  have hterm : ∀ k ∈ Finset.range K,
      (ρg + ρh) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤ F k - F (k + 1) := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    exact dcStep_descent_stronglyConvex_exact hg hh (hy_h k hk) (hy_g k hk)
      (hx_g k hk) (hxNext_h k hk)
  exact (Finset.sum_le_sum hterm).trans_eq (Finset.sum_range_sub' F K)

/-- **Exact telescoping small-step iterate existence** (`0 < K`, `0 < ρg + ρh`): there exists
`k < K` with `‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤ 2 * (F(xSeq 0) - F(xSeq K)) / ((ρg + ρh) * K)`. -/
theorem exists_lt_dcStep_norm_sub_sq_le_exact {g h : E → EReal} {ρg ρh : ℝ}
    (hg : IsStronglyConvexEReal g ρg) (hh : IsStronglyConvexEReal h ρh) (hρ_pos : 0 < ρg + ρh)
    (xSeq ySeq : ℕ → E) {K : ℕ} (hK : 0 < K)
    (hy_h : ∀ k < K, ySeq k ∈ subdifferential (innerₗ E) h (xSeq k))
    (hy_g : ∀ k < K, ySeq k ∈ subdifferential (innerₗ E) g (xSeq (k + 1)))
    (hx_g : ∀ k < K, g (xSeq k) ≠ ⊤) (hxNext_h : ∀ k < K, h (xSeq (k + 1)) ≠ ⊤) :
    ∃ k < K, ‖xSeq k - xSeq (k + 1)‖ ^ 2 ≤
      2 * (((g (xSeq 0)).toReal - (h (xSeq 0)).toReal) -
        ((g (xSeq K)).toReal - (h (xSeq K)).toReal)) / ((ρg + ρh) * (K : ℝ)) := by
  let f : ℕ → ℝ := fun k ↦ (ρg + ρh) / 2 * ‖xSeq k - xSeq (k + 1)‖ ^ 2
  have hne : ((Finset.range K).image f).Nonempty :=
    (Finset.nonempty_range_iff.2 hK.ne').image f
  obtain ⟨k, hk_mem, hk_eq⟩ := Finset.mem_image.1 (Finset.min'_mem ((Finset.range K).image f) hne)
  have hsum := dcStep_sum_norm_sub_sq_le_exact hg hh xSeq ySeq K hy_h hy_g hx_g hxNext_h
  have hmin : (K : ℝ) * f k ≤ ∑ j ∈ Finset.range K, f j := by
    rw [show (K : ℝ) * f k = ∑ _j ∈ Finset.range K, f k by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul], hk_eq]
    exact Finset.sum_le_sum fun j hj ↦ Finset.min'_le _ _ (Finset.mem_image_of_mem f hj)
  refine ⟨k, Finset.mem_range.1 hk_mem, ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have htot := hmin.trans hsum
  dsimp only [f] at htot; linarith

end DCCriticalityAndDescent

/-! ### Strong criticality and CDCA conjugate characterizations -/
section CDCAStrongCriticality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Forward direction for strong criticality**: if `x̂` is an `ε`-strong critical point of
`(g, h)` and `ŷ ∈ ∂h(x̂)`, then `x̂ ∈ ∂_ε g⋆(ŷ)`. -/
theorem mem_epsSubdifferential_fenchelConjugate_of_isStrongCriticalPoint {g h : E → EReal}
    {ε : ℝ} {xHat yHat : E} (hcrit : IsStrongCriticalPoint g h ε xHat)
    (hyHat : yHat ∈ subdifferential (innerₗ E) h xHat) :
    xHat ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) ε yHat := by
  simpa only [flip_innerₗ] using
    mem_epsSubdifferential_fenchelConjugate_of_mem (innerₗ E) (hcrit hyHat)

/-- **CDCA converse characterization of strong criticality** on a real Hilbert space: if
`InGamma0 g`, `x̂ ∈ ∂_ε g⋆(ŷ)`, and `ŷ` minimizes `y ↦ (⟪y, x̂⟫ : EReal) - g⋆ y` over `∂h(x̂)`,
then `IsStrongCriticalPoint g h ε x̂` holds. -/
theorem isStrongCriticalPoint_of_mem_epsSubdifferential_fenchelConjugate [CompleteSpace E]
    {g h : E → EReal} (hg : InGamma0 g) {ε : ℝ} {xHat yHat : E}
    (hxHat_dual : xHat ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) ε yHat)
    (hmin : ∀ y ∈ subdifferential (innerₗ E) h xHat,
      ((⟪yHat, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g yHat) ≤
        ((⟪y, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g y)) :
    IsStrongCriticalPoint g h ε xHat := by
  have hbiconj : fenchelConjugate (innerₗ E) (fenchelConjugate (innerₗ E) g) xHat = g xHat :=
    congr_fun (fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hg.convex_epigraph
      hg.lowerSemicontinuous hg.isProper.ne_bot) xHat
  have hxHat_dual' : xHat ∈ epsSubdifferential (innerₗ E).flip
      (fenchelConjugate (innerₗ E) g) ε yHat := by
    simpa only [flip_innerₗ] using hxHat_dual
  have hyHat_g : yHat ∈ epsSubdifferential (innerₗ E) g ε xHat :=
    (mem_epsSubdifferential_fenchelConjugate_iff (innerₗ E)
      (by simpa only [flip_innerₗ] using hbiconj)).1 hxHat_dual'
  obtain ⟨hg_bot, hg_top, hgyHat_top, hfy_yHat⟩ :=
    (mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le (innerₗ E)).1 hyHat_g
  have hgyHat_bot : fenchelConjugate (innerₗ E) g yHat ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ E) hg_top yHat
  intro y hy
  have hmin_y := hmin y hy
  have hgy_bot : fenchelConjugate (innerₗ E) g y ≠ ⊥ :=
    fenchelConjugate_ne_bot (innerₗ E) hg_top y
  have hgy_top : fenchelConjugate (innerₗ E) g y ≠ ⊤ := by
    intro htop
    rw [htop] at hmin_y
    simp only [sub_eq_add_neg, EReal.neg_top, EReal.add_bot, le_bot_iff] at hmin_y
    rw [← EReal.coe_toReal hgyHat_top hgyHat_bot, ← EReal.coe_neg, ← EReal.coe_add] at hmin_y
    exact EReal.coe_ne_bot _ hmin_y
  rw [← EReal.coe_toReal hgyHat_top hgyHat_bot, ← EReal.coe_toReal hgy_top hgy_bot,
    ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_y
  refine (mem_epsSubdifferential_iff_toReal_add_toReal_fenchelConjugate_le (innerₗ E)).2
    ⟨hg_bot, hg_top, hgy_top, ?_⟩
  rw [innerₗ_apply_apply, real_inner_comm] at hfy_yHat ⊢
  linarith

/-- **CDCA equivalence when the concave dual subproblem attains its minimum at `ŷ ∈ ∂h(x̂)`**:
`IsStrongCriticalPoint g h ε xHat ↔ xHat ∈ ∂_ε g⋆(ŷ)`. -/
theorem isStrongCriticalPoint_iff_mem_epsSubdifferential_fenchelConjugate_of_isMinOn
    [CompleteSpace E] {g h : E → EReal} (hg : InGamma0 g) {ε : ℝ} {xHat yHat : E}
    (hyHat : yHat ∈ subdifferential (innerₗ E) h xHat)
    (hmin : IsMinOn (fun y ↦ ((⟪y, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g y))
      (subdifferential (innerₗ E) h xHat) yHat) :
    IsStrongCriticalPoint g h ε xHat ↔
      xHat ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) ε yHat :=
  ⟨fun hcrit ↦ mem_epsSubdifferential_fenchelConjugate_of_isStrongCriticalPoint hcrit hyHat,
    fun hxHat_dual ↦
      isStrongCriticalPoint_of_mem_epsSubdifferential_fenchelConjugate hg hxHat_dual hmin⟩

/-- **Conditional forward CDCA characterization** when `argmin` of `y ↦ ⟪y, x̂⟫ - g⋆ y` over
`∂h(x̂)` is nonempty/attained. -/
theorem exists_mem_subdifferential_fenchelConjugate_of_isStrongCriticalPoint
    {g h : E → EReal} {ε : ℝ} {xHat : E} (hcrit : IsStrongCriticalPoint g h ε xHat)
    (harg : ∃ yHat ∈ subdifferential (innerₗ E) h xHat,
      IsMinOn (fun y ↦ ((⟪y, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g y))
        (subdifferential (innerₗ E) h xHat) yHat) :
    ∃ yHat ∈ subdifferential (innerₗ E) h xHat,
      xHat ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) ε yHat ∧
      IsMinOn (fun y ↦ ((⟪y, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g y))
        (subdifferential (innerₗ E) h xHat) yHat := by
  obtain ⟨yHat, hyHat, hmin⟩ := harg
  exact ⟨yHat, hyHat, mem_epsSubdifferential_fenchelConjugate_of_isStrongCriticalPoint hcrit hyHat,
    hmin⟩

/-- **Two-way CDCA strong criticality equivalence** under attained `argmin` over `∂h(x̂)`. -/
theorem isStrongCriticalPoint_iff_exists_mem_epsSubdifferential_fenchelConjugate [CompleteSpace E]
    {g h : E → EReal} (hg : InGamma0 g) {ε : ℝ} {xHat : E}
    (harg : ∃ yHat ∈ subdifferential (innerₗ E) h xHat,
      IsMinOn (fun y ↦ ((⟪y, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g y))
        (subdifferential (innerₗ E) h xHat) yHat) :
    IsStrongCriticalPoint g h ε xHat ↔
      ∃ yHat ∈ subdifferential (innerₗ E) h xHat,
        xHat ∈ epsSubdifferential (innerₗ E) (fenchelConjugate (innerₗ E) g) ε yHat ∧
        IsMinOn (fun y ↦ ((⟪y, xHat⟫ : EReal) - fenchelConjugate (innerₗ E) g y))
          (subdifferential (innerₗ E) h xHat) yHat :=
  ⟨fun hcrit ↦
    exists_mem_subdifferential_fenchelConjugate_of_isStrongCriticalPoint hcrit harg,
    fun ⟨_, _, hxHat_dual, hmin⟩ ↦
      isStrongCriticalPoint_of_mem_epsSubdifferential_fenchelConjugate hg hxHat_dual hmin⟩

end CDCAStrongCriticality

/-! ### Concrete `[Nontrivial]` and `EuclideanSpace ℝ (Fin 2)` witnesses -/
section Witnesses

/-- On any nontrivial real inner product space `E`, the quadratic energy
`x ↦ (ρ₀ / 2 * ‖x‖ ^ 2 : EReal)` (`0 ≤ ρ₀`) has exact strong convexity modulus `ρ₀`. -/
theorem strongConvexityModulus_mul_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) :
    strongConvexityModulus (fun x : E ↦ ((ρ₀ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) = ρ₀ := by
  let Φ : E → EReal := fun x ↦ ((ρ₀ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)
  have hmem : IsStronglyConvexEReal Φ ρ₀ := by
    refine ⟨hρ₀, ?_⟩
    have hzero : {p : E × ℝ | Φ p.1 - ((ρ₀ / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ p.2} =
        LinearMap.snd ℝ E ℝ ⁻¹' Ici 0 := by
      ext p
      simp only [Φ, mem_ofPred_eq, mem_preimage, LinearMap.snd_apply, mem_Ici]
      rw [← EReal.coe_sub, sub_self, EReal.coe_le_coe_iff]
    rw [hzero]
    exact (convex_Ici (0 : ℝ)).linear_preimage (LinearMap.snd ℝ E ℝ)
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hbot : ∀ z : E, Φ z ≠ ⊥ := fun z ↦ EReal.coe_ne_bot _
  have hbdd := bddAbove_isStronglyConvexEReal_of_exists_ne hv.symm
    (EReal.coe_ne_top _) (EReal.coe_ne_top _) hbot
  refine le_antisymm (csSup_le ⟨ρ₀, hmem⟩ ?_) (le_csSup hbdd hmem)
  intro ρ hρ
  have hmid := hρ.toReal_le_sub_mul_norm_sq hbot (x := 0) (y := v) (EReal.coe_ne_top _)
    (EReal.coe_ne_top _) (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  simp only [Φ, EReal.toReal_coe, smul_zero, zero_add, zero_sub, norm_zero, norm_neg, norm_smul,
    Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hmid
  have hzero_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
  rw [hzero_sq, mul_zero] at hmid
  have hv_sq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
  have hcoef : ρ * (‖v‖ ^ 2 / 8) ≤ ρ₀ * (‖v‖ ^ 2 / 8) := by
    have hmul : (1 / 2 * ‖v‖) ^ 2 = ‖v‖ ^ 2 / 4 := by ring
    rw [hmul] at hmid; linarith
  exact le_of_mul_le_mul_right hcoef (by positivity)

/-- On any nontrivial real inner product space `E`, `x ↦ (‖x‖ ^ 2 / 2 : EReal)` has
`strongConvexityModulus = 1`. -/
theorem strongConvexityModulus_half_norm_sq_eq_one {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] :
    strongConvexityModulus (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) = 1 := by
  rw [show (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) =
      fun x : E ↦ (((1 : ℝ) / 2 * ‖x‖ ^ 2 : ℝ) : EReal) from by ext x; congr 1; ring]
  exact strongConvexityModulus_mul_half_norm_sq zero_le_one

/-- Negative witness: on any nontrivial real inner product space `E`, `x ↦ (‖x‖ ^ 2 / 2 : EReal)`
is NOT `ρ`-strongly convex for any `ρ > 1`. -/
theorem not_isStronglyConvexEReal_half_norm_sq_of_gt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [Nontrivial E] {ρ : ℝ} (hρ : 1 < ρ) :
    ¬ IsStronglyConvexEReal (fun x : E ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)) ρ := by
  intro hsc
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hle := le_strongConvexityModulus_of_exists_ne hsc hv.symm (EReal.coe_ne_top _)
    (EReal.coe_ne_top _) fun _ ↦ EReal.coe_ne_bot _
  rw [strongConvexityModulus_half_norm_sq_eq_one] at hle
  linarith

/-- **Sharpness witness on `EuclideanSpace ℝ (Fin 2)` for bounded-domain quadratic regularization
transfer** (`Optimization.epsSubdifferential_sub_smul_of_add_half_sq`): on `erealIndicator Ω`
for the segment `Ω = {t • e₀ | t ∈ [0, 2]}` (diameter `D = 2`, regularization `ρ = 1`), both
branches of `ε' = if ε ≤ ρ * D ^ 2 / 2 then √(2 * ρ * ε) * D else ρ * D ^ 2 / 2 + ε` are
attained with exact equality at `x = 0`. -/
theorem epsSubdifferential_sub_smul_sharpness_euclideanTwo :
    let E := EuclideanSpace ℝ (Fin 2)
    let e₀ : E := EuclideanSpace.single 0 1
    let Ω : Set E := {z : E | ∃ t ∈ Icc (0 : ℝ) 2, z = t • e₀}
    let Φ : E → EReal := erealIndicator Ω
    Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2} ∧
      (∀ u v : E, Φ u ≠ ⊤ → Φ v ≠ ⊤ → ‖u - v‖ ≤ 2) ∧
      (e₀ ∈ epsSubdifferential (innerₗ E)
        (fun z ↦ Φ z + (((1 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) (1 / 2) 0 ∧
        e₀ - (1 : ℝ) • (0 : E) ∈ epsSubdifferential (innerₗ E) Φ 2 0 ∧
        ∀ δ < 2, e₀ - (1 : ℝ) • (0 : E) ∉ epsSubdifferential (innerₗ E) Φ δ 0) ∧
      ((3 : ℝ) • e₀ ∈ epsSubdifferential (innerₗ E)
        (fun z ↦ Φ z + (((1 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) 4 0 ∧
        (3 : ℝ) • e₀ - (1 : ℝ) • (0 : E) ∈ epsSubdifferential (innerₗ E) Φ 6 0 ∧
        ∀ δ < 6, (3 : ℝ) • e₀ - (1 : ℝ) • (0 : E) ∉ epsSubdifferential (innerₗ E) Φ δ 0) := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set e₀ : E := EuclideanSpace.single 0 1
  set Ω : Set E := {z : E | ∃ t ∈ Icc (0 : ℝ) 2, z = t • e₀}
  set Φ : E → EReal := erealIndicator Ω
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hΩ_conv : Convex ℝ Ω := by
    rintro u ⟨s, hs, rfl⟩ v ⟨t, ht, rfl⟩ a b ha hb hab
    exact ⟨a * s + b * t, ⟨by nlinarith [hs.1, ht.1], by nlinarith [hs.2, ht.2]⟩, by module⟩
  have hconv : Convex ℝ {p : E × ℝ | Φ p.1 ≤ p.2} :=
    convex_epigraph_erealIndicator_iff.2 hΩ_conv
  have hdiam : ∀ u v : E, Φ u ≠ ⊤ → Φ v ≠ ⊤ → ‖u - v‖ ≤ 2 := by
    intro u v hu hv
    rw [ne_eq, erealIndicator_eq_top_iff, not_not] at hu hv
    rcases hu with ⟨s, hs, rfl⟩; rcases hv with ⟨t, ht, rfl⟩
    rw [← sub_smul, norm_smul, he₀_norm, mul_one, Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h0Ω : (0 : E) ∈ Ω := ⟨0, ⟨le_rfl, by norm_num⟩, (zero_smul ℝ e₀).symm⟩
  have h2Ω : (2 : ℝ) • e₀ ∈ Ω := ⟨2, ⟨by norm_num, le_rfl⟩, rfl⟩
  have hmem_quad (c ε : ℝ) (hquad : ∀ t ∈ Icc (0 : ℝ) 2, c * t - 1 / 2 * t ^ 2 ≤ ε) :
      c • e₀ ∈ epsSubdifferential (innerₗ E)
        (fun z ↦ Φ z + (((1 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε 0 := by
    rw [mem_epsSubdifferential_iff]
    refine ⟨by simp [Φ, h0Ω], by simp [Φ, h0Ω], fun z ↦ ?_⟩
    by_cases hz : z ∈ Ω
    · rcases hz with ⟨t, ht, rfl⟩
      have hmem_t : t • e₀ ∈ Ω := ⟨t, ht, rfl⟩
      simp only [Φ, h0Ω, hmem_t, erealIndicator_of_mem, norm_zero, sub_zero, zero_add,
        innerₗ_apply_apply, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, he₀_norm, norm_smul, Real.norm_of_nonneg ht.1]
      norm_cast
      have hqt := hquad t ht
      linarith
    · dsimp only [Φ]
      rw [erealIndicator_of_mem h0Ω, erealIndicator_of_notMem hz, EReal.top_add_coe]
      exact le_top
  have hreg1 : e₀ ∈ epsSubdifferential (innerₗ E)
      (fun z ↦ Φ z + (((1 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) (1 / 2) 0 := by
    simpa only [one_smul] using hmem_quad 1 (1 / 2) fun t _ ↦ by
      have hsq : 0 ≤ (t - 1) ^ 2 := sq_nonneg _; linarith
  have hreg2 : (3 : ℝ) • e₀ ∈ epsSubdifferential (innerₗ E)
      (fun z ↦ Φ z + (((1 : ℝ) / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) 4 0 :=
    hmem_quad 3 4 fun t ht ↦ by nlinarith [ht.1, ht.2]
  have hsub1 := epsSubdifferential_sub_smul_of_add_half_sq zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    hconv hdiam hreg1
  have hsub1' : e₀ - (1 : ℝ) • (0 : E) ∈ epsSubdifferential (innerₗ E) Φ 2 0 := by
    have hcond : (1 / 2 : ℝ) ≤ 1 * 2 ^ 2 / 2 := by norm_num
    have heval : Real.sqrt (2 * 1 * (1 / 2)) * 2 = 2 := by norm_num
    simpa only [hcond, ↓reduceIte, heval] using hsub1
  have hsub2 := epsSubdifferential_sub_smul_of_add_half_sq zero_le_one (by norm_num : (0 : ℝ) ≤ 2)
    hconv hdiam hreg2
  have hsub2' : (3 : ℝ) • e₀ - (1 : ℝ) • (0 : E) ∈ epsSubdifferential (innerₗ E) Φ 6 0 := by
    have hcond : ¬ ((4 : ℝ) ≤ 1 * 2 ^ 2 / 2) := by norm_num
    have heval : (1 : ℝ) * 2 ^ 2 / 2 + 4 = 6 := by norm_num
    simpa only [hcond, ↓reduceIte, heval] using hsub2
  have hnot1 : ∀ δ < 2, e₀ - (1 : ℝ) • (0 : E) ∉ epsSubdifferential (innerₗ E) Φ δ 0 := by
    intro δ hδ hmem
    have htest := add_sub_le_of_mem_epsSubdifferential (innerₗ E) hmem ((2 : ℝ) • e₀)
    simp only [Φ, h0Ω, h2Ω, erealIndicator_of_mem, sub_zero, smul_zero,
      innerₗ_apply_apply, real_inner_smul_left, real_inner_self_eq_norm_sq, he₀_norm, one_pow,
      mul_one] at htest
    norm_cast at htest
    linarith
  have hnot2 : ∀ δ < 6, (3 : ℝ) • e₀ - (1 : ℝ) • (0 : E) ∉
      epsSubdifferential (innerₗ E) Φ δ 0 := by
    intro δ hδ hmem
    have htest := add_sub_le_of_mem_epsSubdifferential (innerₗ E) hmem ((2 : ℝ) • e₀)
    simp only [Φ, h0Ω, h2Ω, erealIndicator_of_mem, sub_zero, smul_zero,
      innerₗ_apply_apply, real_inner_smul_left, real_inner_smul_right,
      real_inner_self_eq_norm_sq, he₀_norm, one_pow, mul_one] at htest
    norm_cast at htest
    norm_num at htest
    linarith
  exact ⟨hconv, hdiam, ⟨hreg1, hsub1', hnot1⟩, ⟨hreg2, hsub2', hnot2⟩⟩

/-- **Critical vs. strong critical separation witness on `EuclideanSpace ℝ (Fin 2)`**: for
`g(x) = (‖x‖ ^ 2 / 2 : EReal)` and `h(x) = (|x 0| : EReal)` at `x = 0`, `0 ∈ ∂_0 g(0) ∩ ∂_0 h(0)`
makes `0` a `(0, 0)`-critical point, whereas `e₀ ∈ ∂h(0)` fails `e₀ ∈ ∂_{1/4} g(0)`, so
`¬ IsStrongCriticalPoint g h (1 / 4) 0`. -/
theorem exists_isCriticalPoint_not_isStrongCriticalPoint_euclideanTwo :
    let E := EuclideanSpace ℝ (Fin 2)
    let g : E → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
    let h : E → EReal := fun x ↦ ((|x 0| : ℝ) : EReal)
    IsCriticalPoint g h 0 0 0 ∧ ¬ IsStrongCriticalPoint g h (1 / 4) 0 := by
  dsimp only
  set E := EuclideanSpace ℝ (Fin 2)
  set g : E → EReal := fun x ↦ ((‖x‖ ^ 2 / 2 : ℝ) : EReal)
  set h : E → EReal := fun x ↦ ((|x 0| : ℝ) : EReal)
  set e₀ : E := EuclideanSpace.single 0 1
  have he₀_norm : ‖e₀‖ = 1 :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have h0g : (0 : E) ∈ epsSubdifferential (innerₗ E) g 0 0 := by
    dsimp only [g]
    rw [mem_epsSubdifferential_coe_iff]
    intro x'
    simp only [norm_zero, sub_zero, innerₗ_apply_apply, inner_zero_right, add_zero]
    norm_num; positivity
  have h0h : (0 : E) ∈ epsSubdifferential (innerₗ E) h 0 0 := by
    dsimp only [h]
    rw [mem_epsSubdifferential_coe_iff]
    intro x'
    simp only [PiLp.zero_apply, abs_zero, sub_zero, innerₗ_apply_apply, inner_zero_right,
      add_zero]
    exact abs_nonneg _
  have he₀h : e₀ ∈ subdifferential (innerₗ E) h 0 := by
    dsimp only [h]
    rw [mem_subdifferential_coe_iff]
    intro x'
    simp only [PiLp.zero_apply, abs_zero, sub_zero, innerₗ_apply_apply,
      real_inner_comm e₀ x', e₀, zero_add]
    rw [EuclideanSpace.inner_single_left]
    simp only [map_one, one_mul]
    exact le_abs_self (x' 0)
  refine ⟨⟨0, h0g, h0h⟩, fun hcrit ↦ ?_⟩
  have hmem := hcrit he₀h
  have htest := toReal_add_sub_le_toReal_of_mem_epsSubdifferential (innerₗ E) hmem
    (x' := e₀) (EReal.coe_ne_top _)
  simp only [g, EReal.toReal_coe, norm_zero, sub_zero, innerₗ_apply_apply,
    real_inner_self_eq_norm_sq, he₀_norm] at htest
  norm_num at htest

end Witnesses

end Optimization

end
end
