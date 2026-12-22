/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.HighOrderMoreau
public import PaperLib.Optimization.VariationalAnalysis.HorizonClarke

import TauCeti.Analysis.Convex.EffectiveDomain.Basic

/-!
# Asplund Functions, Moreau–Asplund DC Decompositions, and Forward-Backward Envelopes

Variational theory of the Asplund function $A_\lambda \psi$, the Moreau–Asplund DC decomposition,
subdifferential calculus of $\pm A_\lambda \psi$ (including the gradient-limit representation and
indicator-projection equality), and the forward-backward envelope $\varphi_\lambda$ of a smooth
plus extended-real sum $f + \psi$:

1. **Asplund function and Moreau–Asplund DC decomposition**: `asplundFun`, its Fenchel-conjugate
   and supremum representations, finiteness under `ENNReal.ofReal lam < highOrderProxThreshold ψ 2`,
   exact DC decomposition `highOrderMoreauEnv ψ 2 lam x + asplundFun ψ lam x = ‖x‖ ^ 2 / (2 * lam)`,
   convexity (`convexOn_toReal_asplundFun`), local Lipschitz continuity
   (`locallyLipschitz_toReal_asplundFun`), and non-global-Lipschitz witness
   (`not_lipschitzWith_asplundFun_zero`).
2. **Subdifferential calculus of `asplundFun`**: primal Fréchet subgradient inclusion from
   `highOrderProxOp`, limiting subdifferential inclusion for `-asplundFun`, convex-hull exactness
   for `asplundFun`, extreme-point inclusion into `innerLimitingSubdiff (-asplundFun)`, closed
   nonempty indicator-projection identification (`innerLimitingSubdiff` of `-A_λ(δ_C)` equals
   `-(λ⁻¹ • P_C)`), and the differentiable-limit representation for concave continuous functions.
3. **Forward-backward envelope and infimum preservation**: `forwardBackwardEnvelope`, exact
   Moreau and Asplund representations, global infimum equality `inf φ_λ = inf (f + ψ)` under
   `TauCeti.HasLipschitzGrad L_f f (gradient f)` and `L_f * lam < 1`, non-Lipschitz quartic
   counterexample, and `[Nontrivial]` / `EuclideanSpace ℝ (Fin 2)` unit-sphere witnesses.

## Main declarations

- `VariationalAnalysis.asplundFun`, `VariationalAnalysis.asplundFun_eq_fenchelConjugate`,
  `VariationalAnalysis.asplundFun_eq_iSup`, `VariationalAnalysis.asplundFun_ne_bot`,
  `VariationalAnalysis.asplundFun_ne_top`,
  `VariationalAnalysis.highOrderMoreauEnv_add_asplundFun`,
  `VariationalAnalysis.toReal_highOrderMoreauEnv_eq_sub_toReal_asplundFun`,
  `VariationalAnalysis.convexOn_toReal_asplundFun`,
  `VariationalAnalysis.locallyLipschitz_toReal_asplundFun`,
  `VariationalAnalysis.not_lipschitzWith_asplundFun_zero`.
- `VariationalAnalysis.innerLimitingSubdiff_neg_asplundFun_subset`,
  `VariationalAnalysis.innerLimitingSubdiff_asplundFun_eq_convexHull`,
  `VariationalAnalysis.neg_smul_mem_innerLimitingSubdiff_neg_asplundFun_of_not_mem_convexHull`,
  `VariationalAnalysis.highOrderMoreauEnv_charIndicator`,
  `VariationalAnalysis.highOrderProxOp_charIndicator`,
  `VariationalAnalysis.innerLimitingSubdiff_neg_asplundFun_charIndicator`,
  `VariationalAnalysis.innerLimitingSubdiff_neg_coe_of_convexOn`,
  `VariationalAnalysis.innerLimitingSubdiff_neg_asplundFun_eq_gradient_limits`.
- `VariationalAnalysis.forwardBackwardEnvelope`,
  `VariationalAnalysis.forwardBackwardEnvelope_eq_add_highOrderMoreauEnv`,
  `VariationalAnalysis.toReal_forwardBackwardEnvelope_eq`,
  `VariationalAnalysis.iInf_forwardBackwardEnvelope_eq`,
  `VariationalAnalysis.not_iInf_forwardBackwardEnvelope_eq_quartic`,
  `VariationalAnalysis.asplundFun_charIndicator_sphere_two`,
  `VariationalAnalysis.not_convexOn_example_quad_sphere`.

## References

* Francisco J. Aragón-Artacho, Boris S. Mordukhovich, Pedro Pérez-Aros, *Coderivative-Based
  Semi-Newton Method in Nonsmooth Difference Programming*, arXiv:2301.03491 (2023) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal NNReal RealInnerProductSpace

namespace VariationalAnalysis

private lemma exists_coe_eq_of_ne_top {u : EReal} (hb : u ≠ ⊥) (ht : u ≠ ⊤) :
    ∃ r : ℝ, (r : EReal) = u :=
  ⟨u.toReal, EReal.coe_toReal ht hb⟩

private lemma neg_iSup_ereal {ι : Sort*} (g : ι → EReal) : -(⨆ i, g i) = ⨅ i, -g i :=
  le_antisymm
    (le_iInf fun i ↦ EReal.neg_le_neg_iff.2 (le_iSup g i))
    (EReal.le_neg_of_le_neg (iSup_le fun i ↦ EReal.le_neg_of_le_neg (iInf_le (fun j ↦ -g j) i)))

private lemma innerSL_injective_aux {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : H} (h : innerSL ℝ a = innerSL ℝ b) : a = b := by
  have h0 : ⟪a - b, a - b⟫ = 0 := by
    have h1 := DFunLike.congr_fun h (a - b)
    simp only [innerSL_apply_apply] at h1
    rw [inner_sub_left, h1, sub_self]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h0)

/-! ### Asplund Function and Moreau–Asplund DC Decomposition -/

section AsplundBasic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The **Asplund function** `A_λ ψ(x) := (ψ + (2λ)⁻¹ ‖·‖²)⋆(λ⁻¹ x)` associated with a potential
`ψ : H → EReal` and smoothing parameter `lam : ℝ`. -/
noncomputable def asplundFun (ψ : H → EReal) (lam : ℝ) (x : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H)
    (fun z ↦ ψ z + ((‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) (lam⁻¹ • x)

/-- Definitional unfolding of `VariationalAnalysis.asplundFun`. -/
theorem asplundFun_def (ψ : H → EReal) (lam : ℝ) :
    asplundFun ψ lam = fun x ↦ TauCeti.fenchelConjugate (innerₗ H)
      (fun z ↦ ψ z + ((‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) (lam⁻¹ • x) := rfl

/-- Fenchel-conjugate evaluation formula for `VariationalAnalysis.asplundFun`. -/
theorem asplundFun_eq_fenchelConjugate (ψ : H → EReal) (lam : ℝ) (x : H) :
    asplundFun ψ lam x = TauCeti.fenchelConjugate (innerₗ H)
      (fun z ↦ ψ z + ((‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal)) (lam⁻¹ • x) := rfl

private lemma sub_add_coe_eq (a b : ℝ) (c : EReal) :
    (a : EReal) - (c + (b : EReal)) = ((a - b : ℝ) : EReal) - c := by
  induction c with
  | bot => rw [EReal.bot_add, EReal.sub_bot (EReal.coe_ne_bot _),
      EReal.sub_bot (EReal.coe_ne_bot _)]
  | coe r => norm_cast; ring
  | top => simp [EReal.top_add_of_ne_bot]

/-- Supremum representation `A_λ ψ(x) = sup_z { λ⁻¹ ⟨z, x⟩ - ‖z‖² / (2λ) - ψ(z) }`. -/
theorem asplundFun_eq_iSup (ψ : H → EReal) (lam : ℝ) (x : H) :
    asplundFun ψ lam x =
      ⨆ z : H, ((lam⁻¹ * ⟪z, x⟫ - ‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal) - ψ z := by
  rw [asplundFun_eq_fenchelConjugate, TauCeti.fenchelConjugate_apply]
  refine iSup_congr fun z ↦ ?_
  rw [innerₗ_apply_apply, real_inner_smul_right]
  exact sub_add_coe_eq (lam⁻¹ * ⟪z, x⟫) (‖z‖ ^ 2 / (2 * lam)) (ψ z)

/-- Lower bound on `asplundFun ψ lam x` from any `z : H`. -/
theorem le_asplundFun (ψ : H → EReal) (lam : ℝ) (x z : H) :
    ((lam⁻¹ * ⟪z, x⟫ - ‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal) - ψ z ≤ asplundFun ψ lam x := by
  rw [asplundFun_eq_iSup]
  exact le_iSup (fun w ↦ ((lam⁻¹ * ⟪w, x⟫ - ‖w‖ ^ 2 / (2 * lam) : ℝ) : EReal) - ψ w) z

/-- Upper-bound characterization of `asplundFun ψ lam x ≤ a`. -/
@[simp, grind =]
theorem asplundFun_le_iff {ψ : H → EReal} {lam : ℝ} {x : H} {a : EReal} :
    asplundFun ψ lam x ≤ a ↔
      ∀ z : H, ((lam⁻¹ * ⟪z, x⟫ - ‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal) - ψ z ≤ a := by
  rw [asplundFun_eq_iSup]; exact iSup_le_iff

/-- For a proper potential `ψ`, `asplundFun ψ lam x ≠ ⊥` everywhere. -/
theorem asplundFun_ne_bot {ψ : H → EReal} (hψ : IsProperPotential ψ) (lam : ℝ) (x : H) :
    asplundFun ψ lam x ≠ ⊥ := by
  obtain ⟨z₀, hz₀⟩ := hψ.exists_ne_top
  refine TauCeti.fenchelConjugate_ne_bot (innerₗ H) (x := z₀) ?_ (lam⁻¹ • x)
  rw [ne_eq, EReal.add_eq_top_iff]
  rintro (⟨htop, -⟩ | ⟨-, htop⟩)
  · exact hz₀ htop
  · exact EReal.coe_ne_top _ htop

private lemma coe_sub_iSup_eq_iInf {ι : Type*} (c : ℝ) (g : ι → EReal) :
    (c : EReal) - ⨆ i, g i = ⨅ i, ((c : EReal) - g i) := by
  calc (c : EReal) - ⨆ i, g i
      = (-(⨆ i, g i)) + (c : EReal) := by rw [sub_eq_add_neg, add_comm]
    _ = (⨅ i, -g i) - ((-c : ℝ) : EReal) := by
        rw [neg_iSup_ereal, sub_eq_add_neg, EReal.coe_neg, neg_neg]
    _ = ⨅ i, (-g i - ((-c : ℝ) : EReal)) := (EReal.iInf_sub_coe (fun i ↦ -g i) (-c)).symm
    _ = ⨅ i, ((c : EReal) - g i) := iInf_congr fun i ↦ by
        rw [sub_eq_add_neg, EReal.coe_neg, neg_neg, add_comm, sub_eq_add_neg]

private lemma coe_sub_sub_eq_add_coe (a b : ℝ) (c : EReal) :
    (a : EReal) - ((b : EReal) - c) = c + ((a - b : ℝ) : EReal) := by
  induction c with
  | bot => simp [EReal.bot_add]
  | coe r => norm_cast; ring
  | top => rw [EReal.sub_top, EReal.sub_bot (EReal.coe_ne_bot _),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]

/-- Exact extended-real Moreau–Asplund identity valid for every `ψ : H → EReal` and `lam ≠ 0`:
`highOrderMoreauEnv ψ 2 lam x = ‖x‖ ^ 2 / (2 * lam) - asplundFun ψ lam x`. -/
theorem highOrderMoreauEnv_eq_sub_asplundFun (ψ : H → EReal) {lam : ℝ} (hlam : lam ≠ 0) (x : H) :
    highOrderMoreauEnv ψ 2 lam x = ((‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal) - asplundFun ψ lam x := by
  rw [asplundFun_eq_iSup, coe_sub_iSup_eq_iInf, highOrderMoreauEnv_eq_iInf]
  refine iInf_congr fun z ↦ ?_
  rw [highOrderProxObj_apply, coe_sub_sub_eq_add_coe]
  congr 2
  have hnorm : ‖x - z‖ ^ (2 : ℝ) = ‖x‖ ^ 2 - 2 * ⟪z, x⟫ + ‖z‖ ^ 2 := by
    rw [Real.rpow_two, norm_sub_sq_real, real_inner_comm]
  rw [hnorm]
  change _ / ((2 : ℝ) * lam) = _
  field_simp [hlam]
  ring

omit [InnerProductSpace ℝ H] in
private lemma exists_quadratic_lower_bound_of_lt_threshold {ψ : H → EReal} {lam : ℝ}
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    ∃ γ' : ℝ, lam < γ' ∧ 0 < γ' ∧ ∃ x' : H, ∃ ℓ : ℝ,
      ∀ z : H, (ℓ : EReal) ≤ ψ z + ((‖x' - z‖ ^ 2 / (2 * γ') : ℝ) : EReal) := by
  obtain ⟨γ', hlamγ', hγ'_pos, x', hx'⟩ := exists_gt_of_lt_highOrderProxThreshold hlam_lt
  rcases eq_or_ne (highOrderMoreauEnv ψ 2 γ' x') ⊤ with htop | hne_top
  · refine ⟨γ', hlamγ', hγ'_pos, x', 0, fun z ↦ ?_⟩
    have hle := highOrderMoreauEnv_le ψ 2 γ' x' z
    rw [htop, top_le_iff] at hle
    rw [highOrderProxObj_apply, Real.rpow_two] at hle
    exact hle ▸ le_top
  · obtain ⟨ℓ, hℓ⟩ := exists_coe_eq_of_ne_top hx'.ne' hne_top
    refine ⟨γ', hlamγ', hγ'_pos, x', ℓ, fun z ↦ ?_⟩
    have hle := hℓ.le.trans (highOrderMoreauEnv_le ψ 2 γ' x' z)
    rwa [highOrderProxObj_apply, Real.rpow_two] at hle

private lemma exists_ball_bound_asplundFun {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x₀ : H) :
    ∃ R : ℝ, 0 ≤ R ∧ ∃ C : ℝ, ∀ x ∈ Metric.ball x₀ 1,
      asplundFun ψ lam x ≤ (C : EReal) ∧
        ∀ z : H, ψ z ≠ ⊤ →
          (asplundFun ψ lam x).toReal - 1 <
            lam⁻¹ * ⟪z, x⟫ - ‖z‖ ^ 2 / (2 * lam) - (ψ z).toReal →
          ‖z‖ ≤ R := by
  obtain ⟨γ', hlamγ', hγ'_pos, x', ℓ, hmin⟩ :=
    exists_quadratic_lower_bound_of_lt_threshold hlam_lt
  obtain ⟨z₀, hz₀⟩ := hψ.exists_ne_top
  let a : ℝ := (2 * lam)⁻¹ - (2 * γ')⁻¹
  have ha_pos : 0 < a := sub_pos.2 (inv_strictAnti₀ (mul_pos two_pos hlam) (by linarith))
  let b : ℝ := lam⁻¹ * (‖x₀‖ + 1) + γ'⁻¹ * ‖x'‖
  have hb_nn : 0 ≤ b := by positivity
  let c : ℝ := ‖x'‖ ^ 2 / (2 * γ') - ℓ
  let C : ℝ := b ^ 2 / (4 * a) + c
  have hquad_bound : ∀ x ∈ Metric.ball x₀ 1, ∀ z : H, ψ z ≠ ⊤ →
      lam⁻¹ * ⟪z, x⟫ - ‖z‖ ^ 2 / (2 * lam) - (ψ z).toReal ≤
        -a * ‖z‖ ^ 2 + b * ‖z‖ + c := fun x hx z hz ↦ by
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h1 : dist x x₀ < 1 := Metric.mem_ball.1 hx
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le x x₀]
    have hmin_z := hmin z
    rw [← EReal.coe_toReal hz (hψ.ne_bot z), ← EReal.coe_add, EReal.coe_le_coe_iff] at hmin_z
    have hcs₁ : lam⁻¹ * ⟪z, x⟫ ≤ lam⁻¹ * (‖x₀‖ + 1) * ‖z‖ := by
      have h1 := real_inner_le_norm z x
      have h2 : ‖z‖ * ‖x‖ ≤ ‖z‖ * (‖x₀‖ + 1) :=
        mul_le_mul_of_nonneg_left hx_norm (norm_nonneg z)
      have h3 : lam⁻¹ * ⟪z, x⟫ ≤ lam⁻¹ * (‖z‖ * (‖x₀‖ + 1)) :=
        mul_le_mul_of_nonneg_left (h1.trans h2) (inv_nonneg.2 hlam.le)
      linarith
    have hnx' : ‖x' - z‖ ^ 2 ≤ ‖x'‖ ^ 2 + 2 * ‖x'‖ * ‖z‖ + ‖z‖ ^ 2 := by
      have h1 : ‖x' - z‖ ≤ ‖x'‖ + ‖z‖ := norm_sub_le x' z
      nlinarith [norm_nonneg (x' - z), norm_nonneg x', norm_nonneg z]
    have hdiv : ‖x' - z‖ ^ 2 / (2 * γ') ≤
        ‖x'‖ ^ 2 / (2 * γ') + γ'⁻¹ * ‖x'‖ * ‖z‖ + ‖z‖ ^ 2 / (2 * γ') := by
      have h1 := div_le_div_of_nonneg_right hnx' (by positivity : (0 : ℝ) ≤ 2 * γ')
      have h2 : (‖x'‖ ^ 2 + 2 * ‖x'‖ * ‖z‖ + ‖z‖ ^ 2) / (2 * γ') =
          ‖x'‖ ^ 2 / (2 * γ') + γ'⁻¹ * ‖x'‖ * ‖z‖ + ‖z‖ ^ 2 / (2 * γ') := by
        field_simp [hγ'_pos.ne']
      linarith
    have hrew : -a * ‖z‖ ^ 2 + b * ‖z‖ + c =
        lam⁻¹ * (‖x₀‖ + 1) * ‖z‖ - ‖z‖ ^ 2 / (2 * lam) +
          (‖x'‖ ^ 2 / (2 * γ') + γ'⁻¹ * ‖x'‖ * ‖z‖ + ‖z‖ ^ 2 / (2 * γ')) - ℓ := by
      dsimp only [a, b, c]; ring
    linarith
  have hC_bound : ∀ x ∈ Metric.ball x₀ 1, asplundFun ψ lam x ≤ (C : EReal) := fun x hx ↦ by
    refine asplundFun_le_iff.2 fun z ↦ ?_
    rcases eq_or_ne (ψ z) ⊤ with hz | hz
    · rw [hz, EReal.sub_top]; exact bot_le
    · rw [← EReal.coe_toReal hz (hψ.ne_bot z), ← EReal.coe_sub, EReal.coe_le_coe_iff]
      have h1 := hquad_bound x hx z hz
      have hsq : 0 ≤ a * (‖z‖ - b / (2 * a)) ^ 2 := mul_nonneg ha_pos.le (sq_nonneg _)
      have hid : -a * ‖z‖ ^ 2 + b * ‖z‖ + c =
          (b ^ 2 / (4 * a) + c) - a * (‖z‖ - b / (2 * a)) ^ 2 := by
        field_simp [ha_pos.ne']; ring
      dsimp only [C]; linarith
  let m₀ : ℝ := -(lam⁻¹ * ‖z₀‖ * (‖x₀‖ + 1) + ‖z₀‖ ^ 2 / (2 * lam) + |(ψ z₀).toReal|)
  have hm₀_bound : ∀ x ∈ Metric.ball x₀ 1, (m₀ : EReal) ≤ asplundFun ψ lam x := fun x hx ↦ by
    have hx_norm : ‖x‖ ≤ ‖x₀‖ + 1 := by
      have h1 : dist x x₀ < 1 := Metric.mem_ball.1 hx
      rw [dist_eq_norm] at h1
      linarith [norm_sub_norm_le x x₀]
    refine le_trans ?_ (le_asplundFun ψ lam x z₀)
    rw [← EReal.coe_toReal hz₀ (hψ.ne_bot z₀), ← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hcs : -⟪z₀, x⟫ ≤ ‖z₀‖ * (‖x₀‖ + 1) := by
      calc -⟪z₀, x⟫ ≤ |⟪z₀, x⟫| := neg_le_abs _
        _ ≤ ‖z₀‖ * ‖x‖ := abs_real_inner_le_norm z₀ x
        _ ≤ ‖z₀‖ * (‖x₀‖ + 1) := mul_le_mul_of_nonneg_left hx_norm (norm_nonneg z₀)
    have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.2 hlam.le)
    have hpsi : (ψ z₀).toReal ≤ |(ψ z₀).toReal| := le_abs_self _
    dsimp only [m₀]; linarith
  let R : ℝ := max ((b + |c - m₀ + 1| + 1) / a) 1
  refine ⟨R, by positivity, C, fun x hx ↦ ⟨hC_bound x hx, fun z hz hlt ↦ ?_⟩⟩
  have h1 := hquad_bound x hx z hz
  have hto : m₀ ≤ (asplundFun ψ lam x).toReal := by
    have := EReal.toReal_le_toReal (hm₀_bound x hx) (EReal.coe_ne_bot m₀)
      (ne_top_of_le_ne_top (EReal.coe_ne_top C) (hC_bound x hx))
    simpa using this
  have hcoerc : a * ‖z‖ ^ 2 - b * ‖z‖ < c - m₀ + 1 := by linarith
  by_contra! hgt
  have hR1 : 1 ≤ ‖z‖ := (le_max_right _ _).trans hgt.le
  have hRa : (b + |c - m₀ + 1| + 1) / a < ‖z‖ := (le_max_left _ _).trans_lt hgt
  have hmul : b + |c - m₀ + 1| + 1 < a * ‖z‖ := (div_lt_iff₀' ha_pos).1 hRa
  have h2 : |c - m₀ + 1| + 1 < a * ‖z‖ - b := by linarith
  have h3 : |c - m₀ + 1| + 1 < ‖z‖ * (a * ‖z‖ - b) := by
    calc |c - m₀ + 1| + 1 = 1 * (|c - m₀ + 1| + 1) := (one_mul _).symm
      _ ≤ ‖z‖ * (|c - m₀ + 1| + 1) := mul_le_mul_of_nonneg_right hR1 (by positivity)
      _ < ‖z‖ * (a * ‖z‖ - b) := mul_lt_mul_of_pos_left h2 (by linarith)
  linarith [le_abs_self (c - m₀ + 1), show ‖z‖ * (a * ‖z‖ - b) = a * ‖z‖ ^ 2 - b * ‖z‖ by ring]

/-- Under `0 < lam` and `ENNReal.ofReal lam < highOrderProxThreshold ψ 2`, `asplundFun ψ lam x`
is finite from above everywhere on `H`. -/
theorem asplundFun_ne_top {ψ : H → EReal} (hψ : IsProperPotential ψ) {lam : ℝ}
    (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) (x : H) :
    asplundFun ψ lam x ≠ ⊤ := by
  obtain ⟨_, _, C, hC⟩ := exists_ball_bound_asplundFun hψ hlam hlam_lt x
  exact ne_top_of_le_ne_top (EReal.coe_ne_top C)
    (hC x (Metric.mem_ball_self zero_lt_one)).1

/-- Exact additive Moreau–Asplund DC decomposition in `EReal`:
`highOrderMoreauEnv ψ 2 lam x + asplundFun ψ lam x = ‖x‖ ^ 2 / (2 * lam)`. -/
theorem highOrderMoreauEnv_add_asplundFun {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x : H) :
    highOrderMoreauEnv ψ 2 lam x + asplundFun ψ lam x = ((‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
  have hbot := asplundFun_ne_bot hψ lam x
  have htop := asplundFun_ne_top hψ hlam hlam_lt x
  rw [highOrderMoreauEnv_eq_sub_asplundFun ψ hlam.ne' x,
    ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, ← EReal.coe_add]
  congr 1; ring

/-- Under `0 < lam` and `ENNReal.ofReal lam < highOrderProxThreshold ψ 2`, `highOrderMoreauEnv`
of order `2` is finite from below everywhere on `H`. -/
theorem highOrderMoreauEnv_two_ne_bot {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x : H) :
    highOrderMoreauEnv ψ 2 lam x ≠ ⊥ := by
  have hbot := asplundFun_ne_bot hψ lam x
  have htop := asplundFun_ne_top hψ hlam hlam_lt x
  rw [highOrderMoreauEnv_eq_sub_asplundFun ψ hlam.ne' x,
    ← EReal.coe_toReal htop hbot, ← EReal.coe_sub]
  exact EReal.coe_ne_bot _

/-- Real-valued Moreau–Asplund DC identity:
`(highOrderMoreauEnv ψ 2 lam x).toReal = ‖x‖ ^ 2 / (2 * lam) - (asplundFun ψ lam x).toReal`. -/
theorem toReal_highOrderMoreauEnv_eq_sub_toReal_asplundFun {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) (x : H) :
    (highOrderMoreauEnv ψ 2 lam x).toReal =
      ‖x‖ ^ 2 / (2 * lam) - (asplundFun ψ lam x).toReal := by
  have hbot := asplundFun_ne_bot hψ lam x
  have htop := asplundFun_ne_top hψ hlam hlam_lt x
  conv_lhs =>
    rw [highOrderMoreauEnv_eq_sub_asplundFun ψ hlam.ne' x,
      ← EReal.coe_toReal htop hbot, ← EReal.coe_sub, EReal.toReal_coe]

/-- Real-valued Asplund identity:
`(asplundFun ψ lam x).toReal = ‖x‖ ^ 2 / (2 * lam) - (highOrderMoreauEnv ψ 2 lam x).toReal`. -/
theorem toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) (x : H) :
    (asplundFun ψ lam x).toReal =
      ‖x‖ ^ 2 / (2 * lam) - (highOrderMoreauEnv ψ 2 lam x).toReal := by
  linarith [toReal_highOrderMoreauEnv_eq_sub_toReal_asplundFun hψ hlam hlam_lt x]

/-- Convexity of `x ↦ (asplundFun ψ lam x).toReal` on `Set.univ`. -/
theorem convexOn_toReal_asplundFun {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    ConvexOn ℝ Set.univ (fun x ↦ (asplundFun ψ lam x).toReal) := by
  let g : H → EReal := fun z ↦ ψ z + ((‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal)
  have hconj := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g
  have hg_bot : ∀ y : H, TauCeti.fenchelConjugate (innerₗ H) g y ≠ ⊥ := fun y ↦ by
    obtain ⟨z₀, hz₀⟩ := hψ.exists_ne_top
    refine TauCeti.fenchelConjugate_ne_bot (innerₗ H) (x := z₀) ?_ y
    rw [ne_eq, EReal.add_eq_top_iff]
    rintro (⟨htop, -⟩ | ⟨-, htop⟩)
    · exact hz₀ htop
    · exact EReal.coe_ne_top _ htop
  have hconv_conj :
      ConvexOn ℝ Set.univ (fun y ↦ (TauCeti.fenchelConjugate (innerₗ H) g y).toReal) := by
    have h0 := TauCeti.convexOn_toReal hconj hg_bot
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hx : TauCeti.fenchelConjugate (innerₗ H) g x ≠ ⊤ := by
      simpa [asplundFun_eq_fenchelConjugate, inv_smul_smul₀ hlam.ne'] using
        asplundFun_ne_top hψ hlam hlam_lt (lam • x)
    have hy : TauCeti.fenchelConjugate (innerₗ H) g y ≠ ⊤ := by
      simpa [asplundFun_eq_fenchelConjugate, inv_smul_smul₀ hlam.ne'] using
        asplundFun_ne_top hψ hlam hlam_lt (lam • y)
    exact h0.2 hx hy ha hb hab
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simpa only [asplundFun_eq_fenchelConjugate, smul_add, smul_smul, mul_comm a lam⁻¹,
    mul_comm b lam⁻¹, ← mul_smul] using
    hconv_conj.2 (mem_univ (lam⁻¹ • x)) (mem_univ (lam⁻¹ • y)) ha hb hab

/-- **Local Lipschitz continuity of `x ↦ (asplundFun ψ lam x).toReal`** on any real inner
product space `H` when `0 < lam` and `ENNReal.ofReal lam < highOrderProxThreshold ψ 2`. -/
theorem locallyLipschitz_toReal_asplundFun {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    LocallyLipschitz (fun x ↦ (asplundFun ψ lam x).toReal) := fun x₀ ↦ by
  obtain ⟨R, hR, C, hball⟩ := exists_ball_bound_asplundFun hψ hlam hlam_lt x₀
  let K : ℝ≥0 := ⟨lam⁻¹ * R, by positivity⟩
  refine ⟨K, Metric.ball x₀ 1, Metric.ball_mem_nhds x₀ zero_lt_one,
    LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  have hstep : ∀ u ∈ Metric.ball x₀ 1, ∀ v ∈ Metric.ball x₀ 1,
      (asplundFun ψ lam u).toReal - (asplundFun ψ lam v).toReal ≤ (K : ℝ) * dist u v := by
    intro u hu v hv
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min ε (1 / 2)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    have hδ_lt : (asplundFun ψ lam u).toReal - δ < (asplundFun ψ lam u).toReal := by linarith
    have hbot_u := asplundFun_ne_bot hψ lam u
    have htop_u := asplundFun_ne_top hψ hlam hlam_lt u
    have hlt_sup : (((asplundFun ψ lam u).toReal - δ : ℝ) : EReal) <
        ⨆ z : H, ((lam⁻¹ * ⟪z, u⟫ - ‖z‖ ^ 2 / (2 * lam) : ℝ) : EReal) - ψ z := by
      rw [← asplundFun_eq_iSup, ← EReal.coe_toReal htop_u hbot_u, EReal.coe_lt_coe_iff]
      exact hδ_lt
    rw [lt_iSup_iff] at hlt_sup
    obtain ⟨z, hz⟩ := hlt_sup
    have hz_top : ψ z ≠ ⊤ := fun htop ↦ by
      rw [htop, EReal.sub_top] at hz; exact not_lt_bot hz
    rw [← EReal.coe_toReal hz_top (hψ.ne_bot z), ← EReal.coe_sub, EReal.coe_lt_coe_iff] at hz
    have hz_norm : ‖z‖ ≤ R := (hball u hu).2 z hz_top (by
      dsimp only [δ] at hz; linarith [min_le_right ε (1 / 2)])
    have hv_le := le_asplundFun ψ lam v z
    rw [← EReal.coe_toReal hz_top (hψ.ne_bot z), ← EReal.coe_sub] at hv_le
    have hv_real := EReal.toReal_le_toReal hv_le (EReal.coe_ne_bot _)
      (asplundFun_ne_top hψ hlam hlam_lt v)
    rw [EReal.toReal_coe] at hv_real
    have hdiff : lam⁻¹ * ⟪z, u⟫ - lam⁻¹ * ⟪z, v⟫ ≤ (K : ℝ) * dist u v := by
      rw [← mul_sub, ← inner_sub_right, dist_eq_norm]
      calc lam⁻¹ * ⟪z, u - v⟫
          ≤ lam⁻¹ * (‖z‖ * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left (real_inner_le_norm z (u - v)) (inv_nonneg.2 hlam.le)
        _ ≤ lam⁻¹ * (R * ‖u - v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hz_norm (norm_nonneg _)) (inv_nonneg.2 hlam.le)
        _ = (K : ℝ) * ‖u - v‖ := by rw [show (K : ℝ) = lam⁻¹ * R from rfl, mul_assoc]
    dsimp only [δ] at hz
    linarith [min_le_left ε (1 / 2)]
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hstep x₁ hx₁ x₂ hx₂, by rw [dist_comm]; exact hstep x₂ hx₂ x₁ hx₁⟩

/-- Global continuity of `x ↦ (asplundFun ψ lam x).toReal`. -/
theorem continuous_toReal_asplundFun {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) :
    Continuous (fun x ↦ (asplundFun ψ lam x).toReal) :=
  (locallyLipschitz_toReal_asplundFun hψ hlam hlam_lt).continuous

/-- For `ψ ≡ 0` and `0 < lam`, `asplundFun (0 : H → EReal) lam x = ‖x‖ ^ 2 / (2 * lam)`. -/
theorem asplundFun_zero {lam : ℝ} (hlam : 0 < lam) (x : H) :
    asplundFun (0 : H → EReal) lam x = ((‖x‖ ^ 2 / (2 * lam) : ℝ) : EReal) := by
  refine le_antisymm (asplundFun_le_iff.2 fun z ↦ ?_) ?_
  · simp only [Pi.zero_apply, sub_zero, EReal.coe_le_coe_iff]
    have hsq : 0 ≤ ‖x - z‖ ^ 2 / (2 * lam) := div_nonneg (sq_nonneg _) (by positivity)
    have hid : ‖x - z‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪z, x⟫ + ‖z‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm]
    rw [hid] at hsq
    have hdiv : (‖x‖ ^ 2 - 2 * ⟪z, x⟫ + ‖z‖ ^ 2) / (2 * lam) =
        ‖x‖ ^ 2 / (2 * lam) - (lam⁻¹ * ⟪z, x⟫ - ‖z‖ ^ 2 / (2 * lam)) := by
      field_simp [hlam.ne']; ring
    linarith
  · simpa [real_inner_self_eq_norm_sq, show lam⁻¹ * ‖x‖ ^ 2 - ‖x‖ ^ 2 / (2 * lam) =
      ‖x‖ ^ 2 / (2 * lam) by field_simp [hlam.ne']; ring] using
      le_asplundFun (0 : H → EReal) lam x x

/-- **Erratum sharpness witness**: on any nontrivial real inner product space `H`, `A_1 0(x) =
‖x‖² / 2` is not globally `K`-Lipschitz for any `K : ℝ≥0`. -/
theorem not_lipschitzWith_asplundFun_zero [Nontrivial H] (K : ℝ≥0) :
    ¬ LipschitzWith K (fun x : H ↦ (asplundFun (0 : H → EReal) 1 x).toReal) := by
  intro hlip
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
  let t : ℝ := (2 * (K : ℝ) + 1) / ‖v‖
  have ht_nn : 0 ≤ t := by positivity
  have hd := hlip.dist_le_mul ((t + 1) • v) (t • v)
  simp only [asplundFun_zero zero_lt_one, EReal.toReal_coe, mul_one, dist_eq_norm] at hd
  have hsub : (t + 1) • v - t • v = v := by rw [add_smul, one_smul, add_sub_cancel_left]
  rw [hsub, norm_smul, norm_smul, Real.norm_of_nonneg (add_nonneg ht_nn zero_le_one),
    Real.norm_of_nonneg ht_nn, mul_pow, mul_pow] at hd
  have hval : ((t + 1) ^ 2 * ‖v‖ ^ 2 / 2 - t ^ 2 * ‖v‖ ^ 2 / 2) =
      (t + 1 / 2) * ‖v‖ ^ 2 := by ring
  rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hd
  have hleft : (t + 1 / 2) * ‖v‖ ^ 2 = (2 * (K : ℝ) + 1) * ‖v‖ + ‖v‖ ^ 2 / 2 := by
    dsimp only [t]; field_simp [hv_pos.ne']
  nlinarith

end AsplundBasic

/-! ### Subdifferential Calculus of `asplundFun` and Indicator Projection -/

section AsplundSubdiffCalculus

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma asplundFun_add_inner_le_of_mem_highOrderProxOp {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) {x v : H}
    (hv : v ∈ highOrderProxOp ψ 2 lam x) (y : H) :
    (asplundFun ψ lam x).toReal + ⟪lam⁻¹ • v, y - x⟫ ≤ (asplundFun ψ lam y).toReal := by
  have hbot_v := apply_ne_bot_of_mem_highOrderProxOp hv
  have htop_v := apply_ne_top_of_mem_highOrderProxOp hv
  have hMx := toReal_highOrderMoreauEnv_eq_of_mem_highOrderProxOp hv
  have hAx := toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv hψ hlam hlam_lt x
  have hAx_eq : (asplundFun ψ lam x).toReal =
      lam⁻¹ * ⟪v, x⟫ - ‖v‖ ^ 2 / (2 * lam) - (ψ v).toReal := by
    rw [hAx, hMx, Real.rpow_two, norm_sub_sq_real, real_inner_comm x v]
    field_simp [hlam.ne']; ring
  have hAy_le := EReal.toReal_le_toReal
    (by
      have := le_asplundFun ψ lam y v
      rwa [← EReal.coe_toReal htop_v hbot_v, ← EReal.coe_sub] at this)
    (EReal.coe_ne_bot _) (asplundFun_ne_top hψ hlam hlam_lt y)
  rw [EReal.toReal_coe] at hAy_le
  rw [hAx_eq, real_inner_smul_left, inner_sub_right]
  linarith

/-- Every `v ∈ highOrderProxOp ψ 2 lam x` yields a primal Fréchet (and limiting) subgradient
`lam⁻¹ • v` of `asplundFun ψ lam`. -/
theorem smul_mem_innerFrechetSubdiff_asplundFun_of_mem_highOrderProxOp {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) {x v : H}
    (hv : v ∈ highOrderProxOp ψ 2 lam x) :
    lam⁻¹ • v ∈ innerFrechetSubdiff (fun y ↦ ((asplundFun ψ lam y).toReal : EReal)) x := by
  rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
  intro ε hε
  refine Eventually.of_forall fun y ↦ ?_
  have hle := asplundFun_add_inner_le_of_mem_highOrderProxOp hψ hlam hlam_lt hv y
  have hnn : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
  change (asplundFun ψ lam x).toReal + ⟪lam⁻¹ • v, y - x⟫ - ε * ‖y - x‖ ≤
    (asplundFun ψ lam y).toReal
  linarith

private lemma hasFDerivAt_neg_norm_sq_div (lam : ℝ) (x : H) :
    HasFDerivAt (fun y : H ↦ -(‖y‖ ^ 2 / (2 * lam))) (innerSL ℝ (-(lam⁻¹ • x))) x := by
  have h1 : HasFDerivAt (fun y : H ↦ -(2 * lam)⁻¹ * ‖y‖ ^ 2) (innerSL ℝ (-(lam⁻¹ • x))) x := by
    refine ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (-(2 * lam)⁻¹)).congr_fderiv ?_
    ext v
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
      inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    ring
  convert h1 using 1
  ext y; ring

private lemma contDiff_one_neg_norm_sq_div (lam : ℝ) :
    ContDiff ℝ 1 (fun y : H ↦ -(‖y‖ ^ 2 / (2 * lam))) :=
  (((contDiff_id.norm_sq ℝ).div_const (2 * lam)).neg)

section FiniteDimSubdiff

variable [FiniteDimensional ℝ H]

/-- **Subdifferential inclusion for `-asplundFun`** (`Proposition 5.1` eq. `(eq_sub_eq01)`):
`innerLimitingSubdiff (-A_λ ψ)(x) ⊆ -λ⁻¹ prox_{λ ψ}(x)`. -/
theorem innerLimitingSubdiff_neg_asplundFun_subset {ψ : H → EReal}
    (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x : H) :
    innerLimitingSubdiff (fun y ↦ (-(asplundFun ψ lam y).toReal : EReal)) x ⊆
      (fun v ↦ -(lam⁻¹ • v)) '' highOrderProxOp ψ 2 lam x := by
  intro w hw
  rw [mem_innerLimitingSubdiff_iff] at hw
  let g : H → ℝ := fun y ↦ -(‖y‖ ^ 2 / (2 * lam))
  have hfun : (fun y ↦ (-(asplundFun ψ lam y).toReal : EReal)) =
      fun y ↦ highOrderMoreauEnv ψ 2 lam y + (g y : EReal) := by
    ext y
    have hbot := highOrderMoreauEnv_two_ne_bot hψ hlam hlam_lt y
    have htop := highOrderMoreauEnv_ne_top hψ 2 lam y
    rw [← EReal.coe_neg, ← EReal.coe_toReal htop hbot, ← EReal.coe_add]
    congr 1
    dsimp only [g]
    linarith [toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv hψ hlam hlam_lt y]
  rw [hfun, mem_limitingSubdiff_add_coe_iff_of_contDiffAt
    ((contDiff_one_neg_norm_sq_div lam).contDiffAt),
    (hasFDerivAt_neg_norm_sq_div lam x).fderiv] at hw
  have hsub_eq : innerSL ℝ w - innerSL ℝ (-(lam⁻¹ • x)) = innerSL ℝ (w + lam⁻¹ • x) := by
    ext z; simp [sub_neg_eq_add]
  rw [hsub_eq] at hw
  obtain ⟨y, hy_prox, hy_eq⟩ :=
    limitingSubdiff_highOrderMoreauEnv_subset hψ hlsc one_lt_two hlam hlam_lt hw
  have hcoe : ((1 / lam) * ‖x - y‖ ^ ((2 : ℝ) - 2)) • innerSL ℝ (x - y) =
      innerSL ℝ (lam⁻¹ • (x - y)) := by
    rw [sub_self, Real.rpow_zero, mul_one, one_div]
    ext z; simp
  rw [hcoe] at hy_eq
  have hv_eq := innerSL_injective_aux hy_eq
  refine ⟨y, hy_prox, ?_⟩
  rw [smul_sub] at hv_eq
  calc -(lam⁻¹ • y) = (lam⁻¹ • x - lam⁻¹ • y) - lam⁻¹ • x := by abel
    _ = (w + lam⁻¹ • x) - lam⁻¹ • x := by rw [← hv_eq]
    _ = w := add_sub_cancel_right w _

private lemma innerLimitingSubdiff_coe_eq_clarkeGradSubdiff_of_convex {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) (x : H) :
    innerLimitingSubdiff (fun y ↦ (φ y : EReal)) x = clarkeGradSubdiff φ x := by
  have hlip := isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv (hcont.continuousAt (x := x))
  refine Subset.antisymm ?_ ?_
  · rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip]
    exact subset_convexHull ℝ _
  · intro g hg
    rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv
      (hcont.continuousAt (x := x))] at hg
    refine innerFrechetSubdiff_subset_innerLimitingSubdiff _ x ?_
    rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
    intro ε hε
    refine Eventually.of_forall fun y ↦ ?_
    have hnn : 0 ≤ ε * ‖y - x‖ := mul_nonneg hε.le (norm_nonneg _)
    change φ x + ⟪g, y - x⟫ - ε * ‖y - x‖ ≤ φ y
    linarith [hg y]

/-- **Subdifferential convex-hull equality for `asplundFun`** (`Proposition 5.1`,
`(eq_sub_eq02)`): `innerLimitingSubdiff (A_λ ψ)(x) = λ⁻¹ co(prox_{λ ψ}(x))`. -/
theorem innerLimitingSubdiff_asplundFun_eq_convexHull {ψ : H → EReal}
    (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x : H) :
    innerLimitingSubdiff (fun y ↦ ((asplundFun ψ lam y).toReal : EReal)) x =
      (fun v ↦ lam⁻¹ • v) '' convexHull ℝ (highOrderProxOp ψ 2 lam x) := by
  let A : H → ℝ := fun y ↦ (asplundFun ψ lam y).toReal
  have hconv := convexOn_toReal_asplundFun hψ hlam hlam_lt
  have hcont := continuous_toReal_asplundFun hψ hlam hlam_lt
  have hlip := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    (locallyLipschitz_toReal_asplundFun hψ hlam hlam_lt) x
  have hlim_clarke := innerLimitingSubdiff_coe_eq_clarkeGradSubdiff_of_convex hconv hcont x
  rw [hlim_clarke]
  refine Subset.antisymm ?_ ?_
  · intro g hg
    have hneg_g : -g ∈ clarkeGradSubdiff (-A) x := by
      rw [clarkeGradSubdiff_neg, Set.mem_neg, neg_neg]; exact hg
    rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip.neg] at hneg_g
    have hneg_sub := innerLimitingSubdiff_neg_asplundFun_subset hψ hlsc hlam hlam_lt x
    have hmem_hull : -g ∈ convexHull ℝ ((fun v ↦ -(lam⁻¹ • v)) '' highOrderProxOp ψ 2 lam x) :=
      convexHull_mono hneg_sub hneg_g
    let Lneg : H →ₗ[ℝ] H := -(lam⁻¹ • LinearMap.id)
    have himg : (fun v ↦ -(lam⁻¹ • v)) '' highOrderProxOp ψ 2 lam x =
        Lneg '' highOrderProxOp ψ 2 lam x := rfl
    rw [himg, ← Lneg.image_convexHull] at hmem_hull
    obtain ⟨v, hv, hvg⟩ := hmem_hull
    refine ⟨v, hv, ?_⟩
    dsimp only [Lneg, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply] at hvg
    exact neg_inj.1 hvg
  · let Lpos : H →ₗ[ℝ] H := lam⁻¹ • LinearMap.id
    have himg : (fun v ↦ lam⁻¹ • v) '' convexHull ℝ (highOrderProxOp ψ 2 lam x) =
        convexHull ℝ ((fun v ↦ lam⁻¹ • v) '' highOrderProxOp ψ 2 lam x) := by
      change Lpos '' convexHull ℝ _ = convexHull ℝ (Lpos '' _)
      exact Lpos.image_convexHull _
    rw [himg]
    refine convexHull_min ?_ (convex_clarkeGradSubdiff A x)
    rintro _ ⟨v, hv, rfl⟩
    rw [← hlim_clarke]
    exact innerFrechetSubdiff_subset_innerLimitingSubdiff _ x
      (smul_mem_innerFrechetSubdiff_asplundFun_of_mem_highOrderProxOp hψ hlam hlam_lt hv)

/-- **Extreme-point inclusion** (`Proposition 5.1`): if `v ∈ prox_{λ ψ}(x)` is not in
`co(prox_{λ ψ}(x) \ {v})`, then `-λ⁻¹ v ∈ innerLimitingSubdiff (-A_λ ψ)(x)`. -/
theorem neg_smul_mem_innerLimitingSubdiff_neg_asplundFun_of_not_mem_convexHull {ψ : H → EReal}
    (hψ : IsProperPotential ψ) (hlsc : LowerSemicontinuous ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    {x v : H} (hv : v ∈ highOrderProxOp ψ 2 lam x)
    (hnot : v ∉ convexHull ℝ (highOrderProxOp ψ 2 lam x \ {v})) :
    -(lam⁻¹ • v) ∈ innerLimitingSubdiff (fun y ↦ (-(asplundFun ψ lam y).toReal : EReal)) x := by
  by_contra hmem
  let A : H → ℝ := fun y ↦ (asplundFun ψ lam y).toReal
  have hsub : innerLimitingSubdiff (fun y ↦ (-A y : EReal)) x ⊆
      (fun w ↦ -(lam⁻¹ • w)) '' (highOrderProxOp ψ 2 lam x \ {v}) := by
    intro g hg
    obtain ⟨w, hw, rfl⟩ := innerLimitingSubdiff_neg_asplundFun_subset hψ hlsc hlam hlam_lt x hg
    refine ⟨w, ⟨hw, ?_⟩, rfl⟩
    rintro rfl
    exact hmem hg
  have hlip := locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    (locallyLipschitz_toReal_asplundFun hψ hlam hlam_lt) x
  have hclarke_sub : clarkeGradSubdiff (-A) x ⊆
      convexHull ℝ ((fun w ↦ -(lam⁻¹ • w)) '' (highOrderProxOp ψ 2 lam x \ {v})) := by
    rw [clarkeGradSubdiff_eq_convexHull_innerLimitingSubdiff hlip.neg]
    exact convexHull_mono hsub
  have hv_mem : -(lam⁻¹ • v) ∈ clarkeGradSubdiff (-A) x := by
    rw [clarkeGradSubdiff_neg, Set.mem_neg, neg_neg,
      ← innerLimitingSubdiff_coe_eq_clarkeGradSubdiff_of_convex
        (convexOn_toReal_asplundFun hψ hlam hlam_lt)
        (continuous_toReal_asplundFun hψ hlam hlam_lt) x]
    exact innerFrechetSubdiff_subset_innerLimitingSubdiff _ x
      (smul_mem_innerFrechetSubdiff_asplundFun_of_mem_highOrderProxOp hψ hlam hlam_lt hv)
  let Lneg : H →ₗ[ℝ] H := -(lam⁻¹ • LinearMap.id)
  have himg : convexHull ℝ ((fun w ↦ -(lam⁻¹ • w)) '' (highOrderProxOp ψ 2 lam x \ {v})) =
      Lneg '' convexHull ℝ (highOrderProxOp ψ 2 lam x \ {v}) := by
    change convexHull ℝ (Lneg '' _) = Lneg '' convexHull ℝ _
    exact (Lneg.image_convexHull _).symm
  obtain ⟨w, hw, hweq⟩ := himg ▸ hclarke_sub hv_mem
  have hwv : w = v := by
    dsimp only [Lneg, LinearMap.neg_apply, LinearMap.smul_apply, LinearMap.id_apply] at hweq
    exact smul_right_injective H (inv_ne_zero hlam.ne') (neg_inj.1 hweq)
  exact hnot (hwv ▸ hw)

end FiniteDimSubdiff

section IndicatorProjection

/-- Every characteristic indicator `charIndicator C` has `highOrderProxThreshold = ⊤`. -/
@[simp, grind =]
theorem highOrderProxThreshold_charIndicator {E : Type*} [SeminormedAddCommGroup E] (C : Set E) :
    highOrderProxThreshold (charIndicator C) 2 = ⊤ :=
  highOrderProxThreshold_eq_top_of_bddBelow two_pos (charIndicator_nonneg C)

/-- For nonempty `C : Set H` and `0 < lam`, `highOrderMoreauEnv (charIndicator C) 2 lam x`
equals `Metric.infDist x C ^ 2 / (2 * lam)`. -/
theorem highOrderMoreauEnv_charIndicator {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} (hC_ne : C.Nonempty) {lam : ℝ} (hlam : 0 < lam) (x : E) :
    highOrderMoreauEnv (charIndicator C) 2 lam x =
      ((Metric.infDist x C ^ 2 / (2 * lam) : ℝ) : EReal) := by
  refine le_antisymm ?_ (le_highOrderMoreauEnv_iff.2 fun z ↦ ?_)
  · refine EReal.le_of_forall_lt_iff_le.1 fun r hb ↦ ?_
    rw [EReal.coe_lt_coe_iff] at hb
    have hdiff_pos : 0 < r - Metric.infDist x C ^ 2 / (2 * lam) := by linarith
    let δ : ℝ := min 1 ((r - Metric.infDist x C ^ 2 / (2 * lam)) * lam /
      (Metric.infDist x C + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (by
      have := Metric.infDist_nonneg (x := x) (s := C); positivity)
    obtain ⟨z, hzC, hz_lt⟩ := (Metric.infDist_lt_iff hC_ne).1
      (lt_add_of_pos_right (Metric.infDist x C) hδ_pos)
    refine (highOrderMoreauEnv_le (charIndicator C) 2 lam x z).trans ?_
    rw [highOrderProxObj_apply, charIndicator_of_mem hzC, zero_add, Real.rpow_two,
      ← dist_eq_norm, EReal.coe_le_coe_iff]
    have hsq : dist x z ^ 2 ≤ (Metric.infDist x C + δ) ^ 2 := by
      have h1 : 0 ≤ dist x z := dist_nonneg
      nlinarith
    have hδ_le_1 : δ ≤ 1 := min_le_left _ _
    have hδ_le_2 : δ * (2 * Metric.infDist x C + δ) ≤
        2 * (r - Metric.infDist x C ^ 2 / (2 * lam)) * lam := by
      have h1 : 2 * Metric.infDist x C + δ ≤ 2 * (Metric.infDist x C + 1) := by linarith
      have h2 : δ * (2 * Metric.infDist x C + δ) ≤
          δ * (2 * (Metric.infDist x C + 1)) :=
        mul_le_mul_of_nonneg_left h1 hδ_pos.le
      have h3 : δ ≤ (r - Metric.infDist x C ^ 2 / (2 * lam)) * lam / (Metric.infDist x C + 1) :=
        min_le_right _ _
      have h4 : δ * (Metric.infDist x C + 1) ≤
          (r - Metric.infDist x C ^ 2 / (2 * lam)) * lam :=
        (le_div_iff₀ (by have := Metric.infDist_nonneg (x := x) (s := C); positivity)).1 h3
      linarith
    have hdiv : (Metric.infDist x C + δ) ^ 2 / (2 * lam) ≤ r := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [show Metric.infDist x C ^ 2 / (2 * lam) * (2 * lam) =
        Metric.infDist x C ^ 2 by field_simp [hlam.ne']]
    exact (div_le_div_of_nonneg_right hsq (by positivity)).trans hdiv
  · by_cases hzC : z ∈ C
    · rw [highOrderProxObj_apply, charIndicator_of_mem hzC, zero_add, Real.rpow_two,
        ← dist_eq_norm, EReal.coe_le_coe_iff]
      have hd := Metric.infDist_le_dist_of_mem (x := x) hzC
      have hnn := Metric.infDist_nonneg (x := x) (s := C)
      gcongr
    · rw [highOrderProxObj_apply, charIndicator_of_notMem hzC,
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      exact le_top

/-- Real-valued Moreau envelope of `charIndicator C`. -/
theorem toReal_highOrderMoreauEnv_charIndicator {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} (hC_ne : C.Nonempty) {lam : ℝ} (hlam : 0 < lam) (x : E) :
    (highOrderMoreauEnv (charIndicator C) 2 lam x).toReal =
      Metric.infDist x C ^ 2 / (2 * lam) := by
  rw [highOrderMoreauEnv_charIndicator hC_ne hlam x, EReal.toReal_coe]

/-- Exact characterization of the proximal operator of `charIndicator C`:
`highOrderProxOp (charIndicator C) 2 lam x = {y ∈ C | dist x y = Metric.infDist x C}`. -/
theorem highOrderProxOp_charIndicator {E : Type*} [SeminormedAddCommGroup E]
    {C : Set E} (hC_ne : C.Nonempty) {lam : ℝ} (hlam : 0 < lam) (x : E) :
    highOrderProxOp (charIndicator C) 2 lam x = {y ∈ C | dist x y = Metric.infDist x C} := by
  ext y
  rw [mem_highOrderProxOp_iff, highOrderMoreauEnv_charIndicator hC_ne hlam x]
  simp only [ne_eq, EReal.coe_ne_bot, not_false_eq_true, EReal.coe_ne_top, true_and,
    mem_ofPred_eq]
  by_cases hyC : y ∈ C
  · rw [highOrderProxObj_apply, charIndicator_of_mem hyC, zero_add, Real.rpow_two,
      ← dist_eq_norm, EReal.coe_eq_coe_iff]
    refine ⟨fun heq ↦ ⟨hyC, ?_⟩, fun ⟨_, heq⟩ ↦ by rw [heq]⟩
    have hsq : dist x y ^ 2 = Metric.infDist x C ^ 2 := by
      have h1 := congrArg (· * (2 * lam)) heq
      rwa [div_mul_cancel₀ _ (by positivity), div_mul_cancel₀ _ (by positivity)] at h1
    exact (sq_eq_sq₀ dist_nonneg Metric.infDist_nonneg).1 hsq
  · rw [highOrderProxObj_apply, charIndicator_of_notMem hyC,
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp [hyC]

/-- **Indicator projection lemma** (`Theorem 5.3(iii)` / `diff_repr_varphi`(iii)):
for closed nonempty `C : Set H` in finite-dimensional `H` and `0 < lam`,
`innerLimitingSubdiff (-A_λ(δ_C))(x) = -(λ⁻¹ • P_C(x))` where
`P_C(x) = {y ∈ C | dist x y = Metric.infDist x C}`. -/
theorem innerLimitingSubdiff_neg_asplundFun_charIndicator [FiniteDimensional ℝ H]
    {C : Set H} (hC_ne : C.Nonempty) (hC_cl : IsClosed C) {lam : ℝ} (hlam : 0 < lam) (x : H) :
    innerLimitingSubdiff (fun y ↦ (-(asplundFun (charIndicator C) lam y).toReal : EReal)) x =
      (fun v ↦ -(lam⁻¹ • v)) '' {y ∈ C | dist x y = Metric.infDist x C} := by
  have hprop : IsProperPotential (charIndicator C) :=
    ⟨charIndicator_ne_bot C, let ⟨z₀, hz₀⟩ := hC_ne; ⟨z₀, by simp [hz₀]⟩⟩
  have hlsc : LowerSemicontinuous (charIndicator C) := lowerSemicontinuous_charIndicator_iff.2 hC_cl
  have hthresh : ENNReal.ofReal lam < highOrderProxThreshold (charIndicator C) 2 := by
    rw [highOrderProxThreshold_charIndicator]; exact ENNReal.ofReal_lt_top
  rw [← highOrderProxOp_charIndicator hC_ne hlam x]
  refine Subset.antisymm
    (innerLimitingSubdiff_neg_asplundFun_subset hprop hlsc hlam hthresh x) ?_
  rintro _ ⟨v, hv, rfl⟩
  refine neg_smul_mem_innerLimitingSubdiff_neg_asplundFun_of_not_mem_convexHull
    hprop hlsc hlam hthresh hv ?_
  intro hmem
  rw [highOrderProxOp_charIndicator hC_ne hlam x] at hv hmem
  obtain ⟨ι, _, w, c, hw_nn, hw_sum, hc_mem, hcv⟩ := mem_convexHull_iff_exists_fintype.1 hmem
  let r : ℝ := Metric.infDist x C
  have hv_norm : ‖v - x‖ = r := by rw [norm_sub_rev, ← dist_eq_norm]; exact hv.2
  have hc_norm : ∀ i : ι, ‖c i - x‖ = r := fun i ↦ by
    rw [norm_sub_rev, ← dist_eq_norm]; exact (hc_mem i).1.2
  have hcombo : ∑ i : ι, w i • (c i - x) = v - x := by
    simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw_sum, one_smul, hcv]
  have hsum_sq : ∑ i : ι, w i * ‖c i - v‖ ^ 2 = 0 := by
    calc ∑ i : ι, w i * ‖c i - v‖ ^ 2
        = ∑ i : ι, (w i * r ^ 2 - 2 * ⟪w i • (c i - x), v - x⟫ + w i * r ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ by
            have hsub : c i - v = (c i - x) - (v - x) := by abel
            rw [hsub, norm_sub_sq_real, hc_norm i, hv_norm, real_inner_smul_left]; ring
      _ = (∑ i : ι, w i * r ^ 2 - ∑ i : ι, 2 * ⟪w i • (c i - x), v - x⟫) +
            ∑ i : ι, w i * r ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      _ = (r ^ 2 - 2 * ⟪v - x, v - x⟫) + r ^ 2 := by
          rw [← Finset.sum_mul, hw_sum, one_mul, ← Finset.mul_sum, ← sum_inner, hcombo]
      _ = 0 := by rw [real_inner_self_eq_norm_sq, hv_norm]; ring
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
    mul_nonneg (hw_nn i) (sq_nonneg _)).1 hsum_sq
  have hne : ∃ i : ι, w i ≠ 0 := by
    by_contra! hall
    have h0 : ∑ i : ι, w i = 0 := Finset.sum_eq_zero fun i _ ↦ hall i
    linarith
  obtain ⟨i, hi⟩ := hne
  have hnorm0 : ‖c i - v‖ = 0 :=
    sq_eq_zero_iff.1 ((mul_eq_zero.1 (hzero i (Finset.mem_univ i))).resolve_left hi)
  exact (hc_mem i).2 (sub_eq_zero.1 (norm_eq_zero.1 hnorm0))

end IndicatorProjection

section GradientLimitRepresentation

private lemma hasFDerivAt_of_convexOn_of_mem_innerFrechetSubdiff_neg [CompleteSpace H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) {u d : H}
    (hd : d ∈ innerFrechetSubdiff (fun y ↦ (-φ y : EReal)) u) :
    HasFDerivAt φ (innerSL ℝ (-d)) u := by
  have hlip := isLocallyLipschitzAt_of_convexOn_of_continuousAt hconv (hcont.continuousAt (x := u))
  obtain ⟨g, hg⟩ := hlip.nonempty_clarkeGradSubdiff
  rw [clarkeGradSubdiff_eq_convexGradSubdiff_of_convexOn hconv (hcont.continuousAt (x := u))] at hg
  rw [mem_innerFrechetSubdiff_iff_exists_pos] at hd
  have hgd : g = -d := by
    suffices h0 : ‖g + d‖ = 0 from eq_neg_of_add_eq_zero_left (norm_eq_zero.1 h0)
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (norm_nonneg _)
    obtain ⟨δ, hδ, hball⟩ := hd.2.2 ε hε
    by_cases hgd0 : g + d = 0
    · simp [hgd0, hε.le]
    · have hpos : 0 < ‖g + d‖ := norm_pos_iff.2 hgd0
      let t : ℝ := δ / (2 * ‖g + d‖)
      have ht : 0 < t := div_pos hδ (by positivity)
      let y : H := u + t • (g + d)
      have hy_lt : ‖y - u‖ < δ := by
        rw [show y - u = t • (g + d) by simp [y], norm_smul, Real.norm_of_nonneg ht.le]
        dsimp only [t]
        rw [show δ / (2 * ‖g + d‖) * ‖g + d‖ = δ / 2 by field_simp [hpos.ne']]
        exact half_lt_self hδ
      have h1 := hball y hy_lt
      rw [← EReal.coe_neg, EReal.toReal_coe, ← EReal.coe_neg, EReal.coe_le_coe_iff] at h1
      have h2 := hg y
      have hsub : y - u = t • (g + d) := by simp [y]
      have h3 : ⟪g + d, y - u⟫ ≤ ε * ‖y - u‖ := by
        rw [inner_add_left]; linarith
      rw [hsub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul,
        Real.norm_of_nonneg ht.le] at h3
      have h4 : t * ‖g + d‖ ^ 2 ≤ t * (ε * ‖g + d‖) := by linarith
      have h5 : ‖g + d‖ ^ 2 ≤ ε * ‖g + d‖ := (mul_le_mul_iff_right₀ ht).1 h4
      have h6 : ‖g + d‖ ≤ ε := by nlinarith
      linarith
  subst hgd
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ, hδ, hball⟩ := hd.2.2 ε hε
  filter_upwards [Metric.ball_mem_nhds (0 : H) hδ] with h hh
  have hy_lt : ‖(u + h) - u‖ < δ := by simpa [Metric.mem_ball, dist_zero_right] using hh
  have h1 := hball (u + h) hy_lt
  rw [add_sub_cancel_left, ← EReal.coe_neg, EReal.toReal_coe, ← EReal.coe_neg,
    EReal.coe_le_coe_iff] at h1
  have h2 : φ u + ⟪-d, h⟫ ≤ φ (u + h) := by
    have := hg (u + h); rwa [add_sub_cancel_left] at this
  rw [inner_neg_left] at h2
  have hnn : 0 ≤ ε * ‖h‖ := mul_nonneg hε.le (norm_nonneg h)
  rw [innerSL_apply_apply, inner_neg_left, Real.norm_eq_abs, abs_le]
  constructor <;> linarith

/-- **Remark `asp-rem` gradient-limit representation**: for a convex continuous function
`φ : H → ℝ` on a Hilbert space `H` (in particular, any finite-dimensional real inner product
space), `innerLimitingSubdiff (-φ)(x)` equals the set of limits of `-gradient φ (x_k)` along
differentiable sequences `x_k → x`. -/
theorem innerLimitingSubdiff_neg_coe_of_convexOn [CompleteSpace H] {φ : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ φ) (hcont : Continuous φ) (x : H) :
    innerLimitingSubdiff (fun y ↦ (-φ y : EReal)) x =
      {v : H | ∃ x_k : ℕ → H, Tendsto x_k atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ φ (x_k k)) ∧
        Tendsto (fun k ↦ -gradient φ (x_k k)) atTop (𝓝 v)} := by
  ext v
  rw [mem_innerLimitingSubdiff_iff_exists_seq]
  constructor
  · rintro ⟨_, _, u, d, hmem, hu, _, hd⟩
    have hgrad : ∀ k, DifferentiableAt ℝ φ (u k) ∧ -gradient φ (u k) = d k := fun k ↦ by
      have hfd := hasFDerivAt_of_convexOn_of_mem_innerFrechetSubdiff_neg hconv hcont (hmem k)
      have hgr : HasGradientAt φ (-d k) (u k) := by
        rwa [hasGradientAt_iff_hasFDerivAt,
          show InnerProductSpace.toDual ℝ H (-d k) = innerSL ℝ (-d k) from rfl]
      exact ⟨hfd.differentiableAt, by rw [hgr.gradient, neg_neg]⟩
    refine ⟨u, hu, fun k ↦ (hgrad k).1, hd.congr fun k ↦ (hgrad k).2.symm⟩
  · rintro ⟨x_k, hx, hdiff, hgrad⟩
    refine ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, x_k, fun k ↦ -gradient φ (x_k k),
      fun k ↦ ?_, hx, ?_, hgrad⟩
    · simp only [← EReal.coe_neg]
      rw [mem_innerFrechetSubdiff_iff, mem_frechetSubdiff_coe_iff]
      intro ε hε
      have hfd1 := hasGradientAt_iff_hasFDerivAt.1 (hdiff k).hasGradientAt
      filter_upwards [hfd1.isLittleO.bound hε] with y hy
      rw [Real.norm_eq_abs,
        show (InnerProductSpace.toDual ℝ H (gradient φ (x_k k))) (y - x_k k) =
          ⟪gradient φ (x_k k), y - x_k k⟫ from rfl] at hy
      change -φ (x_k k) + (innerSL ℝ (-gradient φ (x_k k))) (y - x_k k) - ε * ‖y - x_k k‖ ≤ -φ y
      rw [innerSL_apply_apply, inner_neg_left]
      linarith [(abs_le.1 hy).2]
    · simp only [← EReal.coe_neg, EReal.toReal_coe]
      exact hcont.neg.continuousAt.tendsto.comp hx

/-- Specialization of `innerLimitingSubdiff_neg_coe_of_convexOn` to
`φ = (asplundFun ψ lam ·).toReal` (`Remark 5.2` / `asp-rem`). -/
theorem innerLimitingSubdiff_neg_asplundFun_eq_gradient_limits [CompleteSpace H] {ψ : H → EReal}
    (hψ : IsProperPotential ψ) {lam : ℝ} (hlam : 0 < lam)
    (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2) (x : H) :
    innerLimitingSubdiff (fun y ↦ (-(asplundFun ψ lam y).toReal : EReal)) x =
      {v : H | ∃ x_k : ℕ → H, Tendsto x_k atTop (𝓝 x) ∧
        (∀ k, DifferentiableAt ℝ (fun y ↦ (asplundFun ψ lam y).toReal) (x_k k)) ∧
        Tendsto (fun k ↦ -gradient (fun y ↦ (asplundFun ψ lam y).toReal) (x_k k)) atTop (𝓝 v)} :=
  innerLimitingSubdiff_neg_coe_of_convexOn
    (convexOn_toReal_asplundFun hψ hlam hlam_lt)
    (continuous_toReal_asplundFun hψ hlam hlam_lt) x

end GradientLimitRepresentation

end AsplundSubdiffCalculus

/-! ### Forward-Backward Envelope and Infimum Preservation -/

section ForwardBackwardEnvelope

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **forward-backward envelope** (`FBE`) `φ_λ(x) := inf_z { f(x) + ⟨∇f(x), z - x⟩ +
‖z - x‖² / (2λ) + ψ(z) }` of a structured sum `f + ψ` with parameter `lam : ℝ`. -/
noncomputable def forwardBackwardEnvelope (f : H → ℝ) (ψ : H → EReal) (lam : ℝ) (x : H) : EReal :=
  ⨅ z : H, ((f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ z

/-- Definitional unfolding of `VariationalAnalysis.forwardBackwardEnvelope`. -/
theorem forwardBackwardEnvelope_def (f : H → ℝ) (ψ : H → EReal) (lam : ℝ) :
    forwardBackwardEnvelope f ψ lam = fun x ↦
      ⨅ z : H, ((f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ z :=
  rfl

/-- Pointwise infimum formula for `VariationalAnalysis.forwardBackwardEnvelope`. -/
theorem forwardBackwardEnvelope_eq_iInf (f : H → ℝ) (ψ : H → EReal) (lam : ℝ) (x : H) :
    forwardBackwardEnvelope f ψ lam x =
      ⨅ z : H, ((f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ z :=
  rfl

/-- Every point `z : H` bounds `forwardBackwardEnvelope f ψ lam x` from above. -/
theorem forwardBackwardEnvelope_le (f : H → ℝ) (ψ : H → EReal) (lam : ℝ) (x z : H) :
    forwardBackwardEnvelope f ψ lam x ≤
      ((f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ z :=
  iInf_le (fun w ↦
    ((f x + ⟪gradient f x, w - x⟫ + ‖w - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ w) z

/-- Lower-bound characterization of `forwardBackwardEnvelope f ψ lam x`. -/
@[simp, grind =]
theorem le_forwardBackwardEnvelope_iff {f : H → ℝ} {ψ : H → EReal} {lam : ℝ} {x : H} {a : EReal} :
    a ≤ forwardBackwardEnvelope f ψ lam x ↔
      ∀ z : H, a ≤ ((f x + ⟪gradient f x, z - x⟫ + ‖z - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ z :=
  le_iInf_iff

private lemma coe_add_iInf_eq_iInf {ι : Type*} (a : ℝ) (g : ι → EReal) :
    (a : EReal) + ⨅ i, g i = ⨅ i, ((a : EReal) + g i) := by
  have h := (EReal.iInf_sub_coe g (-a)).symm
  simp only [sub_eq_add_neg, EReal.coe_neg, neg_neg] at h
  simpa only [add_comm] using h

/-- Exact representation of `forwardBackwardEnvelope` via `highOrderMoreauEnv`:
`φ_λ(x) = f(x) - (λ / 2) ‖∇f(x)‖² + e_λ^2 ψ(x - λ ∇f(x))`. -/
theorem forwardBackwardEnvelope_eq_add_highOrderMoreauEnv (f : H → ℝ) (ψ : H → EReal)
    {lam : ℝ} (hlam : lam ≠ 0) (x : H) :
    forwardBackwardEnvelope f ψ lam x =
      ((f x - lam / 2 * ‖gradient f x‖ ^ 2 : ℝ) : EReal) +
        highOrderMoreauEnv ψ 2 lam (x - lam • gradient f x) := by
  rw [forwardBackwardEnvelope_eq_iInf, highOrderMoreauEnv_eq_iInf, coe_add_iInf_eq_iInf]
  refine iInf_congr fun z ↦ ?_
  rw [highOrderProxObj_apply, ← add_assoc,
    add_comm ((f x - lam / 2 * ‖gradient f x‖ ^ 2 : ℝ) : EReal) (ψ z),
    add_comm _ (ψ z), add_assoc (ψ z), ← EReal.coe_add]
  congr 2
  have hnorm : ‖(x - lam • gradient f x) - z‖ ^ (2 : ℝ) =
      ‖z - x‖ ^ 2 + 2 * lam * ⟪gradient f x, z - x⟫ + lam ^ 2 * ‖gradient f x‖ ^ 2 := by
    rw [Real.rpow_two, show (x - lam • gradient f x) - z = -(z - x + lam • gradient f x) by abel,
      norm_neg, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_comm]
    ring
  rw [hnorm]
  change _ = _ + _ / ((2 : ℝ) * lam)
  field_simp [hlam]
  ring

/-- Real-valued representation of `forwardBackwardEnvelope` via `asplundFun`:
`φ_λ(x) = f(x) + ‖x‖² / (2λ) - ⟨∇f(x), x⟩ - A_λ ψ(x - λ ∇f(x))`. -/
theorem toReal_forwardBackwardEnvelope_eq (f : H → ℝ) {ψ : H → EReal} (hψ : IsProperPotential ψ)
    {lam : ℝ} (hlam : 0 < lam) (hlam_lt : ENNReal.ofReal lam < highOrderProxThreshold ψ 2)
    (x : H) :
    (forwardBackwardEnvelope f ψ lam x).toReal =
      f x + ‖x‖ ^ 2 / (2 * lam) - ⟪gradient f x, x⟫ -
        (asplundFun ψ lam (x - lam • gradient f x)).toReal := by
  let y : H := x - lam • gradient f x
  have hbot_e := highOrderMoreauEnv_two_ne_bot hψ hlam hlam_lt y
  have htop_e := highOrderMoreauEnv_ne_top hψ 2 lam y
  rw [forwardBackwardEnvelope_eq_add_highOrderMoreauEnv f ψ hlam.ne' x]
  conv_lhs => rw [← EReal.coe_toReal htop_e hbot_e, ← EReal.coe_add, EReal.toReal_coe]
  rw [toReal_highOrderMoreauEnv_eq_sub_toReal_asplundFun hψ hlam hlam_lt y]
  have hnorm : ‖y‖ ^ 2 = ‖x‖ ^ 2 - 2 * lam * ⟪gradient f x, x⟫ + lam ^ 2 * ‖gradient f x‖ ^ 2 := by
    dsimp only [y]
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hlam.le, mul_pow,
      real_inner_comm]
    ring
  rw [hnorm]
  field_simp [hlam.ne']
  ring

/-- **Global infimum preservation** (`Remark 7.2` / `rem:infimum`):
whenever `TauCeti.HasLipschitzGrad L_f f (gradient f)`, `0 < lam`, and `L_f * lam < 1`,
`⨅ x, forwardBackwardEnvelope f ψ lam x = ⨅ x, (f x + ψ x)`. -/
theorem iInf_forwardBackwardEnvelope_eq {L_f lam : ℝ} {f : H → ℝ} (ψ : H → EReal)
    (hL : TauCeti.HasLipschitzGrad L_f f (gradient f)) (hlam : 0 < lam) (hLlam : L_f * lam < 1) :
    (⨅ x : H, forwardBackwardEnvelope f ψ lam x) = ⨅ x : H, ((f x : EReal) + ψ x) := by
  refine le_antisymm ?_ ?_
  · refine iInf_mono fun x ↦ ?_
    simpa only [sub_self, inner_zero_right, add_zero, norm_zero, zero_pow two_ne_zero, zero_div]
      using forwardBackwardEnvelope_le f ψ lam x x
  · refine le_iInf fun x ↦ le_forwardBackwardEnvelope_iff.2 fun z ↦ ?_
    refine (iInf_le (fun w : H ↦ (f w : EReal) + ψ w) z).trans ?_
    refine add_le_add_left ?_ (ψ z)
    rw [EReal.coe_le_coe_iff]
    have hsand := (abs_le.1 (hL.abs_sub_sub_inner_le x z)).2
    have hcoef : 0 ≤ 1 / (2 * lam) - L_f / 2 := by
      have h1 : 1 - L_f * lam > 0 := sub_pos.2 hLlam
      have h2 : 1 / (2 * lam) - L_f / 2 = (1 - L_f * lam) / (2 * lam) := by
        field_simp [hlam.ne']
      rw [h2]
      exact div_nonneg h1.le (by positivity)
    have hnonneg : 0 ≤ ‖z - x‖ ^ 2 / (2 * lam) - L_f / 2 * ‖z - x‖ ^ 2 := by
      have hrew : ‖z - x‖ ^ 2 / (2 * lam) - L_f / 2 * ‖z - x‖ ^ 2 =
          (1 / (2 * lam) - L_f / 2) * ‖z - x‖ ^ 2 := by ring
      rw [hrew]
      exact mul_nonneg hcoef (sq_nonneg ‖z - x‖)
    linarith

end ForwardBackwardEnvelope

/-! ### Counterexamples and `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Non-Lipschitz gradient counterexample to infimum preservation** (`Remark 7.2`,
`rem:infimum`): for `f(x) = x ^ 4 / 4` and `ψ ≡ 0` on `ℝ`, `⨅ x, (f x + ψ x) = 0` whereas
`⨅ x, forwardBackwardEnvelope f ψ lam x = ⊥` for every `lam > 0`. -/
theorem not_iInf_forwardBackwardEnvelope_eq_quartic {lam : ℝ} (hlam : 0 < lam) :
    let f : ℝ → ℝ := fun x ↦ x ^ 4 / 4
    let ψ : ℝ → EReal := 0
    (⨅ x : ℝ, forwardBackwardEnvelope f ψ lam x) = ⊥ ∧
      (⨅ x : ℝ, ((f x : EReal) + ψ x)) = 0 ∧
      (⨅ x : ℝ, forwardBackwardEnvelope f ψ lam x) ≠ ⨅ x : ℝ, ((f x : EReal) + ψ x) := by
  let f : ℝ → ℝ := fun x ↦ x ^ 4 / 4
  let ψ : ℝ → EReal := 0
  have hgrad : ∀ x : ℝ, gradient f x = x ^ 3 := fun x ↦ by
    have hd : HasDerivAt f (x ^ 3) x := by
      simpa [f] using (hasDerivAt_pow 4 x).div_const 4 |>.congr_deriv (by ring)
    have hfd : HasFDerivAt f (InnerProductSpace.toDual ℝ ℝ (x ^ 3)) x :=
      hd.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun y ↦ by simp)
    exact (hasGradientAt_iff_hasFDerivAt.2 hfd).gradient
  have hinf_f : (⨅ x : ℝ, ((f x : EReal) + ψ x)) = 0 := by
    refine le_antisymm ?_ (le_iInf fun x ↦ ?_)
    · simpa [f, ψ] using iInf_le (fun w : ℝ ↦ (f w : EReal) + ψ w) 0
    · simp only [ψ, Pi.zero_apply, ← EReal.coe_zero, f]
      positivity
  have hinf_fbe : (⨅ x : ℝ, forwardBackwardEnvelope f ψ lam x) = ⊥ := by
    rw [iInf_eq_bot]
    intro b hb
    obtain ⟨r, hr⟩ : ∃ r : ℝ, (r : EReal) < b := by
      induction b with
      | bot => exact False.elim (not_lt_bot hb)
      | top => exact ⟨0, EReal.coe_lt_top 0⟩
      | coe s => exact ⟨s - 1, EReal.coe_lt_coe_iff.2 (by linarith)⟩
    have hlim : Tendsto (fun t : ℝ ↦ t ^ 4 / 4 - lam / 2 * t ^ 6) atTop atBot := by
      have hfactor : (fun t : ℝ ↦ t ^ 4 / 4 - lam / 2 * t ^ 6) =
          fun t : ℝ ↦ t ^ 4 * (1 / 4 - lam / 2 * t ^ 2) := by ext t; ring
      rw [hfactor]
      have h1 : Tendsto (fun t : ℝ ↦ t ^ 4) atTop atTop := tendsto_pow_atTop (by norm_num)
      have h2 : Tendsto (fun t : ℝ ↦ 1 / 4 - lam / 2 * t ^ 2) atTop atBot := by
        have hp : Tendsto (fun t : ℝ ↦ lam / 2 * t ^ 2) atTop atTop :=
          Tendsto.const_mul_atTop (half_pos hlam) (tendsto_pow_atTop (by norm_num))
        simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot (tendsto_neg_atBot_iff.2 hp)
      exact h1.atTop_mul_atBot₀ h2
    obtain ⟨x, hx⟩ := (hlim.eventually (eventually_lt_atBot r)).exists
    refine ⟨x, lt_of_le_of_lt ?_ (EReal.coe_lt_coe_iff.2 hx |>.trans hr)⟩
    have hle := forwardBackwardEnvelope_le f ψ lam x (x - lam * x ^ 3)
    rw [hgrad x] at hle
    have hval : ((f x + ⟪x ^ 3, (x - lam * x ^ 3) - x⟫ +
        ‖(x - lam * x ^ 3) - x‖ ^ 2 / (2 * lam) : ℝ) : EReal) + ψ (x - lam * x ^ 3) =
        ((x ^ 4 / 4 - lam / 2 * x ^ 6 : ℝ) : EReal) := by
      simp only [ψ, Pi.zero_apply, add_zero, f, RCLike.inner_apply, conj_trivial]
      congr 1
      rw [show (x - lam * x ^ 3) - x = -(lam * x ^ 3) by ring, norm_neg, Real.norm_eq_abs, sq_abs]
      field_simp [hlam.ne']; ring
    exact hval ▸ hle
  refine ⟨hinf_fbe, hinf_f, ?_⟩
  rw [hinf_fbe, hinf_f]
  exact EReal.bot_ne_coe 0

/-- Exact formula for `asplundFun (charIndicator (Metric.sphere 0 1)) lam x` on any nontrivial
real inner product space `H` (in particular on `EuclideanSpace ℝ (Fin 2)`):
`A_λ(δ_{S})(x) = (2 ‖x‖ - 1) / (2 λ)`. -/
theorem asplundFun_charIndicator_sphere {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Nontrivial H] {lam : ℝ} (hlam : 0 < lam) (x : H) :
    asplundFun (charIndicator (Metric.sphere (0 : H) 1)) lam x =
      (((2 * ‖x‖ - 1) / (2 * lam) : ℝ) : EReal) := by
  let S : Set H := Metric.sphere (0 : H) 1
  obtain ⟨u, hu⟩ := exists_ne (0 : H)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu
  have hS_ne : S.Nonempty := ⟨‖u‖⁻¹ • u, by
    simp [S, norm_smul, inv_mul_cancel₀ hu_pos.ne']⟩
  have hprop : IsProperPotential (charIndicator S) :=
    ⟨charIndicator_ne_bot S, let ⟨z₀, hz₀⟩ := hS_ne; ⟨z₀, by simp [hz₀]⟩⟩
  have hthresh : ENNReal.ofReal lam < highOrderProxThreshold (charIndicator S) 2 := by
    rw [highOrderProxThreshold_charIndicator]; exact ENNReal.ofReal_lt_top
  have hdist : Metric.infDist x S = |‖x‖ - 1| := by
    refine le_antisymm ?_ (Metric.le_infDist hS_ne |>.2 fun y hy ↦ ?_)
    · by_cases hx : x = 0
      · obtain ⟨y₀, hy₀⟩ := hS_ne
        have hy₀_norm : dist x y₀ = 1 := by
          simpa [S, hx, Metric.mem_sphere, dist_comm] using hy₀
        simpa [hx] using (Metric.infDist_le_dist_of_mem (x := x) hy₀).trans_eq hy₀_norm
      · have hx_pos : 0 < ‖x‖ := norm_pos_iff.2 hx
        let y₀ : H := ‖x‖⁻¹ • x
        have hy₀ : y₀ ∈ S := by
          simp [S, y₀, norm_smul, inv_mul_cancel₀ hx_pos.ne']
        have hd : dist x y₀ = |‖x‖ - 1| := by
          rw [dist_eq_norm, show x - y₀ = (1 - ‖x‖⁻¹) • x by
              dsimp only [y₀]; rw [sub_smul, one_smul],
            norm_smul, Real.norm_eq_abs]
          conv_lhs => rhs; rw [← abs_of_pos hx_pos]
          rw [← abs_mul, sub_mul, one_mul, inv_mul_cancel₀ hx_pos.ne']
        exact hd ▸ Metric.infDist_le_dist_of_mem hy₀
    · rw [Metric.mem_sphere, dist_zero_right] at hy
      rw [dist_eq_norm, ← hy]
      exact abs_norm_sub_norm_le x y
  have hbot := asplundFun_ne_bot hprop lam x
  have htop := asplundFun_ne_top hprop hlam hthresh x
  rw [← EReal.coe_toReal htop hbot,
    toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv hprop hlam hthresh x,
    toReal_highOrderMoreauEnv_charIndicator hS_ne hlam x, hdist, sq_abs]
  congr 1; ring

/-- Specialization of `asplundFun_charIndicator_sphere` to `EuclideanSpace ℝ (Fin 2)` (`S¹`). -/
theorem asplundFun_charIndicator_sphere_two {lam : ℝ} (hlam : 0 < lam)
    (x : EuclideanSpace ℝ (Fin 2)) :
    asplundFun (charIndicator (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)) lam x =
      (((2 * ‖x‖ - 1) / (2 * lam) : ℝ) : EReal) :=
  asplundFun_charIndicator_sphere hlam x

/-- **Nonconvexity of `h` in Example 5.4** on `EuclideanSpace ℝ (Fin 2)`:
for `Q = !![0, -1; -1, 0]`, `C = S¹`, and any `lam > 0`, the second DC component
`h(x) = -2 x₀ x₁ + A_λ(δ_{S¹})(x₀ + λ x₁, λ x₀ + x₁)` satisfies
`h(-1/2, -1/2) - (1/2) h(-1, -1) - (1/2) h(0, 0) = 1/2`, refuting convexity on `ℝ²`. -/
theorem not_convexOn_example_quad_sphere {lam : ℝ} (hlam : 0 < lam) :
    let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
    let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun x ↦ !₂[x 0 + lam * x 1, lam * x 0 + x 1]
    let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ -2 * x 0 * x 1 + (asplundFun (charIndicator S) lam (T x)).toReal
    (h !₂[-1 / 2, -1 / 2] - (1 / 2 : ℝ) * h !₂[-1, -1] - (1 / 2 : ℝ) * h 0 = 1 / 2) ∧
      ¬ ConvexOn ℝ Set.univ h := by
  let S : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ !₂[x 0 + lam * x 1, lam * x 0 + x 1]
  let h : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun x ↦ -2 * x 0 * x 1 + (asplundFun (charIndicator S) lam (T x)).toReal
  have hnorm_half : ‖T !₂[-1 / 2, -1 / 2]‖ = (1 / 2 : ℝ) * ‖T !₂[-1, -1]‖ := by
    have hsmul : T !₂[-1 / 2, -1 / 2] = (1 / 2 : ℝ) • T !₂[-1, -1] := by
      ext i; fin_cases i <;> simp [T] <;> ring
    rw [hsmul, norm_smul, Real.norm_of_nonneg (by norm_num)]
  have hT0 : T 0 = 0 := by
    ext i; fin_cases i <;> simp [T]
  have heval : h !₂[-1 / 2, -1 / 2] - (1 / 2 : ℝ) * h !₂[-1, -1] - (1 / 2 : ℝ) * h 0 = 1 / 2 := by
    simp only [h, S, asplundFun_charIndicator_sphere_two hlam, EReal.toReal_coe, hT0, norm_zero,
      hnorm_half]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, PiLp.zero_apply]
    field_simp [hlam.ne']
    ring
  refine ⟨heval, fun hconv ↦ ?_⟩
  have hmid : !₂[(-1 / 2 : ℝ), -1 / 2] =
      (1 / 2 : ℝ) • !₂[(-1 : ℝ), -1] + (1 / 2 : ℝ) • (0 : EuclideanSpace ℝ (Fin 2)) := by
    ext i; fin_cases i <;> norm_num
  have hineq := hconv.2 (mem_univ !₂[-1, -1]) (mem_univ (0 : EuclideanSpace ℝ (Fin 2)))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hmid] at hineq
  simp only [smul_eq_mul] at hineq
  linarith

/-- `[Nontrivial]` witness on `ℝ`: exact formula and subdifferential evaluation for
`asplundFun (charIndicator (Set.Ici 0)) 1`. -/
theorem exists_nontrivial_asplundFun_real_Ici :
    let ψ := charIndicator (Set.Ici (0 : ℝ))
    (asplundFun ψ 1 (-1)).toReal = 0 ∧ (asplundFun ψ 1 2).toReal = 2 ∧
      (-1 : ℝ) ∉ highOrderProxOp ψ 2 1 (-1) ∧ (0 : ℝ) ∈ highOrderProxOp ψ 2 1 (-1) := by
  let ψ := charIndicator (Set.Ici (0 : ℝ))
  have hC_ne : (Set.Ici (0 : ℝ)).Nonempty := ⟨0, Set.mem_Ici.2 le_rfl⟩
  have hprop : IsProperPotential ψ := ⟨charIndicator_ne_bot _, 0, by simp [ψ]⟩
  have hthresh : ENNReal.ofReal 1 < highOrderProxThreshold ψ 2 := by
    rw [highOrderProxThreshold_charIndicator]; exact ENNReal.ofReal_lt_top
  have hd_neg : Metric.infDist (-1 : ℝ) (Set.Ici 0) = 1 := by
    refine le_antisymm ?_ (Metric.le_infDist hC_ne |>.2 fun y hy ↦ ?_)
    · simpa [Real.dist_eq] using
        Metric.infDist_le_dist_of_mem (x := (-1 : ℝ)) (s := Set.Ici (0 : ℝ)) (Set.mem_Ici.2 le_rfl)
    · rw [Real.dist_eq, abs_of_nonpos (by linarith [Set.mem_Ici.1 hy])]; linarith [Set.mem_Ici.1 hy]
  have hd_pos : Metric.infDist (2 : ℝ) (Set.Ici 0) = 0 :=
    Metric.infDist_zero_of_mem (Set.mem_Ici.2 (by norm_num))
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv hprop zero_lt_one hthresh (-1),
      toReal_highOrderMoreauEnv_charIndicator hC_ne zero_lt_one (-1), hd_neg]
    norm_num
  · rw [toReal_asplundFun_eq_sub_toReal_highOrderMoreauEnv hprop zero_lt_one hthresh 2,
      toReal_highOrderMoreauEnv_charIndicator hC_ne zero_lt_one 2, hd_pos]
    norm_num
  · rw [highOrderProxOp_charIndicator hC_ne zero_lt_one (-1)]
    rintro ⟨hmem, _⟩; simp at hmem; linarith
  · rw [highOrderProxOp_charIndicator hC_ne zero_lt_one (-1)]
    refine ⟨Set.mem_Ici.2 le_rfl, ?_⟩
    rw [hd_neg, Real.dist_eq]; norm_num

end Witnesses

end VariationalAnalysis
