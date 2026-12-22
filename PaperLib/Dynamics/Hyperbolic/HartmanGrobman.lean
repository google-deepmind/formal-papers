module

public import PaperLib.Dynamics.Hyperbolic.Splitting
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Operator.NNNorm

/-!
# Moser's Homotopy Method, Global Hartman–Grobman Linearization, and Lipschitz Shadowing
This module develops Moser's functional-analytic homotopy method for globally small Lipschitz
perturbations of hyperbolic continuous linear automorphisms on real Banach spaces: bi-Lipschitz
homeomorphism inversion of small perturbations, continuous linear inversion of the cohomological
operator `w ↦ w ∘ g - T ∘ w` on `E →ᵇ E` along any homeomorphism `g : E ≃ₜ E`, unique bounded
continuous semiconjugacies, Moser's topological conjugacy between Lipschitz perturbations, the
global Hartman–Grobman linearization theorem, preservation of metric two-sided expansivity under
bounded-displacement conjugacies, quantitative bi-infinite Lipschitz shadowing, and `[Nontrivial]`
nonlinear linearization and non-hyperbolic failure witnesses.

## Main declarations
- `Dynamics.perturbedHyperbolicMap`, `Dynamics.coboundaryInvFun`: perturbed hyperbolic maps
  `x ↦ T x + φ x` and pointwise forward/backward coboundary inverse series along `g : E ≃ₜ E`.
- `Dynamics.perturbedHyperbolicHomeomorph`, `Dynamics.coboundaryInvCLM`,
  `Dynamics.coboundaryDiffCLM`, `Dynamics.coboundaryInvCLE`: bi-Lipschitz homeomorphism of small
  Lipschitz perturbations and two-sided continuous linear coboundary inversion on `E →ᵇ E`.
- `Dynamics.moserSemiconjDisp`, `Dynamics.moserConjDisp`, `Dynamics.moserConjHomeomorph`,
  `Dynamics.hartmanGrobmanDisp`, `Dynamics.hartmanGrobmanHomeomorph`,
  `Dynamics.eq_of_forall_dist_zpow_perturbedHyperbolicHomeomorph_le`,
  `Dynamics.exists_lt_dist_zpow_perturbedHyperbolicHomeomorph`: Moser structural stability, global
  Hartman–Grobman linearization, and inherited metric two-sided expansivity.
- `Dynamics.lipschitzShadowingOrbit`, `Dynamics.existsUnique_lipschitzShadowingOrbit`,
  `Dynamics.norm_lipschitzShadowingOrbit_sub_le`: unique bi-infinite shadowing orbits and sharp
  Lipschitz shadowing constant `C * (1 + lam) / ((1 - lam) * (1 - κ)) * δ`.
- `Dynamics.exists_nontrivial_hartmanGrobman_linearization`,
  `Dynamics.not_exists_semiconj_add_const_of_ne_zero`: `[Nontrivial]` positive nonlinear and
  negative non-hyperbolic witnesses.

## References

* Shamanth Sreekanth, *Contraction Mapping: Case Studies*, arXiv:2512.01050 (2025) (source
  licensed under CC0 1.0).
-/

@[expose] public section

open Function Set Filter
open scoped BoundedContinuousFunction NNReal Topology

namespace Dynamics
section IterateHelpers
variable {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
private lemma homeo_zpow_zero_apply (g : X ≃ₜ X) (x : X) : (g ^ (0 : ℤ)) x = x := rfl

private lemma homeo_zpow_add_apply (g : X ≃ₜ X) (m n : ℤ) (x : X) :
    (g ^ (m + n)) x = (g ^ m) ((g ^ n) x) := by rw [zpow_add, Homeomorph.mul_apply]

private lemma homeo_zpow_one_apply (g : X ≃ₜ X) (x : X) : (g ^ (1 : ℤ)) x = g x := by rw [zpow_one]

private lemma homeo_zpow_neg_one_apply (g : X ≃ₜ X) (x : X) : (g ^ (-1 : ℤ)) x = g.symm x := by
  rw [zpow_neg_one]; rfl

private lemma homeo_semiconj_symm {Y : Type*} [TopologicalSpace Y] {e : X ≃ₜ Y}
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Semiconj e f g) : Semiconj e f.symm g.symm := fun x ↦
  g.injective (by rw [g.apply_symm_apply, ← hconj, f.apply_symm_apply])

private lemma homeo_semiconj_zpow {Y : Type*} [TopologicalSpace Y] {e : X ≃ₜ Y}
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (hconj : Semiconj e f g) (n : ℤ) :
    Semiconj e ⇑(f ^ n) ⇑(g ^ n) := fun x ↦ by
  induction n with
  | zero => simp only [homeo_zpow_zero_apply]
  | succ k ih =>
    rw [add_comm, homeo_zpow_add_apply, homeo_zpow_add_apply, homeo_zpow_one_apply,
      homeo_zpow_one_apply]; exact (hconj _).trans (congrArg g ih)
  | pred k ih =>
    rw [sub_eq_add_neg, add_comm, homeo_zpow_add_apply, homeo_zpow_add_apply,
      homeo_zpow_neg_one_apply, homeo_zpow_neg_one_apply]
    exact (homeo_semiconj_symm hconj _).trans (congrArg g.symm ih)

private lemma cle_zpow_apply_of_semiconj {T : E ≃L[ℝ] E} {g : E ≃ₜ E} {w : E → E}
    (hw : ∀ x : E, w (g x) = T (w x)) (n : ℤ) (x : E) : (T ^ n) (w x) = w ((g ^ n) x) := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one]
    change T ((T ^ (k : ℤ)) (w x)) = _
    rw [ih, ← hw, ← homeo_zpow_one_apply g, ← homeo_zpow_add_apply]
  | pred k ih =>
    have hsymm : ∀ y : E, T.symm (w y) = w (g.symm y) := fun y ↦
      T.injective (by rw [T.apply_symm_apply, ← hw (g.symm y), g.apply_symm_apply])
    rw [sub_eq_add_neg, add_comm, zpow_add, zpow_neg_one]
    change T.symm ((T ^ (-(k : ℤ))) (w x)) = _
    rw [ih, hsymm, ← homeo_zpow_neg_one_apply g, ← homeo_zpow_add_apply]

lemma dichotomy_factor_nonneg {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
    (h : HasDiscreteDichotomyWith T P C lam) : 0 ≤ C * (1 + lam) / (1 - lam) :=
  div_nonneg (mul_nonneg (by linarith [h.one_le_const]) (by linarith [h.rate_pos]))
    (sub_nonneg.mpr h.rate_lt_one.le)

private lemma apriori_norm_fixedPoint_norm_le {F : Type*} [NormedAddCommGroup F] [CompleteSpace F]
    {C lam : ℝ} {L : ℝ≥0} {Φ : F → F} {hκ0 : 0 ≤ C * (1 + lam) / (1 - lam) * (L : ℝ)}
    (hc : ContractingWith ⟨C * (1 + lam) / (1 - lam) * (L : ℝ), hκ0⟩ Φ) {M : ℝ}
    (h0 : ‖Φ 0‖ ≤ C * (1 + lam) / (1 - lam) * M) :
    ‖hc.fixedPoint Φ‖ ≤
      C * (1 + lam) / ((1 - lam) * (1 - C * (1 + lam) / (1 - lam) * (L : ℝ))) * M := by
  have h1K : 0 < 1 - C * (1 + lam) / (1 - lam) * (L : ℝ) := sub_pos.mpr (by exact_mod_cast hc.1)
  have hap := hc.apriori_dist_iterate_fixedPoint_le 0 0
  simp only [Function.iterate_zero, id_eq, dist_zero_left, pow_zero, mul_one] at hap
  refine (hap.trans (div_le_div_of_nonneg_right h0 h1K.le)).trans_eq ?_
  change (C * (1 + lam) / (1 - lam) * M) / (1 - C * (1 + lam) / (1 - lam) * (L : ℝ)) = _
  rw [div_mul_eq_mul_div, div_div, mul_div_right_comm]

private lemma contractingWith_comp_clm_of_dist_le {F G : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] {R : F →L[ℝ] G} {M : ℝ}
    (hM0 : 0 ≤ M) (hR : ∀ u : F, ‖R u‖ ≤ M * ‖u‖) {Ψ : G → F} {L : ℝ≥0}
    (hΨ : ∀ w₁ w₂ : G, dist (Ψ w₁) (Ψ w₂) ≤ (L : ℝ) * dist w₁ w₂) (hκ : M * (L : ℝ) < 1) :
    ContractingWith ⟨M * (L : ℝ), mul_nonneg hM0 L.coe_nonneg⟩ (fun w ↦ R (Ψ w)) := by
  let κ : ℝ≥0 := ⟨M * (L : ℝ), mul_nonneg hM0 L.coe_nonneg⟩
  refine ⟨NNReal.coe_lt_coe.mp hκ, lipschitzWith_iff_dist_le_mul.mpr fun w₁ w₂ ↦ ?_⟩
  have hκ_coe : (κ : ℝ) = M * (L : ℝ) := rfl
  rw [hκ_coe, dist_eq_norm, ← map_sub]
  exact (hR _).trans ((mul_le_mul_of_nonneg_left
    (by simpa only [dist_eq_norm] using hΨ w₁ w₂) hM0).trans_eq (mul_assoc _ _ _).symm)
end IterateHelpers
/-! ### Section 1: Perturbed hyperbolic maps and bi-Lipschitz homeomorphism inversion -/
section PerturbedHomeomorph
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Perturbed hyperbolic map `f_{T, φ}(x) = T x + φ x` associated with `T : E ≃L[ℝ] E` and `φ`. -/
def perturbedHyperbolicMap (T : E ≃L[ℝ] E) (φ : E → E) (x : E) : E := T x + φ x

lemma perturbedHyperbolicMap_def (T : E ≃L[ℝ] E) (φ : E → E) :
    perturbedHyperbolicMap T φ = fun x ↦ T x + φ x := rfl

@[simp, grind =] lemma perturbedHyperbolicMap_apply (T : E ≃L[ℝ] E) (φ : E → E) (x : E) :
    perturbedHyperbolicMap T φ x = T x + φ x := rfl

@[simp] lemma perturbedHyperbolicMap_zero (T : E ≃L[ℝ] E) :
    perturbedHyperbolicMap T (0 : E → E) = ⇑T := funext fun x ↦ add_zero (T x)

/-- Pointwise hyperbolic coboundary inverse formula along `g : E ≃ₜ E` for `u : E →ᵇ E`. -/
noncomputable def coboundaryInvFun (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (g : E ≃ₜ E) (u : E →ᵇ E)
    (x : E) : E :=
  -(∑' k : ℕ, (T.symm ^ (k + 1)) (u ((g ^ (k : ℤ)) x) - P (u ((g ^ (k : ℤ)) x)))) +
    ∑' k : ℕ, (T ^ k) (P (u ((g ^ (-((k + 1 : ℕ) : ℤ))) x)))

lemma coboundaryInvFun_def (T : E ≃L[ℝ] E) (P : E →L[ℝ] E) (g : E ≃ₜ E) (u : E →ᵇ E) (x : E) :
    coboundaryInvFun T P g u x =
      -(∑' k : ℕ, (T.symm ^ (k + 1)) (u ((g ^ (k : ℤ)) x) - P (u ((g ^ (k : ℤ)) x)))) +
        ∑' k : ℕ, (T ^ k) (P (u ((g ^ (-((k + 1 : ℕ) : ℤ))) x))) := rfl

/-- If `φ : E → E` is `L`-Lipschitz, then `perturbedHyperbolicMap T φ` is `(‖T‖₊ + L)`-Lipschitz. -/
theorem lipschitzWith_perturbedHyperbolicMap (T : E ≃L[ℝ] E) {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) :
    LipschitzWith (‖(T : E →L[ℝ] E)‖₊ + L) (perturbedHyperbolicMap T φ) :=
  (T : E →L[ℝ] E).lipschitzWith.add hφ

/-- If `φ` is `L`-Lipschitz with `L * ‖T⁻¹‖ < 1`, then `perturbedHyperbolicMap T φ` is
`‖T⁻¹‖ / (1 - L * ‖T⁻¹‖)`-anti-Lipschitz. -/
theorem antilipschitzWith_perturbedHyperbolicMap (T : E ≃L[ℝ] E) {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) :
    AntilipschitzWith
      (Real.toNNReal (‖(T.symm : E →L[ℝ] E)‖ / (1 - (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖)))
      (perturbedHyperbolicMap T φ) := by
  set M : ℝ := ‖(T.symm : E →L[ℝ] E)‖
  have hden : 0 < 1 - (L : ℝ) * M := sub_pos.mpr hL
  refine AntilipschitzWith.of_le_mul_dist fun x₁ x₂ ↦ ?_
  rw [Real.coe_toNNReal _ (div_nonneg (norm_nonneg _) hden.le), dist_eq_norm, dist_eq_norm]
  have hsub : x₁ - x₂ = T.symm ((perturbedHyperbolicMap T φ x₁ - perturbedHyperbolicMap T φ x₂) -
      (φ x₁ - φ x₂)) := T.injective <| by
    rw [T.apply_symm_apply, map_sub, perturbedHyperbolicMap_apply, perturbedHyperbolicMap_apply]
    abel
  have hφ_le : ‖φ x₁ - φ x₂‖ ≤ (L : ℝ) * ‖x₁ - x₂‖ := by
    simpa only [dist_eq_norm] using hφ.dist_le_mul x₁ x₂
  have hnorm : ‖x₁ - x₂‖ ≤ M * ‖perturbedHyperbolicMap T φ x₁ - perturbedHyperbolicMap T φ x₂‖ +
      (L : ℝ) * M * ‖x₁ - x₂‖ := by
    calc
      ‖x₁ - x₂‖ ≤ M * ‖(perturbedHyperbolicMap T φ x₁ - perturbedHyperbolicMap T φ x₂) -
          (φ x₁ - φ x₂)‖ := by rw [hsub]; exact (T.symm : E →L[ℝ] E).le_opNorm _
      _ ≤ M * (‖perturbedHyperbolicMap T φ x₁ - perturbedHyperbolicMap T φ x₂‖ +
          (L : ℝ) * ‖x₁ - x₂‖) :=
        mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add le_rfl hφ_le))
          (norm_nonneg _)
      _ = M * ‖perturbedHyperbolicMap T φ x₁ - perturbedHyperbolicMap T φ x₂‖ +
          (L : ℝ) * M * ‖x₁ - x₂‖ := by ring
  exact (le_div_iff₀' hden).mpr (by linarith) |>.trans_eq (div_mul_eq_mul_div _ _ _).symm
section CompletePerturbed
variable [CompleteSpace E] (T : E ≃L[ℝ] E)
/-- On a real Banach space `E`, if `φ` is `L`-Lipschitz with `L * ‖T⁻¹‖ < 1`, then
`perturbedHyperbolicMap T φ` is bijective. -/
theorem bijective_perturbedHyperbolicMap {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) : Bijective (perturbedHyperbolicMap T φ) := by
  refine ⟨(antilipschitzWith_perturbedHyperbolicMap T hφ hL).injective, fun y ↦ ?_⟩
  let K : ℝ≥0 := ⟨(L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖, by positivity⟩
  let Φ : E → E := fun x ↦ T.symm (y - φ x)
  have hΦ : ContractingWith K Φ :=
    ⟨NNReal.coe_lt_coe.mp hL, lipschitzWith_iff_dist_le_mul.mpr fun x₁ x₂ ↦ by
      dsimp only [Φ, K]; rw [dist_eq_norm, dist_eq_norm, ← map_sub, sub_sub_sub_cancel_left]
      have hφ_le : ‖φ x₂ - φ x₁‖ ≤ (L : ℝ) * ‖x₁ - x₂‖ := by
        rw [norm_sub_rev]; simpa only [dist_eq_norm] using hφ.dist_le_mul x₁ x₂
      rw [show (K : ℝ) = (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ from rfl]
      exact ((T.symm : E →L[ℝ] E).le_opNorm _).trans
        ((mul_le_mul_of_nonneg_left hφ_le (norm_nonneg _)).trans_eq (by ring))⟩
  have hfp : T.symm (y - φ (hΦ.fixedPoint Φ)) = hΦ.fixedPoint Φ := hΦ.fixedPoint_isFixedPt
  have hx : y - φ (hΦ.fixedPoint Φ) = T (hΦ.fixedPoint Φ) := by simpa using congrArg T hfp
  exact ⟨hΦ.fixedPoint Φ, by rw [perturbedHyperbolicMap_apply, ← hx, sub_add_cancel]⟩

lemma lipschitzWith_inv_ofBijective_perturbedHyperbolicMap {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) :
    LipschitzWith
      (Real.toNNReal (‖(T.symm : E →L[ℝ] E)‖ / (1 - (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖)))
      (Equiv.ofBijective (perturbedHyperbolicMap T φ)
        (bijective_perturbedHyperbolicMap T hφ hL)).symm := by
  let e := Equiv.ofBijective (perturbedHyperbolicMap T φ) (bijective_perturbedHyperbolicMap T hφ hL)
  refine lipschitzWith_iff_dist_le_mul.mpr fun y₁ y₂ ↦ ?_
  simpa only [show perturbedHyperbolicMap T φ (e.symm y₁) = y₁ from e.apply_symm_apply y₁,
    show perturbedHyperbolicMap T φ (e.symm y₂) = y₂ from e.apply_symm_apply y₂] using
    (antilipschitzWith_perturbedHyperbolicMap T hφ hL).le_mul_dist (e.symm y₁) (e.symm y₂)

/-- Bi-Lipschitz homeomorphism `E ≃ₜ E` induced by `perturbedHyperbolicMap T φ` when `φ` is
`L`-Lipschitz with `L * ‖T⁻¹‖ < 1` on a real Banach space `E`. -/
noncomputable def perturbedHyperbolicHomeomorph {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) : E ≃ₜ E where
  toEquiv := Equiv.ofBijective (perturbedHyperbolicMap T φ)
    (bijective_perturbedHyperbolicMap T hφ hL)
  continuous_toFun := (lipschitzWith_perturbedHyperbolicMap T hφ).continuous
  continuous_invFun := (lipschitzWith_inv_ofBijective_perturbedHyperbolicMap T hφ hL).continuous

lemma perturbedHyperbolicHomeomorph_def {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) :
    ⇑(perturbedHyperbolicHomeomorph T hφ hL) = perturbedHyperbolicMap T φ := rfl

@[simp, grind =] lemma perturbedHyperbolicHomeomorph_apply {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) (x : E) :
    perturbedHyperbolicHomeomorph T hφ hL x = T x + φ x := rfl

@[simp] lemma perturbedHyperbolicHomeomorph_symm_apply_self {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) (x : E) :
    (perturbedHyperbolicHomeomorph T hφ hL).symm (T x + φ x) = x :=
  (perturbedHyperbolicHomeomorph T hφ hL).symm_apply_apply x

@[simp] lemma apply_perturbedHyperbolicHomeomorph_symm {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) (y : E) :
    T ((perturbedHyperbolicHomeomorph T hφ hL).symm y) +
      φ ((perturbedHyperbolicHomeomorph T hφ hL).symm y) = y :=
  (perturbedHyperbolicHomeomorph T hφ hL).apply_symm_apply y

/-- `(perturbedHyperbolicHomeomorph T hφ hL).symm` is `‖T⁻¹‖ / (1 - L * ‖T⁻¹‖)`-Lipschitz. -/
theorem lipschitzWith_perturbedHyperbolicHomeomorph_symm {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) :
    LipschitzWith
      (Real.toNNReal (‖(T.symm : E →L[ℝ] E)‖ / (1 - (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖)))
      (perturbedHyperbolicHomeomorph T hφ hL).symm :=
  lipschitzWith_inv_ofBijective_perturbedHyperbolicMap T hφ hL

/-- When `φ : E →ᵇ E` is bounded, `(perturbedHyperbolicHomeomorph T hφ hL).symm` differs from
`T.symm` by at most `‖T⁻¹‖ * ‖φ‖` uniformly on `E`. -/
theorem norm_perturbedHyperbolicHomeomorph_symm_sub_le {φ : E →ᵇ E} {L : ℝ≥0}
    (hφ : LipschitzWith L ⇑φ) (hL : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1) (y : E) :
    ‖(perturbedHyperbolicHomeomorph T hφ hL).symm y - T.symm y‖ ≤
      ‖(T.symm : E →L[ℝ] E)‖ * ‖φ‖ := by
  set x : E := (perturbedHyperbolicHomeomorph T hφ hL).symm y
  rw [show x - T.symm y = -T.symm (φ x) from T.injective (by
    rw [map_sub, map_neg, T.apply_symm_apply, T.apply_symm_apply,
      ← apply_perturbedHyperbolicHomeomorph_symm T hφ hL y]; abel), norm_neg]
  exact ((T.symm : E →L[ℝ] E).le_opNorm (φ x)).trans
    (mul_le_mul_of_nonneg_left (φ.norm_coe_le_norm x) (norm_nonneg _))
end CompletePerturbed
end PerturbedHomeomorph
/-! ### Section 2: Hyperbolic coboundary inversion along a homeomorphism on `E →ᵇ E` -/
section CoboundaryInversion
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma eval_tsum_eq {f : ℕ → E →ᵇ E} (hf : Summable f) (x : E) :
    (∑' k : ℕ, f k) x = ∑' k : ℕ, f k x := by
  simpa only [BoundedContinuousFunction.evalCLM_apply, Function.comp_apply] using
    (hf.hasSum.map (BoundedContinuousFunction.evalCLM ℝ x)
      (BoundedContinuousFunction.evalCLM ℝ x).continuous).tsum_eq.symm

/-- Bounded continuous coboundary difference operator `w ↦ (x ↦ w (g x) - T (w x))` on `E →ᵇ E`. -/
noncomputable def coboundaryDiffCLM (T : E ≃L[ℝ] E) (g : E ≃ₜ E) : (E →ᵇ E) →L[ℝ] (E →ᵇ E) :=
  have hbd : ∀ (w : E →ᵇ E) (x : E), ‖w (g x) - T (w x)‖ ≤ (1 + ‖(T : E →L[ℝ] E)‖) * ‖w‖ :=
    fun w x ↦ (norm_sub_le _ _).trans <|
      (add_le_add (w.norm_coe_le_norm (g x)) ((T : E →L[ℝ] E).le_opNorm (w x))).trans <|
      (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (w.norm_coe_le_norm x) (norm_nonneg _))).trans_eq (by ring)
  LinearMap.mkContinuous
    { toFun := fun w ↦ BoundedContinuousFunction.ofNormedAddCommGroup
        (fun x : E ↦ w (g x) - T (w x))
        ((w.continuous.comp g.continuous).sub ((T : E →L[ℝ] E).continuous.comp w.continuous))
        ((1 + ‖(T : E →L[ℝ] E)‖) * ‖w‖) (hbd w)
      map_add' := fun _ _ ↦ by ext x; simp; abel
      map_smul' := fun _ _ ↦ by ext x; simp [smul_sub] }
    (1 + ‖(T : E →L[ℝ] E)‖) fun w ↦ (BoundedContinuousFunction.norm_le (by positivity)).mpr (hbd w)

@[simp, grind =] lemma coboundaryDiffCLM_apply (T : E ≃L[ℝ] E) (g : E ≃ₜ E) (w : E →ᵇ E) (x : E) :
    coboundaryDiffCLM T g w x = w (g x) - T (w x) := rfl
section DichotomyCoboundary
variable {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
/-- Bounded continuous `k`-th unstable summand in `Dynamics.coboundaryInvFun`. -/
noncomputable def coboundaryUnstableTerm (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) (k : ℕ) : E →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E ↦ (T.symm ^ (k + 1)) (u ((g ^ (k : ℤ)) x) - P (u ((g ^ (k : ℤ)) x))))
    (((T.symm ^ (k + 1) : E ≃L[ℝ] E).continuous).comp
      ((u.continuous.comp (g ^ (k : ℤ)).continuous).sub
        (P.continuous.comp (u.continuous.comp (g ^ (k : ℤ)).continuous))))
    (C * lam * ‖u‖ * lam ^ k) fun x ↦
    ((h.norm_symm_pow_sub_proj_le (k + 1) _).trans (mul_le_mul_of_nonneg_left
      (u.norm_coe_le_norm ((g ^ (k : ℤ)) x))
      (mul_nonneg (by linarith [h.one_le_const]) (pow_nonneg h.rate_pos.le (k + 1))))).trans_eq
      (by rw [pow_succ]; ring)

@[simp, grind =] lemma coboundaryUnstableTerm_apply (h : HasDiscreteDichotomyWith T P C lam)
    (g : E ≃ₜ E) (u : E →ᵇ E) (k : ℕ) (x : E) :
    coboundaryUnstableTerm h g u k x =
      (T.symm ^ (k + 1)) (u ((g ^ (k : ℤ)) x) - P (u ((g ^ (k : ℤ)) x))) := rfl

/-- Bounded continuous `k`-th stable summand in `Dynamics.coboundaryInvFun`. -/
noncomputable def coboundaryStableTerm (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) (k : ℕ) : E →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E ↦ (T ^ k) (P (u ((g ^ (-((k + 1 : ℕ) : ℤ))) x))))
    (((T ^ k : E ≃L[ℝ] E).continuous).comp
      (P.continuous.comp (u.continuous.comp (g ^ (-((k + 1 : ℕ) : ℤ))).continuous)))
    (C * ‖u‖ * lam ^ k) fun x ↦ ((h.norm_pow_proj_le k _).trans (mul_le_mul_of_nonneg_left
      (u.norm_coe_le_norm ((g ^ (-((k + 1 : ℕ) : ℤ))) x))
      (mul_nonneg (by linarith [h.one_le_const]) (pow_nonneg h.rate_pos.le k)))).trans_eq
      (by ring)

@[simp, grind =] lemma coboundaryStableTerm_apply (h : HasDiscreteDichotomyWith T P C lam)
    (g : E ≃ₜ E) (u : E →ᵇ E) (k : ℕ) (x : E) :
    coboundaryStableTerm h g u k x = (T ^ k) (P (u ((g ^ (-((k + 1 : ℕ) : ℤ))) x))) := rfl

private lemma norm_coboundaryUnstableTerm_le (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) (k : ℕ) : ‖coboundaryUnstableTerm h g u k‖ ≤ C * lam * ‖u‖ * lam ^ k :=
  have hc0 : 0 ≤ C := by linarith [h.one_le_const]
  have hl0 : 0 ≤ lam := h.rate_pos.le
  (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦
    ((h.norm_symm_pow_sub_proj_le (k + 1) _).trans (mul_le_mul_of_nonneg_left
      (u.norm_coe_le_norm _) (mul_nonneg hc0 (pow_nonneg hl0 (k + 1))))).trans_eq
      (by rw [pow_succ]; ring)

private lemma norm_coboundaryStableTerm_le (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) (k : ℕ) : ‖coboundaryStableTerm h g u k‖ ≤ C * ‖u‖ * lam ^ k :=
  have hc0 : 0 ≤ C := by linarith [h.one_le_const]
  have hl0 : 0 ≤ lam := h.rate_pos.le
  (BoundedContinuousFunction.norm_le (by positivity)).mpr fun x ↦
    ((h.norm_pow_proj_le k _).trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _)
      (mul_nonneg hc0 (pow_nonneg hl0 k)))).trans_eq (by ring)

lemma norm_coboundaryInv_tsum_le (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) :
    ‖-(∑' k : ℕ, coboundaryUnstableTerm h g u k) + ∑' k : ℕ, coboundaryStableTerm h g u k‖ ≤
      C * (1 + lam) / (1 - lam) * ‖u‖ := by
  have hgeom := summable_geometric_of_lt_one h.rate_pos.le h.rate_lt_one
  have htsum := tsum_geometric_of_lt_one h.rate_pos.le h.rate_lt_one
  have hsu := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_coboundaryUnstableTerm_le h g u) (hgeom.mul_left _)
  have hss := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (norm_coboundaryStableTerm_le h g u) (hgeom.mul_left _)
  exact ((norm_add_le _ _).trans (by rw [norm_neg])).trans <|
    (add_le_add (norm_tsum_le_tsum_norm hsu) (norm_tsum_le_tsum_norm hss)).trans <|
    (add_le_add
      ((hsu.tsum_le_tsum (norm_coboundaryUnstableTerm_le h g u) (hgeom.mul_left _)).trans_eq
        (tsum_mul_left.trans (congrArg _ htsum)))
      ((hss.tsum_le_tsum (norm_coboundaryStableTerm_le h g u) (hgeom.mul_left _)).trans_eq
        (tsum_mul_left.trans (congrArg _ htsum)))).trans_eq (by rw [div_eq_mul_inv]; ring)

private lemma injective_coboundaryDiffCLM (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E) :
    Injective (coboundaryDiffCLM T g) := fun w₁ w₂ hw ↦ by
  set z : E →ᵇ E := w₁ - w₂
  have hz0 : coboundaryDiffCLM T g z = 0 := by rw [map_sub, hw, sub_self]
  have hstep : ∀ x : E, z (g x) = T (z x) := fun x ↦ sub_eq_zero.mp
    (by simpa only [coboundaryDiffCLM_apply, zero_apply] using DFunLike.congr_fun hz0 x)
  exact sub_eq_zero.mp (BoundedContinuousFunction.ext fun x ↦
    h.eq_zero_of_isBounded_twoSidedOrbit (z.isBounded_range.subset fun _ ⟨n, hn⟩ ↦
      ⟨(g ^ n) x, (cle_zpow_apply_of_semiconj hstep n x).symm.trans hn⟩))
section CompleteCoboundary
variable [CompleteSpace E]
/-- Uniform summability in `E →ᵇ E` of `Dynamics.coboundaryUnstableTerm`. -/
theorem summable_coboundaryUnstableTerm (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) : Summable (coboundaryUnstableTerm h g u) :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_coboundaryUnstableTerm_le h g u)
    ((summable_geometric_of_lt_one h.rate_pos.le h.rate_lt_one).mul_left (C * lam * ‖u‖))).of_norm

/-- Uniform summability in `E →ᵇ E` of `Dynamics.coboundaryStableTerm`. -/
theorem summable_coboundaryStableTerm (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) : Summable (coboundaryStableTerm h g u) :=
  (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_coboundaryStableTerm_le h g u)
    ((summable_geometric_of_lt_one h.rate_pos.le h.rate_lt_one).mul_left (C * ‖u‖))).of_norm

/-- Continuous linear coboundary inverse operator `𝓡_{T, P, g} : (E →ᵇ E) →L[ℝ] (E →ᵇ E)`. -/
noncomputable def coboundaryInvCLM (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E) :
    (E →ᵇ E) →L[ℝ] (E →ᵇ E) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        -(∑' k : ℕ, coboundaryUnstableTerm h g u k) + ∑' k : ℕ, coboundaryStableTerm h g u k
      map_add' := fun u₁ u₂ ↦ by
        have hu : coboundaryUnstableTerm h g (u₁ + u₂) =
            fun k ↦ coboundaryUnstableTerm h g u₁ k + coboundaryUnstableTerm h g u₂ k := by
          funext k; ext x; simp only [coboundaryUnstableTerm_apply, add_apply, map_add]
          rw [show u₁ ((g ^ (k : ℤ)) x) + u₂ ((g ^ (k : ℤ)) x) -
              (P (u₁ ((g ^ (k : ℤ)) x)) + P (u₂ ((g ^ (k : ℤ)) x))) =
            (u₁ ((g ^ (k : ℤ)) x) - P (u₁ ((g ^ (k : ℤ)) x))) +
              (u₂ ((g ^ (k : ℤ)) x) - P (u₂ ((g ^ (k : ℤ)) x))) by abel, map_add]
        have hs : coboundaryStableTerm h g (u₁ + u₂) =
            fun k ↦ coboundaryStableTerm h g u₁ k + coboundaryStableTerm h g u₂ k := by
          funext k; ext x; simp
        rw [hu, hs, (summable_coboundaryUnstableTerm h g u₁).tsum_add
            (summable_coboundaryUnstableTerm h g u₂),
          (summable_coboundaryStableTerm h g u₁).tsum_add (summable_coboundaryStableTerm h g u₂)]
        abel
      map_smul' := fun c u ↦ by
        let S : (E →ᵇ E) →L[ℝ] (E →ᵇ E) := c • ContinuousLinearMap.id ℝ (E →ᵇ E)
        have hu : coboundaryUnstableTerm h g (c • u) = ⇑S ∘ coboundaryUnstableTerm h g u :=
          funext fun k ↦ BoundedContinuousFunction.ext fun x ↦ by
            simp [S, coboundaryUnstableTerm_apply, smul_sub]
        have hs : coboundaryStableTerm h g (c • u) = ⇑S ∘ coboundaryStableTerm h g u :=
          funext fun k ↦ BoundedContinuousFunction.ext fun x ↦ by
            simp [S, coboundaryStableTerm_apply]
        rw [RingHom.id_apply, hu, hs,
          ((summable_coboundaryUnstableTerm h g u).hasSum.map S S.continuous).tsum_eq,
          ((summable_coboundaryStableTerm h g u).hasSum.map S S.continuous).tsum_eq]
        simp [S, smul_add] }
    (C * (1 + lam) / (1 - lam)) (norm_coboundaryInv_tsum_le h g)

@[simp, grind =] lemma coboundaryInvCLM_apply (h : HasDiscreteDichotomyWith T P C lam)
    (g : E ≃ₜ E) (u : E →ᵇ E) (x : E) : coboundaryInvCLM h g u x = coboundaryInvFun T P g u x := by
  change (-(∑' k : ℕ, coboundaryUnstableTerm h g u k) + ∑' k : ℕ, coboundaryStableTerm h g u k) x =
    coboundaryInvFun T P g u x
  rw [add_apply, neg_apply, eval_tsum_eq (summable_coboundaryUnstableTerm h g u) x,
    eval_tsum_eq (summable_coboundaryStableTerm h g u) x]; rfl

/-- Operator-norm bound `‖coboundaryInvCLM h g‖ ≤ C * (1 + lam) / (1 - lam)`. -/
theorem norm_coboundaryInvCLM_le (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E) :
    ‖coboundaryInvCLM h g‖ ≤ C * (1 + lam) / (1 - lam) :=
  LinearMap.mkContinuous_norm_le _ (dichotomy_factor_nonneg h) _

/-- Supremum-norm bound `‖coboundaryInvCLM h g u‖ ≤ C * (1 + lam) / (1 - lam) * ‖u‖`. -/
theorem norm_coboundaryInvCLM_apply_le (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) : ‖coboundaryInvCLM h g u‖ ≤ C * (1 + lam) / (1 - lam) * ‖u‖ :=
  ((coboundaryInvCLM h g).le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (norm_coboundaryInvCLM_le h g) (norm_nonneg u))

/-- Pointwise cohomological right-inverse identity for `Dynamics.coboundaryInvCLM`. -/
theorem coboundaryInvCLM_comp_sub_apply (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) (x : E) : coboundaryInvCLM h g u (g x) - T (coboundaryInvCLM h g u x) = u x := by
  have hsu_x : Summable fun k : ℕ ↦ coboundaryUnstableTerm h g u k x :=
    ((summable_coboundaryUnstableTerm h g u).hasSum.map (BoundedContinuousFunction.evalCLM ℝ x)
      (BoundedContinuousFunction.evalCLM ℝ x).continuous).summable
  have hss_x : Summable fun k : ℕ ↦ coboundaryStableTerm h g u k x :=
    ((summable_coboundaryStableTerm h g u).hasSum.map (BoundedContinuousFunction.evalCLM ℝ x)
      (BoundedContinuousFunction.evalCLM ℝ x).continuous).summable
  have hss_gx : Summable fun k : ℕ ↦ coboundaryStableTerm h g u k (g x) :=
    ((summable_coboundaryStableTerm h g u).hasSum.map (BoundedContinuousFunction.evalCLM ℝ (g x))
      (BoundedContinuousFunction.evalCLM ℝ (g x)).continuous).summable
  have hTu_map := hsu_x.hasSum.map (T : E →L[ℝ] E) (T : E →L[ℝ] E).continuous
  have hTu_fun : (⇑(T : E →L[ℝ] E) ∘ fun k : ℕ ↦ coboundaryUnstableTerm h g u k x) =
      fun k : ℕ ↦ (T.symm ^ k) (u ((g ^ (k : ℤ)) x) - P (u ((g ^ (k : ℤ)) x))) := funext fun k ↦ by
    rw [Function.comp_apply, ContinuousLinearEquiv.coe_coe, coboundaryUnstableTerm_apply,
      pow_succ']
    exact T.apply_symm_apply _
  have hTu : T (∑' k : ℕ, coboundaryUnstableTerm h g u k x) =
      (u x - P (u x)) + ∑' k : ℕ, coboundaryUnstableTerm h g u k (g x) := by
    have hmap : T (∑' k : ℕ, coboundaryUnstableTerm h g u k x) =
        ∑' k : ℕ, (⇑(T : E →L[ℝ] E) ∘ fun j : ℕ ↦ coboundaryUnstableTerm h g u j x) k :=
      hTu_map.tsum_eq.symm
    have hshift : Summable fun k : ℕ ↦
        (T.symm ^ k) (u ((g ^ (k : ℤ)) x) - P (u ((g ^ (k : ℤ)) x))) := hTu_fun ▸ hTu_map.summable
    rw [hmap, hTu_fun, hshift.tsum_eq_zero_add, pow_zero, Nat.cast_zero, homeo_zpow_zero_apply]
    exact congrArg ((u x - P (u x)) + ·) (tsum_congr fun k ↦ by
      rw [coboundaryUnstableTerm_apply, ← homeo_zpow_one_apply g x, ← homeo_zpow_add_apply,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring])
  have hTs : T (∑' k : ℕ, coboundaryStableTerm h g u k x) =
      ∑' k : ℕ, (T ^ (k + 1)) (P (u ((g ^ (-((k + 1 : ℕ) : ℤ))) x))) :=
    (hss_x.hasSum.map (T : E →L[ℝ] E) (T : E →L[ℝ] E).continuous).tsum_eq.symm.trans <|
      tsum_congr fun k ↦ by
        rw [Function.comp_apply, ContinuousLinearEquiv.coe_coe, coboundaryStableTerm_apply,
          pow_succ']
        rfl
  have hsg : (∑' k : ℕ, coboundaryStableTerm h g u k (g x)) =
      P (u x) + ∑' k : ℕ, (T ^ (k + 1)) (P (u ((g ^ (-((k + 1 : ℕ) : ℤ))) x))) := by
    rw [hss_gx.tsum_eq_zero_add]
    have h0 : coboundaryStableTerm h g u 0 (g x) = P (u x) := by
      rw [coboundaryStableTerm_apply, zero_add, Nat.cast_one, pow_zero, homeo_zpow_neg_one_apply,
        g.symm_apply_apply]
      rfl
    rw [h0]
    exact congrArg (P (u x) + ·) (tsum_congr fun k ↦ by
      rw [coboundaryStableTerm_apply, ← homeo_zpow_one_apply g x, ← homeo_zpow_add_apply,
        show -((k + 1 + 1 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring])
  rw [coboundaryInvCLM_apply, coboundaryInvCLM_apply, coboundaryInvFun, coboundaryInvFun]
  dsimp only [coboundaryUnstableTerm_apply, coboundaryStableTerm_apply] at hTu hTs hsg
  rw [map_add, map_neg, hTu, hTs, hsg]; abel

/-- Right-inverse identity `coboundaryDiffCLM T g (coboundaryInvCLM h g u) = u`. -/
@[simp] theorem coboundaryDiffCLM_coboundaryInvCLM (h : HasDiscreteDichotomyWith T P C lam)
    (g : E ≃ₜ E) (u : E →ᵇ E) : coboundaryDiffCLM T g (coboundaryInvCLM h g u) = u :=
  BoundedContinuousFunction.ext (coboundaryInvCLM_comp_sub_apply h g u)

/-- Left-inverse identity `coboundaryInvCLM h g (coboundaryDiffCLM T g w) = w`. -/
@[simp] theorem coboundaryInvCLM_coboundaryDiffCLM (h : HasDiscreteDichotomyWith T P C lam)
    (g : E ≃ₜ E) (w : E →ᵇ E) : coboundaryInvCLM h g (coboundaryDiffCLM T g w) = w :=
  injective_coboundaryDiffCLM h g (coboundaryDiffCLM_coboundaryInvCLM h g (coboundaryDiffCLM T g w))

/-- Continuous linear equivalence `(E →ᵇ E) ≃L[ℝ] (E →ᵇ E)` inverting `coboundaryDiffCLM T g`. -/
noncomputable def coboundaryInvCLE (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E) :
    (E →ᵇ E) ≃L[ℝ] (E →ᵇ E) :=
  ContinuousLinearEquiv.ofContinuousLinearMap (coboundaryDiffCLM T g) (coboundaryInvCLM h g)
    (ContinuousLinearMap.ext (coboundaryDiffCLM_coboundaryInvCLM h g))
    (ContinuousLinearMap.ext (coboundaryInvCLM_coboundaryDiffCLM h g))

@[simp] lemma coboundaryInvCLE_apply (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (w : E →ᵇ E) : coboundaryInvCLE h g w = coboundaryDiffCLM T g w := rfl

@[simp] lemma coboundaryInvCLE_symm_apply (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (u : E →ᵇ E) : (coboundaryInvCLE h g).symm u = coboundaryInvCLM h g u := rfl

/-- Exact characterization `(∀ x : E, w (g x) - T (w x) = u x) ↔ w = coboundaryInvCLM h g u`. -/
theorem forall_apply_sub_eq_iff_eq_coboundaryInvCLM (h : HasDiscreteDichotomyWith T P C lam)
    (g : E ≃ₜ E) (w u : E →ᵇ E) :
    (∀ x : E, w (g x) - T (w x) = u x) ↔ w = coboundaryInvCLM h g u :=
  ⟨fun hw ↦ (BoundedContinuousFunction.ext hw : coboundaryDiffCLM T g w = u) ▸
      (coboundaryInvCLM_coboundaryDiffCLM h g w).symm,
   fun hw x ↦ hw ▸ coboundaryInvCLM_comp_sub_apply h g u x⟩
end CompleteCoboundary
end DichotomyCoboundary
end CoboundaryInversion
/-! ### Section 3: Moser structural stability and global Hartman–Grobman linearization -/
section MoserHelpers
variable {E : Type*} [NormedAddCommGroup E]
/-- Bounded continuous map `x ↦ φ (x + w x)` for `φ w : E →ᵇ E`. -/
noncomputable def bcfCompAddId (φ w : E →ᵇ E) : E →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun x : E ↦ φ (x + w x)) (φ.continuous.comp (continuous_id.add w.continuous))
    ‖φ‖ (fun x ↦ φ.norm_coe_le_norm (x + w x))

@[simp] lemma bcfCompAddId_apply (φ w : E →ᵇ E) (x : E) : bcfCompAddId φ w x = φ (x + w x) := rfl

private lemma dist_bcfCompAddId_le {φ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (w₁ w₂ : E →ᵇ E) :
    dist (bcfCompAddId φ w₁) (bcfCompAddId φ w₂) ≤ (L : ℝ) * dist w₁ w₂ :=
  (BoundedContinuousFunction.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).mpr fun x ↦ by
    change dist (φ (x + w₁ x)) (φ (x + w₂ x)) ≤ (L : ℝ) * dist w₁ w₂
    exact (hφ.dist_le_mul (x + w₁ x) (x + w₂ x)).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_add_left] using BoundedContinuousFunction.dist_coe_le_dist x)
      L.coe_nonneg)

private noncomputable def bcfConjComp (w₁ w₂ : E →ᵇ E) : E →ᵇ E := w₁ + bcfCompAddId w₂ w₁

private lemma bcfConjComp_apply (w₁ w₂ : E →ᵇ E) (x : E) :
    bcfConjComp w₁ w₂ x = w₁ x + w₂ (x + w₁ x) := rfl
end MoserHelpers
section MoserAndHartmanGrobman
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
/-- Moser fixed-point operator `w ↦ coboundaryInvCLM h g (φ ∘ (id + w) - χ)` on `E →ᵇ E`. -/
noncomputable def moserOperator (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    (φ χ w : E →ᵇ E) : E →ᵇ E := coboundaryInvCLM h g (bcfCompAddId φ w - χ)

lemma contractingWith_moserOperator (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    {φ : E →ᵇ E} (χ : E →ᵇ E) {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ContractingWith ⟨C * (1 + lam) / (1 - lam) * (L : ℝ),
        mul_nonneg (dichotomy_factor_nonneg h) L.coe_nonneg⟩ (moserOperator h g φ χ) :=
  contractingWith_comp_clm_of_dist_le (dichotomy_factor_nonneg h)
    (norm_coboundaryInvCLM_apply_le h g)
    (fun w₁ w₂ ↦ by rw [dist_sub_right]; exact dist_bcfCompAddId_le hφ w₁ w₂) hκ

private lemma semiconj_iff_isFixedPt_moserOperator (h : HasDiscreteDichotomyWith T P C lam)
    {g : E ≃ₜ E} {χ : E →ᵇ E} (hg : ∀ x : E, g x = T x + χ x) (φ w : E →ᵇ E) :
    (∀ x : E, g x + w (g x) = perturbedHyperbolicMap T ⇑φ (x + w x)) ↔
      IsFixedPt (moserOperator h g φ χ) w := by
  refine (forall_congr' fun x ↦ ?_).trans
    ((forall_apply_sub_eq_iff_eq_coboundaryInvCLM h g w _).trans eq_comm)
  rw [hg x, perturbedHyperbolicMap_apply, T.map_add, sub_apply, bcfCompAddId_apply]
  exact ⟨fun h1 ↦ (by abel : _ = (T x + χ x + w (T x + χ x)) - (T x + T (w x) + χ x)).trans
      ((congrArg (· - (T x + T (w x) + χ x)) h1).trans (by abel)),
    fun h2 ↦ (by abel : _ = T x + T (w x) + χ x + (w (T x + χ x) - T (w x))).trans
      ((congrArg (T x + T (w x) + χ x + ·) h2).trans (by abel))⟩

/-- Unique bounded continuous displacement `w : E →ᵇ E` solving `(id + w) ∘ g = f_{T, φ} ∘ (id + w)`
along `g x = T x + χ x`. -/
noncomputable def moserSemiconjDisp (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    {φ : E →ᵇ E} (χ : E →ᵇ E) {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) : E →ᵇ E :=
  (contractingWith_moserOperator h g χ hφ hκ).fixedPoint (moserOperator h g φ χ)

/-- Semiconjugacy identity `g x + w (g x) = T (x + w x) + φ (x + w x)` for `moserSemiconjDisp`. -/
theorem moserSemiconjDisp_semiconj (h : HasDiscreteDichotomyWith T P C lam) {g : E ≃ₜ E}
    {φ χ : E →ᵇ E} (hg : ∀ x : E, g x = T x + χ x) {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) (x : E) :
    g x + moserSemiconjDisp h g χ hφ hκ (g x) =
      perturbedHyperbolicMap T ⇑φ (x + moserSemiconjDisp h g χ hφ hκ x) :=
  (semiconj_iff_isFixedPt_moserOperator h hg φ (moserSemiconjDisp h g χ hφ hκ)).mpr
    (contractingWith_moserOperator h g χ hφ hκ).fixedPoint_isFixedPt x

/-- Existence and uniqueness of `w : E →ᵇ E` solving `(id + w) ∘ g = f_{T, φ} ∘ (id + w)`. -/
theorem existsUnique_semiconj_perturbedHyperbolicMap (h : HasDiscreteDichotomyWith T P C lam)
    {g : E ≃ₜ E} {φ χ : E →ᵇ E} (hg : ∀ x : E, g x = T x + χ x) {L : ℝ≥0}
    (hφ : LipschitzWith L ⇑φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ∃! w : E →ᵇ E, ∀ x : E, g x + w (g x) = perturbedHyperbolicMap T ⇑φ (x + w x) :=
  ⟨moserSemiconjDisp h g χ hφ hκ, moserSemiconjDisp_semiconj h hg hφ hκ, fun _ hw ↦
    (contractingWith_moserOperator h g χ hφ hκ).fixedPoint_unique
      ((semiconj_iff_isFixedPt_moserOperator h hg φ _).mp hw)⟩

/-- Supremum-norm bound on `Dynamics.moserSemiconjDisp` in terms of `‖φ - χ‖`. -/
theorem norm_moserSemiconjDisp_le (h : HasDiscreteDichotomyWith T P C lam) (g : E ≃ₜ E)
    {φ : E →ᵇ E} (χ : E →ᵇ E) {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ‖moserSemiconjDisp h g χ hφ hκ‖ ≤
      C * (1 + lam) / ((1 - lam) * (1 - C * (1 + lam) / (1 - lam) * (L : ℝ))) * ‖φ - χ‖ := by
  have h0_eq : bcfCompAddId φ 0 = φ := BoundedContinuousFunction.ext fun x ↦ by simp
  have h0_le : ‖moserOperator h g φ χ 0‖ ≤ C * (1 + lam) / (1 - lam) * ‖φ - χ‖ := by
    dsimp only [moserOperator]; rw [h0_eq]; exact norm_coboundaryInvCLM_apply_le h g (φ - χ)
  exact apriori_norm_fixedPoint_norm_le (contractingWith_moserOperator h g χ hφ hκ) h0_le

/-- Unique bounded continuous conjugacy displacement `w : E →ᵇ E` conjugating `f_{T, ψ}` to
`f_{T, φ}`. -/
noncomputable def moserConjDisp (h : HasDiscreteDichotomyWith T P C lam) {φ ψ : E →ᵇ E} {L : ℝ≥0}
    (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) : E →ᵇ E :=
  moserSemiconjDisp h (perturbedHyperbolicHomeomorph T hψ hLT) ψ hφ hκ

/-- Supremum-norm bound on `Dynamics.moserConjDisp` in terms of `‖φ - ψ‖`. -/
theorem norm_moserConjDisp_le (h : HasDiscreteDichotomyWith T P C lam) {φ ψ : E →ᵇ E} {L : ℝ≥0}
    (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ‖moserConjDisp h hφ hψ hLT hκ‖ ≤
      C * (1 + lam) / ((1 - lam) * (1 - C * (1 + lam) / (1 - lam) * (L : ℝ))) * ‖φ - ψ‖ :=
  norm_moserSemiconjDisp_le h (perturbedHyperbolicHomeomorph T hψ hLT) ψ hφ hκ

private lemma moserConjDisp_comp_eq_zero (h : HasDiscreteDichotomyWith T P C lam) {φ ψ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    bcfConjComp (moserConjDisp h hφ hψ hLT hκ) (moserConjDisp h hψ hφ hLT hκ) = 0 := by
  set gψ := perturbedHyperbolicHomeomorph T hψ hLT
  set gφ := perturbedHyperbolicHomeomorph T hφ hLT
  set w₁ := moserConjDisp h hφ hψ hLT hκ
  set w₂ := moserConjDisp h hψ hφ hLT hκ
  have hw₁ : ∀ x, gψ x + w₁ (gψ x) = gφ (x + w₁ x) :=
    moserSemiconjDisp_semiconj h (fun _ ↦ rfl) hφ hκ
  have hw₂ : ∀ x, gφ x + w₂ (gφ x) = perturbedHyperbolicMap T ⇑ψ (x + w₂ x) :=
    moserSemiconjDisp_semiconj h (g := gφ) (fun _ ↦ rfl) hψ hκ
  refine (existsUnique_semiconj_perturbedHyperbolicMap h (g := gψ) (fun _ ↦ rfl) hψ hκ).unique
    (fun x ↦ ?_) (fun x ↦ by simp [gψ])
  rw [bcfConjComp_apply, bcfConjComp_apply, ← add_assoc, hw₁ x, hw₂ (x + w₁ x), add_assoc]

/-- Moser's conjugating homeomorphism `x ↦ x + moserConjDisp h hφ hψ hLT hκ x` on `E`. -/
noncomputable def moserConjHomeomorph (h : HasDiscreteDichotomyWith T P C lam) {φ ψ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) : E ≃ₜ E where
  toFun x := x + moserConjDisp h hφ hψ hLT hκ x
  invFun y := y + moserConjDisp h hψ hφ hLT hκ y
  left_inv x := by
    have h0 := DFunLike.congr_fun (moserConjDisp_comp_eq_zero h hφ hψ hLT hκ) x
    rw [bcfConjComp_apply, zero_apply] at h0; dsimp only; rw [add_assoc, h0, add_zero]
  right_inv y := by
    have h0 := DFunLike.congr_fun (moserConjDisp_comp_eq_zero h hψ hφ hLT hκ) y
    rw [bcfConjComp_apply, zero_apply] at h0; dsimp only; rw [add_assoc, h0, add_zero]
  continuous_toFun := continuous_id.add (moserConjDisp h hφ hψ hLT hκ).continuous
  continuous_invFun := continuous_id.add (moserConjDisp h hψ hφ hLT hκ).continuous

@[simp, grind =] lemma moserConjHomeomorph_apply (h : HasDiscreteDichotomyWith T P C lam)
    {φ ψ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) (x : E) :
    moserConjHomeomorph h hφ hψ hLT hκ x = x + moserConjDisp h hφ hψ hLT hκ x := rfl

@[simp, grind =] lemma moserConjHomeomorph_symm_apply (h : HasDiscreteDichotomyWith T P C lam)
    {φ ψ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) (y : E) :
    (moserConjHomeomorph h hφ hψ hLT hκ).symm y = y + moserConjDisp h hψ hφ hLT hκ y := rfl

/-- Moser topological conjugacy `H ∘ f_{T, ψ} = f_{T, φ} ∘ H`. -/
theorem semiconj_moserConjHomeomorph (h : HasDiscreteDichotomyWith T P C lam) {φ ψ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    Semiconj ⇑(moserConjHomeomorph h hφ hψ hLT hκ)
      ⇑(perturbedHyperbolicHomeomorph T hψ hLT) ⇑(perturbedHyperbolicHomeomorph T hφ hLT) :=
  moserSemiconjDisp_semiconj h (fun _ ↦ rfl) hφ hκ

/-- Existence and uniqueness of the bounded continuous conjugacy displacement `w : E →ᵇ E`
between `perturbedHyperbolicHomeomorph T hψ hLT` and `perturbedHyperbolicHomeomorph T hφ hLT`. -/
theorem existsUnique_semiconj_perturbedHyperbolicHomeomorph (h : HasDiscreteDichotomyWith T P C lam)
    {φ ψ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ∃! w : E →ᵇ E, Semiconj (fun x : E ↦ x + w x)
      ⇑(perturbedHyperbolicHomeomorph T hψ hLT) ⇑(perturbedHyperbolicHomeomorph T hφ hLT) :=
  existsUnique_semiconj_perturbedHyperbolicMap h (fun _ ↦ rfl) hφ hκ

/-- The inverse of `moserConjHomeomorph` also has bounded continuous displacement on `E`. -/
theorem exists_bounded_moserConjHomeomorph_symm (h : HasDiscreteDichotomyWith T P C lam)
    {φ ψ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hψ : LipschitzWith L ⇑ψ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ∃ w : E →ᵇ E, ∀ y : E, (moserConjHomeomorph h hφ hψ hLT hκ).symm y = y + w y :=
  ⟨moserConjDisp h hψ hφ hLT hκ, fun _ ↦ rfl⟩

/-- Global Hartman–Grobman linearization displacement `w : E →ᵇ E` conjugating `T` to `T + φ`. -/
noncomputable def hartmanGrobmanDisp (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) : E →ᵇ E :=
  moserConjDisp (ψ := 0) h hφ ((LipschitzWith.const' (0 : E)).weaken zero_le) hLT hκ

/-- Global Hartman–Grobman conjugating homeomorphism `H(x) = x + hartmanGrobmanDisp x`. -/
noncomputable def hartmanGrobmanHomeomorph (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) : E ≃ₜ E :=
  moserConjHomeomorph (ψ := 0) h hφ ((LipschitzWith.const' (0 : E)).weaken zero_le) hLT hκ

@[simp, grind =] lemma hartmanGrobmanHomeomorph_apply (h : HasDiscreteDichotomyWith T P C lam)
    {φ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) (x : E) :
    hartmanGrobmanHomeomorph h hφ hLT hκ x = x + hartmanGrobmanDisp h hφ hLT hκ x := rfl

/-- Inverse displacement `w_inv : E →ᵇ E` of `hartmanGrobmanHomeomorph`. -/
noncomputable def hartmanGrobmanSymmDisp (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) : E →ᵇ E :=
  moserConjDisp (φ := 0) h ((LipschitzWith.const' (0 : E)).weaken zero_le) hφ hLT hκ

lemma hartmanGrobmanSymmDisp_def (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    hartmanGrobmanSymmDisp h hφ hLT hκ =
      moserConjDisp (φ := 0) h ((LipschitzWith.const' (0 : E)).weaken zero_le) hφ hLT hκ := rfl

@[simp, grind =] lemma hartmanGrobmanHomeomorph_symm_apply (h : HasDiscreteDichotomyWith T P C lam)
    {φ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) (y : E) :
    (hartmanGrobmanHomeomorph h hφ hLT hκ).symm y =
      y + hartmanGrobmanSymmDisp h hφ hLT hκ y := rfl

/-- Global Hartman–Grobman conjugacy identity `H (T x) = T (H x) + φ (H x)` for all `x : E`. -/
theorem semiconj_hartmanGrobmanHomeomorph (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    Semiconj ⇑(hartmanGrobmanHomeomorph h hφ hLT hκ)
      ⇑T.toHomeomorph ⇑(perturbedHyperbolicHomeomorph T hφ hLT) := fun x ↦ by
  have hz : LipschitzWith L ⇑(0 : E →ᵇ E) := (LipschitzWith.const' (0 : E)).weaken zero_le
  have h0 := semiconj_moserConjHomeomorph (ψ := 0) h hφ hz hLT hκ x
  rwa [show perturbedHyperbolicHomeomorph (φ := ⇑(0 : E →ᵇ E)) T hz hLT x = T.toHomeomorph x
    from add_zero (T x)] at h0

/-- Existence and uniqueness of `w : E →ᵇ E` solving `T x + w (T x) = T (x + w x) + φ (x + w x)`. -/
theorem existsUnique_hartmanGrobman_semiconj (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ∃! w : E →ᵇ E, ∀ x : E, T x + w (T x) = T (x + w x) + φ (x + w x) :=
  existsUnique_semiconj_perturbedHyperbolicMap h
    (g := T.toHomeomorph) (χ := 0) (fun x ↦ (add_zero (T x)).symm) hφ hκ

/-- Supremum-norm bound `‖hartmanGrobmanDisp ...‖ ≤ C * (1 + lam) / ((1 - lam) * (1 - κ)) * ‖φ‖`. -/
theorem norm_hartmanGrobmanDisp_le (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E}
    {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ) (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) :
    ‖hartmanGrobmanDisp h hφ hLT hκ‖ ≤
      C * (1 + lam) / ((1 - lam) * (1 - C * (1 + lam) / (1 - lam) * (L : ℝ))) * ‖φ‖ := by
  have hz : LipschitzWith L ⇑(0 : E →ᵇ E) := (LipschitzWith.const' (0 : E)).weaken zero_le
  have hle := norm_moserConjDisp_le (ψ := 0) h hφ hz hLT hκ; rwa [sub_zero] at hle

/-- Every globally small bounded Lipschitz perturbation of a hyperbolic linear automorphism
separates distinct orbits beyond any constant `c : ℝ` on the (possibly non-compact,
infinite-dimensional) Banach space `E`. -/
theorem eq_of_forall_dist_zpow_perturbedHyperbolicHomeomorph_le
    (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) {c : ℝ} {x y : E}
    (hdist : ∀ n : ℤ,
      dist (((perturbedHyperbolicHomeomorph T hφ hLT) ^ n) x)
        (((perturbedHyperbolicHomeomorph T hφ hLT) ^ n) y) ≤ c) : x = y := by
  set H := hartmanGrobmanHomeomorph h hφ hLT hκ
  set w := hartmanGrobmanDisp h hφ hLT hκ
  have hconj_n := homeo_semiconj_zpow (semiconj_hartmanGrobmanHomeomorph h hφ hLT hκ)
  refine H.symm.injective (h.eq_of_forall_dist_zpow_le (c := c + 2 * ‖w‖) fun n ↦ ?_)
  set a := (T.toHomeomorph ^ n) (H.symm x); set b := (T.toHomeomorph ^ n) (H.symm y)
  have hfn : ‖H a - H b‖ ≤ c := by
    rw [← dist_eq_norm, hconj_n n (H.symm x), hconj_n n (H.symm y), H.apply_symm_apply,
      H.apply_symm_apply]
    exact hdist n
  rw [dist_eq_norm, show a - b = (H a - H b) - w a + w b by
    rw [hartmanGrobmanHomeomorph_apply, hartmanGrobmanHomeomorph_apply]; abel]
  exact ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hfn (w.norm_coe_le_norm a)) (w.norm_coe_le_norm b)).trans_eq
      (by ring))

/-- Metric two-sided expansivity of `perturbedHyperbolicHomeomorph T hφ hLT` with any constant
`c : ℝ` on the (possibly non-compact, infinite-dimensional) Banach space `E`. -/
theorem exists_lt_dist_zpow_perturbedHyperbolicHomeomorph
    (h : HasDiscreteDichotomyWith T P C lam) {φ : E →ᵇ E} {L : ℝ≥0} (hφ : LipschitzWith L ⇑φ)
    (hLT : (L : ℝ) * ‖(T.symm : E →L[ℝ] E)‖ < 1)
    (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1) (c : ℝ) {x y : E} (hxy : x ≠ y) :
    ∃ n : ℤ, c < dist (((perturbedHyperbolicHomeomorph T hφ hLT) ^ n) x)
      (((perturbedHyperbolicHomeomorph T hφ hLT) ^ n) y) := by
  by_contra! hdist
  exact hxy (eq_of_forall_dist_zpow_perturbedHyperbolicHomeomorph_le h hφ hLT hκ hdist)
end MoserAndHartmanGrobman
/-! ### Section 4: Quantitative bi-infinite Lipschitz shadowing -/
section ShadowingHelpers
variable {E : Type*} [NormedAddCommGroup E]
/-- Nonlinear remainder `n ↦ φ (ξ (n - 1) + u (n - 1)) - φ (ξ (n - 1))` on `ℤ →ᵇ E`. -/
noncomputable def shadowingNonlinear {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (ξ : ℤ → E) (u : ℤ →ᵇ E) : ℤ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ ↦ φ (ξ (n - 1) + u (n - 1)) - φ (ξ (n - 1))) ((L : ℝ) * ‖u‖) fun n ↦ by
      have hlip : ‖φ (ξ (n - 1) + u (n - 1)) - φ (ξ (n - 1))‖ ≤ (L : ℝ) * ‖u (n - 1)‖ := by
        simpa only [dist_eq_norm, add_sub_cancel_left] using
          hφ.dist_le_mul (ξ (n - 1) + u (n - 1)) (ξ (n - 1))
      exact hlip.trans (mul_le_mul_of_nonneg_left (u.norm_coe_le_norm _) L.coe_nonneg)

private lemma shadowingNonlinear_zero {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (ξ : ℤ → E) : shadowingNonlinear hφ ξ 0 = 0 := by
  ext n; change φ (ξ (n - 1) + (0 : ℤ →ᵇ E) (n - 1)) - φ (ξ (n - 1)) = 0; simp

private lemma dist_shadowingNonlinear_le {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    (ξ : ℤ → E) (u₁ u₂ : ℤ →ᵇ E) :
    dist (shadowingNonlinear hφ ξ u₁) (shadowingNonlinear hφ ξ u₂) ≤ (L : ℝ) * dist u₁ u₂ :=
  (BoundedContinuousFunction.dist_le (mul_nonneg L.coe_nonneg dist_nonneg)).mpr fun n ↦ by
    change dist (φ (ξ (n - 1) + u₁ (n - 1)) - φ (ξ (n - 1)))
        (φ (ξ (n - 1) + u₂ (n - 1)) - φ (ξ (n - 1))) ≤ (L : ℝ) * dist u₁ u₂
    rw [dist_sub_right]
    exact (hφ.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      (by simpa only [dist_add_left] using BoundedContinuousFunction.dist_coe_le_dist (n - 1))
      L.coe_nonneg)
end ShadowingHelpers
section PseudoOrbitDefect
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Pseudo-orbit defect sequence `n ↦ T (ξ (n - 1)) + φ (ξ (n - 1)) - ξ n` in `ℤ →ᵇ E`. -/
noncomputable def pseudoOrbitDefect {T : E ≃L[ℝ] E} {φ : E → E} {ξ : ℤ → E} {δ : ℝ}
    (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) : ℤ →ᵇ E :=
  BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ ↦ perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n) δ hξ

private lemma norm_pseudoOrbitDefect_le {T : E ≃L[ℝ] E} {φ : E → E} {ξ : ℤ → E} {δ : ℝ}
    (hδ : 0 ≤ δ) (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) :
    ‖pseudoOrbitDefect hξ‖ ≤ δ :=
  (BoundedContinuousFunction.norm_le hδ).mpr hξ
end PseudoOrbitDefect
section LipschitzShadowing
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {T : E ≃L[ℝ] E} {P : E →L[ℝ] E} {C lam : ℝ}
/-- Banach contraction operator `u ↦ discreteGreenCLM h (d + 𝓝(u))` on `ℤ →ᵇ E`. -/
noncomputable def shadowingOperator (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ)
    (u : ℤ →ᵇ E) : ℤ →ᵇ E :=
  discreteGreenCLM h (pseudoOrbitDefect hξ + shadowingNonlinear hφ ξ u)

lemma contractingWith_shadowingOperator (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) :
    ContractingWith ⟨C * (1 + lam) / (1 - lam) * (L : ℝ),
        mul_nonneg (dichotomy_factor_nonneg h) L.coe_nonneg⟩ (shadowingOperator h hφ hξ) :=
  contractingWith_comp_clm_of_dist_le (dichotomy_factor_nonneg h) (norm_discreteGreenCLM_apply_le h)
    (fun u₁ u₂ ↦ by rw [dist_add_left]; exact dist_shadowingNonlinear_le hφ ξ u₁ u₂) hκ

private lemma orbit_iff_isFixedPt_shadowingOperator (h : HasDiscreteDichotomyWith T P C lam)
    {φ : E → E} {L : ℝ≥0} (hφ : LipschitzWith L φ)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ)
    (u : ℤ →ᵇ E) :
    (∀ n : ℤ, ξ n + u n = perturbedHyperbolicMap T φ (ξ (n - 1) + u (n - 1))) ↔
      IsFixedPt (shadowingOperator h hφ hξ) u := by
  have hstep : (∀ n : ℤ, ξ n + u n = perturbedHyperbolicMap T φ (ξ (n - 1) + u (n - 1))) ↔
      discreteDiffCLM T u = pseudoOrbitDefect hξ + shadowingNonlinear hφ ξ u := by
    rw [BoundedContinuousFunction.ext_iff]
    refine forall_congr' fun n ↦ ?_
    rw [discreteDiffCLM_apply, add_apply]
    change (ξ n + u n = T (ξ (n - 1) + u (n - 1)) + φ (ξ (n - 1) + u (n - 1))) ↔
      u n - T (u (n - 1)) = (T (ξ (n - 1)) + φ (ξ (n - 1)) - ξ n) +
        (φ (ξ (n - 1) + u (n - 1)) - φ (ξ (n - 1)))
    rw [T.map_add]
    exact ⟨fun h1 ↦ (by abel : _ = (ξ n + u n) - (ξ n + T (u (n - 1)))).trans
        ((congrArg (· - (ξ n + T (u (n - 1)))) h1).trans (by abel)),
      fun h2 ↦ (by abel : _ = ξ n + T (u (n - 1)) + (u n - T (u (n - 1)))).trans
        ((congrArg (ξ n + T (u (n - 1)) + ·) h2).trans (by abel))⟩
  refine hstep.trans ⟨fun hd ↦ ?_, fun hfp ↦ ?_⟩
  · change discreteGreenCLM h (pseudoOrbitDefect hξ + shadowingNonlinear hφ ξ u) = u
    rw [← hd, discreteGreenCLM_discreteDiffCLM]
  · have hd : discreteGreenCLM h (pseudoOrbitDefect hξ + shadowingNonlinear hφ ξ u) = u := hfp
    simpa only [discreteDiffCLM_discreteGreenCLM] using (congrArg (discreteDiffCLM T) hd).symm

/-- Unique bounded sequence displacement `u : ℤ →ᵇ E` shadowing the `δ`-pseudo-orbit `ξ`. -/
noncomputable def lipschitzShadowingDisp (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) :
    ℤ →ᵇ E :=
  (contractingWith_shadowingOperator h hφ hκ hξ).fixedPoint (shadowingOperator h hφ hξ)

/-- Unique bi-infinite shadowing orbit `z : ℤ → E` of `perturbedHyperbolicMap T φ` for `ξ`. -/
noncomputable def lipschitzShadowingOrbit (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ)
    (n : ℤ) : E :=
  ξ n + lipschitzShadowingDisp h hφ hκ hξ n

lemma lipschitzShadowingOrbit_def (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E} {L : ℝ≥0}
    (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ)
    (n : ℤ) : lipschitzShadowingOrbit h hφ hκ hξ n = ξ n + lipschitzShadowingDisp h hφ hκ hξ n :=
  rfl

/-- Exact one-step orbit recurrence `z n = T (z (n - 1)) + φ (z (n - 1))`. -/
theorem lipschitzShadowingOrbit_step (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ)
    (n : ℤ) : lipschitzShadowingOrbit h hφ hκ hξ n =
      perturbedHyperbolicMap T φ (lipschitzShadowingOrbit h hφ hκ hξ (n - 1)) :=
  (orbit_iff_isFixedPt_shadowingOperator h hφ hξ (lipschitzShadowingDisp h hφ hκ hξ)).mpr
    (contractingWith_shadowingOperator h hφ hκ hξ).fixedPoint_isFixedPt n

/-- Shifted orbit recurrence `z (n + 1) = T (z n) + φ (z n)` for `lipschitzShadowingOrbit`. -/
theorem lipschitzShadowingOrbit_add_one (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ)
    (n : ℤ) : lipschitzShadowingOrbit h hφ hκ hξ (n + 1) =
      perturbedHyperbolicMap T φ (lipschitzShadowingOrbit h hφ hκ hξ n) := by
  simpa only [add_sub_cancel_right] using lipschitzShadowingOrbit_step h hφ hκ hξ (n + 1)

/-- Boundedness of `(z n - ξ n)_{n : ℤ}` in `E` for `Dynamics.lipschitzShadowingOrbit`. -/
theorem isBounded_lipschitzShadowingOrbit_sub (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) :
    Bornology.IsBounded (Set.range fun n : ℤ ↦ lipschitzShadowingOrbit h hφ hκ hξ n - ξ n) := by
  have hfun : (fun n : ℤ ↦ lipschitzShadowingOrbit h hφ hκ hξ n - ξ n) =
      ⇑(lipschitzShadowingDisp h hφ hκ hξ) := funext fun n ↦ add_sub_cancel_left _ _
  rw [hfun]; exact (lipschitzShadowingDisp h hφ hκ hξ).isBounded_range

/-- Existence and uniqueness of a bi-infinite orbit `z : ℤ → E` of `perturbedHyperbolicMap T φ`
with bounded deviation `(z n - ξ n)_{n : ℤ}` from any `δ`-pseudo-orbit `ξ`. -/
theorem existsUnique_lipschitzShadowingOrbit (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) :
    ∃! z : ℤ → E, Bornology.IsBounded (Set.range fun n : ℤ ↦ z n - ξ n) ∧
      ∀ n : ℤ, z n = perturbedHyperbolicMap T φ (z (n - 1)) := by
  refine ⟨lipschitzShadowingOrbit h hφ hκ hξ,
    ⟨isBounded_lipschitzShadowingOrbit_sub h hφ hκ hξ,
      lipschitzShadowingOrbit_step h hφ hκ hξ⟩, ?_⟩
  rintro z ⟨hb, hz⟩
  obtain ⟨B, hB⟩ := Metric.isBounded_range_iff.mp hb
  have hu_bd : ∀ n : ℤ, ‖z n - ξ n‖ ≤ ‖z 0 - ξ 0‖ + B := fun n ↦ by
    have hd := hB n 0; rw [dist_eq_norm] at hd; linarith [norm_le_insert' (z n - ξ n) (z 0 - ξ 0)]
  let u : ℤ →ᵇ E := BoundedContinuousFunction.ofNormedAddCommGroupDiscrete
    (fun n : ℤ ↦ z n - ξ n) (‖z 0 - ξ 0‖ + B) hu_bd
  have hu_step : ∀ n : ℤ, ξ n + u n = perturbedHyperbolicMap T φ (ξ (n - 1) + u (n - 1)) :=
    fun n ↦ by change ξ n + (z n - ξ n) = perturbedHyperbolicMap T φ (ξ (n - 1) +
      (z (n - 1) - ξ (n - 1))); simp only [add_sub_cancel]; exact hz n
  have hu_eq : u = lipschitzShadowingDisp h hφ hκ hξ :=
    (contractingWith_shadowingOperator h hφ hκ hξ).fixedPoint_unique
      ((orbit_iff_isFixedPt_shadowingOperator h hφ hξ u).mp hu_step)
  funext n; have hn : z n - ξ n = lipschitzShadowingDisp h hφ hκ hξ n := DFunLike.congr_fun hu_eq n
  rw [lipschitzShadowingOrbit_def, ← hn, add_sub_cancel]

/-- Quantitative Lipschitz shadowing bound
`‖z n - ξ n‖ ≤ C * (1 + lam) / ((1 - lam) * (1 - κ)) * δ` for all `n : ℤ`. -/
theorem norm_lipschitzShadowingOrbit_sub_le (h : HasDiscreteDichotomyWith T P C lam) {φ : E → E}
    {L : ℝ≥0} (hφ : LipschitzWith L φ) (hκ : C * (1 + lam) / (1 - lam) * (L : ℝ) < 1)
    {ξ : ℤ → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hξ : ∀ n : ℤ, ‖perturbedHyperbolicMap T φ (ξ (n - 1)) - ξ n‖ ≤ δ) (n : ℤ) :
    ‖lipschitzShadowingOrbit h hφ hκ hξ n - ξ n‖ ≤
      C * (1 + lam) / ((1 - lam) * (1 - C * (1 + lam) / (1 - lam) * (L : ℝ))) * δ := by
  have h0_le : ‖shadowingOperator h hφ hξ 0‖ ≤ C * (1 + lam) / (1 - lam) * δ := by
    dsimp only [shadowingOperator]; rw [shadowingNonlinear_zero, add_zero]
    exact (norm_discreteGreenCLM_apply_le h _).trans
      (mul_le_mul_of_nonneg_left (norm_pseudoOrbitDefect_le hδ hξ) (dichotomy_factor_nonneg h))
  rw [show lipschitzShadowingOrbit h hφ hκ hξ n - ξ n = lipschitzShadowingDisp h hφ hκ hξ n
    from add_sub_cancel_left _ _]
  exact ((lipschitzShadowingDisp h hφ hκ hξ).norm_coe_le_norm n).trans
    (apriori_norm_fixedPoint_norm_le (contractingWith_shadowingOperator h hφ hκ hξ) h0_le)
end LipschitzShadowing
/-! ### Section 5: Nontrivial linearization and non-hyperbolic failure witnesses -/
section Witnesses
private noncomputable def boundedTameRamp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (v₀ : F) :
    (F × F) →ᵇ (F × F) :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun p : F × F ↦ ((min (max ‖p.2‖ 0) 1) • v₀, 0))
    (((((continuous_norm.comp continuous_snd).max continuous_const).min continuous_const).smul
      continuous_const).prodMk continuous_const)
    ‖v₀‖ fun p ↦ by
      rw [Prod.norm_def, norm_zero, max_eq_left (norm_nonneg _), norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (le_min (le_max_right _ _) zero_le_one)]
      exact mul_le_of_le_one_left (norm_nonneg v₀) (min_le_right _ _)

/-- Active `[Nontrivial]` witness on any nontrivial real Banach space `F`: on `F × F`, a genuinely
nonlinear (non-constant, bounded Lipschitz) perturbation of `hyperbolicScaleCLE F (1/2 ≠ 0)` admits
a global Hartman–Grobman homeomorphism with bounded displacement. -/
theorem exists_nontrivial_hartmanGrobman_linearization
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [Nontrivial F] :
    Nontrivial (F × F) ∧
      ∃ (T : (F × F) ≃L[ℝ] (F × F)) (φ : (F × F) →ᵇ (F × F)) (H : (F × F) ≃ₜ (F × F)),
        HasDiscreteDichotomy T ∧ (∃ p q : F × F, φ p ≠ φ q) ∧
        Semiconj ⇑H ⇑T (perturbedHyperbolicMap T ⇑φ) ∧
        Bornology.IsBounded (Set.range fun p : F × F ↦ H p - p) := by
  refine ⟨inferInstance, hyperbolicScaleCLE F (by norm_num : (1 / 2 : ℝ) ≠ 0), ?_⟩
  obtain ⟨u₀, hu₀⟩ := exists_ne (0 : F)
  have hu_pos : 0 < ‖u₀‖ := norm_pos_iff.mpr hu₀
  set e : F := ‖u₀‖⁻¹ • u₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu_pos), inv_mul_cancel₀ hu_pos.ne']
  set v₀ : F := (1 / 10 : ℝ) • e
  have hv₀_norm : ‖v₀‖ = 1 / 10 := by rw [norm_smul, Real.norm_eq_abs, he_norm]; norm_num
  set φ : (F × F) →ᵇ (F × F) := boundedTameRamp v₀
  have hφ_nonconst : ∃ p q : F × F, φ p ≠ φ q := ⟨0, (0, e), fun h0 ↦ by
    have h1 := congrArg Prod.fst h0
    change (min (max ‖(0 : F)‖ 0) 1) • v₀ = (min (max ‖e‖ 0) 1) • v₀ at h1
    rw [norm_zero, max_self, min_eq_left zero_le_one, zero_smul, he_norm,
      max_eq_left zero_le_one, min_self, one_smul] at h1
    exact (by linarith [hv₀_norm] : ‖v₀‖ ≠ 0) (by rw [← h1, norm_zero])⟩
  let L : ℝ≥0 := (1 : ℝ≥0) / 10
  have hL_coe : (L : ℝ) = 1 / 10 := by norm_num [L]
  have hφ_lip : LipschitzWith L ⇑φ := lipschitzWith_iff_dist_le_mul.mpr fun p q ↦ by
    rw [hL_coe]
    change dist ((min (max ‖p.2‖ 0) 1) • v₀, (0 : F))
      ((min (max ‖q.2‖ 0) 1) • v₀, (0 : F)) ≤ (1 / 10 : ℝ) * dist p q
    have hc0 : LipschitzWith (0 : ℝ≥0) (fun _ : ℝ ↦ (0 : ℝ)) := LipschitzWith.const' 0
    have hc1 : LipschitzWith (0 : ℝ≥0) (fun _ : ℝ ↦ (1 : ℝ)) := LipschitzWith.const' 1
    have hclamp : LipschitzWith 1 (fun t : ℝ ↦ min (max t 0) 1) := by
      simpa using (LipschitzWith.id.max hc0).min hc1
    have hsc : |min (max ‖p.2‖ 0) 1 - min (max ‖q.2‖ 0) 1| ≤ dist p q := by
      have h1 := hclamp.dist_le_mul ‖p.2‖ ‖q.2‖
      rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h1
      exact h1.trans ((abs_norm_sub_norm_le p.2 q.2).trans
        ((le_max_right ‖(p - q).1‖ ‖(p - q).2‖).trans_eq (dist_eq_norm p q).symm))
    rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, ← sub_smul, norm_smul,
      Real.norm_eq_abs, hv₀_norm, mul_comm]
    exact mul_le_mul_of_nonneg_left hsc (by positivity)
  set T := hyperbolicScaleCLE F (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hT := hasDiscreteDichotomyWith_hyperbolicScaleCLE F (α := 1 / 2) (by norm_num) (by norm_num)
  have hTsymm_le : ‖(T.symm : (F × F) →L[ℝ] (F × F))‖ ≤ 2 :=
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun p ↦ by
      change ‖T.symm p‖ ≤ 2 * ‖p‖
      rw [hyperbolicScaleCLE_symm_apply, Prod.norm_def, Prod.norm_def, norm_smul, norm_smul,
        Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |(1 / 2 : ℝ)⁻¹| * ‖p.1‖ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
        linarith [abs_of_pos (by norm_num : (0 : ℝ) < (1 / 2 : ℝ)⁻¹), le_max_left ‖p.1‖ ‖p.2‖]
      have h2 : |1 / 2| * ‖p.2‖ ≤ 2 * max ‖p.1‖ ‖p.2‖ := by
        norm_num; linarith [le_max_right ‖p.1‖ ‖p.2‖, norm_nonneg p.2]
      exact max_le h1 h2
  have hLT : (L : ℝ) * ‖(T.symm : (F × F) →L[ℝ] (F × F))‖ < 1 := by rw [hL_coe]; linarith
  have hκ : 1 * (1 + (1 / 2 : ℝ)) / (1 - (1 / 2 : ℝ)) * (L : ℝ) < 1 := by rw [hL_coe]; norm_num
  refine ⟨φ, hartmanGrobmanHomeomorph hT hφ_lip hLT hκ, hT.hasDiscreteDichotomy, hφ_nonconst,
    fun p ↦ semiconj_hartmanGrobmanHomeomorph hT hφ_lip hLT hκ p, ?_⟩
  have hfun : (fun p : F × F ↦ hartmanGrobmanHomeomorph hT hφ_lip hLT hκ p - p) =
      ⇑(hartmanGrobmanDisp hT hφ_lip hLT hκ) := funext fun p ↦ by
    rw [hartmanGrobmanHomeomorph_apply, add_sub_cancel_left]
  rw [hfun]; exact (hartmanGrobmanDisp hT hφ_lip hLT hκ).isBounded_range

/-- Failure of Hartman–Grobman linearization when hyperbolicity is dropped: for the non-hyperbolic
identity automorphism `refl ℝ F` on any normed space `F` and any nonzero constant bounded
`0`-Lipschitz perturbation `x ↦ v₀` (`v₀ ≠ 0`), there is not even a map `H : F → F` semiconjugating
`id` to `id + v₀`, because `id` fixes every point whereas `id + v₀` is fixed-point-free. -/
theorem not_exists_semiconj_add_const_of_ne_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {v₀ : F} (hv₀ : v₀ ≠ 0) :
    ¬ ∃ H : F → F, Semiconj H ⇑(ContinuousLinearEquiv.refl ℝ F)
      (perturbedHyperbolicMap (ContinuousLinearEquiv.refl ℝ F) (fun _ : F ↦ v₀)) := by
  rintro ⟨H, hH⟩; have h0 : H 0 = H 0 + v₀ := hH 0
  exact hv₀ (by simpa only [sub_self, add_sub_cancel_left] using congrArg (· - H 0) h0.symm)
end Witnesses
end Dynamics
