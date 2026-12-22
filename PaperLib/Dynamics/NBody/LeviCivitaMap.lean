module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.ClosedInterval

/-!
# Planar Levi-Civita Regularization Map and Sundman Time Reparametrization

Planar Levi-Civita regularization on `EuclideanSpace ℝ (Fin 2)` together with singular-ODE Sundman
integrability, positive integral time-change homeomorphisms, and closed-interval $C^2$ extension.

## Main declarations

- `Dynamics.leviCivitaSq`, `Dynamics.norm_leviCivitaSq`, `Dynamics.leviCivitaSq_eq_zero_iff`,
  `Dynamics.leviCivitaSq_eq_iff`, `Dynamics.exists_leviCivitaSq_eq`,
  `Dynamics.leviCivitaSq_reflect_snd`, `Dynamics.leviCivitaSq_reflect_fst`,
  `Dynamics.leviCivitaSq_swap`, `Dynamics.leviCivitaDeriv`, `Dynamics.leviCivitaAdj`,
  `Dynamics.inner_leviCivitaDeriv_left`, `Dynamics.norm_leviCivitaDeriv_sq`,
  `Dynamics.norm_leviCivitaDeriv`, `Dynamics.leviCivitaAdj_leviCivitaDeriv`,
  `Dynamics.leviCivitaDeriv_leviCivitaAdj`, `Dynamics.hasDerivWithinAt_leviCivitaSq_comp`,
  `Dynamics.hasDerivAt_leviCivitaSq_comp`, `Dynamics.hasDerivAt_leviCivitaDeriv_comp`: planar
  Levi-Civita squaring map, symmetries, Jacobian/transpose operators, and chain rules.
- `Dynamics.eq_or_eq_neg_of_leviCivitaSq_eq`, `Dynamics.exists_hasDerivAt_leviCivitaSq_lift`:
  preconnected sign-uniqueness and $C^2$ unwrapped half-angle square-root lift on `Set.Ioo a b`.
- `Dynamics.intervalIntegrable_inv_sqrt_of_second_deriv_ge`,
  `Dynamics.intervalIntegrable_inv_sqrt_of_second_deriv_ge_nhdsLT`,
  `Dynamics.intervalIntegrable_inv_sqrt_of_second_deriv_ge_two_sided`, `Dynamics.sundmanTime`,
  `Dynamics.sundmanInv`, `Dynamics.continuousOn_sundmanInv`, `Dynamics.strictMonoOn_sundmanInv`,
  `Dynamics.hasDerivAt_sundmanInv`, `Dynamics.natCard_isLocalMax_comp_timeChange`,
  `Dynamics.exists_hasDerivWithinAt_Icc_of_bounded_second_deriv`: Sundman integrability, time-change
  homeomorphism, local-maxima cardinality invariance, and $C^2$ endpoint extension on `Set.Icc a b`.

## References

* Tere M-Seara, Mercè Ollé, Óscar Rodríguez, Jaume Soler, *Generalised analytical results on
  $n$-ejection-collision orbits in the RTBP. Analysis of bifurcations*, arXiv:2203.02950 (2022)
  (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace
noncomputable section

/-! ### 1. Planar Levi-Civita Squaring Map and Kinematic Operators -/

private lemma euclidean2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i; exacts [h0, h1]

private lemma euclidean2_norm_sq (w : EuclideanSpace ℝ (Fin 2)) : ‖w‖ ^ 2 = w 0 ^ 2 + w 1 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma hasDerivWithinAt_euclidean2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (h0 : HasDerivWithinAt (fun τ ↦ f τ 0) (df 0) s t)
    (h1 : HasDerivWithinAt (fun τ ↦ f τ 1) (df 1) s t) : HasDerivWithinAt f df s t :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.hasFDerivAt
    |>.comp_hasDerivWithinAt t (hasDerivWithinAt_pi.2 fun i ↦ by fin_cases i; exacts [h0, h1])

private lemma hasDerivAt_euclidean2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (h0 : HasDerivAt (fun τ ↦ f τ 0) (df 0) t) (h1 : HasDerivAt (fun τ ↦ f τ 1) (df 1) t) :
    HasDerivAt f df t := by
  rw [← hasDerivWithinAt_univ] at h0 h1 ⊢; exact hasDerivWithinAt_euclidean2 h0 h1

private lemma hasDerivWithinAt_coord {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hf : HasDerivWithinAt f df s t) (i : Fin 2) : HasDerivWithinAt (fun τ ↦ f τ i) (df i) s t :=
  (hasDerivWithinAt_pi.1 ((PiLp.continuousLinearEquiv 2 ℝ
    (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt t hf)) i

private lemma hasDerivAt_coord {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {df : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hf : HasDerivAt f df t) (i : Fin 2) :
    HasDerivAt (fun τ ↦ f τ i) (df i) t := by
  rw [← hasDerivWithinAt_univ] at hf ⊢; exact hasDerivWithinAt_coord hf i

private lemma continuousOn_euclidean2_iff {α : Type*} [TopologicalSpace α]
    {f : α → EuclideanSpace ℝ (Fin 2)} {s : Set α} :
    ContinuousOn f s ↔ ContinuousOn (fun x ↦ f x 0) s ∧ ContinuousOn (fun x ↦ f x 1) s := by
  rw [← (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toHomeomorph.comp_continuousOn_iff,
    continuousOn_pi]
  exact ⟨fun h ↦ ⟨h 0, h 1⟩, fun h i ↦ by fin_cases i; exacts [h.1, h.2]⟩

/-- Planar Levi-Civita squaring map $w \mapsto (w_0^2 - w_1^2, 2 w_0 w_1)$. -/
def leviCivitaSq (w : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[w 0 ^ 2 - w 1 ^ 2, 2 * w 0 * w 1]

lemma leviCivitaSq_def (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq w = !₂[w 0 ^ 2 - w 1 ^ 2, 2 * w 0 * w 1] := by rfl

@[simp, grind =] lemma leviCivitaSq_zero_apply (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq w 0 = w 0 ^ 2 - w 1 ^ 2 := by rfl

@[simp, grind =] lemma leviCivitaSq_one_apply (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq w 1 = 2 * w 0 * w 1 := by rfl

@[simp, grind =] lemma leviCivitaSq_zero : leviCivitaSq 0 = 0 := by
  refine euclidean2_ext ?_ ?_ <;> simp

@[simp, grind =] lemma leviCivitaSq_neg (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq (-w) = leviCivitaSq w := by refine euclidean2_ext ?_ ?_ <;> simp

/-- Homogeneous quadratic scaling of `leviCivitaSq` under real scalar multiplication. -/
lemma leviCivitaSq_smul (c : ℝ) (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq (c • w) = (c ^ 2) • leviCivitaSq w := by
  refine euclidean2_ext ?_ ?_ <;> simp <;> ring

/-- Euclidean norm of `leviCivitaSq w` equals `‖w‖ ^ 2`. -/
@[simp, grind =] theorem norm_leviCivitaSq (w : EuclideanSpace ℝ (Fin 2)) :
    ‖leviCivitaSq w‖ = ‖w‖ ^ 2 := by
  have hsq : ‖leviCivitaSq w‖ ^ 2 = (‖w‖ ^ 2) ^ 2 := by
    rw [euclidean2_norm_sq, euclidean2_norm_sq, leviCivitaSq_zero_apply, leviCivitaSq_one_apply]
    ring
  nlinarith [norm_nonneg (leviCivitaSq w), sq_nonneg ‖w‖]

@[simp, grind =] theorem leviCivitaSq_eq_zero_iff (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq w = 0 ↔ w = 0 := by
  rw [← norm_eq_zero, norm_leviCivitaSq, sq_eq_zero_iff, norm_eq_zero]

/-- Double-cover fiber characterization: two vectors have equal Levi-Civita squares iff they agree
up to sign. -/
theorem leviCivitaSq_eq_iff (w₁ w₂ : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq w₁ = leviCivitaSq w₂ ↔ w₁ = w₂ ∨ w₁ = -w₂ := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl); exacts [rfl, leviCivitaSq_neg w₂]⟩
  have h0 : w₁ 0 ^ 2 - w₁ 1 ^ 2 = w₂ 0 ^ 2 - w₂ 1 ^ 2 := congr_arg (· 0) h
  have h1 : 2 * w₁ 0 * w₁ 1 = 2 * w₂ 0 * w₂ 1 := congr_arg (· 1) h
  have hprod : ‖w₁ - w₂‖ ^ 2 * ‖w₁ + w₂‖ ^ 2 = 0 := by
    rw [euclidean2_norm_sq, euclidean2_norm_sq]; simp only [PiLp.sub_apply, PiLp.add_apply]
    calc ((w₁ 0 - w₂ 0) ^ 2 + (w₁ 1 - w₂ 1) ^ 2) * ((w₁ 0 + w₂ 0) ^ 2 + (w₁ 1 + w₂ 1) ^ 2)
        = (w₁ 0 ^ 2 - w₁ 1 ^ 2 - (w₂ 0 ^ 2 - w₂ 1 ^ 2)) ^ 2 +
            (2 * w₁ 0 * w₁ 1 - 2 * w₂ 0 * w₂ 1) ^ 2 := by ring
      _ = 0 := by rw [h0, h1]; ring
  rcases mul_eq_zero.1 hprod with hm | hp
  · exact Or.inl (sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hm)))
  · exact Or.inr (eq_neg_of_add_eq_zero_left (norm_eq_zero.1 (sq_eq_zero_iff.1 hp)))

/-- Surjectivity of the planar Levi-Civita squaring map onto `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_leviCivitaSq_eq (z : EuclideanSpace ℝ (Fin 2)) :
    ∃ w : EuclideanSpace ℝ (Fin 2), leviCivitaSq w = z := by
  have hz0_le : |z 0| ≤ ‖z‖ := by
    have hsq : |z 0| ^ 2 ≤ ‖z‖ ^ 2 := by rw [sq_abs, euclidean2_norm_sq]; linarith [sq_nonneg (z 1)]
    nlinarith [abs_nonneg (z 0), norm_nonneg z]
  have h_add : 0 ≤ (‖z‖ + z 0) / 2 := by linarith [neg_le_of_abs_le hz0_le]
  have h_sub : 0 ≤ (‖z‖ - z 0) / 2 := by linarith [le_of_abs_le hz0_le]
  have h_prod : 2 * √((‖z‖ + z 0) / 2) * √((‖z‖ - z 0) / 2) = |z 1| := by
    rw [mul_assoc, ← Real.sqrt_mul h_add,
      show (‖z‖ + z 0) / 2 * ((‖z‖ - z 0) / 2) = (z 1 / 2) ^ 2 by linarith [euclidean2_norm_sq z],
      Real.sqrt_sq_eq_abs, abs_div, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]; ring
  by_cases hz1 : 0 ≤ z 1
  · refine ⟨!₂[√((‖z‖ + z 0) / 2), √((‖z‖ - z 0) / 2)], euclidean2_ext ?_ ?_⟩
    · simp only [leviCivitaSq_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Real.sq_sqrt h_add, Real.sq_sqrt h_sub]; ring
    · simp only [leviCivitaSq_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        h_prod, abs_of_nonneg hz1]
  · push Not at hz1
    refine ⟨!₂[√((‖z‖ + z 0) / 2), -√((‖z‖ - z 0) / 2)], euclidean2_ext ?_ ?_⟩
    · simp only [leviCivitaSq_zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        neg_sq, Real.sq_sqrt h_add, Real.sq_sqrt h_sub]; ring
    · simp only [leviCivitaSq_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_neg, h_prod, abs_of_neg hz1, neg_neg]

/-- Second-coordinate reflection equivariance (complex conjugation) of `leviCivitaSq`. -/
theorem leviCivitaSq_reflect_snd (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq !₂[w 0, -w 1] = !₂[leviCivitaSq w 0, -leviCivitaSq w 1] := by
  refine euclidean2_ext ?_ ?_ <;> simp

/-- First-coordinate reflection equivariance of `leviCivitaSq`. -/
theorem leviCivitaSq_reflect_fst (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq !₂[-w 0, w 1] = !₂[leviCivitaSq w 0, -leviCivitaSq w 1] := by
  refine euclidean2_ext ?_ ?_ <;> simp

/-- Diagonal coordinate-swap anti-equivariance of `leviCivitaSq`. -/
theorem leviCivitaSq_swap (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaSq !₂[w 1, w 0] = !₂[-leviCivitaSq w 0, leviCivitaSq w 1] := by
  refine euclidean2_ext (by simp) ?_
  simp only [leviCivitaSq_one_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring

/-- Kinematic Jacobian operator $D(\mathrm{leviCivitaSq})(w)(dw)$. -/
def leviCivitaDeriv (w dw : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * (w 0 * dw 0 - w 1 * dw 1), 2 * (w 1 * dw 0 + w 0 * dw 1)]

lemma leviCivitaDeriv_def (w dw : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDeriv w dw =
      !₂[2 * (w 0 * dw 0 - w 1 * dw 1), 2 * (w 1 * dw 0 + w 0 * dw 1)] := by rfl

@[simp, grind =] lemma leviCivitaDeriv_zero_apply (w dw : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDeriv w dw 0 = 2 * (w 0 * dw 0 - w 1 * dw 1) := by rfl

@[simp, grind =] lemma leviCivitaDeriv_one_apply (w dw : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDeriv w dw 1 = 2 * (w 1 * dw 0 + w 0 * dw 1) := by rfl

private lemma leviCivitaDeriv_self (w : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDeriv w w = (2 : ℝ) • leviCivitaSq w := by
  refine euclidean2_ext ?_ ?_ <;> simp only [leviCivitaDeriv_zero_apply,
    leviCivitaDeriv_one_apply, PiLp.smul_apply, smul_eq_mul, leviCivitaSq_zero_apply,
    leviCivitaSq_one_apply] <;> ring

/-- Transpose (Euclidean adjoint) operator $(D\,\mathrm{leviCivitaSq}(w))^\top(f)$. -/
def leviCivitaAdj (w f : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * (w 0 * f 0 + w 1 * f 1), 2 * (-w 1 * f 0 + w 0 * f 1)]

lemma leviCivitaAdj_def (w f : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaAdj w f = !₂[2 * (w 0 * f 0 + w 1 * f 1), 2 * (-w 1 * f 0 + w 0 * f 1)] := by rfl

@[simp, grind =] lemma leviCivitaAdj_zero_apply (w f : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaAdj w f 0 = 2 * (w 0 * f 0 + w 1 * f 1) := by rfl

@[simp, grind =] lemma leviCivitaAdj_one_apply (w f : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaAdj w f 1 = 2 * (-w 1 * f 0 + w 0 * f 1) := by rfl

/-- Euclidean inner-product adjointness between `leviCivitaDeriv w` and `leviCivitaAdj w`. -/
theorem inner_leviCivitaDeriv_left (w dw f : EuclideanSpace ℝ (Fin 2)) :
    ⟪leviCivitaDeriv w dw, f⟫_ℝ = ⟪dw, leviCivitaAdj w f⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, leviCivitaDeriv_zero_apply,
    leviCivitaDeriv_one_apply, leviCivitaAdj_zero_apply, leviCivitaAdj_one_apply]; ring

/-- Squared-norm conformality identity `‖leviCivitaDeriv w dw‖ ^ 2 = 4 * ‖w‖ ^ 2 * ‖dw‖ ^ 2`. -/
theorem norm_leviCivitaDeriv_sq (w dw : EuclideanSpace ℝ (Fin 2)) :
    ‖leviCivitaDeriv w dw‖ ^ 2 = 4 * ‖w‖ ^ 2 * ‖dw‖ ^ 2 := by
  rw [euclidean2_norm_sq, euclidean2_norm_sq, euclidean2_norm_sq,
    leviCivitaDeriv_zero_apply, leviCivitaDeriv_one_apply]; ring

/-- Conformal norm identity `‖leviCivitaDeriv w dw‖ = 2 * ‖w‖ * ‖dw‖`. -/
@[simp, grind =] theorem norm_leviCivitaDeriv (w dw : EuclideanSpace ℝ (Fin 2)) :
    ‖leviCivitaDeriv w dw‖ = 2 * ‖w‖ * ‖dw‖ := by
  have hsq : ‖leviCivitaDeriv w dw‖ ^ 2 = (2 * ‖w‖ * ‖dw‖) ^ 2 := by
    linear_combination norm_leviCivitaDeriv_sq w dw
  have hnn : 0 ≤ 2 * ‖w‖ * ‖dw‖ := by positivity
  nlinarith [norm_nonneg (leviCivitaDeriv w dw)]

/-- Conformal composition identity `(D L(w))^\top (D L(w) dw) = (4 ‖w‖^2) • dw`. -/
@[simp, grind =] theorem leviCivitaAdj_leviCivitaDeriv (w dw : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaAdj w (leviCivitaDeriv w dw) = (4 * ‖w‖ ^ 2) • dw := by
  refine euclidean2_ext ?_ ?_ <;>
    simp only [leviCivitaAdj_zero_apply, leviCivitaAdj_one_apply, leviCivitaDeriv_zero_apply,
      leviCivitaDeriv_one_apply, PiLp.smul_apply, smul_eq_mul, euclidean2_norm_sq] <;> ring

/-- Conformal composition identity `D L(w) ((D L(w))^\top f) = (4 ‖w‖^2) • f`. -/
@[simp, grind =] theorem leviCivitaDeriv_leviCivitaAdj (w f : EuclideanSpace ℝ (Fin 2)) :
    leviCivitaDeriv w (leviCivitaAdj w f) = (4 * ‖w‖ ^ 2) • f := by
  refine euclidean2_ext ?_ ?_ <;>
    simp only [leviCivitaDeriv_zero_apply, leviCivitaDeriv_one_apply, leviCivitaAdj_zero_apply,
      leviCivitaAdj_one_apply, PiLp.smul_apply, smul_eq_mul, euclidean2_norm_sq] <;> ring

/-- Chain rule within a set for composition with `leviCivitaSq`. -/
theorem hasDerivWithinAt_leviCivitaSq_comp {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    {dw : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ} (hw : HasDerivWithinAt w dw s t) :
    HasDerivWithinAt (fun τ ↦ leviCivitaSq (w τ)) (leviCivitaDeriv (w t) dw) s t :=
  hasDerivWithinAt_euclidean2
    ((((hasDerivWithinAt_coord hw 0).pow 2).sub
      ((hasDerivWithinAt_coord hw 1).pow 2)).congr_deriv (by simp; ring))
    ((((hasDerivWithinAt_coord hw 0).const_mul 2).mul
      (hasDerivWithinAt_coord hw 1)).congr_deriv (by simp; ring))

/-- Chain rule for composition with `leviCivitaSq`. -/
theorem hasDerivAt_leviCivitaSq_comp {w : ℝ → EuclideanSpace ℝ (Fin 2)}
    {dw : EuclideanSpace ℝ (Fin 2)} {t : ℝ} (hw : HasDerivAt w dw t) :
    HasDerivAt (fun τ ↦ leviCivitaSq (w τ)) (leviCivitaDeriv (w t) dw) t := by
  rw [← hasDerivWithinAt_univ] at hw ⊢; exact hasDerivWithinAt_leviCivitaSq_comp hw

private lemma hasDerivWithinAt_leviCivitaDeriv {u v : ℝ → EuclideanSpace ℝ (Fin 2)}
    {du dv : EuclideanSpace ℝ (Fin 2)} {s : Set ℝ} {t : ℝ}
    (hu : HasDerivWithinAt u du s t) (hv : HasDerivWithinAt v dv s t) :
    HasDerivWithinAt (fun τ ↦ leviCivitaDeriv (u τ) (v τ))
      (leviCivitaDeriv du (v t) + leviCivitaDeriv (u t) dv) s t :=
  hasDerivWithinAt_euclidean2
    (((((hasDerivWithinAt_coord hu 0).mul (hasDerivWithinAt_coord hv 0)).sub
      ((hasDerivWithinAt_coord hu 1).mul (hasDerivWithinAt_coord hv 1))).const_mul 2).congr_deriv
      (by simp; ring))
    (((((hasDerivWithinAt_coord hu 1).mul (hasDerivWithinAt_coord hv 0)).add
      ((hasDerivWithinAt_coord hu 0).mul (hasDerivWithinAt_coord hv 1))).const_mul 2).congr_deriv
      (by simp; ring))

/-- Second-derivative identity for `leviCivitaSq ∘ w`. -/
theorem hasDerivAt_leviCivitaDeriv_comp {w w' : ℝ → EuclideanSpace ℝ (Fin 2)}
    {ddw : EuclideanSpace ℝ (Fin 2)} {t : ℝ}
    (hw : HasDerivAt w (w' t) t) (hw' : HasDerivAt w' ddw t) :
    HasDerivAt (fun τ ↦ leviCivitaDeriv (w τ) (w' τ))
      (leviCivitaDeriv (w t) ddw + (2 : ℝ) • leviCivitaSq (w' t)) t := by
  rw [← hasDerivWithinAt_univ] at hw hw' ⊢
  exact (hasDerivWithinAt_leviCivitaDeriv hw hw').congr_deriv
    (by rw [leviCivitaDeriv_self, add_comm])

/-! ### 2. Preconnected Sign-Uniqueness and Unwrapped Half-Angle Smooth Lift -/

/-- Uniqueness of continuous nonvanishing Levi-Civita square-root lifts up to global sign on any
preconnected set. -/
theorem eq_or_eq_neg_of_leviCivitaSq_eq {α : Type*} [TopologicalSpace α] {s : Set α}
    (hs : IsPreconnected s) {w₁ w₂ : α → EuclideanSpace ℝ (Fin 2)}
    (hw₁ : ContinuousOn w₁ s) (hw₂ : ContinuousOn w₂ s) (hne : ∀ t ∈ s, w₁ t ≠ 0)
    (heq : ∀ t ∈ s, leviCivitaSq (w₁ t) = leviCivitaSq (w₂ t)) :
    (∀ t ∈ s, w₁ t = w₂ t) ∨ (∀ t ∈ s, w₁ t = -w₂ t) := by
  obtain ⟨hw10, hw11⟩ := continuousOn_euclidean2_iff.1 hw₁
  obtain ⟨hw20, hw21⟩ := continuousOn_euclidean2_iff.1 hw₂
  let φ : α → ℝ := fun t ↦ w₁ t 0 * w₂ t 0 + w₁ t 1 * w₂ t 1
  have hne0 : ∀ t ∈ s, φ t ≠ 0 := fun t ht ↦ by
    have hpos : 0 < ‖w₁ t‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (hne t ht))
    rcases (leviCivitaSq_eq_iff (w₁ t) (w₂ t)).1 (heq t ht) with hw | hw
    · have : φ t = ‖w₁ t‖ ^ 2 := by dsimp [φ]; rw [← hw, euclidean2_norm_sq]; ring
      linarith
    · have hw' : w₂ t = -w₁ t := by rw [hw, neg_neg]
      have : φ t = -‖w₁ t‖ ^ 2 := by
        dsimp [φ]; rw [hw', PiLp.neg_apply, PiLp.neg_apply, euclidean2_norm_sq]; ring
      linarith
  rcases hs.mapsTo_Ioi_or_Iio ((hw10.mul hw20).add (hw11.mul hw21)) hne0 with hgt | hlt
  · refine Or.inl fun t ht ↦ (leviCivitaSq_eq_iff (w₁ t) (w₂ t)).1 (heq t ht) |>.resolve_right ?_
    intro hneg; have hneg' : w₂ t = -w₁ t := by rw [hneg, neg_neg]
    have hle : φ t ≤ 0 := by
      dsimp [φ]; rw [hneg', PiLp.neg_apply, PiLp.neg_apply]
      nlinarith [sq_nonneg (w₁ t 0), sq_nonneg (w₁ t 1)]
    exact not_lt_of_ge hle (hgt ht)
  · refine Or.inr fun t ht ↦ (leviCivitaSq_eq_iff (w₁ t) (w₂ t)).1 (heq t ht) |>.resolve_left ?_
    intro hpos_eq
    have hge : 0 ≤ φ t := by
      dsimp [φ]; rw [← hpos_eq]; nlinarith [sq_nonneg (w₁ t 0), sq_nonneg (w₁ t 1)]
    exact not_lt_of_ge hge (hlt ht)

private def HasC2On (s : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ f' f'' : ℝ → ℝ, (∀ t ∈ s, HasDerivAt f (f' t) t) ∧
    (∀ t ∈ s, HasDerivAt f' (f'' t) t) ∧ ContinuousOn f'' s

private lemma HasC2On.continuousOn {s : Set ℝ} {f : ℝ → ℝ} (hf : HasC2On s f) :
    ContinuousOn f s := by
  obtain ⟨_, _, hd, _, _⟩ := hf; exact fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt

private lemma HasC2On.add {s : Set ℝ} {f g : ℝ → ℝ} (hf : HasC2On s f) (hg : HasC2On s g) :
    HasC2On s (fun t ↦ f t + g t) := by
  obtain ⟨f', f'', hf1, hf2, hfc⟩ := hf; obtain ⟨g', g'', hg1, hg2, hgc⟩ := hg
  exact ⟨fun t ↦ f' t + g' t, fun t ↦ f'' t + g'' t,
    fun t ht ↦ (hf1 t ht).add (hg1 t ht), fun t ht ↦ (hf2 t ht).add (hg2 t ht), hfc.add hgc⟩

private lemma HasC2On.mul {s : Set ℝ} {f g : ℝ → ℝ} (hf : HasC2On s f) (hg : HasC2On s g) :
    HasC2On s (fun t ↦ f t * g t) := by
  have hfc0 := hf.continuousOn; have hgc0 := hg.continuousOn
  obtain ⟨f', f'', hf1, hf2, hfc⟩ := hf; obtain ⟨g', g'', hg1, hg2, hgc⟩ := hg
  have hfc1 : ContinuousOn f' s := fun t ht ↦ (hf2 t ht).continuousAt.continuousWithinAt
  have hgc1 : ContinuousOn g' s := fun t ht ↦ (hg2 t ht).continuousAt.continuousWithinAt
  exact ⟨fun t ↦ f' t * g t + f t * g' t,
    fun t ↦ (f'' t * g t + f' t * g' t) + (f' t * g' t + f t * g'' t),
    fun t ht ↦ (hf1 t ht).mul (hg1 t ht),
    fun t ht ↦ ((hf2 t ht).mul (hg1 t ht)).add ((hf1 t ht).mul (hg2 t ht)),
    ((hfc.mul hgc0).add (hfc1.mul hgc1)).add ((hfc1.mul hgc1).add (hfc0.mul hgc))⟩

private lemma HasC2On.sqrt {s : Set ℝ} {f : ℝ → ℝ} (hf : HasC2On s f)
    (hpos : ∀ t ∈ s, 0 < f t) : HasC2On s (fun t ↦ √(f t)) := by
  obtain ⟨f', f'', hf1, hf2, hfc⟩ := hf
  have hfc1 : ContinuousOn f' s := fun t ht ↦ (hf2 t ht).continuousAt.continuousWithinAt
  let r : ℝ → ℝ := fun t ↦ √(f t)
  have hr1 : ∀ t ∈ s, HasDerivAt r (f' t / (2 * r t)) t :=
    fun t ht ↦ (hf1 t ht).sqrt (hpos t ht).ne'
  have hd_ne : ∀ t ∈ s, 2 * r t ≠ 0 := fun t ht ↦ by positivity [Real.sqrt_pos.2 (hpos t ht)]
  have h2r : ContinuousOn (fun t ↦ 2 * r t) s :=
    continuousOn_const.mul fun t ht ↦ (hr1 t ht).continuousAt.continuousWithinAt
  exact ⟨fun t ↦ f' t / (2 * r t),
    fun t ↦ (f'' t * (2 * r t) - f' t * (2 * (f' t / (2 * r t)))) / (2 * r t) ^ 2,
    hr1, fun t ht ↦ (hf2 t ht).div ((hr1 t ht).const_mul 2) (hd_ne t ht),
    ((hfc.mul h2r).sub (hfc1.mul (continuousOn_const.mul (hfc1.div h2r hd_ne)))).div (h2r.pow 2)
      fun t ht ↦ pow_ne_zero 2 (hd_ne t ht)⟩

private lemma HasC2On.cos_sin {s : Set ℝ} {θ : ℝ → ℝ} (hθ : HasC2On s θ) :
    HasC2On s (fun t ↦ Real.cos (θ t)) ∧ HasC2On s (fun t ↦ Real.sin (θ t)) := by
  have hθc0 := hθ.continuousOn; obtain ⟨θ', θ'', hθ1, hθ2, hθc⟩ := hθ
  have hθc1 : ContinuousOn θ' s := fun t ht ↦ (hθ2 t ht).continuousAt.continuousWithinAt
  have hcs := Real.continuous_cos.comp_continuousOn hθc0
  have hsn := Real.continuous_sin.comp_continuousOn hθc0
  exact ⟨⟨fun t ↦ -Real.sin (θ t) * θ' t,
      fun t ↦ -(Real.cos (θ t) * θ' t) * θ' t + (-Real.sin (θ t)) * θ'' t,
      fun t ht ↦ (hθ1 t ht).cos, fun t ht ↦ (hθ1 t ht).sin.neg.mul (hθ2 t ht),
      ((hcs.mul hθc1).neg.mul hθc1).add (hsn.neg.mul hθc)⟩,
    ⟨fun t ↦ Real.cos (θ t) * θ' t,
      fun t ↦ (-Real.sin (θ t) * θ' t) * θ' t + Real.cos (θ t) * θ'' t,
      fun t ht ↦ (hθ1 t ht).sin, fun t ht ↦ (hθ1 t ht).cos.mul (hθ2 t ht),
      ((hsn.neg.mul hθc1).mul hθc1).add (hcs.mul hθc)⟩⟩

private lemma exists_polar_angle_of_ne_zero {w₀ : EuclideanSpace ℝ (Fin 2)} (hw₀ : w₀ ≠ 0) :
    ∃ θ₀ : ℝ, ‖w₀‖ * Real.cos θ₀ = w₀ 0 ∧ ‖w₀‖ * Real.sin θ₀ = w₀ 1 := by
  have hnorm : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have habs0 : |w₀ 0| ≤ ‖w₀‖ := by
    have hsq : |w₀ 0| ^ 2 ≤ ‖w₀‖ ^ 2 := by
      rw [sq_abs, euclidean2_norm_sq]; linarith [sq_nonneg (w₀ 1)]
    nlinarith [abs_nonneg (w₀ 0), norm_nonneg w₀]
  have hsin_sq : 1 - (w₀ 0 / ‖w₀‖) ^ 2 = (w₀ 1 / ‖w₀‖) ^ 2 := by
    have hns := euclidean2_norm_sq w₀; field_simp [hnorm.ne']; linarith
  let α := Real.arccos (w₀ 0 / ‖w₀‖)
  have hcos : Real.cos α = w₀ 0 / ‖w₀‖ := Real.cos_arccos
    ((le_div_iff₀ hnorm).2 (by linarith [neg_le_of_abs_le habs0]))
    ((div_le_one hnorm).2 (le_of_abs_le habs0))
  have hsin : Real.sin α = |w₀ 1| / ‖w₀‖ := by
    rw [Real.sin_arccos, hsin_sq, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hnorm]
  by_cases hw1 : 0 ≤ w₀ 1
  · exact ⟨α, by rw [hcos]; field_simp [hnorm.ne'],
      by rw [hsin, abs_of_nonneg hw1]; field_simp [hnorm.ne']⟩
  · push Not at hw1
    exact ⟨-α, by rw [Real.cos_neg, hcos]; field_simp [hnorm.ne'],
      by rw [Real.sin_neg, hsin, abs_of_neg hw1]; field_simp [hnorm.ne']⟩

private lemma leviCivitaSq_polar_eq {z z' : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a < b)
    (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0) (hz : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t) {θ : ℝ → ℝ}
    (hθ : ∀ t ∈ Ioo a b, HasDerivAt θ ((z t 0 * z' t 1 - z t 1 * z' t 0) / (2 * ‖z t‖ ^ 2)) t)
    (ht₀_eq : leviCivitaSq !₂[√‖z ((a + b) / 2)‖ * Real.cos (θ ((a + b) / 2)),
      √‖z ((a + b) / 2)‖ * Real.sin (θ ((a + b) / 2))] = z ((a + b) / 2))
    {t : ℝ} (ht : t ∈ Ioo a b) :
    leviCivitaSq !₂[√‖z t‖ * Real.cos (θ t), √‖z t‖ * Real.sin (θ t)] = z t := by
  let t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  have hpolar : ∀ x, leviCivitaSq !₂[√‖z x‖ * Real.cos (θ x), √‖z x‖ * Real.sin (θ x)] =
      !₂[‖z x‖ * Real.cos (2 * θ x), ‖z x‖ * Real.sin (2 * θ x)] := fun x ↦ by
    have hr2 : √‖z x‖ ^ 2 = ‖z x‖ := Real.sq_sqrt (norm_nonneg _)
    refine euclidean2_ext ?_ ?_ <;>
      simp only [leviCivitaSq_zero_apply, leviCivitaSq_one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Real.cos_two_mul', Real.sin_two_mul]
    · linear_combination (Real.cos (θ x) ^ 2 - Real.sin (θ x) ^ 2) * hr2
    · linear_combination 2 * Real.sin (θ x) * Real.cos (θ x) * hr2
  let E : ℝ → ℝ := fun x ↦
    (Real.cos (2 * θ x) - z x 0 / ‖z x‖) ^ 2 + (Real.sin (2 * θ x) - z x 1 / ‖z x‖) ^ 2
  have hE_deriv : ∀ x ∈ Ioo a b, HasDerivAt E 0 x := fun x hx ↦ by
    have hzn : 0 < ‖z x‖ := norm_pos_iff.2 (hz_ne x hx)
    have hns := euclidean2_norm_sq (z x)
    have hnorm_d : HasDerivAt (fun τ ↦ ‖z τ‖) ((z x 0 * z' x 0 + z x 1 * z' x 1) / ‖z x‖) x := by
      have heq : (fun τ ↦ ‖z τ‖) = fun τ ↦ √(z τ 0 ^ 2 + z τ 1 ^ 2) := by
        ext τ; rw [← euclidean2_norm_sq, Real.sqrt_sq (norm_nonneg _)]
      rw [heq]; refine ((((hasDerivAt_coord (hz x hx) 0).pow 2).add
        ((hasDerivAt_coord (hz x hx) 1).pow 2)).sqrt
        (by
          simp only [Pi.add_apply, Pi.pow_apply]
          rw [← hns]; exact (sq_pos_of_pos hzn).ne')).congr_deriv ?_
      simp only [Pi.add_apply, Pi.pow_apply]; rw [← hns, Real.sqrt_sq hzn.le]; ring
    let ωx := (z x 0 * z' x 1 - z x 1 * z' x 0) / (2 * ‖z x‖ ^ 2)
    have hu_d : HasDerivAt (fun τ ↦ z τ 0 / ‖z τ‖) (-2 * ωx * (z x 1 / ‖z x‖)) x :=
      ((hasDerivAt_coord (hz x hx) 0).div hnorm_d hzn.ne').congr_deriv
        (by dsimp only [ωx]; field_simp [hzn.ne']; rw [hns]; ring)
    have hv_d : HasDerivAt (fun τ ↦ z τ 1 / ‖z τ‖) (2 * ωx * (z x 0 / ‖z x‖)) x :=
      ((hasDerivAt_coord (hz x hx) 1).div hnorm_d hzn.ne').congr_deriv
        (by dsimp only [ωx]; field_simp [hzn.ne']; rw [hns]; ring)
    have hc_d : HasDerivAt (fun τ ↦ Real.cos (2 * θ τ)) (-2 * ωx * Real.sin (2 * θ x)) x :=
      (((hθ x hx).const_mul 2).cos).congr_deriv (by dsimp only [ωx]; ring)
    have hs_d : HasDerivAt (fun τ ↦ Real.sin (2 * θ τ)) (2 * ωx * Real.cos (2 * θ x)) x :=
      (((hθ x hx).const_mul 2).sin).congr_deriv (by dsimp only [ωx]; ring)
    exact (((hc_d.sub hu_d).pow 2).add ((hs_d.sub hv_d).pow 2)).congr_deriv
      (by simp only [Pi.sub_apply]; ring)
  have hE_t₀ : E t₀ = 0 := by
    have hzn0 : ‖z t₀‖ ≠ 0 := norm_ne_zero_iff.2 (hz_ne t₀ ht₀)
    have hp0 := (hpolar t₀).symm.trans ht₀_eq
    have hc0 : Real.cos (2 * θ t₀) = z t₀ 0 / ‖z t₀‖ := by
      have h := congr_arg (· 0) hp0; simp only [Matrix.cons_val_zero] at h
      rwa [eq_div_iff hzn0, mul_comm]
    have hs0 : Real.sin (2 * θ t₀) = z t₀ 1 / ‖z t₀‖ := by
      have h := congr_arg (· 1) hp0; simp only [Matrix.cons_val_one] at h
      rwa [eq_div_iff hzn0, mul_comm]
    dsimp [E]; rw [hc0, hs0]; ring
  have hEt : E t = 0 := by
    rw [isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun x hx ↦ (hE_deriv x hx).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ (hE_deriv x hx).deriv) ht ht₀, hE_t₀]
  have hzn : ‖z t‖ ≠ 0 := norm_ne_zero_iff.2 (hz_ne t ht)
  have hc_eq : Real.cos (2 * θ t) = z t 0 / ‖z t‖ := by
    nlinarith [sq_nonneg (Real.cos (2 * θ t) - z t 0 / ‖z t‖),
      sq_nonneg (Real.sin (2 * θ t) - z t 1 / ‖z t‖)]
  have hs_eq : Real.sin (2 * θ t) = z t 1 / ‖z t‖ := by
    nlinarith [sq_nonneg (Real.cos (2 * θ t) - z t 0 / ‖z t‖),
      sq_nonneg (Real.sin (2 * θ t) - z t 1 / ‖z t‖)]
  rw [hpolar t]; refine euclidean2_ext ?_ ?_ <;> simp [hc_eq, hs_eq, mul_div_cancel₀ _ hzn]

/-- Smooth $C^2$ unwrapped half-angle square-root lift of a nonvanishing $C^2$ planar trajectory on
an open interval `Set.Ioo a b`. -/
theorem exists_hasDerivAt_leviCivitaSq_lift {a b : ℝ} (hab : a < b)
    {z z' z'' : ℝ → EuclideanSpace ℝ (Fin 2)} (hz_ne : ∀ t ∈ Ioo a b, z t ≠ 0)
    (hz : ∀ t ∈ Ioo a b, HasDerivAt z (z' t) t) (hz' : ∀ t ∈ Ioo a b, HasDerivAt z' (z'' t) t)
    (hz'' : ContinuousOn z'' (Ioo a b)) :
    ∃ w w' w'' : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ∈ Ioo a b, leviCivitaSq (w t) = z t) ∧ (∀ t ∈ Ioo a b, HasDerivAt w (w' t) t) ∧
      (∀ t ∈ Ioo a b, HasDerivAt w' (w'' t) t) ∧ ContinuousOn w'' (Ioo a b) := by
  let s := Ioo a b; let t₀ := (a + b) / 2
  have ht₀ : t₀ ∈ s := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  obtain ⟨hz''0, hz''1⟩ := continuousOn_euclidean2_iff.1 hz''
  have hz0_c2 : HasC2On s (fun t ↦ z t 0) :=
    ⟨fun t ↦ z' t 0, fun t ↦ z'' t 0, fun t ht ↦ hasDerivAt_coord (hz t ht) 0,
      fun t ht ↦ hasDerivAt_coord (hz' t ht) 0, hz''0⟩
  have hz1_c2 : HasC2On s (fun t ↦ z t 1) :=
    ⟨fun t ↦ z' t 1, fun t ↦ z'' t 1, fun t ht ↦ hasDerivAt_coord (hz t ht) 1,
      fun t ht ↦ hasDerivAt_coord (hz' t ht) 1, hz''1⟩
  have hR_pos : ∀ t ∈ s, 0 < ‖z t‖ ^ 2 := fun t ht ↦ sq_pos_of_pos (norm_pos_iff.2 (hz_ne t ht))
  have hR_c2 : HasC2On s (fun t ↦ ‖z t‖ ^ 2) := by
    have heq : (fun t ↦ ‖z t‖ ^ 2) = fun t ↦ z t 0 * z t 0 + z t 1 * z t 1 := by
      ext t; rw [euclidean2_norm_sq]; ring
    rw [heq]; exact (hz0_c2.mul hz0_c2).add (hz1_c2.mul hz1_c2)
  have hr_c2 : HasC2On s (fun t ↦ √‖z t‖) := by
    have hnorm_c2 : HasC2On s (fun t ↦ ‖z t‖) := by
      have heq : (fun t : ℝ ↦ ‖z t‖) = fun t ↦ √(‖z t‖ ^ 2) := by
        ext t; exact (Real.sqrt_sq (norm_nonneg (z t))).symm
      rw [heq]; exact hR_c2.sqrt hR_pos
    exact hnorm_c2.sqrt fun t ht ↦ norm_pos_iff.2 (hz_ne t ht)
  obtain ⟨w₀, hw₀_sq⟩ := exists_leviCivitaSq_eq (z t₀)
  obtain ⟨θ₀, hθ₀_cos, hθ₀_sin⟩ := exists_polar_angle_of_ne_zero
    (fun (h0 : w₀ = 0) ↦ hz_ne t₀ ht₀ (by rw [← hw₀_sq, h0, leviCivitaSq_zero]))
  let ω : ℝ → ℝ := fun τ ↦ (z τ 0 * z' τ 1 - z τ 1 * z' τ 0) / (2 * ‖z τ‖ ^ 2)
  have hω_deriv : ∃ ω' : ℝ → ℝ, (∀ t ∈ s, HasDerivAt ω (ω' t) t) ∧ ContinuousOn ω' s := by
    have hzc0 := hz0_c2.continuousOn; have hzc1 := hz1_c2.continuousOn
    have hz'c0 : ContinuousOn (fun t ↦ z' t 0) s :=
      fun t ht ↦ (hasDerivAt_coord (hz' t ht) 0).continuousAt.continuousWithinAt
    have hz'c1 : ContinuousOn (fun t ↦ z' t 1) s :=
      fun t ht ↦ (hasDerivAt_coord (hz' t ht) 1).continuousAt.continuousWithinAt
    have hN : ∀ t ∈ s, HasDerivAt (fun τ ↦ z τ 0 * z' τ 1 - z τ 1 * z' τ 0)
        (z t 0 * z'' t 1 - z t 1 * z'' t 0) t := fun t ht ↦
      (((hasDerivAt_coord (hz t ht) 0).mul (hasDerivAt_coord (hz' t ht) 1)).sub
        ((hasDerivAt_coord (hz t ht) 1).mul (hasDerivAt_coord (hz' t ht) 0))).congr_deriv
        (by dsimp only; ring)
    have hD : ∀ t ∈ s, HasDerivAt (fun τ ↦ 2 * ‖z τ‖ ^ 2)
        (4 * (z t 0 * z' t 0 + z t 1 * z' t 1)) t := fun t ht ↦ by
      have heq : (fun τ ↦ 2 * ‖z τ‖ ^ 2) = fun τ ↦ 2 * (z τ 0 ^ 2 + z τ 1 ^ 2) := by
        ext τ; rw [euclidean2_norm_sq]
      rw [heq]
      exact ((((hasDerivAt_coord (hz t ht) 0).pow 2).add
        ((hasDerivAt_coord (hz t ht) 1).pow 2)).const_mul 2).congr_deriv (by dsimp only; ring)
    have hD_ne : ∀ t ∈ s, 2 * ‖z t‖ ^ 2 ≠ 0 := fun t ht ↦ by positivity [hR_pos t ht]
    have hDc : ContinuousOn (fun t ↦ 2 * ‖z t‖ ^ 2) s := continuousOn_const.mul hR_c2.continuousOn
    exact ⟨fun t ↦ ((z t 0 * z'' t 1 - z t 1 * z'' t 0) * (2 * ‖z t‖ ^ 2) -
        (z t 0 * z' t 1 - z t 1 * z' t 0) * (4 * (z t 0 * z' t 0 + z t 1 * z' t 1))) /
        (2 * ‖z t‖ ^ 2) ^ 2, fun t ht ↦ (hN t ht).div (hD t ht) (hD_ne t ht),
      ((((hzc0.mul hz''1).sub (hzc1.mul hz''0)).mul hDc).sub
        (((hzc0.mul hz'c1).sub (hzc1.mul hz'c0)).mul
          (continuousOn_const.mul ((hzc0.mul hz'c0).add (hzc1.mul hz'c1))))).div
        (hDc.pow 2) fun t ht ↦ pow_ne_zero 2 (hD_ne t ht)⟩
  obtain ⟨ω', hω1, hω'c⟩ := hω_deriv
  have hω_cont : ContinuousOn ω s := fun t ht ↦ (hω1 t ht).continuousAt.continuousWithinAt
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ τ in t₀..t, ω τ
  have hθ_deriv : ∀ t ∈ s, HasDerivAt θ (ω t) t := fun t ht ↦
    ((hasDerivAt_const t θ₀).add (intervalIntegral.integral_hasDerivAt_right
      ((hω_cont.mono (Icc_subset_Ioo (lt_min ht₀.1 ht.1) (max_lt ht₀.2 ht.2))).intervalIntegrable)
      (hω_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hω_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2)))).congr_deriv (zero_add _)
  have hθ_c2 : HasC2On s θ := ⟨ω, ω', hθ_deriv, hω1, hω'c⟩
  obtain ⟨hcos_c2, hsin_c2⟩ := hθ_c2.cos_sin
  obtain ⟨w0', w0'', hw0_1, hw0_2, hw0_c⟩ := hr_c2.mul hcos_c2
  obtain ⟨w1', w1'', hw1_1, hw1_2, hw1_c⟩ := hr_c2.mul hsin_c2
  let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ !₂[√‖z t‖ * Real.cos (θ t), √‖z t‖ * Real.sin (θ t)]
  have hsq_t₀ : leviCivitaSq (w ((a + b) / 2)) = z ((a + b) / 2) := by
    have hr_t₀ : √‖z t₀‖ = ‖w₀‖ := by
      rw [← hw₀_sq, norm_leviCivitaSq, Real.sqrt_sq (norm_nonneg w₀)]
    have hw_t₀ : w t₀ = w₀ := euclidean2_ext (by simp [w, θ, hr_t₀, hθ₀_cos])
      (by simp [w, θ, hr_t₀, hθ₀_sin])
    change leviCivitaSq (w t₀) = z t₀; rw [hw_t₀, hw₀_sq]
  refine ⟨w, fun t ↦ !₂[w0' t, w1' t], fun t ↦ !₂[w0'' t, w1'' t],
    fun t ht ↦ leviCivitaSq_polar_eq hab hz_ne hz hθ_deriv hsq_t₀ ht,
    fun t ht ↦ hasDerivAt_euclidean2 (by simpa [w] using hw0_1 t ht)
      (by simpa [w] using hw1_1 t ht),
    fun t ht ↦ hasDerivAt_euclidean2 (by simpa using hw0_2 t ht) (by simpa using hw1_2 t ht), ?_⟩
  rw [continuousOn_euclidean2_iff]; exact ⟨by simpa using hw0_c, by simpa using hw1_c⟩

/-! ### 3. Sundman Singular-ODE Integrability, Time Change, and Endpoint Extension -/

/-- Sundman singular-ODE integrability at a right-hand collision $0^+$. -/
theorem intervalIntegrable_inv_sqrt_of_second_deriv_ge {r_sq d₁ d₂ : ℝ → ℝ} {δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hr0 : Tendsto r_sq (𝓝[>] 0) (𝓝 0))
    (hr_pos : ∀ t ∈ Ioo 0 δ, 0 < r_sq t) (hd₁ : ∀ t ∈ Ioo 0 δ, HasDerivAt r_sq (d₁ t) t)
    (hd₂ : ∀ t ∈ Ioo 0 δ, HasDerivAt d₁ (d₂ t) t) (hbound : ∀ t ∈ Ioo 0 δ, c / √(r_sq t) ≤ d₂ t) :
    IntervalIntegrable (fun t ↦ (4 * √(r_sq t))⁻¹) volume 0 δ := by
  have hd₂_pos : ∀ t ∈ Ioo 0 δ, 0 < d₂ t := fun t ht ↦
    lt_of_lt_of_le (div_pos hc (Real.sqrt_pos.2 (hr_pos t ht))) (hbound t ht)
  have hd₁_cont : ContinuousOn d₁ (Ioo 0 δ) :=
    fun t ht ↦ (hd₂ t ht).continuousAt.continuousWithinAt
  have hr_cont : ContinuousOn r_sq (Ioo 0 δ) :=
    fun t ht ↦ (hd₁ t ht).continuousAt.continuousWithinAt
  have hd₁_mono : StrictMonoOn d₁ (Ioo 0 δ) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 δ) hd₁_cont
      (by rw [isOpen_Ioo.interior_eq]; exact fun t ht ↦ (hd₂ t ht).hasDerivWithinAt)
      (by rw [isOpen_Ioo.interior_eq]; exact hd₂_pos)
  have hd₁_pos : ∀ t ∈ Ioo 0 δ, 0 < d₁ t := fun t₁ ht₁ ↦ by
    by_contra! hle; let t₂ := t₁ / 2
    have ht₂ : t₂ ∈ Ioo 0 δ := ⟨by dsimp [t₂]; linarith [ht₁.1], by dsimp [t₂]; linarith [ht₁.2]⟩
    have hd₁_t₂ : d₁ t₂ < 0 :=
      lt_of_lt_of_le (hd₁_mono ht₂ ht₁ (by dsimp [t₂]; linarith [ht₁.1])) hle
    have hanti : ∀ t ∈ Ioo 0 t₂, r_sq t₂ ≤ r_sq t := fun t ht ↦ by
      have hsub : Icc t t₂ ⊆ Ioo 0 δ :=
        fun x hx ↦ ⟨lt_of_lt_of_le ht.1 hx.1, lt_of_le_of_lt hx.2 ht₂.2⟩
      have hneg_mono : MonotoneOn (fun x ↦ -r_sq x) (Icc t t₂) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t t₂) (hr_cont.neg.mono hsub)
          (by rw [interior_Icc]
              exact fun x hx ↦ (hd₁ x (hsub (Ioo_subset_Icc_self hx))).neg.hasDerivWithinAt)
          (by rw [interior_Icc]; intro x hx
              linarith [hd₁_mono (hsub (Ioo_subset_Icc_self hx)) ht₂ hx.2])
      linarith [hneg_mono (left_mem_Icc.2 ht.2.le) (right_mem_Icc.2 ht.2.le) ht.2.le]
    obtain ⟨t, hlt, ht_mem⟩ :=
      ((hr0.eventually (Iio_mem_nhds (hr_pos t₂ ht₂))).and (Ioo_mem_nhdsGT ht₂.1)).exists
    exact not_lt_of_ge (hanti t ht_mem) hlt
  have hr_mono : StrictMonoOn r_sq (Ioo 0 δ) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo 0 δ) hr_cont
      (by rw [isOpen_Ioo.interior_eq]; exact fun t ht ↦ (hd₁ t ht).hasDerivWithinAt)
      (by rw [isOpen_Ioo.interior_eq]; exact hd₁_pos)
  let t₀ := δ / 2; have ht₀ : t₀ ∈ Ioo 0 δ := ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
  let f : ℝ → ℝ := fun t ↦ (4 * √(r_sq t))⁻¹
  have hf_cont : ContinuousOn f (Ioo 0 δ) :=
    ContinuousOn.inv₀ (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hr_cont))
      fun t ht ↦ by positivity [Real.sqrt_pos.2 (hr_pos t ht)]
  have hint_right : IntervalIntegrable f volume t₀ δ := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht₀.2.le]
    have hsub : Ioo t₀ δ ⊆ Ioo 0 δ := Ioo_subset_Ioo_left ht₀.1.le
    refine IntegrableOn.of_bound measure_Ioo_lt_top
      ((hf_cont.mono hsub).aestronglyMeasurable measurableSet_Ioo) (4 * √(r_sq t₀))⁻¹ ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hpos0 : 0 < 4 * √(r_sq t₀) := by positivity [Real.sqrt_pos.2 (hr_pos t₀ ht₀)]
    have hpost : 0 < 4 * √(r_sq t) := by positivity [Real.sqrt_pos.2 (hr_pos t (hsub ht))]
    rw [Real.norm_of_nonneg (inv_nonneg.2 hpost.le)]
    exact inv_anti₀ hpos0 (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (hr_mono ht₀ (hsub ht) ht.1).le) (by positivity))
  have hint_left : IntervalIntegrable f volume 0 t₀ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht₀.1.le]
    let g : ℝ → ℝ := fun u ↦ c / √(r_sq u)
    have hg_cont : ContinuousOn g (Ioo 0 δ) :=
      continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn hr_cont)
        fun t ht ↦ (Real.sqrt_pos.2 (hr_pos t ht)).ne'
    let H : ℝ → ℝ := fun t ↦ ∫ u in t₀..t, g u
    have hH_deriv : ∀ t ∈ Ioo 0 δ, HasDerivAt H (g t) t := fun t ht ↦
      intervalIntegral.integral_hasDerivAt_right
        ((hg_cont.mono (Icc_subset_Ioo (lt_min ht₀.1 ht.1) (max_lt ht₀.2 ht.2))).intervalIntegrable)
        (hg_cont.stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hg_cont.continuousAt (Ioo_mem_nhds ht.1 ht.2))
    have hdiff_mono : MonotoneOn (fun t ↦ d₁ t - H t) (Ioo 0 δ) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo 0 δ)
        (hd₁_cont.sub fun t ht ↦ (hH_deriv t ht).continuousAt.continuousWithinAt)
        (by
          rw [isOpen_Ioo.interior_eq]
          exact fun t ht ↦ ((hd₂ t ht).sub (hH_deriv t ht)).hasDerivWithinAt)
        (by rw [isOpen_Ioo.interior_eq]; intro t ht; linarith [hbound t ht])
    let aseq : ℕ → ℝ := fun n ↦ t₀ / (n + 2 : ℝ)
    have haseq_mem : ∀ n, aseq n ∈ Ioo 0 t₀ := fun n ↦
      ⟨by dsimp [aseq]; positivity [ht₀.1],
        div_lt_self ht₀.1 (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])⟩
    have haseq_tend : Tendsto aseq atTop (𝓝 0) := by
      simpa [aseq] using tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded_left (I := d₁ t₀ / (4 * c))
      (a := aseq) (fun n ↦ ?_) haseq_tend (Eventually.of_forall fun n ↦ ?_)
    · have hsub : Icc (aseq n) t₀ ⊆ Ioo 0 δ :=
        fun x hx ↦ ⟨lt_of_lt_of_le (haseq_mem n).1 hx.1, lt_of_le_of_lt hx.2 ht₀.2⟩
      exact (hf_cont.mono hsub).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · have han := haseq_mem n; have han_δ : aseq n ∈ Ioo 0 δ := ⟨han.1, han.2.trans ht₀.2⟩
      have hle : d₁ (aseq n) - H (aseq n) ≤ d₁ t₀ - H t₀ := hdiff_mono han_δ ht₀ han.2.le
      have hHt₀ : H t₀ = 0 := by simp [H]
      have hH_symm : ∫ u in aseq n..t₀, g u = -H (aseq n) := intervalIntegral.integral_symm t₀ _
      have hg_eq : ∫ u in aseq n..t₀, g u = (4 * c) * ∫ u in aseq n..t₀, f u := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun u _ ↦ by dsimp [g, f]; field_simp
      have hnorm_eq : (∫ u in Ioc (aseq n) t₀, ‖f u‖) = ∫ u in aseq n..t₀, f u := by
        rw [← intervalIntegral.integral_of_le han.2.le]
        exact intervalIntegral.integral_congr fun u _ ↦
          Real.norm_of_nonneg (by dsimp [f]; positivity [Real.sqrt_nonneg (r_sq u)])
      rw [hnorm_eq, le_div_iff₀ (by positivity), mul_comm]; linarith [hd₁_pos (aseq n) han_δ]
  exact hint_left.trans hint_right

/-- Sundman singular-ODE integrability at a left-hand collision $T^-$ on $(T - \delta, T)$. -/
theorem intervalIntegrable_inv_sqrt_of_second_deriv_ge_nhdsLT {r_sq d₁ d₂ : ℝ → ℝ} {T δ c : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hrT : Tendsto r_sq (𝓝[<] T) (𝓝 0))
    (hr_pos : ∀ t ∈ Ioo (T - δ) T, 0 < r_sq t) (hd₁ : ∀ t ∈ Ioo (T - δ) T, HasDerivAt r_sq (d₁ t) t)
    (hd₂ : ∀ t ∈ Ioo (T - δ) T, HasDerivAt d₁ (d₂ t) t)
    (hbound : ∀ t ∈ Ioo (T - δ) T, c / √(r_sq t) ≤ d₂ t) :
    IntervalIntegrable (fun t ↦ (4 * √(r_sq t))⁻¹) volume (T - δ) T := by
  have hmem : ∀ {u : ℝ}, u ∈ Ioo 0 δ → T - u ∈ Ioo (T - δ) T :=
    fun hu ↦ ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hsub_tend : Tendsto (fun u ↦ T - u) (𝓝[>] (0 : ℝ)) (𝓝[<] T) :=
    tendsto_nhdsWithin_iff.2 ⟨((continuous_const.sub continuous_id').tendsto' 0 T
      (sub_zero T)).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u); exact sub_lt_self T hu⟩
  have hrefl : IntervalIntegrable (fun u ↦ (4 * √(r_sq (T - u)))⁻¹) volume 0 δ :=
    intervalIntegrable_inv_sqrt_of_second_deriv_ge
      (d₁ := fun u ↦ -d₁ (T - u)) (d₂ := fun u ↦ d₂ (T - u)) hδ hc (hrT.comp hsub_tend)
      (fun u hu ↦ hr_pos (T - u) (hmem hu))
      (fun u hu ↦ ((hd₁ (T - u) (hmem hu)).comp u
        ((hasDerivAt_const u T).sub (hasDerivAt_id u))).congr_deriv (by ring))
      (fun u hu ↦ (((hd₂ (T - u) (hmem hu)).comp u
        ((hasDerivAt_const u T).sub (hasDerivAt_id u))).neg).congr_deriv (by ring))
      (fun u hu ↦ hbound (T - u) (hmem hu))
  simpa using (hrefl.comp_sub_left T).symm

/-- Two-sided collision-to-collision Sundman integrability on `0..T`. -/
theorem intervalIntegrable_inv_sqrt_of_second_deriv_ge_two_sided
    {r_sq d₁ d₂ : ℝ → ℝ} {T δ₁ δ₂ c₁ c₂ : ℝ}
    (hδ₁ : 0 < δ₁) (hδ₁T : δ₁ ≤ T) (hδ₂ : 0 < δ₂) (hδ₂T : δ₂ ≤ T) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hr0 : Tendsto r_sq (𝓝[>] 0) (𝓝 0)) (hrT : Tendsto r_sq (𝓝[<] T) (𝓝 0))
    (hr_pos : ∀ t ∈ Ioo 0 T, 0 < r_sq t) (hd₁ : ∀ t ∈ Ioo 0 T, HasDerivAt r_sq (d₁ t) t)
    (hd₂ : ∀ t ∈ Ioo 0 T, HasDerivAt d₁ (d₂ t) t)
    (hb₁ : ∀ t ∈ Ioo 0 δ₁, c₁ / √(r_sq t) ≤ d₂ t)
    (hb₂ : ∀ t ∈ Ioo (T - δ₂) T, c₂ / √(r_sq t) ≤ d₂ t) :
    IntervalIntegrable (fun t ↦ (4 * √(r_sq t))⁻¹) volume 0 T := by
  let η₁ := δ₁ / 2; let η₂ := δ₂ / 2
  have hη₁ : 0 < η₁ := by dsimp [η₁]; linarith
  have hη₂ : 0 < η₂ := by dsimp [η₂]; linarith
  have hsub1 : Ioo 0 η₁ ⊆ Ioo 0 T := Ioo_subset_Ioo_right (by dsimp [η₁]; linarith)
  have hsub2 : Ioo (T - η₂) T ⊆ Ioo 0 T := Ioo_subset_Ioo_left (by dsimp [η₂]; linarith)
  have h1 := intervalIntegrable_inv_sqrt_of_second_deriv_ge hη₁ hc₁ hr0
    (fun t ht ↦ hr_pos t (hsub1 ht)) (fun t ht ↦ hd₁ t (hsub1 ht)) (fun t ht ↦ hd₂ t (hsub1 ht))
    (fun t ht ↦ hb₁ t ⟨ht.1, lt_trans ht.2 (by dsimp [η₁]; linarith)⟩)
  have h3 := intervalIntegrable_inv_sqrt_of_second_deriv_ge_nhdsLT hη₂ hc₂ hrT
    (fun t ht ↦ hr_pos t (hsub2 ht)) (fun t ht ↦ hd₁ t (hsub2 ht)) (fun t ht ↦ hd₂ t (hsub2 ht))
    (fun t ht ↦ hb₂ t ⟨lt_of_le_of_lt (by dsimp [η₂]; linarith) ht.1, ht.2⟩)
  have hsub_mid : uIcc η₁ (T - η₂) ⊆ Ioo 0 T := by
    rw [uIcc_of_le (by dsimp [η₁, η₂]; linarith)]
    exact fun t ht ↦ ⟨lt_of_lt_of_le hη₁ ht.1, lt_of_le_of_lt ht.2 (by linarith)⟩
  have h2 : IntervalIntegrable (fun t ↦ (4 * √(r_sq t))⁻¹) volume η₁ (T - η₂) :=
    (ContinuousOn.inv₀ (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn
      fun t ht ↦ (hd₁ t (hsub_mid ht)).continuousAt.continuousWithinAt)) fun t ht ↦
      mul_ne_zero (by norm_num) (Real.sqrt_pos.2 (hr_pos t (hsub_mid ht))).ne').intervalIntegrable
  exact (h1.trans h2).trans h3

/-- Integral Sundman time-change map $\tau(s) = \int_0^s g(u)\, du$. -/
def sundmanTime (g : ℝ → ℝ) (s : ℝ) : ℝ := ∫ u in (0 : ℝ)..s, g u

lemma sundmanTime_def (g : ℝ → ℝ) (s : ℝ) : sundmanTime g s = ∫ u in (0 : ℝ)..s, g u := by rfl

@[simp, grind =] lemma sundmanTime_zero (g : ℝ → ℝ) : sundmanTime g 0 = 0 := by
  simp [sundmanTime_def]

private lemma hasDerivWithinAt_sundmanTime_Icc {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 ≤ S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) {s : ℝ} (hs : s ∈ Icc 0 S_max) :
    HasDerivWithinAt (sundmanTime g) (g s) (Icc 0 S_max) s := by
  let g_ext : ℝ → ℝ := fun u ↦ g (projIcc 0 S_max hS u)
  have hg_ext : Continuous g_ext := hg_cont.comp_continuous
    (continuous_subtypeVal.comp continuous_projIcc) fun u ↦ (projIcc 0 S_max hS u).property
  have hF := intervalIntegral.integral_hasDerivAt_right (hg_ext.intervalIntegrable 0 s)
    (hg_ext.stronglyMeasurableAtFilter volume (𝓝 s)) hg_ext.continuousAt
  have heq : EqOn (sundmanTime g) (fun x ↦ ∫ u in (0 : ℝ)..x, g_ext u) (Icc 0 S_max) :=
    fun x hx ↦ intervalIntegral.integral_congr fun u hu ↦ by
      rw [uIcc_of_le hx.1] at hu; simp [g_ext, projIcc_of_mem hS ⟨hu.1, hu.2.trans hx.2⟩]
  exact ((show g_ext s = g s by simp [g_ext, projIcc_of_mem hS hs]) ▸
    hF.hasDerivWithinAt).congr heq (heq hs)

private lemma continuousOn_sundmanTime {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 ≤ S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) : ContinuousOn (sundmanTime g) (Icc 0 S_max) :=
  fun _ hs ↦ (hasDerivWithinAt_sundmanTime_Icc hS hg_cont hs).continuousWithinAt

private lemma hasDerivAt_sundmanTime {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) {s : ℝ} (hs : s ∈ Ioo 0 S_max) :
    HasDerivAt (sundmanTime g) (g s) s :=
  (hasDerivWithinAt_sundmanTime_Icc hS.le hg_cont (Ioo_subset_Icc_self hs)).hasDerivAt
    (Icc_mem_nhds hs.1 hs.2)

/-- Strict monotonicity of `sundmanTime g` on `Set.Icc 0 S_max`. -/
theorem strictMonoOn_sundmanTime {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s) :
    StrictMonoOn (sundmanTime g) (Icc 0 S_max) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 S_max) (continuousOn_sundmanTime hS.le hg_cont)
    (by rw [interior_Icc]; exact fun s hs ↦ (hasDerivAt_sundmanTime hS hg_cont hs).hasDerivWithinAt)
    (by rw [interior_Icc]; exact hg_pos)

/-- Positivity of the total physical time `T_max = sundmanTime g S_max > 0`. -/
theorem sundmanTime_pos {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s) :
    0 < sundmanTime g S_max := by
  simpa [sundmanTime_zero] using
    strictMonoOn_sundmanTime hS hg_cont hg_pos ⟨le_rfl, hS.le⟩ ⟨hS.le, le_rfl⟩ hS

/-- Inverse time-change map $\sigma : [0, T_{\max}] \to [0, S_{\max}]$ of `sundmanTime g`. -/
def sundmanInv (g : ℝ → ℝ) (S_max t : ℝ) : ℝ := sInf {s ∈ Icc 0 S_max | t ≤ sundmanTime g s}

lemma sundmanInv_def (g : ℝ → ℝ) (S_max t : ℝ) :
    sundmanInv g S_max t = sInf {s ∈ Icc 0 S_max | t ≤ sundmanTime g s} := by rfl

/-- Left-inverse law `sundmanInv g S_max (sundmanTime g s) = s` for `s ∈ Set.Icc 0 S_max`. -/
theorem sundmanInv_sundmanTime {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s)
    {s : ℝ} (hs : s ∈ Icc 0 S_max) : sundmanInv g S_max (sundmanTime g s) = s := by
  have hmono := strictMonoOn_sundmanTime hS hg_cont hg_pos
  have hset : {u ∈ Icc 0 S_max | sundmanTime g s ≤ sundmanTime g u} = Icc s S_max := by
    ext u; simp only [mem_ofPred, mem_Icc]
    exact ⟨fun ⟨hu, hle⟩ ↦ ⟨(hmono.le_iff_le hs hu).1 hle, hu.2⟩,
      fun ⟨hsu, huS⟩ ↦ ⟨⟨hs.1.trans hsu, huS⟩, (hmono.le_iff_le hs ⟨hs.1.trans hsu, huS⟩).2 hsu⟩⟩
  rw [sundmanInv_def, hset, csInf_Icc hs.2]

@[simp] theorem sundmanInv_zero {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s) :
    sundmanInv g S_max 0 = 0 := by
  simpa using sundmanInv_sundmanTime hS hg_cont hg_pos (left_mem_Icc.2 hS.le)

/-- Range and right-inverse specification of `sundmanInv g S_max`. -/
theorem sundmanTime_sundmanInv {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s)
    {t : ℝ} (ht : t ∈ Icc 0 (sundmanTime g S_max)) :
    sundmanInv g S_max t ∈ Icc 0 S_max ∧ sundmanTime g (sundmanInv g S_max t) = t := by
  obtain ⟨s, hs, rfl⟩ := intermediate_value_Icc hS.le (continuousOn_sundmanTime hS.le hg_cont)
    (by simpa [sundmanTime_zero] using ht)
  rw [sundmanInv_sundmanTime hS hg_cont hg_pos hs]; exact ⟨hs, rfl⟩

/-- Strict monotonicity of `sundmanInv g S_max` on `Set.Icc 0 (sundmanTime g S_max)`. -/
theorem strictMonoOn_sundmanInv {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s) :
    StrictMonoOn (sundmanInv g S_max) (Icc 0 (sundmanTime g S_max)) := by
  have hmono := strictMonoOn_sundmanTime hS hg_cont hg_pos
  intro t₁ ht₁ t₂ ht₂ hlt
  obtain ⟨hs₁, heq₁⟩ := sundmanTime_sundmanInv hS hg_cont hg_pos ht₁
  obtain ⟨hs₂, heq₂⟩ := sundmanTime_sundmanInv hS hg_cont hg_pos ht₂
  exact (hmono.lt_iff_lt hs₁ hs₂).1 (by rwa [heq₁, heq₂])

private lemma sundmanInv_mem_Ioo {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s)
    {t : ℝ} (ht : t ∈ Ioo 0 (sundmanTime g S_max)) : sundmanInv g S_max t ∈ Ioo 0 S_max := by
  have hmono := strictMonoOn_sundmanInv hS hg_cont hg_pos
  have hT := sundmanTime_pos hS hg_cont hg_pos; have ht_cc := Ioo_subset_Icc_self ht
  refine ⟨by
    simpa [sundmanInv_zero hS hg_cont hg_pos] using hmono (left_mem_Icc.2 hT.le) ht_cc ht.1, ?_⟩
  simpa [sundmanInv_sundmanTime hS hg_cont hg_pos (right_mem_Icc.2 hS.le)] using
    hmono ht_cc (right_mem_Icc.2 hT.le) ht.2

/-- Continuity of `sundmanInv g S_max` on `Set.Icc 0 (sundmanTime g S_max)`. -/
theorem continuousOn_sundmanInv {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s) :
    ContinuousOn (sundmanInv g S_max) (Icc 0 (sundmanTime g S_max)) := by
  have hmono_τ := strictMonoOn_sundmanTime hS hg_cont hg_pos
  let e : Icc 0 S_max ≃ Icc 0 (sundmanTime g S_max) :=
    { toFun := fun s ↦ ⟨sundmanTime g s.val,
        ⟨by simpa [sundmanTime_zero] using
          hmono_τ.monotoneOn (left_mem_Icc.2 hS.le) s.property s.property.1,
          hmono_τ.monotoneOn s.property (right_mem_Icc.2 hS.le) s.property.2⟩⟩
      invFun := fun t ↦ ⟨sundmanInv g S_max t.val,
        (sundmanTime_sundmanInv hS hg_cont hg_pos t.property).1⟩
      left_inv := fun s ↦ Subtype.ext (sundmanInv_sundmanTime hS hg_cont hg_pos s.property)
      right_inv := fun t ↦ Subtype.ext (sundmanTime_sundmanInv hS hg_cont hg_pos t.property).2 }
  have : CompactSpace (Icc 0 S_max) := isCompact_iff_compactSpace.1 isCompact_Icc
  have hcont_e : Continuous e := Continuous.subtype_mk
    (continuousOn_iff_continuous_domRestrict.1 (continuousOn_sundmanTime hS.le hg_cont)) _
  rw [continuousOn_iff_continuous_domRestrict]
  exact continuous_subtypeVal.comp hcont_e.homeoOfEquivCompactToT2.symm.continuous

/-- Interior inverse-function derivative of `sundmanInv g S_max`. -/
theorem hasDerivAt_sundmanInv {g : ℝ → ℝ} {S_max : ℝ} (hS : 0 < S_max)
    (hg_cont : ContinuousOn g (Icc 0 S_max)) (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s)
    {t : ℝ} (ht : t ∈ Ioo 0 (sundmanTime g S_max)) :
    HasDerivAt (sundmanInv g S_max) (g (sundmanInv g S_max t))⁻¹ t := by
  have hs_oo := sundmanInv_mem_Ioo hS hg_cont hg_pos ht
  exact HasDerivAt.of_local_left_inverse
    ((continuousOn_sundmanInv hS hg_cont hg_pos).continuousAt (Icc_mem_nhds ht.1 ht.2))
    (hasDerivAt_sundmanTime hS hg_cont hs_oo) (hg_pos _ hs_oo).ne' (by
      filter_upwards [Icc_mem_nhds ht.1 ht.2] with y hy
      exact (sundmanTime_sundmanInv hS hg_cont hg_pos hy).2)

private lemma isLocalMax_comp_iff_of_invOn_Ioo {β : Type*} [Preorder β]
    {φ ψ : ℝ → ℝ} {a b c d : ℝ} (hφ_maps : MapsTo φ (Ioo a b) (Ioo c d))
    (hφ_cont : ContinuousOn φ (Ioo a b)) (hψ_cont : ContinuousOn ψ (Ioo c d))
    (hleft : ∀ x ∈ Ioo a b, ψ (φ x) = x) (hright : ∀ y ∈ Ioo c d, φ (ψ y) = y)
    (f : ℝ → β) {x : ℝ} (hx : x ∈ Ioo a b) : IsLocalMax (f ∘ φ) x ↔ IsLocalMax f (φ x) := by
  have hy : φ x ∈ Ioo c d := hφ_maps hx
  refine ⟨fun h ↦ ?_, fun h ↦ (hφ_cont.continuousAt (Ioo_mem_nhds hx.1 hx.2)).tendsto.eventually h⟩
  have h' : ∀ᶠ u in 𝓝 (ψ (φ x)), (f ∘ φ) u ≤ (f ∘ φ) x := by rwa [hleft x hx]
  filter_upwards [(hψ_cont.continuousAt (Ioo_mem_nhds hy.1 hy.2)).tendsto.eventually h',
    Ioo_mem_nhds hy.1 hy.2] with y hfy hy_mem
  simpa only [Function.comp_apply, hright y hy_mem] using hfy

/-- Preservation of interior local-maxima `Nat.card` under precomposition with `sundmanTime g`. -/
theorem natCard_isLocalMax_comp_timeChange {β : Type*} [Preorder β] {g : ℝ → ℝ} {S_max : ℝ}
    (hS : 0 < S_max) (hg_cont : ContinuousOn g (Icc 0 S_max))
    (hg_pos : ∀ s ∈ Ioo 0 S_max, 0 < g s) (f : ℝ → β) :
    Nat.card {s : ℝ | s ∈ Ioo 0 S_max ∧ IsLocalMax (f ∘ sundmanTime g) s} =
      Nat.card {t : ℝ | t ∈ Ioo 0 (sundmanTime g S_max) ∧ IsLocalMax f t} := by
  have hmono := strictMonoOn_sundmanTime hS hg_cont hg_pos
  have hmaps : MapsTo (sundmanTime g) (Ioo 0 S_max) (Ioo 0 (sundmanTime g S_max)) := fun s hs ↦ by
    have h0s := hmono (left_mem_Icc.2 hS.le) (Ioo_subset_Icc_self hs) hs.1
    rw [sundmanTime_zero] at h0s
    exact ⟨h0s, hmono (Ioo_subset_Icc_self hs) (right_mem_Icc.2 hS.le) hs.2⟩
  have hc_τ := (continuousOn_sundmanTime hS.le hg_cont).mono Ioo_subset_Icc_self
  have hc_σ := (continuousOn_sundmanInv hS hg_cont hg_pos).mono Ioo_subset_Icc_self
  have hl : ∀ s ∈ Ioo 0 S_max, sundmanInv g S_max (sundmanTime g s) = s :=
    fun _ hs ↦ sundmanInv_sundmanTime hS hg_cont hg_pos (Ioo_subset_Icc_self hs)
  have hr : ∀ t ∈ Ioo 0 (sundmanTime g S_max), sundmanTime g (sundmanInv g S_max t) = t :=
    fun _ ht ↦ (sundmanTime_sundmanInv hS hg_cont hg_pos (Ioo_subset_Icc_self ht)).2
  refine Nat.card_congr ⟨fun x ↦ ⟨sundmanTime g x.val, hmaps x.property.1,
      (isLocalMax_comp_iff_of_invOn_Ioo hmaps hc_τ hc_σ hl hr f x.property.1).1 x.property.2⟩,
    fun y ↦ ⟨sundmanInv g S_max y.val, sundmanInv_mem_Ioo hS hg_cont hg_pos y.property.1, ?_⟩,
    fun x ↦ Subtype.ext (hl x.val x.property.1), fun y ↦ Subtype.ext (hr y.val y.property.1)⟩
  rw [isLocalMax_comp_iff_of_invOn_Ioo hmaps hc_τ hc_σ hl hr f
    (sundmanInv_mem_Ioo hS hg_cont hg_pos y.property.1), hr y.val y.property.1]; exact y.property.2

/-- Closed-interval $C^2$ endpoint extension on `Set.Icc a b`. -/
theorem exists_hasDerivWithinAt_Icc_of_bounded_second_deriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W W' W'' : ℝ → E} {a b M : ℝ} (hab : a < b) (hW_cont : ContinuousOn W (Icc a b))
    (hW : ∀ s ∈ Ioo a b, HasDerivAt W (W' s) s) (hW' : ∀ s ∈ Ioo a b, HasDerivAt W' (W'' s) s)
    (hM : ∀ s ∈ Ioo a b, ‖W'' s‖ ≤ M) :
    LipschitzOnWith (Real.toNNReal M) W' (Ioo a b) ∧
      ∃ W'_ext : ℝ → E,
        (∀ s ∈ Ioo a b, W'_ext s = W' s) ∧ ContinuousOn W'_ext (Icc a b) ∧
        Tendsto W' (𝓝[>] a) (𝓝 (W'_ext a)) ∧ Tendsto W' (𝓝[<] b) (𝓝 (W'_ext b)) ∧
        (∀ s ∈ Icc a b, HasDerivWithinAt W (W'_ext s) (Icc a b) s) ∧
        (∀ F : E → E → E, (∀ s ∈ Ioo a b, W'' s = F (W s) (W' s)) →
          ContinuousOn (fun s ↦ F (W s) (W'_ext s)) (Icc a b) →
          ∀ s ∈ Icc a b, HasDerivWithinAt W'_ext (F (W s) (W'_ext s)) (Icc a b) s) := by
  have hlip : LipschitzOnWith (Real.toNNReal M) W' (Ioo a b) :=
    (convex_Ioo a b).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun s hs ↦ (hW' s hs).hasDerivWithinAt) fun s hs ↦ by
        rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal']
        exact (hM s hs).trans (le_max_left M 0)
  refine ⟨hlip, ?_⟩
  have huc := hlip.uniformContinuousOn
  have hnhds_a : 𝓝[Ioo a b] a = 𝓝[>] a := by
    rw [show Ioo a b = Ioi a ∩ Iio b by ext; simp [Ioo, Ioi, Iio]]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iio_mem_nhds hab))
  have hnhds_b : 𝓝[Ioo a b] b = 𝓝[<] b := by
    rw [show Ioo a b = Iio b ∩ Ioi a by ext; simp [Ioo, Ioi, Iio, and_comm]]
    exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ioi_mem_nhds hab))
  have hcauchy_a : Cauchy (map W' (𝓝[>] a)) := by
    rw [← hnhds_a]; have hnb : (𝓝[Ioo a b] a).NeBot := by rw [hnhds_a]; infer_instance
    exact (cauchy_nhds.mono' hnb inf_le_left).map_of_le huc inf_le_right
  have hcauchy_b : Cauchy (map W' (𝓝[<] b)) := by
    rw [← hnhds_b]; have hnb : (𝓝[Ioo a b] b).NeBot := by rw [hnhds_b]; infer_instance
    exact (cauchy_nhds.mono' hnb inf_le_left).map_of_le huc inf_le_right
  obtain ⟨va, hva : Tendsto W' (𝓝[>] a) (𝓝 va)⟩ := cauchy_iff_exists_le_nhds.1 hcauchy_a
  obtain ⟨vb, hvb : Tendsto W' (𝓝[<] b) (𝓝 vb)⟩ := cauchy_iff_exists_le_nhds.1 hcauchy_b
  let W'_ext : ℝ → E := fun s ↦ if s = a then va else if s = b then vb else W' s
  have hext_oo : ∀ s ∈ Ioo a b, W'_ext s = W' s := fun s hs ↦ by simp [W'_ext, hs.1.ne', hs.2.ne]
  have hext_a : W'_ext a = va := by simp [W'_ext]
  have hext_b : W'_ext b = vb := by simp [W'_ext, hab.ne']
  have hcont_ext : ContinuousOn W'_ext (Icc a b) := fun s hs ↦ by
    by_cases hsa : s = a
    · subst hsa
      have h1 : 𝓝[Icc s b] s = 𝓝[Ici s] s := by
        rw [show Icc s b = Ici s ∩ Iic b by ext; simp [Icc, Ici, Iic]]
        exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Iic_mem_nhds hab))
      rw [ContinuousWithinAt, h1, show Ici s = {s} ∪ Ioi s by ext; simp,
        nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
      exact ⟨tendsto_pure_nhds _ _, hext_a ▸ hva.congr' (by
        filter_upwards [Ioo_mem_nhdsGT hab] with x hx; exact (hext_oo x hx).symm)⟩
    · by_cases hsb : s = b
      · subst hsb
        have h1 : 𝓝[Icc a s] s = 𝓝[Iic s] s := by
          rw [show Icc a s = Iic s ∩ Ici a by ext; simp [Icc, Ici, Iic, and_comm]]
          exact nhdsWithin_inter_of_mem' (nhdsWithin_le_nhds (Ici_mem_nhds hab))
        rw [ContinuousWithinAt, h1, show Iic s = {s} ∪ Iio s by ext; simp,
          nhdsWithin_union, nhdsWithin_singleton, tendsto_sup]
        exact ⟨tendsto_pure_nhds _ _, hext_b ▸ hvb.congr' (by
          filter_upwards [Ioo_mem_nhdsLT hab] with x hx; exact (hext_oo x hx).symm)⟩
      · have hs_oo : s ∈ Ioo a b := ⟨lt_of_le_of_ne hs.1 (Ne.symm hsa), lt_of_le_of_ne hs.2 hsb⟩
        exact ((hW' s hs_oo).continuousAt.congr (by
          filter_upwards [Ioo_mem_nhds hs_oo.1 hs_oo.2] with x hx
          exact (hext_oo x hx).symm)).continuousWithinAt
  refine ⟨W'_ext, hext_oo, hcont_ext, hext_a ▸ hva, hext_b ▸ hvb,
    fun s hs ↦ TauCeti.hasDerivWithinAt_Icc_of_continuousOn hW_cont hcont_ext
      (fun x hx ↦ hext_oo x hx ▸ hW x hx) hs, fun F hF hF_cont s hs ↦ ?_⟩
  refine TauCeti.hasDerivWithinAt_Icc_of_continuousOn hcont_ext hF_cont (fun x hx ↦ ?_) hs
  rw [hext_oo x hx, ← hF x hx]
  exact (hW' x hx).congr_of_eventuallyEq (by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy; exact hext_oo y hy)

/-! ### 4. Intended-Domain Positive and Negative Benchmark Witnesses -/

/-- Positive intended-domain witness for `exists_hasDerivAt_leviCivitaSq_lift` on the unit circle.
-/
theorem exists_hasDerivAt_leviCivitaSq_lift_circle :
    ∃ w w' w'' : ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ t ∈ Ioo (0 : ℝ) 1, leviCivitaSq (w t) = !₂[Real.cos (2 * t), Real.sin (2 * t)]) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w (w' t) t) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, HasDerivAt w' (w'' t) t) ∧ ContinuousOn w'' (Ioo (0 : ℝ) 1) := by
  let z : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[Real.cos (2 * t), Real.sin (2 * t)]
  let z' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[-2 * Real.sin (2 * t), 2 * Real.cos (2 * t)]
  let z'' : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[-4 * Real.cos (2 * t), -4 * Real.sin (2 * t)]
  have hlin : ∀ t : ℝ, HasDerivAt (fun τ : ℝ ↦ 2 * τ) 2 t := fun t ↦
    ((hasDerivAt_const t (2 : ℝ)).mul (hasDerivAt_id' t)).congr_deriv (by ring)
  refine exists_hasDerivAt_leviCivitaSq_lift zero_lt_one (z' := z') (z'' := z'') (fun t _ h0 ↦ by
      have hsq : ‖z t‖ ^ 2 = 1 := by rw [euclidean2_norm_sq]; simp [z]
      have h0' : z t = 0 := h0; rw [h0', norm_zero] at hsq; norm_num at hsq)
    (fun t _ ↦ hasDerivAt_euclidean2
      ((hlin t).cos.congr_deriv (by simp [z']; ring))
      ((hlin t).sin.congr_deriv (by simp [z']; ring)))
    (fun t _ ↦ hasDerivAt_euclidean2
      (((hasDerivAt_const t (-2 : ℝ)).mul (hlin t).sin).congr_deriv (by simp [z'']; ring))
      (((hasDerivAt_const t (2 : ℝ)).mul (hlin t).cos).congr_deriv (by simp [z'']; ring))) ?_
  rw [continuousOn_euclidean2_iff]
  simp only [z'', Matrix.cons_val_zero, Matrix.cons_val_one]; exact ⟨by fun_prop, by fun_prop⟩

/-- Negative sharpness witness for `eq_or_eq_neg_of_leviCivitaSq_eq` when passing through `0`. -/
theorem exists_leviCivitaSq_eq_not_eq_or_eq_neg_of_zero :
    ∃ w₁ w₂ : ℝ → EuclideanSpace ℝ (Fin 2),
      Continuous w₁ ∧ Continuous w₂ ∧ (∀ t : ℝ, leviCivitaSq (w₁ t) = leviCivitaSq (w₂ t)) ∧
      ¬ (∀ t : ℝ, w₁ t = w₂ t) ∧ ¬ (∀ t : ℝ, w₁ t = -w₂ t) := by
  let w₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[t, 0]
  let w₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ !₂[|t|, 0]
  refine ⟨w₁, w₂, ?_, ?_, fun t ↦ by refine euclidean2_ext ?_ ?_ <;> simp [w₁, w₂],
    fun hall ↦ by have h := congr_arg (· 0) (hall (-1)); simp [w₁, w₂] at h; norm_num at h,
    fun hall ↦ by have h := congr_arg (· 0) (hall 1); simp [w₁, w₂] at h; norm_num at h⟩
  · rw [← continuousOn_univ, continuousOn_euclidean2_iff]
    simp only [w₁, Matrix.cons_val_zero, Matrix.cons_val_one, continuousOn_univ]
    exact ⟨continuous_id, continuous_const⟩
  · rw [← continuousOn_univ, continuousOn_euclidean2_iff]
    simp only [w₂, Matrix.cons_val_zero, Matrix.cons_val_one, continuousOn_univ]
    exact ⟨continuous_abs, continuous_const⟩

/-- Positive intended-domain witness for `intervalIntegrable_inv_sqrt_of_second_deriv_ge` on the
Newtonian collision power law $r_{\mathrm{sq}}(t) = t^{4/3}$. -/
theorem intervalIntegrable_inv_sqrt_rpow_four_thirds :
    IntervalIntegrable (fun t : ℝ ↦ (4 * √(t ^ ((4 : ℝ) / 3)))⁻¹) volume 0 1 :=
  intervalIntegrable_inv_sqrt_of_second_deriv_ge
    (d₁ := fun t ↦ (4 / 3 : ℝ) * t ^ ((1 : ℝ) / 3))
    (d₂ := fun t ↦ (4 / 9 : ℝ) * t ^ (-(2 : ℝ) / 3))
    zero_lt_one (by norm_num : (0 : ℝ) < 4 / 9)
    (((Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 3)).tendsto' 0 0
      (by norm_num)).mono_left nhdsWithin_le_nhds)
    (fun _ ht ↦ Real.rpow_pos_of_pos ht.1 _)
    (fun _ ht ↦ (Real.hasDerivAt_rpow_const (p := 4 / 3) (Or.inl ht.1.ne')).congr_deriv
      (by norm_num))
    (fun _ ht ↦ ((Real.hasDerivAt_rpow_const (p := 1 / 3) (Or.inl ht.1.ne')).const_mul
      (4 / 3 : ℝ)).congr_deriv (by ring_nf))
    (fun t ht ↦ by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ht.1.le, div_eq_mul_inv,
        show (4 : ℝ) / 3 * (1 / 2) = 2 / 3 by norm_num, ← Real.rpow_neg ht.1.le]; norm_num)

/-- Negative sharpness witness for `intervalIntegrable_inv_sqrt_of_second_deriv_ge` on $t^2$. -/
theorem not_intervalIntegrable_inv_four_sqrt_sq :
    ¬ IntervalIntegrable (fun t : ℝ ↦ (4 * √(t ^ 2))⁻¹) volume 0 1 := by
  intro hint
  have hmul : IntervalIntegrable (fun t : ℝ ↦ 4 * (4 * √(t ^ 2))⁻¹) volume 0 1 := hint.const_mul 4
  have hcongr : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hmul ⊢
    refine hmul.congr_fun (fun t ht ↦ ?_) measurableSet_Ioo
    dsimp only; rw [Real.sqrt_sq ht.1.le]; field_simp [ht.1.ne']
  rcases intervalIntegrable_inv_iff.1 hcongr with h01 | hnotmem
  · norm_num at h01
  · exact hnotmem (by simp)
end
end Dynamics
