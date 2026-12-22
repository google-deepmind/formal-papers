module

public import PaperLib.Optimization.HighOrder.TaylorError
public import PaperLib.Optimization.HighOrder.WeightedSecant

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.MeanInequalitiesPow
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Inexact Higher-Order Taylor Models and Regularized Complexity Inequalities

Reusable analytic and complexity machinery for objective-function-free and inexact higher-order
regularization methods on real normed spaces under standard Lean axioms (following Gratton, Jerad,
and Toint, 2025):

1. **Inexact $p$-th order Taylor model (`Optimization.inexactTaylorPoly`)**: replaces the $p$-th
   derivative tensor in `highOrderTaylorPoly f p x (x + s)` by an approximate continuous
   $p$-multilinear form `T`, with exact-tensor recovery, smoothness, first-derivative difference
   bound `(‖T - D^p f(x)‖ / (p - 1)!) * ‖s‖ ^ (p - 1)`, and second-derivative error bound
   `(L_p / (p - 1)!) * ‖s‖ ^ (p - 1) + (‖T - D^p f(x)‖ / (p - 2)!) * ‖s‖ ^ (p - 2)` (both for
   symmetric `T` and for arbitrary `T` via `symmetrizeTensor` nonexpansiveness).
2. **Inexact regularized model descent bounds**: `inexactTaylor_descent_bound` and
   `inexactTaylor_descent_bound_graJerToin`.
3. **One-step and telescoping gradient-to-regularization inequalities**:
   `grad_next_rpow_div_sigma_le_gen`, `grad_next_rpow_div_sigma_le_self_pow`,
   `grad_next_rpow_div_sigma_le_inv_pow`, and `sum_grad_rpow_div_sigma_self_pow_le`.
4. **Weighted power-sum to minimum complexity conversion**: `exists_le_of_sum_rpow_div_rpow_le`,
   `complexity_min_norm_le_of_sum_div_le`, and `complexity_inf_norm_le_of_sum_div_le`, plus a
   concrete witness `exists_inexactTaylorPoly_witness` on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Optimization.inexactTaylorPoly`, `Optimization.inexactTaylorPoly_def`,
  `Optimization.inexactTaylorPoly_zero_right`, `Optimization.inexactTaylorPoly_exact`,
  `Optimization.inexactTaylorPoly_sub_highOrderTaylorPoly`,
  `Optimization.inexactTaylorPoly_symmetrizeTensor`, `Optimization.contDiff_inexactTaylorPoly`.
- `Optimization.norm_fderiv_highOrderTaylorPoly_sub_inexactTaylorPoly_le`,
  `Optimization.HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_sub_inexactTaylorPoly_le`,
  `Optimization.HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_sub_inexactTaylorPoly_le_of_any`.
- `Optimization.inexactTaylor_descent_bound`,
  `Optimization.inexactTaylor_descent_bound_graJerToin`.
- `Optimization.grad_next_rpow_div_sigma_le_gen`,
  `Optimization.grad_next_rpow_div_sigma_le_self_pow`,
  `Optimization.grad_next_rpow_div_sigma_le_inv_pow`,
  `Optimization.sum_grad_rpow_div_sigma_self_pow_le`.
- `Optimization.exists_le_of_sum_rpow_div_rpow_le`,
  `Optimization.complexity_min_norm_le_of_sum_div_le`,
  `Optimization.complexity_inf_norm_le_of_sum_div_le`,
  `Optimization.exists_inexactTaylorPoly_witness`.

## References

* Coralia Cartis, Sadok Jerad, Karl Welzel, *On Global Rates for Regularization Methods based on
  Secant Derivative Approximations*, arXiv:2509.07580 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped RealInnerProductSpace

namespace Optimization

section InexactTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The $p$-th order Taylor approximation of `f` at `x` along step `s` with the $p$-th order
tensor replaced by `T : E [×p]→L[ℝ] ℝ`. -/
noncomputable def inexactTaylorPoly (f : E → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E) : ℝ :=
  highOrderTaylorPoly f (p - 1) x (x + s) + (1 / (p.factorial : ℝ)) * T (fun _ ↦ s)

theorem inexactTaylorPoly_def (f : E → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E) :
    inexactTaylorPoly f p T x s =
      highOrderTaylorPoly f (p - 1) x (x + s) + (1 / (p.factorial : ℝ)) * T (fun _ ↦ s) := by rfl

@[simp, grind =]
theorem inexactTaylorPoly_zero_right (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x : E) :
    inexactTaylorPoly f p T x 0 = f x := by
  have h0 : T (fun _ : Fin p ↦ (0 : E)) = 0 := T.map_coord_zero ⟨0, hp⟩ rfl
  simp [inexactTaylorPoly_def, h0]

@[simp, grind =]
theorem inexactTaylorPoly_exact (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p) (x s : E) :
    inexactTaylorPoly f p (iteratedFDeriv ℝ p f x) x s = highOrderTaylorPoly f p x (x + s) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  simp [inexactTaylorPoly_def, highOrderTaylorPoly_succ, iteratedDirectionalDeriv_def]

@[simp, grind =]
theorem inexactTaylorPoly_symmetrizeTensor (f : E → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E) :
    inexactTaylorPoly f p (symmetrizeTensor T) x s = inexactTaylorPoly f p T x s := by
  have hfac : (p.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos p).ne'
  have hdiag : symmetrizeTensor T (fun _ ↦ s) = T (fun _ ↦ s) := by
    rw [symmetrizeTensor_apply]
    have hsum : ∑ σ : Equiv.Perm (Fin p), T ((fun _ ↦ s) ∘ σ) =
        (p.factorial : ℝ) * T (fun _ ↦ s) := by simp [Function.comp_def, Fintype.card_perm]
    rw [hsum, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  simp [inexactTaylorPoly_def, hdiag]

theorem inexactTaylorPoly_sub_highOrderTaylorPoly (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E) :
    inexactTaylorPoly f p T x s - highOrderTaylorPoly f p x (x + s) =
      (1 / (p.factorial : ℝ)) * (T - iteratedFDeriv ℝ p f x) (fun _ ↦ s) := by
  rw [← inexactTaylorPoly_exact f hp x s]; simp [inexactTaylorPoly_def, mul_sub]

/-- For fixed `x` and `T`, the step model `s ↦ inexactTaylorPoly f p T x s` is `C^∞`. -/
theorem contDiff_inexactTaylorPoly (f : E → ℝ) (p : ℕ)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x : E) :
    ContDiff ℝ ⊤ (fun s ↦ inexactTaylorPoly f p T x s) := by
  rw [show (fun s ↦ inexactTaylorPoly f p T x s) = fun s ↦
      highOrderTaylorPoly f (p - 1) x (x + s) + (1 / (p.factorial : ℝ)) * T (fun _ ↦ s) from
    funext (inexactTaylorPoly_def f p T x)]
  exact ((contDiff_highOrderTaylorPoly f (p - 1) x).comp (contDiff_const.add contDiff_id)).add
    (contDiff_const.mul ((T.contDiff).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)))

/-- First-derivative difference between exact and inexact $p$-th order Taylor models (`p ≥ 1`). -/
theorem norm_fderiv_highOrderTaylorPoly_sub_inexactTaylorPoly_le (f : E → ℝ) {p : ℕ} (hp : 1 ≤ p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E) :
    ‖fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s')) s -
        fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (‖T - iteratedFDeriv ℝ p f x‖ / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [show q + 1 - 1 = q from Nat.add_sub_cancel q 1]
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin (q + 1) ↦ E) ℝ :=
    iteratedFDeriv ℝ (q + 1) f x - T
  have heq : (fun s' ↦ highOrderTaylorPoly f (q + 1) x (x + s')) =
      fun s' ↦ inexactTaylorPoly f (q + 1) T x s' +
        (1 / ((q + 1).factorial : ℝ)) * L (fun _ ↦ s') := by
    ext s'; have hsub := inexactTaylorPoly_sub_highOrderTaylorPoly f (Nat.succ_pos q) T x s'
    simp only [L, sub_apply] at hsub ⊢; linarith
  have hd1 := ((contDiff_inexactTaylorPoly f (q + 1) T x).differentiable (by simp) s).hasFDerivAt
  have hL_cd : ContDiff ℝ ⊤ (fun s' : E ↦ (1 / ((q + 1).factorial : ℝ)) * L (fun _ ↦ s')) :=
    contDiff_const.mul ((L.contDiff (n := ⊤)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))
  have ha := (hd1.add (hL_cd.differentiable (by simp) s).hasFDerivAt).fderiv
  change fderiv ℝ (fun s' ↦ inexactTaylorPoly f (q + 1) T x s' +
    (1 / ((q + 1).factorial : ℝ)) * L (fun _ ↦ s')) s = _ at ha
  rw [show fderiv ℝ (fun s' ↦ highOrderTaylorPoly f (q + 1) x (x + s')) s -
      fderiv ℝ (fun s' ↦ inexactTaylorPoly f (q + 1) T x s') s =
      fderiv ℝ (fun s' ↦ (1 / ((q + 1).factorial : ℝ)) * L (fun _ ↦ s')) s by
    rw [heq, ha]; abel]
  rw [((HasFDerivAt.multilinear_comp (f := L) (g := fun (_ : Fin (q + 1)) (y : E) ↦ y)
    (g' := fun _ ↦ ContinuousLinearMap.id ℝ E) (x := s)
    (fun _ ↦ hasFDerivAt_id s)).const_mul (1 / ((q + 1).factorial : ℝ))).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  have hpos_inv : (0 : ℝ) ≤ 1 / ((q + 1).factorial : ℝ) := by positivity
  simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
    smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos_inv]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (q + 1))),
      |L (Function.update (fun _ : Fin (q + 1) ↦ s) j u)| ≤ ‖L‖ * ‖s‖ ^ q * ‖u‖ := fun j _ ↦ by
    rw [← Real.norm_eq_abs]; refine (L.le_opNorm _).trans_eq ?_; rw [j.prod_univ_succAbove]
    simp [Function.update_self, Function.update_of_ne, Fin.succAbove_ne,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]; ring
  have hsum : |∑ j : Fin (q + 1), L (Function.update (fun _ : Fin (q + 1) ↦ s) j u)| ≤
      ((q + 1 : ℕ) : ℝ) * (‖L‖ * ‖s‖ ^ q * ‖u‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans_eq (by
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
  calc (1 / ((q + 1).factorial : ℝ)) *
        |∑ j : Fin (q + 1), L (Function.update (fun _ : Fin (q + 1) ↦ s) j u)|
      ≤ (1 / ((q + 1).factorial : ℝ)) * (((q + 1 : ℕ) : ℝ) * (‖L‖ * ‖s‖ ^ q * ‖u‖)) :=
        mul_le_mul_of_nonneg_left hsum hpos_inv
    _ = (‖T - iteratedFDeriv ℝ (q + 1) f x‖ / (q.factorial : ℝ)) * ‖s‖ ^ q * ‖u‖ := by
        rw [show ‖L‖ = ‖T - iteratedFDeriv ℝ (q + 1) f x‖ from norm_sub_rev _ _,
          Nat.factorial_succ]; push_cast
        field_simp [(by positivity : (q.factorial : ℝ) ≠ 0), (by positivity : ((q : ℝ) + 1) ≠ 0)]

/-- Second-derivative difference between `f` at `x + s` and the inexact $p$-th order model for
symmetric `T`. -/
theorem HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_sub_inexactTaylorPoly_le {f : E → ℝ} {p : ℕ}
    (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p f) (hg : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), T (v ∘ σ) = T v) (x s : E) :
    ‖fderiv ℝ (fderiv ℝ f) (x + s) -
        fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s')) s‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) +
        (‖T - iteratedFDeriv ℝ p f x‖ / ((p - 2).factorial : ℝ)) * ‖s‖ ^ (p - 2) := by
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ := iteratedFDeriv ℝ p f x - T
  have hL_sym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), L (v ∘ σ) = L v := fun σ v ↦ by
    change iteratedFDeriv ℝ p f x (v ∘ σ) - T (v ∘ σ) = iteratedFDeriv ℝ p f x v - T v
    rw [iteratedFDeriv_perm_eq hcd.contDiffAt σ v, hsym σ v]
  have heq : (fun s' ↦ highOrderTaylorPoly f p x (x + s')) =
      fun s' ↦ inexactTaylorPoly f p T x s' + (p.factorial : ℝ)⁻¹ * L (fun _ ↦ s') := by
    ext s'; have hsub := inexactTaylorPoly_sub_highOrderTaylorPoly f (by omega) T x s'
    simp only [L, sub_apply, one_div] at hsub ⊢; linarith
  have hd1 := (contDiff_inexactTaylorPoly f p T x).differentiable (by simp)
  have hd1' := ((contDiff_inexactTaylorPoly f p T x).fderiv_right (m := 1) (by simp)).differentiable
    one_ne_zero s
  have hL_cd : ContDiff ℝ ⊤ (fun s' : E ↦ (p.factorial : ℝ)⁻¹ * L (fun _ ↦ s')) :=
    contDiff_const.mul ((L.contDiff (n := ⊤)).comp (contDiff_pi.mpr fun _ ↦ contDiff_id))
  have hf1 : fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s')) =
      fun s' ↦ fderiv ℝ (fun w ↦ inexactTaylorPoly f p T x w) s' +
        fderiv ℝ (fun w ↦ (p.factorial : ℝ)⁻¹ * L (fun _ ↦ w)) s' := by
    ext s' u
    have ha := ((hd1 s').hasFDerivAt.add (hL_cd.differentiable (by simp) s').hasFDerivAt).fderiv
    change fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s' +
      (p.factorial : ℝ)⁻¹ * L (fun _ ↦ s')) s' = _ at ha
    rw [heq, ha]
  have ha2 := (hd1'.hasFDerivAt.add
    ((hL_cd.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero s).hasFDerivAt).fderiv
  change fderiv ℝ (fun s' ↦ fderiv ℝ (fun w ↦ inexactTaylorPoly f p T x w) s' +
    fderiv ℝ (fun w ↦ (p.factorial : ℝ)⁻¹ * L (fun _ ↦ w)) s') s = _ at ha2
  refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℝ (fderiv ℝ
    (fun s' ↦ highOrderTaylorPoly f p x (x + s'))) s) _).trans (add_le_add
      (hg.norm_fderiv_fderiv_shift_sub_highOrderTaylorPoly_le hp hcd x s) ?_)
  rw [show fderiv ℝ (fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s'))) s -
        fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s')) s =
      fderiv ℝ (fderiv ℝ (fun s' ↦ (p.factorial : ℝ)⁻¹ * L (fun _ ↦ s'))) s by rw [hf1, ha2]; abel,
    show ‖T - iteratedFDeriv ℝ p f x‖ = ‖L‖ from (norm_sub_rev _ _).symm]
  exact norm_fderiv_fderiv_inv_factorial_symmetricDiag_le hp L hL_sym s

/-- Second-derivative difference between `f` at `x + s` and the inexact $p$-th order model for an
arbitrary (not necessarily symmetric) $p$-multilinear form `T`. -/
theorem HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_sub_inexactTaylorPoly_le_of_any
    {f : E → ℝ} {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p f)
    (hg : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E) :
    ‖fderiv ℝ (fderiv ℝ f) (x + s) -
        fderiv ℝ (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s')) s‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) +
        (‖T - iteratedFDeriv ℝ p f x‖ / ((p - 2).factorial : ℝ)) * ‖s‖ ^ (p - 2) := by
  have heq : (fun s' ↦ inexactTaylorPoly f p T x s') =
      fun s' ↦ inexactTaylorPoly f p (symmetrizeTensor T) x s' :=
    funext fun s' ↦ (inexactTaylorPoly_symmetrizeTensor f p T x s').symm
  rw [heq]
  refine (hg.norm_fderiv_fderiv_sub_inexactTaylorPoly_le hp hcd (symmetrizeTensor T)
    (isSymmetricTensor_symmetrizeTensor T) x s).trans (add_le_add le_rfl ?_)
  have hsym_D : IsSymmetricTensor (iteratedFDeriv ℝ p f x) :=
    fun σ v ↦ iteratedFDeriv_perm_eq hcd.contDiffAt σ v
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (norm_symmetrizeTensor_sub_le hsym_D) (Nat.cast_nonneg _))
    (pow_nonneg (norm_nonneg s) _)

private lemma young_pow_succ_le (p : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ p ≤ (1 / ((p : ℝ) + 1)) * a ^ (p + 1) + ((p : ℝ) / ((p : ℝ) + 1)) * b ^ (p + 1) := by
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hgm := Real.geom_mean_le_arith_mean2_weighted (by positivity : (0 : ℝ) ≤ 1 / ((p : ℝ) + 1))
    (by positivity : (0 : ℝ) ≤ (p : ℝ) / ((p : ℝ) + 1)) (pow_nonneg ha (p + 1))
    (pow_nonneg hb (p + 1)) (by rw [← add_div, add_comm, div_self hp1.ne'])
  refine le_of_eq_of_le ?_ hgm
  rw [← Real.rpow_natCast a (p + 1), ← Real.rpow_mul ha,
    show ((p + 1 : ℕ) : ℝ) * (1 / ((p : ℝ) + 1)) = 1 from by push_cast; field_simp [hp1.ne'],
    Real.rpow_one, ← Real.rpow_natCast b (p + 1), ← Real.rpow_mul hb,
    show ((p + 1 : ℕ) : ℝ) * ((p : ℝ) / ((p : ℝ) + 1)) = (p : ℝ) from by
      push_cast; field_simp [hp1.ne'], Real.rpow_natCast b p]

private lemma young_pow_pred_le {p : ℕ} (hp : 1 ≤ p) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b ^ (p - 1) ≤ (1 / (p : ℝ)) * a ^ p + (((p : ℝ) - 1) / (p : ℝ)) * b ^ p := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  rw [Nat.add_sub_cancel q 1]; simpa using young_pow_succ_le q ha hb

private lemma rpow_sum_three_le {q a b c : ℝ} (hq : 1 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    (a + b + c) ^ q ≤ (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by
  have hmean := Real.rpow_arith_mean_le_arith_mean_rpow (Finset.univ : Finset (Fin 3))
    (fun _ ↦ (1 / 3 : ℝ)) ![a, b, c] (fun _ _ ↦ by norm_num)
    (by simp [Finset.sum_const, Finset.card_univ])
    (fun i _ ↦ by fin_cases i <;> simp [ha, hb, hc]) hq
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ← mul_add] at hmean
  have hmul := mul_le_mul_of_nonneg_left hmean (Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 3) q)
  have h3q : (3 : ℝ) ^ q * (1 / 3 : ℝ) = (3 : ℝ) ^ (q - 1) := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 3), Real.rpow_one]; ring
  calc (a + b + c) ^ q = ((3 : ℝ) * (1 / 3 * (a + b + c))) ^ q := by congr 1; ring
    _ = (3 : ℝ) ^ q * (1 / 3 * (a + b + c)) ^ q :=
        Real.mul_rpow (by norm_num) (mul_nonneg (by norm_num) (add_nonneg (add_nonneg ha hb) hc))
    _ ≤ (3 : ℝ) ^ q * (1 / 3 * (a ^ q + b ^ q + c ^ q)) := hmul
    _ = (3 : ℝ) ^ (q - 1) * (a ^ q + b ^ q + c ^ q) := by rw [← mul_assoc, h3q]

/-- Inexact regularized tensor descent bound with tight constants (Gratton–Jerad–Toint 2025). -/
theorem inexactTaylor_descent_bound {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p σ : ℝ}
    (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hm : inexactTaylorPoly f p T x s + (σ / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) ≤ f x) :
    (σ / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) ≤
      f x - f (x + s) +
        (L_p / ((p + 1).factorial : ℝ) + (p : ℝ) / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) +
        (1 / ((p + 1).factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) := by
  have hrem : f (x + s) - highOrderTaylorPoly f p x (x + s) ≤
      (L_p / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) := by
    simpa [add_sub_cancel_left] using
      (abs_le.mp (hlip.hasLipschitzIteratedDeriv.abs_sub_highOrderTaylorPoly_le hp hcd x (x + s))).2
  have hdiff : highOrderTaylorPoly f p x (x + s) - inexactTaylorPoly f p T x s ≤
      (1 / (p.factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ * ‖s‖ ^ p := by
    have h1 := inexactTaylorPoly_sub_highOrderTaylorPoly f hp T x s
    rw [show highOrderTaylorPoly f p x (x + s) - inexactTaylorPoly f p T x s =
        (1 / (p.factorial : ℝ)) * (iteratedFDeriv ℝ p f x - T) (fun _ ↦ s) by
      simp only [sub_apply] at h1 ⊢; linarith]
    have hbd : (iteratedFDeriv ℝ p f x - T) (fun _ ↦ s) ≤
        ‖T - iteratedFDeriv ℝ p f x‖ * ‖s‖ ^ p := by
      refine (le_abs_self _).trans ?_
      rw [← Real.norm_eq_abs, ← norm_sub_rev (iteratedFDeriv ℝ p f x) T]
      exact ((iteratedFDeriv ℝ p f x - T).le_opNorm _).trans_eq (by simp)
    exact (mul_le_mul_of_nonneg_left hbd (by positivity)).trans_eq (by ring)
  have hyoung : (1 / (p.factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ * ‖s‖ ^ p ≤
      (1 / ((p + 1).factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) +
        ((p : ℝ) / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) := by
    refine le_of_eq_of_le (by ring) ((mul_le_mul_of_nonneg_left
      (young_pow_succ_le p (norm_nonneg (T - iteratedFDeriv ℝ p f x)) (norm_nonneg s))
      (one_div_nonneg.mpr (Nat.cast_nonneg p.factorial))).trans_eq ?_)
    rw [Nat.factorial_succ]; push_cast
    field_simp [(by positivity : (p.factorial : ℝ) ≠ 0), (by positivity : ((p : ℝ) + 1) ≠ 0)]
  linarith

/-- Inexact regularized tensor descent bound with the Gratton–Jerad–Toint (2025) constants
`κ_a` and `α_p`. -/
theorem inexactTaylor_descent_bound_graJerToin {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p) {L_p σ : ℝ}
    (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hm : inexactTaylorPoly f p T x s + (σ / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) ≤ f x) :
    let κ_a : ℝ := L_p / ((p + 1).factorial : ℝ) +
      ∑ i ∈ Finset.Icc 1 p, (i : ℝ) / ((i.factorial : ℝ) * ((p : ℝ) + 1))
    let α_p : ℝ :=
      ∑ i ∈ Finset.Icc 1 p, ((p : ℝ) + (i : ℝ) - 1) / ((i.factorial : ℝ) * ((p : ℝ) + 1))
    (σ / ((p + 1).factorial : ℝ)) * ‖s‖ ^ (p + 1) ≤
      f x - f (x + s) + κ_a * ‖s‖ ^ (p + 1) + α_p * ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) := by
  intro κ_a α_p
  have htight := inexactTaylor_descent_bound hp hcd hlip T x s hm
  have hmem : p ∈ Finset.Icc 1 p := Finset.mem_Icc.mpr ⟨hp, le_rfl⟩
  have hκ : (p : ℝ) / ((p + 1).factorial : ℝ) ≤
      ∑ i ∈ Finset.Icc 1 p, (i : ℝ) / ((i.factorial : ℝ) * ((p : ℝ) + 1)) :=
    le_of_eq_of_le (by rw [Nat.factorial_succ]; push_cast; ring)
      (Finset.single_le_sum (fun i _ ↦ by positivity) hmem)
  have hα : 1 / ((p + 1).factorial : ℝ) ≤ α_p := by
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i : ℕ ↦ ((p : ℝ) + (i : ℝ) - 1) / ((i.factorial : ℝ) * ((p : ℝ) + 1)))
      (fun i hi ↦ div_nonneg (by
        have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hi).1
        linarith) (by positivity)) hmem)
    rw [Nat.factorial_succ]; push_cast
    rw [show ((p : ℝ) + 1) * (p.factorial : ℝ) = (p.factorial : ℝ) * ((p : ℝ) + 1) by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have h1 : (L_p / ((p + 1).factorial : ℝ) + (p : ℝ) / ((p + 1).factorial : ℝ)) *
      ‖s‖ ^ (p + 1) ≤ κ_a * ‖s‖ ^ (p + 1) :=
    mul_le_mul_of_nonneg_right (by dsimp [κ_a]; linarith) (pow_nonneg (norm_nonneg s) _)
  have h2 : (1 / ((p + 1).factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) ≤
      α_p * ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) :=
    mul_le_mul_of_nonneg_right hα (pow_nonneg (norm_nonneg _) _)
  linarith

private lemma norm_fderiv_next_le_of_inexact_grad {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p θ₁ σ : ℝ} (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hgrad : ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p) :
    ‖fderiv ℝ f (x + s)‖ ≤
      ((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) * ‖s‖ ^ p +
        (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p +
        (1 / (p.factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ ^ p := by
  have htri : ‖fderiv ℝ f (x + s)‖ ≤
      ‖fderiv ℝ f (x + s) - fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s')) s‖ +
        ‖fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s')) s -
          fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ +
        ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ := by
    have h1 : ‖fderiv ℝ f (x + s)‖ ≤
        ‖fderiv ℝ f (x + s) - fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ +
          ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ := by
      simpa [sub_add_cancel] using norm_add_le
        (fderiv ℝ f (x + s) - fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s)
        (fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s)
    exact h1.trans (add_le_add (norm_sub_le_norm_sub_add_norm_sub _ _ _) le_rfl)
  have hrem : ‖fderiv ℝ f (x + s) -
      fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s')) s‖ ≤
      (L_p / (p.factorial : ℝ)) * ‖s‖ ^ p := by
    rw [show fderiv ℝ (fun s' ↦ highOrderTaylorPoly f p x (x + s')) s =
        fderiv ℝ (fun w ↦ highOrderTaylorPoly f p x w) (x + s) by ext v; rw [fderiv_comp_add_left]]
    simpa [add_sub_cancel_left] using
      hlip.norm_fderiv_sub_fderiv_highOrderTaylorPoly_le hp hcd x (x + s)
  have hdiff := norm_fderiv_highOrderTaylorPoly_sub_inexactTaylorPoly_le f hp T x s
  have hyoung : (‖T - iteratedFDeriv ℝ p f x‖ / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) ≤
      (1 / (p.factorial : ℝ)) * ‖T - iteratedFDeriv ℝ p f x‖ ^ p +
        (((p : ℝ) - 1) / (p.factorial : ℝ)) * ‖s‖ ^ p := by
    refine le_of_eq_of_le (by rw [div_eq_mul_inv]; ring) ((mul_le_mul_of_nonneg_left
      (young_pow_pred_le hp (norm_nonneg (T - iteratedFDeriv ℝ p f x)) (norm_nonneg s))
      (inv_nonneg.mpr (Nat.cast_nonneg (p - 1).factorial))).trans_eq ?_)
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
    rw [Nat.add_sub_cancel q 1, Nat.factorial_succ]; push_cast
    field_simp [(by positivity : (q.factorial : ℝ) ≠ 0), (by positivity : ((q : ℝ) + 1) ≠ 0)]
  have hcomb : (L_p / (p.factorial : ℝ)) * ‖s‖ ^ p + (((p : ℝ) - 1) / (p.factorial : ℝ)) * ‖s‖ ^ p =
      ((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) * ‖s‖ ^ p := by ring
  linarith

/-- One-step gradient-to-regularization bound for arbitrary exponent `α` and order `p ≥ 1`
(Gratton–Jerad–Toint 2025). -/
theorem grad_next_rpow_div_sigma_le_gen {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p θ₁ σ σ_next α : ℝ} (hθ₁ : 0 ≤ θ₁) (hσ : 0 ≤ σ) (hσn : 0 < σ_next)
    (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hgrad : ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p) :
    let q : ℝ := ((p : ℝ) + 1) / (p : ℝ)
    ‖fderiv ℝ f (x + s)‖ ^ q / σ_next ^ α ≤
      (3 : ℝ) ^ (1 / (p : ℝ)) *
        ((((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q * (‖s‖ ^ (p + 1) / σ_next ^ α)) +
         ((θ₁ / (p.factorial : ℝ)) ^ q * (σ ^ q * ‖s‖ ^ (p + 1) / σ_next ^ α)) +
         ((1 / (p.factorial : ℝ)) ^ q *
           (‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) / σ_next ^ α))) := by
  intro q
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hq_ge1 : 1 ≤ q := (one_le_div hp_pos).mpr (by linarith)
  have hq_sub : q - 1 = 1 / (p : ℝ) := by dsimp [q]; field_simp [hp_pos.ne']; ring
  have hL1 : 0 ≤ (L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ) :=
    div_nonneg (by linarith [hlip.1]) (Nat.cast_nonneg _)
  have hpow : ‖fderiv ℝ f (x + s)‖ ^ q ≤
      (3 : ℝ) ^ (1 / (p : ℝ)) *
        ((((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q * ‖s‖ ^ (p + 1)) +
         ((θ₁ / (p.factorial : ℝ)) ^ q * (σ ^ q * ‖s‖ ^ (p + 1))) +
         ((1 / (p.factorial : ℝ)) ^ q * ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1))) := by
    refine (Real.rpow_le_rpow (norm_nonneg _)
      (norm_fderiv_next_le_of_inexact_grad hp hcd hlip T x s hgrad) (by positivity)).trans ?_
    refine (rpow_sum_three_le hq_ge1 (mul_nonneg hL1 (pow_nonneg (norm_nonneg _) _))
      (by positivity) (by positivity)).trans_eq ?_
    rw [hq_sub]
    have hpq : (p : ℝ) * q = ((p + 1 : ℕ) : ℝ) := by
      dsimp [q]; push_cast; field_simp [hp_pos.ne']
    have hsp : (‖s‖ ^ p) ^ q = ‖s‖ ^ (p + 1) := by
      rw [← Real.rpow_natCast ‖s‖ p, ← Real.rpow_mul (norm_nonneg _), hpq, Real.rpow_natCast]
    have hTp : (‖T - iteratedFDeriv ℝ p f x‖ ^ p) ^ q = ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) := by
      rw [← Real.rpow_natCast _ p, ← Real.rpow_mul (norm_nonneg _), hpq, Real.rpow_natCast]
    rw [Real.mul_rpow hL1 (pow_nonneg (norm_nonneg _) _), hsp,
      show θ₁ * σ / (p.factorial : ℝ) = (θ₁ / (p.factorial : ℝ)) * σ by ring,
      Real.mul_rpow (mul_nonneg (div_nonneg hθ₁ (Nat.cast_nonneg _)) hσ)
        (pow_nonneg (norm_nonneg _) _),
      Real.mul_rpow (div_nonneg hθ₁ (Nat.cast_nonneg _)) hσ, hsp,
      Real.mul_rpow (by positivity) (pow_nonneg (norm_nonneg _) _), hTp]
    ring
  exact (div_le_div_of_nonneg_right hpow (Real.rpow_pos_of_pos hσn α).le).trans_eq (by ring)

private lemma grad_next_rpow_div_sigma_le_shift {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p θ₁ σ₀ σ σ_next δ : ℝ} (hθ₁ : 0 ≤ θ₁) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ) (hδ : 0 ≤ δ)
    (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hσn : σ_next = σ + σ * ‖s‖ ^ (p + 1))
    (hgrad : ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p) :
    let q : ℝ := ((p : ℝ) + 1) / (p : ℝ)
    let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
      (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q / σ₀ ^ q + (θ₁ / (p.factorial : ℝ)) ^ q)
    let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q
    ‖fderiv ℝ f (x + s)‖ ^ q / σ_next ^ (δ + 1 / (p : ℝ)) ≤
      C₁ * ((σ_next - σ) / σ_next ^ δ) +
        C₂ * (‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) / σ ^ (δ + 1 / (p : ℝ))) := by
  intro q C₁ C₂
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hσ_pos : 0 < σ := hσ₀.trans_le hσ
  have hσ_le : σ ≤ σ_next := by
    rw [hσn]; linarith [mul_nonneg hσ_pos.le (pow_nonneg (norm_nonneg s) (p + 1))]
  have hσn_pos : 0 < σ_next := hσ_pos.trans_le hσ_le
  have hα : 0 ≤ δ + 1 / (p : ℝ) := by positivity
  have hq_split : q = 1 + 1 / (p : ℝ) := by dsimp [q]; field_simp [hp_pos.ne']
  have hσn_add : σ_next ^ (δ + 1 / (p : ℝ)) = σ_next ^ δ * σ_next ^ (1 / (p : ℝ)) :=
    Real.rpow_add hσn_pos δ (1 / (p : ℝ))
  have hσ_pow : σ ^ q = σ * σ ^ (1 / (p : ℝ)) := by
    rw [hq_split, Real.rpow_add hσ_pos, Real.rpow_one]
  have hσ_sub : σ * ‖s‖ ^ (p + 1) = σ_next - σ := by linarith [hσn]
  have hstep_nn : 0 ≤ (σ_next - σ) / σ_next ^ δ :=
    div_nonneg (sub_nonneg.mpr hσ_le) (Real.rpow_pos_of_pos hσn_pos δ).le
  have hinv : 1 / (σ * σ_next ^ (1 / (p : ℝ))) ≤ 1 / σ₀ ^ q := by
    refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hσ₀ _) ?_
    rw [hq_split, Real.rpow_add hσ₀, Real.rpow_one]
    exact mul_le_mul hσ (Real.rpow_le_rpow hσ₀.le (hσ.trans hσ_le) (by positivity))
      (Real.rpow_nonneg hσ₀.le _) hσ_pos.le
  have ht1 : ‖s‖ ^ (p + 1) / σ_next ^ (δ + 1 / (p : ℝ)) ≤
      (1 / σ₀ ^ q) * ((σ_next - σ) / σ_next ^ δ) := by
    rw [show ‖s‖ ^ (p + 1) / σ_next ^ (δ + 1 / (p : ℝ)) =
        (1 / (σ * σ_next ^ (1 / (p : ℝ)))) * ((σ_next - σ) / σ_next ^ δ) from by
      rw [hσn_add, ← hσ_sub]
      field_simp [hσ_pos.ne', (Real.rpow_pos_of_pos hσn_pos δ).ne',
        (Real.rpow_pos_of_pos hσn_pos (1 / (p : ℝ))).ne']]
    exact mul_le_mul_of_nonneg_right hinv hstep_nn
  have ht2 : σ ^ q * ‖s‖ ^ (p + 1) / σ_next ^ (δ + 1 / (p : ℝ)) ≤ (σ_next - σ) / σ_next ^ δ := by
    have hdiv_le : σ ^ (1 / (p : ℝ)) / σ_next ^ (1 / (p : ℝ)) ≤ 1 :=
      (div_le_one (Real.rpow_pos_of_pos hσn_pos (1 / (p : ℝ)))).mpr
        (Real.rpow_le_rpow hσ_pos.le hσ_le (by positivity))
    rw [show σ ^ q * ‖s‖ ^ (p + 1) / σ_next ^ (δ + 1 / (p : ℝ)) =
        (σ ^ (1 / (p : ℝ)) / σ_next ^ (1 / (p : ℝ))) * ((σ_next - σ) / σ_next ^ δ) from by
      rw [hσ_pow, hσn_add, show σ * σ ^ (1 / (p : ℝ)) * ‖s‖ ^ (p + 1) =
          σ ^ (1 / (p : ℝ)) * (σ * ‖s‖ ^ (p + 1)) by ring, hσ_sub]
      field_simp [(Real.rpow_pos_of_pos hσn_pos δ).ne',
        (Real.rpow_pos_of_pos hσn_pos (1 / (p : ℝ))).ne']]
    exact (mul_le_mul_of_nonneg_right hdiv_le hstep_nn).trans_eq (one_mul _)
  have ht3 : ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) / σ_next ^ (δ + 1 / (p : ℝ)) ≤
      ‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) / σ ^ (δ + 1 / (p : ℝ)) :=
    div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (Real.rpow_pos_of_pos hσ_pos _)
      (Real.rpow_le_rpow hσ_pos.le hσ_le hα)
  have hgen := grad_next_rpow_div_sigma_le_gen (α := δ + 1 / (p : ℝ)) hp hθ₁ hσ_pos.le hσn_pos
    hcd hlip T x s hgrad
  dsimp only at hgen
  have hcA : 0 ≤ ((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q :=
    Real.rpow_nonneg (div_nonneg (by linarith [hlip.1]) (Nat.cast_nonneg _)) q
  refine hgen.trans ((mul_le_mul_of_nonneg_left (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left ht1 hcA)
    (mul_le_mul_of_nonneg_left ht2 (Real.rpow_nonneg (by positivity) q)))
    (mul_le_mul_of_nonneg_left ht3 (Real.rpow_nonneg (by positivity) q)))
    (Real.rpow_nonneg (by norm_num) _)).trans_eq ?_)
  dsimp [C₁, C₂]; ring

/-- One-step gradient-to-regularization bound with `α = (p + 1) / p` in telescoping form
(Gratton–Jerad–Toint 2025). -/
theorem grad_next_rpow_div_sigma_le_self_pow {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p θ₁ σ₀ σ σ_next : ℝ} (hθ₁ : 0 ≤ θ₁) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ)
    (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hσn : σ_next = σ + σ * ‖s‖ ^ (p + 1))
    (hgrad : ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p) :
    let q : ℝ := ((p : ℝ) + 1) / (p : ℝ)
    let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
      (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q / σ₀ ^ q + (θ₁ / (p.factorial : ℝ)) ^ q)
    let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q
    ‖fderiv ℝ f (x + s)‖ ^ q / σ_next ^ q ≤
      C₁ * ((σ_next - σ) / σ_next) + C₂ * (‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) / σ ^ q) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have h1 : 1 + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ) := by field_simp [hp_pos.ne']
  simpa only [h1, Real.rpow_one] using
    grad_next_rpow_div_sigma_le_shift hp hθ₁ hσ₀ hσ zero_le_one hcd hlip T x s hσn hgrad

/-- One-step gradient-to-regularization bound with `α = 1 / p` (Gratton–Jerad–Toint 2025). -/
theorem grad_next_rpow_div_sigma_le_inv_pow {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p θ₁ σ₀ σ σ_next : ℝ} (hθ₁ : 0 ≤ θ₁) (hσ₀ : 0 < σ₀) (hσ : σ₀ ≤ σ)
    (hcd : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (x s : E)
    (hσn : σ_next = σ + σ * ‖s‖ ^ (p + 1))
    (hgrad : ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p T x s') s‖ ≤
      (θ₁ * σ / (p.factorial : ℝ)) * ‖s‖ ^ p) :
    let q : ℝ := ((p : ℝ) + 1) / (p : ℝ)
    let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
      (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q / σ₀ ^ q + (θ₁ / (p.factorial : ℝ)) ^ q)
    let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q
    ‖fderiv ℝ f (x + s)‖ ^ q / σ_next ^ (1 / (p : ℝ)) ≤
      C₁ * (σ_next - σ) + C₂ * (‖T - iteratedFDeriv ℝ p f x‖ ^ (p + 1) / σ ^ (1 / (p : ℝ))) := by
  simpa only [zero_add, Real.rpow_zero, div_one] using
    grad_next_rpow_div_sigma_le_shift hp hθ₁ hσ₀ hσ le_rfl hcd hlip T x s hσn hgrad

/-- Telescoping sum of `‖Df(x_{j+1})‖ ^ ((p + 1) / p) / σ_{j+1} ^ ((p + 1) / p)`. -/
theorem sum_grad_rpow_div_sigma_self_pow_le {f : E → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {L_p θ₁ σ₀ : ℝ} (hθ₁ : 0 ≤ θ₁) (hσ₀ : 0 < σ₀) (hcd : ContDiff ℝ p f)
    (hlip : HasLipschitzIteratedFDeriv f p L_p)
    (x s : ℕ → E) (T : ℕ → ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ) (σ : ℕ → ℝ)
    (hstep : ∀ j : ℕ, x (j + 1) = x j + s j)
    (hσ_init : σ₀ ≤ σ 0) (hσ_upd : ∀ j : ℕ, σ (j + 1) = σ j + σ j * ‖s j‖ ^ (p + 1))
    (hgrad : ∀ j : ℕ, ‖fderiv ℝ (fun s' ↦ inexactTaylorPoly f p (T j) (x j) s') (s j)‖ ≤
      (θ₁ * σ j / (p.factorial : ℝ)) * ‖s j‖ ^ p) (k : ℕ) :
    let q : ℝ := ((p : ℝ) + 1) / (p : ℝ)
    let C₁ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) *
      (((L_p + ((p : ℝ) - 1)) / (p.factorial : ℝ)) ^ q / σ₀ ^ q + (θ₁ / (p.factorial : ℝ)) ^ q)
    let C₂ : ℝ := (3 : ℝ) ^ (1 / (p : ℝ)) * (1 / (p.factorial : ℝ)) ^ q
    ∑ j ∈ Finset.range (k + 1), ‖fderiv ℝ f (x (j + 1))‖ ^ q / σ (j + 1) ^ q ≤
      C₁ * (Real.log (σ (k + 1)) - Real.log (σ 0)) +
        C₂ * ∑ j ∈ Finset.range (k + 1),
          ‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ q := by
  intro q C₁ C₂
  have hσ_ge : ∀ j : ℕ, σ₀ ≤ σ j := fun j ↦ by
    induction j with
    | zero => exact hσ_init
    | succ j ih =>
      rw [hσ_upd j]
      linarith [mul_nonneg (hσ₀.trans_le ih).le (pow_nonneg (norm_nonneg (s j)) (p + 1))]
  have hstep_le : ∀ j ∈ Finset.range (k + 1),
      ‖fderiv ℝ f (x (j + 1))‖ ^ q / σ (j + 1) ^ q ≤
        C₁ * ((σ (j + 1) - σ j) / σ (j + 1)) +
          C₂ * (‖T j - iteratedFDeriv ℝ p f (x j)‖ ^ (p + 1) / σ j ^ q) := fun j _ ↦ by
    rw [hstep j]
    exact grad_next_rpow_div_sigma_le_self_pow hp hθ₁ hσ₀ (hσ_ge j) hcd hlip
      (T j) (x j) (s j) (hσ_upd j) (hgrad j)
  have hsum1 := Finset.sum_le_sum hstep_le
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum1
  have hlog : ∑ j ∈ Finset.range (k + 1), (σ (j + 1) - σ j) / σ (j + 1) ≤
      Real.log (σ (k + 1)) - Real.log (σ 0) := by
    let a : ℤ → ℝ := fun z ↦ σ z.toNat
    have hlog_int := sum_Icc_int_sub_div_le_log (m := (0 : ℤ)) (n := ((k + 1 : ℕ) : ℤ))
      (by positivity) a fun z _ ↦ hσ₀.trans_le (hσ_ge z.toNat)
    rw [show ∑ j ∈ Finset.range (k + 1), (σ (j + 1) - σ j) / σ (j + 1) =
        ∑ z ∈ Finset.Icc ((0 : ℤ) + 1) ((k + 1 : ℕ) : ℤ), (a z - a (z - 1)) / a z from by
      refine Finset.sum_nbij' (fun j : ℕ ↦ ((j + 1 : ℕ) : ℤ)) (fun z : ℤ ↦ z.toNat - 1)
        (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by exact_mod_cast Finset.mem_range.mp hj⟩)
        (fun z hz ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hz; omega))
        (fun _ _ ↦ by simp) (fun z hz ↦ by have := Finset.mem_Icc.mp hz; omega)
        (fun j _ ↦ by simp only [a, Int.toNat_natCast,
                          show (((j + 1 : ℕ) : ℤ) - 1).toNat = j by omega])]
    simpa [a] using hlog_int
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hC1 : 0 ≤ C₁ := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (add_nonneg
    (div_nonneg (Real.rpow_nonneg (div_nonneg (by linarith [hlip.1]) (Nat.cast_nonneg _)) q)
      (Real.rpow_nonneg hσ₀.le q)) (Real.rpow_nonneg (by positivity) q))
  exact hsum1.trans (add_le_add (mul_le_mul_of_nonneg_left hlog hC1) le_rfl)

/-- General sum-to-minimum conversion for weighted power sums (Gratton–Jerad–Toint 2025). -/
theorem exists_le_of_sum_rpow_div_rpow_le {k : ℕ} {a b M σ_max : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : 1 + b = a) (hM : 0 ≤ M) (hσ_max : 0 < σ_max) (val σ : ℕ → ℝ)
    (hval : ∀ j ∈ Finset.Icc 1 (k + 1), 0 ≤ val j)
    (hσ : ∀ j ∈ Finset.range (k + 1), 0 < σ (j + 1) ∧ σ (j + 1) ≤ σ_max)
    (hsum : ∑ j ∈ Finset.range (k + 1), val (j + 1) ^ a / σ (j + 1) ^ b ≤ M * σ_max) :
    ∃ j ∈ Finset.Icc 1 (k + 1), val j ≤ (M ^ (1 / a) * σ_max) / (((k : ℝ) + 1) ^ (1 / a)) := by
  have hdiv_sum : ∑ j ∈ Finset.range (k + 1), val (j + 1) ^ a / σ_max ^ b ≤ M * σ_max := by
    refine le_trans (Finset.sum_le_sum fun j hj ↦ div_le_div_of_nonneg_left
      (Real.rpow_nonneg (hval (j + 1) (Finset.mem_Icc.mpr ⟨by omega,
        by have := Finset.mem_range.mp hj; omega⟩)) a)
      (Real.rpow_pos_of_pos (hσ j hj).1 b)
      (Real.rpow_le_rpow (hσ j hj).1.le (hσ j hj).2 hb)) hsum
  rw [← Finset.sum_div, div_le_iff₀ (Real.rpow_pos_of_pos hσ_max b), mul_assoc,
    ← Real.rpow_one_add' hσ_max.le (by linarith), hab] at hdiv_sum
  rw [show ∑ j ∈ Finset.range (k + 1), val (j + 1) ^ a =
      ∑ j ∈ Finset.Icc 1 (k + 1), val j ^ a from
    Finset.sum_nbij' (· + 1) (· - 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun _ _ ↦ by omega) (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega)
      (fun _ _ ↦ rfl)] at hdiv_sum
  obtain ⟨j, hj_mem, hj_min⟩ := Finset.exists_min_image (Finset.Icc 1 (k + 1)) val
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  have hcard : ((Finset.Icc 1 (k + 1)).card : ℝ) = (k : ℝ) + 1 := by simp [Nat.card_Icc]
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hval_j_pow : ((k : ℝ) + 1) * val j ^ a ≤ M * σ_max ^ a := by
    have hle : ∑ i ∈ Finset.Icc 1 (k + 1), val j ^ a ≤ ∑ i ∈ Finset.Icc 1 (k + 1), val i ^ a :=
      Finset.sum_le_sum fun i hi ↦ Real.rpow_le_rpow (hval j hj_mem) (hj_min i hi) ha.le
    rw [Finset.sum_const, nsmul_eq_mul, hcard] at hle; exact hle.trans hdiv_sum
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg (hval j hj_mem) a)
    ((le_div_iff₀' hk1_pos).mpr hval_j_pow) (by positivity : 0 ≤ 1 / a)
  refine ⟨j, hj_mem, le_of_eq_of_le ?_ (hrpow.trans_eq ?_)⟩
  · rw [← Real.rpow_mul (hval j hj_mem), mul_one_div_cancel ha.ne', Real.rpow_one]
  · rw [Real.div_rpow (mul_nonneg hM (Real.rpow_nonneg hσ_max.le a)) hk1_pos.le,
      Real.mul_rpow hM (Real.rpow_nonneg hσ_max.le a),
      ← Real.rpow_mul hσ_max.le, mul_one_div_cancel ha.ne', Real.rpow_one]

omit [NormedSpace ℝ E] in
/-- Minimum-norm complexity conversion from a weighted power sum (Gratton–Jerad–Toint 2025). -/
theorem complexity_min_norm_le_of_sum_div_le {k p : ℕ} (hp : 1 ≤ p) {M σ_max : ℝ} (hM : 0 ≤ M)
    (hσ_max : 0 < σ_max) (g : ℕ → E) (σ : ℕ → ℝ)
    (hσ : ∀ j ∈ Finset.range (k + 1), 0 < σ (j + 1) ∧ σ (j + 1) ≤ σ_max)
    (hsum : ∑ j ∈ Finset.range (k + 1),
      ‖g (j + 1)‖ ^ (((p : ℝ) + 1) / (p : ℝ)) / σ (j + 1) ^ (1 / (p : ℝ)) ≤ M * σ_max) :
    ∃ j ∈ Finset.Icc 1 (k + 1),
      ‖g j‖ ≤ (M ^ ((p : ℝ) / ((p : ℝ) + 1)) * σ_max) /
        (((k : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1))) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  simpa only [one_div_div] using exists_le_of_sum_rpow_div_rpow_le
    (by positivity : (0 : ℝ) < ((p : ℝ) + 1) / (p : ℝ)) (by positivity)
    (by field_simp [hp_pos.ne'] : 1 + 1 / (p : ℝ) = ((p : ℝ) + 1) / (p : ℝ)) hM hσ_max
    (fun j ↦ ‖g j‖) σ (fun _ _ ↦ norm_nonneg _) hσ hsum

omit [NormedSpace ℝ E] in
/-- `Finset.inf'` version of `complexity_min_norm_le_of_sum_div_le`. -/
theorem complexity_inf_norm_le_of_sum_div_le {k p : ℕ} (hp : 1 ≤ p) {M σ_max : ℝ} (hM : 0 ≤ M)
    (hσ_max : 0 < σ_max) (g : ℕ → E) (σ : ℕ → ℝ)
    (hσ : ∀ j ∈ Finset.range (k + 1), 0 < σ (j + 1) ∧ σ (j + 1) ≤ σ_max)
    (hsum : ∑ j ∈ Finset.range (k + 1),
      ‖g (j + 1)‖ ^ (((p : ℝ) + 1) / (p : ℝ)) / σ (j + 1) ^ (1 / (p : ℝ)) ≤ M * σ_max) :
    (Finset.Icc 1 (k + 1)).inf' ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩ (fun j ↦ ‖g j‖) ≤
      (M ^ ((p : ℝ) / ((p : ℝ) + 1)) * σ_max) / (((k : ℝ) + 1) ^ ((p : ℝ) / ((p : ℝ) + 1))) :=
  let ⟨_, hj, hbd⟩ := complexity_min_norm_le_of_sum_div_le hp hM hσ_max g σ hσ hsum
  (Finset.inf'_le (fun i ↦ ‖g i‖) hj).trans hbd
end InexactTensor

section Witnesses

/-- Positive and negative witness for `inexactTaylorPoly` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_inexactTaylorPoly_witness :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0) ^ 2
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let T0 : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin 2)) ℝ := 0
    inexactTaylorPoly f 2 (iteratedFDeriv ℝ 2 f 0) 0 e0 = highOrderTaylorPoly f 2 0 (0 + e0) ∧
      inexactTaylorPoly f 2 T0 0 e0 ≠ highOrderTaylorPoly f 2 0 (0 + e0) := by
  intro f e0 T0
  refine ⟨inexactTaylorPoly_exact f (by norm_num) 0 e0, ?_⟩
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e0
  have hcoord0 : ∀ y : EuclideanSpace ℝ (Fin 2), coord0 y = y.ofLp 0 := fun y ↦ by
    simp [coord0, e0, EuclideanSpace.inner_single_left]
  have hf_eq : f = fun x ↦ coord0 x * coord0 x := funext fun x ↦ by simp [f, hcoord0, pow_two]
  have hf1 : fderiv ℝ f = fun x ↦ (2 * coord0 x) • coord0 := by
    ext x v
    have hd := (coord0.hasFDerivAt (x := x)).mul (coord0.hasFDerivAt (x := x))
    rw [show coord0 x • coord0 + coord0 x • coord0 = (2 * coord0 x) • coord0 from by
      ext u; simp; ring] at hd
    rw [hf_eq]; change fderiv ℝ (⇑coord0 * ⇑coord0) x v = _; rw [hd.fderiv]
  have hf2 : fderiv ℝ (fderiv ℝ f) 0 e0 e0 = 2 := by
    have hd := ((coord0.hasFDerivAt (x := 0)).const_mul 2).smul_const coord0
    rw [show ((2 : ℝ) • coord0).smulRight coord0 =
        (2 : ℝ) • ContinuousLinearMap.smulRight coord0 coord0 from by ext; simp; ring] at hd
    rw [hf1, hd.fderiv]; simp [hcoord0, e0]
  have hsub := inexactTaylorPoly_sub_highOrderTaylorPoly f (by norm_num) T0 0 e0
  rw [show (T0 - iteratedFDeriv ℝ 2 f 0) (fun _ ↦ e0) = -2 from by
    simp [T0, iteratedFDeriv_two_apply, hf2]] at hsub
  intro heq; rw [heq, sub_self] at hsub; norm_num at hsub
end Witnesses

end Optimization
