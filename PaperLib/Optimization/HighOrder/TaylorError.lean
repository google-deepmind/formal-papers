module

public import PaperLib.Analysis.SpecialFunctions.LambertLower
public import PaperLib.Optimization.HighOrder.Taylor
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.CPolynomial
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.ContinuousMultilinearMap
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Calculus.IteratedFDeriv.FDerivApply

/-!
# Higher-Order Taylor Error Bounds, Averaged Secant Tensors, and Lambert $W_{-1}$ Inequalities

Reusable analytic and logarithmic-root machinery for higher-order optimization methods on real
normed and inner product spaces under standard Lean axioms:
1. Symmetric multilinear diagonal derivatives and second-derivative Taylor remainder
   `‖D²g(y) - D²(Φ_g^p(·; z))(y)‖ ≤ (L_p / (p - 1)!) * ‖y - z‖ ^ (p - 1)` (Cartis–Gould–Toint
   2022).
2. Averaged $p$-th derivative secant tensor `averagedIteratedFDeriv f p x s`, `contractLast`,
   `curryLeft`/`curryRight` secant identities, and secant Taylor remainder `(L_p / 2) * ‖s‖ ^ 2`.
3. Discrete logarithmic telescoping `sum_Icc_int_sub_div_le_log` and Lambert $W_{-1}$ / $W_0$ root
   enclosures `le_div_mul_lambertWLower_of_log_ineq` and `div_mul_lambertW_le_of_log_ineq`
   (Gratton–Jerad–Toint 2025).
4. Nontrivial positive and sharpness witnesses.

## Main declarations

- `Optimization.hasFDerivAt_symmetricDiag`, `Optimization.fderiv_symmetricDiag_apply`,
  `Optimization.hasFDerivAt_fderiv_symmetricDiag`, `Optimization.fderiv_fderiv_symmetricDiag_apply`,
  `Optimization.norm_fderiv_fderiv_inv_factorial_symmetricDiag_le`,
  `Optimization.HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_sub_highOrderTaylorPoly_le`.
- `Optimization.averagedIteratedFDeriv`, `Optimization.contractLast`,
  `Optimization.averagedIteratedFDeriv_curryLeft`, `Optimization.averagedIteratedFDeriv_curryRight`,
  `Optimization.HasLipschitzIteratedFDeriv.norm_iteratedFDeriv_pred_sub_curryLeft_le`.
- `Optimization.sum_Icc_int_sub_div_le_log`, `Optimization.le_div_mul_lambertWLower_of_log_ineq`,
  `Optimization.div_mul_lambertW_le_of_log_ineq`.
- `Optimization.exists_averagedIteratedFDeriv_secant_witness`,
  `Optimization.exists_lambertWLower_root_sharpness_witness`,
  `Optimization.exists_sum_Icc_int_sub_div_le_log_witness`.

## References

* Coralia Cartis, Sadok Jerad, Karl Welzel, *On Global Rates for Regularization Methods based on
  Secant Derivative Approximations*, arXiv:2509.07580 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace

namespace Optimization

/-! ### Section 1: Symmetric Multilinear Derivatives and Second-Order Taylor Error -/

section SymmetricDiagDeriv
variable {E : Type*}

private lemma fin_update_eq_cons_swap {p : ℕ} (j : Fin (p + 1)) (u x : E) :
    Function.update (fun _ : Fin (p + 1) ↦ x) j u =
      Fin.cons u (fun _ : Fin p ↦ x) ∘ Equiv.swap j 0 := by
  ext k; refine Fin.cases ?_ (fun r ↦ ?_) k
  · by_cases hj : j = 0
    · subst hj; simp
    · rw [Function.update_of_ne (Ne.symm hj), Function.comp_apply, Equiv.swap_apply_right]
      obtain ⟨r, hr⟩ := Fin.exists_succ_eq.mpr hj; rw [← hr, Fin.cons_succ]
  · by_cases hrj : r.succ = j
    · subst hrj; simp [Function.update_self]
    · rw [Function.update_of_ne hrj, Function.comp_apply,
        Equiv.swap_apply_of_ne_of_ne hrj (Fin.succ_ne_zero r), Fin.cons_succ]

private lemma fin_cons_update_eq_comp_swap {p : ℕ} (j : Fin (p + 1)) (u v x : E) :
    Fin.cons u (Function.update (fun _ : Fin (p + 1) ↦ x) j v) =
      Fin.cons u (Fin.cons v (fun _ : Fin p ↦ x)) ∘
        (⟨Fin.cases 0 (fun r ↦ (Equiv.swap j 0 r).succ),
          Fin.cases 0 (fun r ↦ (Equiv.swap j 0 r).succ),
          fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i,
          fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i⟩ : Equiv.Perm (Fin (p + 2))) := by
  rw [fin_update_eq_cons_swap j v x]
  ext k; refine Fin.cases (by simp) (fun r ↦ ?_) k; simp [Function.comp_apply, Fin.cons_succ]

private lemma fin_cons_swap01 {p : ℕ} (u v : E) (m : Fin p → E) :
    Fin.cons v (Fin.cons u m) =
      Fin.cons u (Fin.cons v m) ∘ Equiv.swap (0 : Fin (p + 2)) (1 : Fin (p + 2)) := by
  ext k; refine Fin.cases (by simp) (fun r ↦ Fin.cases (by simp) (fun q ↦ ?_) r) k
  simp only [Function.comp_apply, Fin.cons_succ]
  have hne0 : q.succ.succ ≠ (0 : Fin (p + 2)) := Fin.succ_ne_zero _
  have hne1 : q.succ.succ ≠ (1 : Fin (p + 2)) := fun h ↦ Fin.succ_ne_zero q (Fin.succ_inj.mp h)
  rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1]; rfl

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First Fréchet derivative of `y ↦ T (y, …, y)` for symmetric `(p + 1)`-linear `T`. -/
theorem hasFDerivAt_symmetricDiag {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (p + 1))) (v : Fin (p + 1) → E), T (v ∘ σ) = T v)
    (x : E) :
    HasFDerivAt (fun y ↦ T (fun _ ↦ y))
      (((p + 1 : ℕ) : ℝ) • T.curryLeft.flipMultilinear (fun _ : Fin p ↦ x)) x := by
  classical
  have hraw := HasFDerivAt.multilinear_comp (f := T)
    (g := fun (_ : Fin (p + 1)) (y : E) ↦ y) (g' := fun _ ↦ ContinuousLinearMap.id ℝ E)
    (x := x) (fun _ ↦ hasFDerivAt_id x)
  have heq : (((p + 1 : ℕ) : ℝ) • T.curryLeft.flipMultilinear (fun _ : Fin p ↦ x)) =
      ∑ j : Fin (p + 1),
        (T.toContinuousLinearMap (fun _ : Fin (p + 1) ↦ x) j) ∘L ContinuousLinearMap.id ℝ E := by
    ext u
    simp only [smul_apply, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousMultilinearMap.toContinuousLinearMap_apply,
      ContinuousLinearMap.flipMultilinear_apply_apply, ContinuousMultilinearMap.curryLeft_apply,
      smul_eq_mul]
    have hconst : ∀ j : Fin (p + 1),
        T (Function.update (fun _ : Fin (p + 1) ↦ x) j u) =
          T (Fin.cons u (fun _ : Fin p ↦ x)) := fun j ↦ by
      rw [fin_update_eq_cons_swap j u x]; exact hsym _ _
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact heq ▸ hraw

/-- Formula for `fderiv ℝ (fun y ↦ T (fun _ ↦ y)) x u` for symmetric `(p + 1)`-linear `T`. -/
theorem fderiv_symmetricDiag_apply {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (p + 1))) (v : Fin (p + 1) → E), T (v ∘ σ) = T v)
    (x u : E) :
    fderiv ℝ (fun y ↦ T (fun _ ↦ y)) x u =
      ((p + 1 : ℕ) : ℝ) * T (Fin.cons u (fun _ : Fin p ↦ x)) := by
  rw [(hasFDerivAt_symmetricDiag T hsym x).fderiv]; simp [smul_eq_mul]

/-- Second Fréchet derivative of `y ↦ T (y, …, y)` for symmetric `(p + 2)`-linear `T`. -/
theorem hasFDerivAt_fderiv_symmetricDiag {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 2) ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (p + 2))) (v : Fin (p + 2) → E), T (v ∘ σ) = T v)
    (x : E) :
    HasFDerivAt (fun y ↦ fderiv ℝ (fun z ↦ T (fun _ ↦ z)) y)
      ((((p + 2 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ)) •
        (T.curryLeft.flipMultilinear.curryLeft.flipMultilinear (fun _ : Fin p ↦ x)).flip) x := by
  classical
  let M : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) (E →L[ℝ] ℝ) :=
    ((p + 2 : ℕ) : ℝ) • T.curryLeft.flipMultilinear
  rw [show (fun y ↦ fderiv ℝ (fun z ↦ T (fun _ ↦ z)) y) = fun y ↦ M (fun _ : Fin (p + 1) ↦ y) from
    funext fun y ↦ (hasFDerivAt_symmetricDiag T hsym y).fderiv]
  have hraw := HasFDerivAt.multilinear_comp (f := M)
    (g := fun (_ : Fin (p + 1)) (y : E) ↦ y) (g' := fun _ ↦ ContinuousLinearMap.id ℝ E)
    (x := x) (fun _ ↦ hasFDerivAt_id x)
  have heq : ((((p + 2 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ)) •
        (T.curryLeft.flipMultilinear.curryLeft.flipMultilinear (fun _ : Fin p ↦ x)).flip) =
      ∑ j : Fin (p + 1),
        (M.toContinuousLinearMap (fun _ : Fin (p + 1) ↦ x) j) ∘L ContinuousLinearMap.id ℝ E := by
    ext v u
    simp only [smul_apply, ContinuousLinearMap.flip_apply, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
      ContinuousMultilinearMap.toContinuousLinearMap_apply,
      ContinuousLinearMap.flipMultilinear_apply_apply, ContinuousMultilinearMap.curryLeft_apply,
      smul_eq_mul, M]
    have hconst : ∀ j : Fin (p + 1),
        T (Fin.cons u (Function.update (fun _ : Fin (p + 1) ↦ x) j v)) =
          T (Fin.cons u (Fin.cons v (fun _ : Fin p ↦ x))) := fun j ↦ by
      rw [fin_cons_update_eq_comp_swap j u v x]; exact hsym _ _
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [fin_cons_swap01 v u (fun _ ↦ x), hsym]; ring
  exact heq ▸ hraw

/-- Formula for `fderiv ℝ (fderiv ℝ (fun z ↦ T (fun _ ↦ z))) x u v`. -/
theorem fderiv_fderiv_symmetricDiag_apply {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 2) ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (p + 2))) (v : Fin (p + 2) → E), T (v ∘ σ) = T v)
    (x u v : E) :
    fderiv ℝ (fderiv ℝ (fun z ↦ T (fun _ ↦ z))) x u v =
      ((p + 2 : ℕ) : ℝ) * ((p + 1 : ℕ) : ℝ) *
        T (Fin.cons u (Fin.cons v (fun _ : Fin p ↦ x))) := by
  rw [(hasFDerivAt_fderiv_symmetricDiag T hsym x).fderiv]; simp [smul_eq_mul, mul_assoc]

/-- Operator-norm bound on `D² (s ↦ (p!)⁻¹ * T (s, …, s))` for symmetric `p`-linear `T`. -/
theorem norm_fderiv_fderiv_inv_factorial_symmetricDiag_le {p : ℕ} (hp : 2 ≤ p)
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin p)) (v : Fin p → E), T (v ∘ σ) = T v) (s : E) :
    ‖fderiv ℝ (fderiv ℝ (fun y ↦ (p.factorial : ℝ)⁻¹ * T (fun _ ↦ y))) s‖ ≤
      (‖T‖ / ((p - 2).factorial : ℝ)) * ‖s‖ ^ (p - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 2 := ⟨p - 2, by omega⟩
  rw [show r + 2 - 2 = r from Nat.add_sub_cancel r 2]
  let c : ℝ := ((r + 2).factorial : ℝ)⁻¹
  have hT_cd : ContDiff ℝ ⊤ (fun y : E ↦ T (fun _ ↦ y)) :=
    (T.contDiff).comp (contDiff_pi.mpr fun _ ↦ contDiff_id)
  have hf1 : fderiv ℝ (fun y : E ↦ c * T (fun _ ↦ y)) =
      fun y ↦ c • fderiv ℝ (fun z : E ↦ T (fun _ ↦ z)) y := by
    ext y u; exact ((hT_cd.differentiable (by simp) y).hasFDerivAt.const_mul c).fderiv ▸ rfl
  have hf2 : fderiv ℝ (fderiv ℝ (fun y : E ↦ c * T (fun _ ↦ y))) s =
      c • fderiv ℝ (fderiv ℝ (fun z : E ↦ T (fun _ ↦ z))) s := by
    rw [hf1]
    exact (((hT_cd.fderiv_right (m := 1) (by simp)).differentiable
      one_ne_zero s).hasFDerivAt.const_smul c).fderiv
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖fderiv ℝ (fderiv ℝ (fun y ↦ c * T (fun _ ↦ y))) s u v‖ ≤ _
  rw [hf2, smul_apply, smul_apply, smul_eq_mul, fderiv_fderiv_symmetricDiag_apply T hsym s u v,
    Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ c), abs_mul,
    abs_of_nonneg (by positivity)]
  have hT_bd : |T (Fin.cons u (Fin.cons v (fun _ : Fin r ↦ s)))| ≤
      ‖T‖ * (‖u‖ * (‖v‖ * ‖s‖ ^ r)) := by
    rw [← Real.norm_eq_abs]; refine (T.le_opNorm _).trans_eq ?_
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hfac : c * (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ)) = (r.factorial : ℝ)⁻¹ := by
    simp only [c, Nat.factorial_succ]; push_cast
    rw [show ((r : ℝ) + 1 + 1) = (r : ℝ) + 2 by ring]
    field_simp [(by positivity : (r.factorial : ℝ) ≠ 0),
      (by positivity : ((r : ℝ) + 1) ≠ 0), (by positivity : ((r : ℝ) + 2) ≠ 0)]
  calc c * (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ) * |T (Fin.cons u (Fin.cons v (fun _ ↦ s)))|)
      = (c * (((r + 2 : ℕ) : ℝ) * ((r + 1 : ℕ) : ℝ))) *
          |T (Fin.cons u (Fin.cons v (fun _ ↦ s)))| := by ring
    _ ≤ (r.factorial : ℝ)⁻¹ * (‖T‖ * (‖u‖ * (‖v‖ * ‖s‖ ^ r))) := by
        rw [hfac]; exact mul_le_mul_of_nonneg_left hT_bd (by positivity)
    _ = (‖T‖ / (r.factorial : ℝ)) * ‖s‖ ^ r * ‖u‖ * ‖v‖ := by rw [div_eq_mul_inv]; ring

/-- The Taylor polynomial `w ↦ highOrderTaylorPoly g p z w` is `C^∞`. -/
theorem contDiff_highOrderTaylorPoly (g : E → ℝ) (p : ℕ) (z : E) :
    ContDiff ℝ ⊤ (fun w ↦ highOrderTaylorPoly g p z w) := by
  simp_rw [highOrderTaylorPoly_eq_sum_range]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul ((iteratedFDeriv ℝ i g z).contDiff.comp
    (contDiff_pi.mpr fun _ ↦ contDiff_id.sub contDiff_const))

private lemma fderiv_eval_eq {F : E → E →L[ℝ] ℝ} (hF : ∀ y, DifferentiableAt ℝ F y) (y u v : E) :
    fderiv ℝ (fun w ↦ F w v) y u = fderiv ℝ F y u v := by
  have hda := (ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp y (hF y).hasFDerivAt
  change fderiv ℝ (⇑(ContinuousLinearMap.apply ℝ ℝ v) ∘ F) y u = _
  rw [hda.fderiv]; rfl

private lemma fderiv_fderiv_highOrderTaylorPoly_apply {g : E → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {z : E} (hcd : ContDiff ℝ p g) (y u v : E) :
    fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y u v =
      highOrderTaylorPoly (fun t ↦ fderiv ℝ (fderiv ℝ g) t u v) (p - 2) z y := by
  have hpoly_diff : ∀ w, DifferentiableAt ℝ (fderiv ℝ (fun t ↦ highOrderTaylorPoly g p z t)) w :=
    ((contDiff_highOrderTaylorPoly g p z).fderiv_right (m := 1) (by simp)).differentiable
      one_ne_zero
  rw [← fderiv_eval_eq hpoly_diff y u v]
  have hstep1 : (fun w ↦ fderiv ℝ (fun t ↦ highOrderTaylorPoly g p z t) w v) =
      fun w ↦ highOrderTaylorPoly (fun t ↦ fderiv ℝ g t v) (p - 1) z w :=
    funext fun w ↦ fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv (by omega) hcd w v
  have hcd_v : ContDiff ℝ ((p - 1 : ℕ)) (fun t ↦ fderiv ℝ g t v) :=
    (hcd.fderiv_right (by norm_cast; omega)).clm_apply contDiff_const
  rw [hstep1, fderiv_highOrderTaylorPoly_eq_highOrderTaylorPoly_fderiv (by omega) hcd_v y u,
    show p - 1 - 1 = p - 2 from by omega]
  have hfg : ∀ t, DifferentiableAt ℝ (fderiv ℝ g) t :=
    (hcd.fderiv_right (m := 1) (by exact_mod_cast hp)).differentiable one_ne_zero
  simp_rw [fderiv_eval_eq hfg _ u v]

/-- Second-derivative Taylor remainder bound (Cartis–Gould–Toint 2022):
`‖D²g(y) - D²_y(Φ_g^p(y; z))‖ ≤ (L_p / (p - 1)!) * ‖y - z‖ ^ (p - 1)`. -/
theorem HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_sub_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedFDeriv g p L_p) (z y : E) :
    ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) := by
  have hbd_nn : 0 ≤ (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) :=
    mul_nonneg (div_nonneg hg.1 (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _)
  refine ContinuousLinearMap.opNorm_le_bound _ hbd_nn fun u ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hbd_nn (norm_nonneg u)) fun v ↦ ?_
  change ‖fderiv ℝ (fderiv ℝ g) y u v -
      fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y u v‖ ≤ _
  rw [fderiv_fderiv_highOrderTaylorPoly_apply hp hcd y u v, Real.norm_eq_abs]
  rcases eq_or_lt_of_le hp with rfl | hgt
  · simp only [Nat.sub_self, highOrderTaylorPoly_zero, show 2 - 1 = 1 from rfl,
      Nat.factorial_one, Nat.cast_one, div_one, pow_one]
    rw [show |fderiv ℝ (fderiv ℝ g) y u v - fderiv ℝ (fderiv ℝ g) z u v| =
        ‖(iteratedFDeriv ℝ 2 g y - iteratedFDeriv ℝ 2 g z) ![u, v]‖ by
      rw [Real.norm_eq_abs]; simp [iteratedFDeriv_two_apply]]
    refine ((iteratedFDeriv ℝ 2 g y - iteratedFDeriv ℝ 2 g z).le_opNorm ![u, v]).trans ?_
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact (mul_le_mul_of_nonneg_right (hg.2 y z) (by positivity)).trans_eq (by ring)
  · obtain ⟨r, rfl⟩ : ∃ r, p = r + 3 := ⟨p - 3, by omega⟩
    rw [show r + 3 - 2 = r + 1 from by omega, show r + 3 - 1 = r + 2 from by omega]
    have hcd_v : ContDiff ℝ ((r + 2 : ℕ)) (fun t ↦ fderiv ℝ g t v) :=
      (hcd.fderiv_right (by norm_cast)).clm_apply contDiff_const
    have hord_ms : minSmoothness ℝ ((r + 2) + 1) ≤ ((r + 3 : ℕ) : WithTop ℕ∞) := by
      simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast
    have hlip_v : HasLipschitzIteratedFDeriv (fun t ↦ fderiv ℝ g t v) (r + 2) (L_p * ‖v‖) := by
      refine ⟨mul_nonneg hg.1 (norm_nonneg v), fun a b ↦ ?_⟩
      rw [hcd.iteratedFDeriv_fderiv_apply hord_ms, hcd.iteratedFDeriv_fderiv_apply hord_ms,
        ← sub_apply]
      calc ‖(fderiv ℝ (iteratedFDeriv ℝ (r + 2) g) a -
              fderiv ℝ (iteratedFDeriv ℝ (r + 2) g) b) v‖
          ≤ ‖fderiv ℝ (iteratedFDeriv ℝ (r + 2) g) a -
              fderiv ℝ (iteratedFDeriv ℝ (r + 2) g) b‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ v
        _ = ‖iteratedFDeriv ℝ (r + 3) g a - iteratedFDeriv ℝ (r + 3) g b‖ * ‖v‖ := by
            congr 1; rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
            exact ((continuousMultilinearCurryLeftEquiv ℝ
              (fun _ : Fin (r + 3) ↦ E) ℝ).symm.norm_map _).symm
        _ ≤ (L_p * ‖a - b‖) * ‖v‖ := mul_le_mul_of_nonneg_right (hg.2 a b) (norm_nonneg v)
        _ = L_p * ‖v‖ * ‖a - b‖ := by ring
    have hfg : ∀ t, DifferentiableAt ℝ (fderiv ℝ g) t :=
      (hcd.fderiv_right (m := 1) (by exact_mod_cast (by omega : 2 ≤ r + 3))).differentiable
        one_ne_zero
    have heq_uv : (fun t ↦ fderiv ℝ (fderiv ℝ g) t u v) =
        fun t ↦ fderiv ℝ (fun t' ↦ fderiv ℝ g t' v) t u :=
      funext fun t ↦ (fderiv_eval_eq hfg t u v).symm
    have hcd_uv : ContDiff ℝ ((r + 1 : ℕ)) (fun t ↦ fderiv ℝ (fderiv ℝ g) t u v) := by
      rw [heq_uv]; exact (hcd_v.fderiv_right (by norm_cast)).clm_apply contDiff_const
    have hlip_uv : HasLipschitzIteratedDeriv (fun t ↦ fderiv ℝ (fderiv ℝ g) t u v)
        (r + 1) (L_p * ‖v‖ * ‖u‖) := by
      rw [heq_uv]
      simpa [Nat.add_sub_cancel] using
        hlip_v.hasLipschitzIteratedDeriv_fderiv (p := r + 2) (by omega) hcd_v u
    refine (hlip_uv.abs_sub_highOrderTaylorPoly_le (Nat.succ_pos r) hcd_uv z y).trans_eq ?_
    rw [show (r + 1) + 1 = r + 2 from by omega]; ring

/-- Shifted second-derivative Taylor remainder bound at `y = x + s` with
`s' ↦ Φ_g^p(x + s'; x)`. -/
theorem HasLipschitzIteratedFDeriv.norm_fderiv_fderiv_shift_sub_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedFDeriv g p L_p) (x s : E) :
    ‖fderiv ℝ (fderiv ℝ g) (x + s) -
        fderiv ℝ (fderiv ℝ (fun s' ↦ highOrderTaylorPoly g p x (x + s'))) s‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) := by
  have h1 : fderiv ℝ (fun s' ↦ highOrderTaylorPoly g p x (x + s')) =
      fun s' ↦ fderiv ℝ (fun w ↦ highOrderTaylorPoly g p x w) (x + s') := by
    ext s' v; rw [fderiv_comp_add_left]
  rw [h1, fderiv_comp_add_left]
  simpa [add_sub_cancel_left] using
    hg.norm_fderiv_fderiv_sub_highOrderTaylorPoly_le hp hcd x (x + s)
end SymmetricDiagDeriv

section SymmetricDiagInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem HasLipschitzIteratedDeriv.norm_fderiv_fderiv_sub_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedDeriv g p L_p) (z y : E) :
    ‖fderiv ℝ (fderiv ℝ g) y - fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) :=
  (hg.hasLipschitzIteratedFDeriv hcd).norm_fderiv_fderiv_sub_highOrderTaylorPoly_le hp hcd z y

theorem HasLipschitzIteratedDeriv.norm_fderiv_fderiv_shift_sub_highOrderTaylorPoly_le {g : E → ℝ}
    {p : ℕ} (hp : 2 ≤ p) {L_p : ℝ} (hcd : ContDiff ℝ p g)
    (hg : HasLipschitzIteratedDeriv g p L_p) (x s : E) :
    ‖fderiv ℝ (fderiv ℝ g) (x + s) -
        fderiv ℝ (fderiv ℝ (fun s' ↦ highOrderTaylorPoly g p x (x + s'))) s‖ ≤
      (L_p / ((p - 1).factorial : ℝ)) * ‖s‖ ^ (p - 1) :=
  (hg.hasLipschitzIteratedFDeriv hcd).norm_fderiv_fderiv_shift_sub_highOrderTaylorPoly_le hp hcd x s

/-- Operator-norm bound between explicit Hessian operators `H_g` and `H_Phi`. -/
theorem HasLipschitzIteratedDeriv.norm_sub_hessian_le {g : E → ℝ} {p : ℕ} (hp : 2 ≤ p)
    {L_p : ℝ} (hcd : ContDiff ℝ p g) (hg : HasLipschitzIteratedDeriv g p L_p) {z y : E}
    {Hg HPhi : E →L[ℝ] E}
    (hHg : HasFDerivAt (fderiv ℝ g) ((innerSL ℝ (E := E)).comp Hg) y)
    (hHPhi : HasFDerivAt (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w))
      ((innerSL ℝ (E := E)).comp HPhi) y) :
    ‖Hg - HPhi‖ ≤ (L_p / ((p - 1).factorial : ℝ)) * ‖y - z‖ ^ (p - 1) := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (div_nonneg hg.1 (Nat.cast_nonneg _)) (pow_nonneg (norm_nonneg _) _)) fun u ↦ ?_
  have hnorm : ‖(Hg - HPhi) u‖ =
      ‖(fderiv ℝ (fderiv ℝ g) y -
          fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g p z w)) y) u‖ := by
    rw [hHg.fderiv, hHPhi.fderiv]
    change ‖Hg u - HPhi u‖ = ‖innerSL ℝ (Hg u) - innerSL ℝ (HPhi u)‖
    rw [← map_sub, innerSL_apply_norm]
  rw [hnorm]
  exact (ContinuousLinearMap.le_opNorm _ u).trans <| mul_le_mul_of_nonneg_right
    (hg.norm_fderiv_fderiv_sub_highOrderTaylorPoly_le hp hcd z y) (norm_nonneg u)
end SymmetricDiagInner

/-! ### Section 2: Averaged $p$-th Derivative Secant Tensor and Secant Taylor Error -/

section AveragedTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The averaged $p$-th order iterated Fréchet derivative along `[x, x + s]`:
`∫ t in 0..1, D^p f(x + t • s)` when `t ↦ D^p f(x + t • s)` is continuous on `[0, 1]`, and `0`
otherwise. Constructed via `MultilinearMap.mkContinuous` from scalar interval integrals. -/
noncomputable def averagedIteratedFDeriv (f : E → ℝ) (p : ℕ) (x s : E) :
    ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ := by
  classical
  exact if hcont : ContinuousOn (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s)) (Icc 0 1) then
    MultilinearMap.mkContinuous
      { toFun := fun v ↦ ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ p f (x + t • s) v
        map_update_add' := fun v i a b ↦ by
          have hi : ∀ w : Fin p → E,
              IntervalIntegrable (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s) w) volume 0 1 :=
            fun w ↦ ((continuous_eval_const w).comp_continuousOn hcont).intervalIntegrable_of_Icc
              zero_le_one
          simp_rw [ContinuousMultilinearMap.map_update_add]
          exact intervalIntegral.integral_add (hi _) (hi _)
        map_update_smul' := fun v i c a ↦ by
          have hi : IntervalIntegrable
              (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s) (Function.update v i a))
              volume 0 1 :=
            ((continuous_eval_const _).comp_continuousOn hcont).intervalIntegrable_of_Icc
              zero_le_one
          simp_rw [ContinuousMultilinearMap.map_update_smul, smul_eq_mul]
          exact intervalIntegral.integral_const_mul c _ }
      (∫ t in (0 : ℝ)..1, ‖iteratedFDeriv ℝ p f (x + t • s)‖) fun v ↦ by
        have hint : IntervalIntegrable
            (fun t : ℝ ↦ ‖iteratedFDeriv ℝ p f (x + t • s)‖ * ∏ i, ‖v i‖) volume 0 1 :=
          (hcont.norm.mul continuousOn_const).intervalIntegrable_of_Icc zero_le_one
        refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
          (Filter.Eventually.of_forall fun t _ ↦
            (iteratedFDeriv ℝ p f (x + t • s)).le_opNorm v) hint).trans_eq ?_
        exact intervalIntegral.integral_mul_const (∏ i, ‖v i‖)
          (fun t ↦ ‖iteratedFDeriv ℝ p f (x + t • s)‖)
  else 0

theorem averagedIteratedFDeriv_apply_of_continuousOn {f : E → ℝ} {p : ℕ} {x s : E}
    (hcont : ContinuousOn (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s)) (Icc 0 1))
    (v : Fin p → E) :
    averagedIteratedFDeriv f p x s v = ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ p f (x + t • s) v := by
  classical rw [averagedIteratedFDeriv]; split_ifs; rfl

theorem averagedIteratedFDeriv_apply {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ p f)
    (x s : E) (v : Fin p → E) :
    averagedIteratedFDeriv f p x s v = ∫ t in (0 : ℝ)..1, iteratedFDeriv ℝ p f (x + t • s) v :=
  averagedIteratedFDeriv_apply_of_continuousOn
    (((hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).continuousOn) v

@[simp, grind =]
theorem averagedIteratedFDeriv_zero_right (f : E → ℝ) (p : ℕ) (x : E) :
    averagedIteratedFDeriv f p x 0 = iteratedFDeriv ℝ p f x := by
  ext v
  have hcont : ContinuousOn (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • (0 : E))) (Icc 0 1) := by
    simp only [smul_zero, add_zero]; exact continuousOn_const
  rw [averagedIteratedFDeriv_apply_of_continuousOn hcont v]; simp

theorem averagedIteratedFDeriv_const_of_ne_zero (c : ℝ) {p : ℕ} (hp : p ≠ 0) (x s : E) :
    averagedIteratedFDeriv (fun _ : E ↦ c) p x s = 0 := by
  ext v; rw [averagedIteratedFDeriv_apply contDiff_const]; simp [iteratedFDeriv_const_of_ne hp]

/-- Symmetry of `averagedIteratedFDeriv` under arbitrary argument permutations. -/
theorem averagedIteratedFDeriv_perm_eq {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ p f) (x s : E)
    (σ : Equiv.Perm (Fin p)) (v : Fin p → E) :
    averagedIteratedFDeriv f p x s (v ∘ σ) = averagedIteratedFDeriv f p x s v := by
  rw [averagedIteratedFDeriv_apply hf, averagedIteratedFDeriv_apply hf]
  exact intervalIntegral.integral_congr fun t _ ↦ iteratedFDeriv_perm_eq hf.contDiffAt σ v

/-- Contraction of the last slot of a continuous `(p + 1)`-multilinear form with `s`. -/
noncomputable def contractLast {p : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ)
    (s : E) : ContinuousMultilinearMap ℝ (fun _ : Fin p ↦ E) ℝ :=
  T.curryRight.flipLinear s

theorem contractLast_def {p : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ)
    (s : E) : contractLast T s = T.curryRight.flipLinear s := by rfl

@[simp, grind =]
theorem contractLast_apply {p : ℕ} (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ)
    (s : E) (m : Fin p → E) : contractLast T s m = T (Fin.snoc m s) := by rfl

@[simp] theorem contractLast_zero_left {p : ℕ} (s : E) :
    contractLast (0 : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ) s = 0 := by
  ext m; simp

@[simp] theorem contractLast_zero_right {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ) :
    contractLast T 0 = 0 := by
  ext m; exact T.map_coord_zero (Fin.last p) (by simp)

theorem norm_contractLast_le {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ) (s : E) :
    ‖contractLast T s‖ ≤ ‖T‖ * ‖s‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun m ↦ ?_
  rw [contractLast_apply]; exact (T.norm_map_snoc_le m s).trans_eq (by ring)

theorem contractLast_eq_curryLeft_of_perm {p : ℕ}
    (T : ContinuousMultilinearMap ℝ (fun _ : Fin (p + 1) ↦ E) ℝ)
    (hsym : ∀ (σ : Equiv.Perm (Fin (p + 1))) (v : Fin (p + 1) → E), T (v ∘ σ) = T v) (s : E) :
    contractLast T s = T.curryLeft s := by
  ext m; rw [contractLast_apply, ContinuousMultilinearMap.curryLeft_apply]
  let σ : Equiv.Perm (Fin (p + 1)) :=
    { toFun := Fin.lastCases 0 Fin.succ, invFun := Fin.cases (Fin.last p) Fin.castSucc,
      left_inv := fun i ↦ Fin.lastCases (by simp) (fun _ ↦ by simp) i,
      right_inv := fun i ↦ Fin.cases (by simp) (fun _ ↦ by simp) i }
  rw [show Fin.snoc m s = Fin.cons s m ∘ σ from by
    ext i; refine Fin.lastCases (by simp [σ]) (fun _ ↦ by simp [σ]) i]
  exact hsym σ _

/-- High-order secant identity:
`(averagedIteratedFDeriv f (p + 1) x s).curryLeft s = D^p f(x + s) - D^p f(x)`. -/
theorem averagedIteratedFDeriv_curryLeft {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ (p + 1) f)
    (x s : E) :
    (averagedIteratedFDeriv f (p + 1) x s).curryLeft s =
      iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x := by
  ext m
  rw [ContinuousMultilinearMap.curryLeft_apply,
    averagedIteratedFDeriv_apply hf (x := x) (s := s) (Fin.cons s m), sub_apply]
  have hcont_d : Continuous (fun t : ℝ ↦ iteratedFDeriv ℝ (p + 1) f (x + t • s) (Fin.cons s m)) :=
    ((hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).eval_const _
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ p f (x + τ • s) m)
        (iteratedFDeriv ℝ (p + 1) f (x + t • s) (Fin.cons s m)) t := fun t _ ↦ by
    have hD : HasFDerivAt (iteratedFDeriv ℝ p f) (fderiv ℝ (iteratedFDeriv ℝ p f) (x + t • s))
        (x + t • s) :=
      (hf.contDiffAt.differentiableAt_iteratedFDeriv (by norm_cast; omega)).hasFDerivAt
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hev :=
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin p ↦ E) ℝ m).hasFDerivAt.comp_hasDerivAt
        t (hD.comp_hasDerivAt t hline)
    change HasDerivAt (fun τ : ℝ ↦ iteratedFDeriv ℝ p f (x + τ • s) m)
      (fderiv ℝ (iteratedFDeriv ℝ p f) (x + t • s) s m) t at hev
    rw [iteratedFDeriv_succ_apply_left]; exact hev
  simpa only [one_smul, zero_smul, add_zero] using
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_d.intervalIntegrable 0 1)

/-- High-order secant identity for `contractLast`. -/
theorem averagedIteratedFDeriv_contractLast {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ (p + 1) f)
    (x s : E) :
    contractLast (averagedIteratedFDeriv f (p + 1) x s) s =
      iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x := by
  rw [contractLast_eq_curryLeft_of_perm _ (averagedIteratedFDeriv_perm_eq hf x s) s]
  exact averagedIteratedFDeriv_curryLeft hf x s

/-- High-order secant identity for `curryRight`. -/
theorem averagedIteratedFDeriv_curryRight {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ (p + 1) f)
    (x s : E) :
    (averagedIteratedFDeriv f (p + 1) x s).curryRight.flipLinear s =
      iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x := by
  rw [← contractLast_def]
  exact averagedIteratedFDeriv_contractLast hf x s

theorem averagedIteratedFDeriv_curryRight_apply {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ (p + 1) f)
    (x s : E) (m : Fin p → E) :
    (averagedIteratedFDeriv f (p + 1) x s).curryRight m s =
      (iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x) m := by
  exact congrArg (fun L ↦ L m) (averagedIteratedFDeriv_curryRight hf x s)

private lemma norm_averagedIteratedFDeriv_sub_pt_le {f : E → ℝ} {p : ℕ} (hf : ContDiff ℝ p f)
    (x s z : E) {C : ℝ} (hC : 0 ≤ C) {b : ℝ → ℝ} (hb_cont : Continuous b)
    (hb_int : ∫ t in (0 : ℝ)..1, b t = 1 / 2)
    (hbd : ∀ t ∈ Ioc (0 : ℝ) 1, ‖iteratedFDeriv ℝ p f (x + t • s) - iteratedFDeriv ℝ p f z‖ ≤
      C * b t) :
    ‖averagedIteratedFDeriv f p x s - iteratedFDeriv ℝ p f z‖ ≤ C / 2 := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [sub_apply, averagedIteratedFDeriv_apply hf]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ iteratedFDeriv ℝ p f (x + t • s) v) volume 0 1 :=
    (((hf.continuous_iteratedFDeriv le_rfl).comp (by fun_prop)).eval_const v).intervalIntegrable 0 1
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ iteratedFDeriv ℝ p f z v) volume 0 1 :=
    continuous_const.intervalIntegrable 0 1
  rw [show iteratedFDeriv ℝ p f z v = ∫ _ in (0 : ℝ)..1, iteratedFDeriv ℝ p f z v by simp,
    ← intervalIntegral.integral_sub hi1 hi2]
  have hint : IntervalIntegrable (fun t : ℝ ↦ (C * ∏ i, ‖v i‖) * b t) volume 0 1 :=
    (continuous_const.mul hb_cont).intervalIntegrable 0 1
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t ht ↦ ?_) hint).trans_eq ?_
  · change ‖(iteratedFDeriv ℝ p f (x + t • s) - iteratedFDeriv ℝ p f z) v‖ ≤ _
    refine ((iteratedFDeriv ℝ p f (x + t • s) - iteratedFDeriv ℝ p f z).le_opNorm v).trans ?_
    exact (mul_le_mul_of_nonneg_right (hbd t ht)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)).trans_eq (by ring)
  · rw [intervalIntegral.integral_const_mul, hb_int]; ring

/-- Distance between `averagedIteratedFDeriv f p x s` and `D^p f(x)` is `≤ (L_p / 2) * ‖s‖`. -/
theorem norm_averagedIteratedFDeriv_sub_left_le {f : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p) (x s : E) :
    ‖averagedIteratedFDeriv f p x s - iteratedFDeriv ℝ p f x‖ ≤ (L_p / 2) * ‖s‖ := by
  refine (norm_averagedIteratedFDeriv_sub_pt_le hf x s x (mul_nonneg hlip.1 (norm_nonneg s))
    (continuous_id : Continuous (fun t : ℝ ↦ t)) (by simp) fun t ht ↦ ?_).trans_eq (by ring)
  refine (hlip.2 (x + t • s) x).trans_eq ?_
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1.le]; dsimp; ring

/-- Distance between `averagedIteratedFDeriv f p x s` and `D^p f(x + s)` is `≤ (L_p / 2) * ‖s‖`. -/
theorem norm_averagedIteratedFDeriv_sub_right_le {f : E → ℝ} {p : ℕ} {L_p : ℝ}
    (hf : ContDiff ℝ p f) (hlip : HasLipschitzIteratedFDeriv f p L_p) (x s : E) :
    ‖averagedIteratedFDeriv f p x s - iteratedFDeriv ℝ p f (x + s)‖ ≤ (L_p / 2) * ‖s‖ := by
  have hint : ∫ t in (0 : ℝ)..1, (1 - t) = 1 / 2 := by
    rw [intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u) (1 : ℝ), integral_id]; norm_num
  refine (norm_averagedIteratedFDeriv_sub_pt_le hf x s (x + s) (mul_nonneg hlip.1 (norm_nonneg s))
    (by fun_prop : Continuous fun t : ℝ ↦ 1 - t) hint fun t ht ↦ ?_).trans_eq (by ring)
  refine (hlip.2 (x + t • s) (x + s)).trans_eq ?_
  rw [show (x + t • s) - (x + s) = -(1 - t) • s by rw [neg_smul, sub_smul, one_smul]; abel,
    norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (sub_nonneg.mpr ht.2)]; ring

/-- Uniform norm bound on `averagedIteratedFDeriv` from a uniform bound on `D^p f`. -/
theorem norm_averagedIteratedFDeriv_le {f : E → ℝ} {p : ℕ} {κ_p : ℝ} (hf : ContDiff ℝ p f)
    (hbd : ∀ y : E, ‖iteratedFDeriv ℝ p f y‖ ≤ κ_p) (x s : E) :
    ‖averagedIteratedFDeriv f p x s‖ ≤ κ_p := by
  refine ContinuousMultilinearMap.opNorm_le_bound ((norm_nonneg _).trans (hbd x)) fun v ↦ ?_
  rw [averagedIteratedFDeriv_apply hf]
  refine (intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (Filter.Eventually.of_forall fun t _ ↦
      (iteratedFDeriv ℝ p f (x + t • s)).le_of_opNorm_le (hbd _) v)
    (continuous_const.intervalIntegrable 0 1)).trans_eq (by simp)

/-- Left-curried secant Taylor remainder bound (Cartis–Gould–Toint 2022):
`‖D^p f(x + s) - D^p f(x) - (D^{p+1} f(x)).curryLeft s‖ ≤ (L / 2) * ‖s‖ ^ 2`. -/
theorem HasLipschitzIteratedFDeriv.norm_iteratedFDeriv_pred_sub_curryLeft_le {f : E → ℝ} {p : ℕ}
    {L : ℝ} (hf : ContDiff ℝ (p + 1) f) (hlip : HasLipschitzIteratedFDeriv f (p + 1) L)
    (x s : E) :
    ‖iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x -
        (iteratedFDeriv ℝ (p + 1) f x).curryLeft s‖ ≤ (L / 2) * ‖s‖ ^ 2 := by
  rw [← averagedIteratedFDeriv_curryLeft hf x s,
    show (averagedIteratedFDeriv f (p + 1) x s).curryLeft s -
        (iteratedFDeriv ℝ (p + 1) f x).curryLeft s =
      (averagedIteratedFDeriv f (p + 1) x s - iteratedFDeriv ℝ (p + 1) f x).curryLeft s by
    ext; simp]
  refine ((averagedIteratedFDeriv f (p + 1) x s - iteratedFDeriv ℝ (p + 1) f x).curryLeft.le_opNorm
    s).trans ?_
  rw [ContinuousMultilinearMap.curryLeft_norm]
  exact (mul_le_mul_of_nonneg_right (norm_averagedIteratedFDeriv_sub_left_le hf hlip x s)
    (norm_nonneg s)).trans_eq (by ring)

/-- Last-slot contracted secant Taylor remainder bound (Cartis–Gould–Toint 2022). -/
theorem HasLipschitzIteratedFDeriv.norm_iteratedFDeriv_pred_sub_contractLast_le {f : E → ℝ} {p : ℕ}
    {L : ℝ} (hf : ContDiff ℝ (p + 1) f) (hlip : HasLipschitzIteratedFDeriv f (p + 1) L)
    (x s : E) :
    ‖iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x -
        contractLast (iteratedFDeriv ℝ (p + 1) f x) s‖ ≤ (L / 2) * ‖s‖ ^ 2 := by
  rw [contractLast_eq_curryLeft_of_perm _ (iteratedFDeriv_perm_eq hf.contDiffAt) s]
  exact hlip.norm_iteratedFDeriv_pred_sub_curryLeft_le hf x s

/-- Right-curried secant Taylor remainder bound (Cartis–Gould–Toint 2022). -/
theorem HasLipschitzIteratedFDeriv.norm_iteratedFDeriv_pred_sub_curryRight_le {f : E → ℝ} {p : ℕ}
    {L : ℝ} (hf : ContDiff ℝ (p + 1) f) (hlip : HasLipschitzIteratedFDeriv f (p + 1) L)
    (x s : E) :
    ‖iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x -
        (iteratedFDeriv ℝ (p + 1) f x).curryRight.flipLinear s‖ ≤ (L / 2) * ‖s‖ ^ 2 := by
  rw [← contractLast_def]
  exact hlip.norm_iteratedFDeriv_pred_sub_contractLast_le hf x s

theorem HasLipschitzIteratedFDeriv.abs_iteratedFDeriv_pred_sub_curryRight_apply_le {f : E → ℝ}
    {p : ℕ} {L : ℝ} (hf : ContDiff ℝ (p + 1) f) (hlip : HasLipschitzIteratedFDeriv f (p + 1) L)
    (x s : E) (m : Fin p → E) :
    |(iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x) m -
        (iteratedFDeriv ℝ (p + 1) f x).curryRight m s| ≤
      (L / 2) * ‖s‖ ^ 2 * ∏ i, ‖m i‖ := by
  have h := (ContinuousMultilinearMap.le_opNorm
      (iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x -
        contractLast (iteratedFDeriv ℝ (p + 1) f x) s) m).trans
    (mul_le_mul_of_nonneg_right (hlip.norm_iteratedFDeriv_pred_sub_contractLast_le hf x s)
      (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))
  simpa [contractLast_def] using h
end AveragedTensor

section AveragedTensorInner
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem HasLipschitzIteratedDeriv.norm_iteratedFDeriv_pred_sub_curryLeft_le {f : E → ℝ} {p : ℕ}
    {L : ℝ} (hf : ContDiff ℝ (p + 1) f) (hlip : HasLipschitzIteratedDeriv f (p + 1) L)
    (x s : E) :
    ‖iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x -
        (iteratedFDeriv ℝ (p + 1) f x).curryLeft s‖ ≤ (L / 2) * ‖s‖ ^ 2 :=
  (hlip.hasLipschitzIteratedFDeriv hf).norm_iteratedFDeriv_pred_sub_curryLeft_le hf x s

theorem HasLipschitzIteratedDeriv.norm_iteratedFDeriv_pred_sub_contractLast_le {f : E → ℝ} {p : ℕ}
    {L : ℝ} (hf : ContDiff ℝ (p + 1) f) (hlip : HasLipschitzIteratedDeriv f (p + 1) L)
    (x s : E) :
    ‖iteratedFDeriv ℝ p f (x + s) - iteratedFDeriv ℝ p f x -
        contractLast (iteratedFDeriv ℝ (p + 1) f x) s‖ ≤ (L / 2) * ‖s‖ ^ 2 :=
  (hlip.hasLipschitzIteratedFDeriv hf).norm_iteratedFDeriv_pred_sub_contractLast_le hf x s
end AveragedTensorInner

/-! ### Section 3: Discrete Telescoping Sum and Lambert $W_{-1}$ Root Inequality -/

section DiscreteAndLambert

/-- Logarithmic telescoping bound on positive integer-indexed sequences (`m ≤ n`). -/
theorem sum_Icc_int_sub_div_le_log_of_le {m n : ℤ} (hmn : m ≤ n) (a : ℤ → ℝ)
    (ha_pos : ∀ j ∈ Finset.Icc m n, 0 < a j) :
    ∑ j ∈ Finset.Icc (m + 1) n, (a j - a (j - 1)) / a j ≤ Real.log (a n) - Real.log (a m) := by
  have hterm : ∀ j ∈ Finset.Icc (m + 1) n,
      (a j - a (j - 1)) / a j ≤ Real.log (a j) - Real.log (a (j - 1)) := fun j hj ↦ by
    have h1 := Finset.mem_Icc.mp hj
    have ha0 := ha_pos (j - 1) (Finset.mem_Icc.mpr ⟨by linarith, by linarith⟩)
    have ha1 := ha_pos j (Finset.mem_Icc.mpr ⟨by linarith, h1.2⟩)
    have hlog := Real.log_le_sub_one_of_pos (div_pos ha0 ha1)
    rw [Real.log_div ha0.ne' ha1.ne'] at hlog; rw [sub_div, div_self ha1.ne']; linarith
  refine (Finset.sum_le_sum hterm).trans_eq ?_
  let k : ℕ := (n - m).toNat
  have hk : (k : ℤ) = n - m := Int.toNat_of_nonneg (sub_nonneg.mpr hmn)
  rw [show ∑ j ∈ Finset.Icc (m + 1) n, (Real.log (a j) - Real.log (a (j - 1))) =
      ∑ r ∈ Finset.range k, (Real.log (a (m + (r + 1 : ℕ))) - Real.log (a (m + (r : ℕ)))) from by
    refine Finset.sum_nbij' (fun j ↦ (j - (m + 1)).toNat) (fun r ↦ m + (r + 1 : ℕ))
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun r hr ↦ Finset.mem_Icc.mpr (by have := Finset.mem_range.mp hr; omega))
      (fun j hj ↦ by have := Finset.mem_Icc.mp hj; omega) (fun _ _ ↦ by omega) (fun j hj ↦ by
        have := Finset.mem_Icc.mp hj
        rw [show m + ((j - (m + 1)).toNat + 1 : ℕ) = j by omega,
          show m + ((j - (m + 1)).toNat : ℕ) = j - 1 by omega])]
  rw [Finset.sum_range_sub (fun r : ℕ ↦ Real.log (a (m + (r : ℕ)))) k]; simp [hk]

/-- Logarithmic telescoping bound on positive integer-indexed sequences (`m < n`). -/
theorem sum_Icc_int_sub_div_le_log {m n : ℤ} (hmn : m < n) (a : ℤ → ℝ)
    (ha_pos : ∀ j ∈ Finset.Icc m n, 0 < a j) :
    ∑ j ∈ Finset.Icc (m + 1) n, (a j - a (j - 1)) / a j ≤ Real.log (a n) - Real.log (a m) :=
  sum_Icc_int_sub_div_le_log_of_le hmn.le a ha_pos

private lemma mul_exp_neg_le_exp_neg_one (y : ℝ) : y * Real.exp (-y) ≤ Real.exp (-1) := by
  have hy : y ≤ Real.exp (y - 1) := by linarith [Real.add_one_le_exp (y - 1)]
  calc y * Real.exp (-y) ≤ Real.exp (y - 1) * Real.exp (-y) :=
        mul_le_mul_of_nonneg_right hy (Real.exp_pos _).le
    _ = Real.exp (-1) := by rw [← Real.exp_add]; ring_nf

private lemma mul_exp_neg_ge_of_log_ineq {γ₁ γ₂ γ₃ u : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0)
    (hu : 0 < u) (hineq : 0 ≤ γ₁ * Real.log u + γ₂ * u + γ₃) :
    -(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)) ≤ (-(γ₂ / γ₁) * u) * Real.exp (-(-(γ₂ / γ₁) * u)) := by
  have hneg_pos : 0 < -(γ₂ / γ₁) := neg_pos.mpr (div_neg_of_neg_of_pos hγ₂ hγ₁)
  have hdiv : 0 ≤ Real.log u + (γ₂ / γ₁) * u + γ₃ / γ₁ :=
    (mul_nonneg (inv_pos.mpr hγ₁).le hineq).trans_eq (by field_simp [hγ₁.ne'])
  have hlogc : Real.log (-(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))) ≤
      Real.log (-(γ₂ / γ₁) * u) - (-(γ₂ / γ₁) * u) := by
    rw [Real.log_mul hneg_pos.ne' (Real.exp_pos _).ne',
      Real.log_mul hneg_pos.ne' hu.ne', Real.log_exp]; linarith
  calc -(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))
      = Real.exp (Real.log (-(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)))) :=
        (Real.exp_log (mul_pos hneg_pos (Real.exp_pos _))).symm
    _ ≤ Real.exp (Real.log (-(γ₂ / γ₁) * u) - (-(γ₂ / γ₁) * u)) := Real.exp_le_exp.mpr hlogc
    _ = (-(γ₂ / γ₁) * u) * Real.exp (-(-(γ₂ / γ₁) * u)) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (mul_pos hneg_pos hu)]

/-- Log-linear Lambert $W_{-1}$ inequality: if `0 < γ₁`, `γ₂ < 0`, `0 < u`, and
`0 ≤ γ₁ * log u + γ₂ * u + γ₃`, then `-(γ₂ / γ₁) * exp (-(γ₃ / γ₁)) ≤ exp (-1)` and
`-(γ₂ / γ₁) * u ≤ -W_{-1}((γ₂ / γ₁) * exp (-(γ₃ / γ₁)))`. -/
theorem neg_div_mul_le_neg_lambertWLower_of_log_ineq {γ₁ γ₂ γ₃ u : ℝ} (hγ₁ : 0 < γ₁)
    (hγ₂ : γ₂ < 0) (hu : 0 < u) (hineq : 0 ≤ γ₁ * Real.log u + γ₂ * u + γ₃) :
    -(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)) ≤ Real.exp (-1) ∧
      -(γ₂ / γ₁) * u ≤ -Real.lambertWLower ((γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))) := by
  let t : ℝ := -(γ₂ / γ₁) * u
  let c : ℝ := -(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))
  have hc_pos : 0 < c := mul_pos (neg_pos.mpr (div_neg_of_neg_of_pos hγ₂ hγ₁)) (Real.exp_pos _)
  have hc_le : c ≤ t * Real.exp (-t) := mul_exp_neg_ge_of_log_ineq hγ₁ hγ₂ hu hineq
  have hc_exp : c ≤ Real.exp (-1) := hc_le.trans (mul_exp_neg_le_exp_neg_one t)
  refine ⟨hc_exp, ?_⟩
  rw [show (γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)) = -c by simp [c]]
  rcases le_or_gt t 1 with ht1 | ht1
  · have hmem : -c ∈ Ico (-Real.exp (-1)) 0 := ⟨neg_le_neg hc_exp, neg_lt_zero.mpr hc_pos⟩
    have hW := Real.lambertWLower_le_neg_one hmem
    linarith
  · exact (Real.le_neg_mul_exp_neg_iff ht1.le ⟨hc_pos, hc_exp⟩).mp hc_le

private lemma div_mul_cancel_neg_div {γ₁ γ₂ u : ℝ} (hγ₁ : γ₁ ≠ 0) (hγ₂ : γ₂ ≠ 0) :
    -(γ₁ / γ₂) * (-(γ₂ / γ₁) * u) = u := by
  calc -(γ₁ / γ₂) * (-(γ₂ / γ₁) * u) = ((γ₁ / γ₂) * (γ₂ / γ₁)) * u := by ring
    _ = u := by rw [div_mul_div_comm, mul_comm γ₁ γ₂, div_self (mul_ne_zero hγ₂ hγ₁), one_mul]

/-- Log-linear Lambert $W_{-1}$ upper root bound. -/
theorem le_div_mul_lambertWLower_of_log_ineq {γ₁ γ₂ γ₃ u : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0)
    (hu : 0 < u) (hineq : 0 ≤ γ₁ * Real.log u + γ₂ * u + γ₃) :
    -(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)) ≤ Real.exp (-1) ∧
      u ≤ (γ₁ / γ₂) * Real.lambertWLower ((γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))) := by
  obtain ⟨hc_exp, ht_le⟩ := neg_div_mul_le_neg_lambertWLower_of_log_ineq hγ₁ hγ₂ hu hineq
  refine ⟨hc_exp, ?_⟩
  calc u = -(γ₁ / γ₂) * (-(γ₂ / γ₁) * u) := (div_mul_cancel_neg_div hγ₁.ne' hγ₂.ne).symm
    _ ≤ -(γ₁ / γ₂) * (-Real.lambertWLower ((γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)))) :=
        mul_le_mul_of_nonneg_left ht_le (neg_pos.mpr (div_neg_of_pos_of_neg hγ₁ hγ₂)).le
    _ = (γ₁ / γ₂) * Real.lambertWLower ((γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))) := by ring

/-- Log-linear Lambert $W_0$ lower root bound. -/
theorem div_mul_lambertW_le_of_log_ineq {γ₁ γ₂ γ₃ u : ℝ} (hγ₁ : 0 < γ₁) (hγ₂ : γ₂ < 0)
    (hu : 0 < u) (hineq : 0 ≤ γ₁ * Real.log u + γ₂ * u + γ₃) :
    (γ₁ / γ₂) * Real.lambertW ((γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))) ≤ u := by
  obtain ⟨hc_exp, _⟩ := neg_div_mul_le_neg_lambertWLower_of_log_ineq hγ₁ hγ₂ hu hineq
  let t : ℝ := -(γ₂ / γ₁) * u
  let c : ℝ := -(γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))
  have hW_ge : -Real.lambertW (-c) ≤ t := by
    rcases le_or_gt t 1 with ht1 | ht1
    · have h1 : -Real.exp (-1) ≤ (-t) * Real.exp (-t) := by linarith [mul_exp_neg_le_exp_neg_one t]
      have hle_W : -t ≤ Real.lambertW (-c) := by
        have hc_le : c ≤ t * Real.exp (-t) := mul_exp_neg_ge_of_log_ineq hγ₁ hγ₂ hu hineq
        rw [← Real.lambertW_mul_exp_self (by linarith : -1 ≤ -t)]
        exact Real.lambertW_monoOn h1 (h1.trans (by linarith)) (by linarith)
      linarith
    · linarith [Real.lambertW_ge_neg_one (neg_le_neg hc_exp)]
  rw [show (γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁)) = -c by simp [c]]
  calc (γ₁ / γ₂) * Real.lambertW (-c) = -(γ₁ / γ₂) * (-Real.lambertW (-c)) := by ring
    _ ≤ -(γ₁ / γ₂) * t := mul_le_mul_of_nonneg_left hW_ge
        (neg_pos.mpr (div_neg_of_pos_of_neg hγ₁ hγ₂)).le
    _ = u := div_mul_cancel_neg_div hγ₁.ne' hγ₂.ne
end DiscreteAndLambert

/-! ### Section 4: Nontrivial Positive and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial sharpness witness for `averagedIteratedFDeriv`, secant Taylor remainder, and
second-derivative Taylor remainder on `EuclideanSpace ℝ (Fin 2)` for `p = 3` using
`g(x) = (1 / 24) * x₀ ^ 4`. -/
theorem exists_averagedIteratedFDeriv_secant_witness :
    let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 24 : ℝ) * (x.ofLp 0) ^ 4
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ContDiff ℝ 3 g ∧ HasLipschitzIteratedFDeriv g 3 1 ∧
      (averagedIteratedFDeriv g 3 0 e0).curryLeft e0 =
        iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0 ∧
      (iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0) (fun _ ↦ e0) = 1 / 2 ∧
      ‖iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0 -
          (iteratedFDeriv ℝ 3 g 0).curryLeft e0‖ = 1 / 2 ∧
      ‖fderiv ℝ (fderiv ℝ g) e0 -
          fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g 3 0 w)) e0‖ = 1 / 2 := by
  let g : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (1 / 24 : ℝ) * (x.ofLp 0) ^ 4
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let coord0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := innerSL ℝ e0
  have hcoord0_apply : ∀ y : EuclideanSpace ℝ (Fin 2), coord0 y = y.ofLp 0 := fun y ↦ by
    simp [coord0, e0, EuclideanSpace.inner_single_left]
  have he0_norm : ‖e0‖ = 1 := by simp [e0]
  have hg_eq : g = fun x ↦ (1 / 24 : ℝ) * (coord0 x) ^ 4 := funext fun x ↦ by
    simp [g, hcoord0_apply]
  have hcd3 : ContDiff ℝ 3 g := by
    rw [hg_eq]; exact contDiff_const.mul ((coord0.contDiff (n := 3)).pow 4)
  have hf1 : fderiv ℝ g = fun x ↦ ((1 / 6 : ℝ) * (coord0 x) ^ 3) • coord0 := by
    ext x v
    have hd := ((coord0.hasFDerivAt (x := x)).pow 4).const_mul (1 / 24 : ℝ)
    rw [show (1 / 24 : ℝ) • ((4 : ℕ) • coord0 x ^ (4 - 1)) • coord0 =
        ((1 / 6 : ℝ) * coord0 x ^ 3) • coord0 from by ext u; simp [nsmul_eq_mul]; ring] at hd
    rw [hg_eq]; change fderiv ℝ (fun x ↦ (1 / 24 : ℝ) * coord0 x ^ 4) x v = _; rw [hd.fderiv]
  have hf2 : ∀ x u v : EuclideanSpace ℝ (Fin 2),
      fderiv ℝ (fderiv ℝ g) x u v = ((1 / 2 : ℝ) * (coord0 x) ^ 2) * coord0 u * coord0 v := by
    intro x u v
    have hsc := ((coord0.hasFDerivAt (x := x)).pow 3).const_mul (1 / 6 : ℝ)
    rw [show (1 / 6 : ℝ) • ((3 : ℕ) • coord0 x ^ (3 - 1)) • coord0 =
        ((1 / 2 : ℝ) * coord0 x ^ 2) • coord0 from by ext w; simp [nsmul_eq_mul]; ring] at hsc
    have hd := hsc.smul_const coord0
    rw [show ((1 / 2 * coord0 x ^ 2) • coord0).smulRight coord0 =
        ((1 / 2 : ℝ) * coord0 x ^ 2) • ContinuousLinearMap.smulRight coord0 coord0 from by
      ext a b; simp; ring] at hd
    rw [hf1, hd.fderiv]; simp; ring
  have h3_eval : ∀ x : EuclideanSpace ℝ (Fin 2), ∀ m : Fin 3 → EuclideanSpace ℝ (Fin 2),
      iteratedFDeriv ℝ 3 g x m = coord0 x * (coord0 (m 0) * coord0 (m 1) * coord0 (m 2)) := by
    intro x m
    have hD2 : iteratedFDeriv ℝ 2 g = fun y ↦ ((1 / 2 : ℝ) * (coord0 y) ^ 2) •
        (ContinuousMultilinearMap.mkPiRing ℝ (Fin 2) (1 : ℝ)).compContinuousLinearMap
          (fun _ ↦ coord0) := by
      ext y w; rw [iteratedFDeriv_two_apply, hf2 y (w 0) (w 1)]; simp [Fin.prod_univ_two]; ring
    rw [iteratedFDeriv_succ_apply_left, hD2]
    have hsc := ((coord0.hasFDerivAt (x := x)).pow 2).const_mul (1 / 2 : ℝ)
    rw [show (1 / 2 : ℝ) • ((2 : ℕ) • coord0 x ^ (2 - 1)) • coord0 = (coord0 x) • coord0 from by
      ext w; simp [nsmul_eq_mul]; ring] at hsc
    rw [(hsc.smul_const ((ContinuousMultilinearMap.mkPiRing ℝ (Fin 2)
      (1 : ℝ)).compContinuousLinearMap (fun _ ↦ coord0))).fderiv]
    simp [Fin.tail, Fin.prod_univ_two]; ring
  have hlip : HasLipschitzIteratedFDeriv g 3 1 := by
    refine ⟨zero_le_one, fun x y ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) ?_⟩
    intro m
    rw [sub_apply, h3_eval x m, h3_eval y m, ← sub_mul, Real.norm_eq_abs, abs_mul, one_mul,
      show |coord0 x - coord0 y| = |coord0 (x - y)| from by rw [map_sub], Fin.prod_univ_three]
    have hle0 : |coord0 (x - y)| ≤ ‖x - y‖ := by
      simpa [coord0, he0_norm] using abs_real_inner_le_norm e0 (x - y)
    have hlem : ∀ i : Fin 3, |coord0 (m i)| ≤ ‖m i‖ := fun i ↦ by
      simpa [coord0, he0_norm] using abs_real_inner_le_norm e0 (m i)
    rw [abs_mul, abs_mul]
    exact (mul_le_mul hle0 (mul_le_mul (mul_le_mul (hlem 0) (hlem 1) (abs_nonneg _)
      (norm_nonneg _)) (hlem 2) (abs_nonneg _) (by positivity)) (by positivity)
      (norm_nonneg _)).trans_eq (by ring)
  have hsecant : (averagedIteratedFDeriv g 3 0 e0).curryLeft e0 =
      iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0 := by
    simpa using averagedIteratedFDeriv_curryLeft hcd3 0 e0
  have heval_diff : (iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0) (fun _ ↦ e0) = 1 / 2 := by
    rw [sub_apply, iteratedFDeriv_two_apply, iteratedFDeriv_two_apply, hf2, hf2]
    simp [hcoord0_apply, e0]
  have hD3_0 : iteratedFDeriv ℝ 3 g 0 = 0 := by ext m; rw [h3_eval 0 m]; simp [hcoord0_apply]
  have hc0 : (0 : ContinuousMultilinearMap ℝ
      (fun _ : Fin 3 ↦ EuclideanSpace ℝ (Fin 2)) ℝ).curryLeft e0 = 0 := by ext; simp
  have hsec_norm : ‖iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0 -
      (iteratedFDeriv ℝ 3 g 0).curryLeft e0‖ = 1 / 2 := by
    rw [hD3_0, hc0, sub_zero]
    refine le_antisymm (by simpa [hD3_0, hc0, he0_norm] using
      hlip.norm_iteratedFDeriv_pred_sub_curryLeft_le hcd3 0 e0) ?_
    have h1 := (iteratedFDeriv ℝ 2 g e0 - iteratedFDeriv ℝ 2 g 0).le_opNorm (fun _ : Fin 2 ↦ e0)
    rw [heval_diff, Finset.prod_const, Finset.card_univ, Fintype.card_fin, he0_norm, one_pow,
      mul_one, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h1; exact h1
  have hhess_norm : ‖fderiv ℝ (fderiv ℝ g) e0 -
      fderiv ℝ (fderiv ℝ (fun w ↦ highOrderTaylorPoly g 3 0 w)) e0‖ = 1 / 2 := by
    have hpoly0 : highOrderTaylorPoly g 3 0 = fun _ ↦ 0 := by
      ext w
      rw [highOrderTaylorPoly_succ, highOrderTaylorPoly_succ, highOrderTaylorPoly_succ,
        highOrderTaylorPoly_zero, iteratedDirectionalDeriv_one, iteratedDirectionalDeriv_two,
        iteratedDirectionalDeriv_def, hf2, hf1, hD3_0]
      simp [g, hcoord0_apply]
    have hf0 : fderiv ℝ (0 : EuclideanSpace ℝ (Fin 2) → (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) e0 =
        0 := by ext; simp
    rw [hpoly0, show fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) = 0 from by ext; simp,
      hf0, sub_zero]
    refine le_antisymm (by simpa [hpoly0, he0_norm] using
      hlip.norm_fderiv_fderiv_sub_highOrderTaylorPoly_le (by norm_num) hcd3 0 e0) ?_
    have h1 := (fderiv ℝ (fderiv ℝ g) e0).le_opNorm e0
    have h2 := ((fderiv ℝ (fderiv ℝ g) e0) e0).le_opNorm e0
    rw [hf2 e0 e0 e0, hcoord0_apply, show e0.ofLp 0 = 1 from by simp [e0], Real.norm_eq_abs,
      he0_norm, mul_one] at h2
    norm_num at h2; exact h2.trans (h1.trans_eq (by rw [he0_norm, mul_one]))
  exact ⟨hcd3, hlip, hsecant, heval_diff, hsec_norm, hhess_norm⟩

/-- Sharpness witness for `le_div_mul_lambertWLower_of_log_ineq`. -/
theorem exists_lambertWLower_root_sharpness_witness :
    let γ₁ : ℝ := 1; let γ₂ : ℝ := -1; let γ₃ : ℝ := 2 - Real.log 2
    0 ≤ γ₁ * Real.log 2 + γ₂ * 2 + γ₃ ∧
      (γ₁ / γ₂) * Real.lambertWLower ((γ₂ / γ₁) * Real.exp (-(γ₃ / γ₁))) = 2 ∧
      ¬ (0 ≤ γ₁ * Real.log 3 + γ₂ * 3 + γ₃) := by
  intro γ₁ γ₂ γ₃
  have hexp : Real.exp (-γ₃) = 2 * Real.exp (-2) := by
    simp only [γ₃, neg_sub]
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (by norm_num), mul_comm]
  refine ⟨by simp [γ₁, γ₂, γ₃]; linarith, ?_, fun h ↦ ?_⟩
  · simp only [γ₁, γ₂, div_one, neg_one_mul]
    rw [show (1 : ℝ) / (-1 : ℝ) = -1 by norm_num, neg_one_mul, hexp, ← neg_mul,
      Real.lambertWLower_neg_two_mul_exp_neg_two.1]; norm_num
  · have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 2)
    rw [Real.log_div (by norm_num) (by norm_num)] at h1; dsimp [γ₁, γ₂, γ₃] at h; linarith

/-- Sharpness witness for `sum_Icc_int_sub_div_le_log`. -/
theorem exists_sum_Icc_int_sub_div_le_log_witness :
    (∑ _j ∈ Finset.Icc (1 : ℤ) 1, ((1 : ℝ) - 1) / 1 = Real.log 1 - Real.log 1) ∧
      (∑ j ∈ Finset.Icc (1 : ℤ) 2, ((2 : ℝ) ^ j - (2 : ℝ) ^ (j - 1)) / (2 : ℝ) ^ j <
        Real.log ((2 : ℝ) ^ (2 : ℤ)) - Real.log ((2 : ℝ) ^ (0 : ℤ))) := by
  refine ⟨by simp, ?_⟩
  rw [show Finset.Icc (1 : ℤ) 2 = {1, 2} from by decide, Finset.sum_pair (by norm_num)]
  norm_num
  have hexp_half : Real.exp (1 / 2 : ℝ) < 2 := by
    have h1 : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_lt_exp (show -(1 / 2 : ℝ) ≠ 0 by norm_num)]
    rw [Real.exp_neg, inv_eq_one_div, lt_div_iff₀ (Real.exp_pos _)] at h1; linarith
  have hexp_one : Real.exp 1 < 4 := by
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) hexp_one
end Witnesses

end Optimization
