module

public import PaperLib.Dynamics.NonautonomousDichotomy.HomologicalEquation

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Topology.Algebra.Monoid
import TauCeti.Analysis.Calculus.ContDiff.Bounds
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Basic
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Auxiliary Multilinear Calculus and AC Helpers for Normal Forms

This module provides diagonal multilinear calculus lemmas, joint continuity of Fréchet
derivatives along continuous curves, and a local `δ`-controlled absolute continuity criterion
for Step 2 of the nonautonomous Sternberg smooth linearization theorem (`NormalFormStep`).

## Main declarations

- `Dynamics.iteratedFDeriv_const_multilinear_diag_self`,
  `Dynamics.iteratedFDeriv_const_multilinear_diag_of_ne`: Taylor jets of constant diagonal
  multilinear polynomials at `0`.
- `Dynamics.hasDerivAt_multilinear_diag_comp`: product-rule differentiation of
  `s ↦ P s (w s, ..., w s)`.
- `Dynamics.continuous_multilinear_diag_uncurry`,
  `Dynamics.continuous_fderiv_multilinear_diag_comp`: joint continuity helpers for Carathéodory
  measurability.
- `Dynamics.absolutelyContinuousOnInterval_of_dist_le_add`,
  `Dynamics.absolutelyContinuousOnInterval_finset_sum`: local `δ`-controlled AC comparison
  criterion and finite-sum AC preservation.
- `Dynamics.normalForm_step_gnew_mem`: regularity, Taylor jet vanishing, and global Lipschitz
  preservation for the single-step conjugated perturbation `g_new`.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped ContDiff NNReal Pointwise Topology

namespace Dynamics

section NormalFormHelpers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma iteratedFDeriv_const_multilinear_diag_eval {m n : ℕ} (M : E [×m]→L[ℝ] E)
    (y : E) (t : ℝ) :
    iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x)) (t • y) (fun _ ↦ y) =
      ((m.descFactorial n : ℝ) * t ^ (m - n)) • M (fun _ ↦ y) := by
  induction n generalizing t with
  | zero =>
      rw [iteratedFDeriv_zero_apply, Nat.descFactorial_zero, Nat.sub_zero,
        Nat.cast_one, one_mul, ContinuousMultilinearMap.map_smul_univ,
        Finset.prod_const, Finset.card_fin]
  | succ n ihn =>
      have hcd : DifferentiableAt ℝ
          (iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x))) (t • y) :=
        ((contDiff_multilinear_diag M).differentiable_iteratedFDeriv
          (by exact_mod_cast WithTop.coe_lt_top n)) (t • y)
      have hcomp : HasDerivAt (fun s : ℝ ↦
          iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x)) (s • y))
          (fderiv ℝ (iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x))) (t • y) y) t := by
        have h1 := hcd.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id t).smul_const y)
        simpa only [Function.comp_def, id_eq, one_smul] using h1
      have hg_deriv : HasDerivAt (fun s : ℝ ↦
          iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x)) (s • y) (fun _ ↦ y))
          (iteratedFDeriv ℝ (n + 1) (fun x : E ↦ M (fun _ : Fin m ↦ x)) (t • y)
            (fun _ ↦ y)) t := by
        have heval := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) E
          (fun _ ↦ y)).hasFDerivAt.comp_hasDerivAt t hcomp
        refine heval.congr_deriv ?_
        change (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n ↦ E) E (fun _ ↦ y))
          (fderiv ℝ (iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x))) (t • y) y) = _
        rw [ContinuousMultilinearMap.apply_apply, iteratedFDeriv_succ_apply_left]
        rfl
      have hrhs_deriv : HasDerivAt (fun s : ℝ ↦
          ((m.descFactorial n : ℝ) * s ^ (m - n)) • M (fun _ ↦ y))
          (((m.descFactorial n : ℝ) * ((m - n : ℕ) : ℝ) * t ^ (m - n - 1)) •
            M (fun _ ↦ y)) t := by
        rcases eq_or_ne (m - n) 0 with hmn | hmn
        · have h1 := (hasDerivAt_const t ((m.descFactorial n : ℝ) * 1)).smul_const
            (M (fun _ ↦ y))
          simpa [hmn, pow_zero] using h1
        · have hmul := ((hasDerivAt_pow (m - n) t).const_mul
            (m.descFactorial n : ℝ)).smul_const (M (fun _ ↦ y))
          refine hmul.congr_deriv ?_; rw [mul_assoc]
      have heq_funs : (fun s : ℝ ↦
          iteratedFDeriv ℝ n (fun x : E ↦ M (fun _ : Fin m ↦ x)) (s • y) (fun _ ↦ y)) =
          fun s : ℝ ↦ ((m.descFactorial n : ℝ) * s ^ (m - n)) • M (fun _ ↦ y) :=
        funext ihn
      rw [heq_funs] at hg_deriv
      have hd_eq := hg_deriv.unique hrhs_deriv
      rw [hd_eq, Nat.descFactorial_succ, Nat.cast_mul, show m - (n + 1) = m - n - 1 by omega]
      congr 1; ring

lemma iteratedFDeriv_const_multilinear_diag_self {m : ℕ}
    (M : E [×m]→L[ℝ] E)
    (hMsymm : ∀ (v : Fin m → E) (σ : Equiv.Perm (Fin m)), M (v ∘ σ) = M v) :
    iteratedFDeriv ℝ m (fun x : E ↦ M (fun _ : Fin m ↦ x)) 0 = (m.factorial : ℝ) • M := by
  refine sub_eq_zero.mp ?_
  refine normFormEqZeroOfSymmDiagEqZero (fun v σ ↦ ?_) fun y ↦ ?_
  · simp only [sub_apply, smul_apply]
    rw [normFormIteratedFDeriv_comp_perm
      ((contDiff_multilinear_diag M).of_le (by norm_cast; exact le_top)).contDiffAt v σ, hMsymm v σ]
  · simp only [sub_apply, smul_apply]
    have h0 := iteratedFDeriv_const_multilinear_diag_eval (n := m) M y 0
    simp only [zero_smul, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one] at h0
    rw [h0, sub_self]

lemma iteratedFDeriv_const_multilinear_diag_of_ne {m j : ℕ}
    (M : E [×m]→L[ℝ] E) (hjm : j ≠ m) :
    iteratedFDeriv ℝ j (fun x : E ↦ M (fun _ : Fin m ↦ x)) 0 = 0 := by
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · refine normFormEqZeroOfSymmDiagEqZero
      (fun v σ ↦ normFormIteratedFDeriv_comp_perm
        ((contDiff_multilinear_diag M).of_le (by norm_cast; exact le_top)).contDiffAt v σ)
      fun y ↦ ?_
    have h0 := iteratedFDeriv_const_multilinear_diag_eval (n := j) M y 0
    have hsub_ne : m - j ≠ 0 := Nat.sub_ne_zero_of_lt hlt
    simpa only [zero_smul, zero_pow hsub_ne, mul_zero] using h0
  · ext w
    rw [zero_apply, ← norm_eq_zero]
    have hle := norm_iteratedFDeriv_multilinear_diag_le M j 0
    rw [Nat.descFactorial_of_lt hgt, Nat.cast_zero, zero_mul, zero_mul] at hle
    exact le_antisymm ((ContinuousMultilinearMap.le_opNorm _ _).trans
      (mul_nonpos_of_nonpos_of_nonneg hle (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
      (norm_nonneg _)

lemma hasDerivAt_multilinear_diag_comp {m : ℕ} {P : ℝ → E [×m]→L[ℝ] E}
    {P' : E [×m]→L[ℝ] E} {w : ℝ → E} {w' : E} {t : ℝ}
    (hP : HasDerivAt P P' t) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s : ℝ ↦ P s (fun _ : Fin m ↦ w s))
      (P' (fun _ : Fin m ↦ w t) +
        ∑ p : Fin m, (P t).toContinuousLinearMap (fun _ ↦ w t) p w') t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ P s (fun _ : Fin m ↦ w t)) (P' (fun _ : Fin m ↦ w t)) t :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m ↦ E) E (fun _ ↦ w t)).hasFDerivAt
      |>.comp_hasDerivAt t hP
  have h2 : HasDerivAt (fun s : ℝ ↦ P t (fun _ : Fin m ↦ w s))
      (∑ p : Fin m, (P t).toContinuousLinearMap (fun _ ↦ w t) p w') t := by
    have hfd := ((contDiff_multilinear_diag (P t)).differentiable (by simp) (w t)).hasFDerivAt
    rw [fderiv_multilinear_diag] at hfd
    simpa only [Function.comp_def, sum_apply] using hfd.comp_hasDerivAt t hw
  have hrem : HasDerivAt (fun s : ℝ ↦ (P s - P t) (fun _ : Fin m ↦ w s) -
      (P s - P t) (fun _ : Fin m ↦ w t)) 0 t := by
    rw [hasDerivAt_iff_isLittleO]
    have hP0 : (fun s : ℝ ↦ P s - P t) =O[𝓝 t] fun s : ℝ ↦ s - t :=
      hP.differentiableAt.isBigO_sub
    have hw_sub0 : Tendsto (fun s : ℝ ↦ ‖w s - w t‖) (𝓝 t) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ ‖w s - w t‖) t :=
        (hw.continuousAt.sub continuousAt_const).norm
      simpa [sub_self] using hc.tendsto
    have hlip_ball : ∀ᶠ s in 𝓝 t, ‖w s - w t‖ ≤ 1 :=
      hw_sub0.eventually (Iic_mem_nhds zero_lt_one)
    set R := ‖w t‖ + 1
    have hR_nn : 0 ≤ R := by positivity
    have hterm_le : ∀ᶠ s in 𝓝 t,
        ‖(P s - P t) (fun _ : Fin m ↦ w s) - (P s - P t) (fun _ : Fin m ↦ w t)‖ ≤
          ((m : ℝ) * R ^ (m - 1)) * ‖P s - P t‖ * ‖w s - w t‖ := by
      filter_upwards [hlip_ball] with s hs
      have hws : ‖w s‖ ≤ R := by
        have := norm_sub_norm_le (w s) (w t); dsimp only [R]; linarith
      have hwt : ‖w t‖ ≤ R := by dsimp only [R]; linarith
      have hconv : Convex ℝ (Metric.closedBall (0 : E) R) := convex_closedBall 0 R
      have hfd_le : ∀ z ∈ Metric.closedBall (0 : E) R,
          ‖∑ p : Fin m, (P s - P t).toContinuousLinearMap (fun _ ↦ z) p‖ ≤
            (m : ℝ) * ‖P s - P t‖ * R ^ (m - 1) := fun z hz ↦ by
        have hz_le : ‖z‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hz
        have h := norm_iteratedFDeriv_multilinear_diag_le (P s - P t) 1 z
        rw [norm_iteratedFDeriv_one, fderiv_multilinear_diag, Nat.descFactorial_one] at h
        exact h.trans (by gcongr)
      have hmv := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (fun z _ ↦ (fderiv_multilinear_diag (P s - P t) z ▸
          ((contDiff_multilinear_diag (P s - P t)).differentiable
            (by simp) z).hasFDerivAt).hasFDerivWithinAt)
        hfd_le (mem_closedBall_zero_iff.mpr hwt) (mem_closedBall_zero_iff.mpr hws)
      calc ‖(P s - P t) (fun _ : Fin m ↦ w s) - (P s - P t) (fun _ : Fin m ↦ w t)‖
        _ ≤ ((m : ℝ) * ‖P s - P t‖ * R ^ (m - 1)) * ‖w s - w t‖ := hmv
        _ = ((m : ℝ) * R ^ (m - 1)) * ‖P s - P t‖ * ‖w s - w t‖ := by ring
    have hw_o : (fun s : ℝ ↦ ‖w s - w t‖) =o[𝓝 t] fun _ : ℝ ↦ (1 : ℝ) := by
      rw [Asymptotics.isLittleO_one_iff]; exact hw_sub0
    have hprod_o : (fun s : ℝ ↦ ((m : ℝ) * R ^ (m - 1)) * ‖P s - P t‖ * ‖w s - w t‖) =o[𝓝 t]
        fun s : ℝ ↦ s - t := by
      have h1' : (fun s : ℝ ↦ ((m : ℝ) * R ^ (m - 1)) * ‖P s - P t‖) =O[𝓝 t]
          fun s : ℝ ↦ s - t := (hP0.norm_left).const_mul_left _
      simpa [mul_one] using h1'.mul_isLittleO hw_o
    have hdiff_o : (fun s : ℝ ↦
        (P s - P t) (fun _ : Fin m ↦ w s) - (P s - P t) (fun _ : Fin m ↦ w t)) =o[𝓝 t]
        fun s : ℝ ↦ s - t := by
      refine Asymptotics.IsBigO.trans_isLittleO ?_ hprod_o
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [hterm_le] with s hs
      rw [one_mul, Real.norm_of_nonneg (by positivity)]
      exact hs
    simpa [sub_self] using hdiff_o
  have hsum := ((h1.add h2).sub_const (P t (fun _ : Fin m ↦ w t))).add hrem
  refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv (by abel)
  change P s (fun _ ↦ w s) =
    (P s (fun _ ↦ w t) + P t (fun _ ↦ w s) - P t (fun _ ↦ w t)) +
      ((P s - P t) (fun _ ↦ w s) - (P s - P t) (fun _ ↦ w t))
  simp only [sub_apply]
  abel

lemma continuous_multilinear_diag_uncurry {m : ℕ} {H : ℝ → E [×m]→L[ℝ] E}
    (hH : Continuous H) :
    Continuous (Function.uncurry fun t (y : E) ↦ H t (fun _ : Fin m ↦ y)) :=
  continuous_eval.comp (hH.prodMap (continuous_pi fun _ ↦ continuous_id))

lemma continuous_fderiv_multilinear_diag_comp {m : ℕ} {H : ℝ → E [×m]→L[ℝ] E}
    (hH : Continuous H) {γ : ℝ → E} (hγ : Continuous γ) :
    Continuous (fun t ↦ fderiv ℝ (fun y : E ↦ H t (fun _ : Fin m ↦ y)) (γ t)) := by
  have hrew : (fun t ↦ fderiv ℝ (fun y : E ↦ H t (fun _ : Fin m ↦ y)) (γ t)) =
      fun t ↦ ∑ p : Fin m, (H t).toContinuousLinearMap (fun _ ↦ γ t) p := by
    ext t v; simp [fderiv_multilinear_diag]
  rw [hrew]
  have hcont_p : ∀ p : Fin m, Continuous (fun t ↦ (H t).toContinuousLinearMap (fun _ ↦ γ t) p) := by
    intro p
    have hmap_cont : ∀ M₀ : E [×m]→L[ℝ] E,
        Continuous (fun y : E ↦ M₀.toContinuousLinearMap (fun _ ↦ y) p) := fun M₀ ↦ by
      rw [Metric.continuous_iff]
      intro y₀ η hη
      set Ry := ‖y₀‖ + 1
      set Cy := (m : ℝ) * (‖M₀‖ + 1) * Ry ^ (m - 2) + 1
      have hCy_pos : 0 < Cy := by positivity
      set δy := min 1 (η / Cy)
      refine ⟨δy, lt_min one_pos (by positivity), fun y hy ↦ ?_⟩
      rw [dist_eq_norm] at hy ⊢
      have hyR : ‖y‖ ≤ Ry := by
        have h1 : ‖y - y₀‖ < 1 := hy.trans_le (min_le_left _ _)
        have := norm_sub_norm_le y y₀; dsimp only [Ry]; linarith
      have hy0R : ‖y₀‖ ≤ Ry := by dsimp only [Ry]; linarith
      have h_op : ‖M₀.toContinuousLinearMap (fun _ ↦ y) p -
          M₀.toContinuousLinearMap (fun _ ↦ y₀) p‖ ≤ Cy * ‖y - y₀‖ := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        let φu : E → E := fun w ↦ M₀ (Function.update (fun _ ↦ w) p u)
        have hφu_fd : ∀ w : E, HasFDerivAt φu
            (∑ q : Fin m, (M₀.toContinuousLinearMap (Function.update (fun _ ↦ w) p u) q).comp
              (if q = p then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E)) w := fun w ↦ by
          refine HasFDerivAt.multilinear_comp M₀ fun q ↦ ?_
          by_cases hqp : q = p
          · subst hqp; simpa [Function.update_self] using hasFDerivAt_const (𝕜 := ℝ) u w
          · have hid : HasFDerivAt (fun w : E ↦ w) (ContinuousLinearMap.id ℝ E) w :=
              hasFDerivAt_id (𝕜 := ℝ) w
            simpa [Function.update_of_ne hqp, hqp] using hid
        have hφu_bound : ∀ w ∈ Metric.closedBall (0 : E) Ry,
            ‖∑ q : Fin m, (M₀.toContinuousLinearMap (Function.update (fun _ ↦ w) p u) q).comp
              (if q = p then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E)‖ ≤
              Cy * ‖u‖ := fun w hw ↦ by
          have hw_le : ‖w‖ ≤ Ry := by simpa [mem_closedBall_zero_iff] using hw
          refine (norm_sum_le _ _).trans ?_
          have hterm : ∀ q : Fin m,
              ‖(M₀.toContinuousLinearMap (Function.update (fun _ ↦ w) p u) q).comp
                (if q = p then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E)‖ ≤
                ‖M₀‖ * Ry ^ (m - 2) * ‖u‖ := fun q ↦ by
            by_cases hqp : q = p
            · subst hqp; simp only [↓reduceIte, ContinuousLinearMap.comp_zero, norm_zero]
              positivity
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqp), ContinuousLinearMap.comp_id]
              refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
              have hle := ContinuousMultilinearMap.le_opNorm M₀
                (Function.update (Function.update (fun _ ↦ w) p u) q v)
              refine hle.trans ?_
              have hsplit1 : Finset.univ = insert q (Finset.univ.erase q) :=
                (Finset.insert_erase (Finset.mem_univ q)).symm
              have hp_mem : p ∈ Finset.univ.erase q :=
                Finset.mem_erase.mpr ⟨Ne.symm hqp, Finset.mem_univ p⟩
              have hsplit2 : Finset.univ.erase q = insert p ((Finset.univ.erase q).erase p) :=
                (Finset.insert_erase hp_mem).symm
              have hcard : ((Finset.univ.erase q).erase p).card = m - 2 := by
                rw [Finset.card_erase_of_mem hp_mem, Finset.card_erase_of_mem (Finset.mem_univ q),
                  Finset.card_fin]; omega
              have hprod : (∏ r : Fin m,
                  ‖Function.update (Function.update (fun _ ↦ w) p u) q v r‖) ≤
                  Ry ^ (m - 2) * ‖u‖ * ‖v‖ := by
                rw [hsplit1, Finset.prod_insert (Finset.notMem_erase q _), Function.update_self,
                  hsplit2, Finset.prod_insert (Finset.notMem_erase p _),
                  Function.update_of_ne (Ne.symm hqp), Function.update_self]
                have hrest : (∏ r ∈ (Finset.univ.erase q).erase p,
                    ‖Function.update (Function.update (fun _ ↦ w) p u) q v r‖) ≤
                    Ry ^ (m - 2) := by
                  calc ∏ r ∈ (Finset.univ.erase q).erase p,
                        ‖Function.update (Function.update (fun _ ↦ w) p u) q v r‖
                    _ ≤ ∏ _ ∈ (Finset.univ.erase q).erase p, Ry := by
                        gcongr with r hr
                        have hrp : r ≠ p := (Finset.mem_erase.mp hr).1
                        have hrq : r ≠ q := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
                        rw [Function.update_of_ne hrq, Function.update_of_ne hrp]; exact hw_le
                    _ = Ry ^ (m - 2) := by rw [Finset.prod_const, hcard]
                calc ‖v‖ * (‖u‖ * ∏ r ∈ (Finset.univ.erase q).erase p,
                      ‖Function.update (Function.update (fun _ ↦ w) p u) q v r‖)
                  _ ≤ ‖v‖ * (‖u‖ * Ry ^ (m - 2)) := by gcongr
                  _ = Ry ^ (m - 2) * ‖u‖ * ‖v‖ := by ring
              calc ‖M₀‖ * ∏ r : Fin m, ‖Function.update (Function.update (fun _ ↦ w) p u) q v r‖
                _ ≤ ‖M₀‖ * (Ry ^ (m - 2) * ‖u‖ * ‖v‖) := by gcongr
                _ = ‖M₀‖ * Ry ^ (m - 2) * ‖u‖ * ‖v‖ := by ring
          calc ∑ q : Fin m,
                ‖(M₀.toContinuousLinearMap (Function.update (fun _ ↦ w) p u) q).comp
                  (if q = p then (0 : E →L[ℝ] E) else ContinuousLinearMap.id ℝ E)‖
            _ ≤ ∑ _ : Fin m, (‖M₀‖ * Ry ^ (m - 2) * ‖u‖) := Finset.sum_le_sum fun q _ ↦ hterm q
            _ = (m : ℝ) * ‖M₀‖ * Ry ^ (m - 2) * ‖u‖ := by
                rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring
            _ ≤ Cy * ‖u‖ := by
                gcongr; dsimp only [Cy]
                have : (0 : ℝ) ≤ (m : ℝ) * Ry ^ (m - 2) := by positivity
                nlinarith
        have hmv := (convex_closedBall (0 : E) Ry).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun w _ ↦ (hφu_fd w).hasFDerivWithinAt) hφu_bound
          (mem_closedBall_zero_iff.mpr hy0R) (mem_closedBall_zero_iff.mpr hyR)
        calc ‖(M₀.toContinuousLinearMap (fun _ ↦ y) p -
                M₀.toContinuousLinearMap (fun _ ↦ y₀) p) u‖
          _ = ‖φu y - φu y₀‖ := rfl
          _ ≤ (Cy * ‖u‖) * ‖y - y₀‖ := hmv
          _ = (Cy * ‖y - y₀‖) * ‖u‖ := by ring
      exact h_op.trans_lt (by
        calc Cy * ‖y - y₀‖ < Cy * (η / Cy) := mul_lt_mul_of_pos_left
              (hy.trans_le (min_le_right _ _)) hCy_pos
          _ = η := mul_div_cancel₀ η hCy_pos.ne')
    rw [Metric.continuous_iff]
    rintro t₀ ε hε
    set v₀ := γ t₀
    set R := ‖v₀‖ + 1
    obtain ⟨δ₁, hδ₁, hH0⟩ := Metric.continuous_iff.mp hH t₀
      (ε / (2 * (R ^ (m - 1) + 1))) (by positivity)
    obtain ⟨δ₂, hδ₂, hγ0⟩ := Metric.continuous_iff.mp ((hmap_cont (H t₀)).comp hγ) t₀ (ε / 2)
      (half_pos hε)
    obtain ⟨δ₃, hδ₃, hγ1⟩ := Metric.continuous_iff.mp hγ t₀ 1 one_pos
    refine ⟨min δ₁ (min δ₂ δ₃), lt_min hδ₁ (lt_min hδ₂ hδ₃), fun t ht ↦ ?_⟩
    have ht1 : dist t t₀ < δ₁ := ht.trans_le (min_le_left _ _)
    have ht2 : dist t t₀ < δ₂ := ht.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have ht3 : dist t t₀ < δ₃ := ht.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hv_leR : ‖γ t‖ ≤ R := by
      have h1 : ‖γ t - v₀‖ < 1 := by simpa [dist_eq_norm, v₀] using hγ1 t ht3
      have := norm_sub_norm_le (γ t) v₀; dsimp only [R]; linarith
    have hterm1 : ‖(H t - H t₀).toContinuousLinearMap (fun _ ↦ γ t) p‖ < ε / 2 := by
      have hle : ‖(H t - H t₀).toContinuousLinearMap (fun _ ↦ γ t) p‖ ≤
          ‖H t - H t₀‖ * R ^ (m - 1) := by
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
        have h1 := ContinuousMultilinearMap.le_opNorm (H t - H t₀)
          (Function.update (fun _ ↦ γ t) p u)
        refine h1.trans ?_
        have hsp : Finset.univ = insert p (Finset.univ.erase p) :=
          (Finset.insert_erase (Finset.mem_univ p)).symm
        have hc : (Finset.univ.erase p).card = m - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin]
        have hprod : (∏ q : Fin m, ‖Function.update (fun _ ↦ γ t) p u q‖) ≤
            R ^ (m - 1) * ‖u‖ := by
          rw [hsp, Finset.prod_insert (Finset.notMem_erase p _), Function.update_self]
          have hrest : (∏ q ∈ Finset.univ.erase p, ‖Function.update (fun _ ↦ γ t) p u q‖) ≤
              R ^ (m - 1) := by
            calc ∏ q ∈ Finset.univ.erase p, ‖Function.update (fun _ ↦ γ t) p u q‖
              _ ≤ ∏ _ ∈ Finset.univ.erase p, R := by
                  gcongr with q hq
                  rw [Function.update_of_ne (Finset.mem_erase.mp hq).1]; exact hv_leR
              _ = R ^ (m - 1) := by rw [Finset.prod_const, hc]
          calc ‖u‖ * ∏ q ∈ Finset.univ.erase p, ‖Function.update (fun _ ↦ γ t) p u q‖
            _ ≤ ‖u‖ * R ^ (m - 1) := by gcongr
            _ = R ^ (m - 1) * ‖u‖ := mul_comm _ _
        calc ‖H t - H t₀‖ * ∏ q : Fin m, ‖Function.update (fun _ ↦ γ t) p u q‖
          _ ≤ ‖H t - H t₀‖ * (R ^ (m - 1) * ‖u‖) := by gcongr
          _ = ‖H t - H t₀‖ * R ^ (m - 1) * ‖u‖ := by ring
      have hH_lt : ‖H t - H t₀‖ < ε / (2 * (R ^ (m - 1) + 1)) := by
        simpa [dist_eq_norm] using hH0 t ht1
      have hden : (0 : ℝ) < 2 * (R ^ (m - 1) + 1) := by positivity
      calc ‖(H t - H t₀).toContinuousLinearMap (fun _ ↦ γ t) p‖
        _ ≤ ‖H t - H t₀‖ * R ^ (m - 1) := hle
        _ ≤ (ε / (2 * (R ^ (m - 1) + 1))) * R ^ (m - 1) := by gcongr
        _ < ε / 2 := by
            rw [div_mul_eq_mul_div, div_lt_div_iff₀ hden two_pos]
            nlinarith [pow_nonneg (by positivity : (0 : ℝ) ≤ R) (m - 1)]
    have hterm2 : ‖(H t₀).toContinuousLinearMap (fun _ ↦ γ t) p -
        (H t₀).toContinuousLinearMap (fun _ ↦ γ t₀) p‖ < ε / 2 := by
      simpa [dist_eq_norm] using hγ0 t ht2
    rw [dist_eq_norm]
    have hsp : (H t).toContinuousLinearMap (fun _ ↦ γ t) p -
        (H t₀).toContinuousLinearMap (fun _ ↦ γ t₀) p =
        (H t - H t₀).toContinuousLinearMap (fun _ ↦ γ t) p +
        ((H t₀).toContinuousLinearMap (fun _ ↦ γ t) p -
          (H t₀).toContinuousLinearMap (fun _ ↦ γ t₀) p) := by
      ext u; simp [sub_apply]
    rw [hsp]
    exact (norm_add_le _ _).trans_lt (by linarith)
  classical
  have hsum_cont : ∀ s : Finset (Fin m),
      Continuous (fun t ↦ ∑ p ∈ s, (H t).toContinuousLinearMap (fun _ ↦ γ t) p) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | @insert p s hp ih =>
        have h1 : (fun t ↦ ∑ q ∈ insert p s, (H t).toContinuousLinearMap (fun _ ↦ γ t) q) =
            fun t ↦ (H t).toContinuousLinearMap (fun _ ↦ γ t) p +
              ∑ q ∈ s, (H t).toContinuousLinearMap (fun _ ↦ γ t) q := by
          ext t v; simp [Finset.sum_insert hp]
        rw [h1]
        exact (hcont_p p).add ih
  exact hsum_cont Finset.univ

/-- Local absolute continuity criterion: if `w` satisfies `dist (w τ₁) (w τ₂) ≤ C *
(dist (w_tilde τ₁) (w_tilde τ₂) + dist (W τ₁) (W τ₂))` whenever `τ₁, τ₂ ∈ uIcc a b` and
`dist τ₁ τ₂ < δ` (`0 < δ`), with `w_tilde` and `W` AC on `uIcc a b`, then `w` is AC on
`uIcc a b`. -/
lemma absolutelyContinuousOnInterval_of_dist_le_add {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] {w w_tilde : ℝ → X} {W : ℝ → Y}
    {a b C δ : ℝ} (hδ : 0 < δ) (hw_tilde : AbsolutelyContinuousOnInterval w_tilde a b)
    (hW : AbsolutelyContinuousOnInterval W a b)
    (hle : ∀ τ₁ ∈ uIcc a b, ∀ τ₂ ∈ uIcc a b, dist τ₁ τ₂ < δ →
      dist (w τ₁) (w τ₂) ≤ C * (dist (w_tilde τ₁) (w_tilde τ₂) + dist (W τ₁) (W τ₂))) :
    AbsolutelyContinuousOnInterval w a b := by
  unfold AbsolutelyContinuousOnInterval at hw_tilde hW ⊢
  have hsum_tend : Tendsto (fun P : ℕ × (ℕ → ℝ × ℝ) ↦
      C * (∑ i ∈ Finset.range P.1, dist (w_tilde (P.2 i).1) (w_tilde (P.2 i).2) +
        ∑ i ∈ Finset.range P.1, dist (W (P.2 i).1) (W (P.2 i).2)))
      (AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b)) (𝓝 0) := by
    simpa [add_zero, mul_zero] using (hw_tilde.add hW).const_mul C
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg)
    ?_ hsum_tend
  have hmem_len :
      {P : ℕ × (ℕ → ℝ × ℝ) | ∑ i ∈ Finset.range P.1, dist (P.2 i).1 (P.2 i).2 < δ} ∈
        AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
          𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b) :=
    Filter.mem_inf_of_left
      (AbsolutelyContinuousOnInterval.hasBasis_totalLengthFilter.mem_of_mem hδ)
  have hmem_disj : AbsolutelyContinuousOnInterval.disjWithin a b ∈
      AbsolutelyContinuousOnInterval.totalLengthFilter ⊓
        𝓟 (AbsolutelyContinuousOnInterval.disjWithin a b) :=
    Filter.mem_inf_of_right (Filter.mem_principal_self _)
  filter_upwards [hmem_len, hmem_disj] with P hP_len hP_disj
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi ↦ ?_
  have hi_le : dist (P.2 i).1 (P.2 i).2 ≤
      ∑ j ∈ Finset.range P.1, dist (P.2 j).1 (P.2 j).2 :=
    Finset.single_le_sum (f := fun j ↦ dist (P.2 j).1 (P.2 j).2)
      (fun _ _ ↦ dist_nonneg) hi
  exact hle (P.2 i).1 (hP_disj.1 i hi).1 (P.2 i).2 (hP_disj.1 i hi).2 (hi_le.trans_lt hP_len)

lemma absolutelyContinuousOnInterval_finset_sum {ι F : Type*} [NormedAddCommGroup F]
    {a b : ℝ} (s : Finset ι) (f : ι → ℝ → F)
    (hf : ∀ x ∈ s, AbsolutelyContinuousOnInterval (f x) a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ ∑ x ∈ s, f x t) a b := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using (LipschitzWith.const (0 : F)).lipschitzOnWith.absolutelyContinuousOnInterval
        (a := a) (b := b)
  | @insert x s hx ih =>
      have h1 : (fun t ↦ ∑ y ∈ insert x s, f y t) = fun t ↦ f x t + ∑ y ∈ s, f y t := by
        ext t; exact Finset.sum_insert hx
      rw [h1]
      exact (hf x (Finset.mem_insert_self x s)).add
        (ih fun y hy ↦ hf y (Finset.mem_insert_of_mem hy))

/-- **Single-Step Conjugated Perturbation Regularity & Jet Elimination**: given a Carathéodory
perturbation `g` whose Taylor jets vanish up to order `m - 1`, a radial cutoff `g_loc`, the
degree-`m` jet `R_m`, a continuous multilinear homological solution `h_m`, and a global near-id
diffeomorphism `Φ_m` with inverse `Φ_inv`, the conjugated cut-off perturbation `g_new` belongs
to `MemExpCaratheodoryClass r`, has vanishing Taylor jets at `0` up to order `m` a.e., and is
globally Lipschitz a.e. -/
lemma normalForm_step_gnew_mem [FiniteDimensional ℝ E] {m r : ℕ} (hm2 : 2 ≤ m) (hmr : m + 1 ≤ r)
    {g g_loc h_m Φ_m Φ_inv g_raw g_new : ℝ → E → E}
    {R_m H_tot : ℝ → E [×m]→L[ℝ] E}
    (hg : MemExpCaratheodoryClass r g) {M_g : ℝ} (hMg_pos : 0 < M_g)
    (hMg_bound : ∀ᵐ t ∂volume, ∀ x : E, ∀ j ≤ r, ‖iteratedFDeriv ℝ j (g t) x‖ ≤ M_g)
    (hg_jet : ∀ᵐ t ∂volume, ∀ j < m, iteratedFDeriv ℝ j (g t) 0 = 0)
    (hgloc_mem : MemExpCaratheodoryClass r g_loc) {L_gloc : ℝ≥0}
    (hgloc_lip : ∀ᵐ t ∂volume, LipschitzWith L_gloc (g_loc t))
    (hR_meas : AEStronglyMeasurable R_m volume)
    (hR_bound : ∀ᵐ t ∂volume, ‖R_m t‖ ≤ M_g)
    (hR_symm : ∀ᵐ t ∂volume,
      ∀ (v : Fin m → E) (σ : Equiv.Perm (Fin m)), R_m t (v ∘ σ) = R_m t v)
    (hR_eq : ∀ t, R_m t = ((m.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ m (g t) 0)
    (hh_eq : ∀ t y, h_m t y = H_tot t (fun _ : Fin m ↦ y))
    (hH_cont : Continuous H_tot) {B_H : ℝ} (hBH_pos : 0 < B_H)
    (hh_deriv_bound : ∀ (t : ℝ) (j : ℕ) (y : E),
      ‖iteratedFDeriv ℝ j (h_m t) y‖ ≤ (m.descFactorial j : ℝ) * B_H * ‖y‖ ^ (m - j))
    {ρ_m : ℝ} (hρm_pos : 0 < ρ_m) (hρm_le_one : ρ_m ≤ 1)
    (hgloc_eq : ∀ t y, ‖y‖ ≤ ρ_m / 2 → g_loc t y = g t y)
    (hΦ_diff : ∀ t, Differentiable ℝ (Φ_m t)) (hΦ_zero : ∀ t, Φ_m t 0 = 0)
    (hΦinv_cd : ∀ t, ContDiff ℝ (r : ℕ∞) (Φ_inv t))
    (hΦinv_cont : Continuous (Function.uncurry Φ_inv))
    (hΦinv_zero : ∀ t, Φ_inv t 0 = 0)
    (hΦinv_norm_le : ∀ t z, ‖Φ_inv t z‖ ≤ 2 * ‖z‖)
    (hΦinv_apply_Φ : ∀ t y, Φ_inv t (Φ_m t y) = y)
    {C_inv : ℝ} (hCinv_ge1 : 1 ≤ C_inv)
    (hΦinv_deriv_le : ∀ t j, 1 ≤ j → j ≤ r → ∀ z : E,
      ‖iteratedFDeriv ℝ j (Φ_inv t) z‖ ≤ C_inv ^ j)
    (hgraw_eq : ∀ t y,
      g_raw t y = g_loc t y - R_m t (fun _ : Fin m ↦ y) + fderiv ℝ (h_m t) y (g_loc t y))
    (hgnew_eq : ∀ t z,
      g_new t z = normFormRadialBump (ρ_m / 2) (half_pos hρm_pos) z • g_raw t (Φ_inv t z)) :
    MemExpCaratheodoryClass r g_new ∧
      (∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (g_new t) 0 = 0) ∧
      ∃ L_new : ℝ≥0, ∀ᵐ t ∂volume, LipschitzWith L_new (g_new t) := by
  have : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  have hg_cd : ∀ᵐ t ∂volume, ContDiff ℝ (r : ℕ∞) (g t) := hg.isCaratheodoryContDiff.ae_contDiff
  have hgloc_meas : ∀ y : E, AEStronglyMeasurable (fun t ↦ g_loc t y) volume :=
    hgloc_mem.isCaratheodoryContDiff.aestronglyMeasurable
  have hgloc_cd : ∀ᵐ t ∂volume, ContDiff ℝ (r : ℕ∞) (g_loc t) :=
    hgloc_mem.isCaratheodoryContDiff.ae_contDiff
  obtain ⟨M_loc, hMloc_pos, hMloc_bound⟩ := (memExpCaratheodoryClass_iff.mp hgloc_mem).2.2.2
  have hh_cd : ∀ t : ℝ, ContDiff ℝ (⊤ : ℕ∞) (h_m t) := fun t ↦ by
    rw [show h_m t = fun y ↦ H_tot t (fun _ : Fin m ↦ y) from funext (hh_eq t)]
    exact contDiff_multilinear_diag (H_tot t)
  have hh_fderiv_le : ∀ t : ℝ, ∀ y : E,
      ‖fderiv ℝ (h_m t) y‖ ≤ (m : ℝ) * B_H * ‖y‖ ^ (m - 1) := fun t y ↦ by
    have h1 := hh_deriv_bound t 1 y
    rwa [norm_iteratedFDeriv_one, Nat.descFactorial_one] at h1
  let χ_out : E → ℝ := normFormRadialBump (ρ_m / 2) (half_pos hρm_pos)
  have hχout_cd : ContDiff ℝ (⊤ : ℕ∞) χ_out := normFormRadialBump_contDiff (half_pos hρm_pos)
  have hgraw_cd : ∀ᵐ t ∂volume, ContDiff ℝ (r : ℕ∞) (g_raw t) := by
    filter_upwards [hgloc_cd] with t ht
    rw [show g_raw t = fun y ↦ g_loc t y - R_m t (fun _ : Fin m ↦ y) +
        fderiv ℝ (h_m t) y (g_loc t y) from funext (hgraw_eq t)]
    have hR_cd : ContDiff ℝ (r : ℕ∞) (fun y : E ↦ R_m t (fun _ : Fin m ↦ y)) :=
      (contDiff_multilinear_diag (R_m t)).of_le (by exact_mod_cast le_top)
    have hfh_cd : ContDiff ℝ (r : ℕ∞) (fun y : E ↦ fderiv ℝ (h_m t) y) :=
      (hh_cd t).fderiv_right (m := (r : ℕ∞)) (by simp)
    exact (ht.sub hR_cd).add (hfh_cd.clm_apply ht)
  have hgnew_cd : ∀ᵐ t ∂volume, ContDiff ℝ (r : ℕ∞) (g_new t) := by
    filter_upwards [hgraw_cd] with t ht
    rw [show g_new t = fun z ↦ χ_out z • g_raw t (Φ_inv t z) from funext (hgnew_eq t)]
    exact (hχout_cd.of_le (by exact_mod_cast le_top)).smul (ht.comp (hΦinv_cd t))
  have hgnew_meas : ∀ z : E, AEStronglyMeasurable (fun t ↦ g_new t z) volume := fun z ↦ by
    let γ : ℝ → E := fun t ↦ Φ_inv t z
    have hγ : Continuous γ := hΦinv_cont.comp (continuous_id.prodMk continuous_const)
    have h1 : AEStronglyMeasurable (fun t ↦ g_loc t (γ t)) volume :=
      aestronglyMeasurable_comp_continuous_of_lipschitz hgloc_meas hgloc_lip hγ
    have h2 : AEStronglyMeasurable (fun t ↦ R_m t (fun _ : Fin m ↦ γ t)) volume := by
      have hpi : AEStronglyMeasurable (fun t ↦ (R_m t, fun _ : Fin m ↦ γ t)) volume :=
        hR_meas.prodMk (continuous_pi fun _ ↦ hγ).aestronglyMeasurable
      exact continuous_eval.comp_aestronglyMeasurable hpi
    have hfd_cont : Continuous (fun t ↦ fderiv ℝ (h_m t) (γ t)) := by
      have hrew : (fun t ↦ fderiv ℝ (h_m t) (γ t)) =
          fun t ↦ fderiv ℝ (fun y : E ↦ H_tot t (fun _ : Fin m ↦ y)) (γ t) := by
        ext t v
        simp only [show h_m t = fun y ↦ H_tot t (fun _ : Fin m ↦ y) from funext (hh_eq t)]
      rw [hrew]
      exact continuous_fderiv_multilinear_diag_comp hH_cont hγ
    have h3 : AEStronglyMeasurable (fun t ↦ fderiv ℝ (h_m t) (γ t) (g_loc t (γ t))) volume :=
      (ContinuousLinearMap.id ℝ (E →L[ℝ] E)).aestronglyMeasurable_comp₂
        hfd_cont.aestronglyMeasurable h1
    have heq : (fun t ↦ g_new t z) = fun t ↦
        χ_out z • (g_loc t (γ t) - R_m t (fun _ : Fin m ↦ γ t) +
          fderiv ℝ (h_m t) (γ t) (g_loc t (γ t))) := by
      ext t; rw [hgnew_eq, hgraw_eq]
    rw [heq]
    exact ((h1.sub h2).add h3).const_smul (χ_out z)
  have hgnew_bound_ex : ∃ M_new > 0, ∀ᵐ t ∂volume, ∀ z : E, ∀ j ≤ r,
      ‖iteratedFDeriv ℝ j (g_new t) z‖ ≤ M_new := by
    have hB_raw_ex : ∃ B_raw > 0, ∀ᵐ t ∂volume, ∀ y : E, ∀ j ≤ r,
        ‖y‖ ≤ ρ_m → ‖iteratedFDeriv ℝ j (g_raw t) y‖ ≤ B_raw := by
      have hB_hfd : ∃ B_fh > 0, ∀ t : ℝ, ∀ y : E, ∀ i ≤ r, ‖y‖ ≤ 1 →
          ‖iteratedFDeriv ℝ i (fun w : E ↦ fderiv ℝ (h_m t) w) y‖ ≤ B_fh := by
        refine ⟨1 + ∑ i : Fin (r + 1), (m.descFactorial (i.val + 1) : ℝ) * B_H, by
          have : 0 ≤ ∑ i : Fin (r + 1), (m.descFactorial (i.val + 1) : ℝ) * B_H :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) hBH_pos.le
          linarith, fun t y i hir hy1 ↦ ?_⟩
        rw [norm_iteratedFDeriv_fderiv]
        have h1 := hh_deriv_bound t (i + 1) y
        have hpow1 : ‖y‖ ^ (m - (i + 1)) ≤ 1 := pow_le_one₀ (norm_nonneg _) hy1
        have h2 : (m.descFactorial (i + 1) : ℝ) * B_H * ‖y‖ ^ (m - (i + 1)) ≤
            (m.descFactorial (i + 1) : ℝ) * B_H := by
          simpa using mul_le_mul_of_nonneg_left hpow1
            (by positivity : 0 ≤ (m.descFactorial (i + 1) : ℝ) * B_H)
        have hs := Finset.single_le_sum
          (f := fun j : Fin (r + 1) ↦ (m.descFactorial (j.val + 1) : ℝ) * B_H)
          (fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) hBH_pos.le)
          (Finset.mem_univ (⟨i, Nat.lt_succ_of_le hir⟩ : Fin (r + 1)))
        exact (h1.trans h2).trans (by linarith)
      obtain ⟨B_fh, hBfh_pos, hBfh_le⟩ := hB_hfd
      have hB_R : ∃ B_R > 0, ∀ᵐ t ∂volume, ∀ y : E, ∀ j ≤ r, ‖y‖ ≤ 1 →
          ‖iteratedFDeriv ℝ j (fun w : E ↦ R_m t (fun _ : Fin m ↦ w)) y‖ ≤ B_R := by
        refine ⟨1 + ∑ j : Fin (r + 1), (m.descFactorial j.val : ℝ) * M_g, by
          have : 0 ≤ ∑ j : Fin (r + 1), (m.descFactorial j.val : ℝ) * M_g :=
            Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) hMg_pos.le
          linarith, ?_⟩
        filter_upwards [hR_bound] with t hRt y j hjr hy1
        have h1 := norm_iteratedFDeriv_multilinear_diag_le (R_m t) j y
        have hpow1 : ‖y‖ ^ (m - j) ≤ 1 := pow_le_one₀ (norm_nonneg _) hy1
        have h2 : (m.descFactorial j : ℝ) * ‖R_m t‖ * ‖y‖ ^ (m - j) ≤
            (m.descFactorial j : ℝ) * M_g :=
          calc (m.descFactorial j : ℝ) * ‖R_m t‖ * ‖y‖ ^ (m - j)
            _ ≤ (m.descFactorial j : ℝ) * M_g * 1 := by gcongr
            _ = (m.descFactorial j : ℝ) * M_g := mul_one _
        have hs := Finset.single_le_sum
          (f := fun k : Fin (r + 1) ↦ (m.descFactorial k.val : ℝ) * M_g)
          (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) hMg_pos.le)
          (Finset.mem_univ (⟨j, Nat.lt_succ_of_le hjr⟩ : Fin (r + 1)))
        exact (h1.trans h2).trans (by linarith)
      obtain ⟨B_R, hBR_pos, hBR_le⟩ := hB_R
      set B_raw := M_loc + B_R + (2 : ℝ) ^ r * B_fh * M_loc + 1
      refine ⟨B_raw, by positivity, ?_⟩
      filter_upwards [hgloc_cd, hMloc_bound, hBR_le] with t hgt hMlt hBRt y j hjr hy_le
      have hy1 : ‖y‖ ≤ 1 := hy_le.trans hρm_le_one
      have hR_cd : ContDiff ℝ (r : ℕ∞ω) (fun w : E ↦ R_m t (fun _ : Fin m ↦ w)) :=
        (contDiff_multilinear_diag (R_m t)).of_le (by exact_mod_cast le_top)
      have hfh_cd : ContDiff ℝ (r : ℕ∞ω) (fun w : E ↦ fderiv ℝ (h_m t) w) :=
        ((hh_cd t).fderiv_right (m := (r : ℕ∞)) (by simp)).of_le le_rfl
      have hcomp_cd : ContDiff ℝ (r : ℕ∞ω) (fun w : E ↦ fderiv ℝ (h_m t) w (g_loc t w)) :=
        hfh_cd.clm_apply (hgt.of_le le_rfl)
      have hsub_cd : ContDiff ℝ (r : ℕ∞ω) (fun w : E ↦ g_loc t w - R_m t (fun _ : Fin m ↦ w)) :=
        (hgt.of_le le_rfl).sub hR_cd
      have hjN : (j : ℕ∞ω) ≤ (r : ℕ∞ω) := by norm_cast
      have hsub_at :
          ContDiffAt ℝ (j : ℕ∞ω) (fun w : E ↦ g_loc t w - R_m t (fun _ : Fin m ↦ w)) y :=
        (hsub_cd.of_le hjN).contDiffAt
      have hcomp_at :
          ContDiffAt ℝ (j : ℕ∞ω) (fun w : E ↦ fderiv ℝ (h_m t) w (g_loc t w)) y :=
        (hcomp_cd.of_le hjN).contDiffAt
      have hgt_at : ContDiffAt ℝ (j : ℕ∞ω) (g_loc t) y :=
        ((hgt.of_le le_rfl).of_le hjN).contDiffAt
      have hR_at : ContDiffAt ℝ (j : ℕ∞ω) (fun w : E ↦ R_m t (fun _ : Fin m ↦ w)) y :=
        (hR_cd.of_le hjN).contDiffAt
      have hadd_eq := iteratedFDeriv_add_apply hsub_at hcomp_at (x := y)
      have hsub_eq := iteratedFDeriv_sub_apply hgt_at hR_at (x := y)
      have hadd : ‖iteratedFDeriv ℝ j ((fun w ↦ g_loc t w - R_m t (fun _ ↦ w)) +
            (fun w ↦ fderiv ℝ (h_m t) w (g_loc t w))) y‖ ≤
          ‖iteratedFDeriv ℝ j (fun w ↦ g_loc t w - R_m t (fun _ ↦ w)) y‖ +
            ‖iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ (h_m t) w (g_loc t w)) y‖ := by
        rw [hadd_eq]; exact norm_add_le _ _
      have hsub : ‖iteratedFDeriv ℝ j (fun w ↦ g_loc t w - R_m t (fun _ ↦ w)) y‖ ≤
          ‖iteratedFDeriv ℝ j (g_loc t) y‖ +
            ‖iteratedFDeriv ℝ j (fun w ↦ R_m t (fun _ ↦ w)) y‖ := by
        change ‖iteratedFDeriv ℝ j (g_loc t - fun w ↦ R_m t (fun _ ↦ w)) y‖ ≤ _
        rw [hsub_eq]; exact norm_sub_le _ _
      have hclm := norm_iteratedFDeriv_clm_apply hfh_cd (hgt.of_le le_rfl) y hjN
      have hclm_le :
          ‖iteratedFDeriv ℝ j (fun w : E ↦ fderiv ℝ (h_m t) w (g_loc t w)) y‖ ≤
            (2 : ℝ) ^ r * B_fh * M_loc := by
        refine hclm.trans ?_
        calc ∑ i ∈ Finset.range (j + 1),
              (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w ↦ fderiv ℝ (h_m t) w) y‖ *
                ‖iteratedFDeriv ℝ (j - i) (g_loc t) y‖
          _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * B_fh * M_loc := by
              gcongr with i hi
              · exact hBfh_le t y i ((Finset.mem_range.mp hi |> Nat.le_of_lt_succ).trans hjr) hy1
              · exact hMlt y (j - i) ((Nat.sub_le j i).trans hjr)
          _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * B_fh * M_loc := by
              simp only [Finset.sum_mul]
          _ = (2 : ℝ) ^ j * B_fh * M_loc := by
              rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
                exact_mod_cast Nat.sum_range_choose j]
          _ ≤ (2 : ℝ) ^ r * B_fh * M_loc :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) hjr) hBfh_pos.le) hMloc_pos.le
      have h1_le : ‖iteratedFDeriv ℝ j (g_loc t) y‖ ≤ M_loc := hMlt y j hjr
      have h2_le : ‖iteratedFDeriv ℝ j (fun w : E ↦ R_m t (fun _ : Fin m ↦ w)) y‖ ≤ B_R :=
        hBRt y j hjr hy1
      rw [show g_raw t = (fun w ↦ g_loc t w - R_m t (fun _ ↦ w)) +
          (fun w ↦ fderiv ℝ (h_m t) w (g_loc t w)) from funext (hgraw_eq t)]
      have hsum_ineq :
          ‖iteratedFDeriv ℝ j ((fun w ↦ g_loc t w - R_m t (fun _ ↦ w)) +
              (fun w ↦ fderiv ℝ (h_m t) w (g_loc t w))) y‖ ≤
            ‖iteratedFDeriv ℝ j (g_loc t) y‖ +
              ‖iteratedFDeriv ℝ j (fun w ↦ R_m t (fun _ ↦ w)) y‖ +
              ‖iteratedFDeriv ℝ j (fun w ↦ fderiv ℝ (h_m t) w (g_loc t w)) y‖ :=
        hadd.trans (add_le_add_left hsub _)
      dsimp only [B_raw]; linarith
    obtain ⟨B_raw, hBraw_pos, hBraw_le⟩ := hB_raw_ex
    choose Cχo hCχo_pos hCχo_le using fun i : Fin (r + 1) ↦
      normFormRadialBump_exists_iteratedFDeriv_bound (E := E) i.val
    set Bχo := 1 + ∑ i : Fin (r + 1), Cχo i * ((ρ_m / 2)⁻¹) ^ i.val
    have hBχo_pos : 0 < Bχo := by
      have : 0 ≤ ∑ i : Fin (r + 1), Cχo i * ((ρ_m / 2)⁻¹) ^ i.val :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (hCχo_pos i).le (pow_nonneg (inv_nonneg.mpr (half_pos hρm_pos).le) _)
      linarith
    set C_comp := (r.factorial : ℝ) * B_raw * C_inv ^ r
    refine ⟨(2 : ℝ) ^ r * Bχo * C_comp + 1, by positivity, ?_⟩
    filter_upwards [hgraw_cd, hBraw_le] with t hgt_raw hBt_raw z j hjr
    by_cases hz : ρ_m / 2 < ‖z‖
    · have hopen := (isOpen_lt continuous_const continuous_norm).mem_nhds hz
      have hev : g_new t =ᶠ[𝓝 z] fun _ ↦ (0 : E) := by
        filter_upwards [hopen] with w hw
        rw [hgnew_eq]
        simp [normFormRadialBump_zero_of_le_norm (half_pos hρm_pos) hw.le]
      rw [(hev.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_zero]
      simp only [norm_zero]
      positivity
    · have hz_le : ‖z‖ ≤ ρ_m / 2 := not_lt.mp hz
      have hy_le : ‖Φ_inv t z‖ ≤ ρ_m := by
        calc ‖Φ_inv t z‖ ≤ 2 * ‖z‖ := hΦinv_norm_le t z
          _ ≤ 2 * (ρ_m / 2) := by gcongr
          _ = ρ_m := by ring
      have hcomp_cd : ContDiff ℝ (r : ℕ∞ω) (fun w : E ↦ g_raw t (Φ_inv t w)) :=
        (hgt_raw.of_le le_rfl).comp ((hΦinv_cd t).of_le le_rfl)
      rw [show g_new t = fun w ↦ χ_out w • g_raw t (Φ_inv t w) from funext (hgnew_eq t)]
      have hsmul := norm_iteratedFDeriv_smul_le (𝕜 := ℝ) (N := (r : ℕ∞ω)) (n := j)
        (hχout_cd.of_le (by exact_mod_cast le_top)) hcomp_cd z (by norm_cast)
      refine hsmul.trans ?_
      have hcomp_le : ∀ k ≤ j,
          ‖iteratedFDeriv ℝ k (fun w : E ↦ g_raw t (Φ_inv t w)) z‖ ≤ C_comp := fun k hkj ↦ by
        have h1 := norm_iteratedFDeriv_comp_le (hgt_raw.of_le le_rfl) ((hΦinv_cd t).of_le le_rfl)
          (by norm_cast; exact hkj.trans hjr) z
          (fun i hik ↦ hBt_raw (Φ_inv t z) i (hik.trans (hkj.trans hjr)) hy_le)
          (fun i hi1 hik ↦ hΦinv_deriv_le t i hi1 (hik.trans (hkj.trans hjr)) z)
        have hfac : (k.factorial : ℝ) ≤ (r.factorial : ℝ) :=
          mod_cast Nat.factorial_le (hkj.trans hjr)
        have hpow : C_inv ^ k ≤ C_inv ^ r := pow_le_pow_right₀ hCinv_ge1 (hkj.trans hjr)
        refine h1.trans ?_
        dsimp only [C_comp]; gcongr
      calc ∑ i ∈ Finset.range (j + 1),
            (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i χ_out z‖ *
              ‖iteratedFDeriv ℝ (j - i) (fun w ↦ g_raw t (Φ_inv t w)) z‖
        _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * Bχo * C_comp := by
            gcongr with i hi
            · have hi_lt : i < r + 1 := (Finset.mem_range.mp hi).trans_le (Nat.succ_le_succ hjr)
              have h1 := hCχo_le ⟨i, hi_lt⟩ (ρ_m / 2) (half_pos hρm_pos) z
              have hs := Finset.single_le_sum
                (f := fun k : Fin (r + 1) ↦ Cχo k * ((ρ_m / 2)⁻¹) ^ k.val)
                (fun k _ ↦ mul_nonneg (hCχo_pos k).le
                  (pow_nonneg (inv_nonneg.mpr (half_pos hρm_pos).le) _))
                (Finset.mem_univ (⟨i, hi_lt⟩ : Fin (r + 1)))
              exact h1.trans (by dsimp only [Bχo]; linarith)
            · exact hcomp_le (j - i) (Nat.sub_le j i)
        _ = (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) * Bχo * C_comp := by
            simp only [Finset.sum_mul]
        _ = (2 : ℝ) ^ j * Bχo * C_comp := by
            rw [show (∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ)) = (2 : ℝ) ^ j by
              exact_mod_cast Nat.sum_range_choose j]
        _ ≤ (2 : ℝ) ^ r * Bχo * C_comp :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) hjr) hBχo_pos.le) (by positivity)
        _ ≤ (2 : ℝ) ^ r * Bχo * C_comp + 1 := by linarith
  obtain ⟨M_new, hMnew_pos, hMnew_bound⟩ := hgnew_bound_ex
  have hgnew_car : IsCaratheodoryContDiff r g_new :=
    isCaratheodoryContDiff_of_locallyIntegrable_bound hgnew_meas hgnew_cd
      (locallyIntegrable_const M_new) hMnew_bound
  have hgnew_zero : ∀ t : ℝ, g_new t 0 = 0 := fun t ↦ by
    have h0 : g_loc t 0 = 0 := hgloc_mem.apply_zero t
    have hR0 : R_m t (fun _ : Fin m ↦ (0 : E)) = 0 :=
      (R_m t).map_coord_zero (⟨0, by omega⟩ : Fin m) rfl
    rw [hgnew_eq, hΦinv_zero t, hgraw_eq]
    simp [h0, hR0]
  have hgnew_fd0 : ∀ t : ℝ, fderiv ℝ (g_new t) 0 = 0 := fun t ↦ by
    have hχ_one : χ_out =ᶠ[𝓝 (0 : E)] 1 := normFormRadialBump_eventuallyEq_one (half_pos hρm_pos)
    have hR0_cd : ContDiffAt ℝ 1 (fun y : E ↦ R_m t (fun _ : Fin m ↦ y)) 0 :=
      ((contDiff_multilinear_diag (R_m t)).of_le (by exact_mod_cast le_top)).contDiffAt
    have hR0_fd : fderiv ℝ (fun y : E ↦ R_m t (fun _ : Fin m ↦ y)) 0 = 0 := by
      rw [fderiv_multilinear_diag]
      ext v; simp only [sum_apply, zero_apply]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      have hm_lt : (if p.val = 0 then 1 else 0) < m := by split_ifs <;> omega
      have hne : (⟨if p.val = 0 then 1 else 0, hm_lt⟩ : Fin m) ≠ p := by
        intro heq
        have h1 := congrArg Fin.val heq
        dsimp only at h1
        split_ifs at h1 with hp0
        · simp [hp0] at h1
        · exact hp0 h1.symm
      exact (R_m t).map_coord_zero ⟨if p.val = 0 then 1 else 0, hm_lt⟩
        (by simp [Function.update_of_ne hne])
    have hA_cd :
        ContDiffAt ℝ 1 (fun y : E ↦ ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) 0 :=
      (contDiff_const.add ((hh_cd t).fderiv_right (m := (1 : ℕ∞)) (by simp))).contDiffAt
    have hfh0 : fderiv ℝ (h_m t) 0 = 0 := by
      have h1 := hh_fderiv_le t 0
      rw [norm_zero, zero_pow (by omega : m - 1 ≠ 0), mul_zero] at h1
      exact norm_eq_zero.mp (le_antisymm h1 (norm_nonneg _))
    have hA0_inv : (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) 0).IsInvertible := by
      rw [hfh0, add_zero]
      exact ContinuousLinearMap.isInvertible_equiv (f := ContinuousLinearEquiv.refl ℝ E)
    have hAinv_cd : ContDiffAt ℝ 1
        (fun y : E ↦ (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y).inverse) 0 :=
      hA_cd.clm_inverse hA0_inv
    by_cases hd_gloc : DifferentiableAt ℝ (g_loc t) 0
    · have hgloc_fd0 : fderiv ℝ (g_loc t) 0 = 0 := hgloc_mem.fderiv_zero t
      have hgloc0 : g_loc t 0 = 0 := hgloc_mem.apply_zero t
      have hprod_fd : HasFDerivAt
          (fun y : E ↦ (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) (g_loc t y))
          (0 : E →L[ℝ] E) 0 := by
        have h1 := (hA_cd.differentiableAt one_ne_zero).hasFDerivAt.clm_apply hd_gloc.hasFDerivAt
        simpa [hfh0, hgloc0, hgloc_fd0] using h1
      have hraw_fd : HasFDerivAt (g_raw t) (0 : E →L[ℝ] E) 0 := by
        have heq : g_raw t =
            fun y ↦ (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) (g_loc t y) -
              R_m t (fun _ : Fin m ↦ y) := by
          ext y; rw [hgraw_eq]; simp; abel
        rw [heq]
        have hR_fd := (hR0_cd.differentiableAt one_ne_zero).hasFDerivAt
        rw [hR0_fd] at hR_fd
        have hsub := hprod_fd.sub hR_fd
        rw [sub_zero] at hsub
        exact hsub
      have hcomp_fd : HasFDerivAt (fun z ↦ g_raw t (Φ_inv t z)) (0 : E →L[ℝ] E) 0 := by
        have hΦinv_fd : DifferentiableAt ℝ (Φ_inv t) 0 :=
          ((hΦinv_cd t).differentiable (by norm_cast; omega)) 0
        have hraw_fd' : HasFDerivAt (g_raw t) (0 : E →L[ℝ] E) (Φ_inv t 0) := by
          rwa [hΦinv_zero t]
        have h1 := hraw_fd'.comp 0 hΦinv_fd.hasFDerivAt
        simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using h1
      have hnew_ev : g_new t =ᶠ[𝓝 (0 : E)] fun z ↦ g_raw t (Φ_inv t z) := by
        filter_upwards [hχ_one] with z hz
        rw [hgnew_eq]
        simp [χ_out, hz]
      rw [hnew_ev.fderiv_eq]
      exact hcomp_fd.fderiv
    · have hndiff : ¬ DifferentiableAt ℝ (g_new t) 0 := by
        intro hd_new
        have hnew_ev : (fun z ↦ g_raw t (Φ_inv t z)) =ᶠ[𝓝 (0 : E)] g_new t := by
          filter_upwards [hχ_one] with z hz
          rw [hgnew_eq]
          simp [χ_out, hz]
        have hd_comp : DifferentiableAt ℝ (fun z ↦ g_raw t (Φ_inv t z)) 0 :=
          hd_new.congr_of_eventuallyEq hnew_ev
        have hd_raw : DifferentiableAt ℝ (g_raw t) 0 := by
          have heq : (fun y ↦ g_raw t (Φ_inv t (Φ_m t y))) = g_raw t := by
            ext y; rw [hΦinv_apply_Φ]
          rw [← heq]
          have hd_comp' : DifferentiableAt ℝ (fun z ↦ g_raw t (Φ_inv t z)) (Φ_m t 0) := by
            rwa [hΦ_zero t]
          exact hd_comp'.comp 0 ((hΦ_diff t) 0)
        have hd_prod : DifferentiableAt ℝ
            (fun y : E ↦ (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) (g_loc t y)) 0 := by
          have heq :
              (fun y : E ↦ (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) (g_loc t y)) =
                fun y ↦ g_raw t y + R_m t (fun _ : Fin m ↦ y) := by
            ext y; rw [hgraw_eq]; simp; abel
          rw [heq]
          exact hd_raw.add (hR0_cd.differentiableAt one_ne_zero)
        have hgloc_ev : g_loc t =ᶠ[𝓝 (0 : E)] fun y ↦
            (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y).inverse
              ((ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) (g_loc t y)) := by
          have hnorm_ev : ∀ᶠ y in 𝓝 (0 : E), ‖fderiv ℝ (h_m t) y‖ < 1 := by
            have htend := ((hh_cd t).continuous_fderiv (by simp)).tendsto 0
            rw [hfh0] at htend
            filter_upwards [htend (Metric.ball_mem_nhds (0 : E →L[ℝ] E) one_pos)] with y hy
            simpa [Metric.mem_ball, dist_eq_norm] using hy
          filter_upwards [hnorm_ev] with y hy
          have hinj : LinearMap.ker
              ((ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) : E →ₗ[ℝ] E) = ⊥ := by
            rw [Submodule.eq_bot_iff]
            intro v hv
            change v + fderiv ℝ (h_m t) y v = 0 at hv
            by_contra hv0
            have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
            have h1 : ‖v‖ = ‖fderiv ℝ (h_m t) y v‖ := by
              calc ‖v‖ = ‖-(fderiv ℝ (h_m t) y v)‖ :=
                    congrArg norm (eq_neg_of_add_eq_zero_left hv)
                _ = ‖fderiv ℝ (h_m t) y v‖ := norm_neg _
            have h2 : ‖fderiv ℝ (h_m t) y v‖ ≤ ‖fderiv ℝ (h_m t) y‖ * ‖v‖ :=
              (fderiv ℝ (h_m t) y).le_opNorm v
            nlinarith
          have hsurj : LinearMap.range
              ((ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) : E →ₗ[ℝ] E) = ⊤ := by
            apply Submodule.eq_top_of_finrank_eq
            have hrn := LinearMap.finrank_range_add_finrank_ker
              ((ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) : E →ₗ[ℝ] E)
            rw [hinj, finrank_bot, add_zero] at hrn
            exact hrn
          let e := ContinuousLinearEquiv.ofBijective
            (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) hinj hsurj
          have he_coe : ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y = (e : E →L[ℝ] E) := rfl
          change g_loc t y =
            (ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y).inverse
              ((ContinuousLinearMap.id ℝ E + fderiv ℝ (h_m t) y) (g_loc t y))
          rw [he_coe, ContinuousLinearMap.inverse_equiv]
          exact (e.symm_apply_apply _).symm
        exact hd_gloc
          (((hAinv_cd.differentiableAt one_ne_zero).clm_apply hd_prod).congr_of_eventuallyEq
            hgloc_ev)
      exact fderiv_zero_of_not_differentiableAt hndiff
  have hgnew_mem : MemExpCaratheodoryClass r g_new := by
    rw [memExpCaratheodoryClass_iff]
    exact ⟨hgnew_car, hgnew_zero, hgnew_fd0, M_new, hMnew_pos, hMnew_bound⟩
  let L_new : ℝ≥0 := ⟨M_new, hMnew_pos.le⟩
  have hgnew_lip : ∀ᵐ t ∂volume, LipschitzWith L_new (g_new t) := by
    filter_upwards [hgnew_cd, hMnew_bound] with t ht hbt
    refine lipschitzWith_of_nnNorm_fderiv_le (ht.differentiable (by norm_cast; omega)) fun z ↦ ?_
    change (‖fderiv ℝ (g_new t) z‖₊ : ℝ) ≤ M_new
    rw [coe_nnNorm, ← norm_iteratedFDeriv_one (𝕜 := ℝ)]
    exact hbt z 1 (by omega)
  have hgnew_jet : ∀ᵐ t ∂volume, ∀ j ≤ m, iteratedFDeriv ℝ j (g_new t) 0 = 0 := by
    filter_upwards [hg_cd, hMg_bound, hg_jet, hR_symm, hgnew_cd] with
        t hgt hMgt hjett hRsymmt hgtnew
    have hgt_m1 : ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (g t) := hgt.of_le (by norm_cast)
    have hdelta_cd :
        ContDiff ℝ ((m + 1 : ℕ) : ℕ∞) (fun y : E ↦ g t y - R_m t (fun _ : Fin m ↦ y)) :=
      hgt_m1.sub ((contDiff_multilinear_diag (R_m t)).of_le (by exact_mod_cast le_top))
    have hdelta_jet : ∀ j ≤ m,
        iteratedFDeriv ℝ j (fun y : E ↦ g t y - R_m t (fun _ : Fin m ↦ y)) 0 = 0 := by
      intro j hj
      have hjN : (j : ℕ∞ω) ≤ ((m + 1 : ℕ) : ℕ∞ω) := by norm_cast; omega
      have hsub_eq := iteratedFDeriv_sub_apply (hgt_m1.of_le hjN).contDiffAt
        (((contDiff_multilinear_diag (R_m t)).of_le
          (by exact_mod_cast le_top)).of_le hjN).contDiffAt
        (x := (0 : E))
      change iteratedFDeriv ℝ j (g t - fun y ↦ R_m t (fun _ ↦ y)) 0 = 0
      rw [hsub_eq]
      rcases lt_or_eq_of_le hj with hj_lt | hj_eq
      · rw [hjett j hj_lt, iteratedFDeriv_const_multilinear_diag_of_ne (R_m t) hj_lt.ne, sub_zero]
      · rw [hj_eq, iteratedFDeriv_const_multilinear_diag_self (R_m t) hRsymmt, hR_eq t]
        have hfac_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
        simp [smul_smul, hfac_ne]
    have hdelta_bound : ∀ y : E,
        ‖iteratedFDeriv ℝ (m + 1) (fun w : E ↦ g t w - R_m t (fun _ : Fin m ↦ w)) y‖ ≤ M_g := by
      intro y
      have h1 : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (g t) y := (hgt_m1.of_le le_rfl).contDiffAt
      have h2 : ContDiffAt ℝ ((m + 1 : ℕ) : ℕ∞ω) (fun w : E ↦ R_m t (fun _ : Fin m ↦ w)) y :=
        ((contDiff_multilinear_diag (R_m t)).of_le (by exact_mod_cast le_top)).contDiffAt
      have hsub := iteratedFDeriv_sub_apply h1 h2 (x := y)
      have hR_m1 : iteratedFDeriv ℝ (m + 1) (fun w : E ↦ R_m t (fun _ : Fin m ↦ w)) y = 0 := by
        ext w
        rw [zero_apply, ← norm_eq_zero]
        have hle := norm_iteratedFDeriv_multilinear_diag_le (R_m t) (m + 1) y
        rw [Nat.descFactorial_of_lt (Nat.lt_succ_self m), Nat.cast_zero, zero_mul, zero_mul] at hle
        exact le_antisymm ((ContinuousMultilinearMap.le_opNorm _ _).trans
          (mul_nonpos_of_nonpos_of_nonneg hle (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)))
          (norm_nonneg _)
      change ‖iteratedFDeriv ℝ (m + 1) (g t - fun w ↦ R_m t (fun _ ↦ w)) y‖ ≤ M_g
      rw [hsub, hR_m1, sub_zero]
      exact hMgt y (m + 1) (by omega)
    have hg_bound_m : ∀ y : E, ‖g t y‖ ≤ M_g * ‖y‖ ^ m := fun y ↦ by
      have hm_eq : m - 1 + 1 = m := by omega
      have h0 := normFormTaylorBoundOfJetZero (g := g t) (m := m - 1)
        (hgt.of_le (by norm_cast; omega))
        (fun j hj ↦ hjett j (by omega))
        (fun z ↦ by rw [hm_eq]; exact hMgt z m (by omega)) y
      rwa [hm_eq] at h0
    have hdelta_m1 : ∀ y : E, ‖g t y - R_m t (fun _ : Fin m ↦ y)‖ ≤ M_g * ‖y‖ ^ (m + 1) :=
      normFormTaylorBoundOfJetZero hdelta_cd hdelta_jet hdelta_bound
    have ho_new : (g_new t) =o[𝓝 (0 : E)] fun z : E ↦ ‖z‖ ^ m := by
      set C_o : ℝ := (M_g + (m : ℝ) * B_H * M_g) * (2 : ℝ) ^ (m + 1)
      have hbigO : (g_new t) =O[𝓝 (0 : E)] fun z : E ↦ ‖z‖ ^ (m + 1) := by
        refine Asymptotics.IsBigO.of_bound C_o ?_
        filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < ρ_m / 4 by positivity)] with z hz
        rw [mem_ball_zero_iff] at hz
        set y := Φ_inv t z
        have hy_le : ‖y‖ ≤ ρ_m / 2 := by
          calc ‖y‖ ≤ 2 * ‖z‖ := hΦinv_norm_le t z
            _ ≤ 2 * (ρ_m / 4) := by linarith
            _ = ρ_m / 2 := by ring
        have hy_le1 : ‖y‖ ≤ 1 := hy_le.trans (by linarith)
        have hgloc_y : g_loc t y = g t y := hgloc_eq t y hy_le
        have hraw_le : ‖g_raw t y‖ ≤ (M_g + (m : ℝ) * B_H * M_g) * ‖y‖ ^ (m + 1) := by
          have h1 : ‖g_loc t y - R_m t (fun _ ↦ y)‖ ≤ M_g * ‖y‖ ^ (m + 1) := by
            rw [hgloc_y]; exact hdelta_m1 y
          have h2 : ‖fderiv ℝ (h_m t) y (g_loc t y)‖ ≤ ((m : ℝ) * B_H * M_g) * ‖y‖ ^ (m + 1) := by
            have hfd := hh_fderiv_le t y
            have hpow_m : ‖y‖ ^ (m - 1) * ‖y‖ ^ m = ‖y‖ ^ (m + 1) * ‖y‖ ^ (m - 2) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
            calc ‖fderiv ℝ (h_m t) y (g_loc t y)‖
              _ ≤ ‖fderiv ℝ (h_m t) y‖ * ‖g_loc t y‖ := (fderiv ℝ (h_m t) y).le_opNorm _
              _ ≤ ((m : ℝ) * B_H * ‖y‖ ^ (m - 1)) * (M_g * ‖y‖ ^ m) := by
                  rw [hgloc_y]
                  exact mul_le_mul hfd (hg_bound_m y) (norm_nonneg _) (by positivity)
              _ = ((m : ℝ) * B_H * M_g) * (‖y‖ ^ (m - 1) * ‖y‖ ^ m) := by ring
              _ = ((m : ℝ) * B_H * M_g) * (‖y‖ ^ (m + 1) * ‖y‖ ^ (m - 2)) := by rw [hpow_m]
              _ ≤ ((m : ℝ) * B_H * M_g) * (‖y‖ ^ (m + 1) * 1) := by
                  gcongr; exact pow_le_one₀ (norm_nonneg _) hy_le1
              _ = ((m : ℝ) * B_H * M_g) * ‖y‖ ^ (m + 1) := by ring
          rw [hgraw_eq t y]
          calc ‖(g_loc t y - R_m t (fun _ ↦ y)) + fderiv ℝ (h_m t) y (g_loc t y)‖
            _ ≤ ‖g_loc t y - R_m t (fun _ ↦ y)‖ + ‖fderiv ℝ (h_m t) y (g_loc t y)‖ :=
                norm_add_le _ _
            _ ≤ M_g * ‖y‖ ^ (m + 1) + ((m : ℝ) * B_H * M_g) * ‖y‖ ^ (m + 1) := add_le_add h1 h2
            _ = (M_g + (m : ℝ) * B_H * M_g) * ‖y‖ ^ (m + 1) := by ring
        have hχout_le : ‖χ_out z‖ ≤ 1 := normFormRadialBump_norm_le_one (half_pos hρm_pos) z
        rw [hgnew_eq t z]
        calc ‖χ_out z • g_raw t y‖ = ‖χ_out z‖ * ‖g_raw t y‖ := norm_smul _ _
          _ ≤ 1 * ‖g_raw t y‖ := mul_le_mul_of_nonneg_right hχout_le (norm_nonneg _)
          _ = ‖g_raw t y‖ := one_mul _
          _ ≤ (M_g + (m : ℝ) * B_H * M_g) * ‖y‖ ^ (m + 1) := hraw_le
          _ ≤ (M_g + (m : ℝ) * B_H * M_g) * (2 * ‖z‖) ^ (m + 1) := by
              gcongr; exact hΦinv_norm_le t z
          _ = C_o * ‖‖z‖ ^ (m + 1)‖ := by
              rw [mul_pow, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
              dsimp only [C_o]; ring
      have hp_o : (fun z : E ↦ ‖z‖ ^ (m + 1)) =o[𝓝 (0 : E)] fun z : E ↦ ‖z‖ ^ m := by
        rw [Asymptotics.isLittleO_iff]
        intro c hc
        filter_upwards [Metric.ball_mem_nhds (0 : E) hc] with z hz
        rw [mem_ball_zero_iff] at hz
        rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _),
          Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _), pow_succ']
        exact mul_le_mul_of_nonneg_right hz.le (pow_nonneg (norm_nonneg _) _)
      exact hbigO.trans_isLittleO hp_o
    exact normFormIteratedFDeriv_eq_zero_of_isLittleO_pow
      ((hgtnew.of_le (by norm_cast; omega)).contDiffAt) ho_new
  exact ⟨hgnew_mem, hgnew_jet, L_new, hgnew_lip⟩

end NormalFormHelpers

end Dynamics

end
