module

public import PaperLib.NumericalAnalysis.FiniteElement.SpaceTimePrism.Poincare
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.RingTheory.Polynomial.Basic

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# 1D Polynomial Inverse Inequalities, Slobodeckij Interpolation, and Binev–DeVore Leaf Bounds

Finite element inverse inequalities and adaptive refinement-tree leaf bounds:
1. **1D polynomial inverse inequalities (`Polynomial`)**: `H¹ → L²` and `L^∞ → L²` on `(a, b)`.
2. **1D Slobodeckij & piecewise-polynomial inverse inequalities (`FiniteElement`)**:
   `slobodeckijEnergy1D`, `H^s` / `H^{1/2 + ς}` interpolation, piecewise degree-`k` `H^s → L²`,
   `H^{1/2} → L²` (general & graded), and `H^{1/2 + ς} → H^{1/2}` (general & `k = 1`).
3. **Binev–DeVore leaf bounds (`FiniteElement`)**: `b`-ary/binary bounds, equalities, witnesses.

## Main declarations

* `Polynomial.exists_setIntegral_Ioo_deriv_sq_le`, `Polynomial.exists_eval_sq_le_setIntegral_Ioo`.
* `FiniteElement.slobodeckijEnergy1D` (`_def`, `_const`, `_half`, `_mono`),
  `FiniteElement.sum_slobodeckijEnergy1D_le_of_strictMono`,
  `FiniteElement.slobodeckijEnergy1D_le_of_ftc`,
  `FiniteElement.slobodeckijEnergy1D_half_add_le_of_ftc`,
  `FiniteElement.exists_slobodeckijEnergy1D_le_l2_of_piecewise_degreeLE`,
  `FiniteElement.exists_slobodeckijEnergy1D_half_le_l2_of_piecewise_degreeLE`,
  `FiniteElement.exists_slobodeckijEnergy1D_half_le_l2_of_graded_degreeLE`,
  `FiniteElement.exists_slobodeckijEnergy1D_half_add_le_half_of_piecewise_degreeLE`,
  `FiniteElement.slobodeckijEnergy1D_half_add_le_half_of_piecewise_linear`,
  `FiniteElement.slobodeckijEnergy1D_half_id_unit`.
* `FiniteElement.refinement_tree_removed_card_le`, `FiniteElement.refinement_tree_new_card_le`,
  `FiniteElement.binev_devore_leaf_bound`, `FiniteElement.binev_devore_binary_leaf_bound`,
  `FiniteElement.binev_devore_exact_branching_eq`, `FiniteElement.binev_devore_exact_bisection_eq`,
  `FiniteElement.binev_devore_bisection_sharp_witness`,
  `FiniteElement.binev_devore_branching_one_counterexample`.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Polynomial

/-! ### 1. One-Dimensional Polynomial `H¹ → L²` and `L^∞ → L²` Inverse Inequalities -/

namespace Polynomial
section InverseInequalities

private def polyOfCoeff {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ[X] :=
  ∑ i : Fin (k + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)

private def unitL2QuadForm {k : ℕ} (c : Fin (k + 1) → ℝ) : ℝ :=
  ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), c i * c j / ((i : ℝ) + (j : ℝ) + 1)

private lemma polyOfCoeff_coeff {k : ℕ} (c : Fin (k + 1) → ℝ) (i : Fin (k + 1)) :
    (polyOfCoeff c).coeff (i : ℕ) = c i := by
  rw [polyOfCoeff, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Fin.val_inj.ne.mpr hji.symm])
    (fun h ↦ (h (Finset.mem_univ i)).elim)]
  simp

private lemma polyOfCoeff_of_mem_degreeLE {k : ℕ} {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ k) :
    polyOfCoeff (fun i : Fin (k + 1) ↦ p.coeff i) = p := by
  rw [polyOfCoeff, Fin.sum_univ_eq_sum_range (fun i ↦ Polynomial.C (p.coeff i) * Polynomial.X ^ i)]
  exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le
    (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)))).symm

private lemma affine_pullback_mem_degreeLE {k : ℕ} {a b : ℝ} {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ k) :
    p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X) ∈ Polynomial.degreeLE ℝ k := by
  rw [Polynomial.mem_degreeLE] at hp ⊢
  have hlin : (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (by simp) (by simpa using Polynomial.natDegree_C_mul_X_pow_le (b - a) 1))
  exact Polynomial.degree_le_natDegree.trans (WithBot.coe_le_coe.mpr
    (Polynomial.natDegree_comp_le.trans ((Nat.mul_le_mul_left _ hlin).trans
      (by simpa using Polynomial.natDegree_le_of_degree_le hp))))

private lemma setIntegral_Ioo_unit_polyOfCoeff_sq {k : ℕ} (c : Fin (k + 1) → ℝ) :
    ∫ t in Ioo (0 : ℝ) 1, ((polyOfCoeff c).eval t) ^ 2 = unitL2QuadForm c := by
  have hexp : ∀ t : ℝ, ((polyOfCoeff c).eval t) ^ 2 =
      ∑ i : Fin (k + 1), ∑ j : Fin (k + 1), c i * c j * t ^ ((i : ℕ) + (j : ℕ)) := fun t ↦ by
    rw [polyOfCoeff, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C,
      Polynomial.eval_X, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [pow_add]; ring
  have hint : ∀ i j : Fin (k + 1),
      IntegrableOn (fun t : ℝ ↦ c i * c j * t ^ ((i : ℕ) + (j : ℕ))) (Ioo 0 1) volume := fun _ _ ↦
    (continuous_const.mul (continuous_pow _)).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  rw [integral_congr_ae (ae_of_all _ hexp),
    integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum _ fun j _ ↦ hint i j]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, integral_pow, one_pow,
    zero_pow (Nat.succ_ne_zero _), sub_zero]; push_cast; ring

private lemma exists_unitL2QuadForm_lower_bound (k : ℕ) :
    ∃ m > 0, ∀ c : Fin (k + 1) → ℝ, m * ‖c‖ ^ 2 ≤ unitL2QuadForm c := by
  have hcont : Continuous (unitL2QuadForm (k := k)) := by unfold unitL2QuadForm; fun_prop
  obtain ⟨c₀, hc₀S, hmin⟩ := (isCompact_sphere (0 : Fin (k + 1) → ℝ) 1).exists_isMinOn
    ⟨fun _ ↦ 1, by simp [Pi.norm_def, Finset.sup_const Finset.univ_nonempty]⟩ hcont.continuousOn
  have hpos : 0 < unitL2QuadForm c₀ := by
    rw [← setIntegral_Ioo_unit_polyOfCoeff_sq]; by_contra hle; push Not at hle
    have hct : Continuous (fun t : ℝ ↦ ((polyOfCoeff c₀).eval t) ^ 2) :=
      (continuous_pow 2).comp (polyOfCoeff c₀).differentiable.continuous
    have hae : (fun t : ℝ ↦ ((polyOfCoeff c₀).eval t) ^ 2) =ᵐ[volume.restrict (Ioo 0 1)] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
        (hct.integrableOn_Icc.mono_set Ioo_subset_Icc_self)).mp
        (le_antisymm hle (integral_nonneg fun _ ↦ sq_nonneg _))
    have hpz : polyOfCoeff c₀ = 0 := by
      by_contra hpne; exact (Ioo_infinite (zero_lt_one (α := ℝ)))
        ((polyOfCoeff c₀).roots.toFinset.finite_toSet.subset fun t ht ↦
          Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (sq_eq_zero_iff.mp
            (Measure.eqOn_open_of_ae_eq hae isOpen_Ioo hct.continuousOn continuousOn_const ht))))
    have hc0 : c₀ = 0 := by ext i; rw [← polyOfCoeff_coeff c₀ i, hpz, Polynomial.coeff_zero]; rfl
    simp [hc0] at hc₀S
  refine ⟨unitL2QuadForm c₀, hpos, fun c ↦ ?_⟩
  by_cases hc : c = 0
  · simp [hc, unitL2QuadForm]
  · have hn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hhom : unitL2QuadForm c = ‖c‖ ^ 2 * unitL2QuadForm (‖c‖⁻¹ • c) := by
      simp only [unitL2QuadForm, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by field_simp [hn.ne']
    have hle : unitL2QuadForm c₀ ≤ unitL2QuadForm (‖c‖⁻¹ • c) :=
      hmin (by simp [norm_smul, inv_mul_cancel₀ hn.ne'])
    rw [hhom]; nlinarith [sq_nonneg ‖c‖]

private lemma eval_affine_pullback {a b : ℝ} (p : ℝ[X]) :
    let q := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
    (∀ τ, q.eval τ = p.eval (a + (b - a) * τ)) ∧
    (∀ τ, deriv (fun x ↦ q.eval x) τ = (b - a) * deriv (fun x ↦ p.eval x) (a + (b - a) * τ)) := by
  intro q; have hev : ∀ τ, q.eval τ = p.eval (a + (b - a) * τ) := fun τ ↦ by simp [q]
  refine ⟨hev, fun τ ↦ ?_⟩
  have hcomp := (p.hasDerivAt (a + (b - a) * τ)).comp τ
    (by simpa only [mul_one] using ((hasDerivAt_id' τ).const_mul (b - a)).const_add a)
  rw [show ((fun x ↦ p.eval x) ∘ fun x ↦ a + (b - a) * x) = fun x ↦ q.eval x by
    ext x; exact (hev x).symm] at hcomp
  rw [hcomp.deriv, (p.hasDerivAt _).deriv, mul_comm]

private lemma setIntegral_Ioo_affine_pullback {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    ∫ τ in Ioo (0 : ℝ) 1, f (a + (b - a) * τ) = (b - a)⁻¹ * ∫ t in Ioo a b, f t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le hab.le]
  simpa [add_comm, mul_comm, smul_eq_mul] using
    intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) f (sub_ne_zero.mpr hab.ne') a

private lemma unitL2QuadForm_affine_pullback {k : ℕ} {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ k) :
    let q := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
    unitL2QuadForm (fun i : Fin (k + 1) ↦ q.coeff i) =
      (b - a)⁻¹ * ∫ t in Ioo a b, (p.eval t) ^ 2 := by
  intro q; rw [← setIntegral_Ioo_unit_polyOfCoeff_sq,
    polyOfCoeff_of_mem_degreeLE (affine_pullback_mem_degreeLE hp)]
  simp_rw [(eval_affine_pullback (a := a) (b := b) p).1]
  exact setIntegral_Ioo_affine_pullback hab (fun t ↦ (p.eval t) ^ 2)

/-- **Polynomial `H¹ → L²` inverse inequality** on arbitrary intervals `(a, b)`. -/
theorem exists_setIntegral_Ioo_deriv_sq_le (k : ℕ) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ p ∈ Polynomial.degreeLE ℝ k,
      ∫ t in Ioo a b, (deriv (fun x ↦ p.eval x) t) ^ 2 ≤
        C * (b - a)⁻¹ ^ 2 * ∫ t in Ioo a b, (p.eval t) ^ 2 := by
  obtain ⟨m, hm, hlow⟩ := exists_unitL2QuadForm_lower_bound k
  set C := (((k + 1 : ℝ) * (k : ℝ)) ^ 2 + 1) / m
  refine ⟨C, by positivity, fun {a b} hab p hp ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  set q := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  set c : Fin (k + 1) → ℝ := fun i ↦ q.coeff i
  have hq_eq : polyOfCoeff c = q := polyOfCoeff_of_mem_degreeLE (affine_pullback_mem_degreeLE hp)
  have hderiv_bd : ∀ τ ∈ Ioo (0 : ℝ) 1,
      (deriv (fun x ↦ q.eval x) τ) ^ 2 ≤ ((k + 1 : ℝ) * (k : ℝ)) ^ 2 * ‖c‖ ^ 2 := fun τ hτ ↦ by
    have hdeq : deriv (fun x ↦ q.eval x) τ =
        ∑ i : Fin (k + 1), c i * (i : ℝ) * τ ^ ((i : ℕ) - 1) := by
      rw [← hq_eq, ((polyOfCoeff c).hasDerivAt τ).deriv, polyOfCoeff, map_sum,
        ← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Polynomial.derivative_C_mul_X_pow]; simp [mul_assoc]
    have habs : |deriv (fun x ↦ q.eval x) τ| ≤ (k + 1 : ℝ) * (k : ℝ) * ‖c‖ := by
      rw [hdeq]; refine (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ ((k : ℝ) * ‖c‖) fun i _ ↦ ?_).trans_eq (by simp; ring))
      rw [abs_mul, abs_mul, abs_pow, abs_of_pos hτ.1, Nat.abs_cast]
      refine (mul_le_mul_of_nonneg_left (pow_le_one₀ hτ.1.le hτ.2.le) (by positivity)).trans ?_
      rw [mul_one, mul_comm]; exact mul_le_mul (Nat.cast_le.mpr (Nat.le_of_lt_succ i.isLt))
        (norm_le_pi_norm c i) (abs_nonneg _) (Nat.cast_nonneg _)
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hint_d : IntegrableOn (fun τ ↦ (deriv (fun x ↦ q.eval x) τ) ^ 2) (Ioo 0 1) volume := by
    simp_rw [fun τ ↦ (q.hasDerivAt τ).deriv]
    exact ((continuous_pow 2).comp (Polynomial.derivative
      q).differentiable.continuous).integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hunit : ∫ τ in Ioo (0 : ℝ) 1, (deriv (fun x ↦ q.eval x) τ) ^ 2 ≤ C * unitL2QuadForm c := by
    have h1 := (setIntegral_mono_on hint_d (integrableOn_const (by simp [Real.volume_Ioo]))
      measurableSet_Ioo hderiv_bd).trans_eq (by
        rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo, sub_zero,
          ENNReal.toReal_ofReal zero_le_one, one_mul])
    have hle_C : ((k + 1 : ℝ) * (k : ℝ)) ^ 2 ≤ C * m := by
      dsimp only [C]; rw [div_mul_cancel₀ _ hm.ne']; linarith
    have h2 := hlow c; nlinarith [sq_nonneg ‖c‖, show 0 < C by positivity]
  have hL : ∫ τ in Ioo (0 : ℝ) 1, (deriv (fun x ↦ q.eval x) τ) ^ 2 =
      (b - a) * ∫ t in Ioo a b, (deriv (fun x ↦ p.eval x) t) ^ 2 := by
    have hq_d : ∀ τ, deriv (fun x ↦ q.eval x) τ =
        (b - a) * deriv (fun x ↦ p.eval x) (a + (b - a) * τ) :=
      (eval_affine_pullback (a := a) (b := b) p).2
    simp_rw [hq_d, mul_pow]
    rw [integral_const_mul, setIntegral_Ioo_affine_pullback hab
      (fun t ↦ (deriv (fun x ↦ p.eval x) t) ^ 2)]; field_simp [hba.ne']
  rw [hL, unitL2QuadForm_affine_pullback hab hp] at hunit
  have hmul := mul_le_mul_of_nonneg_left hunit (inv_pos.mpr hba).le
  have hcancel : (b - a)⁻¹ * ((b - a) * ∫ t in Ioo a b, (deriv (fun x ↦ p.eval x) t) ^ 2) =
      ∫ t in Ioo a b, (deriv (fun x ↦ p.eval x) t) ^ 2 := by field_simp [hba.ne']
  nlinarith

/-- **Polynomial `L^∞ → L²` inverse inequality** on arbitrary intervals `(a, b)`. -/
theorem exists_eval_sq_le_setIntegral_Ioo (k : ℕ) :
    ∃ C > 0, ∀ {a b : ℝ}, a < b → ∀ p ∈ Polynomial.degreeLE ℝ k, ∀ t ∈ Icc a b,
      (p.eval t) ^ 2 ≤ C * (b - a)⁻¹ * ∫ s in Ioo a b, (p.eval s) ^ 2 := by
  obtain ⟨m, hm, hlow⟩ := exists_unitL2QuadForm_lower_bound k
  set C := ((k + 1 : ℝ) ^ 2) / m
  refine ⟨C, by positivity, fun {a b} hab p hp t ht ↦ ?_⟩
  have hba : 0 < b - a := sub_pos.mpr hab
  set q := p.comp (Polynomial.C a + Polynomial.C (b - a) * Polynomial.X)
  set c : Fin (k + 1) → ℝ := fun i ↦ q.coeff i
  set τ := (t - a) / (b - a)
  have hτ0 : 0 ≤ τ := div_nonneg (sub_nonneg.mpr ht.1) hba.le
  have hτ1 : τ ≤ 1 := (div_le_one hba).mpr (by linarith [ht.2])
  have hev_t : p.eval t = q.eval τ := by
    rw [(eval_affine_pullback (a := a) (b := b) p).1 τ]; congr 1; dsimp [τ]; field_simp [hba.ne']
    ring
  have habs : |q.eval τ| ≤ (k + 1 : ℝ) * ‖c‖ := by
    rw [← show polyOfCoeff c = q from polyOfCoeff_of_mem_degreeLE (affine_pullback_mem_degreeLE hp),
      polyOfCoeff, ← Polynomial.coe_evalRingHom, map_sum]
    simp only [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ ‖c‖ fun i _ ↦ ?_).trans_eq (by simp))
    rw [abs_mul, abs_pow, abs_of_nonneg hτ0]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ hτ0 hτ1) (abs_nonneg _)).trans
      ((mul_one _).trans_le (norm_le_pi_norm c i))
  have hsq : (p.eval t) ^ 2 ≤ C * (m * ‖c‖ ^ 2) := by
    rw [hev_t, ← mul_assoc, show C * m = (k + 1 : ℝ) ^ 2 by dsimp only [C]; field_simp [hm.ne']]
    simpa [mul_pow, sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2
  have h2 := hlow c; rw [unitL2QuadForm_affine_pullback hab hp] at h2
  nlinarith [show 0 < C by positivity]

end InverseInequalities
end Polynomial

/-! ### 2. One-Dimensional Slobodeckij Energy and Piecewise-Polynomial Inverse Inequalities -/

namespace FiniteElement
section Slobodeckij1D

private lemma intervalIntegrable_of_memLp_Ioo {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo a b))) : IntervalIntegrable f volume a b := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab.le).mpr
    ((integrableOn_Ioc_iff_integrableOn_Ioo).mpr (hf.integrable one_le_two))

private lemma aemeasurable_of_ftc {a b : ℝ} (hab : a < b) {v v' : ℝ → ℝ}
    (hv' : MemLp v' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, v t - v a = ∫ r in a..t, v' r) :
    AEMeasurable v (volume.restrict (Ioo a b)) := by
  have hprim := intervalIntegral.continuousOn_primitive_interval'
    (intervalIntegrable_of_memLp_Ioo hab hv')
    (by rw [uIcc_of_le hab.le]; exact left_mem_Icc.mpr hab.le)
  rw [uIcc_of_le hab.le] at hprim
  have hc : ContinuousOn v (Icc a b) :=
    (continuousOn_const (c := v a) |>.add hprim).congr fun t ht ↦ by
      change v t = v a + ∫ r in a..t, v' r; linarith [hftc t ht]
  exact ((hc.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo).aemeasurable

private lemma ftc_sub_eq_intervalIntegral {a b s t : ℝ} (hab : a < b)
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) {v v' : ℝ → ℝ}
    (hv' : IntervalIntegrable v' volume a b)
    (hftc : ∀ r ∈ Icc a b, v r - v a = ∫ y in a..r, v' y) :
    v t - v s = ∫ r in s..t, v' r := by
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    (hv'.mono_set (uIcc_subset_uIcc left_mem_uIcc (by rwa [uIcc_of_le hab.le])) :
      IntervalIntegrable v' volume a s)
    (hv'.mono_set (uIcc_subset_uIcc (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le])) :
      IntervalIntegrable v' volume s t)
  rw [← hftc s hs, ← hftc t ht] at hadd; linarith

private lemma norm_intervalIntegral_sq_le_local {s t : ℝ} (hst : s ≤ t)
    {v' : ℝ → ℝ} (hv' : MemLp v' 2 (volume.restrict (Ioo s t))) :
    ‖∫ r in s..t, v' r‖ ^ 2 ≤ (t - s) * ∫ r in Ioo s t, ‖v' r‖ ^ 2 := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp
  · have hts : 0 < t - s := sub_pos.mpr hlt
    have hnorm : ‖∫ r in s..t, v' r‖ ≤ ∫ r in Ioo s t, ‖v' r‖ := by
      rw [intervalIntegral.integral_of_le hst, integral_Ioc_eq_integral_Ioo]
      exact norm_integral_le_integral_norm _
    have hvar := MeasureTheory.setIntegral_norm_sub_sq_eq_add (by simp [Real.volume_Ioo])
      hv'.norm (0 : ℝ)
    simp only [sub_zero, setAverage_eq, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal hts.le, Real.norm_eq_abs, sq_abs, mul_pow] at hvar
    have hle : (t - s) * ((t - s)⁻¹ ^ 2 * (∫ r in Ioo s t, |v' r|) ^ 2) ≤
        ∫ r in Ioo s t, (v' r) ^ 2 := by
      rw [hvar]; exact le_add_of_nonneg_left (integral_nonneg fun _ ↦ sq_nonneg _)
    refine (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans ?_
    simp only [Real.norm_eq_abs, sq_abs]
    have := mul_le_mul_of_nonneg_left hle hts.le
    have : (t - s) * ((t - s) * ((t - s)⁻¹ ^ 2 * (∫ r in Ioo s t, |v' r|) ^ 2)) =
        (∫ r in Ioo s t, |v' r|) ^ 2 := by field_simp [hts.ne']
    linarith

/-- The one-dimensional Gagliardo–Slobodeckij `H^s(a, b)` seminorm squared:
`∫⁻ t in (a, b), ∫⁻ u in (a, b), ‖v t - v u‖ₑ ^ 2 / ENNReal.ofReal (|t - u| ^ (1 + 2 * s))`. -/
def slobodeckijEnergy1D (s a b : ℝ) (v : ℝ → ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, ‖v t - v u‖ₑ ^ 2 / ENNReal.ofReal (|t - u| ^ (1 + 2 * s))

/-- Definitional unfolding of `slobodeckijEnergy1D`. -/
theorem slobodeckijEnergy1D_def (s a b : ℝ) (v : ℝ → ℝ) :
    slobodeckijEnergy1D s a b v =
      ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b,
        ‖v t - v u‖ₑ ^ 2 / ENNReal.ofReal (|t - u| ^ (1 + 2 * s)) := rfl

/-- Constant functions have zero `H^s` Slobodeckij energy. -/
@[simp]
theorem slobodeckijEnergy1D_const (s a b c : ℝ) :
    slobodeckijEnergy1D s a b (fun _ ↦ c) = 0 := by simp [slobodeckijEnergy1D]

/-- At `s = 1 / 2`, `slobodeckijEnergy1D` has denominator `ENNReal.ofReal ((t - u) ^ 2)`. -/
theorem slobodeckijEnergy1D_half (a b : ℝ) (v : ℝ → ℝ) :
    slobodeckijEnergy1D (1 / 2) a b v =
      ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, ‖v t - v u‖ₑ ^ 2 / ENNReal.ofReal ((t - u) ^ 2) := by
  simp only [slobodeckijEnergy1D, show (1 : ℝ) + 2 * (1 / 2 : ℝ) = (2 : ℕ) by norm_num,
    Real.rpow_natCast, sq_abs]

/-- Monotonicity of `slobodeckijEnergy1D` with respect to interval inclusion. -/
theorem slobodeckijEnergy1D_mono {s a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) (v : ℝ → ℝ) :
    slobodeckijEnergy1D s a₁ b₁ v ≤ slobodeckijEnergy1D s a₂ b₂ v :=
  (lintegral_mono fun _ ↦ lintegral_mono_set (Ioo_subset_Ioo ha hb)).trans
    (lintegral_mono_set (Ioo_subset_Ioo ha hb))

private lemma pairwiseDisjoint_Ioo_of_strictMono {m : ℕ} {x : Fin (m + 1) → ℝ} (hx : StrictMono x) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m)))
      (fun i : Fin m ↦ Ioo (x i.castSucc) (x i.succ)) := by
  intro i _ j _ hij; rw [Function.onFun, Set.disjoint_left]; intro t hi hj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · linarith [hi.2, hj.1, hx.monotone (Fin.succ_le_castSucc_iff.mpr hlt)]
  · linarith [hj.2, hi.1, hx.monotone (Fin.succ_le_castSucc_iff.mpr hgt)]

/-- Superadditivity of `slobodeckijEnergy1D` over the subintervals of a strictly increasing grid. -/
theorem sum_slobodeckijEnergy1D_le_of_strictMono {m : ℕ} {x : Fin (m + 1) → ℝ}
    (hx : StrictMono x) (s : ℝ) (v : ℝ → ℝ) :
    ∑ i : Fin m, slobodeckijEnergy1D s (x i.castSucc) (x i.succ) v ≤
      slobodeckijEnergy1D s (x 0) (x (Fin.last m)) v := by
  have hsub : ∀ i : Fin m, Ioo (x i.castSucc) (x i.succ) ⊆ Ioo (x 0) (x (Fin.last m)) := fun i ↦
    Ioo_subset_Ioo (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  refine (Finset.sum_le_sum fun i _ ↦ lintegral_mono fun _ ↦ lintegral_mono_set (hsub i)).trans ?_
  rw [← lintegral_biUnion_finset (pairwiseDisjoint_Ioo_of_strictMono hx)
    (fun _ _ ↦ measurableSet_Ioo)]
  exact lintegral_mono_set (iUnion₂_subset fun i _ ↦ hsub i)

private lemma lintegral_lintegral_split_set {μ : Measure ℝ} [SFinite μ] {S : Set (ℝ × ℝ)}
    (hS : MeasurableSet S) {F : ℝ × ℝ → ℝ≥0∞} (hF : AEMeasurable F (μ.prod μ)) :
    ∫⁻ t, ∫⁻ u, F (t, u) ∂μ ∂μ =
      (∫⁻ t, ∫⁻ u, S.indicator F (t, u) ∂μ ∂μ) + (∫⁻ t, ∫⁻ u, Sᶜ.indicator F (t, u) ∂μ ∂μ) := by
  rw [← lintegral_prod F hF, ← lintegral_prod _ (hF.indicator hS),
    ← lintegral_prod _ (hF.indicator hS.compl), ← lintegral_add_left' (hF.indicator hS)]
  exact lintegral_congr fun p ↦ by by_cases h : p ∈ S <;> simp [h]

private lemma lintegral_far_kernel {δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s) (t : ℝ) :
    ∫⁻ u : ℝ, {r : ℝ | δ ≤ |r|}.indicator
      (fun r ↦ ENNReal.ofReal (|r| ^ (-(1 + 2 * s)))) (t - u) ≤
      ENNReal.ofReal (δ ^ (-2 * s) / s) := by
  set p := -(1 + 2 * s)
  rw [lintegral_sub_left_eq_self (fun r ↦ {r : ℝ | δ ≤ |r|}.indicator
    (fun r ↦ ENNReal.ofReal (|r| ^ p)) r) t,
    lintegral_indicator (measurableSet_le measurable_const continuous_abs.measurable)]
  have hsub : {r : ℝ | δ ≤ |r|} ⊆ Ici δ ∪ Iic (-δ) := fun r hr ↦ by
    rcases le_total 0 r with h | h
    · exact Or.inl (by simpa [abs_of_nonneg h] using hr)
    · exact Or.inr (by change δ ≤ |r| at hr; rw [abs_of_nonpos h] at hr; change r ≤ -δ; linarith)
  have hneg : ∫⁻ r in Iio (-δ), ENNReal.ofReal (|r| ^ p) =
      ∫⁻ r in Ioi δ, ENNReal.ofReal (r ^ p) := by
    rw [← lintegral_indicator measurableSet_Iio, ← lintegral_indicator measurableSet_Ioi,
      ← lintegral_neg_eq_self (fun r ↦ (Ioi δ).indicator (fun x ↦ ENNReal.ofReal (x ^ p)) r)]
    exact lintegral_congr fun r ↦ by
      by_cases hr : r < -δ
      · simp [hr, show δ < -r by linarith, abs_of_neg (by linarith : r < 0)]
      · simp [hr, show ¬ δ < -r by linarith]
  have hIoi : ∫⁻ r in Ioi δ, ENNReal.ofReal (r ^ p) = ENNReal.ofReal (δ ^ (-2 * s) / (2 * s)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_Ioi_rpow_of_lt (by dsimp [p]; linarith) hδ)
      ((ae_restrict_mem measurableSet_Ioi).mono fun r hr ↦ Real.rpow_nonneg (hδ.trans hr).le _),
      integral_Ioi_rpow_of_lt (by dsimp [p]; linarith) hδ,
      show p + 1 = -2 * s by dsimp only [p]; ring]
    congr 1; field_simp [hs.ne']
  refine ((lintegral_mono_set hsub).trans (lintegral_union_le _ _ _)).trans_eq ?_
  rw [setLIntegral_congr Ioi_ae_eq_Ici.symm, setLIntegral_congr Iio_ae_eq_Iic.symm,
    setLIntegral_congr_fun measurableSet_Ioi (fun r hr ↦ by rw [abs_of_pos (hδ.trans hr)]),
    hneg, hIoi, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1; ring

private lemma lintegral_far_slobodeckij_le {a b δ s : ℝ} (hδ : 0 < δ) (hs : 0 < s)
    {v : ℝ → ℝ} (hv : AEMeasurable v (volume.restrict (Ioo a b))) :
    ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, {q : ℝ × ℝ | |q.1 - q.2| < δ}ᶜ.indicator
      (fun q ↦ ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal (|q.1 - q.2| ^ (1 + 2 * s))) (t, u) ≤
      ENNReal.ofReal (4 / s * δ ^ (-2 * s)) * ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
  let K : ℝ → ℝ → ℝ≥0∞ :=
    fun t u ↦ {r : ℝ | δ ≤ |r|}.indicator (fun r ↦ ENNReal.ofReal (|r| ^ (-(1 + 2 * s)))) (t - u)
  have hK : Measurable (Function.uncurry K) :=
    (((continuous_abs.measurable.pow_const _).ennreal_ofReal).indicator
      (measurableSet_le measurable_const continuous_abs.measurable)).comp
      (measurable_fst.sub measurable_snd)
  have hpt : ∀ t u : ℝ, {q : ℝ × ℝ | |q.1 - q.2| < δ}ᶜ.indicator
        (fun q ↦ ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal (|q.1 - q.2| ^ (1 + 2 * s))) (t, u) ≤
      2 * ‖v t‖ₑ ^ 2 * K t u + 2 * ‖v u‖ₑ ^ 2 * K t u := fun t u ↦ by
    by_cases h : δ ≤ |t - u|
    · simp only [K, indicator_of_mem (show (t, u) ∈ {q : ℝ × ℝ | |q.1 - q.2| < δ}ᶜ from
        not_lt.mpr h), indicator_of_mem (show t - u ∈ {r : ℝ | δ ≤ |r|} from h)]
      have hpos : 0 < |t - u| := hδ.trans_le h
      rw [ENNReal.div_eq_inv_mul, mul_comm, Real.rpow_neg hpos.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hpos _), ← add_mul]; gcongr
      have hle := ENNReal.ofReal_le_ofReal (show |v t - v u| ^ 2 ≤ 2 * |v t| ^ 2 + 2 * |v u| ^ 2 by
        simp only [sq_abs]; nlinarith [sq_nonneg (v t + v u)])
      rwa [ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
        ENNReal.ofReal_pow (abs_nonneg _), ENNReal.ofReal_pow (abs_nonneg _),
        ← Real.eNorm_eq_ofReal_abs, ← Real.eNorm_eq_ofReal_abs, ← Real.eNorm_eq_ofReal_abs] at hle
    · rw [indicator_of_notMem (show (t, u) ∉ {q : ℝ × ℝ | |q.1 - q.2| < δ}ᶜ from
        not_not.mpr (not_le.mp h))]; exact zero_le
  have hterm1 : ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, 2 * ‖v t‖ₑ ^ 2 * K t u ≤
      ENNReal.ofReal (2 / s * δ ^ (-2 * s)) * ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [lintegral_const_mul' _ _
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.pow_ne_top eNorm_ne_top))]
    refine (mul_le_mul_right ((setLIntegral_le_lintegral _ _).trans
      (lintegral_far_kernel hδ hs t)) _).trans_eq ?_
    rw [show ENNReal.ofReal (2 / s * δ ^ (-2 * s)) = 2 * ENNReal.ofReal (δ ^ (-2 * s) / s) by
      rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul zero_le_two]; congr 1; ring]; ring
  let μ := volume.restrict (Ioo a b)
  have hm1 : AEMeasurable (fun q : ℝ × ℝ ↦ 2 * ‖v q.1‖ₑ ^ 2 * K q.1 q.2) (μ.prod μ) :=
    (aemeasurable_const.mul (hv.comp_fst.eNorm.pow_const 2)).mul hK.aemeasurable
  have hm2 : AEMeasurable (fun q : ℝ × ℝ ↦ 2 * ‖v q.2‖ₑ ^ 2 * K q.1 q.2) (μ.prod μ) :=
    (aemeasurable_const.mul (hv.comp_snd.eNorm.pow_const 2)).mul hK.aemeasurable
  have hterm2 : ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, 2 * ‖v u‖ₑ ^ 2 * K t u ≤
      ENNReal.ofReal (2 / s * δ ^ (-2 * s)) * ∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2 := by
    rw [lintegral_lintegral_swap hm2]
    simpa only [show ∀ u t : ℝ, K t u = K u t from fun u t ↦ by
      simp only [K, Set.indicator_apply, Set.mem_ofPred_eq, abs_sub_comm]] using hterm1
  refine (lintegral_mono fun t ↦ lintegral_mono (hpt t)).trans ?_
  rw [← lintegral_prod (fun q : ℝ × ℝ ↦ 2 * ‖v q.1‖ₑ ^ 2 * K q.1 q.2 +
      2 * ‖v q.2‖ₑ ^ 2 * K q.1 q.2) (hm1.add hm2),
    lintegral_add_left' hm1, lintegral_prod _ hm1, lintegral_prod _ hm2]
  exact (add_le_add hterm1 hterm2).trans_eq (by
    rw [← add_mul, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 2; ring)

private lemma lintegral_near_kernel {δ s : ℝ} (hδ : 0 < δ) (hs1 : s < 1) (r : ℝ) :
    ∫⁻ u : ℝ, ∫⁻ t : ℝ, {q : ℝ × ℝ | q.2 < r ∧ r < q.1 ∧ q.1 - q.2 < δ}.indicator
      (fun q ↦ ENNReal.ofReal ((q.1 - q.2) ^ (-2 * s))) (t, u) =
      ENNReal.ofReal (δ ^ (2 - 2 * s) / (2 - 2 * s)) := by
  let W : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | q.2 < r ∧ r < q.1 ∧ q.1 - q.2 < δ}.indicator
    (fun q ↦ ENNReal.ofReal ((q.1 - q.2) ^ (-2 * s)))
  let F : ℝ → ℝ → ℝ≥0∞ := fun β w ↦
    {q : ℝ × ℝ | w ∈ Ioo 0 δ ∧ q.1 ∈ Ioo 0 q.2}.indicator
      (fun q ↦ ENNReal.ofReal (q.2 ^ (-2 * s))) (β, w)
  have htr : ∫⁻ u, ∫⁻ t, W (t, u) = ∫⁻ β, ∫⁻ w, F β w := by
    rw [← lintegral_sub_left_eq_self (fun u ↦ ∫⁻ t, W (t, u)) r]
    refine lintegral_congr fun β ↦ ?_
    rw [← lintegral_add_right_eq_self (fun t ↦ W (t, r - β)) (r - β)]
    refine lintegral_congr fun w ↦ ?_
    have heq : (w + (r - β), r - β) ∈ {q : ℝ × ℝ | q.2 < r ∧ r < q.1 ∧ q.1 - q.2 < δ} ↔
        (β, w) ∈ {q : ℝ × ℝ | w ∈ Ioo 0 δ ∧ q.1 ∈ Ioo 0 q.2} :=
      ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        fun ⟨⟨_, hw2⟩, ⟨hβ1, hβ2⟩⟩ ↦ ⟨by linarith, by linarith, by linarith⟩⟩
    by_cases h : (β, w) ∈ {q : ℝ × ℝ | w ∈ Ioo 0 δ ∧ q.1 ∈ Ioo 0 q.2}
    · rw [show W (w + (r - β), r - β) = _ from indicator_of_mem (heq.mpr h) _,
        show F β w = _ from indicator_of_mem h _]; ring_nf
    · rw [show W (w + (r - β), r - β) = 0 from indicator_of_notMem (mt heq.mp h) _,
        show F β w = 0 from indicator_of_notMem h _]
  have hF : AEMeasurable (Function.uncurry F) (volume.prod volume) :=
    (((measurable_snd.pow_const _).ennreal_ofReal).indicator
      ((measurableSet_Ioo.preimage measurable_snd).inter ((measurableSet_lt measurable_const
        measurable_fst).inter (measurableSet_lt measurable_fst measurable_snd)))).aemeasurable
  have hswap : ∀ w, ∫⁻ β, F β w =
      (Ioo 0 δ).indicator (fun w ↦ ENNReal.ofReal (w ^ (1 - 2 * s))) w :=
    fun w ↦ by
      by_cases hw : w ∈ Ioo 0 δ
      · rw [indicator_of_mem hw, show (fun β ↦ F β w) =
            (Ioo 0 w).indicator (fun _ ↦ ENNReal.ofReal (w ^ (-2 * s))) from funext fun β ↦ by
              by_cases hβ : β ∈ Ioo 0 w
              · rw [indicator_of_mem hβ]
                exact indicator_of_mem (show (β, w) ∈ {q : ℝ × ℝ | w ∈ Ioo 0 δ ∧ q.1 ∈ Ioo 0 q.2}
                  from ⟨hw, hβ⟩) _
              · rw [indicator_of_notMem hβ]
                exact indicator_of_notMem
                  (show (β, w) ∉ {q : ℝ × ℝ | w ∈ Ioo 0 δ ∧ q.1 ∈ Ioo 0 q.2} from fun h ↦ hβ h.2) _,
          lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
          ← ENNReal.ofReal_mul (Real.rpow_nonneg hw.1.le _), mul_comm,
          show w * w ^ (-2 * s) = w ^ (1 - 2 * s) by
            rw [show (1 : ℝ) - 2 * s = 1 + (-2 * s) by ring, Real.rpow_add hw.1, Real.rpow_one]]
      · rw [indicator_of_notMem hw, show (fun β ↦ F β w) = fun _ ↦ 0 from funext fun β ↦
            indicator_of_notMem
              (show (β, w) ∉ {q : ℝ × ℝ | w ∈ Ioo 0 δ ∧ q.1 ∈ Ioo 0 q.2} from fun h ↦ hw h.1) _,
          lintegral_zero]
  have hint : IntegrableOn (fun w : ℝ ↦ w ^ (1 - 2 * s)) (Ioo 0 δ) volume :=
    (integrableOn_Ioc_iff_integrableOn_Ioo).mp ((intervalIntegrable_iff_integrableOn_Ioc_of_le
      hδ.le).mp (intervalIntegral.intervalIntegrable_rpow' (by linarith)))
  change ∫⁻ u, ∫⁻ t, W (t, u) = _
  rw [htr, lintegral_lintegral_swap hF, lintegral_congr hswap,
    lintegral_indicator measurableSet_Ioo, ← ofReal_integral_eq_lintegral_ofReal hint
      ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ Real.rpow_nonneg hr.1.le _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hδ.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]
  congr 1; ring_nf

private lemma lintegral_near_slobodeckij_half_le {a b δ s : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hs1 : s < 1) {v v' : ℝ → ℝ} (hv' : MemLp v' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, v t - v a = ∫ r in a..t, v' r) :
    ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, {q : ℝ × ℝ | q.2 < q.1 ∧ q.1 - q.2 < δ}.indicator
      (fun q ↦ ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal ((q.1 - q.2) ^ (1 + 2 * s))) (t, u) ≤
      ENNReal.ofReal (δ ^ (2 - 2 * s) / (2 - 2 * s)) * ∫⁻ r in Ioo a b, ‖v' r‖ₑ ^ 2 := by
  have hv'_int := intervalIntegrable_of_memLp_Ioo hab hv'
  let μ := volume.restrict (Ioo a b)
  let W : ℝ → ℝ × ℝ → ℝ≥0∞ := fun r ↦ {q : ℝ × ℝ | q.2 < r ∧ r < q.1 ∧ q.1 - q.2 < δ}.indicator
    (fun q ↦ ENNReal.ofReal ((q.1 - q.2) ^ (-2 * s)))
  let H : (ℝ × ℝ) × ℝ → ℝ≥0∞ := fun p ↦ W p.2 p.1 * ‖v' p.2‖ₑ ^ 2
  have hW_meas : ∀ r, Measurable (W r) := fun r ↦
    (((measurable_fst.sub measurable_snd).pow_const _).ennreal_ofReal).indicator
      ((measurableSet_lt measurable_snd measurable_const).inter
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const)))
  have hπ1 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.1 := measurable_fst.comp measurable_fst
  have hπ2 : Measurable fun p : (ℝ × ℝ) × ℝ ↦ p.1.2 := measurable_snd.comp measurable_fst
  have hH_meas : AEMeasurable H ((μ.prod μ).prod μ) :=
    ((((hπ1.sub hπ2).pow_const _).ennreal_ofReal).indicator
      ((measurableSet_lt hπ2 measurable_snd).inter ((measurableSet_lt measurable_snd hπ1).inter
        (measurableSet_lt (hπ1.sub hπ2) measurable_const)))).aemeasurable.mul
      (hv'.aestronglyMeasurable.aemeasurable.comp_snd.eNorm.pow_const 2)
  have hpt : ∀ t ∈ Ioo a b, ∀ u ∈ Ioo a b, {q : ℝ × ℝ | q.2 < q.1 ∧ q.1 - q.2 < δ}.indicator
        (fun q ↦ ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal ((q.1 - q.2) ^ (1 + 2 * s))) (t, u) ≤
      ∫⁻ r in Ioo a b, H ((t, u), r) := fun t ht u hu ↦ by
    by_cases h : u < t ∧ t - u < δ
    · rw [indicator_of_mem (show (t, u) ∈ {q : ℝ × ℝ | q.2 < q.1 ∧ q.1 - q.2 < δ} from h)]
      have htu : 0 < t - u := sub_pos.mpr h.1
      have hsub : Ioo u t ⊆ Ioo a b := Ioo_subset_Ioo hu.1.le ht.2.le
      have hcs := norm_intervalIntegral_sq_le_local h.1.le
        (hv'.mono_measure (Measure.restrict_mono hsub le_rfl))
      rw [← ftc_sub_eq_intervalIntegral hab (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self ht)
        hv'_int hftc] at hcs
      have hle := ENNReal.ofReal_le_ofReal hcs
      rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ENNReal.ofReal_mul htu.le,
        ofReal_integral_eq_lintegral_ofReal
          (hv'.mono_measure (Measure.restrict_mono hsub le_rfl)).norm.integrable_sq
          (ae_of_all _ fun _ ↦ sq_nonneg _),
        show ∫⁻ r in Ioo u t, ENNReal.ofReal (‖v' r‖ ^ 2) = ∫⁻ r in Ioo u t, ‖v' r‖ₑ ^ 2 from
          lintegral_congr fun r ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]] at hle
      refine (ENNReal.div_le_div_right hle _).trans_eq ?_
      rw [ENNReal.div_eq_inv_mul, ← mul_assoc, mul_comm _ (ENNReal.ofReal (t - u)),
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos htu _), ← Real.rpow_neg htu.le,
        ← ENNReal.ofReal_mul htu.le,
        show (t - u) * (t - u) ^ (-(1 + 2 * s)) = (t - u) ^ (-2 * s) by
          rw [show -(1 + 2 * s) = (-2 * s) - 1 by ring, Real.rpow_sub htu, Real.rpow_one]
          field_simp [htu.ne'],
        show (fun r ↦ H ((t, u), r)) =
            (Ioo u t).indicator (fun r ↦ ENNReal.ofReal ((t - u) ^ (-2 * s)) * ‖v' r‖ₑ ^ 2) from
          funext fun r ↦ by
            by_cases hr : r ∈ Ioo u t
            · simp [H, W, hr, hr.1, hr.2, h.2]
            · simp [H, W, hr, show ¬ (u < r ∧ r < t ∧ t - u < δ) from fun hx ↦ hr ⟨hx.1, hx.2.1⟩],
        lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_left.mpr hsub, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    · rw [indicator_of_notMem (show (t, u) ∉ {q : ℝ × ℝ | q.2 < q.1 ∧ q.1 - q.2 < δ} from h)]
      exact zero_le
  calc _ ≤ ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, ∫⁻ r in Ioo a b, H ((t, u), r) :=
        setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun t ht ↦
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun u hu ↦ hpt t ht u hu))
    _ = ∫⁻ r, ∫⁻ q, H (q, r) ∂(μ.prod μ) ∂μ := by
        rw [← lintegral_prod _ hH_meas.lintegral_prod_right', lintegral_lintegral_swap hH_meas]
    _ ≤ ENNReal.ofReal (δ ^ (2 - 2 * s) / (2 - 2 * s)) * ∫⁻ r in Ioo a b, ‖v' r‖ₑ ^ 2 := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono fun r ↦ ?_
        dsimp only [H]; rw [lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top),
          ← lintegral_near_kernel hδ hs1 r]
        exact mul_le_mul_left ((lintegral_mono' (Measure.prod_mono Measure.restrict_le_self
          Measure.restrict_le_self) le_rfl).trans_eq
          (lintegral_prod_symm (W r) (hW_meas r).aemeasurable)) _

private lemma lintegral_near_slobodeckij_le {a b δ s : ℝ} (hab : a < b) (hδ : 0 < δ) (hs1 : s < 1)
    {v v' : ℝ → ℝ} (hv' : MemLp v' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, v t - v a = ∫ r in a..t, v' r) :
    ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, {q : ℝ × ℝ | |q.1 - q.2| < δ}.indicator
      (fun q ↦ ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal (|q.1 - q.2| ^ (1 + 2 * s))) (t, u) ≤
      ENNReal.ofReal (δ ^ (2 - 2 * s) / (1 - s)) * ∫⁻ r in Ioo a b, ‖v' r‖ₑ ^ 2 := by
  let μ := volume.restrict (Ioo a b)
  have hv_ae := aemeasurable_of_ftc hab hv' hftc
  let G : ℝ × ℝ → ℝ≥0∞ := {q : ℝ × ℝ | q.2 < q.1 ∧ q.1 - q.2 < δ}.indicator
    (fun q ↦ ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal ((q.1 - q.2) ^ (1 + 2 * s)))
  have hG : AEMeasurable G (μ.prod μ) :=
    (((hv_ae.comp_fst.sub hv_ae.comp_snd).eNorm.pow_const 2).div
      (((measurable_fst.sub measurable_snd).pow_const _).ennreal_ofReal.aemeasurable)).indicator
      ((measurableSet_lt measurable_snd measurable_fst).inter
        (measurableSet_lt (measurable_fst.sub measurable_snd) measurable_const))
  have hG' : AEMeasurable (fun q : ℝ × ℝ ↦ G (q.2, q.1)) (μ.prod μ) :=
    hG.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := μ)).quasiMeasurePreserving
  have hhalf := lintegral_near_slobodeckij_half_le hab hδ hs1 hv' hftc
  calc _ ≤ ∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, (G (t, u) + G (u, t)) :=
        lintegral_mono fun t ↦ lintegral_mono fun u ↦ by
          by_cases h : |t - u| < δ
          · rw [indicator_of_mem (show (t, u) ∈ {q : ℝ × ℝ | |q.1 - q.2| < δ} from h)]
            rcases lt_trichotomy u t with hut | rfl | htu
            · have hp : 0 < t - u := sub_pos.mpr hut
              simp [G, hut, by rwa [abs_of_pos hp] at h, abs_of_pos hp]
            · simp
            · have hp : 0 < u - t := sub_pos.mpr htu
              have hlt : u - t < δ := by rwa [abs_sub_comm, abs_of_pos hp] at h
              rw [abs_sub_comm, abs_of_pos hp, eNorm_sub_rev]
              exact le_add_left (by simp [G, htu, hlt])
          · rw [indicator_of_notMem (show (t, u) ∉ {q : ℝ × ℝ | |q.1 - q.2| < δ} from h)]
            exact zero_le
    _ = (∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, G (t, u)) +
          (∫⁻ t in Ioo a b, ∫⁻ u in Ioo a b, G (t, u)) := by
        rw [← lintegral_prod (fun q : ℝ × ℝ ↦ G q + G (q.2, q.1)) (hG.add hG'),
          lintegral_add_left' hG, lintegral_prod G hG, lintegral_prod _ hG',
          lintegral_lintegral_swap (f := fun t u ↦ G (u, t)) hG']
    _ ≤ ENNReal.ofReal (δ ^ (2 - 2 * s) / (1 - s)) * ∫⁻ r in Ioo a b, ‖v' r‖ₑ ^ 2 := by
        refine (add_le_add hhalf hhalf).trans_eq ?_
        rw [← add_mul, ← ENNReal.ofReal_add (div_nonneg (Real.rpow_nonneg hδ.le _) (by linarith))
          (div_nonneg (Real.rpow_nonneg hδ.le _) (by linarith))]
        congr 2; have : 1 - s ≠ 0 := by linarith
        have : 2 - 2 * s ≠ 0 := by linarith
        field_simp; ring

private lemma aemeasurable_slobodeckij_kernel {a b s : ℝ} {v : ℝ → ℝ}
    (hv : AEMeasurable v (volume.restrict (Ioo a b))) :
    AEMeasurable (fun q : ℝ × ℝ ↦
      ‖v q.1 - v q.2‖ₑ ^ 2 / ENNReal.ofReal (|q.1 - q.2| ^ (1 + 2 * s)))
      ((volume.restrict (Ioo a b)).prod (volume.restrict (Ioo a b))) :=
  ((hv.comp_fst.sub hv.comp_snd).eNorm.pow_const 2).div
    (((continuous_abs.measurable.comp (measurable_fst.sub measurable_snd)).pow_const
      _).ennreal_ofReal.aemeasurable)

/-- **One-dimensional Gagliardo–Slobodeckij `H^s` interpolation** (`0 < s < 1`, `δ > 0`):
`[v]_{H^s(a,b)}^2 ≤ (4 / s) δ^{-2s} ‖v‖_{L²}^2 + (1 / (1 - s)) δ^{2 - 2s} ‖v'‖_{L²}^2`. -/
theorem slobodeckijEnergy1D_le_of_ftc {a b δ s : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hs0 : 0 < s) (hs1 : s < 1) {v v' : ℝ → ℝ}
    (hv' : MemLp v' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, v t - v a = ∫ r in a..t, v' r) :
    slobodeckijEnergy1D s a b v ≤
      ENNReal.ofReal (4 / s * δ ^ (-2 * s)) * (∫⁻ t in Ioo a b, ‖v t‖ₑ ^ 2) +
      ENNReal.ofReal (δ ^ (2 - 2 * s) / (1 - s)) * ∫⁻ r in Ioo a b, ‖v' r‖ₑ ^ 2 := by
  have hv_ae := aemeasurable_of_ftc hab hv' hftc
  rw [slobodeckijEnergy1D, lintegral_lintegral_split_set (S := {q : ℝ × ℝ | |q.1 - q.2| < δ})
    (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const) (aemeasurable_slobodeckij_kernel hv_ae), add_comm]
  exact add_le_add (lintegral_far_slobodeckij_le hδ hs0 hv_ae)
    (lintegral_near_slobodeckij_le hab hδ hs1 hv' hftc)

/-- **One-dimensional `H^{1/2 + ς}` interpolation** (`0 < ς < 1 / 2`, `δ > 0`):
`[v]_{H^{1/2 + ς}}^2 ≤ δ^{-2 ς} [v]_{H^{1/2}}^2 + (2 / (1 - 2 ς)) δ^{1 - 2 ς} ‖v'‖_{L²}^2`. -/
theorem slobodeckijEnergy1D_half_add_le_of_ftc {a b δ ς : ℝ} (hab : a < b) (hδ : 0 < δ)
    (hς0 : 0 < ς) (hς1 : ς < 1 / 2) {v v' : ℝ → ℝ}
    (hv' : MemLp v' 2 (volume.restrict (Ioo a b)))
    (hftc : ∀ t ∈ Icc a b, v t - v a = ∫ r in a..t, v' r) :
    slobodeckijEnergy1D (1 / 2 + ς) a b v ≤
      ENNReal.ofReal (δ ^ (-2 * ς)) * slobodeckijEnergy1D (1 / 2) a b v +
      ENNReal.ofReal (2 / (1 - 2 * ς) * δ ^ (1 - 2 * ς)) * ∫⁻ r in Ioo a b, ‖v' r‖ₑ ^ 2 := by
  rw [slobodeckijEnergy1D, lintegral_lintegral_split_set (S := {q : ℝ × ℝ | |q.1 - q.2| < δ})
    (measurableSet_lt (continuous_abs.measurable.comp (measurable_fst.sub measurable_snd))
      measurable_const) (aemeasurable_slobodeckij_kernel (aemeasurable_of_ftc hab hv' hftc)),
    add_comm]
  refine add_le_add ?_ ?_
  · rw [slobodeckijEnergy1D_half, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_mono fun t ↦ ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]; refine lintegral_mono fun u ↦ ?_
    by_cases h : δ ≤ |t - u|
    · rw [indicator_of_mem (show (t, u) ∈ {q : ℝ × ℝ | |q.1 - q.2| < δ}ᶜ from not_lt.mpr h)]
      have hpos : 0 < |t - u| := hδ.trans_le h
      have hge : δ ^ (2 * ς) ≤ |t - u| ^ (2 * ς) := Real.rpow_le_rpow hδ.le h (by linarith)
      rw [show |t - u| ^ (1 + 2 * (1 / 2 + ς)) = (t - u) ^ 2 * |t - u| ^ (2 * ς) by
          rw [show (1 : ℝ) + 2 * (1 / 2 + ς) = (2 : ℕ) + 2 * ς by ring,
            Real.rpow_add hpos, Real.rpow_natCast, sq_abs],
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul,
        ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr (by rw [← sq_abs]; positivity)).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_comm (ENNReal.ofReal ((t - u) ^ 2))⁻¹, mul_assoc,
        show (-2 : ℝ) * ς = -(2 * ς) by ring, Real.rpow_neg hδ.le,
        ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hδ _)]
      gcongr
    · rw [indicator_of_notMem (show (t, u) ∉ {q : ℝ × ℝ | |q.1 - q.2| < δ}ᶜ from
        not_not.mpr (not_le.mp h))]; exact zero_le
  · have hnear := lintegral_near_slobodeckij_le (s := 1 / 2 + ς) hab hδ (by linarith) hv' hftc
    have hne : 1 - 2 * ς ≠ 0 := by linarith
    rwa [show δ ^ (2 - 2 * (1 / 2 + ς)) / (1 - (1 / 2 + ς)) = 2 / (1 - 2 * ς) * δ ^ (1 - 2 * ς) by
      rw [show (2 : ℝ) - 2 * (1 / 2 + ς) = 1 - 2 * ς by ring,
        show (1 : ℝ) - (1 / 2 + ς) = (1 - 2 * ς) / 2 by ring]; field_simp [hne]] at hnear

private lemma memLp_poly_Ioo (p : ℝ[X]) (a b : ℝ) :
    MemLp (fun t ↦ p.eval t) 2 (volume.restrict (Ioo a b)) := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨M, hM⟩ :=
    isCompact_Icc.exists_bound_of_continuousOn p.differentiable.continuous.continuousOn
  exact MemLp.of_bound p.differentiable.continuous.aestronglyMeasurable M
    ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM t (Ioo_subset_Icc_self ht))

private lemma exists_grid_cell_of_mem_Icc {m : ℕ} (hm : 0 < m) :
    ∀ {x : Fin (m + 1) → ℝ}, StrictMono x → ∀ {t : ℝ}, t ∈ Icc (x 0) (x (Fin.last m)) →
      ∃ i : Fin m, t ∈ Icc (x i.castSucc) (x i.succ) := by
  induction m with
  | zero => exact absurd hm (lt_irrefl 0)
  | succ m ih =>
    intro x hx t ht; by_cases h1 : t ≤ x ⟨1, Nat.succ_lt_succ (Nat.succ_pos m)⟩
    · exact ⟨0, ht.1, h1⟩
    · rcases m with _ | m'
      · exact absurd ht.2 (not_le.mpr (lt_of_not_ge h1))
      · obtain ⟨i, hi⟩ := ih (Nat.succ_pos m')
          (fun a b hab ↦ hx (Fin.succ_lt_succ_iff.mpr hab)) ⟨le_of_not_ge h1, ht.2⟩
        exact ⟨i.succ, hi⟩

private lemma lintegral_enorm_sq_eq_ofReal_sum_cells {m : ℕ} (hm : 0 < m)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) {f : ℝ → ℝ} {q : Fin m → ℝ[X]}
    (hf : ∀ i : Fin m, ∀ t ∈ Ioo (x i.castSucc) (x i.succ), f t = (q i).eval t) :
    ∫⁻ t in Ioo (x 0) (x (Fin.last m)), ‖f t‖ₑ ^ 2 =
      ENNReal.ofReal (∑ i : Fin m, ∫ t in Ioo (x i.castSucc) (x i.succ), ((q i).eval t) ^ 2) := by
  have hsub : (⋃ i ∈ (Finset.univ : Finset (Fin m)), Ioo (x i.castSucc) (x i.succ)) ⊆
      Ioo (x 0) (x (Fin.last m)) := iUnion₂_subset fun i _ ↦
    Ioo_subset_Ioo (hx.monotone (Fin.zero_le _)) (hx.monotone (Fin.le_last _))
  have hae : volume.restrict (Ioo (x 0) (x (Fin.last m))) =
      volume.restrict (⋃ i ∈ (Finset.univ : Finset (Fin m)), Ioo (x i.castSucc) (x i.succ)) := by
    refine Measure.restrict_congr_set (ae_eq_set.mpr ⟨measure_mono_null (fun t ⟨htI, htU⟩ ↦ ?_)
        ((Finset.univ.image x).finite_toSet.measure_zero volume),
      by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]⟩)
    obtain ⟨i, hi⟩ := exists_grid_cell_of_mem_Icc hm hx (Ioo_subset_Icc_self htI); by_contra hnot
    exact htU (mem_iUnion₂.mpr ⟨i, Finset.mem_univ _,
      lt_of_le_of_ne hi.1 fun h ↦ hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, by simp, h⟩)),
      lt_of_le_of_ne hi.2 fun h ↦
        hnot (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨_, by simp, h.symm⟩))⟩)
  rw [hae, lintegral_biUnion_finset (pairwiseDisjoint_Ioo_of_strictMono hx)
      (fun _ _ ↦ measurableSet_Ioo),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi_int : IntegrableOn (fun t ↦ ((q i).eval t) ^ 2) (Ioo (x i.castSucc) (x i.succ)) volume :=
    ((continuous_pow 2).comp (q i).differentiable.continuous).integrableOn_Icc.mono_set
      Ioo_subset_Icc_self
  rw [ofReal_integral_eq_lintegral_ofReal hi_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦ by
    rw [hf i t ht, ← sq_abs ((q i).eval t), ENNReal.ofReal_pow (abs_nonneg _),
      ← Real.eNorm_eq_ofReal_abs]

private lemma piecewise_poly_ftc_and_l2 {m : ℕ} (hm : 0 < m) {x : Fin (m + 1) → ℝ}
    (hx : StrictMono x) {p : Fin m → ℝ[X]} {v : ℝ → ℝ}
    (hv : ∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t) :
    ∃ v' : ℝ → ℝ, MemLp v' 2 (volume.restrict (Ioo (x 0) (x (Fin.last m)))) ∧
      (∀ t ∈ Icc (x 0) (x (Fin.last m)), v t - v (x 0) = ∫ r in (x 0)..t, v' r) ∧
      (∫⁻ t in Ioo (x 0) (x (Fin.last m)), ‖v t‖ₑ ^ 2 =
        ENNReal.ofReal (∑ i : Fin m, ∫ t in Ioo (x i.castSucc) (x i.succ), ((p i).eval t) ^ 2)) ∧
      (∫⁻ r in Ioo (x 0) (x (Fin.last m)), ‖v' r‖ₑ ^ 2 = ENNReal.ofReal (∑ i : Fin m,
        ∫ r in Ioo (x i.castSucc) (x i.succ), (deriv (fun y ↦ (p i).eval y) r) ^ 2)) := by
  let μ := volume.restrict (Ioo (x 0) (x (Fin.last m)))
  let g : Fin m → ℝ → ℝ := fun i ↦ (Ioo (x i.castSucc) (x i.succ)).indicator
    (fun r ↦ (Polynomial.derivative (p i)).eval r)
  let v' : ℝ → ℝ := fun t ↦ ∑ i : Fin m, g i t
  have hab : x 0 < x (Fin.last m) := hx (show (0 : Fin (m + 1)) < Fin.last m from hm)
  have hmem : ∀ j : Fin (m + 1), x j ∈ Icc (x 0) (x (Fin.last m)) := fun j ↦
    ⟨hx.monotone (Fin.zero_le j), hx.monotone (Fin.le_last j)⟩
  have hv'_cell : ∀ i : Fin m, ∀ r ∈ Ioo (x i.castSucc) (x i.succ),
      v' r = (Polynomial.derivative (p i)).eval r := fun i r hr ↦ by
    dsimp only [v', g]; rw [Finset.sum_eq_single i (fun j _ hji ↦ indicator_of_notMem
      (Set.disjoint_left.mp (pairwiseDisjoint_Ioo_of_strictMono hx (Finset.mem_univ i)
        (Finset.mem_univ j) hji.symm) hr) _) (fun h ↦ (h (Finset.mem_univ i)).elim),
      indicator_of_mem hr]
  have hv'_mem : MemLp v' 2 μ := by
    have hsum : ∀ s : Finset (Fin m), MemLp (fun t ↦ ∑ i ∈ s, g i t) 2 μ := by
      classical
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        have hga : MemLp (g a) 2 μ :=
          (memLp_poly_Ioo (Polynomial.derivative (p a)) _ _).indicator
            measurableSet_Ioo.nullMeasurableSet
        exact (hga.add ih).ae_eq (ae_of_all _ fun t ↦ by simp [Finset.sum_insert ha])
    exact hsum Finset.univ
  have hcell_ftc : ∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ),
      v t - v (x i.castSucc) = ∫ r in (x i.castSucc)..t, v' r := fun i t ht ↦ by
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      setIntegral_congr_fun measurableSet_Ioo fun r hr ↦ hv'_cell i r ⟨hr.1, hr.2.trans_le ht.2⟩,
      ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ (p i).hasDerivAt y)
        ((Polynomial.derivative (p i)).differentiable.continuous.intervalIntegrable _ _),
      hv i t ht, hv i (x i.castSucc) (left_mem_Icc.mpr (hx Fin.castSucc_lt_succ).le)]
  have hsub_int : ∀ {s t : ℝ}, s ∈ Icc (x 0) (x (Fin.last m)) → t ∈ Icc (x 0) (x (Fin.last m)) →
      IntervalIntegrable v' volume s t := fun hs ht ↦
    (intervalIntegrable_of_memLp_Ioo hab hv'_mem).mono_set
      (uIcc_subset_uIcc (by rwa [uIcc_of_le hab.le]) (by rwa [uIcc_of_le hab.le]))
  have hstep : ∀ (i : Fin m) {t : ℝ}, t ∈ Icc (x i.castSucc) (x i.succ) →
      v (x i.castSucc) - v (x 0) = (∫ r in (x 0)..(x i.castSucc), v' r) →
      v t - v (x 0) = ∫ r in (x 0)..t, v' r := fun i {t} ht h1 ↦ by
    have h2 := hcell_ftc i t ht
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      (hsub_int (hmem 0) (hmem i.castSucc))
      (hsub_int (hmem i.castSucc) ⟨(hmem i.castSucc).1.trans ht.1, ht.2.trans (hmem i.succ).2⟩)
    linarith
  have hnode : ∀ k (hk : k ≤ m), v (x ⟨k, Nat.lt_succ_of_le hk⟩) - v (x 0) =
      ∫ r in (x 0)..(x ⟨k, Nat.lt_succ_of_le hk⟩), v' r := by
    intro k; induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk; exact hstep ⟨k, hk⟩ (right_mem_Icc.mpr (hx Fin.castSucc_lt_succ).le)
        (ih (Nat.le_of_succ_le hk))
  refine ⟨v', hv'_mem, fun t ht ↦ ?_,
    lintegral_enorm_sq_eq_ofReal_sum_cells hm hx fun i t ht ↦ hv i t (Ioo_subset_Icc_self ht), ?_⟩
  · obtain ⟨i, hi⟩ := exists_grid_cell_of_mem_Icc hm hx ht
    exact hstep i hi (hnode i.val i.isLt.le)
  · rw [lintegral_enorm_sq_eq_ofReal_sum_cells hm hx hv'_cell]
    congr 1; exact Finset.sum_congr rfl fun i _ ↦ setIntegral_congr_fun measurableSet_Ioo fun r _ ↦
      by rw [((p i).hasDerivAt r).deriv]

private lemma slobodeckijEnergy1D_congr {s a b : ℝ} {f g : ℝ → ℝ}
    (h : ∀ t ∈ Ioo a b, f t = g t) : slobodeckijEnergy1D s a b f = slobodeckijEnergy1D s a b g :=
  setLIntegral_congr_fun measurableSet_Ioo fun t ht ↦
    setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by rw [h t ht, h u hu]

/-- **Piecewise-polynomial `H^s → L²` inverse inequality** (`0 < s < 1`, cells `≥ h > 0`). -/
theorem exists_slobodeckijEnergy1D_le_l2_of_piecewise_degreeLE (k : ℕ) :
    ∃ C > 0, ∀ {s : ℝ}, 0 < s → s < 1 → ∀ {m : ℕ}, 0 < m → ∀ {x : Fin (m + 1) → ℝ}, StrictMono x →
      ∀ {h : ℝ}, 0 < h → (∀ i : Fin m, h ≤ x i.succ - x i.castSucc) →
      ∀ {p : Fin m → ℝ[X]}, (∀ i : Fin m, p i ∈ Polynomial.degreeLE ℝ k) →
      ∀ {v : ℝ → ℝ}, (∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t) →
      slobodeckijEnergy1D s (x 0) (x (Fin.last m)) v ≤
        ENNReal.ofReal ((4 / s + C / (1 - s)) * h ^ (-2 * s)) *
          ∫⁻ t in Ioo (x 0) (x (Fin.last m)), ‖v t‖ₑ ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := Polynomial.exists_setIntegral_Ioo_deriv_sq_le k
  refine ⟨C, hC, fun {s} hs0 hs1 {m} hm {x} hx {h} hh hh_le {p} hp {v} hv ↦ ?_⟩
  obtain ⟨v', hv'_mem, hftc, hv_l2, hv'_l2⟩ := piecewise_poly_ftc_and_l2 hm hx hv
  have hv'_bd : ∫⁻ r in Ioo (x 0) (x (Fin.last m)), ‖v' r‖ₑ ^ 2 ≤
      ENNReal.ofReal (C * h⁻¹ ^ 2) * ∫⁻ t in Ioo (x 0) (x (Fin.last m)), ‖v t‖ₑ ^ 2 := by
    rw [hv'_l2, hv_l2, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal (by rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦
      (hinv (hx Fin.castSucc_lt_succ) (p i) (hp i)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr (hh.le.trans (hh_le i)))
          (inv_anti₀ hh (hh_le i)) 2) hC.le) (integral_nonneg fun _ ↦ sq_nonneg _)))
  refine (slobodeckijEnergy1D_le_of_ftc (hx (show (0 : Fin (m + 1)) < Fin.last m from hm))
    hh hs0 hs1 hv'_mem hftc).trans ((add_le_add le_rfl (mul_le_mul_right hv'_bd _)).trans_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (div_nonneg (Real.rpow_nonneg hh.le _) (by linarith)),
    ← add_mul, ← ENNReal.ofReal_add (by positivity)
      (mul_nonneg (div_nonneg (Real.rpow_nonneg hh.le _) (by linarith)) (by positivity))]
  congr 2; have hpow : h ^ (2 - 2 * s) * h⁻¹ ^ 2 = h ^ (-2 * s) := by
    rw [show (2 : ℝ) - 2 * s = (2 : ℕ) + (-2 * s) by ring, Real.rpow_add hh, Real.rpow_natCast]
    field_simp [hh.ne']
  rw [show h ^ (2 - 2 * s) / (1 - s) * (C * h⁻¹ ^ 2) =
    C / (1 - s) * (h ^ (2 - 2 * s) * h⁻¹ ^ 2) by ring, hpow]; ring

/-- **Piecewise-polynomial `H^{1/2} → L²` inverse inequality** (cells `≥ h > 0`). -/
theorem exists_slobodeckijEnergy1D_half_le_l2_of_piecewise_degreeLE (k : ℕ) :
    ∃ C > 0, ∀ {m : ℕ}, 0 < m → ∀ {x : Fin (m + 1) → ℝ}, StrictMono x →
      ∀ {h : ℝ}, 0 < h → (∀ i : Fin m, h ≤ x i.succ - x i.castSucc) →
      ∀ {p : Fin m → ℝ[X]}, (∀ i : Fin m, p i ∈ Polynomial.degreeLE ℝ k) →
      ∀ {v : ℝ → ℝ}, (∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t) →
      slobodeckijEnergy1D (1 / 2) (x 0) (x (Fin.last m)) v ≤
        ENNReal.ofReal (C * h⁻¹) * ∫⁻ t in Ioo (x 0) (x (Fin.last m)), ‖v t‖ₑ ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := exists_slobodeckijEnergy1D_le_l2_of_piecewise_degreeLE k
  refine ⟨8 + 2 * C, by positivity, fun {m} hm {x} hx {h} hh hh_le {p} hp {v} hv ↦ ?_⟩
  have h1 := hinv (s := 1 / 2) (by norm_num) (by norm_num) hm hx hh hh_le hp hv
  rwa [show (4 / (1 / 2 : ℝ) + C / (1 - 1 / 2)) * h ^ (-2 * (1 / 2 : ℝ)) = (8 + 2 * C) * h⁻¹ by
    rw [show (-2 : ℝ) * (1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one]; ring] at h1

/-- **Graded piecewise-polynomial `H^{1/2} → L²` inverse inequality** (`ρ * H ≤ x_{i+1} - x_i`). -/
theorem exists_slobodeckijEnergy1D_half_le_l2_of_graded_degreeLE (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ C > 0, ∀ {m : ℕ}, 0 < m → ∀ {x : Fin (m + 1) → ℝ}, StrictMono x →
      ∀ {H : ℝ}, 0 < H → (∀ i : Fin m, ρ * H ≤ x i.succ - x i.castSucc) →
      ∀ {p : Fin m → ℝ[X]}, (∀ i : Fin m, p i ∈ Polynomial.degreeLE ℝ k) →
      ∀ {v : ℝ → ℝ}, (∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t) →
      slobodeckijEnergy1D (1 / 2) (x 0) (x (Fin.last m)) v ≤
        ENNReal.ofReal (C * H⁻¹) * ∫⁻ t in Ioo (x 0) (x (Fin.last m)), ‖v t‖ₑ ^ 2 := by
  obtain ⟨C, hC, hinv⟩ := exists_slobodeckijEnergy1D_half_le_l2_of_piecewise_degreeLE k
  refine ⟨C / ρ, by positivity, fun {m} hm {x} hx {H} hH hH_le {p} hp {v} hv ↦ ?_⟩
  have h1 := hinv hm hx (mul_pos hρ hH) hH_le hp hv
  rwa [show C * (ρ * H)⁻¹ = C / ρ * H⁻¹ by field_simp [hρ.ne', hH.ne']] at h1

private lemma slobodeckijEnergy1D_half_add_of_cell_deriv_le {ς h K : ℝ}
    (hς0 : 0 < ς) (hς1 : ς < 1 / 2) (hh : 0 < h) (hK : 0 ≤ K) {m : ℕ} (hm : 0 < m)
    {x : Fin (m + 1) → ℝ} (hx : StrictMono x) {p : Fin m → ℝ[X]} {v : ℝ → ℝ}
    (hv : ∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t)
    (hcell : ∀ i : Fin m,
      ENNReal.ofReal (∫ r in Ioo (x i.castSucc) (x i.succ), (deriv (fun y ↦ (p i).eval y) r) ^ 2) ≤
        ENNReal.ofReal (K * h⁻¹) * slobodeckijEnergy1D (1 / 2) (x i.castSucc) (x i.succ) v) :
    slobodeckijEnergy1D (1 / 2 + ς) (x 0) (x (Fin.last m)) v ≤
      ENNReal.ofReal ((1 + 2 * K / (1 - 2 * ς)) * h ^ (-2 * ς)) *
        slobodeckijEnergy1D (1 / 2) (x 0) (x (Fin.last m)) v := by
  obtain ⟨v', hv'_mem, hftc, _, hv'_l2⟩ := piecewise_poly_ftc_and_l2 hm hx hv
  have hv'_bd : ∫⁻ r in Ioo (x 0) (x (Fin.last m)), ‖v' r‖ₑ ^ 2 ≤
      ENNReal.ofReal (K * h⁻¹) * slobodeckijEnergy1D (1 / 2) (x 0) (x (Fin.last m)) v := by
    rw [hv'_l2, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    refine (Finset.sum_le_sum fun i _ ↦ hcell i).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_right (sum_slobodeckijEnergy1D_le_of_strictMono hx _ v) _
  refine (slobodeckijEnergy1D_half_add_le_of_ftc (hx (show (0 : Fin (m + 1)) < Fin.last m from hm))
    hh hς0 hς1 hv'_mem hftc).trans ((add_le_add le_rfl (mul_le_mul_right hv'_bd _)).trans_eq ?_)
  have h12 : 0 ≤ 2 / (1 - 2 * ς) * h ^ (1 - 2 * ς) :=
    mul_nonneg (div_nonneg zero_le_two (by linarith)) (Real.rpow_nonneg hh.le _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul h12, ← add_mul,
    ← ENNReal.ofReal_add (Real.rpow_nonneg hh.le _) (mul_nonneg h12 (by positivity))]
  congr 2; have hpow : h ^ (1 - 2 * ς) * h⁻¹ = h ^ (-2 * ς) := by
    rw [show (1 : ℝ) - 2 * ς = 1 + (-2 * ς) by ring, Real.rpow_add hh, Real.rpow_one]
    field_simp [hh.ne']
  rw [show 2 / (1 - 2 * ς) * h ^ (1 - 2 * ς) * (K * h⁻¹) =
    2 * K / (1 - 2 * ς) * (h ^ (1 - 2 * ς) * h⁻¹) by ring, hpow]; ring

/-- **Piecewise-polynomial `H^{1/2 + ς} → H^{1/2}` inverse inequality** (general degree `k`). -/
theorem exists_slobodeckijEnergy1D_half_add_le_half_of_piecewise_degreeLE (k : ℕ) :
    ∃ C > 0, ∀ {ς : ℝ}, 0 < ς → ς < 1 / 2 → ∀ {m : ℕ}, 0 < m → ∀ {x : Fin (m + 1) → ℝ},
      StrictMono x → ∀ {h : ℝ}, 0 < h → (∀ i : Fin m, h ≤ x i.succ - x i.castSucc) →
      ∀ {p : Fin m → ℝ[X]}, (∀ i : Fin m, p i ∈ Polynomial.degreeLE ℝ k) →
      ∀ {v : ℝ → ℝ}, (∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t) →
      slobodeckijEnergy1D (1 / 2 + ς) (x 0) (x (Fin.last m)) v ≤
        ENNReal.ofReal ((1 + C / (1 - 2 * ς)) * h ^ (-2 * ς)) *
          slobodeckijEnergy1D (1 / 2) (x 0) (x (Fin.last m)) v := by
  obtain ⟨C, hC, hinv⟩ := Polynomial.exists_setIntegral_Ioo_deriv_sq_le k
  refine ⟨C, hC, fun {ς} hς0 hς1 {m} hm {x} hx {h} hh hh_le {p} hp {v} hv ↦ ?_⟩
  have hmain := slobodeckijEnergy1D_half_add_of_cell_deriv_le (K := C / 2) hς0 hς1 hh
    (by positivity) hm hx hv fun i ↦ by
    have hi : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
    have hhi_pos : 0 < x i.succ - x i.castSucc := sub_pos.mpr hi
    set avg := ⨍ s in Ioo (x i.castSucc) (x i.succ), (p i).eval s
    have h1 := hinv hi (p i - Polynomial.C avg) (Submodule.sub_mem _ (hp i)
      (Polynomial.mem_degreeLE.mpr
        (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le k)))))
    simp_rw [show ∀ r, deriv (fun y ↦ (p i - Polynomial.C avg).eval y) r =
        deriv (fun y ↦ (p i).eval y) r from fun r ↦ by
      rw [((p i - Polynomial.C avg).hasDerivAt r).deriv, ((p i).hasDerivAt r).deriv,
        map_sub, Polynomial.derivative_C, sub_zero], Polynomial.eval_sub, Polynomial.eval_C] at h1
    have hpw := MeasureTheory.setIntegral_Ioo_norm_sub_setAverage_sq_le_slobodeckij hi
      (memLp_poly_Ioo (p i) _ _)
    rw [← slobodeckijEnergy1D_half, slobodeckijEnergy1D_congr fun t ht ↦
      (hv i t (Ioo_subset_Icc_self ht)).symm] at hpw
    have h1' : ENNReal.ofReal (∫ r in Ioo (x i.castSucc) (x i.succ),
        (deriv (fun y ↦ (p i).eval y) r) ^ 2) ≤
          ENNReal.ofReal (C * (x i.succ - x i.castSucc)⁻¹ ^ 2) *
          ENNReal.ofReal (∫ t in Ioo (x i.castSucc) (x i.succ), ‖(p i).eval t - avg‖ ^ 2) := by
      simp_rw [Real.norm_eq_abs, sq_abs]; rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal h1
    refine (h1'.trans (mul_le_mul_right hpw _)).trans ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _
    rw [show C * (x i.succ - x i.castSucc)⁻¹ ^ 2 * ((x i.succ - x i.castSucc) / 2) =
      C / 2 * (x i.succ - x i.castSucc)⁻¹ by field_simp [hhi_pos.ne']]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ hh (hh_le i)) (by positivity)
  rwa [show 2 * (C / 2) = C by ring] at hmain

private lemma eval_of_mem_degreeLE_one {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ 1) (t : ℝ) :
    p.eval t = p.coeff 0 + p.coeff 1 * t := by
  have h1 := p.as_sum_range_C_mul_X_pow' (show p.natDegree < 2 from
    Nat.lt_succ_of_le (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)))
  rw [h1]; simp [Finset.sum_range_succ]

private lemma slobodeckijEnergy1D_half_of_degreeLE_one {a b : ℝ} (hab : a < b) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ 1) :
    slobodeckijEnergy1D (1 / 2) a b (fun t ↦ p.eval t) =
      ENNReal.ofReal ((b - a) ^ 2 * (p.coeff 1) ^ 2) := by
  rw [slobodeckijEnergy1D_half]
  have hinner : ∀ t ∈ Ioo a b, ∫⁻ u in Ioo a b,
      ‖p.eval t - p.eval u‖ₑ ^ 2 / ENNReal.ofReal ((t - u) ^ 2) =
      ENNReal.ofReal ((b - a) * (p.coeff 1) ^ 2) := fun t _ ↦ by
    have hne : ∀ᵐ u ∂volume.restrict (Ioo a b), u ≠ t := by
      rw [ae_iff]; exact measure_mono_null (fun u hu ↦ by simpa using hu)
        (Measure.restrict_le_self.absolutelyContinuous (measure_singleton t))
    have hcongr : (fun u ↦ ‖p.eval t - p.eval u‖ₑ ^ 2 / ENNReal.ofReal ((t - u) ^ 2)) =ᵐ[
        volume.restrict (Ioo a b)] fun _ ↦ ENNReal.ofReal ((p.coeff 1) ^ 2) := by
      filter_upwards [hne] with u hut
      rw [show p.eval t - p.eval u = p.coeff 1 * (t - u) by
          rw [eval_of_mem_degreeLE_one hp t, eval_of_mem_degreeLE_one hp u]; ring,
        Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs, mul_pow,
        ENNReal.ofReal_mul (sq_nonneg _), ENNReal.mul_div_cancel_right
          (ENNReal.ofReal_pos.mpr (sq_pos_of_ne_zero (sub_ne_zero.mpr hut.symm))).ne'
          ENNReal.ofReal_ne_top]
    rw [lintegral_congr_ae hcongr, setLIntegral_const, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rw [setLIntegral_congr_fun measurableSet_Ioo hinner, setLIntegral_const, Real.volume_Ioo,
    ← ENNReal.ofReal_mul (by positivity)]; congr 1; ring

/-- **Explicit piecewise-linear (`k = 1`) `H^{1/2 + ς} → H^{1/2}` inverse inequality**. -/
theorem slobodeckijEnergy1D_half_add_le_half_of_piecewise_linear {ς : ℝ}
    (hς0 : 0 < ς) (hς1 : ς < 1 / 2) {m : ℕ} (hm : 0 < m) {x : Fin (m + 1) → ℝ} (hx : StrictMono x)
    {h : ℝ} (hh : 0 < h) (hh_le : ∀ i : Fin m, h ≤ x i.succ - x i.castSucc)
    {p : Fin m → ℝ[X]} (hp : ∀ i : Fin m, p i ∈ Polynomial.degreeLE ℝ 1)
    {v : ℝ → ℝ} (hv : ∀ i : Fin m, ∀ t ∈ Icc (x i.castSucc) (x i.succ), v t = (p i).eval t) :
    slobodeckijEnergy1D (1 / 2 + ς) (x 0) (x (Fin.last m)) v ≤
      ENNReal.ofReal ((3 - 2 * ς) / (1 - 2 * ς) * h ^ (-2 * ς)) *
        slobodeckijEnergy1D (1 / 2) (x 0) (x (Fin.last m)) v := by
  have hmain := slobodeckijEnergy1D_half_add_of_cell_deriv_le (K := 1) hς0 hς1 hh zero_le_one
    hm hx hv fun i ↦ by
    have hi : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
    have hhi_pos : 0 < x i.succ - x i.castSucc := sub_pos.mpr hi
    have hderiv_const : ∀ r, deriv (fun y ↦ (p i).eval y) r = (p i).coeff 1 := fun r ↦ by
      rw [show (fun y ↦ (p i).eval y) = fun y ↦ (p i).coeff 0 + (p i).coeff 1 * y from
        funext (eval_of_mem_degreeLE_one (hp i)),
        (((hasDerivAt_id' r).const_mul ((p i).coeff 1)).const_add ((p i).coeff 0)).deriv]; ring
    simp_rw [hderiv_const]
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal hhi_pos.le, slobodeckijEnergy1D_congr fun t ht ↦
        hv i t (Ioo_subset_Icc_self ht), slobodeckijEnergy1D_half_of_degreeLE_one hi (hp i),
      one_mul, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [show (x i.succ - x i.castSucc) * ((p i).coeff 1) ^ 2 =
      (x i.succ - x i.castSucc)⁻¹ * ((x i.succ - x i.castSucc) ^ 2 * ((p i).coeff 1) ^ 2) by
      field_simp [hhi_pos.ne']]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hh (hh_le i)) (by positivity)
  have hne : 1 - 2 * ς ≠ 0 := by linarith
  rwa [show 1 + 2 * 1 / (1 - 2 * ς) = (3 - 2 * ς) / (1 - 2 * ς) by field_simp [hne]; ring] at hmain

/-- Non-vacuity and exactness witness: `id` on `(0, 1)` has `H^{1/2}` Slobodeckij energy `1`. -/
theorem slobodeckijEnergy1D_half_id_unit : slobodeckijEnergy1D (1 / 2) 0 1 id = 1 := by
  simpa [Function.id_def] using slobodeckijEnergy1D_half_of_degreeLE_one (p := Polynomial.X)
    (zero_lt_one (α := ℝ)) (Polynomial.mem_degreeLE.mpr (by simp))

end Slobodeckij1D

/-! ### 3. Binev–DeVore Refinement-Tree Leaf Bounds -/

section BinevDeVore
variable {α : Type*} [DecidableEq α]

private lemma card_add_sdiff_eq (A B : Finset α) :
    B.card + (A \ B).card = A.card + (B \ A).card := by
  have := Finset.card_sdiff_add_card_inter A B
  have hB := Finset.card_sdiff_add_card_inter B A; rw [Finset.inter_comm] at hB; omega

private lemma nat_sub_one_mul_add {b n : ℕ} (hb : 1 ≤ b) : (b - 1) * n + n = b * n := by
  have := Nat.sub_add_cancel hb; nlinarith

private lemma nat_telescope_le {f g : ℕ → ℕ} {L : ℕ} (hstep : ∀ i < L, g i + f i ≤ f (i + 1)) :
    ∑ i ∈ Finset.range L, g i + f 0 ≤ f L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    have := hstep L (Nat.lt_succ_self L); rw [Finset.sum_range_succ]; omega

private lemma nat_telescope_eq {f g : ℕ → ℕ} {L : ℕ} (hstep : ∀ i < L, g i + f i = f (i + 1)) :
    ∑ i ∈ Finset.range L, g i + f 0 = f L := by
  induction L with
  | zero => simp
  | succ L ih =>
    have := ih fun i hi ↦ hstep i (Nat.lt_succ_of_lt hi)
    have := hstep L (Nat.lt_succ_self L); rw [Finset.sum_range_succ]; omega

/-- **Refinement-tree removed-element bound** (`b ≥ 1`). -/
theorem refinement_tree_removed_card_le {b L : ℕ} (hb : 1 ≤ b) {T : ℕ → Finset α}
    (hbranch : ∀ i < L, b * (T i \ T (i + 1)).card ≤ (T (i + 1) \ T i).card) :
    (b - 1) * ∑ i ∈ Finset.range L, (T i \ T (i + 1)).card + (T 0).card ≤ (T L).card := by
  rw [Finset.mul_sum]; exact nat_telescope_le (f := fun i ↦ (T i).card) fun i hi ↦ by
    have := card_add_sdiff_eq (T i) (T (i + 1)); have := hbranch i hi
    have := nat_sub_one_mul_add (n := (T i \ T (i + 1)).card) hb; omega

/-- **Sharp branching-factor refinement-tree new-leaf bound** (`b ≥ 1`). -/
theorem refinement_tree_new_card_le {b L : ℕ} (hb : 1 ≤ b) {T : ℕ → Finset α}
    (hbranch : ∀ i < L, b * (T i \ T (i + 1)).card ≤ (T (i + 1) \ T i).card) :
    (b - 1) * ∑ i ∈ Finset.range L, (T (i + 1) \ T i).card + b * (T 0).card ≤ b * (T L).card := by
  rw [Finset.mul_sum]; exact nat_telescope_le (f := fun i ↦ b * (T i).card) fun i hi ↦ by
    have := card_add_sdiff_eq (T i) (T (i + 1)); have := hbranch i hi
    have := nat_sub_one_mul_add (n := (T (i + 1) \ T i).card) hb; nlinarith

/-- **General Binev–DeVore leaf bound** (`b ≥ 2`). -/
theorem binev_devore_leaf_bound {b L : ℕ} (hb : 2 ≤ b) {T : ℕ → Finset α}
    (hbranch : ∀ i < L, b * (T i \ T (i + 1)).card ≤ (T (i + 1) \ T i).card) :
    (b - 1) * ((T 0).card + ∑ i ∈ Finset.range L, (T (i + 1) \ T i).card) ≤ b * (T L).card := by
  have := refinement_tree_new_card_le (by omega : 1 ≤ b) hbranch
  have := nat_sub_one_mul_add (n := (T 0).card) (by omega : 1 ≤ b); rw [mul_add]; omega

/-- **Binary Binev–DeVore leaf bound** (`b = 2`). -/
theorem binev_devore_binary_leaf_bound {L : ℕ} {T : ℕ → Finset α}
    (hbranch : ∀ i < L, 2 * (T i \ T (i + 1)).card ≤ (T (i + 1) \ T i).card) :
    (T 0).card + ∑ i ∈ Finset.range L, (T (i + 1) \ T i).card ≤ 2 * (T L).card := by
  simpa using binev_devore_leaf_bound (b := 2) le_rfl hbranch

/-- **Exact `b`-ary refinement equality** (`b ≥ 1`). -/
theorem binev_devore_exact_branching_eq {b L : ℕ} (hb : 1 ≤ b) {T : ℕ → Finset α}
    (hbranch : ∀ i < L, b * (T i \ T (i + 1)).card = (T (i + 1) \ T i).card) :
    (b - 1) * ∑ i ∈ Finset.range L, (T (i + 1) \ T i).card + b * (T 0).card = b * (T L).card := by
  rw [Finset.mul_sum]; exact nat_telescope_eq (f := fun i ↦ b * (T i).card) fun i hi ↦ by
    have := card_add_sdiff_eq (T i) (T (i + 1)); have := hbranch i hi
    have := nat_sub_one_mul_add (n := (T (i + 1) \ T i).card) hb; nlinarith

/-- **Exact binary bisection equality** (`b = 2`). -/
theorem binev_devore_exact_bisection_eq {L : ℕ} {T : ℕ → Finset α}
    (hbranch : ∀ i < L, 2 * (T i \ T (i + 1)).card = (T (i + 1) \ T i).card) :
    2 * (T 0).card + ∑ i ∈ Finset.range L, (T (i + 1) \ T i).card = 2 * (T L).card := by
  simpa [add_comm] using binev_devore_exact_branching_eq (b := 2) (by omega) hbranch

/-- Positive sharpness witness: 2-step binary bisection achieving `2 * #(T 2) = 6`. -/
theorem binev_devore_bisection_sharp_witness :
    ∃ T : ℕ → Finset ℕ, (∀ i < 2, 2 * (T i \ T (i + 1)).card = (T (i + 1) \ T i).card) ∧
      2 * (T 0).card + ∑ i ∈ Finset.range 2, (T (i + 1) \ T i).card = 2 * (T 2).card ∧
      2 * (T 2).card = 6 := by
  let T : ℕ → Finset ℕ | 0 => {0} | 1 => {1, 2} | _ => {1, 3, 4}
  exact ⟨T, fun i hi ↦ by interval_cases i <;> decide, by decide, by decide⟩

/-- Negative sharpness witness (`b = 1` fails): `T i = {i}` violates the binary leaf bound. -/
theorem binev_devore_branching_one_counterexample :
    ∃ T : ℕ → Finset ℕ, (∀ i < 2, 1 * (T i \ T (i + 1)).card = (T (i + 1) \ T i).card) ∧
      ¬ ((T 0).card + ∑ i ∈ Finset.range 2, (T (i + 1) \ T i).card ≤ 2 * (T 2).card) :=
  ⟨fun i ↦ {i}, fun i hi ↦ by interval_cases i <;> decide, by decide⟩

end BinevDeVore
end FiniteElement
