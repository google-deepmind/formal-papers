/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Higher-Order Tail Polynomial Integrals and Kiguradze's Bounded Sign-Monotonicity Lemma

Reusable calculus of higher-order tail and forward polynomial integral operators, Cauchy's
forward Taylor remainder for Carathéodory differential relations on `[t₀, ∞)`, Kiguradze's
bounded sign-monotonicity lemma, repeated Rolle zero suppression under constant-sign higher
derivatives, and exponential positive and unbounded sharpness witnesses.

## Main declarations

* `ODE.HasCaratheodoryDerivOn`: half-line `n`-th order Carathéodory differential relation on
  `[t₀, ∞)`, with `ODE.hasCaratheodoryDerivOn_def`, `ODE.hasCaratheodoryDerivOn_iff`,
  `ODE.HasCaratheodoryDerivOn.mono_t₀`, and `ODE.HasCaratheodoryDerivOn.of_contDiffOn`.
* `ODE.tailPolyIntegral` and `ODE.forwardPolyIntegral`: tail and forward polynomial integral
  operators of order `m`, with `_def` and `@[simp, grind =]` `_apply` API lemmas.
* `ODE.tailPolyIntegral_integrableOn`, `ODE.tendsto_tailPolyIntegral_atTop`,
  `ODE.hasDerivWithinAt_tailPolyIntegral`, and `ODE.hasCaratheodoryDerivOn_tailPolyIntegral`:
  integrability, vanishing at `+∞`, within-set differentiation, and Carathéodory realization.
* `ODE.forwardPolyIntegral_eq_sub_taylor`: Cauchy's forward Taylor remainder identity on `[t₀, ∞)`.
* `ODE.kiguradze_bounded_sign`: Kiguradze's bounded sign-monotonicity theorem giving asymptotic
  vanishing and alternating signs of derivatives `u^{(j)}` (`1 ≤ j ≤ n - 1`), monotonicity of `u`,
  finite `(n - 1)`-st moment bound `≤ B`, and the tail lower bound `J_{n-1}[|g|](t) ≤ u(t)`.
* `ODE.not_frequently_eq_zero_of_hasCaratheodoryDerivOn`: repeated Rolle zero suppression under a
  constant-sign non-trivial `n`-th Carathéodory derivative.
* `ODE.exp_neg_kiguradze_witness`, `ODE.two_sub_exp_neg_kiguradze_witness`, and
  `ODE.exp_pos_unbounded_sharpness`: positive and unboundedness sharpness witnesses.

## References

* Bharadwaj B V K, Pallav Kumar Baruah, *Oscillation criteria for higher order coupled systems*,
  arXiv:2303.02914 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

/-! ### 1. Carathéodory Higher-Order Derivatives on a Half-Line -/

/-- A function `u : ℝ → ℝ` has Carathéodory `n`-th derivative `g : ℝ → ℝ` on `[t₀, ∞)` if
`1 ≤ n`, `u` is `(n - 1)`-times continuously differentiable on `[t₀, ∞)`, and `g` is locally
integrable with `u^{(n-1)}(b) - u^{(n-1)}(a) = ∫ s in a..b, g s` for all `t₀ ≤ a ≤ b`. -/
@[expose] def HasCaratheodoryDerivOn (n : ℕ) (u g : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  1 ≤ n ∧ ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) u (Set.Ici t₀) ∧ ∀ a b : ℝ, t₀ ≤ a → a ≤ b →
      IntervalIntegrable g volume a b ∧ iteratedDerivWithin (n - 1) u (Set.Ici t₀) b -
          iteratedDerivWithin (n - 1) u (Set.Ici t₀) a = ∫ s in a..b, g s

/-- Unfolded definitional equality for `ODE.HasCaratheodoryDerivOn`. -/
theorem hasCaratheodoryDerivOn_def (n : ℕ) (u g : ℝ → ℝ) (t₀ : ℝ) :
    HasCaratheodoryDerivOn n u g t₀ =
      (1 ≤ n ∧ ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) u (Set.Ici t₀) ∧
        ∀ a b : ℝ, t₀ ≤ a → a ≤ b → IntervalIntegrable g volume a b ∧
            iteratedDerivWithin (n - 1) u (Set.Ici t₀) b -
              iteratedDerivWithin (n - 1) u (Set.Ici t₀) a = ∫ s in a..b, g s) := rfl

@[simp, grind =]
theorem hasCaratheodoryDerivOn_iff {n : ℕ} {u g : ℝ → ℝ} {t₀ : ℝ} :
    HasCaratheodoryDerivOn n u g t₀ ↔
      1 ≤ n ∧ ContDiffOn ℝ ((n - 1 : ℕ) : WithTop ℕ∞) u (Set.Ici t₀) ∧
        ∀ a b : ℝ, t₀ ≤ a → a ≤ b → IntervalIntegrable g volume a b ∧
            iteratedDerivWithin (n - 1) u (Set.Ici t₀) b -
              iteratedDerivWithin (n - 1) u (Set.Ici t₀) a = ∫ s in a..b, g s := Iff.rfl

private lemma iteratedDerivWithin_Ici_eq_of_le {m k : ℕ} {u : ℝ → ℝ} {t₀ t₁ t : ℝ}
    (ht : t₀ ≤ t₁) (hu : ContDiffOn ℝ m u (Set.Ici t₀)) (hkm : k ≤ m) (hxt : t ∈ Set.Ici t₁) :
    iteratedDerivWithin k u (Set.Ici t₁) t = iteratedDerivWithin k u (Set.Ici t₀) t := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    have hlt : k < m := Nat.lt_of_succ_le hkm
    have hcont : ContDiffOn ℝ (k + 1) u (Set.Ici t₀) :=
      hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hkm))
    have h1 : (k : WithTop ℕ) < (k + 1 : ℕ) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)
    have hdiff_k := hcont.differentiableOn_iteratedDerivWithin (mod_cast h1) (uniqueDiffOn_Ici t₀)
    have hsub : Set.Ici t₁ ⊆ Set.Ici t₀ := Set.Ici_subset_Ici.mpr ht
    have hd0 : HasDerivWithinAt (iteratedDerivWithin k u (Set.Ici t₀))
        (iteratedDerivWithin (k + 1) u (Set.Ici t₀) t) (Set.Ici t₀) t := by
      rw [iteratedDerivWithin_succ]; exact (hdiff_k t (hsub hxt)).hasDerivWithinAt
    rw [iteratedDerivWithin_succ]
    exact ((hd0.mono hsub).congr (fun _ hx ↦ ih (Nat.le_of_lt hlt) hx)
      (ih (Nat.le_of_lt hlt) hxt)).derivWithin (uniqueDiffOn_Ici t₁ t hxt)

/-- Restriction of a half-line Carathéodory derivative from `[t₀, ∞)` to `[t₁, ∞)` for `t₀ ≤ t₁`. -/
theorem HasCaratheodoryDerivOn.mono_t₀ {n : ℕ} {u g : ℝ → ℝ} {t₀ t₁ : ℝ}
    (h : HasCaratheodoryDerivOn n u g t₀) (ht : t₀ ≤ t₁) :
    HasCaratheodoryDerivOn n u g t₁ := by
  rcases h with ⟨hn, hu, hint⟩
  refine ⟨hn, hu.mono (Set.Ici_subset_Ici.mpr ht), fun a b ha hab ↦ ?_⟩
  rcases hint a b (le_trans ht ha) hab with ⟨hi, heq⟩
  rw [iteratedDerivWithin_Ici_eq_of_le ht hu le_rfl (le_trans ha hab),
    iteratedDerivWithin_Ici_eq_of_le ht hu le_rfl ha]; exact ⟨hi, heq⟩

private lemma contDiffOn_one_iteratedDerivWithin {m : ℕ} {u : ℝ → ℝ} {t₀ : ℝ}
    (hu : ContDiffOn ℝ (m + 1 : ℕ) u (Set.Ici t₀)) :
    ContDiffOn ℝ 1 (iteratedDerivWithin m u (Set.Ici t₀)) (Set.Ici t₀) := by
  induction m generalizing u with
  | zero => simpa only [iteratedDerivWithin_zero, zero_add, Nat.cast_one] using hu
  | succ m ih =>
    rw [iteratedDerivWithin_succ']; exact ih (hu.derivWithin (uniqueDiffOn_Ici t₀) (by norm_cast))

/-- Any `n`-times continuously differentiable function (`1 ≤ n`) on `[t₀, ∞)` has Carathéodory
`n`-th derivative `iteratedDerivWithin n u (Set.Ici t₀)` on `[t₀, ∞)`. -/
theorem HasCaratheodoryDerivOn.of_contDiffOn {n : ℕ} {u : ℝ → ℝ} {t₀ : ℝ}
    (hn : 1 ≤ n) (hu : ContDiffOn ℝ n u (Set.Ici t₀)) :
    HasCaratheodoryDerivOn n u (iteratedDerivWithin n u (Set.Ici t₀)) t₀ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hn)
  refine ⟨hn, hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (Nat.le_succ m))), ?_⟩
  have hlt : (m : WithTop ℕ) < (m + 1 : ℕ) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self m)
  have hdiff := hu.differentiableOn_iteratedDerivWithin (mod_cast hlt) (uniqueDiffOn_Ici t₀)
  have hcont_g : ContinuousOn (iteratedDerivWithin (m + 1) u (Set.Ici t₀)) (Set.Ici t₀) := by
    rw [iteratedDerivWithin_succ]
    exact (contDiffOn_one_iteratedDerivWithin hu).continuousOn_derivWithin
      (uniqueDiffOn_Ici t₀) le_rfl
  intro a b ha hab; have hsub : Set.Icc a b ⊆ Set.Ici t₀ := fun _ hx ↦ le_trans ha hx.1
  refine ⟨(hcont_g.mono hsub).intervalIntegrable_of_Icc hab,
    (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hdiff.continuousOn.mono hsub)
      (fun x hx ↦ ?_) ((hcont_g.mono hsub).intervalIntegrable_of_Icc hab)).symm⟩
  rw [iteratedDerivWithin_succ]
  exact ((hdiff x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).hasDerivWithinAt).hasDerivAt
    (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) fun _ hy ↦ hsub ⟨le_of_lt hy.1, le_of_lt hy.2⟩)

private lemma HasCaratheodoryDerivOn.derivWithin_succ {k : ℕ} {u g : ℝ → ℝ} {t₀ : ℝ}
    (h : HasCaratheodoryDerivOn (k + 2) u g t₀) :
    HasCaratheodoryDerivOn (k + 1) (derivWithin u (Set.Ici t₀)) g t₀ := by
  rcases h with ⟨_, hu, hint⟩
  refine ⟨Nat.le_add_left 1 k, hu.derivWithin (uniqueDiffOn_Ici t₀) le_rfl, fun a b ha hab ↦ ?_⟩
  rcases hint a b ha hab with ⟨hi, heq⟩; rw [← iteratedDerivWithin_succ']; exact ⟨hi, heq⟩

/-! ### 2. Tail and Forward Polynomial Integral Operators -/

/-- Tail polynomial integral operator `J_m[g](t) = ∫ s in (t, ∞), ((s - t)^m / m!) * g s`. -/
@[expose] noncomputable def tailPolyIntegral (m : ℕ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in Set.Ioi t, ((s - t) ^ m / (m.factorial : ℝ)) * g s

/-- Unfolded definitional equality for `ODE.tailPolyIntegral`. -/
theorem tailPolyIntegral_def (m : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    tailPolyIntegral m g t = ∫ s in Set.Ioi t, ((s - t) ^ m / (m.factorial : ℝ)) * g s := rfl

@[simp, grind =]
theorem tailPolyIntegral_apply (m : ℕ) (g : ℝ → ℝ) (t : ℝ) :
    tailPolyIntegral m g t = ∫ s in Set.Ioi t, ((s - t) ^ m / (m.factorial : ℝ)) * g s := rfl

/-- Forward polynomial integral operator `I_m[g](a, t) = ∫ s in a..t, ((t - s)^m / m!) * g s`. -/
@[expose] noncomputable def forwardPolyIntegral (m : ℕ) (g : ℝ → ℝ) (a t : ℝ) : ℝ :=
  ∫ s in a..t, ((t - s) ^ m / (m.factorial : ℝ)) * g s

/-- Unfolded definitional equality for `ODE.forwardPolyIntegral`. -/
theorem forwardPolyIntegral_def (m : ℕ) (g : ℝ → ℝ) (a t : ℝ) :
    forwardPolyIntegral m g a t = ∫ s in a..t, ((t - s) ^ m / (m.factorial : ℝ)) * g s := rfl

@[simp, grind =]
theorem forwardPolyIntegral_apply (m : ℕ) (g : ℝ → ℝ) (a t : ℝ) :
    forwardPolyIntegral m g a t = ∫ s in a..t, ((t - s) ^ m / (m.factorial : ℝ)) * g s := rfl

/-! ### 3. Differentiation and Carathéodory Realization of Tail Integrals -/

private lemma pow_le_one_add_pow {x : ℝ} (hx : 0 ≤ x) {k m : ℕ} (hkm : k ≤ m) :
    x ^ k ≤ 1 + x ^ m := by
  rcases le_total x 1 with h1 | h1
  · linarith [pow_le_one₀ hx h1 (n := k), pow_nonneg hx m]
  · linarith [pow_le_pow_right₀ h1 hkm]

private lemma integrableOn_Ioi_dominator {m : ℕ} {g : ℝ → ℝ} {T : ℝ}
    (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    IntegrableOn (fun s ↦ (1 + (s - T) ^ m) * ‖g s‖) (Set.Ioi T) := by
  have h_ioc : IntegrableOn (fun s ↦ ‖g s‖) (Set.Ioc T (T + 1)) :=
    (((hloc.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc).mono_set
      Set.Ioc_subset_Icc_self).norm
  have h_ioi1 : IntegrableOn (fun s ↦ ‖g s‖) (Set.Ioi (T + 1)) := by
    refine (hmom.mono_set (Set.Ioi_subset_Ioi (by linarith))).mono'
      (hloc.aestronglyMeasurable.norm.mono_measure (Measure.restrict_mono
        (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr (by linarith))) le_rfl)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    calc ‖g s‖ = 1 * ‖g s‖ := (one_mul _).symm
      _ ≤ (s - T) ^ m * ‖g s‖ :=
        mul_le_mul_of_nonneg_right (one_le_pow₀ (by linarith [show T + 1 < s from hs]))
          (norm_nonneg _)
  have h_norm : IntegrableOn (fun s ↦ ‖g s‖) (Set.Ioi T) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi (by linarith : T ≤ T + 1)]; exact h_ioc.union h_ioi1
  refine (h_norm.add hmom).congr_fun (fun s _ ↦ by simp only [Pi.add_apply]; ring) measurableSet_Ioi

/-- If `g` is locally integrable on `[T, ∞)` and `(s - T)^m * ‖g s‖` is integrable on `(T, ∞)`,
then `s ↦ ((s - t)^k / k!) * g s` is integrable on `(t, ∞)` for every `k ≤ m` and `t ≥ T`. -/
theorem tailPolyIntegral_integrableOn {k m : ℕ} {g : ℝ → ℝ} {T t : ℝ}
    (hkm : k ≤ m) (hTt : T ≤ t) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    IntegrableOn (fun s ↦ ((s - t) ^ k / (k.factorial : ℝ)) * g s) (Set.Ioi t) := by
  have hdom := ((integrableOn_Ioi_dominator hloc hmom).mono_set
    (Set.Ioi_subset_Ioi hTt)).const_mul ((k.factorial : ℝ)⁻¹)
  have hg : AEStronglyMeasurable g (volume.restrict (Set.Ioi t)) :=
    hloc.aestronglyMeasurable.mono_measure
      (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hTt)) le_rfl)
  refine hdom.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
  have hsT : 0 ≤ s - T := by linarith [show t < s from hs]
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (pow_nonneg hts k) (Nat.cast_nonneg _)),
    div_eq_inv_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (le_trans (pow_le_pow_left₀ hts (by linarith) k) (pow_le_one_add_pow hsT hkm))
    (norm_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma integrableOn_moment_of_le {k m : ℕ} {g : ℝ → ℝ} {T : ℝ}
    (hkm : k ≤ m) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    IntegrableOn (fun s ↦ (s - T) ^ k * ‖g s‖) (Set.Ioi T) := by
  refine ((tailPolyIntegral_integrableOn hkm le_rfl hloc hmom).norm.const_mul
    (k.factorial : ℝ)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [norm_mul, Real.norm_of_nonneg
    (div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hs)) k) (Nat.cast_nonneg _))]
  field_simp [hfac]

/-- Under the moment integrability hypothesis `∫ s in (T, ∞), (s - T)^m * ‖g s‖ < ∞`, the tail
polynomial integral `J_k[g](t)` tends to `0` as `t → ∞` for every `k ≤ m`. -/
theorem tendsto_tailPolyIntegral_atTop {k m : ℕ} {g : ℝ → ℝ} {T : ℝ}
    (hkm : k ≤ m) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    Tendsto (tailPolyIntegral k g) atTop (𝓝 0) := by
  let h : ℝ → ℝ := fun s ↦ ((k.factorial : ℝ)⁻¹) * ((1 + |s - T| ^ m) * ‖g s‖)
  have hh_nonneg : ∀ x, 0 ≤ h x := fun x ↦ by dsimp only [h]; positivity
  have hh_int : IntegrableOn h (Set.Ioi T) :=
    IntegrableOn.congr_fun ((integrableOn_Ioi_dominator hloc hmom).const_mul ((k.factorial : ℝ)⁻¹))
      (fun s hs ↦ by dsimp only [h]; rw [abs_of_nonneg (sub_nonneg.mpr (le_of_lt hs))])
      measurableSet_Ioi
  have h_tendsto_ind :
      Tendsto (fun t ↦ ∫ s in Set.Ioi T, (Set.Ioi t).indicator h s) atTop (𝓝 0) := by
    rw [← show (∫ _ in Set.Ioi T, (0 : ℝ)) = 0 by simp]
    refine tendsto_integral_filter_of_dominated_convergence
      (F := fun t s ↦ (Set.Ioi t).indicator h s) (bound := h)
      (by filter_upwards [eventually_ge_atTop T] with t _
          exact hh_int.aestronglyMeasurable.indicator measurableSet_Ioi)
      (by filter_upwards [eventually_ge_atTop T] with t _
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          rw [Real.norm_of_nonneg (Set.indicator_nonneg (fun x _ ↦ hh_nonneg x) _)]
          by_cases hs : s ∈ Set.Ioi t <;> simp [hs, hh_nonneg s]) hh_int
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with s _
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [eventually_ge_atTop s] with t ht; simp [Set.notMem_Ioi.mpr ht])
  refine squeeze_zero_norm' ?_ (h_tendsto_ind.congr' (by
    filter_upwards [eventually_ge_atTop T] with t ht
    rw [setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right ht]))
  filter_upwards [eventually_ge_atTop T] with t ht
  refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (tailPolyIntegral_integrableOn hkm ht hloc hmom).norm
    (hh_int.mono_set (Set.Ioi_subset_Ioi ht)) measurableSet_Ioi fun s hs ↦ ?_)
  have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
  have hsT : 0 ≤ s - T := by linarith [show t < s from hs]
  dsimp only [h]
  rw [norm_mul, Real.norm_of_nonneg (div_nonneg (pow_nonneg hts k) (Nat.cast_nonneg _)),
    div_eq_inv_mul, mul_assoc, abs_of_nonneg hsT]; exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_trans (pow_le_pow_left₀ hts (by linarith) k)
      (pow_le_one_add_pow hsT hkm)) (norm_nonneg _)) (inv_nonneg.mpr (Nat.cast_nonneg _))

private lemma intervalIntegral_sub_pow_div_factorial (k : ℕ) (a b s : ℝ) :
    ∫ r in a..b, (s - r) ^ k / (k.factorial : ℝ) =
      ((s - a) ^ (k + 1) - (s - b) ^ (k + 1)) / ((k + 1).factorial : ℝ) := by
  have hderiv : ∀ r ∈ Set.uIcc a b,
      HasDerivAt (fun x ↦ -((s - x) ^ (k + 1) / ((k + 1).factorial : ℝ)))
        ((s - r) ^ k / (k.factorial : ℝ)) r := fun r _ ↦ by
    refine (((((hasDerivAt_id r).const_sub s).pow (k + 1)).div_const
      ((k + 1).factorial : ℝ)).neg).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [id_eq, Nat.add_sub_cancel]; have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk, hfac]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) a b)]; ring

private lemma tailPolyIntegral_succ_sub {k : ℕ} {g : ℝ → ℝ} {T t₁ t₂ : ℝ}
    (hTt : T ≤ t₁) (ht : t₁ ≤ t₂) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ (k + 1) * ‖g s‖) (Set.Ioi T)) :
    tailPolyIntegral (k + 1) g t₁ - tailPolyIntegral (k + 1) g t₂ =
      ∫ r in t₁..t₂, tailPolyIntegral k g r := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc t₁ t₂)
  let ν : Measure ℝ := volume.restrict (Set.Ioi t₁)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 < p.2}
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ ((p.2 - p.1) ^ k / (k.factorial : ℝ)) * g p.2
  have hg_ν : AEStronglyMeasurable g ν := hloc.aestronglyMeasurable.mono_measure
    (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr hTt)) le_rfl)
  have h_dom_s : Integrable (fun s ↦ ((s - t₁) ^ k / (k.factorial : ℝ)) * ‖g s‖) ν := by
    refine (tailPolyIntegral_integrableOn (Nat.le_succ k) hTt hloc hmom).norm.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    rw [norm_mul, Real.norm_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hs)) k)
      (Nat.cast_nonneg k.factorial))]
  have hF_int : Integrable F (μ.prod ν) := by
    refine (Integrable.mul_prod (integrableOn_const (C := 1) (hs := measure_Ioc_lt_top.ne))
      h_dom_s).mono' (AEStronglyMeasurable.indicator
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_ν.comp_snd)
        (measurableSet_lt measurable_fst measurable_snd)) ?_
    dsimp only [μ, ν]; rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioi)] with p ⟨hr, hs⟩
    rw [one_mul]; by_cases hlt : p ∈ S
    · have hpr : 0 ≤ p.2 - p.1 := sub_nonneg.mpr (le_of_lt hlt)
      simp only [F, Set.indicator_of_mem hlt]; rw [norm_mul, Real.norm_of_nonneg
        (div_nonneg (pow_nonneg hpr k) (Nat.cast_nonneg k.factorial))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hpr (by linarith [hr.1]) k) (Nat.cast_nonneg k.factorial)) (norm_nonneg _)
    · simp only [F, Set.indicator_of_notMem hlt, norm_zero]
      exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hs)) k)
        (Nat.cast_nonneg k.factorial)) (norm_nonneg _)
  have h_lhs : ∫ s, ∫ r, F (r, s) ∂μ ∂ν =
      tailPolyIntegral (k + 1) g t₁ - tailPolyIntegral (k + 1) g t₂ := by
    let f₁ : ℝ → ℝ := fun s ↦ ((s - t₁) ^ (k + 1) / ((k + 1).factorial : ℝ)) * g s
    let f₂ : ℝ → ℝ := fun s ↦ ((s - t₂) ^ (k + 1) / ((k + 1).factorial : ℝ)) * g s
    have h_inner : ∀ s ∈ Set.Ioi t₁, ∫ r, F (r, s) ∂μ = f₁ s - (Set.Ioi t₂).indicator f₂ s := by
      intro s hs; by_cases hs2 : s ≤ t₂
      · rw [Set.indicator_of_notMem (Set.notMem_Ioi.mpr hs2), sub_zero]
        have h_ind : (Set.Ioc t₁ t₂).indicator (fun r ↦ F (r, s)) =
            (Set.Ioo t₁ s).indicator (fun r ↦ ((s - r) ^ k / (k.factorial : ℝ)) * g s) := by
          ext r; simp only [F, S, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo, Set.mem_ofPred_eq]
          split_ifs <;> first | rfl | grind
        dsimp only [μ, f₁]
        rw [← integral_indicator measurableSet_Ioc, h_ind, integral_indicator measurableSet_Ioo,
          setIntegral_congr_set Ioo_ae_eq_Ioc, integral_mul_const,
          ← intervalIntegral.integral_of_le (le_of_lt hs), intervalIntegral_sub_pow_div_factorial,
          sub_self, zero_pow (Nat.succ_ne_zero k), sub_zero]
      · push Not at hs2; rw [Set.indicator_of_mem hs2]
        have h_ind : ∀ r ∈ Set.Ioc t₁ t₂, F (r, s) = ((s - r) ^ k / (k.factorial : ℝ)) * g s :=
          fun r hr ↦ by
            simp [F, Set.indicator_of_mem (show (r, s) ∈ S from lt_of_le_of_lt hr.2 hs2)]
        dsimp only [f₁, f₂]
        rw [setIntegral_congr_fun measurableSet_Ioc h_ind, integral_mul_const,
          ← intervalIntegral.integral_of_le ht, intervalIntegral_sub_pow_div_factorial]; ring
    have h_int2_ind : IntegrableOn ((Set.Ioi t₂).indicator f₂) (Set.Ioi t₁) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioi, IntegrableOn,
        Measure.restrict_restrict measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_left ht]
      exact tailPolyIntegral_integrableOn le_rfl (le_trans hTt ht) hloc hmom
    rw [setIntegral_congr_fun measurableSet_Ioi h_inner,
      integral_sub (tailPolyIntegral_integrableOn le_rfl hTt hloc hmom) h_int2_ind,
      setIntegral_indicator measurableSet_Ioi, Set.Ioi_inter_Ioi, max_eq_right ht]; rfl
  have h_rhs : ∫ r, ∫ s, F (r, s) ∂ν ∂μ = ∫ r in t₁..t₂, tailPolyIntegral k g r := by
    rw [intervalIntegral.integral_of_le ht]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    dsimp only [ν, tailPolyIntegral]; rw [← integral_indicator measurableSet_Ioi]
    have h_ind : (Set.Ioi t₁).indicator (fun s ↦ F (r, s)) =
        (Set.Ioi r).indicator (fun s ↦ ((s - r) ^ k / (k.factorial : ℝ)) * g s) := by
      ext s; simp only [F, S, Set.indicator_apply, Set.mem_Ioi, Set.mem_ofPred_eq]
      have hr1 : t₁ < r := hr.1; split_ifs <;> first | rfl | exfalso; linarith
    rw [h_ind, integral_indicator measurableSet_Ioi]
  rw [← h_lhs, ← h_rhs, ← integral_prod_symm F hF_int, integral_prod F hF_int]

private lemma tailPolyIntegral_succ_sub_any {k : ℕ} {g : ℝ → ℝ} {T t₁ t₂ : ℝ}
    (ht1 : T ≤ t₁) (ht2 : T ≤ t₂) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ (k + 1) * ‖g s‖) (Set.Ioi T)) :
    tailPolyIntegral (k + 1) g t₂ - tailPolyIntegral (k + 1) g t₁ =
      ∫ r in t₁..t₂, -tailPolyIntegral k g r := by
  rw [intervalIntegral.integral_neg]; rcases le_total t₁ t₂ with hle | hle
  · rw [← tailPolyIntegral_succ_sub ht1 hle hloc hmom]; ring
  · rw [intervalIntegral.integral_symm, ← tailPolyIntegral_succ_sub ht2 hle hloc hmom]; ring

private lemma hasDerivWithinAt_of_integral_sub {F f : ℝ → ℝ} {T t : ℝ} (ht : T ≤ t)
    (hf_cont : ContinuousOn f (Set.Ici T))
    (hsub : ∀ y ∈ Set.Ici T, F y - F t = ∫ r in t..y, f r) :
    HasDerivWithinAt F (f t) (Set.Ici T) t := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hf_cont t ht) (c / 2) (half_pos hc)
  filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ_pos), self_mem_nhdsWithin]
    with y hy hyT
  have hy_dist : dist y t < δ := Metric.mem_ball.mp hy
  have h_bound : ∀ r ∈ Set.uIoc t y, ‖f r - f t‖ ≤ c / 2 := fun r hr ↦ by
    have hr_icc : r ∈ Set.uIcc t y := Set.uIoc_subset_uIcc hr
    have hr_dist : dist r t < δ := by
      rw [Real.dist_eq, abs_lt] at hy_dist ⊢
      rcases Set.mem_uIcc.mp hr_icc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith
    exact le_of_lt (hδ ((convex_Ici T).ordConnected.uIcc_subset ht hyT hr_icc) hr_dist)
  have h_const : ∫ _ in t..y, f t = (y - t) • f t := by
    simp [intervalIntegral.integral_const, smul_eq_mul]
  rw [show F y - F t - (y - t) • f t = ∫ r in t..y, (f r - f t) by
    rw [hsub y hyT, ← h_const, intervalIntegral.integral_sub
      ((hf_cont.mono ((convex_Ici T).ordConnected.uIcc_subset ht hyT)).intervalIntegrable)
      intervalIntegrable_const]]
  calc ‖∫ r in t..y, (f r - f t)‖
      ≤ (c / 2) * |y - t| := intervalIntegral.norm_integral_le_of_norm_le_const h_bound
    _ ≤ c * ‖y - t‖ := by rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (y - t)]

private lemma continuousOn_tailPolyIntegral {k m : ℕ} {g : ℝ → ℝ} {T : ℝ}
    (hkm : k ≤ m) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    ContinuousOn (tailPolyIntegral k g) (Set.Ici T) := by
  induction k with
  | zero =>
    have h_intT : IntegrableOn g (Set.Ioi T) := by
      simpa using tailPolyIntegral_integrableOn (Nat.zero_le m) le_rfl hloc hmom
    let g' : ℝ → ℝ := (Set.Ici T).indicator g
    have hg' : Integrable g' volume := (integrable_indicator_iff measurableSet_Ici).mpr
        ((integrableOn_Ici_iff_integrableOn_Ioi' (by simp)).mpr h_intT)
    have h_cont : ContinuousOn (fun y ↦ (∫ s in Set.Ioi T, g s) - ∫ s in T..y, g' s) (Set.Ici T) :=
      continuousOn_const.sub
        (intervalIntegral.continuous_primitive (fun _ _ ↦ hg'.intervalIntegrable) T).continuousOn
    refine h_cont.congr fun y hy ↦ ?_; rw [tailPolyIntegral_apply]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    have h_int_eq : (∫ s in T..y, g s) = ∫ s in T..y, g' s := by
      rw [intervalIntegral.integral_of_le hy, intervalIntegral.integral_of_le hy]
      exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦
        (Set.indicator_of_mem (le_of_lt hs.1) g).symm
    rw [← h_int_eq, ← intervalIntegral.integral_Ioi_sub_Ioi h_intT hy]; ring
  | succ k ih =>
    exact fun t ht ↦ (hasDerivWithinAt_of_integral_sub ht (ih (Nat.le_of_succ_le hkm)).neg
      (fun y hy ↦ tailPolyIntegral_succ_sub_any ht hy hloc
        (integrableOn_moment_of_le hkm hloc hmom))).continuousWithinAt

/-- For `1 ≤ m` and `t ≥ T`, `tailPolyIntegral m g` has derivative within `[T, ∞)` at `t` equal
to `-tailPolyIntegral (m - 1) g t`. -/
theorem hasDerivWithinAt_tailPolyIntegral {m : ℕ} {g : ℝ → ℝ} {T t : ℝ}
    (hm : 1 ≤ m) (hTt : T ≤ t) (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    HasDerivWithinAt (tailPolyIntegral m g) (-tailPolyIntegral (m - 1) g t) (Set.Ici T) t := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  simp only [Nat.succ_sub_one]; exact hasDerivWithinAt_of_integral_sub hTt
    (continuousOn_tailPolyIntegral (Nat.le_succ k) hloc hmom).neg
    (fun y hy ↦ tailPolyIntegral_succ_sub_any hTt hy hloc hmom)

/-- Carathéodory realization of tail polynomial integrals: setting
`y(t) = (-1)^{m+1} J_m[g](t)`, `y` has Carathéodory `(m + 1)`-th derivative `g` on `[T, ∞)` with
`y^{(j)}(t) = (-1)^{m+1-j} J_{m-j}[g](t)` for all `j ≤ m` and `t ≥ T`. -/
theorem hasCaratheodoryDerivOn_tailPolyIntegral {m : ℕ} {g : ℝ → ℝ} {T : ℝ}
    (hloc : LocallyIntegrableOn g (Set.Ici T))
    (hmom : IntegrableOn (fun s ↦ (s - T) ^ m * ‖g s‖) (Set.Ioi T)) :
    HasCaratheodoryDerivOn (m + 1) (fun t ↦ (-1 : ℝ) ^ (m + 1) * tailPolyIntegral m g t) g T ∧
      ∀ j ≤ m, ∀ t ≥ T,
        iteratedDerivWithin j (fun t ↦ (-1 : ℝ) ^ (m + 1) * tailPolyIntegral m g t) (Set.Ici T) t =
          (-1 : ℝ) ^ (m + 1 - j) * tailPolyIntegral (m - j) g t := by
  let y : ℝ → ℝ := fun t ↦ (-1 : ℝ) ^ (m + 1) * tailPolyIntegral m g t
  have h_iter : ∀ j ≤ m, ∀ t ≥ T, iteratedDerivWithin j y (Set.Ici T) t =
        (-1 : ℝ) ^ (m + 1 - j) * tailPolyIntegral (m - j) g t := by
    intro j; induction j with
    | zero => intro _ t _; simp [y]
    | succ j ih =>
      intro hjm t ht; have hj_lt : j < m := Nat.lt_of_succ_le hjm
      have hd_tail := hasDerivWithinAt_tailPolyIntegral (by omega : 1 ≤ m - j) ht hloc
        (integrableOn_moment_of_le (Nat.sub_le m j) hloc hmom)
      have hd_y : HasDerivWithinAt (iteratedDerivWithin j y (Set.Ici T))
          ((-1 : ℝ) ^ (m + 1 - (j + 1)) * tailPolyIntegral (m - (j + 1)) g t) (Set.Ici T) t := by
        refine ((hd_tail.const_mul ((-1 : ℝ) ^ (m + 1 - j))).congr
          (fun r hr ↦ ih (Nat.le_of_lt hj_lt) r hr) (ih (Nat.le_of_lt hj_lt) t ht)).congr_deriv ?_
        have h_exp : m + 1 - j = (m + 1 - (j + 1)) + 1 := by omega
        have h_sub : m - j - 1 = m - (j + 1) := by omega
        rw [h_exp, h_sub, pow_succ]; ring
      rw [iteratedDerivWithin_succ]; exact hd_y.derivWithin (uniqueDiffOn_Ici T t ht)
  have h_diff_iter : ∀ r < m,
      DifferentiableOn ℝ (iteratedDerivWithin r y (Set.Ici T)) (Set.Ici T) := by
    intro r hr t ht
    have h_eq_r : Set.EqOn (iteratedDerivWithin r y (Set.Ici T))
        (fun x ↦ (-1 : ℝ) ^ (m + 1 - r) * tailPolyIntegral (m - r) g x) (Set.Ici T) :=
      fun x hx ↦ h_iter r (Nat.le_of_lt hr) x hx
    exact (((hasDerivWithinAt_tailPolyIntegral (by omega : 1 ≤ m - r) ht hloc
      (integrableOn_moment_of_le (Nat.sub_le m r) hloc hmom)).const_mul _).congr
      h_eq_r (h_eq_r ht)).differentiableWithinAt
  have h_cont_diff : ∀ j ≤ m,
      ContDiffOn ℝ (j : WithTop ℕ∞) (iteratedDerivWithin (m - j) y (Set.Ici T)) (Set.Ici T) := by
    intro j; induction j with
    | zero =>
      intro _; rw [Nat.cast_zero, contDiffOn_zero, Nat.sub_zero]
      exact ((continuousOn_tailPolyIntegral (Nat.zero_le m) hloc hmom).const_mul
        ((-1 : ℝ) ^ (m + 1 - m))).congr (fun t ht ↦ by simpa using h_iter m le_rfl t ht)
    | succ j ih =>
      intro hjm; have h_step := ih (Nat.le_of_succ_le hjm)
      have h_sub_eq : m - j = (m - (j + 1)) + 1 := by omega
      rw [h_sub_eq, iteratedDerivWithin_succ] at h_step
      have h_cast : (((j + 1 : ℕ) : WithTop ℕ∞)) = (j : WithTop ℕ∞) + 1 := by norm_cast
      rw [h_cast, contDiffOn_succ_iff_derivWithin (uniqueDiffOn_Ici T)]
      exact ⟨h_diff_iter (m - (j + 1)) (by omega), by simp, h_step⟩
  refine ⟨⟨Nat.le_add_left 1 m, ?_, fun a b ha hab ↦ ?_⟩, h_iter⟩
  · simpa only [Nat.sub_self, iteratedDerivWithin_zero, Nat.add_sub_cancel] using
      h_cont_diff m le_rfl
  · have h_intT : IntegrableOn g (Set.Ioi T) := by
      simpa using tailPolyIntegral_integrableOn (Nat.zero_le m) le_rfl hloc hmom
    refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr
      (h_intT.mono_set (Set.Ioc_subset_Ioi_self.trans (Set.Ioi_subset_Ioi ha))), ?_⟩
    simp only [Nat.add_sub_cancel]; rw [h_iter m le_rfl b (le_trans ha hab), h_iter m le_rfl a ha]
    simp only [Nat.sub_self, Nat.add_sub_cancel_left, pow_one, tailPolyIntegral_apply, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    rw [← intervalIntegral.integral_Ioi_sub_Ioi (h_intT.mono_set (Set.Ioi_subset_Ioi ha)) hab]; ring

/-! ### 4. Forward Repeated Integration (Cauchy Taylor Remainder) -/

private lemma intervalIntegral_pow_sub_div_factorial (k : ℕ) (r t : ℝ) :
    ∫ s in r..t, (s - r) ^ k / (k.factorial : ℝ) =
      (t - r) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
  have hderiv : ∀ s ∈ Set.uIcc r t,
      HasDerivAt (fun x ↦ (x - r) ^ (k + 1) / ((k + 1).factorial : ℝ))
        ((s - r) ^ k / (k.factorial : ℝ)) s := fun s _ ↦ by
    refine (((((hasDerivAt_id s).sub_const r).pow (k + 1)).div_const
      ((k + 1).factorial : ℝ))).congr_deriv ?_
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    simp only [id_eq, Nat.add_sub_cancel]; have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk, hfac]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) r t)]; simp

private lemma intervalIntegral_forwardPolyIntegral (k : ℕ) {g : ℝ → ℝ} {a t : ℝ}
    (hat : a ≤ t) (hg : IntervalIntegrable g volume a t) :
    ∫ s in a..t, forwardPolyIntegral k g a s = forwardPolyIntegral (k + 1) g a t := by
  let μ : Measure ℝ := volume.restrict (Set.Ioc a t)
  let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let F : ℝ × ℝ → ℝ := S.indicator fun p ↦ ((p.1 - p.2) ^ k / (k.factorial : ℝ)) * g p.2
  have hg_μ : Integrable g μ := by have h1 := hg.def'; rwa [Set.uIoc_of_le hat] at h1
  have hF_int : Integrable F (μ.prod μ) := by
    refine (Integrable.mul_prod
      (integrableOn_const (C := (t - a) ^ k / (k.factorial : ℝ)) (hs := measure_Ioc_lt_top.ne))
      hg_μ.norm).mono' (AEStronglyMeasurable.indicator
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul
          (hg_μ.comp_snd (μ := μ)).aestronglyMeasurable)
        (measurableSet_lt measurable_snd measurable_fst)) ?_
    dsimp only [μ]; rw [Measure.prod_restrict]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod measurableSet_Ioc)] with p ⟨hs, hr⟩
    by_cases hlt : p ∈ S
    · have hsr : 0 ≤ p.1 - p.2 := sub_nonneg.mpr (le_of_lt hlt)
      simp only [F, Set.indicator_of_mem hlt]; rw [norm_mul, Real.norm_of_nonneg
        (div_nonneg (pow_nonneg hsr k) (Nat.cast_nonneg k.factorial))]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (pow_le_pow_left₀ hsr (by linarith [hs.2, hr.1]) k) (Nat.cast_nonneg k.factorial))
        (norm_nonneg _)
    · simp only [F, Set.indicator_of_notMem hlt, norm_zero]
      exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hat) k)
        (Nat.cast_nonneg k.factorial)) (norm_nonneg _)
  have h_lhs : ∫ s, ∫ r, F (s, r) ∂μ ∂μ = ∫ s in a..t, forwardPolyIntegral k g a s := by
    rw [intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
    dsimp only [μ, forwardPolyIntegral]
    rw [intervalIntegral.integral_of_le (le_of_lt hs.1), ← integral_indicator measurableSet_Ioc]
    have h_ind : (Set.Ioc a t).indicator (fun r ↦ F (s, r)) =
        (Set.Ioo a s).indicator (fun r ↦ ((s - r) ^ k / (k.factorial : ℝ)) * g r) := by
      ext r; simp only [F, S, Set.indicator_apply, Set.mem_Ioc, Set.mem_Ioo, Set.mem_ofPred_eq]
      have hs2 : s ≤ t := hs.2; split_ifs <;> first | rfl | grind
    rw [h_ind, integral_indicator measurableSet_Ioo, setIntegral_congr_set Ioo_ae_eq_Ioc]
  have h_rhs : ∫ r, ∫ s, F (s, r) ∂μ ∂μ = forwardPolyIntegral (k + 1) g a t := by
    rw [forwardPolyIntegral_apply, intervalIntegral.integral_of_le hat]
    refine setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ ?_
    dsimp only [μ]; rw [← integral_indicator measurableSet_Ioc]
    have h_ind : (Set.Ioc a t).indicator (fun s ↦ F (s, r)) =
        (Set.Ioc r t).indicator (fun s ↦ ((s - r) ^ k / (k.factorial : ℝ)) * g r) := by
      ext s; simp only [F, S, Set.indicator_apply, Set.mem_Ioc, Set.mem_ofPred_eq]
      have hr1 : a < r := hr.1; split_ifs <;> first | rfl | grind
    rw [h_ind, integral_indicator measurableSet_Ioc, integral_mul_const,
      ← intervalIntegral.integral_of_le hr.2, intervalIntegral_pow_sub_div_factorial]
  rw [← h_lhs, ← h_rhs, ← integral_prod F hF_int, integral_prod_symm F hF_int]

private lemma intervalIntegral_sum_range {n : ℕ} {f : ℕ → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ j ∈ Finset.range n, IntervalIntegrable (f j) volume a b) :
    ∫ s in a..b, ∑ j ∈ Finset.range n, f j s = ∑ j ∈ Finset.range n, ∫ s in a..b, f j s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_ii : ∀ m ≤ n, IntervalIntegrable (fun s ↦ ∑ j ∈ Finset.range m, f j s) volume a b := by
      intro m; induction m with
      | zero => intro _; simp [intervalIntegrable_const]
      | succ m ihm =>
        intro hm; simp only [Finset.sum_range_succ]
        exact (ihm (Nat.le_of_succ_le hm)).add (hf m (Finset.mem_range.mpr (by omega)))
    simp only [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add (h_ii n le_rfl) (hf n (Finset.self_mem_range_succ n)),
      ih (fun j hj ↦ hf j (Finset.mem_range_succ_iff.mpr (Nat.le_of_lt (Finset.mem_range.mp hj))))]

/-- Cauchy's forward Taylor remainder formula for a function `u` with Carathéodory `n`-th
derivative `g` on `[t₀, ∞)`: for every `t ≥ t₀`,
`u(t) - ∑_{j < n} u^{(j)}(t₀) (t - t₀)^j / j! = I_{n-1}[g](t₀, t)`. -/
theorem forwardPolyIntegral_eq_sub_taylor {n : ℕ} {u g : ℝ → ℝ} {t₀ t : ℝ}
    (hu : HasCaratheodoryDerivOn n u g t₀) (ht : t₀ ≤ t) :
    u t - ∑ j ∈ Finset.range n,
        iteratedDerivWithin j u (Set.Ici t₀) t₀ * ((t - t₀) ^ j / (j.factorial : ℝ)) =
      forwardPolyIntegral (n - 1) g t₀ t := by
  induction n generalizing u t with
  | zero => rcases hu with ⟨hn, _, _⟩; omega
  | succ m ih =>
    rcases m with _ | k
    · rcases hu with ⟨_, _, hint⟩; rcases hint t₀ t le_rfl ht with ⟨_, heq⟩
      rw [Finset.range_one, Finset.sum_singleton]
      simpa only [Nat.reduceSubDiff, iteratedDerivWithin_zero, pow_zero, Nat.factorial_zero,
        Nat.cast_one, div_one, mul_one, forwardPolyIntegral_apply, one_mul] using heq
    · have hv := hu.derivWithin_succ; rcases hu with ⟨_, hu_c, hint⟩
      have hg_ii : IntervalIntegrable g volume t₀ t := (hint t₀ t le_rfl ht).1
      have h_c1 : ContDiffOn ℝ 1 u (Set.Ici t₀) :=
        hu_c.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega)))
      have h_cont_dv : ContinuousOn (derivWithin u (Set.Ici t₀)) (Set.uIcc t₀ t) := by
        rw [Set.uIcc_of_le ht]
        exact (h_c1.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono (fun _ hx ↦ hx.1)
      have h_ih_s : ∀ s ∈ Set.uIcc t₀ t, forwardPolyIntegral k g t₀ s =
            derivWithin u (Set.Ici t₀) s - ∑ j ∈ Finset.range (k + 1),
                iteratedDerivWithin (j + 1) u (Set.Ici t₀) t₀ *
                  ((s - t₀) ^ j / (j.factorial : ℝ)) := by
        intro s hs; rw [Set.uIcc_of_le ht] at hs
        have h1 := (ih hv hs.1).symm; simp only [Nat.add_sub_cancel] at h1
        rw [h1]; congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [iteratedDerivWithin_succ']
      have h_int_eq : ∫ s in t₀..t, forwardPolyIntegral k g t₀ s =
          (∫ s in t₀..t, derivWithin u (Set.Ici t₀) s) - ∑ j ∈ Finset.range (k + 1),
              iteratedDerivWithin (j + 1) u (Set.Ici t₀) t₀ *
                ((t - t₀) ^ (j + 1) / ((j + 1).factorial : ℝ)) := by
        rw [intervalIntegral.integral_congr h_ih_s,
          intervalIntegral.integral_sub h_cont_dv.intervalIntegrable
            (Continuous.intervalIntegrable (by fun_prop) t₀ t)]; congr 1
        rw [intervalIntegral_sum_range (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) t₀ t)]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral_pow_sub_div_factorial]
      have h_ftc : ∫ s in t₀..t, derivWithin u (Set.Ici t₀) s = u t - u t₀ := by
        have h_du : DifferentiableOn ℝ u (Set.Ici t₀) :=
          (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)).mp h_c1 |>.1
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
          (h_c1.continuousOn.mono (fun _ hx ↦ hx.1)) (fun x hx ↦ ?_) h_cont_dv.intervalIntegrable
        exact (h_du x (le_of_lt hx.1)).hasDerivWithinAt.hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy ↦ le_of_lt hy.1))
      rw [Nat.add_sub_cancel, ← intervalIntegral_forwardPolyIntegral k ht hg_ii, h_int_eq, h_ftc,
        Finset.sum_range_succ']
      simp only [iteratedDerivWithin_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
        mul_one]; ring

/-! ### 5. Kiguradze's Bounded Sign-Monotonicity Lemma -/

private lemma HasCaratheodoryDerivOn.locallyIntegrableOn {n : ℕ} {u g : ℝ → ℝ} {t₀ : ℝ}
    (hu : HasCaratheodoryDerivOn n u g t₀) : LocallyIntegrableOn g (Set.Ici t₀) := by
  intro x hx; have htx : t₀ ≤ x + 1 := by linarith [Set.mem_Ici.mp hx]
  have h_ii := (intervalIntegrable_iff_integrableOn_Ioc_of_le htx).mp
    (hu.2.2 t₀ (x + 1) le_rfl htx).1
  have h_icc_eq : Set.Icc t₀ (x + 1) = {t₀} ∪ Set.Ioc t₀ (x + 1) := by
    ext y; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
    exact ⟨fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm fun hlt ↦ ⟨hlt, h.2⟩,
      fun h ↦ h.elim (fun heq ↦ heq.symm ▸ ⟨le_rfl, htx⟩) fun hioc ↦ ⟨le_of_lt hioc.1, hioc.2⟩⟩
  refine ⟨Set.Ici t₀ ∩ Set.Ioo (x - 1) (x + 1), inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)),
    (h_icc_eq ▸ (integrableOn_singleton (f := g) (x := t₀) (hx := by simp)).union h_ii).mono_set
      fun _ hy ↦ ⟨hy.1, le_of_lt hy.2.2⟩⟩

private lemma intervalIntegral_abs_eq_mul_of_nonneg {g : ℝ → ℝ} {t₀ a b σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hsign : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), 0 ≤ σ * g t)
    (ha : t₀ ≤ a) (hab : a ≤ b) : ∫ s in a..b, |g s| = σ * ∫ s in a..b, g s := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    ← integral_const_mul]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (fun _ (hx : _ ∈ Set.Ioc a b) ↦ le_trans ha (le_of_lt hx.1)) hsign] with s hs
  rcases hσ with rfl | rfl
  · simp only [one_mul] at hs ⊢; exact abs_of_nonneg hs
  · simp only [neg_one_mul, Left.nonneg_neg_iff] at hs ⊢; exact abs_of_nonpos hs

private lemma iteratedDerivWithin_sub_eq_intervalIntegral {m j : ℕ} {u : ℝ → ℝ} {t₀ a b : ℝ}
    (hu : ContDiffOn ℝ m u (Set.Ici t₀)) (hjm : j < m) (ha : t₀ ≤ a) (hab : a ≤ b) :
    iteratedDerivWithin j u (Set.Ici t₀) b - iteratedDerivWithin j u (Set.Ici t₀) a =
      ∫ s in a..b, iteratedDerivWithin (j + 1) u (Set.Ici t₀) s :=
  ((HasCaratheodoryDerivOn.of_contDiffOn (Nat.succ_pos j)
    (hu.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hjm)))).2.2 a b ha hab).2

private lemma exists_gt_of_hasCaratheodoryDerivOn_pos_top {k : ℕ} {u h : ℝ → ℝ} {t₀ t₁ τ : ℝ}
    (hk : 1 ≤ k) (hu : HasCaratheodoryDerivOn (k + 1) u h t₀) (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), 0 ≤ τ * h t)
    (ht₁ : t₀ ≤ t₁) (hpos_top : 0 < τ * iteratedDerivWithin k u (Set.Ici t₀) t₁) (B : ℝ) :
    ∃ t ≥ t₁, max B 0 < τ * u t := by
  let c : ℝ := τ * iteratedDerivWithin k u (Set.Ici t₀) t₁
  let M : ℝ :=
    ∑ j ∈ Finset.range k, |iteratedDerivWithin j u (Set.Ici t₀) t₁| / (j.factorial : ℝ)
  have hM : 0 ≤ M := Finset.sum_nonneg fun _ _ ↦ by positivity
  let t : ℝ := max (t₁ + 1) (t₁ + ((k.factorial : ℝ) / c) * (M + |B| + 1))
  have ht1 : 1 ≤ t - t₁ := by
    linarith [le_max_left (t₁ + 1) (t₁ + ((k.factorial : ℝ) / c) * (M + |B| + 1))]
  have ht2 : ((k.factorial : ℝ) / c) * (M + |B| + 1) ≤ t - t₁ := by
    linarith [le_max_right (t₁ + 1) (t₁ + ((k.factorial : ℝ) / c) * (M + |B| + 1))]
  have htt₁ : t₁ ≤ t := by linarith
  have h_tay := forwardPolyIntegral_eq_sub_taylor (hu.mono_t₀ ht₁) htt₁
  simp only [Nat.add_sub_cancel] at h_tay
  have h_rem_nonneg : 0 ≤ τ * forwardPolyIntegral k h t₁ t := by
    rw [forwardPolyIntegral_apply, intervalIntegral.integral_of_le htt₁, ← integral_const_mul]
    refine setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (fun _ (hx : _ ∈ Set.Ioc t₁ t) ↦ le_trans ht₁ (le_of_lt hx.1)) hsign,
      ae_restrict_mem measurableSet_Ioc] with s hs hsb
    rw [show τ * (((t - s) ^ k / (k.factorial : ℝ)) * h s) =
      ((t - s) ^ k / (k.factorial : ℝ)) * (τ * h s) by ring]
    exact mul_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr hsb.2) k)
      (Nat.cast_nonneg k.factorial)) hs
  have h_lower_sum : -M * (t - t₁) ^ (k - 1) ≤ ∑ j ∈ Finset.range k,
          τ * (iteratedDerivWithin j u (Set.Ici t₀) t₁ * ((t - t₁) ^ j / (j.factorial : ℝ))) := by
    dsimp only [M]; rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hpow : (t - t₁) ^ j ≤ (t - t₁) ^ (k - 1) :=
      pow_le_pow_right₀ ht1 (Nat.le_sub_one_of_lt (Finset.mem_range.mp hj))
    have habs : |τ * iteratedDerivWithin j u (Set.Ici t₀) t₁| =
        |iteratedDerivWithin j u (Set.Ici t₀) t₁| := by rcases hτ with rfl | rfl <;> simp
    have h_term : -(τ * (iteratedDerivWithin j u (Set.Ici t₀) t₁ *
        ((t - t₁) ^ j / (j.factorial : ℝ)))) ≤
        |iteratedDerivWithin j u (Set.Ici t₀) t₁| / (j.factorial : ℝ) * (t - t₁) ^ (k - 1) := by
      calc -(τ * (iteratedDerivWithin j u (Set.Ici t₀) t₁ * ((t - t₁) ^ j / (j.factorial : ℝ))))
          ≤ |τ * (iteratedDerivWithin j u (Set.Ici t₀) t₁ *
              ((t - t₁) ^ j / (j.factorial : ℝ)))| := neg_le_abs _
        _ = |iteratedDerivWithin j u (Set.Ici t₀) t₁| * ((t - t₁) ^ j / (j.factorial : ℝ)) := by
            rw [← mul_assoc, abs_mul, habs,
              abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr htt₁) j) (Nat.cast_nonneg _))]
        _ ≤ |iteratedDerivWithin j u (Set.Ici t₀) t₁| * ((t - t₁) ^ (k - 1) / (j.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _))
              (abs_nonneg _)
        _ = |iteratedDerivWithin j u (Set.Ici t₀) t₁| / (j.factorial : ℝ) * (t - t₁) ^ (k - 1) := by
            ring
    linarith
  have h_tau_u : |B| + 1 ≤ τ * u t := by
    have h_u_eq : u t = (∑ j ∈ Finset.range (k + 1),
        iteratedDerivWithin j u (Set.Ici t₀) t₁ * ((t - t₁) ^ j / (j.factorial : ℝ))) +
        forwardPolyIntegral k h t₁ t := by
      rw [eq_add_of_sub_eq h_tay, add_comm]; congr 1; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [iteratedDerivWithin_Ici_eq_of_le ht₁ hu.2.1
        (by have := Finset.mem_range.mp hj; omega) le_rfl]
    rw [h_u_eq, mul_add, Finset.mul_sum, Finset.sum_range_succ]
    have h_top_eq : τ * (iteratedDerivWithin k u (Set.Ici t₀) t₁ *
        ((t - t₁) ^ k / (k.factorial : ℝ))) =
        (t - t₁) ^ (k - 1) * ((c / (k.factorial : ℝ)) * (t - t₁)) := by
      have hpow_k : (t - t₁) ^ k = (t - t₁) ^ (k - 1) * (t - t₁) := by
        rw [← pow_succ, Nat.sub_add_cancel hk]
      rw [hpow_k]; dsimp only [c]; ring
    have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have h_lin : M + |B| + 1 ≤ (c / (k.factorial : ℝ)) * (t - t₁) := by
      have h1 :=
        mul_le_mul_of_nonneg_left ht2 (div_nonneg (le_of_lt hpos_top) (Nat.cast_nonneg k.factorial))
      have h2 : (c / (k.factorial : ℝ)) * (((k.factorial : ℝ) / c) * (M + |B| + 1)) =
          M + |B| + 1 := by
        dsimp only [c]; field_simp [ne_of_gt hpos_top, hfac]; exact div_self (ne_of_gt hpos_top)
      linarith
    have h_pow_ge : 1 ≤ (t - t₁) ^ (k - 1) := one_le_pow₀ ht1
    have h_prod : |B| + 1 ≤ (t - t₁) ^ (k - 1) * ((c / (k.factorial : ℝ)) * (t - t₁) - M) := by
      nlinarith [abs_nonneg B]
    linarith
  refine ⟨t, htt₁, ?_⟩
  rcases le_total B 0 with hB | hB
  · rw [max_eq_right hB]; linarith [abs_nonneg B]
  · rw [max_eq_left hB]; linarith [le_abs_self B]

private lemma kiguradze_top_deriv_nonpos_and_tendsto_zero {k : ℕ} {u h : ℝ → ℝ} {t₀ B τ : ℝ}
    (hk : 1 ≤ k) (hu : HasCaratheodoryDerivOn (k + 1) u h t₀)
    (hpos : ∀ t ≥ t₀, 0 < u t) (hbdd : ∀ t ≥ t₀, u t ≤ B) (hτ : τ = 1 ∨ τ = -1)
    (hsign : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), 0 ≤ τ * h t) :
    (∀ t ≥ t₀, τ * iteratedDerivWithin k u (Set.Ici t₀) t ≤ 0) ∧
      Tendsto (iteratedDerivWithin k u (Set.Ici t₀)) atTop (𝓝 0) := by
  let wk : ℝ → ℝ := iteratedDerivWithin k u (Set.Ici t₀)
  have h_nonpos : ∀ t ≥ t₀, τ * wk t ≤ 0 := by
    intro t₁ ht₁; by_contra hlt; push Not at hlt
    obtain ⟨t, ht, _⟩ := exists_gt_of_hasCaratheodoryDerivOn_pos_top hk hu hτ hsign ht₁ hlt B
    rcases hτ with rfl | rfl
    · linarith [hbdd t (le_trans ht₁ ht), le_max_left B 0]
    · linarith [hpos t (le_trans ht₁ ht), le_max_right B 0, show -1 * u t = -u t by ring]
  have h_mono : MonotoneOn (fun t ↦ τ * wk t) (Set.Ici t₀) := by
    intro a ha b hb hab
    have h_diff : τ * wk b - τ * wk a = ∫ s in a..b, τ * h s := by
      have hd := (hu.2.2 a b ha hab).2; simp only [Nat.add_sub_cancel] at hd
      rw [← mul_sub, hd, intervalIntegral.integral_of_le hab,
        intervalIntegral.integral_of_le hab, ← integral_const_mul]
    have h_int_nn : 0 ≤ ∫ s in a..b, τ * h s := by
      rw [intervalIntegral.integral_of_le hab]
      refine setIntegral_nonneg_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
      exact ae_restrict_of_ae_restrict_of_subset
        (fun _ (hx : _ ∈ Set.Ioc a b) ↦ le_trans ha (le_of_lt hx.1)) hsign
    linarith
  let F : ℝ → ℝ := fun t ↦ τ * wk (max t t₀)
  have hF_mono : Monotone F := fun a b hab ↦
    h_mono (le_max_right a t₀) (le_max_right b t₀) (max_le_max_right t₀ hab)
  have hF_bdd : BddAbove (Set.range F) :=
    ⟨0, by rintro _ ⟨t, rfl⟩; exact h_nonpos _ (le_max_right t t₀)⟩
  let L : ℝ := ⨆ t, F t
  have hF_tendsto : Tendsto F atTop (𝓝 L) := tendsto_atTop_ciSup hF_mono hF_bdd
  have hL_eq : L = 0 := by
    by_contra hne
    have hL_lt : L < 0 := lt_of_le_of_ne (ciSup_le fun t ↦ h_nonpos _ (le_max_right t t₀)) hne
    have h_neg_wk : ∀ s ≥ t₀, -L ≤ (-τ) * wk s := fun s hs ↦ by
      have h1 : F s ≤ L := le_ciSup hF_bdd s
      dsimp only [F] at h1; rw [max_eq_left hs] at h1; linarith
    let wkm1 : ℝ → ℝ := iteratedDerivWithin (k - 1) u (Set.Ici t₀)
    have h_sub_km1 : ∀ t ≥ t₀, (-τ) * wkm1 t₀ + (-L) * (t - t₀) ≤ (-τ) * wkm1 t := by
      intro t ht
      have hd := iteratedDerivWithin_sub_eq_intervalIntegral hu.2.1 (by omega : k - 1 < k) le_rfl ht
      rw [Nat.sub_add_cancel hk] at hd
      have h_wk_int : IntegrableOn (fun s ↦ (-τ) * wk s) (Set.Ioc t₀ t) :=
        (((((hu.2.1.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr
          (show k ≤ k + 1 - 1 by omega)))).continuousOn_iteratedDerivWithin
          le_rfl (uniqueDiffOn_Ici t₀)).mono
          (Set.Icc_subset_Ici_self : Set.Icc t₀ t ⊆ Set.Ici t₀)).integrableOn_Icc.mono_set
          Set.Ioc_subset_Icc_self).const_mul (-τ))
      have h_int_ge : (-L) * (t - t₀) ≤ ∫ s in t₀..t, (-τ) * wk s := by
        rw [intervalIntegral.integral_of_le ht,
          ← show ∫ _ in Set.Ioc t₀ t, (-L) = (-L) * (t - t₀) by
            rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioc,
              ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]; ring]
        exact setIntegral_mono_on (integrableOn_const (C := -L) (hs := measure_Ioc_lt_top.ne))
          h_wk_int measurableSet_Ioc fun s hs ↦ h_neg_wk s (le_of_lt hs.1)
      have h_eq : (-τ) * wkm1 t - (-τ) * wkm1 t₀ = ∫ s in t₀..t, (-τ) * wk s := by
        rw [← mul_sub, hd, intervalIntegral.integral_of_le ht,
          intervalIntegral.integral_of_le ht, ← integral_const_mul]
      linarith
    let t₁ : ℝ := max t₀ (t₀ + (max B 0 + 1 - (-τ) * wkm1 t₀) / (-L))
    have ht₁ : t₀ ≤ t₁ := le_max_left _ _
    have h_big : max B 0 < (-τ) * wkm1 t₁ := by
      have h1 : (max B 0 + 1 - (-τ) * wkm1 t₀) / (-L) ≤ t₁ - t₀ := by
        dsimp only [t₁]; linarith [le_max_right t₀ (t₀ + (max B 0 + 1 - (-τ) * wkm1 t₀) / (-L))]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ -L)
      rw [mul_div_cancel₀ _ (by linarith : -L ≠ 0)] at h2; linarith [h_sub_km1 t₁ ht₁]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · dsimp only [wkm1] at h_big; simp only [Nat.sub_self, iteratedDerivWithin_zero] at h_big
      rcases hτ with rfl | rfl
      · linarith [hpos t₁ ht₁, le_max_right B 0]
      · linarith [hbdd t₁ ht₁, le_max_left B 0]
    · have hu_k : HasCaratheodoryDerivOn ((k - 1) + 1) u wk t₀ := by
        have hc_k : ContDiffOn ℝ k u (Set.Ici t₀) :=
          hu.2.1.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega)))
        simpa only [Nat.sub_add_cancel hk, wk] using HasCaratheodoryDerivOn.of_contDiffOn hk hc_k
      have h_ntau : -τ = 1 ∨ -τ = -1 := by rcases hτ with rfl | rfl <;> [right; left] <;> norm_num
      obtain ⟨t, ht, hBt⟩ := exists_gt_of_hasCaratheodoryDerivOn_pos_top (by omega : 1 ≤ k - 1)
        hu_k h_ntau (by
          filter_upwards [ae_restrict_mem measurableSet_Ici] with s hs; linarith [h_neg_wk s hs])
        ht₁ (lt_of_le_of_lt (le_max_right B 0) h_big) B
      rcases h_ntau with hnt | hnt
      · rw [hnt] at hBt; linarith [hbdd t (le_trans ht₁ ht), le_max_left B 0]
      · rw [hnt] at hBt
        linarith [hpos t (le_trans ht₁ ht), le_max_right B 0, show -1 * u t = -u t by ring]
  rw [hL_eq] at hF_tendsto
  have h_wk_tendsto : Tendsto (fun t ↦ τ * F t) atTop (𝓝 0) := by simpa using hF_tendsto.const_mul τ
  refine ⟨h_nonpos, h_wk_tendsto.congr' ?_⟩
  filter_upwards [eventually_ge_atTop t₀] with t ht
  dsimp only [F]; rw [max_eq_left ht, ← mul_assoc]; rcases hτ with rfl | rfl <;> ring

private lemma integrableOn_Ioi_of_intervalIntegral_le {f : ℝ → ℝ} {a I : ℝ}
    (hf_nn : ∀ s > a, 0 ≤ f s) (hii : ∀ b ≥ a, IntervalIntegrable f volume a b)
    (hbdd : ∀ b ≥ a, ∫ s in a..b, f s ≤ I) :
    IntegrableOn f (Set.Ioi a) ∧ ∫ s in Set.Ioi a, f s ≤ I := by
  have hint : IntegrableOn f (Set.Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded I a (b := fun x : ℝ ↦ x)
      (fun b ↦ ?_) tendsto_id ?_
    · rcases le_total a b with hab | hab
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp (hii b hab)
      · rw [Set.Ioc_eq_empty (not_lt.mpr hab)]; exact integrableOn_empty
    · filter_upwards [eventually_ge_atTop a] with b hb
      have h_eq : ∫ x in a..b, ‖f x‖ = ∫ x in a..b, f x := by
        rw [intervalIntegral.integral_of_le hb, intervalIntegral.integral_of_le hb]
        exact setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ Real.norm_of_nonneg (hf_nn s hs.1)
      rw [h_eq]; exact hbdd b hb
  refine ⟨hint, le_of_tendsto
    (intervalIntegral_tendsto_integral_Ioi a hint (b := fun x : ℝ ↦ x) tendsto_id) ?_⟩
  filter_upwards [eventually_ge_atTop a] with b hb; exact hbdd b hb

private lemma integrableOn_moment_shift {r : ℕ} {g : ℝ → ℝ} {t₀ t : ℝ} (ht : t₀ ≤ t)
    (hloc : LocallyIntegrableOn g (Set.Ici t₀))
    (hint : IntegrableOn (fun s ↦ (s - t₀) ^ r * ‖g s‖) (Set.Ioi t₀)) :
    IntegrableOn (fun s ↦ (s - t) ^ r * ‖g s‖) (Set.Ioi t) := by
  have hg : AEStronglyMeasurable (fun s ↦ ‖g s‖) (volume.restrict (Set.Ioi t)) :=
    hloc.aestronglyMeasurable.norm.mono_measure
      (Measure.restrict_mono (Set.Ioi_subset_Ici_self.trans (Set.Ici_subset_Ici.mpr ht)) le_rfl)
  refine (hint.mono_set (Set.Ioi_subset_Ioi ht)).mono'
    ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hts : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs)
  rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hts r) (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hts (by linarith) r) (norm_nonneg _)

private lemma integral_moment_le_integral_tailPolyIntegral {r : ℕ} {g : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hg_nn : ∀ s, 0 ≤ g s)
    (hint : IntegrableOn (fun s ↦ (s - a) ^ r * ‖g s‖) (Set.Ioi a))
    (hloc : LocallyIntegrableOn g (Set.Ici a)) :
    ∫ s in a..b, ((s - a) ^ (r + 1) / ((r + 1).factorial : ℝ)) * g s ≤
      ∫ s in a..b, tailPolyIntegral r g s := by
  let gb : ℝ → ℝ := (Set.Ioc a b).indicator g
  have hgb_loc : LocallyIntegrableOn gb (Set.Ici a) := by
    intro x _
    have h_icc := (hloc.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact
      (isCompact_Icc (a := a) (b := max b (x + 1)))
    have hsub : Set.Ici a ∩ Set.Ioo (x - 1) (x + 1) ⊆ Set.Icc a (max b (x + 1)) :=
      fun _ hy ↦ ⟨hy.1, le_trans (le_of_lt hy.2.2) (le_max_right _ _)⟩
    refine ⟨Set.Ici a ∩ Set.Ioo (x - 1) (x + 1), inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)), ?_⟩
    dsimp only [gb]
    refine ((h_icc.mono_set hsub).norm.mono' ((h_icc.aestronglyMeasurable.mono_measure
        (Measure.restrict_mono hsub le_rfl)).indicator measurableSet_Ioc) ?_)
    filter_upwards [ae_restrict_mem (measurableSet_Ici.inter measurableSet_Ioo)] with y _
    by_cases hyb : y ∈ Set.Ioc a b <;> simp [hyb]
  have hgb_mom : IntegrableOn (fun s ↦ (s - a) ^ (r + 1) * ‖gb s‖) (Set.Ioi a) := by
    have h_int_g : IntegrableOn g (Set.Icc a b) :=
      (hloc.mono_set Set.Icc_subset_Ici_self).integrableOn_isCompact isCompact_Icc
    have h_icc : IntegrableOn (fun s ↦ (s - a) ^ (r + 1) * ‖g s‖) (Set.Icc a b) := by
      refine ((h_int_g.const_mul ((b - a) ^ (r + 1))).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul h_int_g.norm.aestronglyMeasurable) ?_)
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hs.1) _) (norm_nonneg _)),
        Real.norm_of_nonneg (hg_nn s)]; exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (sub_nonneg.mpr hs.1) (by linarith [hs.2]) _) (hg_nn s)
    rw [show (fun s ↦ (s - a) ^ (r + 1) * ‖gb s‖) =
        (Set.Ioc a b).indicator (fun s ↦ (s - a) ^ (r + 1) * ‖g s‖) by
      ext s; by_cases hs : s ∈ Set.Ioc a b <;> simp [gb, hs],
      IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
    exact (h_icc.mono_set Set.Ioc_subset_Icc_self).mono_measure Measure.restrict_le_self
  have h_sub := tailPolyIntegral_succ_sub le_rfl hab hgb_loc hgb_mom
  have h_tb : tailPolyIntegral (r + 1) gb b = 0 := by
    rw [tailPolyIntegral_apply]; exact setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
      simp [gb, not_le.mpr (Set.mem_Ioi.mp hs)]
  have h_ta : tailPolyIntegral (r + 1) gb a =
      ∫ s in a..b, ((s - a) ^ (r + 1) / ((r + 1).factorial : ℝ)) * g s := by
    rw [tailPolyIntegral_apply, intervalIntegral.integral_of_le hab,
      ← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioi]
    congr 1; ext s; simp only [gb, Set.indicator_apply, Set.mem_Ioi, Set.mem_Ioc]
    split_ifs <;> first | rfl | grind
  rw [h_ta, h_tb, sub_zero] at h_sub
  rw [h_sub, intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  refine setIntegral_mono_on
    (((continuousOn_tailPolyIntegral (Nat.le_succ r) hgb_loc hgb_mom).mono
      (Set.Icc_subset_Ici_self : Set.Icc a b ⊆ Set.Ici a)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) (((continuousOn_tailPolyIntegral (le_rfl : r ≤ r) hloc hint).mono
      (Set.Icc_subset_Ici_self : Set.Icc a b ⊆ Set.Ici a)).integrableOn_Icc.mono_set
      Set.Ioc_subset_Icc_self) measurableSet_Ioc fun s hs ↦ ?_
  rw [tailPolyIntegral_apply, tailPolyIntegral_apply]; refine setIntegral_mono_on
    (tailPolyIntegral_integrableOn (Nat.le_succ r) (le_of_lt hs.1) hgb_loc hgb_mom)
    (tailPolyIntegral_integrableOn le_rfl (le_of_lt hs.1) hloc hint)
    measurableSet_Ioi fun y hy ↦ ?_; refine mul_le_mul_of_nonneg_left ?_
    (div_nonneg (pow_nonneg (sub_nonneg.mpr (le_of_lt hy)) r) (Nat.cast_nonneg _))
  by_cases hyb : y ∈ Set.Ioc a b <;> simp [gb, hyb, hg_nn y]

/-- **Kiguradze's bounded sign-monotonicity theorem**: if `u` has Carathéodory `n`-th derivative
`g` on `[t₀, ∞)`, `0 < u(t) ≤ B` on `[t₀, ∞)`, and `σ g(t) ≥ 0` a.e. on `[t₀, ∞)` for
`σ ∈ {-1, 1}`, then all intermediate derivatives `u^{(j)}` (`1 ≤ j ≤ n - 1`) tend to `0` at `+∞`
with alternating signs `(-1)^{n-j} σ u^{(j)}(t) ≥ 0`, `u` is monotone (`(-1)^n σ = -1`) or
antitone (`(-1)^n σ = 1`) on `[t₀, ∞)`, `(t - t₀)^{n-1} |g(t)| / (n - 1)!` is integrable on
`(t₀, ∞)` with integral `≤ B`, and `J_{n-1}[|g|](t) ≤ u(t)` whenever `(-1)^n σ = 1`. -/
theorem kiguradze_bounded_sign {n : ℕ} {u g : ℝ → ℝ} {t₀ B σ : ℝ}
    (hu : HasCaratheodoryDerivOn n u g t₀) (hpos : ∀ t ≥ t₀, 0 < u t)
    (hbdd : ∀ t ≥ t₀, u t ≤ B) (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), 0 ≤ σ * g t) :
    (∀ j, 1 ≤ j → j ≤ n - 1 → Tendsto (iteratedDerivWithin j u (Set.Ici t₀)) atTop (𝓝 0)) ∧
      ((∀ j, 1 ≤ j → j ≤ n - 1 → ∀ t ≥ t₀,
          0 ≤ (-1 : ℝ) ^ (n - j) * σ * iteratedDerivWithin j u (Set.Ici t₀) t) ∧
        (((-1 : ℝ) ^ n * σ = 1 → AntitoneOn u (Set.Ici t₀)) ∧
         ((-1 : ℝ) ^ n * σ = -1 → MonotoneOn u (Set.Ici t₀)))) ∧
      (IntegrableOn (fun t ↦ ((t - t₀) ^ (n - 1) / ((n - 1).factorial : ℝ)) * |g t|)
          (Set.Ioi t₀) ∧
        (∫ t in Set.Ioi t₀, ((t - t₀) ^ (n - 1) / ((n - 1).factorial : ℝ)) * |g t|) ≤ B ∧
        ((-1 : ℝ) ^ n * σ = 1 → ∀ t ≥ t₀, tailPolyIntegral (n - 1) (fun s ↦ |g s|) t ≤ u t)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hu.1)
  have hloc_abs : LocallyIntegrableOn (fun s ↦ |g s|) (Set.Ici t₀) := hu.locallyIntegrableOn.norm
  have h_down : ∀ d < m, (∀ t ≥ t₀,
        0 ≤ (-1 : ℝ) ^ ((m + 1) - (m - d)) * σ * iteratedDerivWithin (m - d) u (Set.Ici t₀) t) ∧
        Tendsto (iteratedDerivWithin (m - d) u (Set.Ici t₀)) atTop (𝓝 0) := by
    intro d; induction d with
    | zero =>
      intro hm; simp only [Nat.sub_zero, Nat.add_sub_cancel_left, pow_one]
      obtain ⟨h1, h2⟩ := kiguradze_top_deriv_nonpos_and_tendsto_zero hm hu hpos hbdd hσ hsign
      exact ⟨fun t ht ↦ by linarith [h1 t ht], h2⟩
    | succ d ih =>
      intro hd1; obtain ⟨ih_sign, _⟩ := ih (Nat.lt_of_succ_lt hd1); let j : ℕ := m - (d + 1)
      let τ : ℝ := (-1 : ℝ) ^ (d + 1) * σ
      have hτ : τ = 1 ∨ τ = -1 := by
        rcases Nat.even_or_odd (d + 1) with h | h <;> rcases hσ with rfl | rfl <;>
          simp [τ, h.neg_one_pow]
      have hu_j : HasCaratheodoryDerivOn (j + 1) u
          (iteratedDerivWithin (j + 1) u (Set.Ici t₀)) t₀ :=
        HasCaratheodoryDerivOn.of_contDiffOn (by omega)
          (hu.2.1.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr (by omega))))
      have hsign_j : ∀ᵐ t ∂volume.restrict (Set.Ici t₀),
          0 ≤ τ * iteratedDerivWithin (j + 1) u (Set.Ici t₀) t := by
        filter_upwards [ae_restrict_mem measurableSet_Ici] with t ht
        have h1 := ih_sign t ht
        rw [show (m + 1) - (m - d) = d + 1 by omega, show m - d = j + 1 by omega] at h1
        simpa [τ] using h1
      obtain ⟨h1, h2⟩ := kiguradze_top_deriv_nonpos_and_tendsto_zero (by omega)
        hu_j hpos hbdd hτ hsign_j
      refine ⟨fun t ht ↦ ?_, h2⟩; rw [show (m + 1) - j = d + 2 by omega, pow_succ]
      have h3 := h1 t ht; dsimp only [τ] at h3; linarith
  have h_part12 : ∀ j, 1 ≤ j → j ≤ m →
      Tendsto (iteratedDerivWithin j u (Set.Ici t₀)) atTop (𝓝 0) ∧
        ∀ t ≥ t₀, 0 ≤ (-1 : ℝ) ^ ((m + 1) - j) * σ * iteratedDerivWithin j u (Set.Ici t₀) t := by
    intro j hj1 hjm; obtain ⟨h1, h2⟩ := h_down (m - j) (by omega)
    rw [show m - (m - j) = j by omega] at h1 h2; exact ⟨h2, h1⟩
  have h_diff_sign : ∀ a ≥ t₀, ∀ b ≥ a, ((-1 : ℝ) ^ (m + 1) * σ) * (u b - u a) ≤ 0 := by
    intro a ha b hb
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · have hd := (hu.2.2 a b ha hb).2; simp only [Nat.sub_self, iteratedDerivWithin_zero] at hd
      have habs := intervalIntegral_abs_eq_mul_of_nonneg hσ hsign ha hb
      have hnn : 0 ≤ ∫ s in a..b, |g s| :=
        intervalIntegral.integral_nonneg hb fun _ _ ↦ abs_nonneg _
      rw [← hd] at habs; simp only [zero_add, pow_one]; linarith
    · have hd := iteratedDerivWithin_sub_eq_intervalIntegral hu.2.1 hm ha hb
      simp only [iteratedDerivWithin_zero, zero_add, iteratedDerivWithin_one] at hd
      have h_int_nn : 0 ≤ ∫ s in a..b, (-1 : ℝ) ^ m * σ * derivWithin u (Set.Ici t₀) s := by
        rw [intervalIntegral.integral_of_le hb]
        refine setIntegral_nonneg measurableSet_Ioc fun s hs ↦ ?_
        have h1 := (h_part12 1 le_rfl hm).2 s (le_trans ha (le_of_lt hs.1))
        rwa [show m + 1 - 1 = m by omega, iteratedDerivWithin_one] at h1
      rw [intervalIntegral.integral_const_mul, ← hd] at h_int_nn; rw [pow_succ]; linarith
  let v : ℕ → ℝ → ℝ := fun r t ↦
    (-1 : ℝ) ^ (r + 1) * σ * iteratedDerivWithin (m - r) u (Set.Ici t₀) t
  have hv_step : ∀ r < m, ∀ a ≥ t₀, ∀ b ≥ a, v (r + 1) a - v (r + 1) b = ∫ s in a..b, v r s := by
    intro r hrm a ha b hb
    have hd := iteratedDerivWithin_sub_eq_intervalIntegral hu.2.1 (by omega : m - (r + 1) < m) ha hb
    rw [show m - (r + 1) + 1 = m - r by omega] at hd; dsimp only [v]
    rw [← mul_sub, ← neg_sub, hd, pow_succ, intervalIntegral.integral_of_le hb,
      intervalIntegral.integral_of_le hb, ← integral_neg, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  have hv_tail : ∀ r < m, IntegrableOn (fun s ↦ (s - t₀) ^ r * ‖|g s|‖) (Set.Ioi t₀) ∧
        ∀ t ≥ t₀, v r t = tailPolyIntegral r (fun s ↦ |g s|) t := by
    intro r; induction r with
    | zero =>
      intro hm; have hv0_nn : ∀ t ≥ t₀, 0 ≤ v 0 t := fun t ht ↦ by
        have h1 := (h_part12 m hm le_rfl).2 t ht
        simpa [v, show m + 1 - m = 1 by omega] using h1
      have hv0_tendsto : Tendsto (v 0) atTop (𝓝 0) := by
        have h := ((h_part12 m hm le_rfl).1).const_mul ((-1 : ℝ) ^ 1 * σ); simpa [v] using h
      have hv0_sub : ∀ t ≥ t₀, ∀ b ≥ t, v 0 t - v 0 b = ∫ s in t..b, |g s| := fun t ht b hb ↦ by
        dsimp only [v]; have hd := (hu.2.2 t b ht hb).2; simp only [Nat.succ_sub_one] at hd
        rw [Nat.sub_zero, ← mul_sub, ← neg_sub, hd,
          intervalIntegral_abs_eq_mul_of_nonneg hσ hsign ht hb]; ring
      have h_int0 := integrableOn_Ioi_of_intervalIntegral_le (a := t₀) (I := v 0 t₀)
        (fun _ _ ↦ abs_nonneg _) (fun b hb ↦ (hu.2.2 t₀ b le_rfl hb).1.norm)
        (fun b hb ↦ by linarith [hv0_sub t₀ le_rfl b hb, hv0_nn b hb])
      refine ⟨by simpa using h_int0.1, fun t ht ↦ ?_⟩
      have h_lim1 : Tendsto (fun b ↦ v 0 t - v 0 b) atTop (𝓝 (v 0 t)) := by
        simpa using tendsto_const_nhds.sub hv0_tendsto
      have h_lim2 : Tendsto (fun b ↦ ∫ s in t..b, |g s|) atTop
          (𝓝 (tailPolyIntegral 0 (fun s ↦ |g s|) t)) := by
        simpa [tailPolyIntegral_apply] using
          intervalIntegral_tendsto_integral_Ioi t (h_int0.1.mono_set (Set.Ioi_subset_Ioi ht))
            (b := fun x : ℝ ↦ x) tendsto_id
      exact tendsto_nhds_unique (h_lim1.congr' (by
        filter_upwards [eventually_ge_atTop t] with b hb; exact hv0_sub t ht b hb)) h_lim2
    | succ r ih =>
      intro hr1; obtain ⟨ih_mom, ih_eq⟩ := ih (Nat.lt_of_succ_lt hr1)
      have hvr1_nn : ∀ t ≥ t₀, 0 ≤ v (r + 1) t := fun t ht ↦ by
        have h1 := (h_part12 (m - (r + 1)) (by omega) (by omega)).2 t ht
        simpa [v, show m + 1 - (m - (r + 1)) = r + 1 + 1 by omega] using h1
      have hvr1_tendsto : Tendsto (v (r + 1)) atTop (𝓝 0) := by
        simpa [v] using ((h_part12 (m - (r + 1)) (by omega) (by omega)).1).const_mul
          ((-1 : ℝ) ^ (r + 1 + 1) * σ)
      have h_le_v : ∀ t ≥ t₀, ∀ b ≥ t,
          ∫ s in t..b, ((s - t) ^ (r + 1) / ((r + 1).factorial : ℝ)) * |g s| ≤
            v (r + 1) t - v (r + 1) b := fun t ht b hb ↦ by
        have h1 := integral_moment_le_integral_tailPolyIntegral (g := fun s ↦ |g s|) hb
          (fun _ ↦ abs_nonneg _) (integrableOn_moment_shift ht hloc_abs ih_mom)
          (hloc_abs.mono_set (Set.Ici_subset_Ici.mpr ht))
        rw [intervalIntegral.integral_congr fun s hs ↦
          (ih_eq s (le_trans ht (Set.uIcc_of_le hb ▸ hs).1)).symm] at h1
        linarith [hv_step r (Nat.lt_of_succ_lt hr1) t ht b hb]
      have h_int_r1 := integrableOn_Ioi_of_intervalIntegral_le
        (f := fun s ↦ ((s - t₀) ^ (r + 1) / ((r + 1).factorial : ℝ)) * |g s|)
        (a := t₀) (I := v (r + 1) t₀)
        (fun s hs ↦ by have : 0 ≤ s - t₀ := sub_nonneg.mpr (le_of_lt hs); positivity)
        (fun b hb ↦ ((hu.2.2 t₀ b le_rfl hb).1.norm).continuousOn_mul (by fun_prop))
        (fun b hb ↦ by linarith [h_le_v t₀ le_rfl b hb, hvr1_nn b hb])
      have h_mom_r1 : IntegrableOn (fun s ↦ (s - t₀) ^ (r + 1) * ‖|g s|‖) (Set.Ioi t₀) := by
        have hfac : ((r + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        refine (h_int_r1.1.const_mul (((r + 1).factorial : ℝ))).congr
          (Filter.Eventually.of_forall fun s ↦ ?_)
        dsimp only; rw [Real.norm_of_nonneg (abs_nonneg _)]; field_simp [hfac]
      refine ⟨h_mom_r1, fun t ht ↦ ?_⟩
      have h_sub_tail : ∀ b ≥ t, tailPolyIntegral (r + 1) (fun s ↦ |g s|) t -
            tailPolyIntegral (r + 1) (fun s ↦ |g s|) b = ∫ s in t..b, v r s := fun b hb ↦ by
        rw [tailPolyIntegral_succ_sub ht hb hloc_abs h_mom_r1]
        exact intervalIntegral.integral_congr fun s hs ↦
          (ih_eq s (le_trans ht (Set.uIcc_of_le hb ▸ hs).1)).symm
      have h_lim1 : Tendsto (fun b ↦ v (r + 1) t - v (r + 1) b) atTop (𝓝 (v (r + 1) t)) := by
        simpa using tendsto_const_nhds.sub hvr1_tendsto
      have h_lim2 : Tendsto (fun b ↦ tailPolyIntegral (r + 1) (fun s ↦ |g s|) t -
            tailPolyIntegral (r + 1) (fun s ↦ |g s|) b) atTop
          (𝓝 (tailPolyIntegral (r + 1) (fun s ↦ |g s|) t)) := by
        simpa using tendsto_const_nhds.sub
          (tendsto_tailPolyIntegral_atTop (le_rfl : r + 1 ≤ r + 1) hloc_abs h_mom_r1)
      exact tendsto_nhds_unique (h_lim1.congr' (by
        filter_upwards [eventually_ge_atTop t] with b hb
        rw [hv_step r (Nat.lt_of_succ_lt hr1) t ht b hb, ← h_sub_tail b hb])) h_lim2
  have h_final_le : ∀ t ≥ t₀, ∀ b ≥ t, ∫ s in t..b, ((s - t) ^ m / (m.factorial : ℝ)) * |g s| ≤
        ((-1 : ℝ) ^ (m + 1) * σ) * (u t - u b) := by
    intro t ht b hb
    rcases m with _ | k
    · have hd := (hu.2.2 t b ht hb).2; simp only [Nat.sub_self, iteratedDerivWithin_zero] at hd
      have habs := intervalIntegral_abs_eq_mul_of_nonneg hσ hsign ht hb
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
      rw [habs, ← hd]; simp only [zero_add, pow_one]; linarith
    · obtain ⟨hk_mom, hk_eq⟩ := hv_tail k (Nat.lt_succ_self k)
      have h1 := integral_moment_le_integral_tailPolyIntegral (g := fun s ↦ |g s|) hb
        (fun _ ↦ abs_nonneg _) (integrableOn_moment_shift ht hloc_abs hk_mom)
        (hloc_abs.mono_set (Set.Ici_subset_Ici.mpr ht))
      rw [intervalIntegral.integral_congr fun s hs ↦
        (hk_eq s (le_trans ht (Set.uIcc_of_le hb ▸ hs).1)).symm] at h1
      have h3 := hv_step k (Nat.lt_succ_self k) t ht b hb
      dsimp only [v] at h3; simp only [Nat.sub_self, iteratedDerivWithin_zero] at h3; linarith
  have h_mom_final := integrableOn_Ioi_of_intervalIntegral_le
    (f := fun s ↦ ((s - t₀) ^ m / (m.factorial : ℝ)) * |g s|) (a := t₀) (I := B)
    (fun s hs ↦ by have : 0 ≤ s - t₀ := sub_nonneg.mpr (le_of_lt hs); positivity)
    (fun b hb ↦ ((hu.2.2 t₀ b le_rfl hb).1.norm).continuousOn_mul (by fun_prop)) fun b hb ↦ by
      have h1 := h_final_le t₀ le_rfl b hb
      have h_sign_sq : (-1 : ℝ) ^ (m + 1) * σ = 1 ∨ (-1 : ℝ) ^ (m + 1) * σ = -1 := by
        rcases Nat.even_or_odd (m + 1) with h | h <;> rcases hσ with rfl | rfl <;>
          simp [h.neg_one_pow]
      rcases h_sign_sq with hs1 | hs1
      · rw [hs1] at h1; linarith [hpos b hb, hbdd t₀ le_rfl]
      · rw [hs1] at h1; linarith [hpos t₀ le_rfl, hbdd b hb]
  simp only [Nat.succ_sub_one]
  refine ⟨fun j hj1 hjm ↦ (h_part12 j hj1 hjm).1, ⟨fun j hj1 hjm ↦ (h_part12 j hj1 hjm).2,
      ⟨fun h1 a ha b _ hab ↦ by have := h_diff_sign a ha b hab; rw [h1, one_mul] at this; linarith,
       fun h1 a ha b _ hab ↦ by have := h_diff_sign a ha b hab; rw [h1] at this; linarith⟩⟩,
    h_mom_final.1, h_mom_final.2, fun h1 t ht ↦ ?_⟩
  have h_tail := integrableOn_Ioi_of_intervalIntegral_le
    (f := fun s ↦ ((s - t) ^ m / (m.factorial : ℝ)) * |g s|) (a := t) (I := u t)
    (fun s hs ↦ by have : 0 ≤ s - t := sub_nonneg.mpr (le_of_lt hs); positivity)
    (fun b hb ↦ ((hu.2.2 t b ht hb).1.norm).continuousOn_mul (by fun_prop)) fun b hb ↦ by
      have h2 := h_final_le t ht b hb; rw [h1, one_mul] at h2; linarith [hpos b (le_trans ht hb)]
  simpa only [tailPolyIntegral_apply] using h_tail.2

/-! ### 6. Repeated Rolle Zero Suppression under Constant-Sign Higher Derivatives -/

/-- If `u` has Carathéodory `n`-th derivative `g` on `[t₀, ∞)` with `σ g ≥ 0` a.e. (`σ ∈ {-1, 1}`)
and `∫_T^b |g(s)| ds > 0` for arbitrarily large `b > T`, then `u` cannot have arbitrarily large
zeros in `[t₀, ∞)`. -/
theorem not_frequently_eq_zero_of_hasCaratheodoryDerivOn {n : ℕ} {u g : ℝ → ℝ} {t₀ σ : ℝ}
    (hu : HasCaratheodoryDerivOn n u g t₀) (hσ : σ = 1 ∨ σ = -1)
    (hsign : ∀ᵐ t ∂volume.restrict (Set.Ici t₀), 0 ≤ σ * g t)
    (hnontriv : ∀ T ≥ t₀, ∃ b > T, 0 < ∫ s in T..b, |g s|) : ¬ ∃ᶠ t in atTop, u t = 0 := by
  intro hfreq
  have h_zeros : ∀ k ≤ n - 1, ∃ᶠ t in atTop, iteratedDerivWithin k u (Set.Ici t₀) t = 0 := by
    intro k; induction k with
    | zero =>
      intro _; simpa using hfreq
    | succ k ih =>
      intro hk1; rw [Filter.frequently_atTop] at ih ⊢; intro T
      obtain ⟨a, haT, ha0⟩ := ih (Nat.le_of_succ_le hk1) (max T t₀)
      obtain ⟨b, hba, hb0⟩ := ih (Nat.le_of_succ_le hk1) (a + 1)
      have hsub : Set.Icc a b ⊆ Set.Ici t₀ :=
        fun _ hx ↦ le_trans (le_max_right T t₀) (le_trans haT hx.1)
      have hcont : ContDiffOn ℝ (k + 1) u (Set.Ici t₀) :=
        hu.2.1.of_le (WithTop.coe_le_coe.mpr (WithTop.coe_le_coe.mpr hk1))
      have hlt : (k : WithTop ℕ) < (k + 1 : ℕ) := WithTop.coe_lt_coe.mpr (Nat.lt_succ_self k)
      have hdiff := hcont.differentiableOn_iteratedDerivWithin (mod_cast hlt) (uniqueDiffOn_Ici t₀)
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero
        (f' := iteratedDerivWithin (k + 1) u (Set.Ici t₀))
        (by linarith) (hdiff.continuousOn.mono hsub) (ha0.trans hb0.symm) fun x hx ↦ by
          rw [iteratedDerivWithin_succ]
          exact ((hdiff x (hsub ⟨le_of_lt hx.1, le_of_lt hx.2⟩)).hasDerivWithinAt).hasDerivAt
            (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx)
              fun _ hy ↦ hsub ⟨le_of_lt hy.1, le_of_lt hy.2⟩)
      exact ⟨c, le_trans (le_max_left T t₀) (le_trans haT (le_of_lt hc.1)), hc0⟩
  simp only [Filter.frequently_atTop] at h_zeros
  obtain ⟨ξ₀, hξ₀_ge, hξ₀_0⟩ := h_zeros (n - 1) le_rfl t₀
  obtain ⟨b, hb_gt, hb_pos⟩ := hnontriv ξ₀ hξ₀_ge
  obtain ⟨ξ₁, hξ₁_ge, hξ₁_0⟩ := h_zeros (n - 1) le_rfl b
  have h_eq0 : ∫ s in ξ₀..ξ₁, |g s| = 0 := by
    rw [intervalIntegral_abs_eq_mul_of_nonneg hσ hsign hξ₀_ge (by linarith),
      ← (hu.2.2 ξ₀ ξ₁ hξ₀_ge (by linarith)).2, hξ₁_0, hξ₀_0]; ring
  have h_split := intervalIntegral.integral_add_adjacent_intervals
    ((hu.2.2 ξ₀ b hξ₀_ge (le_of_lt hb_gt)).1.norm)
    ((hu.2.2 b ξ₁ (le_trans hξ₀_ge (le_of_lt hb_gt)) hξ₁_ge).1.norm)
  simp only [Real.norm_eq_abs] at h_split
  have h_tail_nn : 0 ≤ ∫ s in b..ξ₁, |g s| :=
    intervalIntegral.integral_nonneg hξ₁_ge fun _ _ ↦ abs_nonneg _; linarith

/-! ### 7. Exponential Witnesses and Unbounded Sharpness -/

private lemma iteratedDerivWithin_exp_neg (k : ℕ) {T t : ℝ} (ht : T ≤ t) :
    iteratedDerivWithin k (fun s ↦ Real.exp (-s)) (Set.Ici T) t =
      (-1 : ℝ) ^ k * Real.exp (-t) := by
  induction k generalizing t with
  | zero =>
    simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ]
    have hd : HasDerivAt (fun s ↦ (-1 : ℝ) ^ k * Real.exp (-s))
        ((-1 : ℝ) ^ (k + 1) * Real.exp (-t)) t := by
      refine (((hasDerivAt_neg t).exp).const_mul ((-1 : ℝ) ^ k)).congr_deriv ?_; rw [pow_succ]; ring
    exact (hd.hasDerivWithinAt.congr (fun _ hs ↦ ih hs) (ih ht)).derivWithin
      (uniqueDiffOn_Ici T t ht)

private lemma hasCaratheodoryDerivOn_exp_neg {n : ℕ} (hn : 1 ≤ n) (T : ℝ) :
    HasCaratheodoryDerivOn n (fun s ↦ Real.exp (-s))
      (fun s ↦ (-1 : ℝ) ^ n * Real.exp (-s)) T := by
  rcases HasCaratheodoryDerivOn.of_contDiffOn (u := fun s ↦ Real.exp (-s)) (t₀ := T) hn
    (Real.contDiff_exp.comp contDiff_neg).contDiffOn with ⟨_, hc, hint⟩
  refine ⟨hn, hc, fun a b ha hab ↦ ?_⟩
  rcases hint a b ha hab with ⟨hi, heq⟩
  refine ⟨hi.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun s hs ↦ iteratedDerivWithin_exp_neg n
        (le_trans ha (le_of_lt (Set.uIoc_of_le hab ▸ hs).1)))),
    heq.trans (intervalIntegral.integral_congr fun s hs ↦
      iteratedDerivWithin_exp_neg n (le_trans ha (Set.uIcc_of_le hab ▸ hs).1))⟩

private lemma tailPolyIntegral_exp_neg (k : ℕ) (t : ℝ) :
    tailPolyIntegral k (fun s ↦ Real.exp (-s)) t = Real.exp (-t) := by
  have hloc : ∀ T : ℝ, LocallyIntegrableOn (fun s ↦ Real.exp (-s)) (Set.Ici T) := fun T ↦
    (Real.continuous_exp.comp continuous_neg).locallyIntegrable.locallyIntegrableOn (Set.Ici T)
  have hmom : ∀ (m : ℕ) (T : ℝ),
      IntegrableOn (fun s ↦ (s - T) ^ m * ‖Real.exp (-s)‖) (Set.Ioi T) := by
    intro m T
    have hσ : (-1 : ℝ) ^ (m + 1) = 1 ∨ (-1 : ℝ) ^ (m + 1) = -1 := by
      rcases Nat.even_or_odd (m + 1) with h | h <;> simp [h.neg_one_pow]
    obtain ⟨_, _, h_int, _, _⟩ := kiguradze_bounded_sign (B := Real.exp (-T))
      (hasCaratheodoryDerivOn_exp_neg (Nat.succ_pos m) T) (fun _ _ ↦ Real.exp_pos _)
      (fun s (hs : s ∈ Set.Ici T) ↦ Real.exp_le_exp.mpr (by linarith [Set.mem_Ici.mp hs]))
      hσ (Filter.Eventually.of_forall fun s ↦ by
        rw [show (-1 : ℝ) ^ (m + 1) * ((-1 : ℝ) ^ (m + 1) * Real.exp (-s)) = Real.exp (-s) by
          rcases hσ with h | h <;> simp [h]]; exact Real.exp_nonneg _)
    simp only [Nat.succ_sub_one] at h_int
    have hfac : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    refine (h_int.const_mul (m.factorial : ℝ)).congr (Filter.Eventually.of_forall fun s ↦ ?_)
    have habs : |(-1 : ℝ) ^ (m + 1) * Real.exp (-s)| = Real.exp (-s) := by
      rcases hσ with h | h <;> simp [h, abs_of_pos (Real.exp_pos _)]
    dsimp only; rw [habs, Real.norm_of_nonneg (Real.exp_nonneg _)]; field_simp [hfac]
  induction k generalizing t with
  | zero =>
    have h_ftc : ∀ b : ℝ, ∫ s in t..b, Real.exp (-s) = Real.exp (-t) - Real.exp (-b) := by
      intro b
      have hd : ∀ x ∈ Set.uIcc t b, HasDerivAt (fun r ↦ -Real.exp (-r)) (Real.exp (-x)) x :=
        fun x _ ↦ ((hasDerivAt_neg x).exp).neg.congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) t b)]; ring
    rw [tailPolyIntegral_apply]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_mul]
    refine tendsto_nhds_unique
      (intervalIntegral_tendsto_integral_Ioi t (by simpa using hmom 0 t)
        (b := fun x : ℝ ↦ x) tendsto_id) ?_
    simpa [h_ftc] using tendsto_const_nhds.sub Real.tendsto_exp_neg_atTop_nhds_zero
  | succ k ih =>
    let f : ℝ → ℝ := fun s ↦ tailPolyIntegral (k + 1) (fun r ↦ Real.exp (-r)) s - Real.exp (-s)
    have hf_const : ∀ b ≥ t, f b = f t := fun b hb ↦ by
      have h_sub : f b - f t = ∫ r in t..b, (0 : ℝ) := by
        have hcont_f : ContinuousOn f (Set.Icc t b) :=
          ((continuousOn_tailPolyIntegral (le_rfl : k + 1 ≤ k + 1) (hloc t)
            (hmom (k + 1) t)).mono (fun (_ : ℝ) (hx : _ ∈ Set.Icc t b) ↦ hx.1)).sub
            (Continuous.continuousOn (by fun_prop))
        refine (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hcont_f
          (fun x hx ↦ ?_) intervalIntegrable_const).symm
        have hd1 := (hasDerivWithinAt_tailPolyIntegral (Nat.succ_pos k) (le_of_lt hx.1)
          (hloc t) (hmom (k + 1) t)).hasDerivAt
          (Filter.mem_of_superset (isOpen_Ioo.mem_nhds hx) (fun _ hy ↦ le_of_lt hy.1))
        have hd2 : HasDerivAt (fun r ↦ Real.exp (-r)) (-Real.exp (-x)) x :=
          ((hasDerivAt_neg x).exp).congr_deriv (by ring)
        simp only [Nat.succ_sub_one, ih x] at hd1; refine (hd1.sub hd2).congr_deriv ?_; ring
      simp at h_sub; linarith
    have hf_lim : Tendsto f atTop (𝓝 0) := by
      simpa [f] using (tendsto_tailPolyIntegral_atTop (le_rfl : k + 1 ≤ k + 1) (hloc t)
        (hmom (k + 1) t)).sub Real.tendsto_exp_neg_atTop_nhds_zero
    have hft0 : 0 = f t := tendsto_nhds_unique
      (hf_lim.congr' (by filter_upwards [eventually_ge_atTop t] with b hb; exact hf_const b hb))
      (tendsto_const_nhds : Tendsto (fun _ ↦ f t) atTop (𝓝 (f t)))
    dsimp only [f] at hft0; linarith

/-- Positive equality witness for Theorem `kiguradze_bounded_sign`: for every `n ≥ 1`,
`u(t) = exp(-t)` satisfies `(-1)^n u^{(n)}(t) = exp(-t) > 0` on `[0, ∞)` and attains equality in
the tail lower bound `J_{n-1}[|u^{(n)}|](t) = exp(-t)` with total `(n - 1)`-st moment `1`. -/
theorem exp_neg_kiguradze_witness {n : ℕ} (hn : 1 ≤ n) :
    HasCaratheodoryDerivOn n (fun t ↦ Real.exp (-t)) (fun t ↦ (-1 : ℝ) ^ n * Real.exp (-t)) 0 ∧
      (∀ t ≥ 0, 0 < Real.exp (-t) ∧ Real.exp (-t) ≤ 1) ∧
      (∀ t ≥ 0, tailPolyIntegral (n - 1) (fun s ↦ |(-1 : ℝ) ^ n * Real.exp (-s)|) t =
          Real.exp (-t)) ∧ (∫ t in Set.Ioi (0 : ℝ),
        (t ^ (n - 1) / ((n - 1).factorial : ℝ)) * |(-1 : ℝ) ^ n * Real.exp (-t)|) = 1 := by
  have h_abs : (fun s : ℝ ↦ |(-1 : ℝ) ^ n * Real.exp (-s)|) = fun s ↦ Real.exp (-s) := by
    ext s; rcases Nat.even_or_odd n with h | h <;> simp [h.neg_one_pow, abs_of_pos (Real.exp_pos _)]
  refine ⟨hasCaratheodoryDerivOn_exp_neg hn 0,
    fun t ht ↦ ⟨Real.exp_pos _, Real.exp_le_one_iff.mpr (by linarith)⟩,
    fun t _ ↦ by rw [h_abs, tailPolyIntegral_exp_neg], ?_⟩
  have h0 := tailPolyIntegral_exp_neg (n - 1) 0
  rw [tailPolyIntegral_apply] at h0; simpa [h_abs] using h0

/-- Second-order increasing witness for Theorem `kiguradze_bounded_sign`: `u(t) = 2 - exp(-t)` on
`[0, ∞)` satisfies `u''(t) = -exp(-t) ≤ 0` (`n = 2`, `σ = -1`, `(-1)^n σ = -1`), is bounded in
`(0, 2]`, is monotone on `[0, ∞)`, and has first moment `∫_0^∞ t |u''(t)| dt = 1`. -/
theorem two_sub_exp_neg_kiguradze_witness :
    HasCaratheodoryDerivOn 2 (fun t ↦ 2 - Real.exp (-t)) (fun t ↦ -Real.exp (-t)) 0 ∧
      (∀ t ≥ 0, 0 < 2 - Real.exp (-t) ∧ 2 - Real.exp (-t) ≤ 2) ∧
      MonotoneOn (fun t ↦ 2 - Real.exp (-t)) (Set.Ici 0) ∧
      (∫ t in Set.Ioi (0 : ℝ), t * |-Real.exp (-t)|) = 1 := by
  obtain ⟨⟨_, hc, hint⟩, _, _, hmom⟩ := exp_neg_kiguradze_witness (n := 2) (by omega)
  refine ⟨⟨by omega, contDiffOn_const.sub hc, fun a b ha hab ↦ ?_⟩,
    fun t ht ↦ ⟨by linarith [Real.exp_le_one_iff.mpr (by linarith : -t ≤ 0)],
      by linarith [Real.exp_pos (-t)]⟩,
    fun a _ b _ hab ↦ by linarith [Real.exp_le_exp.mpr (by linarith : -b ≤ -a)],
    by simpa using hmom⟩
  rcases hint a b ha hab with ⟨hi, heq⟩
  have hd_sub : ∀ x ∈ Set.Ici (0 : ℝ),
      iteratedDerivWithin 1 (fun t ↦ 2 - Real.exp (-t)) (Set.Ici 0) x =
        -iteratedDerivWithin 1 (fun t ↦ Real.exp (-t)) (Set.Ici 0) x := fun x hx ↦ by
    rw [iteratedDerivWithin_one, iteratedDerivWithin_one,
      (by simpa using ((hasDerivAt_neg x).exp.const_sub 2).hasDerivWithinAt :
        HasDerivWithinAt (fun t ↦ 2 - Real.exp (-t)) (Real.exp (-x)) (Set.Ici 0) x).derivWithin
        (uniqueDiffOn_Ici 0 x hx), (by simpa using (hasDerivAt_neg x).exp.hasDerivWithinAt :
        HasDerivWithinAt (fun t ↦ Real.exp (-t)) (-Real.exp (-x)) (Set.Ici 0) x).derivWithin
        (uniqueDiffOn_Ici 0 x hx)]; ring
  refine ⟨hi.neg.congr_ae ((ae_restrict_iff' measurableSet_uIoc).mpr
      (Filter.Eventually.of_forall fun _ _ ↦ by simp only [Pi.neg_apply]; ring)), ?_⟩
  rw [hd_sub b (le_trans ha hab), hd_sub a ha,
    show ∫ s in a..b, -Real.exp (-s) = -∫ s in a..b, (-1 : ℝ) ^ 2 * Real.exp (-s) by
      rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun _ _ ↦ by ring]
  linarith

/-- Unboundedness sharpness witness for Theorem `kiguradze_bounded_sign`: `u(t) = exp(t)` on
`[0, ∞)` satisfies `u > 0` and `u'' = exp(t) ≥ 0` (`n = 2`, `σ = 1`), yet `u'(t) = exp(t) > 0`
and `t ↦ t * exp(t)` is not integrable on `(0, ∞)`. -/
theorem exp_pos_unbounded_sharpness : HasCaratheodoryDerivOn 2 Real.exp Real.exp 0 ∧
      (∀ t ≥ 0, 0 < Real.exp t ∧ 0 < derivWithin Real.exp (Set.Ici 0) t) ∧
      ¬ IntegrableOn (fun t ↦ t * Real.exp t) (Set.Ioi 0) := by
  have h_id : ∀ (k : ℕ) {t : ℝ}, 0 ≤ t →
      iteratedDerivWithin k Real.exp (Set.Ici 0) t = Real.exp t := by
    intro k; induction k with
    | zero =>
      intro _ _; simp
    | succ k ih =>
      intro t ht; rw [iteratedDerivWithin_succ]
      exact ((Real.hasDerivAt_exp t).hasDerivWithinAt.congr (fun _ hs ↦ ih hs) (ih ht)).derivWithin
        (uniqueDiffOn_Ici 0 t ht)
  refine ⟨⟨by omega, Real.contDiff_exp.contDiffOn, fun a b ha hab ↦ ?_⟩,
    fun t ht ↦ ⟨Real.exp_pos t,
      by rw [← iteratedDerivWithin_one, h_id 1 ht]; exact Real.exp_pos t⟩, fun hint ↦ ?_⟩
  · refine ⟨Continuous.intervalIntegrable (by fun_prop) a b, ?_⟩
    rw [h_id 1 (le_trans ha hab), h_id 1 ha,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ Real.hasDerivAt_exp x)
        (Continuous.intervalIntegrable (by fun_prop) a b)]
  · have h_ioi1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Set.Ioi 1) := by
      refine (hint.mono_set (Set.Ioi_subset_Ioi zero_le_one)).mono'
        (continuousOn_const.aestronglyMeasurable measurableSet_Ioi) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := le_of_lt ht
      have hexp : 1 ≤ Real.exp t := Real.one_le_exp (by linarith)
      rw [Real.norm_of_nonneg zero_le_one]; nlinarith
    rw [integrableOn_const_iff] at h_ioi1; simp [Real.volume_Ioi] at h_ioi1

end ODE
