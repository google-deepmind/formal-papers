module

public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizioOrder
public import PaperLib.Analysis.FractionalCalculus.CaputoFabrizioGreen
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Caputo–Fabrizio Dirichlet Boundary Value Problems and Green's Equivalence

Develops classical-order-$2$ and integrated-by-parts $C^1$ solution predicates for two-point
Caputo–Fabrizio Dirichlet boundary value problems of order $1 < \alpha \le 2$ on $[a, b]$,
Green's integral representations and equivalences without extraneous endpoint differentiability
hypotheses outside $[a, b]$, general exponentially damped Caputo–Fabrizio eigenfunction formulas,
and causal-cutoff and boundary-condition sanity witnesses.

## Main declarations

- `ODE.IsCaputoFabrizioDirichletSol`, `ODE.isCaputoFabrizioDirichletSol_def`,
  `ODE.isCaputoFabrizioDirichletSol_iff`, `ODE.IsCaputoFabrizioDirichletSol.of_contDiffOn`.
- `ODE.IsCaputoFabrizioC1DirichletSol`, `ODE.isCaputoFabrizioC1DirichletSol_def`,
  `ODE.isCaputoFabrizioC1DirichletSol_iff`.
- `ODE.IsCaputoFabrizioDirichletSol.eq_green_integral`,
  `ODE.IsCaputoFabrizioC1DirichletSol.eq_green_integral`,
  `ODE.isCaputoFabrizioC1DirichletSol_iff_green_integral`,
  `ODE.isCaputoFabrizioDirichletSol_of_green_integral_of_contDiffOn`.
- `ODE.caputoFabrizioDerivExact_exp_neg_mul`, `ODE.caputoFabrizioDerivExact_eigenfunction`,
  `ODE.isCaputoFabrizioDirichletSol_cutoff_eigenfunction`,
  `ODE.isCaputoFabrizioC1DirichletSol_cutoff_eigenfunction`,
  `ODE.exists_not_isCaputoFabrizioDirichletSol`.

## References

* Zaid Laadjal, *Note on a Lyapunov-type inequality for a fractional boundary value problem with
  Caputo-Fabrizio derivative*, arXiv:1907.06599 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ContDiff Real Topology

namespace ODE

/-! ### Solution Predicates for Caputo–Fabrizio Dirichlet BVPs -/

section SolutionDefs

/-- Classical-order-$2$ solution predicate for the Caputo–Fabrizio Dirichlet boundary value
problem $({}^{CF}D_{a^+}^\alpha u)(t) + q(t) u(t) = 0$ on $(a, b)$ with $u \in C([a, b])$,
$u, u'$ differentiable on $(a, b)$, $u'' \in L^1(a, b)$, and $u(a) = u(b) = 0$. -/
def IsCaputoFabrizioDirichletSol (α a b : ℝ) (q u : ℝ → ℝ) : Prop :=
  ContinuousOn u (Icc a b) ∧ DifferentiableOn ℝ u (Ioo a b) ∧
    DifferentiableOn ℝ (deriv u) (Ioo a b) ∧
    IntervalIntegrable (iteratedDeriv 2 u) volume a b ∧
    u a = 0 ∧ u b = 0 ∧ ∀ t ∈ Ioo a b, caputoFabrizioDerivExact α a u t + q t * u t = 0

/-- Definitional unfolding of `ODE.IsCaputoFabrizioDirichletSol`. -/
lemma isCaputoFabrizioDirichletSol_def (α a b : ℝ) (q u : ℝ → ℝ) :
    IsCaputoFabrizioDirichletSol α a b q u ↔
      ContinuousOn u (Icc a b) ∧ DifferentiableOn ℝ u (Ioo a b) ∧
        DifferentiableOn ℝ (deriv u) (Ioo a b) ∧
        IntervalIntegrable (iteratedDeriv 2 u) volume a b ∧
        u a = 0 ∧ u b = 0 ∧
        ∀ t ∈ Ioo a b, caputoFabrizioDerivExact α a u t + q t * u t = 0 := Iff.rfl

/-- Characterization of `ODE.IsCaputoFabrizioDirichletSol`. -/
@[simp, grind =] theorem isCaputoFabrizioDirichletSol_iff (α a b : ℝ) (q u : ℝ → ℝ) :
    IsCaputoFabrizioDirichletSol α a b q u ↔
      ContinuousOn u (Icc a b) ∧ DifferentiableOn ℝ u (Ioo a b) ∧
        DifferentiableOn ℝ (deriv u) (Ioo a b) ∧
        IntervalIntegrable (iteratedDeriv 2 u) volume a b ∧
        u a = 0 ∧ u b = 0 ∧
        ∀ t ∈ Ioo a b, caputoFabrizioDerivExact α a u t + q t * u t = 0 := Iff.rfl

/-- Constructs `ODE.IsCaputoFabrizioDirichletSol` from $C^2([a, b])$ regularity ($a < b$). -/
theorem IsCaputoFabrizioDirichletSol.of_contDiffOn {α a b : ℝ} {q u : ℝ → ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 2 u (Icc a b)) (hua : u a = 0) (hub : u b = 0)
    (heq : ∀ t ∈ Ioo a b, caputoFabrizioDerivExact α a u t + q t * u t = 0) :
    IsCaputoFabrizioDirichletSol α a b q u := by
  have hu_oo : ContDiffOn ℝ 2 u (Ioo a b) := hu.mono Ioo_subset_Icc_self
  refine ⟨hu.continuousOn, hu_oo.differentiableOn (by norm_num),
    (hu_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero, ?_, hua, hub,
    heq⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mpr <|
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab.le).mp
      ((hu.continuousOn_iteratedDerivWithin (m := 2) le_rfl
        (uniqueDiffOn_Icc hab)).intervalIntegrable_of_Icc hab.le)).congr_fun
      (fun t ht ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
        (hu.contDiffAt (Icc_mem_nhds ht.1 ht.2)) (Ioo_subset_Icc_self ht)) measurableSet_Ioo

/-- Integrated-by-parts $C^1$ solution predicate for the Caputo–Fabrizio Dirichlet boundary value
problem $({}^{CF}D_{a^+, C^1}^\alpha u)(t) + q(t) u(t) = 0$ on $(a, b)$ with $u \in C^1([a, b])$
and $u(a) = u(b) = 0$. -/
def IsCaputoFabrizioC1DirichletSol (α a b : ℝ) (q u : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 u (Icc a b) ∧ u a = 0 ∧ u b = 0 ∧
    ∀ t ∈ Ioo a b, caputoFabrizioC1DerivTwo α a u t + q t * u t = 0

/-- Definitional unfolding of `ODE.IsCaputoFabrizioC1DirichletSol`. -/
lemma isCaputoFabrizioC1DirichletSol_def (α a b : ℝ) (q u : ℝ → ℝ) :
    IsCaputoFabrizioC1DirichletSol α a b q u ↔
      ContDiffOn ℝ 1 u (Icc a b) ∧ u a = 0 ∧ u b = 0 ∧
        ∀ t ∈ Ioo a b, caputoFabrizioC1DerivTwo α a u t + q t * u t = 0 := Iff.rfl

/-- Characterization of `ODE.IsCaputoFabrizioC1DirichletSol`. -/
@[simp, grind =] theorem isCaputoFabrizioC1DirichletSol_iff (α a b : ℝ) (q u : ℝ → ℝ) :
    IsCaputoFabrizioC1DirichletSol α a b q u ↔
      ContDiffOn ℝ 1 u (Icc a b) ∧ u a = 0 ∧ u b = 0 ∧
        ∀ t ∈ Ioo a b, caputoFabrizioC1DerivTwo α a u t + q t * u t = 0 := Iff.rfl

end SolutionDefs

/-! ### Green's Integral Representations and Equivalences -/

section GreenEquivalence

private lemma exists_linear_add_double_integral {a b : ℝ} {u : ℝ → ℝ}
    (hab : a < b) (hu_cont : ContinuousOn u (Icc a b))
    (hu_diff : DifferentiableOn ℝ u (Ioo a b)) (hud_diff : DifferentiableOn ℝ (deriv u) (Ioo a b))
    (hu2_int : IntervalIntegrable (iteratedDeriv 2 u) volume a b) :
    ∃ c : ℝ, ∀ t ∈ Icc a b,
      u t = u a + c * (t - a) + ∫ s in a..t, (t - s) * iteratedDeriv 2 u s := by
  let m : ℝ := (a + b) / 2
  have hm : m ∈ Ioo a b := ⟨by dsimp only [m]; linarith, by dsimp only [m]; linarith⟩
  let v : ℝ → ℝ := fun t ↦ deriv u m + ∫ s in m..t, iteratedDeriv 2 u s
  have hv_eq : ∀ t ∈ Ioo a b, deriv u t = v t := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hud_diff.differentiableAt (isOpen_Ioo.mem_nhds (by
        rcases le_total m t with h | h
        · rw [uIcc_of_le h] at hs; exact ⟨by linarith [hm.1, hs.1], by linarith [ht.2, hs.2]⟩
        · rw [uIcc_of_ge h] at hs; exact ⟨by linarith [ht.1, hs.1], by linarith [hm.2, hs.2]⟩
      ))).hasDerivAt) (hu2_int.mono_set (uIcc_subset_uIcc
        (mem_uIcc_of_le hm.1.le hm.2.le) (mem_uIcc_of_le ht.1.le ht.2.le)))
    dsimp only [v]; linarith
  have hv_cont : ContinuousOn v (Icc a b) := continuousOn_const.add <| by
    simpa [uIcc_of_le hab.le] using intervalIntegral.continuousOn_primitive_interval' hu2_int
      (mem_uIcc_of_le hm.1.le hm.2.le)
  refine ⟨v a, fun t ht ↦ ?_⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (((continuousOn_const.sub continuousOn_id).mul (hv_cont.mono (Icc_subset_Icc_right ht.2))).add
      (hu_cont.mono (Icc_subset_Icc_right ht.2)))
    (fun s hs ↦ by
      have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
      have hv_d : HasDerivAt v (iteratedDeriv 2 u s) s :=
        ((hud_diff.differentiableAt (isOpen_Ioo.mem_nhds hs_ab)).hasDerivAt.congr_of_eventuallyEq
          (by filter_upwards [isOpen_Ioo.mem_nhds hs_ab] with w hw; exact (hv_eq w hw).symm)
        ).congr_deriv (by rw [iteratedDeriv_succ, iteratedDeriv_one])
      have hu_d : HasDerivAt u (v s) s :=
        hv_eq s hs_ab ▸ (hu_diff.differentiableAt (isOpen_Ioo.mem_nhds hs_ab)).hasDerivAt
      simpa using (((hasDerivAt_const s t).sub (hasDerivAt_id s)).mul hv_d).add hu_d)
    ((hu2_int.mono_set (uIcc_subset_uIcc left_mem_uIcc
      (mem_uIcc_of_le ht.1 ht.2))).continuousOn_mul (continuousOn_const.sub continuousOn_id))
  simp only [Pi.add_apply, Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, zero_mul, zero_add] at hftc
  linarith

/-- **Green's integral representation for `ODE.IsCaputoFabrizioDirichletSol`**
($1 < \alpha \le 2$, $a < b$, continuous $q$). -/
theorem IsCaputoFabrizioDirichletSol.eq_green_integral {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsCaputoFabrizioDirichletSol α a b q u) :
    ∀ t ∈ Icc a b,
      u t = ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * (q s * u s) := by
  obtain ⟨hu_cont, hu_diff, hud_diff, hu2_int, hua, hub, heq⟩ := hsol
  obtain ⟨c, hc⟩ := exists_linear_add_double_integral hab hu_cont hu_diff hud_diff hu2_int
  have hqu_cont : ContinuousOn (fun s ↦ q s * u s) (Icc a b) := hq.mul hu_cont
  have hqu_int : IntervalIntegrable (fun s ↦ q s * u s) volume a b :=
    hqu_cont.intervalIntegrable_of_Icc hab.le
  have hkern_int : ∀ t ∈ Icc a b,
      ∫ s in a..t, (t - s) * iteratedDeriv 2 u s =
        -(∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * (q s * u s)) := fun t ht ↦ by
    rw [double_integral_iteratedDeriv_two_eq_caputoFabrizio hα₁ hα₂ hu2_int ht,
      ← intervalIntegral.integral_neg, intervalIntegral.integral_of_le ht.1,
      intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      integral_Ioc_eq_integral_Ioo]
    exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      rw [show caputoFabrizioDerivExact α a u s = -(q s * u s) by
        linarith [heq s ⟨hs.1, hs.2.trans_le ht.2⟩]]; ring
  have hc_val : c =
      (∫ s in a..b, ((α - 1) * (b - s) + (2 - α)) * (q s * u s)) / (b - a) := by
    rw [eq_div_iff (sub_pos.mpr hab).ne']
    linarith [hc b ⟨hab.le, le_rfl⟩, hkern_int b ⟨hab.le, le_rfl⟩, hua, hub]
  intro t ht
  rw [integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub hab ht hqu_int,
    hc t ht, hkern_int t ht, hua, zero_add, hc_val]; ring

private lemma intervalIntegral_primitive_eq_sub {a t : ℝ} {f : ℝ → ℝ}
    (hat : a ≤ t) (hf : ContinuousOn f (Icc a t)) :
    ∫ s in a..t, (∫ τ in a..s, f τ) = ∫ s in a..t, (t - s) * f s := by
  let P : ℝ → ℝ := fun s ↦ ∫ τ in a..s, f τ
  have hP_cont : ContinuousOn P (Icc a t) := by
    simpa [P, uIcc_of_le hat] using
      intervalIntegral.continuousOn_primitive_interval' (hf.intervalIntegrable_of_Icc hat)
        left_mem_uIcc
  have hF_deriv : ∀ s ∈ Ioo a t,
      HasDerivAt (fun s ↦ (t - s) * P s) (-P s + (t - s) * f s) s := fun s hs ↦ by
    have hs_int : IntervalIntegrable f volume a s :=
      (hf.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc hs.1.le
    have hP_d : HasDerivAt P (f s) s :=
      intervalIntegral.integral_hasDerivAt_right hs_int
        ((hf.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hf.continuousAt (Icc_mem_nhds hs.1 hs.2))
    have hts_d : HasDerivAt (fun x ↦ t - x) (-1) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).congr_deriv (by norm_num)
    exact (hts_d.mul hP_d).congr_deriv (by ring)
  have hint1 : IntervalIntegrable (fun s ↦ -P s) volume a t :=
    hP_cont.neg.intervalIntegrable_of_Icc hat
  have hint2 : IntervalIntegrable (fun s ↦ (t - s) * f s) volume a t :=
    ((continuousOn_const.sub continuousOn_id).mul hf).intervalIntegrable_of_Icc hat
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hat
    ((continuousOn_const.sub continuousOn_id).mul hP_cont) hF_deriv (hint1.add hint2)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_neg] at hftc
  dsimp only [P] at hftc
  simp only [Pi.mul_apply, Pi.sub_apply, id_eq, sub_self, zero_mul,
    intervalIntegral.integral_same, mul_zero] at hftc
  linarith

private lemma c1_forward {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsCaputoFabrizioC1DirichletSol α a b q u) :
    ∀ t ∈ Icc a b,
      u t = ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * (q s * u s) := by
  obtain ⟨hu_cd, hua, hub, heq⟩ := hsol
  set lam : ℝ := (α - 1) / (2 - α)
  have h2α : 0 < 2 - α := sub_pos.mpr hα₂
  have hlam : 0 < lam := div_pos (sub_pos.mpr hα₁) h2α
  let v : ℝ → ℝ := derivWithin u (Icc a b)
  have hv_cont : ContinuousOn v (Icc a b) :=
    hu_cd.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl
  have hv_eq : ∀ t ∈ Ioo a b, deriv u t = v t := fun t ht ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm
  have hv_a : derivWithin u (Ici a) a = v a := by
    dsimp only [v]
    rw [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds hab)]
  let d₀ : ℝ := v a
  let I : ℝ → ℝ := fun t ↦ ∫ τ in a..t, Real.exp (lam * τ) * v τ
  let J : ℝ → ℝ := fun t ↦ Real.exp (-lam * t) * I t
  have hexp_v : ContinuousOn (fun τ ↦ Real.exp (lam * τ) * v τ) (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hv_cont
  have hI_cont : ContinuousOn I (Icc a b) := by
    simpa [I, uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' (hexp_v.intervalIntegrable_of_Icc hab.le)
        left_mem_uIcc
  have hJ_cont : ContinuousOn J (Icc a b) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hI_cont
  have hJ_eq : ∀ t ∈ Icc a b,
      J t = ∫ τ in Ioo a t, Real.exp (-lam * (t - τ)) * deriv u τ := fun t ht ↦ by
    dsimp only [J, I]
    rw [intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
      ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
    rw [hv_eq τ ⟨hτ.1, hτ.2.trans_le ht.2⟩, ← mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hJ_deriv : ∀ t ∈ Ioo a b, HasDerivAt J (-lam * J t + v t) t := fun t ht ↦ by
    have hI_int : IntervalIntegrable (fun τ ↦ Real.exp (lam * τ) * v τ) volume a t :=
      (hexp_v.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le
    have hI_d : HasDerivAt I (Real.exp (lam * t) * v t) t :=
      intervalIntegral.integral_hasDerivAt_right hI_int
        ((hexp_v.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hexp_v.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-lam * s)) (-lam * Real.exp (-lam * t)) t :=
      ((hasDerivAt_id t).const_mul (-lam)).exp.congr_deriv (by simp [mul_comm])
    refine (hexp_d.mul hI_d).congr_deriv ?_
    dsimp only [J]
    rw [show -lam * Real.exp (-lam * t) * I t + Real.exp (-lam * t) * (Real.exp (lam * t) * v t) =
        -lam * (Real.exp (-lam * t) * I t) +
          (Real.exp (-lam * t) * Real.exp (lam * t)) * v t by ring,
      ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero, one_mul]
  let K : ℝ → ℝ := fun s ↦ Real.exp (-lam * (s - a)) * d₀ - (2 - α) * (q s * u s)
  have hK_cont : ContinuousOn K (Icc a b) :=
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn.mul
        continuousOn_const).sub (continuousOn_const.mul (hq.mul hu_cd.continuousOn))
  have hJ_eq_int : ∀ t ∈ Icc a b,
      J t = (d₀ / lam) * (1 - Real.exp (-lam * (t - a))) -
        (2 - α) * ∫ s in a..t, q s * u s := fun t ht ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hJ_cont.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
        have hEq := heq s hs_ab
        simp only [caputoFabrizioC1DerivTwo_def, hα₂.ne, ↓reduceIte, smul_eq_mul] at hEq
        change (1 / (2 - α)) * (deriv u s - Real.exp (-lam * (s - a)) * derivWithin u (Ici a) a -
          lam * ∫ τ in Ioo a s, Real.exp (-lam * (s - τ)) * deriv u τ) + q s * u s = 0 at hEq
        rw [← hJ_eq s (Ioo_subset_Icc_self hs_ab), hv_eq s hs_ab, hv_a] at hEq
        have hval : -lam * J s + v s = K s := by
          dsimp only [K, d₀] at hEq ⊢
          have hmul := congrArg ((2 - α) * ·) hEq
          rw [mul_add, mul_zero, ← mul_assoc, mul_one_div_cancel h2α.ne', one_mul] at hmul
          linarith
        exact hval ▸ hJ_deriv s hs_ab)
      ((hK_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hJa : J a = 0 := by simp [J, I]
    have hK_split : ∫ s in a..t, K s =
        d₀ * (∫ s in a..t, Real.exp (-lam * (s - a))) -
          (2 - α) * ∫ s in a..t, q s * u s := by
      have h1 : IntervalIntegrable (fun s ↦ Real.exp (-lam * (s - a)) * d₀) volume a t :=
        ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).mul
            continuous_const).intervalIntegrable a t
      have h2 : IntervalIntegrable (fun s ↦ (2 - α) * (q s * u s)) volume a t :=
        ((hq.mul hu_cd.continuousOn).mono (Icc_subset_Icc_right ht.2) |>.const_mul
          (2 - α)).intervalIntegrable_of_Icc ht.1
      rw [show K = fun s ↦ Real.exp (-lam * (s - a)) * d₀ - (2 - α) * (q s * u s) from rfl,
        intervalIntegral.integral_sub h1 h2, intervalIntegral.integral_mul_const,
        intervalIntegral.integral_const_mul]; ring
    have hexp_int : ∫ s in a..t, Real.exp (-lam * (s - a)) =
        (1 / lam) * (1 - Real.exp (-lam * (t - a))) := by
      have hd : ∀ s ∈ Ioo a t,
          HasDerivAt (fun x ↦ -(1 / lam) * Real.exp (-lam * (x - a)))
            (Real.exp (-lam * (s - a))) s := fun s _ ↦ by
        have h1 : HasDerivAt (fun x ↦ Real.exp (-lam * (x - a)))
            (-lam * Real.exp (-lam * (s - a))) s :=
          (((hasDerivAt_id s).sub_const a).const_mul (-lam)).exp.congr_deriv (by simp [mul_comm])
        exact (h1.const_mul (-(1 / lam))).congr_deriv (by field_simp [hlam.ne'])
      have hftc2 := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
        ((continuous_const.mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const)))).continuousOn)
        hd ((Real.continuous_exp.comp
          (continuous_const.mul (continuous_id.sub continuous_const))).intervalIntegrable a t)
      simp only [Pi.mul_apply, Function.comp_apply, Pi.sub_apply, id_eq, sub_self, mul_zero,
        Real.exp_zero] at hftc2
      rw [hftc2]; ring
    rw [hJa, sub_zero, hK_split, hexp_int] at hftc
    rw [← hftc]; ring
  let w : ℝ → ℝ := fun t ↦ d₀ - (2 - α) * (q t * u t) - (α - 1) * ∫ s in a..t, q s * u s
  have hv_w_oo : EqOn v w (Ioo a b) := fun t ht ↦ by
    have hEq := heq t ht
    simp only [caputoFabrizioC1DerivTwo_def, hα₂.ne, ↓reduceIte, smul_eq_mul] at hEq
    change (1 / (2 - α)) * (deriv u t - Real.exp (-lam * (t - a)) * derivWithin u (Ici a) a -
      lam * ∫ τ in Ioo a t, Real.exp (-lam * (t - τ)) * deriv u τ) + q t * u t = 0 at hEq
    rw [← hJ_eq t (Ioo_subset_Icc_self ht), hJ_eq_int t (Ioo_subset_Icc_self ht),
      hv_eq t ht, hv_a] at hEq
    have hmul := congrArg ((2 - α) * ·) hEq
    rw [mul_add, mul_zero, ← mul_assoc, mul_one_div_cancel h2α.ne', one_mul] at hmul
    dsimp only [w, d₀, lam] at hmul ⊢
    have hlam_mul : (α - 1) / (2 - α) * ((2 - α) * ∫ s in a..t, q s * u s) =
        (α - 1) * ∫ s in a..t, q s * u s := by field_simp [h2α.ne']
    have hlam_d : (α - 1) / (2 - α) * (v a / ((α - 1) / (2 - α)) *
        (1 - Real.exp (-((α - 1) / (2 - α)) * (t - a)))) =
        v a * (1 - Real.exp (-((α - 1) / (2 - α)) * (t - a))) := by
      field_simp [(sub_pos.mpr hα₁).ne', h2α.ne']
    linarith
  have hqu_cont : ContinuousOn (fun s ↦ q s * u s) (Icc a b) := hq.mul hu_cd.continuousOn
  have hqu_int : IntervalIntegrable (fun s ↦ q s * u s) volume a b :=
    hqu_cont.intervalIntegrable_of_Icc hab.le
  have hu_lin : ∀ t ∈ Icc a b,
      u t = d₀ * (t - a) - ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * (q s * u s) := by
    intro t ht
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      (hu_cd.continuousOn.mono (Icc_subset_Icc_right ht.2))
      (fun s hs ↦ by
        have hs_ab : s ∈ Ioo a b := ⟨hs.1, hs.2.trans_le ht.2⟩
        rw [← hv_eq s hs_ab]
        exact ((hu_cd.differentiableOn one_ne_zero).differentiableAt
          (Icc_mem_nhds hs_ab.1 hs_ab.2)).hasDerivAt)
      ((hv_cont.mono (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1)
    have hint_w : ∫ s in a..t, v s = ∫ s in a..t, w s := by
      rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
      exact hv_w_oo ⟨hs.1, hs.2.trans_le ht.2⟩
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ d₀) volume a t := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s ↦ (2 - α) * (q s * u s)) volume a t :=
      ((hqu_cont.mono (Icc_subset_Icc_right ht.2)).const_mul (2 - α)).intervalIntegrable_of_Icc ht.1
    have h3 : IntervalIntegrable (fun s ↦ (α - 1) * ∫ τ in a..s, q τ * u τ) volume a t := by
      have hP : ContinuousOn (fun s ↦ ∫ τ in a..s, q τ * u τ) (Icc a b) := by
        simpa [uIcc_of_le hab.le] using
          intervalIntegral.continuousOn_primitive_interval' hqu_int left_mem_uIcc
      exact ((hP.mono (Icc_subset_Icc_right ht.2)).const_mul (α - 1)).intervalIntegrable_of_Icc ht.1
    have hw_split : ∫ s in a..t, w s =
        d₀ * (t - a) - (2 - α) * (∫ s in a..t, q s * u s) -
          (α - 1) * ∫ s in a..t, (∫ τ in a..s, q τ * u τ) := by
      rw [show w = fun s ↦ d₀ - (2 - α) * (q s * u s) -
          (α - 1) * ∫ τ in a..s, q τ * u τ from rfl,
        intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    have hkern_split : ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * (q s * u s) =
        (α - 1) * (∫ s in a..t, (t - s) * (q s * u s)) +
          (2 - α) * ∫ s in a..t, q s * u s := by
      have ha_int : IntervalIntegrable (fun s ↦ (α - 1) * ((t - s) * (q s * u s))) volume a t :=
        (((continuousOn_const.sub continuousOn_id).mul
          (hqu_cont.mono (Icc_subset_Icc_right ht.2))).const_mul
            (α - 1)).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ha_int h2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hprim := intervalIntegral_primitive_eq_sub ht.1
      (hqu_cont.mono (Icc_subset_Icc_right ht.2))
    rw [hprim] at hw_split
    linarith [hua, hftc, hint_w, hw_split, hkern_split]
  have hd₀_val : d₀ = (∫ s in a..b, ((α - 1) * (b - s) + (2 - α)) * (q s * u s)) / (b - a) := by
    rw [eq_div_iff (sub_pos.mpr hab).ne']
    linarith [hu_lin b ⟨hab.le, le_rfl⟩, hub]
  intro t ht
  rw [integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub hab ht hqu_int,
    hu_lin t ht, hd₀_val]; ring

private lemma c1_backward {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hu : ContinuousOn u (Icc a b))
    (hrep : ∀ t ∈ Icc a b, u t =
      ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * (q s * u s)) :
    IsCaputoFabrizioC1DirichletSol α a b q u := by
  have h2α : 0 < 2 - α := sub_pos.mpr hα₂
  set lam : ℝ := (α - 1) / (2 - α)
  have hlam : 0 < lam := div_pos (sub_pos.mpr hα₁) h2α
  have hqu_cont : ContinuousOn (fun s ↦ q s * u s) (Icc a b) := hq.mul hu
  have hqu_int : IntervalIntegrable (fun s ↦ q s * u s) volume a b :=
    hqu_cont.intervalIntegrable_of_Icc hab.le
  let c : ℝ := (∫ s in a..b, ((α - 1) * (b - s) + (2 - α)) * (q s * u s)) / (b - a)
  let P : ℝ → ℝ := fun t ↦ ∫ s in a..t, q s * u s
  have hP_cont : ContinuousOn P (Icc a b) := by
    simpa [P, uIcc_of_le hab.le] using
      intervalIntegral.continuousOn_primitive_interval' hqu_int left_mem_uIcc
  let w : ℝ → ℝ := fun t ↦ c - (2 - α) * (q t * u t) - (α - 1) * P t
  have hw_cont : ContinuousOn w (Icc a b) :=
    (continuousOn_const.sub (continuousOn_const.mul hqu_cont)).sub (continuousOn_const.mul hP_cont)
  let w_ext : ℝ → ℝ := fun s ↦ w (Set.projIcc a b hab.le s)
  have hw_ext_cont : Continuous w_ext :=
    hw_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      fun s ↦ (Set.projIcc a b hab.le s).property
  have hw_ext_eq : EqOn w_ext w (Icc a b) := fun s hs ↦ by
    dsimp only [w_ext]; rw [projIcc_of_mem hab.le hs]
  let W : ℝ → ℝ := fun t ↦ ∫ s in a..t, w_ext s
  have hW_deriv : ∀ t : ℝ, HasDerivAt W (w_ext t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hw_ext_cont.intervalIntegrable a t)
      hw_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hw_ext_cont.continuousAt
  have hW_cd : ContDiffOn ℝ 1 W (Icc a b) :=
    (contDiff_one_iff_deriv.mpr ⟨fun t ↦ (hW_deriv t).differentiableAt, by
      have hdw_eq : deriv W = w_ext := funext fun t ↦ (hW_deriv t).deriv
      rwa [hdw_eq]⟩).contDiffOn
  have huW : EqOn u W (Icc a b) := fun t ht ↦ by
    have hW_t : W t = ∫ s in a..t, w s := by
      rw [show W t = ∫ s in a..t, w_ext s from rfl, intervalIntegral.integral_of_le ht.1,
        intervalIntegral.integral_of_le ht.1, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦
        hw_ext_eq ⟨hs.1.le, hs.2.le.trans ht.2⟩
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ c) volume a t := intervalIntegrable_const
    have h2 : IntervalIntegrable (fun s ↦ (2 - α) * (q s * u s)) volume a t :=
      ((hqu_cont.mono (Icc_subset_Icc_right ht.2)).const_mul (2 - α)).intervalIntegrable_of_Icc ht.1
    have h3 : IntervalIntegrable (fun s ↦ (α - 1) * P s) volume a t :=
      ((hP_cont.mono (Icc_subset_Icc_right ht.2)).const_mul (α - 1)).intervalIntegrable_of_Icc ht.1
    have hw_split : ∫ s in a..t, w s =
        c * (t - a) - (2 - α) * P t - (α - 1) * ∫ s in a..t, P s := by
      rw [show w = fun s ↦ c - (2 - α) * (q s * u s) - (α - 1) * P s from rfl,
        intervalIntegral.integral_sub (h1.sub h2) h3, intervalIntegral.integral_sub h1 h2,
        intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
      ring
    have hkern_split : ∫ s in a..t, ((α - 1) * (t - s) + (2 - α)) * (q s * u s) =
        (α - 1) * (∫ s in a..t, (t - s) * (q s * u s)) +
          (2 - α) * P t := by
      have ha_int : IntervalIntegrable (fun s ↦ (α - 1) * ((t - s) * (q s * u s))) volume a t :=
        (((continuousOn_const.sub continuousOn_id).mul
          (hqu_cont.mono (Icc_subset_Icc_right ht.2))).const_mul
            (α - 1)).intervalIntegrable_of_Icc ht.1
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ha_int h2]
      exact intervalIntegral.integral_congr fun _ _ ↦ by ring
    have hprim := intervalIntegral_primitive_eq_sub ht.1
      (hqu_cont.mono (Icc_subset_Icc_right ht.2))
    have hc_mul : ((t - a) / (b - a)) *
        ∫ s in a..b, ((α - 1) * (b - s) + (2 - α)) * (q s * u s) = c * (t - a) := by
      dsimp only [c]; field_simp [(sub_pos.mpr hab).ne']
    rw [hprim] at hw_split
    rw [hrep t ht, integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub hab ht hqu_int, hc_mul]
    linarith [hW_t, hw_split, hkern_split]
  have hu_cd : ContDiffOn ℝ 1 u (Icc a b) := hW_cd.congr huW
  have hua : u a = 0 := by rw [huW ⟨le_rfl, hab.le⟩]; simp [W]
  have hub : u b = 0 := by
    rw [hrep b ⟨hab.le, le_rfl⟩,
      integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub hab ⟨hab.le, le_rfl⟩ hqu_int,
      div_self (sub_pos.mpr hab).ne', one_mul, sub_self]
  have hderiv_a : derivWithin u (Ici a) a = c := by
    have hdw : derivWithin u (Icc a b) a = derivWithin W (Icc a b) a :=
      derivWithin_congr huW (huW ⟨le_rfl, hab.le⟩)
    have ha_ici : derivWithin u (Ici a) a = derivWithin u (Icc a b) a := by
      rw [← Set.Ici_inter_Iic, derivWithin_inter (Iic_mem_nhds hab)]
    rw [ha_ici, hdw,
      (hW_deriv a).differentiableAt.derivWithin (uniqueDiffOn_Icc hab _ ⟨le_rfl, hab.le⟩),
      (hW_deriv a).deriv, hw_ext_eq ⟨le_rfl, hab.le⟩]
    simp [w, P, hua]
  refine ⟨hu_cd, hua, hub, fun t ht ↦ ?_⟩
  have hderiv_t : deriv u t = w t := by
    have hdw : derivWithin u (Icc a b) t = derivWithin W (Icc a b) t :=
      derivWithin_congr huW (huW (Ioo_subset_Icc_self ht))
    rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2), hdw,
      (hW_deriv t).differentiableAt.derivWithin
        (uniqueDiffOn_Icc hab _ (Ioo_subset_Icc_self ht)),
      (hW_deriv t).deriv, hw_ext_eq (Ioo_subset_Icc_self ht)]
  have hexp_cont : Continuous fun τ : ℝ ↦ Real.exp (-lam * (t - τ)) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))
  have hP_e_int : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * P τ) volume a t :=
    (hexp_cont.continuousOn.mul
      (hP_cont.mono (Icc_subset_Icc_right ht.2.le))).intervalIntegrable_of_Icc ht.1.le
  have hqu_e_int :
      IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * (q τ * u τ)) volume a t :=
    (hexp_cont.continuousOn.mul
      (hqu_cont.mono (Icc_subset_Icc_right ht.2.le))).intervalIntegrable_of_Icc ht.1.le
  have hF_deriv : ∀ τ ∈ Ioo a t,
      HasDerivAt (fun τ ↦ Real.exp (-lam * (t - τ)) * P τ)
        (lam * (Real.exp (-lam * (t - τ)) * P τ) +
          Real.exp (-lam * (t - τ)) * (q τ * u τ)) τ := fun τ hτ ↦ by
    have hexp_d : HasDerivAt (fun s ↦ Real.exp (-lam * (t - s)))
        (lam * Real.exp (-lam * (t - τ))) τ :=
      (((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul (-lam)).exp.congr_deriv
        (by dsimp; ring)
    have hτ_ab : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans ht.2⟩
    have hP_d : HasDerivAt P (q τ * u τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        ((hqu_cont.mono (Icc_subset_Icc_right hτ_ab.2.le)).intervalIntegrable_of_Icc hτ_ab.1.le)
        ((hqu_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo τ hτ_ab)
        (hqu_cont.continuousAt (Icc_mem_nhds hτ_ab.1 hτ_ab.2))
    exact (hexp_d.mul hP_d).congr_deriv (by ring)
  have hftc_F := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
    (hexp_cont.continuousOn.mul (hP_cont.mono (Icc_subset_Icc_right ht.2.le))) hF_deriv
    ((hP_e_int.const_mul lam).add hqu_e_int)
  rw [intervalIntegral.integral_add (hP_e_int.const_mul lam) hqu_e_int,
    intervalIntegral.integral_const_mul] at hftc_F
  simp only [Pi.mul_apply, P, sub_self, mul_zero, Real.exp_zero, one_mul,
    intervalIntegral.integral_same, sub_zero] at hftc_F
  have hexp_int : ∫ τ in a..t, Real.exp (-lam * (t - τ)) =
      (1 / lam) * (1 - Real.exp (-lam * (t - a))) := by
    have hd : ∀ τ ∈ Ioo a t,
        HasDerivAt (fun s ↦ (1 / lam) * Real.exp (-lam * (t - s)))
          (Real.exp (-lam * (t - τ))) τ := fun τ _ ↦ by
      have h1 : HasDerivAt (fun s ↦ Real.exp (-lam * (t - s)))
          (lam * Real.exp (-lam * (t - τ))) τ :=
        (((hasDerivAt_const τ t).sub (hasDerivAt_id τ)).const_mul (-lam)).exp.congr_deriv
          (by dsimp; ring)
      exact (h1.const_mul (1 / lam)).congr_deriv (by field_simp [hlam.ne'])
    have hftc_e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le
      (continuousOn_const.mul hexp_cont.continuousOn) hd (hexp_cont.intervalIntegrable a t)
    simp only [Pi.mul_apply] at hftc_e
    rw [hftc_e, sub_self, mul_zero, Real.exp_zero]; ring
  have hI_du : ∫ τ in Ioo a t, Real.exp (-lam * (t - τ)) * deriv u τ =
      c * ((1 / lam) * (1 - Real.exp (-lam * (t - a)))) -
        (2 - α) * (∫ τ in a..t, Real.exp (-lam * (t - τ)) * (q τ * u τ)) -
        (α - 1) * ∫ τ in a..t, Real.exp (-lam * (t - τ)) * P τ := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.1.le]
    have hcongr : ∫ τ in a..t, Real.exp (-lam * (t - τ)) * deriv u τ =
        ∫ τ in a..t, Real.exp (-lam * (t - τ)) * w τ := by
      rw [intervalIntegral.integral_of_le ht.1.le, intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun τ hτ ↦ ?_
      have hτ_ab : τ ∈ Ioo a b := ⟨hτ.1, hτ.2.trans ht.2⟩
      have hdu_τ : deriv u τ = w τ := by
        have hdw : derivWithin u (Icc a b) τ = derivWithin W (Icc a b) τ :=
          derivWithin_congr huW (huW (Ioo_subset_Icc_self hτ_ab))
        rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hτ_ab.1 hτ_ab.2), hdw,
          (hW_deriv τ).differentiableAt.derivWithin
            (uniqueDiffOn_Icc hab _ (Ioo_subset_Icc_self hτ_ab)),
          (hW_deriv τ).deriv, hw_ext_eq (Ioo_subset_Icc_self hτ_ab)]
      rw [hdu_τ]
    have hc_int : IntervalIntegrable (fun τ ↦ Real.exp (-lam * (t - τ)) * c) volume a t :=
      (hexp_cont.mul continuous_const).intervalIntegrable a t
    rw [hcongr, show (fun τ ↦ Real.exp (-lam * (t - τ)) * w τ) =
        fun τ ↦ Real.exp (-lam * (t - τ)) * c -
          (2 - α) * (Real.exp (-lam * (t - τ)) * (q τ * u τ)) -
          (α - 1) * (Real.exp (-lam * (t - τ)) * P τ) from funext fun _ ↦ by dsimp only [w]; ring,
      intervalIntegral.integral_sub (hc_int.sub (hqu_e_int.const_mul (2 - α)))
        (hP_e_int.const_mul (α - 1)),
      intervalIntegral.integral_sub hc_int (hqu_e_int.const_mul (2 - α)),
      intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hexp_int]; ring
  rw [caputoFabrizioC1DerivTwo_def, ite_eq_right hα₂.ne]
  simp only [smul_eq_mul, hderiv_t, hderiv_a]
  change (1 / (2 - α)) * (w t - Real.exp (-lam * (t - a)) * c -
    lam * ∫ τ in Ioo a t, Real.exp (-lam * (t - τ)) * deriv u τ) + q t * u t = 0
  rw [hI_du]
  have hftc_F' : P t = lam * (∫ τ in a..t, Real.exp (-lam * (t - τ)) * P τ) +
      ∫ τ in a..t, Real.exp (-lam * (t - τ)) * (q τ * u τ) := hftc_F.symm
  have hlam_eq : lam * (2 - α) = α - 1 := div_mul_cancel₀ _ h2α.ne'
  have hlam_mul : lam * (c * ((1 / lam) * (1 - Real.exp (-lam * (t - a)))) -
      (2 - α) * (∫ τ in a..t, Real.exp (-lam * (t - τ)) * (q τ * u τ)) -
      (α - 1) * ∫ τ in a..t, Real.exp (-lam * (t - τ)) * P τ) =
      c * (1 - Real.exp (-lam * (t - a))) - (α - 1) * P t := by
    calc lam * (c * ((1 / lam) * (1 - Real.exp (-lam * (t - a)))) -
          (2 - α) * (∫ τ in a..t, Real.exp (-lam * (t - τ)) * (q τ * u τ)) -
          (α - 1) * ∫ τ in a..t, Real.exp (-lam * (t - τ)) * P τ)
        = (lam * (1 / lam)) * (c * (1 - Real.exp (-lam * (t - a)))) -
            (lam * (2 - α)) * (∫ τ in a..t, Real.exp (-lam * (t - τ)) * (q τ * u τ)) -
            (α - 1) * (lam * ∫ τ in a..t, Real.exp (-lam * (t - τ)) * P τ) := by ring
      _ = 1 * (c * (1 - Real.exp (-lam * (t - a)))) -
            (α - 1) * (∫ τ in a..t, Real.exp (-lam * (t - τ)) * (q τ * u τ)) -
            (α - 1) * (lam * ∫ τ in a..t, Real.exp (-lam * (t - τ)) * P τ) := by
          rw [mul_one_div_cancel hlam.ne', hlam_eq]
      _ = c * (1 - Real.exp (-lam * (t - a))) - (α - 1) * P t := by
          rw [hftc_F']; ring
  rw [hlam_mul]
  dsimp only [w]
  have hzero : (1 / (2 - α)) * (c - (2 - α) * (q t * u t) - (α - 1) * P t -
      Real.exp (-lam * (t - a)) * c -
      (c * (1 - Real.exp (-lam * (t - a))) - (α - 1) * P t)) + q t * u t =
      ((1 / (2 - α)) * (2 - α) - 1) * (-(q t * u t)) := by ring
  rw [hzero, one_div_mul_cancel h2α.ne', sub_self, zero_mul]

/-- **Green's integral representation for `ODE.IsCaputoFabrizioC1DirichletSol`**
($1 < \alpha < 2$, $a < b$, continuous $q$). -/
theorem IsCaputoFabrizioC1DirichletSol.eq_green_integral {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hsol : IsCaputoFabrizioC1DirichletSol α a b q u) :
    ∀ t ∈ Icc a b, u t = ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * (q s * u s) :=
  c1_forward hα₁ hα₂ hab hq hsol

/-- **Equivalence between `ODE.IsCaputoFabrizioC1DirichletSol` and Green's integral equation**
for $1 < \alpha < 2$, $a < b$, and continuous $q$ (with no differentiability assumption outside
$[a, b]$). -/
theorem isCaputoFabrizioC1DirichletSol_iff_green_integral {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α < 2) (hab : a < b) (hq : ContinuousOn q (Icc a b)) :
    IsCaputoFabrizioC1DirichletSol α a b q u ↔
      ContinuousOn u (Icc a b) ∧
        ∀ t ∈ Icc a b, u t =
          ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * (q s * u s) :=
  ⟨fun hsol ↦ ⟨hsol.1.continuousOn, hsol.eq_green_integral hα₁ hα₂ hab hq⟩,
   fun ⟨hu, hrep⟩ ↦ c1_backward hα₁ hα₂ hab hq hu hrep⟩

/-- **Converse regularity bridge**: any $C^2([a, b])$ solution of the Caputo–Fabrizio Dirichlet
Green's integral equation ($1 < \alpha \le 2$, $a < b$, continuous $q$) is a classical
`ODE.IsCaputoFabrizioDirichletSol` (with no differentiability assumption outside $[a, b]$). -/
theorem isCaputoFabrizioDirichletSol_of_green_integral_of_contDiffOn {α a b : ℝ} {q u : ℝ → ℝ}
    (hα₁ : 1 < α) (hα₂ : α ≤ 2) (hab : a < b) (hq : ContinuousOn q (Icc a b))
    (hu : ContDiffOn ℝ 2 u (Icc a b))
    (hrep : ∀ t ∈ Icc a b, u t =
      ∫ s in a..b, caputoFabrizioDirichletGreenKernel α a b t s * (q s * u s)) :
    IsCaputoFabrizioDirichletSol α a b q u := by
  rcases hα₂.eq_or_lt with rfl | hα_lt
  · have hqu_cont : ContinuousOn (fun s ↦ q s * u s) (Icc a b) := hq.mul hu.continuousOn
    have hqu_int : IntervalIntegrable (fun s ↦ q s * u s) volume a b :=
      hqu_cont.intervalIntegrable_of_Icc hab.le
    let c : ℝ := (∫ s in a..b, (b - s) * (q s * u s)) / (b - a)
    have hu_lin : ∀ t ∈ Icc a b, u t = c * (t - a) - ∫ s in a..t, (t - s) * (q s * u s) := by
      intro t ht
      have hint_eq1 : ∫ s in a..b, ((2 - 1) * (b - s) + (2 - 2)) * (q s * u s) =
          ∫ s in a..b, (b - s) * (q s * u s) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      have hint_eq2 : ∫ s in a..t, ((2 - 1) * (t - s) + (2 - 2)) * (q s * u s) =
          ∫ s in a..t, (t - s) * (q s * u s) :=
        intervalIntegral.integral_congr fun _ _ ↦ by ring
      rw [hrep t ht, integral_caputoFabrizioDirichletGreenKernel_mul_eq_sub hab ht hqu_int,
        hint_eq1, hint_eq2]
      dsimp only [c]; ring
    have hua : u a = 0 := by rw [hu_lin a ⟨le_rfl, hab.le⟩]; simp
    have hub : u b = 0 := by
      rw [hu_lin b ⟨hab.le, le_rfl⟩]; dsimp only [c]
      rw [div_mul_cancel₀ _ (sub_pos.mpr hab).ne', sub_self]
    refine IsCaputoFabrizioDirichletSol.of_contDiffOn hab hu hua hub fun t ht ↦ ?_
    let P : ℝ → ℝ := fun s ↦ ∫ τ in a..s, q τ * u τ
    let w_ext : ℝ → ℝ := fun s ↦ (c - P (Set.projIcc a b hab.le s))
    have hP_cont : ContinuousOn P (Icc a b) := by
      simpa [P, uIcc_of_le hab.le] using
        intervalIntegral.continuousOn_primitive_interval' hqu_int left_mem_uIcc
    have hw_ext_cont : Continuous w_ext :=
      continuous_const.sub (hP_cont.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
        fun s ↦ (Set.projIcc a b hab.le s).property)
    let W : ℝ → ℝ := fun x ↦ ∫ s in a..x, w_ext s
    have hW_deriv : ∀ x : ℝ, HasDerivAt W (w_ext x) x := fun x ↦
      intervalIntegral.integral_hasDerivAt_right (hw_ext_cont.intervalIntegrable a x)
        hw_ext_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hw_ext_cont.continuousAt
    have huW : EqOn u W (Icc a b) := fun x hx ↦ by
      have hW_x : W x = ∫ s in a..x, (c - P s) := by
        rw [show W x = ∫ s in a..x, w_ext s from rfl, intervalIntegral.integral_of_le hx.1,
          intervalIntegral.integral_of_le hx.1, integral_Ioc_eq_integral_Ioo,
          integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
          dsimp only [w_ext]; rw [projIcc_of_mem hab.le ⟨hs.1.le, hs.2.le.trans hx.2⟩]
      rw [hu_lin x hx, hW_x,
        intervalIntegral.integral_sub intervalIntegrable_const
          ((hP_cont.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1),
        intervalIntegral.integral_const, smul_eq_mul,
        intervalIntegral_primitive_eq_sub hx.1 (hqu_cont.mono (Icc_subset_Icc_right hx.2))]; ring
    have hdu_oo : EqOn (deriv u) w_ext (Ioo a b) := fun x hx ↦ by
      have hdw : derivWithin u (Icc a b) x = derivWithin W (Icc a b) x :=
        derivWithin_congr huW (huW (Ioo_subset_Icc_self hx))
      rw [← derivWithin_of_mem_nhds (Icc_mem_nhds hx.1 hx.2), hdw,
        (hW_deriv x).differentiableAt.derivWithin
          (uniqueDiffOn_Icc hab _ (Ioo_subset_Icc_self hx)),
        (hW_deriv x).deriv]
    have hP_d : HasDerivAt P (q t * u t) t :=
      intervalIntegral.integral_hasDerivAt_right
        ((hqu_cont.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
        ((hqu_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
        (hqu_cont.continuousAt (Icc_mem_nhds ht.1 ht.2))
    have hw_d : HasDerivAt w_ext (-(q t * u t)) t := by
      have hev : w_ext =ᶠ[𝓝 t] fun s ↦ c - P s := by
        filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
        dsimp only [w_ext]; rw [projIcc_of_mem hab.le hs]
      exact (hP_d.const_sub c).congr_of_eventuallyEq hev
    have hd2 : iteratedDeriv 2 u t = -(q t * u t) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      exact (hw_d.congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hdu_oo hs)).deriv
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, caputoFabrizioDerivExact_natCast, hd2]; ring
  · obtain ⟨_, hua, hub, heq⟩ := c1_backward hα₁ hα_lt hab hq hu.continuousOn hrep
    refine IsCaputoFabrizioDirichletSol.of_contDiffOn hab hu hua hub fun t ht ↦ ?_
    let b' : ℝ := (t + b) / 2
    have htb' : t < b' := by dsimp only [b']; linarith [ht.2]
    have hb'b : b' < b := by dsimp only [b']; linarith [ht.2]
    have hab' : a < b' := ht.1.trans htb'
    have hu_b' : ContDiffOn ℝ 2 u (Icc a b') := hu.mono (Icc_subset_Icc_right hb'b.le)
    have hu_oo : ContDiffOn ℝ 2 u (Ioo a b') := hu_b'.mono Ioo_subset_Icc_self
    have hdf_cont : ContinuousOn (derivWithin u (Icc a b')) (Icc a b') :=
      hu_b'.continuousOn_derivWithin (uniqueDiffOn_Icc hab') one_le_two
    have hdf_diff : DifferentiableOn ℝ (deriv u) (Ioo a b') :=
      (hu_oo.deriv_of_isOpen isOpen_Ioo (by norm_num)).differentiableOn one_ne_zero
    have hu2_int : IntervalIntegrable (iteratedDeriv 2 u) volume a b' :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hab'.le).mpr <|
        ((intervalIntegrable_iff_integrableOn_Ioo_of_le hab'.le).mp
          ((hu_b'.continuousOn_iteratedDerivWithin (m := 2) le_rfl
            (uniqueDiffOn_Icc hab')).intervalIntegrable_of_Icc hab'.le)).congr_fun
          (fun s hs ↦ iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab')
            (hu_b'.contDiffAt (Icc_mem_nhds hs.1 hs.2)) (Ioo_subset_Icc_self hs)) measurableSet_Ioo
    rw [caputoFabrizioDerivExact_eq_caputoFabrizioC1DerivTwo hα₁ hα₂ hdf_cont hdf_diff hu2_int
      ⟨ht.1, htb'⟩]
    exact heq t ht

end GreenEquivalence

/-! ### Exponential–Damped Caputo–Fabrizio Eigenfunctions and Sanity Checks -/

section EigenfunctionsAndSanity

/-- **Exponentially damped Caputo–Fabrizio derivative formula**: for $w > 0$,
$\alpha = 1 + \frac{w}{1 + w} \in (1, 2)$, and $v \in C^2(\mathbb{R})$ with $v(0) = 0$, the
damped function $u(x) = \mathrm{e}^{-w x} v(x)$ satisfies
$({}^{CF}D_{0^+}^\alpha u)(t) = (1 + w)\,\mathrm{e}^{-w t}\bigl(v'(t) - v'(0) - 2 w v(t) +
w^2 \int_0^t v(\tau)\,\mathrm{d}\tau\bigr)$ for all $t > 0$. -/
theorem caputoFabrizioDerivExact_exp_neg_mul {w : ℝ} (hw : 0 < w) {v : ℝ → ℝ}
    (hv_cd : ContDiff ℝ 2 v) (hv0 : v 0 = 0) {t : ℝ} (ht : 0 < t) :
    caputoFabrizioDerivExact (1 + w / (1 + w)) 0 (fun x ↦ Real.exp (-w * x) * v x) t =
      (1 + w) * Real.exp (-w * t) *
        (deriv v t - deriv v 0 - 2 * w * v t + w ^ 2 * ∫ τ in (0 : ℝ)..t, v τ) := by
  set α : ℝ := 1 + w / (1 + w)
  let u : ℝ → ℝ := fun x ↦ Real.exp (-w * x) * v x
  have h1w : 0 < 1 + w := by positivity
  have hα₁ : 1 < α := by dsimp only [α]; linarith [div_pos hw h1w]
  have hα₂ : α < 2 := by
    dsimp only [α]
    have hlt : w / (1 + w) < 1 := (div_lt_one h1w).mpr (by linarith)
    linarith
  have h2α : 2 - α = 1 / (1 + w) := by dsimp only [α]; field_simp [h1w.ne']; ring
  have hlam : (α - 1) / (2 - α) = w := by rw [h2α]; dsimp only [α]; field_simp [h1w.ne']; ring
  have hu_cd : ContDiff ℝ 2 u :=
    (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul hv_cd
  have hdu : ∀ x : ℝ, deriv u x = Real.exp (-w * x) * (deriv v x - w * v x) := fun x ↦ by
    have hd1 : HasDerivAt (fun s ↦ Real.exp (-w * s)) (-w * Real.exp (-w * x)) x :=
      ((hasDerivAt_id x).const_mul (-w)).exp.congr_deriv (by dsimp; ring)
    have hd2 : HasDerivAt v (deriv v x) x :=
      (hv_cd.differentiable two_ne_zero x).hasDerivAt
    exact ((hd1.mul hd2).congr_deriv (by ring)).deriv
  have hdu0 : deriv u 0 = deriv v 0 := by rw [hdu 0, hv0]; simp
  have hint_deriv : ∫ τ in (0 : ℝ)..t, deriv v τ = v t := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      hv_cd.continuous.continuousOn
      (fun τ _ ↦ (hv_cd.differentiable two_ne_zero τ).hasDerivAt)
      ((hv_cd.continuous_deriv one_le_two).intervalIntegrable 0 t)
    rwa [hv0, sub_zero] at hftc
  have hint : ∫ τ in Ioo 0 t, Real.exp (-w * (t - τ)) * deriv u τ =
      Real.exp (-w * t) * (v t - w * ∫ τ in (0 : ℝ)..t, v τ) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le ht.le]
    have hcongr : ∫ τ in 0..t, Real.exp (-w * (t - τ)) * deriv u τ =
        Real.exp (-w * t) * ∫ τ in 0..t, (deriv v τ - w * v τ) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      rw [hdu τ, show Real.exp (-w * (t - τ)) * (Real.exp (-w * τ) * (deriv v τ - w * v τ)) =
          (Real.exp (-w * (t - τ)) * Real.exp (-w * τ)) * (deriv v τ - w * v τ) by ring,
        ← Real.exp_add, show -w * (t - τ) + -w * τ = -w * t by ring]
    have hdv_int : IntervalIntegrable (deriv v) volume 0 t :=
      (hv_cd.continuous_deriv one_le_two).intervalIntegrable 0 t
    have hv_int : IntervalIntegrable (fun τ ↦ w * v τ) volume 0 t :=
      (continuous_const.mul hv_cd.continuous).intervalIntegrable 0 t
    rw [hcongr, intervalIntegral.integral_sub hdv_int hv_int, hint_deriv,
      intervalIntegral.integral_const_mul]
  have hu_cd1 : ContDiff ℝ 1 (deriv u) := by
    rw [show (2 : ℕ∞ω) = 1 + 1 from rfl] at hu_cd
    exact (contDiff_succ_iff_deriv.mp hu_cd).2.2
  have hdf_cont : ContinuousOn (derivWithin u (Icc 0 (t + 1))) (Icc 0 (t + 1)) :=
    (hu_cd.contDiffOn.continuousOn_derivWithin (uniqueDiffOn_Icc (by linarith)) one_le_two)
  have hbridge := caputoFabrizioDerivExact_eq_caputoFabrizioC1DerivTwo (a := 0) (b := t + 1)
    hα₁ hα₂.le hdf_cont (hu_cd1.differentiable one_ne_zero).differentiableOn
    ((hu_cd.continuous_iteratedDeriv 2 le_rfl).intervalIntegrable 0 (t + 1)) ⟨ht, by linarith⟩
  have hdu_ici : derivWithin u (Ici 0) 0 = deriv u 0 :=
    (hu_cd.differentiable two_ne_zero 0).derivWithin (uniqueDiffWithinAt_Ici 0)
  rw [hbridge, caputoFabrizioC1DerivTwo_def, ite_eq_right hα₂.ne]
  simp_rw [smul_eq_mul]
  rw [show (α - 1) / (2 - α) = w from hlam, hdu t, hdu_ici, hdu0, hint, h2α, sub_zero]
  field_simp [h1w.ne']; ring

/-- **Exact Caputo–Fabrizio eigenfunction identity**: for $w > 0$ and
$\alpha = 1 + \frac{w}{1 + w} \in (1, 2)$, the smooth function
$u_w(x) = \mathrm{e}^{-w x} \sin(w x)$ satisfies
$({}^{CF}D_{0^+}^\alpha u_w)(t) = -2 w (1 + w) u_w(t)$ for all $t > 0$. -/
theorem caputoFabrizioDerivExact_eigenfunction {w : ℝ} (hw : 0 < w) {t : ℝ} (ht : 0 < t) :
    caputoFabrizioDerivExact (1 + w / (1 + w)) 0
        (fun x ↦ Real.exp (-w * x) * Real.sin (w * x)) t =
      -2 * w * (1 + w) * (Real.exp (-w * t) * Real.sin (w * t)) := by
  let v : ℝ → ℝ := fun x ↦ Real.sin (w * x)
  have hv_cd : ContDiff ℝ 2 v := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  have hdv : ∀ x : ℝ, deriv v x = w * Real.cos (w * x) := fun x ↦
    ((((hasDerivAt_id x).const_mul w).sin).congr_deriv (by dsimp; ring)).deriv
  have hint_sin : ∫ τ in (0 : ℝ)..t, v τ = (1 - Real.cos (w * t)) / w := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
      (continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).continuousOn
      (fun τ _ ↦ by
        have hc := (((hasDerivAt_id τ).const_mul w).cos).const_mul (-(1 / w))
        exact hc.congr_deriv (by dsimp [v]; field_simp [hw.ne']))
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 t)
    have hftc' : ∫ τ in (0 : ℝ)..t, v τ =
        (-(1 / w) * Real.cos (w * t)) - (-(1 / w) * Real.cos (w * 0)) := hftc
    rw [hftc', mul_zero, Real.cos_zero]; field_simp [hw.ne']; ring
  rw [caputoFabrizioDerivExact_exp_neg_mul hw hv_cd (by simp [v]) ht, hdv t, hdv 0, hint_sin]
  dsimp only [v]
  rw [mul_zero, Real.cos_zero, mul_one]
  field_simp [hw.ne']; ring

/-- **Causal-cutoff classical sanity check**: extending $\mathrm{e}^{-t} \sin t$ by $0$ outside
$[0, \pi]$ yields a valid `ODE.IsCaputoFabrizioDirichletSol` for $\alpha = 3/2$ and $q = 4$. -/
theorem isCaputoFabrizioDirichletSol_cutoff_eigenfunction :
    IsCaputoFabrizioDirichletSol (3 / 2) 0 Real.pi (fun _ ↦ 4)
      (fun t ↦ if t ∈ Icc (0 : ℝ) Real.pi then Real.exp (-t) * Real.sin t else 0) := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin t
  let uCut : ℝ → ℝ := fun t ↦ if t ∈ Icc (0 : ℝ) Real.pi then u t else 0
  have hu_cd : ContDiff ℝ 2 u := (Real.contDiff_exp.comp contDiff_neg).mul Real.contDiff_sin
  have hcongr : EqOn uCut u (Icc 0 Real.pi) := fun t ht ↦ by simp only [uCut, ht, ↓reduceIte]
  have heq : ∀ t ∈ Ioo (0 : ℝ) Real.pi,
      caputoFabrizioDerivExact (3 / 2) 0 u t + (4 : ℝ) * u t = 0 := fun t ht ↦ by
    have heig := caputoFabrizioDerivExact_eigenfunction (w := 1) zero_lt_one ht.1
    norm_num at heig
    dsimp only [u]; linarith [heig]
  have hsol_u : IsCaputoFabrizioDirichletSol (3 / 2) 0 Real.pi (fun _ ↦ 4) u :=
    IsCaputoFabrizioDirichletSol.of_contDiffOn Real.pi_pos hu_cd.contDiffOn
      (by simp [u]) (by simp [u]) heq
  refine isCaputoFabrizioDirichletSol_of_green_integral_of_contDiffOn (by norm_num) (by norm_num)
    Real.pi_pos continuousOn_const (hu_cd.contDiffOn.congr hcongr) fun t ht ↦ ?_
  change uCut t = ∫ s in (0 : ℝ)..Real.pi,
    caputoFabrizioDirichletGreenKernel (3 / 2) 0 Real.pi t s * (4 * uCut s)
  rw [hcongr ht, hsol_u.eq_green_integral (by norm_num) (by norm_num) Real.pi_pos continuousOn_const
    t ht, intervalIntegral.integral_of_le Real.pi_pos.le, intervalIntegral.integral_of_le
    Real.pi_pos.le, integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
    rw [hcongr (Ioo_subset_Icc_self hs)]

/-- **Causal-cutoff $C^1$ sanity check**: the zero-extended eigenfunction on $[0, \pi]$ also
satisfies `ODE.IsCaputoFabrizioC1DirichletSol`, confirming right-hand endpoint invariance. -/
theorem isCaputoFabrizioC1DirichletSol_cutoff_eigenfunction :
    IsCaputoFabrizioC1DirichletSol (3 / 2) 0 Real.pi (fun _ ↦ 4)
      (fun t ↦ if t ∈ Icc (0 : ℝ) Real.pi then Real.exp (-t) * Real.sin t else 0) := by
  let u : ℝ → ℝ := fun t ↦ Real.exp (-t) * Real.sin t
  let uCut : ℝ → ℝ := fun t ↦ if t ∈ Icc (0 : ℝ) Real.pi then u t else 0
  have hu_cd : ContDiff ℝ 2 u := (Real.contDiff_exp.comp contDiff_neg).mul Real.contDiff_sin
  have hcongr : EqOn uCut u (Icc 0 Real.pi) := fun t ht ↦ by simp only [uCut, ht, ↓reduceIte]
  have hsol_cut := isCaputoFabrizioDirichletSol_cutoff_eigenfunction
  refine (isCaputoFabrizioC1DirichletSol_iff_green_integral (by norm_num) (by norm_num) Real.pi_pos
    continuousOn_const).mpr ⟨(hu_cd.continuous.continuousOn).congr hcongr, fun t ht ↦ ?_⟩
  exact hsol_cut.eq_green_integral (by norm_num) (by norm_num) Real.pi_pos continuousOn_const t ht

/-- **Negative boundary-condition witness**: the constant function $1$ fails
`ODE.IsCaputoFabrizioDirichletSol` on $[0, 1]$. -/
theorem exists_not_isCaputoFabrizioDirichletSol :
    ∃ (α a b : ℝ) (q u : ℝ → ℝ), 1 < α ∧ α ≤ 2 ∧ a < b ∧ ¬IsCaputoFabrizioDirichletSol α a b q u :=
  ⟨3 / 2, 0, 1, fun _ ↦ 0, fun _ ↦ 1, by norm_num, by norm_num, zero_lt_one,
    fun h ↦ one_ne_zero h.2.2.2.2.1⟩

end EigenfunctionsAndSanity

end ODE
