module

public import PaperLib.NumericalAnalysis.TimeIntegration.GeneralLinear.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Local Defect Jets, Perturbation Calculus, and Discrete Gronwall Trajectory Bounds

Analytic jet-vanishing, parametric partial differentiation, step-size perturbation, boundary-layer
derivative estimation, and discrete Gronwall tube-stability foundations for $r$-stage general linear
time-integration methods on real normed and Banach spaces.

## Main declarations

- `NumericalAnalysis.contDiff_parametric_iteratedDeriv`: $C^K$ joint regularity of $m$-fold
  parametric partial $h$-derivatives of $C^{K+m}$ maps on $X \times \mathbb{R}$.
- `NumericalAnalysis.iteratedDeriv_defect_eq_zero_on_Icc`: vanishing of local defect $h$-jets up to
  order $p$ across the closed interval $[t_0, t_{\mathrm{final}}]$ from an interior $O(h^{p+1})$
  consistency bound.
- `NumericalAnalysis.iteratedDeriv_pow_smul_shift_sub_zero`: $h = 0$ jet formulas for shifted
  difference perturbations $h^m (g(t + h) - L(g(t)))$.
- `NumericalAnalysis.pow_smul_shift_sub_taylor_bound`: uniform $O(h^{m+d+1})$ Taylor expansion of
  $h^m (g(t + h) - L(g(t)))$ requiring only $C^{d+1}$ smoothness of $g$.
- `NumericalAnalysis.iteratedDeriv_smul_increment_perturbation_zero`: $h = 0$ jet formulas for
  nonlinear increment perturbations $-h (\Phi(t, Y(h) + h^m w, h) - \Phi(t, Y(h), h))$.
- `NumericalAnalysis.boundary_layer_jet_deriv_bound`: polynomial-exponential derivative bound
  $C_\beta (n + 1)^m r_0^n$ for scaled initial-layer stage perturbations along $t_0 + n u$.
- `NumericalAnalysis.discrete_gronwall_tube_trajectory_bound`: inductive tube containment and
  discrete Gronwall $O(h^M)$ trajectory bound under uniform and geometric step defects.
- `NumericalAnalysis.forwardEulerLinearGLM_localDefect_jets_zero`,
  `NumericalAnalysis.forwardEulerLinearGLM_gronwall_global_error_bound`: concrete forward Euler
  instantiations on the scalar exponential test problem.

## References

* Imre Fekete, Lajos Lóczi, *Linear multistep methods with repeated global Richardson
  extrapolation*, arXiv:2307.01345 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

universe u

namespace NumericalAnalysis

open scoped Topology

/-! ### Parametric partial `h`-derivative regularity -/

/-- Joint $C^K$ regularity of $m$-fold partial derivatives along the scalar variable: if
$H : X \times \mathbb{R} \to F$ is of class $C^{K+m}$ on a product of real normed spaces, then
$(x, t) \mapsto \partial_s^m H(x, s)|_{s=t}$ is of class $C^K$ on $X \times \mathbb{R}$. -/
theorem contDiff_parametric_iteratedDeriv
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {K m : ℕ} {H : X × ℝ → F} (hH : ContDiff ℝ (K + m : ℕ) H) :
    ContDiff ℝ (K : ℕ) (fun p : X × ℝ ↦ iteratedDeriv m (fun s ↦ H (p.1, s)) p.2) := by
  induction m generalizing K H with
  | zero => simpa using hH
  | succ n ih =>
    let H' : X × ℝ → F := fun p ↦ fderiv ℝ H p ((0 : X), (1 : ℝ))
    have hH_succ : ContDiff ℝ ((K + n : ℕ) + 1 : ℕ) H := by convert hH using 2
    have hH'_cd : ContDiff ℝ (K + n : ℕ) H' :=
      (hH_succ.fderiv_right (m := (K + n : ℕ)) (by exact_mod_cast le_rfl)).clm_apply contDiff_const
    have hderiv_eq : ∀ x : X, deriv (fun s ↦ H (x, s)) = fun s ↦ H' (x, s) := fun x ↦ by
      ext s
      have hdiff : DifferentiableAt ℝ H (x, s) :=
        (hH_succ.differentiable (by simp)).differentiableAt
      have hemb : HasFDerivAt (fun u : ℝ ↦ (x, u))
          ((0 : ℝ →L[ℝ] X).prod (ContinuousLinearMap.id ℝ ℝ)) s :=
        (hasFDerivAt_const x s).prodMk (hasFDerivAt_id s)
      exact (hdiff.hasFDerivAt.comp s hemb).hasDerivAt.deriv
    have hfun : (fun p : X × ℝ ↦ iteratedDeriv (n + 1) (fun s ↦ H (p.1, s)) p.2) =
        fun p : X × ℝ ↦ iteratedDeriv n (fun s ↦ H' (p.1, s)) p.2 := by
      ext p
      rw [iteratedDeriv_succ', hderiv_eq]
    rw [hfun]
    exact ih hH'_cd

/-! ### Vanishing of local defect `h`-jets on closed time intervals -/

private lemma taylor_integral_zero_base {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (g : ℝ → F) (n : ℕ) (h : ℝ) (hg : ContDiff ℝ (n + 1 : ℕ) g) :
    g h =
      ∑ q ∈ Finset.range (n + 1),
        ((h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) +
      ∫ s in (0 : ℝ)..h, ((h - s) ^ n / (n.factorial : ℝ)) • iteratedDeriv (n + 1) g s := by
  rcases eq_or_ne (0 : ℝ) h with rfl | hh
  · simp [Finset.sum_range_succ']
  have hu : UniqueDiffOn ℝ (Set.uIcc 0 h) := uniqueDiffOn_uIcc hh
  have hrem := taylor_integral_remainder (x₀ := (0 : ℝ)) (x := h) (n := n) hg.contDiffOn
  have hpoly : taylorWithinEval g n (Set.uIcc 0 h) 0 h =
      ∑ q ∈ Finset.range (n + 1), ((h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) := by
    rw [taylor_within_apply]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    have hq_le : (q : WithTop ℕ∞) ≤ (n + 1 : ℕ) := by
      exact_mod_cast (Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)).trans (Nat.le_succ n)
    rw [sub_zero, iteratedDerivWithin_eq_iteratedDeriv hu (hg.contDiffAt.of_le hq_le)
      Set.left_mem_uIcc, div_eq_inv_mul]
  rw [hpoly, intervalIntegral.integral_congr fun s hs ↦ by
    rw [iteratedDerivWithin_eq_iteratedDeriv hu hg.contDiffAt hs]] at hrem
  exact eq_add_of_sub_eq' hrem

private lemma norm_taylor_rem_zero_le {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (φ : ℝ → F) (n : ℕ) (h B : ℝ) (hh : 0 ≤ h)
    (hφ : ∀ s ∈ Set.Icc (0 : ℝ) h, ‖φ s‖ ≤ B) :
    ‖∫ s in (0 : ℝ)..h, ((h - s) ^ n / (n.factorial : ℝ)) • φ s‖ ≤
      B * h ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hint : IntervalIntegrable (fun s ↦ ((h - s) ^ n / (n.factorial : ℝ)) * B)
      MeasureTheory.volume 0 h := Continuous.intervalIntegrable (by fun_prop) 0 h
  have hdom : ∀ s ∈ Set.Ioc (0 : ℝ) h,
      ‖((h - s) ^ n / (n.factorial : ℝ)) • φ s‖ ≤
        ((h - s) ^ n / (n.factorial : ℝ)) * B := fun s hs ↦ by
    have hs0 : 0 ≤ h - s := sub_nonneg.mpr hs.2
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (hφ s (Set.Ioc_subset_Icc_self hs)) (by positivity)
  have h1 := intervalIntegral.norm_integral_le_of_norm_le hh
    (Filter.Eventually.of_forall hdom) hint
  have hint_pow : ∫ s in (0 : ℝ)..h, (h - s) ^ n / (n.factorial : ℝ) =
      h ^ (n + 1) / ((n + 1).factorial : ℝ) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_comp_sub_left (fun u ↦ u ^ n) h,
      sub_self, sub_zero, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero, div_div,
      Nat.factorial_succ, Nat.cast_mul]
    push_cast
    ring
  rw [intervalIntegral.integral_mul_const, hint_pow] at h1
  exact h1.trans_eq (by ring)

private lemma eq_zero_of_le_mul_Ioc {A M h₁ : ℝ} (hA : 0 ≤ A) (hh₁ : 0 < h₁)
    (hle : ∀ h ∈ Set.Ioc (0 : ℝ) h₁, A ≤ M * h) : A = 0 := by
  by_contra hne
  have hpos : 0 < A := lt_of_le_of_ne hA (Ne.symm hne)
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  let h : ℝ := min h₁ (A / (2 * M'))
  have hh_pos : 0 < h := lt_min hh₁ (div_pos hpos (by positivity))
  have h1 : A ≤ M * h := hle h ⟨hh_pos, min_le_left _ _⟩
  have h2 : M * h ≤ M' * h := mul_le_mul_of_nonneg_right (le_max_left M 1) hh_pos.le
  have h3 : M' * h ≤ M' * (A / (2 * M')) := mul_le_mul_of_nonneg_left (min_le_right _ _) hM'_pos.le
  have h4 : M' * (A / (2 * M')) = A / 2 := by field_simp [hM'_pos.ne']
  linarith

private lemma iteratedDeriv_eq_zero_of_norm_le_pow_on_Ioc
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {M : ℕ} {g : ℝ → F} {h₁ C : ℝ} (hh₁ : 0 < h₁)
    (hg : ContDiff ℝ (M : ℕ) g)
    (hbound : ∀ h ∈ Set.Ioc (0 : ℝ) h₁, ‖g h‖ ≤ C * h ^ M) :
    ∀ q < M, iteratedDeriv q g 0 = 0 := by
  have hg_cd := contDiff_nat_iff_iteratedDeriv.mp hg
  intro q
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    intro hqM
    have hq_cd : ContDiff ℝ (q + 1 : ℕ) g := hg.of_le (by exact_mod_cast Nat.succ_le_of_lt hqM)
    obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Set.Icc (0 : ℝ) h₁) (hg_cd.1 (q + 1) (by omega)).continuousOn
    let Bq : ℝ := max B0 0
    have hBq0 : 0 ≤ Bq := le_max_right B0 0
    have hBq : ∀ s ∈ Set.Icc (0 : ℝ) h₁, ‖iteratedDeriv (q + 1) g s‖ ≤ Bq :=
      fun s hs ↦ (hB0 s hs).trans (le_max_left B0 0)
    let C' : ℝ := max C 0
    have hC'0 : 0 ≤ C' := le_max_right C 0
    let K_bd : ℝ := C' * h₁ ^ (M - (q + 1)) + Bq / ((q + 1).factorial : ℝ)
    have hnorm_zero : ‖iteratedDeriv q g 0‖ / (q.factorial : ℝ) = 0 := by
      refine eq_zero_of_le_mul_Ioc (M := K_bd) (by positivity) hh₁ fun h hh ↦ ?_
      have htaylor := taylor_integral_zero_base g q h hq_cd
      rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj ↦ by
        rw [ih j (Finset.mem_range.mp hj) ((Finset.mem_range.mp hj).trans hqM), smul_zero],
        zero_add] at htaylor
      have hterm_eq : ((h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0) =
          g h - ∫ s in (0 : ℝ)..h, ((h - s) ^ q / (q.factorial : ℝ)) • iteratedDeriv (q + 1) g s :=
        eq_sub_of_add_eq htaylor.symm
      have hrem_le := norm_taylor_rem_zero_le (iteratedDeriv (q + 1) g) q h Bq hh.1.le
        fun s hs ↦ hBq s ⟨hs.1, hs.2.trans hh.2⟩
      have hg_le : ‖g h‖ ≤ C' * h ^ M :=
        (hbound h hh).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh.1.le M))
      have hp_split : h ^ M ≤ h₁ ^ (M - (q + 1)) * h ^ (q + 1) := by
        have hp_eq : M = (M - (q + 1)) + (q + 1) := by omega
        conv_lhs => rw [hp_eq, pow_add]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ hh.1.le hh.2 (M - (q + 1))) (pow_nonneg hh.1.le _)
      have hcomb : (h ^ q) * (‖iteratedDeriv q g 0‖ / (q.factorial : ℝ)) ≤
          (h ^ q) * (K_bd * h) := by
        calc
          (h ^ q) * (‖iteratedDeriv q g 0‖ / (q.factorial : ℝ))
              = ‖(h ^ q / (q.factorial : ℝ)) • iteratedDeriv q g 0‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
                (div_nonneg (pow_nonneg hh.1.le q) (Nat.cast_nonneg _))]
              ring
          _ ≤ ‖g h‖ + ‖∫ s in (0 : ℝ)..h,
                ((h - s) ^ q / (q.factorial : ℝ)) • iteratedDeriv (q + 1) g s‖ := by
              rw [hterm_eq]
              exact norm_sub_le _ _
          _ ≤ C' * (h₁ ^ (M - (q + 1)) * h ^ (q + 1)) +
                Bq * h ^ (q + 1) / ((q + 1).factorial : ℝ) :=
              add_le_add (hg_le.trans (mul_le_mul_of_nonneg_left hp_split hC'0)) hrem_le
          _ = (h ^ q) * (K_bd * h) := by
              dsimp [K_bd]
              rw [pow_succ h q]
              ring
      exact le_of_mul_le_mul_left hcomb (pow_pos hh.1 q)
    have hfac_ne : (q.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero q)
    exact norm_eq_zero.mp ((div_eq_zero_iff.mp hnorm_zero).resolve_right hfac_ne)

/-- Vanishing of local defect $h$-jets across $[t_0, t_{\mathrm{final}}]$: if
$(t, h) \mapsto D(t, h)$ is $C^{p+1}$ on $\mathbb{R}^2$ and satisfies $\|D(t, h)\| \le
C_{\mathrm{loc}} h^{p+1}$ whenever $t \in [t_0, t_{\mathrm{final}}]$, $h \in (0, h_0]$, and
$t + r h \le t_{\mathrm{final}}$ ($r \ge 1$, $t_0 < t_{\mathrm{final}}$, $h_0 > 0$), then
$\partial_h^j D(t, 0) = 0$ for every $t \in [t_0, t_{\mathrm{final}}]$ and $0 \le j \le p$. -/
theorem iteratedDeriv_defect_eq_zero_on_Icc
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {r p : ℕ} {t₀ tFinal h₀ C_loc : ℝ}
    (hr : 1 ≤ r) (ht : t₀ < tFinal) (hh₀ : 0 < h₀)
    {D : ℝ → ℝ → F}
    (hD : ContDiff ℝ (p + 1 : ℕ) (Function.uncurry D))
    (hloc : ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
      t + (r : ℝ) * h ≤ tFinal → ‖D t h‖ ≤ C_loc * h ^ (p + 1)) :
    ∀ t ∈ Set.Icc t₀ tFinal, ∀ j ≤ p, iteratedDeriv j (D t) 0 = 0 := by
  intro t ht_mem j hj
  let φ : ℝ → F := fun s ↦ iteratedDeriv j (D s) 0
  have hD_sub : ContDiff ℝ ((p + 1 - j) + j : ℕ) (Function.uncurry D) := by
    convert hD using 2
    omega
  have hφ_cont : Continuous φ :=
    (contDiff_parametric_iteratedDeriv hD_sub).continuous.comp
      (continuous_id.prodMk continuous_const)
  have h_eqOn_Ico : Set.EqOn φ 0 (Set.Ico t₀ tFinal) := fun s hs ↦ by
    have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
    let h₁ : ℝ := min h₀ ((tFinal - s) / (r : ℝ))
    have hh₁_pos : 0 < h₁ := lt_min hh₀ (div_pos (sub_pos.mpr hs.2) hr_pos)
    have hDs_cd : ContDiff ℝ (p + 1 : ℕ) (D s) := hD.comp (contDiff_const.prodMk contDiff_id)
    refine iteratedDeriv_eq_zero_of_norm_le_pow_on_Ioc hh₁_pos hDs_cd
      (fun h hh ↦ hloc s ⟨hs.1, hs.2.le⟩ h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩ ?_) j
      (Nat.lt_succ_of_le hj)
    have hrh : (r : ℝ) * h ≤ tFinal - s := by
      calc
        (r : ℝ) * h ≤ (r : ℝ) * ((tFinal - s) / (r : ℝ)) :=
            mul_le_mul_of_nonneg_left (hh.2.trans (min_le_right _ _)) hr_pos.le
        _ = tFinal - s := mul_div_cancel₀ _ hr_pos.ne'
    linarith
  have h_eqOn_cl : Set.EqOn φ 0 (closure (Set.Ico t₀ tFinal)) :=
    h_eqOn_Ico.closure hφ_cont continuous_const
  rw [closure_Ico ht.ne] at h_eqOn_cl
  exact h_eqOn_cl ht_mem

/-! ### One-variable `h`-jet perturbation formulas and Taylor shift bounds -/

private lemma hasDerivAt_fn_sum {ι : Type*} {F : Type u}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (S : Finset ι)
    {A : ι → ℝ → F} {A' : ι → F} {x : ℝ}
    (h : ∀ i ∈ S, HasDerivAt (A i) (A' i) x) :
    HasDerivAt (fun t ↦ ∑ i ∈ S, A i t) (∑ i ∈ S, A' i) x := by
  classical
  induction S using Finset.induction with
  | empty => simpa using hasDerivAt_const x (0 : F)
  | insert a S ha ih =>
    simp_rw [Finset.sum_insert ha]
    have h1 := h a (Finset.mem_insert_self a S)
    have h2 := ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)
    exact (h1.add h2).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

private lemma hasDerivAt_pow_smul_zero_of_continuousAt
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {r : ℕ} (hr : 1 ≤ r) {φ : ℝ → F} (hφ : ContinuousAt φ 0) :
    HasDerivAt (fun h : ℝ ↦ (h ^ r) • φ h) (if r = 1 then φ 0 else 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_pow (by omega : r ≠ 0), zero_smul, sub_zero, zero_add]
  rcases eq_or_lt_of_le hr with rfl | hr2
  · simp only [↓reduceIte, pow_one]
    have hcongr : (fun t : ℝ ↦ t⁻¹ • (t • φ t)) =ᶠ[𝓝[≠] (0 : ℝ)] φ := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      rw [smul_smul, inv_mul_cancel₀ ht, one_smul]
    exact (hφ.mono_left nhdsWithin_le_nhds).congr' hcongr.symm
  · have hr_ne : r ≠ 1 := by omega
    simp only [hr_ne, ↓reduceIte]
    have hcongr : (fun t : ℝ ↦ t⁻¹ • ((t ^ r) • φ t)) =ᶠ[𝓝[≠] (0 : ℝ)]
        fun t : ℝ ↦ (t ^ (r - 1)) • φ t := by
      filter_upwards [self_mem_nhdsWithin] with t ht
      have hr_eq : r = 1 + (r - 1) := by omega
      conv_lhs => rw [hr_eq, pow_add, pow_one, smul_smul, ← mul_assoc, inv_mul_cancel₀ ht, one_mul]
    have hpow_cont : ContinuousAt (fun t : ℝ ↦ t ^ (r - 1)) 0 :=
      (continuous_pow (r - 1)).continuousAt
    have hlim : Filter.Tendsto (fun t : ℝ ↦ (t ^ (r - 1)) • φ t) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa [zero_pow (by omega : r - 1 ≠ 0)] using hpow_cont.tendsto.smul hφ.tendsto
    exact (hlim.mono_left nhdsWithin_le_nhds).congr' hcongr.symm

private lemma iteratedDeriv_pow_smul_eq_sum
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (r k : ℕ) {ψ : ℝ → F} (hψ : ContDiff ℝ (k : ℕ) ψ) (h : ℝ) :
    iteratedDeriv k (fun u : ℝ ↦ (u ^ r) • ψ u) h =
      ∑ i ∈ Finset.range (k + 1),
        k.choose i • ((r.descFactorial i : ℝ) * h ^ (r - i)) • iteratedDeriv (k - i) ψ h := by
  have hpow_at : ContDiffAt ℝ (k : ℕ) (fun u : ℝ ↦ u ^ r) h := (contDiff_id.pow r).contDiffAt
  have hsmul := iteratedDerivWithin_smul (Set.mem_univ h) uniqueDiffOn_univ
    (contDiffWithinAt_univ.mpr hpow_at) (contDiffWithinAt_univ.mpr hψ.contDiffAt)
  simp only [iteratedDerivWithin_univ] at hsmul
  change iteratedDeriv k ((fun u : ℝ ↦ u ^ r) • ψ) h = _
  rw [hsmul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow_i := iteratedDerivWithin_pow (Set.mem_univ h) uniqueDiffOn_univ r i
  simp only [iteratedDerivWithin_univ] at hpow_i
  rw [hpow_i]

private lemma iteratedDeriv_pow_succ_smul_zero
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {n : ℕ} {ψ : ℝ → F} (hψ : ContDiff ℝ (n : ℕ) ψ) :
    (∀ j ≤ n, iteratedDeriv j (fun h : ℝ ↦ (h ^ (n + 1)) • ψ h) 0 = 0) ∧
      iteratedDeriv (n + 1) (fun h : ℝ ↦ (h ^ (n + 1)) • ψ h) 0 =
        (((n + 1).factorial : ℝ)) • ψ 0 := by
  have hψ_cd := contDiff_nat_iff_iteratedDeriv.mp hψ
  refine ⟨fun j hj ↦ ?_, ?_⟩
  · rw [iteratedDeriv_pow_smul_eq_sum (n + 1) j (hψ.of_le (by exact_mod_cast hj)) 0]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [zero_pow (by omega : n + 1 - i ≠ 0), mul_zero, zero_smul, smul_zero]
  · let g_sum : ℝ → F := fun h ↦ ∑ i ∈ Finset.range (n + 1),
      n.choose i • (((n + 1).descFactorial i : ℝ) * h ^ (n + 1 - i)) • iteratedDeriv (n - i) ψ h
    have hfun_eq : iteratedDeriv n (fun h : ℝ ↦ (h ^ (n + 1)) • ψ h) = g_sum :=
      funext (iteratedDeriv_pow_smul_eq_sum (n + 1) n hψ)
    have hderiv_sum : HasDerivAt g_sum
        (∑ i ∈ Finset.range (n + 1),
          n.choose i • (((n + 1).descFactorial i : ℝ)) •
            (if n + 1 - i = 1 then iteratedDeriv (n - i) ψ 0 else 0)) 0 := by
      refine hasDerivAt_fn_sum (Finset.range (n + 1)) fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hcont_i : ContinuousAt (iteratedDeriv (n - i) ψ) 0 :=
        (hψ_cd.1 (n - i) (by omega)).continuousAt
      have hd_i := hasDerivAt_pow_smul_zero_of_continuousAt (r := n + 1 - i) (by omega) hcont_i
      have hd_const := (hd_i.const_smul (((n + 1).descFactorial i : ℝ))).const_smul (n.choose i)
      exact hd_const.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun h ↦ by simp only [Pi.smul_apply, mul_smul])
    rw [iteratedDeriv_succ, hfun_eq, hderiv_sum.deriv, Finset.sum_range_succ,
      Finset.sum_eq_zero fun i hi ↦ by
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hne : n + 1 - i ≠ 1 := by omega
        simp [hne],
      zero_add]
    have hsub : n + 1 - n = 1 := by omega
    have hdesc : (n + 1).descFactorial n = (n + 1).factorial := by
      have h1 := Nat.descFactorial_self (n + 1)
      have h2 := Nat.descFactorial_succ (n + 1) n
      simp only [Nat.add_sub_cancel_left, one_mul] at h2
      omega
    simp [hsub, hdesc]

/-- $h = 0$ jet evaluation for $h^m (g(t + h) - L_{\mathrm{op}}(g(t)))$ under $m \le K$ and
$g \in C^K(\mathbb{R}, F)$ on a real normed space $F$: all jets of order $< m$ vanish, the
normalized $m$-th jet equals $g(t) - L_{\mathrm{op}}(g(t))$, and when $1 \le K$ and
$L_{\mathrm{op}}(g(t)) = g(t)$ the normalized $(m + 1)$-st jet equals $g'(t)$. -/
theorem iteratedDeriv_pow_smul_shift_sub_zero
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m K : ℕ} (hmK : m ≤ K) {g : ℝ → F} (hg : ContDiff ℝ (K : ℕ) g)
    (L_op : F →L[ℝ] F) (t : ℝ) :
    (∀ j < m, iteratedDeriv j (fun h : ℝ ↦ (h ^ m) • (g (t + h) - L_op (g t))) 0 = 0) ∧
    (((m.factorial : ℝ))⁻¹ •
      iteratedDeriv m (fun h : ℝ ↦ (h ^ m) • (g (t + h) - L_op (g t))) 0 =
        g t - L_op (g t)) ∧
    (1 ≤ K → L_op (g t) = g t →
      (((m + 1).factorial : ℝ))⁻¹ •
        iteratedDeriv (m + 1) (fun h : ℝ ↦ (h ^ m) • (g (t + h) - L_op (g t))) 0 =
          deriv g t) := by
  let ψ : ℝ → F := fun h ↦ g (t + h) - L_op (g t)
  have hψ_K : ContDiff ℝ (K : ℕ) ψ :=
    (hg.comp (contDiff_const.add contDiff_id)).sub contDiff_const
  have hderiv_ψ_of : 1 ≤ K → L_op (g t) = g t → HasDerivAt ψ (deriv g t) 0 := fun hK hL ↦ by
    dsimp [ψ]
    rw [hL]
    have hdiff : DifferentiableAt ℝ g (t + 0) := by
      simpa using ((hg.of_le (by exact_mod_cast hK : (1 : WithTop ℕ∞) ≤ (K : ℕ))).differentiable
        (by simp)).differentiableAt
    have h1 : HasDerivAt (fun h : ℝ ↦ t + h) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_add t
    have h2 : HasDerivAt (fun h : ℝ ↦ g (t + h)) (deriv g t) 0 := by
      simpa [Function.comp_def] using hdiff.hasDerivAt.scomp (0 : ℝ) h1
    exact h2.sub_const (g t)
  rcases m with _ | n
  · refine ⟨fun j hj ↦ (Nat.not_lt_zero j hj).elim, by simp, fun hK hL ↦ ?_⟩
    simp only [pow_zero, one_smul, zero_add, Nat.factorial_one, Nat.cast_one, inv_one,
      iteratedDeriv_one]
    exact (hderiv_ψ_of hK hL).deriv
  · have hψ_n : ContDiff ℝ (n : ℕ) ψ := hψ_K.of_le (by exact_mod_cast (Nat.le_of_succ_le hmK))
    obtain ⟨hzero, hlead⟩ := iteratedDeriv_pow_succ_smul_zero hψ_n
    refine ⟨fun j hj ↦ hzero j (Nat.lt_succ_iff.mp hj), ?_, fun hK hL ↦ ?_⟩
    · rw [hlead, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        one_smul]
      simp [ψ]
    · have hψ_m : ContDiff ℝ (n + 1 : ℕ) ψ := hψ_K.of_le (by exact_mod_cast hmK)
      have hψ_cd := contDiff_nat_iff_iteratedDeriv.mp hψ_m
      let m' : ℕ := n + 1
      let g_sum : ℝ → F := fun h ↦ ∑ i ∈ Finset.range (m' + 1),
        m'.choose i • ((m'.descFactorial i : ℝ) * h ^ (m' - i)) • iteratedDeriv (m' - i) ψ h
      have hfun_eq : iteratedDeriv m' (fun h : ℝ ↦ (h ^ m') • ψ h) = g_sum :=
        funext (iteratedDeriv_pow_smul_eq_sum m' m' hψ_m)
      have hderiv_ψ0 := hderiv_ψ_of hK hL
      have hderiv_ψ_val : iteratedDeriv 1 ψ 0 = deriv g t := by
        rw [iteratedDeriv_one]
        exact hderiv_ψ0.deriv
      have hsplit_sum : g_sum = fun h ↦
          (∑ i ∈ Finset.range n,
            m'.choose i • ((m'.descFactorial i : ℝ) * h ^ (m' - i)) •
              iteratedDeriv (m' - i) ψ h) +
          m'.choose n • ((m'.descFactorial n : ℝ) * h ^ 1) • iteratedDeriv 1 ψ h +
          ((m'.factorial : ℝ)) • ψ h := by
        ext h
        dsimp [g_sum]
        have hm'_eq : m' + 1 = n + 1 + 1 := rfl
        rw [hm'_eq, Finset.sum_range_succ, Finset.sum_range_succ]
        have htop : m'.choose (n + 1) • ((m'.descFactorial (n + 1) : ℝ) * h ^ (m' - (n + 1))) •
            iteratedDeriv (m' - (n + 1)) ψ h = ((m'.factorial : ℝ)) • ψ h := by
          change m'.choose m' • ((m'.descFactorial m' : ℝ) * h ^ (m' - m')) •
            iteratedDeriv (m' - m') ψ h = ((m'.factorial : ℝ)) • ψ h
          rw [Nat.choose_self, one_smul, Nat.descFactorial_self, Nat.sub_self, pow_zero, mul_one,
            iteratedDeriv_zero]
        have hmid : m' - n = 1 := by omega
        rw [htop, hmid]
      have hd_part1 : HasDerivAt (fun h ↦ ∑ i ∈ Finset.range n,
            m'.choose i • ((m'.descFactorial i : ℝ) * h ^ (m' - i)) •
              iteratedDeriv (m' - i) ψ h) 0 0 := by
        have hsum0 : (∑ _i ∈ Finset.range n, (0 : F)) = 0 := Finset.sum_const_zero
        rw [← hsum0]
        refine hasDerivAt_fn_sum (Finset.range n) fun i hi ↦ ?_
        have hi_lt : i < n := Finset.mem_range.mp hi
        have hcont_i : ContinuousAt (iteratedDeriv (m' - i) ψ) 0 :=
          (hψ_cd.1 (m' - i) (by omega)).continuousAt
        have hd_i := hasDerivAt_pow_smul_zero_of_continuousAt
          (r := m' - i) (by omega) hcont_i
        have hne : m' - i ≠ 1 := by omega
        simp only [hne, ↓reduceIte] at hd_i
        have hd_c := (hd_i.const_smul ((m'.descFactorial i : ℝ))).const_smul (m'.choose i)
        simp only [smul_zero] at hd_c
        exact hd_c.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun h ↦ by simp only [Pi.smul_apply, mul_smul])
      have hd_part2 : HasDerivAt
          (fun h ↦ m'.choose n • ((m'.descFactorial n : ℝ) * h ^ 1) • iteratedDeriv 1 ψ h)
          (m'.choose n • ((m'.descFactorial n : ℝ)) • deriv g t) 0 := by
        have hcont_1 : ContinuousAt (iteratedDeriv 1 ψ) 0 :=
          (hψ_cd.1 1 (Nat.succ_pos n)).continuousAt
        have hd_1 := hasDerivAt_pow_smul_zero_of_continuousAt (r := 1) le_rfl hcont_1
        simp only [↓reduceIte, hderiv_ψ_val] at hd_1
        have hd_c := (hd_1.const_smul ((m'.descFactorial n : ℝ))).const_smul (m'.choose n)
        exact hd_c.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun h ↦ by simp only [Pi.smul_apply, mul_smul])
      have hd_tot : HasDerivAt g_sum
          (0 + m'.choose n • ((m'.descFactorial n : ℝ)) • deriv g t +
            ((m'.factorial : ℝ)) • deriv g t) 0 := by
        rw [hsplit_sum]
        exact (hd_part1.add hd_part2).add (hderiv_ψ0.const_smul ((m'.factorial : ℝ)))
      change (((m' + 1).factorial : ℝ))⁻¹ • iteratedDeriv (m' + 1) (fun h ↦ (h ^ m') • ψ h) 0 =
        deriv g t
      rw [iteratedDeriv_succ, hfun_eq, hd_tot.deriv, zero_add]
      have hdesc : m'.descFactorial n = m'.factorial := by
        dsimp [m']
        have h1 := Nat.descFactorial_self (n + 1)
        have h2 := Nat.descFactorial_succ (n + 1) n
        simp only [Nat.add_sub_cancel_left, one_mul] at h2
        omega
      have hchoose : m'.choose n = n + 1 := Nat.choose_succ_self_right n
      rw [hdesc, hchoose]
      have hcoeff :
          ((n + 1) • (((m'.factorial : ℝ)) • deriv g t) + ((m'.factorial : ℝ)) • deriv g t) =
            (((m' + 1).factorial : ℝ)) • deriv g t := by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, ← add_smul, Nat.factorial_succ m']
        congr 1
        dsimp [m']
        push_cast
        ring
      rw [hcoeff, smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m' + 1))), one_smul]

/-- Uniform Taylor expansion bound for $h^m (g(t + h) - L_{\mathrm{op}}(g(t)))$ requiring only
$C^{d+1}$ regularity of $g$ (for arbitrary shift exponent $m \in \mathbb{N}$): on
$[t_0, t_{\mathrm{final}}] \times (0, h_0]$, subtracting $(h^m) (g(t) - L_{\mathrm{op}}(g(t))) +
\sum_{s=1}^d \frac{h^{m+s}}{s!} g^{(s)}(t)$ leaves an $O(h^{m+d+1})$ remainder. -/
theorem pow_smul_shift_sub_taylor_bound
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (m d : ℕ) {g : ℝ → F} (hg : ContDiff ℝ (d + 1 : ℕ) g)
    (L_op : F →L[ℝ] F) {t₀ tFinal h₀ : ℝ} (hh₀ : 0 < h₀) :
    ∃ C_rem ≥ (0 : ℝ),
      ∀ t ∈ Set.Icc t₀ tFinal, ∀ h ∈ Set.Ioc (0 : ℝ) h₀,
        ‖(h ^ m) • (g (t + h) - L_op (g t)) -
          ((h ^ m) • (g t - L_op (g t)) +
            ∑ s ∈ Finset.Icc 1 d,
              ((h ^ (m + s)) / (s.factorial : ℝ)) • iteratedDeriv s g t)‖ ≤
          C_rem * h ^ (m + d + 1) := by
  let _ := hh₀
  have hg_cd := contDiff_nat_iff_iteratedDeriv.mp hg
  obtain ⟨B0, hB0⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc t₀ (tFinal + h₀)) (hg_cd.1 (d + 1) le_rfl).continuousOn
  let B : ℝ := max B0 0
  have hB_nonneg : 0 ≤ B := le_max_right B0 0
  have hB_le : ∀ u ∈ Set.Icc t₀ (tFinal + h₀), ‖iteratedDeriv (d + 1) g u‖ ≤ B :=
    fun u hu ↦ (hB0 u hu).trans (le_max_left B0 0)
  let C_rem : ℝ := B / ((d + 1).factorial : ℝ)
  refine ⟨C_rem, by positivity, fun t ht h hh ↦ ?_⟩
  let gt : ℝ → F := fun u ↦ g (t + u)
  have hgt_cd : ContDiff ℝ (d + 1 : ℕ) gt := hg.comp (contDiff_const.add contDiff_id)
  have hgt_iter : ∀ k : ℕ, ∀ u : ℝ, iteratedDeriv k gt u = iteratedDeriv k g (t + u) := fun k u ↦ by
    have hshift := congr_fun (iteratedDerivWithin_comp_const_add (n := k) (f := g)
      (s := Set.univ) t) u
    simpa [gt, iteratedDerivWithin_univ] using hshift
  have htay := taylor_integral_zero_base gt d h hgt_cd
  have hrange_split :
      (∑ s ∈ Finset.range (d + 1), ((h ^ s / (s.factorial : ℝ)) • iteratedDeriv s gt 0)) =
        g t + ∑ s ∈ Finset.Icc 1 d, ((h ^ s / (s.factorial : ℝ)) • iteratedDeriv s g t) := by
    have hset : Finset.range (d + 1) = insert 0 (Finset.Icc 1 d) := by
      ext s
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert (by simp)]
    congr 1
    · simp [gt]
    · refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [hgt_iter, add_zero]
  change ‖(h ^ m) • (gt h - L_op (g t)) -
      ((h ^ m) • (g t - L_op (g t)) +
        ∑ s ∈ Finset.Icc 1 d, ((h ^ (m + s)) / (s.factorial : ℝ)) • iteratedDeriv s g t)‖ ≤
    C_rem * h ^ (m + d + 1)
  have hdiff_eq :
      (h ^ m) • (gt h - L_op (g t)) -
          ((h ^ m) • (g t - L_op (g t)) +
            ∑ s ∈ Finset.Icc 1 d, ((h ^ (m + s)) / (s.factorial : ℝ)) • iteratedDeriv s g t) =
        (h ^ m) • ∫ u in (0 : ℝ)..h,
          ((h - u) ^ d / (d.factorial : ℝ)) • iteratedDeriv (d + 1) g (t + u) := by
    rw [htay, hrange_split]
    have hsum_smul :
        (h ^ m) • (∑ s ∈ Finset.Icc 1 d, ((h ^ s / (s.factorial : ℝ)) • iteratedDeriv s g t)) =
          ∑ s ∈ Finset.Icc 1 d, ((h ^ (m + s)) / (s.factorial : ℝ)) • iteratedDeriv s g t := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [smul_smul, pow_add, mul_div_assoc]
    have hint_eq :
        (∫ u in (0 : ℝ)..h, ((h - u) ^ d / (d.factorial : ℝ)) • iteratedDeriv (d + 1) gt u) =
          ∫ u in (0 : ℝ)..h,
            ((h - u) ^ d / (d.factorial : ℝ)) • iteratedDeriv (d + 1) g (t + u) :=
      intervalIntegral.integral_congr fun u _ ↦ by rw [hgt_iter]
    rw [hint_eq, ← hsum_smul]
    simp only [smul_sub, smul_add]
    abel
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (pow_pos hh.1 m)]
  have hrem_le := norm_taylor_rem_zero_le (fun u ↦ iteratedDeriv (d + 1) g (t + u)) d h B hh.1.le
    fun u hu ↦ hB_le (t + u) ⟨by linarith [ht.1, hu.1], by linarith [ht.2, hu.2, hh.2]⟩
  calc
    h ^ m * ‖∫ u in (0 : ℝ)..h,
        ((h - u) ^ d / (d.factorial : ℝ)) • iteratedDeriv (d + 1) g (t + u)‖
        ≤ h ^ m * (B * h ^ (d + 1) / ((d + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_left hrem_le (pow_nonneg hh.1.le m)
    _ = C_rem * h ^ (m + d + 1) := by
        dsimp [C_rem]
        rw [Nat.add_assoc m d 1, pow_add h m (d + 1)]
        ring

private lemma hadamard_diff_clm_eq
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {G : F → F} (hG : ContDiff ℝ (1 : ℕ) G) (y v : F) :
    G (y + v) - G y = (∫ θ in (0 : ℝ)..1, fderiv ℝ G (y + θ • v)) v := by
  have hG_diff : Differentiable ℝ G := hG.differentiable (by simp)
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ G (y + s • v)) (fderiv ℝ G (y + θ • v) v) θ := fun θ _ ↦ by
    have hline : HasDerivAt (fun s : ℝ ↦ y + s • v) v θ := by
      simpa using ((hasDerivAt_id θ).smul_const v).const_add y
    exact (hG_diff (y + θ • v)).hasFDerivAt.comp_hasDerivAt θ hline
  have hcont_int : Continuous (fun θ : ℝ ↦ fderiv ℝ G (y + θ • v)) :=
    (hG.continuous_fderiv (by simp)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hint_clm : IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ G (y + θ • v))
      MeasureTheory.volume 0 1 := hcont_int.intervalIntegrable 0 1
  have hint_val : IntervalIntegrable (fun θ : ℝ ↦ fderiv ℝ G (y + θ • v) v)
      MeasureTheory.volume 0 1 := (hcont_int.clm_apply continuous_const).intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_val
  simp only [one_smul, zero_smul, add_zero] at hftc
  have happly : (ContinuousLinearMap.apply ℝ F v) (∫ θ in (0 : ℝ)..1, fderiv ℝ G (y + θ • v)) =
      ∫ θ in (0 : ℝ)..1, (ContinuousLinearMap.apply ℝ F v) (fderiv ℝ G (y + θ • v)) :=
    ((ContinuousLinearMap.apply ℝ F v).intervalIntegral_comp_comm hint_clm).symm
  dsimp only [ContinuousLinearMap.apply_apply] at happly
  exact hftc.symm.trans happly.symm

/-- $h = 0$ jet evaluation for scaled nonlinear increment perturbations
$-h (\Phi_{\mathrm{ext}}(t, Y_{\mathrm{base}}(h) + h^m w, h) -
\Phi_{\mathrm{ext}}(t, Y_{\mathrm{base}}(h), h))$ ($m \ge 1$, $m + 1 \le M$): all jets of order
$\le m$ vanish, and the normalized $(m + 1)$-st jet equals
$-D_Y \Phi_{\mathrm{ext}}(t, Y_{\mathrm{base}}(0), 0) w$. -/
theorem iteratedDeriv_smul_increment_perturbation_zero
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {m M : ℕ} (hm : 1 ≤ m) (hmM : m + 1 ≤ M)
    {Φ_ext : ℝ → F → ℝ → F}
    (hΦ : ContDiff ℝ (M : ℕ) (fun x : ℝ × F × ℝ ↦ Φ_ext x.1 x.2.1 x.2.2))
    {Y_base : ℝ → F} (hY : ContDiff ℝ (M : ℕ) Y_base)
    (t : ℝ) (w : F) :
    (∀ j ≤ m,
      iteratedDeriv j
        (fun h : ℝ ↦ -h • (Φ_ext t (Y_base h + (h ^ m) • w) h - Φ_ext t (Y_base h) h)) 0 = 0) ∧
    (((m + 1).factorial : ℝ))⁻¹ •
      iteratedDeriv (m + 1)
        (fun h : ℝ ↦ -h • (Φ_ext t (Y_base h + (h ^ m) • w) h - Φ_ext t (Y_base h) h)) 0 =
      -fderiv ℝ (fun Y ↦ Φ_ext t Y 0) (Y_base 0) w := by
  let Φ_tup : ℝ × F × ℝ → F := fun x ↦ Φ_ext x.1 x.2.1 x.2.2
  have hΦ_m1 : ContDiff ℝ ((m : ℕ) + 1 : ℕ) Φ_tup := hΦ.of_le (by exact_mod_cast hmM)
  let inY : F →L[ℝ] ℝ × F × ℝ :=
    (0 : F →L[ℝ] ℝ).prod ((ContinuousLinearMap.id ℝ F).prod (0 : F →L[ℝ] ℝ))
  let D_Y : ℝ × F × ℝ → (F →L[ℝ] F) := fun x ↦ (fderiv ℝ Φ_tup x).comp inY
  have hDY_cd : ContDiff ℝ (m : ℕ) D_Y :=
    (hΦ_m1.fderiv_right (m := (m : ℕ)) (by exact_mod_cast le_rfl)).clm_comp contDiff_const
  have hDY_eq : ∀ h : ℝ, ∀ y : F, fderiv ℝ (fun Y ↦ Φ_ext t Y h) y = D_Y (t, y, h) := fun h y ↦ by
    have hdiff : DifferentiableAt ℝ Φ_tup (t, y, h) :=
      (hΦ_m1.differentiable (by simp)).differentiableAt
    have hemb : HasFDerivAt (fun Y : F ↦ (t, Y, h)) inY y :=
      (hasFDerivAt_const t y).prodMk ((hasFDerivAt_id y).prodMk (hasFDerivAt_const h y))
    exact (hdiff.hasFDerivAt.comp y hemb).fderiv
  let H_int : ℝ × ℝ → (F →L[ℝ] F) := fun p ↦ D_Y (t, Y_base p.1 + p.2 • ((p.1 ^ m) • w), p.1)
  have hY_m : ContDiff ℝ (m : ℕ) Y_base := hY.of_le (by exact_mod_cast (Nat.le_succ m).trans hmM)
  have hH_int_cd : ContDiff ℝ (m : ℕ) H_int := by
    refine hDY_cd.comp (contDiff_const.prodMk (ContDiff.prodMk ?_ contDiff_fst))
    exact (hY_m.comp contDiff_fst).add
      (contDiff_snd.smul (((contDiff_id.pow m).comp contDiff_fst).smul contDiff_const))
  let Λ_h : ℝ → (F →L[ℝ] F) := fun h ↦ ∫ θ in (0 : ℝ)..1, H_int (h, θ)
  let ψ : ℝ → F := fun h ↦ -(Λ_h h w)
  have hψ_cd : ContDiff ℝ (m : ℕ) ψ :=
    (hH_int_cd.parametric_intervalIntegral.clm_apply contDiff_const).neg
  have hfun_eq :
      (fun h : ℝ ↦ -h • (Φ_ext t (Y_base h + (h ^ m) • w) h - Φ_ext t (Y_base h) h)) =
        fun h : ℝ ↦ (h ^ (m + 1)) • ψ h := by
    ext h
    have hGh_cd : ContDiff ℝ (1 : ℕ) (fun Y : F ↦ Φ_ext t Y h) :=
      (hΦ_m1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))).comp
        (contDiff_const.prodMk (contDiff_id.prodMk contDiff_const))
    have hhad := hadamard_diff_clm_eq hGh_cd (Y_base h) ((h ^ m) • w)
    have hint_eq : (∫ θ in (0 : ℝ)..1,
          fderiv ℝ (fun Y ↦ Φ_ext t Y h) (Y_base h + θ • ((h ^ m) • w))) = Λ_h h :=
      intervalIntegral.integral_congr fun θ _ ↦ hDY_eq h (Y_base h + θ • ((h ^ m) • w))
    rw [hhad, hint_eq, map_smul, neg_smul, smul_smul, ← pow_succ', ← smul_neg]
  rw [hfun_eq]
  obtain ⟨hzero, hlead⟩ := iteratedDeriv_pow_succ_smul_zero hψ_cd
  refine ⟨hzero, ?_⟩
  rw [hlead, smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_smul]
  dsimp [ψ, Λ_h, H_int]
  simp only [zero_pow (by omega : m ≠ 0), zero_smul, smul_zero, add_zero,
    intervalIntegral.integral_const, sub_zero, one_smul, ← hDY_eq 0 (Y_base 0)]

/-! ### Boundary-layer scaled `s`-derivative bound -/

private lemma norm_iteratedFDeriv_clm_le_one
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (L : E₁ →L[ℝ] E₂) (hL : ‖L‖ ≤ 1) {f : ℝ → E₁} {i : ℕ} {s : ℝ}
    (hf : ContDiffAt ℝ (i : ℕ) f s) :
    ‖iteratedFDeriv ℝ i (fun u ↦ L (f u)) s‖ ≤ ‖iteratedDeriv i f s‖ := by
  have hle := L.norm_iteratedFDeriv_comp_left (N := (i : WithTop ℕ∞)) hf le_rfl
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv (𝕜 := ℝ)]
  calc
    ‖iteratedFDeriv ℝ i (L ∘ f) s‖ ≤ ‖L‖ * ‖iteratedFDeriv ℝ i f s‖ := hle
    _ ≤ 1 * ‖iteratedFDeriv ℝ i f s‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
    _ = ‖iteratedFDeriv ℝ i f s‖ := one_mul _

/-- Polynomial-exponential bound for $m$-th step-size derivatives of initial-layer increment
perturbations: if $\Psi : \mathbb{R} \to \mathbb{R} \to F \to F$ is $C^M$ ($m + 1 \le M$) on a
finite-dimensional real normed space $F$ with $\Psi(\tau, u, 0) = 0$ and $\|\eta_q(n)\| \le C_\eta
r_0^n$ ($r_0 \in (0, 1)$), then along $t_0 + n s \le t_{\mathrm{final}}$ with $s \in [0, h_1]$,
$\|\partial_u^m[-u\,\Psi(t_0 + n u, u, \sum_q u^{\mathrm{deg}(q)} \eta_q(n))]|_{u=s}\| \le
C_\beta (n + 1)^m r_0^n$. -/
theorem boundary_layer_jet_deriv_bound
    {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {M k : ℕ} {t₀ tFinal h₁ r₀ C_η : ℝ}
    (ht : t₀ < tFinal) (hh₁ : 0 < h₁)
    (hr₀ : r₀ ∈ Set.Ioo (0 : ℝ) 1) (hC_η : 0 ≤ C_η)
    {Ψ : ℝ → ℝ → F → F}
    (hΨ : ContDiff ℝ (M : ℕ) (fun x : ℝ × ℝ × F ↦ Ψ x.1 x.2.1 x.2.2))
    (hΨ_zero : ∀ τ s : ℝ, Ψ τ s 0 = 0)
    {η : Fin k → ℕ → F} {deg : Fin k → ℕ}
    (hη : ∀ q : Fin k, ∀ n : ℕ, ‖η q n‖ ≤ C_η * r₀ ^ n)
    (m : ℕ) (hm : m + 1 ≤ M) :
    ∃ C_β ≥ (0 : ℝ), ∀ n : ℕ, ∀ s ∈ Set.Icc (0 : ℝ) h₁,
      t₀ + (n : ℝ) * s ≤ tFinal →
      ‖iteratedDeriv m
        (fun u : ℝ ↦ -u • Ψ (t₀ + (n : ℝ) * u) u (∑ q : Fin k, (u ^ deg q) • η q n)) s‖ ≤
        C_β * (((n : ℝ) + 1) ^ m) * r₀ ^ n := by
  let _ := ht
  let _ := hh₁
  have _ : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
  let Ψ_tup : ℝ × ℝ × F → F := fun x ↦ Ψ x.1 x.2.1 x.2.2
  have hΨ_m1 : ContDiff ℝ ((m : ℕ) + 1 : ℕ) Ψ_tup := hΨ.of_le (by exact_mod_cast hm)
  let inF : F →L[ℝ] ℝ × ℝ × F :=
    (0 : F →L[ℝ] ℝ).prod ((0 : F →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ F))
  let D_F : ℝ × ℝ × F → (F →L[ℝ] F) := fun x ↦ (fderiv ℝ Ψ_tup x).comp inF
  have hDF_cd : ContDiff ℝ (m : ℕ) D_F :=
    (hΨ_m1.fderiv_right (m := (m : ℕ)) (by exact_mod_cast le_rfl)).clm_comp contDiff_const
  have hDF_eq : ∀ τ u : ℝ, ∀ y : F, fderiv ℝ (Ψ τ u) y = D_F (τ, u, y) := fun τ u y ↦ by
    have hdiff : DifferentiableAt ℝ Ψ_tup (τ, u, y) :=
      (hΨ_m1.differentiable (by simp)).differentiableAt
    have hemb : HasFDerivAt (fun z : F ↦ (τ, u, z)) inF y :=
      (hasFDerivAt_const τ y).prodMk ((hasFDerivAt_const u y).prodMk (hasFDerivAt_id y))
    exact (hdiff.hasFDerivAt.comp y hemb).fderiv
  let H_Λ : (ℝ × ℝ × F) × ℝ → (F →L[ℝ] F) := fun p ↦ D_F (p.1.1, p.1.2.1, p.2 • p.1.2.2)
  have hH_Λ_cd : ContDiff ℝ (m : ℕ) H_Λ :=
    hDF_cd.comp ((contDiff_fst.comp contDiff_fst).prodMk
      (((contDiff_fst.comp contDiff_snd).comp contDiff_fst).prodMk
        (contDiff_snd.smul ((contDiff_snd.comp contDiff_snd).comp contDiff_fst))))
  let Λ : ℝ × ℝ × F → (F →L[ℝ] F) := fun x ↦ ∫ θ in (0 : ℝ)..1, H_Λ (x, θ)
  have hΛ_cd : ContDiff ℝ (m : ℕ) Λ := hH_Λ_cd.parametric_intervalIntegral
  have hΨ_factor : ∀ τ u : ℝ, ∀ v : F, Ψ τ u v = Λ (τ, u, v) v := fun τ u v ↦ by
    have hGu_cd : ContDiff ℝ (1 : ℕ) (Ψ τ u) :=
      (hΨ_m1.of_le (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m))).comp
        (contDiff_const.prodMk (contDiff_const.prodMk contDiff_id))
    have hhad := hadamard_diff_clm_eq hGu_cd 0 v
    rw [zero_add, hΨ_zero τ u, sub_zero] at hhad
    have hint_eq : (∫ θ in (0 : ℝ)..1, fderiv ℝ (Ψ τ u) (0 + θ • v)) = Λ (τ, u, v) :=
      intervalIntegral.integral_congr fun θ _ ↦ by rw [zero_add, hDF_eq]
    rw [hhad, hint_eq]
  let ξ : Fin k → ℕ → F := fun q n ↦ (r₀ ^ n)⁻¹ • η q n
  have hξ_norm : ∀ q : Fin k, ∀ n : ℕ, ‖ξ q n‖ ≤ C_η := fun q n ↦ by
    have hrn_pos : 0 < r₀ ^ n := pow_pos hr₀.1 n
    dsimp [ξ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hrn_pos)]
    calc
      (r₀ ^ n)⁻¹ * ‖η q n‖ ≤ (r₀ ^ n)⁻¹ * (C_η * r₀ ^ n) :=
          mul_le_mul_of_nonneg_left (hη q n) (inv_nonneg.mpr hrn_pos.le)
      _ = C_η := by field_simp [hrn_pos.ne']
  let W : ℕ → ℝ → F := fun n u ↦ ∑ q : Fin k, (u ^ deg q) • ξ q n
  let U_max : ℝ := max 1 h₁
  have hU_one : 1 ≤ U_max := le_max_left 1 h₁
  have hU_pos : 0 ≤ U_max := zero_le_one.trans hU_one
  let B_W : ℝ := ∑ q : Fin k, ∑ j ∈ Finset.range (m + 1),
    ((deg q).descFactorial j : ℝ) * U_max ^ deg q * C_η
  have hBW_nonneg : 0 ≤ B_W :=
    Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity
  have hW_cd : ∀ n : ℕ, ContDiff ℝ (m : ℕ) (W n) := fun n ↦
    ContDiff.sum fun q _ ↦ (contDiff_id.pow (deg q)).smul contDiff_const
  have hW_deriv_le : ∀ n : ℕ, ∀ j ≤ m, ∀ s ∈ Set.Icc (0 : ℝ) h₁,
      ‖iteratedFDeriv ℝ j (W n) s‖ ≤ B_W := fun n j hj s hs ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hsum_iter : iteratedDeriv j (W n) s =
        ∑ q : Fin k, (((deg q).descFactorial j : ℝ) * s ^ (deg q - j)) • ξ q n := by
      dsimp [W]
      have hind : ∀ S : Finset (Fin k),
          iteratedDeriv j (fun u : ℝ ↦ ∑ q ∈ S, (u ^ deg q) • ξ q n) s =
            ∑ q ∈ S, iteratedDeriv j (fun u : ℝ ↦ (u ^ deg q) • ξ q n) s := fun S ↦ by
        induction S using Finset.induction with
        | empty => simp
        | insert a S ha ih =>
          have h1 : ContDiffAt ℝ (j : ℕ) (fun u : ℝ ↦ (u ^ deg a) • ξ a n) s :=
            ((contDiff_id.pow (deg a)).smul contDiff_const).contDiffAt
          have h2 : ContDiffAt ℝ (j : ℕ) (fun u : ℝ ↦ ∑ q ∈ S, (u ^ deg q) • ξ q n) s :=
            (ContDiff.sum fun q _ ↦ (contDiff_id.pow (deg q)).smul contDiff_const).contDiffAt
          have hadd := iteratedDeriv_fun_add (x := s) h1 h2
          simp only [Finset.sum_insert ha] at *
          rw [hadd, ih]
      rw [hind Finset.univ]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      have hp_cd : ContDiffWithinAt ℝ (j : ℕ) (fun u : ℝ ↦ u ^ deg q) Set.univ s :=
        (contDiff_id.pow (deg q)).contDiffWithinAt
      have hsc := iteratedDerivWithin_smul_const (Set.mem_univ s) uniqueDiffOn_univ hp_cd (ξ q n)
      have hp_val := iteratedDerivWithin_pow (Set.mem_univ s) uniqueDiffOn_univ (deg q) j
      simp only [iteratedDerivWithin_univ] at hsc hp_val
      rw [hsc, hp_val]
    rw [hsum_iter]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
    have hpow_le : s ^ (deg q - j) ≤ U_max ^ deg q :=
      (pow_le_pow_left₀ hs.1 (hs.2.trans (le_max_right 1 h₁)) _).trans
        (pow_le_pow_right₀ hU_one (Nat.sub_le _ _))
    have hterm_le : ‖(((deg q).descFactorial j : ℝ) * s ^ (deg q - j)) • ξ q n‖ ≤
        ((deg q).descFactorial j : ℝ) * U_max ^ deg q * C_η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hs.1 _)), mul_assoc]
      calc
        ((deg q).descFactorial j : ℝ) * (s ^ (deg q - j) * ‖ξ q n‖)
            ≤ ((deg q).descFactorial j : ℝ) * (U_max ^ deg q * C_η) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hpow_le (hξ_norm q n) (norm_nonneg _)
              (pow_nonneg hU_pos _)) (Nat.cast_nonneg _)
        _ = ((deg q).descFactorial j : ℝ) * U_max ^ deg q * C_η := by ring
    exact hterm_le.trans (Finset.single_le_sum
      (f := fun i : ℕ ↦ ((deg q).descFactorial i : ℝ) * U_max ^ deg q * C_η)
      (fun i _ ↦ by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  let K_set : Set (ℝ × ℝ × F) :=
    Set.Icc t₀ tFinal ×ˢ (Set.Icc (0 : ℝ) h₁ ×ˢ Metric.closedBall (0 : F) B_W)
  have hK_compact : IsCompact K_set :=
    isCompact_Icc.prod (isCompact_Icc.prod (isCompact_closedBall (0 : F) B_W))
  have hΛ_bound_each : ∀ j ≤ m, ∃ Mj ≥ (0 : ℝ), ∀ x ∈ K_set, ‖iteratedFDeriv ℝ j Λ x‖ ≤ Mj :=
    fun j hj ↦ by
      have hcont : Continuous (fun x ↦ ‖iteratedFDeriv ℝ j Λ x‖) :=
        (hΛ_cd.continuous_iteratedFDeriv (by exact_mod_cast hj)).norm
      obtain ⟨B0, hB0⟩ := hK_compact.exists_bound_of_continuousOn hcont.continuousOn
      refine ⟨max B0 0, le_max_right B0 0, fun x hx ↦ ?_⟩
      have hx_norm := hB0 x hx
      rw [Real.norm_of_nonneg (norm_nonneg _)] at hx_norm
      exact hx_norm.trans (le_max_left B0 0)
  let M_fn : ℕ → ℝ := fun j ↦ if hj : j ≤ m then (hΛ_bound_each j hj).choose else 0
  let M_Λ : ℝ := ∑ j ∈ Finset.range (m + 1), M_fn j
  have hMfn_nonneg : ∀ j ∈ Finset.range (m + 1), 0 ≤ M_fn j := fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [M_fn, hjm, ↓reduceDIte]
    exact (hΛ_bound_each j hjm).choose_spec.1
  have hMΛ_nonneg : 0 ≤ M_Λ := Finset.sum_nonneg hMfn_nonneg
  have hΛ_le : ∀ j ≤ m, ∀ x ∈ K_set, ‖iteratedFDeriv ℝ j Λ x‖ ≤ M_Λ := fun j hj x hx ↦ by
    have h1 : ‖iteratedFDeriv ℝ j Λ x‖ ≤ M_fn j := by
      simp only [M_fn, hj, ↓reduceDIte]
      exact (hΛ_bound_each j hj).choose_spec.2 x hx
    exact h1.trans (Finset.single_le_sum hMfn_nonneg (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)))
  let C_comp : ℝ := ((m.factorial : ℝ)) * M_Λ * (2 + B_W) ^ m
  let C_apply : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * C_comp * B_W
  let C_β : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * (h₁ + 1) * C_apply
  have hCcomp_nonneg : 0 ≤ C_comp := by positivity
  have hCapply_nonneg : 0 ≤ C_apply := Finset.sum_nonneg fun i _ ↦ by positivity
  have hCβ_nonneg : 0 ≤ C_β := Finset.sum_nonneg fun i _ ↦ by positivity
  refine ⟨C_β, hCβ_nonneg, fun n s hs hts ↦ ?_⟩
  have hrn_nonneg : 0 ≤ r₀ ^ n := pow_nonneg hr₀.1.le n
  have hrn_le_one : r₀ ^ n ≤ 1 := pow_le_one₀ hr₀.1.le hr₀.2.le
  let γ : ℝ → ℝ × ℝ × F := fun u ↦ (t₀ + (n : ℝ) * u, u, (r₀ ^ n) • W n u)
  let f_apply : ℝ → F := fun u ↦ (Λ (γ u)) (W n u)
  let g_n : ℝ → F := fun u ↦ (-u) • f_apply u
  have htarget_eq :
      (fun u : ℝ ↦ -u • Ψ (t₀ + (n : ℝ) * u) u (∑ q : Fin k, (u ^ deg q) • η q n)) =
        fun u : ℝ ↦ (r₀ ^ n) • g_n u := by
    ext u
    have hsum_eq : (∑ q : Fin k, (u ^ deg q) • η q n) = (r₀ ^ n) • W n u := by
      dsimp [W, ξ]
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [smul_comm (r₀ ^ n) (u ^ deg q)]
      congr 1
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero n hr₀.1.ne'), one_smul]
    rw [hsum_eq, hΨ_factor, map_smul]
    dsimp [g_n, f_apply, γ]
    rw [neg_smul, neg_smul, smul_neg, smul_comm u (r₀ ^ n)]
  rw [htarget_eq, iteratedDeriv_fun_const_smul_field, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg hrn_nonneg, mul_comm (r₀ ^ n), ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  have hγ_cd : ContDiff ℝ (m : ℕ) γ :=
    (contDiff_const.add (contDiff_const.mul contDiff_id)).prodMk
      (contDiff_id.prodMk ((hW_cd n).const_smul (r₀ ^ n)))
  have hγ_mem : γ s ∈ K_set := by
    refine ⟨⟨by linarith [mul_nonneg (Nat.cast_nonneg n) hs.1], hts⟩, hs, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hrn_nonneg]
    have hW0 := hW_deriv_le n 0 (Nat.zero_le m) s hs
    rw [norm_iteratedFDeriv_zero] at hW0
    calc
      r₀ ^ n * ‖W n s‖ ≤ 1 * B_W := mul_le_mul hrn_le_one hW0 (norm_nonneg _) zero_le_one
      _ = B_W := one_mul B_W
  have hn1_one : 1 ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  let D_n : ℝ := (2 + B_W) * ((n : ℝ) + 1)
  have hDn_one : 1 ≤ D_n := by
    dsimp [D_n]
    nlinarith
  have hid_bound : ∀ i : ℕ, 1 ≤ i → ‖iteratedDeriv i (fun x : ℝ ↦ x) s‖ ≤ 1 := fun i hi1 ↦ by
    have hid := iteratedDerivWithin_fun_id (𝕜 := ℝ) (x := s) (s := Set.univ) (n := i)
      (Set.mem_univ s) uniqueDiffOn_univ
    simp only [iteratedDerivWithin_univ] at hid
    rw [hid]
    have hi0 : i ≠ 0 := by omega
    simp only [hi0, ↓reduceIte]
    split_ifs
    · simp
    · simp
  have hγ_deriv : ∀ i, 1 ≤ i → i ≤ m → ‖iteratedFDeriv ℝ i γ s‖ ≤ D_n ^ i := fun i hi1 him ↦ by
    let e1 : ℝ →L[ℝ] ℝ × ℝ × F := ContinuousLinearMap.inl ℝ ℝ (ℝ × F)
    let e2 : ℝ →L[ℝ] ℝ × ℝ × F :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × F)).comp (ContinuousLinearMap.inl ℝ ℝ F)
    let e3 : F →L[ℝ] ℝ × ℝ × F :=
      (ContinuousLinearMap.inr ℝ ℝ (ℝ × F)).comp (ContinuousLinearMap.inr ℝ ℝ F)
    let f1 : ℝ → ℝ × ℝ × F := fun u ↦ e1 (t₀ + (n : ℝ) * u)
    let f2 : ℝ → ℝ × ℝ × F := fun u ↦ e2 u
    let f3 : ℝ → ℝ × ℝ × F := fun u ↦ e3 ((r₀ ^ n) • W n u)
    have hγ_decomp : γ = f1 + (f2 + f3) := by
      ext u
      · simp [γ, f1, f2, f3, e1, e2, e3]
      · simp [γ, f1, f2, f3, e1, e2, e3]
      · simp [γ, f1, f2, f3, e1, e2, e3]
    have he1_norm : ‖e1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [e1]
    have he2_norm : ‖e2‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [e2]
    have he3_norm : ‖e3‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
      simp [e3]
    have hc1 : ContDiffAt ℝ (i : ℕ) f1 s :=
      (e1.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).contDiffAt
    have hc2 : ContDiffAt ℝ (i : ℕ) f2 s := e2.contDiff.contDiffAt
    have hc3 : ContDiffAt ℝ (i : ℕ) f3 s :=
      (e3.contDiff.comp (((hW_cd n).of_le (by exact_mod_cast him)).const_smul (r₀ ^ n))).contDiffAt
    have hc23 : ContDiffAt ℝ (i : ℕ) (f2 + f3) s := hc2.add hc3
    rw [hγ_decomp, iteratedFDeriv_add_apply hc1 hc23, iteratedFDeriv_add_apply hc2 hc3]
    have hb1 : ‖iteratedFDeriv ℝ i f1 s‖ ≤ (n : ℝ) := by
      refine (norm_iteratedFDeriv_clm_le_one e1 he1_norm
        (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt).trans ?_
      rw [iteratedDeriv_const_add (by omega : 0 < i) t₀, iteratedDeriv_const_mul_field, norm_mul,
        Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_of_le_one_right (Nat.cast_nonneg n) (hid_bound i hi1)
    have hb2 : ‖iteratedFDeriv ℝ i f2 s‖ ≤ 1 :=
      (norm_iteratedFDeriv_clm_le_one e2 he2_norm contDiff_id.contDiffAt).trans (hid_bound i hi1)
    have hb3 : ‖iteratedFDeriv ℝ i f3 s‖ ≤ B_W := by
      refine (norm_iteratedFDeriv_clm_le_one e3 he3_norm
        (((hW_cd n).of_le (by exact_mod_cast him)).const_smul (r₀ ^ n)).contDiffAt).trans ?_
      rw [iteratedDeriv_fun_const_smul_field, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg hrn_nonneg, ← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
      calc
        r₀ ^ n * ‖iteratedFDeriv ℝ i (W n) s‖ ≤ 1 * B_W :=
            mul_le_mul hrn_le_one (hW_deriv_le n i him s hs) (norm_nonneg _) zero_le_one
        _ = B_W := one_mul B_W
    have hsum_le :
        ‖iteratedFDeriv ℝ i f1 s + (iteratedFDeriv ℝ i f2 s + iteratedFDeriv ℝ i f3 s)‖ ≤ D_n := by
      have htri :
          ‖iteratedFDeriv ℝ i f1 s + (iteratedFDeriv ℝ i f2 s + iteratedFDeriv ℝ i f3 s)‖ ≤
            (n : ℝ) + (1 + B_W) :=
        (norm_add_le _ _).trans (add_le_add hb1 ((norm_add_le _ _).trans (add_le_add hb2 hb3)))
      dsimp [D_n]
      nlinarith
    exact hsum_le.trans (by simpa using pow_le_pow_right₀ hDn_one hi1)
  have hcomp_le : ∀ j ≤ m, ‖iteratedFDeriv ℝ j (Λ ∘ γ) s‖ ≤ C_comp * ((n : ℝ) + 1) ^ j :=
    fun j hj ↦ by
      have h1 := norm_iteratedFDeriv_comp_le hΛ_cd hγ_cd (by exact_mod_cast hj) s
        (fun r hr ↦ hΛ_le r (hr.trans hj) (γ s) hγ_mem)
        (fun r hr1 hrj ↦ hγ_deriv r hr1 (hrj.trans hj))
      have hfac_le : (j.factorial : ℝ) ≤ (m.factorial : ℝ) := Nat.cast_le.mpr (Nat.factorial_le hj)
      have h2BW_le : (2 + B_W) ^ j ≤ (2 + B_W) ^ m := pow_le_pow_right₀ (by linarith) hj
      calc
        ‖iteratedFDeriv ℝ j (Λ ∘ γ) s‖ ≤ (j.factorial : ℝ) * M_Λ * D_n ^ j := h1
        _ = ((j.factorial : ℝ) * M_Λ * (2 + B_W) ^ j) * ((n : ℝ) + 1) ^ j := by
            dsimp [D_n]
            rw [mul_pow]
            ring
        _ ≤ C_comp * ((n : ℝ) + 1) ^ j := by
            dsimp [C_comp]
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            exact mul_le_mul (mul_le_mul_of_nonneg_right hfac_le hMΛ_nonneg) h2BW_le
              (by positivity) (by positivity)
  have happly_le : ∀ j ≤ m, ‖iteratedFDeriv ℝ j f_apply s‖ ≤ C_apply * ((n : ℝ) + 1) ^ j :=
    fun j hj ↦ by
      have h1 := norm_iteratedFDeriv_clm_apply (hΛ_cd.comp hγ_cd) (hW_cd n) s
        (by exact_mod_cast hj)
      rw [Finset.sum_mul]
      refine h1.trans ?_
      have hsub_range : Finset.range (j + 1) ⊆ Finset.range (m + 1) :=
        Finset.range_mono (Nat.succ_le_succ hj)
      refine (Finset.sum_le_sum fun i hi ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub_range fun i _ _ ↦ by positivity)
      have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hchoose_le : (j.choose i : ℝ) ≤ (m.choose i : ℝ) :=
        Nat.cast_le.mpr (Nat.choose_le_choose i hj)
      have hpow_ij : ((n : ℝ) + 1) ^ i ≤ ((n : ℝ) + 1) ^ j := pow_le_pow_right₀ hn1_one hij
      calc
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (Λ ∘ γ) s‖ * ‖iteratedFDeriv ℝ (j - i) (W n) s‖
            ≤ (m.choose i : ℝ) * (C_comp * ((n : ℝ) + 1) ^ i) * B_W :=
            mul_le_mul (mul_le_mul hchoose_le (hcomp_le i (hij.trans hj))
              (norm_nonneg _) (Nat.cast_nonneg _))
              (hW_deriv_le n (j - i) (by omega) s hs) (norm_nonneg _) (by positivity)
        _ = ((m.choose i : ℝ) * C_comp * B_W) * ((n : ℝ) + 1) ^ i := by ring
        _ ≤ ((m.choose i : ℝ) * C_comp * B_W) * ((n : ℝ) + 1) ^ j :=
            mul_le_mul_of_nonneg_left hpow_ij (by positivity)
  have hf_apply_cd : ContDiff ℝ (m : ℕ) f_apply := (hΛ_cd.comp hγ_cd).clm_apply (hW_cd n)
  have hgn_smul := norm_iteratedFDeriv_smul_le (N := (m : WithTop ℕ∞))
    (f := fun u : ℝ ↦ -u) (g := f_apply) contDiff_id.neg hf_apply_cd s le_rfl
  have hneg_u_le : ∀ i : ℕ, ‖iteratedFDeriv ℝ i (fun u : ℝ ↦ -u) s‖ ≤ h₁ + 1 := fun i ↦ by
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_fun_neg, norm_neg]
    rcases i with _ | j
    · rw [iteratedDeriv_zero, Real.norm_eq_abs, abs_of_nonneg hs.1]
      linarith [hs.2]
    · linarith [hid_bound (j + 1) (Nat.succ_pos j)]
  have hgn_le : ‖iteratedFDeriv ℝ m g_n s‖ ≤ C_β * ((n : ℝ) + 1) ^ m := by
    refine hgn_smul.trans ?_
    dsimp [C_β]
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hpow_mi : ((n : ℝ) + 1) ^ (m - i) ≤ ((n : ℝ) + 1) ^ m :=
      pow_le_pow_right₀ hn1_one (Nat.sub_le m i)
    calc
      (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun u : ℝ ↦ -u) s‖ *
          ‖iteratedFDeriv ℝ (m - i) f_apply s‖
          ≤ (m.choose i : ℝ) * (h₁ + 1) * (C_apply * ((n : ℝ) + 1) ^ (m - i)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hneg_u_le i) (Nat.cast_nonneg _))
            (happly_le (m - i) (Nat.sub_le m i)) (norm_nonneg _) (by positivity)
      _ = ((m.choose i : ℝ) * (h₁ + 1) * C_apply) * ((n : ℝ) + 1) ^ (m - i) := by ring
      _ ≤ ((m.choose i : ℝ) * (h₁ + 1) * C_apply) * ((n : ℝ) + 1) ^ m :=
          mul_le_mul_of_nonneg_left hpow_mi (by positivity)
  exact mul_le_mul_of_nonneg_right hgn_le hrn_nonneg

/-! ### Discrete Gronwall and inductive tube-containment trajectory bound -/

private lemma one_add_mul_geom_sum_eq (α : ℝ) (k : ℕ) :
    1 + α * (∑ m ∈ Finset.range k, (1 + α) ^ m) = (1 + α) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, mul_add, ← add_assoc, ih, pow_succ']
    ring

private lemma geom_sum_le_inv_one_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    ∑ m ∈ Finset.range k, r ^ m ≤ 1 / (1 - r) := by
  have hpos : 0 < 1 - r := sub_pos.mpr hr1
  have htele : (1 - r) * (∑ m ∈ Finset.range k, r ^ m) = 1 - r ^ k := by
    induction k with
    | zero => simp
    | succ j ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
      ring
  rw [le_div_iff₀' hpos, htele]
  linarith [pow_nonneg hr0 k]

private lemma stage_error_variation_of_constants
    {r : ℕ} {E : Type u} [AddCommGroup E] [Module ℝ E]
    (G : GeneralLinearMethod r E) (t₀ h : ℝ) (Y₀ : Fin r → E)
    (Ŷ : ℕ → Fin r → E) (k : ℕ) :
    G.trajectory t₀ h Y₀ k - Ŷ k =
      stageAction (G.propMatrix ^ k) (Y₀ - Ŷ 0) +
      ∑ m ∈ Finset.range k,
        stageAction (G.propMatrix ^ (k - 1 - m))
          (h • (G.increment (t₀ + (m : ℝ) * h) (G.trajectory t₀ h Y₀ m) h -
              G.increment (t₀ + (m : ℝ) * h) (Ŷ m) h) -
            (Ŷ (m + 1) - G.step (t₀ + (m : ℝ) * h) h (Ŷ m))) := by
  induction k with
  | zero => simp
  | succ j ih =>
    let ξ : ℕ → Fin r → E := fun m ↦
      h • (G.increment (t₀ + (m : ℝ) * h) (G.trajectory t₀ h Y₀ m) h -
          G.increment (t₀ + (m : ℝ) * h) (Ŷ m) h) -
        (Ŷ (m + 1) - G.step (t₀ + (m : ℝ) * h) h (Ŷ m))
    have hstep_diff :
        G.trajectory t₀ h Y₀ (j + 1) - Ŷ (j + 1) =
          stageAction G.propMatrix (G.trajectory t₀ h Y₀ j - Ŷ j) + ξ j := by
      rw [GeneralLinearMethod.trajectory_succ, GeneralLinearMethod.step_apply]
      dsimp [ξ]
      rw [GeneralLinearMethod.step_apply, stageAction_sub, smul_sub]
      abel
    change G.trajectory t₀ h Y₀ (j + 1) - Ŷ (j + 1) =
      stageAction (G.propMatrix ^ (j + 1)) (Y₀ - Ŷ 0) +
        ∑ m ∈ Finset.range (j + 1), stageAction (G.propMatrix ^ (j + 1 - 1 - m)) (ξ m)
    rw [hstep_diff, ih, stageAction_add, ← stageAction_mul, ← pow_succ']
    have hsum_act :
        stageAction G.propMatrix
            (∑ m ∈ Finset.range j, stageAction (G.propMatrix ^ (j - 1 - m)) (ξ m)) =
          ∑ m ∈ Finset.range j, stageAction (G.propMatrix ^ (j - m)) (ξ m) := by
      have hind : ∀ S : Finset ℕ,
          stageAction G.propMatrix
              (∑ m ∈ S, stageAction (G.propMatrix ^ (j - 1 - m)) (ξ m)) =
            ∑ m ∈ S, stageAction G.propMatrix (stageAction (G.propMatrix ^ (j - 1 - m)) (ξ m)) :=
        fun S ↦ by
          induction S using Finset.induction with
          | empty => simp
          | insert a S ha ihS =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, stageAction_add, ihS]
      rw [hind (Finset.range j)]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmj : m < j := Finset.mem_range.mp hm
      have hexp : (j - 1 - m) + 1 = j - m := by omega
      rw [← stageAction_mul, ← pow_succ', hexp]
    rw [hsum_act, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, stageAction_one, add_assoc]

/-- Inductive tube-containment and discrete Gronwall global trajectory bound for a power-bounded
$r$-stage general linear method ($r \ge 1$, $M \ge 1$): if a modified reference sequence
$\widehat{Y}_h(n)$ stays inside a radius-$\frac{1}{2}\rho_{\mathrm{tube}}$ neighborhood of
$Z_0(t_n)$, satisfies initial accuracy $\|Y_0(h) - \widehat{Y}_h(0)\| \le C_0 h^M$, and obeys the
combined uniform-plus-boundary-layer defect bound
$\|\widehat{Y}_h(n + 1) - \mathcal{S}_G(t_n, h, \widehat{Y}_h(n))\| \le C_{\mathrm{unif}} h^{M+1}
+ C_{\mathrm{bl}} r_{\mathrm{bl}}^n h^M$ ($r_{\mathrm{bl}} \in (0, 1)$), while $\Phi$ is
$L_\Phi$-Lipschitz on the radius-$\rho_{\mathrm{tube}}$ tube around $Z_0$, then there exist
$h^* \in (0, h_2]$ and $C_{\mathrm{tot}} \ge 0$ such that
$\|Y^{[N]} - \widehat{Y}_h(N)\| \le C_{\mathrm{tot}} h^M$ for all $h \in (0, h^*]$ and $N$ with
$t_0 + (N + r - 1) h \le t_{\mathrm{final}}$. -/
theorem discrete_gronwall_tube_trajectory_bound
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (G : GeneralLinearMethod r E)
    {t₀ tFinal h₂ K ρ_tube L_Φ C_0 C_unif C_bl r_bl : ℝ}
    (ht : t₀ < tFinal) (hh₂ : 0 < h₂) (hK : 1 ≤ K)
    (hpow : ∀ m : ℕ, LinearMultistep.matrixInfNorm (G.propMatrix ^ m) ≤ K)
    (hρ_tube : 0 < ρ_tube) (hL_Φ : 0 ≤ L_Φ)
    (hC_0 : 0 ≤ C_0) (hC_unif : 0 ≤ C_unif) (hC_bl : 0 ≤ C_bl)
    (hr_bl : r_bl ∈ Set.Ioo (0 : ℝ) 1)
    {Z₀ : ℝ → Fin r → E} {Y₀ : ℝ → Fin r → E} {Y_hat : ℝ → ℕ → Fin r → E}
    (hlip : ∀ t ∈ Set.Icc t₀ tFinal, ∀ Y₁ Y₂ : Fin r → E,
      ‖Y₁ - Z₀ t‖ ≤ ρ_tube → ‖Y₂ - Z₀ t‖ ≤ ρ_tube →
      ∀ h ∈ Set.Ioc (0 : ℝ) h₂,
        ‖G.increment t Y₁ h - G.increment t Y₂ h‖ ≤ L_Φ * ‖Y₁ - Y₂‖)
    (htube_hat : ∀ h ∈ Set.Ioc (0 : ℝ) h₂, ∀ n : ℕ,
      t₀ + (n : ℝ) * h ≤ tFinal → ‖Y_hat h n - Z₀ (t₀ + (n : ℝ) * h)‖ ≤ ρ_tube / 2)
    (hinit : ∀ h ∈ Set.Ioc (0 : ℝ) h₂, ‖Y₀ h - Y_hat h 0‖ ≤ C_0 * h ^ M)
    (hstep : ∀ h ∈ Set.Ioc (0 : ℝ) h₂, ∀ n : ℕ,
      t₀ + ((n + r : ℕ) : ℝ) * h ≤ tFinal →
      ‖Y_hat h (n + 1) - G.step (t₀ + (n : ℝ) * h) h (Y_hat h n)‖ ≤
        C_unif * h ^ (M + 1) + C_bl * r_bl ^ n * h ^ M) :
    ∃ hStar ∈ Set.Ioc (0 : ℝ) h₂, ∃ C_tot ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ N : ℕ,
        t₀ + ((N + (r - 1) : ℕ) : ℝ) * h ≤ tFinal →
        ‖G.trajectory t₀ h (Y₀ h) N - Y_hat h N‖ ≤ C_tot * h ^ M := by
  have hT_pos : 0 < tFinal - t₀ := sub_pos.mpr ht
  have h1r_pos : 0 < 1 - r_bl := sub_pos.mpr hr_bl.2
  have hK_nonneg : 0 ≤ K := zero_le_one.trans hK
  let A : ℝ := K * (C_0 + (tFinal - t₀) * C_unif + C_bl / (1 - r_bl))
  have hA_nonneg : 0 ≤ A := by positivity
  let C_tot : ℝ := A * Real.exp (K * L_Φ * (tFinal - t₀))
  have hCtot_nonneg : 0 ≤ C_tot := by positivity
  let hStar : ℝ := min h₂ (min 1 (ρ_tube / (2 * (C_tot + 1))))
  have hhStar_pos : 0 < hStar :=
    lt_min hh₂ (lt_min zero_lt_one (div_pos hρ_tube (by positivity)))
  refine ⟨hStar, ⟨hhStar_pos, min_le_left _ _⟩, C_tot, hCtot_nonneg, fun h hh N hN_end ↦ ?_⟩
  have hh_pos : 0 < h := hh.1
  have hh_h₂ : h ∈ Set.Ioc (0 : ℝ) h₂ := ⟨hh_pos, hh.2.trans (min_le_left _ _)⟩
  have hh_le_one : h ≤ 1 := hh.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hh_le_rho : h ≤ ρ_tube / (2 * (C_tot + 1)) :=
    hh.2.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hCtot_tube : C_tot * h ^ M ≤ ρ_tube / 2 := by
    have hpow_le_h : h ^ M ≤ h := by simpa using pow_le_pow_of_le_one hh_pos.le hh_le_one hM
    calc
      C_tot * h ^ M ≤ C_tot * h := mul_le_mul_of_nonneg_left hpow_le_h hCtot_nonneg
      _ ≤ (C_tot + 1) * h := mul_le_mul_of_nonneg_right (by linarith) hh_pos.le
      _ ≤ (C_tot + 1) * (ρ_tube / (2 * (C_tot + 1))) :=
          mul_le_mul_of_nonneg_left hh_le_rho (by positivity)
      _ = ρ_tube / 2 := by
          have hc1_ne : C_tot + 1 ≠ 0 := by positivity
          field_simp [hc1_ne]
  have hexp_bound : ∀ k ≤ N, (1 + K * L_Φ * h) ^ k ≤ Real.exp (K * L_Φ * (tFinal - t₀)) :=
    fun k hk ↦ by
      have hk_le : (k : ℝ) ≤ ((N + (r - 1) : ℕ) : ℝ) := by
        exact_mod_cast (by omega : k ≤ N + (r - 1))
      have hkh : (k : ℝ) * h ≤ tFinal - t₀ := by
        linarith [mul_le_mul_of_nonneg_right hk_le hh_pos.le]
      calc
        (1 + K * L_Φ * h) ^ k ≤ (Real.exp (K * L_Φ * h)) ^ k :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K * L_Φ * h)]) k
        _ = Real.exp ((k : ℝ) * (K * L_Φ * h)) := (Real.exp_natCast_mul k _).symm
        _ = Real.exp (K * L_Φ * ((k : ℝ) * h)) := by ring_nf
        _ ≤ Real.exp (K * L_Φ * (tFinal - t₀)) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hkh (by positivity))
  let E_err : ℕ → Fin r → E := fun k ↦ G.trajectory t₀ h (Y₀ h) k - Y_hat h k
  have hind : ∀ k : ℕ, k ≤ N → ‖E_err k‖ ≤ A * (1 + K * L_Φ * h) ^ k * h ^ M := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hkN
      have hvoc := stage_error_variation_of_constants G t₀ h (Y₀ h) (Y_hat h) k
      change ‖E_err k‖ ≤ A * (1 + K * L_Φ * h) ^ k * h ^ M
      dsimp only [E_err]
      rw [hvoc]
      have h0_bound : ‖stageAction (G.propMatrix ^ k) (Y₀ h - Y_hat h 0)‖ ≤ K * C_0 * h ^ M := by
        calc
          ‖stageAction (G.propMatrix ^ k) (Y₀ h - Y_hat h 0)‖
              ≤ K * (C_0 * h ^ M) := (norm_stageAction_le _ _).trans
                  (mul_le_mul (hpow k) (hinit h hh_h₂) (norm_nonneg _) hK_nonneg)
          _ = K * C_0 * h ^ M := by ring
      have hterm_bound : ∀ m ∈ Finset.range k,
          ‖stageAction (G.propMatrix ^ (k - 1 - m))
              (h • (G.increment (t₀ + (m : ℝ) * h) (G.trajectory t₀ h (Y₀ h) m) h -
                  G.increment (t₀ + (m : ℝ) * h) (Y_hat h m) h) -
                (Y_hat h (m + 1) - G.step (t₀ + (m : ℝ) * h) h (Y_hat h m)))‖ ≤
            (K * L_Φ * h) * (A * (1 + K * L_Φ * h) ^ m * h ^ M) +
              K * (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M) := fun m hm ↦ by
        have hmk : m < k := Finset.mem_range.mp hm
        have hmN : m ≤ N := hmk.le.trans hkN
        have hmr_le : m + r ≤ N + (r - 1) := by omega
        have htm_step : t₀ + ((m + r : ℕ) : ℝ) * h ≤ tFinal := by
          linarith [mul_le_mul_of_nonneg_right
            (by exact_mod_cast hmr_le : ((m + r : ℕ) : ℝ) ≤ ((N + (r - 1) : ℕ) : ℝ)) hh_pos.le]
        have htm_end : t₀ + (m : ℝ) * h ≤ tFinal := by
          linarith [mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.le_add_right m r : (m : ℝ) ≤ ((m + r : ℕ) : ℝ)) hh_pos.le]
        have htm_Icc : t₀ + (m : ℝ) * h ∈ Set.Icc t₀ tFinal :=
          ⟨by linarith [mul_nonneg (Nat.cast_nonneg m) hh_pos.le], htm_end⟩
        have hEm_ih : ‖E_err m‖ ≤ A * (1 + K * L_Φ * h) ^ m * h ^ M := ih m hmk hmN
        have hEm_tube : ‖E_err m‖ ≤ ρ_tube / 2 := by
          refine hEm_ih.trans ((mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hexp_bound m hmN) hA_nonneg)
            (pow_nonneg hh_pos.le M)).trans hCtot_tube)
        have hhat_tube : ‖Y_hat h m - Z₀ (t₀ + (m : ℝ) * h)‖ ≤ ρ_tube / 2 :=
          htube_hat h hh_h₂ m htm_end
        have hYm_tube : ‖G.trajectory t₀ h (Y₀ h) m - Z₀ (t₀ + (m : ℝ) * h)‖ ≤ ρ_tube := by
          have hsplit : G.trajectory t₀ h (Y₀ h) m - Z₀ (t₀ + (m : ℝ) * h) =
              E_err m + (Y_hat h m - Z₀ (t₀ + (m : ℝ) * h)) := by
            dsimp [E_err]
            abel
          rw [hsplit]
          linarith [norm_add_le (E_err m) (Y_hat h m - Z₀ (t₀ + (m : ℝ) * h))]
        have hinc_le :
            ‖G.increment (t₀ + (m : ℝ) * h) (G.trajectory t₀ h (Y₀ h) m) h -
                G.increment (t₀ + (m : ℝ) * h) (Y_hat h m) h‖ ≤
              L_Φ * (A * (1 + K * L_Φ * h) ^ m * h ^ M) :=
          (hlip _ htm_Icc _ _ hYm_tube (by linarith) h hh_h₂).trans
            (mul_le_mul_of_nonneg_left hEm_ih hL_Φ)
        calc
          ‖stageAction (G.propMatrix ^ (k - 1 - m))
              (h • (G.increment (t₀ + (m : ℝ) * h) (G.trajectory t₀ h (Y₀ h) m) h -
                  G.increment (t₀ + (m : ℝ) * h) (Y_hat h m) h) -
                (Y_hat h (m + 1) - G.step (t₀ + (m : ℝ) * h) h (Y_hat h m)))‖
              ≤ K * (h * (L_Φ * (A * (1 + K * L_Φ * h) ^ m * h ^ M)) +
                  (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M)) := by
              refine (norm_stageAction_le _ _).trans ((mul_le_mul_of_nonneg_right (hpow _)
                (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
                (add_le_add ?_ (hstep h hh_h₂ m htm_step))) hK_nonneg))
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
              exact mul_le_mul_of_nonneg_left hinc_le hh_pos.le
          _ = (K * L_Φ * h) * (A * (1 + K * L_Φ * h) ^ m * h ^ M) +
                K * (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M) := by ring
      have hkh_le : (k : ℝ) * h ≤ tFinal - t₀ := by
        have hk_le : (k : ℝ) ≤ ((N + (r - 1) : ℕ) : ℝ) := by
          exact_mod_cast (by omega : k ≤ N + (r - 1))
        linarith [mul_le_mul_of_nonneg_right hk_le hh_pos.le]
      have hforcing_le :
          K * C_0 * h ^ M +
              ∑ m ∈ Finset.range k, K * (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M) ≤
            A * h ^ M := by
        have hunif_sum :
            (∑ _m ∈ Finset.range k, K * (C_unif * h ^ (M + 1))) ≤
              K * ((tFinal - t₀) * C_unif) * h ^ M := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, pow_succ h M]
          calc
            (k : ℝ) * (K * (C_unif * (h ^ M * h))) = K * (((k : ℝ) * h) * C_unif) * h ^ M := by ring
            _ ≤ K * ((tFinal - t₀) * C_unif) * h ^ M :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right hkh_le hC_unif) hK_nonneg) (pow_nonneg hh_pos.le M)
        have hbl_sum :
            (∑ m ∈ Finset.range k, K * (C_bl * r_bl ^ m * h ^ M)) ≤
              K * (C_bl / (1 - r_bl)) * h ^ M := by
          have heq : (∑ m ∈ Finset.range k, K * (C_bl * r_bl ^ m * h ^ M)) =
              (K * C_bl * h ^ M) * ∑ m ∈ Finset.range k, r_bl ^ m := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun m _ ↦ by ring
          rw [heq]
          calc
            (K * C_bl * h ^ M) * ∑ m ∈ Finset.range k, r_bl ^ m
                ≤ (K * C_bl * h ^ M) * (1 / (1 - r_bl)) :=
                mul_le_mul_of_nonneg_left (geom_sum_le_inv_one_sub hr_bl.1.le hr_bl.2 k)
                  (by positivity)
            _ = K * (C_bl / (1 - r_bl)) * h ^ M := by ring
        have hsplit_sum :
            (∑ m ∈ Finset.range k, K * (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M)) =
              (∑ _m ∈ Finset.range k, K * (C_unif * h ^ (M + 1))) +
                ∑ m ∈ Finset.range k, K * (C_bl * r_bl ^ m * h ^ M) := by
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hsplit_sum]
        calc
          K * C_0 * h ^ M +
              ((∑ _m ∈ Finset.range k, K * (C_unif * h ^ (M + 1))) +
                ∑ m ∈ Finset.range k, K * (C_bl * r_bl ^ m * h ^ M))
              ≤ K * C_0 * h ^ M +
                  (K * ((tFinal - t₀) * C_unif) * h ^ M + K * (C_bl / (1 - r_bl)) * h ^ M) :=
              add_le_add le_rfl (add_le_add hunif_sum hbl_sum)
          _ = A * h ^ M := by
              dsimp [A]
              ring
      have hfactor_sum :
          (K * L_Φ * h) * (∑ m ∈ Finset.range k, A * (1 + K * L_Φ * h) ^ m * h ^ M) =
            (A * h ^ M) * ((K * L_Φ * h) * ∑ m ∈ Finset.range k, (1 + K * L_Φ * h) ^ m) := by
        have hpull :
            (∑ m ∈ Finset.range k, A * (1 + K * L_Φ * h) ^ m * h ^ M) =
              (A * h ^ M) * ∑ m ∈ Finset.range k, (1 + K * L_Φ * h) ^ m := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun m _ ↦ by ring
        rw [hpull]
        ring
      calc
        ‖stageAction (G.propMatrix ^ k) (Y₀ h - Y_hat h 0) +
            ∑ m ∈ Finset.range k,
              stageAction (G.propMatrix ^ (k - 1 - m))
                (h • (G.increment (t₀ + (m : ℝ) * h) (G.trajectory t₀ h (Y₀ h) m) h -
                    G.increment (t₀ + (m : ℝ) * h) (Y_hat h m) h) -
                  (Y_hat h (m + 1) - G.step (t₀ + (m : ℝ) * h) h (Y_hat h m)))‖
            ≤ K * C_0 * h ^ M +
              ∑ m ∈ Finset.range k,
                ((K * L_Φ * h) * (A * (1 + K * L_Φ * h) ^ m * h ^ M) +
                  K * (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M)) :=
            (norm_add_le _ _).trans
              (add_le_add h0_bound ((norm_sum_le _ _).trans (Finset.sum_le_sum hterm_bound)))
        _ = (K * C_0 * h ^ M +
              ∑ m ∈ Finset.range k, K * (C_unif * h ^ (M + 1) + C_bl * r_bl ^ m * h ^ M)) +
            (K * L_Φ * h) * ∑ m ∈ Finset.range k, A * (1 + K * L_Φ * h) ^ m * h ^ M := by
            rw [Finset.sum_add_distrib, Finset.mul_sum]
            ring
        _ ≤ A * h ^ M +
              (K * L_Φ * h) * ∑ m ∈ Finset.range k, A * (1 + K * L_Φ * h) ^ m * h ^ M :=
            add_le_add hforcing_le le_rfl
        _ = (A * h ^ M) * (1 + (K * L_Φ * h) * ∑ m ∈ Finset.range k, (1 + K * L_Φ * h) ^ m) := by
            rw [hfactor_sum]
            ring
        _ = A * (1 + K * L_Φ * h) ^ k * h ^ M := by
            rw [one_add_mul_geom_sum_eq]
            ring
  calc
    ‖G.trajectory t₀ h (Y₀ h) N - Y_hat h N‖
        ≤ A * (1 + K * L_Φ * h) ^ N * h ^ M := hind N le_rfl
    _ ≤ A * Real.exp (K * L_Φ * (tFinal - t₀)) * h ^ M :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hexp_bound N le_rfl) hA_nonneg)
          (pow_nonneg hh_pos.le M)
    _ = C_tot * h ^ M := rfl

/-! ### Concrete forward Euler instantiations -/

/-- Concrete instantiation of `iteratedDeriv_defect_eq_zero_on_Icc` for `forwardEulerLinearGLM` on
$y' = y$ with reference profile $Z(t, h) = (e^t)$: on $[0, 1] \times (0, 1]$, the local stage
defect $D(t, h) = Z(t + h, h) - \mathcal{S}_{G_{\mathrm{FE}}}(t, h, Z(t, h))$ obeys
$\|D(t, h)\| \le e\,h^2$, and both its $0$-th and $1$-st $h$-jets at $h = 0$ vanish across
$[0, 1]$. -/
theorem forwardEulerLinearGLM_localDefect_jets_zero :
    let Z : ℝ → ℝ → Fin 1 → ℝ := fun t _ _ ↦ Real.exp t
    let D : ℝ → ℝ → Fin 1 → ℝ := fun t h ↦ Z (t + h) h - forwardEulerLinearGLM.step t h (Z t h)
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ‖D t h‖ ≤ Real.exp 1 * h ^ 2) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ j ≤ 1, iteratedDeriv j (D t) 0 = 0) := by
  intro Z D
  have hloc_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      ‖D t h‖ ≤ Real.exp 1 * h ^ 2 := fun t ht h hh ↦ by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    fin_cases i
    simp only [D, Z, Pi.sub_apply, GeneralLinearMethod.step_apply, forwardEulerLinearGLM_propMatrix,
      stageAction_one, forwardEulerLinearGLM_increment, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Real.norm_eq_abs]
    have hexp_split : Real.exp (t + h) - (Real.exp t + h * Real.exp t) =
        Real.exp t * (Real.exp h - 1 - h) := by
      rw [Real.exp_add]
      ring
    rw [hexp_split, abs_mul, abs_of_pos (Real.exp_pos t)]
    have habs_h : |h| ≤ 1 := by
      rw [abs_of_pos hh.1]
      exact hh.2
    exact mul_le_mul (Real.exp_le_exp.mpr ht.2) (Real.abs_exp_sub_one_sub_id_le habs_h)
      (abs_nonneg _) (Real.exp_pos 1).le
  refine ⟨hloc_bound, ?_⟩
  have hD_cd : ContDiff ℝ (1 + 1 : ℕ) (Function.uncurry D) := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    change ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ Function.uncurry D p 0)
    have hexp1 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2)) :=
      Real.contDiff_exp.comp (contDiff_fst.add contDiff_snd)
    have hexp0 : ContDiff ℝ (2 : ℕ) (fun p : ℝ × ℝ ↦ Real.exp p.1) :=
      Real.contDiff_exp.comp contDiff_fst
    have hfun : (fun p : ℝ × ℝ ↦ Function.uncurry D p 0) =
        fun p : ℝ × ℝ ↦ Real.exp (p.1 + p.2) - (Real.exp p.1 + p.2 * Real.exp p.1) := by
      ext p
      simp [Function.uncurry, D, Z]
    rw [hfun]
    exact hexp1.sub (hexp0.add (contDiff_snd.mul hexp0))
  exact iteratedDeriv_defect_eq_zero_on_Icc (r := 1) (p := 1) le_rfl zero_lt_one zero_lt_one
    hD_cd (fun t ht h hh _ ↦ hloc_bound t ht h hh)

/-- Concrete instantiation of `discrete_gronwall_tube_trajectory_bound` for `forwardEulerLinearGLM`
on $[0, 1]$ with exact reference trajectory $\widehat{Y}_h(n) = (e^{n h})$: yields $h^* \in (0, 1]$
and $C_{\mathrm{tot}} \ge 0$ bounding the global order-$1$ stage error
$\|Y^{[N]} - (e^{N h})\| \le C_{\mathrm{tot}} h$ uniformly for $N h \le 1$. -/
theorem forwardEulerLinearGLM_gronwall_global_error_bound :
    ∃ hStar ∈ Set.Ioc (0 : ℝ) 1, ∃ C_tot ≥ (0 : ℝ),
      ∀ h ∈ Set.Ioc (0 : ℝ) hStar, ∀ N : ℕ,
        (N : ℝ) * h ≤ 1 →
        ‖forwardEulerLinearGLM.trajectory 0 h (fun _ ↦ 1) N -
          (fun _ ↦ Real.exp ((N : ℝ) * h))‖ ≤ C_tot * h := by
  have hpow : ∀ m : ℕ, LinearMultistep.matrixInfNorm (forwardEulerLinearGLM.propMatrix ^ m) ≤ 1 :=
    fun m ↦ by
      rw [forwardEulerLinearGLM_propMatrix, one_pow,
        LinearMultistep.matrixInfNorm_le_iff zero_le_one]
      intro i
      fin_cases i
      simp [Matrix.one_apply]
  obtain ⟨hStar, hhStar, C_tot, hCtot, hbound⟩ :=
    discrete_gronwall_tube_trajectory_bound
      (r := 1) (M := 1) le_rfl le_rfl forwardEulerLinearGLM
      (t₀ := 0) (tFinal := 1) (h₂ := 1) (K := 1) (ρ_tube := 2) (L_Φ := 1)
      (C_0 := 0) (C_unif := Real.exp 1) (C_bl := 0) (r_bl := 1 / 2)
      zero_lt_one zero_lt_one le_rfl hpow two_pos zero_le_one
      le_rfl (Real.exp_pos 1).le le_rfl ⟨by norm_num, by norm_num⟩
      (Z₀ := fun t _ ↦ Real.exp t)
      (Y₀ := fun _ _ ↦ 1)
      (Y_hat := fun h n _ ↦ Real.exp ((n : ℝ) * h))
      (fun _ _ Y₁ Y₂ _ _ _ _ ↦ by simp [forwardEulerLinearGLM_increment])
      (fun h _ n _ ↦ by
        rw [zero_add, sub_self, norm_zero]
        norm_num)
      (fun _ _ ↦ by simp)
      (fun h hh n hn ↦ by
        simp only [zero_add, Nat.cast_add, Nat.cast_one, zero_mul, add_zero, pow_one] at hn ⊢
        have hn_le : (n : ℝ) * h ≤ 1 := by linarith [hh.1]
        have hloc := forwardEulerLinearGLM_localDefect_jets_zero.1 ((n : ℝ) * h)
          ⟨mul_nonneg (Nat.cast_nonneg n) hh.1.le, hn_le⟩ h hh
        convert hloc using 2
        ext i
        fin_cases i
        simp [add_one_mul])
  refine ⟨hStar, hhStar, C_tot, hCtot, fun h hh N hNh ↦ ?_⟩
  simpa [pow_one] using hbound h hh N (by simpa using hNh)

end NumericalAnalysis
