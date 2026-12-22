/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.LojasiewiczGradient
public import PaperLib.Analysis.ODE.DissipativeGradientDecay
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.InnerProductSpace.Dual

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Haraux–Jendoubi Second-Order Łojasiewicz Convergence Theorem

This module proves, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), the
Haraux–Jendoubi single-point equilibrium convergence theorem for coupled second-order damped
gradient systems with real-analytic potentials on finite products of finite-dimensional real
Hilbert spaces, together with a concrete critically damped quadratic witness and a sharpness
counterexample showing that compact confinement of the trajectory cannot be omitted.

Let $U \colon (\iota \to E) \to \mathbb{R}$ be real-analytic on an open neighborhood $V$ of a
compact set $K \subseteq (\iota \to E)$, with gradient $\nabla U \colon (\iota \to E) \to
(\iota \to E)$ characterized on $V$ by
$$DU(y)(\delta x) = \sum_{i \in \iota} \langle (\nabla U(y))_i, \delta x_i \rangle.$$
For any solution $(x(t), v(t))$ on $[0, \infty)$ of
$$\dot{x}_i(t) = v_i(t), \qquad m_i \dot{v}_i(t) + c_i v_i(t) + (\nabla U(x(t)))_i = 0$$
with $m_i > 0$, $c_i > 0$, and $x(t) \in K$ for all $t \ge 0$, there exists a unique limit point
$x_e \in K$ satisfying $\nabla U(x_e) = 0$, $\lim_{t \to \infty} x(t) = x_e$, and
$\lim_{t \to \infty} v(t) = 0$.

The proof combines:
1. Riesz duality on the finite-dimensional Hilbert space $E$ to recover real-analyticity (and
   hence uniform Lipschitz bounds along $K$) of each coordinate map $y \mapsto (\nabla U(y))_i$
   from `AnalyticOnNhd ℝ U V`.
2. Energy dissipation, velocity decay, and equilibrium cluster-point properties from
   `PaperLib.Analysis.ODE.DissipativeGradientDecay`.
3. The multivariable real-analytic Łojasiewicz gradient inequality from
   `PaperLib.Analysis.AnalyticOMinimality.LojasiewiczGradient`.
4. The Haraux–Jendoubi perturbed Lyapunov functional
   $H(t) = (E(t) - U(x_e)) + \varepsilon \sum_i \langle (\nabla U(x(t)))_i, v_i(t) \rangle$
   and arc-length trapping via $\frac{d}{dt}(H(t)^\theta) \le -c_L \Psi(t)$.

## Main declarations

* `ODE.haraux_jendoubi_second_order_convergence`:
  single-point convergence $x(t) \to x_e$, $v(t) \to 0$ with $\nabla U(x_e) = 0$ for bounded
  trajectories of coupled second-order damped real-analytic gradient systems.
* `ODE.haraux_jendoubi_quadratic_witness`:
  critically damped harmonic oscillator witness instantiating
  `ODE.haraux_jendoubi_second_order_convergence` on `Fin 1 → ℝ`.
* `ODE.haraux_jendoubi_unbounded_potential_not_convergent`:
  sharpness counterexample for $U(y) = -y_0$ showing that compact confinement cannot be dropped
  even for real-analytic $U$ with $m > 0$ and $c > 0$.

## References

* Hemanta Ban, Seddik M. Djouadi, Kevin Tomsovic, *Distributed Attraction-Repulsion Potential
  for Multi-Agent Formation Control*, arXiv:2605.01161 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace ODE

open Filter MeasureTheory Topology
open scoped InnerProductSpace

section HarauxJendoubi

/-! ### Private Analytic and Elementary Helpers -/

private lemma continuousAt_sum {α X : Type*} [TopologicalSpace X] {s : Finset α}
    {f : α → X → ℝ} {x : X} (hf : ∀ i ∈ s, ContinuousAt (f i) x) :
    ContinuousAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert a s ha ih =>
    have h1 : ContinuousAt (fun y ↦ f a y + ∑ i ∈ s, f i y) x :=
      (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
    simpa only [Finset.sum_insert ha] using h1

private lemma norm_le_sqrt_sum_sq {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (u : ι → E) (i : ι) : ‖u i‖ ≤ Real.sqrt (∑ j : ι, ‖u j‖ ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg (u i))]
  exact Real.sqrt_le_sqrt
    (Finset.single_le_sum (f := fun j : ι ↦ ‖u j‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))

private lemma rpow_add_le_two_mul_add_rpow {a b θ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hθ : θ ∈ Set.Ico (1 / 2 : ℝ) 1) :
    (a + b) ^ θ ≤ 2 * (a ^ θ + b ^ θ) := by
  have hθ_pos : 0 < θ := by linarith [hθ.1]
  have h2θ : (2 : ℝ) ^ θ ≤ 2 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ.2.le
  rcases le_total a b with hab | hba
  · calc (a + b) ^ θ ≤ (2 * b) ^ θ := Real.rpow_le_rpow (by positivity) (by linarith) hθ_pos.le
      _ = (2 : ℝ) ^ θ * b ^ θ := Real.mul_rpow zero_le_two hb
      _ ≤ 2 * b ^ θ := mul_le_mul_of_nonneg_right h2θ (Real.rpow_nonneg hb θ)
      _ ≤ 2 * (a ^ θ + b ^ θ) := by linarith [Real.rpow_nonneg ha θ]
  · calc (a + b) ^ θ ≤ (2 * a) ^ θ := Real.rpow_le_rpow (by positivity) (by linarith) hθ_pos.le
      _ = (2 : ℝ) ^ θ * a ^ θ := Real.mul_rpow zero_le_two ha
      _ ≤ 2 * a ^ θ := mul_le_mul_of_nonneg_right h2θ (Real.rpow_nonneg ha θ)
      _ ≤ 2 * (a ^ θ + b ^ θ) := by linarith [Real.rpow_nonneg hb θ]

private lemma rpow_le_sqrt_of_le_one {s θ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hθ : 1 / 2 ≤ θ) :
    s ^ θ ≤ Real.sqrt s := by
  rw [Real.sqrt_eq_rpow]
  rcases eq_or_lt_of_le hs0 with rfl | hs_pos
  · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by norm_num)]
  · exact Real.rpow_le_rpow_of_exponent_ge hs_pos hs1 hθ

private lemma sum_le_card_add_one_mul_sqrt_sum_sq {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    ∑ i : ι, a i ≤ ((Fintype.card ι : ℝ) + 1) * Real.sqrt (∑ i : ι, (a i) ^ 2) := by
  have hsq : (∑ i : ι, a i) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2 := by
    have hsum : ∑ i : ι, ∑ j : ι, 2 * (a i * a j) ≤
        ∑ i : ι, ∑ j : ι, ((a i) ^ 2 + (a j) ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by linarith [sq_nonneg (a i - a j)]
    have hL : ∑ i : ι, ∑ j : ι, 2 * (a i * a j) = 2 * (∑ i : ι, a i) ^ 2 := by
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum, Finset.mul_sum]
    have hR : ∑ i : ι, ∑ j : ι, ((a i) ^ 2 + (a j) ^ 2) =
        2 * ((Fintype.card ι : ℝ) * ∑ i : ι, (a i) ^ 2) := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum]; ring
    linarith
  have h1 : (∑ i : ι, a i) ^ 2 ≤
      (((Fintype.card ι : ℝ) + 1) * Real.sqrt (∑ i : ι, (a i) ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)]
    have hcard : (Fintype.card ι : ℝ) ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card ι)]
    exact hsq.trans (mul_le_mul_of_nonneg_right hcard (Finset.sum_nonneg fun i _ ↦ sq_nonneg _))
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) h1

private lemma exists_pos_abs_le_of_isCompact {X : Type*} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f : X → ℝ} (hf : ContinuousOn f K) :
    ∃ B > 0, ∀ y ∈ K, |f y| ≤ B := by
  obtain ⟨C, hC⟩ := (hK.image_of_continuousOn (continuous_abs.comp_continuousOn hf)).bddAbove
  refine ⟨max C 0 + 1, by positivity, fun y hy ↦ ?_⟩
  have hyC : |f y| ≤ C := hC ⟨y, hy, rfl⟩
  linarith [le_max_left C 0]

/-- Riesz duality recovery: if $U$ is real-analytic on an open set $V \subseteq (\iota \to E)$ with
product inner-product gradient `gradU`, then each component $y \mapsto (\nabla U(y))_i$ is
real-analytic on $V$. -/
private lemma analyticOnNhd_gradU_apply {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {U : (ι → E) → ℝ} {gradU : (ι → E) → (ι → E)}
    {V : Set (ι → E)} (hV : IsOpen V) (hU_ana : AnalyticOnNhd ℝ U V)
    (hU_fderiv : ∀ y ∈ V, HasFDerivAt U
      (∑ i : ι, (innerSL ℝ (gradU y i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)) y)
    (i : ι) :
    AnalyticOnNhd ℝ (fun z ↦ gradU z i) V := by
  classical
  let single_i : E →L[ℝ] (ι → E) := ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i
  let riesz_i : ((ι → E) →L[ℝ] ℝ) →L[ℝ] E :=
    ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      ((ContinuousLinearMap.compL ℝ E (ι → E) ℝ).flip single_i)
  have h_eq : ∀ y ∈ V, riesz_i (fderiv ℝ U y) = gradU y i := fun y hy ↦ by
    apply (InnerProductSpace.toDual ℝ E).injective
    ext u
    have hcomp : (fderiv ℝ U y).comp single_i = InnerProductSpace.toDual ℝ E (gradU y i) := by
      ext w
      rw [ContinuousLinearMap.comp_apply, (hU_fderiv y hy).fderiv]
      simp [single_i, Pi.single_apply, InnerProductSpace.toDual_apply_apply, apply_ite]
    change InnerProductSpace.toDual ℝ E
      ((InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ U y).comp single_i)) u = _
    rw [LinearIsometryEquiv.apply_symm_apply, hcomp]
  intro y hy
  exact ((riesz_i.analyticAt (fderiv ℝ U y)).comp (hU_ana.fderiv y hy)).congr
    (Filter.mem_of_superset (hV.mem_nhds hy) fun z hz ↦ h_eq z hz)

/-! ### Haraux–Jendoubi Second-Order Łojasiewicz Convergence Theorem -/

/-- **Haraux–Jendoubi Second-Order Łojasiewicz Convergence Theorem**:
Let $U : (\iota \to E) \to \mathbb{R}$ be real-analytic on an open neighborhood $V$ of a compact
set $K \subseteq (\iota \to E)$ in a finite-dimensional product of real Hilbert spaces, with
gradient $\nabla U$ characterized by
$DU(y)(\delta x) = \sum_{i \in \iota} \langle (\nabla U(y))_i, \delta x_i \rangle$ on $V$.
If $(x(t), v(t))$ solves the damped second-order gradient system
$$\dot{x}_i(t) = v_i(t), \qquad m_i \dot{v}_i(t) + c_i v_i(t) + (\nabla U(x(t)))_i = 0$$
on $[0, \infty)$ with $m_i > 0$, $c_i > 0$, and $x(t) \in K$ for all $t \ge 0$, then there exists
a critical point $x_e \in K$ with $\nabla U(x_e) = 0$ such that $\lim_{t \to \infty} x(t) = x_e$
and $\lim_{t \to \infty} v(t) = 0$. -/
theorem haraux_jendoubi_second_order_convergence
    {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {m c : ι → ℝ} (hm : ∀ i, 0 < m i) (hc : ∀ i, 0 < c i)
    {U : (ι → E) → ℝ} {gradU : (ι → E) → (ι → E)}
    {V K : Set (ι → E)} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    (hU_ana : AnalyticOnNhd ℝ U V)
    (hU_fderiv : ∀ y ∈ V, HasFDerivAt U
      (∑ i : ι, (innerSL ℝ (gradU y i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ E) i)) y)
    {x v : ℝ → (ι → E)} (hxK : ∀ t ≥ 0, x t ∈ K)
    (hdx : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ x s i) (v t i) t)
    (hdv : ∀ t ≥ 0, ∀ i, HasDerivAt (fun s ↦ v s i)
      ((m i)⁻¹ • (-c i • v t i - gradU (x t) i)) t) :
    ∃ x_e ∈ K, gradU x_e = 0 ∧
      Tendsto x atTop (𝓝 x_e) ∧
      Tendsto v atTop (𝓝 0) := by
  by_cases hEmpty : IsEmpty ι
  · have := hEmpty
    refine ⟨x 0, hxK 0 le_rfl, Subsingleton.elim _ _, ?_, ?_⟩
    · rw [show x = fun _ ↦ x 0 from Subsingleton.elim _ _]; exact tendsto_const_nhds
    · rw [show v = fun _ ↦ 0 from Subsingleton.elim _ _]; exact tendsto_const_nhds
  have hNonempty : Nonempty ι := not_isEmpty_iff.mp hEmpty
  have := hNonempty
  have hgrad_ana : ∀ i : ι, AnalyticOnNhd ℝ (fun z ↦ gradU z i) V :=
    fun i ↦ analyticOnNhd_gradU_apply hV hU_ana hU_fderiv i
  have hgrad_cont_at : ∀ y ∈ K, ∀ i, ContinuousAt (fun z ↦ gradU z i) y :=
    fun y hy i ↦ (hgrad_ana i y (hKV hy)).continuousAt
  have hU_cont : ContinuousOn U K := hU_ana.continuousOn.mono hKV
  have hgrad_cont : ∀ i, ContinuousOn (fun z ↦ gradU z i) K :=
    fun i y hy ↦ (hgrad_cont_at y hy i).continuousWithinAt
  have hL_ex : ∀ i : ι, ∃ L_g > 0, ∀ y ∈ K, ‖fderiv ℝ (fun z ↦ gradU z i) y‖ ≤ L_g := by
    intro i
    have hfderiv_cont : ContinuousOn (fun y ↦ ‖fderiv ℝ (fun z ↦ gradU z i) y‖) K :=
      continuous_norm.comp_continuousOn ((hgrad_ana i).fderiv.continuousOn.mono hKV)
    obtain ⟨B, hB_pos, hB⟩ := exists_pos_abs_le_of_isCompact hK hfderiv_cont
    exact ⟨B, hB_pos, fun y hy ↦ (le_abs_self _).trans (hB y hy)⟩
  choose L_g_i hL_g_i_pos hL_g_i using hL_ex
  let L_G : ℝ := ∑ i : ι, L_g_i i + 1
  have hL_G_pos : 0 < L_G := by
    have : 0 ≤ ∑ i : ι, L_g_i i := Finset.sum_nonneg fun i _ ↦ (hL_g_i_pos i).le
    positivity
  let g'_fn : ℝ → ι → E := fun t i ↦ fderiv ℝ (fun z ↦ gradU z i) (x t) (v t)
  have hg'_deriv : ∀ t ≥ 0, ∀ i : ι, HasDerivAt (fun s ↦ gradU (x s) i) (g'_fn t i) t :=
    fun t ht i ↦ ((hgrad_ana i (x t) (hKV (hxK t ht))).differentiableAt.hasFDerivAt).comp_hasDerivAt
      t (hasDerivAt_pi.mpr (hdx t ht))
  have hg'_norm : ∀ t ≥ 0, ∀ i : ι, ‖g'_fn t i‖ ≤ L_g_i i * ∑ j : ι, ‖v t j‖ := fun t ht i ↦ by
    have hpi_le : ‖v t‖ ≤ ∑ j : ι, ‖v t j‖ :=
      (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun j _ ↦ norm_nonneg _)).mpr fun j ↦
        Finset.single_le_sum (f := fun k : ι ↦ ‖v t k‖) (fun _ _ ↦ norm_nonneg _)
          (Finset.mem_univ j)
    calc ‖g'_fn t i‖ ≤ ‖fderiv ℝ (fun z ↦ gradU z i) (x t)‖ * ‖v t‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ L_g_i i * ∑ j : ι, ‖v t j‖ :=
          mul_le_mul (hL_g_i i (x t) (hxK t ht)) hpi_le (norm_nonneg _) (hL_g_i_pos i).le
  obtain ⟨x_e, hx_e_K, hcluster⟩ := exists_cluster_point_of_isCompact hK hxK
  obtain ⟨hE_anti, hu_lim, hv_lim⟩ := tendsto_zero_and_antitone_energy_of_second_order
    hm hc hK hU_cont hgrad_cont (fun y hy ↦ hU_fderiv y (hKV hy)) hxK hdx hdv
  obtain ⟨hgrad_zero, hE_ge, hE_lim⟩ := gradU_eq_zero_and_tendsto_energy_of_cluster_point
    hm hc (hU_ana x_e (hKV hx_e_K)).continuousAt (hgrad_cont_at x_e hx_e_K)
    hdx hdv hE_anti hu_lim hv_lim hcluster
  obtain ⟨θ_L, ⟨hθL_ge_half, hθL_lt_one⟩, C_L, hC_L_pos, r_L, hr_L_pos, hLoj₀⟩ :=
    Real.exists_lojasiewicz_gradient_of_analyticAt (hU_ana x_e (hKV hx_e_K))
  let θ : ℝ := 1 - θ_L
  have hθ_pos : 0 < θ := by dsimp only [θ]; linarith
  have hθ_le_half : θ ≤ 1 / 2 := by dsimp only [θ]; linarith
  have hLoj : ∀ y, dist y x_e < r_L → |U y - U x_e| ^ (1 - θ) ≤ C_L * ‖fderiv ℝ U y‖ := by
    intro y hy
    simpa only [θ, sub_sub_cancel] using hLoj₀ y (Metric.mem_ball.mpr hy)
  let E_fun : ℝ → ℝ := fun s ↦ (1 / 2) * ∑ i : ι, m i * ‖v s i‖ ^ 2 + U (x s)
  let c_min : ℝ := Finset.univ.inf' Finset.univ_nonempty c
  have hc_min_pos : 0 < c_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hc i
  have hc_min_le : ∀ i : ι, c_min ≤ c i := fun i ↦ Finset.inf'_le c (Finset.mem_univ i)
  let c_max : ℝ := Finset.univ.sup' Finset.univ_nonempty c
  have hc_max_pos : 0 < c_max := (Finset.lt_sup'_iff _).mpr ⟨Classical.arbitrary ι,
    Finset.mem_univ _, hc _⟩
  have hc_le_max : ∀ i : ι, c i ≤ c_max := fun i ↦ Finset.le_sup' c (Finset.mem_univ i)
  let m_min : ℝ := Finset.univ.inf' Finset.univ_nonempty m
  have hm_min_pos : 0 < m_min := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hm i
  have hm_min_le : ∀ i : ι, m_min ≤ m i := fun i ↦ Finset.inf'_le m (Finset.mem_univ i)
  let m_max : ℝ := Finset.univ.sup' Finset.univ_nonempty m
  have hm_max_pos : 0 < m_max := (Finset.lt_sup'_iff _).mpr ⟨Classical.arbitrary ι,
    Finset.mem_univ _, hm _⟩
  have hm_le_max : ∀ i : ι, m i ≤ m_max := fun i ↦ Finset.le_sup' m (Finset.mem_univ i)
  have hE_deriv : ∀ t ≥ 0, HasDerivAt E_fun (-∑ i : ι, c i * ‖v t i‖ ^ 2) t := fun t ht ↦
    hasDerivAt_energy_second_order hm (hU_fderiv (x t) (hKV (hxK t ht))) (hdx t ht) (hdv t ht)
  let N_card : ℝ := (Fintype.card ι : ℝ) + 1
  have hN_card_pos : 0 < N_card := by
    dsimp only [N_card]
    have : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    positivity
  let ε : ℝ := min (c_min / (4 * N_card ^ 2 * L_G + 1))
    ((m_min * c_min) / (2 * c_max ^ 2 + 1))
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  have hε_le1 : ε * (N_card ^ 2 * L_G) ≤ c_min / 4 := by
    have h1 : ε ≤ c_min / (4 * N_card ^ 2 * L_G + 1) := min_le_left _ _
    have h2 : ε * (4 * N_card ^ 2 * L_G + 1) ≤ c_min :=
      (le_div_iff₀ (by positivity)).mp h1
    have h3 : 4 * (ε * (N_card ^ 2 * L_G)) + ε = ε * (4 * N_card ^ 2 * L_G + 1) := by ring
    linarith
  have hε_le2 : (1 / 2) * ε * m_min⁻¹ * c_max ^ 2 ≤ c_min / 4 := by
    have h1 : ε ≤ (m_min * c_min) / (2 * c_max ^ 2 + 1) := min_le_right _ _
    have h2 : ε * (2 * c_max ^ 2 + 1) ≤ m_min * c_min :=
      (le_div_iff₀ (by positivity)).mp h1
    have h3 : 2 * (ε * c_max ^ 2) + ε = ε * (2 * c_max ^ 2 + 1) := by ring
    have h4 : (2 * (ε * c_max ^ 2)) * m_min⁻¹ ≤ (m_min * c_min) * m_min⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_pos.mpr hm_min_pos).le
    have h5 : (m_min * c_min) * m_min⁻¹ = c_min := by field_simp [hm_min_pos.ne']
    linarith
  let H : ℝ → ℝ := fun t ↦
    (E_fun t - U x_e) + ε * ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ
  let Ψ : ℝ → ℝ := fun t ↦
    Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) + ∑ i : ι, ‖gradU (x t) i‖
  have hΨ_nonneg : ∀ t : ℝ, 0 ≤ Ψ t := fun t ↦
    add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
  have hΨ_cont : ContinuousOn Ψ (Set.Ici 0) := fun t ht ↦ by
    have hx_c : ContinuousAt x t := continuousAt_pi.mpr fun j ↦ (hdx t ht j).continuousAt
    exact ((Real.continuous_sqrt.continuousAt.comp
      (continuousAt_sum fun i _ ↦ ((hdv t ht i).continuousAt.norm).pow 2)).add
      (continuousAt_sum fun i _ ↦
        ((hgrad_cont_at (x t) (hxK t ht) i).comp hx_c).norm)).continuousWithinAt
  let C_0 : ℝ := min (c_min / 2) ((1 / 2) * ε * m_max⁻¹)
  have hC_0_pos : 0 < C_0 := lt_min (by positivity) (by positivity)
  let C_1 : ℝ := C_0 / (2 * N_card ^ 2)
  have hC_1_pos : 0 < C_1 := by positivity
  let H' : ℝ → ℝ := fun t ↦
    (-∑ i : ι, c i * ‖v t i‖ ^ 2) +
      ε * ∑ i : ι, (⟪g'_fn t i, v t i⟫_ℝ +
        ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ)
  have hH_deriv : ∀ t ≥ 0, HasDerivAt H (H' t) t := fun t ht ↦ by
    have hE_d : HasDerivAt (fun s ↦ E_fun s - U x_e) (-∑ i : ι, c i * ‖v t i‖ ^ 2) t := by
      simpa using (hE_deriv t ht).sub_const (U x_e)
    have hΨ_d : HasDerivAt (fun s ↦ ∑ i : ι, ⟪gradU (x s) i, v s i⟫_ℝ)
        (∑ i : ι, (⟪g'_fn t i, v t i⟫_ℝ +
          ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ)) t := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      exact ((hg'_deriv t ht i).inner ℝ (hdv t ht i)).congr_deriv (add_comm _ _)
    exact hE_d.add (hΨ_d.const_mul ε)
  have hH'_le : ∀ t ≥ 0, H' t ≤ -C_1 * (Ψ t) ^ 2 := fun t ht ↦ by
    dsimp only [H']
    let S_v : ℝ := ∑ i : ι, ‖v t i‖ ^ 2
    let S_g : ℝ := ∑ i : ι, ‖gradU (x t) i‖ ^ 2
    have hSv_nonneg : 0 ≤ S_v := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hSg_nonneg : 0 ≤ S_g := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum_v : ∑ i : ι, ‖v t i‖ ≤ N_card * Real.sqrt S_v :=
      sum_le_card_add_one_mul_sqrt_sum_sq fun i ↦ ‖v t i‖
    have hsum_g : ∑ i : ι, ‖gradU (x t) i‖ ≤ N_card * Real.sqrt S_g :=
      sum_le_card_add_one_mul_sqrt_sum_sq fun i ↦ ‖gradU (x t) i‖
    have hterm1 : -∑ i : ι, c i * ‖v t i‖ ^ 2 ≤ -c_min * S_v := by
      rw [neg_mul, neg_le_neg_iff, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hc_min_le i) (sq_nonneg _)
    have hterm2 : ∑ i : ι, ⟪g'_fn t i, v t i⟫_ℝ ≤ N_card ^ 2 * L_G * S_v := by
      calc ∑ i : ι, ⟪g'_fn t i, v t i⟫_ℝ
          ≤ ∑ i : ι, ‖g'_fn t i‖ * ‖v t i‖ :=
            Finset.sum_le_sum fun i _ ↦ le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
        _ ≤ ∑ i : ι, (L_G * ∑ j : ι, ‖v t j‖) * ‖v t i‖ := by
            refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            have h1 := hg'_norm t ht i
            have h2 : L_g_i i ≤ L_G := by
              have : L_g_i i ≤ ∑ k : ι, L_g_i k :=
                Finset.single_le_sum (f := L_g_i)
                  (fun k _ ↦ (hL_g_i_pos k).le) (Finset.mem_univ i)
              dsimp only [L_G]; linarith
            exact h1.trans (mul_le_mul_of_nonneg_right h2
              (Finset.sum_nonneg fun j _ ↦ norm_nonneg _))
        _ = L_G * (∑ i : ι, ‖v t i‖) ^ 2 := by
            rw [← Finset.mul_sum]; ring
        _ ≤ L_G * (N_card * Real.sqrt S_v) ^ 2 := by
            refine mul_le_mul_of_nonneg_left ?_ hL_G_pos.le
            exact pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) hsum_v 2
        _ = N_card ^ 2 * L_G * S_v := by
            rw [mul_pow, Real.sq_sqrt hSv_nonneg]; ring
    have hterm3 : ε * ∑ i : ι, ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ ≤
        (c_min / 4) * S_v - ((1 / 2) * ε * m_max⁻¹) * S_g := by
      have hpoint : ∀ i : ι,
          ε * ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ ≤
          (c_min / 4) * ‖v t i‖ ^ 2 - ((1 / 2) * ε * m_max⁻¹) * ‖gradU (x t) i‖ ^ 2 := by
        intro i
        have hmi := hm i; have hci := hc i
        rw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
          real_inner_self_eq_norm_sq]
        have hcs : -(c i * ⟪gradU (x t) i, v t i⟫_ℝ) ≤
            c_max * (‖gradU (x t) i‖ * ‖v t i‖) := by
          calc -(c i * ⟪gradU (x t) i, v t i⟫_ℝ)
              ≤ c i * |⟪gradU (x t) i, v t i⟫_ℝ| := by
                rw [← mul_neg]; exact mul_le_mul_of_nonneg_left (neg_le_abs _) hci.le
            _ ≤ c i * (‖gradU (x t) i‖ * ‖v t i‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) hci.le
            _ ≤ c_max * (‖gradU (x t) i‖ * ‖v t i‖) :=
                mul_le_mul_of_nonneg_right (hc_le_max i)
                  (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        have hyoung₀ : 2 * (c_max * (‖gradU (x t) i‖ * ‖v t i‖)) ≤
            ‖gradU (x t) i‖ ^ 2 + c_max ^ 2 * ‖v t i‖ ^ 2 := by
          linarith [sq_nonneg (‖gradU (x t) i‖ - c_max * ‖v t i‖)]
        have hyoung : ε * (m i)⁻¹ * (c_max * (‖gradU (x t) i‖ * ‖v t i‖)) ≤
            ((1 / 2) * ε * (m i)⁻¹) * ‖gradU (x t) i‖ ^ 2 +
            ((1 / 2) * ε * (m i)⁻¹ * c_max ^ 2) * ‖v t i‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hyoung₀
            (by positivity : 0 ≤ (1 / 2) * ε * (m i)⁻¹)
          linarith
        have hm_inv_ge : m_max⁻¹ ≤ (m i)⁻¹ :=
          inv_anti₀ (by positivity) (by linarith [hm_le_max i])
        have hm_inv_le : (m i)⁻¹ ≤ m_min⁻¹ :=
          inv_anti₀ hm_min_pos (hm_min_le i)
        have hcoef_g : ((1 / 2) * ε * m_max⁻¹) * ‖gradU (x t) i‖ ^ 2 ≤
            ((1 / 2) * ε * (m i)⁻¹) * ‖gradU (x t) i‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hm_inv_ge (by positivity)) (sq_nonneg _)
        have hcoef_v : ((1 / 2) * ε * (m i)⁻¹ * c_max ^ 2) * ‖v t i‖ ^ 2 ≤
            (c_min / 4) * ‖v t i‖ ^ 2 := by
          have h1 : (1 / 2) * ε * (m i)⁻¹ * c_max ^ 2 ≤ (1 / 2) * ε * m_min⁻¹ * c_max ^ 2 :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hm_inv_le (by positivity)) (sq_nonneg _)
          exact mul_le_mul_of_nonneg_right (h1.trans hε_le2) (sq_nonneg _)
        have hcs_mul : ε * (m i)⁻¹ * (-(c i * ⟪gradU (x t) i, v t i⟫_ℝ)) ≤
            ε * (m i)⁻¹ * (c_max * (‖gradU (x t) i‖ * ‖v t i‖)) :=
          mul_le_mul_of_nonneg_left hcs (by positivity)
        linarith
      rw [Finset.mul_sum]
      calc ∑ i : ι, ε * ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ
          ≤ ∑ i : ι, ((c_min / 4) * ‖v t i‖ ^ 2 -
              ((1 / 2) * ε * m_max⁻¹) * ‖gradU (x t) i‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ hpoint i
        _ = (c_min / 4) * S_v - ((1 / 2) * ε * m_max⁻¹) * S_g := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hΨ_sq : (Ψ t) ^ 2 ≤ 2 * N_card ^ 2 * (S_v + S_g) := by
      have h1 : (Ψ t) ^ 2 ≤ 2 * (Real.sqrt S_v) ^ 2 + 2 * (∑ i : ι, ‖gradU (x t) i‖) ^ 2 := by
        dsimp only [Ψ, S_v]
        linarith [sq_nonneg (Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) - ∑ i : ι, ‖gradU (x t) i‖)]
      have h2 : (∑ i : ι, ‖gradU (x t) i‖) ^ 2 ≤ N_card ^ 2 * S_g := by
        calc (∑ i : ι, ‖gradU (x t) i‖) ^ 2
            ≤ (N_card * Real.sqrt S_g) ^ 2 :=
              pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ norm_nonneg _) hsum_g 2
          _ = N_card ^ 2 * S_g := by rw [mul_pow, Real.sq_sqrt hSg_nonneg]
      have h3 : (Real.sqrt S_v) ^ 2 ≤ N_card ^ 2 * S_v := by
        rw [Real.sq_sqrt hSv_nonneg]
        have hN1 : 1 ≤ N_card ^ 2 := by
          dsimp only [N_card]
          have h0 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
          have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) + 1 := by linarith
          calc (1 : ℝ) = 1 ^ 2 := by norm_num
            _ ≤ ((Fintype.card ι : ℝ) + 1) ^ 2 := pow_le_pow_left₀ zero_le_one h1 2
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hN1 hSv_nonneg
      linarith
    have hC0_v : C_0 * S_v ≤ (c_min / 2) * S_v :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hSv_nonneg
    have hC0_g : C_0 * S_g ≤ ((1 / 2) * ε * m_max⁻¹) * S_g :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hSg_nonneg
    have hC1_Ψ : C_1 * (Ψ t) ^ 2 ≤ C_0 * (S_v + S_g) := by
      dsimp only [C_1]
      have hdiv := (div_le_iff₀' (by positivity : 0 < 2 * N_card ^ 2)).mpr hΨ_sq
      calc (C_0 / (2 * N_card ^ 2)) * (Ψ t) ^ 2
          = C_0 * ((Ψ t) ^ 2 / (2 * N_card ^ 2)) := by ring
        _ ≤ C_0 * (S_v + S_g) := mul_le_mul_of_nonneg_left hdiv hC_0_pos.le
    have hsplit : ε * ∑ i : ι, (⟪g'_fn t i, v t i⟫_ℝ +
          ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ) =
        ε * (∑ i : ι, ⟪g'_fn t i, v t i⟫_ℝ) +
        ε * ∑ i : ι, ⟪gradU (x t) i, (m i)⁻¹ • (-c i • v t i - gradU (x t) i)⟫_ℝ := by
      rw [Finset.sum_add_distrib, mul_add]
    have hterm2' : ε * (∑ i : ι, ⟪g'_fn t i, v t i⟫_ℝ) ≤ (c_min / 4) * S_v := by
      have hm1 := mul_le_mul_of_nonneg_left hterm2 hε_pos.le
      have hm2 := mul_le_mul_of_nonneg_right hε_le1 hSv_nonneg
      linarith
    linarith
  have hH_anti : AntitoneOn H (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (fun t ht ↦ (hH_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hH_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht0 : 0 ≤ t := interior_subset ht
        rw [(hH_deriv t ht0).deriv]
        have hpos : 0 ≤ C_1 * (Ψ t) ^ 2 := mul_nonneg hC_1_pos.le (sq_nonneg _)
        linarith [hH'_le t ht0])
  have hB_G_ex : ∀ i : ι, ∃ B > 0, ∀ y ∈ K, |‖gradU y i‖| ≤ B := fun i ↦
    exists_pos_abs_le_of_isCompact hK (continuous_norm.comp_continuousOn (hgrad_cont i))
  choose B_G_i hB_G_i_pos hB_G_i using hB_G_ex
  have hcross_lim : Tendsto (fun t ↦ ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ) atTop (𝓝 0) := by
    let B_sum : ℝ := ∑ i : ι, B_G_i i
    have hsqrt_zero : Tendsto (fun t ↦ B_sum * Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t ↦ Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2)) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.sqrt_zero] using
          (Real.continuous_sqrt.tendsto 0).comp hu_lim
      simpa using h1.const_mul B_sum
    refine squeeze_zero_norm' ?_ hsqrt_zero
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [Real.norm_eq_abs]
    calc |∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ|
        ≤ ∑ i : ι, |⟪gradU (x t) i, v t i⟫_ℝ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : ι, B_G_i i * Real.sqrt (∑ j : ι, ‖v t j‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ (abs_real_inner_le_norm _ _).trans
            (mul_le_mul ((le_abs_self _).trans (hB_G_i i (x t) (hxK t ht)))
              (norm_le_sqrt_sum_sq (v t) i) (norm_nonneg _) (hB_G_i_pos i).le)
      _ = B_sum * Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) := by dsimp only [B_sum]; rw [← Finset.sum_mul]
  have hH_lim : Tendsto H atTop (𝓝 0) := by
    have h1 : Tendsto (fun t ↦ E_fun t - U x_e) atTop (𝓝 0) := by
      simpa only [E_fun, sub_self] using hE_lim.sub_const (U x_e)
    have h2 : Tendsto (fun t ↦ ε * ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ) atTop (𝓝 0) := by
      simpa using hcross_lim.const_mul ε
    simpa [H] using h1.add h2
  have hH_nonneg : ∀ t ≥ 0, 0 ≤ H t := fun t ht ↦
    le_of_tendsto hH_lim ((eventually_ge_atTop t).mono fun s hs ↦ hH_anti ht (ht.trans hs) hs)
  by_cases hH_pos : ∀ t ≥ 0, 0 < H t
  · have h1mθ_pos : 0 < 1 - θ := by linarith
    let C_2 : ℝ := 2 * (C_L + (m_max + ε + 1) ^ (1 - θ))
    have hC_2_pos : 0 < C_2 := by positivity
    have hH_rpow_le : ∀ t ≥ 0, dist (x t) x_e < r_L → Ψ t ≤ 1 →
        (H t) ^ (1 - θ) ≤ C_2 * Ψ t := fun t ht hdist hΨ_le1 ↦ by
      have hU_rpow : |U (x t) - U x_e| ^ (1 - θ) ≤ C_L * Ψ t := by
        calc |U (x t) - U x_e| ^ (1 - θ)
            ≤ C_L * ‖fderiv ℝ U (x t)‖ := hLoj (x t) hdist
          _ ≤ C_L * (∑ i : ι, ‖gradU (x t) i‖) := mul_le_mul_of_nonneg_left
              (opNorm_fderiv_le_sum_norm_grad (hU_fderiv (x t) (hKV (hxK t ht)))) hC_L_pos.le
          _ ≤ C_L * Ψ t := mul_le_mul_of_nonneg_left
              (by dsimp only [Ψ]; linarith [Real.sqrt_nonneg (∑ i : ι, ‖v t i‖ ^ 2)]) hC_L_pos.le
      have hK_cross : (1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2 +
          ε * ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ ≤ (m_max + ε + 1) * (Ψ t) ^ 2 := by
        have hK_bd : (1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2 ≤ m_max * (Ψ t) ^ 2 := by
          have h1 : ∑ i : ι, m i * ‖v t i‖ ^ 2 ≤ m_max * ∑ i : ι, ‖v t i‖ ^ 2 := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (hm_le_max i) (sq_nonneg _)
          have h2 : ∑ i : ι, ‖v t i‖ ^ 2 ≤ (Ψ t) ^ 2 := by
            have hsqrt_le : Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) ≤ Ψ t := by
              dsimp only [Ψ]
              linarith [Finset.sum_nonneg
                fun i (_ : i ∈ Finset.univ) ↦ norm_nonneg (gradU (x t) i)]
            calc ∑ i : ι, ‖v t i‖ ^ 2
                = (Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2)) ^ 2 :=
                  (Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)).symm
              _ ≤ (Ψ t) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le 2
          have h3 := mul_le_mul_of_nonneg_left h2 hm_max_pos.le
          have h4 : 0 ≤ ∑ i : ι, m i * ‖v t i‖ ^ 2 :=
            Finset.sum_nonneg fun i _ ↦ mul_nonneg (hm i).le (sq_nonneg _)
          linarith
        have hcross_bd : ε * ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ ≤ ε * (Ψ t) ^ 2 := by
          refine mul_le_mul_of_nonneg_left ?_ hε_pos.le
          have h1 : ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ ≤
              (∑ i : ι, ‖gradU (x t) i‖) * Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) := by
            calc ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ
                ≤ ∑ i : ι, ‖gradU (x t) i‖ * ‖v t i‖ :=
                  Finset.sum_le_sum fun i _ ↦ le_trans (le_abs_self _) (abs_real_inner_le_norm _ _)
              _ ≤ ∑ i : ι, ‖gradU (x t) i‖ * Real.sqrt (∑ j : ι, ‖v t j‖ ^ 2) :=
                  Finset.sum_le_sum fun i _ ↦
                    mul_le_mul_of_nonneg_left (norm_le_sqrt_sum_sq (v t) i) (norm_nonneg _)
              _ = (∑ i : ι, ‖gradU (x t) i‖) * Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) := by
                  rw [← Finset.sum_mul]
          have h2 :
              (∑ i : ι, ‖gradU (x t) i‖) * Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) ≤ (Ψ t) ^ 2 := by
            have hab : 0 ≤ Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2) * ∑ i : ι, ‖gradU (x t) i‖ :=
              mul_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)
            dsimp only [Ψ]
            linarith [sq_nonneg (Real.sqrt (∑ i : ι, ‖v t i‖ ^ 2)),
              sq_nonneg (∑ i : ι, ‖gradU (x t) i‖)]
          exact h1.trans h2
        linarith [sq_nonneg (Ψ t)]
      have hHt_le : H t ≤ |U (x t) - U x_e| + (m_max + ε + 1) * (Ψ t) ^ 2 := by
        rw [show H t = (U (x t) - U x_e) + ((1 / 2) * ∑ i : ι, m i * ‖v t i‖ ^ 2 +
          ε * ∑ i : ι, ⟪gradU (x t) i, v t i⟫_ℝ) by dsimp only [H, E_fun]; ring]
        exact add_le_add (le_abs_self _) hK_cross
      have hrpow_sub := rpow_add_le_two_mul_add_rpow
        (a := |U (x t) - U x_e|) (b := (m_max + ε + 1) * (Ψ t) ^ 2) (θ := 1 - θ)
        (abs_nonneg _) (mul_nonneg (by positivity) (sq_nonneg _)) ⟨by linarith, by linarith⟩
      have hΨ_sq_rpow : ((m_max + ε + 1) * (Ψ t) ^ 2) ^ (1 - θ) ≤
          (m_max + ε + 1) ^ (1 - θ) * Ψ t := by
        rw [Real.mul_rpow (by positivity) (sq_nonneg (Ψ t))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hΨ_sq_le1 : (Ψ t) ^ 2 ≤ 1 := by
          simpa only [one_pow] using pow_le_pow_left₀ (hΨ_nonneg t) hΨ_le1 2
        have h1 := rpow_le_sqrt_of_le_one (s := (Ψ t) ^ 2) (θ := 1 - θ)
          (sq_nonneg (Ψ t)) hΨ_sq_le1 (by linarith)
        rwa [Real.sqrt_sq (hΨ_nonneg t)] at h1
      calc (H t) ^ (1 - θ)
          ≤ (|U (x t) - U x_e| + (m_max + ε + 1) * (Ψ t) ^ 2) ^ (1 - θ) :=
            Real.rpow_le_rpow (hH_nonneg t ht) hHt_le h1mθ_pos.le
        _ ≤ 2 * (|U (x t) - U x_e| ^ (1 - θ) +
            ((m_max + ε + 1) * (Ψ t) ^ 2) ^ (1 - θ)) := hrpow_sub
        _ ≤ 2 * (C_L * Ψ t + (m_max + ε + 1) ^ (1 - θ) * Ψ t) :=
            mul_le_mul_of_nonneg_left (add_le_add hU_rpow hΨ_sq_rpow) zero_le_two
        _ = C_2 * Ψ t := by dsimp only [C_2]; ring
    let c_L : ℝ := θ * C_1 / C_2
    have hc_L_pos : 0 < c_L := by positivity
    have hHθ_deriv : ∀ t ≥ 0, HasDerivAt (fun s ↦ (H s) ^ θ)
        (θ * (H t) ^ (θ - 1) * H' t) t := fun t ht ↦
      ((hH_deriv t ht).rpow_const (Or.inl (hH_pos t ht).ne')).congr_deriv (by ring)
    have hHθ_le : ∀ t ≥ 0, dist (x t) x_e < r_L → Ψ t ≤ 1 →
        θ * (H t) ^ (θ - 1) * H' t ≤ -c_L * Ψ t := fun t ht hdist hΨ_le1 ↦ by
      have hHt_pos : 0 < H t := hH_pos t ht
      have hrpow_inv : (H t) ^ (θ - 1) = ((H t) ^ (1 - θ))⁻¹ := by
        rw [show θ - 1 = -(1 - θ) by ring, Real.rpow_neg hHt_pos.le]
      have h2 : θ * (H t) ^ (θ - 1) * (C_1 * (Ψ t) ^ 2) ≤ θ * (H t) ^ (θ - 1) * (-H' t) :=
        mul_le_mul_of_nonneg_left (by linarith [hH'_le t ht]) (by positivity)
      have h3 : c_L * Ψ t ≤ θ * (H t) ^ (θ - 1) * (C_1 * (Ψ t) ^ 2) := by
        by_cases hΨ0 : Ψ t = 0
        · simp [hΨ0]
        · have hΨ_pos : 0 < Ψ t := (hΨ_nonneg t).lt_of_ne' hΨ0
          have hinv_ge : (C_2 * Ψ t)⁻¹ ≤ ((H t) ^ (1 - θ))⁻¹ :=
            inv_anti₀ (Real.rpow_pos_of_pos hHt_pos _) (hH_rpow_le t ht hdist hΨ_le1)
          rw [hrpow_inv]
          calc c_L * Ψ t = θ * (C_2 * Ψ t)⁻¹ * (C_1 * (Ψ t) ^ 2) := by
                dsimp only [c_L]; field_simp [hC_2_pos.ne', hΨ_pos.ne']
            _ ≤ θ * ((H t) ^ (1 - θ))⁻¹ * (C_1 * (Ψ t) ^ 2) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hinv_ge hθ_pos.le) (by positivity)
      linarith
    have hδ_g_ex : ∃ δ_g > 0, ∀ y ∈ K, dist y x_e < δ_g →
        ∑ i : ι, ‖gradU y i‖ ≤ 1 / 2 := by
      have hcont_sum : ContinuousAt (fun y ↦ ∑ i : ι, ‖gradU y i‖) x_e :=
        continuousAt_sum fun i _ ↦ (hgrad_cont_at x_e hx_e_K i).norm
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_sum (1 / 2) (by norm_num)
      refine ⟨δ, hδ_pos, fun y _ hyd ↦ ?_⟩
      have hd := hδ hyd
      rw [Real.dist_eq, show ∑ i : ι, ‖gradU x_e i‖ = 0 by simp [hgrad_zero], sub_zero,
        abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ norm_nonneg _)] at hd
      exact hd.le
    obtain ⟨δ_g1, hδ_g1_pos, hδ_g1⟩ := hδ_g_ex
    have htrap_ball : ∀ r > 0, ∃ T ≥ 0, ∀ t ≥ T, dist (x t) x_e < r := by
      intro r hr_pos
      let r₁ : ℝ := min (min (r / 2) (r_L / 2)) (δ_g1 / 2)
      have hr₁_pos : 0 < r₁ := lt_min (lt_min (half_pos hr_pos) (half_pos hr_L_pos))
        (half_pos hδ_g1_pos)
      have hr₁_lt_r : r₁ < r :=
        ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hr_pos)
      have hr₁_lt_rL : r₁ < r_L :=
        ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hr_L_pos)
      have hr₁_lt_δg : r₁ < δ_g1 := (min_le_right _ _).trans_lt (half_lt_self hδ_g1_pos)
      obtain ⟨T_u, hT_u⟩ := Metric.tendsto_atTop.mp hu_lim (1 / 4) (by norm_num)
      have hHθ_lim : Tendsto (fun t ↦ (H t) ^ θ) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Real.zero_rpow hθ_pos.ne'] using
          (Real.continuousAt_rpow_const 0 θ (Or.inr hθ_pos.le)).tendsto.comp hH_lim
      obtain ⟨T_H, hT_H⟩ := Metric.tendsto_atTop.mp hHθ_lim
        (c_L * (r₁ / 2)) (by positivity)
      let T₀ : ℝ := max 0 (max T_u T_H)
      have hT₀_nonneg : 0 ≤ T₀ := le_max_left _ _
      obtain ⟨t₀, ht₀_ge, hxt₀⟩ := hcluster (r₁ / 2) (half_pos hr₁_pos) T₀
      have ht₀_0 : 0 ≤ t₀ := hT₀_nonneg.trans ht₀_ge
      have ht₀_Tu : T_u ≤ t₀ := ((le_max_left T_u T_H).trans (le_max_right 0 _)).trans ht₀_ge
      have ht₀_TH : T_H ≤ t₀ := ((le_max_right T_u T_H).trans (le_max_right 0 _)).trans ht₀_ge
      refine ⟨t₀, ht₀_0, fun t ht ↦ ?_⟩
      suffices h_all : ∀ s ≥ t₀, dist (x s) x_e < r₁ from (h_all t ht).trans hr₁_lt_r
      intro s hs
      by_contra hnot_lt
      let A : Set ℝ := {τ : ℝ | t₀ ≤ τ ∧ r₁ ≤ dist (x τ) x_e}
      have hA_ne : A.Nonempty := ⟨s, hs, not_lt.mp hnot_lt⟩
      have hA_bdd : BddBelow A := ⟨t₀, fun τ hτ ↦ hτ.1⟩
      let t_star : ℝ := sInf A
      have ht_star_ge : t₀ ≤ t_star := le_csInf hA_ne fun τ hτ ↦ hτ.1
      have ht_star_0 : 0 ≤ t_star := ht₀_0.trans ht_star_ge
      have hcont_dist : ContinuousAt (fun τ ↦ dist (x τ) x_e) t_star :=
        ((continuousAt_pi.mpr fun i ↦ (hdx t_star ht_star_0 i).continuousAt).dist
          continuousAt_const)
      have hdist_ge : r₁ ≤ dist (x t_star) x_e := by
        by_contra hlt
        push Not at hlt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_dist
          (r₁ - dist (x t_star) x_e) (sub_pos.mpr hlt)
        obtain ⟨τ, hτA, hτ_lt⟩ := exists_lt_of_csInf_lt hA_ne (lt_add_of_pos_right t_star hδ_pos)
        have hτ_ge : t_star ≤ τ := csInf_le hA_bdd hτA
        have hτ_dist : dist τ t_star < δ := by
          rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hτ_ge)]
          linarith
        have h1 := hδ hτ_dist
        rw [Real.dist_eq] at h1
        linarith [(abs_lt.mp h1).2, hτA.2]
      have ht_star_gt : t₀ < t_star := by
        refine lt_of_le_of_ne ht_star_ge ?_
        intro h_eq
        rw [← h_eq] at hdist_ge
        linarith [hr₁_pos]
      have hdist_le : dist (x t_star) x_e ≤ r₁ := by
        by_contra hgt
        push Not at hgt
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont_dist
          (dist (x t_star) x_e - r₁) (sub_pos.mpr hgt)
        let τ : ℝ := max t₀ (t_star - δ / 2)
        have hτ_lt : τ < t_star := max_lt ht_star_gt (by linarith)
        have hτ_dist : dist τ t_star < δ := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hτ_lt)]
          have : t_star - δ / 2 ≤ τ := le_max_right _ _
          linarith
        have h1 := hδ hτ_dist
        rw [Real.dist_eq] at h1
        have hτA : τ ∈ A := ⟨le_max_left _ _, by linarith [(abs_lt.mp h1).1]⟩
        exact not_lt_of_ge (csInf_le hA_bdd hτA) hτ_lt
      have hIcc_le : ∀ τ ∈ Set.Icc t₀ t_star, dist (x τ) x_e ≤ r₁ := fun τ hτ ↦ by
        rcases eq_or_lt_of_le hτ.2 with rfl | hlt
        · exact hdist_le
        · by_contra hnot
          exact not_lt_of_ge (csInf_le hA_bdd ⟨hτ.1, (not_le.mp hnot).le⟩) hlt
      have hΨ_le1_on : ∀ τ ∈ Set.Icc t₀ t_star, Ψ τ ≤ 1 := fun τ hτ ↦ by
        have hτ0 : 0 ≤ τ := ht₀_0.trans hτ.1
        have hgrad_half : ∑ i : ι, ‖gradU (x τ) i‖ ≤ 1 / 2 :=
          hδ_g1 (x τ) (hxK τ hτ0) ((hIcc_le τ hτ).trans_lt hr₁_lt_δg)
        have hv_half : Real.sqrt (∑ i : ι, ‖v τ i‖ ^ 2) ≤ 1 / 2 := by
          have hu_lt := hT_u τ (ht₀_Tu.trans hτ.1)
          rw [Real.dist_eq, sub_zero,
            abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)] at hu_lt
          calc Real.sqrt (∑ i : ι, ‖v τ i‖ ^ 2)
              ≤ Real.sqrt ((1 / 2 : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by linarith [hu_lt.le])
            _ = 1 / 2 := Real.sqrt_sq (by norm_num)
        dsimp only [Ψ]; linarith
      have hint_Ψ_mul : c_L * ∫ τ in t₀..t_star, Ψ τ ≤ (H t₀) ^ θ - (H t_star) ^ θ :=
        integral_le_of_hasDerivAt_le_neg_mul ht_star_ge
          (hΨ_cont.mono fun τ hτ ↦ ht₀_0.trans hτ.1)
          (fun τ hτ ↦ hHθ_deriv τ (ht₀_0.trans hτ.1))
          (fun τ hτ ↦ hHθ_le τ (ht₀_0.trans hτ.1)
            ((hIcc_le τ hτ).trans_lt hr₁_lt_rL) (hΨ_le1_on τ hτ))
      have hHθ_t₀ : (H t₀) ^ θ < c_L * (r₁ / 2) := by
        have h1 := hT_H t₀ ht₀_TH
        rwa [Real.dist_eq, sub_zero,
          abs_of_pos (Real.rpow_pos_of_pos (hH_pos t₀ ht₀_0) θ)] at h1
      have hint_lt : ∫ τ in t₀..t_star, Ψ τ < r₁ / 2 := by
        have hHθ_star_pos : 0 < (H t_star) ^ θ :=
          Real.rpow_pos_of_pos (hH_pos t_star ht_star_0) θ
        have hmul_lt : c_L * ∫ τ in t₀..t_star, Ψ τ < c_L * (r₁ / 2) := by linarith
        exact lt_of_mul_lt_mul_left hmul_lt hc_L_pos.le
      have hdist_xt_xt0 : dist (x t_star) (x t₀) ≤ ∫ τ in t₀..t_star, Ψ τ := by
        rw [dist_pi_le_iff
          (intervalIntegral.integral_nonneg ht_star_ge fun τ _ ↦ hΨ_nonneg τ)]
        intro i
        rw [dist_eq_norm]
        refine norm_sub_le_integral_of_hasDerivAt ht_star_ge
          (hΨ_cont.mono fun τ hτ ↦ ht₀_0.trans hτ.1)
          (fun τ hτ ↦ hdx τ (ht₀_0.trans hτ.1) i)
          (fun τ _ ↦ by
            have h1 := norm_le_sqrt_sum_sq (v τ) i
            have h2 : 0 ≤ ∑ j : ι, ‖gradU (x τ) j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
            dsimp only [Ψ]; linarith)
      have htri : dist (x t_star) x_e < r₁ := by
        calc dist (x t_star) x_e
            ≤ dist (x t_star) (x t₀) + dist (x t₀) x_e := dist_triangle _ _ _
          _ < r₁ / 2 + r₁ / 2 := add_lt_add (hdist_xt_xt0.trans_lt hint_lt) hxt₀
          _ = r₁ := add_halves r₁
      exact not_lt_of_ge hdist_ge htri
    refine ⟨x_e, hx_e_K, hgrad_zero, Metric.tendsto_atTop.mpr fun r hr ↦ ?_, hv_lim⟩
    obtain ⟨T, _, hT⟩ := htrap_ball r hr
    exact ⟨T, hT⟩
  · push Not at hH_pos
    obtain ⟨t₁, ht₁, hHt₁⟩ := hH_pos
    have hH_zero : ∀ t ≥ t₁, H t = 0 := fun t ht ↦
      le_antisymm ((hH_anti ht₁ (ht₁.trans ht) ht).trans hHt₁) (hH_nonneg t (ht₁.trans ht))
    have hv_zero : ∀ t ≥ t₁ + 1, v t = 0 := fun t ht ↦ by
      have ht0 : 0 ≤ t := by linarith
      have hH_const : HasDerivAt H 0 t :=
        (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
          (Filter.mem_of_superset (Ioi_mem_nhds (by linarith : t₁ < t))
            fun s hs ↦ hH_zero s (le_of_lt hs))
      have hH'0 : H' t = 0 := (hH_deriv t ht0).unique hH_const
      have hΨ0 : Ψ t = 0 := by
        have h1 : C_1 * (Ψ t) ^ 2 ≤ 0 := by linarith [hH'_le t ht0]
        have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hC_1_pos).le
        rw [inv_mul_cancel_left₀ hC_1_pos.ne', mul_zero] at h2
        exact sq_eq_zero_iff.mp (le_antisymm h2 (sq_nonneg _))
      ext i : 1
      rw [Pi.zero_apply, ← norm_eq_zero]
      have hsqrt0 : Real.sqrt (∑ j : ι, ‖v t j‖ ^ 2) = 0 := by
        have hsum_nn : 0 ≤ ∑ j : ι, ‖gradU (x t) j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
        dsimp only [Ψ] at hΨ0
        linarith [Real.sqrt_nonneg (∑ j : ι, ‖v t j‖ ^ 2)]
      exact le_antisymm ((norm_le_sqrt_sum_sq (v t) i).trans (le_of_eq hsqrt0)) (norm_nonneg _)
    have hx_const : ∀ t ≥ t₁ + 1, x t = x (t₁ + 1) := fun t ht ↦ by
      ext i : 1
      rw [← sub_eq_zero, ← norm_eq_zero]
      have hbd := norm_sub_le_integral_of_hasDerivAt (w := fun _ ↦ 0) ht continuousOn_const
        (fun s hs ↦ hdx s (by linarith [hs.1]) i)
        (fun s hs ↦ by rw [hv_zero s hs.1, Pi.zero_apply, norm_zero])
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_zero] at hbd
      exact le_antisymm hbd (norm_nonneg _)
    have hx_eq : x (t₁ + 1) = x_e := by
      by_contra hne
      obtain ⟨t, ht, hlt⟩ := hcluster (dist (x (t₁ + 1)) x_e) (dist_pos.mpr hne) (t₁ + 1)
      rw [hx_const t ht] at hlt
      exact lt_irrefl _ hlt
    refine ⟨x_e, hx_e_K, hgrad_zero, tendsto_const_nhds.congr' ?_, hv_lim⟩
    filter_upwards [eventually_ge_atTop (t₁ + 1)] with t ht
    rw [hx_const t ht, hx_eq]

/-! ### Witness and Sharpness Examples -/

private lemma hasFDerivAt_half_sq_fin1 (y : Fin 1 → ℝ) :
    HasFDerivAt (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (z 0) ^ 2)
      (∑ i : Fin 1, (innerSL ℝ (y i)).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i)) y := by
  have hproj : HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt
  have hsq : HasFDerivAt (fun z : Fin 1 → ℝ ↦ (1 / 2 : ℝ) * (z 0) ^ 2)
      ((y 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) y := by
    have hd : HasDerivAt (fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) (y 0) (y 0) :=
      ((hasDerivAt_pow 2 (y 0)).const_mul (1 / 2 : ℝ)).congr_deriv (by norm_num; ring)
    exact show HasFDerivAt ((fun r : ℝ ↦ (1 / 2 : ℝ) * r ^ 2) ∘ fun z : Fin 1 → ℝ ↦ z 0) _ y from
      hd.comp_hasFDerivAt y hproj
  refine hsq.congr_fderiv ?_
  ext δ; simp; ring

/-- **Critically damped quadratic witness** instantiating
`ODE.haraux_jendoubi_second_order_convergence` on $\mathrm{Fin}\,1 \to \mathbb{R}$ with
$m \equiv 1$, $c \equiv 2$, $U(y) = \frac{1}{2} y_0^2$, $\nabla U(y) = y$, $V = \mathrm{univ}$,
$K = \overline{B}(0, 2)$, $x(t)_0 = (1 + t)e^{-t}$, and $v(t)_0 = -t e^{-t}$: the theorem yields
convergence $x(t) \to 0$ and $v(t) \to 0$. -/
theorem haraux_jendoubi_quadratic_witness :
    let x : ℝ → (Fin 1 → ℝ) := fun t _ ↦ (1 + t) * Real.exp (-t)
    let v : ℝ → (Fin 1 → ℝ) := fun t _ ↦ -t * Real.exp (-t)
    (∀ t ≥ 0, x t ∈ Metric.closedBall (0 : Fin 1 → ℝ) 2) ∧
      Tendsto x atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  intro x v
  let U : (Fin 1 → ℝ) → ℝ := fun y ↦ (1 / 2 : ℝ) * (y 0) ^ 2
  have hU_ana : AnalyticOnNhd ℝ U Set.univ := fun y _ ↦
    analyticAt_const.mul
      (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt y).pow 2)
  have hxK : ∀ t ≥ 0, x t ∈ Metric.closedBall (0 : Fin 1 → ℝ) 2 := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro _
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)]
    have hle : (1 + t) * Real.exp (-t) ≤ 1 := by
      calc (1 + t) * Real.exp (-t) ≤ Real.exp t * Real.exp (-t) :=
            mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp t]) (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    linarith
  have hdx : ∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ x s i) (v t i) t := fun t _ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := (hasDerivAt_id' t).const_add 1
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [v]; ring
  have hdv : ∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ v s i)
      ((1 : ℝ)⁻¹ • (-(2 : ℝ) • v t i - x t i)) t := fun t _ _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) t := hasDerivAt_neg t
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa only [mul_neg, mul_one] using (hasDerivAt_neg t).exp
    refine (h1.fun_mul h2).congr_deriv ?_
    dsimp only [x, v]; simp only [smul_eq_mul, inv_one, one_mul]; ring
  obtain ⟨x_e, _, hx_e_zero, hx_lim, hv_lim⟩ := haraux_jendoubi_second_order_convergence
    (m := fun _ ↦ 1) (c := fun _ ↦ 2) (U := U) (gradU := id)
    (V := Set.univ) (K := Metric.closedBall (0 : Fin 1 → ℝ) 2)
    (fun _ ↦ zero_lt_one) (fun _ ↦ zero_lt_two)
    isOpen_univ (isCompact_closedBall 0 2) (Set.subset_univ _)
    hU_ana (fun y _ ↦ hasFDerivAt_half_sq_fin1 y) hxK hdx hdv
  rw [id_eq] at hx_e_zero; subst hx_e_zero
  exact ⟨hxK, hx_lim, hv_lim⟩

/-- **Sharpness counterexample**: compact confinement $x(t) \in K$ cannot be dropped from
`ODE.haraux_jendoubi_second_order_convergence`, even for a globally real-analytic potential with
strictly positive masses and damping. On $\mathrm{Fin}\,1 \to \mathbb{R}$ with $m \equiv 1$,
$c \equiv 1$, $U(y) = -y_0$, and $\nabla U(y) \equiv -1$, the terminal-velocity trajectory
$x(t)_0 = t$, $v(t)_0 = 1$ solves $\dot{x} = v$, $\dot{v} = -v - (-1) = 0$ on $[0, \infty)$, yet
$x(t)$ fails to converge as $t \to \infty$. -/
theorem haraux_jendoubi_unbounded_potential_not_convergent :
    let U : (Fin 1 → ℝ) → ℝ := fun y ↦ -y 0
    let gradU : (Fin 1 → ℝ) → (Fin 1 → ℝ) := fun _ _ ↦ -1
    let x : ℝ → (Fin 1 → ℝ) := fun t _ ↦ t
    let v : ℝ → (Fin 1 → ℝ) := fun _ _ ↦ 1
    AnalyticOnNhd ℝ U Set.univ ∧
    (∀ y ∈ (Set.univ : Set (Fin 1 → ℝ)),
      HasFDerivAt U
        (∑ i : Fin 1, (innerSL ℝ (gradU y i)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) i)) y) ∧
    (∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ x s i) (v t i) t) ∧
    (∀ t ≥ 0, ∀ i : Fin 1, HasDerivAt (fun s ↦ v s i)
      ((1 : ℝ)⁻¹ • (-(1 : ℝ) • v t i - gradU (x t) i)) t) ∧
    ¬ ∃ x_e, Tendsto x atTop (𝓝 x_e) := by
  intro U gradU x v
  refine ⟨?_, ?_, fun t _ _ ↦ hasDerivAt_id t, ?_, ?_⟩
  · intro y _
    exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0).analyticAt y).neg
  · intro y _
    refine ((ContinuousLinearMap.proj (R := ℝ)
      (φ := fun _ : Fin 1 ↦ ℝ) 0).hasFDerivAt.neg).congr_fderiv ?_
    ext δ; simp [gradU]
  · intro t _ _
    refine (hasDerivAt_const t (1 : ℝ)).congr_deriv ?_
    dsimp only [v, gradU]; simp
  · rintro ⟨x_e, hlim⟩
    have h0 : Tendsto (fun t : ℝ ↦ t) atTop (𝓝 (x_e 0)) := by
      simpa only [Function.comp_def, x] using
        (continuous_apply (0 : Fin 1)).continuousAt.tendsto.comp hlim
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp h0 1 one_pos
    let t : ℝ := max T (|x_e 0| + 2)
    have ht_dist := hT t (le_max_left _ _)
    rw [Real.dist_eq] at ht_dist
    linarith [le_max_right T (|x_e 0| + 2), le_abs_self (x_e 0), (abs_lt.mp ht_dist).2]

end HarauxJendoubi

end ODE
