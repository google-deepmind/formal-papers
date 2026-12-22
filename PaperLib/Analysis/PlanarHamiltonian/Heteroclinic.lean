/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.PlanarHamiltonian.Quadrature

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Divergent Quadrature Time and Heteroclinic Orbits

Divergence criteria for the quadrature time integral at degenerate turning points, half-orbit
inversion on `[0, ∞)`, odd-symmetric heteroclinic orbits connecting `-c` to `c`, and
unconditional phase-shift uniqueness (without assuming `Q` is Lipschitz) for scalar conservative
Newton equations `w'' = Q (w)` with even potential `U` satisfying `HasDerivAt U (-2 * Q x) x`.

## Main declarations

* `ODE.tendsto_quadratureTime_atTop_of_le_sq`, `ODE.tendsto_quadratureTime_atTop_of_abs_le`:
  divergence of `quadratureTime U E a` as `x → c⁻` under quadratic potential or linear force bounds.
* `ODE.quadratureInvInf`, `ODE.quadratureInvInf_quadratureTime`, `ODE.quadratureInvInf_zero`,
  `ODE.quadratureTime_quadratureInvInf`, `ODE.quadratureInvInf_mem_Ico`,
  `ODE.strictMonoOn_quadratureInvInf`, `ODE.continuousOn_quadratureInvInf`,
  `ODE.tendsto_quadratureInvInf_atTop`: inverse of `quadratureTime U E a` on `Ico a c`.
* `ODE.heteroclinicSol`, `ODE.heteroclinicSol_zero`, `ODE.heteroclinicSol_neg`,
  `ODE.heteroclinicSol_mem_Ioo`, `ODE.strictMono_heteroclinicSol`,
  `ODE.continuous_heteroclinicSol`, `ODE.tendsto_heteroclinicSol_atTop`,
  `ODE.tendsto_heteroclinicSol_atBot`, `ODE.quadratureTime_heteroclinicSol`,
  `ODE.heteroclinicSol_quadratureTime`, `ODE.heteroclinicSol_hasDerivAt`,
  `ODE.heteroclinicSol_unique_shift_of_pos`, `ODE.heteroclinicSol_unique_shift`.
* Witness: `ODE.doubleWellKink_heteroclinic_witness`.

## References

* Daria Bolbot, Dimitrios Mitsotakis, Athanasios E. Tzavaras, *Dispersive shocks in
  diffusive-dispersive approximations of elasticity and quantum-hydrodynamics*, arXiv:2301.00197
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace ODE

/-! ### Private calculus and phase-plane helpers -/

private lemma hasDerivAt_comp_neg {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' (-t)) :
    HasDerivAt (fun u ↦ f (-u)) (-f') t := by
  have h1 := h.comp t (hasDerivAt_neg t); rwa [show f' * (-1) = -f' by ring] at h1

private lemma hasDerivAt_comp_const_sub {f : ℝ → ℝ} {f' c t : ℝ} (h : HasDerivAt f f' (c - t)) :
    HasDerivAt (fun u ↦ f (c - u)) (-f') t := by
  have h1 := h.comp t ((hasDerivAt_const t c).sub (hasDerivAt_id t))
  rwa [show f' * (0 - 1) = -f' by ring] at h1

private lemma hasDerivAt_fun_neg {f : ℝ → ℝ} {f' t : ℝ} (h : HasDerivAt f f' t) :
    HasDerivAt (fun u ↦ -f u) (-f') t := by
  have h1 := (hasDerivAt_neg (f t)).comp t h; rwa [show (-1 : ℝ) * f' = -f' by ring] at h1

private lemma odd_force_of_even_potential {Q U : ℝ → ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) (hUeven : ∀ x, U (-x) = U x) (x : ℝ) : Q (-x) = -Q x := by
  have h1 := hasDerivAt_comp_neg (hU (-x))
  rw [show (fun u ↦ U (-u)) = U from funext hUeven] at h1; linarith [h1.unique (hU x)]

private lemma continuous_of_hasDerivAt_potential {Q U : ℝ → ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) : Continuous U :=
  continuous_iff_continuousAt.mpr fun x ↦ (hU x).continuousAt

private lemma continuousOn_inv_sqrt {U : ℝ → ℝ} {E : ℝ} {s : Set ℝ}
    (hU : Continuous U) (hlt : ∀ x ∈ s, U x < E) :
    ContinuousOn (fun u ↦ (Real.sqrt (E - U u))⁻¹) s :=
  ContinuousOn.inv₀ (continuous_const.sub hU).sqrt.continuousOn fun u hu ↦
    ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hlt u hu)))

private lemma symm_hlt_Ioo {U : ℝ → ℝ} {E b : ℝ} (hUeven : ∀ x, U (-x) = U x)
    (hlt : ∀ x ∈ Ico 0 b, U x < E) : ∀ x ∈ Ioo (-b) b, U x < E := fun x hx ↦ by
  rcases le_or_gt 0 x with h | h
  · exact hlt x ⟨h, hx.2⟩
  · rw [← hUeven]; exact hlt (-x) ⟨by linarith, by linarith [hx.1]⟩

private lemma pos_vel_open_nbhd {U v v' : ℝ → ℝ} {E a b t₀ m : ℝ}
    (hv_cont : Continuous v) (hv'_cont : Continuous v') (hE : ∀ t, (v' t) ^ 2 + U (v t) = E)
    (hlt : ∀ x ∈ Ioo a b, U x < E) (htm : t₀ < m) (hIoo : ∀ u ∈ Ioo t₀ m, 0 < v' u)
    (hvm : v m ∈ Ioo a b) : ∃ η > 0, ∀ u, |u - m| < η → v u ∈ Ioo a b ∧ 0 < v' u := by
  have hnn : 0 ≤ v' m := ge_of_tendsto (hv'_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Filter.eventually_of_mem (Ioo_mem_nhdsLT htm) fun u hu ↦ le_of_lt (hIoo u hu))
  have hpos : 0 < v' m := lt_of_le_of_ne hnn fun h ↦ by
    have := hlt _ hvm; have := hE m; rw [← h] at this; norm_num at this; linarith
  have hopen : IsOpen {s : ℝ | v s ∈ Ioo a b ∧ 0 < v' s} :=
    (isOpen_Ioo.preimage hv_cont).inter (isOpen_Ioi.preimage hv'_cont)
  rcases Metric.isOpen_iff.mp hopen m ⟨hvm, hpos⟩ with ⟨η, hη, hb⟩
  exact ⟨η, hη, fun u hu ↦ hb (by simpa [Metric.mem_ball, Real.dist_eq] using hu)⟩

/-! ### Section 1: Divergence of quadrature time -/

/-- Quadratic upper bound `E - U u ≤ C * (c - u) ^ 2` near `c` forces `quadratureTime U E a` to
diverge to `+∞` as `x → c⁻`. -/
theorem tendsto_quadratureTime_atTop_of_le_sq {U : ℝ → ℝ} {E a c : ℝ}
    (hUcont : Continuous U) (hlt : ∀ x ∈ Ico a c, U x < E)
    (hbound : ∃ C > 0, ∃ x₀ ∈ Ico a c, ∀ u ∈ Ico x₀ c, E - U u ≤ C * (c - u) ^ 2) :
    Tendsto (quadratureTime U E a) (𝓝[<] c) atTop := by
  rcases hbound with ⟨C, hC, x₀, hx₀, hle⟩
  have hcont_sub : ∀ x ∈ Ico a c, ContinuousOn (fun u ↦ (Real.sqrt (E - U u))⁻¹) (Icc a x) :=
    fun x hx ↦ continuousOn_inv_sqrt hUcont fun u hu ↦ hlt u ⟨hu.1, lt_of_le_of_lt hu.2 hx.2⟩
  have hlog_tend : Tendsto (fun x ↦ quadratureTime U E a x₀ +
      (Real.sqrt C)⁻¹ * (Real.log (c - x₀) - Real.log (c - x))) (𝓝[<] c) atTop := by
    have hsub : Tendsto (fun x ↦ c - x) (𝓝[<] c) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by have h := (tendsto_const_nhds (x := c)).sub (tendsto_id (x := 𝓝 c))
            rw [sub_self] at h; exact h.mono_left nhdsWithin_le_nhds)
        (eventually_nhdsWithin_of_forall fun x (hx : x < c) ↦ show 0 < c - x by linarith)
    exact tendsto_atTop_add_const_left _ _
      (Tendsto.const_mul_atTop (inv_pos.mpr (Real.sqrt_pos.mpr hC)) (by
        simpa [sub_eq_add_neg] using tendsto_atTop_add_const_left _ (Real.log (c - x₀))
          (tendsto_neg_atTop_iff.mpr (Real.tendsto_log_nhdsGT_zero.comp hsub))))
  refine tendsto_atTop_mono' _ ?_ hlog_tend
  filter_upwards [Ioo_mem_nhdsLT hx₀.2] with x hx
  have hint1 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a x₀ :=
    (hcont_sub x₀ hx₀).intervalIntegrable_of_Icc hx₀.1
  have hint2 : IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume x₀ x :=
    ((hcont_sub x ⟨le_trans hx₀.1 (le_of_lt hx.1), hx.2⟩).mono
      (Icc_subset_Icc_left hx₀.1)).intervalIntegrable_of_Icc (le_of_lt hx.1)
  have hci : IntervalIntegrable (fun u ↦ (c - u)⁻¹) volume x₀ x :=
    ContinuousOn.intervalIntegrable_of_Icc (le_of_lt hx.1)
      (continuousOn_inv₀.comp (continuousOn_const.sub continuousOn_id)
        fun u hu ↦ ne_of_gt (by linarith [hu.2, hx.2]))
  have hlog_int : ∫ u in x₀..x, (c - u)⁻¹ = Real.log (c - x₀) - Real.log (c - x) := by
    have hF : ∀ u ∈ uIcc x₀ x, HasDerivAt (fun s ↦ -Real.log (c - s)) (c - u)⁻¹ u := fun u hu ↦ by
      rw [uIcc_of_le (le_of_lt hx.1)] at hu
      simpa [neg_neg] using hasDerivAt_fun_neg
        (hasDerivAt_comp_const_sub (Real.hasDerivAt_log (ne_of_gt (by linarith [hu.2, hx.2]))))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hci]; ring
  rw [← quadratureTime_add hint1 hint2]
  have hle_int : (Real.sqrt C)⁻¹ * (Real.log (c - x₀) - Real.log (c - x)) ≤
      quadratureTime U E x₀ x := by
    rw [quadratureTime_def, ← hlog_int, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_mono_on (le_of_lt hx.1) (hci.const_mul _) hint2 fun u hu ↦ ?_
    have huc : u < c := lt_of_le_of_lt hu.2 hx.2
    have hsq : Real.sqrt (E - U u) ≤ Real.sqrt C * (c - u) := by
      rw [← Real.sqrt_sq (le_of_lt (sub_pos.mpr huc)), ← Real.sqrt_mul (le_of_lt hC)]
      exact Real.sqrt_le_sqrt (hle u ⟨hu.1, huc⟩)
    calc (Real.sqrt C)⁻¹ * (c - u)⁻¹
        = (Real.sqrt C * (c - u))⁻¹ := (mul_inv_rev _ _).symm.trans (by rw [mul_comm])
      _ ≤ (Real.sqrt (E - U u))⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr (sub_pos.mpr (hlt u ⟨le_trans hx₀.1 hu.1, huc⟩))) hsq
  linarith

/-- Linear force bound `|Q u| ≤ M * (c - u)` near `c` with `U c = E` forces `quadratureTime` to
diverge to `+∞` as `x → c⁻`. -/
theorem tendsto_quadratureTime_atTop_of_abs_le {Q U : ℝ → ℝ} {E a c : ℝ}
    (hU : ∀ x, HasDerivAt U (-2 * Q x) x) (hlt : ∀ x ∈ Ico a c, U x < E) (hc : U c = E)
    (hbound : ∃ M > 0, ∃ x₀ ∈ Ico a c, ∀ u ∈ Ico x₀ c, |Q u| ≤ M * (c - u)) :
    Tendsto (quadratureTime U E a) (𝓝[<] c) atTop := by
  rcases hbound with ⟨M, hM, x₀, hx₀, hQ⟩
  refine tendsto_quadratureTime_atTop_of_le_sq (continuous_of_hasDerivAt_potential hU) hlt
    ⟨2 * M, by linarith, x₀, hx₀, fun u hu ↦ ?_⟩
  rcases exists_hasDerivAt_eq_slope U (fun s ↦ -2 * Q s) hu.2
    (continuous_of_hasDerivAt_potential hU).continuousOn (fun s _ ↦ hU s) with ⟨ξ, hξ, hξeq⟩
  have hdiff : E - U u = 2 * (-Q ξ) * (c - u) := by
    have := (div_eq_iff (sub_ne_zero.mpr (ne_of_gt hu.2))).mp hξeq.symm; rw [← hc]; linarith
  have hQξ : -Q ξ ≤ M * (c - u) := le_trans
    (le_trans (neg_le_abs _) (hQ ξ ⟨le_trans hu.1 (le_of_lt hξ.1), hξ.2⟩))
    (mul_le_mul_of_nonneg_left (by linarith [hξ.1]) (le_of_lt hM))
  rw [hdiff]; nlinarith [sub_pos.mpr hu.2]

/-! ### Section 2: Half-orbit quadrature inverse on `[0, ∞)` -/

/-- Inverse of `quadratureTime U E a` on `Ico a c` when the integral diverges at `c⁻`. -/
noncomputable def quadratureInvInf (U : ℝ → ℝ) (E a c t : ℝ) : ℝ :=
  sSup {x ∈ Ico a c | quadratureTime U E a x ≤ t}

theorem quadratureInvInf_def (U : ℝ → ℝ) (E a c t : ℝ) :
    quadratureInvInf U E a c t = sSup {x ∈ Ico a c | quadratureTime U E a x ≤ t} := rfl

private lemma halfOrbit_hint {U : ℝ → ℝ} {E a c b : ℝ} (hUcont : Continuous U)
    (hlt : ∀ x ∈ Ico a c, U x < E) (hb : b ∈ Ico a c) :
    IntervalIntegrable (fun u ↦ (Real.sqrt (E - U u))⁻¹) volume a b :=
  (continuousOn_inv_sqrt (s := Icc a b) hUcont
    fun u hu ↦ hlt u ⟨hu.1, lt_of_le_of_lt hu.2 hb.2⟩).intervalIntegrable_of_Icc hb.1

private lemma halfOrbit_strictMono {U : ℝ → ℝ} {E a c : ℝ} (hUcont : Continuous U)
    (hlt : ∀ x ∈ Ico a c, U x < E) : StrictMonoOn (quadratureTime U E a) (Ico a c) :=
  fun _ hx _ hy hxy ↦ strictMonoOn_quadratureTime hy.1 hUcont (halfOrbit_hint hUcont hlt hy)
    (fun u hu ↦ hlt u ⟨le_of_lt hu.1, lt_trans hu.2 hy.2⟩) ⟨hx.1, le_of_lt hxy⟩ ⟨hy.1, le_rfl⟩ hxy

theorem quadratureInvInf_quadratureTime {U : ℝ → ℝ} {E a c x : ℝ} (hUcont : Continuous U)
    (hlt : ∀ x ∈ Ico a c, U x < E) (hx : x ∈ Ico a c) :
    quadratureInvInf U E a c (quadratureTime U E a x) = x :=
  IsGreatest.csSup_eq ⟨⟨hx, le_rfl⟩, fun _ hu ↦ by
    by_contra hlt'; push Not at hlt'
    exact not_le_of_gt (halfOrbit_strictMono hUcont hlt hx hu.1 hlt') hu.2⟩

theorem quadratureInvInf_zero {U : ℝ → ℝ} {E a c : ℝ} (hac : a < c) (hUcont : Continuous U)
    (hlt : ∀ x ∈ Ico a c, U x < E) : quadratureInvInf U E a c 0 = a := by
  simpa using quadratureInvInf_quadratureTime hUcont hlt ⟨le_rfl, hac⟩

section HalfOrbit
variable {U : ℝ → ℝ} {E a c : ℝ} (hac : a < c) (hUcont : Continuous U)
  (hlt : ∀ x ∈ Ico a c, U x < E) (hdiv : Tendsto (quadratureTime U E a) (𝓝[<] c) atTop)
include hac hUcont hlt hdiv

private lemma exists_quadratureTime_eq_inf {t : ℝ} (ht : 0 ≤ t) :
    ∃ x ∈ Ico a c, quadratureTime U E a x = t := by
  rcases ((hdiv.eventually_ge_atTop t).and (Ioo_mem_nhdsLT hac)).exists with ⟨b, htb, hab, hbc⟩
  have himg := intermediate_value_Icc (le_of_lt hab)
    (continuousOn_quadratureTime (le_of_lt hab) (halfOrbit_hint hUcont hlt ⟨le_of_lt hab, hbc⟩))
  rw [quadratureTime_self] at himg
  rcases himg ⟨ht, htb⟩ with ⟨x, hx, hxt⟩; exact ⟨x, ⟨hx.1, lt_of_le_of_lt hx.2 hbc⟩, hxt⟩

theorem quadratureTime_quadratureInvInf {t : ℝ} (ht : 0 ≤ t) :
    quadratureTime U E a (quadratureInvInf U E a c t) = t := by
  rcases exists_quadratureTime_eq_inf hac hUcont hlt hdiv ht with ⟨x, hx, rfl⟩
  rw [quadratureInvInf_quadratureTime hUcont hlt hx]

theorem quadratureInvInf_mem_Ico {t : ℝ} (ht : 0 ≤ t) :
    quadratureInvInf U E a c t ∈ Ico a c := by
  rcases exists_quadratureTime_eq_inf hac hUcont hlt hdiv ht with ⟨x, hx, rfl⟩
  rwa [quadratureInvInf_quadratureTime hUcont hlt hx]

theorem strictMonoOn_quadratureInvInf :
    StrictMonoOn (quadratureInvInf U E a c) (Ici 0) := fun _ ht₁ _ ht₂ ht ↦ by
  refine ((halfOrbit_strictMono hUcont hlt).lt_iff_lt
    (quadratureInvInf_mem_Ico hac hUcont hlt hdiv ht₁)
    (quadratureInvInf_mem_Ico hac hUcont hlt hdiv ht₂)).mp ?_
  rwa [quadratureTime_quadratureInvInf hac hUcont hlt hdiv ht₁,
    quadratureTime_quadratureInvInf hac hUcont hlt hdiv ht₂]

theorem continuousOn_quadratureInvInf : ContinuousOn (quadratureInvInf U E a c) (Ici 0) :=
  strictMono_inv_continuousOn (halfOrbit_strictMono hUcont hlt)
    (fun _ ht ↦ quadratureInvInf_mem_Ico hac hUcont hlt hdiv ht)
    (fun _ ht ↦ quadratureTime_quadratureInvInf hac hUcont hlt hdiv ht) (convex_Ico a c)

theorem tendsto_quadratureInvInf_atTop : Tendsto (quadratureInvInf U E a c) atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop]; intro ε hε; let x := max a (c - ε / 2)
  have hx : x ∈ Ico a c := ⟨le_max_left _ _, max_lt hac (by linarith)⟩
  have hτ_nn : 0 ≤ quadratureTime U E a x := by
    simpa [quadratureTime_self] using (halfOrbit_strictMono hUcont hlt).monotoneOn
      ⟨le_rfl, hac⟩ hx hx.1
  refine ⟨quadratureTime U E a x, fun t ht ↦ ?_⟩
  have hmem := quadratureInvInf_mem_Ico hac hUcont hlt hdiv (le_trans hτ_nn ht)
  have hle : x ≤ quadratureInvInf U E a c t := by
    rw [← quadratureInvInf_quadratureTime hUcont hlt hx]
    exact (strictMonoOn_quadratureInvInf hac hUcont hlt hdiv).monotoneOn
      hτ_nn (le_trans hτ_nn ht) ht
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hmem.2)]; linarith [le_max_right a (c - ε / 2)]

end HalfOrbit

/-! ### Section 3: Odd-symmetric heteroclinic orbit -/

/-- The odd-symmetric heteroclinic orbit `w : ℝ → ℝ` connecting `-c` (as `t → -∞`) to `c`
(as `t → +∞`) with `w 0 = 0`, constructed from `quadratureInvInf U E 0 c`. -/
noncomputable def heteroclinicSol (U : ℝ → ℝ) (E c t : ℝ) : ℝ :=
  if 0 ≤ t then quadratureInvInf U E 0 c t else -quadratureInvInf U E 0 c (-t)

theorem heteroclinicSol_def (U : ℝ → ℝ) (E c t : ℝ) :
    heteroclinicSol U E c t =
      if 0 ≤ t then quadratureInvInf U E 0 c t else -quadratureInvInf U E 0 c (-t) := rfl

section HeteroclinicBasic
variable {U : ℝ → ℝ} {E c : ℝ} (hc : 0 < c) (hUcont : Continuous U)
  (hlt : ∀ x ∈ Ico 0 c, U x < E)
include hc hUcont hlt

theorem heteroclinicSol_zero : heteroclinicSol U E c 0 = 0 := by
  simp [heteroclinicSol, quadratureInvInf_zero hc hUcont hlt]

theorem heteroclinicSol_neg (t : ℝ) : heteroclinicSol U E c (-t) = -heteroclinicSol U E c t := by
  dsimp [heteroclinicSol]
  rcases lt_trichotomy t 0 with h | rfl | h
  · split_ifs <;> [linarith; ring; linarith; linarith]
  · simp [quadratureInvInf_zero hc hUcont hlt]
  · split_ifs <;> [linarith; linarith; rw [neg_neg]; linarith]

variable (hdiv : Tendsto (quadratureTime U E 0) (𝓝[<] c) atTop)
include hdiv

theorem heteroclinicSol_mem_Ioo (t : ℝ) : heteroclinicSol U E c t ∈ Ioo (-c) c := by
  dsimp [heteroclinicSol]; split_ifs with h
  · have hm := quadratureInvInf_mem_Ico hc hUcont hlt hdiv h; exact ⟨by linarith [hm.1], hm.2⟩
  · have hm := quadratureInvInf_mem_Ico hc hUcont hlt hdiv (by linarith : 0 ≤ -t)
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩

theorem strictMono_heteroclinicSol : StrictMono (heteroclinicSol U E c) := fun t₁ t₂ ht ↦ by
  have hsm := strictMonoOn_quadratureInvInf hc hUcont hlt hdiv
  have h0 := quadratureInvInf_zero hc hUcont hlt
  dsimp [heteroclinicSol]; split_ifs with h1 h2 h2
  · exact hsm h1 h2 ht
  · linarith
  · have ha : 0 < quadratureInvInf U E 0 c (-t₁) :=
      lt_of_eq_of_lt h0.symm (hsm le_rfl (by linarith : (0 : ℝ) ≤ -t₁) (by linarith))
    linarith [(quadratureInvInf_mem_Ico hc hUcont hlt hdiv h2).1]
  · have ht₁ : t₁ < 0 := not_le.mp h1; have ht₂ : t₂ < 0 := not_le.mp h2
    exact neg_lt_neg (hsm (by linarith : (0 : ℝ) ≤ -t₂) (by linarith : (0 : ℝ) ≤ -t₁) (by linarith))

theorem continuous_heteroclinicSol : Continuous (heteroclinicSol U E c) := by
  have hcont := continuousOn_quadratureInvInf hc hUcont hlt hdiv
  have hpos : ContinuousOn (heteroclinicSol U E c) (Ici 0) := hcont.congr fun s hs ↦ by
    dsimp [heteroclinicSol]; split_ifs <;> [rfl; exact absurd (mem_Ici.mp hs) ‹_›]
  have hneg : ContinuousOn (heteroclinicSol U E c) (Iic 0) :=
    ((hcont.comp continuous_neg.continuousOn fun s hs ↦
        show 0 ≤ -s by linarith [mem_Iic.mp hs]).neg).congr fun s hs ↦ by
      rcases eq_or_lt_of_le (mem_Iic.mp hs) with rfl | hlt'
      · simp [heteroclinicSol, quadratureInvInf_zero hc hUcont hlt]
      · dsimp [heteroclinicSol]; split_ifs <;> [linarith; rfl]
  exact continuousOn_univ.mp
    ((Iic_union_Ici (a := (0 : ℝ))) ▸ hneg.union_of_isClosed hpos isClosed_Iic isClosed_Ici)

theorem tendsto_heteroclinicSol_atTop : Tendsto (heteroclinicSol U E c) atTop (𝓝 c) :=
  (tendsto_quadratureInvInf_atTop hc hUcont hlt hdiv).congr'
    (eventually_atTop.mpr ⟨0, fun t ht ↦ by dsimp [heteroclinicSol]; split_ifs <;> [rfl; linarith]⟩)

theorem tendsto_heteroclinicSol_atBot : Tendsto (heteroclinicSol U E c) atBot (𝓝 (-c)) := by
  have h : Tendsto (fun t ↦ -heteroclinicSol U E c (-t)) atBot (𝓝 (-c)) :=
    ((tendsto_heteroclinicSol_atTop hc hUcont hlt hdiv).comp tendsto_neg_atBot_atTop).neg
  exact h.congr fun t ↦ by rw [heteroclinicSol_neg hc hUcont hlt, neg_neg]

theorem tendsto_sqrt_heteroclinicSol_atTop (hUc : U c = E) :
    Tendsto (fun t ↦ Real.sqrt (E - U (heteroclinicSol U E c t))) atTop (𝓝 0) := by
  simpa [Function.comp_def, hUc] using
    (((continuous_const (y := E)).sub hUcont).sqrt.continuousAt (x := c)).tendsto.comp
      (tendsto_heteroclinicSol_atTop hc hUcont hlt hdiv)

end HeteroclinicBasic

theorem quadratureTime_heteroclinicSol {U : ℝ → ℝ} {E c : ℝ} (hc : 0 < c) (hUcont : Continuous U)
    (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 c, U x < E)
    (hdiv : Tendsto (quadratureTime U E 0) (𝓝[<] c) atTop) (t : ℝ) :
    quadratureTime U E 0 (heteroclinicSol U E c t) = t := by
  dsimp [heteroclinicSol]; split_ifs with h
  · exact quadratureTime_quadratureInvInf hc hUcont hlt hdiv h
  · rw [quadratureTime_even_neg hUeven,
      quadratureTime_quadratureInvInf hc hUcont hlt hdiv (by linarith)]; ring

theorem heteroclinicSol_quadratureTime {U : ℝ → ℝ} {E c : ℝ} (hc : 0 < c) (hUcont : Continuous U)
    (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 c, U x < E) {x : ℝ} (hx : x ∈ Ioo (-c) c) :
    heteroclinicSol U E c (quadratureTime U E 0 x) = x := by
  rcases le_or_gt 0 x with h | h
  · have hτ : 0 ≤ quadratureTime U E 0 x := by
      simpa [quadratureTime_self] using (halfOrbit_strictMono hUcont hlt).monotoneOn
        ⟨le_rfl, hc⟩ ⟨h, hx.2⟩ h
    dsimp [heteroclinicSol]; split_ifs; exact quadratureInvInf_quadratureTime hUcont hlt ⟨h, hx.2⟩
  · have hτ_pos : 0 < quadratureTime U E 0 (-x) := by
      simpa [quadratureTime_self] using
        halfOrbit_strictMono hUcont hlt ⟨le_rfl, hc⟩ ⟨by linarith, by linarith [hx.1]⟩ (by linarith)
    have hτ : quadratureTime U E 0 x = -quadratureTime U E 0 (-x) := by
      have := quadratureTime_even_neg hUeven E (-x); rw [neg_neg] at this; linarith
    dsimp [heteroclinicSol]; split_ifs
    · linarith
    · rw [hτ, neg_neg, quadratureInvInf_quadratureTime hUcont hlt ⟨by linarith, by linarith [hx.1]⟩,
        neg_neg]

theorem tendsto_sqrt_heteroclinicSol_atBot {U : ℝ → ℝ} {E c : ℝ} (hc : 0 < c)
    (hUcont : Continuous U) (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 c, U x < E)
    (hdiv : Tendsto (quadratureTime U E 0) (𝓝[<] c) atTop) (hUc : U c = E) :
    Tendsto (fun t ↦ Real.sqrt (E - U (heteroclinicSol U E c t))) atBot (𝓝 0) := by
  simpa [Function.comp_def, hUeven, hUc] using
    (((continuous_const (y := E)).sub hUcont).sqrt.continuousAt (x := -c)).tendsto.comp
      (tendsto_heteroclinicSol_atBot hc hUcont hlt hdiv)

section HeteroclinicODE
variable {Q U : ℝ → ℝ} {E c : ℝ} (hc : 0 < c) (hU : ∀ x, HasDerivAt U (-2 * Q x) x)
  (hUeven : ∀ x, U (-x) = U x) (hlt : ∀ x ∈ Ico 0 c, U x < E)
  (hdiv : Tendsto (quadratureTime U E 0) (𝓝[<] c) atTop)
include hc hU hUeven hlt hdiv

/-- Global `C²` ODE verification for `heteroclinicSol`: works at every `t : ℝ` (including `t = 0`)
with velocity `t ↦ Real.sqrt (E - U (heteroclinicSol U E c t)) > 0`. -/
theorem heteroclinicSol_hasDerivAt (t : ℝ) :
    HasDerivAt (heteroclinicSol U E c) (Real.sqrt (E - U (heteroclinicSol U E c t))) t ∧
      HasDerivAt (fun s ↦ Real.sqrt (E - U (heteroclinicSol U E c s)))
        (Q (heteroclinicSol U E c t)) t := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hmem := heteroclinicSol_mem_Ioo hc hUcont hlt hdiv t
  have hlt_all := symm_hlt_Ioo hUeven hlt
  let b := (|heteroclinicSol U E c t| + c) / 2
  have hb_lt : b < c := by dsimp [b]; linarith [abs_lt.mpr hmem]
  have hb_gt : |heteroclinicSol U E c t| < b := by dsimp [b]; linarith [abs_lt.mpr hmem]
  have hcont_b : ContinuousOn (fun u ↦ (Real.sqrt (E - U u))⁻¹) (Icc (-b) b) :=
    continuousOn_inv_sqrt (s := Icc (-b) b) hUcont
      fun u hu ↦ hlt_all u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have h0b : (0 : ℝ) ∈ Icc (-b) b := ⟨by linarith [abs_nonneg (heteroclinicSol U E c t)],
    by linarith [abs_nonneg (heteroclinicSol U E c t)]⟩
  have hτ_d : HasDerivAt (quadratureTime U E 0)
      (Real.sqrt (E - U (heteroclinicSol U E c t)))⁻¹ (heteroclinicSol U E c t) := by
    have hfun : quadratureTime U E 0 = fun x ↦ ∫ u in (0 : ℝ)..x, (Real.sqrt (E - U u))⁻¹ :=
      funext (quadratureTime_def U E 0)
    rw [hfun]
    exact intervalIntegral.integral_hasDerivAt_right
      ((hcont_b.mono (uIcc_subset_Icc h0b (abs_le.mp (le_of_lt hb_gt)))).intervalIntegrable)
      ((continuous_const.sub hUcont).sqrt.measurable.inv.stronglyMeasurable
        |>.stronglyMeasurableAtFilter)
      (((continuous_const.sub hUcont).sqrt.continuousAt).inv₀
        (ne_of_gt (Real.sqrt_pos.mpr (sub_pos.mpr (hlt_all _ hmem)))))
  exact hasDerivAt_inv_and_sqrt_of_local hU
    (continuous_heteroclinicSol hc hUcont hlt hdiv).continuousAt (hlt_all _ hmem) hτ_d
    (Filter.Eventually.of_forall (quadratureTime_heteroclinicSol hc hUcont hUeven hlt hdiv))

omit hc in
private lemma heteroclinic_forward_all {v v' : ℝ → ℝ} {t₀ : ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (Q (v t)) t)
    (hE : ∀ t, (v' t) ^ 2 + U (v t) = E) (ht₀ : v t₀ ∈ Ioo (-c) c) (hv'₀ : 0 < v' t₀) :
    ∀ t ≥ t₀, v t ∈ Ioo (-c) c ∧ 0 < v' t ∧
      quadratureTime U E 0 (v t) = quadratureTime U E 0 (v t₀) + (t - t₀) := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hv_cont : Continuous v := continuous_iff_continuousAt.mpr fun s ↦ (hv s).continuousAt
  have hv'_cont : Continuous v' := continuous_iff_continuousAt.mpr fun s ↦ (hv' s).continuousAt
  have hlt_all := symm_hlt_Ioo hUeven hlt
  have hopen : IsOpen {s : ℝ | v s ∈ Ioo (-c) c ∧ 0 < v' s} :=
    (isOpen_Ioo.preimage hv_cont).inter (isOpen_Ioi.preimage hv'_cont)
  set B := {t : ℝ | t₀ ≤ t ∧ ∀ u ∈ Icc t₀ t, v u ∈ Ioo (-c) c ∧ 0 < v' u}
  have hmatch : ∀ {b : ℝ}, (∀ u ∈ Ico t₀ b, v u ∈ Ioo (-c) c ∧ 0 < v' u) →
      ∀ u ∈ Ico t₀ b, quadratureTime U E 0 (v u) = quadratureTime U E 0 (v t₀) + (u - t₀) := by
    intro b hIco u hu
    have hsm_v : StrictMonoOn v (Icc t₀ u) := strictMonoOn_of_deriv_pos (convex_Icc t₀ u)
      hv_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hv s).deriv]
        exact (hIco s ⟨le_of_lt hs.1, lt_trans hs.2 hu.2⟩).2
    let R := (max |v t₀| |v u| + c) / 2
    have hmax_lt : max |v t₀| |v u| < c := max_lt (abs_lt.mpr ht₀) (abs_lt.mpr (hIco u hu).1)
    have hRc : R < c := by dsimp [R]; linarith
    have hRgt : max |v t₀| |v u| < R := by dsimp [R]; linarith
    have hRnn : 0 < R := lt_of_le_of_lt (le_trans (abs_nonneg _) (le_max_left _ _)) hRgt
    have hmemR : ∀ s ∈ Icc t₀ u, v s ∈ Ioo (-R) R := fun s hs ↦ by
      have hlo := hsm_v.monotoneOn ⟨le_rfl, hu.1⟩ hs hs.1
      have hhi := hsm_v.monotoneOn hs ⟨hu.1, le_rfl⟩ hs.2
      exact ⟨by linarith [neg_abs_le (v t₀), le_max_left |v t₀| |v u|],
        by linarith [le_abs_self (v u), le_max_right |v t₀| |v u|]⟩
    have hintR : IntervalIntegrable (fun x ↦ (Real.sqrt (E - U x))⁻¹) volume (-R) R :=
      (continuousOn_inv_sqrt (s := Icc (-R) R) hUcont fun x hx ↦
        hlt_all x ⟨by linarith [hx.1], by linarith [hx.2]⟩).intervalIntegrable_of_Icc (by linarith)
    exact quadratureTime_eq_add_of_pos_vel (by linarith) ⟨by linarith, by linarith⟩ hUcont hintR
      hv hE hu.1 (fun s hs ↦ Ioo_subset_Icc_self (hmemR s hs)) fun s hs ↦
        ⟨hmemR s (Ioo_subset_Icc_self hs),
          hlt_all _ (hIco s ⟨le_of_lt hs.1, lt_trans hs.2 hu.2⟩).1,
          (hIco s ⟨le_of_lt hs.1, lt_trans hs.2 hu.2⟩).2⟩
  have hnot_bd : ¬ BddAbove B := by
    intro hbd
    have hBne : B.Nonempty := ⟨t₀, le_rfl, fun u hu ↦ by
      rw [le_antisymm hu.2 hu.1]; exact ⟨ht₀, hv'₀⟩⟩
    set m := sSup B
    have htm_gt : t₀ < m := by
      rcases Metric.isOpen_iff.mp hopen t₀ ⟨ht₀, hv'₀⟩ with ⟨δ, hδ, hball⟩
      exact lt_of_lt_of_le (by linarith : t₀ < t₀ + δ / 2)
        (le_csSup hbd ⟨by linarith, fun u hu ↦ hball (by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hu.1])]; linarith [hu.2])⟩)
    have hIco : ∀ u ∈ Ico t₀ m, v u ∈ Ioo (-c) c ∧ 0 < v' u := fun u hu ↦ by
      rcases (lt_csSup_iff hbd hBne).mp hu.2 with ⟨t, htB, hut⟩; exact htB.2 u ⟨hu.1, le_of_lt hut⟩
    have hv_mono : StrictMonoOn v (Icc t₀ m) := strictMonoOn_of_deriv_pos (convex_Icc t₀ m)
      hv_cont.continuousOn fun s hs ↦ by
        rw [interior_Icc] at hs; rw [(hv s).deriv]; exact (hIco s ⟨le_of_lt hs.1, hs.2⟩).2
    have hvm_lo : -c < v m := lt_trans ht₀.1
      (hv_mono ⟨le_rfl, le_of_lt htm_gt⟩ ⟨le_of_lt htm_gt, le_rfl⟩ htm_gt)
    have hvm_le : v m ≤ c := le_of_tendsto
      (hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT htm_gt) fun u hu ↦
        le_of_lt (hIco u ⟨le_of_lt hu.1, hu.2⟩).1.2)
    have hvm_lt : v m < c := lt_of_le_of_ne hvm_le fun heq ↦ by
      have hvtend : Tendsto v (𝓝[<] m) (𝓝[<] c) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by rw [← heq]; exact hv_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
          (Filter.eventually_of_mem (Ioo_mem_nhdsLT htm_gt) fun u hu ↦
            (hIco u ⟨le_of_lt hu.1, hu.2⟩).1.2)
      have hinf := (hdiv.comp hvtend).eventually_gt_atTop (quadratureTime U E 0 (v t₀) + (m - t₀))
      rcases (hinf.and (Ioo_mem_nhdsLT htm_gt)).exists with ⟨u, hgt, hut0, hum⟩
      simp only [Function.comp_apply] at hgt; linarith [hmatch hIco u ⟨le_of_lt hut0, hum⟩]
    rcases pos_vel_open_nbhd hv_cont hv'_cont hE hlt_all htm_gt
      (fun u hu ↦ (hIco u ⟨le_of_lt hu.1, hu.2⟩).2) ⟨hvm_lo, hvm_lt⟩ with ⟨η, hη, hnb⟩
    have hm'B : m + η / 2 ∈ B := ⟨by linarith, fun u hu ↦ by
      rcases lt_or_ge u m with h1 | h2
      · exact hIco u ⟨hu.1, h1⟩
      · exact hnb u (by rw [abs_of_nonneg (by linarith)]; linarith [hu.2])⟩
    linarith [le_csSup hbd hm'B]
  have hall : ∀ u ≥ t₀, v u ∈ Ioo (-c) c ∧ 0 < v' u := fun u hu ↦ by
    rcases not_bddAbove_iff.mp hnot_bd u with ⟨t, htB, hut⟩; exact htB.2 u ⟨hu, le_of_lt hut⟩
  intro t ht
  exact ⟨(hall t ht).1, (hall t ht).2,
    hmatch (b := t + 1) (fun u hu ↦ hall u hu.1) t ⟨ht, by linarith⟩⟩

/-- Unconditional shift-uniqueness for ascending heteroclinic orbits (`0 < v' t₀`, no Lipschitz
hypothesis on `Q`). -/
theorem heteroclinicSol_unique_shift_of_pos {v v' : ℝ → ℝ} {t₀ : ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (Q (v t)) t)
    (hE₀ : (v' t₀) ^ 2 + U (v t₀) = E) (ht₀ : v t₀ ∈ Ioo (-c) c) (hv'₀ : 0 < v' t₀) :
    (∀ t, v t ∈ Ioo (-c) c ∧ 0 < v' t) ∧
      ∃ s : ℝ, ∀ t, v t = heteroclinicSol U E c (t - s) := by
  have hUcont := continuous_of_hasDerivAt_potential hU
  have hE : ∀ t, (v' t) ^ 2 + U (v t) = E := fun t ↦ by
    rw [energy_const_of_newton hU hv hv' t₀ t, hE₀]
  have hfwd := heteroclinic_forward_all hU hUeven hlt hdiv hv hv' hE ht₀ hv'₀
  have hbwd := heteroclinic_forward_all hU hUeven hlt hdiv (v := fun t ↦ -v (-t))
    (v' := fun t ↦ v' (-t)) (t₀ := -t₀)
    (fun t ↦ by simpa [neg_neg] using hasDerivAt_fun_neg (hasDerivAt_comp_neg (hv (-t))))
    (fun t ↦ by
      have h := hasDerivAt_comp_neg (hv' (-t))
      rwa [show -Q (v (-t)) = Q (-v (-t)) by rw [odd_force_of_even_potential hU hUeven]] at h)
    (fun t ↦ by simpa [hUeven] using hE (-t))
    (by simp only [neg_neg, mem_Ioo]; exact ⟨by linarith [ht₀.2], by linarith [ht₀.1]⟩)
    (by simpa using hv'₀)
  have hmem : ∀ t, v t ∈ Ioo (-c) c ∧ 0 < v' t := fun t ↦ by
    rcases le_or_gt t₀ t with h | h
    · exact ⟨(hfwd t h).1, (hfwd t h).2.1⟩
    · have hb := hbwd (-t) (by linarith); simp only [neg_neg] at hb
      exact ⟨⟨by linarith [hb.1.2], by linarith [hb.1.1]⟩, hb.2.1⟩
  refine ⟨hmem, t₀ - quadratureTime U E 0 (v t₀), fun t ↦ ?_⟩
  have hτ : quadratureTime U E 0 (v t) = t - (t₀ - quadratureTime U E 0 (v t₀)) := by
    rcases le_or_gt t₀ t with h | h
    · linarith [(hfwd t h).2.2]
    · have hb := (hbwd (-t) (by linarith)).2.2; simp only [neg_neg] at hb
      rw [quadratureTime_even_neg hUeven, quadratureTime_even_neg hUeven] at hb; linarith
  rw [← hτ, heteroclinicSol_quadratureTime hc hUcont hUeven hlt (hmem t).1]

/-- Unconditional shift-uniqueness for all heteroclinic orbits in `Ioo (-c) c` (ascending or
descending): every solution with energy `E` entering `Ioo (-c) c` is a shift of
`heteroclinicSol U E c` or its time-reversal `t ↦ heteroclinicSol U E c (s - t)`. -/
theorem heteroclinicSol_unique_shift {v v' : ℝ → ℝ} {t₀ : ℝ}
    (hv : ∀ t, HasDerivAt v (v' t) t) (hv' : ∀ t, HasDerivAt v' (Q (v t)) t)
    (hE₀ : (v' t₀) ^ 2 + U (v t₀) = E) (ht₀ : v t₀ ∈ Ioo (-c) c) :
    ∃ s : ℝ, (∀ t, v t = heteroclinicSol U E c (t - s)) ∨
      (∀ t, v t = heteroclinicSol U E c (s - t)) := by
  have hne : v' t₀ ≠ 0 := fun h ↦ by
    have := symm_hlt_Ioo hUeven hlt _ ht₀; rw [h] at hE₀; norm_num at hE₀; linarith
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · obtain ⟨_, s, hs⟩ := heteroclinicSol_unique_shift_of_pos hc hU hUeven hlt hdiv
      (v := fun t ↦ v (-t)) (v' := fun t ↦ -v' (-t)) (t₀ := -t₀)
      (fun t ↦ hasDerivAt_comp_neg (hv (-t)))
      (fun t ↦ by simpa [neg_neg] using hasDerivAt_fun_neg (hasDerivAt_comp_neg (hv' (-t))))
      (by simpa [neg_sq] using hE₀) (by simpa using ht₀) (by simpa using hneg)
    exact ⟨-s, Or.inr fun t ↦ by simpa [sub_eq_add_neg, add_comm] using hs (-t)⟩
  · obtain ⟨_, s, hs⟩ := heteroclinicSol_unique_shift_of_pos hc hU hUeven hlt hdiv
      hv hv' hE₀ ht₀ hpos
    exact ⟨s, Or.inl hs⟩

end HeteroclinicODE

/-! ### Section 4: Concrete non-vacuity witness -/

/-- Non-vacuity witness for `heteroclinicSol`: double-well kink `w'' = w * (w ^ 2 - 1)`. -/
theorem doubleWellKink_heteroclinic_witness :
    let U : ℝ → ℝ := fun x ↦ -(1 - x ^ 2) ^ 2 / 2; let Q : ℝ → ℝ := fun x ↦ x * (x ^ 2 - 1)
    (∀ t, HasDerivAt (heteroclinicSol U 0 1) (Real.sqrt (0 - U (heteroclinicSol U 0 1 t))) t ∧
      HasDerivAt (fun s ↦ Real.sqrt (0 - U (heteroclinicSol U 0 1 s)))
        (Q (heteroclinicSol U 0 1 t)) t) ∧
      Tendsto (heteroclinicSol U 0 1) atTop (𝓝 1) := by
  have hU : ∀ x : ℝ, HasDerivAt (fun x : ℝ ↦ -(1 - x ^ 2) ^ 2 / 2)
      (-2 * (x * (x ^ 2 - 1))) x := fun x ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-2 * x) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_pow 2 x)
      rwa [show (0 : ℝ) - ((2 : ℕ) : ℝ) * x ^ (2 - 1) = -2 * x by ring] at h
    have h2 : HasDerivAt (fun s : ℝ ↦ -((1 - s ^ 2) ^ 2) / 2)
        (-(2 * (1 - x ^ 2) * (-2 * x)) / 2) x := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using (h1.fun_pow 2).neg.div_const 2
    rwa [show -(2 * (1 - x ^ 2) * (-2 * x)) / 2 = -2 * (x * (x ^ 2 - 1)) by ring] at h2
  have hlt : ∀ x ∈ Ico (0 : ℝ) 1, -(1 - x ^ 2) ^ 2 / 2 < 0 := fun x hx ↦ by
    nlinarith [sq_pos_of_pos (show 0 < 1 - x ^ 2 by nlinarith [hx.1, hx.2])]
  have hdiv : Tendsto (quadratureTime (fun x : ℝ ↦ -(1 - x ^ 2) ^ 2 / 2) 0 0)
      (𝓝[<] 1) atTop := by
    refine tendsto_quadratureTime_atTop_of_le_sq
      (((continuous_const.sub (continuous_pow 2)).pow 2).neg.div_const 2) hlt
      ⟨2, by norm_num, 0, ⟨le_rfl, by norm_num⟩, fun u hu ↦ ?_⟩
    have h1 : (1 - u ^ 2) ^ 2 = (1 + u) ^ 2 * (1 - u) ^ 2 := by ring
    have h2 : (1 + u) ^ 2 ≤ 4 := by nlinarith [hu.1, hu.2]
    nlinarith [sq_nonneg (1 - u)]
  exact ⟨heteroclinicSol_hasDerivAt (by norm_num) hU (fun x ↦ by ring) hlt hdiv,
    tendsto_heteroclinicSol_atTop (by norm_num)
      (((continuous_const.sub (continuous_pow 2)).pow 2).neg.div_const 2) hlt hdiv⟩

end ODE
