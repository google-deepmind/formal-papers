module

public import PaperLib.Dynamics.PlanarCenter.Basic
public import PaperLib.Dynamics.PlanarCenter.ReversibleCenter

import PaperLib.Dynamics.PlanarCenter.CircleAveraging
import PaperLib.Dynamics.PlanarCenter.HolomorphicReturnTime
import PaperLib.Dynamics.PlanarCenter.ReturnTimeFactor
import PaperLib.Dynamics.PlanarCenter.HolomorphicSeparatrix
import PaperLib.Dynamics.PlanarCenter.LinearNormalForm
import PaperLib.Dynamics.PlanarCenter.RotationalNormalForm
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import TauCeti.Analysis.Normed.Module.FilledHull

/-!
# Poincaré–Lyapunov Rotational Normal Form for Non-Degenerate Planar Centers

Complete proof that every real-analytic planar vector field `X` with a non-degenerate center at
`p ∈ Ω` is locally real-analytically conjugate around `(p, (0, 0))` to the rotational Poincaré
normal form `rotationalVectorField f (ξ, η) = (f (ξ² + η²) * η, -f (ξ² + η²) * ξ)` for a
univariate real-analytic germ `f : ℝ → ℝ` at `0` with `f 0 = √(planarJacobianDet X p) > 0`.

## Main declarations

- `Dynamics.exists_analyticOnNhd_returnTime_of_separatrix`: given a planar real-analytic center
  `X` on `U₁` straightened in complex coordinates to
  `((X p).1 : ℂ) + i ((X p).2 : ℂ) = -i ω z (1 + G (z, star z))` (`ω > 0`, `G (0, 0) = 0`),
  constructs a positive real-analytic `X`-invariant return-time function `T` on an open
  neighborhood `U₀ ⊆ U₁` of `(0, 0)` with `T (0, 0) = 2 * Real.pi / ω`.
- `Dynamics.exists_rotationalNormalForm_of_isNonDegeneratePlanarCenter`: full Poincaré–Lyapunov
  rotational normal form theorem for real-analytic non-degenerate planar centers.
- `Dynamics.exists_rotationalNormalForm_nonHamiltonianReversible`: positive witness instantiating
  the rotational normal form on the non-Hamiltonian reversible center
  `nonHamiltonianReversibleField`.
- `Dynamics.not_exists_rotationalNormalForm_weakFocus`: sharpness witness showing `weakFocusField`
  (`det DX(0, 0) = 1 > 0`, `tr DX(0, 0) = 0`, non-center) admits no rotational normal form.

## References

* F. J. S. Nascimento, *Analytic conjugation between planar differential systems and potential
  systems*, arXiv:2404.02036 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal Topology

namespace Dynamics

section ReturnTimeAssembly

private lemma int_eq_neg_one_of_period_bounds {ω T : ℝ} {k : ℤ}
    (hω : 0 < ω) (hpi_lt : Real.pi / ω < T) (h3pi_lt : T < 3 * Real.pi / ω)
    (hlo : (-5 * ω / 4) * T ≤ (k : ℝ) * (2 * Real.pi))
    (hhi : (k : ℝ) * (2 * Real.pi) ≤ (-3 * ω / 4) * T) : k = -1 := by
  have h1 : (-5 * ω / 4) * (3 * Real.pi / ω) < (k : ℝ) * (2 * Real.pi) := by
    have : (-5 * ω / 4) * (3 * Real.pi / ω) < (-5 * ω / 4) * T :=
      mul_lt_mul_of_neg_left h3pi_lt (by linarith)
    linarith
  have h2 : (k : ℝ) * (2 * Real.pi) < (-3 * ω / 4) * (Real.pi / ω) := by
    have : (-3 * ω / 4) * T < (-3 * ω / 4) * (Real.pi / ω) :=
      mul_lt_mul_of_neg_left hpi_lt (by linarith)
    linarith
  have h1' : -15 * Real.pi / 4 < (k : ℝ) * (2 * Real.pi) := by
    have heq : (-5 * ω / 4) * (3 * Real.pi / ω) = -15 * Real.pi / 4 := by
      field_simp [hω.ne']; ring
    linarith
  have h2' : (k : ℝ) * (2 * Real.pi) < -3 * Real.pi / 4 := by
    have heq : (-3 * ω / 4) * (Real.pi / ω) = -3 * Real.pi / 4 := by
      field_simp [hω.ne']
    linarith
  have hk_gt : (-2 : ℝ) < (k : ℝ) := by nlinarith [Real.pi_pos]
  have hk_lt : (k : ℝ) < (0 : ℝ) := by nlinarith [Real.pi_pos]
  have hk_int : -2 < k ∧ k < 0 := ⟨by exact_mod_cast hk_gt, by exact_mod_cast hk_lt⟩
  omega

private lemma prod_sq_sum_pos_of_ne {p : ℝ × ℝ} (hp : p ≠ (0, 0)) :
    0 < p.1 ^ 2 + p.2 ^ 2 := by
  by_contra hle; push Not at hle
  have h0 : p.1 ^ 2 + p.2 ^ 2 = 0 := le_antisymm hle (by positivity)
  exact hp (Prod.ext (by nlinarith [sq_nonneg p.1, sq_nonneg p.2])
    (by nlinarith [sq_nonneg p.1, sq_nonneg p.2]))

private lemma planar_cross_of_complex_sep {p v : ℝ × ℝ} {ω : ℝ} {g : ℂ}
    (hsep : (v.1 : ℂ) + Complex.I * (v.2 : ℂ) =
      -Complex.I * (ω : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) * (1 + g)) :
    p.1 * v.2 - p.2 * v.1 = -ω * (1 + g.re) * (p.1 ^ 2 + p.2 ^ 2) := by
  set z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
  have him := congrArg Complex.im (congrArg (fun w : ℂ ↦ star z * w) hsep)
  have h1 : (star z * ((v.1 : ℂ) + Complex.I * (v.2 : ℂ))).im = p.1 * v.2 - p.2 * v.1 := by
    simp [z, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im]; ring
  have h2 : (star z * (-Complex.I * (ω : ℂ) * z * (1 + g))).im =
      -ω * (1 + g.re) * (p.1 ^ 2 + p.2 ^ 2) := by
    simp [z, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im]; ring
  linarith

theorem exists_analyticOnNhd_returnTime_of_separatrix {X : ℝ × ℝ → ℝ × ℝ} {U₁ : Set (ℝ × ℝ)}
    {G : ℂ × ℂ → ℂ} {ω : ℝ} (hU₁ : IsOpen U₁) (h0 : (0, 0) ∈ U₁) (hX : AnalyticOnNhd ℝ X U₁)
    (hc : IsNonDegeneratePlanarCenter X U₁ (0, 0)) (hω : 0 < ω) (hX0 : X (0, 0) = (0, 0))
    (hG_an : AnalyticAt ℂ G (0, 0)) (hG0 : G (0, 0) = 0)
    (hX_sep : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
      ((X p).1 : ℂ) + Complex.I * ((X p).2 : ℂ) =
        -Complex.I * (ω : ℂ) * z * (1 + G (z, star z))) :
    ∃ (U₀ : Set (ℝ × ℝ)) (T : ℝ × ℝ → ℝ),
      IsOpen U₀ ∧ U₀ ⊆ U₁ ∧ (0, 0) ∈ U₀ ∧
      AnalyticOnNhd ℝ T U₀ ∧ T (0, 0) = 2 * Real.pi / ω ∧
      (∀ q ∈ U₀, 0 < T q) ∧
      (∀ q ∈ U₀, fderiv ℝ T q (X q) = 0) ∧
      ∀ q ∈ U₀, q ≠ (0, 0) →
        ∃ γ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X U₀ q γ ∧ Function.Periodic γ (T q) := by
  have hG_small : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0), ‖G ((p.1 : ℂ) + Complex.I * (p.2 : ℂ),
      star ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))‖ < 1 / 4 := by
    let toZZ : ℝ × ℝ → ℂ × ℂ := fun p ↦
      ((p.1 : ℂ) + Complex.I * (p.2 : ℂ), star ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))
    have hre_c : Continuous (fun p : ℝ × ℝ ↦ (p.1 : ℂ) + Complex.I * (p.2 : ℂ)) :=
      (Complex.continuous_ofReal.comp continuous_fst).add
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))
    have hcont : Continuous toZZ := hre_c.prodMk ((starL' ℝ : ℂ ≃L[ℝ] ℂ).continuous.comp hre_c)
    have h0z : toZZ (0, 0) = (0, 0) := by ext <;> simp [toZZ]
    have hG_at : ContinuousAt (fun p : ℝ × ℝ ↦ G (toZZ p)) (0, 0) :=
      ContinuousAt.comp (g := G) (f := toZZ) (by simpa [h0z] using hG_an.continuousAt)
        hcont.continuousAt
    refine hG_at.norm.eventually (Iio_mem_nhds ?_)
    dsimp only
    rw [h0z, hG0, norm_zero]
    norm_num
  obtain ⟨r_sep, hr_sep, hball_sep⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (IsOpen.mem_nhds hU₁ h0) (hX_sep.and hG_small))
  obtain ⟨_, _, V_center, hV_U₁, hV_open, h0_V, hper_V⟩ := hc.1
  obtain ⟨r_V, hr_V, hball_V⟩ := Metric.isOpen_iff.mp hV_open (0, 0) h0_V
  set T_max : ℝ := 4 * Real.pi / ω
  have hT_max : 0 < T_max := div_pos (by linarith [Real.pi_pos]) hω
  have ht₀_lt : 2 * Real.pi / ω < T_max :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω
  have hT_hi_lt : 3 * Real.pi / ω < T_max :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω
  obtain ⟨δ₁, hδ₁, Ψ, hΨ_an, hΨ0_q, hΨt_0, hΨ_ode⟩ :=
    exists_analyticOnNhd_localFlow_zero (hX (0, 0) h0) hX0 hT_max
  let K_box : Set ℝ := Icc (-3 * Real.pi / ω) (3 * Real.pi / ω)
  have hK_sub : K_box ⊆ Ioo (-T_max) T_max := fun t ht ↦ by
    have hneg : -T_max = (-4 * Real.pi) / ω := by dsimp [T_max]; ring
    rw [hneg]
    exact ⟨lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω) ht.1,
      lt_of_le_of_lt ht.2 hT_hi_lt⟩
  have htube : ∀ t ∈ K_box, ∃ r > 0,
      ∀ s ∈ ball t r, ∀ q ∈ ball ((0 : ℝ), (0 : ℝ)) r,
        (s, q) ∈ Ioo (-T_max) T_max ×ˢ ball (0, 0) δ₁ ∧
        Ψ (s, q) ∈ ball (0, 0) (min r_sep r_V) := by
    intro t ht
    have hcont : ContinuousAt Ψ (t, ((0 : ℝ), (0 : ℝ))) :=
      (hΨ_an _ ⟨hK_sub ht, mem_ball_self hδ₁⟩).continuousAt
    have h0_mem : Ψ (t, ((0 : ℝ), (0 : ℝ))) ∈ ball (0, 0) (min r_sep r_V) := by
      rw [hΨt_0 t (hK_sub ht)]; exact mem_ball_self (lt_min hr_sep hr_V)
    have hmem_box : Ioo (-T_max) T_max ×ˢ ball ((0 : ℝ), (0 : ℝ)) δ₁ ∈
        𝓝 (t, ((0 : ℝ), (0 : ℝ))) :=
      IsOpen.mem_nhds (isOpen_Ioo.prod isOpen_ball) ⟨hK_sub ht, mem_ball_self hδ₁⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
      (Filter.Eventually.and hmem_box (hcont.eventually (IsOpen.mem_nhds isOpen_ball h0_mem)))
    exact ⟨r, hr, fun s hs q hq ↦ hball (s, q) (mem_ball.mpr (by
      rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hs) (mem_ball.mp hq)))⟩
  choose r_tb hr_tb hbox_tb using htube
  obtain ⟨s_tb, hs_tb_K, hs_tb_fin, hs_tb_cov⟩ :=
    (isCompact_Icc (a := -3 * Real.pi / ω) (b := 3 * Real.pi / ω)).elim_finite_subcover_image
      (c := fun t ↦ ball t (if ht : t ∈ K_box then r_tb t ht else 1))
      (fun _ _ ↦ isOpen_ball)
      (fun t ht ↦ mem_biUnion ht (by
        have htK : t ∈ K_box := ht
        simp only [htK, ↓reduceDIte]
        exact mem_ball_self (hr_tb t ht)))
  have hδ₂_ex : ∃ δ₂ > 0, δ₂ ≤ δ₁ ∧
      ∀ t ∈ K_box, ∀ q ∈ ball ((0 : ℝ), (0 : ℝ)) δ₂,
        (t, q) ∈ Ioo (-T_max) T_max ×ˢ ball (0, 0) δ₁ ∧
        Ψ (t, q) ∈ ball (0, 0) (min r_sep r_V) := by
    by_cases hs_emp : s_tb = ∅
    · refine ⟨δ₁, hδ₁, le_rfl, fun t ht _ _ ↦ ?_⟩
      have hmem := hs_tb_cov ht; simp [hs_emp] at hmem
    · have hs_ne : hs_tb_fin.toFinset.Nonempty := by
        rw [Set.Finite.toFinset_nonempty]
        exact Set.ne_empty_iff_nonempty.mp hs_emp
      let r_fn : ℝ → ℝ := fun u ↦ if hu : u ∈ K_box then r_tb u hu else 1
      have hr_fn_pos : ∀ u ∈ hs_tb_fin.toFinset, 0 < r_fn u := fun u hu ↦ by
        have hu_K : u ∈ K_box := hs_tb_K (hs_tb_fin.mem_toFinset.mp hu)
        dsimp [r_fn]; split_ifs; exact hr_tb u hu_K
      set δ₂ : ℝ := min δ₁ (hs_tb_fin.toFinset.inf' hs_ne r_fn)
      have hδ₂ : 0 < δ₂ := lt_min hδ₁ ((Finset.lt_inf'_iff hs_ne).mpr hr_fn_pos)
      refine ⟨δ₂, hδ₂, min_le_left _ _, fun t ht q hq ↦ ?_⟩
      have hmem := hs_tb_cov ht; rw [mem_iUnion₂] at hmem
      obtain ⟨u, hu_fin, hu_ball⟩ := hmem
      have hu_K : u ∈ K_box := hs_tb_K hu_fin
      simp only [hu_K, ↓reduceDIte] at hu_ball
      have hu_mem : u ∈ hs_tb_fin.toFinset := hs_tb_fin.mem_toFinset.mpr hu_fin
      have hr_le : δ₂ ≤ r_tb u hu_K := by
        have h1 : δ₂ ≤ hs_tb_fin.toFinset.inf' hs_ne r_fn := min_le_right _ _
        have h2 : hs_tb_fin.toFinset.inf' hs_ne r_fn ≤ r_fn u := Finset.inf'_le r_fn hu_mem
        dsimp [r_fn] at h2; split_ifs at h2; exact h1.trans h2
      exact hbox_tb u hu_K t hu_ball q (ball_subset_ball hr_le hq)
  obtain ⟨δ₂, hδ₂, hδ₂_le, hΨ_box⟩ := hδ₂_ex
  set T_mid : ℝ := 3 * Real.pi / ω
  have hT_mid_pos : 0 < T_mid := div_pos (by linarith [Real.pi_pos]) hω
  have ht₀_Tmid : 2 * Real.pi / ω < T_mid :=
    div_lt_div_of_pos_right (by linarith [Real.pi_pos]) hω
  have hIoo_K : ∀ t ∈ Ioo (-T_mid) T_mid, t ∈ K_box := fun t ht ↦ by
    have hneg : -T_mid = -3 * Real.pi / ω := by dsimp [T_mid]; ring
    exact ⟨by rw [← hneg]; exact ht.1.le, ht.2.le⟩
  obtain ⟨M_R, hMR_an, hMR0, hMR_deriv, hΨ_eq⟩ := exists_holomorphic_separatrix_factor
    hω hr_sep ht₀_Tmid hδ₂ hG_an hG0
    (fun p hp ↦ (hball_sep p hp).2.1)
    (hΨ_an.mono (Set.prod_mono (Ioo_subset_Ioo (neg_le_neg hT_hi_lt.le) hT_hi_lt.le)
      (ball_subset_ball hδ₂_le)))
    (fun t ht q hq ↦ ball_subset_ball (min_le_left _ _) (hΨ_box t (hIoo_K t ht) q hq).2)
    (fun q hq ↦ hΨ0_q q (ball_subset_ball hδ₂_le hq))
    (fun t ht ↦ hΨt_0 t (hK_sub (hIoo_K t ht)))
    (fun q hq t ht ↦ hΨ_ode q (ball_subset_ball hδ₂_le hq) t (hK_sub (hIoo_K t ht)))
  obtain ⟨r_T, T, hr_T, hT_an, hT0, hT_props⟩ :=
    exists_analyticAt_implicit_returnTime hω hMR_an hMR0 hMR_deriv hΨ_eq
  set r_U : ℝ := min (min r_sep r_V) (min δ₂ r_T)
  have hr_U : 0 < r_U := lt_min (lt_min hr_sep hr_V) (lt_min hδ₂ hr_T)
  let U₀ : Set (ℝ × ℝ) :=
    {q ∈ ball (0, 0) r_U | ∀ t ∈ Icc (0 : ℝ) T_mid, Ψ (t, q) ∈ ball (0, 0) r_U}
  have hU₀_open : IsOpen U₀ := by
    rw [isOpen_iff_eventually]
    intro q₀ hq₀
    have htube_q : ∀ t ∈ Icc (0 : ℝ) T_mid, ∃ r > 0,
        ∀ s ∈ ball t r, ∀ q ∈ ball q₀ r, Ψ (s, q) ∈ ball (0, 0) r_U := by
      intro t ht
      have ht_Ioo : t ∈ Ioo (-T_max) T_max :=
        ⟨by linarith [ht.1, hT_max], ht.2.trans_lt hT_hi_lt⟩
      have hq₀_δ₁ : q₀ ∈ ball (0, 0) δ₁ :=
        ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans hδ₂_le) hq₀.1
      have hca : ContinuousAt Ψ (t, q₀) := (hΨ_an (t, q₀) ⟨ht_Ioo, hq₀_δ₁⟩).continuousAt
      obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp
        (hca.eventually (IsOpen.mem_nhds isOpen_ball (hq₀.2 t ht)))
      exact ⟨r, hr, fun s hs q hq ↦ hball (s, q) (mem_ball.mpr (by
        rw [Prod.dist_eq]; exact max_lt (mem_ball.mp hs) (mem_ball.mp hq)))⟩
    choose r_q hr_q hbox_q using htube_q
    obtain ⟨s_q, hs_q_Icc, hs_q_fin, hs_q_cov⟩ :=
      (isCompact_Icc (a := (0 : ℝ)) (b := T_mid)).elim_finite_subcover_image
        (c := fun t ↦ ball t (if ht : t ∈ Icc (0 : ℝ) T_mid then r_q t ht else 1))
        (fun _ _ ↦ isOpen_ball)
        (fun t ht ↦ mem_biUnion ht (by
          simp only [ht, ↓reduceDIte]
          exact mem_ball_self (hr_q t ht)))
    obtain ⟨r_b0, hr_b0, hb0⟩ := Metric.eventually_nhds_iff_ball.mp
      (isOpen_ball.mem_nhds hq₀.1)
    by_cases hs_emp : s_q = ∅
    · refine eventually_of_mem (ball_mem_nhds q₀ hr_b0) fun q hq ↦ ⟨hb0 q hq, fun t ht ↦ ?_⟩
      have hmem := hs_q_cov ht; simp [hs_emp] at hmem
    · have hs_ne : hs_q_fin.toFinset.Nonempty := by
        rw [Set.Finite.toFinset_nonempty]
        exact Set.ne_empty_iff_nonempty.mp hs_emp
      let r_fn : ℝ → ℝ := fun u ↦ if hu : u ∈ Icc (0 : ℝ) T_mid then r_q u hu else 1
      have hr_fn_pos : ∀ u ∈ hs_q_fin.toFinset, 0 < r_fn u := fun u hu ↦ by
        have hu_Icc : u ∈ Icc (0 : ℝ) T_mid := hs_q_Icc (hs_q_fin.mem_toFinset.mp hu)
        dsimp [r_fn]; split_ifs; exact hr_q u hu_Icc
      set r_fin : ℝ := min r_b0 (hs_q_fin.toFinset.inf' hs_ne r_fn)
      have hr_fin : 0 < r_fin := lt_min hr_b0 ((Finset.lt_inf'_iff hs_ne).mpr hr_fn_pos)
      refine eventually_of_mem (ball_mem_nhds q₀ hr_fin) fun q hq ↦
        ⟨hb0 q (ball_subset_ball (min_le_left _ _) hq), fun t ht ↦ ?_⟩
      have hmem := hs_q_cov ht; rw [mem_iUnion₂] at hmem
      obtain ⟨u, hu_fin, hu_ball⟩ := hmem
      have hu_Icc : u ∈ Icc (0 : ℝ) T_mid := hs_q_Icc hu_fin
      simp only [hu_Icc, ↓reduceDIte] at hu_ball
      have hu_mem : u ∈ hs_q_fin.toFinset := hs_q_fin.mem_toFinset.mpr hu_fin
      have hr_le : r_fin ≤ r_q u hu_Icc := by
        have h1 : r_fin ≤ hs_q_fin.toFinset.inf' hs_ne r_fn := min_le_right _ _
        have h2 : hs_q_fin.toFinset.inf' hs_ne r_fn ≤ r_fn u := Finset.inf'_le r_fn hu_mem
        dsimp [r_fn] at h2; split_ifs at h2; exact h1.trans h2
      exact hbox_q u hu_Icc t hu_ball q (ball_subset_ball hr_le hq)
  have hU₀_sub_rU : U₀ ⊆ ball (0, 0) r_U := fun _ h ↦ h.1
  have hU₀_sub_U₁ : U₀ ⊆ U₁ := fun q hq ↦
    (hball_sep q (ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hq.1)).1
  have h0_U₀ : (0, 0) ∈ U₀ := ⟨mem_ball_self hr_U, fun t ht ↦ by
    rw [hΨt_0 t ⟨by linarith [ht.1, hT_max], ht.2.trans_lt hT_hi_lt⟩]; exact mem_ball_self hr_U⟩
  have hX_c1 : ContDiffOn ℝ 1 X U₁ := fun z hz ↦ (hX z hz).contDiffAt.contDiffWithinAt
  have hT_U₀_props : ∀ q ∈ U₀,
      AnalyticAt ℝ T q ∧ T q ∈ Ioo (Real.pi / ω) T_mid ∧
        ∃ ρ_q : ℝ, 0 < ρ_q ∧ Ψ (T q, q) = ρ_q • q := by
    intro q hqU
    have hq_rT : q ∈ ball (0, 0) r_T :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) hqU.1
    obtain ⟨hTq_mem, ρ_q, hρq_pos, hρq_eq⟩ := hT_props q hq_rT
    exact ⟨hT_an q hq_rT, ⟨hTq_mem.1, hTq_mem.2⟩, ⟨ρ_q, hρq_pos, hρq_eq⟩⟩
  have hunique_flow : ∀ (q₀ : ℝ × ℝ), q₀ ∈ ball (0, 0) δ₁ →
      ∀ (η : ℝ → ℝ × ℝ), IsPlanarIntegralCurveIn X U₁ q₀ η →
      ∀ t ∈ Ioo (-T_max) T_max, η t = Ψ (t, q₀) := by
    intro q₀ hq₀ η hη t ht
    let S : Set (Ioo (-T_max) T_max) := {s : Ioo (-T_max) T_max | η s.val = Ψ (s.val, q₀)}
    have hΨ_q_cont : Continuous (fun s : Ioo (-T_max) T_max ↦ Ψ (s.val, q₀)) :=
      hΨ_an.continuousOn.comp_continuous (continuous_subtypeVal.prodMk continuous_const)
        (fun s ↦ ⟨s.property, hq₀⟩)
    have hS_closed : IsClosed S :=
      isClosed_eq (hη.continuous.comp continuous_subtypeVal) hΨ_q_cont
    have hS_open : IsOpen S := isOpen_iff_eventually.mpr fun ⟨t₀, ht₀⟩ ht₀_eq ↦ by
      have ht₀_eq' : η t₀ = Ψ (t₀, q₀) := ht₀_eq
      obtain ⟨K, V, hV_nhds, hLip⟩ :=
        (hX_c1.contDiffAt (hU₁.mem_nhds (hη.2.1 t₀))).exists_lipschitzOnWith
      have hηV : ∀ᶠ s in 𝓝 t₀, HasDerivAt η (X (η s)) s ∧ η s ∈ V :=
        (Eventually.of_forall hη.2.2).and (hη.continuous.continuousAt.preimage_mem_nhds hV_nhds)
      have hΨ_cont_t₀ : ContinuousAt (fun s : ℝ ↦ Ψ (s, q₀)) t₀ :=
        ContinuousAt.comp (g := Ψ) (f := fun s : ℝ ↦ (s, q₀))
          (hΨ_an (t₀, q₀) ⟨ht₀, hq₀⟩).continuousAt (continuousAt_id.prodMk continuousAt_const)
      have hΨV : ∀ᶠ s in 𝓝 t₀,
          HasDerivAt (fun u ↦ Ψ (u, q₀)) (X (Ψ (s, q₀))) s ∧ Ψ (s, q₀) ∈ V :=
        (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht₀) fun _ hs ↦ hΨ_ode q₀ hq₀ _ hs).and
          (hΨ_cont_t₀.preimage_mem_nhds (ht₀_eq' ▸ hV_nhds))
      have hev : ∀ᶠ s in 𝓝 t₀, η s = Ψ (s, q₀) :=
        ODE_solution_unique_of_eventually (v := fun _ ↦ X) (s := fun _ ↦ V)
          (Eventually.of_forall fun _ ↦ hLip) hηV hΨV ht₀_eq'
      have hsub_ca : ContinuousAt (Subtype.val : Ioo (-T_max) T_max → ℝ) ⟨t₀, ht₀⟩ :=
        continuousAt_subtypeVal
      exact hsub_ca.eventually hev
    have : PreconnectedSpace (Ioo (-T_max) T_max) := Subtype.preconnectedSpace isPreconnected_Ioo
    have h0_mem : (⟨0, ⟨neg_lt_zero.mpr hT_max, hT_max⟩⟩ : Ioo (-T_max) T_max) ∈ S :=
      hη.1.trans (hΨ0_q q₀ hq₀).symm
    have hSuniv : S = univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨_, h0_mem⟩
    exact (hSuniv.symm ▸ mem_univ (⟨t, ht⟩ : Ioo (-T_max) T_max) : ⟨t, ht⟩ ∈ S)
  have horbit_all : ∀ q ∈ U₀, q ≠ (0, 0) →
      ∃ γ : ℝ → ℝ × ℝ, IsPlanarIntegralCurveIn X U₀ q γ ∧
        Function.Periodic γ (T q) ∧ orbitMinimalPeriod γ = T q := by
    intro q hqU hqne
    have hq_V : q ∈ V_center \ {(0, 0)} :=
      ⟨hball_V (ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hqU.1), hqne⟩
    obtain ⟨γ, hγ_curve, hγ_surr⟩ := hper_V q hq_V
    have hq_δ₂ : q ∈ ball (0, 0) δ₂ :=
      ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hqU.1
    have hq_δ₁ : q ∈ ball (0, 0) δ₁ := ball_subset_ball hδ₂_le hq_δ₂
    have hγ_eq_Ψ : ∀ t ∈ Ioo (-T_max) T_max, γ t = Ψ (t, q) :=
      hunique_flow q hq_δ₁ γ hγ_curve
    obtain ⟨_, hTq_Ioo, ρ_q, hρq_pos, hΨ_Tq⟩ := hT_U₀_props q hqU
    have hTq_Icc : T q ∈ Icc (0 : ℝ) T_mid :=
      ⟨((div_pos Real.pi_pos hω).trans hTq_Ioo.1).le, hTq_Ioo.2.le⟩
    have hTq_Tmax : T q ∈ Ioo (-T_max) T_max :=
      ⟨by linarith [hTq_Icc.1, hT_max], lt_trans hTq_Ioo.2 hT_hi_lt⟩
    obtain ⟨hρ0, hρ_pos, hρ_cont, hρ_deriv, hθ0, hθ_cont, hθ_deriv, hpolar⟩ :=
      complex_polar_ode_integrates hqne (hX_c1.continuousOn) hγ_curve hγ_surr.ne_center
    have hγ_sep_ball : ∀ t ∈ Icc (0 : ℝ) T_mid, γ t ∈ ball (0, 0) r_sep := fun t ht ↦ by
      rw [hγ_eq_Ψ t ⟨by linarith [ht.1, hT_max], ht.2.trans_lt hT_hi_lt⟩]
      exact ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) (hqU.2 t ht)
    have hθ_bd : ∀ t ∈ Icc (0 : ℝ) T_mid,
        (-5 * ω / 4) * t ≤
          (∫ s in (0 : ℝ)..t,
            ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)) ∧
        (∫ s in (0 : ℝ)..t,
            ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)) ≤
          (-3 * ω / 4) * t := by
      intro t ht
      let ω_ang : ℝ → ℝ := fun s ↦
        ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
      have hω_sub : ∀ s ∈ Icc (0 : ℝ) t, -5 * ω / 4 ≤ ω_ang s ∧ ω_ang s ≤ -3 * ω / 4 := by
        intro s hs
        have hs_sep := hball_sep (γ s) (hγ_sep_ball s ⟨hs.1, hs.2.trans ht.2⟩)
        have hsep_eq := hs_sep.2.1
        have hG_lt := hs_sep.2.2
        dsimp only at hsep_eq hG_lt
        set z : ℂ := ((γ s).1 : ℂ) + Complex.I * ((γ s).2 : ℂ)
        set g_val : ℂ := G (z, star z)
        have hre_g : -1 / 4 ≤ g_val.re ∧ g_val.re ≤ 1 / 4 := by
          have habs := (Complex.abs_re_le_norm g_val).trans hG_lt.le
          exact ⟨by linarith [abs_le.mp habs], by linarith [abs_le.mp habs]⟩
        have hcross := planar_cross_of_complex_sep hsep_eq
        have hγ2_pos : 0 < (γ s).1 ^ 2 + (γ s).2 ^ 2 :=
          prod_sq_sum_pos_of_ne (hγ_surr.ne_center s)
        have hω_eq : ω_ang s = -ω * (1 + g_val.re) := by
          dsimp [ω_ang]; rw [hcross]; field_simp [hγ2_pos.ne']
        rw [hω_eq]
        have hb1 : 0 ≤ ω * (1 / 4 + g_val.re) := mul_nonneg hω.le (by linarith [hre_g.1])
        have hb2 : 0 ≤ ω * (1 / 4 - g_val.re) := mul_nonneg hω.le (by linarith [hre_g.2])
        exact ⟨by linarith, by linarith⟩
      have hω_cont : ContinuousOn ω_ang (Icc 0 t) := by
        have hXγ : Continuous (fun s : ℝ ↦ X (γ s)) :=
          hX_c1.continuousOn.comp_continuous hγ_curve.continuous hγ_curve.2.1
        have hnum : Continuous (fun s : ℝ ↦
            (γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) :=
          ((continuous_fst.comp hγ_curve.continuous).mul (continuous_snd.comp hXγ)).sub
            ((continuous_snd.comp hγ_curve.continuous).mul (continuous_fst.comp hXγ))
        have hden : Continuous (fun s : ℝ ↦ (γ s).1 ^ 2 + (γ s).2 ^ 2) :=
          ((continuous_fst.comp hγ_curve.continuous).pow 2).add
            ((continuous_snd.comp hγ_curve.continuous).pow 2)
        exact (hnum.div hden fun s ↦ (prod_sq_sum_pos_of_ne (hγ_surr.ne_center s)).ne').continuousOn
      have h1 := intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_const)
        (hω_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1)
        (fun s hs ↦ (hω_sub s hs).1)
      have h2 := intervalIntegral.integral_mono_on ht.1
        (hω_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) ht.1)
        (intervalIntegrable_const)
        (fun s hs ↦ (hω_sub s hs).2)
      simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 h2
      exact ⟨by linarith, by linarith⟩
    let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
      ((γ s).1 * (X (γ s)).2 - (γ s).2 * (X (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
    let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (((γ t).1 ^ 2 + (γ t).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))
    have hγ_Tq : γ (T q) = ρ_q • q := (hγ_eq_Ψ (T q) hTq_Tmax).trans hΨ_Tq
    have hpol_Tq : γ (T q) = ρ (T q) • rotPlanarVec q (θ (T q)) := hpolar (T q)
    rw [hγ_Tq] at hpol_Tq
    have hrot_eq : rotPlanarVec q (θ (T q)) = (ρ_q / ρ (T q)) • q := by
      calc rotPlanarVec q (θ (T q))
          = (ρ (T q))⁻¹ • (ρ (T q) • rotPlanarVec q (θ (T q))) := by
            rw [smul_smul, inv_mul_cancel₀ (hρ_pos (T q)).ne', one_smul]
        _ = (ρ (T q))⁻¹ • (ρ_q • q) := by rw [← hpol_Tq]
        _ = (ρ_q / ρ (T q)) • q := by rw [smul_smul, div_eq_inv_mul]
    have hc_pos : (0 : ℝ) < ρ_q / ρ (T q) := div_pos hρq_pos (hρ_pos (T q))
    obtain ⟨hρ_Tq_eq, k, hk⟩ := (rotPlanarVec_eq_smul_iff hqne hc_pos).mp hrot_eq
    have hθ_Tq_bd := hθ_bd (T q) hTq_Icc
    change (-5 * ω / 4) * T q ≤ θ (T q) ∧ θ (T q) ≤ (-3 * ω / 4) * T q at hθ_Tq_bd
    rw [hk] at hθ_Tq_bd
    have hk_eq : k = -1 :=
      int_eq_neg_one_of_period_bounds hω hTq_Ioo.1 hTq_Ioo.2 hθ_Tq_bd.1 hθ_Tq_bd.2
    have hθ_Tq_2pi : θ (T q) = -2 * Real.pi := by rw [hk, hk_eq]; push_cast; ring
    have hray_neg : ∀ c : ℝ, 0 < c → c ≤ max 1 (ρ (T q)) →
        (c • q).1 * (X (c • q)).2 - (c • q).2 * (X (c • q)).1 < 0 := by
      intro c hc_pos hc_le
      have hρ_Tq_val : ρ (T q) = ρ_q :=
        ((div_eq_one_iff_eq (hρ_pos (T q)).ne').mp hρ_Tq_eq).symm
      rw [hρ_Tq_val] at hc_le
      have hcq_sep : c • q ∈ ball (0, 0) r_sep := by
        have hq_sep : q ∈ ball (0, 0) r_sep :=
          ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hqU.1
        have hρq_sep : ρ_q • q ∈ ball (0, 0) r_sep := by
          rw [← hγ_Tq]; exact hγ_sep_ball (T q) hTq_Icc
        rw [mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero] at hq_sep hρq_sep ⊢
        rw [norm_smul, Real.norm_of_nonneg hρq_pos.le] at hρq_sep
        rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hmax_lt : max 1 ρ_q * ‖q‖ < r_sep := by
          rw [max_mul_of_nonneg 1 ρ_q (norm_nonneg q), one_mul]
          exact max_lt hq_sep hρq_sep
        exact (mul_le_mul_of_nonneg_right hc_le (norm_nonneg q)).trans_lt hmax_lt
      have hsep_cq := (hball_sep (c • q) hcq_sep).2.1
      have hG_cq := (hball_sep (c • q) hcq_sep).2.2
      dsimp only at hsep_cq hG_cq
      set zc : ℂ := ((c • q).1 : ℂ) + Complex.I * ((c • q).2 : ℂ)
      have hre_g : -1 / 4 ≤ (G (zc, star zc)).re := by
        have habs := (Complex.abs_re_le_norm (G (zc, star zc))).trans hG_cq.le
        linarith [abs_le.mp habs]
      have hcross := planar_cross_of_complex_sep hsep_cq
      have hcq2 : 0 < (c • q).1 ^ 2 + (c • q).2 ^ 2 :=
        prod_sq_sum_pos_of_ne (smul_ne_zero hc_pos.ne' hqne)
      rw [hcross]
      exact mul_neg_of_neg_of_pos
        (mul_neg_of_neg_of_pos (neg_lt_zero.mpr hω) (by linarith [hre_g])) hcq2
    obtain ⟨hTmin_eq, _⟩ := polar_first_return_eq_one hqne hU₁ hX_c1 hγ_curve hγ_surr.ne_center
      (hγ_surr.orbitMinimalPeriod_pos hγ_curve.continuous)
      (hγ_surr.periodic_orbitMinimalPeriod hγ_curve.continuous)
      (fun _ hT hper ↦ orbitMinimalPeriod_le_of_periodic hT hper)
      ⟨(div_pos Real.pi_pos hω).trans hTq_Ioo.1, hTq_Ioo.2⟩
      hρ_cont.continuousOn (fun t _ ↦ hρ_deriv t) hρ0 (fun t _ ↦ hρ_pos t)
      hθ_cont.continuousOn (fun t _ ↦ (hθ_deriv t).congr_deriv (hθ_deriv t).deriv.symm)
      hθ0 (fun t ht ↦ by
        rw [(hθ_deriv t).deriv]
        have ht_sep := hball_sep (γ t) (hγ_sep_ball t ht)
        have hsep_eq := ht_sep.2.1; have hG_lt := ht_sep.2.2
        dsimp only at hsep_eq hG_lt
        set zt : ℂ := ((γ t).1 : ℂ) + Complex.I * ((γ t).2 : ℂ)
        have hre_g : -1 / 4 ≤ (G (zt, star zt)).re := by
          have habs := (Complex.abs_re_le_norm (G (zt, star zt))).trans hG_lt.le
          linarith [abs_le.mp habs]
        have hcross := planar_cross_of_complex_sep hsep_eq
        have hγ2_pos : 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 :=
          prod_sq_sum_pos_of_ne (hγ_surr.ne_center t)
        rw [hcross]; field_simp [hγ2_pos.ne']
        exact neg_lt_zero.mpr (mul_pos hω (by linarith [hre_g])))
      hθ_Tq_2pi hray_neg (fun t _ ↦ hpolar t)
    have hγ_per_Tq : Function.Periodic γ (T q) :=
      hTmin_eq ▸ hγ_surr.periodic_orbitMinimalPeriod hγ_curve.continuous
    have hTq_lt_mid : T q < T_mid := hTq_Ioo.2
    have hTq_pos : 0 < T q := (div_pos Real.pi_pos hω).trans hTq_Ioo.1
    have hγ_in_rU : ∀ t : ℝ, γ t ∈ ball (0, 0) r_U := fun t ↦ by
      set n : ℤ := ⌊t / T q⌋
      set s : ℝ := t - (n : ℝ) * T q
      have hs0 : 0 ≤ s := by
        have hle : (n : ℝ) * T q ≤ t := by
          have := mul_le_mul_of_nonneg_right (Int.floor_le (t / T q)) hTq_pos.le
          rwa [div_mul_cancel₀ t hTq_pos.ne'] at this
        linarith
      have hs_lt : s < T q := by
        have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / T q)) hTq_pos
        rw [add_mul, one_mul, div_mul_cancel₀ t hTq_pos.ne'] at this
        linarith
      have hγ_ts : γ t = γ s := by
        have hper_n := hγ_per_Tq.int_mul n s
        simpa [s, sub_add_cancel] using hper_n
      rw [hγ_ts, hγ_eq_Ψ s
        ⟨by linarith [hT_max], lt_trans hTq_lt_mid hT_hi_lt |> fun h ↦ lt_trans hs_lt h⟩]
      exact hqU.2 s ⟨hs0, hs_lt.le.trans hTq_lt_mid.le⟩
    have hγ_in_U₀ : ∀ t : ℝ, γ t ∈ U₀ := fun t ↦ by
      refine ⟨hγ_in_rU t, fun τ hτ ↦ ?_⟩
      have hγt_δ₁ : γ t ∈ ball (0, 0) δ₁ :=
        ball_subset_ball (((min_le_right _ _).trans (min_le_left _ _)).trans hδ₂_le) (hγ_in_rU t)
      have hshift_eq : Ψ (τ, γ t) = γ (τ + t) :=
        (hunique_flow (γ t) hγt_δ₁ (fun u ↦ γ (u + t)) (hγ_curve.shift t) τ
          ⟨by linarith [hτ.1, hT_max], hτ.2.trans_lt hT_hi_lt⟩).symm
      rw [hshift_eq]; exact hγ_in_rU (τ + t)
    exact ⟨γ, ⟨hγ_curve.1, hγ_in_U₀, hγ_curve.2.2⟩, hγ_per_Tq, hTmin_eq⟩
  refine ⟨U₀, T, hU₀_open, hU₀_sub_U₁, h0_U₀,
    fun q hq ↦ (hT_U₀_props q hq).1, hT0,
    fun q hq ↦ (div_pos Real.pi_pos hω).trans (hT_U₀_props q hq).2.1.1,
    fun q hq ↦ ?_,
    fun q hq hqne ↦ ⟨(horbit_all q hq hqne).choose, (horbit_all q hq hqne).choose_spec.1,
      (horbit_all q hq hqne).choose_spec.2.1⟩⟩
  by_cases hq0 : q = (0, 0)
  · subst hq0; rw [hX0]; exact map_zero (fderiv ℝ T (0, 0))
  · obtain ⟨γ, hγ_U₀, hγ_per, hγ_Tmin⟩ := horbit_all q hq hq0
    have hT_const : ∀ s : ℝ, T (γ s) = T q := fun s ↦ by
      have hγs_ne : γ s ≠ (0, 0) := fun h0 ↦ hq0 (by
        have hconst0 : IsPlanarIntegralCurveIn X U₁ (γ s) (fun _ ↦ (0, 0)) := by
          rw [h0]
          exact IsPlanarIntegralCurveIn.const_of_isPlanarSingularPt (hU₀_sub_U₁ h0_U₀)
            (isPlanarSingularPt_iff.mpr hX0)
        have hshift := (hγ_U₀.mono_domain hU₀_sub_U₁).shift s
        have heq := congrFun (hshift.eq_of_contDiffOn hU₁ hX_c1 hconst0) (-s)
        simpa [hγ_U₀.1] using heq)
      obtain ⟨γs, hγs_curve, _, hγs_Tmin⟩ := horbit_all (γ s) (hγ_U₀.2.1 s) hγs_ne
      have heq_curves : γs = fun t ↦ γ (t + s) :=
        (hγs_curve.mono_domain hU₀_sub_U₁).eq_of_contDiffOn hU₁ hX_c1
          ((hγ_U₀.mono_domain hU₀_sub_U₁).shift s)
      rw [← hγs_Tmin, heq_curves, orbitMinimalPeriod_shift, hγ_Tmin]
    have hd : HasDerivAt (fun s : ℝ ↦ T (γ s)) (fderiv ℝ T q (X q)) 0 := by
      have hγ0_U₀ : γ 0 ∈ U₀ := by rwa [hγ_U₀.1]
      have hTq_fd : HasFDerivAt T (fderiv ℝ T (γ 0)) (γ 0) :=
        (hT_U₀_props (γ 0) hγ0_U₀).1.differentiableAt.hasFDerivAt
      have h1 : HasDerivAt (fun s : ℝ ↦ T (γ s)) (fderiv ℝ T (γ 0) (X (γ 0))) 0 :=
        hTq_fd.comp_hasDerivAt 0 (hγ_U₀.2.2 0)
      rwa [hγ_U₀.1] at h1
    have hd0 : HasDerivAt (fun s : ℝ ↦ T (γ s)) 0 0 :=
      (hasDerivAt_const 0 (T q)).congr_of_eventuallyEq (Eventually.of_forall hT_const)
    exact hd.unique hd0

end ReturnTimeAssembly

/-! ### 4. Poincaré–Lyapunov Rotational Normal Form and Witnesses -/

section MainPoincareNormalForm

private lemma prod_abs_fst_le_norm (v : ℝ × ℝ) : |v.1| ≤ ‖v‖ :=
  Real.norm_eq_abs v.1 ▸ norm_fst_le v

private lemma prod_abs_snd_le_norm (v : ℝ × ℝ) : |v.2| ≤ ‖v‖ :=
  Real.norm_eq_abs v.2 ▸ norm_snd_le v

private lemma prod_norm_sq_le_sq_sum (v : ℝ × ℝ) : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := by
  have hmax : ‖v‖ = max |v.1| |v.2| := by
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  rw [hmax]
  rcases le_total |v.1| |v.2| with hle | hle
  · rw [max_eq_right hle]; nlinarith [sq_abs v.2, sq_nonneg v.1]
  · rw [max_eq_left hle]; nlinarith [sq_abs v.1, sq_nonneg v.2]

private lemma prod_sq_sum_le_two_norm_sq (v : ℝ × ℝ) : v.1 ^ 2 + v.2 ^ 2 ≤ 2 * ‖v‖ ^ 2 := by
  have h1 := prod_abs_fst_le_norm v
  have h2 := prod_abs_snd_le_norm v
  nlinarith [sq_abs v.1, sq_abs v.2, abs_nonneg v.1, abs_nonneg v.2]

private lemma planar_linear_radial_bound {ω : ℝ} (hω : 0 < ω) {v y : ℝ × ℝ}
    (herr : ‖y - (ω * v.2, -ω * v.1)‖ ≤ (ω / 4) * ‖v‖) :
    v.1 * y.1 + v.2 * y.2 ≤ (ω / 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  have he1 : |y.1 - ω * v.2| ≤ (ω / 4) * ‖v‖ :=
    (Real.norm_eq_abs _ ▸ norm_fst_le (y - (ω * v.2, -ω * v.1))).trans herr
  have he2 : |y.2 + ω * v.1| ≤ (ω / 4) * ‖v‖ := by
    have := (norm_snd_le (y - (ω * v.2, -ω * v.1))).trans herr
    simpa [sub_neg_eq_add, Real.norm_eq_abs] using this
  have h1 : |v.1| ≤ ‖v‖ := prod_abs_fst_le_norm v
  have h2 : |v.2| ≤ ‖v‖ := prod_abs_snd_le_norm v
  have hn_sq : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := prod_norm_sq_le_sq_sum v
  have hid : v.1 * y.1 + v.2 * y.2 = v.1 * (y.1 - ω * v.2) + v.2 * (y.2 + ω * v.1) := by ring
  have hb1 : v.1 * (y.1 - ω * v.2) ≤ (ω / 4) * ‖v‖ ^ 2 := by
    calc v.1 * (y.1 - ω * v.2)
        ≤ |v.1 * (y.1 - ω * v.2)| := le_abs_self _
      _ = |v.1| * |y.1 - ω * v.2| := abs_mul _ _
      _ ≤ ‖v‖ * ((ω / 4) * ‖v‖) := mul_le_mul h1 he1 (abs_nonneg _) (norm_nonneg _)
      _ = (ω / 4) * ‖v‖ ^ 2 := by ring
  have hb2 : v.2 * (y.2 + ω * v.1) ≤ (ω / 4) * ‖v‖ ^ 2 := by
    calc v.2 * (y.2 + ω * v.1)
        ≤ |v.2 * (y.2 + ω * v.1)| := le_abs_self _
      _ = |v.2| * |y.2 + ω * v.1| := abs_mul _ _
      _ ≤ ‖v‖ * ((ω / 4) * ‖v‖) := mul_le_mul h2 he2 (abs_nonneg _) (norm_nonneg _)
      _ = (ω / 4) * ‖v‖ ^ 2 := by ring
  nlinarith

private lemma planar_linear_angular_bound {ω : ℝ} (hω : 0 < ω) {v y : ℝ × ℝ}
    (herr : ‖y - (ω * v.2, -ω * v.1)‖ ≤ (ω / 4) * ‖v‖) :
    v.1 * y.2 - v.2 * y.1 ≤ -(ω / 2) * (v.1 ^ 2 + v.2 ^ 2) := by
  have he1 : |y.1 - ω * v.2| ≤ (ω / 4) * ‖v‖ :=
    (Real.norm_eq_abs _ ▸ norm_fst_le (y - (ω * v.2, -ω * v.1))).trans herr
  have he2 : |y.2 + ω * v.1| ≤ (ω / 4) * ‖v‖ := by
    have := (norm_snd_le (y - (ω * v.2, -ω * v.1))).trans herr
    simpa [sub_neg_eq_add, Real.norm_eq_abs] using this
  have h1 : |v.1| ≤ ‖v‖ := prod_abs_fst_le_norm v
  have h2 : |v.2| ≤ ‖v‖ := prod_abs_snd_le_norm v
  have hn_sq : ‖v‖ ^ 2 ≤ v.1 ^ 2 + v.2 ^ 2 := prod_norm_sq_le_sq_sum v
  have hid : v.1 * y.2 - v.2 * y.1 =
      -ω * (v.1 ^ 2 + v.2 ^ 2) + v.1 * (y.2 + ω * v.1) - v.2 * (y.1 - ω * v.2) := by ring
  have hb1 : v.1 * (y.2 + ω * v.1) ≤ (ω / 4) * ‖v‖ ^ 2 := by
    calc v.1 * (y.2 + ω * v.1)
        ≤ |v.1 * (y.2 + ω * v.1)| := le_abs_self _
      _ = |v.1| * |y.2 + ω * v.1| := abs_mul _ _
      _ ≤ ‖v‖ * ((ω / 4) * ‖v‖) := mul_le_mul h1 he2 (abs_nonneg _) (norm_nonneg _)
      _ = (ω / 4) * ‖v‖ ^ 2 := by ring
  have hb2 : -(v.2 * (y.1 - ω * v.2)) ≤ (ω / 4) * ‖v‖ ^ 2 := by
    calc -(v.2 * (y.1 - ω * v.2))
        ≤ |v.2 * (y.1 - ω * v.2)| := neg_le_abs _
      _ = |v.2| * |y.1 - ω * v.2| := abs_mul _ _
      _ ≤ ‖v‖ * ((ω / 4) * ‖v‖) := mul_le_mul h2 he1 (abs_nonneg _) (norm_nonneg _)
      _ = (ω / 4) * ‖v‖ ^ 2 := by ring
  nlinarith

private lemma exists_ball_filledHull_subset_of_fderiv_rotational
    {Y : ℝ × ℝ → ℝ × ℝ} {Ω_Y U_tgt : Set (ℝ × ℝ)} {ω : ℝ}
    (hΩ_Y : IsOpen Ω_Y) (hU_tgt : IsOpen U_tgt) (h0_tgt : (0, 0) ∈ U_tgt)
    (hY : ContDiffOn ℝ 1 Y Ω_Y) (hcY : IsPlanarCenter Y Ω_Y (0, 0))
    (hω : 0 < ω) (hDY : ∀ v : ℝ × ℝ, fderiv ℝ Y (0, 0) v = (ω * v.2, -ω * v.1)) :
    ∃ r₀ > 0, ball (0, 0) r₀ ⊆ U_tgt ∧
      ∀ q ∈ ball (0, 0) r₀ \ {(0, 0)},
        ∃ γ : ℝ → ℝ × ℝ,
          IsPlanarIntegralCurveIn Y U_tgt q γ ∧
          IsPeriodicOrbitSurrounding (0, 0) γ ∧
          TauCeti.filledHull (Set.range γ) ⊆ U_tgt := by
  obtain ⟨h0_ΩY, hY0_sp, V_Y, hV_Ω, hV_open, h0_V, hper_V⟩ := hcY
  have hY0 : Y (0, 0) = (0, 0) := isPlanarSingularPt_iff.mp hY0_sp
  have hY_fd : HasFDerivAt Y (fderiv ℝ Y (0, 0)) (0, 0) :=
    (hY.differentiableOn one_ne_zero (0, 0) h0_ΩY).differentiableAt
      (IsOpen.mem_nhds hΩ_Y h0_ΩY) |>.hasFDerivAt
  have hlin_err : ∀ᶠ x : ℝ × ℝ in 𝓝 (0, 0),
      ‖Y x - (ω * x.2, -ω * x.1)‖ ≤ (ω / 4) * ‖x‖ := by
    have h1 := hY_fd.isLittleO.def (by positivity : 0 < ω / 4)
    filter_upwards [h1] with x hx
    have hsub0 : x - (0, 0) = x := sub_zero x
    simp only [hY0, hDY, hsub0] at hx
    rw [Prod.mk_zero_zero, sub_zero] at hx
    exact hx
  obtain ⟨r₁, hr₁, hball_r₁⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (IsOpen.mem_nhds (hU_tgt.inter hV_open) ⟨h0_tgt, h0_V⟩) hlin_err)
  set r₂ : ℝ := r₁ / 2
  have hr₂ : 0 < r₂ := half_pos hr₁
  have hclosed_r₂ : closedBall (0, 0) r₂ ⊆ U_tgt ∩ V_Y := fun x hx ↦
    (hball_r₁ x (closedBall_subset_ball (half_lt_self hr₁) hx)).1
  have herr_r₂ : ∀ x ∈ closedBall (0, 0) r₂,
      ‖Y x - (ω * x.2, -ω * x.1)‖ ≤ (ω / 4) * ‖x‖ := fun x hx ↦
    (hball_r₁ x (closedBall_subset_ball (half_lt_self hr₁) hx)).2
  set T_hi : ℝ := 4 * Real.pi / ω + 1
  have hT_hi : 0 < T_hi := by positivity
  set r₀ : ℝ := (r₂ / 2) * Real.exp (-ω * T_hi / 2)
  have hr₀ : 0 < r₀ := by positivity
  have hr₀_lt_r₂ : r₀ < r₂ := by
    have hexp_le : Real.exp (-ω * T_hi / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) hT_hi.le) (by norm_num))
    calc r₀ = (r₂ / 2) * Real.exp (-ω * T_hi / 2) := rfl
      _ ≤ (r₂ / 2) * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = r₂ / 2 := mul_one _
      _ < r₂ := half_lt_self hr₂
  refine ⟨r₀, hr₀, (ball_subset_ball hr₀_lt_r₂.le).trans
    (ball_subset_closedBall.trans (hclosed_r₂.trans inter_subset_left)), ?_⟩
  intro q hq
  obtain ⟨γ, hγ_curve, hγ_surr⟩ := hper_V q ⟨(hclosed_r₂ (closedBall_subset_closedBall
    hr₀_lt_r₂.le (ball_subset_closedBall hq.1))).2, hq.2⟩
  have hq_norm_lt : ‖q‖ < r₀ := by
    have h1 := mem_ball.mp hq.1
    rwa [dist_eq_norm, Prod.mk_zero_zero, sub_zero] at h1
  have hγ_stay_sq : ∀ t ∈ Icc (0 : ℝ) T_hi, (γ t).1 ^ 2 + (γ t).2 ^ 2 < r₂ ^ 2 := by
    let R : ℝ → ℝ := fun t ↦ (γ t).1 ^ 2 + (γ t).2 ^ 2
    have hR0 : R 0 ≤ 2 * ‖q‖ ^ 2 := by
      dsimp [R]; rw [hγ_curve.1]; exact prod_sq_sum_le_two_norm_sq q
    have hR_deriv : ∀ t : ℝ, HasDerivAt R (2 * ((γ t).1 * (Y (γ t)).1 + (γ t).2 * (Y (γ t)).2)) t :=
      fun t ↦ by
        have hd1 := (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t)
        have hd2 := (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t (hγ_curve.2.2 t)
        convert (hd1.pow 2).add (hd2.pow 2) using 1
        · funext s; simp [R]
        · simp; ring
    have hR_gronwall : ∀ t ∈ Icc (0 : ℝ) T_hi,
        (∀ s ∈ Icc (0 : ℝ) t, γ s ∈ closedBall (0, 0) r₂) →
          R t ≤ R 0 * Real.exp (ω * t) := by
      intro t ht hsub_t
      let E_R : ℝ → ℝ := fun s ↦ R s * Real.exp (-ω * s)
      have hE_anti : AntitoneOn E_R (Icc 0 t) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
          (fun s _ ↦ ((hR_deriv s).continuousAt.mul
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousAt
              )).continuousWithinAt)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
        · have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-ω * u))
              (Real.exp (-ω * s) * (-ω)) s := by
            have h1 := (Real.hasDerivAt_exp (-ω * s)).comp s ((hasDerivAt_id' s).const_mul (-ω))
            simpa [Function.comp_def] using h1
          exact ((hR_deriv s).mul hexp_d).differentiableAt.differentiableWithinAt
        · have hexp_d : HasDerivAt (fun u : ℝ ↦ Real.exp (-ω * u))
              (Real.exp (-ω * s) * (-ω)) s := by
            have h1 := (Real.hasDerivAt_exp (-ω * s)).comp s ((hasDerivAt_id' s).const_mul (-ω))
            simpa [Function.comp_def] using h1
          have hdE : HasDerivAt E_R
              (2 * ((γ s).1 * (Y (γ s)).1 + (γ s).2 * (Y (γ s)).2) * Real.exp (-ω * s) +
                R s * (Real.exp (-ω * s) * (-ω))) s :=
            (hR_deriv s).mul hexp_d
          rw [hdE.deriv]
          have hrad := planar_linear_radial_bound hω (herr_r₂ (γ s) (hsub_t s (interior_subset hs)))
          have hsub : 2 * ((γ s).1 * (Y (γ s)).1 + (γ s).2 * (Y (γ s)).2) -
              ((γ s).1 ^ 2 + (γ s).2 ^ 2) * ω ≤ 0 := by linarith
          calc 2 * ((γ s).1 * (Y (γ s)).1 + (γ s).2 * (Y (γ s)).2) * Real.exp (-ω * s) +
              R s * (Real.exp (-ω * s) * (-ω))
              = (2 * ((γ s).1 * (Y (γ s)).1 + (γ s).2 * (Y (γ s)).2) -
                  ((γ s).1 ^ 2 + (γ s).2 ^ 2) * ω) * Real.exp (-ω * s) := by dsimp [R]; ring
            _ ≤ 0 * Real.exp (-ω * s) := mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
            _ = 0 := zero_mul _
      have hle0 := hE_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
      dsimp [E_R] at hle0
      simp only [mul_zero, Real.exp_zero, mul_one] at hle0
      have hmul := mul_le_mul_of_nonneg_right hle0 (Real.exp_pos (ω * t)).le
      rw [mul_assoc, ← Real.exp_add, show -ω * t + ω * t = 0 by ring,
        Real.exp_zero, mul_one] at hmul
      exact hmul
    have hγ_stay_ball : ∀ t ∈ Icc (0 : ℝ) T_hi, γ t ∈ ball (0, 0) r₂ := by
      by_contra hnot
      push Not at hnot
      obtain ⟨t_bad, ht_bad_Icc, ht_bad_out⟩ := hnot
      let B_set : Set ℝ := {t ∈ Icc (0 : ℝ) T_hi | r₂ ≤ ‖γ t‖}
      have hB_bdd : BddBelow B_set := ⟨0, fun _ h ↦ h.1.1⟩
      have hB_ne : B_set.Nonempty := by
        refine ⟨t_bad, ht_bad_Icc, ?_⟩
        rw [mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero] at ht_bad_out
        exact not_lt.mp ht_bad_out
      set t_exit : ℝ := sInf B_set
      have ht_exit_mem : t_exit ∈ B_set :=
        (isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_norm.comp
          hγ_curve.continuous))).sInf_mem hB_ne
      have h_before : ∀ s ∈ Icc (0 : ℝ) t_exit, γ s ∈ closedBall (0, 0) r₂ := by
        intro s hs
        by_cases hst : s = t_exit
        · rw [hst]
          by_contra hgt
          rw [mem_closedBall, dist_eq_norm, Prod.mk_zero_zero, sub_zero, not_le] at hgt
          have hlt_0 : 0 < t_exit := by
            by_contra hs0; have : t_exit = 0 := le_antisymm (not_lt.mp hs0) ht_exit_mem.1.1
            rw [this, hγ_curve.1] at hgt; linarith
          obtain ⟨δ_s, hδ_s, hball_s⟩ := Metric.eventually_nhds_iff_ball.mp
            ((continuous_norm.comp hγ_curve.continuous).continuousAt.eventually
              (Ioi_mem_nhds hgt))
          set s' : ℝ := max 0 (t_exit - δ_s / 2)
          have hs'_lt : s' < t_exit := max_lt hlt_0 (by linarith)
          have hs'_B : s' ∈ B_set := ⟨⟨le_max_left _ _, hs'_lt.le.trans ht_exit_mem.1.2⟩,
            (hball_s s' (mem_ball.mpr (by
              rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs'_lt.le), neg_sub]
              have : t_exit - δ_s / 2 ≤ s' := le_max_right _ _
              linarith))).le⟩
          exact not_le.mpr hs'_lt (csInf_le hB_bdd hs'_B)
        · have hslt : s < t_exit := lt_of_le_of_ne hs.2 hst
          rw [mem_closedBall, dist_eq_norm, Prod.mk_zero_zero, sub_zero]
          by_contra hgt; push Not at hgt
          exact not_le.mpr hslt (csInf_le hB_bdd ⟨⟨hs.1, hslt.le.trans ht_exit_mem.1.2⟩, hgt.le⟩)
      have hR_exit := hR_gronwall t_exit ht_exit_mem.1 h_before
      have hexp_le : Real.exp (ω * t_exit) ≤ Real.exp (ω * T_hi) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_exit_mem.1.2 hω.le)
      have hnorm_sq : r₂ ^ 2 ≤ R t_exit :=
        (sq_le_sq.mpr (by
          rw [abs_of_pos hr₂, abs_of_nonneg (norm_nonneg _)]; exact ht_exit_mem.2)).trans
          (prod_norm_sq_le_sq_sum (γ t_exit))
      have hq_r0_sq : R 0 * Real.exp (ω * T_hi) < 2 * (r₂ / 2) ^ 2 := by
        calc R 0 * Real.exp (ω * T_hi)
            ≤ (2 * ‖q‖ ^ 2) * Real.exp (ω * T_hi) :=
              mul_le_mul_of_nonneg_right hR0 (Real.exp_pos _).le
          _ < (2 * r₀ ^ 2) * Real.exp (ω * T_hi) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
                rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr₀]; exact hq_norm_lt)) two_pos)
                (Real.exp_pos _)
          _ = 2 * (r₂ / 2) ^ 2 * (Real.exp (-ω * T_hi / 2) ^ 2 * Real.exp (ω * T_hi)) := by
              dsimp [r₀]; ring
          _ = 2 * (r₂ / 2) ^ 2 := by
              rw [← Real.exp_natCast_mul, ← Real.exp_add,
                show (2 : ℕ) * (-ω * T_hi / 2) + ω * T_hi = 0 by ring, Real.exp_zero, mul_one]
      have hbad : r₂ ^ 2 < r₂ ^ 2 := calc
        r₂ ^ 2 ≤ R t_exit := hnorm_sq
        _ ≤ R 0 * Real.exp (ω * t_exit) := hR_exit
        _ ≤ R 0 * Real.exp (ω * T_hi) :=
            mul_le_mul_of_nonneg_left hexp_le (by dsimp [R]; positivity)
        _ < 2 * (r₂ / 2) ^ 2 := hq_r0_sq
        _ = r₂ ^ 2 / 2 := by ring
        _ < r₂ ^ 2 := half_lt_self (sq_pos_of_pos hr₂)
      exact lt_irrefl _ hbad
    intro t ht
    have hR_t := hR_gronwall t ht
      (fun s hs ↦ ball_subset_closedBall (hγ_stay_ball s ⟨hs.1, hs.2.trans ht.2⟩))
    have hexp_le : Real.exp (ω * t) ≤ Real.exp (ω * T_hi) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hω.le)
    have hq_r0_sq : R 0 * Real.exp (ω * T_hi) < 2 * (r₂ / 2) ^ 2 := by
      calc R 0 * Real.exp (ω * T_hi)
          ≤ (2 * ‖q‖ ^ 2) * Real.exp (ω * T_hi) :=
            mul_le_mul_of_nonneg_right hR0 (Real.exp_pos _).le
        _ < (2 * r₀ ^ 2) * Real.exp (ω * T_hi) :=
            mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left (sq_lt_sq.mpr (by
              rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hr₀]; exact hq_norm_lt)) two_pos)
              (Real.exp_pos _)
        _ = 2 * (r₂ / 2) ^ 2 * (Real.exp (-ω * T_hi / 2) ^ 2 * Real.exp (ω * T_hi)) := by
            dsimp [r₀]; ring
        _ = 2 * (r₂ / 2) ^ 2 := by
            rw [← Real.exp_natCast_mul, ← Real.exp_add,
              show (2 : ℕ) * (-ω * T_hi / 2) + ω * T_hi = 0 by ring, Real.exp_zero, mul_one]
    calc (γ t).1 ^ 2 + (γ t).2 ^ 2 = R t := rfl
      _ ≤ R 0 * Real.exp (ω * t) := hR_t
      _ ≤ R 0 * Real.exp (ω * T_hi) :=
          mul_le_mul_of_nonneg_left hexp_le (by dsimp [R]; positivity)
      _ < 2 * (r₂ / 2) ^ 2 := hq_r0_sq
      _ = r₂ ^ 2 / 2 := by ring
      _ < r₂ ^ 2 := half_lt_self (sq_pos_of_pos hr₂)
  have hγ_stay : ∀ t ∈ Icc (0 : ℝ) T_hi, γ t ∈ ball (0, 0) r₂ := fun t ht ↦ by
    rw [mem_ball, dist_eq_norm, Prod.mk_zero_zero, sub_zero]
    have hsq := (prod_norm_sq_le_sq_sum (γ t)).trans_lt (hγ_stay_sq t ht)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hr₂.le]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
  obtain ⟨hρ0, hρ_pos, hρ_cont, hρ_deriv, hθ0, hθ_cont, hθ_deriv, hpolar⟩ :=
    complex_polar_ode_integrates hq.2 (hY.continuousOn) hγ_curve hγ_surr.ne_center
  let θ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t,
    ((γ s).1 * (Y (γ s)).2 - (γ s).2 * (Y (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2)
  let ρ : ℝ → ℝ := fun t ↦ Real.sqrt (((γ t).1 ^ 2 + (γ t).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2))
  have hθ_neg_on : ∀ t ∈ Icc (0 : ℝ) T_hi, deriv θ t ≤ -ω / 2 := by
    intro t ht
    rw [(hθ_deriv t).deriv]
    have hcross :=
      planar_linear_angular_bound hω (herr_r₂ (γ t) (ball_subset_closedBall (hγ_stay t ht)))
    have hγ2_pos : 0 < (γ t).1 ^ 2 + (γ t).2 ^ 2 :=
      prod_sq_sum_pos_of_ne (hγ_surr.ne_center t)
    rw [div_le_iff₀ hγ2_pos]
    linarith
  have hθ_Thi : θ T_hi < -2 * Real.pi := by
    have hω_cont : ContinuousOn (fun s ↦ deriv θ s) (Icc 0 T_hi) := by
      have hYγ : Continuous (fun s : ℝ ↦ Y (γ s)) :=
        hY.continuousOn.comp_continuous hγ_curve.continuous hγ_curve.2.1
      have hnum : Continuous (fun s : ℝ ↦
          (γ s).1 * (Y (γ s)).2 - (γ s).2 * (Y (γ s)).1) :=
        ((continuous_fst.comp hγ_curve.continuous).mul (continuous_snd.comp hYγ)).sub
          ((continuous_snd.comp hγ_curve.continuous).mul (continuous_fst.comp hYγ))
      have hden : Continuous (fun s : ℝ ↦ (γ s).1 ^ 2 + (γ s).2 ^ 2) :=
        ((continuous_fst.comp hγ_curve.continuous).pow 2).add
          ((continuous_snd.comp hγ_curve.continuous).pow 2)
      have hq_cont : ContinuousOn (fun s : ℝ ↦
          ((γ s).1 * (Y (γ s)).2 - (γ s).2 * (Y (γ s)).1) / ((γ s).1 ^ 2 + (γ s).2 ^ 2))
          (Icc 0 T_hi) :=
        (hnum.div hden fun s ↦ (prod_sq_sum_pos_of_ne (hγ_surr.ne_center s)).ne').continuousOn
      exact hq_cont.congr fun s _ ↦ (hθ_deriv s).deriv
    have h1 := intervalIntegral.integral_mono_on hT_hi.le
      (hω_cont.intervalIntegrable_of_Icc (μ := MeasureTheory.volume) hT_hi.le)
      intervalIntegrable_const hθ_neg_on
    have hint_eq : (∫ s in (0 : ℝ)..T_hi, deriv θ s) = θ T_hi - θ 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ (hθ_deriv s).congr_deriv
        (hθ_deriv s).deriv.symm) (hω_cont.intervalIntegrable_of_Icc hT_hi.le)
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h1 hint_eq
    have hlt_2pi : (-ω / 2) * T_hi < -2 * Real.pi := by
      dsimp [T_hi]; field_simp [hω.ne']; linarith [Real.pi_pos]
    linarith
  obtain ⟨t_star, ht_star_Icc, ht_star_eq⟩ := intermediate_value_Icc' hT_hi.le hθ_cont.continuousOn
    ⟨hθ_Thi.le, by linarith [Real.pi_pos, hθ0]⟩
  have ht_star_pos : 0 < t_star := by
    by_contra hle; have h0 : t_star = 0 := le_antisymm (not_lt.mp hle) ht_star_Icc.1
    rw [h0, hθ0] at ht_star_eq; linarith [Real.pi_pos]
  have ht_star_lt : t_star < T_hi := by
    refine lt_of_le_of_ne ht_star_Icc.2 fun h_eq ↦ ?_
    rw [h_eq] at ht_star_eq
    linarith
  obtain ⟨hTmin_eq, _⟩ := polar_first_return_eq_one hq.2 hΩ_Y hY hγ_curve hγ_surr.ne_center
    (hγ_surr.orbitMinimalPeriod_pos hγ_curve.continuous)
    (hγ_surr.periodic_orbitMinimalPeriod hγ_curve.continuous)
    (fun _ hT hper ↦ orbitMinimalPeriod_le_of_periodic hT hper)
    ⟨ht_star_pos, ht_star_lt⟩
    hρ_cont.continuousOn (fun t _ ↦ hρ_deriv t) hρ0 (fun t _ ↦ hρ_pos t)
    hθ_cont.continuousOn (fun t _ ↦ (hθ_deriv t).congr_deriv (hθ_deriv t).deriv.symm)
    hθ0 (fun t ht ↦ lt_of_le_of_lt (hθ_neg_on t ht) (by linarith))
    ht_star_eq
    (fun c hc_pos hc_le ↦ by
      have hcq_r2 : c • q ∈ closedBall (0, 0) r₂ := by
        rw [mem_closedBall, dist_eq_norm, Prod.mk_zero_zero, sub_zero,
          norm_smul, Real.norm_of_nonneg hc_pos.le]
        have hρ_q_le : ρ t_star * ‖q‖ ≤ r₂ := by
          have hq2_pos : 0 < q.1 ^ 2 + q.2 ^ 2 := prod_sq_sum_pos_of_ne hq.2
          have hsq : (ρ t_star * ‖q‖) ^ 2 ≤ r₂ ^ 2 := by
            calc (ρ t_star * ‖q‖) ^ 2
                = ρ t_star ^ 2 * ‖q‖ ^ 2 := by ring
              _ = (((γ t_star).1 ^ 2 + (γ t_star).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) * ‖q‖ ^ 2 := by
                  dsimp [ρ]; rw [Real.sq_sqrt (by positivity)]
              _ ≤ (((γ t_star).1 ^ 2 + (γ t_star).2 ^ 2) / (q.1 ^ 2 + q.2 ^ 2)) *
                    (q.1 ^ 2 + q.2 ^ 2) :=
                  mul_le_mul_of_nonneg_left (prod_norm_sq_le_sq_sum q) (by positivity)
              _ = (γ t_star).1 ^ 2 + (γ t_star).2 ^ 2 := div_mul_cancel₀ _ hq2_pos.ne'
              _ ≤ r₂ ^ 2 := (hγ_stay_sq t_star ht_star_Icc).le
          rw [← Real.sqrt_sq (mul_nonneg (hρ_pos t_star).le (norm_nonneg q)),
            ← Real.sqrt_sq hr₂.le]
          exact Real.sqrt_le_sqrt hsq
        have hmax_le : max 1 (ρ t_star) * ‖q‖ ≤ r₂ :=
          max_mul_of_nonneg 1 (ρ t_star) (norm_nonneg q) ▸
            max_le (by simpa using hq_norm_lt.le.trans hr₀_lt_r₂.le) hρ_q_le
        exact (mul_le_mul_of_nonneg_right hc_le (norm_nonneg q)).trans hmax_le
      have hang := planar_linear_angular_bound hω (herr_r₂ (c • q) hcq_r2)
      have hcq2_pos : 0 < (c • q).1 ^ 2 + (c • q).2 ^ 2 :=
        prod_sq_sum_pos_of_ne (smul_ne_zero hc_pos.ne' hq.2)
      exact hang.trans_lt
        (mul_neg_of_neg_of_pos (a := -(ω / 2)) (by linarith) hcq2_pos))
    (fun t _ ↦ hpolar t)
  have hTmin_pos : 0 < orbitMinimalPeriod γ := hγ_surr.orbitMinimalPeriod_pos hγ_curve.continuous
  have hTmin_per : Function.Periodic γ (orbitMinimalPeriod γ) :=
    hγ_surr.periodic_orbitMinimalPeriod hγ_curve.continuous
  have hrange_sub : Set.range γ ⊆ closedBall (0, 0) r₂ := by
    rintro _ ⟨t, rfl⟩
    set n : ℤ := ⌊t / orbitMinimalPeriod γ⌋
    set s : ℝ := t - (n : ℝ) * orbitMinimalPeriod γ
    have hs0 : 0 ≤ s := by
      have := mul_le_mul_of_nonneg_right (Int.floor_le (t / orbitMinimalPeriod γ)) hTmin_pos.le
      rw [div_mul_cancel₀ t hTmin_pos.ne'] at this
      linarith
    have hs_lt : s < orbitMinimalPeriod γ := by
      have := mul_lt_mul_of_pos_right (Int.lt_floor_add_one (t / orbitMinimalPeriod γ)) hTmin_pos
      rw [add_mul, one_mul, div_mul_cancel₀ t hTmin_pos.ne'] at this
      linarith
    have hγ_ts : γ t = γ s := by
      simpa [s, sub_add_cancel] using hTmin_per.int_mul n s
    rw [hγ_ts]
    exact ball_subset_closedBall (hγ_stay s ⟨hs0, hs_lt.le.trans (hTmin_eq ▸ ht_star_Icc.2)⟩)
  have hfill_sub : TauCeti.filledHull (Set.range γ) ⊆ U_tgt := by
    have h1 : TauCeti.filledHull (Set.range γ) ⊆ TauCeti.filledHull (closedBall (0, 0) r₂) :=
      TauCeti.filledHull_mono hrange_sub
    have h2 : TauCeti.filledHull (closedBall ((0 : ℝ), (0 : ℝ)) r₂) ⊆ closedBall (0, 0) r₂ :=
      (TauCeti.filledHull_subset_closedConvexHull (Metric.nonempty_closedBall.mpr hr₂.le)).trans
        (closedConvexHull_min subset_rfl (convex_closedBall ((0 : ℝ), (0 : ℝ)) r₂)
          Metric.isClosed_closedBall)
    exact (h1.trans h2).trans (hclosed_r₂.trans inter_subset_left)
  exact ⟨γ, ⟨hγ_curve.1, fun t ↦ hfill_sub (TauCeti.subset_filledHull ⟨t, rfl⟩), hγ_curve.2.2⟩,
    hγ_surr, hfill_sub⟩

/-- **Poincaré–Lyapunov rotational normal form**: let `Ω ⊆ ℝ²` be open and `X ∈ C^ω(Ω, ℝ²)`.
If `p ∈ Ω` is a non-degenerate planar center of `X` in `Ω`, then there exists a univariate
real-analytic function `f : ℝ → ℝ` at `0` with `f 0 = √(planarJacobianDet X p) > 0` such that
`(X, p)` is locally real-analytically conjugate to `(rotationalVectorField f, (0, 0))`. -/
theorem exists_rotationalNormalForm_of_isNonDegeneratePlanarCenter
    {X : ℝ × ℝ → ℝ × ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hΩ : IsOpen Ω) (_hp : p ∈ Ω) (hX : AnalyticOnNhd ℝ X Ω)
    (hc : IsNonDegeneratePlanarCenter X Ω p) :
    ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f 0 ∧
      0 < f 0 ∧
      f 0 = Real.sqrt (planarJacobianDet X p) ∧
      AreLocallyAnalyticallyConjugateAt X (rotationalVectorField f) p (0, 0) := by
  let ω : ℝ := Real.sqrt (planarJacobianDet X p)
  obtain ⟨Ω_lin, X_lin, hω_pos, hΩ_lin, h0_lin, hX_lin, hc_lin, hXlin0, hDX_lin, hconj_lin⟩ :=
    exists_linearEquiv_rotational_of_isNonDegeneratePlanarCenter hΩ hX hc
  obtain ⟨Φ_sep, G, h0_src, hΦ0, hΦ_an, hΦ_symm_an, _, hG_an, hG0, hsep_ev⟩ :=
    exists_realAnalytic_separatrix_straightening (hX_lin (0, 0) h0_lin) hXlin0 hω_pos hDX_lin
  have hΦ_diffeo : IsAnalyticDiffeomorph Φ_sep := ⟨hΦ_an, hΦ_symm_an⟩
  let U_sep : Set (ℝ × ℝ) := Φ_sep.source ∩ Ω_lin
  have hU_sep_open : IsOpen U_sep := Φ_sep.open_source.inter hΩ_lin
  have h0_Usep : (0, 0) ∈ U_sep := ⟨h0_src, h0_lin⟩
  let Φ_U : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ) := Φ_sep.restrOpen U_sep hU_sep_open
  have hΦU_diffeo : IsAnalyticDiffeomorph Φ_U := hΦ_diffeo.restrOpen U_sep hU_sep_open
  have h0_ΦU_src : (0, 0) ∈ Φ_U.source := by
    rw [OpenPartialHomeomorph.restrOpen_source]; exact ⟨h0_src, h0_Usep⟩
  have hΦU0 : Φ_U (0, 0) = (0, 0) := hΦ0
  have h0_ΦU_tgt : (0, 0) ∈ Φ_U.target := hΦU0 ▸ Φ_U.map_source h0_ΦU_src
  let X₁ : ℝ × ℝ → ℝ × ℝ := fun q ↦ fderiv ℝ Φ_U (Φ_U.symm q) (X_lin (Φ_U.symm q))
  have hX₁_an : AnalyticOnNhd ℝ X₁ Φ_U.target := fun q hq ↦ by
    have hsymm_src := Φ_U.map_target hq
    rw [OpenPartialHomeomorph.restrOpen_source] at hsymm_src
    have hsymm_an := (isAnalyticDiffeomorph_iff.mp hΦU_diffeo).2 q hq
    have hφ_an_symm := (isAnalyticDiffeomorph_iff.mp hΦU_diffeo).1 (Φ_U.symm q) (Φ_U.map_target hq)
    have hcol1 : AnalyticAt ℝ (fun x ↦ fderiv ℝ Φ_U (Φ_U.symm x) (1, 0)) q :=
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((1 : ℝ), (0 : ℝ))).analyticAt _).comp
        (hφ_an_symm.fderiv.comp hsymm_an)
    have hcol2 : AnalyticAt ℝ (fun x ↦ fderiv ℝ Φ_U (Φ_U.symm x) (0, 1)) q :=
      ((ContinuousLinearMap.apply ℝ (ℝ × ℝ) ((0 : ℝ), (1 : ℝ))).analyticAt _).comp
        (hφ_an_symm.fderiv.comp hsymm_an)
    have hXg : AnalyticAt ℝ (fun x ↦ X_lin (Φ_U.symm x)) q :=
      (hX_lin _ hsymm_src.2.2).comp hsymm_an
    have hlin : AnalyticAt ℝ (fun x ↦
        (X_lin (Φ_U.symm x)).1 • fderiv ℝ Φ_U (Φ_U.symm x) (1, 0) +
          (X_lin (Φ_U.symm x)).2 • fderiv ℝ Φ_U (Φ_U.symm x) (0, 1)) q :=
      ((analyticAt_fst.comp hXg).smul hcol1).add ((analyticAt_snd.comp hXg).smul hcol2)
    refine hlin.congr (Eventually.of_forall fun x ↦ ?_)
    dsimp [X₁]
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hconj_sep : AreLocallyAnalyticallyConjugateAt X_lin X₁ (0, 0) (0, 0) :=
    areLocallyAnalyticallyConjugateAt_iff.mpr
      ⟨Φ_U, h0_ΦU_src, hΦU0, hΦU_diffeo,
       hX_lin.mono fun q hq ↦ by
         rw [OpenPartialHomeomorph.restrOpen_source] at hq; exact hq.2.2,
       hX₁_an, fun q hq ↦ by dsimp [X₁]; rw [Φ_U.left_inv hq]⟩
  have hc_X₁ : IsNonDegeneratePlanarCenter X₁ Φ_U.target (0, 0) := by
    have hX₁0 : X₁ (0, 0) = (0, 0) := by
      have hsymm0 : Φ_U.symm (0, 0) = (0, 0) :=
        (congrArg Φ_U.symm hΦU0.symm).trans (Φ_U.left_inv h0_ΦU_src)
      dsimp [X₁]; rw [hsymm0, hXlin0]
      exact map_zero (fderiv ℝ ↑Φ_U (0, 0))
    have hdet_X₁ : planarJacobianDet X₁ (0, 0) ≠ 0 := by
      have hpos : 0 < planarJacobianDet X₁ (0, 0) := by
        have heq_fderiv : ∀ v : ℝ × ℝ, fderiv ℝ X₁ (0, 0) v = (ω * v.2, -ω * v.1) := by
          intro v
          have hX₁_ev : X₁ =ᶠ[𝓝 (0, 0)]
              fun q ↦ fderiv ℝ Φ_sep (Φ_sep.symm q) (X_lin (Φ_sep.symm q)) := by
            have h0_Φtgt : (0, 0) ∈ Φ_sep.target := hΦ0 ▸ Φ_sep.map_source h0_src
            filter_upwards [IsOpen.mem_nhds Φ_U.open_target h0_ΦU_tgt,
              IsOpen.mem_nhds Φ_sep.open_target h0_Φtgt] with q hqU hqsep
            have hsymm_eq : Φ_U.symm q = Φ_sep.symm q := by
              apply Φ_sep.injOn (by
                have h1 := Φ_U.map_target hqU
                rw [OpenPartialHomeomorph.restrOpen_source] at h1; exact h1.1)
                (Φ_sep.map_target hqsep)
              have h2 : Φ_U (Φ_U.symm q) = q := Φ_U.right_inv hqU
              have h3 : Φ_U (Φ_U.symm q) = Φ_sep (Φ_U.symm q) := rfl
              rw [← h3, h2, Φ_sep.right_inv hqsep]
            have hfderiv_eq : fderiv ℝ Φ_U (Φ_U.symm q) = fderiv ℝ Φ_sep (Φ_sep.symm q) := by
              rw [← hsymm_eq]
              exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem
                (IsOpen.mem_nhds Φ_U.open_source (Φ_U.map_target hqU)) fun _ _ ↦ rfl)
            dsimp [X₁]; rw [hfderiv_eq, hsymm_eq]
          have hsep_X₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
              ((X₁ p).1 : ℂ) + Complex.I * ((X₁ p).2 : ℂ) =
                -Complex.I * (ω : ℂ) * ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)) *
                  (1 + G (((p.1 : ℂ) + Complex.I * (p.2 : ℂ)),
                    star ((p.1 : ℂ) + Complex.I * (p.2 : ℂ)))) := by
            filter_upwards [hX₁_ev, hsep_ev] with p hp1 hp2
            rw [hp1]; exact hp2
          have hd_lhs : HasDerivAt
              (fun t : ℝ ↦ ((X₁ (t • v)).1 : ℂ) + Complex.I * ((X₁ (t • v)).2 : ℂ))
              (((fderiv ℝ X₁ (0, 0) v).1 : ℂ) + Complex.I * ((fderiv ℝ X₁ (0, 0) v).2 : ℂ)) 0 := by
            have h1 : HasDerivAt (fun t : ℝ ↦ t • v) v 0 := by
              simpa using (hasDerivAt_id' (0 : ℝ)).smul_const v
            have hX1_0 : HasFDerivAt X₁ (fderiv ℝ X₁ ((0 : ℝ) • v)) ((0 : ℝ) • v) := by
              rw [zero_smul]
              exact (hX₁_an (0, 0) h0_ΦU_tgt).differentiableAt.hasFDerivAt
            have h2 := hX1_0.comp_hasDerivAt 0 h1
            rw [zero_smul] at h2
            have hd1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
              ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h2)
            have hd2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
              ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h2)
            exact hd1.add (hd2.const_mul Complex.I)
          have hd_rhs : HasDerivAt
              (fun t : ℝ ↦ ((X₁ (t • v)).1 : ℂ) + Complex.I * ((X₁ (t • v)).2 : ℂ))
              (-Complex.I * (ω : ℂ) * ((v.1 : ℂ) + Complex.I * (v.2 : ℂ))) 0 := by
            let V_c : ℂ := (v.1 : ℂ) + Complex.I * (v.2 : ℂ)
            let z_lin : ℝ → ℂ := fun t ↦ (t : ℂ) * V_c
            let g_fun : ℝ → ℂ := fun t ↦ (1 : ℂ) + G (z_lin t, star (z_lin t))
            have hz_cont : Continuous z_lin :=
              (Complex.continuous_ofReal.mul continuous_const)
            have hpair_cont : Continuous (fun t : ℝ ↦ (z_lin t, star (z_lin t))) :=
              hz_cont.prodMk ((starL' ℝ : ℂ ≃L[ℝ] ℂ).continuous.comp hz_cont)
            have hpair0 : (z_lin 0, star (z_lin 0)) = ((0 : ℂ), (0 : ℂ)) := by
              ext <;> simp [z_lin]
            have hG0_at : ContinuousAt G (z_lin 0, star (z_lin 0)) := by
              rw [hpair0]; exact hG_an.continuousAt
            have hpair_at : ContinuousAt (fun t : ℝ ↦ (z_lin t, star (z_lin t))) 0 :=
              hpair_cont.continuousAt
            have hG_at : ContinuousAt (fun t : ℝ ↦ G (z_lin t, star (z_lin t))) 0 :=
              ContinuousAt.comp (g := G) (f := fun t : ℝ ↦ (z_lin t, star (z_lin t)))
                hG0_at hpair_at
            have hg_cont : ContinuousAt g_fun 0 := continuousAt_const.add hG_at
            have hg0 : g_fun 0 = 1 := by simp [g_fun, z_lin, hG0]
            have htg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g_fun t) 1 0 := by
              rw [hasDerivAt_iff_tendsto_slope]
              have heq_sl :
                  (fun t : ℝ ↦ (t - 0)⁻¹ • ((t : ℂ) * g_fun t - (0 : ℝ) * g_fun 0)) =ᶠ[𝓝[≠] 0]
                    g_fun := by
                filter_upwards [self_mem_nhdsWithin] with t ht
                have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
                simp only [sub_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.real_smul,
                  Complex.ofReal_inv]
                field_simp [ht_ne]
              rw [← hg0]
              exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_sl.symm
            have hmul := htg.const_mul (-Complex.I * (ω : ℂ) * V_c)
            rw [mul_one] at hmul
            refine hmul.congr_of_eventuallyEq ?_
            have htv : Tendsto (fun t : ℝ ↦ t • v) (𝓝 0) (𝓝 (0, 0)) := by
              have hc : ContinuousAt (fun t : ℝ ↦ t • v) 0 :=
                (continuous_id.smul continuous_const).continuousAt
              have ht := hc.tendsto
              rwa [zero_smul] at ht
            filter_upwards [htv.eventually hsep_X₁] with t ht
            have hz_tv : ((t • v).1 : ℂ) + Complex.I * ((t • v).2 : ℂ) = z_lin t := by
              simp [z_lin, V_c]; ring
            rw [hz_tv] at ht
            dsimp [g_fun, z_lin] at ht ⊢
            rw [ht]
            ring
          have heq_c := hd_lhs.unique hd_rhs
          ext
          · have hre := congrArg Complex.re heq_c
            simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using hre
          · have him := congrArg Complex.im heq_c
            simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using him
        rw [planarJacobianDet_eq_fderiv, heq_fderiv (1, 0), heq_fderiv (0, 1)]
        simp only [mul_zero, mul_neg, neg_mul, sub_neg_eq_add]
        nlinarith [sq_pos_of_pos hω_pos]
      exact hpos.ne'
    have hXlin_c1 : ContDiffOn ℝ 1 X_lin Ω_lin := fun z hz ↦
      (hX_lin z hz).contDiffAt.contDiffWithinAt
    obtain ⟨r₀, hr₀, hr₀_sub, horbit_r₀⟩ := exists_ball_filledHull_subset_of_fderiv_rotational
      hΩ_lin Φ_U.open_source h0_ΦU_src hXlin_c1 hc_lin.1 hω_pos hDX_lin
    let W_tgt : Set (ℝ × ℝ) := Φ_U '' ball (0, 0) r₀
    have hW_tgt_open : IsOpen W_tgt :=
      Φ_U.isOpen_image_of_subset_source isOpen_ball hr₀_sub
    have hW_tgt_sub : W_tgt ⊆ Φ_U.target := by
      rintro _ ⟨x, hx, rfl⟩; exact Φ_U.map_source (hr₀_sub hx)
    have h0_Wtgt : (0, 0) ∈ W_tgt := ⟨(0, 0), mem_ball_self hr₀, hΦU0⟩
    refine ⟨⟨h0_ΦU_tgt, isPlanarSingularPt_iff.mpr hX₁0, W_tgt, hW_tgt_sub, hW_tgt_open, h0_Wtgt,
      fun r hr ↦ ?_⟩, ⟨isPlanarSingularPt_iff.mpr hX₁0, hdet_X₁⟩⟩
    obtain ⟨q, hq_ball, rfl⟩ := hr.1
    have hq_ne : q ≠ (0, 0) := fun h0 ↦ hr.2 (mem_singleton_iff.mpr (by rw [h0, hΦU0]))
    obtain ⟨γ, hγ_curve, hγ_per, hfill_sub⟩ := horbit_r₀ q ⟨hq_ball, hq_ne⟩
    have hpush := hΦU_diffeo.definesPeriodicOrbitSurrounding_of_conj (Y := X₁)
      (fun z hz ↦ by
        have hlinv : Φ_U.symm (Φ_U z) = z := Φ_U.left_inv hz
        dsimp [X₁]
        rw [hlinv])
      hγ_curve hγ_per hfill_sub
    rwa [hΦU0] at hpush
  have hsep_X₁ : ∀ᶠ p : ℝ × ℝ in 𝓝 (0, 0),
      let z : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)
      ((X₁ p).1 : ℂ) + Complex.I * ((X₁ p).2 : ℂ) =
        -Complex.I * (ω : ℂ) * z * (1 + G (z, star z)) := by
    have h0_Φtgt : (0, 0) ∈ Φ_sep.target := hΦ0 ▸ Φ_sep.map_source h0_src
    filter_upwards [IsOpen.mem_nhds Φ_U.open_target h0_ΦU_tgt,
      IsOpen.mem_nhds Φ_sep.open_target h0_Φtgt, hsep_ev] with p hpU hpsep hsep_p
    have hsymm_eq : Φ_U.symm p = Φ_sep.symm p := by
      apply Φ_sep.injOn (by
        have h1 := Φ_U.map_target hpU
        rw [OpenPartialHomeomorph.restrOpen_source] at h1; exact h1.1)
        (Φ_sep.map_target hpsep)
      have h2 : Φ_U (Φ_U.symm p) = p := Φ_U.right_inv hpU
      have h3 : Φ_U (Φ_U.symm p) = Φ_sep (Φ_U.symm p) := rfl
      rw [← h3, h2, Φ_sep.right_inv hpsep]
    have hfderiv_eq : fderiv ℝ Φ_U (Φ_U.symm p) = fderiv ℝ Φ_sep (Φ_sep.symm p) := by
      rw [← hsymm_eq]
      exact Filter.EventuallyEq.fderiv_eq (eventually_of_mem
        (IsOpen.mem_nhds Φ_U.open_source (Φ_U.map_target hpU)) fun _ _ ↦ rfl)
    have hX₁_eq : X₁ p = fderiv ℝ Φ_sep (Φ_sep.symm p) (X_lin (Φ_sep.symm p)) := by
      dsimp [X₁]; rw [hfderiv_eq, hsymm_eq]
    dsimp only at hsep_p ⊢; rw [hX₁_eq]; exact hsep_p
  obtain ⟨U₀, T, hU₀_open, hU₀_sub, h0_U₀, hT_an, hT0, hT_pos, hT_inv, hper_U₀⟩ :=
    exists_analyticOnNhd_returnTime_of_separatrix Φ_U.open_target h0_ΦU_tgt hX₁_an
      hc_X₁ hω_pos (by
        have hsymm0 : Φ_U.symm (0, 0) = (0, 0) :=
          (congrArg Φ_U.symm hΦU0.symm).trans (Φ_U.left_inv h0_ΦU_src)
        dsimp [X₁]; rw [hsymm0, hXlin0]
        exact map_zero (fderiv ℝ ↑Φ_U (0, 0)))
      hG_an hG0 hsep_X₁
  have hDX₁ : ∀ q : ℝ × ℝ, fderiv ℝ X₁ (0, 0) q = (ω * q.2, -ω * q.1) := by
    intro q
    have hd_lhs : HasDerivAt (fun t : ℝ ↦ ((X₁ (t • q)).1 : ℂ) + Complex.I * ((X₁ (t • q)).2 : ℂ))
        (((fderiv ℝ X₁ (0, 0) q).1 : ℂ) + Complex.I * ((fderiv ℝ X₁ (0, 0) q).2 : ℂ)) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • q) q 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const q
      have hX1_0 : HasFDerivAt X₁ (fderiv ℝ X₁ ((0 : ℝ) • q)) ((0 : ℝ) • q) := by
        rw [zero_smul]
        exact (hX₁_an (0, 0) h0_ΦU_tgt).differentiableAt.hasFDerivAt
      have h2 := hX1_0.comp_hasDerivAt 0 h1
      rw [zero_smul] at h2
      have hd1 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h2)
      have hd2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt 0 h2)
      exact hd1.add (hd2.const_mul Complex.I)
    have hd_rhs : HasDerivAt (fun t : ℝ ↦ ((X₁ (t • q)).1 : ℂ) + Complex.I * ((X₁ (t • q)).2 : ℂ))
        (-Complex.I * (ω : ℂ) * ((q.1 : ℂ) + Complex.I * (q.2 : ℂ))) 0 := by
      let Q_c : ℂ := (q.1 : ℂ) + Complex.I * (q.2 : ℂ)
      let z_lin : ℝ → ℂ := fun t ↦ (t : ℂ) * Q_c
      let g_fun : ℝ → ℂ := fun t ↦ (1 : ℂ) + G (z_lin t, star (z_lin t))
      have hz_cont : Continuous z_lin :=
        (Complex.continuous_ofReal.mul continuous_const)
      have hpair_cont : Continuous (fun t : ℝ ↦ (z_lin t, star (z_lin t))) :=
        hz_cont.prodMk ((starL' ℝ : ℂ ≃L[ℝ] ℂ).continuous.comp hz_cont)
      have hpair0 : (z_lin 0, star (z_lin 0)) = ((0 : ℂ), (0 : ℂ)) := by
        ext <;> simp [z_lin]
      have hG0_at : ContinuousAt G (z_lin 0, star (z_lin 0)) := by
        rw [hpair0]; exact hG_an.continuousAt
      have hpair_at : ContinuousAt (fun t : ℝ ↦ (z_lin t, star (z_lin t))) 0 :=
        hpair_cont.continuousAt
      have hG_at : ContinuousAt (fun t : ℝ ↦ G (z_lin t, star (z_lin t))) 0 :=
        ContinuousAt.comp (g := G) (f := fun t : ℝ ↦ (z_lin t, star (z_lin t)))
          hG0_at hpair_at
      have hg_cont : ContinuousAt g_fun 0 := continuousAt_const.add hG_at
      have hg0 : g_fun 0 = 1 := by simp [g_fun, z_lin, hG0]
      have htg : HasDerivAt (fun t : ℝ ↦ (t : ℂ) * g_fun t) 1 0 := by
        rw [hasDerivAt_iff_tendsto_slope]
        have heq_sl :
            (fun t : ℝ ↦ (t - 0)⁻¹ • ((t : ℂ) * g_fun t - (0 : ℝ) * g_fun 0)) =ᶠ[𝓝[≠] 0]
              g_fun := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
          simp only [sub_zero, Complex.ofReal_zero, zero_mul, sub_zero, Complex.real_smul,
            Complex.ofReal_inv]
          field_simp [ht_ne]
        rw [← hg0]
        exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' heq_sl.symm
      have hmul := htg.const_mul (-Complex.I * (ω : ℂ) * Q_c)
      rw [mul_one] at hmul
      refine hmul.congr_of_eventuallyEq ?_
      have htq : Tendsto (fun t : ℝ ↦ t • q) (𝓝 0) (𝓝 (0, 0)) := by
        have hc : ContinuousAt (fun t : ℝ ↦ t • q) 0 :=
          (continuous_id.smul continuous_const).continuousAt
        have ht := hc.tendsto
        rwa [zero_smul] at ht
      filter_upwards [htq.eventually hsep_X₁] with t ht
      have hz_tq : ((t • q).1 : ℂ) + Complex.I * ((t • q).2 : ℂ) = z_lin t := by
        simp [z_lin, Q_c]; ring
      rw [hz_tq] at ht
      dsimp [g_fun, z_lin] at ht ⊢
      rw [ht]
      ring
    have heq_c := hd_lhs.unique hd_rhs
    ext
    · simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.re heq_c
    · simpa [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im] using
        congrArg Complex.im heq_c
  obtain ⟨f, hf_an, hf0, hconj_f⟩ := exists_rotationalNormalForm_of_analytic_returnTime
    hU₀_open h0_U₀ (hX₁_an.mono hU₀_sub)
    (by
      have hsymm0 : Φ_U.symm (0, 0) = (0, 0) :=
        (congrArg Φ_U.symm hΦU0.symm).trans (Φ_U.left_inv h0_ΦU_src)
      dsimp [X₁]; rw [hsymm0, hXlin0]
      exact map_zero (fderiv ℝ ↑Φ_U (0, 0)))
    hω_pos hDX₁ hT_an hT0 hT_pos hT_inv hper_U₀
  exact ⟨f, hf_an, hf0 ▸ hω_pos, hf0, (hconj_lin.trans hconj_sep).trans hconj_f⟩

/-- **Positive benchmark witness**: the concrete non-Hamiltonian reversible center
`nonHamiltonianReversibleField (x, y) = (y + x², -x)` admits a Poincaré–Lyapunov rotational
normal form `rotationalVectorField f` at `(0, 0)` with `f 0 = 1`. -/
theorem exists_rotationalNormalForm_nonHamiltonianReversible :
    ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f 0 ∧
      0 < f 0 ∧
      f 0 = 1 ∧
      AreLocallyAnalyticallyConjugateAt nonHamiltonianReversibleField
        (rotationalVectorField f) (0, 0) (0, 0) := by
  have hX_eq : nonHamiltonianReversibleField = fun q : ℝ × ℝ ↦ (q.2 * (1 + q.1), -q.1) :=
    funext nonHamiltonianReversibleField_def
  have hX_an : AnalyticOnNhd ℝ nonHamiltonianReversibleField univ := fun _ _ ↦ by
    rw [hX_eq]
    exact (analyticAt_snd.mul (analyticAt_const.add analyticAt_fst)).prod analyticAt_fst.neg
  obtain ⟨f, hf_an, hf0_pos, hf0_eq, hconj⟩ :=
    exists_rotationalNormalForm_of_isNonDegeneratePlanarCenter
      isOpen_univ (mem_univ _) hX_an
      isNonDegeneratePlanarCenter_nonHamiltonianReversible
  have hdet1 : Real.sqrt (planarJacobianDet nonHamiltonianReversibleField (0, 0)) = 1 := by
    rw [planarJacobianDet_nonHamiltonianReversibleField_zero, Real.sqrt_one]
  exact ⟨f, hf_an, hf0_pos, hf0_eq.trans hdet1, hconj⟩

/-- **Sharpness witness**: `weakFocusField (x, y) = (y - x * (x² + y²), -x - y * (x² + y²))`
satisfies `det DX(0, 0) = 1 > 0` and `tr DX(0, 0) = 0`, yet admits no local analytic conjugacy to
any rotational normal form `rotationalVectorField f` around `(0, 0)`. -/
theorem not_exists_rotationalNormalForm_weakFocus :
    ¬ ∃ f : ℝ → ℝ,
      AnalyticAt ℝ f 0 ∧
      0 < f 0 ∧
      AreLocallyAnalyticallyConjugateAt weakFocusField
        (rotationalVectorField f) (0, 0) (0, 0) := by
  rintro ⟨f, hf_an, hf0, hconj⟩
  obtain ⟨Ω_f, hΩf_open, h0_Ωf, _, _, _⟩ :=
    isNonDegeneratePlanarCenter_rotationalVectorField hf_an hf0
  obtain ⟨φ, h0_src, hφ0, hφ_diffeo, _, _, hφ_conj⟩ :=
    areLocallyAnalyticallyConjugateAt_iff.mp hconj
  have h0_tgt : (0, 0) ∈ φ.target := hφ0 ▸ φ.map_source h0_src
  have hf_pos_ev : ∀ᶠ q : ℝ × ℝ in 𝓝 (0, 0), 0 < f (q.1 ^ 2 + q.2 ^ 2) := by
    have hc : ContinuousAt (fun q : ℝ × ℝ ↦ f (q.1 ^ 2 + q.2 ^ 2)) (0, 0) :=
      ContinuousAt.comp (g := f) (f := fun q : ℝ × ℝ ↦ q.1 ^ 2 + q.2 ^ 2)
        (by simpa using hf_an.continuousAt) (by fun_prop)
    exact hc.eventually (Ioi_mem_nhds (by simpa using hf0))
  obtain ⟨r_tgt, hr_tgt, hball_tgt⟩ := Metric.eventually_nhds_iff_ball.mp
    (Filter.Eventually.and (IsOpen.mem_nhds (φ.open_target.inter hΩf_open) ⟨h0_tgt, h0_Ωf⟩)
      hf_pos_ev)
  let W_src : Set (ℝ × ℝ) := φ.symm '' ball (0, 0) (r_tgt / 2)
  have hW_open : IsOpen W_src :=
    φ.symm.isOpen_image_of_subset_source isOpen_ball
      (fun x hx ↦ (hball_tgt x (ball_subset_ball (half_le_self hr_tgt.le) hx)).1.1)
  have h0_W : (0, 0) ∈ W_src := ⟨(0, 0), mem_ball_self (half_pos hr_tgt),
    (congrArg φ.symm hφ0.symm).trans (φ.left_inv h0_src)⟩
  have hweak_center : IsPlanarCenter weakFocusField univ (0, 0) := by
    refine ⟨mem_univ _, isPlanarSingularPt_iff.mpr (by simp),
      W_src, subset_univ _, hW_open, h0_W, fun r hr ↦ ?_⟩
    obtain ⟨w, hw_ball, rfl⟩ := hr.1
    have hw_ne : w ≠ (0, 0) := fun h0 ↦ hr.2 (by
      rw [h0]; exact (congrArg φ.symm hφ0.symm).trans (φ.left_inv h0_src))
    have hfill_sub : TauCeti.filledHull (Set.range (rotationalOrbit f w)) ⊆ φ.target := by
      intro z hz
      have hz_sq : z.1 ^ 2 + z.2 ^ 2 ≤ w.1 ^ 2 + w.2 ^ 2 :=
        filledHull_range_rotationalOrbit_subset f w hz
      have hw_norm : max |w.1| |w.2| < r_tgt / 2 := by
        simpa [Prod.norm_def, Real.norm_eq_abs] using mem_ball_zero_iff.mp hw_ball
      have hw1 : |w.1| < r_tgt / 2 := lt_of_le_of_lt (le_max_left _ _) hw_norm
      have hw2 : |w.2| < r_tgt / 2 := lt_of_le_of_lt (le_max_right _ _) hw_norm
      have hw_sq_lt : w.1 ^ 2 + w.2 ^ 2 < r_tgt ^ 2 := by
        nlinarith [sq_abs w.1, sq_abs w.2, abs_nonneg w.1, abs_nonneg w.2]
      have hz1 : |z.1| < r_tgt := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_tgt.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg z.1) (by nlinarith [sq_nonneg z.2])
      have hz2 : |z.2| < r_tgt := by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hr_tgt.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg z.2) (by nlinarith [sq_nonneg z.1])
      have hz_ball : z ∈ ball (0, 0) r_tgt := by
        rw [mem_ball, dist_eq_norm, show z - (0, 0) = z from sub_zero z,
          Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
        exact max_lt hz1 hz2
      exact (hball_tgt z hz_ball).1.1
    have hγ_rot : IsPlanarIntegralCurveIn (rotationalVectorField f)
        φ.target w (rotationalOrbit f w) :=
      ⟨rotationalOrbit_zero f w, fun t ↦ hfill_sub (TauCeti.subset_filledHull ⟨t, rfl⟩),
       fun t ↦ hasDerivAt_rotationalOrbit f w t⟩
    have hper_rot : IsPeriodicOrbitSurrounding (0, 0) (rotationalOrbit f w) :=
      isPeriodicOrbitSurrounding_rotationalOrbit
        (hball_tgt w (ball_subset_ball (half_le_self hr_tgt.le) hw_ball)).2 hw_ne
    have hpush := hφ_diffeo.symm.definesPeriodicOrbitSurrounding_of_conj
      (fun z hz ↦ hφ_diffeo.fderiv_symm_conj hφ_conj hz) hγ_rot hper_rot hfill_sub
    rw [(congrArg φ.symm hφ0.symm).trans (φ.left_inv h0_src)] at hpush
    exact DefinesPeriodicOrbitSurrounding.mono_domain (subset_univ _) hpush
  exact (not_isPlanarCenter_weakFocus univ).2.2 hweak_center

end MainPoincareNormalForm

end Dynamics

-- End of module
