module

public import PaperLib.Analysis.ODE.TypeKComparison
public import Mathlib.Analysis.Calculus.ContDiff.Defs

import PaperLib.Analysis.ODE.AutonomousFlow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Basic.Real.Basic

/-!
# Strong Monotonicity, Monotone Equilibrium Convergence, and Global Cooperative Flows

Building on `PaperLib.Analysis.ODE.TypeKComparison` and
`PaperLib.Analysis.ODE.AutonomousFlow`, this module develops the qualitative asymptotic theory
of cooperative and strongly cooperative autonomous ODEs under standard Lean axioms: Hirsch's strong
monotonicity theorem under irreducible Metzler Jacobians, monotone/antitone and strictly monotone
trajectory propagation, equilibrium convergence of bounded monotone trajectories, global forward
existence and equilibrium convergence on trapped order intervals `[a, b]`, and planar nonlinear /
reducible sharpness witnesses.

## Main declarations

- `ODE.lt_of_forall_isIrreducibleMetzler`, `ODE.lt_of_forall_isMetzler_isIrreducible`,
  `ODE.lt_Ioi_of_forall_isIrreducibleMetzler`.
- `ODE.monotoneOn_of_forall_isMetzler_nonneg_init`,
  `ODE.antitoneOn_of_forall_isMetzler_nonpos_init`,
  `ODE.strictMonoOn_coord_of_forall_isIrreducibleMetzler_nonneg_init`,
  `ODE.strictAntiOn_coord_of_forall_isIrreducibleMetzler_nonpos_init`,
  `ODE.eq_zero_of_tendsto_atTop`, `ODE.exists_tendsto_equilibrium_of_monotoneOn_bounded`,
  `ODE.exists_tendsto_equilibrium_of_antitoneOn_bounded`,
  `ODE.exists_tendsto_equilibrium_Icc_of_forall_isMetzler`,
  `ODE.exists_tendsto_equilibrium_Icc_antitone_of_forall_isMetzler`.
- `ODE.existsUnique_globalForward_Icc_of_isMetzler`,
  `ODE.existsUnique_globalForward_tendsto_equilibrium_of_isMetzler`,
  `ODE.existsUnique_globalForward_antitone_tendsto_of_isMetzler`,
  `ODE.existsUnique_globalForward_strict_tendsto_of_isIrreducibleMetzler`.
- `ODE.exists_irreducibleMetzler_nonlinear_witness_fin_two`,
  `ODE.exists_reducible_metzler_not_strict_monotone_fin_two`.

## Source correspondence

- Morris W. Hirsch, *SIAM J. Math. Anal.* 16 (1985), 423–439; Hal L. Smith, *Monotone Dynamical
  Systems*, Mathematical Surveys and Monographs, vol. 41, AMS, 1995, Chapters 3–4.

## References

* Joshua W. Moore, Trevor C. Dale, Thomas E. Woolley, *Modelling polarity-driven laminar
  patterns in bilayer tissues with mixed signalling mechanisms*, arXiv:2209.06753 (2022) (source
  licensed under CC BY 4.0).
* Related companion mechanization (arXiv:2209.06753):
  https://github.com/joshwillmoore1/Mixed_Signal_mechanisms.
-/

public section

open Filter Set
open scoped Matrix Topology

namespace ODE

/-! ### 1. Strong monotonicity under irreducible Metzler Jacobians (Hirsch) -/

section StrongMonotonicity

private lemma exists_le_apply_eq_succ_of_subset_chain {ι : Type*} [Fintype ι] {f : ℕ → Finset ι}
    (hf : ∀ k, f k ⊆ f (k + 1)) : ∃ k ≤ Fintype.card ι, f k = f (k + 1) := by
  by_contra! hne
  have hcard : ∀ m ≤ Fintype.card ι + 1, m ≤ (f m).card := fun m hm ↦ by
    induction m with
    | zero => exact Nat.zero_le _
    | succ m ih =>
      have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hf m, hne m (by omega)⟩)
      have hih := ih (by omega)
      omega
  have htop := hcard (Fintype.card ι + 1) le_rfl
  have hub := Finset.card_le_univ (f (Fintype.card ι + 1))
  omega

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Hirsch's strong monotonicity theorem under irreducible Metzler Jacobians**:
if `Z ⊆ (ι → ℝ)` is convex, `g` has a continuous Fréchet derivative `J` on `Z` with
`(J z).IsIrreducibleMetzler` for every `z ∈ Z`, and `x, y` solve `u' = g(u)` on `Icc 0 T` with
`x 0 ≤ y 0` and `x 0 ≠ y 0`, then `x t i < y t i` for all `t ∈ Ioc 0 T` and all `i : ι`. -/
theorem lt_of_forall_isIrreducibleMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ_irr : ∀ z ∈ Z, (J z).IsIrreducibleMetzler) (hJ_cont : ContinuousOn J Z)
    {T : ℝ} {x y : ℝ → (ι → ℝ)} (hx_cont : ContinuousOn x (Icc 0 T))
    (hy_cont : ContinuousOn y (Icc 0 T)) (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Z)
    (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Z)
    (hx_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (g (x t)) (Icc 0 T) t)
    (hy_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (g (y t)) (Icc 0 T) t)
    (h0_le : x 0 ≤ y 0) (h0_ne : x 0 ≠ y 0) :
    ∀ t ∈ Ioc 0 T, ∀ i : ι, x t i < y t i := by
  have hJ_metz : ∀ z ∈ Z, (J z).IsMetzler := fun z hz ↦ (hJ_irr z hz).isMetzler
  intro T₁ ⟨hT₁_pos, hT₁_le⟩
  have hx_c1 : ContinuousOn x (Icc 0 T₁) := hx_cont.mono (Icc_subset_Icc_right hT₁_le)
  have hy_c1 : ContinuousOn y (Icc 0 T₁) := hy_cont.mono (Icc_subset_Icc_right hT₁_le)
  have hx_m1 : ∀ t ∈ Icc 0 T₁, x t ∈ Z := fun t ht ↦ hx_mem t ⟨ht.1, ht.2.trans hT₁_le⟩
  have hy_m1 : ∀ t ∈ Icc 0 T₁, y t ∈ Z := fun t ht ↦ hy_mem t ⟨ht.1, ht.2.trans hT₁_le⟩
  have hx_d1 : ∀ t ∈ Ioo 0 T₁, HasDerivAt x (g (x t)) t := fun t ht ↦
    (hx_sol t ⟨ht.1, ht.2.trans_le hT₁_le⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hT₁_le))
  have hy_d1 : ∀ t ∈ Ioo 0 T₁, HasDerivAt y (g (y t)) t := fun t ht ↦
    (hy_sol t ⟨ht.1, ht.2.trans_le hT₁_le⟩).hasDerivAt (Icc_mem_nhds ht.1 (ht.2.trans_le hT₁_le))
  have hle : ∀ t ∈ Icc 0 T₁, x t ≤ y t :=
    monotone_sol_of_forall_isMetzler hZ hg hJ_metz hJ_cont hx_c1 hy_c1 hx_m1 hy_m1
      (fun t ht ↦ (hx_d1 t ht).hasDerivWithinAt) (fun t ht ↦ (hy_d1 t ht).hasDerivWithinAt) h0_le
  obtain ⟨M, _, hJ_bdd⟩ :=
    exists_bound_jacobian_on_segments hZ hJ_cont hT₁_pos.le hx_c1 hy_c1 hx_m1 hy_m1
  have hpersist : ∀ i : ι, ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 T₁ → t ∈ Icc 0 T₁ → s ≤ t →
      x s i < y s i → x t i < y t i := fun i s t hs ht hst hlt_s ↦ by
    let ψ : ℝ → ℝ := fun u ↦ Real.exp (M * u) * (y u i - x u i)
    let ψ' : ℝ → ℝ := fun u ↦
      M * Real.exp (M * u) * (y u i - x u i) + Real.exp (M * u) * (g (y u) i - g (x u) i)
    have hψ_cont : ContinuousOn ψ (Icc 0 T₁) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
        (((continuous_apply i).comp_continuousOn hy_c1).sub
          ((continuous_apply i).comp_continuousOn hx_c1))
    have hψ_deriv : ∀ u ∈ interior (Icc 0 T₁),
        HasDerivWithinAt ψ (ψ' u) (interior (Icc 0 T₁)) u := fun u hu ↦ by
      rw [interior_Icc] at hu
      have hexp : HasDerivAt (fun v ↦ Real.exp (M * v)) (M * Real.exp (M * u)) u := by
        simpa [mul_comm M] using ((hasDerivAt_id' u).const_mul M).exp
      exact (hexp.mul ((hasDerivAt_pi.mp (hy_d1 u hu) i).sub
        (hasDerivAt_pi.mp (hx_d1 u hu) i))).hasDerivWithinAt
    have hψ_nonneg : ∀ u ∈ interior (Icc 0 T₁), 0 ≤ ψ' u := fun u hu ↦ by
      rw [interior_Icc] at hu
      have hu_Icc : u ∈ Icc 0 T₁ := Ioo_subset_Icc_self hu
      obtain ⟨z, hz_seg, h_eq⟩ :=
        exists_segment_coord_sub_eq hZ hg (hx_m1 u hu_Icc) (hy_m1 u hu_Icc) i
      have hzZ : z ∈ Z := hZ.segment_subset (hx_m1 u hu_Icc) (hy_m1 u hu_Icc) hz_seg
      have hdiff_nn : ∀ j : ι, 0 ≤ y u j - x u j := fun j ↦ sub_nonneg.mpr (hle u hu_Icc j)
      have hsum_lb : -M * (y u i - x u i) ≤ ∑ j : ι, J z i j * (y u j - x u j) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        have hdiag : -M * (y u i - x u i) ≤ J z i i * (y u i - x u i) :=
          mul_le_mul_of_nonneg_right ((abs_le.mp (hJ_bdd u hu_Icc z hz_seg i i)).1) (hdiff_nn i)
        have hoff : 0 ≤ ∑ j ∈ Finset.univ.erase i, J z i j * (y u j - x u j) :=
          Finset.sum_nonneg fun j hj ↦ mul_nonneg
            ((hJ_metz z hzZ).offDiag (Ne.symm (Finset.ne_of_mem_erase hj))) (hdiff_nn j)
        linarith
      have hfac : ψ' u = Real.exp (M * u) * (M * (y u i - x u i) + (g (y u) i - g (x u) i)) := by
        dsimp [ψ']; ring
      rw [hfac]; exact mul_nonneg (Real.exp_pos _).le (by linarith)
    have hψ_mono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T₁)
      hψ_cont hψ_deriv hψ_nonneg
    have hψ_t : 0 < ψ t := (mul_pos (Real.exp_pos _) (sub_pos.mpr hlt_s)).trans_le
      (hψ_mono hs ht hst)
    linarith [pos_of_mul_pos_right hψ_t (Real.exp_pos _).le]
  let S : ℝ → Finset ι := fun t ↦ Finset.univ.filter fun i ↦ x t i < y t i
  have hS_mono : ∀ ⦃s t : ℝ⦄, s ∈ Icc 0 T₁ → t ∈ Icc 0 T₁ → s ≤ t → S s ⊆ S t :=
    fun s t hs ht hst i hi ↦ Finset.mem_filter.mpr
      ⟨Finset.mem_univ i, hpersist i hs ht hst (Finset.mem_filter.mp hi).2⟩
  obtain ⟨j₀, hj₀_ne⟩ : ∃ j₀ : ι, x 0 j₀ ≠ y 0 j₀ := not_forall.mp fun hall ↦ h0_ne (funext hall)
  have hj₀_lt : x 0 j₀ < y 0 j₀ := lt_of_le_of_ne (h0_le j₀) hj₀_ne
  let N : ℕ := Fintype.card ι + 3
  have hN_pos : (0 : ℝ) < (N : ℝ) := by dsimp [N]; positivity
  let τ : ℕ → ℝ := fun k ↦ ((min (k + 1) (Fintype.card ι + 2) : ℕ) : ℝ) / (N : ℝ) * T₁
  have hτ_Icc : ∀ k, τ k ∈ Icc 0 T₁ := fun k ↦ by
    have hnum_le : ((min (k + 1) (Fintype.card ι + 2) : ℕ) : ℝ) ≤ (N : ℝ) := by
      dsimp [N]
      exact_mod_cast (min_le_right (k + 1) (Fintype.card ι + 2)).trans (Nat.le_succ _)
    exact ⟨mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN_pos.le) hT₁_pos.le,
      by have := (div_le_one hN_pos).mpr hnum_le; nlinarith⟩
  have hτ_mono : ∀ k, τ k ≤ τ (k + 1) := fun k ↦ by
    dsimp [τ]
    have hmin : ((min (k + 1) (Fintype.card ι + 2) : ℕ) : ℝ) ≤
        ((min (k + 1 + 1) (Fintype.card ι + 2) : ℕ) : ℝ) := by
      exact_mod_cast min_le_min_right (Fintype.card ι + 2) (Nat.le_succ (k + 1))
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmin hN_pos.le) hT₁_pos.le
  obtain ⟨k, hk_le, hSk_eq⟩ := exists_le_apply_eq_succ_of_subset_chain (f := fun m ↦ S (τ m))
    (fun m ↦ hS_mono (hτ_Icc m) (hτ_Icc (m + 1)) (hτ_mono m))
  let a : ℝ := τ k; let b : ℝ := τ (k + 1)
  have hk1 : min (k + 1) (Fintype.card ι + 2) = k + 1 := min_eq_left (by omega)
  have hk2 : min (k + 1 + 1) (Fintype.card ι + 2) = k + 2 := min_eq_left (by omega)
  have ha_val : a = ((k + 1 : ℕ) : ℝ) / (N : ℝ) * T₁ := by dsimp [a, τ]; rw [hk1]
  have hb_val : b = ((k + 2 : ℕ) : ℝ) / (N : ℝ) * T₁ := by dsimp [b, τ]; rw [hk2]
  have ha_pos : 0 < a := by rw [ha_val]; positivity
  have hab_lt : a < b := by
    rw [ha_val, hb_val]
    have hlt_num : ((k + 1 : ℕ) : ℝ) < ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self _
    exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_right hlt_num hN_pos) hT₁_pos
  have hb_lt : b < T₁ := by
    rw [hb_val]
    have hlt_nat : k + 2 < N := by dsimp [N]; omega
    have hlt_N : ((k + 2 : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hlt_nat
    have hdiv_lt := (div_lt_one hN_pos).mpr hlt_N
    nlinarith
  let S₀ : Finset ι := S a
  have hS₀_const : ∀ t ∈ Icc a b, S t = S₀ := fun t ht ↦ by
    have hsub1 : S t ⊆ S (τ (k + 1)) :=
      hS_mono ⟨ha_pos.le.trans ht.1, ht.2.trans hb_lt.le⟩ (hτ_Icc (k + 1)) ht.2
    rw [← hSk_eq] at hsub1
    exact Finset.Subset.antisymm hsub1
      (hS_mono (hτ_Icc k) ⟨ha_pos.le.trans ht.1, ht.2.trans hb_lt.le⟩ ht.1)
  have hj₀_S₀ : j₀ ∈ S₀ :=
    hS_mono ⟨le_rfl, hT₁_pos.le⟩ (hτ_Icc k) ha_pos.le (by simp [S, hj₀_lt])
  have hS₀_univ : S₀ = Finset.univ := by
    by_contra hne_univ
    let t_mid : ℝ := (a + b) / 2
    have ht_mid_ab : t_mid ∈ Ioo a b := ⟨by dsimp [t_mid]; linarith, by dsimp [t_mid]; linarith⟩
    have ht_mid_Ioo : t_mid ∈ Ioo 0 T₁ := ⟨ha_pos.trans ht_mid_ab.1, ht_mid_ab.2.trans hb_lt⟩
    have ht_mid_Icc : t_mid ∈ Icc 0 T₁ := Ioo_subset_Icc_self ht_mid_Ioo
    have hg_eq_outside : ∀ i ∉ S₀, g (x t_mid) i = g (y t_mid) i := fun i hi ↦ by
      have hzero_ab : ∀ t ∈ Icc a b, y t i - x t i = 0 := fun t ht ↦ by
        have hi_t : i ∉ S t := by rwa [hS₀_const t ht]
        have hnot_lt : ¬ (x t i < y t i) := by simpa [S] using hi_t
        linarith [hle t ⟨ha_pos.le.trans ht.1, ht.2.trans hb_lt.le⟩ i]
      have hdiff_d1 : HasDerivAt (fun t ↦ y t i - x t i) (g (y t_mid) i - g (x t_mid) i) t_mid :=
        (hasDerivAt_pi.mp (hy_d1 t_mid ht_mid_Ioo) i).sub
          (hasDerivAt_pi.mp (hx_d1 t_mid ht_mid_Ioo) i)
      have hdiff_d0 : HasDerivAt (fun t ↦ y t i - x t i) 0 t_mid :=
        (hasDerivAt_const t_mid (0 : ℝ)).congr_of_eventuallyEq
          (Filter.eventuallyEq_of_mem (Icc_mem_nhds ht_mid_ab.1 ht_mid_ab.2) hzero_ab)
      linarith [hdiff_d1.unique hdiff_d0]
    let γ : ℝ → (ι → ℝ) := fun θ ↦ (1 - θ) • x t_mid + θ • y t_mid
    have hγ_maps : MapsTo γ (Icc (0 : ℝ) 1) Z := fun θ hθ ↦
      hZ (hx_m1 t_mid ht_mid_Icc) (hy_m1 t_mid ht_mid_Icc)
        (sub_nonneg.mpr hθ.2) hθ.1 (sub_add_cancel 1 θ)
    have hS₀_set_univ : (S₀ : Set ι) ≠ Set.univ := fun hset ↦ hne_univ <| Finset.ext fun i ↦ by
      have hi : i ∈ (Set.univ : Set ι) := trivial
      rw [← hset] at hi
      exact ⟨fun _ ↦ Finset.mem_univ i, fun _ ↦ Finset.mem_coe.mp hi⟩
    obtain ⟨i, hi_not, j, hj_mem, hJ_pos⟩ :=
      (hJ_irr (γ (1 / 2)) (hγ_maps ⟨by norm_num, by norm_num⟩)).exists_pos_of_nonempty_ne_univ
        ⟨j₀, Finset.mem_coe.mpr hj₀_S₀⟩ hS₀_set_univ
    have hyx_j_pos : 0 < y t_mid j - x t_mid j := by
      have hj_St : j ∈ S t_mid := by
        rw [hS₀_const t_mid (Ioo_subset_Icc_self ht_mid_ab)]; simpa using hj_mem
      linarith [(Finset.mem_filter.mp hj_St).2]
    have hyx_i_zero : y t_mid i - x t_mid i = 0 := by
      have hi_St : i ∉ S t_mid := by
        rw [hS₀_const t_mid (Ioo_subset_Icc_self ht_mid_ab)]; simpa using hi_not
      have hnot_lt : ¬ (x t_mid i < y t_mid i) := by simpa [S] using hi_St
      linarith [hle t_mid ht_mid_Icc i]
    have hγ_deriv : ∀ θ : ℝ, HasDerivAt γ (y t_mid - x t_mid) θ := fun θ ↦
      ((((hasDerivAt_const θ (1 : ℝ)).sub (hasDerivAt_id' θ)).smul_const (x t_mid)).add
        ((hasDerivAt_id' θ).smul_const (y t_mid))).congr_deriv
        (by ext m; simp [sub_eq_add_neg, add_comm])
    let h' : ℝ → ℝ := fun θ ↦ ∑ m : ι, J (γ θ) i m * (y t_mid m - x t_mid m)
    let h : ℝ → ℝ := fun θ ↦ (g ∘ γ) θ i
    have hh_deriv_Icc : ∀ θ ∈ Icc (0 : ℝ) 1, HasDerivWithinAt h (h' θ) (Icc 0 1) θ := fun θ hθ ↦
      (hasDerivWithinAt_pi.mp ((hg (γ θ) (hγ_maps hθ)).comp_hasDerivWithinAt θ
        (hγ_deriv θ).hasDerivWithinAt hγ_maps) i).congr_deriv
        (by simp [h', Matrix.mulVec, dotProduct])
    have hterm_nn : ∀ θ ∈ Icc (0 : ℝ) 1, ∀ m : ι, 0 ≤ J (γ θ) i m * (y t_mid m - x t_mid m) :=
      fun θ hθ m ↦ by
        by_cases hmi : m = i
        · subst hmi; simp [hyx_i_zero]
        · exact mul_nonneg ((hJ_metz (γ θ) (hγ_maps hθ)).offDiag (Ne.symm hmi))
            (sub_nonneg.mpr (hle t_mid ht_mid_Icc m))
    have hh'_nn : ∀ θ ∈ Icc (0 : ℝ) 1, 0 ≤ h' θ :=
      fun θ hθ ↦ Finset.sum_nonneg fun m _ ↦ hterm_nn θ hθ m
    have hh_mono : MonotoneOn h (Icc 0 1) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun θ hθ ↦ (hh_deriv_Icc θ hθ).continuousWithinAt)
        (fun θ hθ ↦ (hh_deriv_Icc θ (interior_subset hθ)).mono interior_subset)
        (fun θ hθ ↦ hh'_nn θ (interior_subset hθ))
    have hh_01 : h 0 = h 1 := by
      have h0_eq : γ 0 = x t_mid := by ext m; simp [γ]
      have h1_eq : γ 1 = y t_mid := by ext m; simp [γ]
      simpa [h, h0_eq, h1_eq] using hg_eq_outside i (by simpa using hi_not)
    have hh_const : ∀ θ ∈ Icc (0 : ℝ) 1, h θ = h 0 := fun θ hθ ↦
      le_antisymm ((hh_mono hθ ⟨zero_le_one, le_rfl⟩ hθ.2).trans hh_01.symm.le)
        (hh_mono ⟨le_rfl, zero_le_one⟩ hθ hθ.1)
    have hh_mid_d1 := (hh_deriv_Icc (1 / 2) ⟨by norm_num, by norm_num⟩).hasDerivAt
      (Icc_mem_nhds (by norm_num) (by norm_num))
    have hh_mid_d0 := (hasDerivAt_const (1 / 2 : ℝ) (h 0)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (Icc_mem_nhds (by norm_num) (by norm_num)) hh_const)
    have hh'_mid_zero : h' (1 / 2) = 0 := hh_mid_d1.unique hh_mid_d0
    have hle_sum : J (γ (1 / 2)) i j * (y t_mid j - x t_mid j) ≤ h' (1 / 2) :=
      Finset.single_le_sum (fun m _ ↦ hterm_nn (1 / 2) ⟨by norm_num, by norm_num⟩ m)
        (Finset.mem_univ j)
    linarith [mul_pos hJ_pos hyx_j_pos]
  intro i
  have hi_Sa : i ∈ S a := by change i ∈ S₀; rw [hS₀_univ]; exact Finset.mem_univ i
  have hi_ST₁ : i ∈ S T₁ :=
    hS_mono (hτ_Icc k) ⟨hT₁_pos.le, le_rfl⟩ (hab_lt.le.trans hb_lt.le) hi_Sa
  exact (Finset.mem_filter.mp hi_ST₁).2

/-- **Hirsch's strong monotonicity under an irreducible off-diagonal lower-bound matrix**. -/
theorem lt_of_forall_isMetzler_isIrreducible {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ_cont : ContinuousOn J Z) {A : Matrix ι ι ℝ} (hA : A.IsIrreducible)
    (hA_le : ∀ z ∈ Z, ∀ i j, i ≠ j → A i j ≤ J z i j) {T : ℝ} {x y : ℝ → (ι → ℝ)}
    (hx_cont : ContinuousOn x (Icc 0 T)) (hy_cont : ContinuousOn y (Icc 0 T))
    (hx_mem : ∀ t ∈ Icc 0 T, x t ∈ Z) (hy_mem : ∀ t ∈ Icc 0 T, y t ∈ Z)
    (hx_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt x (g (x t)) (Icc 0 T) t)
    (hy_sol : ∀ t ∈ Ioo 0 T, HasDerivWithinAt y (g (y t)) (Icc 0 T) t)
    (h0_le : x 0 ≤ y 0) (h0_ne : x 0 ≠ y 0) :
    ∀ t ∈ Ioc 0 T, ∀ i : ι, x t i < y t i :=
  lt_of_forall_isIrreducibleMetzler hZ hg
    (fun z hz ↦ hA.isIrreducibleMetzler_of_le_offDiag (hA_le z hz))
    hJ_cont hx_cont hy_cont hx_mem hy_mem hx_sol hy_sol h0_le h0_ne

/-- Global forward (`Ici 0` / `Ioi 0`) version of `ODE.lt_of_forall_isIrreducibleMetzler`. -/
theorem lt_Ioi_of_forall_isIrreducibleMetzler {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ_irr : ∀ z ∈ Z, (J z).IsIrreducibleMetzler) (hJ_cont : ContinuousOn J Z)
    {x y : ℝ → (ι → ℝ)} (hx_mem : ∀ t ∈ Ici (0 : ℝ), x t ∈ Z)
    (hy_mem : ∀ t ∈ Ici (0 : ℝ), y t ∈ Z)
    (hx_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt x (g (x t)) (Ici 0) t)
    (hy_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt y (g (y t)) (Ici 0) t)
    (h0_le : x 0 ≤ y 0) (h0_ne : x 0 ≠ y 0) :
    ∀ t > (0 : ℝ), ∀ i : ι, x t i < y t i := by
  have hx_cont : ContinuousOn x (Ici 0) := fun s hs ↦ (hx_sol s hs).continuousWithinAt
  have hy_cont : ContinuousOn y (Ici 0) := fun s hs ↦ (hy_sol s hs).continuousWithinAt
  exact fun t ht ↦ lt_of_forall_isIrreducibleMetzler hZ hg hJ_irr hJ_cont
    (hx_cont.mono Icc_subset_Ici_self) (hy_cont.mono Icc_subset_Ici_self)
    (fun s hs ↦ hx_mem s hs.1) (fun s hs ↦ hy_mem s hs.1)
    (fun s hs ↦ (hx_sol s hs.1.le).mono Icc_subset_Ici_self)
    (fun s hs ↦ (hy_sol s hs.1.le).mono Icc_subset_Ici_self) h0_le h0_ne t ⟨ht, le_rfl⟩

end StrongMonotonicity

/-! ### 2. Monotone trajectory propagation and equilibrium convergence -/

section MonotoneConvergence

private lemma convex_preimage_neg {ι : Type*} {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z) :
    Convex ℝ {u : ι → ℝ | -u ∈ Z} := fun x hx y hy a b ha hb hab ↦ by
  change -(a • x + b • y) ∈ Z
  rw [neg_add, ← smul_neg, ← smul_neg]
  exact hZ hx hy ha hb hab

private lemma hasDerivWithinAt_shift_Ici {ι : Type*} {g : (ι → ℝ) → (ι → ℝ)} {z : ℝ → (ι → ℝ)}
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t) {d : ℝ} (hd : 0 < d) :
    ∀ u ∈ Ici (0 : ℝ), HasDerivWithinAt (fun v ↦ z (v + d)) (g (z (u + d))) (Ici 0) u :=
  fun u hu ↦ hasDerivWithinAt_pi.mpr fun i ↦ by
    have hud_pos : 0 < u + d := add_pos_of_nonneg_of_pos hu hd
    have hcoord : HasDerivAt (fun t ↦ z t i) (g (z (u + d)) i) (u + d) :=
      (hasDerivWithinAt_pi.mp (hz_sol (u + d) hud_pos.le) i).hasDerivAt (Ici_mem_nhds hud_pos)
    simpa [Function.comp_def] using
      (hcoord.scomp u ((hasDerivAt_id' u).add_const d)).hasDerivWithinAt

private lemma hasDerivWithinAt_pi_neg {ι : Type*} {s : Set ℝ} {t : ℝ} {z : ℝ → (ι → ℝ)}
    {v : ι → ℝ} (hz : HasDerivWithinAt z v s t) :
    HasDerivWithinAt (fun u ↦ -z u) (-v) s t :=
  hasDerivWithinAt_pi.mpr fun i ↦ (hasDerivWithinAt_pi.mp hz i).neg

section Propagation

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma hasFDerivWithinAt_neg_conj {Z : Set (ι → ℝ)}
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    {u : ι → ℝ} (hu : u ∈ {w : ι → ℝ | -w ∈ Z}) :
    HasFDerivWithinAt (fun x ↦ -g (-x))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (J (-u)))) {w : ι → ℝ | -w ∈ Z} u := by
  let negL : (ι → ℝ) →L[ℝ] (ι → ℝ) := -ContinuousLinearMap.id ℝ (ι → ℝ)
  have hmaps : MapsTo negL {w : ι → ℝ | -w ∈ Z} Z := fun _ hx ↦ by simpa [negL] using hx
  have hcomp := ((hg (-u) hu).comp u (negL.hasFDerivAt (x := u)).hasFDerivWithinAt hmaps).neg
  exact hcomp.congr_fderiv (by ext v i; simp [negL])

/-- **Monotone trajectory propagation for cooperative ODEs**: `0 ≤ g (z 0)` implies
`MonotoneOn z (Ici 0)`. -/
theorem monotoneOn_of_forall_isMetzler_nonneg_init {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t) (hinit : 0 ≤ g (z 0)) :
    MonotoneOn z (Ici 0) := by
  have hz_cont : ContinuousOn z (Ici 0) := fun s hs ↦ (hz_sol s hs).continuousWithinAt
  intro s hs t _ hst
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · let d : ℝ := t - s
    have hd : 0 < d := sub_pos.mpr hlt
    have hz0_le_d : z 0 ≤ z d :=
      le_of_forall_isMetzler_deriv_le hZ hg hJ hJ_cont
        continuousOn_const (hz_cont.mono Icc_subset_Ici_self)
        (fun _ _ ↦ hz_mem 0 le_rfl) (fun u hu ↦ hz_mem u hu.1)
        (fun u _ ↦ hasDerivWithinAt_const u _ (z 0))
        (fun u hu ↦ ((hz_sol u hu.1.le).hasDerivAt (Ici_mem_nhds hu.1)).hasDerivWithinAt)
        (fun _ _ i ↦ by have := hinit i; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith)
        le_rfl d ⟨hd.le, le_rfl⟩
    have hcomp_le := monotone_sol_Ici_of_forall_isMetzler hZ hg hJ hJ_cont hz_mem
      (fun u hu ↦ hz_mem (u + d) (add_nonneg hu hd.le)) hz_sol
      (hasDerivWithinAt_shift_Ici hz_sol hd) (by simpa using hz0_le_d) s hs
    simpa [d, add_sub_cancel] using hcomp_le

/-- **Antitone trajectory propagation for cooperative ODEs**: `g (z 0) ≤ 0` implies
`AntitoneOn z (Ici 0)`. -/
theorem antitoneOn_of_forall_isMetzler_nonpos_init {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t) (hinit : g (z 0) ≤ 0) :
    AntitoneOn z (Ici 0) := by
  have hmono := monotoneOn_of_forall_isMetzler_nonneg_init (convex_preimage_neg hZ)
    (fun _ hu ↦ hasFDerivWithinAt_neg_conj hg hu)
    (fun _ hu ↦ hJ _ hu) (hJ_cont.comp continuous_neg.continuousOn fun _ hx ↦ hx)
    (z := fun t ↦ -z t) (fun t ht ↦ by simpa using hz_mem t ht)
    (fun t ht ↦ by simpa using hasDerivWithinAt_pi_neg (hz_sol t ht))
    (fun i ↦ by simpa using neg_nonneg.mpr (hinit i))
  exact fun s hs t ht hst i ↦ neg_le_neg_iff.mp (hmono hs ht hst i)

/-- **Strict coordinatewise monotonicity under irreducible Metzler Jacobians**: if `0 ≤ g (z 0)`
and `g (z 0) ≠ 0`, then every coordinate `t ↦ z t i` is strictly increasing on `Ici 0`. -/
theorem strictMonoOn_coord_of_forall_isIrreducibleMetzler_nonneg_init {Z : Set (ι → ℝ)}
    (hZ : Convex ℝ Z) {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ_irr : ∀ z ∈ Z, (J z).IsIrreducibleMetzler) (hJ_cont : ContinuousOn J Z)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hinit : 0 ≤ g (z 0)) (hne : g (z 0) ≠ 0) :
    ∀ i : ι, StrictMonoOn (fun t ↦ z t i) (Ici 0) := by
  have hJ : ∀ z ∈ Z, (J z).IsMetzler := fun x hx ↦ (hJ_irr x hx).isMetzler
  have hmono := monotoneOn_of_forall_isMetzler_nonneg_init hZ hg hJ hJ_cont hz_mem hz_sol hinit
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : ι, g (z 0) j₀ ≠ 0 := not_forall.mp fun hall ↦ hne (funext hall)
  have h0_Ici : (0 : ℝ) ∈ Ici (0 : ℝ) := mem_Ici.mpr le_rfl
  have hstep0 : ∀ {d : ℝ}, 0 < d → ∀ k : ι, z 0 k < z d k := fun {d} hd k ↦ by
    have hex : ∃ t₁ ∈ Ioc 0 (d / 2), z 0 ≠ z t₁ := by
      by_contra! hconst
      have hslope := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl (0 : ℝ))).mp
        ((hasDerivWithinAt_pi.mp (hz_sol 0 le_rfl) j₀).mono Ioi_subset_Ici_self)
      have hzero : Tendsto (slope (fun t ↦ z t j₀) 0) (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (by
          filter_upwards [Ioo_mem_nhdsGT (half_pos hd)] with t ht
          have hzt : z t = z 0 := (hconst t ⟨ht.1, ht.2.le⟩).symm
          simp [slope_def_field, hzt])
      exact hj₀ (tendsto_nhds_unique hslope hzero)
    obtain ⟨t₁, ht₁, hne₁⟩ := hex
    have h0_le_t1 : z 0 ≤ z (0 + t₁) := by
      simpa using hmono h0_Ici (mem_Ici.mpr ht₁.1.le) ht₁.1.le
    have h0_ne_t1 : z 0 ≠ z (0 + t₁) := by simpa using hne₁
    have hlt := lt_Ioi_of_forall_isIrreducibleMetzler hZ hg hJ_irr hJ_cont hz_mem
      (fun u hu ↦ hz_mem (u + t₁) (add_nonneg hu ht₁.1.le)) hz_sol
      (hasDerivWithinAt_shift_Ici hz_sol ht₁.1) h0_le_t1 h0_ne_t1
      (d - t₁) (by linarith [ht₁.2]) k
    have hdt1_nn : (0 : ℝ) ≤ d - t₁ := by linarith [ht₁.2]
    exact (hmono h0_Ici (mem_Ici.mpr hdt1_nn) hdt1_nn k).trans_lt
      (by simpa [sub_add_cancel] using hlt)
  intro i s hs t _ hst
  let d : ℝ := t - s
  have hd : 0 < d := sub_pos.mpr hst
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simpa [d] using hstep0 hd i
  · have h0_le_d : z 0 ≤ z (0 + d) := by
      simpa using hmono h0_Ici (mem_Ici.mpr hd.le) hd.le
    have h0_ne_d : z 0 ≠ z (0 + d) := fun h ↦
      (hstep0 hd j₀).ne (by simpa using congrFun h j₀)
    have hlt := lt_Ioi_of_forall_isIrreducibleMetzler hZ hg hJ_irr hJ_cont hz_mem
      (fun u hu ↦ hz_mem (u + d) (add_nonneg hu hd.le)) hz_sol
      (hasDerivWithinAt_shift_Ici hz_sol hd) h0_le_d h0_ne_d s hs_pos i
    simpa [d, add_sub_cancel] using hlt

/-- **Strict coordinatewise antitonicity under irreducible Metzler Jacobians**: if `g (z 0) ≤ 0`
and `g (z 0) ≠ 0`, then every coordinate `t ↦ z t i` is strictly decreasing on `Ici 0`. -/
theorem strictAntiOn_coord_of_forall_isIrreducibleMetzler_nonpos_init {Z : Set (ι → ℝ)}
    (hZ : Convex ℝ Z) {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ_irr : ∀ z ∈ Z, (J z).IsIrreducibleMetzler) (hJ_cont : ContinuousOn J Z)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hinit : g (z 0) ≤ 0) (hne : g (z 0) ≠ 0) :
    ∀ i : ι, StrictAntiOn (fun t ↦ z t i) (Ici 0) := by
  have hsm := strictMonoOn_coord_of_forall_isIrreducibleMetzler_nonneg_init
    (convex_preimage_neg hZ) (fun _ hu ↦ hasFDerivWithinAt_neg_conj hg hu)
    (fun _ hu ↦ hJ_irr _ hu) (hJ_cont.comp continuous_neg.continuousOn fun _ hx ↦ hx)
    (z := fun t ↦ -z t) (fun t ht ↦ by simpa using hz_mem t ht)
    (fun t ht ↦ by simpa using hasDerivWithinAt_pi_neg (hz_sol t ht))
    (fun k ↦ by simpa using neg_nonneg.mpr (hinit k))
    (fun h0 ↦ hne (neg_eq_zero.mp (by simpa using h0)))
  exact fun i s hs t ht hst ↦ neg_lt_neg_iff.mp (hsm i hs ht hst)

end Propagation

section EquilibriumLimit

/-- **Equilibrium vanishing at asymptotic trajectory limits**: if `g` is continuous on `Z` and a
forward solution `z` in `Z` converges as `t → +∞` to `z_inf ∈ Z`, then `g z_inf = 0`. -/
theorem eq_zero_of_tendsto_atTop {ι : Type*} {Z : Set (ι → ℝ)} {g : (ι → ℝ) → (ι → ℝ)}
    (hg_cont : ContinuousOn g Z) {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    {z_inf : ι → ℝ} (hz_inf : z_inf ∈ Z) (htend : Tendsto z atTop (𝓝 z_inf)) :
    g z_inf = 0 := by
  ext i
  have hzi_cont : ContinuousOn (fun s ↦ z s i) (Ici 0) :=
    fun s hs ↦ (hasDerivWithinAt_pi.mp (hz_sol s hs) i).continuousWithinAt
  have hmvt : ∀ n : ℕ, ∃ c ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
      g (z c) i = z ((n : ℝ) + 1) i - z (n : ℝ) i := fun n ↦ by
    have hsub : Icc (n : ℝ) ((n : ℝ) + 1) ⊆ Ici 0 := fun s hs ↦ (Nat.cast_nonneg n).trans hs.1
    have hderiv_i : ∀ t ∈ Ioo (n : ℝ) ((n : ℝ) + 1),
        HasDerivAt (fun s ↦ z s i) (g (z t) i) t := fun t ht ↦ by
      have ht_pos : 0 < t := (Nat.cast_nonneg n).trans_lt ht.1
      exact (hasDerivWithinAt_pi.mp (hz_sol t ht_pos.le) i).hasDerivAt (Ici_mem_nhds ht_pos)
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ z s i) (fun s ↦ g (z s) i)
      (lt_add_one (n : ℝ)) (hzi_cont.mono hsub) hderiv_i
    exact ⟨c, hc, by simpa [add_sub_cancel_left] using hslope⟩
  choose c hc_mem hc_eq using hmvt
  have hc_atTop : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hc_mem n).1.le) tendsto_natCast_atTop_atTop
  have hzc_nhdsWithin : Tendsto (fun n ↦ z (c n)) atTop (𝓝[Z] z_inf) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (htend.comp hc_atTop)
      (Eventually.of_forall fun n ↦ hz_mem (c n) ((Nat.cast_nonneg n).trans (hc_mem n).1.le))
  have hgi_tend : Tendsto (fun n ↦ g (z (c n)) i) atTop (𝓝 (g z_inf i)) :=
    ((continuous_apply i).continuousAt.tendsto.comp (hg_cont z_inf hz_inf)).comp hzc_nhdsWithin
  have h1 : Tendsto (fun n : ℕ ↦ z ((n : ℝ) + 1) i) atTop (𝓝 (z_inf i)) :=
    ((continuous_apply i).continuousAt.tendsto.comp htend).comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h2 : Tendsto (fun n : ℕ ↦ z (n : ℝ) i) atTop (𝓝 (z_inf i)) :=
    ((continuous_apply i).continuousAt.tendsto.comp htend).comp tendsto_natCast_atTop_atTop
  exact tendsto_nhds_unique hgi_tend
    ((by simpa using h1.sub h2 : Tendsto _ atTop (𝓝 (0 : ℝ))).congr fun n ↦ (hc_eq n).symm)

/-- **Monotone bounded trajectory convergence to equilibrium** in a closed set `Z`. -/
theorem exists_tendsto_equilibrium_of_monotoneOn_bounded {ι : Type*} {Z : Set (ι → ℝ)}
    (hZ_closed : IsClosed Z) {g : (ι → ℝ) → (ι → ℝ)} (hg_cont : ContinuousOn g Z)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hz_mono : MonotoneOn z (Ici 0)) (hbdd : ∃ b : ι → ℝ, ∀ t ∈ Ici (0 : ℝ), z t ≤ b) :
    ∃ z_inf ∈ Z, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧ ∀ t ∈ Ici (0 : ℝ), z t ≤ z_inf := by
  rcases hbdd with ⟨b, hb⟩
  let f : ι → ℝ → ℝ := fun i t ↦ z (max t 0) i
  have hf_mono : ∀ i : ι, Monotone (f i) := fun i s t hst ↦
    hz_mono (le_max_right s 0) (le_max_right t 0) (max_le_max_right 0 hst) i
  have hf_bdd : ∀ i : ι, BddAbove (Set.range (f i)) := fun i ↦
    ⟨b i, by rintro _ ⟨t, rfl⟩; exact hb (max t 0) (le_max_right t 0) i⟩
  let z_inf : ι → ℝ := fun i ↦ ⨆ t : ℝ, f i t
  have htend : Tendsto z atTop (𝓝 z_inf) := tendsto_pi_nhds.mpr fun i ↦
    (tendsto_atTop_ciSup (hf_mono i) (hf_bdd i)).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; simp [f, max_eq_left ht])
  have hz_inf_Z : z_inf ∈ Z := hZ_closed.mem_of_tendsto htend
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hz_mem t ht)
  refine ⟨z_inf, hz_inf_Z, htend, eq_zero_of_tendsto_atTop hg_cont hz_mem hz_sol hz_inf_Z htend,
    fun t ht i ↦ ?_⟩
  have hft : z t i = f i t := by simp [f, max_eq_left ht]
  exact hft ▸ le_ciSup (hf_bdd i) t

/-- **Antitone bounded-below trajectory convergence to equilibrium** in a closed set `Z`. -/
theorem exists_tendsto_equilibrium_of_antitoneOn_bounded {ι : Type*} {Z : Set (ι → ℝ)}
    (hZ_closed : IsClosed Z) {g : (ι → ℝ) → (ι → ℝ)} (hg_cont : ContinuousOn g Z)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hz_anti : AntitoneOn z (Ici 0)) (hbdd : ∃ a : ι → ℝ, ∀ t ∈ Ici (0 : ℝ), a ≤ z t) :
    ∃ z_inf ∈ Z, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧ ∀ t ∈ Ici (0 : ℝ), z_inf ≤ z t := by
  rcases hbdd with ⟨a, ha⟩
  obtain ⟨w, hwZ, hwtend, hw0, hwle⟩ := exists_tendsto_equilibrium_of_monotoneOn_bounded
    (hZ_closed.preimage continuous_neg)
    (continuous_neg.continuousOn.comp (hg_cont.comp continuous_neg.continuousOn fun _ hx ↦ hx)
      (mapsTo_univ _ _))
    (z := fun t ↦ -z t) (fun t ht ↦ by simpa using hz_mem t ht)
    (fun t ht ↦ by simpa using hasDerivWithinAt_pi_neg (hz_sol t ht))
    (fun s hs t ht hst i ↦ neg_le_neg (hz_anti hs ht hst i))
    ⟨-a, fun t ht i ↦ neg_le_neg (ha t ht i)⟩
  exact ⟨-w, hwZ, by simpa using hwtend.neg, neg_eq_zero.mp (by simpa using hw0),
    fun t ht i ↦ by simpa using neg_le_neg (hwle t ht i)⟩

/-- **Order-interval monotone equilibrium convergence for cooperative ODEs**: if `Set.Icc a b ⊆ Z`,
`0 ≤ g a`, `g b ≤ 0`, `z 0 ∈ Set.Icc a b`, and `0 ≤ g (z 0)`, then `z` is monotone on `Ici 0`,
stays in `Set.Icc a b`, and converges to an equilibrium `z_inf ∈ Set.Icc a b`. -/
theorem exists_tendsto_equilibrium_Icc_of_forall_isMetzler {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z) {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z)
    {a b : ι → ℝ} (hIcc : Set.Icc a b ⊆ Z) (hga : 0 ≤ g a) (hgb : g b ≤ 0)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hz0 : z 0 ∈ Set.Icc a b) (hinit : 0 ≤ g (z 0)) :
    MonotoneOn z (Ici 0) ∧
      ∃ z_inf ∈ Set.Icc a b, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧
        ∀ t ∈ Ici (0 : ℝ), z t ≤ z_inf := by
  have hab : a ≤ b := hz0.1.trans hz0.2
  have htrap := mem_Icc_of_forall_isMetzler hZ hg hJ hJ_cont
    (hIcc ⟨le_rfl, hab⟩) (hIcc ⟨hab, le_rfl⟩) hga hgb hz_mem hz_sol hz0
  have hmono := monotoneOn_of_forall_isMetzler_nonneg_init hZ hg hJ hJ_cont hz_mem hz_sol hinit
  exact ⟨hmono, exists_tendsto_equilibrium_of_monotoneOn_bounded isClosed_Icc
    (ContinuousOn.mono (fun x hx ↦ (hg x hx).continuousWithinAt) hIcc) htrap hz_sol
    hmono ⟨b, fun t ht ↦ (htrap t ht).2⟩⟩

/-- **Order-interval antitone equilibrium convergence for cooperative ODEs**: dual of
`ODE.exists_tendsto_equilibrium_Icc_of_forall_isMetzler` when `g (z 0) ≤ 0`. -/
theorem exists_tendsto_equilibrium_Icc_antitone_of_forall_isMetzler {ι : Type*} [Fintype ι]
    [DecidableEq ι] {Z : Set (ι → ℝ)} (hZ : Convex ℝ Z)
    {g : (ι → ℝ) → (ι → ℝ)} {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ Z, HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) Z z)
    (hJ : ∀ z ∈ Z, (J z).IsMetzler) (hJ_cont : ContinuousOn J Z)
    {a b : ι → ℝ} (hIcc : Set.Icc a b ⊆ Z) (hga : 0 ≤ g a) (hgb : g b ≤ 0)
    {z : ℝ → (ι → ℝ)} (hz_mem : ∀ t ∈ Ici (0 : ℝ), z t ∈ Z)
    (hz_sol : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt z (g (z t)) (Ici 0) t)
    (hz0 : z 0 ∈ Set.Icc a b) (hinit : g (z 0) ≤ 0) :
    AntitoneOn z (Ici 0) ∧
      ∃ z_inf ∈ Set.Icc a b, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧
        ∀ t ∈ Ici (0 : ℝ), z_inf ≤ z t := by
  have hab : a ≤ b := hz0.1.trans hz0.2
  have htrap := mem_Icc_of_forall_isMetzler hZ hg hJ hJ_cont
    (hIcc ⟨le_rfl, hab⟩) (hIcc ⟨hab, le_rfl⟩) hga hgb hz_mem hz_sol hz0
  have hanti := antitoneOn_of_forall_isMetzler_nonpos_init hZ hg hJ hJ_cont hz_mem hz_sol hinit
  exact ⟨hanti, exists_tendsto_equilibrium_of_antitoneOn_bounded isClosed_Icc
    (ContinuousOn.mono (fun x hx ↦ (hg x hx).continuousWithinAt) hIcc) htrap hz_sol
    hanti ⟨a, fun t ht ↦ (htrap t ht).1⟩⟩

end EquilibriumLimit

end MonotoneConvergence

/-! ### 3. Global forward existence, uniqueness, and equilibrium convergence -/

section GlobalCooperativeFlow

private lemma isCompact_Icc_pi {ι : Type*} (a b : ι → ℝ) : IsCompact (Set.Icc a b) := by
  have hEq : Set.Icc a b = Set.pi Set.univ fun i ↦ Set.Icc (a i) (b i) := by
    ext x; simp [Pi.le_def]
  rw [hEq]; exact isCompact_univ_pi fun _ ↦ isCompact_Icc

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma continuousOn_jacobian_of_contDiffOn {U : Set (ι → ℝ)} (hU : IsOpen U)
    {g : (ι → ℝ) → (ι → ℝ)} (hg_c1 : ContDiffOn ℝ 1 g U) {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ U, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z) :
    ContinuousOn J U := by
  have hfderiv : ContinuousOn (fderiv ℝ g) U := hg_c1.continuousOn_fderiv_of_isOpen hU le_rfl
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  have hev : ContinuousOn (fun z ↦ fderiv ℝ g z (Pi.single j 1) i) U :=
    ((continuous_apply i).comp
      (ContinuousLinearMap.apply ℝ (ι → ℝ) (Pi.single j 1)).continuous).comp_continuousOn hfderiv
  refine hev.congr fun z hz ↦ ?_
  dsimp only
  rw [(hg z hz).fderiv]
  simp

/-- **Global forward existence, uniqueness, and order-interval trapping for `C¹` cooperative
ODEs**: on an open convex domain `U ⊆ (ι → ℝ)` containing `Set.Icc a b` (`0 ≤ g a`, `g b ≤ 0`),
every initial state `z₀ ∈ Set.Icc a b` admits a unique global forward solution on `Ici 0` in `U`,
which stays trapped in `Set.Icc a b` for all `t ≥ 0`. -/
theorem existsUnique_globalForward_Icc_of_isMetzler {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) {g : (ι → ℝ) → (ι → ℝ)}
    (hg_c1 : ContDiffOn ℝ 1 g U) {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ U, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z)
    (hJ : ∀ z ∈ U, (J z).IsMetzler) {a b z₀ : ι → ℝ} (hIcc : Set.Icc a b ⊆ U)
    (hga : 0 ≤ g a) (hgb : g b ≤ 0) (hz₀ : z₀ ∈ Set.Icc a b) :
    ∃ z : ℝ → (ι → ℝ), z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc a b ∧ HasDerivAt z (g (z t)) t) ∧
      ∀ δ : ℝ → (ι → ℝ), δ 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ U ∧ HasDerivWithinAt δ (g (δ t)) (Ici 0) t) →
        EqOn δ z (Ici 0) := by
  have hab : a ≤ b := hz₀.1.trans hz₀.2
  have haU : a ∈ U := hIcc ⟨le_rfl, hab⟩; have hbU : b ∈ U := hIcc ⟨hab, le_rfl⟩
  have hJ_cont : ContinuousOn J U := continuousOn_jacobian_of_contDiffOn hU hg_c1 hg
  have hgW : ∀ z ∈ U,
      HasFDerivWithinAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) U z :=
    fun z hz ↦ (hg z hz).hasFDerivWithinAt
  obtain ⟨z, hz0, hz_sol, huniq⟩ := existsUnique_globalForward_of_compactTrapping hU hg_c1
    (hIcc hz₀) (isCompact_Icc_pi a b) hIcc fun T γ _ hγ0 hγ t ht ↦ by
      have hsub : Icc 0 t ⊆ Ico 0 T := fun s hs ↦ ⟨hs.1, hs.2.trans_lt ht.2⟩
      have hγ_cont : ContinuousOn γ (Icc 0 t) := fun s hs ↦
        ((hγ s (hsub hs)).2.mono Icc_subset_Ici_self).continuousWithinAt
      have hγ_d : ∀ s ∈ Ioo 0 t, HasDerivWithinAt γ (g (γ s)) (Iic s) s := fun s hs ↦
        (((hγ s ⟨hs.1.le, hs.2.trans ht.2⟩).2).hasDerivAt (Ici_mem_nhds hs.1)).hasDerivWithinAt
      exact ⟨le_of_forall_isMetzler_deriv_le hU_conv hgW hJ hJ_cont
        continuousOn_const hγ_cont (fun _ _ ↦ haU) (fun s hs ↦ (hγ s (hsub hs)).1)
        (fun s _ ↦ hasDerivWithinAt_const s _ a) hγ_d
        (fun _ _ i ↦ by have := hga i; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith)
        (hγ0.symm ▸ hz₀.1) t ⟨ht.1, le_rfl⟩,
        le_of_forall_isMetzler_deriv_le hU_conv hgW hJ hJ_cont
        hγ_cont continuousOn_const (fun s hs ↦ (hγ s (hsub hs)).1) (fun _ _ ↦ hbU)
        hγ_d (fun s _ ↦ hasDerivWithinAt_const s _ b)
        (fun _ _ i ↦ by have := hgb i; simp only [Pi.sub_apply, Pi.zero_apply] at *; linarith)
        (hγ0.symm ▸ hz₀.2) t ⟨ht.1, le_rfl⟩⟩
  exact ⟨z, hz0, fun t ht ↦ ⟨(hz_sol t ht).2.1, (hz_sol t ht).2.2⟩, huniq⟩

/-- **Global forward existence, uniqueness, and monotone equilibrium convergence**: if in addition
`0 ≤ g z₀`, the unique global forward solution is monotone on `Ici 0` and converges as `t → +∞` to
an equilibrium `z_inf ∈ Set.Icc a b` (`g z₀ ≠ 0 → z_inf ≠ z₀`). -/
theorem existsUnique_globalForward_tendsto_equilibrium_of_isMetzler {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) {g : (ι → ℝ) → (ι → ℝ)}
    (hg_c1 : ContDiffOn ℝ 1 g U) {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ U, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z)
    (hJ : ∀ z ∈ U, (J z).IsMetzler) {a b z₀ : ι → ℝ} (hIcc : Set.Icc a b ⊆ U)
    (hga : 0 ≤ g a) (hgb : g b ≤ 0) (hz₀ : z₀ ∈ Set.Icc a b) (hinit : 0 ≤ g z₀) :
    ∃ z : ℝ → (ι → ℝ), z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc a b ∧ HasDerivAt z (g (z t)) t) ∧
      (∀ δ : ℝ → (ι → ℝ), δ 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ U ∧ HasDerivWithinAt δ (g (δ t)) (Ici 0) t) →
        EqOn δ z (Ici 0)) ∧ MonotoneOn z (Ici 0) ∧
      ∃ z_inf ∈ Set.Icc a b, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧
        (∀ t ∈ Ici (0 : ℝ), z t ≤ z_inf) ∧ (g z₀ ≠ 0 → z_inf ≠ z₀) := by
  obtain ⟨z, hz0, hz_sol, huniq⟩ :=
    existsUnique_globalForward_Icc_of_isMetzler hU hU_conv hg_c1 hg hJ hIcc hga hgb hz₀
  obtain ⟨hmono, z_inf, hz_inf, htend, hg_zero, hle_inf⟩ :=
    exists_tendsto_equilibrium_Icc_of_forall_isMetzler hU_conv
      (fun u hu ↦ (hg u hu).hasFDerivWithinAt) hJ
      (continuousOn_jacobian_of_contDiffOn hU hg_c1 hg) hIcc hga hgb
      (fun t ht ↦ hIcc (hz_sol t ht).1) (fun t ht ↦ (hz_sol t ht).2.hasDerivWithinAt)
      (hz0.symm ▸ hz₀) (hz0.symm ▸ hinit)
  exact ⟨z, hz0, hz_sol, huniq, hmono, z_inf, hz_inf, htend, hg_zero, hle_inf,
    fun hne h_eq ↦ hne (h_eq ▸ hg_zero)⟩

/-- **Global forward existence, uniqueness, and antitone equilibrium convergence**: dual of
`ODE.existsUnique_globalForward_tendsto_equilibrium_of_isMetzler` when `g z₀ ≤ 0`. -/
theorem existsUnique_globalForward_antitone_tendsto_of_isMetzler {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) {g : (ι → ℝ) → (ι → ℝ)}
    (hg_c1 : ContDiffOn ℝ 1 g U) {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ U, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z)
    (hJ : ∀ z ∈ U, (J z).IsMetzler) {a b z₀ : ι → ℝ} (hIcc : Set.Icc a b ⊆ U)
    (hga : 0 ≤ g a) (hgb : g b ≤ 0) (hz₀ : z₀ ∈ Set.Icc a b) (hinit : g z₀ ≤ 0) :
    ∃ z : ℝ → (ι → ℝ), z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc a b ∧ HasDerivAt z (g (z t)) t) ∧
      (∀ δ : ℝ → (ι → ℝ), δ 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ U ∧ HasDerivWithinAt δ (g (δ t)) (Ici 0) t) →
        EqOn δ z (Ici 0)) ∧ AntitoneOn z (Ici 0) ∧
      ∃ z_inf ∈ Set.Icc a b, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧
        (∀ t ∈ Ici (0 : ℝ), z_inf ≤ z t) ∧ (g z₀ ≠ 0 → z_inf ≠ z₀) := by
  obtain ⟨z, hz0, hz_sol, huniq⟩ :=
    existsUnique_globalForward_Icc_of_isMetzler hU hU_conv hg_c1 hg hJ hIcc hga hgb hz₀
  obtain ⟨hanti, z_inf, hz_inf, htend, hg_zero, hinf_le⟩ :=
    exists_tendsto_equilibrium_Icc_antitone_of_forall_isMetzler hU_conv
      (fun u hu ↦ (hg u hu).hasFDerivWithinAt) hJ
      (continuousOn_jacobian_of_contDiffOn hU hg_c1 hg) hIcc hga hgb
      (fun t ht ↦ hIcc (hz_sol t ht).1) (fun t ht ↦ (hz_sol t ht).2.hasDerivWithinAt)
      (hz0.symm ▸ hz₀) (hz0.symm ▸ hinit)
  exact ⟨z, hz0, hz_sol, huniq, hanti, z_inf, hz_inf, htend, hg_zero, hinf_le,
    fun hne h_eq ↦ hne (h_eq ▸ hg_zero)⟩

/-- **Strongly cooperative global forward flow and strict equilibrium convergence**: when
`(J z).IsIrreducibleMetzler` on `U`, `0 ≤ g z₀`, and `g z₀ ≠ 0`, every coordinate `t ↦ z t i` is
strictly increasing on `Ici 0` and satisfies `z t i < z_inf i` for all `t ≥ 0` and all `i : ι`. -/
theorem existsUnique_globalForward_strict_tendsto_of_isIrreducibleMetzler {U : Set (ι → ℝ)}
    (hU : IsOpen U) (hU_conv : Convex ℝ U) {g : (ι → ℝ) → (ι → ℝ)}
    (hg_c1 : ContDiffOn ℝ 1 g U) {J : (ι → ℝ) → Matrix ι ι ℝ}
    (hg : ∀ z ∈ U, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J z))) z)
    (hJ_irr : ∀ z ∈ U, (J z).IsIrreducibleMetzler) {a b z₀ : ι → ℝ} (hIcc : Set.Icc a b ⊆ U)
    (hga : 0 ≤ g a) (hgb : g b ≤ 0) (hz₀ : z₀ ∈ Set.Icc a b) (hinit : 0 ≤ g z₀)
    (hne : g z₀ ≠ 0) :
    ∃ z : ℝ → (ι → ℝ), z 0 = z₀ ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc a b ∧ HasDerivAt z (g (z t)) t) ∧
      (∀ δ : ℝ → (ι → ℝ), δ 0 = z₀ →
        (∀ t ∈ Ici (0 : ℝ), δ t ∈ U ∧ HasDerivWithinAt δ (g (δ t)) (Ici 0) t) →
        EqOn δ z (Ici 0)) ∧ (∀ i : ι, StrictMonoOn (fun t ↦ z t i) (Ici 0)) ∧
      ∃ z_inf ∈ Set.Icc a b, Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧
        ∀ t ∈ Ici (0 : ℝ), ∀ i : ι, z t i < z_inf i := by
  obtain ⟨z, hz0, hz_sol, huniq, _, z_inf, hz_inf, htend, hg_zero, hle_inf, _⟩ :=
    existsUnique_globalForward_tendsto_equilibrium_of_isMetzler hU hU_conv hg_c1 hg
      (fun u hu ↦ (hJ_irr u hu).isMetzler) hIcc hga hgb hz₀ hinit
  have hsm := strictMonoOn_coord_of_forall_isIrreducibleMetzler_nonneg_init hU_conv
    (fun u hu ↦ (hg u hu).hasFDerivWithinAt) hJ_irr
    (continuousOn_jacobian_of_contDiffOn hU hg_c1 hg)
    (fun t ht ↦ hIcc (hz_sol t ht).1) (fun t ht ↦ (hz_sol t ht).2.hasDerivWithinAt)
    (hz0.symm ▸ hinit) (hz0.symm ▸ hne)
  refine ⟨z, hz0, hz_sol, huniq, hsm, z_inf, hz_inf, htend, hg_zero, fun t ht i ↦ ?_⟩
  have ht1 : t + 1 ∈ Ici (0 : ℝ) := mem_Ici.mpr (by linarith [mem_Ici.mp ht])
  exact (hsm i ht ht1 (lt_add_one t)).trans_le (hle_inf (t + 1) ht1 i)

end GlobalCooperativeFlow

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- **Nonlinear planar strongly cooperative global-convergence witness**: the nonlinear system
`g(x₀, x₁) = (-x₀ + 2 - exp(-x₁), 2 - exp(-x₀) - x₁)` on `Fin 2 → ℝ` admits a unique global
forward solution starting from `0`, with strictly increasing coordinates converging to a strictly
positive equilibrium `z_inf ∈ Set.Icc 0 ![2, 2]`. -/
theorem exists_irreducibleMetzler_nonlinear_witness_fin_two :
    ∃ (g : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ)
      (z : ℝ → (Fin 2 → ℝ)) (z_inf : Fin 2 → ℝ),
      J 0 ≠ J ![1, 1] ∧
      (∀ u, HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J u))) u) ∧
      (∀ u, (J u).IsIrreducibleMetzler) ∧ z 0 = 0 ∧
      (∀ t ∈ Ici (0 : ℝ), z t ∈ Set.Icc 0 ![2, 2] ∧ HasDerivAt z (g (z t)) t) ∧
      (∀ i : Fin 2, StrictMonoOn (fun t ↦ z t i) (Ici 0)) ∧
      z_inf ∈ Set.Icc 0 ![2, 2] ∧ Tendsto z atTop (𝓝 z_inf) ∧ g z_inf = 0 ∧
      (∀ i : Fin 2, 0 < z_inf i) := by
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) :=
    fun x ↦ ![-x 0 + 2 - Real.exp (-x 1), 2 - Real.exp (-x 0) - x 1]
  let J : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ :=
    fun z ↦ Matrix.of ![![-1, Real.exp (-z 1)], ![Real.exp (-z 0), -1]]
  have hJ_ne : J 0 ≠ J ![1, 1] := fun h ↦ by
    have hexp : (1 : ℝ) = Real.exp (-1) := by simpa [J] using congrArg (fun M ↦ M 0 1) h
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hc0 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 0) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)
  have hc1 : ContDiff ℝ 1 (fun x : Fin 2 → ℝ ↦ x 1) :=
    contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)
  have hg_c1 : ContDiffOn ℝ 1 g Set.univ := by
    refine (contDiff_pi.mpr fun i ↦ ?_).contDiffOn
    fin_cases i
    · exact (hc0.neg.add contDiff_const).sub hc1.neg.exp
    · exact (contDiff_const.sub hc0.neg.exp).sub hc1
  have hg_fderiv : ∀ u,
      HasFDerivAt g (LinearMap.toContinuousLinearMap (Matrix.toLin' (J u))) u := fun u ↦ by
    have hL : LinearMap.toContinuousLinearMap (Matrix.toLin' (J u)) =
        ContinuousLinearMap.pi fun i ↦ (ContinuousLinearMap.proj (R := ℝ) i).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' (J u))) := by ext v i; rfl
    rw [hL]; refine hasFDerivAt_pi.mpr fun i ↦ ?_
    let p0 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
    let p1 : (Fin 2 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj 1
    fin_cases i
    · refine ((((p0.hasFDerivAt (x := u)).neg).add_const (2 : ℝ)).sub
        ((p1.hasFDerivAt (x := u)).neg.exp)).congr_fderiv ?_
      ext v; simp [p0, p1, J, dotProduct, Fin.sum_univ_two]
    · refine (((hasFDerivAt_const (2 : ℝ) u).sub ((p0.hasFDerivAt (x := u)).neg.exp)).sub
        (p1.hasFDerivAt (x := u))).congr_fderiv ?_
      ext v; simp [p0, p1, J, dotProduct, Fin.sum_univ_two]; ring
  have hJ_irr : ∀ u, (J u).IsIrreducibleMetzler := fun u ↦
    Matrix.isIrreducibleMetzler_fin_two_iff.mpr ⟨Real.exp_pos _, Real.exp_pos _⟩
  have hg0 : 0 ≤ g 0 := fun i ↦ by fin_cases i <;> simp [g]
  have hg0_ne : g 0 ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [g] at h0
  have hg2 : g ![2, 2] ≤ 0 := fun i ↦ by fin_cases i <;> simp [g] <;> linarith [Real.exp_pos (-2)]
  have h0_mem : (0 : Fin 2 → ℝ) ∈ Set.Icc 0 ![2, 2] :=
    ⟨le_rfl, fun i ↦ by fin_cases i <;> norm_num⟩
  obtain ⟨z, hz0, hz_sol, _, hsm, z_inf, hz_inf, htend, hg_zero, hlt_inf⟩ :=
    existsUnique_globalForward_strict_tendsto_of_isIrreducibleMetzler isOpen_univ convex_univ
      hg_c1 (fun u _ ↦ hg_fderiv u) (fun u _ ↦ hJ_irr u) (subset_univ _) hg0 hg2 h0_mem hg0 hg0_ne
  exact ⟨g, J, z, z_inf, hJ_ne, hg_fderiv, hJ_irr, hz0, hz_sol, hsm, hz_inf, htend, hg_zero,
    fun i ↦ by simpa [hz0] using hlt_inf 0 le_rfl i⟩

/-- **Reducible Metzler sharpness counterexample for Hirsch's strong monotonicity theorem**:
the decoupled Metzler linear system `g(x₀, x₁) = (-x₀, -x₁)` satisfies `Matrix.IsMetzler` (but not
`Matrix.IsIrreducibleMetzler`), and solutions from `![0, 0] ≤ ![1, 0]` (`![0, 0] ≠ ![1, 0]`)
satisfy `x t 1 = y t 1 = 0` for every `t > 0`. -/
theorem exists_reducible_metzler_not_strict_monotone_fin_two :
    ∃ (M : Matrix (Fin 2) (Fin 2) ℝ) (x y : ℝ → (Fin 2 → ℝ)),
      M.IsMetzler ∧ ¬ M.IsIrreducibleMetzler ∧
      (∀ t, HasDerivAt x (M *ᵥ x t) t) ∧ (∀ t, HasDerivAt y (M *ᵥ y t) t) ∧
      x 0 ≤ y 0 ∧ x 0 ≠ y 0 ∧ ∀ t > (0 : ℝ), ¬ (x t 1 < y t 1) := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![-1, 0], ![0, -1]]
  let x : ℝ → (Fin 2 → ℝ) := fun _ ↦ ![0, 0]
  let y : ℝ → (Fin 2 → ℝ) := fun t ↦ ![Real.exp (-t), 0]
  have hM_metz : M.IsMetzler := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact False.elim (hij rfl) | norm_num [M]
  have hM_not_irr : ¬ M.IsIrreducibleMetzler := fun h ↦ by
    have h01 := (Matrix.isIrreducibleMetzler_fin_two_iff.mp h).1; norm_num [M] at h01
  have hx_sol : ∀ t, HasDerivAt x (M *ᵥ x t) t := fun t ↦ hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i <;> simpa [x, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
      hasDerivAt_const t (0 : ℝ)
  have hy_sol : ∀ t, HasDerivAt y (M *ᵥ y t) t := fun t ↦ hasDerivAt_pi.mpr fun i ↦ by
    fin_cases i
    · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_neg t).exp
      simpa [y, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hd
    · simpa [y, M, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using hasDerivAt_const t (0 : ℝ)
  have h0_le : x 0 ≤ y 0 := fun i ↦ by fin_cases i <;> norm_num [x, y]
  have h0_ne : x 0 ≠ y 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [x, y] at h0
  exact ⟨M, x, y, hM_metz, hM_not_irr, hx_sol, hy_sol, h0_le, h0_ne, fun t _ ↦ by simp [x, y]⟩

end Witnesses

end ODE
