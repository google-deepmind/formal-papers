module

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Converse Quadratic Lyapunov Theorem and Finite-Time Lyapunov Comparison

Autonomous finite-time Lyapunov comparison (`v' ≤ -c * v ^ α` for `c > 0` and `0 < α < 1`) and
the converse quadratic Lyapunov theorem for globally exponentially stable $C^1$ globally
Lipschitz vector fields on real Hilbert spaces:

1. **Finite-time differential inequality & Lyapunov criterion**
   (`PaperLib.ODE.eq_zero_of_finiteTime_deriv_le`, `PaperLib.ODE.finiteTime_lyapunov`): exact
   extinction at $T(v_0) = \frac{v_0^{1 - \alpha}}{c(1 - \alpha)}$ and global finite-time
   stability on proper normed spaces.
2. **Converse quadratic Lyapunov theorem**
   (`PaperLib.ODE.exists_contDiff_quadraticLyapunov_of_expDecay`,
   `PaperLib.ODE.isExpStableOn_iff_exists_quadraticLyapunov`): for a globally Lipschitz $C^1$
   vector field `v : H → H` with `v 0 = 0` whose trajectories obey
   `‖x t‖ ≤ M * Real.exp (-ρ * t) * ‖x 0‖`, the finite-horizon quadratic integral
   $V(x) = \int_0^T \|\phi_t(x)\|^2 \, dt$ is $C^1$, satisfies
   $k_1 \|x\|^2 \le V(x) \le k_2 \|x\|^2$, and obeys $DV(x)(v(x)) \le -k_3 \|x\|^2$ with
   $k_1, k_2, k_3 > 0$.
3. **Sharpness result** (`PaperLib.ODE.not_finiteTime_without_sublinear_exponent`): shows that
   finite-time extinction fails without the sublinear exponent condition `α < 1`.

## Main results

- `PaperLib.ODE.eq_zero_of_finiteTime_deriv_le`, `PaperLib.ODE.finiteTime_lyapunov`.
- `PaperLib.ODE.exists_contDiff_quadraticLyapunov_of_expDecay`,
  `PaperLib.ODE.isExpStableOn_iff_exists_quadraticLyapunov`.
- `PaperLib.ODE.not_finiteTime_without_sublinear_exponent`.

## References

- S. P. Bhat and D. S. Bernstein, *Finite-Time Stability of Continuous Autonomous Systems*,
  SIAM Journal on Control and Optimization **38** (2000), no. 3, 751–766.
  DOI: `10.1137/s0363012997321358`.
- M. Corless and L. Glielmo, *New converse Lyapunov theorems and related results on exponential
  stability*, Mathematics of Control, Signals, and Systems **11** (1998), no. 1, 79–100.
  DOI: `10.1007/bf02741886`.
- Y. Lin, E. D. Sontag, and Y. Wang, *A Smooth Converse Lyapunov Theorem for Robust Stability*,
  SIAM Journal on Control and Optimization **34** (1996), no. 1, 124–160.
  DOI: `10.1137/s0363012993259981`.
- V. Lakshmikantham, S. Leela, and A. A. Martynyuk, *Practical Stability of Nonlinear Systems*,
  World Scientific, 1990. DOI: `10.1142/1192`, ISBN `9789810203511`.
- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, American Mathematical
  Society, 2012. DOI: `10.1090/gsm/140`, ISBN `9780821883280`.
* Ibrahim K. Ozaslan, Mihailo R. Jovanović, *From exponential to finite/fixed-time stability:
  Applications to optimization*, arXiv:2409.11713 (2024) (source licensed under CC BY 4.0).

## Tags

Lyapunov stability, converse Lyapunov theorem, exponential stability, finite-time stability
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal RealInnerProductSpace

namespace PaperLib.ODE

open _root_.ODE

/-! ### 1. Finite-Time Differential Inequality and Lyapunov Stability -/

section FiniteTimeLyapunov

private lemma antitoneOn_of_deriv_le_neg_rpow {v v' : ℝ → ℝ} {c α : ℝ}
    (hc : 0 < c) (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t)
    (hvd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ (0 : ℝ), v' t ≤ -c * v t ^ α) :
    AntitoneOn v (Ici 0) :=
  Real.antitoneOn_of_lowerRightDini_nonpos_off_countable (convex_Ici 0) hv
    (countable_singleton 0) fun s hs ↦ by
      have hs0 : 0 ≤ s := hs.1
      have hnonpos : v' s ≤ 0 := by
        have hpow : 0 ≤ c * v s ^ α := mul_nonneg hc.le (Real.rpow_nonneg (hv_nn s hs0) α)
        linarith [hle s hs0]
      rw [(Real.hasDerivWithinAt_Ioi_iff_dini.mp ((hvd s hs0).mono Ioi_subset_Ici_self)).2]
      exact EReal.coe_nonpos.mpr hnonpos

private lemma add_mul_le_of_le_deriv {f f' : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hfd : ∀ s ∈ Ico a b, HasDerivWithinAt f (f' s) (Ici s) s)
    (hle : ∀ s ∈ Ico a b, m ≤ f' s) :
    f a + m * (b - a) ≤ f b := by
  have hlin : ∀ s, HasDerivWithinAt (fun r : ℝ ↦ (-m) * r) (-m) (Ici s) s := fun s ↦ by
    simpa only [id_def, mul_one] using ((hasDerivAt_id s).const_mul (-m)).hasDerivWithinAt
  have hbound := le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (V := fun s ↦ -f s - (-m) * s)
    (V' := fun s ↦ -f' s - (-m)) (a := a) (b := b) (lam := 0)
    (hf.neg.sub (continuousOn_const.mul continuousOn_id))
    (fun s hs ↦ (hfd s hs).neg.sub (hlin s))
    (fun s hs ↦ by simpa using sub_nonpos.mpr (neg_le_neg (hle s hs))) ⟨hab, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hbound
  linarith

/-- **Finite-time differential inequality comparison**: if `v : ℝ → ℝ` is continuous and
nonnegative on `[0, ∞)` with right-derivative `v' t ≤ -c * v t ^ α` (`0 < c`, `0 < α < 1`),
then `v t = 0` for all `t ≥ v 0 ^ (1 - α) / (c * (1 - α))`. -/
theorem eq_zero_of_finiteTime_deriv_le {v v' : ℝ → ℝ} {c α : ℝ}
    (hc : 0 < c) (hα₁ : α < 1)
    (hv : ContinuousOn v (Ici 0)) (hv_nn : ∀ t ≥ (0 : ℝ), 0 ≤ v t)
    (hvd : ∀ t ≥ (0 : ℝ), HasDerivWithinAt v (v' t) (Ici t) t)
    (hle : ∀ t ≥ (0 : ℝ), v' t ≤ -c * v t ^ α)
    {t : ℝ} (ht : v 0 ^ (1 - α) / (c * (1 - α)) ≤ t) :
    v t = 0 := by
  let T₀ : ℝ := v 0 ^ (1 - α) / (c * (1 - α))
  have hT₀_nn : 0 ≤ T₀ :=
    div_nonneg (Real.rpow_nonneg (hv_nn 0 le_rfl) _) (mul_pos hc (sub_pos.mpr hα₁)).le
  have hanti := antitoneOn_of_deriv_le_neg_rpow hc hv hv_nn hvd hle
  have hgt : ∀ s > T₀, v s = 0 := fun s hs ↦ by
    have hs_pos : 0 < s := hT₀_nn.trans_lt hs
    by_contra hne
    have hvs_pos : 0 < v s := lt_of_le_of_ne (hv_nn s hs_pos.le) (Ne.symm hne)
    have hpos_icc : ∀ r ∈ Icc 0 s, 0 < v r := fun r hr ↦
      hvs_pos.trans_le (hanti (mem_Ici.mpr hr.1) (mem_Ici.mpr hs_pos.le) hr.2)
    have hw_cont : ContinuousOn (fun r ↦ v r ^ (1 - α)) (Icc 0 s) :=
      (hv.mono Icc_subset_Ici_self).rpow_const fun r hr ↦ Or.inl (hpos_icc r hr).ne'
    have hw_deriv : ∀ r ∈ Ico 0 s,
        HasDerivWithinAt (fun u ↦ v u ^ (1 - α)) ((1 - α) * v r ^ ((1 - α) - 1) * v' r)
          (Ici r) r := fun r hr ↦
      ((hvd r hr.1).rpow_const (Or.inl (hpos_icc r (Ico_subset_Icc_self hr)).ne')).congr_deriv
        (by ring)
    have hw_le : ∀ r ∈ Ico 0 s, (1 - α) * v r ^ ((1 - α) - 1) * v' r ≤ -(c * (1 - α)) :=
      fun r hr ↦ by
        have hvr := hpos_icc r (Ico_subset_Icc_self hr)
        have hcoeff : 0 ≤ (1 - α) * v r ^ ((1 - α) - 1) :=
          mul_nonneg (sub_pos.mpr hα₁).le (Real.rpow_pos_of_pos hvr _).le
        have hmul := mul_le_mul_of_nonneg_left (hle r hr.1) hcoeff
        have hpow : v r ^ ((1 - α) - 1) * v r ^ α = 1 := by
          rw [← Real.rpow_add hvr, show ((1 - α) - 1) + α = 0 by ring, Real.rpow_zero]
        calc (1 - α) * v r ^ ((1 - α) - 1) * v' r
            ≤ (1 - α) * v r ^ ((1 - α) - 1) * (-c * v r ^ α) := hmul
          _ = -(c * (1 - α)) * (v r ^ ((1 - α) - 1) * v r ^ α) := by ring
          _ = -(c * (1 - α)) := by rw [hpow, mul_one]
    have hneg := add_mul_le_of_le_deriv (f := fun r ↦ -(v r ^ (1 - α)))
      (f' := fun r ↦ -((1 - α) * v r ^ ((1 - α) - 1) * v' r)) hs_pos.le hw_cont.neg
      (fun r hr ↦ (hw_deriv r hr).neg) (fun r hr ↦ neg_le_neg (hw_le r hr))
    have hws_pos : 0 < v s ^ (1 - α) := Real.rpow_pos_of_pos hvs_pos _
    have hprod : v 0 ^ (1 - α) < s * (c * (1 - α)) :=
      (div_lt_iff₀ (mul_pos hc (sub_pos.mpr hα₁))).mp hs
    linarith
  rcases ht.eq_or_lt with rfl | hlt
  · have hcont : ContinuousWithinAt v (Ioi T₀) T₀ :=
      (hv T₀ hT₀_nn).mono fun _ hr ↦ hT₀_nn.trans hr.le
    have hev : v =ᶠ[𝓝[>] T₀] fun _ ↦ (0 : ℝ) :=
      eventually_nhdsWithin_of_forall fun s hs ↦ hgt s hs
    exact tendsto_nhds_unique hcont.tendsto (tendsto_const_nhds.congr' hev.symm)
  · exact hgt t hlt

/-- **Autonomous finite-time Lyapunov stability theorem** on proper real normed spaces:
if `V : E → ℝ` is continuous, positive definite, and radially unbounded, and satisfies
`V' (f z) ≤ -c * (V z) ^ α` (`0 < c`, `0 < α < 1`) along every global forward trajectory of
`f`, then `0` is Lyapunov stable and every global forward trajectory `x` vanishes for all
`t ≥ V (x 0) ^ (1 - α) / (c * (1 - α))`. -/
theorem finiteTime_lyapunov {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    {f : E → E} {V : E → ℝ} {c α : ℝ}
    (hc : 0 < c) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hV_cont : Continuous V)
    (hV_pos : V 0 = 0 ∧ ∀ z : E, z ≠ 0 → 0 < V z)
    (hV_rad : ∀ R : ℝ, ∃ r > (0 : ℝ), ∀ z : E, r ≤ ‖z‖ → R ≤ V z)
    (hV_deriv : ∀ z : E, z ≠ 0 → ∃ V' : E →L[ℝ] ℝ, HasFDerivAt V V' z ∧
      V' (f z) ≤ -c * (V z) ^ α) :
    IsLyapunovStableOn f Set.univ 0 ∧
      ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
        ∀ t ≥ V (x 0) ^ (1 - α) / (c * (1 - α)), x t = 0 := by
  have hV_nonneg : ∀ z : E, 0 ≤ V z := fun z ↦
    (eq_or_ne z 0).elim (fun h ↦ h ▸ hV_pos.1.ge) fun hz ↦ (hV_pos.2 z hz).le
  have hV_eq_zero : ∀ {z : E}, V z = 0 ↔ z = 0 := fun {z} ↦
    ⟨fun h ↦ by_contra fun hz ↦ (hV_pos.2 z hz).ne' h, fun h ↦ h ▸ hV_pos.1⟩
  have hcomp_deriv : ∀ (x : ℝ → E), IsGlobalForwardODESol f Set.univ (x 0) x →
      ∃ v' : ℝ → ℝ, (∀ t ≥ (0 : ℝ), HasDerivWithinAt (V ∘ x) (v' t) (Ici t) t) ∧
        (∀ t ≥ (0 : ℝ), v' t ≤ -c * ((V ∘ x) t) ^ α) := fun x hx ↦ by
    have hex : ∀ t ≥ (0 : ℝ), ∃ d : ℝ, HasDerivWithinAt (V ∘ x) d (Ici t) t ∧
        d ≤ -c * ((V ∘ x) t) ^ α := fun t ht ↦ by
      by_cases hxt : x t = 0
      · refine ⟨0, ?_, by simp [hxt, hV_pos.1, Real.zero_rpow hα₀.ne']⟩
        have hzero : ∀ s ≥ t, x s = 0 := fun s hs ↦ by
          by_contra hxs
          have hVs_pos : 0 < V (x s) := hV_pos.2 (x s) hxs
          let Z : Set ℝ := {r ∈ Icc t s | V (x r) = 0}
          have hZ_closed : IsClosed Z :=
            (hV_cont.comp_continuousOn
              (hx.continuousOn.mono
                (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)))).preimage_isClosed_of_isClosed
              isClosed_Icc isClosed_singleton
          have hZ_ne : Z.Nonempty := ⟨t, ⟨le_rfl, hs⟩, by rw [hxt, hV_pos.1]⟩
          have hZ_bdd : BddAbove Z := ⟨s, fun _ hr ↦ hr.1.2⟩
          let r₀ : ℝ := sSup Z
          have hr₀ : r₀ ∈ Z := hZ_closed.csSup_mem hZ_ne hZ_bdd
          have hr₀_lt : r₀ < s := lt_of_le_of_ne hr₀.1.2 fun h ↦ by linarith [h ▸ hr₀.2]
          have hpos_ioc : ∀ r ∈ Ioc r₀ s, x r ≠ 0 := fun r hr hxr ↦
            not_le_of_gt hr.1
              (le_csSup hZ_bdd ⟨⟨hr₀.1.1.trans hr.1.le, hr.2⟩, by rw [hxr, hV_pos.1]⟩)
          have hanti : AntitoneOn (V ∘ x) (Icc r₀ s) := by
            refine antitoneOn_of_deriv_nonpos (convex_Icc r₀ s)
              (hV_cont.comp_continuousOn
                (hx.continuousOn.mono fun r hr ↦ ht.trans (hr₀.1.1.trans hr.1)))
              (fun r hr ↦ ?_) (fun r hr ↦ ?_)
            · rw [interior_Icc] at hr
              obtain ⟨V', hV', _⟩ := hV_deriv (x r) (hpos_ioc r ⟨hr.1, hr.2.le⟩)
              exact (hV'.comp_hasDerivAt r
                (hx.hasDerivAt
                  (ht.trans_lt (hr₀.1.1.trans_lt hr.1)))).differentiableAt.differentiableWithinAt
            · rw [interior_Icc] at hr
              obtain ⟨V', hV', hle'⟩ := hV_deriv (x r) (hpos_ioc r ⟨hr.1, hr.2.le⟩)
              have hd := hV'.comp_hasDerivAt r
                (hx.hasDerivAt (ht.trans_lt (hr₀.1.1.trans_lt hr.1)))
              rw [hd.deriv]
              have hpow_nn : 0 ≤ c * V (x r) ^ α :=
                mul_nonneg hc.le (Real.rpow_nonneg (hV_nonneg _) _)
              linarith
          have hle0 : V (x s) ≤ V (x r₀) :=
            hanti ⟨le_rfl, hr₀_lt.le⟩ ⟨hr₀_lt.le, le_rfl⟩ hr₀_lt.le
          linarith [hr₀.2]
        have hev : (V ∘ x) =ᶠ[𝓝[Ici t] t] fun _ ↦ (0 : ℝ) :=
          eventually_nhdsWithin_of_forall fun s hs ↦ by simp [hzero s hs, hV_pos.1]
        exact (hasDerivWithinAt_const t (Ici t) (0 : ℝ)).congr_of_eventuallyEq hev
          (by simp [hxt, hV_pos.1])
      · obtain ⟨V', hV', hle'⟩ := hV_deriv (x t) hxt
        have hxd : HasDerivWithinAt x (f (x t)) (Ici t) t :=
          (hx.2.2 t ht).mono (Ici_subset_Ici.mpr ht)
        exact ⟨V' (f (x t)), hV'.comp_hasDerivWithinAt t hxd, hle'⟩
    choose v_raw hv_spec using hex
    refine ⟨fun t ↦ if ht : 0 ≤ t then v_raw t ht else 0, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · simp only [ht, ↓reduceDIte]
      exact (hv_spec t ht).1
    · simp only [ht, ↓reduceDIte]
      exact (hv_spec t ht).2
  have hsettle : ∀ x : ℝ → E, IsGlobalForwardODESol f Set.univ (x 0) x →
      ∀ t ≥ V (x 0) ^ (1 - α) / (c * (1 - α)), x t = 0 := fun x hx t ht ↦ by
    obtain ⟨v', hvd, hle⟩ := hcomp_deriv x hx
    exact hV_eq_zero.mp <| eq_zero_of_finiteTime_deriv_le hc hα₁
      (hV_cont.comp_continuousOn hx.continuousOn) (fun s _ ↦ hV_nonneg (x s)) hvd hle ht
  refine ⟨isLyapunovStableOn_iff.mpr fun ε hε ↦ ?_, hsettle⟩
  rcases subsingleton_or_nontrivial E with _ | _
  · exact ⟨1, zero_lt_one, fun _ _ _ x _ t _ ↦ by simpa [Subsingleton.elim (x t) 0] using hε⟩
  · obtain ⟨zε, hzε⟩ := (NormedSpace.sphere_nonempty (x := (0 : E)) (r := ε)).mpr hε.le
    have hzε_norm : ‖zε‖ = ε := by simpa [mem_sphere_zero_iff_norm] using hzε
    obtain ⟨r, _, hr⟩ := hV_rad (V zε)
    let K : Set E := closedBall (0 : E) (max ε r) \ ball (0 : E) ε
    have hzε_mem : zε ∈ K := by simp [K, hzε_norm]
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ :=
      ((isCompact_closedBall (0 : E) (max ε r)).diff isOpen_ball).exists_isMinOn
        ⟨zε, hzε_mem⟩ hV_cont.continuousOn
    have hm_pos : 0 < V z₀ := hV_pos.2 z₀ fun h0 ↦ by simp [h0, hε] at hz₀_mem
    have hcoercive : ∀ z : E, ε ≤ ‖z‖ → V z₀ ≤ V z := fun z hz ↦
      (le_or_gt ‖z‖ (max ε r)).elim
        (fun hle ↦ hz₀_min ⟨by simpa [mem_closedBall_zero_iff] using hle,
          by simpa [mem_ball_zero_iff] using hz⟩)
        fun hgt ↦ (hz₀_min hzε_mem).trans (hr z ((le_max_right ε r).trans hgt.le))
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp
      (hV_cont.continuousAt.preimage_mem_nhds (Iio_mem_nhds (by rwa [hV_pos.1])))
    refine ⟨δ, hδ_pos, fun x₀ _ hx₀ x hx t ht ↦ ?_⟩
    have hx' : IsGlobalForwardODESol f Set.univ (x 0) x := by
      simpa [hx.apply_zero] using hx
    obtain ⟨v', hvd, hle⟩ := hcomp_deriv x hx'
    have hanti := antitoneOn_of_deriv_le_neg_rpow hc
      (hV_cont.comp_continuousOn hx.continuousOn) (fun s _ ↦ hV_nonneg (x s)) hvd hle
    have hVt_lt : V (x t) < V z₀ :=
      (by simpa only [Function.comp_def, hx.apply_zero] using
        hanti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht : V (x t) ≤ V x₀).trans_lt (hball hx₀)
    rw [dist_zero_right]; by_contra hnot
    exact not_le_of_gt hVt_lt (hcoercive (x t) (not_lt.mp hnot))

end FiniteTimeLyapunov

/-! ### 2. Converse Quadratic Lyapunov Theorem -/

section ConverseQuadraticLyapunov

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma norm_flowOfLipschitz_ge_exp_neg {v : H → H} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hv0 : v 0 = 0) (x : H) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-((K : ℝ) * t)) * ‖x‖ ≤ ‖TauCeti.flowOfLipschitz v hv t x‖ := by
  let φ := TauCeti.flowOfLipschitz v hv
  have hzero : φ (-t) 0 = 0 :=
    (TauCeti.forall_flowOfLipschitz_eq_self_iff hv 0).mpr hv0 (-t)
  have hinv : φ (-t) (φ t x) = x := by
    rw [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]
  have hlip := (TauCeti.lipschitzWith_flowOfLipschitz hv (-t)).dist_le_mul (φ t x) 0
  rw [hinv, hzero, dist_zero_right, dist_zero_right, Real.coe_toNNReal _ (Real.exp_pos _).le,
    abs_neg, abs_of_nonneg ht] at hlip
  have hpos : 0 < Real.exp ((K : ℝ) * t) := Real.exp_pos _
  calc Real.exp (-((K : ℝ) * t)) * ‖x‖
      = ‖x‖ / Real.exp ((K : ℝ) * t) := by rw [Real.exp_neg, inv_mul_eq_div]
    _ ≤ (Real.exp ((K : ℝ) * t) * ‖φ t x‖) / Real.exp ((K : ℝ) * t) :=
        div_le_div_of_nonneg_right hlip hpos.le
    _ = ‖φ t x‖ := mul_div_cancel_left₀ _ hpos.ne'

private lemma hasFDerivAt_flowNormSqIntegral {v : H → H} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ 1 v) {T : ℝ} (hT : 0 < T) (x₀ : H) :
    HasFDerivAt (fun x ↦ ∫ t in (0 : ℝ)..T, ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2)
      (∫ t in (0 : ℝ)..T,
        fderiv ℝ (fun y ↦ ‖TauCeti.flowOfLipschitz v hv t y‖ ^ 2) x₀) x₀ := by
  let φ := TauCeti.flowOfLipschitz v hv
  let g : H → ℝ → ℝ := fun x t ↦ ‖φ t x‖ ^ 2
  let g' : H → ℝ → H →L[ℝ] ℝ := fun x t ↦ fderiv ℝ (fun y ↦ ‖φ t y‖ ^ 2) x
  have hunc : ContDiff ℝ 1 (fun p : ℝ × H ↦ ‖φ p.1 p.2‖ ^ 2) :=
    (TauCeti.contDiff_flowOfLipschitz 0 v hv hvs).norm_sq ℝ
  have hg_cont : Continuous (Function.uncurry g) := by
    change Continuous (fun p : H × ℝ ↦ ‖φ p.2 p.1‖ ^ 2)
    exact hunc.continuous.comp (continuous_snd.prodMk continuous_fst)
  have hg_diff_x : ∀ t x, DifferentiableAt ℝ (fun y ↦ g y t) x := fun t x ↦
    ((hunc.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero).differentiableAt
  have hg'_eq : ∀ x t, g' x t =
      fderiv ℝ (fun p : ℝ × H ↦ ‖φ p.1 p.2‖ ^ 2) (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ H :=
    fun x t ↦ by
      have hd := (hunc.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      have hmap : (0 : H →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ H) =
          ContinuousLinearMap.inr ℝ ℝ H := by ext w <;> rfl
      rw [hmap] at hd
      exact hd.fderiv
  have hg'_cont : Continuous (fun p : ℝ × H ↦ g' p.2 p.1) := by
    have h1 : Continuous (fun p : ℝ × H ↦ fderiv ℝ (fun q : ℝ × H ↦ ‖φ q.1 q.2‖ ^ 2) p) :=
      hunc.continuous_fderiv one_ne_zero
    have h2 : Continuous (fun L : (ℝ × H) →L[ℝ] ℝ ↦ L ∘L ContinuousLinearMap.inr ℝ ℝ H) :=
      (ContinuousLinearMap.compL ℝ H (ℝ × H) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ H) |>.continuous
    refine (h2.comp h1).congr fun ⟨t, x⟩ ↦ (hg'_eq x t).symm
  have hflow_cont_x₀ : Continuous (fun t : ℝ ↦ ‖φ t x₀‖) :=
    (hunc.continuous.comp (continuous_id.prodMk (continuous_const (y := x₀)))).sqrt.congr
      fun t ↦ by simp [Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hflow_cont_x₀.continuousOn
  have hM₀_nn : 0 ≤ M₀ := (norm_nonneg _).trans (hM₀ 0 ⟨le_rfl, hT.le⟩)
  let C : ℝ := 2 * (M₀ + Real.exp ((K : ℝ) * T)) * Real.exp ((K : ℝ) * T)
  have hC_nn : 0 ≤ C := by positivity
  have hbound : ∀ t ∈ Icc (0 : ℝ) T, ∀ y ∈ closedBall x₀ 1, ‖g' y t‖ ≤ C := by
    intro t ht y hy
    have hφ_diff : DifferentiableAt ℝ (φ t) y :=
      ((TauCeti.contDiff_flowOfLipschitz_apply 0 v hv hvs t).differentiable
        one_ne_zero).differentiableAt
    have hsq_deriv : HasFDerivAt (fun z ↦ ‖φ t z‖ ^ 2)
        (fderivInnerCLM ℝ (φ t y, φ t y) ∘L (fderiv ℝ (φ t) y).prod (fderiv ℝ (φ t) y)) y := by
      have h1 := HasFDerivAt.inner (𝕜 := ℝ) hφ_diff.hasFDerivAt hφ_diff.hasFDerivAt
      have h2 : (fun z ↦ ‖φ t z‖ ^ 2) = fun z ↦ inner ℝ (φ t z) (φ t z) :=
        funext fun z ↦ (real_inner_self_eq_norm_sq (φ t z)).symm
      rwa [h2]
    have hgy_eq : g' y t =
        fderivInnerCLM ℝ (φ t y, φ t y) ∘L (fderiv ℝ (φ t) y).prod (fderiv ℝ (φ t) y) :=
      hsq_deriv.fderiv
    have hKt : (K : ℝ) * |t| ≤ (K : ℝ) * T := by
      rw [abs_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left ht.2 K.coe_nonneg
    have hexp_le : Real.exp ((K : ℝ) * |t|) ≤ Real.exp ((K : ℝ) * T) := Real.exp_le_exp.mpr hKt
    have hlip_y : ‖φ t y‖ ≤ M₀ + Real.exp ((K : ℝ) * T) := by
      have hd := (TauCeti.lipschitzWith_flowOfLipschitz hv t).dist_le_mul y x₀
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le] at hd
      have hy1 : ‖y - x₀‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hy
      have hx₀_le : ‖φ t x₀‖ ≤ M₀ := by simpa using hM₀ t ht
      have htri : ‖φ t y‖ ≤ ‖φ t x₀‖ + ‖φ t y - φ t x₀‖ := by
        simpa using norm_add_le (φ t x₀) (φ t y - φ t x₀)
      have hmul1 : Real.exp ((K : ℝ) * |t|) * ‖y - x₀‖ ≤ Real.exp ((K : ℝ) * T) := by
        calc Real.exp ((K : ℝ) * |t|) * ‖y - x₀‖
            ≤ Real.exp ((K : ℝ) * |t|) * 1 :=
              mul_le_mul_of_nonneg_left hy1 (Real.exp_pos _).le
          _ = Real.exp ((K : ℝ) * |t|) := mul_one _
          _ ≤ Real.exp ((K : ℝ) * T) := hexp_le
      linarith
    have hfderiv_le : ‖fderiv ℝ (φ t) y‖ ≤ Real.exp ((K : ℝ) * T) :=
      (TauCeti.norm_fderiv_flowOfLipschitz_le hv y t).trans hexp_le
    refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun w ↦ ?_
    rw [hgy_eq]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, real_inner_comm (fderiv ℝ (φ t) y w) (φ t y), ← two_mul,
      Real.norm_eq_abs, abs_mul, Nat.abs_ofNat]
    have hcs : |inner ℝ (φ t y) (fderiv ℝ (φ t) y w)| ≤ ‖φ t y‖ * ‖fderiv ℝ (φ t) y w‖ :=
      abs_real_inner_le_norm _ _
    have hfw : ‖fderiv ℝ (φ t) y w‖ ≤ Real.exp ((K : ℝ) * T) * ‖w‖ :=
      (ContinuousLinearMap.le_opNorm _ w).trans
        (mul_le_mul_of_nonneg_right hfderiv_le (norm_nonneg w))
    have hprod : ‖φ t y‖ * ‖fderiv ℝ (φ t) y w‖ ≤
        (M₀ + Real.exp ((K : ℝ) * T)) * (Real.exp ((K : ℝ) * T) * ‖w‖) :=
      mul_le_mul hlip_y hfw (norm_nonneg _) (by positivity)
    rw [real_inner_comm]
    dsimp [C]
    linarith
  have hres := hasFDerivAt_integral_of_dominated_loc_of_lip_interval
    (F := g) (F' := g' x₀) (a := 0) (b := T) (s := closedBall x₀ 1)
    (bound := fun _ ↦ C) (closedBall_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x ↦
      (hg_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    ((hg_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 T)
    ((hg'_cont.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
    ?_
    (intervalIntegrable_const : IntervalIntegrable (fun _ : ℝ ↦ C) volume 0 T)
    (Eventually.of_forall fun t ↦ (hg_diff_x t x₀).hasFDerivAt)
  · exact hres.2
  · rw [ae_restrict_iff' measurableSet_uIoc]
    refine Eventually.of_forall fun t ht ↦ ?_
    rw [uIoc_of_le hT.le] at ht
    refine (convex_closedBall x₀ 1).lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
      (fun y _ ↦ (hg_diff_x t y).hasFDerivAt.hasFDerivWithinAt) fun y hy ↦ ?_
    rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_nnabs, abs_of_nonneg hC_nn]
    exact hbound t ⟨ht.1.le, ht.2⟩ y hy

private lemma contDiff_flowNormSqIntegral {v : H → H} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hvs : ContDiff ℝ 1 v) {T : ℝ} (hT : 0 < T) :
    ContDiff ℝ 1 (fun x ↦ ∫ t in (0 : ℝ)..T, ‖TauCeti.flowOfLipschitz v hv t x‖ ^ 2) := by
  let φ := TauCeti.flowOfLipschitz v hv
  let g' : H → ℝ → H →L[ℝ] ℝ := fun x t ↦ fderiv ℝ (fun y ↦ ‖φ t y‖ ^ 2) x
  have hunc : ContDiff ℝ 1 (fun p : ℝ × H ↦ ‖φ p.1 p.2‖ ^ 2) :=
    (TauCeti.contDiff_flowOfLipschitz 0 v hv hvs).norm_sq ℝ
  have hg'_eq : ∀ x t, g' x t =
      fderiv ℝ (fun p : ℝ × H ↦ ‖φ p.1 p.2‖ ^ 2) (t, x) ∘L ContinuousLinearMap.inr ℝ ℝ H :=
    fun x t ↦ by
      have hd := (hunc.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
      have hmap : (0 : H →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ H) =
          ContinuousLinearMap.inr ℝ ℝ H := by ext w <;> rfl
      rw [hmap] at hd
      exact hd.fderiv
  have hg'_cont : Continuous (fun p : H × ℝ ↦ g' p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × H ↦ fderiv ℝ (fun q : ℝ × H ↦ ‖φ q.1 q.2‖ ^ 2) p) :=
      hunc.continuous_fderiv one_ne_zero
    have h2 : Continuous (fun L : (ℝ × H) →L[ℝ] ℝ ↦ L ∘L ContinuousLinearMap.inr ℝ ℝ H) :=
      (ContinuousLinearMap.compL ℝ H (ℝ × H) ℝ).flip (ContinuousLinearMap.inr ℝ ℝ H) |>.continuous
    refine ((h2.comp h1).comp (continuous_snd.prodMk continuous_fst)).congr fun ⟨x, t⟩ ↦ ?_
    exact (hg'_eq x t).symm
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_flowNormSqIntegral hv hvs hT x).differentiableAt, ?_⟩
  have hfderiv : fderiv ℝ (fun x ↦ ∫ t in (0 : ℝ)..T, ‖φ t x‖ ^ 2) =
      fun x ↦ ∫ t in (0 : ℝ)..T, g' x t :=
    funext fun x ↦ (hasFDerivAt_flowNormSqIntegral hv hvs hT x).fderiv
  rw [hfderiv]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg'_cont 0 T

/-- **Converse quadratic Lyapunov theorem for globally exponentially stable $C^1$ globally
Lipschitz ODEs**: if `v : H → H` is globally Lipschitz and $C^1$ with `v 0 = 0`, and every global
forward trajectory `x` satisfies `‖x t‖ ≤ M * Real.exp (-ρ * t) * ‖x 0‖` (`0 < M`, `0 < ρ`),
then there exist `V : H → ℝ` of class $C^1$ and constants `0 < k₁`, `0 < k₂`, `0 < k₃` such
that `V 0 = 0`, `k₁ * ‖x‖ ^ 2 ≤ V x ≤ k₂ * ‖x‖ ^ 2`, and
`fderiv ℝ V x (v x) ≤ -k₃ * ‖x‖ ^ 2` for all `x : H`. -/
theorem exists_contDiff_quadraticLyapunov_of_expDecay {v : H → H} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (hv0 : v 0 = 0)
    {M ρ : ℝ} (hM : 0 < M) (hρ : 0 < ρ)
    (hexp : ∀ x : ℝ → H, IsGlobalForwardODESol v Set.univ (x 0) x →
      ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ M * Real.exp (-ρ * t) * ‖x 0‖) :
    ∃ (V : H → ℝ) (k₁ k₂ k₃ : ℝ),
      ContDiff ℝ 1 V ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ V 0 = 0 ∧
      (∀ x : H, k₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ k₂ * ‖x‖ ^ 2) ∧
      (∀ x : H, fderiv ℝ V x (v x) ≤ -k₃ * ‖x‖ ^ 2) := by
  let φ := TauCeti.flowOfLipschitz v hv
  let T : ℝ := max 1 (Real.log (2 * M ^ 2 + 1) / (2 * ρ))
  have hT : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  let V : H → ℝ := fun x ↦ ∫ t in (0 : ℝ)..T, ‖φ t x‖ ^ 2
  have hV_cd : ContDiff ℝ 1 V := contDiff_flowNormSqIntegral hv hvs hT
  have hunc_cont : Continuous (Function.uncurry φ) :=
    (TauCeti.contDiff_flowOfLipschitz 0 v hv hvs).continuous
  have hflow_sol : ∀ x : H, IsGlobalForwardODESol v Set.univ (φ 0 x) (fun t ↦ φ t x) := fun x ↦
    ⟨rfl, fun _ _ ↦ mem_univ _,
      fun t _ ↦ (TauCeti.hasDerivAt_flowOfLipschitz hv x t).hasDerivWithinAt⟩
  have hflow_decay : ∀ (x : H) {t : ℝ}, 0 ≤ t → ‖φ t x‖ ≤ M * Real.exp (-ρ * t) * ‖x‖ :=
    fun x {t} ht ↦ by
      have h1 := hexp (fun s ↦ φ s x) (hflow_sol x) t ht
      simpa only [Flow.map_zero_apply] using h1
  have hflow_cont : ∀ x : H, Continuous (fun t : ℝ ↦ ‖φ t x‖ ^ 2) := fun x ↦
    ((hunc_cont.comp (continuous_id.prodMk continuous_const)).norm.pow 2)
  let k₁ : ℝ := T * Real.exp (-2 * (K : ℝ) * T)
  let k₂ : ℝ := T * M ^ 2
  let k₃ : ℝ := 1 / 2
  refine ⟨V, k₁, k₂, k₃, hV_cd, by positivity, by positivity, by norm_num, ?_, fun x ↦ ⟨?_, ?_⟩,
    fun x ↦ ?_⟩
  · have h0 : ∀ t : ℝ, φ t 0 = 0 := (TauCeti.forall_flowOfLipschitz_eq_self_iff hv 0).mpr hv0
    simp [V, h0]
  · have hlow : IntervalIntegrable (fun _ : ℝ ↦ Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2) volume 0 T :=
      intervalIntegrable_const
    have hint :=
      intervalIntegral.integral_mono_on hT.le hlow ((hflow_cont x).intervalIntegrable 0 T)
        fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      dsimp [V, k₁]
      linarith [show T * (Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2) =
        T * Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2 by ring]
    · have h1 := norm_flowOfLipschitz_ge_exp_neg hv hv0 x ht.1
      have harg : -((K : ℝ) * T) ≤ -((K : ℝ) * t) := by
        nlinarith [ht.2, show (0 : ℝ) ≤ K from K.coe_nonneg]
      have h2 : Real.exp (-((K : ℝ) * T)) * ‖x‖ ≤ Real.exp (-((K : ℝ) * t)) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr harg) (norm_nonneg x)
      have hsq : (Real.exp (-((K : ℝ) * T)) * ‖x‖) ^ 2 ≤ ‖φ t x‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) (h2.trans h1) 2
      have hexp2 : (Real.exp (-((K : ℝ) * T))) ^ 2 = Real.exp (-2 * (K : ℝ) * T) := by
        rw [← Real.exp_natCast_mul]; congr 1; ring
      calc Real.exp (-2 * (K : ℝ) * T) * ‖x‖ ^ 2
          = (Real.exp (-((K : ℝ) * T)) * ‖x‖) ^ 2 := by rw [mul_pow, hexp2]
        _ ≤ ‖φ t x‖ ^ 2 := hsq
  · have hup :
        IntervalIntegrable (fun _ : ℝ ↦ M ^ 2 * ‖x‖ ^ 2) volume 0 T :=
      intervalIntegrable_const
    have hint := intervalIntegral.integral_mono_on hT.le ((hflow_cont x).intervalIntegrable 0 T) hup
      fun t ht ↦ ?_
    · rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint
      dsimp [V, k₂]
      linarith [show T * (M ^ 2 * ‖x‖ ^ 2) = T * M ^ 2 * ‖x‖ ^ 2 by ring]
    · have h1 := hflow_decay x ht.1
      have hexp1 : Real.exp (-ρ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.1])
      have h2 : ‖φ t x‖ ≤ M * ‖x‖ := by
        calc ‖φ t x‖ ≤ M * Real.exp (-ρ * t) * ‖x‖ := h1
          _ ≤ M * 1 * ‖x‖ := by gcongr
          _ = M * ‖x‖ := by ring
      calc ‖φ t x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ = M ^ 2 * ‖x‖ ^ 2 := by ring
  · have hV_diff : HasFDerivAt V (fderiv ℝ V x) x :=
      (hV_cd.differentiable one_ne_zero x).hasFDerivAt
    have hchain : HasDerivAt (fun s : ℝ ↦ V (φ s x)) (fderiv ℝ V x (v x)) 0 := by
      have hφ0 := TauCeti.hasDerivAt_flowOfLipschitz hv x 0
      have hV_diff0 : HasFDerivAt V (fderiv ℝ V (φ 0 x)) (φ 0 x) := by
        simpa only [Flow.map_zero_apply] using hV_diff
      have hc := hV_diff0.comp_hasDerivAt 0 hφ0
      simpa only [Function.comp_def, Flow.map_zero_apply] using hc
    have hshift : (fun s : ℝ ↦ V (φ s x)) =
        fun s : ℝ ↦ (∫ u in (0 : ℝ)..(T + s), ‖φ u x‖ ^ 2 ∂volume) -
          (∫ u in (0 : ℝ)..s, ‖φ u x‖ ^ 2 ∂volume) := by
      ext s
      dsimp [V]
      have hsemi : (fun t : ℝ ↦ ‖φ t (φ s x)‖ ^ 2) = fun t : ℝ ↦ ‖φ (t + s) x‖ ^ 2 :=
        funext fun t ↦ by rw [← Flow.map_add]
      rw [hsemi, intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ ‖φ u x‖ ^ 2) s, zero_add]
      have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        ((hflow_cont x).intervalIntegrable 0 s) ((hflow_cont x).intervalIntegrable s (T + s))
      linarith
    have hftc1 : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(T + s), ‖φ u x‖ ^ 2 ∂volume)
        (‖φ T x‖ ^ 2) 0 := by
      have hr : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, ‖φ r x‖ ^ 2 ∂volume)
          (‖φ (T + 0) x‖ ^ 2) (T + 0) := by
        simpa only [add_zero] using ((hflow_cont x).integral_hasStrictDerivAt 0 T).hasDerivAt
      have hcomp := hr.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add T)
      simpa [Function.comp_def] using hcomp
    have hftc2 : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, ‖φ u x‖ ^ 2 ∂volume) (‖x‖ ^ 2) 0 := by
      have hr : HasDerivAt (fun u ↦ ∫ r in (0 : ℝ)..u, ‖φ r x‖ ^ 2 ∂volume) (‖φ 0 x‖ ^ 2) 0 :=
        ((hflow_cont x).integral_hasStrictDerivAt 0 0).hasDerivAt
      simpa only [Flow.map_zero_apply] using hr
    have hftc : HasDerivAt (fun s : ℝ ↦ V (φ s x)) (‖φ T x‖ ^ 2 - ‖x‖ ^ 2) 0 := by
      rw [hshift]
      exact hftc1.sub hftc2
    have hderiv_eq : fderiv ℝ V x (v x) = ‖φ T x‖ ^ 2 - ‖x‖ ^ 2 := hchain.unique hftc
    rw [hderiv_eq]
    have hT_ge : Real.log (2 * M ^ 2 + 1) / (2 * ρ) ≤ T := le_max_right 1 _
    have h2ρT : Real.log (2 * M ^ 2 + 1) ≤ 2 * ρ * T := by
      have h1 := (div_le_iff₀ (by positivity : 0 < 2 * ρ)).mp hT_ge
      linarith
    have hexp_bound : M ^ 2 * Real.exp (-2 * ρ * T) ≤ 1 / 2 := by
      have hexp_le : Real.exp (-2 * ρ * T) ≤ (2 * M ^ 2 + 1)⁻¹ := by
        rw [show -2 * ρ * T = -(2 * ρ * T) by ring, Real.exp_neg]
        exact inv_anti₀ (by positivity) ((Real.exp_log (by positivity)).symm.trans_le
          (Real.exp_le_exp.mpr h2ρT))
      calc M ^ 2 * Real.exp (-2 * ρ * T)
          ≤ M ^ 2 * (2 * M ^ 2 + 1)⁻¹ := mul_le_mul_of_nonneg_left hexp_le (sq_nonneg M)
        _ ≤ 1 / 2 := by
            rw [div_eq_mul_inv, mul_inv_le_iff₀ (by positivity)]
            nlinarith [sq_nonneg M]
    have hφT : ‖φ T x‖ ^ 2 ≤ M ^ 2 * Real.exp (-2 * ρ * T) * ‖x‖ ^ 2 := by
      have h1 := hflow_decay x hT.le
      calc ‖φ T x‖ ^ 2 ≤ (M * Real.exp (-ρ * T) * ‖x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = M ^ 2 * (Real.exp (-ρ * T)) ^ 2 * ‖x‖ ^ 2 := by ring
        _ = M ^ 2 * Real.exp (-2 * ρ * T) * ‖x‖ ^ 2 := by
            rw [← Real.exp_natCast_mul]; congr 2; ring_nf
    have hhalf : ‖φ T x‖ ^ 2 ≤ (1 / 2) * ‖x‖ ^ 2 :=
      hφT.trans (mul_le_mul_of_nonneg_right hexp_bound (sq_nonneg ‖x‖))
    dsimp [k₃]
    linarith

/-- **Quadratic Lyapunov characterization of global exponential stability** for $C^1$ globally
Lipschitz vector fields `v : H → H` with `v 0 = 0`: global exponential decay holds if and only
if there exists a $C^1$ quadratic Lyapunov function `V : H → ℝ` certifying exponential decay. -/
theorem isExpStableOn_iff_exists_quadraticLyapunov {v : H → H} {K : ℝ≥0}
    (hv : LipschitzWith K v) (hvs : ContDiff ℝ 1 v) (hv0 : v 0 = 0) :
    (∃ M > (0 : ℝ), ∃ ρ > (0 : ℝ),
      ∀ x : ℝ → H, IsGlobalForwardODESol v Set.univ (x 0) x →
        ∀ t ≥ (0 : ℝ), ‖x t‖ ≤ M * Real.exp (-ρ * t) * ‖x 0‖) ↔
      ∃ (V : H → ℝ) (k₁ k₂ k₃ : ℝ),
        ContDiff ℝ 1 V ∧ 0 < k₁ ∧ 0 < k₂ ∧ 0 < k₃ ∧ V 0 = 0 ∧
        (∀ x : H, k₁ * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ k₂ * ‖x‖ ^ 2) ∧
        (∀ x : H, fderiv ℝ V x (v x) ≤ -k₃ * ‖x‖ ^ 2) := by
  refine ⟨fun ⟨M, hM, ρ, hρ, hexp⟩ ↦
    exists_contDiff_quadraticLyapunov_of_expDecay hv hvs hv0 hM hρ hexp, ?_⟩
  rintro ⟨V, k₁, k₂, k₃, hV_cd, hk₁, hk₂, hk₃, _, hquad, hdec⟩
  refine ⟨Real.sqrt (k₂ / k₁), Real.sqrt_pos.mpr (div_pos hk₂ hk₁), k₃ / (2 * k₂), by positivity,
    fun x hx t ht ↦ ?_⟩
  have hcomp : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt (fun u ↦ V (x u)) (fderiv ℝ V (x s) (v (x s))) (Ici s) s :=
    fun s hs ↦ ((hV_cd.differentiable one_ne_zero (x s)).hasFDerivAt).comp_hasDerivWithinAt s
      ((hx.2.2 s hs).mono (Ici_subset_Ici.mpr hs))
  have hdecay := quadraticLyapunov_exp_decay hk₁ hk₂ hk₃.le
    (hV_cd.continuous.comp_continuousOn hx.continuousOn) hcomp
    (fun s _ ↦ (hquad (x s)).1) (fun s _ ↦ (hquad (x s)).2) (fun s _ ↦ hdec (x s)) ht
  calc ‖x t‖ ≤ Real.sqrt (k₂ / k₁) * ‖x 0‖ * Real.exp (-(k₃ / (2 * k₂)) * (t - 0)) := hdecay.2
    _ = Real.sqrt (k₂ / k₁) * Real.exp (-(k₃ / (2 * k₂)) * t) * ‖x 0‖ := by ring_nf

end ConverseQuadraticLyapunov

/-! ### 3. Active and Sharpness Witnesses -/

section Witnesses

/-- **Active quadratic Lyapunov witness**: the linear damping field `v x = -x` on `ℝ` admits
`V x = (1 / 2) * x ^ 2` with `k₁ = k₂ = 1 / 2` and `k₃ = 1`. -/
private theorem linearDamping_quadraticLyapunov_witness :
    let v : ℝ → ℝ := fun x ↦ -x
    let V : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * x ^ 2
    ContDiff ℝ 1 V ∧ V 0 = 0 ∧
      (∀ x : ℝ, (1 / 2 : ℝ) * ‖x‖ ^ 2 ≤ V x ∧ V x ≤ (1 / 2 : ℝ) * ‖x‖ ^ 2) ∧
      (∀ x : ℝ, fderiv ℝ V x (v x) ≤ -(1 : ℝ) * ‖x‖ ^ 2) := by
  dsimp only
  refine ⟨contDiff_const.mul (contDiff_id.pow 2), by norm_num, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [Real.norm_eq_abs, sq_abs]
    exact ⟨le_rfl, le_rfl⟩
  · have hd : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * y ^ 2) x x := by
      simpa [mul_assoc] using ((hasDerivAt_id x).pow 2).const_mul (1 / 2 : ℝ)
    rw [hd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, Real.norm_eq_abs,
      sq_abs, smul_eq_mul]
    linarith [sq_nonneg x]

/-- **Sharpness witness for sublinear exponent `α < 1`**: when `α = 1`, `v(t) = Real.exp (-t)`
satisfies `v' t ≤ -1 * v t ^ (1 : ℝ)` and `0 < v t` for all `t ≥ 0`, so finite-time extinction
fails without `α < 1`. -/
theorem not_finiteTime_without_sublinear_exponent :
    let v : ℝ → ℝ := fun t ↦ Real.exp (-t)
    ContinuousOn v (Ici 0) ∧ (∀ t ≥ (0 : ℝ), 0 < v t) ∧
      (∀ t ≥ (0 : ℝ), HasDerivWithinAt v (-v t) (Ici t) t) ∧
      (∀ t ≥ (0 : ℝ), -v t ≤ -(1 : ℝ) * v t ^ (1 : ℝ)) := by
  dsimp only
  refine ⟨(Real.continuous_exp.comp continuous_neg).continuousOn, fun t _ ↦ Real.exp_pos _,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · have hd : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
      simpa using (hasDerivAt_id t).neg.exp
    exact hd.hasDerivWithinAt
  · rw [Real.rpow_one]
    linarith

end Witnesses

end PaperLib.ODE
