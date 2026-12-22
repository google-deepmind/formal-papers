module

public import PaperLib.Analysis.Approximation.LegendreProjection
public import PaperLib.Analysis.SingularSturmLiouville.NeumannBesselSeries

import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Legendre
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Uniform Strip Approximation and Moment Convergence for Sturm–Liouville NSBF

This module proves the quantitative convergence theorems for Neumann series of Bessel functions
(NSBF) on `[0, l]` with `q ∈ L²((0, l]; ℂ)` (`0 ≤ l`) under standard Lean axioms:

1. `SingularSturmLiouville.tendsto_abs_sub_legendreProj_of_w1p`: uniform convergence
   `sup_{t ∈ [0, 1]} |q(t) - P_N q(t)| → 0` of shifted Legendre partial sums for every Sobolev
   function `u ∈ W^{1,2}(0, 1)`.
2. `SingularSturmLiouville.nsbf_uniform_strip_approx` and
   `SingularSturmLiouville.fund_uniform_strip_approx`: uniform horizontal-strip remainder bounds
   `‖φ(ρ, x) - φ_N(ρ, x)‖ ≤ ε̃_N(x) sinh(C x) / C` and
   `‖ρ S(ρ, x) - ρ S_N(ρ, x)‖ ≤ ε̃_N(x) sinh(C x) / C` on `|Im ρ| ≤ C` with `ε̃_N(x) → 0`
   independent of `C` and `ρ`.
3. `SingularSturmLiouville.nsbfMomentEven_tendsto_half_integral` and
   `SingularSturmLiouville.nsbfMomentOdd_tendsto_half_integral`: convergence of the normalized
   even and odd Fourier–Legendre moment partial sums `∑_{m < N} β_{2m}(x) / x` and
   `∑_{m < N} β_{2m+1}(x) / x` to `(1 / 2) ∫₀ˣ q(t) dt` for `x ∈ (0, l]`.

## References

* Vladislav V. Kravchenko, L. Estefania Murcia-Lozano, Nikolaos Pallikarakis, *Neumann series of
  Bessel functions in direct and inverse spherically symmetric transmission eigenvalue
  problems*, arXiv:2507.16554 (2025) (source licensed under CC BY 4.0).
-/

open Complex Filter MeasureTheory Set Topology

namespace SingularSturmLiouville

public section

/-! ### Uniform $H^1(0, 1)$ Fourier–Legendre Convergence -/

private lemma continuous_legendre_eval (n : ℕ) :
    Continuous (fun t : ℝ ↦ (Polynomial.legendre n).eval t) := by
  rw [show (fun t : ℝ ↦ (Polynomial.legendre n).eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range ((Polynomial.legendre n).natDegree + 1),
        (Polynomial.legendre n).coeff i * t ^ i from
    funext fun t ↦ (Polynomial.legendre n).eval_eq_sum_range t]
  fun_prop

private lemma contDiff_poly_eval (p : Polynomial ℝ) (n : ℕ∞) :
    ContDiff ℝ n (fun t : ℝ ↦ p.eval t) := by
  rw [show (fun t : ℝ ↦ p.eval t) =
      fun t : ℝ ↦ ∑ i ∈ Finset.range (p.natDegree + 1), p.coeff i * t ^ i from
    funext fun t ↦ p.eval_eq_sum_range t]
  exact ContDiff.sum fun i _ ↦ contDiff_const.mul (contDiff_id.pow i)

private lemma legendreProj_sub (n : ℕ) {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Icc (0 : ℝ) 1)) (hf₂ : ContinuousOn f₂ (Icc (0 : ℝ) 1)) (t : ℝ) :
    Polynomial.legendreProj n (fun s ↦ f₁ s - f₂ s) t =
      Polynomial.legendreProj n f₁ t - Polynomial.legendreProj n f₂ t := by
  simp only [Polynomial.legendreProj_apply, Polynomial.legendreCoeff_def]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have h1 : IntervalIntegrable
      (fun x ↦ f₁ x * Polynomial.shiftedLegendreOrthonormal m x) volume 0 1 :=
    (hf₁.mul (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn
      ).intervalIntegrable_of_Icc zero_le_one
  have h2 : IntervalIntegrable
      (fun x ↦ f₂ x * Polynomial.shiftedLegendreOrthonormal m x) volume 0 1 :=
    (hf₂.mul (Polynomial.continuous_shiftedLegendreOrthonormal m).continuousOn
      ).intervalIntegrable_of_Icc zero_le_one
  have heq : (∫ x in (0 : ℝ)..1, (f₁ x - f₂ x) * Polynomial.shiftedLegendreOrthonormal m x) =
      (∫ x in (0 : ℝ)..1, f₁ x * Polynomial.shiftedLegendreOrthonormal m x) -
        ∫ x in (0 : ℝ)..1, f₂ x * Polynomial.shiftedLegendreOrthonormal m x := by
    rw [← intervalIntegral.integral_sub h1 h2]
    refine intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [heq]
  ring

private lemma intervalRepresentativeL_eq_of_continuousOn
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Icc (0 : ℝ) 1))
    (hae : TauCeti.W1p.value u =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨t, ht⟩ = f t := by
  let w : C(Icc (0 : ℝ) 1, ℝ) :=
    ⟨fun x : Icc (0 : ℝ) 1 ↦ f x.val, continuousOn_iff_continuous_domRestrict.mp hf⟩
  have hw : TauCeti.W1p.intervalRepresentativeL zero_lt_one u = w := by
    rw [TauCeti.W1p.intervalRepresentativeL_eq_iff]
    refine hae.trans ?_
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun x hx ↦ ?_
    change f x = f (Set.projIcc 0 1 zero_le_one x : ℝ)
    rw [Set.projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hx)]
  exact DFunLike.congr_fun hw ⟨t, ht⟩

private lemma w1p_of_contDiff {f f' : ℝ → ℝ} (hf : ContDiff ℝ 1 f)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) :
    ∃ w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2,
      TauCeti.W1p.value w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f ∧
      TauCeti.W1p.gradient w =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] f' := by
  have hf_cont : Continuous f := hf.continuous
  have hf'_cont : Continuous f' := by
    have hdeq : f' = deriv f := funext fun t ↦ (hderiv t).deriv.symm
    rw [hdeq]
    exact hf.continuous_deriv le_rfl
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf_cont.continuousOn
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont.continuousOn
  have hf_mem : MemLp f 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound
      ((hf_cont.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M₀
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hM₀ u (Ioo_subset_Icc_self hu))
  have hf'_mem : MemLp f' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
    MemLp.of_bound
      ((hf'_cont.continuousOn.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) M₁
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
        exact hM₁ u (Ioo_subset_Icc_self hu))
  have hf'_int : IntegrableOn f' (Ioo (0 : ℝ) 1) := hf'_mem.integrable one_le_two
  have heq : ∀ u ∈ Ioo (0 : ℝ) 1, f u = f 0 + ∫ v in (0 : ℝ)..u, f' v := fun u hu ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1.le
      hf_cont.continuousOn (fun v _ ↦ hderiv v) (hf'_cont.intervalIntegrable 0 u)
    linarith
  have hweak_line : TauCeti.HasWeakLineDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ f f' 1 := by
    have hconst := TauCeti.hasWeakLineDerivOn_const (μ := volume)
      (Ω := (⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) (v := (1 : ℝ)) (f 0)
    have hprim := TauCeti.hasWeakLineDerivOn_intervalIntegral_left hf'_int
    refine ((hconst.add hprim).congr_ae ?_).congr_ae_deriv (EventuallyEq.of_eq (zero_add f'))
    change ∀ᵐ u ∂volume.restrict (Ioo (0 : ℝ) 1), f 0 + ∫ v in (0 : ℝ)..u, f' v = f u
    rw [ae_restrict_iff' measurableSet_Ioo]
    exact Eventually.of_forall fun u hu ↦ (heq u hu).symm
  have hweak_fderiv : TauCeti.HasWeakFDerivOn volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (hf_mem.toLp f) (fun u ↦ innerSL ℝ ((hf'_mem.toLp f') u)) := by
    rw [TauCeti.hasWeakFDerivOn_iff]
    intro v
    have hv := (hweak_line.smul_direction v).congr_ae hf_mem.coeFn_toLp.symm
    rw [show (v • (1 : ℝ)) = v by simp] at hv
    refine hv.congr_ae_deriv ?_
    filter_upwards [hf'_mem.coeFn_toLp] with u hu
    simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply, conj_trivial,
      hu]
  exact ⟨TauCeti.W1p.mk (hf_mem.toLp f) (hf'_mem.toLp f') hweak_fderiv,
    by rw [TauCeti.W1p.value_mk]; exact hf_mem.coeFn_toLp,
    by rw [TauCeti.W1p.gradient_mk]; exact hf'_mem.coeFn_toLp⟩

/-- **Uniform $H^1(0, 1)$ convergence of Fourier–Legendre projections**: for every
`u ∈ W^{1,2}(0, 1)` with continuous representative `q`, `sup_{t ∈ [0, 1]} |q(t) - P_N q(t)| → 0`
as `N → ∞`. -/
theorem tendsto_abs_sub_legendreProj_of_w1p
    (u : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2) :
    ∀ ε > 0, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      |TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨t, ht⟩ -
        Polynomial.legendreProj N
          (fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
            (Set.projIcc 0 1 zero_le_one s)) t| < ε := by
  classical
  intro ε hε
  let g : ℝ → ℝ := fun t ↦ TauCeti.W1p.gradient u t
  have hg_mem : MemLp g 2 (volume.restrict (Ioo (0 : ℝ) 1)) := Lp.memLp (TauCeti.W1p.gradient u)
  have h2pos : (0 : ℝ) < 2 := two_pos
  have h2eq : ENNReal.ofReal (2 : ℝ) = 2 := by norm_num
  have hg_mem' : MemLp g (ENNReal.ofReal (2 : ℝ)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    h2eq ▸ hg_mem
  obtain ⟨g₀, hg₀_int, _⟩ :=
    hg_mem'.exists_boundedContinuous_integral_rpow_sub_le h2pos (ε := (ε / 2) ^ 2) (by positivity)
  let g₀' : ℝ → ℝ := fun t ↦ g₀ t
  have hg₀_cont : ContinuousOn g₀' (Icc (0 : ℝ) 1) := g₀.continuous.continuousOn
  have hleg_lim := Polynomial.tendsto_integral_sub_legendreProj_sq hg₀_cont
  rw [Metric.tendsto_atTop] at hleg_lim
  obtain ⟨M, hM⟩ := hleg_lim ((ε / 2) ^ 2) (by positivity)
  let h := Polynomial.legendreProj M g₀'
  have hM_dist := hM M le_rfl
  rw [Real.dist_eq, sub_zero,
    abs_of_nonneg (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ sq_nonneg _)] at hM_dist
  let ph : Polynomial ℝ := ∑ m ∈ Finset.range M,
    Polynomial.C (Polynomial.legendreCoeff g₀' m * Real.sqrt (2 * (m : ℝ) + 1)) *
      (Polynomial.legendre m).comp (Polynomial.C 2 * Polynomial.X - 1)
  have hph_eval (t : ℝ) : ph.eval t = h t := by
    dsimp only [ph, h]
    rw [← Polynomial.coe_evalRingHom, map_sum]
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_comp, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.legendreProj_apply,
      Polynomial.shiftedLegendreOrthonormal_apply]
    refine Finset.sum_congr rfl fun m _ ↦ by ring
  have hph_deg : ph.degree < ((M : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro m hm
    have hm' := Finset.mem_range.mp hm
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    refine (add_le_add Polynomial.degree_C_le le_rfl).trans_lt ?_
    rw [zero_add]
    refine Polynomial.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr ?_)
    rw [Polynomial.natDegree_comp, Polynomial.natDegree_legendre]
    have hlin : (Polynomial.C (2 : ℝ) * Polynomial.X - 1).natDegree = 1 := by
      rw [show Polynomial.C (2 : ℝ) * Polynomial.X - 1 =
          Polynomial.C (2 : ℝ) * Polynomial.X + Polynomial.C (-1 : ℝ) by simp [sub_eq_add_neg],
        Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul_X _ two_ne_zero]
    rw [hlin, mul_one]
    exact hm'
  let P : Polynomial ℝ :=
    Polynomial.C (TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨0, ⟨le_rfl, zero_le_one⟩⟩) +
      ∑ k ∈ ph.support, Polynomial.C (ph.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)
  have hP_deriv (t : ℝ) : HasDerivAt (fun s ↦ P.eval s) (h t) t := by
    rw [← hph_eval t]
    have hsum : HasDerivAt (fun s ↦ (∑ k ∈ ph.support,
        Polynomial.C (ph.coeff k / ((k : ℝ) + 1)) * Polynomial.X ^ (k + 1)).eval s)
        (∑ k ∈ ph.support, ph.coeff k * t ^ k) t := by
      have hterm : ∀ k ∈ ph.support,
          HasDerivAt (fun s : ℝ ↦ (ph.coeff k / ((k : ℝ) + 1)) * s ^ (k + 1))
            (ph.coeff k * t ^ k) t := fun k _ ↦ by
        have hk := ((hasDerivAt_pow (k + 1) t).const_mul (ph.coeff k / ((k : ℝ) + 1)))
        refine hk.congr_deriv ?_
        have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hne]
      have hd := HasDerivAt.sum hterm
      refine hd.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
      dsimp only
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [Polynomial.coe_evalRingHom]
    have hc : HasDerivAt (fun s : ℝ ↦ (Polynomial.C (TauCeti.W1p.intervalRepresentativeL
        zero_lt_one u ⟨0, ⟨le_rfl, zero_le_one⟩⟩)).eval s) 0 t := by
      simpa only [Polynomial.eval_C] using hasDerivAt_const t _
    have hfull := hc.add hsum
    simp only [zero_add] at hfull
    refine (hfull.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)).congr_deriv ?_
    · simp [P]
    · conv_rhs => rw [ph.as_sum_support_C_mul_X_pow]
      rw [← Polynomial.coe_evalRingHom, map_sum]
      simp [Polynomial.coe_evalRingHom]
  have hP_deg : P.degree < ((M + 1 : ℕ) : WithBot ℕ) := by
    have hcd : (Polynomial.C (TauCeti.W1p.intervalRepresentativeL zero_lt_one u
        ⟨0, ⟨le_rfl, zero_le_one⟩⟩)).degree < ((M + 1 : ℕ) : WithBot ℕ) :=
      Polynomial.degree_C_le.trans_lt (Nat.cast_lt.mpr (Nat.succ_pos M))
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt hcd ?_)
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    have hk_lt : k < M := by
      by_contra hge
      have hlt : ph.degree < (k : WithBot ℕ) :=
        hph_deg.trans_le (Nat.cast_le.mpr (not_lt.mp hge))
      exact (Polynomial.mem_support_iff.mp hk) (Polynomial.coeff_eq_zero_of_degree_lt hlt)
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    refine (add_le_add Polynomial.degree_C_le le_rfl).trans_lt ?_
    rw [zero_add, Polynomial.degree_X_pow]
    exact Nat.cast_lt.mpr (by omega)
  obtain ⟨wH, hwH_val, hwH_grad⟩ := w1p_of_contDiff (contDiff_poly_eval P 1) hP_deriv
  have hwH_rep : ∀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL zero_lt_one wH ⟨t, ht⟩ = P.eval t :=
    fun t ht ↦ intervalRepresentativeL_eq_of_continuousOn wH
      (contDiff_poly_eval P 1).continuous.continuousOn hwH_val ht
  have hnorm_grad : ‖TauCeti.W1p.gradient (u - wH)‖ < ε := by
    have hgrad_sub : TauCeti.W1p.gradient (u - wH) = TauCeti.W1p.gradient u -
        TauCeti.W1p.gradient wH := map_sub TauCeti.W1p.gradient u wH
    obtain ⟨Mh, hMh⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (Polynomial.continuous_legendreProj M g₀').continuousOn
    have hh_mem : MemLp h 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      MemLp.of_bound
        (((Polynomial.continuous_legendreProj M g₀').continuousOn.mono
          Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Mh
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hMh t (Ioo_subset_Icc_self ht))
    obtain ⟨Mg₀, hMg₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg₀_cont
    have hg₀_mem : MemLp g₀' 2 (volume.restrict (Ioo (0 : ℝ) 1)) :=
      MemLp.of_bound
        ((hg₀_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) Mg₀
        (by
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          exact hMg₀ t (Ioo_subset_Icc_self ht))
    have hwH_lp : TauCeti.W1p.gradient wH = hh_mem.toLp h := by
      ext1
      exact hwH_grad.trans hh_mem.coeFn_toLp.symm
    have htri : ‖TauCeti.W1p.gradient u - TauCeti.W1p.gradient wH‖ ≤
        ‖TauCeti.W1p.gradient u - hg₀_mem.toLp g₀'‖ + ‖hg₀_mem.toLp g₀' - hh_mem.toLp h‖ := by
      simpa [hwH_lp] using norm_sub_le_norm_sub_add_norm_sub
        (TauCeti.W1p.gradient u) (hg₀_mem.toLp g₀') (hh_mem.toLp h)
    have hnorm1 : ‖TauCeti.W1p.gradient u - hg₀_mem.toLp g₀'‖ ≤ ε / 2 := by
      have hae1 : ((TauCeti.W1p.gradient u - hg₀_mem.toLp g₀' :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ g t - g₀' t := by
        filter_upwards [Lp.coeFn_sub (TauCeti.W1p.gradient u) (hg₀_mem.toLp g₀'),
          hg₀_mem.coeFn_toLp] with t ht1 ht2
        rw [ht1, Pi.sub_apply, ht2]
      have hsq : ‖TauCeti.W1p.gradient u - hg₀_mem.toLp g₀'‖ ^ 2 ≤ (ε / 2) ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
        change ∫ t in Ioo (0 : ℝ) 1,
            ‖((TauCeti.W1p.gradient u - hg₀_mem.toLp g₀' :
              Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) t)‖ ^ 2 ≤ (ε / 2) ^ 2
        have hcongr : ∫ t in Ioo (0 : ℝ) 1,
            ‖((TauCeti.W1p.gradient u - hg₀_mem.toLp g₀' :
              Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) t)‖ ^ 2 =
            ∫ t in Ioo (0 : ℝ) 1, ‖g t - g₀ t‖ ^ (2 : ℝ) := by
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mp hae1] with t ht htmem
          rw [ht htmem]
          simp [g₀']
        rw [hcongr]
        exact hg₀_int
      rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq (by linarith : (0 : ℝ) ≤ ε / 2)]
      exact Real.sqrt_le_sqrt hsq
    have hnorm2 : ‖hg₀_mem.toLp g₀' - hh_mem.toLp h‖ < ε / 2 := by
      have hae2 : ((hg₀_mem.toLp g₀' - hh_mem.toLp h :
          Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) : ℝ → ℝ) =ᵐ[
            volume.restrict (Ioo (0 : ℝ) 1)] fun t ↦ g₀' t - h t := by
        filter_upwards [Lp.coeFn_sub (hg₀_mem.toLp g₀') (hh_mem.toLp h),
          hg₀_mem.coeFn_toLp, hh_mem.coeFn_toLp] with t ht1 ht2 ht3
        rw [ht1, Pi.sub_apply, ht2, ht3]
      have hsq : ‖hg₀_mem.toLp g₀' - hh_mem.toLp h‖ ^ 2 < (ε / 2) ^ 2 := by
        rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
        change ∫ t in Ioo (0 : ℝ) 1,
            ‖((hg₀_mem.toLp g₀' - hh_mem.toLp h :
              Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) t)‖ ^ 2 < (ε / 2) ^ 2
        have hcongr : ∫ t in Ioo (0 : ℝ) 1,
            ‖((hg₀_mem.toLp g₀' - hh_mem.toLp h :
              Lp ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))) t)‖ ^ 2 =
            ∫ t in (0 : ℝ)..1, (g₀' t - h t) ^ 2 := by
          rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
          refine setIntegral_congr_ae measurableSet_Ioo ?_
          filter_upwards [ae_restrict_iff' measurableSet_Ioo |>.mp hae2] with t ht htmem
          rw [ht htmem]
          simp [Real.norm_eq_abs, sq_abs]
        rw [hcongr]
        exact hM_dist
      have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by linarith)] at hsqrt
    rw [hgrad_sub]
    linarith
  refine ⟨M + 1, fun N hN t ht ↦ ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hdegN : P.degree < (N : WithBot ℕ) := hP_deg.trans_le (Nat.cast_le.mpr hN)
  have hP_proj (s : ℝ) : Polynomial.legendreProj N (fun r ↦ P.eval r) s = P.eval s :=
    Polynomial.legendreProj_eval_eq_of_degree_lt hdegN s
  let q : ℝ → ℝ := fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one u
    (Set.projIcc 0 1 zero_le_one s)
  let qdiff : ℝ → ℝ := fun s ↦ TauCeti.W1p.intervalRepresentativeL zero_lt_one (u - wH)
    (Set.projIcc 0 1 zero_le_one s)
  have hq_cont : ContinuousOn q (Icc (0 : ℝ) 1) :=
    ((TauCeti.W1p.intervalRepresentativeL zero_lt_one u).continuous.comp
      continuous_projIcc).continuousOn
  let Pproj : ℝ → ℝ := fun s ↦ P.eval (Set.projIcc 0 1 zero_le_one s)
  have hPproj_c : ContinuousOn Pproj (Icc (0 : ℝ) 1) :=
    ((contDiff_poly_eval P 1).continuous.comp
      (continuous_subtypeVal.comp continuous_projIcc)).continuousOn
  have hqdiff_eq (s : ℝ) : qdiff s = q s - Pproj s := by
    have hmem : (Set.projIcc 0 1 zero_le_one s : ℝ) ∈ Icc (0 : ℝ) 1 :=
      (Set.projIcc 0 1 zero_le_one s).property
    simp only [qdiff, q, Pproj, map_sub, sub_apply]
    rw [hwH_rep (Set.projIcc 0 1 zero_le_one s).val hmem]
  have hbound := Polynomial.abs_sub_legendreProj_le_of_w1p (u - wH) hN1 ht
  have hlhs : TauCeti.W1p.intervalRepresentativeL zero_lt_one (u - wH) ⟨t, ht⟩ -
      Polynomial.legendreProj N qdiff t =
      TauCeti.W1p.intervalRepresentativeL zero_lt_one u ⟨t, ht⟩ -
        Polynomial.legendreProj N q t := by
    have hP_proj' : Polynomial.legendreProj N Pproj t = P.eval t := by
      rw [← hP_proj t]
      simp only [Polynomial.legendreProj_apply, Polynomial.legendreCoeff_def]
      refine Finset.sum_congr rfl fun m _ ↦ congrArg (· * _) (intervalIntegral.integral_congr
        fun s hs ↦ ?_)
      rw [uIcc_of_le zero_le_one] at hs
      simp [Pproj, Set.projIcc_of_mem zero_le_one hs]
    have hproj : Polynomial.legendreProj N qdiff t =
        Polynomial.legendreProj N q t - P.eval t := by
      rw [show qdiff = fun s ↦ q s - Pproj s from funext hqdiff_eq,
        legendreProj_sub N hq_cont hPproj_c t, hP_proj']
    simp only [map_sub, sub_apply]
    rw [hwH_rep t ht, hproj]
    ring
  rw [hlhs] at hbound
  exact hbound.trans_lt hnorm_grad

/-! ### Trigonometric Strip Estimates and Shifted Legendre Identities -/

private lemma sphericalBesselJ_neg (n : ℕ) (z : ℂ) :
    Complex.sphericalBesselJ n (-z) = (-1 : ℂ) ^ n * Complex.sphericalBesselJ n z := by
  have h1 := Complex.hasSum_sphericalBesselJ n (-z)
  have h2 := (Complex.hasSum_sphericalBesselJ n z).mul_left ((-1 : ℂ) ^ n)
  have hfun : (fun k : ℕ ↦ (-1 : ℂ) ^ n * Complex.sphericalBesselJTerm n k z) =
      fun k : ℕ ↦ Complex.sphericalBesselJTerm n k (-z) := by
    ext k
    simp only [Complex.sphericalBesselJTerm_def]
    rw [show (-z) ^ (n + 2 * k) = (-1 : ℂ) ^ (n + 2 * k) * z ^ (n + 2 * k) by
        rw [← mul_pow, neg_one_mul],
      show (-1 : ℂ) ^ (n + 2 * k) = (-1 : ℂ) ^ n by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, mul_one]]
    ring
  rw [hfun] at h2
  exact h1.unique h2

private lemma integral_legendre_mul_cos_even (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
      Complex.cos (z * (t : ℂ)) =
      2 * (-1 : ℂ) ^ m * Complex.sphericalBesselJ (2 * m) z := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m) (-z)
  rw [sphericalBesselJ_neg, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow, one_mul] at hneg
  have hadd := congrArg (· / (2 : ℂ)) (congrArg₂ (· + ·) hpos hneg)
  have hlegC : Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_div] at hadd
  have hcongr : ∫ t in (-1 : ℝ)..1,
      ((((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ)) +
        (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ))) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.cos (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.cos, show Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I by ring,
      show Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I by ring]
    ring
  rw [hcongr, pow_mul, Complex.I_sq] at hadd
  simpa [mul_div_cancel_right₀ _ (two_ne_zero : (2 : ℂ) ≠ 0)] using hadd

private lemma integral_legendre_mul_cos_odd (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
      Complex.cos (z * (t : ℂ)) = 0 := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m + 1) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m + 1) (-z)
  rw [sphericalBesselJ_neg, pow_add (-1 : ℂ) (2 * m) 1, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow,
    one_mul, pow_one] at hneg
  have hadd := congrArg (· / (2 : ℂ)) (congrArg₂ (· + ·) hpos hneg)
  have hlegC :
      Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m + 1))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_add hint1 hint2, ← intervalIntegral.integral_div] at hadd
  have hcongr : ∫ t in (-1 : ℝ)..1,
      ((((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ)) +
        (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ))) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.cos (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.cos, show Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I by ring,
      show Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I by ring]
    ring
  rw [hcongr] at hadd
  simpa using hadd

private lemma integral_legendre_mul_sin_even (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
      Complex.sin (z * (t : ℂ)) = 0 := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m) (-z)
  rw [sphericalBesselJ_neg, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow, one_mul] at hneg
  have hsub := congrArg (fun w : ℂ ↦ w * Complex.I / 2) (congrArg₂ (· - ·) hneg hpos)
  have hlegC : Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_div] at hsub
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ)) -
        (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ))) * Complex.I) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m)).eval t : ℝ) : ℂ) *
        Complex.sin (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.sin, show Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I by ring,
      show Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I by ring]
    ring
  rw [hcongr] at hsub
  simpa using hsub

private lemma integral_legendre_mul_sin_odd (m : ℕ) (z : ℂ) :
    ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
      Complex.sin (z * (t : ℂ)) =
      2 * (-1 : ℂ) ^ m * Complex.sphericalBesselJ (2 * m + 1) z := by
  have hpos := Polynomial.integral_legendre_mul_cexp (2 * m + 1) z
  have hneg := Polynomial.integral_legendre_mul_cexp (2 * m + 1) (-z)
  rw [sphericalBesselJ_neg, pow_add (-1 : ℂ) (2 * m) 1, pow_mul (-1 : ℂ) 2 m, neg_one_sq, one_pow,
    one_mul, pow_one] at hneg
  have hsub := congrArg (fun w : ℂ ↦ w * Complex.I / 2) (congrArg₂ (· - ·) hneg hpos)
  have hlegC :
      Continuous (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_legendre_eval (2 * m + 1))
  have hint1 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * (-z) * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  have hint2 : IntervalIntegrable
      (fun t : ℝ ↦ (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.exp (Complex.I * z * (t : ℂ))) volume (-1) 1 :=
    (hlegC.mul (by fun_prop : Continuous fun t : ℝ ↦ _)).intervalIntegrable (-1) 1
  rw [← intervalIntegral.integral_sub hint1 hint2, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_div] at hsub
  have hcongr : ∫ t in (-1 : ℝ)..1,
      (((((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * (-z) * (t : ℂ)) -
        (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
          Complex.exp (Complex.I * z * (t : ℂ))) * Complex.I) / 2 =
      ∫ t in (-1 : ℝ)..1, (((Polynomial.legendre (2 * m + 1)).eval t : ℝ) : ℂ) *
        Complex.sin (z * (t : ℂ)) := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [Complex.sin, show Complex.I * z * (t : ℂ) = z * (t : ℂ) * Complex.I by ring,
      show Complex.I * (-z) * (t : ℂ) = -(z * (t : ℂ)) * Complex.I by ring]
    ring
  rw [hcongr, pow_succ, pow_mul, Complex.I_sq] at hsub
  rw [hsub]
  linear_combination -2 * (-1 : ℂ) ^ m * Complex.sphericalBesselJ (2 * m + 1) z * Complex.I_sq

private lemma norm_cos_mul_ofReal_le_cosh {ρ : ℂ} {C t : ℝ} (hC : |ρ.im| ≤ C) :
    ‖Complex.cos (ρ * (t : ℂ))‖ ≤ Real.cosh (C * t) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  rw [Complex.cos]
  have htri : ‖(Complex.exp (ρ * (t : ℂ) * Complex.I) +
      Complex.exp (-(ρ * (t : ℂ)) * Complex.I)) / 2‖ ≤
      (Real.exp (-(ρ.im * t)) + Real.exp (ρ.im * t)) / 2 := by
    rw [norm_div, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ((norm_add_le _ _).trans_eq ?_) zero_le_two
    rw [Complex.norm_exp, Complex.norm_exp,
      show (ρ * (t : ℂ) * Complex.I).re = -(ρ.im * t) by simp [Complex.mul_re, Complex.mul_im],
      show (-(ρ * (t : ℂ)) * Complex.I).re = ρ.im * t by simp [Complex.mul_re, Complex.mul_im]]
  have hcosh1 : (Real.exp (-(ρ.im * t)) + Real.exp (ρ.im * t)) / 2 = Real.cosh (ρ.im * t) := by
    rw [Real.cosh_eq, add_comm]
  have hcosh2 : Real.cosh (ρ.im * t) ≤ Real.cosh (C * t) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right hC (abs_nonneg t)
  exact htri.trans (hcosh1 ▸ hcosh2)

private lemma norm_sin_mul_ofReal_le_cosh {ρ : ℂ} {C t : ℝ} (hC : |ρ.im| ≤ C) :
    ‖Complex.sin (ρ * (t : ℂ))‖ ≤ Real.cosh (C * t) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  rw [Complex.sin]
  have htri : ‖(Complex.exp (-(ρ * (t : ℂ)) * Complex.I) -
      Complex.exp (ρ * (t : ℂ) * Complex.I)) * Complex.I / 2‖ ≤
      (Real.exp (ρ.im * t) + Real.exp (-(ρ.im * t))) / 2 := by
    rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
    refine div_le_div_of_nonneg_right ((norm_sub_le _ _).trans_eq ?_) zero_le_two
    rw [Complex.norm_exp, Complex.norm_exp,
      show (-(ρ * (t : ℂ)) * Complex.I).re = ρ.im * t by simp [Complex.mul_re, Complex.mul_im],
      show (ρ * (t : ℂ) * Complex.I).re = -(ρ.im * t) by simp [Complex.mul_re, Complex.mul_im]]
  have hcosh1 : (Real.exp (ρ.im * t) + Real.exp (-(ρ.im * t))) / 2 = Real.cosh (ρ.im * t) :=
    (Real.cosh_eq (ρ.im * t)).symm
  have hcosh2 : Real.cosh (ρ.im * t) ≤ Real.cosh (C * t) := by
    rw [Real.cosh_le_cosh, abs_mul, abs_mul, abs_of_nonneg hC0]
    exact mul_le_mul_of_nonneg_right hC (abs_nonneg t)
  exact htri.trans (hcosh1 ▸ hcosh2)

private lemma integral_cosh_mul_symmetric {C x : ℝ} (hC : 0 < C) :
    ∫ t in (-x)..x, Real.cosh (C * t) = 2 * Real.sinh (C * x) / C := by
  have hderiv : ∀ t ∈ uIcc (-x) x,
      HasDerivAt (fun s : ℝ ↦ Real.sinh (C * s) / C) (Real.cosh (C * t)) t := fun t _ ↦ by
    have hs := ((hasDerivAt_id t).const_mul C).sinh.div_const C
    refine hs.congr_deriv ?_
    simp [hC.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.cosh (C * t)) volume (-x) x :=
    (Real.continuous_cosh.comp (continuous_const.mul continuous_id)).intervalIntegrable (-x) x
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [hftc, mul_neg, Real.sinh_neg]
  ring

private lemma shiftedLegendre_proj_pair (f : ℝ → ℝ) (N : ℕ) (G : ℝ → ℂ) (hG : Continuous G) :
    2 * ∫ v in (0 : ℝ)..1, (Polynomial.legendreProj N f v : ℂ) * G (2 * v - 1) =
      ∑ k ∈ Finset.range N,
        ((2 * (k : ℂ) + 1) / 2 * ∫ s in (-1 : ℝ)..1,
          (f ((s + 1) / 2) : ℂ) * (((Polynomial.legendre k).eval s : ℝ) : ℂ)) *
        ∫ s in (-1 : ℝ)..1, (((Polynomial.legendre k).eval s : ℝ) : ℂ) * G s := by
  have hint (k : ℕ) : IntervalIntegrable
      (fun v : ℝ ↦ ((Polynomial.legendreCoeff f k *
        Polynomial.shiftedLegendreOrthonormal k v : ℝ) : ℂ) * G (2 * v - 1)) volume 0 1 :=
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (Polynomial.continuous_shiftedLegendreOrthonormal k))).mul
      (hG.comp (by fun_prop : Continuous fun v : ℝ ↦ 2 * v - 1))).intervalIntegrable 0 1
  have hfun : (fun v : ℝ ↦ (Polynomial.legendreProj N f v : ℂ) * G (2 * v - 1)) =
      fun v : ℝ ↦ ∑ k ∈ Finset.range N,
        ((Polynomial.legendreCoeff f k * Polynomial.shiftedLegendreOrthonormal k v : ℝ) : ℂ) *
          G (2 * v - 1) := by
    ext v
    rw [Polynomial.legendreProj_apply, Complex.ofReal_sum, Finset.sum_mul]
  rw [hfun, intervalIntegral.integral_finsetSum (fun k _ ↦ hint k), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcoeff : Polynomial.legendreCoeff f k = Real.sqrt (2 * (k : ℝ) + 1) * ((2 : ℝ)⁻¹ *
      ∫ s in (-1 : ℝ)..1, f ((s + 1) / 2) * (Polynomial.legendre k).eval s) := by
    rw [Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP, Polynomial.legendreIP_def]
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun s : ℝ ↦ f ((s + 1) / 2) * (Polynomial.legendre k).eval s)
      (a := (0 : ℝ)) (b := 1) two_ne_zero 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
    rw [← hsub]
    congr 1
    refine intervalIntegral.integral_congr fun v _ ↦ by ring_nf
  have hG_sub :
      ∫ v in (0 : ℝ)..1, (Polynomial.shiftedLegendreOrthonormal k v : ℂ) * G (2 * v - 1) =
        (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * ((2 : ℂ)⁻¹ *
          ∫ s in (-1 : ℝ)..1, (((Polynomial.legendre k).eval s : ℝ) : ℂ) * G s) := by
    have heq : (fun v : ℝ ↦ (Polynomial.shiftedLegendreOrthonormal k v : ℂ) * G (2 * v - 1)) =
        fun v : ℝ ↦ (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) *
          ((((Polynomial.legendre k).eval (2 * v - 1) : ℝ) : ℂ) * G (2 * v - 1)) := by
      ext v; rw [Polynomial.shiftedLegendreOrthonormal_apply, Complex.ofReal_mul]; ring
    have hsub := intervalIntegral.integral_comp_mul_sub
      (f := fun s : ℝ ↦ (((Polynomial.legendre k).eval s : ℝ) : ℂ) * G s)
      (a := (0 : ℝ)) (b := 1) two_ne_zero 1
    simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_ofNat] at hsub
    rw [heq, intervalIntegral.integral_const_mul, hsub]
  have hlhs : (fun v : ℝ ↦
      ((Polynomial.legendreCoeff f k * Polynomial.shiftedLegendreOrthonormal k v : ℝ) : ℂ) *
        G (2 * v - 1)) = fun v : ℝ ↦
      (Polynomial.legendreCoeff f k : ℂ) *
        ((Polynomial.shiftedLegendreOrthonormal k v : ℂ) * G (2 * v - 1)) := by
    ext v; push_cast; ring
  rw [hlhs, intervalIntegral.integral_const_mul, hcoeff, hG_sub]
  have hsq : Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) = 2 * (k : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  have hsqC : (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) =
      2 * (k : ℂ) + 1 := by
    rw [← Complex.ofReal_mul, hsq]; push_cast; rfl
  have hIntC :
      ((∫ s in (-1 : ℝ)..1, f ((s + 1) / 2) * (Polynomial.legendre k).eval s : ℝ) : ℂ) =
        ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
          (((Polynomial.legendre k).eval s : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    push_cast; rfl
  push_cast
  rw [hIntC]
  have hm1 : (2 : ℂ) * (((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) *
      ((2 : ℂ)⁻¹ * ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ))) *
      ((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) *
      ((2 : ℂ)⁻¹ * ∫ s in (-1 : ℝ)..1, (((Polynomial.legendre k).eval s : ℝ) : ℂ) * G s))) =
      ((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * (Real.sqrt (2 * (k : ℝ) + 1) : ℂ)) * (2 : ℂ)⁻¹ *
        (∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
          (((Polynomial.legendre k).eval s : ℝ) : ℂ)) *
        ∫ s in (-1 : ℝ)..1, (((Polynomial.legendre k).eval s : ℝ) : ℂ) * G s := by ring
  rw [hm1, hsqC]; ring

private lemma shiftedLegendre_proj_pair_cos (f : ℝ → ℝ) (N : ℕ) (z : ℂ) :
    2 * ∫ v in (0 : ℝ)..1, (Polynomial.legendreProj (2 * N) f v : ℂ) *
        Complex.cos (z * ((2 * v - 1 : ℝ) : ℂ)) =
      ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m *
        ((4 * (m : ℂ) + 1) * ∫ s in (-1 : ℝ)..1,
          (f ((s + 1) / 2) : ℂ) * (((Polynomial.legendre (2 * m)).eval s : ℝ) : ℂ)) *
        Complex.sphericalBesselJ (2 * m) z := by
  have hpair := shiftedLegendre_proj_pair f (2 * N) (fun s : ℝ ↦ Complex.cos (z * (s : ℂ)))
    (by fun_prop)
  rw [hpair]
  clear hpair
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      integral_legendre_mul_cos_odd N z, integral_legendre_mul_cos_even N z]
    push_cast
    ring

private lemma shiftedLegendre_proj_pair_sin (f : ℝ → ℝ) (N : ℕ) (z : ℂ) :
    2 * ∫ v in (0 : ℝ)..1, (Polynomial.legendreProj (2 * N) f v : ℂ) *
        Complex.sin (z * ((2 * v - 1 : ℝ) : ℂ)) =
      ∑ m ∈ Finset.range N, (-1 : ℂ) ^ m *
        ((4 * (m : ℂ) + 3) * ∫ s in (-1 : ℝ)..1,
          (f ((s + 1) / 2) : ℂ) * (((Polynomial.legendre (2 * m + 1)).eval s : ℝ) : ℂ)) *
        Complex.sphericalBesselJ (2 * m + 1) z := by
  have hpair := shiftedLegendre_proj_pair f (2 * N) (fun s : ℝ ↦ Complex.sin (z * (s : ℂ)))
    (by fun_prop)
  rw [hpair]
  clear hpair
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, ih,
      integral_legendre_mul_sin_even N z, integral_legendre_mul_sin_odd N z]
    push_cast
    ring

/-! ### Uniform Horizontal-Strip NSBF Remainder Bounds -/

private lemma continuousOn_kernel_shifted_slice {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Icc 0 l) :
    ContinuousOn (fun v : ℝ ↦ transmutationKernel l q x (x * (2 * v - 1))) (Icc (0 : ℝ) 1) := by
  have hk := continuousOn_transmutationKernel hl hq
  let g : ℝ → ℝ × ℝ := fun v ↦ (x, x * (2 * v - 1))
  have hg : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (continuous_const.prodMk (by fun_prop : Continuous fun v : ℝ ↦ x * (2 * v - 1))).continuousOn
  exact hk.comp hg fun v hv ↦ ⟨hx, ⟨by nlinarith [hv.1, hx.1], by nlinarith [hv.2, hx.1]⟩⟩

/-- **Uniform horizontal-strip NSBF remainder bound** (Kravchenko–Navarro–Torba 2017, Theorem 4.1):
for `0 ≤ l` and `q ∈ L²((0, l]; ℂ)`, there exists a positive sequence `ε̃ N x > 0` with
`ε̃ N x → 0` as `N → ∞` (independent of `C` and `ρ`) such that for all `C > 0`, `x ∈ [0, l]`,
`N : ℕ`, and `ρ : ℂ` with `|Im ρ| ≤ C`,
`‖ρ S(ρ, x) - (sin(ρ x) + ∑_{m < N} nsbfSinCoeff l q x m j_{2m+1}(ρ x))‖ ≤ ε̃ N x sinh(C x) / C`
and
`‖φ(ρ, x) - (cos(ρ x) + ∑_{m < N} nsbfCosCoeff l q x m j_{2m}(ρ x))‖ ≤ ε̃ N x sinh(C x) / C`. -/
theorem nsbf_uniform_strip_approx {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    ∃ eps : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc 0 l, ∀ N : ℕ, 0 < eps N x) ∧
      (∀ x ∈ Icc 0 l, Tendsto (fun N : ℕ ↦ eps N x) atTop (nhds 0)) ∧
      ∀ C : ℝ, 0 < C → ∀ x ∈ Icc 0 l, ∀ N : ℕ, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖ρ * transmutedSinc l q ρ x -
            (Complex.sin (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N,
                nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))‖ ≤
            eps N x * Real.sinh (C * x) / C ∧
          ‖transmutedCos l q ρ x -
            (Complex.cos (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N,
                nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))‖ ≤
            eps N x * Real.sinh (C * x) / C := by
  let fRe : ℝ → ℝ → ℝ := fun x v ↦ (transmutationKernel l q x (x * (2 * v - 1))).re
  let fIm : ℝ → ℝ → ℝ := fun x v ↦ (transmutationKernel l q x (x * (2 * v - 1))).im
  let sSupDiff : (ℝ → ℝ) → ℕ → ℝ := fun f M ↦
    sSup ((fun v : ℝ ↦ |f v - Polynomial.legendreProj M f v|) '' Icc (0 : ℝ) 1)
  let eps : ℕ → ℝ → ℝ := fun N x ↦
    2 * (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) + 1 / ((N : ℝ) + 1)
  have hf_cont : ∀ x ∈ Icc 0 l, ContinuousOn (fRe x) (Icc (0 : ℝ) 1) ∧
      ContinuousOn (fIm x) (Icc (0 : ℝ) 1) := fun x hx ↦ by
    have hk := continuousOn_kernel_shifted_slice hl hq hx
    exact ⟨Complex.continuous_re.comp_continuousOn hk, Complex.continuous_im.comp_continuousOn hk⟩
  have hdiff_nonneg (f : ℝ → ℝ) (hf : ContinuousOn f (Icc (0 : ℝ) 1)) (M : ℕ) :
      0 ≤ sSupDiff f M := by
    refine le_trans (abs_nonneg _) (le_csSup ?_ ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩)
    exact (isCompact_Icc.image_of_continuousOn
      ((hf.sub (Polynomial.continuous_legendreProj M f).continuousOn).abs)).bddAbove
  refine ⟨eps, fun x hx N ↦ ?_, fun x hx ↦ ?_, fun C hC x hx N ρ hρ ↦ ?_⟩
  · obtain ⟨hre_c, him_c⟩ := hf_cont x hx
    have h1 := hdiff_nonneg (fRe x) hre_c (2 * N)
    have h2 := hdiff_nonneg (fIm x) him_c (2 * N)
    have hinv : (0 : ℝ) < 1 / ((N : ℝ) + 1) := by positivity
    dsimp only [eps]
    linarith
  · obtain ⟨hre_c, him_c⟩ := hf_cont x hx
    obtain ⟨wRe, hwRe, _⟩ := transmutationKernel_scaled_w1p_re hl hq hx
    obtain ⟨wIm, hwIm, _⟩ := transmutationKernel_scaled_w1p_im hl hq hx
    have hrep_re : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one wRe ⟨v, hv⟩ = fRe x v :=
      fun v hv ↦ intervalRepresentativeL_eq_of_continuousOn wRe hre_c hwRe hv
    have hrep_im : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one wIm ⟨v, hv⟩ = fIm x v :=
      fun v hv ↦ intervalRepresentativeL_eq_of_continuousOn wIm him_c hwIm hv
    have hlim_of (f : ℝ → ℝ) (hf_c : ContinuousOn f (Icc (0 : ℝ) 1))
        (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
        (hrep : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
          TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨v, hv⟩ = f v) :
        Tendsto (fun M : ℕ ↦ sSupDiff f M) atTop (nhds 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      obtain ⟨M₀, hM₀⟩ := tendsto_abs_sub_legendreProj_of_w1p w δ hδ
      refine ⟨M₀, fun M hM ↦ ?_⟩
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (hdiff_nonneg f hf_c M)]
      have hne : ((fun v : ℝ ↦ |f v - Polynomial.legendreProj M f v|) ''
          Icc (0 : ℝ) 1).Nonempty := ⟨_, ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩
      have hcont : ContinuousOn (fun v : ℝ ↦ |f v - Polynomial.legendreProj M f v|)
          (Icc (0 : ℝ) 1) :=
        (hf_c.sub (Polynomial.continuous_legendreProj M f).continuousOn).abs
      obtain ⟨v₀, hv₀, hv₀_max⟩ := isCompact_Icc.exists_isMaxOn ⟨0, ⟨le_rfl, zero_le_one⟩⟩ hcont
      have hle_v₀ : sSupDiff f M ≤ |f v₀ - Polynomial.legendreProj M f v₀| :=
        csSup_le hne fun _ ⟨v, hv, heq⟩ ↦ heq ▸ hv₀_max hv
      have hv₀_lt := hM₀ M hM v₀ hv₀
      have hcongr_proj : Polynomial.legendreProj M (fun s ↦ TauCeti.W1p.intervalRepresentativeL
          zero_lt_one w (Set.projIcc 0 1 zero_le_one s)) v₀ = Polynomial.legendreProj M f v₀ := by
        simp only [Polynomial.legendreProj_apply, Polynomial.legendreCoeff_def]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        have hint_eq : (∫ s in (0 : ℝ)..1,
            TauCeti.W1p.intervalRepresentativeL zero_lt_one w (Set.projIcc 0 1 zero_le_one s) *
              Polynomial.shiftedLegendreOrthonormal m s) =
            ∫ s in (0 : ℝ)..1, f s * Polynomial.shiftedLegendreOrthonormal m s := by
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le zero_le_one] at hs
          rw [hrep (Set.projIcc 0 1 zero_le_one s).val (Set.projIcc 0 1 zero_le_one s).property,
            Set.projIcc_of_mem zero_le_one hs]
        rw [hint_eq]
      rw [hrep v₀ hv₀, hcongr_proj] at hv₀_lt
      exact hle_v₀.trans_lt hv₀_lt
    have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
    have hlim_re2 : Tendsto (fun N : ℕ ↦ sSupDiff (fRe x) (2 * N)) atTop (nhds 0) :=
      (hlim_of (fRe x) hre_c wRe hrep_re).comp h2N
    have hlim_im2 : Tendsto (fun N : ℕ ↦ sSupDiff (fIm x) (2 * N)) atTop (nhds 0) :=
      (hlim_of (fIm x) him_c wIm hrep_im).comp h2N
    have hinv_lim : Tendsto (fun N : ℕ ↦ (1 : ℝ) / ((N : ℝ) + 1)) atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa [eps] using ((hlim_re2.add hlim_im2).const_mul 2).add hinv_lim
  · rcases hx.1.eq_or_lt with rfl | hx_pos
    · simp [transmutedSinc_zero, transmutedCos_zero, Complex.sphericalBesselJ_succ_zero_arg]
    · obtain ⟨hre_c, him_c⟩ := hf_cont x hx
      have h2x_ne : 2 * x ≠ 0 := (mul_pos two_pos hx_pos).ne'
      have hsub_kernel (v : ℝ) : transmutationKernel l q x (x * (2 * v - 1)) =
          (fRe x v : ℂ) + Complex.I * (fIm x v : ℂ) := by
        rw [mul_comm Complex.I]; exact (Complex.re_add_im _).symm
      have hsplit_pair (G : ℝ → ℂ) (hG : Continuous G) :
          (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1,
            ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
              Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) *
              G (2 * v - 1) =
            (x : ℂ) * ((2 * ∫ v in (0 : ℝ)..1,
              (Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) * G (2 * v - 1)) +
              Complex.I * (2 * ∫ v in (0 : ℝ)..1,
                (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ) * G (2 * v - 1))) := by
        have hI1 : IntervalIntegrable (fun v : ℝ ↦
            (Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) * G (2 * v - 1)) volume 0 1 :=
          ((Complex.continuous_ofReal.comp
            (Polynomial.continuous_legendreProj (2 * N) (fRe x))).mul
            (hG.comp (by fun_prop : Continuous fun v : ℝ ↦ 2 * v - 1))).intervalIntegrable 0 1
        have hI2 : IntervalIntegrable (fun v : ℝ ↦
            Complex.I * ((Polynomial.legendreProj (2 * N) (fIm x) v : ℂ) *
              G (2 * v - 1))) volume 0 1 :=
          (((Complex.continuous_ofReal.comp
            (Polynomial.continuous_legendreProj (2 * N) (fIm x))).mul
            (hG.comp (by fun_prop : Continuous fun v : ℝ ↦ 2 * v - 1))).intervalIntegrable
              0 1).const_mul Complex.I
        have hcongr : ∫ v in (0 : ℝ)..1,
            ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
              Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) * G (2 * v - 1) =
            (∫ v in (0 : ℝ)..1,
              (Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) * G (2 * v - 1)) +
              Complex.I * ∫ v in (0 : ℝ)..1,
                (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ) * G (2 * v - 1) := by
          rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hI1 hI2]
          refine intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hcongr]; ring
      have hkernel_split (n : ℕ) :
          ∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
              (((Polynomial.legendre n).eval s : ℝ) : ℂ) =
            (∫ s in (-1 : ℝ)..1, (fRe x ((s + 1) / 2) : ℂ) *
              (((Polynomial.legendre n).eval s : ℝ) : ℂ)) +
            Complex.I * ∫ s in (-1 : ℝ)..1, (fIm x ((s + 1) / 2) : ℂ) *
              (((Polynomial.legendre n).eval s : ℝ) : ℂ) := by
        have hi1 : IntervalIntegrable (fun s : ℝ ↦ (fRe x ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre n).eval s : ℝ) : ℂ)) volume (-1) 1 :=
          ((Complex.continuous_ofReal.comp_continuousOn (hre_c.comp
            (by fun_prop : Continuous fun s : ℝ ↦ (s + 1) / 2).continuousOn fun s hs ↦
              ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mul
            (Complex.continuous_ofReal.comp
              (continuous_legendre_eval n)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
        have hi2 : IntervalIntegrable (fun s : ℝ ↦ Complex.I * ((fIm x ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre n).eval s : ℝ) : ℂ))) volume (-1) 1 :=
          (((Complex.continuous_ofReal.comp_continuousOn (him_c.comp
            (by fun_prop : Continuous fun s : ℝ ↦ (s + 1) / 2).continuousOn fun s hs ↦
              ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mul
            (Complex.continuous_ofReal.comp
              (continuous_legendre_eval n)).continuousOn).intervalIntegrable_of_Icc
                (by norm_num)).const_mul Complex.I
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hi1 hi2]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        have hk_split := hsub_kernel ((s + 1) / 2)
        rw [show x * (2 * ((s + 1) / 2) - 1) = x * s by ring] at hk_split
        rw [hk_split]; ring
      have hcos_sum :
          ∑ m ∈ Finset.range N,
              nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)) =
            (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1,
              ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) *
                Complex.cos (ρ * (x : ℂ) * ((2 * v - 1 : ℝ) : ℂ)) := by
        rw [hsplit_pair (fun s : ℝ ↦ Complex.cos (ρ * (x : ℂ) * (s : ℂ))) (by fun_prop),
          shiftedLegendre_proj_pair_cos (fRe x) N (ρ * (x : ℂ)),
          shiftedLegendre_proj_pair_cos (fIm x) N (ρ * (x : ℂ)),
          Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [nsbfCosCoeff_def, nsbfMomentEven_def, hkernel_split (2 * m)]
        ring
      have hsin_sum :
          ∑ m ∈ Finset.range N,
              nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)) =
            (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1,
              ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) *
                Complex.sin (ρ * (x : ℂ) * ((2 * v - 1 : ℝ) : ℂ)) := by
        rw [hsplit_pair (fun s : ℝ ↦ Complex.sin (ρ * (x : ℂ) * (s : ℂ))) (by fun_prop),
          shiftedLegendre_proj_pair_sin (fRe x) N (ρ * (x : ℂ)),
          shiftedLegendre_proj_pair_sin (fIm x) N (ρ * (x : ℂ)),
          Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [nsbfSinCoeff_def, nsbfMomentOdd_def, hkernel_split (2 * m + 1)]
        ring
      have hsup_bound : ∀ v ∈ Icc (0 : ℝ) 1,
          ‖transmutationKernel l q x (x * (2 * v - 1)) -
            ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
              Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ))‖ ≤
            sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N) := fun v hv ↦ by
        have hbRe : BddAbove ((fun u : ℝ ↦ |fRe x u - Polynomial.legendreProj (2 * N) (fRe x) u|) ''
            Icc (0 : ℝ) 1) :=
          (isCompact_Icc.image_of_continuousOn
            ((hre_c.sub (Polynomial.continuous_legendreProj (2 * N) (fRe x)).continuousOn).abs)
            ).bddAbove
        have hbIm : BddAbove ((fun u : ℝ ↦ |fIm x u - Polynomial.legendreProj (2 * N) (fIm x) u|) ''
            Icc (0 : ℝ) 1) :=
          (isCompact_Icc.image_of_continuousOn
            ((him_c.sub (Polynomial.continuous_legendreProj (2 * N) (fIm x)).continuousOn).abs)
            ).bddAbove
        have hle1 : |fRe x v - Polynomial.legendreProj (2 * N) (fRe x) v| ≤
            sSupDiff (fRe x) (2 * N) := le_csSup hbRe ⟨v, hv, rfl⟩
        have hle2 : |fIm x v - Polynomial.legendreProj (2 * N) (fIm x) v| ≤
            sSupDiff (fIm x) (2 * N) := le_csSup hbIm ⟨v, hv, rfl⟩
        rw [hsub_kernel v, show ((fRe x v : ℂ) + Complex.I * (fIm x v : ℂ)) -
            ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
              Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) =
            ((fRe x v - Polynomial.legendreProj (2 * N) (fRe x) v : ℝ) : ℂ) +
              Complex.I * ((fIm x v - Polynomial.legendreProj (2 * N) (fIm x) v : ℝ) : ℂ) by
          push_cast; ring]
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_eq_abs, Real.norm_eq_abs]
        exact add_le_add hle1 hle2
      have hcosh_int : (2 * x) * ∫ v in (0 : ℝ)..1, Real.cosh (C * (x * (2 * v - 1))) =
          2 * Real.sinh (C * x) / C := by
        have hsub := intervalIntegral.integral_comp_mul_sub
          (f := fun t : ℝ ↦ Real.cosh (C * t)) (a := (0 : ℝ)) (b := 1) h2x_ne x
        simp only [mul_zero, zero_sub, mul_one, show 2 * x - x = x by ring, smul_eq_mul] at hsub
        have hcongr : ∫ v in (0 : ℝ)..1, Real.cosh (C * (x * (2 * v - 1))) =
            (2 * x)⁻¹ * ∫ t in (-x)..x, Real.cosh (C * t) := by
          rw [← hsub]
          refine intervalIntegral.integral_congr fun v _ ↦ by ring_nf
        rw [hcongr, ← mul_assoc, mul_inv_cancel₀ h2x_ne, one_mul, integral_cosh_mul_symmetric hC]
      have hfinish (G : ℝ → ℂ) (hG : Continuous G)
          (hG_bd : ∀ v : ℝ, ‖G (x * (2 * v - 1))‖ ≤ Real.cosh (C * (x * (2 * v - 1)))) :
          ‖(2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1,
              (transmutationKernel l q x (x * (2 * v - 1)) -
                ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                  Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ))) *
                G (x * (2 * v - 1))‖ ≤
            eps N x * Real.sinh (C * x) / C := by
        rw [norm_mul, show ‖(2 : ℂ) * (x : ℂ)‖ = 2 * x by
          rw [show (2 : ℂ) * (x : ℂ) = ((2 * x : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_real, Real.norm_of_nonneg (by linarith)]]
        have hintR : IntervalIntegrable (fun v : ℝ ↦
            (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) *
              Real.cosh (C * (x * (2 * v - 1)))) volume 0 1 :=
          (by fun_prop : Continuous fun v : ℝ ↦ _).intervalIntegrable 0 1
        have hintL : IntervalIntegrable (fun v : ℝ ↦
            ‖(transmutationKernel l q x (x * (2 * v - 1)) -
              ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ))) *
              G (x * (2 * v - 1))‖) volume 0 1 := by
          have hk_c := continuousOn_kernel_shifted_slice hl hq hx
          have hP_c : ContinuousOn (fun v : ℝ ↦
              (Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) (Icc (0 : ℝ) 1) :=
            ((Complex.continuous_ofReal.comp
              (Polynomial.continuous_legendreProj (2 * N) (fRe x))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (Polynomial.continuous_legendreProj (2 * N) (fIm x))))).continuousOn
          have hG_c : ContinuousOn (fun v : ℝ ↦ G (x * (2 * v - 1))) (Icc (0 : ℝ) 1) :=
            (hG.comp (by fun_prop : Continuous fun v : ℝ ↦ x * (2 * v - 1))).continuousOn
          exact (((hk_c.sub hP_c).mul hG_c).norm).intervalIntegrable_of_Icc zero_le_one
        have hnorm_le : ‖∫ v in (0 : ℝ)..1,
            (transmutationKernel l q x (x * (2 * v - 1)) -
              ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ))) *
              G (x * (2 * v - 1))‖ ≤
            (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) *
              ∫ v in (0 : ℝ)..1, Real.cosh (C * (x * (2 * v - 1))) := by
          refine (intervalIntegral.norm_integral_le_integral_norm zero_le_one).trans ?_
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_mono_on zero_le_one hintL hintR fun v hv ↦ ?_
          rw [norm_mul]
          exact mul_le_mul (hsup_bound v hv) (hG_bd v) (norm_nonneg _)
            (add_nonneg (hdiff_nonneg (fRe x) hre_c (2 * N)) (hdiff_nonneg (fIm x) him_c (2 * N)))
        have hfin :=
          (mul_le_mul_of_nonneg_left hnorm_le (by linarith : (0 : ℝ) ≤ 2 * x)).trans_eq (by
          rw [show 2 * x * ((sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) *
              ∫ v in (0 : ℝ)..1, Real.cosh (C * (x * (2 * v - 1)))) =
            (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) *
              ((2 * x) * ∫ v in (0 : ℝ)..1, Real.cosh (C * (x * (2 * v - 1)))) by ring,
            hcosh_int])
        refine hfin.trans ?_
        have hsinh_nn : 0 ≤ Real.sinh (C * x) := Real.sinh_nonneg_iff.mpr (by positivity)
        have heps_le : 2 * (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) ≤ eps N x := by
          dsimp only [eps]; linarith [show (0 : ℝ) < 1 / ((N : ℝ) + 1) by positivity]
        rw [show (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N)) *
            (2 * Real.sinh (C * x) / C) =
            (2 * (sSupDiff (fRe x) (2 * N) + sSupDiff (fIm x) (2 * N))) *
              Real.sinh (C * x) / C by ring]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right heps_le hsinh_nn) hC.le
      constructor
      · rcases eq_or_ne ρ 0 with rfl | hρ_ne
        · simp only [zero_mul, Complex.sin_zero, Complex.sphericalBesselJ_succ_zero_arg, mul_zero,
            Finset.sum_const_zero, add_zero, sub_self, norm_zero]
          have heps_nn : 0 ≤ eps N x := by
            have h1 := hdiff_nonneg (fRe x) hre_c (2 * N)
            have h2 := hdiff_nonneg (fIm x) him_c (2 * N)
            dsimp only [eps]; positivity
          exact div_nonneg
            (mul_nonneg heps_nn (Real.sinh_nonneg_iff.mpr (by positivity))) hC.le
        · have htrans_sin : ρ * transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ)) =
              (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1, transmutationKernel l q x (x * (2 * v - 1)) *
                Complex.sin (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) := by
            rw [transmutedSinc_of_ne_zero l q hρ_ne x, mul_add, mul_div_cancel₀ _ hρ_ne,
              ← intervalIntegral.integral_const_mul]
            have hint_congr : (∫ t in (-x)..x,
                ρ * (transmutationKernel l q x t * (Complex.sin (ρ * (t : ℂ)) / ρ))) =
                ∫ t in (-x)..x, transmutationKernel l q x t * Complex.sin (ρ * (t : ℂ)) := by
              refine intervalIntegral.integral_congr fun t _ ↦ ?_
              field_simp [hρ_ne]
            have hsub := intervalIntegral.integral_comp_mul_sub
              (f := fun t : ℝ ↦ transmutationKernel l q x t * Complex.sin (ρ * (t : ℂ)))
              (a := (0 : ℝ)) (b := 1) h2x_ne x
            simp only [mul_zero, zero_sub, mul_one, show 2 * x - x = x by ring,
              Complex.real_smul, Complex.ofReal_inv] at hsub
            have hsub' : ∫ v in (0 : ℝ)..1, transmutationKernel l q x (x * (2 * v - 1)) *
                Complex.sin (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) =
                (2 * (x : ℂ))⁻¹ *
                  ∫ t in (-x)..x, transmutationKernel l q x t * Complex.sin (ρ * (t : ℂ)) := by
              rw [← show ((2 * x : ℝ) : ℂ) = 2 * (x : ℂ) by push_cast; rfl, ← hsub]
              refine intervalIntegral.integral_congr fun v _ ↦ by push_cast; ring_nf
            have h2xc : (2 * (x : ℂ)) ≠ 0 :=
              mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne')
            rw [add_sub_cancel_left, hint_congr, hsub', ← mul_assoc, mul_inv_cancel₀ h2xc, one_mul]
          have hI1 : IntervalIntegrable (fun v : ℝ ↦
              transmutationKernel l q x (x * (2 * v - 1)) *
                Complex.sin (ρ * ((x * (2 * v - 1) : ℝ) : ℂ))) volume 0 1 :=
            ((continuousOn_kernel_shifted_slice hl hq hx).mul
              (by fun_prop : Continuous fun v : ℝ ↦ _).continuousOn).intervalIntegrable_of_Icc
                zero_le_one
          have hI2 : IntervalIntegrable (fun v : ℝ ↦
              ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) *
                Complex.sin (ρ * ((x * (2 * v - 1) : ℝ) : ℂ))) volume 0 1 :=
            (((Complex.continuous_ofReal.comp
              (Polynomial.continuous_legendreProj (2 * N) (fRe x))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp
                (Polynomial.continuous_legendreProj (2 * N) (fIm x))))).mul
              (by fun_prop : Continuous fun v : ℝ ↦ _)).intervalIntegrable 0 1
          have hdiff_eq : ρ * transmutedSinc l q ρ x -
              (Complex.sin (ρ * (x : ℂ)) +
                ∑ m ∈ Finset.range N,
                  nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ))) =
              (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1,
                (transmutationKernel l q x (x * (2 * v - 1)) -
                  ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                    Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ))) *
                  Complex.sin (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) := by
            have hsin_fun (v : ℝ) :
                Complex.sin (ρ * (x : ℂ) * ((2 * v - 1 : ℝ) : ℂ)) =
                  Complex.sin (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) := by
              push_cast; ring_nf
            rw [show ρ * transmutedSinc l q ρ x - (Complex.sin (ρ * (x : ℂ)) +
                ∑ m ∈ Finset.range N,
                  nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ))) =
                (ρ * transmutedSinc l q ρ x - Complex.sin (ρ * (x : ℂ))) -
                  ∑ m ∈ Finset.range N,
                    nsbfSinCoeff l q x m * Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)) by
              ring, htrans_sin, hsin_sum]
            simp_rw [hsin_fun]
            rw [← mul_sub, ← intervalIntegral.integral_sub hI1 hI2]
            congr 1
            refine intervalIntegral.integral_congr fun v _ ↦ by ring
          rw [hdiff_eq]
          exact hfinish (fun t : ℝ ↦ Complex.sin (ρ * (t : ℂ))) (by fun_prop)
            fun v ↦ norm_sin_mul_ofReal_le_cosh hρ
      · have htrans_cos : transmutedCos l q ρ x - Complex.cos (ρ * (x : ℂ)) =
            (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1, transmutationKernel l q x (x * (2 * v - 1)) *
              Complex.cos (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) := by
          rw [transmutedCos_apply, add_sub_cancel_left]
          have hsub := intervalIntegral.integral_comp_mul_sub
            (f := fun t : ℝ ↦ transmutationKernel l q x t * Complex.cos (ρ * (t : ℂ)))
            (a := (0 : ℝ)) (b := 1) h2x_ne x
          simp only [mul_zero, zero_sub, mul_one, show 2 * x - x = x by ring,
            Complex.real_smul, Complex.ofReal_inv] at hsub
          have hsub' : ∫ v in (0 : ℝ)..1, transmutationKernel l q x (x * (2 * v - 1)) *
              Complex.cos (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) =
              (2 * (x : ℂ))⁻¹ *
                ∫ t in (-x)..x, transmutationKernel l q x t * Complex.cos (ρ * (t : ℂ)) := by
            rw [← show ((2 * x : ℝ) : ℂ) = 2 * (x : ℂ) by push_cast; rfl, ← hsub]
            refine intervalIntegral.integral_congr fun v _ ↦ by push_cast; ring_nf
          have h2xc : (2 * (x : ℂ)) ≠ 0 :=
            mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr hx_pos.ne')
          rw [hsub', ← mul_assoc, mul_inv_cancel₀ h2xc, one_mul]
        have hI1 : IntervalIntegrable (fun v : ℝ ↦
            transmutationKernel l q x (x * (2 * v - 1)) *
              Complex.cos (ρ * ((x * (2 * v - 1) : ℝ) : ℂ))) volume 0 1 :=
          ((continuousOn_kernel_shifted_slice hl hq hx).mul
            (by fun_prop : Continuous fun v : ℝ ↦ _).continuousOn).intervalIntegrable_of_Icc
              zero_le_one
        have hI2 : IntervalIntegrable (fun v : ℝ ↦
            ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
              Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ)) *
              Complex.cos (ρ * ((x * (2 * v - 1) : ℝ) : ℂ))) volume 0 1 :=
          (((Complex.continuous_ofReal.comp
            (Polynomial.continuous_legendreProj (2 * N) (fRe x))).add
            (continuous_const.mul (Complex.continuous_ofReal.comp
              (Polynomial.continuous_legendreProj (2 * N) (fIm x))))).mul
            (by fun_prop : Continuous fun v : ℝ ↦ _)).intervalIntegrable 0 1
        have hdiff_eq : transmutedCos l q ρ x -
            (Complex.cos (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N,
                nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ))) =
            (2 * (x : ℂ)) * ∫ v in (0 : ℝ)..1,
              (transmutationKernel l q x (x * (2 * v - 1)) -
                ((Polynomial.legendreProj (2 * N) (fRe x) v : ℂ) +
                  Complex.I * (Polynomial.legendreProj (2 * N) (fIm x) v : ℂ))) *
                Complex.cos (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) := by
          have hcos_fun (v : ℝ) :
              Complex.cos (ρ * (x : ℂ) * ((2 * v - 1 : ℝ) : ℂ)) =
                Complex.cos (ρ * ((x * (2 * v - 1) : ℝ) : ℂ)) := by
            push_cast; ring_nf
          rw [show transmutedCos l q ρ x - (Complex.cos (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N,
                nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ))) =
              (transmutedCos l q ρ x - Complex.cos (ρ * (x : ℂ))) -
                ∑ m ∈ Finset.range N,
                  nsbfCosCoeff l q x m * Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)) by
            ring, htrans_cos, hcos_sum]
          simp_rw [hcos_fun]
          rw [← mul_sub, ← intervalIntegral.integral_sub hI1 hI2]
          congr 1
          refine intervalIntegral.integral_congr fun v _ ↦ by ring
        rw [hdiff_eq]
        exact hfinish (fun t : ℝ ↦ Complex.cos (ρ * (t : ℂ))) (by fun_prop)
          fun v ↦ norm_cos_mul_ofReal_le_cosh hρ

/-- **Uniform horizontal-strip NSBF remainder bound for `{fundC, fundS}`** when
`q ∈ L²((0, l]; ℝ)`. -/
theorem fund_uniform_strip_approx {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℝ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) :
    ∃ eps : ℕ → ℝ → ℝ,
      (∀ x ∈ Icc 0 l, ∀ N : ℕ, 0 < eps N x) ∧
      (∀ x ∈ Icc 0 l, Tendsto (fun N : ℕ ↦ eps N x) atTop (nhds 0)) ∧
      ∀ C : ℝ, 0 < C → ∀ x ∈ Icc 0 l, ∀ N : ℕ, ∀ ρ : ℂ, |ρ.im| ≤ C →
        ‖ρ * fundS l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x (ρ ^ 2) -
            (Complex.sin (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N, nsbfSinCoeff l (fun t ↦ (q t : ℂ)) x m *
                Complex.sphericalBesselJ (2 * m + 1) (ρ * (x : ℂ)))‖ ≤
            eps N x * Real.sinh (C * x) / C ∧
          ‖fundC l (fun s ↦ ∫ t in (0 : ℝ)..s, q t) x (ρ ^ 2) -
            (Complex.cos (ρ * (x : ℂ)) +
              ∑ m ∈ Finset.range N, nsbfCosCoeff l (fun t ↦ (q t : ℂ)) x m *
                Complex.sphericalBesselJ (2 * m) (ρ * (x : ℂ)))‖ ≤
            eps N x * Real.sinh (C * x) / C := by
  obtain ⟨eps, hpos, hlim, hbd⟩ := nsbf_uniform_strip_approx hl hq.ofReal
  refine ⟨eps, hpos, hlim, fun C hC x hx N ρ hρ ↦ ?_⟩
  rw [← transmutedSinc_eq_fundS hl hq ρ hx, ← transmutedCos_eq_fundC hl hq ρ hx]
  exact hbd C hC x hx N ρ hρ

/-! ### Convergence of Normalized Fourier–Legendre Moments to `(1 / 2) ∫₀ˣ q(t) dt` -/

private lemma sum_range_two_mul_even_odd (a : ℕ → ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (2 * N), a k) +
        (∑ k ∈ Finset.range (2 * N), (-1 : ℂ) ^ k * a k) =
      2 * ∑ m ∈ Finset.range N, a (2 * m) ∧
    (∑ k ∈ Finset.range (2 * N), a k) -
        (∑ k ∈ Finset.range (2 * N), (-1 : ℂ) ^ k * a k) =
      2 * ∑ m ∈ Finset.range N, a (2 * m + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases ih with ⟨ih_even, ih_odd⟩
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : (-1 : ℂ) ^ (2 * N) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    have h2 : (-1 : ℂ) ^ (2 * N + 1) = -1 := by rw [pow_succ, h1, one_mul]
    rw [h1, h2]
    constructor <;> [linear_combination ih_even; linear_combination ih_odd]

private lemma legendreProj_at_endpoints (f : ℝ → ℝ) (N : ℕ) :
    (Polynomial.legendreProj (2 * N) f 1 : ℂ) =
      ∑ k ∈ Finset.range (2 * N), ((2 * (k : ℂ) + 1) / 2 *
        ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
          (((Polynomial.legendre k).eval s : ℝ) : ℂ)) ∧
    (Polynomial.legendreProj (2 * N) f 0 : ℂ) =
      ∑ k ∈ Finset.range (2 * N), (-1 : ℂ) ^ k * ((2 * (k : ℂ) + 1) / 2 *
        ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
          (((Polynomial.legendre k).eval s : ℝ) : ℂ)) := by
  have hterm (k : ℕ) :
      ((Polynomial.legendreCoeff f k * Polynomial.shiftedLegendreOrthonormal k 1 : ℝ) : ℂ) =
        (2 * (k : ℂ) + 1) / 2 * ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
          (((Polynomial.legendre k).eval s : ℝ) : ℂ) ∧
      ((Polynomial.legendreCoeff f k * Polynomial.shiftedLegendreOrthonormal k 0 : ℝ) : ℂ) =
        (-1 : ℂ) ^ k * ((2 * (k : ℂ) + 1) / 2 * ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
          (((Polynomial.legendre k).eval s : ℝ) : ℂ)) := by
    have hcoeff : Polynomial.legendreCoeff f k = Real.sqrt (2 * (k : ℝ) + 1) * ((2 : ℝ)⁻¹ *
        ∫ s in (-1 : ℝ)..1, f ((s + 1) / 2) * (Polynomial.legendre k).eval s) := by
      rw [Polynomial.legendreCoeff_eq_sqrt_mul_legendreIP, Polynomial.legendreIP_def]
      have hsub := intervalIntegral.integral_comp_mul_sub
        (f := fun s : ℝ ↦ f ((s + 1) / 2) * (Polynomial.legendre k).eval s)
        (a := (0 : ℝ)) (b := 1) two_ne_zero 1
      simp only [mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, smul_eq_mul] at hsub
      rw [← hsub]
      congr 1
      refine intervalIntegral.integral_congr fun v _ ↦ by ring_nf
    have hsq : Real.sqrt (2 * (k : ℝ) + 1) * Real.sqrt (2 * (k : ℝ) + 1) = 2 * (k : ℝ) + 1 :=
      Real.mul_self_sqrt (by positivity)
    have hsqC : (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) =
        2 * (k : ℂ) + 1 := by
      rw [← Complex.ofReal_mul, hsq]; push_cast; rfl
    have hIntC :
        ((∫ s in (-1 : ℝ)..1, f ((s + 1) / 2) * (Polynomial.legendre k).eval s : ℝ) : ℂ) =
          ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre k).eval s : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun s _ ↦ ?_
      push_cast; rfl
    constructor
    · rw [Polynomial.shiftedLegendreOrthonormal_one, hcoeff]
      push_cast; rw [hIntC]
      have hm1 : ((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * ((2 : ℂ)⁻¹ *
          ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre k).eval s : ℝ) : ℂ))) *
          (Real.sqrt (2 * (k : ℝ) + 1) : ℂ) =
          ((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * (Real.sqrt (2 * (k : ℝ) + 1) : ℂ)) * (2 : ℂ)⁻¹ *
          ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre k).eval s : ℝ) : ℂ) := by ring
      rw [hm1, hsqC]; ring
    · rw [Polynomial.shiftedLegendreOrthonormal_eval_zero, hcoeff]
      push_cast; rw [hIntC]
      have hm1 : ((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) * ((2 : ℂ)⁻¹ *
          ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre k).eval s : ℝ) : ℂ))) *
          ((-1 : ℂ) ^ k * (Real.sqrt (2 * (k : ℝ) + 1) : ℂ)) =
          (-1 : ℂ) ^ k * ((Real.sqrt (2 * (k : ℝ) + 1) : ℂ) *
            (Real.sqrt (2 * (k : ℝ) + 1) : ℂ)) * (2 : ℂ)⁻¹ *
          ∫ s in (-1 : ℝ)..1, (f ((s + 1) / 2) : ℂ) *
            (((Polynomial.legendre k).eval s : ℝ) : ℂ) := by ring
      rw [hm1, hsqC]; ring
  simp only [Polynomial.legendreProj_apply, Complex.ofReal_sum]
  exact ⟨Finset.sum_congr rfl fun k _ ↦ (hterm k).1, Finset.sum_congr rfl fun k _ ↦ (hterm k).2⟩

private lemma kernel_slice_endpoint_proj_tendsto {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Ioc 0 l) :
    let coeff (k : ℕ) : ℂ :=
      (2 * (k : ℂ) + 1) / 2 * ∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ)
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), coeff k) atTop
        (nhds ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, q t)) ∧
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (2 * N), (-1 : ℂ) ^ k * coeff k) atTop (nhds 0) := by
  have hx_icc : x ∈ Icc 0 l := Ioc_subset_Icc_self hx
  let fRe : ℝ → ℝ := fun v ↦ (transmutationKernel l q x (x * (2 * v - 1))).re
  let fIm : ℝ → ℝ := fun v ↦ (transmutationKernel l q x (x * (2 * v - 1))).im
  have hk_cont := continuousOn_kernel_shifted_slice hl hq hx_icc
  have hre_c : ContinuousOn fRe (Icc (0 : ℝ) 1) := Complex.continuous_re.comp_continuousOn hk_cont
  have him_c : ContinuousOn fIm (Icc (0 : ℝ) 1) := Complex.continuous_im.comp_continuousOn hk_cont
  obtain ⟨wRe, hwRe, _⟩ := transmutationKernel_scaled_w1p_re hl hq hx_icc
  obtain ⟨wIm, hwIm, _⟩ := transmutationKernel_scaled_w1p_im hl hq hx_icc
  have hrep_re : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL zero_lt_one wRe ⟨v, hv⟩ = fRe v :=
    fun v hv ↦ intervalRepresentativeL_eq_of_continuousOn wRe hre_c hwRe hv
  have hrep_im : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
      TauCeti.W1p.intervalRepresentativeL zero_lt_one wIm ⟨v, hv⟩ = fIm v :=
    fun v hv ↦ intervalRepresentativeL_eq_of_continuousOn wIm him_c hwIm hv
  have hpt_tendsto (f : ℝ → ℝ) (w : TauCeti.W1p volume ⟨Ioo (0 : ℝ) 1, isOpen_Ioo⟩ 2)
      (hrep : ∀ (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1),
        TauCeti.W1p.intervalRepresentativeL zero_lt_one w ⟨v, hv⟩ = f v)
      {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun N : ℕ ↦ Polynomial.legendreProj N f v) atTop (nhds (f v)) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N₀, hN₀⟩ := tendsto_abs_sub_legendreProj_of_w1p w δ hδ
    refine ⟨N₀, fun N hN ↦ ?_⟩
    have hlt := hN₀ N hN v hv
    have hcongr_proj : Polynomial.legendreProj N (fun s ↦ TauCeti.W1p.intervalRepresentativeL
        zero_lt_one w (Set.projIcc 0 1 zero_le_one s)) v = Polynomial.legendreProj N f v := by
      simp only [Polynomial.legendreProj_apply, Polynomial.legendreCoeff_def]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hint_eq : (∫ s in (0 : ℝ)..1,
          TauCeti.W1p.intervalRepresentativeL zero_lt_one w (Set.projIcc 0 1 zero_le_one s) *
            Polynomial.shiftedLegendreOrthonormal m s) =
          ∫ s in (0 : ℝ)..1, f s * Polynomial.shiftedLegendreOrthonormal m s := by
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le zero_le_one] at hs
        rw [hrep (Set.projIcc 0 1 zero_le_one s).val (Set.projIcc 0 1 zero_le_one s).property,
          Set.projIcc_of_mem zero_le_one hs]
      rw [hint_eq]
    rw [hrep v hv, hcongr_proj, abs_sub_comm] at hlt
    exact hlt
  have h2N : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have hRe1 := (Complex.continuous_ofReal.tendsto (fRe 1)).comp
    ((hpt_tendsto fRe wRe hrep_re ⟨zero_le_one, le_rfl⟩).comp h2N)
  have hRe0 := (Complex.continuous_ofReal.tendsto (fRe 0)).comp
    ((hpt_tendsto fRe wRe hrep_re ⟨le_rfl, zero_le_one⟩).comp h2N)
  have hIm1 := (Complex.continuous_ofReal.tendsto (fIm 1)).comp
    ((hpt_tendsto fIm wIm hrep_im ⟨zero_le_one, le_rfl⟩).comp h2N)
  have hIm0 := (Complex.continuous_ofReal.tendsto (fIm 0)).comp
    ((hpt_tendsto fIm wIm hrep_im ⟨le_rfl, zero_le_one⟩).comp h2N)
  have hs_eq (k : ℕ) : (∫ s in (-1 : ℝ)..1, transmutationKernel l q x (x * s) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ)) =
      (∫ s in (-1 : ℝ)..1, (fRe ((s + 1) / 2) : ℂ) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ)) +
      (∫ s in (-1 : ℝ)..1, (fIm ((s + 1) / 2) : ℂ) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ)) * Complex.I := by
    have hi1 : IntervalIntegrable (fun s : ℝ ↦ (fRe ((s + 1) / 2) : ℂ) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ)) volume (-1) 1 :=
      ((Complex.continuous_ofReal.comp_continuousOn (hre_c.comp
        (by fun_prop : Continuous fun s : ℝ ↦ (s + 1) / 2).continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mul
        (Complex.continuous_ofReal.comp
          (continuous_legendre_eval k)).continuousOn).intervalIntegrable_of_Icc (by norm_num)
    have hi2 : IntervalIntegrable (fun s : ℝ ↦ (fIm ((s + 1) / 2) : ℂ) *
        (((Polynomial.legendre k).eval s : ℝ) : ℂ) * Complex.I) volume (-1) 1 :=
      (((Complex.continuous_ofReal.comp_continuousOn (him_c.comp
        (by fun_prop : Continuous fun s : ℝ ↦ (s + 1) / 2).continuousOn fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩)).mul
        (Complex.continuous_ofReal.comp
          (continuous_legendre_eval k)).continuousOn).intervalIntegrable_of_Icc
            (by norm_num)).mul_const Complex.I
    rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_add hi1 hi2]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    have hk_split : transmutationKernel l q x (x * s) =
        (fRe ((s + 1) / 2) : ℂ) + (fIm ((s + 1) / 2) : ℂ) * Complex.I := by
      dsimp only [fRe, fIm]
      rw [show x * (2 * ((s + 1) / 2) - 1) = x * s by ring, Complex.re_add_im]
    rw [hk_split]; ring
  constructor
  · have hcomb := hRe1.add (hIm1.mul_const Complex.I)
    have hlim_eq : (fRe 1 : ℂ) + (fIm 1 : ℂ) * Complex.I =
        (1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, q t := by
      have hk1 : (fRe 1 : ℂ) + (fIm 1 : ℂ) * Complex.I = transmutationKernel l q x x := by
        dsimp only [fRe, fIm]
        rw [show x * (2 * (1 : ℝ) - 1) = x by ring, Complex.re_add_im]
      rw [hk1, transmutationKernel_diag_right hx_icc]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [(legendreProj_at_endpoints fRe N).1, (legendreProj_at_endpoints fIm N).1,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hs_eq k]; ring
  · have hcomb := hRe0.add (hIm0.mul_const Complex.I)
    have hlim_eq : (fRe 0 : ℂ) + (fIm 0 : ℂ) * Complex.I = 0 := by
      have hk0 : (fRe 0 : ℂ) + (fIm 0 : ℂ) * Complex.I = transmutationKernel l q x (-x) := by
        dsimp only [fRe, fIm]
        rw [show x * (2 * (0 : ℝ) - 1) = -x by ring, Complex.re_add_im]
      rw [hk0, transmutationKernel_diag_left l q x]
    rw [hlim_eq] at hcomb
    refine hcomb.congr fun N ↦ ?_
    dsimp only [Function.comp_def]
    rw [(legendreProj_at_endpoints fRe N).2, (legendreProj_at_endpoints fIm N).2,
      Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hs_eq k]; ring

/-- **Normalized even-moment series identity**: for `0 ≤ l`, `q ∈ L²((0, l]; ℂ)`, and
`x ∈ (0, l]`,
`∑_{m < N} nsbfMomentEven l q x m / x → (1 / 2) ∫₀ˣ q(t) dt` as `N → ∞`. -/
theorem nsbfMomentEven_tendsto_half_integral {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Ioc 0 l) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, nsbfMomentEven l q x m / (x : ℂ))
      atTop (nhds ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, q t)) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  obtain ⟨h1, h0⟩ := kernel_slice_endpoint_proj_tendsto hl hq hx
  have hcomb := h1.add h0
  rw [add_zero] at hcomb
  refine hcomb.congr fun N ↦ ?_
  dsimp only
  rw [(sum_range_two_mul_even_odd _ N).1, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nsbfMomentEven_def]
  push_cast
  field_simp [hxc]
  ring

/-- **Normalized odd-moment series identity**: for `0 ≤ l`, `q ∈ L²((0, l]; ℂ)`, and
`x ∈ (0, l]`,
`∑_{m < N} nsbfMomentOdd l q x m / x → (1 / 2) ∫₀ˣ q(t) dt` as `N → ∞`. -/
theorem nsbfMomentOdd_tendsto_half_integral {l : ℝ} (hl : 0 ≤ l) {q : ℝ → ℂ}
    (hq : MemLp q 2 (volume.restrict (Ioc 0 l))) {x : ℝ} (hx : x ∈ Ioc 0 l) :
    Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range N, nsbfMomentOdd l q x m / (x : ℂ))
      atTop (nhds ((1 / 2 : ℂ) * ∫ t in (0 : ℝ)..x, q t)) := by
  have hxc : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.1.ne'
  obtain ⟨h1, h0⟩ := kernel_slice_endpoint_proj_tendsto hl hq hx
  have hcomb := h1.sub h0
  rw [sub_zero] at hcomb
  refine hcomb.congr fun N ↦ ?_
  dsimp only
  rw [(sum_range_two_mul_even_odd _ N).2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [nsbfMomentOdd_def]
  push_cast
  field_simp [hxc]
  ring

end

end SingularSturmLiouville
