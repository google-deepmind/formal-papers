module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import TauCeti.Algebra.Polynomial.CriticalValues

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Interval Power Moments and Asymptotic Root-Moment Growth of Polynomials

Foundational theory of interval power moments $M_p(f; a, b) = \int_a^b f(x)^p \, dx$ and their
asymptotic root-moment growth $\Gamma(f; a, b) = \limsup_{p \to \infty} |M_p(f; a, b)|^{1/p}$ for
complex-valued functions and complex polynomials on compact real intervals $[a, b]$: moment
identities, `Filter.limsup` boundedness and coboundedness guards, uniform supremum upper bounds,
affine interval invariance, the Müger–Tuset real-valued theorem, critical-and-endpoint value sets,
and the exact degree-at-most-one growth formula.

## Main definitions

- `PaperLib.MeasureTheory.intervalPowerMoment`, `PaperLib.Polynomial.intervalMoment`
- `PaperLib.MeasureTheory.asympMomentGrowth`, `PaperLib.Polynomial.asympMomentGrowth`
- `PaperLib.Polynomial.intervalSupNorm`
- `PaperLib.MeasureTheory.affineIntervalMap`, `PaperLib.Polynomial.affineIntervalPoly`
- `PaperLib.Polynomial.criticalEndpointValues`

## Main results

- `PaperLib.MeasureTheory.asympMomentGrowth_le_of_norm_intervalPowerMoment_le`,
  `PaperLib.Polynomial.asympMomentGrowth_le_of_norm_intervalMoment_le`
- `PaperLib.Polynomial.intervalSupNorm_pos`,
  `PaperLib.MeasureTheory.asympMomentGrowth_le_sSup_norm`,
  `PaperLib.Polynomial.asympMomentGrowth_le_intervalSupNorm`
- `PaperLib.MeasureTheory.intervalPowerMoment_comp_affineIntervalMap`,
  `PaperLib.MeasureTheory.asympMomentGrowth_comp_affineIntervalMap`,
  `PaperLib.MeasureTheory.sSup_norm_comp_affineIntervalMap`,
  `PaperLib.Polynomial.intervalMoment_comp_affineIntervalPoly`,
  `PaperLib.Polynomial.asympMomentGrowth_comp_affineIntervalPoly`,
  `PaperLib.Polynomial.intervalSupNorm_comp_affineIntervalPoly`
- `PaperLib.MeasureTheory.asympMomentGrowth_eq_sSup_norm_of_im_eq_zero`,
  `PaperLib.Polynomial.asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero`,
  `PaperLib.Polynomial.asympMomentGrowth_map_ofReal`
- `PaperLib.Polynomial.criticalEndpointValues_eq_union`,
  `PaperLib.Polynomial.asympMomentGrowth_eq_max_of_natDegree_le_one`

## References

- M. Müger and L. Tuset, *On the moments of a polynomial in one variable*, Indag. Math. (N.S.) 31
  (2020), 147–151, DOI: 10.1016/j.indag.2019.11.003.
- F. Pakovich and M. Muzychuk, *Solution of the polynomial moment problem*, Proc. Lond. Math. Soc.
  (3) 99 (2009), 633–657, DOI: 10.1112/plms/pdp010.
- F. Pakovich, *On the polynomial moment problem*, Math. Res. Lett. 10 (2003),
  DOI: 10.4310/mrl.2003.v10.n3.a9.
- R. Wong, *Asymptotic Approximations of Integrals*, Classics Appl. Math. 34, SIAM, 2001,
  DOI: 10.1137/1.9780898719260.
- K. Schmüdgen, *The Moment Problem*, Grad. Texts in Math. 277, Springer, 2017,
  DOI: 10.1007/978-3-319-64546-9.
* Greg Markowsky, Dylan Phung, *Remarks on results by Müger and Tuset on the moments of
  polynomials*, arXiv:2011.06344 (2020) (source licensed under CC BY 4.0).
-/

public section
noncomputable section
open scoped Polynomial

/-! ### 1. Interval Power Moments -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- The $p$-th interval power moment $\int_a^b f(x)^p \, dx$ of `f : ℝ → ℂ` on `[a, b]`. -/
def intervalPowerMoment (f : ℝ → ℂ) (a b : ℝ) (p : ℕ) : ℂ := ∫ x in a..b, f x ^ p

theorem intervalPowerMoment_def (f : ℝ → ℂ) (a b : ℝ) (p : ℕ) :
    intervalPowerMoment f a b p = ∫ x in a..b, f x ^ p := by rfl

@[simp, grind =] theorem intervalPowerMoment_zero_exp (f : ℝ → ℂ) (a b : ℝ) :
    intervalPowerMoment f a b 0 = (b - a : ℂ) := by
  simp [intervalPowerMoment, Complex.real_smul]

@[simp, grind =] theorem intervalPowerMoment_zero_fun (a b : ℝ) {p : ℕ} (hp : p ≠ 0) :
    intervalPowerMoment 0 a b p = 0 := by
  simp [intervalPowerMoment, zero_pow hp]

@[simp, grind =] theorem intervalPowerMoment_same (f : ℝ → ℂ) (a : ℝ) (p : ℕ) :
    intervalPowerMoment f a a p = 0 := intervalIntegral.integral_same

/-- Reversing interval orientation negates the interval power moment. -/
theorem intervalPowerMoment_symm (f : ℝ → ℂ) (a b : ℝ) (p : ℕ) :
    intervalPowerMoment f b a p = -intervalPowerMoment f a b p :=
  intervalIntegral.integral_symm a b

/-- The $p$-th interval power moment of a constant function `c` equals $(b - a) c^p$. -/
theorem intervalPowerMoment_const (c : ℂ) (a b : ℝ) (p : ℕ) :
    intervalPowerMoment (fun _ ↦ c) a b p = (b - a : ℂ) * c ^ p := by
  simp [intervalPowerMoment, Complex.real_smul]

/-- Pointwise multiplication by `c : ℂ` scales the $p$-th interval power moment by $c^p$. -/
theorem intervalPowerMoment_smul (c : ℂ) (f : ℝ → ℂ) (a b : ℝ) (p : ℕ) :
    intervalPowerMoment (fun x ↦ c * f x) a b p = c ^ p * intervalPowerMoment f a b p := by
  simp_rw [intervalPowerMoment, mul_pow, intervalIntegral.integral_const_mul]

/-- Complex conjugation of `f` conjugates the $p$-th interval power moment. -/
theorem intervalPowerMoment_conj (f : ℝ → ℂ) (a b : ℝ) (p : ℕ) :
    intervalPowerMoment (fun x ↦ starRingEnd ℂ (f x)) a b p =
      starRingEnd ℂ (intervalPowerMoment f a b p) := by
  simp_rw [intervalPowerMoment, ← map_pow]
  exact Complex.conjLIE.toLinearIsometry.intervalIntegral_comp_comm _

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

open _root_.Polynomial PaperLib.MeasureTheory

/-- The $p$-th interval moment $\int_a^b P(x)^p \, dx$ of `P : ℂ[X]` on `[a, b]`. -/
def intervalMoment (P : ℂ[X]) (a b : ℝ) (p : ℕ) : ℂ :=
  intervalPowerMoment (fun x : ℝ ↦ P.eval (x : ℂ)) a b p

theorem intervalMoment_def (P : ℂ[X]) (a b : ℝ) (p : ℕ) :
    intervalMoment P a b p =
      intervalPowerMoment (fun x : ℝ ↦ P.eval (x : ℂ)) a b p := by rfl

/-- Integral representation of `PaperLib.Polynomial.intervalMoment`. -/
theorem intervalMoment_eq_integral (P : ℂ[X]) (a b : ℝ) (p : ℕ) :
    intervalMoment P a b p = ∫ x in a..b, P.eval (x : ℂ) ^ p := by rfl

@[simp, grind =] theorem intervalMoment_zero_exp (P : ℂ[X]) (a b : ℝ) :
    intervalMoment P a b 0 = (b - a : ℂ) := intervalPowerMoment_zero_exp _ a b

@[simp, grind =] theorem intervalMoment_zero (a b : ℝ) {p : ℕ} (hp : p ≠ 0) :
    intervalMoment (0 : ℂ[X]) a b p = 0 := by
  simp [intervalMoment, intervalPowerMoment, zero_pow hp]

@[simp, grind =] theorem intervalMoment_same (P : ℂ[X]) (a : ℝ) (p : ℕ) :
    intervalMoment P a a p = 0 := intervalPowerMoment_same _ a p

/-- Reversing interval orientation negates the polynomial interval moment. -/
theorem intervalMoment_symm (P : ℂ[X]) (a b : ℝ) (p : ℕ) :
    intervalMoment P b a p = -intervalMoment P a b p :=
  intervalPowerMoment_symm _ a b p

@[simp, grind =] theorem intervalMoment_C (c : ℂ) (a b : ℝ) (p : ℕ) :
    intervalMoment (C c) a b p = (b - a : ℂ) * c ^ p := by
  simpa [intervalMoment] using intervalPowerMoment_const c a b p

/-- Scalar multiplication by `c : ℂ` scales the $p$-th polynomial interval moment by $c^p$. -/
theorem intervalMoment_smul (c : ℂ) (P : ℂ[X]) (a b : ℝ) (p : ℕ) :
    intervalMoment (c • P) a b p = c ^ p * intervalMoment P a b p := by
  simpa [intervalMoment, eval_smul, smul_eq_mul] using
    intervalPowerMoment_smul c (fun x : ℝ ↦ P.eval (x : ℂ)) a b p

/-- Conjugating the coefficients of `P` conjugates its interval moments on any real interval. -/
theorem intervalMoment_map_conj (P : ℂ[X]) (a b : ℝ) (p : ℕ) :
    intervalMoment (P.map (starRingEnd ℂ)) a b p = starRingEnd ℂ (intervalMoment P a b p) := by
  have heval : (fun x : ℝ ↦ (P.map (starRingEnd ℂ)).eval (x : ℂ)) =
      fun x : ℝ ↦ starRingEnd ℂ (P.eval (x : ℂ)) := by
    ext x; rw [eval_map, ← Complex.conj_ofReal x, eval₂_hom, Complex.conj_ofReal]
  rw [intervalMoment, heval, intervalPowerMoment_conj, ← intervalMoment]

end PaperLib.Polynomial

/-! ### 2. Asymptotic Root-Moment Growth and Filter Boundedness Guards -/

namespace PaperLib

section RootMomentHelpers

private lemma tendsto_one_div_natCast_atTop :
    Filter.Tendsto (fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
  simpa only [Function.comp_def, one_div] using
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma tendsto_const_rpow_one_div_nat {K : ℝ} (hK : 0 < K) :
    Filter.Tendsto (fun p : ℕ ↦ K ^ ((1 : ℝ) / (p : ℝ))) Filter.atTop (nhds 1) := by
  simpa only [Function.comp_def, Real.rpow_zero] using
    (Real.continuousAt_const_rpow hK.ne').tendsto.comp tendsto_one_div_natCast_atTop

private lemma rpow_pow_one_div_nat {R : ℝ} (hR : 0 ≤ R) {p : ℕ} (hp : p ≠ 0) :
    (R ^ p) ^ ((1 : ℝ) / (p : ℝ)) = R := by
  rw [← Real.rpow_natCast R p, ← Real.rpow_mul hR,
    mul_one_div_cancel (Nat.cast_ne_zero.mpr hp), Real.rpow_one]

private lemma map_pnat_coe_atTop : Filter.map ((↑) : ℕ+ → ℕ) Filter.atTop = Filter.atTop := by
  ext s; simp only [Filter.mem_map, Filter.mem_atTop_sets, Set.mem_preimage]
  exact ⟨fun ⟨N, hN⟩ ↦ ⟨(N : ℕ), fun m hm ↦ hN ⟨m, lt_of_lt_of_le N.pos hm⟩ hm⟩,
    fun ⟨M, hM⟩ ↦ ⟨⟨M + 1, Nat.succ_pos M⟩, fun n hn ↦ hM (n : ℕ) (Nat.le_of_succ_le hn)⟩⟩

private lemma tendsto_add_one_rpow_one_div_nat :
    Filter.Tendsto (fun p : ℕ ↦ ((p + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (p : ℝ)))
      Filter.atTop (nhds 1) := by
  have hlog : Filter.Tendsto
      (fun p : ℕ ↦ Real.log ((p + 1 : ℕ) : ℝ) / (p : ℝ)) Filter.atTop (nhds 0) := by
    refine ((Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))).congr'
      (Filter.Eventually.of_forall fun p ↦ ?_)
    simp only [Function.comp_apply, pow_one, one_mul, Nat.cast_add, Nat.cast_one]; ring_nf
  have hexp : Filter.Tendsto
      (fun p : ℕ ↦ Real.exp (Real.log ((p + 1 : ℕ) : ℝ) / (p : ℝ))) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' (Filter.Eventually.of_forall fun p ↦ ?_)
  dsimp only; rw [Real.rpow_def_of_pos (by positivity), mul_one_div]

private lemma limsup_const_mul_of_pos {c : ℝ} (hc : 0 < c) {u : ℕ → ℝ} (hu0 : ∀ p, 0 ≤ u p)
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop u) :
    Filter.limsup (fun p ↦ c * u p) Filter.atTop = c * Filter.limsup u Filter.atTop := by
  obtain ⟨M, hM⟩ := hbdd
  have hbdd_mul : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop (fun p ↦ c * u p) := by
    refine ⟨c * M, ?_⟩; simp only [Filter.eventually_map] at hM ⊢
    filter_upwards [hM] with p hp using mul_le_mul_of_nonneg_left hp hc.le
  have hcobdd_mul : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop (fun p ↦ c * u p) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop fun p ↦ mul_nonneg hc.le (hu0 p)
  exact ((OrderIso.mulLeft₀ c hc).limsup_apply ⟨M, hM⟩
    (Filter.isCoboundedUnder_le_of_le Filter.atTop hu0) hbdd_mul hcobdd_mul).symm

end RootMomentHelpers

end PaperLib

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- The asymptotic root-moment growth rate
$\Gamma(f; a, b) = \limsup_{p \to \infty} \left|\int_a^b f(x)^p \, dx\right|^{1/p}$. -/
def asympMomentGrowth (f : ℝ → ℂ) (a b : ℝ) : ℝ :=
  Filter.limsup (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) Filter.atTop

theorem asympMomentGrowth_def (f : ℝ → ℂ) (a b : ℝ) :
    asympMomentGrowth f a b =
      Filter.limsup (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ)))
        Filter.atTop := by rfl

/-- Unconditional lower coboundedness guard (`IsCoboundedUnder (· ≤ ·)`) for `Filter.limsup`. -/
theorem isCoboundedUnder_le_root_intervalPowerMoment (f : ℝ → ℂ) (a b : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  Filter.isCoboundedUnder_le_of_le Filter.atTop fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

/-- Unconditional lower boundedness guard (`IsBoundedUnder (· ≥ ·)`) for `Filter.liminf`. -/
theorem isBoundedUnder_ge_root_intervalPowerMoment (f : ℝ → ℂ) (a b : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  Filter.isBoundedUnder_of ⟨0, fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _⟩

/-- Upper boundedness guard (`IsBoundedUnder (· ≤ ·)`) for `f` continuous on `Set.uIcc a b`. -/
theorem isBoundedUnder_le_root_intervalPowerMoment {f : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) := by
  obtain ⟨C, hC⟩ := (isCompact_uIcc.image_of_continuousOn hf.norm).bddAbove
  let M : ℝ := max 0 C
  have hM0 : 0 ≤ M := le_max_left 0 C
  let K : ℝ := |b - a| + 1
  have hK : 0 < K := by positivity
  obtain ⟨B, hB⟩ := ((tendsto_const_rpow_one_div_nat hK).mul_const M).isBoundedUnder_le
  refine ⟨B, ?_⟩; simp only [Filter.eventually_map] at hB ⊢
  filter_upwards [hB, Filter.eventually_ne_atTop 0] with p hpB hp0
  have hint : ‖intervalPowerMoment f a b p‖ ≤ K * M ^ p :=
    (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        ((hC (Set.mem_image_of_mem _ (Set.uIoc_subset_uIcc hx))).trans (le_max_right 0 C)) p
    ).trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hM0 p))
  exact ((Real.rpow_le_rpow (norm_nonneg _) hint (by positivity)).trans_eq
    (by rw [Real.mul_rpow hK.le (pow_nonneg hM0 p), rpow_pow_one_div_nat hM0 hp0])).trans hpB

/-- Upper coboundedness guard (`IsCoboundedUnder (· ≥ ·)`) for `f` continuous on `Set.uIcc a b`. -/
theorem isCoboundedUnder_ge_root_intervalPowerMoment {f : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  (isBoundedUnder_le_root_intervalPowerMoment hf).isCobounded_ge

/-- Index-shifted formulation of `PaperLib.MeasureTheory.asympMomentGrowth` avoiding `p = 0`. -/
theorem asympMomentGrowth_eq_limsup_add_one (f : ℝ → ℂ) (a b : ℝ) :
    asympMomentGrowth f a b = Filter.limsup
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b (p + 1)‖ ^ ((1 : ℝ) / ((p + 1 : ℕ) : ℝ)))
      Filter.atTop :=
  (Filter.limsup_nat_add
    (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) 1).symm

/-- Positive-integer (`ℕ+`) formulation of `PaperLib.MeasureTheory.asympMomentGrowth`. -/
theorem asympMomentGrowth_eq_limsup_pnat (f : ℝ → ℂ) (a b : ℝ) :
    asympMomentGrowth f a b = Filter.limsup
      (fun p : ℕ+ ↦ ‖intervalPowerMoment f a b (p : ℕ)‖ ^ ((1 : ℝ) / ((p : ℕ) : ℝ)))
      Filter.atTop := by
  rw [asympMomentGrowth, ← map_pnat_coe_atTop, ← Filter.limsup_comp]; rfl

/-- Exponential moment-bound criterion: if $\left|\int_a^b f(x)^p \, dx\right| \le K R^p$
eventually for some $K > 0$ and $R \ge 0$, then $\Gamma(f; a, b) \le R$. -/
theorem asympMomentGrowth_le_of_norm_intervalPowerMoment_le {f : ℝ → ℂ} {a b R : ℝ} (hR : 0 ≤ R)
    (h : ∃ K > 0, ∀ᶠ p : ℕ in Filter.atTop, ‖intervalPowerMoment f a b p‖ ≤ K * R ^ p) :
    asympMomentGrowth f a b ≤ R := by
  obtain ⟨K, hK, hbound⟩ := h
  have htend : Filter.Tendsto
      (fun p : ℕ ↦ K ^ ((1 : ℝ) / (p : ℝ)) * R) Filter.atTop (nhds R) := by
    simpa only [one_mul] using (tendsto_const_rpow_one_div_nat hK).mul_const R
  have hle : ∀ᶠ p : ℕ in Filter.atTop,
      ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ)) ≤ K ^ ((1 : ℝ) / (p : ℝ)) * R := by
    filter_upwards [hbound, Filter.eventually_ne_atTop 0] with p hp hp0
    exact (Real.rpow_le_rpow (norm_nonneg _) hp (by positivity)).trans_eq
      (by rw [Real.mul_rpow hK.le (pow_nonneg hR p), rpow_pow_one_div_nat hR hp0])
  exact (Filter.limsup_le_limsup hle (isCoboundedUnder_le_root_intervalPowerMoment f a b)
    htend.isBoundedUnder_le).trans_eq htend.limsup_eq

/-- Nonnegativity of `PaperLib.MeasureTheory.asympMomentGrowth` when bounded above. -/
theorem asympMomentGrowth_nonneg {f : ℝ → ℂ} {a b : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ)))) :
    0 ≤ asympMomentGrowth f a b :=
  Filter.le_limsup_of_frequently_le
    (Filter.Eventually.frequently
      (Filter.Eventually.of_forall fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)) hbdd

/-- Nonnegativity of `PaperLib.MeasureTheory.asympMomentGrowth` for `f` continuous on
`Set.uIcc a b`. -/
theorem asympMomentGrowth_nonneg_of_continuousOn {f : ℝ → ℂ} {a b : ℝ}
    (hf : ContinuousOn f (Set.uIcc a b)) : 0 ≤ asympMomentGrowth f a b :=
  asympMomentGrowth_nonneg (isBoundedUnder_le_root_intervalPowerMoment hf)

@[simp, grind =] theorem asympMomentGrowth_same (f : ℝ → ℂ) (a : ℝ) :
    asympMomentGrowth f a a = 0 := by
  have hev : (fun p : ℕ ↦ ‖intervalPowerMoment f a a p‖ ^ ((1 : ℝ) / (p : ℝ))) =ᶠ[Filter.atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Filter.eventually_ne_atTop 0] with p hp
    rw [intervalPowerMoment_same, norm_zero,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))]
  rw [asympMomentGrowth, Filter.limsup_congr hev, Filter.limsup_const]

@[simp, grind =] theorem asympMomentGrowth_zero_fun (a b : ℝ) : asympMomentGrowth 0 a b = 0 := by
  have hev : (fun p : ℕ ↦ ‖intervalPowerMoment 0 a b p‖ ^ ((1 : ℝ) / (p : ℝ))) =ᶠ[Filter.atTop]
      fun _ ↦ (0 : ℝ) := by
    filter_upwards [Filter.eventually_ne_atTop 0] with p hp
    rw [intervalPowerMoment_zero_fun a b hp, norm_zero,
      Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hp))]
  rw [asympMomentGrowth, Filter.limsup_congr hev, Filter.limsup_const]

/-- On $a < b$, the asymptotic root-moment growth of a constant function `c` equals `‖c‖`. -/
theorem asympMomentGrowth_const {a b : ℝ} (hab : a < b) (c : ℂ) :
    asympMomentGrowth (fun _ ↦ c) a b = ‖c‖ := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have htend : Filter.Tendsto
      (fun p : ℕ ↦ (b - a) ^ ((1 : ℝ) / (p : ℝ)) * ‖c‖) Filter.atTop (nhds ‖c‖) := by
    simpa only [one_mul] using (tendsto_const_rpow_one_div_nat hba).mul_const ‖c‖
  have hev : (fun p : ℕ ↦ ‖intervalPowerMoment (fun _ ↦ c) a b p‖ ^ ((1 : ℝ) / (p : ℝ)))
      =ᶠ[Filter.atTop] fun p : ℕ ↦ (b - a) ^ ((1 : ℝ) / (p : ℝ)) * ‖c‖ := by
    filter_upwards [Filter.eventually_ne_atTop 0] with p hp
    rw [intervalPowerMoment_const, norm_mul, norm_pow, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_of_nonneg hba.le, Real.mul_rpow hba.le (pow_nonneg (norm_nonneg c) p),
      rpow_pow_one_div_nat (norm_nonneg c) hp]
  rw [asympMomentGrowth, Filter.limsup_congr hev, htend.limsup_eq]

/-- Pointwise multiplication by `c : ℂ` scales `PaperLib.MeasureTheory.asympMomentGrowth` by `‖c‖`
when bounded above. -/
theorem asympMomentGrowth_smul (c : ℂ) {f : ℝ → ℂ} {a b : ℝ}
    (hbdd : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ)))) :
    asympMomentGrowth (fun x ↦ c * f x) a b = ‖c‖ * asympMomentGrowth f a b := by
  by_cases hc : c = 0
  · subst hc
    rw [show (fun x : ℝ ↦ (0 : ℂ) * f x) = 0 by ext; simp,
      asympMomentGrowth_zero_fun, norm_zero, zero_mul]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hev : (fun p : ℕ ↦ ‖intervalPowerMoment (fun x ↦ c * f x) a b p‖ ^ ((1 : ℝ) / (p : ℝ)))
        =ᶠ[Filter.atTop]
        fun p : ℕ ↦ ‖c‖ * (‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) := by
      filter_upwards [Filter.eventually_ne_atTop 0] with p hp
      rw [intervalPowerMoment_smul, norm_mul, norm_pow,
        Real.mul_rpow (pow_nonneg hc_pos.le p) (norm_nonneg _), rpow_pow_one_div_nat hc_pos.le hp]
    rw [asympMomentGrowth, Filter.limsup_congr hev,
      limsup_const_mul_of_pos hc_pos (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) hbdd]; rfl

/-- Orientation symmetry of `PaperLib.MeasureTheory.asympMomentGrowth`. -/
theorem asympMomentGrowth_symm (f : ℝ → ℂ) (a b : ℝ) :
    asympMomentGrowth f b a = asympMomentGrowth f a b := by
  have hnorm (p : ℕ) : ‖intervalPowerMoment f b a p‖ = ‖intervalPowerMoment f a b p‖ := by
    rw [intervalPowerMoment_symm, norm_neg]
  simp_rw [asympMomentGrowth, hnorm]

/-- Complex conjugation leaves `PaperLib.MeasureTheory.asympMomentGrowth` invariant. -/
theorem asympMomentGrowth_conj (f : ℝ → ℂ) (a b : ℝ) :
    asympMomentGrowth (fun x ↦ starRingEnd ℂ (f x)) a b = asympMomentGrowth f a b := by
  simp_rw [asympMomentGrowth, intervalPowerMoment_conj, RingHomIsometric.norm_map]

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

open _root_.Polynomial PaperLib.MeasureTheory

/-- The asymptotic root-moment growth rate $\Gamma(P; a, b)$ of `P : ℂ[X]` on `[a, b]`. -/
def asympMomentGrowth (P : ℂ[X]) (a b : ℝ) : ℝ :=
  PaperLib.MeasureTheory.asympMomentGrowth (fun x : ℝ ↦ P.eval (x : ℂ)) a b

theorem asympMomentGrowth_def (P : ℂ[X]) (a b : ℝ) :
    asympMomentGrowth P a b =
      PaperLib.MeasureTheory.asympMomentGrowth (fun x : ℝ ↦ P.eval (x : ℂ)) a b := by rfl

/-- Unconditional lower coboundedness guard (`IsCoboundedUnder (· ≤ ·)`) for `P`. -/
theorem isCoboundedUnder_le_root_intervalMoment (P : ℂ[X]) (a b : ℝ) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalMoment P a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  isCoboundedUnder_le_root_intervalPowerMoment _ a b

/-- Unconditional lower boundedness guard (`IsBoundedUnder (· ≥ ·)`) for `P`. -/
theorem isBoundedUnder_ge_root_intervalMoment (P : ℂ[X]) (a b : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalMoment P a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  isBoundedUnder_ge_root_intervalPowerMoment _ a b

/-- Unconditional upper boundedness guard (`IsBoundedUnder (· ≤ ·)`) for `P`. -/
theorem isBoundedUnder_le_root_intervalMoment (P : ℂ[X]) (a b : ℝ) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalMoment P a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  isBoundedUnder_le_root_intervalPowerMoment
    (P.continuous.comp Complex.continuous_ofReal).continuousOn

/-- Unconditional upper coboundedness guard (`IsCoboundedUnder (· ≥ ·)`) for `P`. -/
theorem isCoboundedUnder_ge_root_intervalMoment (P : ℂ[X]) (a b : ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun p : ℕ ↦ ‖intervalMoment P a b p‖ ^ ((1 : ℝ) / (p : ℝ))) :=
  (isBoundedUnder_le_root_intervalMoment P a b).isCobounded_ge

/-- Index-shifted formulation of `PaperLib.Polynomial.asympMomentGrowth` avoiding `p = 0`. -/
theorem asympMomentGrowth_eq_limsup_add_one (P : ℂ[X]) (a b : ℝ) :
    asympMomentGrowth P a b = Filter.limsup
      (fun p : ℕ ↦ ‖intervalMoment P a b (p + 1)‖ ^ ((1 : ℝ) / ((p + 1 : ℕ) : ℝ)))
      Filter.atTop :=
  PaperLib.MeasureTheory.asympMomentGrowth_eq_limsup_add_one _ a b

/-- Positive-integer (`ℕ+`) formulation of `PaperLib.Polynomial.asympMomentGrowth`. -/
theorem asympMomentGrowth_eq_limsup_pnat (P : ℂ[X]) (a b : ℝ) :
    asympMomentGrowth P a b = Filter.limsup
      (fun p : ℕ+ ↦ ‖intervalMoment P a b (p : ℕ)‖ ^ ((1 : ℝ) / ((p : ℕ) : ℝ)))
      Filter.atTop :=
  PaperLib.MeasureTheory.asympMomentGrowth_eq_limsup_pnat _ a b

/-- Exponential moment-bound criterion for polynomials. -/
theorem asympMomentGrowth_le_of_norm_intervalMoment_le {P : ℂ[X]} {a b R : ℝ} (hR : 0 ≤ R)
    (h : ∃ K > 0, ∀ᶠ p : ℕ in Filter.atTop, ‖intervalMoment P a b p‖ ≤ K * R ^ p) :
    asympMomentGrowth P a b ≤ R :=
  asympMomentGrowth_le_of_norm_intervalPowerMoment_le hR h

/-- The asymptotic root-moment growth of any complex polynomial is nonnegative. -/
theorem asympMomentGrowth_nonneg (P : ℂ[X]) (a b : ℝ) : 0 ≤ asympMomentGrowth P a b :=
  PaperLib.MeasureTheory.asympMomentGrowth_nonneg (isBoundedUnder_le_root_intervalMoment P a b)

@[simp, grind =] theorem asympMomentGrowth_same (P : ℂ[X]) (a : ℝ) :
    asympMomentGrowth P a a = 0 := PaperLib.MeasureTheory.asympMomentGrowth_same _ a

@[simp, grind =] theorem asympMomentGrowth_zero (a b : ℝ) :
    asympMomentGrowth (0 : ℂ[X]) a b = 0 := by
  rw [asympMomentGrowth, show (fun x : ℝ ↦ (0 : ℂ[X]).eval (x : ℂ)) = 0 by ext; simp,
    asympMomentGrowth_zero_fun]

/-- On $a < b$, the asymptotic root-moment growth of `C c` equals `‖c‖`. -/
theorem asympMomentGrowth_C {a b : ℝ} (hab : a < b) (c : ℂ) :
    asympMomentGrowth (C c) a b = ‖c‖ := by
  simpa [asympMomentGrowth] using asympMomentGrowth_const hab c

/-- Scalar multiplication by `c : ℂ` scales `PaperLib.Polynomial.asympMomentGrowth` by `‖c‖`. -/
theorem asympMomentGrowth_smul (c : ℂ) (P : ℂ[X]) (a b : ℝ) :
    asympMomentGrowth (c • P) a b = ‖c‖ * asympMomentGrowth P a b := by
  simpa [asympMomentGrowth, eval_smul, smul_eq_mul] using
    PaperLib.MeasureTheory.asympMomentGrowth_smul c (isBoundedUnder_le_root_intervalMoment P a b)

/-- Orientation symmetry of `PaperLib.Polynomial.asympMomentGrowth`. -/
theorem asympMomentGrowth_symm (P : ℂ[X]) (a b : ℝ) :
    asympMomentGrowth P b a = asympMomentGrowth P a b :=
  PaperLib.MeasureTheory.asympMomentGrowth_symm _ a b

/-- Conjugating the coefficients of `P` leaves `PaperLib.Polynomial.asympMomentGrowth` invariant.
-/
theorem asympMomentGrowth_map_conj (P : ℂ[X]) (a b : ℝ) :
    asympMomentGrowth (P.map (starRingEnd ℂ)) a b = asympMomentGrowth P a b := by
  simp_rw [asympMomentGrowth, PaperLib.MeasureTheory.asympMomentGrowth, ← intervalMoment_def,
    intervalMoment_map_conj, RingHomIsometric.norm_map]

end PaperLib.Polynomial

/-! ### 3. Interval Uniform Norm and General Upper Bound -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- General supremum upper bound: for $a \le b$ and `f : ℝ → ℂ` continuous on $[a, b]$,
$\Gamma(f; a, b) \le \sup_{x \in [a, b]} |f(x)|$. -/
theorem asympMomentGrowth_le_sSup_norm {f : ℝ → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hf : ContinuousOn f (Set.Icc a b)) :
    asympMomentGrowth f a b ≤ sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc a b) := by
  let R : ℝ := sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc a b)
  have hcomp := isCompact_Icc.image_of_continuousOn hf.norm
  have hR_bound : ∀ x ∈ Set.Icc a b, ‖f x‖ ≤ R := fun x hx ↦
    le_csSup hcomp.bddAbove (Set.mem_image_of_mem _ hx)
  have hR_nonneg : 0 ≤ R := (norm_nonneg (f a)).trans (hR_bound a (Set.left_mem_Icc.mpr hab))
  rcases hab.eq_or_lt with rfl | hlt
  · rw [asympMomentGrowth_same]; exact hR_nonneg
  · refine asympMomentGrowth_le_of_norm_intervalPowerMoment_le hR_nonneg
      ⟨b - a, sub_pos.mpr hlt, Filter.Eventually.of_forall fun p ↦ ?_⟩
    exact (intervalIntegral.norm_integral_le_of_norm_le_const fun x hx ↦ by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _)
        (hR_bound x (by rw [← Set.uIcc_of_le hlt.le]; exact Set.uIoc_subset_uIcc hx)) p
    ).trans_eq (by rw [abs_of_pos (sub_pos.mpr hlt), mul_comm])

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

open _root_.Polynomial PaperLib.MeasureTheory

/-- The uniform supremum norm $\sup_{x \in [a, b]} |P(x)|$ of `P : ℂ[X]` on $[a, b]$. -/
def intervalSupNorm (P : ℂ[X]) (a b : ℝ) : ℝ :=
  sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc a b)

theorem intervalSupNorm_def (P : ℂ[X]) (a b : ℝ) :
    intervalSupNorm P a b = sSup ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc a b) := by rfl

private lemma isCompact_image_norm_eval_Icc (P : ℂ[X]) (a b : ℝ) :
    IsCompact ((fun x : ℝ ↦ ‖P.eval (x : ℂ)‖) '' Set.Icc a b) :=
  isCompact_Icc.image (P.continuous.comp Complex.continuous_ofReal).norm

/-- Compact attainment of `PaperLib.Polynomial.intervalSupNorm` on $[a, b]$ when $a \le b$. -/
theorem exists_mem_Icc_norm_eval_eq_intervalSupNorm (P : ℂ[X]) {a b : ℝ} (hab : a ≤ b) :
    ∃ x ∈ Set.Icc a b, ‖P.eval (x : ℂ)‖ = intervalSupNorm P a b :=
  (isCompact_image_norm_eval_Icc P a b).sSup_mem ((Set.nonempty_Icc.mpr hab).image _)

/-- Pointwise evaluation bound: $|P(x)| \le \|P\|_{L^\infty([a, b])}$ for $x \in [a, b]$. -/
theorem norm_eval_le_intervalSupNorm (P : ℂ[X]) {a b x : ℝ} (hx : x ∈ Set.Icc a b) :
    ‖P.eval (x : ℂ)‖ ≤ intervalSupNorm P a b :=
  le_csSup (isCompact_image_norm_eval_Icc P a b).bddAbove (Set.mem_image_of_mem _ hx)

/-- Characterization of upper bounds for `PaperLib.Polynomial.intervalSupNorm` on $[a, b]$
($a \le b$). -/
theorem intervalSupNorm_le_iff (P : ℂ[X]) {a b M : ℝ} (hab : a ≤ b) :
    intervalSupNorm P a b ≤ M ↔ ∀ x ∈ Set.Icc a b, ‖P.eval (x : ℂ)‖ ≤ M := by
  rw [intervalSupNorm, csSup_le_iff (isCompact_image_norm_eval_Icc P a b).bddAbove
    ((Set.nonempty_Icc.mpr hab).image _), Set.forall_mem_image]

/-- Nonnegativity of `PaperLib.Polynomial.intervalSupNorm` on $[a, b]$ when $a \le b$. -/
theorem intervalSupNorm_nonneg (P : ℂ[X]) {a b : ℝ} (hab : a ≤ b) : 0 ≤ intervalSupNorm P a b :=
  (norm_nonneg (P.eval (a : ℂ))).trans (norm_eval_le_intervalSupNorm P (Set.left_mem_Icc.mpr hab))

@[simp, grind =] theorem intervalSupNorm_zero (a b : ℝ) :
    intervalSupNorm (0 : ℂ[X]) a b = 0 := by
  by_cases hab : a ≤ b
  · refine le_antisymm ?_ (intervalSupNorm_nonneg (0 : ℂ[X]) hab)
    rw [intervalSupNorm_le_iff _ hab]; intro x _; simp
  · rw [intervalSupNorm, Set.Icc_eq_empty hab, Set.image_empty, Real.sSup_empty]

@[simp, grind =] theorem intervalSupNorm_C (c : ℂ) {a b : ℝ} (hab : a ≤ b) :
    intervalSupNorm (C c) a b = ‖c‖ := by
  refine le_antisymm (by rw [intervalSupNorm_le_iff _ hab]; intro x _; simp) ?_
  simpa using norm_eval_le_intervalSupNorm (C c) (Set.left_mem_Icc.mpr hab)

/-- Scalar homogeneity of `PaperLib.Polynomial.intervalSupNorm` on $[a, b]$ ($a \le b$). -/
theorem intervalSupNorm_smul (c : ℂ) (P : ℂ[X]) {a b : ℝ} (hab : a ≤ b) :
    intervalSupNorm (c • P) a b = ‖c‖ * intervalSupNorm P a b := by
  refine le_antisymm ?_ ?_
  · rw [intervalSupNorm_le_iff _ hab]; intro x hx; rw [eval_smul, smul_eq_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_eval_le_intervalSupNorm P hx) (norm_nonneg c)
  · obtain ⟨x, hx, hxeq⟩ := exists_mem_Icc_norm_eval_eq_intervalSupNorm P hab
    rw [← hxeq, ← norm_mul, ← smul_eq_mul, ← eval_smul]
    exact norm_eval_le_intervalSupNorm (c • P) hx

/-- Strict positivity of `PaperLib.Polynomial.intervalSupNorm` for $P \neq 0$ and $a < b$. -/
theorem intervalSupNorm_pos {P : ℂ[X]} {a b : ℝ} (hab : a < b) (hP : P ≠ 0) :
    0 < intervalSupNorm P a b := by
  by_contra! hle
  have hzero : ∀ x ∈ Set.Icc a b, P.eval (x : ℂ) = 0 := fun x hx ↦
    norm_le_zero_iff.mp ((norm_eval_le_intervalSupNorm P hx).trans hle)
  have hinf : ((fun x : ℝ ↦ (x : ℂ)) '' Set.Icc a b).Infinite :=
    (Set.Icc_infinite hab).image Complex.ofReal_injective.injOn
  exact hinf ((P.rootSet_finite ℂ).subset fun _ ⟨x, hx, hzx⟩ ↦
    hzx ▸ (mem_rootSet_of_ne hP).mpr (hzero x hx))

/-- For any complex polynomial `P` and $a \le b$, $\Gamma(P; a, b) \le \|P\|_{L^\infty([a, b])}$. -/
theorem asympMomentGrowth_le_intervalSupNorm (P : ℂ[X]) {a b : ℝ} (hab : a ≤ b) :
    asympMomentGrowth P a b ≤ intervalSupNorm P a b :=
  asympMomentGrowth_le_sSup_norm hab
    (P.continuous.comp Complex.continuous_ofReal).continuousOn

end PaperLib.Polynomial

/-! ### 4. Affine Interval Change of Variables -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- The orientation-preserving affine map $\Phi(t) = a + \frac{b - a}{d - c}(t - c)$ transporting
$[c, d]$ onto $[a, b]$. -/
def affineIntervalMap (a b c d t : ℝ) : ℝ := a + (b - a) / (d - c) * (t - c)

theorem affineIntervalMap_def (a b c d t : ℝ) :
    affineIntervalMap a b c d t = a + (b - a) / (d - c) * (t - c) := by rfl

@[simp, grind =] theorem affineIntervalMap_left (a b c d : ℝ) :
    affineIntervalMap a b c d c = a := by simp [affineIntervalMap]

@[simp, grind =] theorem affineIntervalMap_right (a b : ℝ) {c d : ℝ} (hcd : c ≠ d) :
    affineIntervalMap a b c d d = b := by
  simp [affineIntervalMap, div_mul_cancel₀ _ (sub_ne_zero.mpr hcd.symm)]

/-- Two-sided composition inverse law for `PaperLib.MeasureTheory.affineIntervalMap`. -/
theorem affineIntervalMap_comp_affineIntervalMap {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d)
    (x : ℝ) : affineIntervalMap a b c d (affineIntervalMap c d a b x) = x := by
  dsimp only [affineIntervalMap]; field_simp [sub_ne_zero.mpr hab.symm, sub_ne_zero.mpr hcd.symm]
  ring

private lemma affineIntervalMap_mem_Icc {a b c d t : ℝ} (hab : a < b) (hcd : c < d)
    (ht : t ∈ Set.Icc c d) : affineIntervalMap a b c d t ∈ Set.Icc a b := by
  rcases Set.mem_Icc.mp ht with ⟨htc, htd⟩; refine Set.mem_Icc.mpr ⟨?_, ?_⟩
  · dsimp only [affineIntervalMap]
    linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hcd.le))
      (sub_nonneg.mpr htc)]
  · dsimp only [affineIntervalMap]
    have hle : (b - a) / (d - c) * (t - c) ≤ b - a := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sub_pos.mpr hcd)]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right htd c) (sub_nonneg.mpr hab.le)
    linarith

/-- For $a < b$ and $c < d$, `affineIntervalMap a b c d` maps $[c, d]$ onto $[a, b]$. -/
theorem image_affineIntervalMap_Icc {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    affineIntervalMap a b c d '' Set.Icc c d = Set.Icc a b := by
  ext x; exact ⟨fun ⟨t, ht, htx⟩ ↦ htx ▸ affineIntervalMap_mem_Icc hab hcd ht,
    fun hx ↦ ⟨affineIntervalMap c d a b x, affineIntervalMap_mem_Icc hcd hab hx,
      affineIntervalMap_comp_affineIntervalMap hab.ne hcd.ne x⟩⟩

/-- Affine change-of-variables formula for interval power moments (`a < b`, `c < d`). -/
theorem intervalPowerMoment_comp_affineIntervalMap (f : ℝ → ℂ) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (p : ℕ) :
    intervalPowerMoment (fun t ↦ f (affineIntervalMap a b c d t)) c d p =
      (((d - c) / (b - a) : ℝ) : ℂ) * intervalPowerMoment f a b p := by
  let s : ℝ := (b - a) / (d - c); let t₀ : ℝ := a - s * c
  have hs_pos : 0 < s := div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)
  have hsc : s * c + t₀ = a := by dsimp [t₀]; ring
  have hsd : s * d + t₀ = b := by dsimp [s, t₀]; field_simp [(sub_pos.mpr hcd).ne']; ring
  let g : ℝ → ℂ := fun u ↦ f u ^ p
  have hfun : (fun t : ℝ ↦ f (affineIntervalMap a b c d t) ^ p) = fun t : ℝ ↦ g (s * t + t₀) := by
    ext t; simp only [g, affineIntervalMap]; congr 2; dsimp [s, t₀]; ring
  rw [intervalPowerMoment, intervalPowerMoment, hfun,
    intervalIntegral.integral_comp_mul_add g hs_pos.ne' t₀, hsc, hsd, inv_div, Complex.real_smul]

private lemma asympMomentGrowth_comp_affineIntervalMap_le {f : ℝ → ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Set.Icc a b)) :
    asympMomentGrowth (fun t ↦ f (affineIntervalMap a b c d t)) c d ≤ asympMomentGrowth f a b := by
  have hf_uIcc : ContinuousOn f (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab.le]
  let lam : ℝ := (d - c) / (b - a)
  have hlam : 0 < lam := div_pos (sub_pos.mpr hcd) (sub_pos.mpr hab)
  have hM_nonneg : 0 ≤ asympMomentGrowth f a b := asympMomentGrowth_nonneg_of_continuousOn hf_uIcc
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (asympMomentGrowth f a b + 1)
  have hδ : 0 < δ := div_pos hε (by linarith); have h1δ : 0 < 1 + δ := by linarith
  have hev_lam : ∀ᶠ p : ℕ in Filter.atTop, lam ^ ((1 : ℝ) / (p : ℝ)) ≤ 1 + δ :=
    ((tendsto_const_rpow_one_div_nat hlam).eventually
      (gt_mem_nhds (by linarith : (1 : ℝ) < 1 + δ))).mono fun _ hp ↦ hp.le
  have hle : ∀ᶠ p : ℕ in Filter.atTop,
      ‖intervalPowerMoment (fun t ↦ f (affineIntervalMap a b c d t)) c d p‖ ^ ((1 : ℝ) / (p : ℝ)) ≤
        (1 + δ) * (‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ))) := by
    filter_upwards [hev_lam] with p hp
    rw [intervalPowerMoment_comp_affineIntervalMap f hab hcd p, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hlam.le, Real.mul_rpow hlam.le (norm_nonneg _)]
    exact mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨M, hM⟩ := isBoundedUnder_le_root_intervalPowerMoment hf_uIcc
  have hbdd_mul : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun p : ℕ ↦ (1 + δ) * (‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ)))) := by
    refine ⟨(1 + δ) * M, ?_⟩; simp only [Filter.eventually_map] at hM ⊢
    filter_upwards [hM] with p hp using mul_le_mul_of_nonneg_left hp h1δ.le
  have hls : asympMomentGrowth (fun t ↦ f (affineIntervalMap a b c d t)) c d ≤
      (1 + δ) * asympMomentGrowth f a b :=
    (Filter.limsup_le_limsup hle
      (isCoboundedUnder_le_root_intervalPowerMoment _ c d) hbdd_mul).trans_eq
      (limsup_const_mul_of_pos h1δ (fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) ⟨M, hM⟩)
  have hδM : δ * asympMomentGrowth f a b < ε := by
    dsimp [δ]; rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; linarith
  linarith

/-- Affine invariance of `PaperLib.MeasureTheory.asympMomentGrowth` for continuous `f`
(`a < b`, `c < d`). -/
theorem asympMomentGrowth_comp_affineIntervalMap {f : ℝ → ℂ} {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (hf : ContinuousOn f (Set.Icc a b)) :
    asympMomentGrowth (fun t ↦ f (affineIntervalMap a b c d t)) c d = asympMomentGrowth f a b := by
  refine le_antisymm (asympMomentGrowth_comp_affineIntervalMap_le hab hcd hf) ?_
  have hcont : ContinuousOn (fun t ↦ f (affineIntervalMap a b c d t)) (Set.Icc c d) :=
    hf.comp ((continuous_const.add
      (continuous_const.mul (continuous_id.sub continuous_const))).continuousOn)
      fun _ ht ↦ affineIntervalMap_mem_Icc hab hcd ht
  simpa only [affineIntervalMap_comp_affineIntervalMap hab.ne hcd.ne] using
    asympMomentGrowth_comp_affineIntervalMap_le hcd hab hcont

/-- Affine invariance of the supremum norm on $[a, b]$ under
`PaperLib.MeasureTheory.affineIntervalMap`. -/
theorem sSup_norm_comp_affineIntervalMap (f : ℝ → ℂ) {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    sSup ((fun t : ℝ ↦ ‖f (affineIntervalMap a b c d t)‖) '' Set.Icc c d) =
      sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc a b) := by
  rw [← Set.image_image (fun x : ℝ ↦ ‖f x‖) (affineIntervalMap a b c d),
    image_affineIntervalMap_Icc hab hcd]

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

open _root_.Polynomial PaperLib.MeasureTheory

/-- The affine-linear reparametrization polynomial
$L_{a, b, c, d}(X) = a + \frac{b - a}{d - c}(X - c)$ transporting $[c, d]$ onto $[a, b]$. -/
def affineIntervalPoly (a b c d : ℝ) : ℂ[X] :=
  C (a : ℂ) + C (((b - a) / (d - c) : ℝ) : ℂ) * (X - C (c : ℂ))

theorem affineIntervalPoly_def (a b c d : ℝ) :
    affineIntervalPoly a b c d =
      C (a : ℂ) + C (((b - a) / (d - c) : ℝ) : ℂ) * (X - C (c : ℂ)) := by rfl

@[simp, grind =] theorem eval_affineIntervalPoly (a b c d : ℝ) (z : ℂ) :
    (affineIntervalPoly a b c d).eval z =
      (a : ℂ) + (((b - a) / (d - c) : ℝ) : ℂ) * (z - (c : ℂ)) := by simp [affineIntervalPoly]

/-- Real-argument evaluation of `PaperLib.Polynomial.affineIntervalPoly` as a coerced real affine
value. -/
theorem eval_affineIntervalPoly_ofReal (a b c d x : ℝ) :
    (affineIntervalPoly a b c d).eval (x : ℂ) =
      ((a + (b - a) / (d - c) * (x - c) : ℝ) : ℂ) := by simp [affineIntervalPoly]

/-- Two-sided composition inverse law for `PaperLib.Polynomial.affineIntervalPoly`. -/
theorem affineIntervalPoly_comp_affineIntervalPoly {a b c d : ℝ} (hab : a ≠ b) (hcd : c ≠ d) :
    (affineIntervalPoly a b c d).comp (affineIntervalPoly c d a b) = X := by
  have hba : (b : ℂ) - (a : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hab.symm)
  have hdc : (d : ℂ) - (c : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hcd.symm)
  apply _root_.Polynomial.funext; intro z
  rw [eval_comp, eval_affineIntervalPoly, eval_affineIntervalPoly, eval_X]
  push_cast; field_simp [hba, hdc]; ring

/-- For $a < b$ and $c < d$, `PaperLib.Polynomial.affineIntervalPoly a b c d` has degree $1$. -/
theorem natDegree_affineIntervalPoly {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    (affineIntervalPoly a b c d).natDegree = 1 := by
  have hslope : (((b - a) / (d - c) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (div_pos (sub_pos.mpr hab) (sub_pos.mpr hcd)).ne'
  have hrew : affineIntervalPoly a b c d = C (((b - a) / (d - c) : ℝ) : ℂ) * X +
      C ((a : ℂ) - (((b - a) / (d - c) : ℝ) : ℂ) * (c : ℂ)) := by
    simp only [affineIntervalPoly, map_sub, map_mul]; ring
  rw [hrew, natDegree_add_C, natDegree_C_mul_X _ hslope]

/-- Composing with `PaperLib.Polynomial.affineIntervalPoly` preserves nonvanishing
($a < b$, $c < d$). -/
theorem comp_affineIntervalPoly_ne_zero_iff (P : ℂ[X]) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) : P.comp (affineIntervalPoly a b c d) ≠ 0 ↔ P ≠ 0 := by
  refine not_iff_not.mpr ⟨fun h0 ↦ ?_, fun h0 ↦ by rw [h0, zero_comp]⟩
  calc P = P.comp ((affineIntervalPoly a b c d).comp (affineIntervalPoly c d a b)) := by
        rw [affineIntervalPoly_comp_affineIntervalPoly hab.ne hcd.ne, comp_X]
    _ = (P.comp (affineIntervalPoly a b c d)).comp (affineIntervalPoly c d a b) :=
        (comp_assoc _ _ _).symm
    _ = 0 := by rw [h0, zero_comp]

/-- Composing with `PaperLib.Polynomial.affineIntervalPoly` preserves `natDegree`
($a < b$, $c < d$). -/
theorem natDegree_comp_affineIntervalPoly (P : ℂ[X]) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    (P.comp (affineIntervalPoly a b c d)).natDegree = P.natDegree := by
  rw [natDegree_comp, natDegree_affineIntervalPoly hab hcd, mul_one]

/-- Affine change-of-variables formula for polynomial interval moments (`a < b`, `c < d`). -/
theorem intervalMoment_comp_affineIntervalPoly (P : ℂ[X]) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) (p : ℕ) :
    intervalMoment (P.comp (affineIntervalPoly a b c d)) c d p =
      (((d - c) / (b - a) : ℝ) : ℂ) * intervalMoment P a b p := by
  have heval : (fun t : ℝ ↦ (P.comp (affineIntervalPoly a b c d)).eval (t : ℂ)) =
      fun t : ℝ ↦ P.eval ((affineIntervalMap a b c d t : ℝ) : ℂ) := by
    ext t; rw [eval_comp, eval_affineIntervalPoly_ofReal]; rfl
  rw [intervalMoment, heval, intervalMoment]
  exact intervalPowerMoment_comp_affineIntervalMap (fun x : ℝ ↦ P.eval (x : ℂ)) hab hcd p

/-- Affine invariance of `PaperLib.Polynomial.asympMomentGrowth` (`a < b`, `c < d`). -/
theorem asympMomentGrowth_comp_affineIntervalPoly (P : ℂ[X]) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    asympMomentGrowth (P.comp (affineIntervalPoly a b c d)) c d = asympMomentGrowth P a b := by
  have heval : (fun t : ℝ ↦ (P.comp (affineIntervalPoly a b c d)).eval (t : ℂ)) =
      fun t : ℝ ↦ P.eval ((affineIntervalMap a b c d t : ℝ) : ℂ) := by
    ext t; rw [eval_comp, eval_affineIntervalPoly_ofReal]; rfl
  rw [asympMomentGrowth, heval, asympMomentGrowth]
  exact @PaperLib.MeasureTheory.asympMomentGrowth_comp_affineIntervalMap
    (fun x : ℝ ↦ P.eval (x : ℂ)) a b c d hab hcd
    (P.continuous.comp Complex.continuous_ofReal).continuousOn

/-- Affine invariance of `PaperLib.Polynomial.intervalSupNorm` (`a < b`, `c < d`). -/
theorem intervalSupNorm_comp_affineIntervalPoly (P : ℂ[X]) {a b c d : ℝ}
    (hab : a < b) (hcd : c < d) :
    intervalSupNorm (P.comp (affineIntervalPoly a b c d)) c d = intervalSupNorm P a b := by
  have heval : (fun t : ℝ ↦ ‖(P.comp (affineIntervalPoly a b c d)).eval (t : ℂ)‖) =
      fun t : ℝ ↦ ‖P.eval ((affineIntervalMap a b c d t : ℝ) : ℂ)‖ := by
    ext t; rw [eval_comp, eval_affineIntervalPoly_ofReal]; rfl
  rw [intervalSupNorm, heval, intervalSupNorm]
  exact sSup_norm_comp_affineIntervalMap (fun x : ℝ ↦ P.eval (x : ℂ)) hab hcd

@[simp, grind =] theorem affineIntervalPoly_neg_one_one_zero_one :
    affineIntervalPoly (-1) 1 0 1 = 2 * X - 1 := by
  apply _root_.Polynomial.funext; intro z; rw [eval_affineIntervalPoly]; norm_num; ring

/-- Moment rescaling between $[0, 1]$ and $[-1, 1]$ via $P(2X - 1)$. -/
theorem intervalMoment_comp_two_mul_X_sub_one (P : ℂ[X]) (p : ℕ) :
    intervalMoment (P.comp (2 * X - 1)) 0 1 p = (2⁻¹ : ℂ) * intervalMoment P (-1) 1 p := by
  rw [← affineIntervalPoly_neg_one_one_zero_one,
    intervalMoment_comp_affineIntervalPoly P (by norm_num) (by norm_num) p]; norm_num

/-- Asymptotic root-moment growth equivalence between $[0, 1]$ and $[-1, 1]$ via $P(2X - 1)$. -/
theorem asympMomentGrowth_comp_two_mul_X_sub_one (P : ℂ[X]) :
    asympMomentGrowth (P.comp (2 * X - 1)) 0 1 = asympMomentGrowth P (-1) 1 := by
  rw [← affineIntervalPoly_neg_one_one_zero_one]
  exact asympMomentGrowth_comp_affineIntervalPoly P (by norm_num) (by norm_num)

/-- Interval uniform norm equivalence between $[0, 1]$ and $[-1, 1]$ via $P(2X - 1)$. -/
theorem intervalSupNorm_comp_two_mul_X_sub_one (P : ℂ[X]) :
    intervalSupNorm (P.comp (2 * X - 1)) 0 1 = intervalSupNorm P (-1) 1 := by
  rw [← affineIntervalPoly_neg_one_one_zero_one]
  exact intervalSupNorm_comp_affineIntervalPoly P (by norm_num) (by norm_num)

end PaperLib.Polynomial

/-! ### 5. Müger–Tuset Real-Coefficient Theorem -/

namespace PaperLib.MeasureTheory

open _root_.MeasureTheory

/-- **Müger–Tuset real-valued moment growth theorem**: for any continuous `f : ℝ → ℂ` on $[a, b]$
($a < b$) taking real values on $[a, b]$, $\Gamma(f; a, b) = \sup_{x \in [a, b]} |f(x)|$. -/
theorem asympMomentGrowth_eq_sSup_norm_of_im_eq_zero {f : ℝ → ℂ} {a b : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (hreal : ∀ x ∈ Set.Icc a b, (f x).im = 0) :
    asympMomentGrowth f a b = sSup ((fun x : ℝ ↦ ‖f x‖) '' Set.Icc a b) := by
  have hf_uIcc : ContinuousOn f (Set.uIcc a b) := by rwa [Set.uIcc_of_le hab.le]
  have hbdd := isBoundedUnder_le_root_intervalPowerMoment hf_uIcc
  refine le_antisymm (asympMomentGrowth_le_sSup_norm hab.le hf) ?_
  by_contra! hlt
  obtain ⟨r, hLr, hr⟩ := exists_between hlt
  have hr0 : 0 < r := (asympMomentGrowth_nonneg hbdd).trans_lt hLr
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hrx₀⟩ :=
    exists_lt_of_lt_csSup ((Set.nonempty_Icc.mpr hab.le).image _) hr
  rcases Set.mem_Icc.mp hx₀ with ⟨hx₀a, hx₀b⟩
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousWithinAt_iff.mp (hf.norm x₀ hx₀) (‖f x₀‖ - r) (by linarith)
  let u : ℝ := max a (x₀ - δ / 2); let v : ℝ := min b (x₀ + δ / 2)
  have huv : u < v := by
    simp only [u, v, max_lt_iff, lt_min_iff]
    exact ⟨⟨hab, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hau : a ≤ u := le_max_left _ _; have hvb : v ≤ b := min_le_left _ _
  have hsub_ge : ∀ x ∈ Set.Icc u v, r ≤ ‖f x‖ := by
    intro x hx; rcases Set.mem_Icc.mp hx with ⟨hux, hxv⟩
    have hu2 : x₀ - δ / 2 ≤ u := le_max_right _ _; have hv2 : v ≤ x₀ + δ / 2 := min_le_right _ _
    have hdist : dist x x₀ < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    have hclose := hδ (Set.mem_Icc.mpr ⟨hau.trans hux, hxv.trans hvb⟩) hdist
    rw [Real.dist_eq] at hclose; linarith [abs_sub_le_iff.mp hclose.le]
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have heven_bound : ∀ k : ℕ, (v - u) * r ^ (2 * k) ≤ ‖intervalPowerMoment f a b (2 * k)‖ := by
    intro k; let g : ℝ → ℝ := fun x ↦ ‖f x‖ ^ (2 * k)
    have hg_cont : ContinuousOn g (Set.Icc a b) := hf.norm.pow (2 * k)
    have hg_nonneg : ∀ x, 0 ≤ g x := fun x ↦ pow_nonneg (norm_nonneg _) _
    have heq_int : intervalPowerMoment f a b (2 * k) = ((∫ x in a..b, g x : ℝ) : ℂ) := by
      rw [intervalPowerMoment, ← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr ?_; rw [Set.uIcc_of_le hab.le]; intro x hx
      have hfx : f x = ((f x).re : ℂ) := Complex.ext rfl (hreal x hx)
      have hnormx : ‖f x‖ = |(f x).re| := by
        conv_lhs => rw [hfx]
        rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [g, hnormx]; conv_lhs => rw [hfx]
      rw [← Complex.ofReal_pow, pow_mul, pow_mul, sq_abs]
    have hint_au : IntervalIntegrable g volume a u :=
      (hg_cont.mono (Set.Icc_subset_Icc_right (huv.le.trans hvb))).intervalIntegrable_of_Icc hau
    have hint_uv : IntervalIntegrable g volume u v :=
      (hg_cont.mono (Set.Icc_subset_Icc hau hvb)).intervalIntegrable_of_Icc huv.le
    have hint_vb : IntervalIntegrable g volume v b :=
      (hg_cont.mono (Set.Icc_subset_Icc_left (hau.trans huv.le))).intervalIntegrable_of_Icc hvb
    have hsplit : ∫ x in a..b, g x =
        (∫ x in a..u, g x) + (∫ x in u..v, g x) + (∫ x in v..b, g x) := by
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint_au.trans hint_uv) hint_vb,
        ← intervalIntegral.integral_add_adjacent_intervals hint_au hint_uv]
    have hau_nn : 0 ≤ ∫ x in a..u, g x :=
      intervalIntegral.integral_nonneg hau fun x _ ↦ hg_nonneg x
    have hvb_nn : 0 ≤ ∫ x in v..b, g x :=
      intervalIntegral.integral_nonneg hvb fun x _ ↦ hg_nonneg x
    have huv_ge : (v - u) * r ^ (2 * k) ≤ ∫ x in u..v, g x := by
      have hconst : (v - u) * r ^ (2 * k) = ∫ _ in u..v, r ^ (2 * k) := by simp [smul_eq_mul]
      rw [hconst]; exact intervalIntegral.integral_mono_on huv.le intervalIntegrable_const hint_uv
        fun x hx ↦ pow_le_pow_left₀ hr0.le (hsub_ge x hx) (2 * k)
    have htot : (v - u) * r ^ (2 * k) ≤ ∫ x in a..b, g x := by linarith
    rw [heq_int, Complex.norm_real,
      Real.norm_of_nonneg ((mul_nonneg hvu_pos.le (pow_nonneg hr0.le _)).trans htot)]; exact htot
  let low : ℕ → ℝ := fun p ↦ (v - u) ^ ((1 : ℝ) / (p : ℝ)) * r
  have hlow_tend : Filter.Tendsto low Filter.atTop (nhds r) := by
    simpa only [low, one_mul] using (tendsto_const_rpow_one_div_nat hvu_pos).mul_const r
  have hfreq : ∃ᶠ p : ℕ in Filter.atTop,
      low p ≤ ‖intervalPowerMoment f a b p‖ ^ ((1 : ℝ) / (p : ℝ)) := by
    rw [Filter.frequently_atTop]; intro N; refine ⟨2 * (N + 1), by omega, ?_⟩
    exact (by dsimp [low]; rw [Real.mul_rpow hvu_pos.le (pow_nonneg hr0.le _),
      rpow_pow_one_div_nat hr0.le (by omega)] :
      low (2 * (N + 1)) =
        ((v - u) * r ^ (2 * (N + 1))) ^ ((1 : ℝ) / ((2 * (N + 1) : ℕ) : ℝ))).trans_le
      (Real.rpow_le_rpow (mul_nonneg hvu_pos.le (pow_nonneg hr0.le _))
        (heven_bound (N + 1)) (by positivity))
  exact hLr.not_ge (hlow_tend.liminf_eq.symm.trans_le
    (Filter.liminf_le_limsup_of_frequently_le hfreq hlow_tend.isBoundedUnder_ge hbdd))

end PaperLib.MeasureTheory

namespace PaperLib.Polynomial

open _root_.Polynomial PaperLib.MeasureTheory _root_.MeasureTheory

/-- **Müger–Tuset theorem (real-on-interval form)**: if $a < b$ and $P(x) \in \mathbb{R}$ for all
$x \in [a, b]$, then $\Gamma(P; a, b) = \|P\|_{L^\infty([a, b])}$. -/
theorem asympMomentGrowth_eq_intervalSupNorm_of_im_eval_eq_zero {P : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hreal : ∀ x ∈ Set.Icc a b, (P.eval (x : ℂ)).im = 0) :
    asympMomentGrowth P a b = intervalSupNorm P a b :=
  asympMomentGrowth_eq_sSup_norm_of_im_eq_zero hab
    (P.continuous.comp Complex.continuous_ofReal).continuousOn hreal

/-- **Müger–Tuset theorem (real-coefficient form)**: for $a < b$ and real coefficients,
$\Gamma(P; a, b) = \|P\|_{L^\infty([a, b])}$. -/
theorem asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero {P : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hcoeff : ∀ n : ℕ, (P.coeff n).im = 0) :
    asympMomentGrowth P a b = intervalSupNorm P a b := by
  refine asympMomentGrowth_eq_intervalSupNorm_of_im_eval_eq_zero hab fun x _ ↦ ?_
  rw [eval_eq_sum_range, Complex.im_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hci : P.coeff i = ((P.coeff i).re : ℂ) := Complex.ext rfl (hcoeff i)
  rw [hci, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_im]

/-- Real-polynomial uniform norm formula for `Q.map (algebraMap ℝ ℂ)` on $[a, b]$. -/
theorem intervalSupNorm_map_ofReal (Q : ℝ[X]) (a b : ℝ) :
    intervalSupNorm (Q.map (algebraMap ℝ ℂ)) a b =
      sSup ((fun x : ℝ ↦ |Q.eval x|) '' Set.Icc a b) := by
  have heval (x : ℝ) : ‖(Q.map (algebraMap ℝ ℂ)).eval (x : ℂ)‖ = |Q.eval x| := by
    have hx : (x : ℂ) = algebraMap ℝ ℂ x := by
      rw [Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
    rw [hx, eval_map, eval₂_at_apply, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
  simp_rw [intervalSupNorm, heval]

/-- **Müger–Tuset theorem for `ℝ[X]`**: for any `Q : ℝ[X]` and $a < b$,
`asympMomentGrowth (Q.map (algebraMap ℝ ℂ)) a b = intervalSupNorm (Q.map (algebraMap ℝ ℂ)) a b`. -/
theorem asympMomentGrowth_map_ofReal (Q : ℝ[X]) {a b : ℝ} (hab : a < b) :
    asympMomentGrowth (Q.map (algebraMap ℝ ℂ)) a b =
      intervalSupNorm (Q.map (algebraMap ℝ ℂ)) a b := by
  refine asympMomentGrowth_eq_intervalSupNorm_of_coeff_im_eq_zero hab fun n ↦ ?_
  rw [coeff_map, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one, Complex.ofReal_im]

/-! ### 6. Critical-and-Endpoint Value Set -/

/-- Critical values $\{P(z) : P'(z) = 0\}$ together with the endpoint values $P(a)$ and $P(b)$. -/
def criticalEndpointValues (P : ℂ[X]) (a b : ℝ) : Set ℂ :=
  {s : ℂ | (∃ z : ℂ, P.derivative.eval z = 0 ∧ P.eval z = s) ∨
    s = P.eval (a : ℂ) ∨ s = P.eval (b : ℂ)}

theorem criticalEndpointValues_def (P : ℂ[X]) (a b : ℝ) :
    criticalEndpointValues P a b =
      {s : ℂ | (∃ z : ℂ, P.derivative.eval z = 0 ∧ P.eval z = s) ∨
        s = P.eval (a : ℂ) ∨ s = P.eval (b : ℂ)} := by rfl

@[simp, grind =] theorem mem_criticalEndpointValues {P : ℂ[X]} {a b : ℝ} {s : ℂ} :
    s ∈ criticalEndpointValues P a b ↔
      (∃ z : ℂ, P.derivative.eval z = 0 ∧ P.eval z = s) ∨
        s = P.eval (a : ℂ) ∨ s = P.eval (b : ℂ) := Iff.rfl

/-- The left endpoint value $P(a)$ belongs to
`PaperLib.Polynomial.criticalEndpointValues P a b`. -/
theorem eval_left_mem_criticalEndpointValues (P : ℂ[X]) (a b : ℝ) :
    P.eval (a : ℂ) ∈ criticalEndpointValues P a b := Or.inr (Or.inl rfl)

/-- The right endpoint value $P(b)$ belongs to
`PaperLib.Polynomial.criticalEndpointValues P a b`. -/
theorem eval_right_mem_criticalEndpointValues (P : ℂ[X]) (a b : ℝ) :
    P.eval (b : ℂ) ∈ criticalEndpointValues P a b := Or.inr (Or.inr rfl)

/-- `PaperLib.Polynomial.criticalEndpointValues` equals `P.criticalValues ℂ ∪ {P(a), P(b)}`. -/
theorem criticalEndpointValues_eq_union (P : ℂ[X]) (a b : ℝ) :
    criticalEndpointValues P a b = P.criticalValues ℂ ∪ {P.eval (a : ℂ), P.eval (b : ℂ)} := by
  by_cases hp : P.derivative = 0
  · have hdeg : P.natDegree = 0 := by by_contra hne; exact derivative_ne_zero.mpr hne hp
    rw [eq_C_of_natDegree_eq_zero hdeg]; ext s; simp [eq_comm]
  · ext s; simp only [mem_criticalEndpointValues, Set.mem_union, mem_criticalValues_self_iff hp,
      IsRoot.def, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- The critical-and-endpoint value set `PaperLib.Polynomial.criticalEndpointValues P a b` is
finite. -/
theorem criticalEndpointValues_finite (P : ℂ[X]) (a b : ℝ) :
    (criticalEndpointValues P a b).Finite :=
  (criticalEndpointValues_eq_union P a b).symm ▸
    P.criticalValues_finite.union ((Set.finite_singleton _).insert _)

/-- The critical-and-endpoint value set `PaperLib.Polynomial.criticalEndpointValues P a b` is
nonempty. -/
theorem criticalEndpointValues_nonempty (P : ℂ[X]) (a b : ℝ) :
    (criticalEndpointValues P a b).Nonempty :=
  ⟨P.eval (a : ℂ), eval_left_mem_criticalEndpointValues P a b⟩

/-- Maximum-modulus attainment on `PaperLib.Polynomial.criticalEndpointValues P a b`. -/
theorem isGreatest_sSup_norm_criticalEndpointValues (P : ℂ[X]) (a b : ℝ) :
    IsGreatest (norm '' criticalEndpointValues P a b)
      (sSup (norm '' criticalEndpointValues P a b)) := by
  have hfin := (criticalEndpointValues_finite P a b).image norm
  exact ⟨hfin.isCompact.sSup_mem ((criticalEndpointValues_nonempty P a b).image norm),
    fun _ hx ↦ le_csSup hfin.bddAbove hx⟩

/-- Every element of `PaperLib.Polynomial.criticalEndpointValues P a b` has norm bounded by its
supremum norm. -/
theorem norm_mem_le_sSup_criticalEndpointValues {P : ℂ[X]} {a b : ℝ} {s : ℂ}
    (hs : s ∈ criticalEndpointValues P a b) :
    ‖s‖ ≤ sSup (norm '' criticalEndpointValues P a b) :=
  (isGreatest_sSup_norm_criticalEndpointValues P a b).2 (Set.mem_image_of_mem norm hs)

/-- For $\deg P \le 1$, `PaperLib.Polynomial.criticalEndpointValues P a b` consists only of the
endpoint values. -/
theorem criticalEndpointValues_of_natDegree_le_one {P : ℂ[X]} (hP : P.natDegree ≤ 1) (a b : ℝ) :
    criticalEndpointValues P a b = {P.eval (a : ℂ), P.eval (b : ℂ)} := by
  rw [criticalEndpointValues_eq_union, criticalValues_eq_empty_of_natDegree_le_one hP,
    Set.empty_union]

/-! ### 7. Exact Formula for Polynomials of Degree at Most One -/

/-- Explicit interval moment formula for $c X + d$ ($c \ne 0$) on $[a, b]$. -/
theorem intervalMoment_C_mul_X_add_C {c : ℂ} (hc : c ≠ 0) (d : ℂ) (a b : ℝ) (p : ℕ) :
    intervalMoment (C c * X + C d) a b p =
      ((c * (b : ℂ) + d) ^ (p + 1) - (c * (a : ℂ) + d) ^ (p + 1)) /
        (c * ((p + 1 : ℕ) : ℂ)) := by
  have hp1 : ((p + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero p)
  let Q : ℂ[X] := C ((c * ((p + 1 : ℕ) : ℂ))⁻¹) * (C c * X + C d) ^ (p + 1)
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ Q.eval (t : ℂ)) ((c * (x : ℂ) + d) ^ p) x := by
    intro x _
    refine ((Q.hasDerivAt (x : ℂ)).comp_ofReal).congr_deriv ?_
    simp only [Q, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow,
      derivative_add, derivative_X, mul_one, add_zero, eval_mul, eval_C, eval_pow, eval_add,
      eval_X, Nat.add_sub_cancel]
    field_simp [hc, hp1]
  have hint : IntervalIntegrable (fun x : ℝ ↦ (c * (x : ℂ) + d) ^ p) volume a b :=
    (((continuous_const.mul Complex.continuous_ofReal).add
      continuous_const).pow p).intervalIntegrable a b
  have heval : (fun x : ℝ ↦ (C c * X + C d).eval (x : ℂ) ^ p) =
      fun x : ℝ ↦ (c * (x : ℂ) + d) ^ p := by ext x; simp
  rw [intervalMoment_eq_integral, heval, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [Q, eval_mul, eval_C, eval_pow, eval_add, eval_X]; field_simp [hc, hp1]

/-- For $\deg P \le 1$ and $a ≤ b$, $\|P\|_{L^\infty([a, b])} = \max(|P(a)|, |P(b)|)$. -/
theorem intervalSupNorm_eq_max_of_natDegree_le_one {P : ℂ[X]} {a b : ℝ}
    (hab : a ≤ b) (hP : P.natDegree ≤ 1) :
    intervalSupNorm P a b = max ‖P.eval (a : ℂ)‖ ‖P.eval (b : ℂ)‖ := by
  refine le_antisymm ?_ (max_le (norm_eval_le_intervalSupNorm P (Set.left_mem_Icc.mpr hab))
    (norm_eval_le_intervalSupNorm P (Set.right_mem_Icc.mpr hab)))
  rw [intervalSupNorm_le_iff _ hab]; intro x hx
  rcases Set.mem_Icc.mp hx with ⟨hax, hxb⟩
  rcases hab.eq_or_lt with rfl | hlt
  · obtain rfl : x = a := le_antisymm hxb hax; exact le_max_left _ _
  · let t : ℝ := (x - a) / (b - a)
    have ht0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr hlt.le)
    have ht1 : 0 ≤ 1 - t := by
      have hrew : 1 - t = (b - x) / (b - a) := by
        dsimp [t]; rw [one_sub_div (sub_pos.mpr hlt).ne']; ring
      rw [hrew]; exact div_nonneg (sub_nonneg.mpr hxb) (sub_nonneg.mpr hlt.le)
    have hconv : (x : ℂ) = ((1 - t : ℝ) : ℂ) * (a : ℂ) + (t : ℂ) * (b : ℂ) := by
      have hba : (b : ℂ) - (a : ℂ) ≠ 0 := sub_ne_zero.mpr (Complex.ofReal_injective.ne hlt.ne')
      dsimp [t]; push_cast; field_simp [hba]; ring
    have haff : P.eval (x : ℂ) =
        ((1 - t : ℝ) : ℂ) * P.eval (a : ℂ) + (t : ℂ) * P.eval (b : ℂ) := by
      conv_lhs => rw [eq_X_add_C_of_natDegree_le_one hP]
      conv_rhs => rw [eq_X_add_C_of_natDegree_le_one hP]
      simp only [eval_add, eval_mul, eval_C, eval_X, hconv]; push_cast; ring
    rw [haff]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg ht1, Real.norm_of_nonneg ht0]
    exact (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ht1)
      (mul_le_mul_of_nonneg_left (le_max_right _ _) ht0)).trans_eq (by ring)

private lemma frequently_norm_pow_sub_pow_ge_of_lt {w₁ w₂ : ℂ} (hlt : ‖w₁‖ < ‖w₂‖) :
    ∃ δ > 0, ∃ᶠ p : ℕ in Filter.atTop,
      δ * (max ‖w₁‖ ‖w₂‖) ^ (p + 1) ≤ ‖w₂ ^ (p + 1) - w₁ ^ (p + 1)‖ := by
  have hw₂ : 0 < ‖w₂‖ := (norm_nonneg w₁).trans_lt hlt
  have htend := tendsto_pow_atTop_nhds_zero_of_lt_one
    (div_nonneg (norm_nonneg _) hw₂.le) ((div_lt_one hw₂).mpr hlt)
  have hev : ∀ᶠ p : ℕ in Filter.atTop, (‖w₁‖ / ‖w₂‖) ^ (p + 1) ≤ 1 / 2 :=
    ((htend.comp (Filter.tendsto_add_atTop_nat 1)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ hp ↦ hp.le
  refine ⟨1 / 2, by norm_num, hev.frequently.mono fun p hp ↦ ?_⟩
  rw [max_eq_right hlt.le]
  have h1 : ‖w₁‖ ^ (p + 1) ≤ (1 / 2) * ‖w₂‖ ^ (p + 1) := by
    rwa [div_pow, div_le_iff₀ (pow_pos hw₂ _)] at hp
  linarith [show ‖w₂‖ ^ (p + 1) - ‖w₁‖ ^ (p + 1) ≤ ‖w₂ ^ (p + 1) - w₁ ^ (p + 1)‖ by
    simpa only [norm_pow] using norm_sub_norm_le (w₂ ^ (p + 1)) (w₁ ^ (p + 1))]

private lemma frequently_norm_pow_sub_pow_ge {w₁ w₂ : ℂ} (hne : w₁ ≠ w₂) :
    ∃ δ > 0, ∃ᶠ p : ℕ in Filter.atTop,
      δ * (max ‖w₁‖ ‖w₂‖) ^ (p + 1) ≤ ‖w₂ ^ (p + 1) - w₁ ^ (p + 1)‖ := by
  rcases lt_trichotomy ‖w₁‖ ‖w₂‖ with hlt | heq | hgt
  · exact frequently_norm_pow_sub_pow_ge_of_lt hlt
  · have hw₁_ne : w₁ ≠ 0 := fun h0 ↦ by
      rw [h0, norm_zero, eq_comm, norm_eq_zero] at heq; exact hne (h0.trans heq.symm)
    let u : ℂ := w₂ / w₁
    have hu_norm : ‖u‖ = 1 := by simp [u, ← heq, (norm_pos_iff.mpr hw₁_ne).ne']
    have hu_ne : u ≠ 1 := fun hu1 ↦ hne ((div_eq_one_iff_eq hw₁_ne).mp hu1).symm
    refine ⟨‖u - 1‖ / 2, half_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)), ?_⟩
    rw [Filter.frequently_atTop]; intro N
    have hsum : ‖u - 1‖ ≤ ‖u ^ (N + 2) - 1‖ + ‖u ^ (N + 1) - 1‖ := by
      calc ‖u - 1‖ = ‖(u ^ (N + 2) - 1) - u * (u ^ (N + 1) - 1)‖ := by congr 1; ring
        _ ≤ ‖u ^ (N + 2) - 1‖ + ‖u ^ (N + 1) - 1‖ := by
          simpa [norm_mul, hu_norm] using norm_sub_le (u ^ (N + 2) - 1) (u * (u ^ (N + 1) - 1))
    have hor : ‖u - 1‖ / 2 ≤ ‖u ^ (N + 1) - 1‖ ∨ ‖u - 1‖ / 2 ≤ ‖u ^ (N + 2) - 1‖ := by
      by_contra! hboth; linarith
    have hfactor (m : ℕ) :
        ‖w₂ ^ (m + 1) - w₁ ^ (m + 1)‖ = ‖u ^ (m + 1) - 1‖ * (max ‖w₁‖ ‖w₂‖) ^ (m + 1) := by
      have halg : w₂ ^ (m + 1) - w₁ ^ (m + 1) = (u ^ (m + 1) - 1) * w₁ ^ (m + 1) := by
        rw [(div_mul_cancel₀ w₂ hw₁_ne).symm, mul_pow]; ring
      rw [halg, norm_mul, norm_pow, ← heq, max_self]
    rcases hor with h1 | h2
    · exact ⟨N, le_rfl, (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (hfactor N).symm⟩
    · exact ⟨N + 1, Nat.le_succ N,
        (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq (hfactor (N + 1)).symm⟩
  · obtain ⟨δ, hδ, hfreq⟩ := frequently_norm_pow_sub_pow_ge_of_lt hgt
    exact ⟨δ, hδ, hfreq.mono fun _ hp ↦ by rwa [max_comm, norm_sub_rev] at hp⟩

/-- For $\deg P \le 1$ and $a < b$, $\Gamma(P; a, b) = \max(|P(a)|, |P(b)|)$. -/
theorem asympMomentGrowth_eq_max_of_natDegree_le_one {P : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hP : P.natDegree ≤ 1) :
    asympMomentGrowth P a b = max ‖P.eval (a : ℂ)‖ ‖P.eval (b : ℂ)‖ := by
  let c : ℂ := P.coeff 1; let d : ℂ := P.coeff 0
  have hPeq : P = C c * X + C d := eq_X_add_C_of_natDegree_le_one hP
  by_cases hc : c = 0
  · have hPC : P = C d := by rw [hPeq, hc, map_zero, zero_mul, zero_add]
    rw [hPC, asympMomentGrowth_C hab, eval_C, eval_C, max_self]
  · refine le_antisymm ((asympMomentGrowth_le_intervalSupNorm P hab.le).trans_eq
      (intervalSupNorm_eq_max_of_natDegree_le_one hab.le hP)) ?_
    let wa : ℂ := c * (a : ℂ) + d; let wb : ℂ := c * (b : ℂ) + d
    have hwa : P.eval (a : ℂ) = wa := by rw [hPeq]; simp [wa]
    have hwb : P.eval (b : ℂ) = wb := by rw [hPeq]; simp [wb]
    rw [hwa, hwb]
    have hw_ne : wa ≠ wb := fun heq ↦ by
      rcases mul_eq_zero.mp (show c * ((b : ℂ) - (a : ℂ)) = 0 by
        calc c * ((b : ℂ) - (a : ℂ)) = wb - wa := by dsimp [wa, wb]; ring
          _ = 0 := sub_eq_zero.mpr heq.symm) with hc0 | hba0
      · exact hc hc0
      · exact hab.ne' (Complex.ofReal_injective (sub_eq_zero.mp hba0))
    let R : ℝ := max ‖wa‖ ‖wb‖
    have hR_pos : 0 < R := by
      by_contra! hR0
      exact hw_ne ((norm_le_zero_iff.mp ((le_max_left _ _).trans hR0)).trans
        (norm_le_zero_iff.mp ((le_max_right _ _).trans hR0)).symm)
    obtain ⟨δ, hδ_pos, hfreq_num⟩ := frequently_norm_pow_sub_pow_ge hw_ne
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let A : ℝ := δ * R / ‖c‖
    have hA_pos : 0 < A := div_pos (mul_pos hδ_pos hR_pos) hc_pos
    let low : ℕ → ℝ := fun p ↦
      (A ^ ((1 : ℝ) / (p : ℝ)) / ((p + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (p : ℝ))) * R
    have hlow_tend : Filter.Tendsto low Filter.atTop (nhds R) := by
      have hquot : Filter.Tendsto
          (fun p : ℕ ↦ A ^ ((1 : ℝ) / (p : ℝ)) / ((p + 1 : ℕ) : ℝ) ^ ((1 : ℝ) / (p : ℝ)))
          Filter.atTop (nhds 1) := by
        have hdiv := Filter.Tendsto.div (tendsto_const_rpow_one_div_nat hA_pos)
          tendsto_add_one_rpow_one_div_nat one_ne_zero
        rw [div_one] at hdiv; exact hdiv.congr fun _ ↦ rfl
      simpa only [low, one_mul] using hquot.mul_const R
    have hfreq : ∃ᶠ p : ℕ in Filter.atTop,
        low p ≤ ‖intervalMoment P a b p‖ ^ ((1 : ℝ) / (p : ℝ)) := by
      refine (hfreq_num.and_eventually (Filter.eventually_ne_atTop 0)).mono fun p ⟨hp, hp0⟩ ↦ ?_
      have hp1_pos : 0 < ((p + 1 : ℕ) : ℝ) := by positivity
      have hmom_ge : (A / ((p + 1 : ℕ) : ℝ)) * R ^ p ≤ ‖intervalMoment P a b p‖ := by
        have hrew : (A / ((p + 1 : ℕ) : ℝ)) * R ^ p =
            (δ * R ^ (p + 1)) / (‖c‖ * ((p + 1 : ℕ) : ℝ)) := by
          dsimp [A]; rw [pow_succ]; field_simp [hc_pos.ne', hp1_pos.ne']
        rw [hPeq, intervalMoment_C_mul_X_add_C hc d a b p, norm_div, norm_mul,
          Complex.norm_natCast, hrew]
        exact div_le_div_of_nonneg_right hp (mul_nonneg hc_pos.le hp1_pos.le)
      exact (by dsimp [low]; rw [Real.mul_rpow (div_nonneg hA_pos.le hp1_pos.le)
        (pow_nonneg hR_pos.le p), Real.div_rpow hA_pos.le hp1_pos.le,
        rpow_pow_one_div_nat hR_pos.le hp0] :
        low p = ((A / ((p + 1 : ℕ) : ℝ)) * R ^ p) ^ ((1 : ℝ) / (p : ℝ))).trans_le
        (Real.rpow_le_rpow (mul_nonneg (div_nonneg hA_pos.le hp1_pos.le) (pow_nonneg hR_pos.le p))
          hmom_ge (by positivity))
    exact hlow_tend.liminf_eq.symm.trans_le
      (Filter.liminf_le_limsup_of_frequently_le hfreq hlow_tend.isBoundedUnder_ge
        (isBoundedUnder_le_root_intervalMoment P a b))

/-- For $\deg P \le 1$ and $a < b$, $\Gamma(P; a, b) = \|P\|_{L^\infty([a, b])}$. -/
theorem asympMomentGrowth_eq_intervalSupNorm_of_natDegree_le_one {P : ℂ[X]} {a b : ℝ}
    (hab : a < b) (hP : P.natDegree ≤ 1) : asympMomentGrowth P a b = intervalSupNorm P a b := by
  rw [asympMomentGrowth_eq_max_of_natDegree_le_one hab hP,
    intervalSupNorm_eq_max_of_natDegree_le_one hab.le hP]

/-- For $\deg P \le 1$ and $a < b$, $\Gamma(P; a, b) = \sup_{s \in \mathcal{S}(P; a, b)} |s|$. -/
theorem asympMomentGrowth_eq_sSup_criticalEndpointValues_of_natDegree_le_one {P : ℂ[X]}
    {a b : ℝ} (hab : a < b) (hP : P.natDegree ≤ 1) :
    asympMomentGrowth P a b = sSup (norm '' criticalEndpointValues P a b) := by
  rw [asympMomentGrowth_eq_max_of_natDegree_le_one hab hP,
    criticalEndpointValues_of_natDegree_le_one hP, Set.image_pair, sSup_pair]

end PaperLib.Polynomial
