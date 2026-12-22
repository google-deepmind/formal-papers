module

public import PaperLib.Analysis.OrthogonalPolynomials.Jacobi
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import PaperLib.Analysis.OrthogonalPolynomials.JacobiBernstein.Prufer
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Polynomial

/-!
# Chow–Gatteschi–Wong Bernstein-Type Inequality for Jacobi Polynomials

Pure-proof under standard Lean axioms of the sharp Chow–Gatteschi–Wong (1994) Bernstein-type
inequality for Jacobi
polynomials `Polynomial.jacobiPoly ℝ α β n` on `[-1 / 2, 1 / 2]²` via Liouville normal forms,
Sonin energy monotonicity, modified Prüfer coordinates, and a differential barrier comparison
against the Bessel model `√s · J_α(N s)`.

## Main declarations

* `Polynomial.sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_lt`: strict interior bound on
  `(-1 / 2, 1 / 2)² × [0, π]`.
* `Polynomial.sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le`: Chow–Gatteschi–Wong inequality
  (Gamma-ratio form) on `[-1 / 2, 1 / 2]² × [0, π]`.
* `Polynomial.sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le_choose`: generalized binomial form.
* `Polynomial.one_sub_rpow_mul_one_add_rpow_mul_abs_jacobiPoly_le`: algebraic `x ∈ [-1, 1]` form.
* `Polynomial.sin_rpow_half_mul_abs_legendre_le`,
  `Polynomial.sin_rpow_half_mul_abs_legendre_le_bernstein`: Legendre/Bernstein specializations.
* `Polynomial.jacobiPoly_bernstein_eq_neg_one_half_zero`,
  `Polynomial.jacobiPoly_bernstein_eq_one_half_zero`: boundary sharpness witnesses.

## References

* Jacob S. Christiansen, Olof Rubin, *Chebyshev polynomials related to Jacobi weights*,
  arXiv:2409.02623 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Real
open scoped Nat Topology

namespace Polynomial

open JacobiBernstein

section PruferComparison

private lemma exists_prufer_angle_pos_deriv {α c : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hc : 0 < c) {s : Set ℝ} (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hs_pos : ∀ t ∈ s, 0 < t) (hs_ev : ∀ᶠ t in 𝓝[>] 0, t ∈ s)
    {y y' F F' F'' : ℝ → ℝ}
    (hode : ∀ t ∈ s, HasDerivAt y (y' t) t ∧ HasDerivAt y' (-F t * y t) t)
    (hF : ∀ t ∈ s, HasDerivAt F (F' t) t ∧ HasDerivAt F' (F'' t) t)
    (hFpos : ∀ t ∈ s, 0 < F t) (hF'neg : ∀ t ∈ s, F' t < 0)
    (hκ'neg : ∀ t ∈ s,
      (-F'' t * F t + (3 / 2 : ℝ) * F' t ^ 2) / (F t ^ 2 * Real.sqrt (F t)) < 0)
    (hev_pos : ∀ᶠ t in 𝓝[>] 0, 0 < y t ∧ 0 < y' t ∧ 0 < Real.sqrt (F t))
    (hφ_lim : Tendsto (fun t ↦ (Real.arctan (Real.sqrt (F t) * y t / y' t) -
        Real.arctan (Real.sqrt (1 / 4 - α ^ 2) / (α + 1 / 2))) / t ^ 2)
      (𝓝[>] 0) (𝓝 (3 * c / (4 * Real.sqrt (1 / 4 - α ^ 2) * (α + 1))))) :
    let A : ℝ := 1 / 4 - α ^ 2
    let φ₀ : ℝ := Real.arctan (Real.sqrt A / (α + 1 / 2))
    let E : ℝ → ℝ := fun t ↦ y t ^ 2 + y' t ^ 2 / F t
    let κ : ℝ → ℝ := fun t ↦ -F' t / (F t * Real.sqrt (F t))
    ∃ phi : ℝ → ℝ, (∀ t ∈ s, 0 < E t) ∧
      (∀ t ∈ s, y' t / (Real.sqrt (F t) * Real.sqrt (E t)) = Real.cos (phi t) ∧
        y t / Real.sqrt (E t) = Real.sin (phi t)) ∧
      (∀ t ∈ s, HasDerivAt phi
        (Real.sqrt (F t) * (1 - (1 / 4 : ℝ) * κ t * Real.sin (2 * phi t))) t) ∧
      (∀ t ∈ s, 0 < 1 - (1 / 4 : ℝ) * κ t * Real.sin (2 * phi t)) ∧
      Tendsto (fun t ↦ (phi t - φ₀) / t ^ 2) (𝓝[>] 0) (𝓝 (3 * c / (4 * Real.sqrt A * (α + 1)))) ∧
      Tendsto phi (𝓝[>] 0) (𝓝 φ₀) ∧ (∀ t ∈ s, φ₀ < phi t) := by
  intro A φ₀ E κ
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hE_deriv : ∀ t ∈ s, HasDerivAt E (-F' t / F t ^ 2 * y' t ^ 2) t := fun t ht ↦
    hasDerivAt_soninEnergy (hode t ht).1 (hode t ht).2 (hF t ht).1 (hFpos t ht)
  have hE_mono : MonotoneOn E s :=
    monotoneOn_of_deriv_nonneg hs_conv
      (fun t ht ↦ (hE_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hE_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have hts := interior_subset ht
        rw [(hE_deriv t hts).deriv]
        exact mul_nonneg (div_nonneg (neg_pos.mpr (hF'neg t hts)).le (sq_nonneg _)) (sq_nonneg _)
  have hE_pos : ∀ t ∈ s, 0 < E t := fun t ht ↦ by
    obtain ⟨t₁, ht₁_lt, ht₁s, hy₁, _, _⟩ :=
      ((show ∀ᶠ τ in 𝓝[>] 0, τ ∈ Ioo 0 t from Ioo_mem_nhdsGT (hs_pos t ht)).and
        (hs_ev.and hev_pos)).exists
    have hE₁ : 0 < E t₁ :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hy₁) (div_nonneg (sq_nonneg _) (hFpos t₁ ht₁s).le)
    exact hE₁.trans_le (hE_mono ht₁s ht ht₁_lt.2.le)
  let R : ℝ → ℝ := fun t ↦ Real.sqrt (E t)
  let X : ℝ → ℝ := fun t ↦ y' t / (Real.sqrt (F t) * R t)
  let Y : ℝ → ℝ := fun t ↦ y t / R t
  let spd : ℝ → ℝ := fun t ↦ Real.sqrt (F t) * (1 - (1 / 2 : ℝ) * κ t * X t * Y t)
  have hcoords : ∀ t ∈ s, HasDerivAt X (-spd t * Y t) t ∧ HasDerivAt Y (spd t * X t) t :=
    fun t ht ↦ by
      have h := hasDerivAt_prufer_coords (hode t ht).1 (hode t ht).2 (hF t ht).1
        (hFpos t ht) (hE_pos t ht)
      exact ⟨h.2.1, h.2.2⟩
  have hunit : ∀ t ∈ s, X t ^ 2 + Y t ^ 2 = 1 := fun t ht ↦ by
    dsimp only [X, Y, R]
    have hFne := (hFpos t ht).ne'; have hEne := (hE_pos t ht).ne'
    rw [div_pow, div_pow, mul_pow, sq_sqrt (hFpos t ht).le, sq_sqrt (hE_pos t ht).le]
    field_simp [hFne, hEne]; dsimp only [E]; field_simp [hFne]; ring
  have hspd_cont : ContinuousOn spd s := by
    have hFc : ContinuousOn F s := fun t ht ↦ (hF t ht).1.continuousAt.continuousWithinAt
    have hF'c : ContinuousOn F' s := fun t ht ↦ (hF t ht).2.continuousAt.continuousWithinAt
    have hXc : ContinuousOn X s := fun t ht ↦ (hcoords t ht).1.continuousAt.continuousWithinAt
    have hYc : ContinuousOn Y s := fun t ht ↦ (hcoords t ht).2.continuousAt.continuousWithinAt
    have hκc : ContinuousOn κ s := hF'c.neg.div (hFc.mul hFc.sqrt) fun t ht ↦
      mul_ne_zero (hFpos t ht).ne' (sqrt_pos.mpr (hFpos t ht)).ne'
    exact hFc.sqrt.mul (continuousOn_const.sub (((continuousOn_const.mul hκc).mul hXc).mul hYc))
  have hlim_pos : 0 < 3 * c / (4 * Real.sqrt A * (α + 1)) := by
    have : 0 < α + 1 := by linarith
    positivity
  have hev_all : ∀ᶠ t in 𝓝[>] 0, t ∈ s ∧ (0 < y t ∧ 0 < y' t ∧ 0 < Real.sqrt (F t)) ∧
      φ₀ < Real.arctan (Real.sqrt (F t) * y t / y' t) := by
    filter_upwards [self_mem_nhdsWithin, hs_ev, hev_pos,
      hφ_lim.eventually (Ioi_mem_nhds hlim_pos)] with t (ht : 0 < t) hts hp hq
    refine ⟨hts, hp, ?_⟩
    have hmul := mul_pos hq (sq_pos_of_pos ht)
    rw [div_mul_cancel₀ _ (sq_pos_of_pos ht).ne'] at hmul; linarith
  obtain ⟨ε, hε, hε_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_all
  have hIoo_sub : ∀ t ∈ Ioo 0 ε, t ∈ s ∧ (0 < y t ∧ 0 < y' t ∧ 0 < Real.sqrt (F t)) ∧
      φ₀ < Real.arctan (Real.sqrt (F t) * y t / y' t) := fun t ht ↦
    hε_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht.1]; exact ht.2, ht.1⟩
  let t₀ : ℝ := ε / 2
  have ht₀_Ioo : t₀ ∈ Ioo 0 ε := ⟨by positivity, by dsimp only [t₀]; linarith⟩
  have ht₀s : t₀ ∈ s := (hIoo_sub t₀ ht₀_Ioo).1
  let phi : ℝ → ℝ := fun t ↦ Real.arctan (Real.sqrt (F t₀) * y t₀ / y' t₀) + ∫ τ in t₀..t, spd τ
  have hphi_deriv_spd : ∀ t ∈ s, HasDerivAt phi (spd t) t := fun t ht ↦ by
    have hint : IntervalIntegrable spd MeasureTheory.volume t₀ t :=
      (hspd_cont.mono (hs_conv.ordConnected.uIcc_subset ht₀s ht)).intervalIntegrable
    exact (intervalIntegral.integral_hasDerivAt_right hint
      (hspd_cont.stronglyMeasurableAtFilter hs_open t ht)
      (hspd_cont.continuousAt (hs_open.mem_nhds ht))).const_add _
  have hphi_t₀ : phi t₀ = Real.arctan (Y t₀ / X t₀) := by
    dsimp only [phi, X, Y, R]; rw [intervalIntegral.integral_same, add_zero]
    congr 1; have ⟨_, hy'₀, hsF₀⟩ := (hIoo_sub t₀ ht₀_Ioo).2.1
    field_simp [hy'₀.ne', hsF₀.ne', (sqrt_pos.mpr (hE_pos t₀ ht₀s)).ne']
  have hinitX : X t₀ = Real.cos (phi t₀) := by
    have ⟨_, hy'₀, hsF₀⟩ := (hIoo_sub t₀ ht₀_Ioo).2.1
    have hX₀ : 0 < X t₀ := div_pos hy'₀ (mul_pos hsF₀ (sqrt_pos.mpr (hE_pos t₀ ht₀s)))
    rw [hphi_t₀, Real.cos_arctan]
    have h1 : 1 + (Y t₀ / X t₀) ^ 2 = (1 / X t₀) ^ 2 := by
      rw [div_pow, one_div_pow]; field_simp [hX₀.ne']; linarith [hunit t₀ ht₀s]
    rw [h1, Real.sqrt_sq (by positivity)]; field_simp [hX₀.ne']
  have hinitY : Y t₀ = Real.sin (phi t₀) := by
    have ⟨_, hy'₀, hsF₀⟩ := (hIoo_sub t₀ ht₀_Ioo).2.1
    have hX₀ : 0 < X t₀ := div_pos hy'₀ (mul_pos hsF₀ (sqrt_pos.mpr (hE_pos t₀ ht₀s)))
    rw [hphi_t₀, Real.sin_arctan]
    have h1 : 1 + (Y t₀ / X t₀) ^ 2 = (1 / X t₀) ^ 2 := by
      rw [div_pow, one_div_pow]; field_simp [hX₀.ne']; linarith [hunit t₀ ht₀s]
    rw [h1, Real.sqrt_sq (by positivity)]; field_simp [hX₀.ne']
  have hcs : ∀ t ∈ s, X t = Real.cos (phi t) ∧ Y t = Real.sin (phi t) :=
    prufer_cos_sin_eq_of_deriv hs_conv ht₀s hunit (fun t ht ↦ (hcoords t ht).1)
      (fun t ht ↦ (hcoords t ht).2) hphi_deriv_spd hinitX hinitY
  have hspd_eq : ∀ t ∈ s, spd t =
      Real.sqrt (F t) * (1 - (1 / 4 : ℝ) * κ t * Real.sin (2 * phi t)) := fun t ht ↦ by
    dsimp only [spd]; rw [Real.sin_two_mul, ← (hcs t ht).1, ← (hcs t ht).2]; ring
  have hphi_deriv : ∀ t ∈ s, HasDerivAt phi
      (Real.sqrt (F t) * (1 - (1 / 4 : ℝ) * κ t * Real.sin (2 * phi t))) t := fun t ht ↦ by
    rw [← hspd_eq t ht]; exact hphi_deriv_spd t ht
  have hphi_eq_atan : ∀ t ∈ Ioo 0 ε, phi t = Real.arctan (Real.sqrt (F t) * y t / y' t) := by
    let g : ℝ → ℝ := fun t ↦ Real.arctan (Y t / X t)
    have hdiff_deriv : ∀ t ∈ Ioo 0 ε, HasDerivAt (fun τ ↦ phi τ - g τ) 0 t := fun t ht ↦ by
      have hts := (hIoo_sub t ht).1; have ⟨_, hy't, hsFt⟩ := (hIoo_sub t ht).2.1
      have hXt : 0 < X t := div_pos hy't (mul_pos hsFt (sqrt_pos.mpr (hE_pos t hts)))
      have hg : HasDerivAt g (spd t) t := by
        refine (((hcoords t hts).2.div (hcoords t hts).1 hXt.ne').arctan).congr_deriv ?_
        dsimp only [Pi.div_apply]
        have h1 : 1 + (Y t / X t) ^ 2 = 1 / X t ^ 2 := by
          rw [div_pow]; field_simp [hXt.ne']; linarith [hunit t hts]
        rw [h1]; field_simp [hXt.ne']
        linear_combination spd t * (hunit t hts)
      exact ((hphi_deriv_spd t hts).sub hg).congr_deriv (sub_self _)
    have hmono : MonotoneOn (fun τ ↦ phi τ - g τ) (Ioo 0 ε) :=
      monotoneOn_of_deriv_nonneg (convex_Ioo 0 ε)
        (fun τ hτ ↦ (hdiff_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hdiff_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        fun τ hτ ↦ by rw [(hdiff_deriv τ (interior_subset hτ)).deriv]
    have hanti : AntitoneOn (fun τ ↦ phi τ - g τ) (Ioo 0 ε) :=
      antitoneOn_of_deriv_nonpos (convex_Ioo 0 ε)
        (fun τ hτ ↦ (hdiff_deriv τ hτ).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ (hdiff_deriv τ (interior_subset hτ)).differentiableAt.differentiableWithinAt)
        fun τ hτ ↦ by rw [(hdiff_deriv τ (interior_subset hτ)).deriv]
    intro t ht
    have hzero : phi t - g t = phi t₀ - g t₀ := by
      rcases le_total t t₀ with h | h
      · exact le_antisymm (hmono ht ht₀_Ioo h) (hanti ht ht₀_Ioo h)
      · exact le_antisymm (hanti ht₀_Ioo ht h) (hmono ht₀_Ioo ht h)
    have hgt : g t = Real.arctan (Real.sqrt (F t) * y t / y' t) := by
      dsimp only [g, X, Y, R]; congr 1
      have ⟨_, hy't, hsFt⟩ := (hIoo_sub t ht).2.1
      field_simp [hy't.ne', hsFt.ne', (sqrt_pos.mpr (hE_pos t (hIoo_sub t ht).1)).ne']
    rw [hphi_t₀, sub_self, sub_eq_zero] at hzero; exact hzero.trans hgt
  have hphi_q : Tendsto (fun t ↦ (phi t - φ₀) / t ^ 2) (𝓝[>] 0)
      (𝓝 (3 * c / (4 * Real.sqrt A * (α + 1)))) :=
    hφ_lim.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hε) fun t ht ↦ by
      dsimp only; rw [hphi_eq_atan t ht])
  have hphi_0 : Tendsto phi (𝓝[>] 0) (𝓝 φ₀) := by
    have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    have h0 := (hphi_q.mul ht2).add_const φ₀; rw [mul_zero, zero_add] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      field_simp [ht.ne']; ring)
  let D : ℝ → ℝ := fun t ↦ 1 - (1 / 4 : ℝ) * κ t * Real.sin (2 * phi t)
  have hD_deriv : ∀ t ∈ s, HasDerivAt D (-(1 / 4 : ℝ) *
      ((-F'' t * F t + (3 / 2 : ℝ) * F' t ^ 2) / (F t ^ 2 * Real.sqrt (F t))) *
      Real.sin (2 * phi t) - (1 / 2 : ℝ) * κ t * Real.cos (2 * phi t) *
      (Real.sqrt (F t) * D t)) t := fun t ht ↦ by
    have hκd := hasDerivAt_kappa (hF t ht).1 (hF t ht).2 (hFpos t ht)
    have hs2 : HasDerivAt (fun τ ↦ Real.sin (2 * phi τ))
        (Real.cos (2 * phi t) * (2 * (Real.sqrt (F t) * D t))) t :=
      (((hphi_deriv t ht).const_mul 2).sin).congr_deriv (by ring)
    exact ((hasDerivAt_const t 1).sub ((hκd.const_mul (1 / 4 : ℝ)).mul hs2)).congr_deriv (by ring)
  have hD_pos : ∀ t ∈ s, 0 < D t := fun t ht ↦ by
    let ta : ℝ := min (t / 2) (ε / 2)
    have hta_pos : 0 < ta := lt_min (half_pos (hs_pos t ht)) (half_pos hε)
    have hta_lt_t : ta < t := (min_le_left _ _).trans_lt (half_lt_self (hs_pos t ht))
    have hta_lt_ε : ta < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
    let phi0 : ℝ → ℝ := fun τ ↦ if τ = 0 then φ₀ else phi τ
    have hphi0_cont : ContinuousOn phi0 (Icc 0 ta) := fun τ hτ ↦ by
      rcases eq_or_lt_of_le hτ.1 with rfl | hτpos
      · rw [ContinuousWithinAt]; simp only [phi0, ↓reduceIte]
        have hsub : 𝓝[Icc 0 ta] 0 = pure 0 ⊔ 𝓝[Ioc 0 ta] 0 := by
          rw [show Icc (0 : ℝ) ta = insert 0 (Ioc 0 ta) by
            ext u; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
            exact ⟨fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm fun hlt ↦ ⟨hlt, h.2⟩,
              fun h ↦ h.elim (fun h0 ↦ by rw [h0]; exact ⟨le_rfl, hta_pos.le⟩)
                fun h' ↦ ⟨h'.1.le, h'.2⟩⟩,
            nhdsWithin_insert]
        rw [hsub, tendsto_sup]
        refine ⟨by simpa [phi0] using tendsto_pure_nhds phi0 0,
          (hphi_0.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioc 0 ta) ↦ h.1)).congr'
            (eventually_nhdsWithin_of_forall fun u (hu : u ∈ Ioc 0 ta) ↦ by simp [hu.1.ne'])⟩
      · have hτs : τ ∈ s := (hIoo_sub τ ⟨hτpos, hτ.2.trans_lt hta_lt_ε⟩).1
        have hca : ContinuousAt phi0 τ :=
          (hphi_deriv τ hτs).continuousAt.congr
            (Filter.eventually_of_mem (Ioi_mem_nhds hτpos) fun u (hu : 0 < u) ↦ by
              simp [phi0, hu.ne'])
        exact hca.continuousWithinAt
    have hphi0_deriv : ∀ τ ∈ Ioo 0 ta, HasDerivAt phi0 (Real.sqrt (F τ) * D τ) τ := fun τ hτ ↦
      (hphi_deriv τ (hIoo_sub τ ⟨hτ.1, hτ.2.trans hta_lt_ε⟩).1).congr_of_eventuallyEq
        (Filter.eventually_of_mem (Ioi_mem_nhds hτ.1) fun u (hu : 0 < u) ↦ by simp [phi0, hu.ne'])
    obtain ⟨t₁, ht₁, hslope⟩ := exists_hasDerivAt_eq_slope phi0 (fun τ ↦ Real.sqrt (F τ) * D τ)
      hta_pos hphi0_cont hphi0_deriv
    have hta_gt : φ₀ < phi ta := by
      rw [hphi_eq_atan ta ⟨hta_pos, hta_lt_ε⟩]; exact (hIoo_sub ta ⟨hta_pos, hta_lt_ε⟩).2.2
    have hD₁_pos : 0 < D t₁ := by
      have ht₁s := (hIoo_sub t₁ ⟨ht₁.1, ht₁.2.trans hta_lt_ε⟩).1
      have hpos : 0 < Real.sqrt (F t₁) * D t₁ := by
        rw [hslope]; simp only [phi0, hta_pos.ne', ↓reduceIte, sub_zero]
        exact div_pos (sub_pos.mpr hta_gt) hta_pos
      exact pos_of_mul_pos_right hpos (sqrt_pos.mpr (hFpos t₁ ht₁s)).le
    have hIcc_sub : Icc t₁ t ⊆ s :=
      hs_conv.ordConnected.out (hIoo_sub t₁ ⟨ht₁.1, ht₁.2.trans hta_lt_ε⟩).1 ht
    have hneg := neg_on_Ioc_of_first_crossing (f := fun τ ↦ -D τ) (a := t₁) (b := t)
      (fun τ hτ ↦ (hD_deriv τ (hIcc_sub hτ)).neg.continuousAt.continuousWithinAt)
      (neg_neg_of_pos hD₁_pos) fun τ hτ h0 ↦ by
        have hτs := hIcc_sub ⟨hτ.1.le, hτ.2⟩
        have hDτ : D τ = 0 := neg_eq_zero.mp h0
        have hκpos : 0 < κ τ := div_pos (neg_pos.mpr (hF'neg τ hτs))
          (mul_pos (hFpos τ hτs) (sqrt_pos.mpr (hFpos τ hτs)))
        have hsin_pos : 0 < Real.sin (2 * phi τ) := by
          have : (1 / 4 : ℝ) * κ τ * Real.sin (2 * phi τ) = 1 := by dsimp only [D] at hDτ; linarith
          nlinarith
        refine ⟨_, ?_, (hD_deriv τ hτs).neg⟩
        rw [hDτ, mul_zero, mul_zero, sub_zero, neg_mul, neg_mul, neg_neg]
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) (hκ'neg τ hτs)) hsin_pos
    linarith [hneg t ⟨ht₁.2.trans hta_lt_t, le_rfl⟩]
  have hphi_mono : StrictMonoOn phi s :=
    strictMonoOn_of_deriv_pos hs_conv
      (fun t ht ↦ (hphi_deriv t ht).continuousAt.continuousWithinAt) fun t ht ↦ by
        have hts := interior_subset ht
        rw [(hphi_deriv t hts).deriv]; exact mul_pos (sqrt_pos.mpr (hFpos t hts)) (hD_pos t hts)
  have hφ₀_lt : ∀ t ∈ s, φ₀ < phi t := fun t ht ↦ by
    let t₁ : ℝ := min (t / 2) (ε / 2)
    have ht₁_Ioo : t₁ ∈ Ioo 0 ε :=
      ⟨lt_min (half_pos (hs_pos t ht)) (half_pos hε), (min_le_right _ _).trans_lt (half_lt_self hε)⟩
    have h1 : φ₀ < phi t₁ := by rw [hphi_eq_atan t₁ ht₁_Ioo]; exact (hIoo_sub t₁ ht₁_Ioo).2.2
    exact h1.trans (hphi_mono (hIoo_sub t₁ ht₁_Ioo).1 ht
      ((min_le_left _ _).trans_lt (half_lt_self (hs_pos t ht))))
  exact ⟨phi, hE_pos, hcs, hphi_deriv, hD_pos, hphi_q, hphi_0, hφ₀_lt⟩

private lemma prufer_phase_le_of_kappa_eq {α β : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hβ₁ : -1 / 2 < β) (hβ₂ : β < 1 / 2) (n : ℕ) {phi_u phi_v : ℝ → ℝ}
    (hpu_deriv : ∀ t ∈ Ioo 0 (jacTheta0 (1 / 4 - α ^ 2) (1 / 4 - β ^ 2)),
      HasDerivAt phi_u (Real.sqrt (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t) *
        (1 - (1 / 4 : ℝ) * (-jacPhiDeriv (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t /
          (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t *
            Real.sqrt (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t))) *
          Real.sin (2 * phi_u t))) t)
    (hpv_deriv : ∀ s ∈ Ioi 0,
      HasDerivAt phi_v (Real.sqrt (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s) *
        (1 - (1 / 4 : ℝ) * (-besPsiDeriv (1 / 4 - α ^ 2) s /
          (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s *
            Real.sqrt (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s))) *
          Real.sin (2 * phi_v s))) s)
    (hDu_pos : ∀ t ∈ Ioo 0 (jacTheta0 (1 / 4 - α ^ 2) (1 / 4 - β ^ 2)),
      0 < 1 - (1 / 4 : ℝ) * (-jacPhiDeriv (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t /
        (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t *
          Real.sqrt (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t))) *
        Real.sin (2 * phi_u t))
    (hpu_q : Tendsto (fun t ↦ (phi_u t - Real.arctan (Real.sqrt (1 / 4 - α ^ 2) / (α + 1 / 2))) /
        t ^ 2) (𝓝[>] 0) (𝓝 (3 * ((n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / 12 +
        (1 / 4 - β ^ 2) / 4) / (4 * Real.sqrt (1 / 4 - α ^ 2) * (α + 1)))))
    (hpv_q : Tendsto (fun s ↦ (phi_v s - Real.arctan (Real.sqrt (1 / 4 - α ^ 2) / (α + 1 / 2))) /
        s ^ 2) (𝓝[>] 0) (𝓝 (3 * (n + (α + β + 1) / 2) ^ 2 /
        (4 * Real.sqrt (1 / 4 - α ^ 2) * (α + 1)))))
    (hpu_0 : Tendsto phi_u (𝓝[>] 0) (𝓝 (Real.arctan (Real.sqrt (1 / 4 - α ^ 2) / (α + 1 / 2)))))
    (hpv_0 : Tendsto phi_v (𝓝[>] 0) (𝓝 (Real.arctan (Real.sqrt (1 / 4 - α ^ 2) / (α + 1 / 2)))))
    (hκu_q : Tendsto (fun t ↦ (2 / Real.sqrt (1 / 4 - α ^ 2) -
        (-jacPhiDeriv (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t /
          (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t *
            Real.sqrt (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t)))) / t ^ 2)
      (𝓝[>] 0) (𝓝 (3 * ((n + (α + β + 1) / 2) ^ 2 + (1 / 4 - α ^ 2) / 12 + (1 / 4 - β ^ 2) / 4) /
        ((1 / 4 - α ^ 2) * Real.sqrt (1 / 4 - α ^ 2)))))
    (hκv_q : Tendsto (fun s ↦ (2 / Real.sqrt (1 / 4 - α ^ 2) -
        (-besPsiDeriv (1 / 4 - α ^ 2) s /
          (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s *
            Real.sqrt (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s)))) / s ^ 2)
      (𝓝[>] 0) (𝓝 (3 * (n + (α + β + 1) / 2) ^ 2 /
        ((1 / 4 - α ^ 2) * Real.sqrt (1 / 4 - α ^ 2))))) :
    ∀ t ∈ Ioo 0 (jacTheta0 (1 / 4 - α ^ 2) (1 / 4 - β ^ 2)), ∀ s ∈ Ioi 0,
      -jacPhiDeriv (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t /
          (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t *
            Real.sqrt (jacPhi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) (1 / 4 - β ^ 2) t)) =
        -besPsiDeriv (1 / 4 - α ^ 2) s /
          (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s *
            Real.sqrt (besPsi (n + (α + β + 1) / 2) (1 / 4 - α ^ 2) s)) →
      phi_u t ≤ phi_v s := by
  set A : ℝ := 1 / 4 - α ^ 2
  set B : ℝ := 1 / 4 - β ^ 2
  set N : ℝ := (n : ℝ) + (α + β + 1) / 2
  set M : ℝ := N ^ 2 + A / 12 + B / 4
  set θ₀ : ℝ := jacTheta0 A B
  set κ₀ : ℝ := 2 / Real.sqrt A
  set φ₀ : ℝ := Real.arctan (Real.sqrt A / (α + 1 / 2))
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hB : 0 < B := by dsimp only [B]; nlinarith
  have hN : 0 < N := by dsimp only [N]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hM : 0 < M := by dsimp only [M]; positivity
  have hsA : 0 < Real.sqrt A := sqrt_pos.mpr hA
  have hκ₀ : 0 < κ₀ := div_pos zero_lt_two hsA
  have hθ₀ : θ₀ ∈ Ioo 0 π := jacTheta0_mem_Ioo hA hB
  let κu : ℝ → ℝ := fun t ↦ -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t))
  let κu' : ℝ → ℝ := fun t ↦ (-jacPhiDeriv2 A B t * jacPhi N A B t +
    (3 / 2 : ℝ) * jacPhiDeriv A B t ^ 2) / (jacPhi N A B t ^ 2 * Real.sqrt (jacPhi N A B t))
  let κv : ℝ → ℝ := fun s ↦ -besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s))
  let κv' : ℝ → ℝ := fun s ↦ (-besPsiDeriv2 A s * besPsi N A s +
    (3 / 2 : ℝ) * besPsiDeriv A s ^ 2) / (besPsi N A s ^ 2 * Real.sqrt (besPsi N A s))
  let fu : ℝ → ℝ := fun t ↦ κ₀ - κu t
  let fv : ℝ → ℝ := fun s ↦ κ₀ - κv s
  have hfu_deriv : ∀ t ∈ Ioo 0 θ₀, HasDerivAt fu (-κu' t) t := fun t ht ↦
    ((hasDerivAt_const t κ₀).sub (hasDerivAt_kappa
      (hasDerivAt_jacPhi N A B ⟨ht.1, ht.2.trans hθ₀.2⟩)
      (hasDerivAt_jacPhiDeriv A B ⟨ht.1, ht.2.trans hθ₀.2⟩)
      (jacPhi_pos hA hB ⟨ht.1, ht.2.trans hθ₀.2⟩))).congr_deriv (zero_sub _)
  have hfv_deriv : ∀ s ∈ Ioi 0, HasDerivAt fv (-κv' s) s := fun s hs ↦
    ((hasDerivAt_const s κ₀).sub (hasDerivAt_kappa (hasDerivAt_besPsi N A hs)
      (hasDerivAt_besPsiDeriv A hs) (besPsi_pos hA hs))).congr_deriv (zero_sub _)
  have ht2 : Tendsto (fun t : ℝ ↦ t ^ 2) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_pow 2 : Continuous fun t : ℝ ↦ t ^ 2).tendsto 0).mono_left
      nhdsWithin_le_nhds
  have hfu_0 : Tendsto fu (𝓝[>] 0) (𝓝 0) := by
    have h0 := hκu_q.mul ht2; rw [mul_zero] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) ↦ by
      dsimp only [fu, κu]; field_simp [ht.ne'])
  have hfv_0 : Tendsto fv (𝓝[>] 0) (𝓝 0) := by
    have h0 := hκv_q.mul ht2; rw [mul_zero] at h0
    exact h0.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
      dsimp only [fv, κv]; field_simp [hs.ne'])
  have hfu_θ₀ : Tendsto fu (𝓝[<] θ₀) (𝓝 κ₀) := by
    have hθ₀_eq : fu θ₀ = κ₀ := by
      dsimp only [fu, κu]; rw [(jacPhiDeriv_sign hA hB hθ₀).2.1 rfl]; simp
    rw [← hθ₀_eq]
    have hcont : ContinuousAt fu θ₀ :=
      ((hasDerivAt_const θ₀ κ₀).sub (hasDerivAt_kappa (hasDerivAt_jacPhi N A B hθ₀)
        (hasDerivAt_jacPhiDeriv A B hθ₀) (jacPhi_pos hA hB hθ₀))).continuousAt
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hfv_top : Tendsto fv atTop (𝓝 κ₀) := by
    have hκv_0 : Tendsto κv atTop (𝓝 0) := by
      have h3 : Tendsto (fun s : ℝ ↦ s ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
      refine squeeze_zero' (Filter.eventually_of_mem (eventually_gt_atTop 0) fun s hs ↦
          (besKappa_bounds_and_deriv hN hA hs).1.le) ?_
        ((tendsto_const_nhds (x := 2 * A / N ^ 3)).div_atTop h3)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hΨ : N ^ 2 ≤ besPsi N A s := by
        dsimp only [besPsi]; linarith [div_pos hA (sq_pos_of_pos hs)]
      have hden : N ^ 3 ≤ besPsi N A s * Real.sqrt (besPsi N A s) := by
        have h1 : N ≤ Real.sqrt (besPsi N A s) :=
          (Real.sqrt_sq hN.le).symm.trans_le (Real.sqrt_le_sqrt hΨ)
        nlinarith [sq_nonneg N]
      dsimp only [κv, besPsiDeriv]
      rw [show -(-2 * A / s ^ 3) = 2 * A / s ^ 3 by ring, div_div, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by rw [mul_comm (N ^ 3)]; exact mul_le_mul_of_nonneg_left hden (by positivity))
    simpa using tendsto_const_nhds.sub hκv_0
  obtain ⟨tx, htx_mem, hfu_tx, htx_fu, htx_mono, htx_deriv⟩ := exists_inv_strictMonoOn_open
    isOpen_Ioo (convex_Ioo 0 θ₀) isOpen_Ioo hfu_deriv
    (fun t ht ↦ neg_pos.mpr (jacKappaDeriv_neg hA hB ht))
    (fun t ht ↦ let hb := jacKappa_bounds hA hB ht; ⟨sub_pos.mpr hb.2, sub_lt_self κ₀ hb.1⟩)
    fun y hy ↦ by
      obtain ⟨a, ha_mem, ha_lt⟩ :=
        ((show ∀ᶠ t in 𝓝[>] 0, t ∈ Ioo 0 θ₀ from Ioo_mem_nhdsGT hθ₀.1).and
          (hfu_0.eventually (Iio_mem_nhds hy.1))).exists
      obtain ⟨b, hb_mem, hb_gt⟩ :=
        ((show ∀ᶠ t in 𝓝[<] θ₀, t ∈ Ioo a θ₀ from Ioo_mem_nhdsLT ha_mem.2).and
          (hfu_θ₀.eventually (Ioi_mem_nhds hy.2))).exists
      have hsub : Icc a b ⊆ Ioo 0 θ₀ := Icc_subset_Ioo ha_mem.1 hb_mem.2
      obtain ⟨t, ht, hft⟩ := intermediate_value_Ioo hb_mem.1.le
        (fun τ hτ ↦ (hfu_deriv τ (hsub hτ)).continuousAt.continuousWithinAt) ⟨ha_lt, hb_gt⟩
      exact ⟨t, hsub (Ioo_subset_Icc_self ht), hft⟩
  obtain ⟨sx, hsx_mem, hfv_sx, hsx_fv, hsx_mono, hsx_deriv⟩ := exists_inv_strictMonoOn_open
    isOpen_Ioi (convex_Ioi 0) isOpen_Ioo hfv_deriv
    (fun s hs ↦ neg_pos.mpr (besKappa_bounds_and_deriv hN hA hs).2.2)
    (fun s hs ↦
      let hb := besKappa_bounds_and_deriv hN hA hs; ⟨sub_pos.mpr hb.2.1, sub_lt_self κ₀ hb.1⟩)
    fun y hy ↦ by
      obtain ⟨a, ha_pos, ha_lt⟩ :=
        ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0 from self_mem_nhdsWithin).and
          (hfv_0.eventually (Iio_mem_nhds hy.1))).exists
      obtain ⟨b, hb_gt_a, hb_gt⟩ := ((eventually_gt_atTop a).and
        (hfv_top.eventually (Ioi_mem_nhds hy.2))).exists
      have hsub : Icc a b ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le ha_pos h.1
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo hb_gt_a.le
        (fun τ hτ ↦ (hfv_deriv τ (hsub hτ)).continuousAt.continuousWithinAt) ⟨ha_lt, hb_gt⟩
      exact ⟨s, hsub (Ioo_subset_Icc_self hs), hfs⟩
  have htx_0 : Tendsto tx (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_inv_nhdsGT_zero (fun _ (h : _ ∈ Ioo 0 θ₀) ↦ h.1)
    htx_mem htx_fu htx_mono (Ioo_mem_nhdsGT hκ₀) fun ε hε ↦ by
      let t : ℝ := min (ε / 2) (θ₀ / 2)
      have ht : t ∈ Ioo 0 θ₀ :=
        ⟨lt_min (half_pos hε) (half_pos hθ₀.1), (min_le_right _ _).trans_lt (half_lt_self hθ₀.1)⟩
      have hb := jacKappa_bounds (N := N) hA hB ht
      exact ⟨t, ht, (min_le_left _ _).trans_lt (half_lt_self hε), sub_pos.mpr hb.2,
        ⟨sub_pos.mpr hb.2, sub_lt_self κ₀ hb.1⟩⟩
  have hsx_0 : Tendsto sx (𝓝[>] 0) (𝓝[>] 0) := tendsto_inv_nhdsGT_zero (fun _ h ↦ h)
    hsx_mem hsx_fv hsx_mono (Ioo_mem_nhdsGT hκ₀) fun ε hε ↦ by
      have hs : (ε / 2 : ℝ) ∈ Ioi 0 := half_pos hε
      have hb := besKappa_bounds_and_deriv hN hA hs
      exact ⟨ε / 2, hs, half_lt_self hε, sub_pos.mpr hb.2.1,
        ⟨sub_pos.mpr hb.2.1, sub_lt_self κ₀ hb.1⟩⟩
  let Δ : ℝ → ℝ := fun x ↦ phi_u (tx x) - phi_v (sx x)
  have hΔ_deriv : ∀ x ∈ Ioo 0 κ₀, HasDerivAt Δ
      ((1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x))) /
          (-κu' (tx x) / Real.sqrt (jacPhi N A B (tx x))) -
        (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_v (sx x))) /
          (-κv' (sx x) / Real.sqrt (besPsi N A (sx x)))) x := fun x hx ↦ by
    have htx := htx_mem x hx; have hsx := hsx_mem x hx
    have hκu_eq : κu (tx x) = κ₀ - x := by linarith [hfu_tx x hx]
    have hκv_eq : κv (sx x) = κ₀ - x := by linarith [hfv_sx x hx]
    have hΦpos := jacPhi_pos (N := N) hA hB ⟨htx.1, htx.2.trans hθ₀.2⟩
    have hΨpos := besPsi_pos (N := N) hA hsx
    have h1 := (hpu_deriv (tx x) htx).comp x (htx_deriv x hx)
    have h2 := (hpv_deriv (sx x) hsx).comp x (hsx_deriv x hx)
    refine (h1.sub h2).congr_deriv ?_
    change Real.sqrt (jacPhi N A B (tx x)) * (1 - (1 / 4 : ℝ) * κu (tx x) *
      Real.sin (2 * phi_u (tx x))) * (-κu' (tx x))⁻¹ - Real.sqrt (besPsi N A (sx x)) *
      (1 - (1 / 4 : ℝ) * κv (sx x) * Real.sin (2 * phi_v (sx x))) * (-κv' (sx x))⁻¹ = _
    rw [hκu_eq, hκv_eq]
    field_simp [(sqrt_pos.mpr hΦpos).ne', (sqrt_pos.mpr hΨpos).ne',
      (neg_pos.mpr (jacKappaDeriv_neg hA hB htx)).ne',
      (neg_pos.mpr (besKappa_bounds_and_deriv hN hA hsx).2.2).ne']
  have hΔ_bar : ∀ x ∈ Ioo 0 κ₀, Δ x = 0 →
      (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x))) /
          (-κu' (tx x) / Real.sqrt (jacPhi N A B (tx x))) -
        (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_v (sx x))) /
          (-κv' (sx x) / Real.sqrt (besPsi N A (sx x))) < 0 := fun x hx h0 ↦ by
    have htx := htx_mem x hx; have hsx := hsx_mem x hx
    have hpeq : phi_u (tx x) = phi_v (sx x) := sub_eq_zero.mp h0
    have hκeq : κu (tx x) = κv (sx x) := by linarith [hfu_tx x hx, hfv_sx x hx]
    have hDpos : 0 < 1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x)) := by
      have h1 : 0 < 1 - (1 / 4 : ℝ) * κu (tx x) * Real.sin (2 * phi_u (tx x)) := hDu_pos (tx x) htx
      rwa [show κu (tx x) = κ₀ - x by linarith [hfu_tx x hx]] at h1
    have hav_pos : 0 < -κv' (sx x) / Real.sqrt (besPsi N A (sx x)) :=
      div_pos (neg_pos.mpr (besKappa_bounds_and_deriv hN hA hsx).2.2)
        (sqrt_pos.mpr (besPsi_pos hA hsx))
    have hav_lt : -κv' (sx x) / Real.sqrt (besPsi N A (sx x)) <
        -κu' (tx x) / Real.sqrt (jacPhi N A B (tx x)) := by
      have hlt := jacKappaDeriv_div_sqrt_lt_besKappaDeriv_div_sqrt hA hB htx hsx hκeq
      rw [neg_div, neg_div]; linarith
    rw [hpeq] at hDpos ⊢
    exact sub_neg.mpr (div_lt_div_of_pos_left hDpos hav_pos hav_lt)
  have hΔ_div_0 : Tendsto (fun x ↦ Δ x / x) (𝓝[>] 0) (𝓝 0) := by
    have hα1 : 0 < α + 1 := by linarith
    have hu_x : Tendsto (fun x ↦ (phi_u (tx x) - φ₀) / x) (𝓝[>] 0) (𝓝 (A / (4 * (α + 1)))) := by
      have hq := (hpu_q.comp htx_0).div (hκu_q.comp htx_0) (by positivity)
      rw [show 3 * M / (4 * Real.sqrt A * (α + 1)) / (3 * M / (A * Real.sqrt A)) =
          A / (4 * (α + 1)) by field_simp [hA.ne', hsA.ne', hM.ne', hα1.ne']] at hq
      refine hq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hκ₀] with x hx
      have htx_pos : 0 < tx x := (htx_mem x hx).1
      dsimp only [Function.comp_apply, Pi.div_apply]
      change ((phi_u (tx x) - φ₀) / tx x ^ 2) / (fu (tx x) / tx x ^ 2) = _
      rw [hfu_tx x hx]; field_simp [hx.1.ne', htx_pos.ne']
    have hv_x : Tendsto (fun x ↦ (phi_v (sx x) - φ₀) / x) (𝓝[>] 0) (𝓝 (A / (4 * (α + 1)))) := by
      have hq := (hpv_q.comp hsx_0).div (hκv_q.comp hsx_0) (by positivity)
      rw [show 3 * N ^ 2 / (4 * Real.sqrt A * (α + 1)) / (3 * N ^ 2 / (A * Real.sqrt A)) =
          A / (4 * (α + 1)) by field_simp [hA.ne', hsA.ne', hN.ne', hα1.ne']] at hq
      refine hq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hκ₀] with x hx
      have hsx_pos : 0 < sx x := hsx_mem x hx
      dsimp only [Function.comp_apply, Pi.div_apply]
      change ((phi_v (sx x) - φ₀) / sx x ^ 2) / (fv (sx x) / sx x ^ 2) = _
      rw [hfv_sx x hx]; field_simp [hx.1.ne', hsx_pos.ne']
    have hsub := hu_x.sub hv_x; rw [sub_self] at hsub
    exact hsub.congr fun x ↦ by dsimp only [Δ]; ring
  have hav_div : Tendsto (fun x ↦ (-κv' (sx x) / Real.sqrt (besPsi N A (sx x))) / x)
      (𝓝[>] 0) (𝓝 κ₀) := by
    have hav_s : Tendsto (fun s ↦ (-κv' s / Real.sqrt (besPsi N A s)) / s ^ 2)
        (𝓝[>] 0) (𝓝 (6 * N ^ 2 / A ^ 2)) := by
      have hden : Tendsto (fun s : ℝ ↦ (N ^ 2 * s ^ 2 + A) ^ 3) (𝓝[>] 0) (𝓝 (A ^ 3)) := by
        have hc : Continuous fun s : ℝ ↦ (N ^ 2 * s ^ 2 + A) ^ 3 := by fun_prop
        simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
      have h0 := (tendsto_const_nhds (x := 6 * A * N ^ 2)).div hden (pow_ne_zero 3 hA.ne')
      rw [show 6 * A * N ^ 2 / A ^ 3 = 6 * N ^ 2 / A ^ 2 by field_simp [hA.ne']] at h0
      refine h0.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ ?_)
      have hΨ := besPsi_pos (N := N) hA hs
      have hne : N ^ 2 * s ^ 2 + A ≠ 0 := by positivity
      dsimp only [Pi.div_apply, κv', besPsi, besPsiDeriv, besPsiDeriv2]
      rw [show (N ^ 2 + A / s ^ 2) = (N ^ 2 * s ^ 2 + A) / s ^ 2 by field_simp [hs.ne']]
      field_simp [hs.ne', hne, (sqrt_pos.mpr (div_pos (by positivity : 0 < N ^ 2 * s ^ 2 + A)
        (sq_pos_of_pos hs))).ne']
      rw [sq_sqrt (by positivity)]; field_simp [hs.ne']; ring
    have hq := (hav_s.comp hsx_0).div (hκv_q.comp hsx_0) (by positivity)
    rw [show 6 * N ^ 2 / A ^ 2 / (3 * N ^ 2 / (A * Real.sqrt A)) = κ₀ by
      dsimp only [κ₀]; field_simp [hA.ne', hsA.ne', hN.ne']; rw [sq_sqrt hA.le]; ring] at hq
    refine hq.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hκ₀] with x hx
    have hsx_pos : 0 < sx x := hsx_mem x hx
    dsimp only [Function.comp_apply, Pi.div_apply]
    change ((-κv' (sx x) / Real.sqrt (besPsi N A (sx x))) / sx x ^ 2) / (fv (sx x) / sx x ^ 2) = _
    rw [hfv_sx x hx]; field_simp [hx.1.ne', hsx_pos.ne']
  have hcos2 : -2 * Real.cos (2 * φ₀) < 9 / 4 := by
    have hp : 0 < α + 1 / 2 := by linarith
    have hcos_eq : Real.cos (2 * φ₀) = 2 * α := by
      rw [Real.cos_two_mul, Real.cos_arctan, div_pow, one_pow, sq_sqrt (by positivity)]
      dsimp only [A]
      field_simp [hp.ne', (show 1 + (Real.sqrt (1 / 4 - α ^ 2) / (α + 1 / 2)) ^ 2 ≠ 0
        by positivity)]
      rw [sq_sqrt (by nlinarith : 0 ≤ (1 - 4 * α ^ 2) / 4)]
      field_simp [(by linarith : (2 * α + 1 : ℝ) ≠ 0)]; ring
    rw [hcos_eq]; linarith
  obtain ⟨η, hη, hη_cos⟩ := Metric.continuousAt_iff.mp
    (show ContinuousAt (fun u ↦ -2 * Real.cos (2 * u)) φ₀ by fun_prop)
    ((9 / 4 - (-2 * Real.cos (2 * φ₀))) / 2) (by linarith)
  have hev_small : ∀ᶠ x in 𝓝[>] 0, x ∈ Ioo 0 κ₀ ∧
      |phi_u (tx x) - φ₀| < η ∧ |phi_v (sx x) - φ₀| < η ∧
      (5 / 6 : ℝ) * κ₀ < (-κv' (sx x) / Real.sqrt (besPsi N A (sx x))) / x := by
    filter_upwards [Ioo_mem_nhdsGT hκ₀,
      (hpu_0.comp htx_0).eventually (Metric.ball_mem_nhds φ₀ hη),
      (hpv_0.comp hsx_0).eventually (Metric.ball_mem_nhds φ₀ hη),
      hav_div.eventually (Ioi_mem_nhds (by linarith : (5 / 6 : ℝ) * κ₀ < κ₀))]
      with x hx hu hv ha
    exact ⟨hx, by simpa [Metric.mem_ball, Real.dist_eq] using hu,
      by simpa [Metric.mem_ball, Real.dist_eq] using hv, ha⟩
  obtain ⟨δ₀, hδ₀, hδ₀_sub⟩ := Metric.mem_nhdsWithin_iff.mp hev_small
  let δ : ℝ := min (δ₀ / 2) (κ₀ / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₀) (half_pos hκ₀)
  have hδ_lt_κ₀ : δ < κ₀ := (min_le_right _ _).trans_lt (half_lt_self hκ₀)
  have hIoc_sub : ∀ x ∈ Ioc 0 δ, x ∈ Ioo 0 κ₀ ∧ |phi_u (tx x) - φ₀| < η ∧
      |phi_v (sx x) - φ₀| < η ∧
      (5 / 6 : ℝ) * κ₀ < (-κv' (sx x) / Real.sqrt (besPsi N A (sx x))) / x := fun x hx ↦
    hδ₀_sub ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hx.1]
                exact hx.2.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ₀)), hx.1⟩
  let W : ℝ → ℝ := fun x ↦ if x = 0 then 0 else x ^ (-3 / 4 : ℝ) * Δ x
  have hW_0 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
    have hpow : Tendsto (fun x : ℝ ↦ x ^ (1 / 4 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      simpa [Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0)] using
        (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 1 / 4)).tendsto 0 |>.mono_left
          nhdsWithin_le_nhds
    have h0 := hpow.mul hΔ_div_0; rw [mul_zero] at h0
    refine h0.congr' (eventually_nhdsWithin_of_forall fun x (hx : 0 < x) ↦ ?_)
    simp only [W, hx.ne', ↓reduceIte]
    calc x ^ (1 / 4 : ℝ) * (Δ x / x) = (x ^ (1 / 4 : ℝ) * x ^ (-1 : ℝ)) * Δ x := by
          rw [Real.rpow_neg_one]; ring
      _ = x ^ (-3 / 4 : ℝ) * Δ x := by rw [← Real.rpow_add hx]; norm_num
  have hW_nonpos : ∀ x ∈ Icc 0 δ, W x ≤ 0 := nonpos_on_Icc_of_pos_deriv_neg hδ_pos
    (fun x hx ↦ by
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · rw [ContinuousWithinAt]; simp only [W, ↓reduceIte]
        have hsub : 𝓝[Icc 0 δ] 0 = pure 0 ⊔ 𝓝[Ioc 0 δ] 0 := by
          rw [show Icc (0 : ℝ) δ = insert 0 (Ioc 0 δ) by
            ext u; simp only [mem_Icc, mem_insert_iff, mem_Ioc]
            exact ⟨fun h ↦ (eq_or_lt_of_le h.1).imp Eq.symm fun hlt ↦ ⟨hlt, h.2⟩,
              fun h ↦ h.elim (fun h0 ↦ by rw [h0]; exact ⟨le_rfl, hδ_pos.le⟩)
                fun h' ↦ ⟨h'.1.le, h'.2⟩⟩,
            nhdsWithin_insert]
        rw [hsub, tendsto_sup]
        exact ⟨by simpa [W] using tendsto_pure_nhds W 0,
          hW_0.mono_left (nhdsWithin_mono 0 fun _ (h : _ ∈ Ioc 0 δ) ↦ h.1)⟩
      · have hxκ := (hIoc_sub x ⟨hxpos, hx.2⟩).1
        have hca : ContinuousAt W x :=
          (((Real.hasDerivAt_rpow_const (p := (-3 / 4 : ℝ)) (Or.inl hxpos.ne')).mul
            (hΔ_deriv x hxκ)).continuousAt).congr
            (Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun u (hu : 0 < u) ↦ by
              simp [W, hu.ne'])
        exact hca.continuousWithinAt)
    (by simp [W]) fun x hx hWx_pos ↦ by
      have hxpos : 0 < x := hx.1
      have ⟨hxκ, huη, hvη, hav_gt⟩ := hIoc_sub x hx
      have hΔpos : 0 < Δ x := by
        simp only [W, hxpos.ne', ↓reduceIte] at hWx_pos
        exact pos_of_mul_pos_right hWx_pos (rpow_pos_of_pos hxpos _).le
      have htx := htx_mem x hxκ; have hsx := hsx_mem x hxκ
      have hκeq : κu (tx x) = κv (sx x) := by linarith [hfu_tx x hxκ, hfv_sx x hxκ]
      set au : ℝ := -κu' (tx x) / Real.sqrt (jacPhi N A B (tx x))
      set av : ℝ := -κv' (sx x) / Real.sqrt (besPsi N A (sx x))
      have hav_pos : 0 < av := div_pos (neg_pos.mpr (besKappa_bounds_and_deriv hN hA hsx).2.2)
        (sqrt_pos.mpr (besPsi_pos hA hsx))
      have hav_lt : av < au := by
        have hlt := jacKappaDeriv_div_sqrt_lt_besKappaDeriv_div_sqrt hA hB htx hsx hκeq
        dsimp only [au, av, κu', κv']; rw [neg_div, neg_div]; linarith
      have hDu : 0 < 1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x)) := by
        have h1 : 0 < 1 - (1 / 4 : ℝ) * κu (tx x) * Real.sin (2 * phi_u (tx x)) :=
          hDu_pos (tx x) htx
        rwa [show κu (tx x) = κ₀ - x by linarith [hfu_tx x hxκ]] at h1
      have hlt_v : phi_v (sx x) < phi_u (tx x) := sub_pos.mp hΔpos
      obtain ⟨ξ, hξ, hsin_mvt⟩ := exists_hasDerivAt_eq_slope (fun u ↦ Real.sin (2 * u))
        (fun u ↦ 2 * Real.cos (2 * u)) hlt_v (by fun_prop)
        (fun u _ ↦ (((hasDerivAt_id' u).const_mul 2).sin).congr_deriv (by ring))
      have hξ_cos : -2 * Real.cos (2 * ξ) < 9 / 4 := by
        have hξ_dist : |ξ - φ₀| < η := abs_lt.mpr
          ⟨by linarith [(abs_lt.mp hvη).1, hξ.1], by linarith [(abs_lt.mp huη).2, hξ.2]⟩
        have hc := hη_cos (by simpa [Real.dist_eq] using hξ_dist)
        rw [Real.dist_eq] at hc; linarith [(abs_lt.mp hc).2]
      set S : ℝ := Real.sin (2 * phi_v (sx x)) - Real.sin (2 * phi_u (tx x))
      have hsin_bd : S < (9 / 4 : ℝ) * Δ x := by
        have h1 : -S = 2 * Real.cos (2 * ξ) * Δ x := by
          have := congrArg (· * Δ x) hsin_mvt
          dsimp only [S, Δ] at this ⊢; rw [div_mul_cancel₀ _ hΔpos.ne'] at this; linarith
        have h2 : (-2 * Real.cos (2 * ξ)) * Δ x < (9 / 4 : ℝ) * Δ x :=
          mul_lt_mul_of_pos_right hξ_cos hΔpos
        have h3 : S = (-2 * Real.cos (2 * ξ)) * Δ x := by linarith
        exact h3.symm ▸ h2
      set dΔ : ℝ := (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x))) / au -
        (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_v (sx x))) / av
      have hΔ'_lt : dΔ < (3 / 4 : ℝ) * Δ x / x := by
        have h1 := div_lt_div_of_pos_left hDu hav_pos hav_lt
        have h2 : (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x))) / av -
            (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_v (sx x))) / av =
            (1 / 4 : ℝ) * (κ₀ - x) * S / av := by dsimp only [S]; ring
        have h3 : (1 / 4 : ℝ) * (κ₀ - x) * S < (1 / 4 : ℝ) * κ₀ * ((9 / 4 : ℝ) * Δ x) := by
          rcases le_or_gt S 0 with hle | hpos
          · have hle0 : (1 / 4 : ℝ) * (κ₀ - x) * S ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (by linarith [hxκ.2]) hle
            exact hle0.trans_lt (by positivity)
          · have ha1 : (1 / 4 : ℝ) * (κ₀ - x) < (1 / 4 : ℝ) * κ₀ := by linarith [hxpos]
            exact mul_lt_mul ha1 hsin_bd.le hpos (by positivity)
        have hav_x : (5 / 6 : ℝ) * κ₀ * x < av := by
          dsimp only [av]; rwa [lt_div_iff₀ hxpos] at hav_gt
        have h4 : (1 / 4 : ℝ) * (κ₀ - x) * S / av <
            ((1 / 4 : ℝ) * κ₀ * ((9 / 4 : ℝ) * Δ x)) / ((5 / 6 : ℝ) * κ₀ * x) :=
          (div_lt_div_of_pos_right h3 hav_pos).trans
            (div_lt_div_of_pos_left (by positivity) (by positivity) hav_x)
        have h5 : ((1 / 4 : ℝ) * κ₀ * ((9 / 4 : ℝ) * Δ x)) / ((5 / 6 : ℝ) * κ₀ * x) <
            (3 / 4 : ℝ) * Δ x / x := by
          rw [show ((1 / 4 : ℝ) * κ₀ * ((9 / 4 : ℝ) * Δ x)) / ((5 / 6 : ℝ) * κ₀ * x) =
              (27 / 40 : ℝ) * Δ x / x by field_simp [hκ₀.ne', hxpos.ne']; ring]
          exact div_lt_div_of_pos_right
            (mul_lt_mul_of_pos_right (by norm_num : (27 / 40 : ℝ) < 3 / 4) hΔpos) hxpos
        calc dΔ < (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_u (tx x))) / av -
              (1 - (1 / 4 : ℝ) * (κ₀ - x) * Real.sin (2 * phi_v (sx x))) / av :=
                sub_lt_sub_right h1 _
          _ = (1 / 4 : ℝ) * (κ₀ - x) * S / av := h2
          _ < (3 / 4 : ℝ) * Δ x / x := h4.trans h5
      have hdΔ : HasDerivAt Δ dΔ x := hΔ_deriv x hxκ
      have hWd : HasDerivAt W (x ^ (-3 / 4 : ℝ) * (dΔ - (3 / 4 : ℝ) * Δ x / x)) x := by
        have hraw : HasDerivAt W
            ((-3 / 4 : ℝ) * x ^ (-3 / 4 - 1 : ℝ) * Δ x + x ^ (-3 / 4 : ℝ) * dΔ) x :=
          ((Real.hasDerivAt_rpow_const (p := (-3 / 4 : ℝ)) (Or.inl hxpos.ne')).mul
            hdΔ).congr_of_eventuallyEq
            (Filter.eventually_of_mem (Ioi_mem_nhds hxpos) fun u (hu : 0 < u) ↦ by
              simp [W, hu.ne'])
        refine hraw.congr_deriv ?_
        have hpow : x ^ (-3 / 4 - 1 : ℝ) = x ^ (-3 / 4 : ℝ) / x := by
          rw [Real.rpow_sub hxpos, Real.rpow_one]
        rw [hpow]; ring
      exact ⟨_, mul_neg_of_pos_of_neg (rpow_pos_of_pos hxpos _) (sub_neg.mpr hΔ'_lt), hWd⟩
  have hΔ_le : ∀ x ∈ Ioo 0 κ₀, Δ x ≤ 0 := fun x hx ↦ by
    rcases le_or_gt x δ with hle | hgt
    · have hW := hW_nonpos x ⟨hx.1.le, hle⟩
      simp only [W, hx.1.ne', ↓reduceIte] at hW
      exact nonpos_of_mul_nonpos_right hW (rpow_pos_of_pos hx.1 _)
    · have hWδ := hW_nonpos δ ⟨hδ_pos.le, le_rfl⟩
      simp only [W, hδ_pos.ne', ↓reduceIte] at hWδ
      have hΔδ : Δ δ ≤ 0 := nonpos_of_mul_nonpos_right hWδ (rpow_pos_of_pos hδ_pos _)
      have hsub : Icc δ x ⊆ Ioo 0 κ₀ := Icc_subset_Ioo hδ_pos hx.2
      exact (neg_on_Ioc_of_first_crossing_le hgt
        (fun u hu ↦ (hΔ_deriv u (hsub hu)).continuousAt.continuousWithinAt) hΔδ
        (fun u hu h0 ↦ ⟨_, hΔ_bar u (hsub hu) h0, hΔ_deriv u (hsub hu)⟩)
        x ⟨hgt, le_rfl⟩).le
  intro t ht s hs heq
  let x : ℝ := fu t
  have hx : x ∈ Ioo 0 κ₀ :=
    let hb := jacKappa_bounds hA hB ht; ⟨sub_pos.mpr hb.2, sub_lt_self κ₀ hb.1⟩
  have htx_eq : tx x = t := htx_fu t ht
  have hsx_eq : sx x = s := by
    have : fv s = x := by dsimp only [x, fu, fv, κu, κv]; rw [heq]
    rw [← this]; exact hsx_fv s hs
  have hle := hΔ_le x hx
  dsimp only [Δ] at hle; rw [htx_eq, hsx_eq] at hle; linarith


private lemma bes_phase_tendsto_atTop {N A : ℝ} (hN : 0 < N) (hA : 0 < A) {phi_v : ℝ → ℝ}
    (hpv_deriv : ∀ s ∈ Ioi 0, HasDerivAt phi_v
      (Real.sqrt (besPsi N A s) *
        (1 - (1 / 4 : ℝ) * (-besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s))) *
          Real.sin (2 * phi_v s))) s) :
    Tendsto phi_v atTop atTop := by
  let κv : ℝ → ℝ := fun s ↦ -besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s))
  let s₁ : ℝ := max 1 (A / N ^ 3 + 1)
  have hs₁_pos : 0 < s₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hderiv_ge : ∀ s ≥ s₁, N / 2 ≤
      Real.sqrt (besPsi N A s) * (1 - (1 / 4 : ℝ) * κv s * Real.sin (2 * phi_v s)) := fun s hs ↦ by
    have hspos : 0 < s := hs₁_pos.trans_le hs
    have hs1 : 1 ≤ s := (le_max_left _ _).trans hs
    have hΨpos : 0 < besPsi N A s := besPsi_pos hA hspos
    have hNle : N ≤ Real.sqrt (besPsi N A s) :=
      (Real.sqrt_sq hN.le).symm.trans_le
        (Real.sqrt_le_sqrt (by dsimp only [besPsi]; linarith [div_pos hA (sq_pos_of_pos hspos)]))
    have hκ_le : κv s ≤ 2 := by
      have hden : N ^ 3 ≤ besPsi N A s * Real.sqrt (besPsi N A s) := by
        have hΨ : N ^ 2 ≤ besPsi N A s := by
          dsimp only [besPsi]; linarith [div_pos hA (sq_pos_of_pos hspos)]
        nlinarith [sq_nonneg N]
      have hs3 : A / N ^ 3 ≤ s ^ 3 :=
        (by linarith [(le_max_right _ _).trans hs] : A / N ^ 3 ≤ s).trans
          (by nlinarith [sq_nonneg s])
      have hmul : A ≤ N ^ 3 * s ^ 3 := by rwa [div_le_iff₀ (pow_pos hN 3), mul_comm] at hs3
      dsimp only [κv, besPsiDeriv]
      rw [show -(-2 * A / s ^ 3) = 2 * A / s ^ 3 by ring, div_div, div_le_iff₀ (by positivity)]
      have hprod : N ^ 3 * s ^ 3 ≤ s ^ 3 * (besPsi N A s * Real.sqrt (besPsi N A s)) := by
        rw [mul_comm (N ^ 3)]; exact mul_le_mul_of_nonneg_left hden (by positivity)
      linarith
    have hD_ge : (1 / 2 : ℝ) ≤ 1 - (1 / 4 : ℝ) * κv s * Real.sin (2 * phi_v s) := by
      have hκpos := (besKappa_bounds_and_deriv hN hA hspos).1
      have hle1 : κv s * Real.sin (2 * phi_v s) ≤ κv s :=
        mul_le_of_le_one_right hκpos.le (Real.sin_le_one _)
      linarith
    nlinarith
  have hmono : MonotoneOn (fun s ↦ phi_v s - (N / 2) * s) (Ici s₁) :=
    monotoneOn_of_deriv_nonneg (convex_Ici s₁)
      (fun s hs ↦ ((hpv_deriv s (hs₁_pos.trans_le hs)).sub
        ((hasDerivAt_id' s).const_mul (N / 2))).continuousAt.continuousWithinAt)
      (fun s hs ↦ ((hpv_deriv s (hs₁_pos.trans_le (interior_subset hs))).sub
        ((hasDerivAt_id' s).const_mul (N / 2))).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' : s₁ ≤ s := interior_subset hs
        have hd : HasDerivAt (fun τ ↦ phi_v τ - (N / 2) * τ)
            (Real.sqrt (besPsi N A s) * (1 - (1 / 4 : ℝ) * κv s * Real.sin (2 * phi_v s)) -
              N / 2 * 1) s :=
          (hpv_deriv s (hs₁_pos.trans_le hs')).sub ((hasDerivAt_id' s).const_mul (N / 2))
        rw [hd.deriv]; linarith [hderiv_ge s hs']
  refine tendsto_atTop_mono' atTop (f₁ := fun s ↦ (N / 2) * s + (phi_v s₁ - (N / 2) * s₁))
    (Filter.eventually_of_mem (eventually_ge_atTop s₁) fun s hs ↦ by
      linarith [hmono self_mem_Ici hs hs]) ?_
  exact (tendsto_id.const_mul_atTop (half_pos hN)).atTop_add tendsto_const_nhds


private lemma jacobi_bernstein_interior_alpha {α β : ℝ} (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2)
    (hβ₁ : -1 / 2 < β) (hβ₂ : β < 1 / 2) (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    |jacU α β n θ| < Real.Gamma ((n : ℝ) + α + 1) / (Real.sqrt π * (n ! : ℝ)) *
      ((n : ℝ) + (α + β + 1) / 2) ^ (-α - 1 / 2) := by
  set A : ℝ := 1 / 4 - α ^ 2
  set B : ℝ := 1 / 4 - β ^ 2
  set N : ℝ := (n : ℝ) + (α + β + 1) / 2
  set M : ℝ := N ^ 2 + A / 12 + B / 4
  set θ₀ : ℝ := jacTheta0 A B
  set φ₀ : ℝ := Real.arctan (Real.sqrt A / (α + 1 / 2))
  have hA : 0 < A := by dsimp only [A]; nlinarith
  have hB : 0 < B := by dsimp only [B]; nlinarith
  have hN : 0 < N := by dsimp only [N]; have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hM_gt : N ^ 2 < M := by dsimp only [M]; linarith
  have hM : 0 < M := lt_trans (sq_pos_of_pos hN) hM_gt
  have hθ₀ : θ₀ ∈ Ioo 0 π := jacTheta0_mem_Ioo hA hB
  have hGpos : 0 < Real.Gamma ((n : ℝ) + α + 1) :=
    Real.Gamma_pos_of_pos (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
  have hGαpos : 0 < Real.Gamma (α + 1) := Real.Gamma_pos_of_pos (by linarith)
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  let c : ℝ := Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ) * (2 : ℝ) ^ (-1 / 2 : ℝ) * N ^ (-α)
  have hc_pos : 0 < c := by positivity
  have hRHS_eq : Real.sqrt (2 * c ^ 2 / (π * N)) =
      Real.Gamma ((n : ℝ) + α + 1) / (Real.sqrt π * (n ! : ℝ)) * N ^ (-α - 1 / 2) := by
    have hRHS_pos : 0 < Real.Gamma ((n : ℝ) + α + 1) / (Real.sqrt π * (n ! : ℝ)) *
        N ^ (-α - 1 / 2) := by positivity
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) hRHS_pos.le]
    dsimp only [c]
    have h2 : ((2 : ℝ) ^ (-1 / 2 : ℝ)) ^ 2 = 1 / 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
    have hNpow : (N ^ (-α - 1 / 2)) ^ 2 = (N ^ (-α)) ^ 2 / N := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hN.le, ← Real.rpow_mul hN.le,
        ← Real.rpow_sub_one hN.ne']; congr 1; push_cast; ring
    rw [mul_pow, mul_pow, mul_pow, h2, hNpow, div_pow, div_pow, mul_pow, sq_sqrt Real.pi_pos.le]
    field_simp [Real.pi_pos.ne', hN.ne', hfac_pos.ne']
  rw [← hRHS_eq]
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · simp only [jacU, zero_div, Real.sin_zero, Real.zero_rpow (by linarith : α + 1 / 2 ≠ 0),
      zero_mul, abs_zero]
    exact sqrt_pos.mpr (by positivity)
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · simp only [jacU, Real.cos_pi_div_two, Real.zero_rpow (by linarith : β + 1 / 2 ≠ 0),
      mul_zero, zero_mul, abs_zero]
    exact sqrt_pos.mpr (by positivity)
  have hC₀_eq : (2 : ℝ) ^ (-(α + 1 / 2)) * (Real.Gamma ((n : ℝ) + α + 1) /
      (Real.Gamma (α + 1) * (n ! : ℝ))) = c * N ^ α / (2 ^ α * Real.Gamma (α + 1)) := by
    have hcN : c * N ^ α = Real.Gamma ((n : ℝ) + α + 1) / (n ! : ℝ) * (2 : ℝ) ^ (-1 / 2 : ℝ) := by
      dsimp only [c]
      rw [mul_assoc, ← Real.rpow_add hN, neg_add_cancel, Real.rpow_zero, mul_one]
    rw [hcN, show (2 : ℝ) ^ (-(α + 1 / 2)) = (2 : ℝ) ^ (-1 / 2 : ℝ) / (2 : ℝ) ^ α by
      rw [← Real.rpow_sub zero_lt_two]; congr 1; ring]
    field_simp [hGαpos.ne', hfac_pos.ne', (rpow_pos_of_pos zero_lt_two α).ne']
  obtain ⟨hu1, hu2, hu3, hu4⟩ := jacU_small_arg_limits hα₁ hα₂ hβ₁ hβ₂ n
  obtain ⟨hv1, hv2, hv3, hv4⟩ := besV_small_arg_limits hα₁ hα₂ hc_pos hN
  obtain ⟨heu_pos, hφu_lim, hRu_lim⟩ := prufer_small_arg_package hα₁ hα₂
    (by positivity : 0 < (2 : ℝ) ^ (-(α + 1 / 2)) *
      (Real.Gamma ((n : ℝ) + α + 1) / (Real.Gamma (α + 1) * (n ! : ℝ)))) hu1 hu2 hu3
  obtain ⟨hev_pos, hφv_lim, hRv_lim⟩ := prufer_small_arg_package hα₁ hα₂
    (by positivity : 0 < c * N ^ α / (2 ^ α * Real.Gamma (α + 1))) hv1 hv2 hv3
  obtain ⟨phi_u, hEu_pos, hcs_u, hpu_deriv, hDu_pos, hpu_q, hpu_0, hφ₀_lt_u⟩ :=
    exists_prufer_angle_pos_deriv hα₁ hα₂ hM isOpen_Ioo (convex_Ioo 0 θ₀) (fun _ h ↦ h.1)
      (Ioo_mem_nhdsGT hθ₀.1)
      (fun t ht ↦ hasDerivAt_jacU_and_ode α β n ⟨ht.1, ht.2.trans hθ₀.2⟩)
      (fun t ht ↦ ⟨hasDerivAt_jacPhi N A B ⟨ht.1, ht.2.trans hθ₀.2⟩,
        hasDerivAt_jacPhiDeriv A B ⟨ht.1, ht.2.trans hθ₀.2⟩⟩)
      (fun t ht ↦ jacPhi_pos hA hB ⟨ht.1, ht.2.trans hθ₀.2⟩)
      (fun t ht ↦ (jacPhiDeriv_sign hA hB ⟨ht.1, ht.2.trans hθ₀.2⟩).1 ht.2)
      (fun t ht ↦ jacKappaDeriv_neg hA hB ht) heu_pos hφu_lim
  obtain ⟨phi_v, hEv_pos, hcs_v, hpv_deriv, hDv_pos, hpv_q, hpv_0, hφ₀_lt_v⟩ :=
    exists_prufer_angle_pos_deriv hα₁ hα₂ (sq_pos_of_pos hN) isOpen_Ioi (convex_Ioi 0)
      (fun _ h ↦ h) self_mem_nhdsWithin
      (fun s hs ↦ hasDerivAt_besV_and_ode α c N hN hs)
      (fun s hs ↦ ⟨hasDerivAt_besPsi N A hs, hasDerivAt_besPsiDeriv A hs⟩)
      (fun s hs ↦ besPsi_pos hA hs)
      (fun s hs ↦ by
        have hs' : 0 < s := hs
        dsimp only [besPsiDeriv]
        exact div_neg_of_neg_of_pos (by linarith) (pow_pos hs' 3))
      (fun s hs ↦ (besKappa_bounds_and_deriv hN hA hs).2.2) hev_pos hφv_lim
  let Eu : ℝ → ℝ := fun t ↦ jacU α β n t ^ 2 + jacUDeriv α β n t ^ 2 / jacPhi N A B t
  let Ev : ℝ → ℝ := fun s ↦ besV α c N s ^ 2 + besVDeriv α c N s ^ 2 / besPsi N A s
  let κu : ℝ → ℝ := fun t ↦ -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t))
  let κv : ℝ → ℝ := fun s ↦ -besPsiDeriv A s / (besPsi N A s * Real.sqrt (besPsi N A s))
  have hphase_le := prufer_phase_le_of_kappa_eq hα₁ hα₂ hβ₁ hβ₂ n hpu_deriv hpv_deriv hDu_pos
    hpu_q hpv_q hpu_0 hpv_0 hu4 hv4
  have hpv_top : Tendsto phi_v atTop atTop := bes_phase_tendsto_atTop hN hA hpv_deriv
  obtain ⟨sφ, hsφ_mem, hpv_sφ, hsφ_pv, hsφ_mono, hsφ_deriv⟩ := exists_inv_strictMonoOn_open
    isOpen_Ioi (convex_Ioi 0) isOpen_Ioi hpv_deriv
    (fun s hs ↦ mul_pos (sqrt_pos.mpr (besPsi_pos hA hs)) (hDv_pos s hs)) hφ₀_lt_v
    fun y hy ↦ by
      obtain ⟨a, ha_pos, ha_lt⟩ :=
        ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0 from self_mem_nhdsWithin).and
          (hpv_0.eventually (Iio_mem_nhds hy))).exists
      obtain ⟨b, hb_gt_a, hb_gt⟩ := ((eventually_gt_atTop a).and
        (hpv_top.eventually (eventually_gt_atTop y))).exists
      have hsub : Icc a b ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le ha_pos h.1
      obtain ⟨s, hs, hfs⟩ := intermediate_value_Ioo hb_gt_a.le
        (fun τ hτ ↦ (hpv_deriv τ (hsub hτ)).continuousAt.continuousWithinAt) ⟨ha_lt, hb_gt⟩
      exact ⟨s, hsub (Ioo_subset_Icc_self hs), hfs⟩
  let σ : ℝ → ℝ := fun t ↦ sφ (phi_u t)
  have hσ_pos : ∀ t ∈ Ioo 0 θ₀, 0 < σ t := fun t ht ↦ hsφ_mem (phi_u t) (hφ₀_lt_u t ht)
  have hσ_eq : ∀ t ∈ Ioo 0 θ₀, phi_v (σ t) = phi_u t := fun t ht ↦ hpv_sφ (phi_u t) (hφ₀_lt_u t ht)
  have hκ_le : ∀ t ∈ Ioo 0 θ₀, κu t ≤ κv (σ t) := fun t ht ↦ by
    have hb := jacKappa_bounds (N := N) hA hB ht
    have hκv_0 : Tendsto κv atTop (𝓝 0) := by
      have h3 : Tendsto (fun s : ℝ ↦ s ^ 3) atTop atTop := tendsto_pow_atTop (by norm_num)
      refine squeeze_zero' (Filter.eventually_of_mem (eventually_gt_atTop 0) fun s hs ↦
          (besKappa_bounds_and_deriv hN hA hs).1.le) ?_
        ((tendsto_const_nhds (x := 2 * A / N ^ 3)).div_atTop h3)
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
      have hΨ : N ^ 2 ≤ besPsi N A s := by
        dsimp only [besPsi]; linarith [div_pos hA (sq_pos_of_pos hs)]
      have hden : N ^ 3 ≤ besPsi N A s * Real.sqrt (besPsi N A s) := by
        have : N ≤ Real.sqrt (besPsi N A s) :=
          (Real.sqrt_sq hN.le).symm.trans_le (Real.sqrt_le_sqrt hΨ)
        nlinarith [sq_nonneg N]
      dsimp only [κv, besPsiDeriv]
      rw [show -(-2 * A / s ^ 3) = 2 * A / s ^ 3 by ring, div_div, div_div]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (by rw [mul_comm (N ^ 3)]; exact mul_le_mul_of_nonneg_left hden (by positivity))
    have hκv_top : Tendsto κv (𝓝[>] 0) (𝓝 (2 / Real.sqrt A)) := by
      have ht2 : Tendsto (fun s : ℝ ↦ s ^ 2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2 : Continuous fun s : ℝ ↦ s ^ 2).tendsto 0).mono_left
          nhdsWithin_le_nhds
      have h0 := (tendsto_const_nhds (x := 2 / Real.sqrt A)).sub (hv4.mul ht2)
      rw [mul_zero, sub_zero] at h0
      exact h0.congr' (eventually_nhdsWithin_of_forall fun s (hs : 0 < s) ↦ by
        dsimp only [κv, A]; field_simp [hs.ne']; ring)
    obtain ⟨a, ha_pos, ha_gt⟩ :=
      ((show ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioi 0 from self_mem_nhdsWithin).and
        (hκv_top.eventually (Ioi_mem_nhds hb.2))).exists
    obtain ⟨b, hb_gt_a, hb_lt⟩ :=
      ((eventually_gt_atTop a).and (hκv_0.eventually (Iio_mem_nhds hb.1))).exists
    have hsub : Icc a b ⊆ Ioi 0 := fun _ h ↦ lt_of_lt_of_le ha_pos h.1
    obtain ⟨s₀, hs₀, hκeq⟩ := intermediate_value_Ioo' hb_gt_a.le
      (fun τ hτ ↦ (hasDerivAt_kappa (hasDerivAt_besPsi N A (hsub hτ))
        (hasDerivAt_besPsiDeriv A (hsub hτ))
        (besPsi_pos hA (hsub hτ))).continuousAt.continuousWithinAt)
      ⟨hb_lt, ha_gt⟩
    have hs₀_pos : 0 < s₀ := hsub (Ioo_subset_Icc_self hs₀)
    have hp_le : phi_v (σ t) ≤ phi_v s₀ := by
      rw [hσ_eq t ht]; exact hphase_le t ht s₀ hs₀_pos hκeq.symm
    have hσ_le : σ t ≤ s₀ := by
      by_contra hgt; push Not at hgt
      have hmono := strictMonoOn_of_deriv_pos (convex_Ioi 0)
        (fun s hs ↦ (hpv_deriv s hs).continuousAt.continuousWithinAt) fun s hs ↦ by
          have hs' : 0 < s := interior_subset hs
          rw [(hpv_deriv s hs').deriv]
          exact mul_pos (sqrt_pos.mpr (besPsi_pos hA hs')) (hDv_pos s hs')
      linarith [hmono hs₀_pos (hσ_pos t ht) hgt]
    have hanti : AntitoneOn κv (Ioi 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ioi 0)
        (fun s hs ↦ (hasDerivAt_kappa (hasDerivAt_besPsi N A hs) (hasDerivAt_besPsiDeriv A hs)
          (besPsi_pos hA hs)).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hasDerivAt_kappa (hasDerivAt_besPsi N A (interior_subset hs))
          (hasDerivAt_besPsiDeriv A (interior_subset hs))
          (besPsi_pos hA (interior_subset hs))).differentiableAt.differentiableWithinAt)
        fun s hs ↦ by
          have hs' : 0 < s := interior_subset hs
          rw [(hasDerivAt_kappa (hasDerivAt_besPsi N A hs') (hasDerivAt_besPsiDeriv A hs')
            (besPsi_pos hA hs')).deriv]
          exact (besKappa_bounds_and_deriv hN hA hs').2.2.le
    change -jacPhiDeriv A B t / (jacPhi N A B t * Real.sqrt (jacPhi N A B t)) ≤ κv (σ t)
    rw [← hκeq]; exact hanti (hσ_pos t ht) hs₀_pos hσ_le
  let L : ℝ → ℝ := fun t ↦ Real.log (Real.sqrt (Eu t)) - Real.log (Real.sqrt (Ev (σ t)))
  have hL_anti : AntitoneOn L (Ioo 0 θ₀) := by
    have hLd : ∀ t ∈ Ioo 0 θ₀, HasDerivAt L
        ((1 / 2 : ℝ) * Real.sqrt (jacPhi N A B t) * Real.cos (phi_u t) ^ 2 * (κu t - κv (σ t)) /
          (1 - (1 / 4 : ℝ) * κv (σ t) * Real.sin (2 * phi_v (σ t)))) t := fun t ht ↦ by
      have htπ : t ∈ Ioo 0 π := ⟨ht.1, ht.2.trans hθ₀.2⟩
      have hlu := (hasDerivAt_prufer_coords (hasDerivAt_jacU_and_ode α β n htπ).1
        (hasDerivAt_jacU_and_ode α β n htπ).2 (hasDerivAt_jacPhi N A B htπ)
        (jacPhi_pos hA hB htπ) (hEu_pos t ht)).1
      have hlv := (hasDerivAt_prufer_coords (hasDerivAt_besV_and_ode α c N hN (hσ_pos t ht)).1
        (hasDerivAt_besV_and_ode α c N hN (hσ_pos t ht)).2 (hasDerivAt_besPsi N A (hσ_pos t ht))
        (besPsi_pos hA (hσ_pos t ht)) (hEv_pos (σ t) (hσ_pos t ht))).1
      have hσd := (hsφ_deriv (phi_u t) (hφ₀_lt_u t ht)).comp t (hpu_deriv t ht)
      refine (hlu.sub (hlv.comp t hσd)).congr_deriv ?_
      dsimp only
      rw [(hcs_u t ht).1, (hcs_v (σ t) (hσ_pos t ht)).1, hσ_eq t ht]
      have hΨpos := besPsi_pos (N := N) hA (hσ_pos t ht)
      have hDv := hDv_pos (σ t) (hσ_pos t ht)
      rw [hσ_eq t ht] at hDv
      change (1 / 2 : ℝ) * κu t * Real.sqrt (jacPhi N A B t) * Real.cos (phi_u t) ^ 2 -
        (1 / 2 : ℝ) * κv (σ t) * Real.sqrt (besPsi N A (σ t)) * Real.cos (phi_u t) ^ 2 *
        ((Real.sqrt (besPsi N A (σ t)) * (1 - (1 / 4 : ℝ) * κv (σ t) *
          Real.sin (2 * phi_u t)))⁻¹ *
        (Real.sqrt (jacPhi N A B t) * (1 - (1 / 4 : ℝ) * κu t * Real.sin (2 * phi_u t)))) =
        (1 / 2 : ℝ) * Real.sqrt (jacPhi N A B t) * Real.cos (phi_u t) ^ 2 * (κu t - κv (σ t)) /
          (1 - (1 / 4 : ℝ) * κv (σ t) * Real.sin (2 * phi_u t))
      have hDv' : 1 - (1 / 4 : ℝ) * κv (σ t) * Real.sin (2 * phi_u t) ≠ 0 := hDv.ne'
      set a := Real.sqrt (jacPhi N A B t)
      set b := Real.sqrt (besPsi N A (σ t))
      set ku := κu t
      set kv := κv (σ t)
      set s2 := Real.sin (2 * phi_u t)
      have hbne : b ≠ 0 := (sqrt_pos.mpr hΨpos).ne'
      have hDv4 : 4 - kv * s2 ≠ 0 := by linarith [hDv]
      field_simp [hbne, hDv', hDv4]; ring
    exact antitoneOn_of_deriv_nonpos (convex_Ioo 0 θ₀)
      (fun t ht ↦ (hLd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hLd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hLd t ht').deriv]
        exact div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr (hκ_le t ht')))
          (hDv_pos (σ t) (hσ_pos t ht')).le
  have hσ_0 : Tendsto σ (𝓝[>] 0) (𝓝[>] 0) := by
    have hsφ_0 : Tendsto sφ (𝓝[>] φ₀) (𝓝[>] 0) := tendsto_inv_nhdsGT_zero (fun _ h ↦ h)
      hsφ_mem hsφ_pv hsφ_mono self_mem_nhdsWithin fun ε hε ↦
        ⟨ε / 2, half_pos hε, half_lt_self hε, hφ₀_lt_v (ε / 2) (half_pos hε),
          hφ₀_lt_v (ε / 2) (half_pos hε)⟩
    have hpu_gt : Tendsto phi_u (𝓝[>] 0) (𝓝[>] φ₀) := tendsto_nhdsWithin_iff.mpr
      ⟨hpu_0, Filter.eventually_of_mem (Ioo_mem_nhdsGT hθ₀.1) fun t ht ↦ hφ₀_lt_u t ht⟩
    exact hsφ_0.comp hpu_gt
  have hratio_lim : Tendsto (fun t ↦ Real.sqrt (Eu t) / Real.sqrt (Ev (σ t)))
      (𝓝[>] 0) (𝓝 ((N / Real.sqrt M) ^ (α + 1 / 2))) := by
    have hα1 : 0 < α + 1 := by linarith
    have hσ_div : Tendsto (fun t ↦ σ t / t) (𝓝[>] 0) (𝓝 (Real.sqrt M / N)) := by
      have hsq := (hpu_q.div (hpv_q.comp hσ_0) (by positivity)).sqrt
      rw [show 3 * M / (4 * Real.sqrt A * (α + 1)) / (3 * N ^ 2 / (4 * Real.sqrt A * (α + 1))) =
          M / N ^ 2 by field_simp [hA.ne', (sqrt_pos.mpr hA).ne', hN.ne', hα1.ne'],
        Real.sqrt_div hM.le, Real.sqrt_sq hN.le] at hsq
      refine hsq.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hθ₀.1] with t ht
      have hσp := hσ_pos t ht
      dsimp only [Function.comp_apply, Pi.div_apply]; rw [hσ_eq t ht]
      have hpos : 0 < phi_u t - φ₀ := sub_pos.mpr (hφ₀_lt_u t ht)
      rw [show (phi_u t - φ₀) / t ^ 2 / ((phi_u t - φ₀) / σ t ^ 2) = (σ t / t) ^ 2 by
        field_simp [ht.1.ne', hσp.ne', hpos.ne'], Real.sqrt_sq (div_pos hσp ht.1).le]
    have hpow := (hσ_div.rpow_const (p := -(α + 1 / 2)) (Or.inl (by positivity)))
    rw [Real.div_rpow (sqrt_pos.mpr hM).le hN.le, Real.rpow_neg (sqrt_pos.mpr hM).le,
      Real.rpow_neg hN.le, inv_div_inv, ← Real.div_rpow hN.le (sqrt_pos.mpr hM).le] at hpow
    have hC₀_pos : 0 < c * N ^ α / (2 ^ α * Real.Gamma (α + 1)) *
        Real.sqrt (1 + (α + 1 / 2) ^ 2 / A) := by positivity
    rw [hC₀_eq] at hRu_lim
    have hquot := (hRu_lim.div (hRv_lim.comp hσ_0) hC₀_pos.ne').mul hpow
    rw [div_self hC₀_pos.ne', one_mul] at hquot
    refine hquot.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hθ₀.1] with t ht
    have hσp := hσ_pos t ht
    dsimp only [Function.comp_apply, Pi.div_apply]
    change t ^ (-(α + 1 / 2)) * Real.sqrt (Eu t) / ((σ t) ^ (-(α + 1 / 2)) * Real.sqrt (Ev (σ t))) *
        (σ t / t) ^ (-(α + 1 / 2)) = Real.sqrt (Eu t) / Real.sqrt (Ev (σ t))
    set ru : ℝ := Real.sqrt (Eu t)
    set rv : ℝ := Real.sqrt (Ev (σ t))
    rw [Real.div_rpow hσp.le ht.1.le]
    field_simp [(rpow_pos_of_pos ht.1 _).ne', (rpow_pos_of_pos hσp _).ne']
  have hfac_pos : 0 < (N / Real.sqrt M) ^ (α + 1 / 2) :=
    rpow_pos_of_pos (div_pos hN (sqrt_pos.mpr hM)) _
  have hEu_bd : ∀ t ∈ Ioo 0 θ₀,
      Real.sqrt (Eu t) ≤ (N / Real.sqrt M) ^ (α + 1 / 2) * Real.sqrt (2 * c ^ 2 / (π * N)) :=
    fun t ht ↦ by
      have hrat_le :
          Real.sqrt (Eu t) / Real.sqrt (Ev (σ t)) ≤ (N / Real.sqrt M) ^ (α + 1 / 2) := by
        have hL_le : L t ≤ Real.log ((N / Real.sqrt M) ^ (α + 1 / 2)) :=
          ge_of_tendsto ((hratio_lim.log hfac_pos.ne').congr'
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT hθ₀.1) fun τ hτ ↦
              Real.log_div (sqrt_pos.mpr (hEu_pos τ hτ)).ne'
                (sqrt_pos.mpr (hEv_pos (σ τ) (hσ_pos τ hτ))).ne'))
            (Filter.eventually_of_mem (Ioo_mem_nhdsGT ht.1) fun τ hτ ↦
              hL_anti ⟨hτ.1, hτ.2.trans ht.2⟩ ht hτ.2.le)
        dsimp only [L] at hL_le
        rw [← Real.log_div (sqrt_pos.mpr (hEu_pos t ht)).ne'
          (sqrt_pos.mpr (hEv_pos (σ t) (hσ_pos t ht))).ne'] at hL_le
        exact (Real.log_le_log_iff (div_pos (sqrt_pos.mpr (hEu_pos t ht))
          (sqrt_pos.mpr (hEv_pos (σ t) (hσ_pos t ht)))) hfac_pos).mp hL_le
      calc Real.sqrt (Eu t)
          = Real.sqrt (Eu t) / Real.sqrt (Ev (σ t)) * Real.sqrt (Ev (σ t)) :=
              (div_mul_cancel₀ _ (sqrt_pos.mpr (hEv_pos (σ t) (hσ_pos t ht))).ne').symm
        _ ≤ (N / Real.sqrt M) ^ (α + 1 / 2) * Real.sqrt (2 * c ^ 2 / (π * N)) :=
              mul_le_mul hrat_le
                (Real.sqrt_le_sqrt (bes_soninEnergy_le_lim hα₁ hα₂ hN (hσ_pos t ht)))
                (Real.sqrt_nonneg _) hfac_pos.le
  have hEu_θ₀_lt : Real.sqrt (Eu θ₀) < Real.sqrt (2 * c ^ 2 / (π * N)) := by
    have hcont : ContinuousAt (fun t ↦ Real.sqrt (Eu t)) θ₀ :=
      (hasDerivAt_soninEnergy (hasDerivAt_jacU_and_ode α β n hθ₀).1
        (hasDerivAt_jacU_and_ode α β n hθ₀).2 (hasDerivAt_jacPhi N A B hθ₀)
        (jacPhi_pos hA hB hθ₀)).continuousAt.sqrt
    have hle : Real.sqrt (Eu θ₀) ≤
        (N / Real.sqrt M) ^ (α + 1 / 2) * Real.sqrt (2 * c ^ 2 / (π * N)) :=
      le_of_tendsto (hcont.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT hθ₀.1) fun t ht ↦ hEu_bd t ht)
    have hfac_lt : (N / Real.sqrt M) ^ (α + 1 / 2) < 1 :=
      Real.rpow_lt_one (div_pos hN (sqrt_pos.mpr hM)).le
        ((div_lt_one (sqrt_pos.mpr hM)).mpr
          ((Real.sqrt_sq hN.le).symm.trans_lt (Real.sqrt_lt_sqrt (sq_nonneg N) hM_gt)))
        (by linarith)
    have hlim_pos : 0 < Real.sqrt (2 * c ^ 2 / (π * N)) :=
      sqrt_pos.mpr (div_pos (mul_pos two_pos (sq_pos_of_pos hc_pos)) (mul_pos Real.pi_pos hN))
    calc Real.sqrt (Eu θ₀)
        ≤ (N / Real.sqrt M) ^ (α + 1 / 2) * Real.sqrt (2 * c ^ 2 / (π * N)) := hle
      _ < 1 * Real.sqrt (2 * c ^ 2 / (π * N)) := mul_lt_mul_of_pos_right hfac_lt hlim_pos
      _ = Real.sqrt (2 * c ^ 2 / (π * N)) := one_mul _
  have hEu_le_θ₀ : Eu θ ≤ Eu θ₀ := jac_soninEnergy_le_theta0 hα₁ hα₂ hβ₁ hβ₂ n ⟨hθ_pos, hθ_lt⟩
  have hu2_le : jacU α β n θ ^ 2 ≤ Eu θ :=
    le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (jacPhi_pos hA hB ⟨hθ_pos, hθ_lt⟩).le)
  calc |jacU α β n θ| = Real.sqrt (jacU α β n θ ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (Eu θ₀) := Real.sqrt_le_sqrt (hu2_le.trans hEu_le_θ₀)
    _ < Real.sqrt (2 * c ^ 2 / (π * N)) := hEu_θ₀_lt

end PruferComparison

section PublicTheorems

private lemma continuous_ring_choose (k : ℕ) : Continuous fun r : ℝ ↦ Ring.choose r k := by
  have hfun : (fun r : ℝ ↦ Ring.choose r k) =
      fun r ↦ (ascPochhammer ℝ k).eval (r - (k : ℝ) + 1) / (k ! : ℝ) := by
    ext r
    have h1 : (k ! : ℝ) * Ring.multichoose (r - (k : ℝ) + 1) k =
        (ascPochhammer ℕ k).smeval (r - (k : ℝ) + 1) := by
      simpa [nsmul_eq_mul] using
        Ring.factorial_nsmul_multichoose_eq_ascPochhammer (r - (k : ℝ) + 1) k
    rw [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval,
      show r - (k : ℝ) + 1 + (k : ℝ) - 1 = r by ring] at h1
    have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk]; linarith
  rw [hfun]
  exact ((ascPochhammer ℝ k).continuous.comp (by fun_prop)).div_const _

private lemma continuous_eval_jacobiPoly_param (n : ℕ) (x : ℝ) :
    Continuous fun p : ℝ × ℝ ↦ (jacobiPoly ℝ p.1 p.2 n).eval x := by
  have hfun : (fun p : ℝ × ℝ ↦ (jacobiPoly ℝ p.1 p.2 n).eval x) = fun p ↦
      ∑ k ∈ Finset.range (n + 1),
        (Ring.choose (p.1 + (n : ℝ)) k * Ring.choose (p.2 + (n : ℝ)) (n - k)) *
          ((2 : ℝ)⁻¹ * (x - 1)) ^ (n - k) * ((2 : ℝ)⁻¹ * (x + 1)) ^ k := by
    ext p
    rw [jacobiPoly_def, ← coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [coe_evalRingHom]
  rw [hfun]
  have hterm : ∀ k : ℕ, Continuous fun p : ℝ × ℝ ↦
      (Ring.choose (p.1 + (n : ℝ)) k * Ring.choose (p.2 + (n : ℝ)) (n - k)) *
        ((2 : ℝ)⁻¹ * (x - 1)) ^ (n - k) * ((2 : ℝ)⁻¹ * (x + 1)) ^ k := fun k ↦ by
    have h1 : Continuous fun p : ℝ × ℝ ↦ Ring.choose (p.1 + (n : ℝ)) k :=
      (continuous_ring_choose k).comp (continuous_fst.add continuous_const)
    have h2 : Continuous fun p : ℝ × ℝ ↦ Ring.choose (p.2 + (n : ℝ)) (n - k) :=
      (continuous_ring_choose (n - k)).comp (continuous_snd.add continuous_const)
    exact ((h1.mul h2).mul continuous_const).mul continuous_const
  suffices ∀ s : Finset ℕ, Continuous fun p : ℝ × ℝ ↦ ∑ k ∈ s,
      (Ring.choose (p.1 + (n : ℝ)) k * Ring.choose (p.2 + (n : ℝ)) (n - k)) *
        ((2 : ℝ)⁻¹ * (x - 1)) ^ (n - k) * ((2 : ℝ)⁻¹ * (x + 1)) ^ k from this _
  intro s
  induction s using Finset.cons_induction with
  | empty => simpa using continuous_const
  | cons a s ha ih =>
    simp only [Finset.sum_cons]
    exact (hterm a).add ih

/-- Strict interior Chow–Gatteschi–Wong Bernstein-type inequality for Jacobi polynomials on
`(-1 / 2, 1 / 2)² × [0, π]`. -/
theorem sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_lt {α β : ℝ}
    (hα₁ : -1 / 2 < α) (hα₂ : α < 1 / 2) (hβ₁ : -1 / 2 < β) (hβ₂ : β < 1 / 2)
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| <
      Real.Gamma ((n : ℝ) + max α β + 1) / (Real.sqrt π * (n ! : ℝ)) *
        ((n : ℝ) + (α + β + 1) / 2) ^ (-max α β - 1 / 2) := by
  have hsin_nn : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1])
    (by linarith [hθ.2, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (θ / 2) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  rcases le_total β α with hβα | hαβ
  · rw [max_eq_left hβα]
    have hlt := jacobi_bernstein_interior_alpha hα₁ hα₂ hβ₁ hβ₂ n hθ
    dsimp only [jacU] at hlt
    rwa [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hsin_nn _),
      abs_of_nonneg (Real.rpow_nonneg hcos_nn _)] at hlt
  · rw [max_eq_right hαβ]
    have hθ' : π - θ ∈ Icc 0 π := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hlt := jacobi_bernstein_interior_alpha hβ₁ hβ₂ hα₁ hα₂ n hθ'
    dsimp only [jacU] at hlt
    rw [show (π - θ) / 2 = π / 2 - θ / 2 by ring, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub,
      Real.cos_pi_sub, jacobiPoly_eval_neg, abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_nonneg (Real.rpow_nonneg hcos_nn _),
      abs_of_nonneg (Real.rpow_nonneg hsin_nn _), mul_comm (Real.cos (θ / 2) ^ (β + 1 / 2)),
      add_comm β α] at hlt
    exact hlt

/-- **Chow–Gatteschi–Wong (1994) Bernstein-type inequality** for Jacobi polynomials (Gamma-ratio
form) on `[-1 / 2, 1 / 2]² × [0, π]`. -/
theorem sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le {α β : ℝ}
    (hα₁ : -1 / 2 ≤ α) (hα₂ : α ≤ 1 / 2) (hβ₁ : -1 / 2 ≤ β) (hβ₂ : β ≤ 1 / 2)
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤
      Real.Gamma ((n : ℝ) + max α β + 1) / (Real.sqrt π * (n ! : ℝ)) *
        ((n : ℝ) + (α + β + 1) / 2) ^ (-max α β - 1 / 2) := by
  by_cases hcorner : n = 0 ∧ α = -1 / 2 ∧ β = -1 / 2
  · rcases hcorner with ⟨rfl, rfl, rfl⟩
    have h0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
    have h1 : -(-1 / 2 : ℝ) - 1 / 2 = 0 := by norm_num
    rw [max_self, h0, h1, Real.rpow_zero, Real.rpow_zero, Real.rpow_zero, jacobiPoly_zero,
      eval_one, abs_one, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
      mul_one, mul_one, mul_one, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
      div_self (sqrt_pos.mpr Real.pi_pos).ne']
  have hNpos : 0 < (n : ℝ) + (α + β + 1) / 2 := by
    by_contra hle; push Not at hle
    have hn0 : n = 0 := by
      by_contra hne
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
      linarith
    subst hn0; simp only [Nat.cast_zero, zero_add] at hle
    exact hcorner ⟨rfl, by linarith, by linarith⟩
  have hIoo : ∀ t ∈ Ioo 0 π, Real.sin (t / 2) ^ (α + 1 / 2) * Real.cos (t / 2) ^ (β + 1 / 2) *
      |(jacobiPoly ℝ α β n).eval (Real.cos t)| ≤
      Real.Gamma ((n : ℝ) + max α β + 1) / (Real.sqrt π * (n ! : ℝ)) *
        ((n : ℝ) + (α + β + 1) / 2) ^ (-max α β - 1 / 2) := fun t ht ↦ by
    let r : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
    let p : ℕ → ℝ × ℝ := fun k ↦ (r k * α, r k * β)
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      have h0 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      rwa [sub_zero] at h1
    have hp_lim : Tendsto p atTop (𝓝 (α, β)) := by
      have h1 : Tendsto (fun k ↦ r k * α) atTop (𝓝 α) := by simpa using hr_lim.mul_const α
      have h2 : Tendsto (fun k ↦ r k * β) atTop (𝓝 β) := by simpa using hr_lim.mul_const β
      exact h1.prodMk_nhds h2
    have hsin_pos : 0 < Real.sin (t / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2, Real.pi_pos])
    have hcos_pos : 0 < Real.cos (t / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2]⟩
    have hL_cont : ContinuousAt (fun q : ℝ × ℝ ↦ Real.sin (t / 2) ^ (q.1 + 1 / 2) *
        Real.cos (t / 2) ^ (q.2 + 1 / 2) * |(jacobiPoly ℝ q.1 q.2 n).eval (Real.cos t)|) (α, β) :=
      (((continuousAt_const.rpow (continuousAt_fst.add continuousAt_const)
          (Or.inl hsin_pos.ne')).mul
        (continuousAt_const.rpow (continuousAt_snd.add continuousAt_const)
          (Or.inl hcos_pos.ne'))).mul
        ((continuous_eval_jacobiPoly_param n (Real.cos t)).continuousAt.abs))
    have hR_cont : ContinuousAt (fun q : ℝ × ℝ ↦ Real.Gamma ((n : ℝ) + max q.1 q.2 + 1) /
        (Real.sqrt π * (n ! : ℝ)) * ((n : ℝ) + (q.1 + q.2 + 1) / 2) ^ (-max q.1 q.2 - 1 / 2))
        (α, β) := by
      have hG_arg : (n : ℝ) + max α β + 1 > 0 := by
        have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [le_max_left α β]
      have hG : ContinuousAt (fun q : ℝ × ℝ ↦ Real.Gamma ((n : ℝ) + max q.1 q.2 + 1)) (α, β) :=
        (Real.differentiableAt_Gamma
          fun m hm ↦ by linarith [Nat.cast_nonneg (α := ℝ) m]).continuousAt.comp
          (show ContinuousAt (fun q : ℝ × ℝ ↦ (n : ℝ) + max q.1 q.2 + 1) (α, β) by fun_prop)
      have hpow : ContinuousAt (fun q : ℝ × ℝ ↦
          ((n : ℝ) + (q.1 + q.2 + 1) / 2) ^ (-max q.1 q.2 - 1 / 2)) (α, β) :=
        ContinuousAt.rpow (by fun_prop) (by fun_prop) (Or.inl hNpos.ne')
      exact (hG.div_const _).mul hpow
    refine le_of_tendsto_of_tendsto (hL_cont.tendsto.comp hp_lim) (hR_cont.tendsto.comp hp_lim)
      (Eventually.of_forall fun k ↦ ?_)
    have hr_pos : 0 < r k := by
      dsimp only [r]; have : (2 : ℝ) ≤ (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      rw [sub_pos, div_lt_one (by positivity)]; linarith
    have hr_lt : r k < 1 := by
      dsimp only [r]; linarith [div_pos one_pos (by positivity : (0 : ℝ) < (k : ℝ) + 2)]
    exact (sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_lt
      (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith) n (Ioo_subset_Icc_self ht)).le
  have hRHS_nn : 0 ≤ Real.Gamma ((n : ℝ) + max α β + 1) / (Real.sqrt π * (n ! : ℝ)) *
      ((n : ℝ) + (α + β + 1) / 2) ^ (-max α β - 1 / 2) := by
    have hG : 0 < Real.Gamma ((n : ℝ) + max α β + 1) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n, le_max_left α β])
    have hfac : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
    positivity
  have hhalf0 : (-1 / 2 : ℝ) + 1 / 2 = 0 := by norm_num
  rcases eq_or_lt_of_le hθ.1 with rfl | hθ_pos
  · rcases eq_or_lt_of_le hα₁ with rfl | hα_gt
    · have hc : ContinuousAt (fun t : ℝ ↦ Real.cos (t / 2) ^ (β + 1 / 2) *
          |(jacobiPoly ℝ (-1 / 2) β n).eval (Real.cos t)|) 0 :=
        (((Real.continuous_cos.comp (continuous_id.div_const 2)).continuousAt.rpow
          continuousAt_const (Or.inl (by norm_num : Real.cos (0 / 2) ≠ 0))).mul
          (((jacobiPoly ℝ (-1 / 2) β n).continuous.comp Real.continuous_cos).continuousAt.abs))
      have hlim := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT Real.pi_pos) fun t ht ↦ by
          have := hIoo t ht; rw [hhalf0, Real.rpow_zero, one_mul] at this; exact this)
      rw [hhalf0, Real.rpow_zero, one_mul]; exact hlim
    · rw [zero_div, Real.sin_zero, Real.zero_rpow (by linarith), zero_mul, zero_mul]
      exact hRHS_nn
  rcases eq_or_lt_of_le hθ.2 with rfl | hθ_lt
  · rcases eq_or_lt_of_le hβ₁ with rfl | hβ_gt
    · have hc : ContinuousAt (fun t : ℝ ↦ Real.sin (t / 2) ^ (α + 1 / 2) *
          |(jacobiPoly ℝ α (-1 / 2) n).eval (Real.cos t)|) π :=
        (((Real.continuous_sin.comp (continuous_id.div_const 2)).continuousAt.rpow
          continuousAt_const (Or.inl (by simp [Real.sin_pi_div_two]))).mul
          (((jacobiPoly ℝ α (-1 / 2) n).continuous.comp Real.continuous_cos).continuousAt.abs))
      have hlim := le_of_tendsto (hc.tendsto.mono_left nhdsWithin_le_nhds)
        (Filter.eventually_of_mem (Ioo_mem_nhdsLT Real.pi_pos) fun t ht ↦ by
          have := hIoo t ht; rw [hhalf0, Real.rpow_zero, mul_one] at this; exact this)
      rw [hhalf0, Real.rpow_zero, mul_one]; exact hlim
    · rw [Real.cos_pi_div_two, Real.zero_rpow (by linarith), mul_zero, zero_mul]
      exact hRHS_nn
  exact hIoo θ ⟨hθ_pos, hθ_lt⟩

/-- **Chow–Gatteschi–Wong (1994) Bernstein-type inequality** in generalized binomial form. -/
theorem sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le_choose {α β : ℝ}
    (hα₁ : -1 / 2 ≤ α) (hα₂ : α ≤ 1 / 2) (hβ₁ : -1 / 2 ≤ β) (hβ₂ : β ≤ 1 / 2)
    (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    Real.sin (θ / 2) ^ (α + 1 / 2) * Real.cos (θ / 2) ^ (β + 1 / 2) *
        |(jacobiPoly ℝ α β n).eval (Real.cos θ)| ≤
      Real.Gamma (max α β + 1) / Real.Gamma (1 / 2) * Ring.choose ((n : ℝ) + max α β) n *
        ((n : ℝ) + (α + β + 1) / 2) ^ (-max α β - 1 / 2) := by
  have h := sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le hα₁ hα₂ hβ₁ hβ₂ n hθ
  have hq : -1 < max α β := by linarith [le_max_left α β]
  have hch : Ring.choose ((n : ℝ) + max α β) n =
      Real.Gamma ((n : ℝ) + max α β + 1) / (Real.Gamma (max α β + 1) * (n ! : ℝ)) := by
    have h1 := (jacobiPoly_eval_one_gamma_and_deriv (β := 0) hq n).1
    rw [eval_one_jacobiPoly, add_comm (max α β)] at h1; exact h1
  have hGq : Real.Gamma (max α β + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  rw [hch, Real.Gamma_one_half_eq]
  convert h using 2
  field_simp [hGq, (sqrt_pos.mpr Real.pi_pos).ne', (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Algebraic `x ∈ [-1, 1]` form of the Chow–Gatteschi–Wong Bernstein-type inequality. -/
theorem one_sub_rpow_mul_one_add_rpow_mul_abs_jacobiPoly_le {α β : ℝ}
    (hα₁ : -1 / 2 ≤ α) (hα₂ : α ≤ 1 / 2) (hβ₁ : -1 / 2 ≤ β) (hβ₂ : β ≤ 1 / 2)
    (n : ℕ) {x : ℝ} (hx : x ∈ Icc (-1) 1) :
    (1 - x) ^ (α / 2 + 1 / 4) * (1 + x) ^ (β / 2 + 1 / 4) * |(jacobiPoly ℝ α β n).eval x| ≤
      (2 : ℝ) ^ ((α + β + 1) / 2) *
        (Real.Gamma ((n : ℝ) + max α β + 1) / (Real.sqrt π * (n ! : ℝ))) *
        ((n : ℝ) + (α + β + 1) / 2) ^ (-max α β - 1 / 2) := by
  set θ : ℝ := Real.arccos x
  have hθ : θ ∈ Icc 0 π := ⟨Real.arccos_nonneg x, Real.arccos_le_pi x⟩
  have hcosθ : Real.cos θ = x := Real.cos_arccos hx.1 hx.2
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hsin_eq : Real.sin (θ / 2) = ((1 - x) / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by linarith [hx.2]) hsin_nn,
      Real.sin_sq_eq_half_sub, show 2 * (θ / 2) = θ by ring, hcosθ]; ring
  have hcos_eq : Real.cos (θ / 2) = ((1 + x) / 2) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    symm
    rw [Real.sqrt_eq_iff_eq_sq (by linarith [hx.1]) hcos_nn,
      Real.cos_sq, show 2 * (θ / 2) = θ by ring, hcosθ]; ring
  have h1 : Real.sin (θ / 2) ^ (α + 1 / 2) =
      (1 - x) ^ (α / 2 + 1 / 4) / (2 : ℝ) ^ (α / 2 + 1 / 4) := by
    rw [hsin_eq, ← Real.rpow_mul (by linarith [hx.2]),
      show (1 / 2 : ℝ) * (α + 1 / 2) = α / 2 + 1 / 4 by ring,
      Real.div_rpow (by linarith [hx.2]) zero_le_two]
  have h2 : Real.cos (θ / 2) ^ (β + 1 / 2) =
      (1 + x) ^ (β / 2 + 1 / 4) / (2 : ℝ) ^ (β / 2 + 1 / 4) := by
    rw [hcos_eq, ← Real.rpow_mul (by linarith [hx.1]),
      show (1 / 2 : ℝ) * (β + 1 / 2) = β / 2 + 1 / 4 by ring,
      Real.div_rpow (by linarith [hx.1]) zero_le_two]
  have hmain := sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le hα₁ hα₂ hβ₁ hβ₂ n hθ
  rw [hcosθ, h1, h2] at hmain
  have h2pow : (2 : ℝ) ^ ((α + β + 1) / 2) =
      (2 : ℝ) ^ (α / 2 + 1 / 4) * (2 : ℝ) ^ (β / 2 + 1 / 4) := by
    rw [← Real.rpow_add zero_lt_two]; congr 1; ring
  have hmul := mul_le_mul_of_nonneg_left hmain (rpow_pos_of_pos zero_lt_two ((α + β + 1) / 2)).le
  calc (1 - x) ^ (α / 2 + 1 / 4) * (1 + x) ^ (β / 2 + 1 / 4) * |(jacobiPoly ℝ α β n).eval x|
      = (2 : ℝ) ^ ((α + β + 1) / 2) *
          ((1 - x) ^ (α / 2 + 1 / 4) / (2 : ℝ) ^ (α / 2 + 1 / 4) *
            ((1 + x) ^ (β / 2 + 1 / 4) / (2 : ℝ) ^ (β / 2 + 1 / 4)) *
            |(jacobiPoly ℝ α β n).eval x|) := by
        rw [h2pow]; field_simp [(rpow_pos_of_pos zero_lt_two _).ne']
    _ ≤ _ := by simpa [mul_assoc] using hmul

/-- Antonov–Holshevnikov / Chow–Gatteschi–Wong inequality for Legendre polynomials
`P_n^{(0, 0)}`. -/
theorem sin_rpow_half_mul_abs_legendre_le (n : ℕ) {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    Real.sin θ ^ (1 / 2 : ℝ) * |(jacobiPoly ℝ 0 0 n).eval (Real.cos θ)| ≤
      Real.sqrt (2 / π) * ((n : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ) := by
  have h := sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le
    (α := 0) (β := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num) n hθ
  have hsin_nn : 0 ≤ Real.sin (θ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hθ.1]) (by linarith [hθ.2, Real.pi_pos])
  have hcos_nn : 0 ≤ Real.cos (θ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩
  have hsinθ : Real.sin θ ^ (1 / 2 : ℝ) =
      Real.sqrt 2 * (Real.sin (θ / 2) ^ (1 / 2 : ℝ) * Real.cos (θ / 2) ^ (1 / 2 : ℝ)) := by
    calc Real.sin θ ^ (1 / 2 : ℝ)
        = Real.sin (2 * (θ / 2)) ^ (1 / 2 : ℝ) := by congr 2; ring
      _ = (2 * Real.sin (θ / 2) * Real.cos (θ / 2)) ^ (1 / 2 : ℝ) := by rw [Real.sin_two_mul]
      _ = Real.sqrt 2 * (Real.sin (θ / 2) ^ (1 / 2 : ℝ) * Real.cos (θ / 2) ^ (1 / 2 : ℝ)) := by
          rw [Real.mul_rpow (by positivity) hcos_nn, Real.mul_rpow zero_le_two hsin_nn,
            ← Real.sqrt_eq_rpow, mul_assoc]
  have hG : Real.Gamma ((n : ℝ) + 0 + 1) / (Real.sqrt π * (n ! : ℝ)) = 1 / Real.sqrt π := by
    rw [add_zero, Real.Gamma_nat_eq_factorial]
    field_simp [(sqrt_pos.mpr Real.pi_pos).ne', Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)]
  simp only [zero_add, max_self, neg_zero, zero_sub] at h
  rw [hG] at h
  have hmul := mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)
  rw [← neg_div] at hmul
  rw [hsinθ, mul_assoc]
  calc Real.sqrt 2 * (Real.sin (θ / 2) ^ (1 / 2 : ℝ) * Real.cos (θ / 2) ^ (1 / 2 : ℝ) *
          |(jacobiPoly ℝ 0 0 n).eval (Real.cos θ)|)
      ≤ Real.sqrt 2 * (1 / Real.sqrt π * ((n : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ)) := hmul
    _ = Real.sqrt (2 / π) * ((n : ℝ) + 1 / 2) ^ (-1 / 2 : ℝ) := by
        rw [Real.sqrt_div zero_le_two]; ring

/-- Bernstein's classical inequality `(sin θ)^(1/2) |P_n(cos θ)| ≤ √(2 / π) · n^(-1/2)` for
Legendre polynomials (`n ≥ 1`). -/
theorem sin_rpow_half_mul_abs_legendre_le_bernstein {n : ℕ} (hn : 1 ≤ n)
    {θ : ℝ} (hθ : θ ∈ Icc 0 π) :
    Real.sin θ ^ (1 / 2 : ℝ) * |(jacobiPoly ℝ 0 0 n).eval (Real.cos θ)| ≤
      Real.sqrt (2 / π) * (n : ℝ) ^ (-1 / 2 : ℝ) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine (sin_rpow_half_mul_abs_legendre_le n hθ).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hn_pos (by linarith) (by norm_num)) (Real.sqrt_nonneg _)

/-- Boundary sharpness witness: equality holds in `sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le` at
`α = β = -1 / 2`, `θ = 0` for every degree `n : ℕ`. -/
theorem jacobiPoly_bernstein_eq_neg_one_half_zero (n : ℕ) :
    Real.sin (0 / 2) ^ ((-1 / 2 : ℝ) + 1 / 2) * Real.cos (0 / 2) ^ ((-1 / 2 : ℝ) + 1 / 2) *
        |(jacobiPoly ℝ (-1 / 2) (-1 / 2) n).eval (Real.cos 0)| =
      Real.Gamma ((n : ℝ) + max (-1 / 2 : ℝ) (-1 / 2) + 1) / (Real.sqrt π * (n ! : ℝ)) *
        ((n : ℝ) + ((-1 / 2 : ℝ) + (-1 / 2) + 1) / 2) ^ (-max (-1 / 2 : ℝ) (-1 / 2) - 1 / 2) := by
  have h1 := (jacobiPoly_eval_one_gamma_and_deriv (α := -1 / 2) (β := -1 / 2) (by norm_num) n).1
  have hGpos : 0 < Real.Gamma ((n : ℝ) + (-1 / 2 : ℝ) + 1) :=
    Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  simp only [max_self, show (-1 / 2 : ℝ) + 1 / 2 = 0 by norm_num,
    show -(-1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, Real.rpow_zero, one_mul, mul_one, Real.cos_zero]
  rw [h1, show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.Gamma_one_half_eq,
    abs_of_pos (by positivity)]

/-- Boundary sharpness witness: equality holds in `sin_rpow_mul_cos_rpow_mul_abs_jacobiPoly_le` at
`α = β = 1 / 2`, `n = 0`, `θ = π / 2`. -/
theorem jacobiPoly_bernstein_eq_one_half_zero :
    Real.sin ((π / 2) / 2) ^ ((1 / 2 : ℝ) + 1 / 2) *
        Real.cos ((π / 2) / 2) ^ ((1 / 2 : ℝ) + 1 / 2) *
        |(jacobiPoly ℝ (1 / 2) (1 / 2) 0).eval (Real.cos (π / 2))| =
      Real.Gamma ((0 : ℕ) + max (1 / 2 : ℝ) (1 / 2) + 1) / (Real.sqrt π * ((0 : ℕ)! : ℝ)) *
        ((0 : ℕ) + ((1 / 2 : ℝ) + (1 / 2) + 1) / 2) ^ (-max (1 / 2 : ℝ) (1 / 2) - 1 / 2) := by
  have hG : Real.Gamma ((1 / 2 : ℝ) + 1) = (1 / 2 : ℝ) * Real.sqrt π := by
    rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
  simp only [max_self, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one,
    jacobiPoly_zero, eval_one, abs_one, mul_one, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
    show -(1 / 2 : ℝ) - 1 / 2 = -1 by norm_num, show (π / 2) / 2 = π / 4 by ring, Real.rpow_one,
    Real.sin_pi_div_four, Real.cos_pi_div_four, hG]
  field_simp [(sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt zero_le_two]
  norm_num

end PublicTheorems

end Polynomial

end
