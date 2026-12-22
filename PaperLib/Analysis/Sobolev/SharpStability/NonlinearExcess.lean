module

public import PaperLib.Analysis.Sobolev.SharpEuclidean.Inequality
public import PaperLib.Analysis.Sobolev.SharpStability.TalentiVariational

import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.MeasureTheory.Function.Holder

/-!
# Nonlinear Gradient Excess and Critical `L^{p*}` Taylor Bounds in `D^{1,p}_0(ℝⁿ)`

This module establishes the nonlinear gradient Taylor excess lower bound and the critical `L^{p*}`
Taylor upper bound around `TauCeti.talentiProfileD1p0` on `EuclideanSpace ℝ (Fin n)` across the
Figalli–Zhang exponent range `2 ≤ n` and `2n / (n + 2) < p < n` (equivalently `1 < p < n` and
`2 < sobolevConjugate n p`).

## Main declarations

* `TauCeti.one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt`:
  algebraic equivalence showing `2n / (n + 2) < p < n` (`2 ≤ n`) implies `1 < p` and
  `2 < sobolevConjugate n p`.
* `TauCeti.talentiGradExcessPt`, `TauCeti.talentiGradExcessPt_def`,
  `TauCeti.talentiGradExcessPt_nonneg`:
  pointwise gradient Taylor excess `‖∇V + ξ‖^p - ‖∇V‖^p - p ⟪J_p(∇V), ξ⟫` and its
  nonnegativity for `1 < p`.
* `TauCeti.integrable_and_integral_talentiGradExcess_d1p0`:
  exact identity equating the integral of `talentiGradExcessPt` with
  `‖V + v‖^p - S_{n,p}^{-p} - p * S_{n,p}^{-p} * ∫ V^{p*-1} u_v`.
* `TauCeti.exists_gradient_excess_lower_bound_d1p0`:
  global `D^{1,p}_0` gradient Taylor excess lower bound `c_glob * ‖v‖ ^ max 2 p` for `‖v‖ ≤ 1`.
* `TauCeti.exists_sobolev_rhs_upper_bound_d1p0`:
  critical `L^{p*}` expansion (`2 < p*`) combined with concavity of `t ↦ t ^ (p / p*)` for `v`
  orthogonal to `talentiAmpMode` in `L²(V^{p*-2})`.
-/

public section

noncomputable section

open ContinuousLinearMap Filter InnerProductSpace MeasureTheory Metric Module Real Set
  TopologicalSpace Topology
open scoped Distributions ENNReal Gradient NNReal RealInnerProductSpace

namespace TauCeti

/-! ### 1. Critical-exponent threshold and scalar concavity helpers -/

section ThresholdAndConcavity

/-- For `2 ≤ n` and `2 * n / (n + 2) < p < n`, one has `1 < p` and `2 < sobolevConjugate n p`. -/
theorem one_lt_and_two_lt_sobolevConjugate_of_two_mul_div_lt {n : ℕ} (hn : 2 ≤ n) {p : ℝ}
    (hp_lo : 2 * (n : ℝ) / ((n : ℝ) + 2) < p) (hpn : p < n) :
    1 < p ∧ 2 < sobolevConjugate n p := by
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hden : (0 : ℝ) < (n : ℝ) + 2 := by linarith
  have hp_mul := (div_lt_iff₀ hden).mp hp_lo
  have hp1 : 1 < p := by nlinarith
  have hnp : 0 < (n : ℝ) - p := sub_pos.mpr hpn
  refine ⟨hp1, ?_⟩
  rw [sobolevConjugate_def, lt_div_iff₀ hnp]
  nlinarith

/-- Concavity inequality `(1 + t) ^ θ ≤ 1 + θ * t` for `0 < θ ≤ 1` and `-1 ≤ t`. -/
private lemma one_add_rpow_le_one_add_mul {θ t : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) (ht : -1 ≤ t) :
    (1 + t) ^ θ ≤ 1 + θ * t := by
  rcases eq_or_lt_of_le ht with h_eq | ht_gt
  · have h1t : 1 + t = 0 := by linarith
    rw [h1t, Real.zero_rpow hθ0.ne']
    nlinarith
  have hpos : 0 < 1 + t := by linarith
  rcases lt_trichotomy t 0 with ht_neg | rfl | ht_pos
  · have hlt1 : 1 + t < 1 := by linarith
    obtain ⟨c, ⟨hc_lo, hc_hi⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ θ)
      (fun x ↦ θ * x ^ (θ - 1)) hlt1
      (fun x hx ↦ (Real.continuousAt_rpow_const x θ
        (Or.inl (hpos.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ by
        simpa using Real.hasDerivAt_rpow_const (x := x) (p := θ)
          (Or.inl (hpos.trans hx.1).ne'))
    have hc_pos : 0 < c := hpos.trans hc_lo
    have hslope : 1 - (1 + t) ^ θ = θ * c ^ (θ - 1) * (-t) := by
      rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hlt1).ne'] at hc_eq
      linarith
    have hc_ge1 : 1 ≤ c ^ (θ - 1) := by
      have := Real.rpow_le_rpow_of_nonpos hc_pos hc_hi.le (sub_nonpos.mpr hθ1)
      rwa [Real.one_rpow] at this
    have hnt : 0 ≤ -t := by linarith
    have hprod : θ * (-t) ≤ θ * c ^ (θ - 1) * (-t) :=
      mul_le_mul_of_nonneg_right (by nlinarith) hnt
    linarith
  · simp
  · have hgt1 : 1 < 1 + t := by linarith
    obtain ⟨c, ⟨hc_lo, _⟩, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ θ)
      (fun x ↦ θ * x ^ (θ - 1)) hgt1
      (fun x hx ↦ (Real.continuousAt_rpow_const x θ
        (Or.inl (zero_lt_one.trans_le hx.1).ne')).continuousWithinAt)
      (fun x hx ↦ by
        simpa using Real.hasDerivAt_rpow_const (x := x) (p := θ)
          (Or.inl (zero_lt_one.trans hx.1).ne'))
    have hslope : (1 + t) ^ θ - 1 = θ * c ^ (θ - 1) * t := by
      rw [Real.one_rpow, eq_div_iff (sub_pos.mpr hgt1).ne'] at hc_eq
      linarith
    have hc_le1 : c ^ (θ - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hc_lo.le (sub_nonpos.mpr hθ1)
    have hprod : θ * c ^ (θ - 1) * t ≤ θ * t :=
      mul_le_mul_of_nonneg_right (by nlinarith) ht_pos.le
    linarith

/-- Reverse Hölder consequence for `1 < p < 2`: if nonnegative functions `W, B` satisfy `W ∈ L¹`
(`0 < ∫ W`) and `(W + B)^{p-2} B^2 ∈ L¹`, then `B^p ∈ L¹` and
`(∫ B^p)^{2/p} ≤ (∫ (W + B)^{p-2} B^2) * (∫ (W + B)^p)^{(2-p)/p}` whenever `B^p ∈ L¹`. -/
private lemma integral_rpow_subquadratic_lower {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) {W B : α → ℝ}
    (hW_nn : ∀ x, 0 ≤ W x) (hB_nn : ∀ x, 0 ≤ B x)
    (hWB_int : Integrable (fun x ↦ (W x + B x) ^ p) μ)
    (hquad_int : Integrable (fun x ↦ (W x + B x) ^ (p - 2) * B x ^ 2) μ) :
    (∫ x, B x ^ p ∂μ) ≤
      (∫ x, (W x + B x) ^ (p - 2) * B x ^ 2 ∂μ) ^ (p / 2) *
        (∫ x, (W x + B x) ^ p ∂μ) ^ ((2 - p) / 2) := by
  have hp0 : 0 < p := zero_lt_one.trans hp1
  have h2p : 0 < 2 - p := sub_pos.mpr hp2
  have hconj : (2 / p).HolderConjugate (2 / (2 - p)) := by
    refine Real.holderConjugate_iff.mpr ⟨by rw [lt_div_iff₀ hp0]; linarith, ?_⟩
    field_simp [hp0.ne', h2p.ne']; ring
  let F : α → ℝ := fun x ↦ ((W x + B x) ^ (p - 2) * B x ^ 2) ^ (p / 2)
  let G : α → ℝ := fun x ↦ (W x + B x) ^ (p * (2 - p) / 2)
  have hF_nn : ∀ x, 0 ≤ F x := fun x ↦
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (add_nonneg (hW_nn x) (hB_nn x)) _)
      (sq_nonneg _)) _
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦ Real.rpow_nonneg (add_nonneg (hW_nn x) (hB_nn x)) _
  have hFG_eq : ∀ x, B x ^ p = F x * G x := fun x ↦ by
    rcases eq_or_lt_of_le (hB_nn x) with h0 | hB_pos
    · simp [F, ← h0, Real.zero_rpow hp0.ne', Real.zero_rpow (half_pos hp0).ne']
    · have hWB_pos : 0 < W x + B x := add_pos_of_nonneg_of_pos (hW_nn x) hB_pos
      dsimp only [F, G]
      rw [Real.mul_rpow (Real.rpow_nonneg hWB_pos.le _) (sq_nonneg _),
        ← Real.rpow_natCast (B x) 2, ← Real.rpow_mul hB_pos.le,
        ← Real.rpow_mul hWB_pos.le]
      have h1 : (2 : ℕ) * (p / 2) = p := by push_cast; ring
      rw [h1, mul_comm ((W x + B x) ^ _), mul_assoc, ← Real.rpow_add hWB_pos]
      have h2 : (p - 2) * (p / 2) + p * (2 - p) / 2 = 0 := by ring
      rw [h2, Real.rpow_zero, mul_one]
  have hFp_eq : (fun x ↦ F x ^ (2 / p)) = fun x ↦ (W x + B x) ^ (p - 2) * B x ^ 2 := by
    ext x; dsimp only [F]
    rw [← Real.rpow_mul (mul_nonneg (Real.rpow_nonneg (add_nonneg (hW_nn x) (hB_nn x)) _)
      (sq_nonneg _)), show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one]
  have hGq_eq : (fun x ↦ G x ^ (2 / (2 - p))) = fun x ↦ (W x + B x) ^ p := by
    ext x; dsimp only [G]
    rw [← Real.rpow_mul (add_nonneg (hW_nn x) (hB_nn x))]
    have hexp : p * (2 - p) / 2 * (2 / (2 - p)) = p := by field_simp [h2p.ne']
    rw [hexp]
  have hF_meas : AEStronglyMeasurable F μ := by
    have h1 := hquad_int.aestronglyMeasurable
    exact (Real.continuous_rpow_const (half_pos hp0).le).comp_aestronglyMeasurable h1
  have hG_meas : AEStronglyMeasurable G μ := by
    have h1 : G = fun x ↦ ((W x + B x) ^ p) ^ ((2 - p) / 2) := by
      ext x; dsimp only [G]
      rw [← Real.rpow_mul (add_nonneg (hW_nn x) (hB_nn x))]
      congr 1; ring
    rw [h1]
    exact (Real.continuous_rpow_const (div_pos h2p two_pos).le).comp_aestronglyMeasurable
      hWB_int.aestronglyMeasurable
  have hF_mem : MemLp F (ENNReal.ofReal (2 / p)) μ := by
    have hpos : 0 < 2 / p := div_pos two_pos hp0
    rw [← integrable_norm_rpow_iff hF_meas (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpos.le]
    refine hquad_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hF_nn x)]
    exact (congrFun hFp_eq x).symm
  have hG_mem : MemLp G (ENNReal.ofReal (2 / (2 - p))) μ := by
    have hpos : 0 < 2 / (2 - p) := div_pos two_pos h2p
    rw [← integrable_norm_rpow_iff hG_meas (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hpos.le]
    refine hWB_int.congr (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [Real.norm_of_nonneg (hG_nn x)]
    exact (congrFun hGq_eq x).symm
  have hholder := MeasureTheory.integral_mul_norm_le_Lp_mul_Lq hconj hF_mem hG_mem
  have hlhs : ∫ x, B x ^ p ∂μ = ∫ x, ‖F x‖ * ‖G x‖ ∂μ :=
    integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only
      rw [Real.norm_of_nonneg (hF_nn x), Real.norm_of_nonneg (hG_nn x), ← hFG_eq x])
  have hr1 : (∫ x, ‖F x‖ ^ (2 / p) ∂μ) ^ (1 / (2 / p)) =
      (∫ x, (W x + B x) ^ (p - 2) * B x ^ 2 ∂μ) ^ (p / 2) := by
    rw [one_div_div]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hF_nn x)]; exact congrFun hFp_eq x)
  have hr2 : (∫ x, ‖G x‖ ^ (2 / (2 - p)) ∂μ) ^ (1 / (2 / (2 - p))) =
      (∫ x, (W x + B x) ^ p ∂μ) ^ ((2 - p) / 2) := by
    rw [one_div_div]
    congr 1
    exact integral_congr_ae (ae_of_all _ fun x ↦ by
      dsimp only; rw [Real.norm_of_nonneg (hG_nn x)]; exact congrFun hGq_eq x)
  rw [hlhs]
  exact hholder.trans_eq (by rw [hr1, hr2])

end ThresholdAndConcavity

/-! ### 2. Nonlinear gradient excess and critical `L^{p*}` Taylor bounds in `D^{1,p}_0(ℝⁿ)` -/

section NonlinearExcessBounds

/-- Pointwise gradient Taylor excess around `gradient (talentiProfile p)`:
`‖∇V(y) + ξ‖^p - ‖∇V(y)‖^p - p ⟪J_p(∇V(y)), ξ⟫`. -/
def talentiGradExcessPt {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖gradient (talentiProfile p) y + ξ‖ ^ p - ‖gradient (talentiProfile p) y‖ ^ p -
    p * ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), ξ⟫

/-- Unfolding lemma for `TauCeti.talentiGradExcessPt`. -/
theorem talentiGradExcessPt_def {n : ℕ} (p : ℝ) (y : EuclideanSpace ℝ (Fin n))
    (ξ : EuclideanSpace ℝ (Fin n)) :
    talentiGradExcessPt p y ξ =
      ‖gradient (talentiProfile p) y + ξ‖ ^ p - ‖gradient (talentiProfile p) y‖ ^ p -
        p * ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), ξ⟫ := by rfl

/-- Pointwise nonnegativity of `talentiGradExcessPt` for `1 < p`. -/
theorem talentiGradExcessPt_nonneg {n : ℕ} {p : ℝ} (hp : 1 < p)
    (y : EuclideanSpace ℝ (Fin n)) (ξ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ talentiGradExcessPt p y ξ := by
  rw [talentiGradExcessPt_def]
  rcases le_total 2 p with hp2 | hp2
  · have h := PDE.taylor_superquadratic_le_norm_add_rpow hp2 (gradient (talentiProfile p) y) ξ
    have hnn : 0 ≤ (p / (32 * (8 : ℝ) ^ (p - 2))) *
        (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖ξ‖ ^ 2 + ‖ξ‖ ^ p) := by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hp_sub : 0 ≤ p - 2 := sub_nonneg.mpr hp2
      positivity
    linarith
  · have h := PDE.taylor_subquadratic_le_norm_add_rpow hp hp2 (gradient (talentiProfile p) y) ξ
    have hnn : 0 ≤ (p * (p - 1) / 2) *
        ((‖gradient (talentiProfile p) y‖ + ‖ξ‖) ^ (p - 2) * ‖ξ‖ ^ 2) := by
      have hp0 : 0 < p := zero_lt_one.trans hp
      have hp1 : 0 < p - 1 := sub_pos.mpr hp
      have hbase : 0 ≤ (‖gradient (talentiProfile p) y‖ + ‖ξ‖) ^ (p - 2) :=
        Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
      positivity
    linarith

/-- For every `v ∈ D^{1,p}_0(ℝⁿ)` (`1 < p < n`), `y ↦ talentiGradExcessPt p y (v y)` is integrable
and its integral equals `‖V + v‖^p - S_{n,p}^{-p} - p * S_{n,p}^{-p} * ∫ V^{p*-1} u_v`. -/
theorem integrable_and_integral_talentiGradExcess_d1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
    (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)) :
    let gv := (v : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
      ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
        (⊤ : Opens (EuclideanSpace ℝ (Fin n)))))
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ talentiGradExcessPt p y (gv y)) volume ∧
      ∫ y : EuclideanSpace ℝ (Fin n), talentiGradExcessPt p y (gv y) =
        ‖talentiProfileD1p0 n p + v‖ ^ p - sharpSobolevConst n p ^ (-p) -
          p * sharpSobolevConst n p ^ (-p) *
            ∫ y : EuclideanSpace ℝ (Fin n),
              talentiProfile p y ^ (sobolevConjugate n p - 1) *
                (D1p0.sobolevEmbeddingL
                  (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) v :
                  EuclideanSpace ℝ (Fin n) → ℝ) y := by
  intro gv
  let E := EuclideanSpace ℝ (Fin n)
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hae_of_nu {P : E → Prop} (h : ∀ᵐ x ∂nu, P x) : ∀ᵐ x ∂(volume : Measure E), P x :=
    (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  have hle_nu : nu ≤ volume := Measure.restrict_le_self
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  let gVv : Lp E (ENNReal.ofReal p) nu := (talentiProfileD1p0 n p + v : D1p0 volume ⊤ _)
  have hgVv_ae : (gVv : E → E) =ᵐ[volume] fun y ↦ gradient (talentiProfile p) y + gv y := by
    have hadd : (gVv : E → E) =ᵐ[nu]
        fun y ↦ (talentiProfileD1p0 n p : Lp E (ENNReal.ofReal p) nu) y + gv y := by
      change (((talentiProfileD1p0 n p : Lp E (ENNReal.ofReal p) nu) + gv : Lp E _ nu) : E → E)
        =ᵐ[nu] _
      exact Lp.coeFn_add _ _
    filter_upwards [hae_of_nu hadd, coe_talentiProfileD1p0_ae hp hpn] with y hy1 hy2
    rw [hy1, hy2]
  have hint_Vv : Integrable (fun y : E ↦ ‖gradient (talentiProfile p) y + gv y‖ ^ p) volume := by
    have hmem : MemLp (gVv : E → E) (ENNReal.ofReal p) volume :=
      (Lp.memLp gVv).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
        dsimp [nu]; rw [Measure.restrict_univ])
    have hi := hmem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hp0.le] at hi
    refine hi.congr ?_
    filter_upwards [hgVv_ae] with y hy
    change ‖gVv y‖ ^ p = ‖gradient (talentiProfile p) y + gv y‖ ^ p
    rw [hy]
  have hint_V : Integrable (fun y : E ↦ ‖gradient (talentiProfile p) y‖ ^ p) volume :=
    (integrable_norm_fderiv_talentiProfile_rpow hp hpn).congr
      (ae_of_all _ fun y ↦ by dsimp only; rw [norm_gradient_eq_norm_fderiv])
  obtain ⟨hint_EL, -, hEL_eq⟩ := talenti_eulerLagrange_d1p0 hp hpn v
  have hint_tot : Integrable (fun y : E ↦ talentiGradExcessPt p y (gv y)) volume := by
    refine ((hint_Vv.sub hint_V).sub (hint_EL.const_mul p)).congr (ae_of_all _ fun y ↦ ?_)
    exact (talentiGradExcessPt_def p y (gv y)).symm
  refine ⟨hint_tot, ?_⟩
  have h1 : ∫ y : E, ‖gradient (talentiProfile p) y + gv y‖ ^ p =
      ‖talentiProfileD1p0 n p + v‖ ^ p := by
    rw [← D1p0.integral_norm_rpow_eq_norm_rpow hp (talentiProfileD1p0 n p + v)]
    exact integral_congr_ae (hgVv_ae.mono fun y hy ↦ by
      change ‖gradient (talentiProfile p) y + gv y‖ ^ p = ‖gVv y‖ ^ p
      rw [hy])
  have h2 : ∫ y : E, ‖gradient (talentiProfile p) y‖ ^ p = sharpSobolevConst n p ^ (-p) := by
    rw [← integral_norm_fderiv_talentiProfile_rpow hp hpn]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; rw [norm_gradient_eq_norm_fderiv])
  have hint_EL' : Integrable (fun y : E ↦
      ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gv y⟫) volume := hint_EL
  have hsub_eq : ∫ y : E, talentiGradExcessPt p y (gv y) =
      (∫ y : E, ‖gradient (talentiProfile p) y + gv y‖ ^ p) -
        (∫ y : E, ‖gradient (talentiProfile p) y‖ ^ p) -
        p * (∫ y : E, ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gv y⟫) := by
    have hrew : (fun y : E ↦ talentiGradExcessPt p y (gv y)) =
        fun y ↦ (‖gradient (talentiProfile p) y + gv y‖ ^ p -
          ‖gradient (talentiProfile p) y‖ ^ p) -
          p * ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gv y⟫ := by
      ext y; exact talentiGradExcessPt_def p y (gv y)
    have hint_sub : Integrable (fun y : E ↦
        ‖gradient (talentiProfile p) y + gv y‖ ^ p - ‖gradient (talentiProfile p) y‖ ^ p) volume :=
      hint_Vv.sub hint_V
    rw [hrew, integral_sub hint_sub (hint_EL'.const_mul p),
      integral_sub hint_Vv hint_V, integral_const_mul]
  rw [hsub_eq, h1, h2]
  have hEL_eq' : ∫ y : E, ⟪PDE.pLaplaceVec p (gradient (talentiProfile p) y), gv y⟫ =
      sharpSobolevConst n p ^ (-p) *
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiProfile p y ^ (sobolevConjugate n p - 1) *
            (D1p0.sobolevEmbeddingL
              (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) v :
              EuclideanSpace ℝ (Fin n) → ℝ) y := hEL_eq
  rw [hEL_eq', mul_assoc]

/-- **Global `D^{1,p}_0` gradient excess lower bound** (`1 < p < n`): there exists `c_glob > 0`
such that for every `v ∈ D^{1,p}_0(ℝⁿ)` with `‖v‖ ≤ 1`,
`c_glob * ‖v‖ ^ max 2 p ≤ ∫ talentiGradExcessPt p y (v y)`. -/
theorem exists_gradient_excess_lower_bound_d1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n) :
    ∃ c_glob > 0, ∀ [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
      (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      ‖v‖ ≤ 1 →
      c_glob * ‖v‖ ^ max 2 p ≤
        ∫ y : EuclideanSpace ℝ (Fin n),
          talentiGradExcessPt p y
            ((v : Lp (EuclideanSpace ℝ (Fin n)) (ENNReal.ofReal p)
              ((volume : Measure (EuclideanSpace ℝ (Fin n))).restrict
                (⊤ : Opens (EuclideanSpace ℝ (Fin n))))) y) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  rcases le_or_gt 2 p with hp2 | hp2
  · refine ⟨p / (32 * (8 : ℝ) ^ (p - 2)), by positivity, fun v _ ↦ ?_⟩
    rw [max_eq_right hp2, ← D1p0.integral_norm_rpow_eq_norm_rpow hp v, ← integral_const_mul]
    let gv : Lp E (ENNReal.ofReal p) ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
        v.val
    have hint_gv : Integrable (fun y : E ↦ ‖gv y‖ ^ p) volume := by
      have hm : MemLp (gv : E → E) (ENNReal.ofReal p) volume :=
        (Lp.memLp gv).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
          rw [Opens.coe_top, Measure.restrict_univ])
      have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rwa [ENNReal.toReal_ofReal hp0.le] at hi
    obtain ⟨hint_ex, -⟩ := integrable_and_integral_talentiGradExcess_d1p0 hp hpn v
    refine integral_mono (hint_gv.const_mul _) hint_ex fun y ↦ ?_
    dsimp only
    have h := PDE.taylor_superquadratic_le_norm_add_rpow hp2 (gradient (talentiProfile p) y) (gv y)
    have hnn : 0 ≤ (p / (32 * (8 : ℝ) ^ (p - 2))) *
        (‖gradient (talentiProfile p) y‖ ^ (p - 2) * ‖gv y‖ ^ 2) := by
      have : 0 ≤ p - 2 := sub_nonneg.mpr hp2
      positivity
    rw [talentiGradExcessPt_def]
    linarith
  · have hp1' : 0 < p - 1 := sub_pos.mpr hp
    have h2p : 0 < 2 - p := sub_pos.mpr hp2
    let M_wb : ℝ := (2 : ℝ) ^ (p - 1) * (sharpSobolevConst n p ^ (-p) + 1)
    have hM_pos : 0 < M_wb := by dsimp [M_wb]; positivity
    let c_glob : ℝ := (p * (p - 1) / 2) * M_wb ^ ((p - 2) / p)
    refine ⟨c_glob, by dsimp [c_glob]; positivity, fun v hv_le ↦ ?_⟩
    rw [max_eq_left hp2.le]
    let gv : Lp E (ENNReal.ofReal p) ((volume : Measure E).restrict ((⊤ : Opens E) : Set E)) :=
        v.val
    let W : E → ℝ := fun y ↦ ‖gradient (talentiProfile p) y‖
    let B : E → ℝ := fun y ↦ ‖gv y‖
    have hW_mem : MemLp W (ENNReal.ofReal p) volume :=
      (memLp_gradient_talentiProfile hp hpn).norm
    have hB_mem : MemLp B (ENNReal.ofReal p) volume := by
      have hm : MemLp (gv : E → E) (ENNReal.ofReal p) volume :=
        (Lp.memLp gv).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
          rw [Opens.coe_top, Measure.restrict_univ])
      exact hm.norm
    have hWp_int : Integrable (fun y ↦ W y ^ p) volume := by
      have hi := hW_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by dsimp [W]; rw [abs_of_nonneg (norm_nonneg _)])
    have hBp_int : Integrable (fun y ↦ B y ^ p) volume := by
      have hi := hB_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by dsimp [B]; rw [abs_of_nonneg (norm_nonneg _)])
    have hWBp_int : Integrable (fun y ↦ (W y + B y) ^ p) volume := by
      have hsum := hW_mem.add hB_mem
      have hi := hsum.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hp0).ne' ENNReal.ofReal_ne_top
      rw [ENNReal.toReal_ofReal hp0.le] at hi
      exact hi.congr (ae_of_all _ fun y ↦ by
        dsimp [W, B]
        rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))])
    obtain ⟨hint_ex, -⟩ := integrable_and_integral_talentiGradExcess_d1p0 hp hpn v
    have hquad_le : ∀ y, (p * (p - 1) / 2) * ((W y + B y) ^ (p - 2) * B y ^ 2) ≤
        talentiGradExcessPt p y (gv y) := fun y ↦ by
      have h := PDE.taylor_subquadratic_le_norm_add_rpow hp hp2.le
        (gradient (talentiProfile p) y) (gv y)
      rw [talentiGradExcessPt_def]; dsimp only [W, B]; linarith
    have hquad_int : Integrable (fun y ↦ (W y + B y) ^ (p - 2) * B y ^ 2) volume := by
      have hc_pos : 0 < p * (p - 1) / 2 := by positivity
      have hmeas : AEStronglyMeasurable (fun y ↦ (W y + B y) ^ (p - 2) * B y ^ 2) volume := by
        have h1 : AEStronglyMeasurable (fun y ↦ W y + B y) volume :=
          hW_mem.aestronglyMeasurable.add hB_mem.aestronglyMeasurable
        exact (h1.aemeasurable.pow_const (p - 2)).aestronglyMeasurable.mul
          (hB_mem.aestronglyMeasurable.pow 2)
      refine (hint_ex.const_mul (p * (p - 1) / 2)⁻¹).mono' hmeas (ae_of_all _ fun y ↦ ?_)
      have hnn : 0 ≤ (W y + B y) ^ (p - 2) * B y ^ 2 :=
        mul_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _) (sq_nonneg _)
      rw [Real.norm_of_nonneg hnn]
      calc (W y + B y) ^ (p - 2) * B y ^ 2
          = (p * (p - 1) / 2)⁻¹ * ((p * (p - 1) / 2) * ((W y + B y) ^ (p - 2) * B y ^ 2)) := by
            field_simp [hc_pos.ne']
        _ ≤ (p * (p - 1) / 2)⁻¹ * talentiGradExcessPt p y (gv y) :=
            mul_le_mul_of_nonneg_left (hquad_le y) (inv_nonneg.mpr hc_pos.le)
    have hint_mono : (p * (p - 1) / 2) * ∫ y, (W y + B y) ^ (p - 2) * B y ^ 2 ≤
        ∫ y, talentiGradExcessPt p y (gv y) := by
      rw [← integral_const_mul]
      exact integral_mono (hquad_int.const_mul _) hint_ex hquad_le
    have hWB_bound : ∫ y, (W y + B y) ^ p ≤ M_wb := by
      have hpt : ∀ y, (W y + B y) ^ p ≤ (2 : ℝ) ^ (p - 1) * (W y ^ p + B y ^ p) := fun y ↦ by
        have h := PDE.abs_add_rpow_le hp0.le (W y) (B y)
        rwa [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
          abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _),
          max_eq_right (Real.one_le_rpow one_le_two hp1'.le)] at h
      have hsum_int : Integrable (fun y ↦ W y ^ p + B y ^ p) volume := hWp_int.add hBp_int
      have hi1 := integral_mono hWBp_int (hsum_int.const_mul _) hpt
      rw [integral_const_mul, integral_add hWp_int hBp_int] at hi1
      have hW_val : ∫ y, W y ^ p = sharpSobolevConst n p ^ (-p) := by
        rw [← integral_norm_fderiv_talentiProfile_rpow hp hpn]
        exact integral_congr_ae (ae_of_all _ fun y ↦ by
          dsimp [W]; rw [norm_gradient_eq_norm_fderiv])
      have hB_val : ∫ y, B y ^ p = ‖v‖ ^ p := D1p0.integral_norm_rpow_eq_norm_rpow hp v
      have hv_p_le : ‖v‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg v) hv_le hp0.le
      rw [hW_val, hB_val] at hi1
      dsimp only [M_wb]
      have h2pos : (0 : ℝ) < (2 : ℝ) ^ (p - 1) := by positivity
      nlinarith
    have hholder := integral_rpow_subquadratic_lower hp hp2
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _) hWBp_int hquad_int
    have hB_val : ∫ y, B y ^ p = ‖v‖ ^ p := D1p0.integral_norm_rpow_eq_norm_rpow hp v
    rw [hB_val] at hholder
    rcases eq_or_ne v 0 with rfl | hv_ne
    · rw [norm_zero, Real.zero_rpow two_ne_zero, mul_zero]
      exact integral_nonneg fun y ↦ talentiGradExcessPt_nonneg hp y _
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hWB_nn : 0 ≤ ∫ y, (W y + B y) ^ p :=
      integral_nonneg fun _ ↦ Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _
    have hquad_nn : 0 ≤ ∫ y, (W y + B y) ^ (p - 2) * B y ^ 2 :=
      integral_nonneg fun _ ↦
        mul_nonneg (Real.rpow_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) _) (sq_nonneg _)
    have hrpow_M : (∫ y, (W y + B y) ^ p) ^ ((2 - p) / 2) ≤ M_wb ^ ((2 - p) / 2) :=
      Real.rpow_le_rpow hWB_nn hWB_bound (div_pos h2p two_pos).le
    have hstep1 : ‖v‖ ^ p ≤
        (∫ y, (W y + B y) ^ (p - 2) * B y ^ 2) ^ (p / 2) * M_wb ^ ((2 - p) / 2) :=
      hholder.trans (mul_le_mul_of_nonneg_left hrpow_M (Real.rpow_nonneg hquad_nn _))
    have hstep2 := Real.rpow_le_rpow (Real.rpow_pos_of_pos hv_pos p).le hstep1
      (div_pos two_pos hp0).le
    rw [← Real.rpow_mul hv_pos.le, mul_div_cancel₀ _ hp0.ne', Real.rpow_two,
      Real.mul_rpow (Real.rpow_nonneg hquad_nn _) (Real.rpow_nonneg hM_pos.le _),
      ← Real.rpow_mul hquad_nn,
      show p / 2 * (2 / p) = 1 by field_simp [hp0.ne'], Real.rpow_one,
      ← Real.rpow_mul hM_pos.le,
      show (2 - p) / 2 * (2 / p) = (2 - p) / p by field_simp [hp0.ne']] at hstep2
    have hstep3 : M_wb ^ ((p - 2) / p) * ‖v‖ ^ 2 ≤ ∫ y, (W y + B y) ^ (p - 2) * B y ^ 2 := by
      calc M_wb ^ ((p - 2) / p) * ‖v‖ ^ 2
          ≤ M_wb ^ ((p - 2) / p) *
              ((∫ y, (W y + B y) ^ (p - 2) * B y ^ 2) * M_wb ^ ((2 - p) / p)) :=
            mul_le_mul_of_nonneg_left hstep2 (Real.rpow_nonneg hM_pos.le _)
        _ = (M_wb ^ ((p - 2) / p) * M_wb ^ ((2 - p) / p)) *
              ∫ y, (W y + B y) ^ (p - 2) * B y ^ 2 := by ring
        _ = ∫ y, (W y + B y) ^ (p - 2) * B y ^ 2 := by
            rw [← Real.rpow_add hM_pos,
              show (p - 2) / p + (2 - p) / p = 0 by ring, Real.rpow_zero, one_mul]
    have hmul := mul_le_mul_of_nonneg_left hstep3 (by positivity : 0 ≤ p * (p - 1) / 2)
    rw [Real.rpow_two]
    dsimp only [c_glob, gv] at hmul hint_mono ⊢
    linarith

/-- **Critical `L^{p*}` Taylor upper bound** (`1 < p < n`, `2 < sobolevConjugate n p`):
for every `ε > 0`, there exists `C > 0` such that for every `v ∈ D^{1,p}_0(ℝⁿ)` whose Sobolev
embedding `fv` satisfies `∫ V^{p*-2} talentiAmpMode v = 0`,
`S_{n,p}^{-p} * ‖sobolevEmbeddingL (V + v)‖ ^ p - S_{n,p}^{-p}`
`≤ (1 + ε) * (p / 2) * (p* - 1) * talentiLinMass n p fv + C * ‖v‖ ^ p*`. -/
theorem exists_sobolev_rhs_upper_bound_d1p0 {n : ℕ} {p : ℝ} (hp : 1 < p) (hpn : p < n)
    (hps2 : 2 < sobolevConjugate n p) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ [Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal p)]
      (v : D1p0 (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ (ENNReal.ofReal p)),
      let fv := (D1p0.sobolevEmbeddingL
        (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn) v :
        EuclideanSpace ℝ (Fin n) → ℝ)
      (∫ y : EuclideanSpace ℝ (Fin n),
        talentiProfile p y ^ (sobolevConjugate n p - 2) * talentiAmpMode p y * fv y = 0) →
      sharpSobolevConst n p ^ (-p) *
          ‖D1p0.sobolevEmbeddingL
            (sobolevConjugate_inv_add_finrank_inv_of_pos (zero_lt_one.trans hp) hpn)
            (talentiProfileD1p0 n p + v)‖ ^ p -
        sharpSobolevConst n p ^ (-p) ≤
        (1 + ε) * (p / 2) * (sobolevConjugate n p - 1) * talentiLinMass n p fv +
          C * ‖v‖ ^ sobolevConjugate n p := by
  let E := EuclideanSpace ℝ (Fin n)
  let q := sobolevConjugate n p
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := by linarith
  have hS_pos : 0 < sharpSobolevConst n p := sharpSobolevConst_pos hp hpn
  have hp_lt_q : p < q := by
    dsimp [q]; rw [sobolevConjugate_def, lt_div_iff₀ (sub_pos.mpr hpn)]
    have : 0 < p ^ 2 := sq_pos_of_pos hp0
    nlinarith
  obtain ⟨C₀, hC₀_pos, hscalar⟩ := PDE.exists_abs_add_rpow_le_taylor_of_two_lt hps2 hε
  let C_final : ℝ := sharpSobolevConst n p ^ (-p) * (p / q) * C₀ * sharpSobolevConst n p ^ q
  refine ⟨C_final, by dsimp [C_final]; positivity, ?_⟩
  intro _ v fv horthAmp
  have hps_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal q) := ⟨one_le_ofReal_sobolevConjugate hp hpn⟩
  let hexp := sobolevConjugate_inv_add_finrank_inv_of_pos hp0 hpn
  let nu : Measure E := (volume : Measure E).restrict ((⊤ : Opens E) : Set E)
  have hae_of_nu {P : E → Prop} (h : ∀ᵐ x ∂nu, P x) : ∀ᵐ x ∂(volume : Measure E), P x :=
    (ae_restrict_iff' MeasurableSet.univ).mp h |>.mono fun _ hx ↦ hx trivial
  let fVv := D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p + v)
  have hfVv_ae : (fVv : E → ℝ) =ᵐ[volume] fun y ↦ talentiProfile p y + fv y := by
    have hmap : fVv = D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p) +
        D1p0.sobolevEmbeddingL hexp v := map_add _ _ _
    have hadd_nu : (fVv : E → ℝ) =ᵐ[nu]
        fun y ↦ (D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p) : E → ℝ) y + fv y := by
      rw [hmap]
      exact Lp.coeFn_add (D1p0.sobolevEmbeddingL hexp (talentiProfileD1p0 n p))
        (D1p0.sobolevEmbeddingL hexp v)
    filter_upwards [hae_of_nu hadd_nu, sobolevEmbeddingL_talentiProfileD1p0_ae hp hpn]
      with y hy1 hy2
    rw [hy1, hy2]
  have hfVv_int_eq : ‖fVv‖ ^ q = ∫ y : E, |talentiProfile p y + fv y| ^ q := by
    rw [← Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow hp hpn fVv]
    exact integral_congr_ae (hfVv_ae.mono fun y hy ↦ by
      change |fVv y| ^ q = |talentiProfile p y + fv y| ^ q; rw [hy])
  have hfv_mem : MemLp fv (ENNReal.ofReal q) volume :=
    (Lp.memLp (D1p0.sobolevEmbeddingL hexp v)).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
      dsimp [nu]; rw [Measure.restrict_univ])
  have hint_Vq : Integrable (fun y : E ↦ talentiProfile p y ^ q) volume :=
    integrable_talentiProfile_rpow_sobolevConjugate hp hpn
  have hint_lin : Integrable (fun y : E ↦ q * talentiProfile p y ^ (q - 1) * fv y) volume := by
    have hi := integrable_talentiProfile_rpow_sub_one_mul hp hpn hfv_mem
    exact (hi.const_mul q).congr (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hint_quad : Integrable (fun y : E ↦
      (1 + ε) * (q * (q - 1) / 2) * talentiProfile p y ^ (q - 2) * fv y ^ 2) volume := by
    have hVq2_int : Integrable (fun y : E ↦ talentiProfile p y ^ (q - 2) * fv y ^ 2) volume := by
      have hq2 : 0 < q - 2 := sub_pos.mpr hps2
      have h1_pos : 0 < q / (q - 2) := div_pos hq0 hq2
      have h2_pos : 0 < q / 2 := div_pos hq0 two_pos
      have hconj : (ENNReal.ofReal (q / (q - 2))).HolderConjugate (ENNReal.ofReal (q / 2)) := by
        refine ENNReal.holderConjugate_iff.mpr ?_
        rw [← ENNReal.ofReal_inv_of_pos h1_pos, ← ENNReal.ofReal_inv_of_pos h2_pos,
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        have hsum : (q / (q - 2))⁻¹ + (q / 2)⁻¹ = 1 := by field_simp [hq0.ne', hq2.ne']; ring
        rw [hsum, ENNReal.ofReal_one]
      have h1_mem : MemLp (fun y : E ↦ talentiProfile p y ^ (q - 2))
          (ENNReal.ofReal (q / (q - 2))) volume := by
        have hmeas : AEStronglyMeasurable (fun y : E ↦ talentiProfile p y ^ (q - 2)) volume :=
          ((contDiff_talentiProfile hp).continuous.rpow_const fun _ ↦
            Or.inr hq2.le).aestronglyMeasurable
        rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr h1_pos).ne'
          ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h1_pos.le]
        refine hint_Vq.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        have hV_nn := talentiProfile_nonneg hp hpn y
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hV_nn _), ← Real.rpow_mul hV_nn,
          mul_div_cancel₀ _ hq2.ne']
      have h2_mem : MemLp (fun y : E ↦ fv y ^ 2) (ENNReal.ofReal (q / 2)) volume := by
        have hmeas : AEStronglyMeasurable (fun y : E ↦ fv y ^ 2) volume :=
          hfv_mem.aestronglyMeasurable.pow 2
        rw [← integrable_norm_rpow_iff hmeas (ENNReal.ofReal_pos.mpr h2_pos).ne'
          ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h2_pos.le]
        have hi := hfv_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne'
          ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hq0.le] at hi
        refine hi.congr (ae_of_all _ fun y ↦ ?_)
        dsimp only
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (fv y), ← Real.rpow_natCast |fv y| 2,
          ← Real.rpow_mul (abs_nonneg _), Real.norm_eq_abs]
        congr 1; push_cast; ring
      let B : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
      have h1_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / (q - 2))) :=
        ⟨by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ hq2).mpr (by linarith))⟩
      have h2_fact : Fact ((1 : ℝ≥0∞) ≤ ENNReal.ofReal (q / 2)) :=
        ⟨by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ two_pos).mpr (by linarith))⟩
      have hh : Integrable (fun y : E ↦ B ((h1_mem.toLp _) y) ((h2_mem.toLp _) y)) volume :=
        L1.integrable_coeFn (B.holderL volume (ENNReal.ofReal (q / (q - 2)))
          (ENNReal.ofReal (q / 2)) 1 (h1_mem.toLp _) (h2_mem.toLp _))
          |>.congr (B.coeFn_holder (h1_mem.toLp _) (h2_mem.toLp _))
      refine hh.congr ?_
      filter_upwards [h1_mem.coeFn_toLp, h2_mem.coeFn_toLp] with y hy1 hy2
      dsimp only [B]; rw [ContinuousLinearMap.mul_apply', hy1, hy2]
    exact (hVq2_int.const_mul ((1 + ε) * (q * (q - 1) / 2))).congr
      (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hint_fvq : Integrable (fun y : E ↦ C₀ * |fv y| ^ q) volume := by
    have hi := hfv_mem.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hi
    exact (hi.const_mul C₀).congr (ae_of_all _ fun y ↦ by dsimp only; rw [Real.norm_eq_abs])
  have hint_Vvq : Integrable (fun y : E ↦ |talentiProfile p y + fv y| ^ q) volume := by
    have hm : MemLp (fVv : E → ℝ) (ENNReal.ofReal q) volume :=
      (Lp.memLp fVv).mono_measure (Measure.le_iff.mpr fun s _ ↦ by
        dsimp [nu]; rw [Measure.restrict_univ])
    have hi := hm.integrable_norm_rpow (ENNReal.ofReal_pos.mpr hq0).ne' ENNReal.ofReal_ne_top
    rw [ENNReal.toReal_ofReal hq0.le] at hi
    refine hi.congr (hfVv_ae.mono fun y hy ↦ by dsimp only; rw [Real.norm_eq_abs, hy])
  have hpt : ∀ y : E, |talentiProfile p y + fv y| ^ q ≤
      talentiProfile p y ^ q + q * talentiProfile p y ^ (q - 1) * fv y +
        (1 + ε) * (q * (q - 1) / 2) * talentiProfile p y ^ (q - 2) * fv y ^ 2 +
        C₀ * |fv y| ^ q := fun y ↦ by
    have h := hscalar (talentiProfile p y) (fv y)
    have hV_pos := talentiProfile_pos hp hpn y
    have h1 : |talentiProfile p y| = talentiProfile p y := abs_of_pos hV_pos
    have h2 : talentiProfile p y ^ (q - 2) * talentiProfile p y = talentiProfile p y ^ (q - 1) := by
      rw [← Real.rpow_add_one hV_pos.ne']; congr 1; ring
    rw [h1] at h
    calc |talentiProfile p y + fv y| ^ q
        ≤ talentiProfile p y ^ q + q * talentiProfile p y ^ (q - 2) * talentiProfile p y * fv y +
            (1 + ε) * (q * (q - 1) / 2) * talentiProfile p y ^ (q - 2) * fv y ^ 2 +
            C₀ * |fv y| ^ q := h
      _ = _ := by rw [mul_assoc q, h2]
  have hint_12 : Integrable (fun y : E ↦
      talentiProfile p y ^ q + q * talentiProfile p y ^ (q - 1) * fv y) volume :=
    hint_Vq.add hint_lin
  have hint_123 : Integrable (fun y : E ↦
      talentiProfile p y ^ q + q * talentiProfile p y ^ (q - 1) * fv y +
        (1 + ε) * (q * (q - 1) / 2) * talentiProfile p y ^ (q - 2) * fv y ^ 2) volume :=
    hint_12.add hint_quad
  have hint_1234 : Integrable (fun y : E ↦
      talentiProfile p y ^ q + q * talentiProfile p y ^ (q - 1) * fv y +
        (1 + ε) * (q * (q - 1) / 2) * talentiProfile p y ^ (q - 2) * fv y ^ 2 +
        C₀ * |fv y| ^ q) volume :=
    hint_123.add hint_fvq
  have hint_upper := integral_mono hint_Vvq hint_1234 hpt
  rw [integral_add hint_123 hint_fvq, integral_add hint_12 hint_quad,
    integral_add hint_Vq hint_lin] at hint_upper
  have hVq_val : ∫ y : E, talentiProfile p y ^ q = 1 :=
    integral_talentiProfile_rpow_sobolevConjugate hp hpn
  have hlin_zero : ∫ y : E, q * talentiProfile p y ^ (q - 1) * fv y = 0 := by
    have heq : (fun y : E ↦ q * talentiProfile p y ^ (q - 1) * fv y) =
        fun y ↦ q * (talentiProfile p y ^ (q - 2) * talentiAmpMode p y * fv y) := by
      ext y; rw [talentiAmpMode_def]
      have hV_pos := talentiProfile_pos hp hpn y
      have h2 : talentiProfile p y ^ (q - 2) * talentiProfile p y =
          talentiProfile p y ^ (q - 1) := by
        rw [← Real.rpow_add_one hV_pos.ne']; congr 1; ring
      rw [← h2]; ring
    rw [heq, integral_const_mul, horthAmp, mul_zero]
  have hquad_val : ∫ y : E,
      (1 + ε) * (q * (q - 1) / 2) * talentiProfile p y ^ (q - 2) * fv y ^ 2 =
      (1 + ε) * (q * (q - 1) / 2) *
        ∫ y : E, talentiProfile p y ^ (q - 2) * fv y ^ 2 := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y ↦ by dsimp only; ring)
  have hfvq_val : ∫ y : E, C₀ * |fv y| ^ q =
      C₀ * ‖D1p0.sobolevEmbeddingL hexp v‖ ^ q := by
    rw [integral_const_mul, Lp.integral_abs_rpow_sobolevConjugate_eq_norm_rpow hp hpn]
  rw [← hfVv_int_eq, hVq_val, hlin_zero, add_zero, hquad_val, hfvq_val] at hint_upper
  -- Raise to `p / q ∈ (0, 1)` and apply concavity `(1 + t) ^ (p / q) ≤ 1 + (p / q) t`.
  have hθ0 : 0 < p / q := div_pos hp0 hq0
  have hθ1 : p / q ≤ 1 := (div_le_one hq0).mpr hp_lt_q.le
  set T : ℝ := (1 + ε) * (q * (q - 1) / 2) *
      (∫ y : E, talentiProfile p y ^ (q - 2) * fv y ^ 2) +
    C₀ * ‖D1p0.sobolevEmbeddingL hexp v‖ ^ q
  have hT_nn : 0 ≤ T := by
    dsimp only [T]
    have hq1 : 0 < q - 1 := by linarith
    have h1 : 0 ≤ ∫ y : E, talentiProfile p y ^ (q - 2) * fv y ^ 2 :=
      integral_nonneg fun y ↦ mul_nonneg (Real.rpow_nonneg (talentiProfile_nonneg hp hpn y) _)
        (sq_nonneg _)
    positivity
  have hpow_le : ‖fVv‖ ^ p ≤ 1 + (p / q) * T := by
    have h1 : ‖fVv‖ ^ p = (‖fVv‖ ^ q) ^ (p / q) := by
      rw [← Real.rpow_mul (norm_nonneg _), mul_div_cancel₀ _ hq0.ne']
    have hint_T : ‖fVv‖ ^ q ≤ 1 + T := hint_upper.trans_eq (add_assoc _ _ _)
    rw [h1]
    exact (Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hint_T hθ0.le).trans
      (one_add_rpow_le_one_add_mul hθ0 hθ1 (by linarith))
  have hsob_v : ‖D1p0.sobolevEmbeddingL hexp v‖ ≤ sharpSobolevConst n p * ‖v‖ :=
    sharp_sobolev_d1p0 hp hpn v
  have hsob_vq : ‖D1p0.sobolevEmbeddingL hexp v‖ ^ q ≤
      sharpSobolevConst n p ^ q * ‖v‖ ^ q :=
    (Real.rpow_le_rpow (norm_nonneg _) hsob_v hq0.le).trans_eq
      (Real.mul_rpow hS_pos.le (norm_nonneg _))
  have hmul_S := mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hS_pos.le (-p))
  have hmass_rew : sharpSobolevConst n p ^ (-p) * ((p / q) *
      ((1 + ε) * (q * (q - 1) / 2) * ∫ y : E, talentiProfile p y ^ (q - 2) * fv y ^ 2)) =
      (1 + ε) * (p / 2) * (q - 1) * talentiLinMass n p fv := by
    rw [talentiLinMass_def]
    dsimp only [q, E]
    field_simp [hq0.ne']
  have hrem_le : sharpSobolevConst n p ^ (-p) * ((p / q) *
      (C₀ * ‖D1p0.sobolevEmbeddingL hexp v‖ ^ q)) ≤ C_final * ‖v‖ ^ q := by
    calc sharpSobolevConst n p ^ (-p) * ((p / q) * (C₀ * ‖D1p0.sobolevEmbeddingL hexp v‖ ^ q))
        ≤ sharpSobolevConst n p ^ (-p) * ((p / q) *
            (C₀ * (sharpSobolevConst n p ^ q * ‖v‖ ^ q))) := by gcongr
      _ = C_final * ‖v‖ ^ q := by dsimp only [C_final, q]; ring
  dsimp only [T, fVv, q] at hmul_S hmass_rew hrem_le ⊢
  linarith

end NonlinearExcessBounds

end TauCeti
