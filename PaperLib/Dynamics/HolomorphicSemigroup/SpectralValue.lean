module

public import PaperLib.Analysis.Complex.AngularDerivative
public import PaperLib.Dynamics.HolomorphicSemigroup.DefiningFunction
public import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.Triangle
import TauCeti.Analysis.Complex.Conformal.Poincare.Topology

/-!
# Spectral Value and Total Speed of Non-Elliptic Semigroups

This module develops Section 4 of the Koenigs domain theory for non-elliptic holomorphic semigroups
on `Metric.ball (0 : ℂ) 1` (Bracci–Contreras–Díaz-Madrigal 2020, Chapters 8–9;
Betsakos–Karamanlis 2025, `sec:prereq`):

1. **Julia's Horocycle Monotonicity & Continuous-Time Denjoy–Wolff Convergence**:
   - Strict absence of interior fixed points (`IsNonEllipticSemigroup.apply_ne_self`).
   - Monotonicity of `t ↦ ((denjoyWolffPt φ + φ t z) / (denjoyWolffPt φ - φ t z)).re` via the
     identity `d/dt C(φ_t(z)) = 2 q(φ_t(z))`.
   - Locally uniform convergence `φ t → denjoyWolffPt φ` on `ball 0 1` as `t → +∞`.
2. **Angular Derivative Chain Rule, Spectral Value, and Semigroup Cocycle**:
   - General chain rule `HasAngularDerivAt.comp` for holomorphic self-maps of `ball 0 1`.
   - Spectral value `spectralValue φ ≥ 0` and exact angular derivative formula
     `HasAngularDerivAt (φ t) (denjoyWolffPt φ) (denjoyWolffPt φ) (Real.exp (-spectralValue φ * t))`
     for all `t ≥ 0`.
3. **Total Speed Theorem**:
   - `TauCeti.hyperbolicDist z (φ t z) / t → spectralValue φ / 2` as `t → +∞` for every
     `z ∈ ball 0 1`.

## Main declarations

- `Complex.spectralValue`, `Complex.spectralValue_def`, `Complex.spectralValue_nonneg`
- `Complex.HasAngularDerivAt.comp`
- `Complex.IsNonEllipticSemigroup.re_cayley_denjoyWolffPt_mono`
- `Complex.IsNonEllipticSemigroup.tendstoLocallyUniformlyOn_denjoyWolffPt`,
  `Complex.IsNonEllipticSemigroup.tendsto_denjoyWolffPt`
- `Complex.IsNonEllipticSemigroup.hasAngularDerivAt_denjoyWolffPt`
- `Complex.IsNonEllipticSemigroup.tendsto_hyperbolicDist_div`

## References

* Maria Kourou, Eleftherios K. Theodosiadis, Konstantinos Zarvalis, *Eigenvalues for
  Infinitesimal Generators of Semigroups of Composition Operators*, arXiv:2508.00666 (2025)
  (source licensed under CC BY 4.0).
-/

public section

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate NNReal Real

namespace Complex

/-! ### Section 1: Denjoy–Wolff Convergence, Spectral Value, and Total Speed -/

section SpectralValueAndTotalSpeed

/-- For a non-elliptic semigroup `φ`, no `φ t` (`t > 0`) has an interior fixed point in
`Metric.ball (0 : ℂ) 1`. -/
theorem IsNonEllipticSemigroup.apply_ne_self {φ : ℝ → ℂ → ℂ} (hφ : IsNonEllipticSemigroup φ)
    {t : ℝ} (ht : 0 < t) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : φ t z ≠ z := by
  intro heq
  have hk := (isKoenigsMap_iff.mp hφ.isKoenigsMap_koenigsMap.1).2.2 t ht.le z hz
  rw [heq] at hk
  have ht0 : (t : ℂ) = 0 := by linear_combination -hk
  exact ht.ne' (ofReal_eq_zero.mp ht0)

private lemma iterate_apply_eq_semigroup {φ : ℝ → ℂ → ℂ} (hφ : IsHolomorphicSemigroup φ) :
    ∀ (n : ℕ) {z : ℂ}, z ∈ ball (0 : ℂ) 1 → (φ 1)^[n] z = φ (n : ℝ) z
  | 0, z, hz => by simpa using (hφ.zero_apply hz).symm
  | n + 1, z, hz => by
    rw [Function.iterate_succ_apply', iterate_apply_eq_semigroup hφ n hz,
      ← hφ.add_apply zero_le_one (Nat.cast_nonneg n) hz]
    push_cast; rw [add_comm]

private lemma re_cayley_tau_eq {τ z : ℂ} (hτ : ‖τ‖ = 1) (hz : z ∈ ball (0 : ℂ) 1) :
    ((τ + z) / (τ - z)).re = (1 - ‖z‖ ^ 2) / ‖τ - z‖ ^ 2 := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hden : τ - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by rw [← h, hτ] at hz_lt; exact lt_irrefl 1 hz_lt
  have hns_pos : 0 < Complex.normSq (τ - z) := Complex.normSq_pos.mpr hden
  have hmul : ((τ + z) / (τ - z)).re * Complex.normSq (τ - z) = 1 - ‖z‖ ^ 2 := by
    have h1 : (τ + z) / (τ - z) * (Complex.normSq (τ - z) : ℂ) =
        (τ + z) * starRingEnd ℂ (τ - z) := by
      rw [← Complex.mul_conj (τ - z), ← mul_assoc]; field_simp [hden]
    have hre1 := congrArg Complex.re h1
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero] at hre1
    rw [hre1]
    have hτ2 : τ.re * τ.re + τ.im * τ.im = 1 := by
      have := congrArg (· ^ 2) hτ
      simpa [Complex.sq_norm, normSq_apply] using this
    rw [Complex.sq_norm]
    simp only [add_re, add_im, map_sub, conj_re, conj_im, sub_re, sub_im, normSq_apply]
    nlinarith [hτ2]
  have hmul' : ((τ + z) / (τ - z)).re * ‖τ - z‖ ^ 2 = 1 - ‖z‖ ^ 2 := by
    rwa [← Complex.normSq_eq_norm_sq]
  have hden2 : ‖τ - z‖ ^ 2 ≠ 0 := by
    rw [← Complex.normSq_eq_norm_sq]; exact hns_pos.ne'
  exact eq_div_of_mul_eq hden2 hmul'

/-- **Julia's horocycle monotonicity** along orbits of a non-elliptic semigroup `φ`: for
`τ = denjoyWolffPt φ`, `t ↦ ((τ + φ t z) / (τ - φ t z)).re` has derivative
`2 * (q (φ t z)).re ≥ 0` and is nondecreasing on `[0, ∞)`. -/
theorem IsNonEllipticSemigroup.re_cayley_denjoyWolffPt_mono {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    ((denjoyWolffPt φ + φ s z) / (denjoyWolffPt φ - φ s z)).re ≤
      ((denjoyWolffPt φ + φ t z) / (denjoyWolffPt φ - φ t z)).re := by
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  obtain ⟨hτ, q, hBP, _⟩ := hφ.denjoyWolffPt_spec
  set τ := denjoyWolffPt φ
  have hτ_ne : τ ≠ 0 := norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero)
  have hτ_conj : τ * starRingEnd ℂ τ = 1 := by rw [mul_conj', hτ]; norm_num
  have hsemi := hφ.isHolomorphicSemigroup
  have hf := hsemi.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  let Ψ : ℂ → ℂ := fun w ↦ (τ + w) / (τ - w)
  have hΨ_diff : DifferentiableOn ℂ Ψ (ball 0 1) :=
    (differentiableOn_id.const_add τ).div (differentiableOn_id.const_sub τ) fun w hw h0 ↦ by
      have hw_lt := mem_ball_zero_iff.mp hw
      rw [← sub_eq_zero.mp h0, hτ] at hw_lt; exact lt_irrefl 1 hw_lt
  have hderiv_orb : ∀ u ∈ Ioo s t,
      HasDerivAt (fun r : ℝ ↦ (Ψ (φ r z)).re) (2 * (q (φ u z)).re) u := fun u hu ↦ by
    have hu_pos : 0 < u := hs.trans_lt hu.1
    have hw_mem : φ u z ∈ ball (0 : ℂ) 1 := hsemi.mapsTo hu_pos.le hz
    have hden : τ - φ u z ≠ 0 := sub_ne_zero.mpr fun h0 ↦ by
      have hw_lt := mem_ball_zero_iff.mp hw_mem
      rw [← h0, hτ] at hw_lt; exact lt_irrefl 1 hw_lt
    have hΨ_d : HasDerivAt Ψ (2 * τ / (τ - φ u z) ^ 2) (φ u z) := by
      refine (((hasDerivAt_id' (φ u z)).const_add τ).div
        ((hasDerivAt_id' (φ u z)).const_sub τ) hden).congr_deriv ?_
      field_simp [hden]; ring
    have hφ_d : HasDerivAt (fun r : ℝ ↦ φ r z) (semigroupVelocity φ (φ u z)) u := by
      simpa using hf.hasDerivAt hz hu_pos
    have hG_eq : semigroupVelocity φ (φ u z) =
        (τ - φ u z) ^ 2 * starRingEnd ℂ τ * q (φ u z) := by
      have hbp := hBP.apply_eq hw_mem
      have hneg : semigroupVelocity φ (φ u z) =
          -((φ u z - τ) * (1 - φ u z * starRingEnd ℂ τ) * q (φ u z)) := by
        simpa using congrArg Neg.neg hbp
      rw [hneg]
      calc -((φ u z - τ) * (1 - φ u z * starRingEnd ℂ τ) * q (φ u z))
          = -((φ u z - τ) * (τ * starRingEnd ℂ τ - φ u z * starRingEnd ℂ τ) * q (φ u z)) := by
              rw [hτ_conj]
        _ = (τ - φ u z) ^ 2 * starRingEnd ℂ τ * q (φ u z) := by ring
    have hcomp : HasDerivAt (fun r : ℝ ↦ Ψ (φ r z)) (2 * q (φ u z)) u := by
      refine (hΨ_d.scomp u hφ_d).congr_deriv ?_
      rw [smul_eq_mul, hG_eq]
      calc (τ - φ u z) ^ 2 * starRingEnd ℂ τ * q (φ u z) * (2 * τ / (τ - φ u z) ^ 2)
          = 2 * (τ * starRingEnd ℂ τ) * q (φ u z) *
              ((τ - φ u z) ^ 2 / (τ - φ u z) ^ 2) := by ring
        _ = 2 * q (φ u z) := by rw [hτ_conj, div_self (pow_ne_zero 2 hden)]; ring
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt u hcomp).congr_deriv (by simp)
  have hcont : ContinuousOn (fun r : ℝ ↦ (Ψ (φ r z)).re) (Icc s t) :=
    Complex.continuous_re.comp_continuousOn
      (hΨ_diff.continuousOn.comp ((hf.continuousOn_t hz).mono fun r hr ↦ hs.trans hr.1)
        fun r hr ↦ hsemi.mapsTo (hs.trans hr.1) hz)
  exact monotoneOn_of_deriv_nonneg (convex_Icc s t) hcont
    (fun u hu ↦ by
      rw [interior_Icc] at hu
      exact (hderiv_orb u hu).differentiableAt.differentiableWithinAt)
    (fun u hu ↦ by
      rw [interior_Icc] at hu; rw [(hderiv_orb u hu).deriv]
      have hre := (isCaratheodoryOnDisc_iff.mp hBP.isCaratheodoryOnDisc).2 _
        (hsemi.mapsTo (hs.trans hu.1.le) hz)
      linarith)
    ⟨le_rfl, hst⟩ ⟨hst, le_rfl⟩ hst

/-- **Spectral value** `spectralValue φ` of a holomorphic semigroup `φ` on `Metric.ball (0 : ℂ) 1`
(equal to `0` if `φ` is not non-elliptic), defined for non-elliptic `φ` as
`-Real.log (lowerDilationLim (φ 1) (denjoyWolffPt φ)).toReal`. -/
@[expose] noncomputable def spectralValue (φ : ℝ → ℂ → ℂ) : ℝ := by
  classical
  exact if IsNonEllipticSemigroup φ then
    -Real.log (lowerDilationLim (φ 1) (denjoyWolffPt φ)).toReal
  else 0

/-- Definitional formula for `Complex.spectralValue`. -/
theorem spectralValue_def (φ : ℝ → ℂ → ℂ) :
    spectralValue φ =
      @ite ℝ (IsNonEllipticSemigroup φ) (Classical.propDecidable _)
        (-Real.log (lowerDilationLim (φ 1) (denjoyWolffPt φ)).toReal) 0 := rfl

private lemma horocycle_julia_one_of_re_cayley {τ z w : ℂ} (hτ : ‖τ‖ = 1)
    (hz : z ∈ ball (0 : ℂ) 1) (hw : w ∈ ball (0 : ℂ) 1)
    (hle : ((τ + z) / (τ - z)).re ≤ ((τ + w) / (τ - w)).re) :
    ‖τ - w‖ ^ 2 / (1 - ‖w‖ ^ 2) ≤ ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
  rw [re_cayley_tau_eq hτ hz, re_cayley_tau_eq hτ hw] at hle
  have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hz)
  have h1w := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.mp hw)
  have hdz : 0 < ‖τ - z‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hz; rw [← h, hτ] at this; exact lt_irrefl 1 this)) 2
  have hdw : 0 < ‖τ - w‖ ^ 2 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hw; rw [← h, hτ] at this; exact lt_irrefl 1 this)) 2
  rw [div_le_div_iff₀ hdz hdw] at hle
  rw [div_le_div_iff₀ h1w h1z]
  linarith

private lemma hasNontangentialLimit_semigroup_denjoyWolffPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {t : ℝ} (ht : 0 ≤ t) :
    HasNontangentialLimit (φ t) (denjoyWolffPt φ) (denjoyWolffPt φ) := by
  have hsemi := hφ.isHolomorphicSemigroup
  obtain ⟨hτ, _, _, _⟩ := hφ.denjoyWolffPt_spec
  set τ := denjoyWolffPt φ
  rw [hasNontangentialLimit_iff]
  intro M hM
  have hsq_lim : Tendsto (fun z : ℂ ↦ ‖τ - φ t z‖ ^ 2) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
    have hstolz0 : Tendsto (fun z : ℂ ↦ M * ‖τ - z‖) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
      have hid : Tendsto (fun z : ℂ ↦ τ - z) (𝓝[stolzRegion τ M] τ) (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := τ)).sub
          ((tendsto_id (x := 𝓝 τ)).mono_left nhdsWithin_le_nhds)
      simpa using hid.norm.const_mul M
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hstolz0
    filter_upwards [self_mem_nhdsWithin] with z hz
    obtain ⟨hz_ball, hz_st⟩ := mem_stolzRegion_iff.mp hz
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
    have h1z := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one hz_lt
    have h1fz := TauCeti.one_sub_sq_norm_pos_of_norm_lt_one
      (mem_ball_zero_iff.mp (hsemi.mapsTo ht hz_ball))
    have hjulia : ‖τ - φ t z‖ ^ 2 / (1 - ‖φ t z‖ ^ 2) ≤ ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := by
      have hm := hφ.re_cayley_denjoyWolffPt_mono hz_ball le_rfl ht
      rw [hsemi.zero_apply hz_ball] at hm
      exact horocycle_julia_one_of_re_cayley hτ hz_ball (hsemi.mapsTo ht hz_ball) hm
    have hj := (div_le_iff₀ h1fz).mp hjulia
    have hquot : ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ≤ M * ‖τ - z‖ := by
      rw [div_le_iff₀ h1z]
      have h1 : ‖τ - z‖ ^ 2 ≤ M * (1 - ‖z‖) * ‖τ - z‖ := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hz_st.le (norm_nonneg _)
      have h2 : 0 ≤ M * (1 - ‖z‖) * ‖τ - z‖ :=
        mul_nonneg (by nlinarith [sub_pos.mpr hz_lt]) (norm_nonneg _)
      nlinarith [norm_nonneg z]
    have h1fz_le : 1 - ‖φ t z‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖φ t z‖]
    calc ‖τ - φ t z‖ ^ 2
        ≤ (‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * (1 - ‖φ t z‖ ^ 2) := hj
      _ ≤ (‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) * 1 :=
          mul_le_mul_of_nonneg_left h1fz_le (by positivity)
      _ = ‖τ - z‖ ^ 2 / (1 - ‖z‖ ^ 2) := mul_one _
      _ ≤ M * ‖τ - z‖ := hquot
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_lim
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun z ↦ by
    dsimp only [Function.comp_apply]
    rw [Real.sqrt_sq (norm_nonneg _), norm_sub_rev]

private lemma exists_angularDeriv_semigroup_at_denjoyWolffPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ lowerDilationLim (φ t) (denjoyWolffPt φ) = (δ : EReal) ∧
      HasAngularDerivAt (φ t) (denjoyWolffPt φ) (denjoyWolffPt φ) (δ : ℂ) := by
  have hsemi := hφ.isHolomorphicSemigroup
  obtain ⟨hτ, _, _, _⟩ := hφ.denjoyWolffPt_spec
  set τ := denjoyWolffPt φ
  have hmaps := hsemi.mapsTo ht
  have hdiff := hsemi.differentiableOn ht
  have hrad_le_one : ∀ r : ℝ, 0 ≤ r → r < 1 →
      (1 - ‖φ t ((r : ℂ) * τ)‖) / (1 - ‖(r : ℂ) * τ‖) ≤ 1 := by
    intro r hr0 hr1
    have hz : (r : ℂ) * τ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hτ, mul_one]
      exact hr1
    have hw : φ t ((r : ℂ) * τ) ∈ ball (0 : ℂ) 1 := hmaps hz
    have hw_lt : ‖φ t ((r : ℂ) * τ)‖ < 1 := mem_ball_zero_iff.mp hw
    have hm := hφ.re_cayley_denjoyWolffPt_mono hz le_rfl ht
    rw [hsemi.zero_apply hz] at hm
    have hj := horocycle_julia_one_of_re_cayley hτ hz hw hm
    have hnorm_rz : ‖(r : ℂ) * τ‖ = r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, hτ, mul_one]
    have hsub_rz : ‖τ - (r : ℂ) * τ‖ = 1 - r := by
      have : τ - (r : ℂ) * τ = ((1 - r : ℝ) : ℂ) * τ := by push_cast; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hτ, mul_one]
    rw [hnorm_rz, hsub_rz] at hj
    have htri : 1 - ‖φ t ((r : ℂ) * τ)‖ ≤ ‖τ - φ t ((r : ℂ) * τ)‖ := by
      have := norm_sub_norm_le τ (φ t ((r : ℂ) * τ))
      rwa [hτ] at this
    have hlow : (1 - ‖φ t ((r : ℂ) * τ)‖) / (1 + ‖φ t ((r : ℂ) * τ)‖) ≤
        ‖τ - φ t ((r : ℂ) * τ)‖ ^ 2 / (1 - ‖φ t ((r : ℂ) * τ)‖ ^ 2) := by
      have h1w : 0 < 1 - ‖φ t ((r : ℂ) * τ)‖ ^ 2 := by nlinarith [norm_nonneg (φ t ((r : ℂ) * τ))]
      have h1pw : 0 < 1 + ‖φ t ((r : ℂ) * τ)‖ := by linarith [norm_nonneg (φ t ((r : ℂ) * τ))]
      rw [div_le_div_iff₀ h1pw h1w]
      have hsq : (1 - ‖φ t ((r : ℂ) * τ)‖) ^ 2 ≤ ‖τ - φ t ((r : ℂ) * τ)‖ ^ 2 :=
        pow_le_pow_left₀ (by linarith) htri 2
      nlinarith
    have hr_eq : (1 - r) ^ 2 / (1 - r ^ 2) = (1 - r) / (1 + r) := by
      have h1mr2 : 1 - r ^ 2 ≠ 0 := by nlinarith
      have h1pr : 1 + r ≠ 0 := by linarith
      rw [div_eq_div_iff h1mr2 h1pr]; ring
    have hcmp : (1 - ‖φ t ((r : ℂ) * τ)‖) / (1 + ‖φ t ((r : ℂ) * τ)‖) ≤ (1 - r) / (1 + r) :=
      hlow.trans (hj.trans_eq hr_eq)
    rw [div_le_div_iff₀ (by linarith [norm_nonneg (φ t ((r : ℂ) * τ))]) (by linarith)] at hcmp
    have hge : r ≤ ‖φ t ((r : ℂ) * τ)‖ := by nlinarith
    rw [hnorm_rz, div_le_one (by linarith)]
    linarith
  have hlim_le : lowerDilationLim (φ t) τ ≤ (1 : EReal) := by
    let r : ℕ → ℝ := fun n ↦ 1 - 1 / ((n : ℝ) + 2)
    have hr0 : ∀ n, 0 ≤ r n := fun n ↦ by
      have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
      dsimp [r]; linarith
    have hr1 : ∀ n, r n < 1 := fun n ↦ by
      dsimp [r]; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
    have hr_lim : Tendsto r atTop (𝓝 1) := by
      simpa [r, one_div] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
    have hz_within : Tendsto (fun n ↦ (r n : ℂ) * τ) atTop (𝓝[ball (0 : ℂ) 1] τ) :=
      tendsto_nhdsWithin_iff.mpr
        ⟨by simpa using ((continuous_ofReal.tendsto 1).comp hr_lim).mul_const τ,
         Eventually.of_forall fun n ↦ by
           rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hr0 n), hτ,
             mul_one]
           exact hr1 n⟩
    rw [lowerDilationLim_def]
    refine (liminf_le_liminf_of_le hz_within).trans ?_
    have hconst_lim : liminf (fun _ : ℕ ↦ (1 : EReal)) atTop = (1 : EReal) :=
      liminf_const (f := atTop) (1 : EReal)
    rw [← hconst_lim]
    refine liminf_le_liminf (Eventually.of_forall fun (n : ℕ) ↦ ?_)
    change (((1 - ‖φ t ((r n : ℂ) * τ)‖) / (1 - ‖(r n : ℂ) * τ‖) : ℝ) : EReal) ≤ (1 : EReal)
    exact_mod_cast hrad_le_one (r n) (hr0 n) (hr1 n)
  have hlt_top : lowerDilationLim (φ t) τ < ⊤ := hlim_le.trans_lt (EReal.coe_lt_top 1)
  obtain ⟨η, c, hang⟩ := ((julia_caratheodory_tfae hdiff hmaps hτ).out 1 3 rfl rfl).mp hlt_top
  have hφ_lim := hasNontangentialLimit_semigroup_denjoyWolffPt hφ ht
  have hη_eq : η = τ := hang.hasNontangentialLimit.unique hτ hφ_lim
  subst hη_eq
  obtain ⟨hc_pos, hlow_eq, hc_real, _⟩ := hang.eq_mul_lowerDilationLim hdiff hmaps
  have hconj_τ : starRingEnd ℂ τ * τ = 1 := by
    rw [mul_comm, mul_conj', hτ]; norm_num
  rw [hconj_τ, one_mul] at hc_real
  set δ : ℝ := ‖c‖
  have hδ_le : δ ≤ 1 := by
    rw [hlow_eq] at hlim_le
    exact EReal.coe_le_coe_iff.mp hlim_le
  exact ⟨δ, hc_pos, hδ_le, hlow_eq, hc_real ▸ hang⟩

/-- Nonnegativity of the spectral value: `0 ≤ spectralValue φ` for every `φ : ℝ → ℂ → ℂ`. -/
theorem spectralValue_nonneg (φ : ℝ → ℂ → ℂ) : 0 ≤ spectralValue φ := by
  classical
  rw [spectralValue_def]
  split_ifs with hφ
  · obtain ⟨δ, hδ_pos, hδ_le, hlow_eq, _⟩ :=
      exists_angularDeriv_semigroup_at_denjoyWolffPt hφ zero_le_one
    rw [hlow_eq, EReal.toReal_coe, neg_nonneg]
    exact Real.log_nonpos hδ_pos.le hδ_le
  · exact le_rfl

/-- **Continuous-time Denjoy–Wolff theorem for non-elliptic semigroups**: for every non-elliptic
semigroup `φ`, `φ t` converges locally uniformly on `Metric.ball (0 : ℂ) 1` to the constant
`denjoyWolffPt φ` as `t → +∞` (`atTop : Filter ℝ`). -/
theorem IsNonEllipticSemigroup.tendstoLocallyUniformlyOn_denjoyWolffPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) :
    TendstoLocallyUniformlyOn φ (fun _ ↦ denjoyWolffPt φ) atTop (ball (0 : ℂ) 1) := by
  have hsemi := hφ.isHolomorphicSemigroup
  set τ := denjoyWolffPt φ
  have hdiff1 := hsemi.differentiableOn zero_le_one
  have hmaps1 := hsemi.mapsTo zero_le_one
  have hnot_ell1 : ¬ IsEllipticAut (φ 1) := fun hell ↦ by
    obtain ⟨_, _, z, hz, hfix⟩ := isEllipticAut_iff.mp hell
    exact hφ.apply_ne_self one_pos hz hfix
  obtain ⟨w, ⟨hw_cl, hconv_it, _, _⟩, _⟩ := denjoy_wolff hdiff1 hmaps1 hnot_ell1
  obtain ⟨δ, _, hδ_le, _, hang1⟩ := exists_angularDeriv_semigroup_at_denjoyWolffPt hφ zero_le_one
  have hw_eq : w = τ :=
    eq_of_tendstoLocallyUniformlyOn_iterate_of_hasAngularDerivAt hdiff1 hmaps1 hw_cl hconv_it
      hδ_le hang1
  subst hw_eq
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball]
  intro K hK_sub hK_cpt
  by_cases hK_emp : K = ∅
  · subst hK_emp; exact tendstoUniformlyOn_empty
  have hK_ne : K.Nonempty := ne_empty_iff_nonempty.mp hK_emp
  obtain ⟨z₀, hz₀K, hmaxK⟩ := hK_cpt.exists_isMaxOn hK_ne continuous_norm.continuousOn
  set r : ℝ := (‖z₀‖ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith [mem_ball_zero_iff.mp (hK_sub hz₀K)]
  have hr_m1 : -1 < r := by dsimp [r]; linarith [norm_nonneg z₀]
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hf := hsemi.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hcpt0 : IsCompact ((fun s : ℝ ↦ φ s 0) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn ((hf.continuousOn_t h0_ball).mono Icc_subset_Ici_self)
  obtain ⟨w₀, hw₀_mem, hmax0⟩ := hcpt0.exists_isMaxOn
    ⟨φ 0 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ continuous_norm.continuousOn
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
    obtain ⟨s, hs, rfl⟩ := hw₀_mem; exact hsemi.mapsTo hs.1 h0_ball
  set r₀ : ℝ := (‖w₀‖ + 1) / 2
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith [mem_ball_zero_iff.mp hw₀_ball]
  have hr₀_m1 : -1 < r₀ := by dsimp [r₀]; linarith [norm_nonneg w₀]
  set R : ℝ := Real.artanh r + Real.artanh r₀
  have hstay : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ K, φ s z ∈ closedBall (0 : ℂ) (Real.tanh R) := by
    intro s hs z hzK
    have hz_ball : z ∈ ball (0 : ℂ) 1 := hK_sub hzK
    have htri := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo hs.1 hz_ball) h0_ball
      (hsemi.mapsTo hs.1 h0_ball)
    have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn hs.1) (hsemi.mapsTo hs.1)
      hz_ball h0_ball
    have hz_le_r : ‖z‖ ≤ r := by
      have : ‖z‖ ≤ ‖z₀‖ := hmaxK hzK
      dsimp [r]; linarith [mem_ball_zero_iff.mp (hK_sub hz₀K)]
    have h0_le_r₀ : ‖φ s 0‖ ≤ r₀ := by
      have : ‖φ s 0‖ ≤ ‖w₀‖ := hmax0 ⟨s, hs, rfl⟩
      dsimp [r₀]; linarith [mem_ball_zero_iff.mp hw₀_ball]
    have hd1 : TauCeti.hyperbolicDist z 0 ≤ Real.artanh r := by
      refine (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh (mem_ball_zero_iff.mp hz_ball)
        (Real.artanh r)).mpr ?_
      rw [Real.tanh_artanh ⟨hr_m1, hr1⟩]
      exact hz_le_r
    have hd2 : TauCeti.hyperbolicDist (φ s 0) 0 ≤ Real.artanh r₀ := by
      refine (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
        (mem_ball_zero_iff.mp (hsemi.mapsTo hs.1 h0_ball)) (Real.artanh r₀)).mpr ?_
      rw [Real.tanh_artanh ⟨hr₀_m1, hr₀1⟩]
      exact h0_le_r₀
    have hd_tot : TauCeti.hyperbolicDist (φ s z) 0 ≤ R := by dsimp [R]; linarith
    exact mem_closedBall_zero_iff.mpr ((TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (mem_ball_zero_iff.mp (hsemi.mapsTo hs.1 hz_ball)) R).mp hd_tot)
  have hunif_R : TendstoUniformlyOn (fun n z ↦ (φ 1)^[n] z) (fun _ ↦ τ) atTop
      (closedBall (0 : ℂ) (Real.tanh R)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_ball).mp hconv_it _
      (closedBall_subset_ball (Real.tanh_lt_one R)) (isCompact_closedBall 0 (Real.tanh R))
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif_R ε hε)
  refine eventually_atTop.mpr ⟨(N : ℝ) + 1, fun t ht z hzK ↦ ?_⟩
  have ht_nn : 0 ≤ t := by linarith [Nat.cast_nonneg (α := ℝ) N]
  set n : ℕ := ⌊t⌋₊
  have hn_ge : N ≤ n := Nat.le_floor (by linarith)
  have hs0 : 0 ≤ t - (n : ℝ) := sub_nonneg.mpr (Nat.floor_le ht_nn)
  have hs1 : t - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hmem_R := hstay (t - (n : ℝ)) ⟨hs0, hs1⟩ z hzK
  have heq_it : φ t z = (φ 1)^[n] (φ (t - (n : ℝ)) z) := by
    rw [iterate_apply_eq_semigroup hsemi n
      (closedBall_subset_ball (Real.tanh_lt_one R) hmem_R),
      ← hsemi.add_apply (Nat.cast_nonneg n) hs0 (hK_sub hzK), add_sub_cancel]
  rw [heq_it]
  exact hN n hn_ge _ hmem_R

/-- Pointwise convergence `φ t z → denjoyWolffPt φ` as `t → +∞` for every `z ∈ ball 0 1`. -/
theorem IsNonEllipticSemigroup.tendsto_denjoyWolffPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun t : ℝ ↦ φ t z) atTop (𝓝 (denjoyWolffPt φ)) :=
  hφ.tendstoLocallyUniformlyOn_denjoyWolffPt.tendsto_at hz

/-- **Chain rule for angular derivatives** (`HasAngularDerivAt.comp`): if `ψ` is a holomorphic
self-map of `Metric.ball (0 : ℂ) 1` with `HasAngularDerivAt ψ ω η c₁`, and `χ` is a holomorphic
self-map of `Metric.ball (0 : ℂ) 1` with `HasAngularDerivAt χ η ζ c₂`, then `χ ∘ ψ` has angular
derivative `c₂ * c₁` at `ω` with boundary value `ζ`. -/
theorem HasAngularDerivAt.comp {ψ χ : ℂ → ℂ}
    (hψ_diff : DifferentiableOn ℂ ψ (ball 0 1)) (hψ_maps : MapsTo ψ (ball 0 1) (ball 0 1))
    {ω η ζ c₁ c₂ : ℂ} (hψ : HasAngularDerivAt ψ ω η c₁) (hχ : HasAngularDerivAt χ η ζ c₂) :
    HasAngularDerivAt (χ ∘ ψ) ω ζ (c₂ * c₁) := by
  obtain ⟨hω, hη, hψ_lim⟩ := hasAngularDerivAt_iff.mp hψ
  obtain ⟨_, hζ, hχ_lim⟩ := hasAngularDerivAt_iff.mp hχ
  obtain ⟨hc₁_pos, _, _, _⟩ := hψ.eq_mul_lowerDilationLim hψ_diff hψ_maps
  refine hasAngularDerivAt_iff.mpr ⟨hω, hζ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
  set M' : ℝ := 4 * M + 2
  have hM'1 : 1 < M' := by dsimp [M']; linarith
  have hjulia := julia_lemma_of_hasAngularDerivAt hψ_diff hψ_maps hψ
  have hquot_ev : ∀ᶠ z in 𝓝[stolzRegion ω M] ω, ‖c₁‖ / 2 < ‖(η - ψ z) / (ω - z)‖ :=
    ((hasNontangentialLimit_iff.mp hψ_lim) M hM).norm.eventually
      (Ioi_mem_nhds (half_lt_self hc₁_pos))
  have hstolz_map : ∀ᶠ z in 𝓝[stolzRegion ω M] ω, ψ z ∈ stolzRegion η M' := by
    filter_upwards [self_mem_nhdsWithin, hquot_ev] with z hz hq
    obtain ⟨hz_ball, hz_st⟩ := mem_stolzRegion_iff.mp hz
    have hψz_ball : ψ z ∈ ball (0 : ℂ) 1 := hψ_maps hz_ball
    have hψz_lt : ‖ψ z‖ < 1 := mem_ball_zero_iff.mp hψz_ball
    have h1ψz_pos : 0 < 1 - ‖ψ z‖ := sub_pos.mpr hψz_lt
    have hωz_pos : 0 < ‖ω - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      have := mem_ball_zero_iff.mp hz_ball; rw [← h, hω] at this; exact lt_irrefl 1 this)
    have hηψ_pos : 0 < ‖η - ψ z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h ↦ by
      rw [← h, hη] at hψz_lt; exact lt_irrefl 1 hψz_lt)
    rw [norm_div, lt_div_iff₀ hωz_pos] at hq
    have hωz_le : ‖ω - z‖ ≤ (2 / ‖c₁‖) * ‖η - ψ z‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₁_pos]
      linarith
    have hj := hjulia z hz_ball
    have h1 : ‖η - ψ z‖ ^ 2 / (2 * (1 - ‖ψ z‖)) ≤ ‖η - ψ z‖ ^ 2 / (1 - ‖ψ z‖ ^ 2) := by
      have hden1 : 0 < 1 - ‖ψ z‖ ^ 2 := by nlinarith [norm_nonneg (ψ z)]
      exact div_le_div_of_nonneg_left (sq_nonneg _) hden1 (by nlinarith [norm_nonneg (ψ z)])
    have h2 : ‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2) ≤ M * ‖ω - z‖ := by
      have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz_ball
      have hden2 : 0 < 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
      rw [div_le_iff₀ hden2]
      have hz2 : ‖ω - z‖ * ‖ω - z‖ ≤ M * (1 - ‖z‖) * ‖ω - z‖ :=
        mul_le_mul_of_nonneg_right hz_st.le hωz_pos.le
      have hM_pos : 0 < M := by linarith
      nlinarith [norm_nonneg z]
    have h3 : ‖η - ψ z‖ ^ 2 / (2 * (1 - ‖ψ z‖)) ≤ 2 * M * ‖η - ψ z‖ := by
      calc ‖η - ψ z‖ ^ 2 / (2 * (1 - ‖ψ z‖))
          ≤ ‖c₁‖ * (‖ω - z‖ ^ 2 / (1 - ‖z‖ ^ 2)) := h1.trans hj
        _ ≤ ‖c₁‖ * (M * ‖ω - z‖) := mul_le_mul_of_nonneg_left h2 hc₁_pos.le
        _ ≤ ‖c₁‖ * (M * ((2 / ‖c₁‖) * ‖η - ψ z‖)) := by
            have hM_pos : 0 < M := by linarith
            gcongr
        _ = 2 * M * ‖η - ψ z‖ := by field_simp [hc₁_pos.ne']
    rw [div_le_iff₀ (by positivity)] at h3
    have h4 : ‖η - ψ z‖ ≤ 4 * M * (1 - ‖ψ z‖) := by nlinarith
    refine mem_stolzRegion_iff.mpr ⟨hψz_ball, ?_⟩
    dsimp [M']
    linarith
  have hψ_tendsto : Tendsto ψ (𝓝[stolzRegion ω M] ω) (𝓝[stolzRegion η M'] η) :=
    tendsto_nhdsWithin_iff.mpr
      ⟨(hasNontangentialLimit_iff.mp hψ.hasNontangentialLimit) M hM, hstolz_map⟩
  have hχ_comp : Tendsto (fun z ↦ (ζ - χ (ψ z)) / (η - ψ z))
      (𝓝[stolzRegion ω M] ω) (𝓝 c₂) :=
    ((hasNontangentialLimit_iff.mp hχ_lim) M' hM'1).comp hψ_tendsto
  refine (hχ_comp.mul ((hasNontangentialLimit_iff.mp hψ_lim) M hM)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  obtain ⟨hz_ball, _⟩ := mem_stolzRegion_iff.mp hz
  have h1 : ω - z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp hz_ball; rw [← h, hω] at this; exact lt_irrefl 1 this
  have h2 : η - ψ z ≠ 0 := sub_ne_zero.mpr fun h ↦ by
    have := mem_ball_zero_iff.mp (hψ_maps hz_ball); rw [← h, hη] at this; exact lt_irrefl 1 this
  dsimp only [Function.comp_apply]
  field_simp [h1, h2]

/-- **Angular derivative Cocycle & Formula (`φ_t'(τ) = exp(-μ t)`)**: for every non-elliptic
semigroup `φ` and every `t ≥ 0`, `φ t` has angular derivative `Real.exp (-spectralValue φ * t)` at
`denjoyWolffPt φ`, and `lowerDilationLim (φ t) (denjoyWolffPt φ) =
(Real.exp (-spectralValue φ * t) : EReal)`. -/
theorem IsNonEllipticSemigroup.hasAngularDerivAt_denjoyWolffPt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {t : ℝ} (ht : 0 ≤ t) :
    HasAngularDerivAt (φ t) (denjoyWolffPt φ) (denjoyWolffPt φ)
      ((Real.exp (-spectralValue φ * t) : ℝ) : ℂ) ∧
    lowerDilationLim (φ t) (denjoyWolffPt φ) =
      (Real.exp (-spectralValue φ * t) : EReal) := by
  have hsemi := hφ.isHolomorphicSemigroup
  set τ := denjoyWolffPt φ
  obtain ⟨hτ, _, _, _⟩ := hφ.denjoyWolffPt_spec
  let d : ℝ → ℝ := fun s ↦ (lowerDilationLim (φ s) τ).toReal
  have hd_spec : ∀ {s : ℝ}, 0 ≤ s →
      0 < d s ∧ d s ≤ 1 ∧ lowerDilationLim (φ s) τ = (d s : EReal) ∧
        HasAngularDerivAt (φ s) τ τ (d s : ℂ) := by
    intro s hs
    obtain ⟨δ, hδ0, hδ1, hlow, hang⟩ := exists_angularDeriv_semigroup_at_denjoyWolffPt hφ hs
    have hd_eq : d s = δ := by dsimp [d, τ]; rw [hlow, EReal.toReal_coe]
    exact ⟨hd_eq ▸ hδ0, hd_eq ▸ hδ1, hd_eq ▸ hlow, hd_eq ▸ hang⟩
  have hd_mul : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → 0 ≤ s₂ → d (s₁ + s₂) = d s₁ * d s₂ := by
    intro s₁ s₂ hs₁ hs₂
    obtain ⟨_, _, _, hang₁⟩ := hd_spec hs₁
    obtain ⟨_, _, _, hang₂⟩ := hd_spec hs₂
    obtain ⟨_, _, _, hang₁₂⟩ := hd_spec (add_nonneg hs₁ hs₂)
    have hcomp := hang₂.comp (hsemi.differentiableOn hs₂) (hsemi.mapsTo hs₂) hang₁
    have hang_eq : HasAngularDerivAt (φ (s₁ + s₂)) τ τ ((d s₁ * d s₂ : ℝ) : ℂ) := by
      refine hasAngularDerivAt_iff.mpr ⟨hτ, hτ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
      have hc_lim : Tendsto (fun z ↦ (τ - (φ s₁ ∘ φ s₂) z) / (τ - z))
          (𝓝[stolzRegion τ M] τ) (𝓝 ((d s₁ * d s₂ : ℝ) : ℂ)) := by
        push_cast
        exact (hasNontangentialLimit_iff.mp (hasAngularDerivAt_iff.mp hcomp).2.2) M hM
      refine hc_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      dsimp only [Function.comp_apply]
      rw [hsemi.add_apply hs₁ hs₂ (mem_stolzRegion_iff.mp hz).1]
    exact ofReal_injective (hang₁₂.unique_deriv hang_eq)
  have hd_zero : d 0 = 1 := by
    obtain ⟨_, _, _, hang0⟩ := hd_spec le_rfl
    have hid : HasAngularDerivAt (φ 0) τ τ 1 := by
      refine hasAngularDerivAt_iff.mpr ⟨hτ, hτ, hasNontangentialLimit_iff.mpr fun M hM ↦ ?_⟩
      have hid_lim := (hasAngularDerivAt_iff.mp (hasAngularDerivAt_id hτ)).2.2
      refine ((hasNontangentialLimit_iff.mp hid_lim) M hM).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hsemi.zero_apply (mem_stolzRegion_iff.mp hz).1, id]
    exact ofReal_injective (hang0.unique_deriv hid)
  let L : ℝ → ℝ := fun s ↦ -Real.log (d s)
  have hL_nn : ∀ {s : ℝ}, 0 ≤ s → 0 ≤ L s := fun {s} hs ↦ by
    obtain ⟨h0, h1, _, _⟩ := hd_spec hs
    dsimp [L]; linarith [Real.log_nonpos h0.le h1]
  have hL_add : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → 0 ≤ s₂ → L (s₁ + s₂) = L s₁ + L s₂ :=
    fun {s₁ s₂} hs₁ hs₂ ↦ by
      dsimp [L]
      rw [hd_mul hs₁ hs₂, Real.log_mul (hd_spec hs₁).1.ne' (hd_spec hs₂).1.ne']
      ring
  have hL_zero : L 0 = 0 := by simp [L, hd_zero]
  have hL_mono : ∀ {s₁ s₂ : ℝ}, 0 ≤ s₁ → s₁ ≤ s₂ → L s₁ ≤ L s₂ := fun {s₁ s₂} hs₁ hs₁₂ ↦ by
    have hsplit : s₂ = s₁ + (s₂ - s₁) := by ring
    rw [hsplit, hL_add hs₁ (sub_nonneg.mpr hs₁₂)]
    linarith [hL_nn (sub_nonneg.mpr hs₁₂)]
  have hL_nat_mul : ∀ (n : ℕ) {s : ℝ}, 0 ≤ s → L ((n : ℝ) * s) = (n : ℝ) * L s := by
    intro n
    induction n with
    | zero => intro s _; simp [hL_zero]
    | succ n ih =>
      intro s hs
      have hsplit : ((n + 1 : ℕ) : ℝ) * s = (n : ℝ) * s + s := by push_cast; ring
      rw [hsplit, hL_add (by positivity) hs, ih hs]
      push_cast; ring
  have hL_rat : ∀ q : ℚ, 0 ≤ q → L (q : ℝ) = (q : ℝ) * L 1 := by
    intro q hq
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (Rat.num_nonneg.mpr hq)
    have hq_eq : (q : ℝ) = (n : ℝ) / (q.den : ℝ) := by
      rw [Rat.cast_def, hn]; simp
    have h1 : (q.den : ℝ) * L (q : ℝ) = L ((q.den : ℝ) * (q : ℝ)) :=
      (hL_nat_mul q.den (Rat.cast_nonneg.mpr hq)).symm
    have h2 : (q.den : ℝ) * (q : ℝ) = (n : ℝ) * 1 := by
      rw [hq_eq, mul_div_cancel₀ _ hden_pos.ne', mul_one]
    rw [h2, hL_nat_mul n zero_le_one] at h1
    calc L (q : ℝ) = ((q.den : ℝ) * L (q : ℝ)) / (q.den : ℝ) :=
            (mul_div_cancel_left₀ _ hden_pos.ne').symm
      _ = ((n : ℝ) * L 1) / (q.den : ℝ) := by rw [h1]
      _ = (q : ℝ) * L 1 := by rw [hq_eq]; ring
  have hL_eq : L t = L 1 * t := by
    apply le_antisymm
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      by_cases hL1 : L 1 = 0
      · obtain ⟨q, hqt⟩ := exists_rat_gt t
        have hq0 : 0 ≤ q := by exact_mod_cast ht.trans hqt.le
        calc L t ≤ L (q : ℝ) := hL_mono ht hqt.le
          _ = (q : ℝ) * L 1 := hL_rat q hq0
          _ = 0 := by rw [hL1, mul_zero]
          _ < L 1 * t + ε := by rw [hL1, zero_mul, zero_add]; exact hε
      · have hL1_pos : 0 < L 1 := lt_of_le_of_ne (hL_nn zero_le_one) (Ne.symm hL1)
        have hlt_eps : t < t + ε / L 1 := lt_add_of_pos_right t (div_pos hε hL1_pos)
        obtain ⟨q, hqt, hq_lt⟩ := exists_rat_btwn hlt_eps
        have hq0 : 0 ≤ q := by exact_mod_cast ht.trans hqt.le
        calc L t ≤ L (q : ℝ) := hL_mono ht hqt.le
          _ = (q : ℝ) * L 1 := hL_rat q hq0
          _ < (t + ε / L 1) * L 1 := mul_lt_mul_of_pos_right hq_lt hL1_pos
          _ = L 1 * t + ε := by field_simp [hL1_pos.ne']
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · rw [mul_zero, hL_zero]; linarith
      · by_cases hL1 : L 1 = 0
        · rw [hL1, zero_mul]; linarith [hL_nn ht]
        · have hL1_pos : 0 < L 1 := lt_of_le_of_ne (hL_nn zero_le_one) (Ne.symm hL1)
          obtain ⟨q, hq_gt, hqt⟩ := exists_rat_btwn (show max 0 (t - ε / L 1) < t from
            max_lt ht_pos (by linarith [div_pos hε hL1_pos]))
          have hq0 : 0 ≤ q := by exact_mod_cast (le_max_left 0 (t - ε / L 1)).trans hq_gt.le
          have hq_ge : t - ε / L 1 < (q : ℝ) := (le_max_right 0 (t - ε / L 1)).trans_lt hq_gt
          have hle_t : L (q : ℝ) ≤ L t := hL_mono (Rat.cast_nonneg.mpr hq0) hqt.le
          rw [hL_rat q hq0] at hle_t
          calc L 1 * t = (t - ε / L 1) * L 1 + ε := by field_simp [hL1_pos.ne']; ring
            _ < (q : ℝ) * L 1 + ε := by nlinarith
            _ ≤ L t + ε := by linarith
  have hL1_spec : L 1 = spectralValue φ := by
    classical
    rw [spectralValue_def, ite_eq_left_iff.mpr fun hnot ↦ (hnot hφ).elim]
  have hdt_eq : d t = Real.exp (-spectralValue φ * t) := by
    have hlog : Real.log (d t) = -spectralValue φ * t := by
      have h1 := hL_eq
      rw [hL1_spec] at h1
      dsimp [L] at h1
      linarith
    rw [← hlog, Real.exp_log (hd_spec ht).1]
  obtain ⟨_, _, hlow_t, hang_t⟩ := hd_spec ht
  rw [hdt_eq] at hlow_t hang_t
  exact ⟨hang_t, hlow_t⟩

private lemma hyperbolicDist_denjoyWolff_lower {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {t : ℝ} (ht : 0 < t) :
    spectralValue φ / 2 ≤ TauCeti.hyperbolicDist (φ t 0) 0 / t := by
  have hsemi := hφ.isHolomorphicSemigroup
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  set μ := spectralValue φ
  set τ := denjoyWolffPt φ
  obtain ⟨hτ, _, _, _⟩ := hφ.denjoyWolffPt_spec
  obtain ⟨hang_t, _⟩ := hφ.hasAngularDerivAt_denjoyWolffPt ht.le
  have hj := julia_lemma_of_hasAngularDerivAt (hsemi.differentiableOn ht.le)
    (hsemi.mapsTo ht.le) hang_t 0 h0_ball
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), sub_zero, hτ, norm_zero] at hj
  simp only [one_pow, zero_pow two_ne_zero, sub_zero, div_one, mul_one] at hj
  set w := φ t 0
  have hw_lt : ‖w‖ < 1 := mem_ball_zero_iff.mp (hsemi.mapsTo ht.le h0_ball)
  have htri : 1 - ‖w‖ ≤ ‖τ - w‖ := by
    have := norm_sub_norm_le τ w; rwa [hτ] at this
  have hlow : (1 - ‖w‖) / (1 + ‖w‖) ≤ ‖τ - w‖ ^ 2 / (1 - ‖w‖ ^ 2) := by
    have h1w : 0 < 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    have h1pw : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
    rw [div_le_div_iff₀ h1pw h1w]
    have hsq : (1 - ‖w‖) ^ 2 ≤ ‖τ - w‖ ^ 2 := pow_le_pow_left₀ (by linarith) htri 2
    nlinarith
  have hle_exp : (1 - ‖w‖) / (1 + ‖w‖) ≤ Real.exp (-μ * t) := hlow.trans hj
  have h1mw_pos : 0 < 1 - ‖w‖ := by linarith
  have h1pw_pos : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have hge_exp : Real.exp (μ * t) ≤ (1 + ‖w‖) / (1 - ‖w‖) := by
    have hinv := one_div_le_one_div_of_le (div_pos h1mw_pos h1pw_pos) hle_exp
    rw [one_div_div] at hinv
    have hexp_inv : 1 / Real.exp (-μ * t) = Real.exp (μ * t) := by
      rw [one_div, ← Real.exp_neg, neg_mul, neg_neg]
    rwa [hexp_inv] at hinv
  have hd_eq := TauCeti.hyperbolicDist_zero_right_eq_half_log hw_lt
  have hlog_ge : μ * t ≤ Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := by
    calc μ * t = Real.log (Real.exp (μ * t)) := (Real.log_exp _).symm
      _ ≤ Real.log ((1 + ‖w‖) / (1 - ‖w‖)) := Real.log_le_log (Real.exp_pos _) hge_exp
  rw [le_div_iff₀ ht, hd_eq]
  linarith

private lemma exists_ball_hyperbolicDist_step_lt {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ z₁ ∈ ball (0 : ℂ) 1, TauCeti.hyperbolicDist z₁ (φ 1 z₁) < spectralValue φ / 2 + ε / 3 := by
  set μ := spectralValue φ
  set τ := denjoyWolffPt φ
  obtain ⟨hτ, _, _, _⟩ := hφ.denjoyWolffPt_spec
  obtain ⟨hang1, _⟩ := hφ.hasAngularDerivAt_denjoyWolffPt zero_le_one
  rw [mul_one] at hang1
  have hrad_c : Tendsto (fun r : ℝ ↦ (τ - φ 1 ((r : ℂ) * τ)) / (τ - (r : ℂ) * τ))
      (𝓝[<] 1) (𝓝 ((Real.exp (-μ) : ℝ) : ℂ)) := hang1.tendsto_radial_div
  let c_fn : ℝ → ℂ := fun r ↦ (τ - φ 1 ((r : ℂ) * τ)) / (τ - (r : ℂ) * τ)
  have hnum_lim : Tendsto (fun r : ℝ ↦ ‖c_fn r - 1‖) (𝓝[<] 1) (𝓝 (1 - Real.exp (-μ))) := by
    have h1 := (hrad_c.sub (tendsto_const_nhds (x := (1 : ℂ)))).norm
    have hexp_le : Real.exp (-μ) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith [spectralValue_nonneg φ])
    have hnorm_val : ‖((Real.exp (-μ) : ℝ) : ℂ) - 1‖ = 1 - Real.exp (-μ) := by
      rw [← ofReal_one, ← ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_nonneg (by linarith)]
    rwa [hnorm_val] at h1
  have hden_lim : Tendsto (fun r : ℝ ↦ ‖1 + (r : ℂ) * starRingEnd ℂ (c_fn r)‖)
      (𝓝[<] 1) (𝓝 (1 + Real.exp (-μ))) := by
    have hr_c : Tendsto (fun r : ℝ ↦ (r : ℂ)) (𝓝[<] 1) (𝓝 1) := by
      simpa using (continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    have hconj_lim : Tendsto (fun r : ℝ ↦ starRingEnd ℂ (c_fn r)) (𝓝[<] 1)
        (𝓝 ((Real.exp (-μ) : ℝ) : ℂ)) := by
      have hc := (Complex.continuous_conj.tendsto ((Real.exp (-μ) : ℝ) : ℂ)).comp hrad_c
      rw [Complex.conj_ofReal] at hc
      exact hc
    have hsum := ((tendsto_const_nhds (x := (1 : ℂ))).add (hr_c.mul hconj_lim)).norm
    have hnorm_val : ‖(1 : ℂ) + 1 * ((Real.exp (-μ) : ℝ) : ℂ)‖ = 1 + Real.exp (-μ) := by
      rw [one_mul, ← ofReal_one, ← ofReal_add, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    rwa [hnorm_val] at hsum
  have hph_lim : Tendsto
      (fun r : ℝ ↦ TauCeti.pseudoHyperbolicExpr ((r : ℂ) * τ) (φ 1 ((r : ℂ) * τ)))
      (𝓝[<] 1) (𝓝 (Real.tanh (μ / 2))) := by
    have htanh_eq : (1 - Real.exp (-μ)) / (1 + Real.exp (-μ)) = Real.tanh (μ / 2) := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : Real.exp (μ / 2) ≠ 0 := (Real.exp_pos _).ne'
      have hexp_m : Real.exp (-μ) = Real.exp (-(μ / 2)) * Real.exp (-(μ / 2)) := by
        rw [← Real.exp_add]; ring_nf
      have hexp_inv : Real.exp (-(μ / 2)) = (Real.exp (μ / 2))⁻¹ := Real.exp_neg _
      rw [hexp_m, hexp_inv]
      field_simp [hpos]
    rw [← htanh_eq]
    refine (hnum_lim.div hden_lim (by positivity)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r ⟨hr0, hr1⟩
    have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr1
    have hτ_sub_ne : τ - (r : ℂ) * τ ≠ 0 := by
      have : τ - (r : ℂ) * τ = ((1 - r : ℝ) : ℂ) * τ := by push_cast; ring
      rw [this]
      exact mul_ne_zero (ofReal_ne_zero.mpr h1mr_pos.ne')
        (norm_ne_zero_iff.mp (by rw [hτ]; exact one_ne_zero))
    have hw_eq : φ 1 ((r : ℂ) * τ) = τ - ((1 - r : ℝ) : ℂ) * τ * c_fn r := by
      dsimp only [c_fn]
      have : ((1 - r : ℝ) : ℂ) * τ = τ - (r : ℂ) * τ := by push_cast; ring
      rw [this, mul_div_cancel₀ _ hτ_sub_ne]; ring
    have hnum_eq : ‖(r : ℂ) * τ - φ 1 ((r : ℂ) * τ)‖ = (1 - r) * ‖c_fn r - 1‖ := by
      have : (r : ℂ) * τ - φ 1 ((r : ℂ) * τ) = ((1 - r : ℝ) : ℂ) * τ * (c_fn r - 1) := by
        rw [hw_eq]; push_cast; ring
      rw [this, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mr_pos.le,
        hτ, mul_one]
    have hτ_conj : starRingEnd ℂ τ * τ = 1 := by rw [mul_comm, mul_conj', hτ]; norm_num
    have hden_eq : ‖1 - starRingEnd ℂ (φ 1 ((r : ℂ) * τ)) * ((r : ℂ) * τ)‖ =
        (1 - r) * ‖1 + (r : ℂ) * starRingEnd ℂ (c_fn r)‖ := by
      have h1 : 1 - starRingEnd ℂ (φ 1 ((r : ℂ) * τ)) * ((r : ℂ) * τ) =
          ((1 - r : ℝ) : ℂ) * (1 + (r : ℂ) * starRingEnd ℂ (c_fn r)) := by
        rw [hw_eq, map_sub, map_mul, map_mul, Complex.conj_ofReal]
        calc 1 - (starRingEnd ℂ τ -
                  ((1 - r : ℝ) : ℂ) * starRingEnd ℂ τ * starRingEnd ℂ (c_fn r)) *
                ((r : ℂ) * τ)
            = 1 - (r : ℂ) * (starRingEnd ℂ τ * τ) +
                ((1 - r : ℝ) : ℂ) * (r : ℂ) * (starRingEnd ℂ τ * τ) * starRingEnd ℂ (c_fn r) := by
              ring
          _ = ((1 - r : ℝ) : ℂ) * (1 + (r : ℂ) * starRingEnd ℂ (c_fn r)) := by
              rw [hτ_conj]; push_cast; ring
      rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg h1mr_pos.le]
    rw [TauCeti.pseudoHyperbolicExpr_def, norm_div, hnum_eq, hden_eq]
    exact (mul_div_mul_left _ _ h1mr_pos.ne').symm
  have hartanh_cont : ContinuousAt Real.artanh (Real.tanh (μ / 2)) := by
    have hmem : Real.tanh (μ / 2) ∈ Ioo (-1 : ℝ) 1 :=
      ⟨by linarith [Real.neg_one_lt_tanh (μ / 2)], Real.tanh_lt_one (μ / 2)⟩
    have hcont_log : ContinuousAt (fun x : ℝ ↦ 1 / 2 * Real.log ((1 + x) / (1 - x)))
        (Real.tanh (μ / 2)) := by
      refine continuousAt_const.mul (Real.continuousAt_log ?_ |>.comp
        ((continuousAt_const.add continuousAt_id).div
          (continuousAt_const.sub continuousAt_id) (by linarith [hmem.2])))
      exact (div_pos (by linarith [hmem.1]) (by linarith [hmem.2])).ne'
    refine hcont_log.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds hmem.1 hmem.2] with x hx
    exact Real.artanh_eq_half_log ⟨hx.1.le, hx.2.le⟩
  have hd_lim : Tendsto
      (fun r : ℝ ↦ TauCeti.hyperbolicDist ((r : ℂ) * τ) (φ 1 ((r : ℂ) * τ)))
      (𝓝[<] 1) (𝓝 (μ / 2)) := by
    have hc := hartanh_cont.tendsto.comp hph_lim
    rw [Real.artanh_tanh] at hc
    exact hc.congr fun r ↦ (TauCeti.hyperbolicDist_def _ _).symm
  have hev := (hd_lim.eventually (Iio_mem_nhds (by linarith : μ / 2 < μ / 2 + ε / 3))).and
    (Ioo_mem_nhdsLT zero_lt_one)
  have hne : (𝓝[<] (1 : ℝ)).NeBot := nhdsLT_neBot 1
  obtain ⟨r, hr_lt, hr0, hr1⟩ := hev.exists
  refine ⟨(r : ℂ) * τ, ?_, hr_lt⟩
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le, hτ, mul_one]
  exact hr1

/-- **Total Speed Theorem**: for every non-elliptic semigroup `φ` on `Metric.ball (0 : ℂ) 1` and
every `z ∈ Metric.ball (0 : ℂ) 1`, `TauCeti.hyperbolicDist z (φ t z) / t → spectralValue φ / 2` as
`t → +∞`. -/
theorem IsNonEllipticSemigroup.tendsto_hyperbolicDist_div {φ : ℝ → ℂ → ℂ}
    (hφ : IsNonEllipticSemigroup φ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    Tendsto (fun t : ℝ ↦ TauCeti.hyperbolicDist z (φ t z) / t)
      atTop (𝓝 (spectralValue φ / 2)) := by
  have hsemi := hφ.isHolomorphicSemigroup
  have h0_ball : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  suffices h0_lim : Tendsto (fun t : ℝ ↦ TauCeti.hyperbolicDist (φ t 0) 0 / t)
      atTop (𝓝 (spectralValue φ / 2)) by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have h1 := Metric.tendsto_nhds.mp h0_lim (ε / 2) (half_pos hε)
    have h2 : Tendsto (fun t : ℝ ↦ (2 * TauCeti.hyperbolicDist z 0) / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2' := Metric.tendsto_nhds.mp h2 (ε / 2) (half_pos hε)
    filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h2'] with t ht hd0 hd2
    have htri1 := TauCeti.hyperbolicDist_triangle hz (hsemi.mapsTo ht.le hz) h0_ball
    have htri2 := TauCeti.hyperbolicDist_triangle h0_ball (hsemi.mapsTo ht.le hz)
      (hsemi.mapsTo ht.le h0_ball)
    have htri3 := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo ht.le h0_ball) h0_ball
      (hsemi.mapsTo ht.le hz)
    have htri4 := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo ht.le hz) h0_ball hz
    have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn ht.le) (hsemi.mapsTo ht.le)
      hz h0_ball
    have hsym1 : TauCeti.hyperbolicDist 0 (φ t z) = TauCeti.hyperbolicDist (φ t z) 0 :=
      TauCeti.hyperbolicDist_comm _ _
    have hsym2 : TauCeti.hyperbolicDist (φ t z) (φ t 0) = TauCeti.hyperbolicDist (φ t 0) (φ t z) :=
      TauCeti.hyperbolicDist_comm _ _
    have hsym3 : TauCeti.hyperbolicDist 0 z = TauCeti.hyperbolicDist z 0 :=
      TauCeti.hyperbolicDist_comm _ _
    have hsym4 : TauCeti.hyperbolicDist 0 (φ t 0) = TauCeti.hyperbolicDist (φ t 0) 0 :=
      TauCeti.hyperbolicDist_comm _ _
    have hsym5 : TauCeti.hyperbolicDist (φ t z) z = TauCeti.hyperbolicDist z (φ t z) :=
      TauCeti.hyperbolicDist_comm _ _
    have habs : |TauCeti.hyperbolicDist z (φ t z) - TauCeti.hyperbolicDist (φ t 0) 0| ≤
        2 * TauCeti.hyperbolicDist z 0 := by
      rw [abs_le]; constructor <;> linarith
    have hdiv_le : |TauCeti.hyperbolicDist z (φ t z) / t - TauCeti.hyperbolicDist (φ t 0) 0 / t| ≤
        (2 * TauCeti.hyperbolicDist z 0) / t := by
      rw [← sub_div, abs_div, abs_of_pos ht]
      exact div_le_div_of_nonneg_right habs ht.le
    rw [Real.dist_eq] at hd0 hd2 ⊢
    have hnn_z0 : 0 ≤ 2 * TauCeti.hyperbolicDist z 0 / t :=
      div_nonneg (mul_nonneg zero_le_two (TauCeti.hyperbolicDist_nonneg z 0)) ht.le
    rw [sub_zero, abs_of_nonneg hnn_z0] at hd2
    linarith [abs_sub_le (TauCeti.hyperbolicDist z (φ t z) / t)
      (TauCeti.hyperbolicDist (φ t 0) 0 / t) (spectralValue φ / 2)]
  set μ := spectralValue φ
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨z₁, hz₁, hz₁_bd⟩ := exists_ball_hyperbolicDist_step_lt hφ hε
  have hlower : ∀ {t : ℝ}, 0 < t → μ / 2 ≤ TauCeti.hyperbolicDist (φ t 0) 0 / t := fun ht ↦
    hyperbolicDist_denjoyWolff_lower hφ ht
  have hn_bd : ∀ n : ℕ,
      TauCeti.hyperbolicDist z₁ (φ (n : ℝ) z₁) ≤ (n : ℝ) * TauCeti.hyperbolicDist z₁ (φ 1 z₁) := by
    intro n
    induction n with
    | zero =>
      have hz0 : φ (0 : ℝ) z₁ = z₁ := hsemi.zero_apply hz₁
      simp [hz0]
    | succ n ih =>
      have hsplit : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
      rw [hsplit, hsemi.add_apply (Nat.cast_nonneg n) zero_le_one hz₁]
      have htri := TauCeti.hyperbolicDist_triangle hz₁
        (hsemi.mapsTo (Nat.cast_nonneg n) (hsemi.mapsTo zero_le_one hz₁))
        (hsemi.mapsTo (Nat.cast_nonneg n) hz₁)
      have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn (Nat.cast_nonneg n))
        (hsemi.mapsTo (Nat.cast_nonneg n)) hz₁ (hsemi.mapsTo zero_le_one hz₁)
      linarith
  have hf := hsemi.isInfinitesimalGeneratorOf_neg_semigroupVelocity
  have hcpt0 : IsCompact ((fun s : ℝ ↦ φ s 0) '' Icc 0 1) :=
    isCompact_Icc.image_of_continuousOn ((hf.continuousOn_t h0_ball).mono Icc_subset_Ici_self)
  obtain ⟨w₀, hw₀_mem, hmax0⟩ := hcpt0.exists_isMaxOn
    ⟨φ 0 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ continuous_norm.continuousOn
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := by
    obtain ⟨s, hs, rfl⟩ := hw₀_mem; exact hsemi.mapsTo hs.1 h0_ball
  set r₀ : ℝ := (‖w₀‖ + 1) / 2
  have hr₀1 : r₀ < 1 := by dsimp [r₀]; linarith [mem_ball_zero_iff.mp hw₀_ball]
  have hr₀_m1 : -1 < r₀ := by dsimp [r₀]; linarith [norm_nonneg w₀]
  have hs0_bd : ∀ s ∈ Icc (0 : ℝ) 1, TauCeti.hyperbolicDist (φ s 0) 0 ≤ Real.artanh r₀ := by
    intro s hs
    refine (TauCeti.hyperbolicDist_zero_le_iff_norm_le_tanh
      (mem_ball_zero_iff.mp (hsemi.mapsTo hs.1 h0_ball)) (Real.artanh r₀)).mpr ?_
    rw [Real.tanh_artanh ⟨hr₀_m1, hr₀1⟩]
    have : ‖φ s 0‖ ≤ ‖w₀‖ := hmax0 ⟨s, hs, rfl⟩
    dsimp [r₀]; linarith [mem_ball_zero_iff.mp hw₀_ball]
  set C : ℝ := 2 * TauCeti.hyperbolicDist z₁ 0 + Real.artanh r₀
  have hC_lim : Tendsto (fun t : ℝ ↦ C / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hC_lim.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 3))] with t ht hCt
  have hlow_t : μ / 2 ≤ TauCeti.hyperbolicDist (φ t 0) 0 / t := hlower ht
  set n : ℕ := ⌊t⌋₊
  have hs0 : 0 ≤ t - (n : ℝ) := sub_nonneg.mpr (Nat.floor_le ht.le)
  have hs1 : t - (n : ℝ) ≤ 1 := by linarith [Nat.lt_floor_add_one t]
  have hstep1 : TauCeti.hyperbolicDist (φ t 0) 0 ≤
      TauCeti.hyperbolicDist (φ (t - (n : ℝ)) 0) 0 + TauCeti.hyperbolicDist (φ (n : ℝ) 0) 0 := by
    have heq_t : φ t 0 = φ (n : ℝ) (φ (t - (n : ℝ)) 0) := by
      rw [← hsemi.add_apply (Nat.cast_nonneg n) hs0 h0_ball, add_sub_cancel]
    rw [heq_t]
    have htri := TauCeti.hyperbolicDist_triangle
      (hsemi.mapsTo (Nat.cast_nonneg n) (hsemi.mapsTo hs0 h0_ball)) h0_ball
      (hsemi.mapsTo (Nat.cast_nonneg n) h0_ball)
    have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn (Nat.cast_nonneg n))
      (hsemi.mapsTo (Nat.cast_nonneg n)) (hsemi.mapsTo hs0 h0_ball) h0_ball
    linarith
  have hstep2 : TauCeti.hyperbolicDist (φ (n : ℝ) 0) 0 ≤
      2 * TauCeti.hyperbolicDist z₁ 0 + TauCeti.hyperbolicDist z₁ (φ (n : ℝ) z₁) := by
    have htri1 := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo (Nat.cast_nonneg n) h0_ball) h0_ball
      (hsemi.mapsTo (Nat.cast_nonneg n) hz₁)
    have htri2 := TauCeti.hyperbolicDist_triangle (hsemi.mapsTo (Nat.cast_nonneg n) hz₁) h0_ball hz₁
    have hsp := TauCeti.hyperbolicDist_map_le (hsemi.differentiableOn (Nat.cast_nonneg n))
      (hsemi.mapsTo (Nat.cast_nonneg n)) h0_ball hz₁
    have hc1 : TauCeti.hyperbolicDist 0 z₁ = TauCeti.hyperbolicDist z₁ 0 :=
      TauCeti.hyperbolicDist_comm _ _
    have hc2 : TauCeti.hyperbolicDist (φ (n : ℝ) z₁) z₁ =
        TauCeti.hyperbolicDist z₁ (φ (n : ℝ) z₁) := TauCeti.hyperbolicDist_comm _ _
    linarith
  have htot_bd : TauCeti.hyperbolicDist (φ t 0) 0 ≤ C + t * (μ / 2 + ε / 3) := by
    have hns_le : (n : ℝ) ≤ t := Nat.floor_le ht.le
    have h1 := hs0_bd (t - (n : ℝ)) ⟨hs0, hs1⟩
    have h2 := hn_bd n
    have h3 : (n : ℝ) * TauCeti.hyperbolicDist z₁ (φ 1 z₁) ≤ t * (μ / 2 + ε / 3) := by
      calc (n : ℝ) * TauCeti.hyperbolicDist z₁ (φ 1 z₁)
          ≤ (n : ℝ) * (μ / 2 + ε / 3) :=
            mul_le_mul_of_nonneg_left hz₁_bd.le (Nat.cast_nonneg n)
        _ ≤ t * (μ / 2 + ε / 3) :=
            mul_le_mul_of_nonneg_right hns_le (by linarith [spectralValue_nonneg φ])
    dsimp [C]; linarith
  have hupp_t : TauCeti.hyperbolicDist (φ t 0) 0 / t < μ / 2 + 2 * ε / 3 := by
    have hdiv : TauCeti.hyperbolicDist (φ t 0) 0 / t ≤ C / t + (μ / 2 + ε / 3) := by
      rw [div_le_iff₀ ht]
      have : (C / t + (μ / 2 + ε / 3)) * t = C + t * (μ / 2 + ε / 3) := by
        field_simp [ht.ne']
      linarith
    have hCt' : C / t < ε / 3 := hCt
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

end SpectralValueAndTotalSpeed


end Complex
