module

public import PaperLib.Analysis.FractionalSobolev.HarmonicTrapping

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import PaperLib.Analysis.FractionalSobolev.CosineGagliardo
import PaperLib.Analysis.FractionalSobolev.ContinuousEmbedding
import PaperLib.Analysis.FractionalSobolev.Embedding
import PaperLib.Analysis.FractionalSobolev.Truncation
import TauCeti.Analysis.Sobolev.W1p.ChainRule

/-!
# Global `L^∞` Moser Bootstrap for Harmonic-Potential Fractional Schrödinger Equations

For a nontrivial finite-dimensional real inner product space `E` equipped with Lebesgue measure,
order `0 < s ≤ 1`, and Sobolev-subcritical exponent `2 < q < 2^*_s`, this module proves that every
weak solution `u ∈ HarmonicFracSobolev E hs` of `(-Δ)^s u + ‖x‖² u - λ u = |u|^{q - 2} u` belongs
to `L^∞(E)` (`MemLp u.toFracSobolev.toLp ⊤ volume`).

## Method

1. **Abstract Moser `L^∞` iteration engine** (`memLp_top_of_moser_step`): given `2 < q < q^*` and
   a nonnegative `w ∈ L^2(E)` whose truncated powers `g_{L,α}(x) = w(x) min(w(x), L)^α` satisfy a
   polynomial-in-`(α + 1)` energy gain `‖g_{L,α}‖_{q^*}² ≤ C (α + 1)^d (‖g_{L,α}‖₂² + ‖g_{L,α}‖_q²)`
   for all `α ≥ 0` and `L > 0`, interpolation between `L^2` and `L^{q^*}`, Fatou passage `L → ∞`,
   geometric exponent iteration `q_n = 2 (q^* / 2)^n`, and a Markov tail passage `n → ∞` yield
   `w ∈ L^∞(E)`.
2. **Smooth `C¹` truncated Stroock–Varopoulos test functions** (`moserC1Small`, `moserC1Big`):
   for `L > 0` and `α > 0`, `γ'_{L,α}(t) = (2α + 1) min(max(t, 0), L)^{2α}` and
   `Γ'_{L,α}(t) = √(γ'_{L,α}(t))` are globally continuous and bounded, vanish on `(-∞, 0]`, and
   satisfy the exact chain-rule identity `(Γ'_{L,α})² = γ'_{L,α}` as well as the pointwise
   Stroock–Varopoulos inequality `(Γ_{L,α}(b) - Γ_{L,α}(a))² ≤ (b - a)(γ_{L,α}(b) - γ_{L,α}(a))`.
   They apply uniformly to both the local `H¹` regime (`s = 1`, via `W1p.contDiffComp`) and the
   nonlocal `H^s` regime (`0 < s < 1`, via `RealFracSobolev.compLipschitz`).
3. **Subcritical `L^p` potential control**: on `{u > 0}`, the effective potential
   `c(x) = max(λ - ‖x‖², 0) + |u(x)|^{q - 2}` satisfies `c ∈ L^p(E)` with `p = 2^*_s / (q - 2) >
   N / (2s)` when `2s < N` and `p = max 2 (2 / (q - 2))` when `2s = N` (`q^* = 6`). Applying the
   abstract Moser engine to `u_+` and `(-u)_+` yields `u ∈ L^∞(E)` across all `0 < s ≤ 1` (with
   the supercritical-order case `N < 2s` handled directly by `FractionalSobolev.toZeroAtInfty`).

## Main declarations

* `PaperLib.RealFracSobolev.memLp_top_of_isHarmonicWeakSolution`: every subcritical weak solution
`u ∈ HarmonicFracSobolev E hs` (`0 < s ≤ 1`) satisfies `MemLp u.toFracSobolev.toLp ⊤ volume`.

## References

* J. Moser, *A new proof of De Giorgi's theorem concerning the regularity problem for elliptic
  differential equations*, Comm. Pure Appl. Math. **13** (1960), 457–468.
* H. Brézis and T. Kato, *Remarks on the Schrödinger operator with singular complex potentials*,
  J. Math. Pures Appl. (9) **58** (1979), no. 2, 137–151, Theorem 2.3.
* X. Cabré and Y. Sire, *Nonlinear equations for fractional Laplacians, I: Regularity, maximum
  principles, and Hamiltonian estimates*, Ann. Inst. H. Poincaré Anal. Non Linéaire **31** (2014),
  no. 1, 23–53, Section 4.
* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Metric Set TauCeti TauCeti.RealFracSobolev TopologicalSpace
open PaperLib.FractionalSobolev
open scoped ENNReal InnerProductSpace NNReal Real Topology

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Abstract Moser `L^∞` Iteration Engine -/

section AbstractMoser

/-- Uniform bound on the Moser iteration product
`∏_{k < n} (A * χ ^ (κ * k)) ^ (χ ^ (-k))` for `1 ≤ A`, `1 < χ`, and `0 ≤ κ`. -/
private theorem moser_product_le {A χ κ : ℝ} (hA : 1 ≤ A) (hχ : 1 < χ) (hκ : 0 ≤ κ) (n : ℕ) :
    (∏ k ∈ Finset.range n, (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) ≤
      Real.exp (Real.log A * (χ / (χ - 1)) + κ * Real.log χ * (χ / (χ - 1) ^ 2)) := by
  have hA_pos : 0 < A := by linarith
  have hχ_pos : 0 < χ := by linarith
  have hterm_pos : ∀ k : ℕ, 0 < (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ))) := fun k ↦
    Real.rpow_pos_of_pos (mul_pos hA_pos (Real.rpow_pos_of_pos hχ_pos _)) _
  rw [← Real.exp_log (Finset.prod_pos fun k _ ↦ hterm_pos k),
    Real.log_prod fun k _ ↦ (hterm_pos k).ne']
  refine Real.exp_le_exp.mpr ?_
  set r : ℝ := χ⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hχ_pos
  have hr_lt1 : r < 1 := inv_lt_one_of_one_lt₀ hχ
  have h1mr : 0 < 1 - r := sub_pos.mpr hr_lt1
  have hlog_eq : ∀ k : ℕ,
      Real.log ((A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) =
        Real.log A * r ^ k + (κ * Real.log χ) * ((k : ℝ) * r ^ k) := fun k ↦ by
    rw [Real.log_rpow (mul_pos hA_pos (Real.rpow_pos_of_pos hχ_pos _)),
      Real.log_mul hA_pos.ne' (Real.rpow_pos_of_pos hχ_pos _).ne',
      Real.log_rpow hχ_pos, Real.rpow_neg hχ_pos.le, Real.rpow_natCast, ← inv_pow]
    dsimp only [r]; ring
  simp_rw [hlog_eq]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  have hid1 : ∀ j : ℕ, (1 - r) * (∑ k ∈ Finset.range j, r ^ k) = 1 - r ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hsum1 : (∑ k ∈ Finset.range n, r ^ k) ≤ χ / (χ - 1) := by
    have hle : (∑ k ∈ Finset.range n, r ^ k) ≤ 1 / (1 - r) :=
      (le_div_iff₀ h1mr).mpr (by linarith [hid1 n, pow_nonneg hr_pos.le n])
    exact hle.trans_eq (by dsimp only [r]; field_simp [hχ_pos.ne', (sub_pos.mpr hχ).ne'])
  have hid2 : ∀ j : ℕ, (1 - r) ^ 2 * (∑ k ∈ Finset.range j, (k : ℝ) * r ^ k) =
      r - ((j : ℝ) * (1 - r) + r) * r ^ j := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ, pow_succ]; ring
  have hsum2 : (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤ χ / (χ - 1) ^ 2 := by
    have hnn : 0 ≤ ((n : ℝ) * (1 - r) + r) * r ^ n := by positivity
    have hle : (∑ k ∈ Finset.range n, (k : ℝ) * r ^ k) ≤ r / (1 - r) ^ 2 :=
      (le_div_iff₀ (sq_pos_of_pos h1mr)).mpr (by linarith [hid2 n])
    exact hle.trans_eq (by dsimp only [r]; field_simp [hχ_pos.ne', (sub_pos.mpr hχ).ne'])
  exact add_le_add
    (mul_le_mul_of_nonneg_left hsum1 (Real.log_nonneg hA))
    (mul_le_mul_of_nonneg_left hsum2 (mul_nonneg hκ (Real.log_nonneg hχ.le)))

/-- **Abstract Moser `L^∞` iteration engine.** Given `2 < q < qstar`, `Cstep > 0`, `d ≥ 0`, and a
nonnegative `w ∈ L^2(E)` whose truncated powers `g x = max (w x) 0 * min (max (w x) 0) L ^ α`
satisfy `MemLp g (ofReal qstar) volume` and
`‖g‖_{qstar}² ≤ Cstep * (α + 1)^d * (‖g‖₂² + ‖g‖_q²)` for all `α ≥ 0` and `L > 0`, we have
`MemLp w ⊤ volume`. -/
private theorem memLp_top_of_moser_step {qstar q Cstep d : ℝ} (hq_gt2 : 2 < q)
    (hq_lt : q < qstar) (hC_pos : 0 < Cstep) (hd : 0 ≤ d) {w : E → ℝ}
    (hw_nn : 0 ≤ᵐ[volume] w) (hw_lp2 : MemLp w 2 volume)
    (hstep : ∀ (α L : ℝ), 0 ≤ α → 0 < L →
      let g : E → ℝ := fun x ↦ max (w x) 0 * min (max (w x) 0) L ^ α
      MemLp g (ENNReal.ofReal qstar) volume ∧
        (eLpNorm g (ENNReal.ofReal qstar) volume).toReal ^ 2 ≤
          Cstep * (α + 1) ^ d *
            ((eLpNorm g 2 volume).toReal ^ 2 + (eLpNorm g (ENNReal.ofReal q) volume).toReal ^ 2)) :
    MemLp w ⊤ volume := by
  have hqstar_gt2 : 2 < qstar := hq_gt2.trans hq_lt
  have hqstar_pos : 0 < qstar := zero_lt_two.trans hqstar_gt2
  have hq_pos : 0 < q := zero_lt_two.trans hq_gt2
  set θ : ℝ := (q⁻¹ - qstar⁻¹) / ((2 : ℝ)⁻¹ - qstar⁻¹)
  have hθ_pos : 0 < θ := by
    have hden : 0 < (2 : ℝ)⁻¹ - qstar⁻¹ := sub_pos.mpr (inv_strictAnti₀ zero_lt_two hqstar_gt2)
    have hnum : 0 < q⁻¹ - qstar⁻¹ := sub_pos.mpr (inv_strictAnti₀ hq_pos hq_lt)
    exact div_pos hnum hden
  have hθ_lt1 : θ < 1 := by
    have hden : 0 < (2 : ℝ)⁻¹ - qstar⁻¹ := sub_pos.mpr (inv_strictAnti₀ zero_lt_two hqstar_gt2)
    have hlt : q⁻¹ - qstar⁻¹ < (2 : ℝ)⁻¹ - qstar⁻¹ :=
      sub_lt_sub_right (inv_strictAnti₀ zero_lt_two hq_gt2) _
    exact (div_lt_one hden).mpr hlt
  set C₁ : ℝ := 2 * Cstep
  have hC₁_pos : 0 < C₁ := by positivity
  set A : ℝ := max 1 (C₁ ^ (1 / (2 * θ)))
  have hA_ge1 : 1 ≤ A := le_max_left _ _
  have hA_ge_C₁ : C₁ ^ (1 / (2 * θ)) ≤ A := le_max_right _ _
  set κ : ℝ := d / (2 * θ)
  have hκ_nn : 0 ≤ κ := by positivity
  set χ : ℝ := qstar / 2
  have hχ_gt1 : 1 < χ := by dsimp only [χ]; linarith
  have hχ_pos : 0 < χ := zero_lt_one.trans hχ_gt1
  set M : ℝ := Real.exp (Real.log A * (χ / (χ - 1)) + κ * Real.log χ * (χ / (χ - 1) ^ 2))
  have hstep_trunc : ∀ (α L : ℝ), 0 ≤ α → 0 < L →
      (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ qstar) ^ (1 / qstar) ≤
        ENNReal.ofReal (A * (α + 1) ^ κ) *
          (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) := by
    intro α L hα hL
    have hα1_pos : 0 < α + 1 := by linarith
    have hα1_ge1 : 1 ≤ α + 1 := by linarith
    let g : E → ℝ := fun x ↦ max (w x) 0 * min (max (w x) 0) L ^ α
    obtain ⟨hg_qstar, hg_ineq⟩ := hstep α L hα hL
    have hg_nn : ∀ x : E, 0 ≤ g x := fun x ↦
      mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _)
    have hg_ae_eq : ∀ᵐ x : E ∂volume, g x = w x * min (w x) L ^ α := by
      filter_upwards [hw_nn] with x (hx : 0 ≤ w x)
      simp [g, max_eq_left hx]
    have hg_meas : AEStronglyMeasurable g volume := by
      have hmax : AEStronglyMeasurable (fun x : E ↦ max (w x) 0) volume :=
        (continuous_id.max continuous_const).comp_aestronglyMeasurable hw_lp2.aestronglyMeasurable
      have hmin : AEStronglyMeasurable (fun x : E ↦ min (max (w x) 0) L) volume :=
        (continuous_id.min continuous_const).comp_aestronglyMeasurable hmax
      exact hmax.mul (hmin.aemeasurable.pow_const α).aestronglyMeasurable
    have hg_lp2 : MemLp g 2 volume := by
      refine (hw_lp2.norm.const_mul (L ^ α)).mono hg_meas (.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (hg_nn x), Real.norm_of_nonneg (by positivity)]
      have hmin_le : min (max (w x) 0) L ^ α ≤ L ^ α :=
        Real.rpow_le_rpow (le_min (le_max_right _ _) hL.le) (min_le_right _ _) hα
      have hmax_le : max (w x) 0 ≤ ‖w x‖ :=
        max_le ((le_abs_self (w x)).trans_eq (Real.norm_eq_abs _).symm) (norm_nonneg _)
      calc max (w x) 0 * min (max (w x) 0) L ^ α
          ≤ ‖w x‖ * L ^ α := mul_le_mul hmax_le hmin_le
            (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _) (norm_nonneg _)
        _ = L ^ α * ‖w x‖ := mul_comm _ _
    set X : ℝ := (eLpNorm g (ENNReal.ofReal qstar) volume).toReal
    set Y : ℝ := (eLpNorm g 2 volume).toReal
    set Z : ℝ := (eLpNorm g (ENNReal.ofReal q) volume).toReal
    have hX_nn : 0 ≤ X := ENNReal.toReal_nonneg
    have hY_nn : 0 ≤ Y := ENNReal.toReal_nonneg
    have hZ_le : Z ≤ Y ^ θ * X ^ (1 - θ) := by
      obtain ⟨hθ0, hθ1, _, hle_enn⟩ :=
        eLpNorm_interp_le (f := g) (μ := (volume : Measure E)) hq_gt2.le hq_lt.le hqstar_gt2
      have hfin : eLpNorm g 2 volume ^ θ *
          eLpNorm g (ENNReal.ofReal qstar) volume ^ (1 - θ) ≠ ⊤ :=
        ENNReal.mul_ne_top
          (ENNReal.rpow_lt_top_of_nonneg hθ0 hg_lp2.eLpNorm_lt_top.ne).ne
          (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ1) hg_qstar.eLpNorm_lt_top.ne).ne
      have hto := ENNReal.toReal_mono hfin hle_enn
      rwa [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow] at hto
    have hX_le : X ≤ A * (α + 1) ^ κ * Y := by
      rcases le_or_gt X Y with hXY | hYX
      · have h1 : 1 ≤ A * (α + 1) ^ κ :=
          one_le_mul_of_one_le_of_one_le hA_ge1 (Real.one_le_rpow hα1_ge1 hκ_nn)
        calc X ≤ 1 * Y := by linarith
          _ ≤ A * (α + 1) ^ κ * Y := mul_le_mul_of_nonneg_right h1 hY_nn
      · have hX_pos : 0 < X := hY_nn.trans_lt hYX
        have hY_le_interp : Y ≤ Y ^ θ * X ^ (1 - θ) := by
          have h1 : Y ^ (1 - θ) ≤ X ^ (1 - θ) :=
            Real.rpow_le_rpow hY_nn hYX.le (sub_nonneg.mpr hθ_lt1.le)
          rcases eq_or_lt_of_le hY_nn with hY0 | hY_pos
          · rw [← hY0]; positivity
          · calc Y = Y ^ (θ + (1 - θ)) := by rw [add_sub_cancel, Real.rpow_one]
              _ = Y ^ θ * Y ^ (1 - θ) := Real.rpow_add hY_pos _ _
              _ ≤ Y ^ θ * X ^ (1 - θ) := mul_le_mul_of_nonneg_left h1 (by positivity)
        have hsum_le : Y ^ 2 + Z ^ 2 ≤ 2 * (Y ^ θ * X ^ (1 - θ)) ^ 2 := by
          have hY2 : Y ^ 2 ≤ (Y ^ θ * X ^ (1 - θ)) ^ 2 :=
            pow_le_pow_left₀ hY_nn hY_le_interp 2
          have hZ2 : Z ^ 2 ≤ (Y ^ θ * X ^ (1 - θ)) ^ 2 :=
            pow_le_pow_left₀ ENNReal.toReal_nonneg hZ_le 2
          linarith
        have hsq : X ^ 2 ≤ (C₁ * (α + 1) ^ d * Y ^ (2 * θ)) * X ^ (2 - 2 * θ) := by
          calc X ^ 2
              ≤ Cstep * (α + 1) ^ d * (2 * (Y ^ θ * X ^ (1 - θ)) ^ 2) :=
                hg_ineq.trans (mul_le_mul_of_nonneg_left hsum_le (by positivity))
            _ = (C₁ * (α + 1) ^ d * Y ^ (2 * θ)) * X ^ (2 - 2 * θ) := by
                rw [mul_pow, ← Real.rpow_natCast (Y ^ θ) 2, ← Real.rpow_natCast (X ^ (1 - θ)) 2,
                  ← Real.rpow_mul hY_nn, ← Real.rpow_mul hX_nn]
                push_cast
                rw [show θ * 2 = 2 * θ by ring, show (1 - θ) * 2 = 2 - 2 * θ by ring]
                dsimp only [C₁]; ring
        have hX_2θ : X ^ (2 * θ) ≤ C₁ * (α + 1) ^ d * Y ^ (2 * θ) := by
          have hpos_div : 0 < X ^ (2 - 2 * θ) := Real.rpow_pos_of_pos hX_pos _
          have hdiv := (div_le_iff₀ hpos_div).mpr hsq
          rwa [← Real.rpow_natCast X 2, ← Real.rpow_sub hX_pos, Nat.cast_ofNat,
            show 2 - (2 - 2 * θ) = 2 * θ by ring] at hdiv
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hX_nn _) hX_2θ
          (by positivity : 0 ≤ 1 / (2 * θ))
        rw [← Real.rpow_mul hX_nn, mul_one_div_cancel (by positivity), Real.rpow_one,
          Real.mul_rpow (by positivity) (by positivity),
          Real.mul_rpow hC₁_pos.le (by positivity),
          ← Real.rpow_mul hα1_pos.le, ← Real.rpow_mul hY_nn,
          mul_one_div_cancel (by positivity), Real.rpow_one,
          show d * (1 / (2 * θ)) = κ by dsimp only [κ]; ring] at hrpow
        exact hrpow.trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hA_ge_C₁ (by positivity)) hY_nn)
    have hlhs_lint : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ qstar) ^ (1 / qstar) =
        ENNReal.ofReal X := by
      have hcongr : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ qstar) =
          ∫⁻ x : E, ‖g x‖ₑ ^ qstar :=
        lintegral_congr_ae (hg_ae_eq.mono fun x hx ↦ by
          dsimp only; rw [← hx, Real.eNorm_eq_ofReal (hg_nn x)])
      rw [hcongr, ← ENNReal.toReal_ofReal hqstar_pos.le,
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hqstar_pos).ne'
          ENNReal.ofReal_ne_top hg_meas, ENNReal.ofReal_toReal hg_qstar.eLpNorm_lt_top.ne]
    have hrhs_lint : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) =
        ENNReal.ofReal Y := by
      have hcongr : (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) L ^ α) ^ (2 : ℝ)) =
          ∫⁻ x : E, ‖g x‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hg_ae_eq.mono fun x hx ↦ by
          dsimp only; rw [← hx, Real.eNorm_eq_ofReal (hg_nn x)])
      rw [hcongr, ← show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top hg_meas,
        ENNReal.ofReal_toReal hg_lp2.eLpNorm_lt_top.ne]
    rw [hlhs_lint, hrhs_lint, ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hX_le
  have hw_meas_ae : AEMeasurable (fun x : E ↦ ENNReal.ofReal (w x)) volume :=
    hw_lp2.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hstep_untrunc : ∀ α : ℝ, 0 ≤ α →
      (∫⁻ x : E, ENNReal.ofReal (w x) ^ (qstar * (α + 1))) ^ (1 / (qstar * (α + 1))) ≤
        ENNReal.ofReal ((A * (α + 1) ^ κ) ^ ((α + 1)⁻¹)) *
          (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1))) ^ (1 / (2 * (α + 1))) := by
    intro α hα
    have hα1_pos : 0 < α + 1 := by linarith
    let F : ℕ → E → ℝ≥0∞ := fun m x ↦
      ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ qstar
    have hF_meas : ∀ m : ℕ, AEMeasurable (F m) volume := fun m ↦ by
      have hw_m : AEMeasurable w volume := hw_lp2.aestronglyMeasurable.aemeasurable
      exact ((hw_m.mul ((hw_m.min aemeasurable_const).pow_const α)).ennreal_ofReal).pow_const qstar
    have hF_mono : ∀ᵐ x : E ∂volume, Monotone (fun m : ℕ ↦ F m x) := by
      filter_upwards [hw_nn] with x (hx : 0 ≤ w x) i j hij
      dsimp only [F]
      refine ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ hx))
        hqstar_pos.le
      exact Real.rpow_le_rpow (le_min hx (by positivity))
        (min_le_min_left (w x) (by exact_mod_cast Nat.add_le_add_right hij 1)) hα
    have hF_sup : ∀ᵐ x : E ∂volume,
        (⨆ m : ℕ, F m x) = ENNReal.ofReal (w x) ^ (qstar * (α + 1)) := by
      filter_upwards [hw_nn] with x (hx : 0 ≤ w x)
      apply le_antisymm
      · refine iSup_le fun m ↦ ?_
        dsimp only [F]
        rcases eq_or_lt_of_le hx with hw0 | _
        · simp [← hw0, ENNReal.zero_rpow_of_pos (mul_pos hqstar_pos hα1_pos),
            ENNReal.zero_rpow_of_pos hqstar_pos]
        · have hle : w x * min (w x) ((m : ℝ) + 1) ^ α ≤ w x ^ (α + 1) := by
            calc w x * min (w x) ((m : ℝ) + 1) ^ α
                ≤ w x * w x ^ α := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_min hx (by positivity)) (min_le_left _ _) hα) hx
              _ = w x ^ (α + 1) := by rw [← Real.rpow_one_add' hx (by positivity), add_comm]
          calc ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ qstar
              ≤ ENNReal.ofReal (w x ^ (α + 1)) ^ qstar :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) hqstar_pos.le
            _ = ENNReal.ofReal (w x) ^ (qstar * (α + 1)) := by
                rw [← ENNReal.ofReal_rpow_of_nonneg hx hα1_pos.le, ← ENNReal.rpow_mul,
                  mul_comm (α + 1)]
      · obtain ⟨m₀, hm₀⟩ := exists_nat_ge (w x)
        refine le_trans ?_ (le_iSup (fun m : ℕ ↦ F m x) m₀)
        dsimp only [F]
        rw [min_eq_left (by linarith : w x ≤ (m₀ : ℝ) + 1)]
        rcases eq_or_lt_of_le hx with hw0 | _
        · simp [← hw0, ENNReal.zero_rpow_of_pos (mul_pos hqstar_pos hα1_pos),
            ENNReal.zero_rpow_of_pos hqstar_pos]
        · rw [← Real.rpow_one_add' hx (by positivity), add_comm 1 α,
            ← ENNReal.ofReal_rpow_of_nonneg hx hα1_pos.le, ← ENNReal.rpow_mul, mul_comm (α + 1)]
    have hliminf : (∫⁻ x : E, ENNReal.ofReal (w x) ^ (qstar * (α + 1))) ≤
        liminf (fun m : ℕ ↦ ∫⁻ x : E, F m x) atTop := by
      have heq : (∫⁻ x : E, ENNReal.ofReal (w x) ^ (qstar * (α + 1))) =
          ∫⁻ x : E, liminf (fun m : ℕ ↦ F m x) atTop := by
        refine lintegral_congr_ae ?_
        filter_upwards [hF_mono, hF_sup] with x hmx hsx
        rw [← hsx, (tendsto_atTop_iSup hmx).liminf_eq]
      rw [heq]
      exact lintegral_liminf_le' hF_meas
    set RHS : ℝ≥0∞ :=
      ENNReal.ofReal ((A * (α + 1) ^ κ) ^ ((α + 1)⁻¹)) *
        (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1))) ^ (1 / (2 * (α + 1)))
    have hFm_le : ∀ m : ℕ, (∫⁻ x : E, F m x) ≤ RHS ^ (qstar * (α + 1)) := fun m ↦ by
      have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have htrunc := hstep_trunc α ((m : ℝ) + 1) hα hm_pos
      have hrhs_dom :
          (∫⁻ x : E, ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ (2 : ℝ)) ≤
            ∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1)) := by
        refine lintegral_mono_ae (hw_nn.mono fun x (hx : 0 ≤ w x) ↦ ?_)
        rcases eq_or_lt_of_le hx with hw0 | _
        · simp [← hw0, ENNReal.zero_rpow_of_pos (mul_pos zero_lt_two hα1_pos)]
        · have hle : w x * min (w x) ((m : ℝ) + 1) ^ α ≤ w x ^ (α + 1) := by
            calc w x * min (w x) ((m : ℝ) + 1) ^ α
                ≤ w x * w x ^ α := mul_le_mul_of_nonneg_left
                  (Real.rpow_le_rpow (le_min hx hm_pos.le) (min_le_left _ _) hα) hx
              _ = w x ^ (α + 1) := by rw [← Real.rpow_one_add' hx (by positivity), add_comm]
          calc ENNReal.ofReal (w x * min (w x) ((m : ℝ) + 1) ^ α) ^ (2 : ℝ)
              ≤ ENNReal.ofReal (w x ^ (α + 1)) ^ (2 : ℝ) :=
                ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hle) zero_le_two
            _ = ENNReal.ofReal (w x) ^ (2 * (α + 1)) := by
                rw [← ENNReal.ofReal_rpow_of_nonneg hx hα1_pos.le, ← ENNReal.rpow_mul,
                  mul_comm (α + 1)]
      have h1 : (∫⁻ x : E, F m x) ^ (1 / qstar) ≤
          ENNReal.ofReal (A * (α + 1) ^ κ) *
            (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * (α + 1))) ^ (1 / (2 : ℝ)) :=
        htrunc.trans (mul_le_mul_right (ENNReal.rpow_le_rpow hrhs_dom (by positivity)) _)
      have hpow := ENNReal.rpow_le_rpow h1 (by positivity : 0 ≤ qstar)
      rw [← ENNReal.rpow_mul, one_div_mul_cancel hqstar_pos.ne', ENNReal.rpow_one] at hpow
      refine hpow.trans (le_of_eq ?_)
      dsimp only [RHS]
      rw [ENNReal.mul_rpow_of_nonneg _ _ hqstar_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ (mul_nonneg hqstar_pos.le hα1_pos.le),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by positivity) _),
        ← Real.rpow_mul (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      congr 2
      · congr 1; field_simp [hα1_pos.ne']
      · field_simp [hα1_pos.ne']
    have hlim_le : liminf (fun m : ℕ ↦ ∫⁻ x : E, F m x) atTop ≤ RHS ^ (qstar * (α + 1)) :=
      liminf_le_of_le ⟨0, Filter.Eventually.of_forall fun _ ↦ zero_le⟩
        fun _ hb ↦ by obtain ⟨m, hm⟩ := hb.exists; exact hm.trans (hFm_le m)
    have htot := ENNReal.rpow_le_rpow (hliminf.trans hlim_le)
      (by positivity : 0 ≤ 1 / (qstar * (α + 1)))
    rwa [← ENNReal.rpow_mul, mul_one_div_cancel (by positivity), ENNReal.rpow_one] at htot
  set W2 : ℝ := (eLpNorm w 2 volume).toReal
  have hW2_nn : 0 ≤ W2 := ENNReal.toReal_nonneg
  have hiter : ∀ n : ℕ,
      (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * χ ^ n)) ^ (1 / (2 * χ ^ n)) ≤
        ENNReal.ofReal (∏ k ∈ Finset.range n, (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) *
          ENNReal.ofReal W2 := by
    intro n
    induction n with
    | zero =>
      simp only [pow_zero, mul_one, Finset.range_zero, Finset.prod_empty, ENNReal.ofReal_one,
        one_mul]
      have hcongr : (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 : ℝ)) = ∫⁻ x : E, ‖w x‖ₑ ^ (2 : ℝ) :=
        lintegral_congr_ae (hw_nn.mono fun x (hx : 0 ≤ w x) ↦ by
          dsimp only; rw [Real.eNorm_eq_ofReal hx])
      rw [hcongr, ← show (2 : ℝ≥0∞).toReal = (2 : ℝ) by norm_num,
        ← eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
          hw_lp2.aestronglyMeasurable,
        ENNReal.ofReal_toReal hw_lp2.eLpNorm_lt_top.ne]
    | succ n ihn =>
      set αn : ℝ := χ ^ n - 1
      have hαn_nn : 0 ≤ αn := sub_nonneg.mpr (one_le_pow₀ hχ_gt1.le)
      have hαn1 : αn + 1 = χ ^ n := sub_add_cancel _ _
      have hqn_next : qstar * (αn + 1) = 2 * χ ^ (n + 1) := by
        rw [hαn1, pow_succ]; dsimp only [χ]; ring
      have hqn_curr : 2 * (αn + 1) = 2 * χ ^ n := by rw [hαn1]
      have hstep' := hstep_untrunc αn hαn_nn
      rw [hqn_next, hqn_curr, hαn1] at hstep'
      have hfac_eq : (A * (χ ^ n) ^ κ) ^ ((χ ^ n)⁻¹) =
          (A * χ ^ (κ * (n : ℝ))) ^ (χ ^ (-(n : ℝ))) := by
        rw [← Real.rpow_natCast χ n, ← Real.rpow_mul hχ_pos.le, mul_comm (n : ℝ) κ,
          ← Real.rpow_neg_one (χ ^ (n : ℝ)), ← Real.rpow_mul hχ_pos.le, mul_neg_one]
      rw [hfac_eq] at hstep'
      calc (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * χ ^ (n + 1))) ^ (1 / (2 * χ ^ (n + 1)))
          ≤ ENNReal.ofReal ((A * χ ^ (κ * (n : ℝ))) ^ (χ ^ (-(n : ℝ)))) *
              (ENNReal.ofReal (∏ k ∈ Finset.range n, (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) *
                ENNReal.ofReal W2) :=
            hstep'.trans (mul_le_mul_right ihn _)
        _ = ENNReal.ofReal
              (∏ k ∈ Finset.range (n + 1), (A * χ ^ (κ * (k : ℝ))) ^ (χ ^ (-(k : ℝ)))) *
              ENNReal.ofReal W2 := by
            rw [Finset.prod_range_succ, mul_comm _ ((A * _) ^ _),
              ENNReal.ofReal_mul (by positivity), mul_assoc]
  set B : ℝ := M * W2
  have hB_nn : 0 ≤ B := mul_nonneg (Real.exp_nonneg _) hW2_nn
  have hLp_unif : ∀ n : ℕ,
      (∫⁻ x : E, ENNReal.ofReal (w x) ^ (2 * χ ^ n)) ^ (1 / (2 * χ ^ n)) ≤ ENNReal.ofReal B :=
    fun n ↦ (hiter n).trans <| by
      rw [← ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ ↦ by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (moser_product_le hA_ge1 hχ_gt1 hκ_nn n) hW2_nn)
  have hgt_null : ∀ m : ℕ, volume {x : E | B + ((m : ℝ) + 1)⁻¹ ≤ w x} = 0 := fun m ↦ by
    set Bm : ℝ := B + ((m : ℝ) + 1)⁻¹
    have hBm_pos : 0 < Bm := by positivity
    have hratio_lt1 : B / Bm < 1 := (div_lt_one hBm_pos).mpr
      (by dsimp only [Bm]; linarith [inv_pos.mpr (by positivity : (0 : ℝ) < (m : ℝ) + 1)])
    have hmeas_le : ∀ n : ℕ,
        volume {x : E | Bm ≤ w x} ≤ ENNReal.ofReal ((B / Bm) ^ (2 * χ ^ n)) := fun n ↦ by
      set qn : ℝ := 2 * χ ^ n
      have hqn_pos : 0 < qn := by dsimp only [qn]; positivity
      have hsub_set : {x : E | Bm ≤ w x} ⊆
          {x : E | ENNReal.ofReal Bm ^ qn ≤ ENNReal.ofReal (w x) ^ qn} := fun x hx ↦
        ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal hx) hqn_pos.le
      have hmarkov := mul_meas_ge_le_lintegral₀ (hw_meas_ae.pow_const qn)
        (ENNReal.ofReal Bm ^ qn)
      have hlint_le : (∫⁻ x : E, ENNReal.ofReal (w x) ^ qn) ≤ ENNReal.ofReal B ^ qn := by
        have h := ENNReal.rpow_le_rpow (hLp_unif n) hqn_pos.le
        rwa [← ENNReal.rpow_mul, one_div_mul_cancel hqn_pos.ne', ENNReal.rpow_one] at h
      have hmul_le : ENNReal.ofReal Bm ^ qn * volume {x : E | Bm ≤ w x} ≤
          ENNReal.ofReal B ^ qn :=
        (mul_le_mul_right (measure_mono hsub_set) _).trans (hmarkov.trans hlint_le)
      have hBm_ne0 : ENNReal.ofReal Bm ^ qn ≠ 0 :=
        (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hBm_pos) ENNReal.ofReal_ne_top).ne'
      have hBm_netop : ENNReal.ofReal Bm ^ qn ≠ ⊤ :=
        (ENNReal.rpow_lt_top_of_nonneg hqn_pos.le ENNReal.ofReal_ne_top).ne
      have hdiv : volume {x : E | Bm ≤ w x} ≤
          (ENNReal.ofReal Bm ^ qn)⁻¹ * ENNReal.ofReal B ^ qn := by
        have h1 : (ENNReal.ofReal Bm ^ qn)⁻¹ *
            (ENNReal.ofReal Bm ^ qn * volume {x : E | Bm ≤ w x}) ≤
            (ENNReal.ofReal Bm ^ qn)⁻¹ * ENNReal.ofReal B ^ qn := by gcongr
        rwa [← mul_assoc, ENNReal.inv_mul_cancel hBm_ne0 hBm_netop, one_mul] at h1
      refine hdiv.trans (le_of_eq ?_)
      rw [ENNReal.ofReal_rpow_of_pos hBm_pos, ENNReal.ofReal_rpow_of_nonneg hB_nn hqn_pos.le,
        ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hBm_pos qn),
        ← ENNReal.ofReal_mul (inv_nonneg.mpr (Real.rpow_nonneg hBm_pos.le qn)),
        Real.div_rpow hB_nn hBm_pos.le, div_eq_inv_mul]
    have htend_exp : Tendsto (fun n : ℕ ↦ 2 * χ ^ n) atTop atTop :=
      Filter.Tendsto.const_mul_atTop zero_lt_two (tendsto_pow_atTop_atTop_of_one_lt hχ_gt1)
    have htend_real : Tendsto (fun n : ℕ ↦ (B / Bm) ^ (2 * χ ^ n)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one (B / Bm) (by linarith [div_nonneg hB_nn hBm_pos.le])
        hratio_lt1).comp htend_exp
    have htend_enn : Tendsto (fun n : ℕ ↦ ENNReal.ofReal ((B / Bm) ^ (2 * χ ^ n)))
        atTop (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal htend_real
    exact nonpos_iff_eq_zero.mp
      (ge_of_tendsto htend_enn (Filter.Eventually.of_forall hmeas_le))
  have hunion_null : volume {x : E | B < w x} = 0 := by
    have hsub_union : {x : E | B < w x} ⊆ ⋃ m : ℕ, {x : E | B + ((m : ℝ) + 1)⁻¹ ≤ w x} := by
      intro x (hx : B < w x)
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hx)
      exact mem_iUnion.mpr ⟨m, by
        change B + ((m : ℝ) + 1)⁻¹ ≤ w x
        rw [one_div] at hm; linarith⟩
    exact measure_mono_null hsub_union (measure_iUnion_null hgt_null)
  have hle_ae : ∀ᵐ x : E ∂volume, w x ≤ B := by
    rw [ae_iff]; simpa only [not_le] using hunion_null
  refine memLp_top_of_bound hw_lp2.aestronglyMeasurable B ?_
  filter_upwards [hw_nn, hle_ae] with x (hx0 : 0 ≤ w x) hxB
  rw [Real.norm_of_nonneg hx0]
  exact hxB

end AbstractMoser

/-! ### 2. Globally `C¹` Truncated Stroock–Varopoulos Test Functions -/

section SmoothMoserFunctions

/-- Globally `C¹` truncated power test function `γ_{L,α}` (`L > 0, α > 0`), vanishing on `(-∞, 0]`,
equal to `t^{2α+1}` on `[0, L]`, and affine with slope `(2α + 1) L^{2α}` on `[L, ∞)`. -/
private def moserC1Small (L α t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ L then t ^ (2 * α + 1)
  else L ^ (2 * α + 1) + (2 * α + 1) * L ^ (2 * α) * (t - L)

/-- Globally `C¹` square-root-derivative companion `Γ_{L,α}` (`L > 0, α > 0`) satisfying
`Γ'_{L,α}(t) = √(γ'_{L,α}(t)) = √(2α + 1) min(max(t, 0), L)^α`. -/
private def moserC1Big (L α t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ L then Real.sqrt (2 * α + 1) / (α + 1) * t ^ (α + 1)
  else Real.sqrt (2 * α + 1) / (α + 1) * L ^ (α + 1) +
    Real.sqrt (2 * α + 1) * L ^ α * (t - L)

/-- Continuous derivative of `moserC1Big L α`. -/
private def moserC1DerivSqrt (L α t : ℝ) : ℝ :=
  Real.sqrt (2 * α + 1) * min (max t 0) L ^ α

private theorem moserC1DerivSqrt_nonneg {L α : ℝ} (hL : 0 < L) (t : ℝ) :
    0 ≤ moserC1DerivSqrt L α t :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _)

private theorem moserC1DerivSqrt_le {L α : ℝ} (hL : 0 < L) (hα : 0 ≤ α) (t : ℝ) :
    moserC1DerivSqrt L α t ≤ Real.sqrt (2 * α + 1) * L ^ α :=
  mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_min (le_max_right _ _) hL.le) (min_le_right _ _) hα)
    (Real.sqrt_nonneg _)

private theorem continuous_moserC1DerivSqrt {L α : ℝ} (hα : 0 < α) :
    Continuous (moserC1DerivSqrt L α) :=
  continuous_const.mul
    (((continuous_id.max continuous_const).min continuous_const).rpow_const
      (fun _ ↦ Or.inr hα.le))

private theorem moserC1DerivSqrt_sq {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    (moserC1DerivSqrt L α t) ^ 2 = (2 * α + 1) * min (max t 0) L ^ (2 * α) := by
  dsimp only [moserC1DerivSqrt]
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * α + 1),
    ← Real.rpow_natCast, ← Real.rpow_mul (le_min (le_max_right _ _) hL.le),
    Nat.cast_ofNat, mul_comm α 2]

private theorem moserC1Small_of_nonpos {L α t : ℝ} (ht : t ≤ 0) :
    moserC1Small L α t = 0 := by
  simp [moserC1Small, ht]

private theorem moserC1Big_of_nonpos {L α t : ℝ} (ht : t ≤ 0) :
    moserC1Big L α t = 0 := by
  simp [moserC1Big, ht]

private theorem moserC1Small_zero (L α : ℝ) : moserC1Small L α 0 = 0 :=
  moserC1Small_of_nonpos le_rfl

private theorem moserC1Big_zero (L α : ℝ) : moserC1Big L α 0 = 0 :=
  moserC1Big_of_nonpos le_rfl

private theorem moserC1Small_nonneg {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    0 ≤ moserC1Small L α t := by
  dsimp only [moserC1Small]
  split_ifs with h1 h2
  · exact le_rfl
  · exact Real.rpow_nonneg (not_le.mp h1).le _
  · have hLt : 0 ≤ t - L := sub_nonneg.mpr (not_le.mp h2).le
    positivity

private theorem moserC1Big_nonneg {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    0 ≤ moserC1Big L α t := by
  dsimp only [moserC1Big]
  split_ifs with h1 h2
  · exact le_rfl
  · have ht0 : 0 ≤ t := (not_le.mp h1).le
    positivity
  · have hLt : 0 ≤ t - L := sub_nonneg.mpr (not_le.mp h2).le
    positivity

private theorem moserC1Small_le_mul {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    moserC1Small L α t ≤ (2 * α + 1) * L ^ (2 * α) * max t 0 := by
  dsimp only [moserC1Small]
  split_ifs with h1 h2
  · rw [max_eq_right h1, mul_zero]
  · have ht0 : 0 < t := not_le.mp h1
    rw [max_eq_left ht0.le, Real.rpow_add ht0, Real.rpow_one]
    have hpow : t ^ (2 * α) ≤ L ^ (2 * α) := Real.rpow_le_rpow ht0.le h2 (by positivity)
    have h1le : (1 : ℝ) ≤ 2 * α + 1 := by linarith
    calc t ^ (2 * α) * t
        ≤ 1 * L ^ (2 * α) * t := by nlinarith
      _ ≤ (2 * α + 1) * L ^ (2 * α) * t := by gcongr
  · have htL : L < t := not_le.mp h2
    have ht0 : 0 < t := hL.trans htL
    rw [max_eq_left ht0.le, Real.rpow_add hL, Real.rpow_one]
    have h2a : 0 ≤ 2 * α * L ^ (2 * α) * L := by positivity
    linarith

private theorem moserC1Big_le_mul {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    moserC1Big L α t ≤ Real.sqrt (2 * α + 1) * (max t 0 * min (max t 0) L ^ α) := by
  have hα1 : 1 ≤ α + 1 := by linarith
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [moserC1Big_of_nonpos ht0, max_eq_right ht0, zero_mul, mul_zero]
  · rw [max_eq_left ht0.le]
    rcases le_or_gt t L with htL | htL
    · rw [min_eq_left htL]
      have hbg : moserC1Big L α t = Real.sqrt (2 * α + 1) / (α + 1) * t ^ (α + 1) := by
        simp [moserC1Big, not_le.mpr ht0, htL]
      rw [hbg, Real.rpow_add ht0, Real.rpow_one]
      have hdiv : Real.sqrt (2 * α + 1) / (α + 1) ≤ Real.sqrt (2 * α + 1) :=
        div_le_self (Real.sqrt_nonneg _) hα1
      calc Real.sqrt (2 * α + 1) / (α + 1) * (t ^ α * t)
          ≤ Real.sqrt (2 * α + 1) * (t ^ α * t) := mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = Real.sqrt (2 * α + 1) * (t * t ^ α) := by ring
    · rw [min_eq_right htL.le]
      have hbg : moserC1Big L α t = Real.sqrt (2 * α + 1) / (α + 1) * L ^ (α + 1) +
          Real.sqrt (2 * α + 1) * L ^ α * (t - L) := by
        simp [moserC1Big, not_le.mpr ht0, not_le.mpr htL]
      rw [hbg, Real.rpow_add hL, Real.rpow_one]
      have hdiv : Real.sqrt (2 * α + 1) / (α + 1) ≤ Real.sqrt (2 * α + 1) :=
        div_le_self (Real.sqrt_nonneg _) hα1
      have h1 : Real.sqrt (2 * α + 1) / (α + 1) * (L ^ α * L) ≤
          Real.sqrt (2 * α + 1) * (L ^ α * L) :=
        mul_le_mul_of_nonneg_right hdiv (by positivity)
      linarith

private theorem mul_moserC1Small_le {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    t * moserC1Small L α t ≤ (2 * α + 1) * (max t 0 * min (max t 0) L ^ α) ^ 2 := by
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [moserC1Small_of_nonpos ht0, mul_zero]; positivity
  · rw [max_eq_left ht0.le]
    rcases le_or_gt t L with htL | htL
    · rw [min_eq_left htL]
      have hsm : moserC1Small L α t = t ^ (2 * α + 1) := by
        simp [moserC1Small, not_le.mpr ht0, htL]
      rw [hsm, mul_pow, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht0.le,
        Nat.cast_ofNat, mul_comm α 2, Real.rpow_add ht0, Real.rpow_one]
      have hsq : t * (t ^ (2 * α) * t) = t ^ 2 * t ^ (2 * α) := by ring
      rw [hsq]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    · rw [min_eq_right htL.le, mul_pow, ← Real.rpow_natCast (L ^ α) 2,
        ← Real.rpow_mul hL.le, Nat.cast_ofNat, mul_comm α 2]
      have hle := moserC1Small_le_mul hL hα t
      rw [max_eq_left ht0.le] at hle
      calc t * moserC1Small L α t
          ≤ t * ((2 * α + 1) * L ^ (2 * α) * t) := mul_le_mul_of_nonneg_left hle ht0.le
        _ = (2 * α + 1) * (t ^ 2 * L ^ (2 * α)) := by ring

private theorem moserC1Big_ge {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    max t 0 * min (max t 0) L ^ α / (α + 1) ≤ moserC1Big L α t := by
  have hsqrt1 : 1 ≤ Real.sqrt (2 * α + 1) := by
    rw [Real.le_sqrt zero_le_one (by positivity)]; linarith
  rcases le_or_gt t 0 with ht0 | ht0
  · rw [moserC1Big_of_nonpos ht0, max_eq_right ht0, zero_mul, zero_div]
  · rw [max_eq_left ht0.le]
    rcases le_or_gt t L with htL | htL
    · rw [min_eq_left htL]
      have hbg : moserC1Big L α t = Real.sqrt (2 * α + 1) / (α + 1) * t ^ (α + 1) := by
        simp [moserC1Big, not_le.mpr ht0, htL]
      rw [hbg, Real.rpow_add ht0, Real.rpow_one, div_eq_inv_mul, div_eq_inv_mul]
      have hrew : (α + 1)⁻¹ * (t * t ^ α) = 1 * ((α + 1)⁻¹ * (t ^ α * t)) := by ring
      have hrew2 : (α + 1)⁻¹ * Real.sqrt (2 * α + 1) * (t ^ α * t) =
          Real.sqrt (2 * α + 1) * ((α + 1)⁻¹ * (t ^ α * t)) := by ring
      rw [hrew, hrew2]
      exact mul_le_mul_of_nonneg_right hsqrt1 (by positivity)
    · rw [min_eq_right htL.le]
      have hbg : moserC1Big L α t = Real.sqrt (2 * α + 1) / (α + 1) * L ^ (α + 1) +
          Real.sqrt (2 * α + 1) * L ^ α * (t - L) := by
        simp [moserC1Big, not_le.mpr ht0, not_le.mpr htL]
      rw [hbg, Real.rpow_add hL, Real.rpow_one]
      have h1 : L * L ^ α / (α + 1) ≤ Real.sqrt (2 * α + 1) / (α + 1) * (L ^ α * L) := by
        rw [show L * L ^ α / (α + 1) = 1 * (L ^ α * L / (α + 1)) by ring,
          show Real.sqrt (2 * α + 1) / (α + 1) * (L ^ α * L) =
            Real.sqrt (2 * α + 1) * (L ^ α * L / (α + 1)) by ring]
        exact mul_le_mul_of_nonneg_right hsqrt1 (by positivity)
      have h2 : (t - L) * L ^ α / (α + 1) ≤ Real.sqrt (2 * α + 1) * L ^ α * (t - L) := by
        have htl : 0 ≤ t - L := sub_nonneg.mpr htL.le
        have hdiv : (t - L) * L ^ α / (α + 1) ≤ (t - L) * L ^ α :=
          div_le_self (by positivity) (by linarith)
        have hmul : (t - L) * L ^ α ≤ Real.sqrt (2 * α + 1) * L ^ α * (t - L) := by
          rw [show (t - L) * L ^ α = 1 * (L ^ α * (t - L)) by ring, mul_assoc]
          exact mul_le_mul_of_nonneg_right hsqrt1 (by positivity)
        exact hdiv.trans hmul
      linarith [show t * L ^ α / (α + 1) = L * L ^ α / (α + 1) + (t - L) * L ^ α / (α + 1) by ring]

private theorem hasDerivAt_of_Iic_Ici {f : ℝ → ℝ} {f' t : ℝ}
    (hL : HasDerivWithinAt f f' (Iic t) t) (hR : HasDerivWithinAt f f' (Ici t) t) :
    HasDerivAt f f' t := by
  rw [← hasDerivWithinAt_univ, ← Iic_union_Ici, hasDerivWithinAt_iff_tendsto_slope,
    Set.union_sdiff_distrib, nhdsWithin_union]
  exact (hasDerivWithinAt_iff_tendsto_slope.mp hL).sup (hasDerivWithinAt_iff_tendsto_slope.mp hR)

private theorem hasDerivAt_piecewisePowAff {c β L : ℝ} (hL : 0 < L) (hβ : 1 < β) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ ↦ if y ≤ 0 then 0 else if y ≤ L then c * y ^ β
        else c * L ^ β + c * β * L ^ (β - 1) * (y - L))
      (c * β * min (max t 0) L ^ (β - 1)) t := by
  set f : ℝ → ℝ := fun y ↦ if y ≤ 0 then 0 else if y ≤ L then c * y ^ β
    else c * L ^ β + c * β * L ^ (β - 1) * (y - L)
  have hβ0 : 0 < β := by linarith
  have hβ1 : 0 < β - 1 := sub_pos.mpr hβ
  have hd_pow : ∀ x : ℝ, HasDerivAt (fun y : ℝ ↦ c * y ^ β) (c * β * x ^ (β - 1)) x := fun x ↦ by
    simpa [mul_assoc] using
      (Real.hasDerivAt_rpow_const (x := x) (p := β) (Or.inr hβ.le)).const_mul c
  have hd_aff : ∀ x : ℝ,
      HasDerivAt (fun y : ℝ ↦ c * L ^ β + c * β * L ^ (β - 1) * (y - L))
        (c * β * L ^ (β - 1)) x := fun x ↦ by
    simpa using (((hasDerivAt_id x).sub_const L).const_mul (c * β * L ^ (β - 1))).const_add
      (c * L ^ β)
  refine hasDerivAt_of_Iic_Ici ?_ ?_
  · rcases le_or_gt t 0 with ht0 | ht0
    · rw [max_eq_right ht0, min_eq_left hL.le, Real.zero_rpow hβ1.ne', mul_zero]
      exact (hasDerivWithinAt_const t (Iic t) 0).congr_of_eventuallyEq
        (Filter.mem_of_superset self_mem_nhdsWithin fun y (hy : y ≤ t) ↦ by
          simp [f, hy.trans ht0]) (by simp [f, ht0])
    rcases le_or_gt t L with htL | htL
    · rw [max_eq_left ht0.le, min_eq_left htL]
      exact (hd_pow t).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ioc_mem_nhdsLE ht0) fun y hy ↦ by
          simp [f, not_le.mpr hy.1, hy.2.trans htL]) (by simp [f, not_le.mpr ht0, htL])
    · rw [max_eq_left ht0.le, min_eq_right htL.le]
      exact (hd_aff t).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (nhdsWithin_le_nhds (lt_mem_nhds htL)) fun y hy ↦ by
          simp [f, not_le.mpr (hL.trans hy), not_le.mpr hy])
        (by simp [f, not_le.mpr ht0, not_le.mpr htL])
  · rcases lt_or_ge t 0 with ht0 | ht0
    · rw [max_eq_right ht0.le, min_eq_left hL.le, Real.zero_rpow hβ1.ne', mul_zero]
      exact (hasDerivWithinAt_const t (Ici t) 0).congr_of_eventuallyEq
        (Filter.mem_of_superset (nhdsWithin_le_nhds (gt_mem_nhds ht0)) fun y hy ↦ by
          simp [f, hy.le]) (by simp [f, ht0.le])
    rcases lt_or_ge t L with htL | htL
    · rw [max_eq_left ht0, min_eq_left htL.le]
      have hval : ∀ y : ℝ, 0 ≤ y → y ≤ L → f y = c * y ^ β := fun y hy0 hyL ↦ by
        rcases eq_or_lt_of_le hy0 with rfl | hpos
        · simp [f, Real.zero_rpow hβ0.ne']
        · simp [f, not_le.mpr hpos, hyL]
      exact (hd_pow t).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.mem_of_superset (Ico_mem_nhdsGE htL) fun y hy ↦ hval y (ht0.trans hy.1) hy.2.le)
        (hval t ht0 htL.le)
    · rw [max_eq_left (hL.le.trans htL), min_eq_right htL]
      have hval : ∀ y : ℝ, L ≤ y → f y = c * L ^ β + c * β * L ^ (β - 1) * (y - L) := fun y hy ↦ by
        rcases eq_or_lt_of_le hy with rfl | hpos
        · simp [f, not_le.mpr hL]
        · simp [f, not_le.mpr (hL.trans hpos), not_le.mpr hpos]
      exact (hd_aff t).hasDerivWithinAt.congr_of_eventuallyEq
        (Filter.mem_of_superset self_mem_nhdsWithin fun y (hy : t ≤ y) ↦ hval y (htL.trans hy))
        (hval t htL)

private theorem hasDerivAt_moserC1Small {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    HasDerivAt (moserC1Small L α) ((moserC1DerivSqrt L α t) ^ 2) t := by
  have h := hasDerivAt_piecewisePowAff (c := 1) (β := 2 * α + 1) hL (by linarith) t
  rw [moserC1DerivSqrt_sq hL hα]
  have hfn : (fun y : ℝ ↦ if y ≤ 0 then 0 else if y ≤ L then 1 * y ^ (2 * α + 1)
      else 1 * L ^ (2 * α + 1) + 1 * (2 * α + 1) * L ^ (2 * α + 1 - 1) * (y - L)) =
      moserC1Small L α := by
    ext y; simp [moserC1Small, add_sub_cancel_right]
  rw [hfn, one_mul, add_sub_cancel_right] at h
  exact h

private theorem hasDerivAt_moserC1Big {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    HasDerivAt (moserC1Big L α) (moserC1DerivSqrt L α t) t := by
  have hα1 : (α + 1 : ℝ) ≠ 0 := by linarith
  have h := hasDerivAt_piecewisePowAff (c := Real.sqrt (2 * α + 1) / (α + 1))
    (β := α + 1) hL (by linarith) t
  have hmul : Real.sqrt (2 * α + 1) / (α + 1) * (α + 1) = Real.sqrt (2 * α + 1) :=
    div_mul_cancel₀ _ hα1
  have hfn : (fun y : ℝ ↦ if y ≤ 0 then 0
      else if y ≤ L then Real.sqrt (2 * α + 1) / (α + 1) * y ^ (α + 1)
      else Real.sqrt (2 * α + 1) / (α + 1) * L ^ (α + 1) +
        Real.sqrt (2 * α + 1) / (α + 1) * (α + 1) * L ^ (α + 1 - 1) * (y - L)) =
      moserC1Big L α := by
    ext y; simp [moserC1Big, hmul, add_sub_cancel_right]
  rw [hfn, hmul, add_sub_cancel_right] at h
  exact h

private theorem contDiff_moserC1Small {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ContDiff ℝ 1 (moserC1Small L α) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_moserC1Small hL hα t).differentiableAt,
      by
        have heq : deriv (moserC1Small L α) = fun t ↦ (moserC1DerivSqrt L α t) ^ 2 :=
          funext fun t ↦ (hasDerivAt_moserC1Small hL hα t).deriv
        rw [heq]
        exact (continuous_moserC1DerivSqrt hα).pow 2⟩

private theorem contDiff_moserC1Big {L α : ℝ} (hL : 0 < L) (hα : 0 < α) :
    ContDiff ℝ 1 (moserC1Big L α) :=
  contDiff_one_iff_deriv.mpr
    ⟨fun t ↦ (hasDerivAt_moserC1Big hL hα t).differentiableAt,
      by
        have heq : deriv (moserC1Big L α) = moserC1DerivSqrt L α :=
          funext fun t ↦ (hasDerivAt_moserC1Big hL hα t).deriv
        rw [heq]
        exact continuous_moserC1DerivSqrt hα⟩

private theorem nnnorm_deriv_moserC1Small_le {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    ‖deriv (moserC1Small L α) t‖₊ ≤ Real.toNNReal ((2 * α + 1) * L ^ (2 * α)) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_moserC1Small hL hα t).deriv, Real.norm_of_nonneg (sq_nonneg _),
    moserC1DerivSqrt_sq hL hα]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (le_min (le_max_right _ _) hL.le) (min_le_right _ _) (by positivity))
    (by positivity)

private theorem nnnorm_deriv_moserC1Big_le {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (t : ℝ) :
    ‖deriv (moserC1Big L α) t‖₊ ≤ Real.toNNReal (Real.sqrt (2 * α + 1) * L ^ α) := by
  rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ (by positivity),
    (hasDerivAt_moserC1Big hL hα t).deriv,
    Real.norm_of_nonneg (moserC1DerivSqrt_nonneg hL t)]
  exact moserC1DerivSqrt_le hL hα.le t

private theorem lipschitz_moserC1Small {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (a b : ℝ) :
    |moserC1Small L α a - moserC1Small L α b| ≤ (2 * α + 1) * L ^ (2 * α) * |a - b| := by
  have hlip := lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_moserC1Small hL hα).differentiable one_ne_zero)
    (nnnorm_deriv_moserC1Small_le hL hα)
  simpa only [Real.dist_eq, Real.coe_toNNReal _ (by positivity : 0 ≤ (2 * α + 1) * L ^ (2 * α))]
    using hlip.dist_le_mul a b

private theorem lipschitz_moserC1Big {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (a b : ℝ) :
    |moserC1Big L α a - moserC1Big L α b| ≤ Real.sqrt (2 * α + 1) * L ^ α * |a - b| := by
  have hlip := lipschitzWith_of_nnNorm_deriv_le
    ((contDiff_moserC1Big hL hα).differentiable one_ne_zero)
    (nnnorm_deriv_moserC1Big_le hL hα)
  simpa only [Real.dist_eq,
    Real.coe_toNNReal _ (by positivity : 0 ≤ Real.sqrt (2 * α + 1) * L ^ α)]
    using hlip.dist_le_mul a b

/-- Pointwise Stroock–Varopoulos inequality for the globally `C¹` Moser pair `(γ_{L,α}, Γ_{L,α})`:
`(Γ(b) - Γ(a))² ≤ (b - a) * (γ(b) - γ(a))` for all `a, b ∈ ℝ`. -/
private theorem moserC1_stroock_varopoulos {L α : ℝ} (hL : 0 < L) (hα : 0 < α) (a b : ℝ) :
    (moserC1Big L α b - moserC1Big L α a) ^ 2 ≤
      (b - a) * (moserC1Small L α b - moserC1Small L α a) := by
  wlog hab : a ≤ b generalizing a b
  · linarith [this b a (le_of_not_ge hab),
      show (moserC1Big L α b - moserC1Big L α a) ^ 2 =
        (moserC1Big L α a - moserC1Big L α b) ^ 2 by ring,
      show (b - a) * (moserC1Small L α b - moserC1Small L α a) =
        (a - b) * (moserC1Small L α a - moserC1Small L α b) by ring]
  have hf_cont : Continuous (moserC1DerivSqrt L α) := continuous_moserC1DerivSqrt hα
  have hftc_big : (∫ t in a..b, moserC1DerivSqrt L α t) =
      moserC1Big L α b - moserC1Big L α a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_moserC1Big hL hα t) (hf_cont.intervalIntegrable a b)
  have hftc_small : (∫ t in a..b, (moserC1DerivSqrt L α t) ^ 2) =
      moserC1Small L α b - moserC1Small L α a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hasDerivAt_moserC1Small hL hα t) ((hf_cont.pow 2).intervalIntegrable a b)
  rw [← hftc_big, ← hftc_small]
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (moserC1DerivSqrt L α t) ^ 2) volume a b :=
    (hf_cont.pow 2).intervalIntegrable a b
  have hint2 : IntervalIntegrable (moserC1DerivSqrt L α) volume a b :=
    hf_cont.intervalIntegrable a b
  have hnonneg : ∀ c : ℝ,
      0 ≤ (∫ t in a..b, (moserC1DerivSqrt L α t) ^ 2) -
        2 * c * (∫ t in a..b, moserC1DerivSqrt L α t) + c ^ 2 * (b - a) := fun c ↦ by
    have hsq : (fun t : ℝ ↦ (moserC1DerivSqrt L α t - c) ^ 2) =
        fun t : ℝ ↦ (moserC1DerivSqrt L α t) ^ 2 - 2 * c * moserC1DerivSqrt L α t + c ^ 2 := by
      ext t; ring
    have h0 : 0 ≤ ∫ t in a..b, (moserC1DerivSqrt L α t - c) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    rw [hsq, intervalIntegral.integral_add (hint1.sub (hint2.const_mul (2 * c)))
        intervalIntegrable_const,
      intervalIntegral.integral_sub hint1 (hint2.const_mul (2 * c)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul,
      mul_comm (b - a)] at h0
    exact h0
  rcases eq_or_lt_of_le (sub_nonneg.mpr hab) with hba0 | hba_pos
  · have heq : a = b := by linarith
    subst heq; simp
  · have h := hnonneg ((∫ t in a..b, moserC1DerivSqrt L α t) / (b - a))
    have h1 : 0 ≤ (b - a) * ((∫ t in a..b, (moserC1DerivSqrt L α t) ^ 2) -
        2 * ((∫ t in a..b, moserC1DerivSqrt L α t) / (b - a)) *
          (∫ t in a..b, moserC1DerivSqrt L α t) +
        ((∫ t in a..b, moserC1DerivSqrt L α t) / (b - a)) ^ 2 * (b - a)) :=
      mul_nonneg hba_pos.le h
    have halg : (b - a) * ((∫ t in a..b, (moserC1DerivSqrt L α t) ^ 2) -
        2 * ((∫ t in a..b, moserC1DerivSqrt L α t) / (b - a)) *
          (∫ t in a..b, moserC1DerivSqrt L α t) +
        ((∫ t in a..b, moserC1DerivSqrt L α t) / (b - a)) ^ 2 * (b - a)) =
        (b - a) * (∫ t in a..b, (moserC1DerivSqrt L α t) ^ 2) -
          (∫ t in a..b, moserC1DerivSqrt L α t) ^ 2 := by
      field_simp [hba_pos.ne']; ring
    linarith

end SmoothMoserFunctions

/-! ### 3. Unified Moser Test-Pair Construction for `0 < s ≤ 1` -/

section UnifiedMoserPair

/-- Unified Moser test-pair `(φ, ψ)` in `RealFracSobolev E s` for all `0 < s ≤ 1`,
`α ≥ 0`, and `L > 0`. -/
private theorem exists_moser_pair [Nontrivial E] {s : ℝ} (hs₀ : 0 < s) (hs₁ : s ≤ 1)
    (u : RealFracSobolev E s) {α L : ℝ} (hα : 0 ≤ α) (hL : 0 < L) :
    ∃ (φ ψ : RealFracSobolev E s),
      (∀ᵐ x : E ∂volume, 0 ≤ φ.toLp x) ∧
      (∀ᵐ x : E ∂volume, u.toLp x ≤ 0 → φ.toLp x = 0) ∧
      (∀ᵐ x : E ∂volume, |φ.toLp x| ≤ (2 * α + 1) * L ^ (2 * α) * |u.toLp x|) ∧
      (∀ᵐ x : E ∂volume, u.toLp x * φ.toLp x ≤
        (2 * α + 1) * (max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α) ^ 2) ∧
      (∀ᵐ x : E ∂volume, max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α ≤ (α + 1) * ψ.toLp x) ∧
      (∀ᵐ x : E ∂volume, |ψ.toLp x| ≤
        Real.sqrt (2 * α + 1) * (max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α)) ∧
      ψ.fracSeminormSq ≤ u.fracDirichletForm φ := by
  have hmk_zero : ∀ (φ : RealFracSobolev E s),
      ((φ.toLp : E → ℝ) =ᵐ[volume] fun x ↦ max (u.toLp x) 0) →
      φ.fracSeminormSq ≤ u.fracDirichletForm φ → α = 0 →
      ∃ (φ' ψ' : RealFracSobolev E s),
        (∀ᵐ x : E ∂volume, 0 ≤ φ'.toLp x) ∧
        (∀ᵐ x : E ∂volume, u.toLp x ≤ 0 → φ'.toLp x = 0) ∧
        (∀ᵐ x : E ∂volume, |φ'.toLp x| ≤ (2 * α + 1) * L ^ (2 * α) * |u.toLp x|) ∧
        (∀ᵐ x : E ∂volume, u.toLp x * φ'.toLp x ≤
          (2 * α + 1) * (max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α) ^ 2) ∧
        (∀ᵐ x : E ∂volume, max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α ≤ (α + 1) * ψ'.toLp x) ∧
        (∀ᵐ x : E ∂volume, |ψ'.toLp x| ≤
          Real.sqrt (2 * α + 1) * (max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α)) ∧
        ψ'.fracSeminormSq ≤ u.fracDirichletForm φ' := fun φ hφ_ae hsemi hα0 ↦ by
    subst hα0
    refine ⟨φ, φ, hφ_ae.mono fun x hx ↦ hx ▸ le_max_right _ _,
      hφ_ae.mono fun x hx hu0 ↦ hx.trans (max_eq_right hu0), ?_, ?_, ?_, ?_, hsemi⟩
    · filter_upwards [hφ_ae] with x hx
      rw [hx, mul_zero, Real.rpow_zero, mul_one, zero_add, one_mul,
        abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    · filter_upwards [hφ_ae] with x hx
      rw [hx, Real.rpow_zero, mul_one, mul_zero, zero_add, one_mul]
      rcases le_or_gt (u.toLp x) 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h.le, sq]
    · filter_upwards [hφ_ae] with x hx; rw [hx, Real.rpow_zero, mul_one, zero_add, one_mul]
    · filter_upwards [hφ_ae] with x hx
      rw [hx, mul_zero, zero_add, Real.sqrt_one, one_mul, Real.rpow_zero, mul_one,
        abs_of_nonneg (le_max_right _ _)]
  have hmk_pos : ∀ (φ ψ : RealFracSobolev E s), 0 < α →
      ((φ.toLp : E → ℝ) =ᵐ[volume] fun x ↦ moserC1Small L α (u.toLp x)) →
      ((ψ.toLp : E → ℝ) =ᵐ[volume] fun x ↦ moserC1Big L α (u.toLp x)) →
      ψ.fracSeminormSq ≤ u.fracDirichletForm φ →
      ∃ (φ' ψ' : RealFracSobolev E s),
        (∀ᵐ x : E ∂volume, 0 ≤ φ'.toLp x) ∧
        (∀ᵐ x : E ∂volume, u.toLp x ≤ 0 → φ'.toLp x = 0) ∧
        (∀ᵐ x : E ∂volume, |φ'.toLp x| ≤ (2 * α + 1) * L ^ (2 * α) * |u.toLp x|) ∧
        (∀ᵐ x : E ∂volume, u.toLp x * φ'.toLp x ≤
          (2 * α + 1) * (max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α) ^ 2) ∧
        (∀ᵐ x : E ∂volume, max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α ≤ (α + 1) * ψ'.toLp x) ∧
        (∀ᵐ x : E ∂volume, |ψ'.toLp x| ≤
          Real.sqrt (2 * α + 1) * (max (u.toLp x) 0 * min (max (u.toLp x) 0) L ^ α)) ∧
        ψ'.fracSeminormSq ≤ u.fracDirichletForm φ' := fun φ ψ hα_pos hφ_ae hψ_ae hsemi ↦ by
    refine ⟨φ, ψ, hφ_ae.mono fun x hx ↦ hx ▸ moserC1Small_nonneg hL hα_pos _,
      hφ_ae.mono fun x hx hu0 ↦ hx.trans (moserC1Small_of_nonpos hu0), ?_, ?_, ?_, ?_, hsemi⟩
    · filter_upwards [hφ_ae] with x hx
      rw [hx, abs_of_nonneg (moserC1Small_nonneg hL hα_pos _)]
      exact (moserC1Small_le_mul hL hα_pos _).trans
        (mul_le_mul_of_nonneg_left (max_le (le_abs_self _) (abs_nonneg _)) (by positivity))
    · filter_upwards [hφ_ae] with x hx; rw [hx]; exact mul_moserC1Small_le hL hα_pos _
    · filter_upwards [hψ_ae] with x hx
      rw [hx]
      exact ((div_le_iff₀ (by linarith : 0 < α + 1)).mp (moserC1Big_ge hL hα_pos _)).trans_eq
        (mul_comm _ _)
    · filter_upwards [hψ_ae] with x hx
      rw [hx, abs_of_nonneg (moserC1Big_nonneg hL hα_pos _)]; exact moserC1Big_le_mul hL hα_pos _
  rcases lt_or_eq_of_le hs₁ with hs_lt | rfl
  · rcases eq_or_lt_of_le hα with hα0 | hα_pos
    · let φ : RealFracSobolev E s := posPartSub hs₀ hs_lt (le_refl 0) u
      have hφ_ae : (φ.toLp : E → ℝ) =ᵐ[volume] fun x ↦ max (u.toLp x) 0 := by
        filter_upwards [posPartSub_toLp_ae hs₀ hs_lt (le_refl 0) u] with x hx; rw [hx, sub_zero]
      exact hmk_zero φ hφ_ae (fracSeminormSq_posPartSub_le_fracDirichletForm hs₀ hs_lt _ u) hα0.symm
    · set Kγ : ℝ := (2 * α + 1) * L ^ (2 * α)
      set KΓ : ℝ := Real.sqrt (2 * α + 1) * L ^ α
      let φ : RealFracSobolev E s := compLipschitz hs₀ hs_lt (by positivity : 0 ≤ Kγ)
        (moserC1Small_zero L α) (lipschitz_moserC1Small hL hα_pos) u
      let ψ : RealFracSobolev E s := compLipschitz hs₀ hs_lt (by positivity : 0 ≤ KΓ)
        (moserC1Big_zero L α) (lipschitz_moserC1Big hL hα_pos) u
      have hφ_ae : (φ.toLp : E → ℝ) =ᵐ[volume] fun x ↦ moserC1Small L α (u.toLp x) :=
        compLipschitz_toLp_ae hs₀ hs_lt (by positivity) (moserC1Small_zero L α)
          (lipschitz_moserC1Small hL hα_pos) u
      have hψ_ae : (ψ.toLp : E → ℝ) =ᵐ[volume] fun x ↦ moserC1Big L α (u.toLp x) :=
        compLipschitz_toLp_ae hs₀ hs_lt (by positivity) (moserC1Big_zero L α)
          (lipschitz_moserC1Big hL hα_pos) u
      refine hmk_pos φ ψ hα_pos hφ_ae hψ_ae ?_
      rw [fracSeminormSq_eq_cosineGagliardoConst_mul_integral hs₀ hs_lt ψ,
        fracDirichletForm_eq_cosineGagliardoConst_mul_integral hs₀ hs_lt u φ]
      refine mul_le_mul_of_nonneg_left ?_
        (by linarith [cosineGagliardoConst_pos (E := E) hs₀ hs_lt])
      refine integral_mono_ae (integrable_gagliardo_sq hs₀ hs_lt ψ)
        (integrable_gagliardo_mul hs₀ hs_lt u φ) ?_
      have hfst : QuasiMeasurePreserving (Prod.fst : E × E → E)
          ((volume : Measure E).prod volume) volume := Measure.quasiMeasurePreserving_fst
      have hsnd : QuasiMeasurePreserving (Prod.snd : E × E → E)
          ((volume : Measure E).prod volume) volume := Measure.quasiMeasurePreserving_snd
      filter_upwards [hfst.ae hψ_ae, hsnd.ae hψ_ae, hfst.ae hφ_ae, hsnd.ae hφ_ae]
        with z hz1 hz2 hz3 hz4
      simp only [coe_apply] at hz1 hz2 hz3 hz4 ⊢; rw [hz1, hz2, hz3, hz4]
      refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
      linarith [moserC1_stroock_varopoulos hL hα_pos (u.toLp z.2) (u.toLp z.1)]
  · have hfact2 : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
    have hae_top : ae ((volume : Measure E).restrict (↑(⊤ : Opens E) : Set E)) = ae volume := by
      rw [W1p.volume_restrict_top]
    set uW : W1p (volume : Measure E) (⊤ : Opens E) 2 := W1p.toRealFracSobolevOne.symm u
    have huW_val : (W1p.value uW : E → ℝ) =ᵐ[volume] u.toLp := by
      have h := (W1p.toLp_toRealFracSobolevOne_ae uW).symm; simpa [uW] using h
    rcases eq_or_lt_of_le hα with hα0 | hα_pos
    · let φW : W1p (volume : Measure E) (⊤ : Opens E) 2 := W1p.posPart ENNReal.ofNat_ne_top uW
      have hφ_ae : ((W1p.toRealFracSobolevOne φW).toLp : E → ℝ) =ᵐ[volume]
          fun x ↦ max (u.toLp x) 0 := by
        have h1 : (Lp.posPart (W1p.value uW) : E → ℝ) =ᵐ[volume]
            fun x ↦ max (W1p.value uW x) 0 := by
          have h := Lp.coeFn_posPart (W1p.value uW); rwa [Filter.EventuallyEq, hae_top] at h
        filter_upwards [W1p.toLp_toRealFracSobolevOne_ae φW, h1, huW_val] with x hx0 hx1 hx2
        rw [hx0, W1p.value_posPart, hx1, hx2]
      refine hmk_zero (W1p.toRealFracSobolevOne φW) hφ_ae ?_ hα0.symm
      rw [show u = W1p.toRealFracSobolevOne uW from by simp [uW],
        W1p.fracSeminormSq_toRealFracSobolevOne, W1p.fracDirichletForm_toRealFracSobolevOne,
        ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine le_of_eq (integral_congr_ae ?_)
      filter_upwards [W1p.gradient_posPart_ae ENNReal.ofNat_ne_top uW] with x hx
      change ⟪W1p.gradient φW x, W1p.gradient φW x⟫_ℝ = ⟪W1p.gradient uW x, W1p.gradient φW x⟫_ℝ
      rw [hx]; by_cases hpos : 0 < W1p.value uW x <;> simp [hpos]
    · let φW : W1p (volume : Measure E) (⊤ : Opens E) 2 :=
        W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_moserC1Small hL hα_pos)
          (nnnorm_deriv_moserC1Small_le hL hα_pos) (moserC1Small_zero L α) uW
      let ψW : W1p (volume : Measure E) (⊤ : Opens E) 2 :=
        W1p.contDiffComp ENNReal.ofNat_ne_top (contDiff_moserC1Big hL hα_pos)
          (nnnorm_deriv_moserC1Big_le hL hα_pos) (moserC1Big_zero L α) uW
      have hφ_ae : ((W1p.toRealFracSobolevOne φW).toLp : E → ℝ) =ᵐ[volume]
          fun x ↦ moserC1Small L α (u.toLp x) := by
        have h1 : (W1p.value φW : E → ℝ) =ᵐ[volume] fun x ↦ moserC1Small L α (W1p.value uW x) := by
          have h := W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_moserC1Small hL hα_pos)
            (nnnorm_deriv_moserC1Small_le hL hα_pos) (moserC1Small_zero L α) uW
          rwa [Filter.EventuallyEq, hae_top] at h
        filter_upwards [W1p.toLp_toRealFracSobolevOne_ae φW, h1, huW_val] with x hx0 hx1 hx2
        rw [hx0, hx1, hx2]
      have hψ_ae : ((W1p.toRealFracSobolevOne ψW).toLp : E → ℝ) =ᵐ[volume]
          fun x ↦ moserC1Big L α (u.toLp x) := by
        have h1 : (W1p.value ψW : E → ℝ) =ᵐ[volume] fun x ↦ moserC1Big L α (W1p.value uW x) := by
          have h := W1p.value_contDiffComp_ae ENNReal.ofNat_ne_top (contDiff_moserC1Big hL hα_pos)
            (nnnorm_deriv_moserC1Big_le hL hα_pos) (moserC1Big_zero L α) uW
          rwa [Filter.EventuallyEq, hae_top] at h
        filter_upwards [W1p.toLp_toRealFracSobolevOne_ae ψW, h1, huW_val] with x hx0 hx1 hx2
        rw [hx0, hx1, hx2]
      refine hmk_pos (W1p.toRealFracSobolevOne φW) (W1p.toRealFracSobolevOne ψW) hα_pos
        hφ_ae hψ_ae ?_
      rw [show u = W1p.toRealFracSobolevOne uW from by simp [uW],
        W1p.fracSeminormSq_toRealFracSobolevOne, W1p.fracDirichletForm_toRealFracSobolevOne,
        ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
      refine le_of_eq (integral_congr_ae ?_)
      have hgφ := W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_moserC1Small hL hα_pos) (nnnorm_deriv_moserC1Small_le hL hα_pos)
        (moserC1Small_zero L α) uW
      have hgψ := W1p.gradient_contDiffComp_ae ENNReal.ofNat_ne_top
        (contDiff_moserC1Big hL hα_pos) (nnnorm_deriv_moserC1Big_le hL hα_pos)
        (moserC1Big_zero L α) uW
      filter_upwards [hgφ, hgψ] with x hxφ hxψ
      change ⟪W1p.gradient ψW x, W1p.gradient ψW x⟫_ℝ = ⟪W1p.gradient uW x, W1p.gradient φW x⟫_ℝ
      rw [hxφ, hxψ, (hasDerivAt_moserC1Small hL hα_pos _).deriv,
        (hasDerivAt_moserC1Big hL hα_pos _).deriv, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_right, ← mul_assoc, ← sq]

end UnifiedMoserPair

/-! ### 4. Harmonic Weak-Solution Setup and Subcritical `L^p` Potential Bound -/

section PotentialSetup

private lemma harmonicSchrodingerForm_eq {s : ℝ} {hs : 0 < s} (u v : HarmonicFracSobolev E hs) :
    harmonicSchrodingerForm u v = u.toFracSobolev.fracDirichletForm v.toFracSobolev +
      ∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x := rfl

private theorem isHarmonicWeakSolution_neg {s q lam : ℝ} {hs : 0 < s}
    {u : HarmonicFracSobolev E hs} (hu : IsHarmonicWeakSolution q lam u) :
    IsHarmonicWeakSolution q lam (-u) := by
  intro v
  have h := hu (-v)
  have h1 : harmonicSchrodingerForm (-u) v = harmonicSchrodingerForm u (-v) := by
    rw [harmonicSchrodingerForm_eq, harmonicSchrodingerForm_eq]
    simp only [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.fracDirichletForm_neg_left,
      RealFracSobolev.fracDirichletForm_neg_right, RealFracSobolev.toLp_neg]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp, Lp.coeFn_neg v.toFracSobolev.toLp]
      with x hx hy
    simp only [hx, hy, Pi.neg_apply]; ring
  have h2 : ⟪(-u).toFracSobolev.toLp, v.toFracSobolev.toLp⟫_ℝ =
      ⟪u.toFracSobolev.toLp, (-v).toFracSobolev.toLp⟫_ℝ := by
    simp [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg]
  have h3 : (∫ x : E, |(-u).toFracSobolev.toLp x| ^ (q - 2) * (-u).toFracSobolev.toLp x *
      v.toFracSobolev.toLp x) =
      ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x *
        (-v).toFracSobolev.toLp x := by
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp, Lp.coeFn_neg v.toFracSobolev.toLp]
      with x hx hy
    simp only [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg, hx, hy,
      Pi.neg_apply, abs_neg]; ring
  rw [h1, h2, h3]; exact h

private theorem integrable_harmonicPot_of_ae_le_mul {s : ℝ} {hs : 0 < s}
    (u : HarmonicFracSobolev E hs) {v : RealFracSobolev E s} {C : ℝ}
    (hle : ∀ᵐ x : E ∂volume, |v.toLp x| ≤ C * |u.toFracSobolev.toLp x|) :
    Integrable (fun x : E ↦ harmonicPot E x * (v.toLp x) ^ 2) volume := by
  refine (u.integrable_potential_sq.const_mul (C ^ 2)).mono'
    (aestronglyMeasurable_harmonicPot.mul ((Lp.aestronglyMeasurable v.toLp).pow 2)) ?_
  filter_upwards [hle] with x hx
  rw [Real.norm_of_nonneg (mul_nonneg (harmonicPot_nonneg x) (sq_nonneg _)), harmonicPot_apply]
  have hsq : (v.toLp x) ^ 2 ≤ C ^ 2 * (u.toFracSobolev.toLp x) ^ 2 := by
    rw [← sq_abs (v.toLp x), ← sq_abs (u.toFracSobolev.toLp x), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖x‖)
  linarith [show C ^ 2 * (‖x‖ ^ 2 * (u.toFracSobolev.toLp x) ^ 2) =
    ‖x‖ ^ 2 * (C ^ 2 * (u.toFracSobolev.toLp x) ^ 2) by ring]

private theorem memLp_effectivePotential {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (u : HarmonicFracSobolev E hs)
    {p : ℝ} (hp1 : 1 < p)
    (hu_pq : MemLp (u.toFracSobolev.toLp : E → ℝ) (ENNReal.ofReal (p * (q - 2))) volume) :
    MemLp (fun x : E ↦ max (lam - ‖x‖ ^ 2) 0 + |u.toFracSobolev.toLp x| ^ (q - 2))
      (ENNReal.ofReal p) volume := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq2 : 0 < q - 2 := sub_pos.mpr hq.1
  have h1 : MemLp (fun x : E ↦ max (lam - ‖x‖ ^ 2) 0) (ENNReal.ofReal p) volume := by
    have hcont : Continuous (fun x : E ↦ max (lam - ‖x‖ ^ 2) 0) :=
      (continuous_const.sub (continuous_norm.pow 2)).max continuous_const
    have hsupp : HasCompactSupport (fun x : E ↦ max (lam - ‖x‖ ^ 2) 0) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (isCompact_closedBall (0 : E) (Real.sqrt (max lam 0) + 1)) fun x hx ↦ ?_
      rw [mem_closedBall_zero_iff]
      by_contra hgt
      push Not at hgt
      have hsq : max lam 0 < ‖x‖ ^ 2 := by
        have hsr : 0 ≤ Real.sqrt (max lam 0) := Real.sqrt_nonneg _
        nlinarith [Real.sq_sqrt (le_max_right lam 0)]
      exact hx (max_eq_right (by linarith [le_max_left lam 0]))
    exact hcont.memLp_of_hasCompactSupport hsupp
  have h2 : MemLp (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2)) (ENNReal.ofReal p) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2)) volume :=
      ((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
        (q - 2)).aestronglyMeasurable
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr hp_pos),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hmeas, ENNReal.toReal_ofReal hp_pos.le]
    have hpt : ∀ x : E, ‖|u.toFracSobolev.toLp x| ^ (q - 2)‖ₑ ^ p =
        ‖u.toFracSobolev.toLp x‖ₑ ^ (p * (q - 2)) := fun x ↦ by
      rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _),
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq2.le, ← ENNReal.rpow_mul,
        ← Real.eNorm_eq_ofReal_abs, mul_comm]
    simp_rw [hpt]
    have hlt := hu_pq.eLpNorm_lt_top
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal
      (ENNReal.ofReal_pos.mpr (mul_pos hp_pos hq2)).ne' ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable u.toFracSobolev.toLp),
      ENNReal.toReal_ofReal (mul_pos hp_pos hq2).le] at hlt
    have hlint_lt : (∫⁻ x : E, ‖u.toFracSobolev.toLp x‖ₑ ^ (p * (q - 2))) < ⊤ := by
      have hpow := ENNReal.rpow_lt_top_of_nonneg (mul_pos hp_pos hq2).le hlt.ne
      rwa [← ENNReal.rpow_mul, one_div_mul_cancel (mul_pos hp_pos hq2).ne',
        ENNReal.rpow_one] at hpow
    exact ENNReal.rpow_lt_top_of_nonneg (by positivity) hlint_lt.ne
  exact h1.add h2

/-- Hölder bound `∫ c * g² ≤ (‖c‖_p + 1) * ‖g‖_{2p'}²` for nonnegative `c ∈ L^p(E)` and
`g ∈ L^{2p'}(E)`. -/
private theorem integral_mul_sq_le_holder {p : ℝ} (hp1 : 1 < p) {c g : E → ℝ}
    (hc_nn : ∀ x, 0 ≤ c x) (hc_lp : MemLp c (ENNReal.ofReal p) volume)
    (hg_nn : ∀ x, 0 ≤ g x) (hg_meas : AEStronglyMeasurable g volume)
    (hg_lpq : MemLp g (ENNReal.ofReal (2 * (p / (p - 1)))) volume) :
    Integrable (fun x : E ↦ c x * (g x) ^ 2) volume ∧
      (∫ x : E, c x * (g x) ^ 2) ≤
        ((eLpNorm c (ENNReal.ofReal p) volume).toReal + 1) *
          (eLpNorm g (ENNReal.ofReal (2 * (p / (p - 1)))) volume).toReal ^ 2 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  set p' : ℝ := p / (p - 1)
  have hp'_gt1 : 1 < p' := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  have hp'_pos : 0 < p' := zero_lt_one.trans hp'_gt1
  have hp_conj : p.HolderConjugate p' := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp1, by dsimp only [p']; field_simp [(sub_pos.mpr hp1).ne', hp_pos.ne']; ring⟩
  set q : ℝ := 2 * p'
  have hq_pos : 0 < q := by positivity
  have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq (volume : Measure E) hp_conj
    hc_lp.aestronglyMeasurable.eNorm (hg_meas.eNorm.pow_const (2 : ℝ))
  have heq1 : (∫⁻ x : E, ‖c x‖ₑ ^ p) ^ (1 / p) = eLpNorm c (ENNReal.ofReal p) volume := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp_pos).ne'
      ENNReal.ofReal_ne_top hc_lp.aestronglyMeasurable, ENNReal.toReal_ofReal hp_pos.le]
  have heq2 : (∫⁻ x : E, (‖g x‖ₑ ^ (2 : ℝ)) ^ p') ^ (1 / p') =
      eLpNorm g (ENNReal.ofReal q) volume ^ (2 : ℝ) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hq_pos).ne'
      ENNReal.ofReal_ne_top hg_meas, ENNReal.toReal_ofReal hq_pos.le, ← ENNReal.rpow_mul]
    have h1 : ∀ x : E, (‖g x‖ₑ ^ (2 : ℝ)) ^ p' = ‖g x‖ₑ ^ q := fun x ↦ by
      rw [← ENNReal.rpow_mul, mul_comm (2 : ℝ) p', show p' * 2 = q by dsimp only [q]; ring]
    simp_rw [h1]; congr 1; dsimp only [q]; field_simp [hp'_pos.ne']
  have hpt : ∀ x : E, ENNReal.ofReal (c x * (g x) ^ 2) = ‖c x‖ₑ * (‖g x‖ₑ ^ (2 : ℝ)) := fun x ↦ by
    rw [ENNReal.ofReal_mul (hc_nn x), ← Real.eNorm_eq_ofReal (hc_nn x),
      Real.eNorm_eq_ofReal (hg_nn x), ENNReal.ofReal_pow (hg_nn x), ENNReal.rpow_two]
  have hnn : 0 ≤ᵐ[volume] fun x : E ↦ c x * (g x) ^ 2 :=
    .of_forall fun x ↦ mul_nonneg (hc_nn x) (sq_nonneg _)
  have hint : Integrable (fun x : E ↦ c x * (g x) ^ 2) volume := by
    refine ⟨hc_lp.aestronglyMeasurable.mul (hg_meas.pow 2), ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]; simp_rw [hpt]
    refine hhold.trans_lt ?_
    rw [heq1, heq2]
    exact ENNReal.mul_lt_top hc_lp.eLpNorm_lt_top
      (ENNReal.rpow_lt_top_of_nonneg zero_le_two hg_lpq.eLpNorm_lt_top.ne)
  refine ⟨hint, ?_⟩
  set C₀ : ℝ := (eLpNorm c (ENNReal.ofReal p) volume).toReal
  have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
  have hbd : ENNReal.ofReal (∫ x : E, c x * (g x) ^ 2) ≤
      ENNReal.ofReal (C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume ^ (2 : ℝ)) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint hnn]; simp_rw [hpt]
    refine hhold.trans ?_; rw [heq1, heq2]; gcongr
    rw [← ENNReal.ofReal_toReal hc_lp.eLpNorm_lt_top.ne]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have hfin : ENNReal.ofReal (C₀ + 1) * (eLpNorm g (ENNReal.ofReal q) volume ^ (2 : ℝ)) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.rpow_lt_top_of_nonneg zero_le_two hg_lpq.eLpNorm_lt_top.ne).ne
  have hto := ENNReal.toReal_mono hfin hbd
  rwa [ENNReal.toReal_ofReal (integral_nonneg_of_ae hnn), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by linarith), ← ENNReal.toReal_rpow, Real.rpow_two] at hto

end PotentialSetup

/-! ### 5. Unified Positive-Part `L^∞` Bootstrap and Main Theorem -/

section MainTheorem

private theorem memLp_top_posPart_of_isHarmonicWeakSolution [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hN : 2 * s ≤ Module.finrank ℝ E)
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    MemLp (fun x : E ↦ max (u.toFracSobolev.toLp x) 0) ⊤ volume := by
  set N : ℝ := (Module.finrank ℝ E : ℝ)
  have hq2 : 0 < q - 2 := sub_pos.mpr hq.1
  let c : E → ℝ := fun x ↦ max (lam - ‖x‖ ^ 2) 0 + |u.toFracSobolev.toLp x| ^ (q - 2)
  have hc_nn : ∀ x, 0 ≤ c x := fun x ↦
    add_nonneg (le_max_right _ _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hex_sob : ∃ (qstar p CS : ℝ), 2 < qstar ∧ 1 < p ∧ 2 * (p / (p - 1)) < qstar ∧ 0 < CS ∧
      MemLp c (ENNReal.ofReal p) volume ∧
      (∀ v : RealFracSobolev E s, MemLp v.toLp (ENNReal.ofReal qstar) volume ∧
        (eLpNorm v.toLp (ENNReal.ofReal qstar) volume).toReal ^ 2 ≤
          CS * (‖v.toLp‖ ^ 2 + v.fracSeminormSq)) := by
    rcases lt_or_eq_of_le hN with hN_lt | hN_eq
    · set qstar : ℝ := critExp E s
      set p : ℝ := qstar / (q - 2)
      have hp_gt : N / (2 * s) < p := by
        dsimp only [p, qstar]
        rw [critExp_def, div_div, div_lt_div_iff₀ (by positivity) (mul_pos (sub_pos.mpr hN_lt) hq2)]
        have hsub := hq.2; dsimp only [N] at hsub ⊢; nlinarith
      have hp1 : 1 < p := lt_trans ((one_lt_div (by positivity)).mpr hN_lt) hp_gt
      have hqconj_lt : 2 * (p / (p - 1)) < qstar := by
        rw [show qstar = 2 * N / (N - 2 * s) from critExp_def E s]
        have hsubN : 0 < N - 2 * s := sub_pos.mpr hN_lt
        have hsubp : 0 < p - 1 := sub_pos.mpr hp1
        have hpN : N < 2 * s * p := ((div_lt_iff₀ (by positivity)).mp hp_gt).trans_eq (mul_comm _ _)
        rw [show 2 * (p / (p - 1)) = 2 * p / (p - 1) by ring, div_lt_div_iff₀ hsubp hsubN]
        nlinarith
      obtain ⟨CS, hCS_pos, hCS⟩ := exists_eLpNorm_critExp_le_fracSeminormSq (E := E) hs hN_lt
      have hu_pq : MemLp (u.toFracSobolev.toLp : E → ℝ) (ENNReal.ofReal (p * (q - 2))) volume := by
        rw [div_mul_cancel₀ qstar hq2.ne', show ENNReal.ofReal qstar = critExpENN E s from
          (critExpENN_def E s).symm]
        exact memLp_critExp hs hN_lt u.toFracSobolev
      refine ⟨qstar, p, CS, two_lt_critExp hs hN_lt, hp1, hqconj_lt, hCS_pos,
        memLp_effectivePotential hq u hp1 hu_pq, fun v ↦ ?_⟩
      rw [show ENNReal.ofReal qstar = critExpENN E s from (critExpENN_def E s).symm]
      exact ⟨memLp_critExp hs hN_lt v, (hCS v).trans (by nlinarith [sq_nonneg ‖v.toLp‖])⟩
    · set p : ℝ := max 2 (2 / (q - 2))
      have hp_ge2 : 2 ≤ p := le_max_left _ _
      have hp1 : 1 < p := by linarith
      have hp_conj_le : 2 * (p / (p - 1)) < 6 := by
        have hdiv : p / (p - 1) ≤ 2 := (div_le_iff₀ (by linarith : 0 < p - 1)).mpr (by linarith)
        linarith
      have hpq_ge2 : 2 ≤ p * (q - 2) := (div_le_iff₀ hq2).mp (le_max_right _ _)
      have hu_pq : MemLp (u.toFracSobolev.toLp : E → ℝ) (ENNReal.ofReal (p * (q - 2))) volume :=
        memLp_of_finrank_le hN_eq.ge hpq_ge2 u.toFracSobolev
      obtain ⟨CS₀, hCS₀_pos, hCS₀⟩ := exists_eLpNorm_le_mul_norm_of_finrank_le (E := E) hN_eq.ge
        (show (2 : ℝ) ≤ 6 by norm_num)
      refine ⟨6, p, CS₀ ^ 2, by norm_num, hp1, hp_conj_le, by positivity,
        memLp_effectivePotential hq u hp1 hu_pq, fun v ↦ ?_⟩
      refine ⟨memLp_of_finrank_le hN_eq.ge (by norm_num) v, ?_⟩
      have hto : (eLpNorm v.toLp (ENNReal.ofReal 6) volume).toReal ≤ CS₀ * ‖v‖ := by
        have h := ENNReal.toReal_mono (ENNReal.mul_ne_top (by simp) (by simp)) (hCS₀ v)
        rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hCS₀_pos.le,
          ENNReal.toReal_ofReal (norm_nonneg v)] at h
      have hsq := pow_le_pow_left₀ ENNReal.toReal_nonneg hto 2
      rwa [mul_pow, RealFracSobolev.norm_sq_eq, add_comm] at hsq
  obtain ⟨qstar, p, CS, hqstar_gt2, hp1, hqconj_lt, hCS_pos, hc_lp, hsob⟩ := hex_sob
  set p' : ℝ := p / (p - 1)
  have hp'_gt1 : 1 < p' := (one_lt_div (sub_pos.mpr hp1)).mpr (by linarith)
  set qconj : ℝ := 2 * p'
  have hqconj_gt2 : 2 < qconj := by dsimp only [qconj]; linarith
  set C₀ : ℝ := (eLpNorm c (ENNReal.ofReal p) volume).toReal
  let w : E → ℝ := fun x ↦ max (u.toFracSobolev.toLp x) 0
  have hw_nn : 0 ≤ᵐ[volume] w := .of_forall fun _ ↦ le_max_right _ _
  have hw_lp2 : MemLp w 2 volume :=
    ((Lp.memLp u.toFracSobolev.toLp).posPart_sub le_rfl).ae_eq (.of_forall fun x ↦ by simp [w])
  refine memLp_top_of_moser_step (qstar := qstar) (q := qconj)
    (Cstep := 2 * CS * (C₀ + 2)) (d := 3) hqconj_gt2 hqconj_lt (by positivity) (by norm_num)
    hw_nn hw_lp2 fun α L hα hL ↦ ?_
  let g : E → ℝ := fun x ↦ max (w x) 0 * min (max (w x) 0) L ^ α
  have hg_eq : ∀ x, g x = max (u.toFracSobolev.toLp x) 0 *
      min (max (u.toFracSobolev.toLp x) 0) L ^ α := fun x ↦ by simp [g, w]
  have hg_nn : ∀ x, 0 ≤ g x := fun x ↦
    mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _)
  have hg_meas : AEStronglyMeasurable g volume := by
    have h1 : AEStronglyMeasurable (fun x : E ↦ max (w x) 0) volume :=
      (continuous_id.max continuous_const).comp_aestronglyMeasurable hw_lp2.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : E ↦ min (max (w x) 0) L) volume :=
      (continuous_id.min continuous_const).comp_aestronglyMeasurable h1
    exact h1.mul (h2.aemeasurable.pow_const α).aestronglyMeasurable
  have hg_lp2 : MemLp g 2 volume := by
    refine (hw_lp2.norm.const_mul (L ^ α)).mono hg_meas (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hg_nn x), Real.norm_of_nonneg (by positivity)]
    have hmin_le : min (max (w x) 0) L ^ α ≤ L ^ α :=
      Real.rpow_le_rpow (le_min (le_max_right _ _) hL.le) (min_le_right _ _) hα
    have hmax_le : max (w x) 0 ≤ ‖w x‖ :=
      max_le ((le_abs_self _).trans_eq (Real.norm_eq_abs _).symm) (norm_nonneg _)
    exact (mul_le_mul hmax_le hmin_le (Real.rpow_nonneg (le_min (le_max_right _ _) hL.le) _)
      (norm_nonneg _)).trans_eq (mul_comm _ _)
  obtain ⟨φ, ψ, hφ_nn, hφ_zero, hφ_le, huφ_le, hg_le_ψ, hψ_le_g, hsemi_le⟩ :=
    exists_moser_pair hs hs₁ u.toFracSobolev hα hL
  have hψ_lp2_le : ‖ψ.toLp‖ ^ 2 ≤ (2 * α + 1) * (eLpNorm g 2 volume).toReal ^ 2 := by
    have hmono : eLpNorm ψ.toLp 2 volume ≤
        ENNReal.ofReal (Real.sqrt (2 * α + 1)) * eLpNorm g 2 volume := by
      rw [← Real.eNorm_eq_ofReal (Real.sqrt_nonneg _), ← eLpNorm_const_smul (f := g)]
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable ψ.toLp) ?_
      filter_upwards [hψ_le_g] with x hx
      rw [Real.norm_eq_abs, Pi.smul_apply, smul_eq_mul, Real.norm_of_nonneg
        (mul_nonneg (Real.sqrt_nonneg _) (hg_nn x)), hg_eq]
      exact hx
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg_lp2.eLpNorm_lt_top.ne) hmono
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.sqrt_nonneg _), ← Lp.norm_def] at hto
    exact (pow_le_pow_left₀ (norm_nonneg _) hto 2).trans_eq
      (by rw [mul_pow, Real.sq_sqrt (by positivity)])
  have hψ_sob := hsob ψ
  have hg_mem_qstar : MemLp g (ENNReal.ofReal qstar) volume := by
    refine (hψ_sob.1.const_mul (α + 1)).mono hg_meas ?_
    filter_upwards [hg_le_ψ] with x hx
    rw [Real.norm_of_nonneg (hg_nn x), hg_eq]; exact hx.trans (le_abs_self _)
  have hg_mem_qconj : MemLp g (ENNReal.ofReal qconj) volume := by
    obtain ⟨hθ0, hθ1, _, hle_enn⟩ :=
      eLpNorm_interp_le (f := g) (μ := (volume : Measure E)) hqconj_gt2.le hqconj_lt.le hqstar_gt2
    rw [memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr (zero_lt_two.trans hqconj_gt2))]
    exact hle_enn.trans_lt (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg hθ0 hg_lp2.eLpNorm_lt_top.ne)
      (ENNReal.rpow_lt_top_of_nonneg (sub_nonneg.mpr hθ1) hg_mem_qstar.eLpNorm_lt_top.ne))
  obtain ⟨hcg2_int, hcg2_le⟩ := integral_mul_sq_le_holder hp1 hc_nn hc_lp hg_nn hg_meas hg_mem_qconj
  have hφ_harm_int : Integrable (fun x : E ↦ harmonicPot E x * (φ.toLp x) ^ 2) volume :=
    integrable_harmonicPot_of_ae_le_mul u hφ_le
  let φH : HarmonicFracSobolev E hs := ⟨φ, hφ_harm_int⟩
  have hweak := hu φH
  have hdir_le : u.toFracSobolev.fracDirichletForm φ ≤
      (2 * α + 1) * ∫ x : E, c x * (g x) ^ 2 := by
    have hpot_int : Integrable
        (fun x : E ↦ ‖x‖ ^ 2 * u.toFracSobolev.toLp x * φ.toLp x) volume := by
      have h1 : MemLp (fun x : E ↦ ‖x‖ * u.toFracSobolev.toLp x) 2 volume :=
        (memLp_two_iff_integrable_sq_norm (continuous_norm.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable u.toFracSobolev.toLp))).mpr
          (u.integrable_potential_sq.congr (.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply]; rw [harmonicPot_apply, norm_mul,
              Real.norm_of_nonneg (norm_nonneg x), Real.norm_eq_abs, mul_pow, sq_abs]))
      have h2 : MemLp (fun x : E ↦ ‖x‖ * φ.toLp x) 2 volume :=
        (memLp_two_iff_integrable_sq_norm (continuous_norm.aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable φ.toLp))).mpr
          (hφ_harm_int.congr (.of_forall fun x ↦ by
            dsimp only [Pi.mul_apply]; rw [harmonicPot_apply, norm_mul,
              Real.norm_of_nonneg (norm_nonneg x), Real.norm_eq_abs, mul_pow, sq_abs]))
      exact (h1.integrable_mul h2).congr (.of_forall fun x ↦ by dsimp only [Pi.mul_apply]; ring)
    have hl2_int : Integrable (fun x : E ↦ u.toFracSobolev.toLp x * φ.toLp x) volume :=
      (Lp.memLp u.toFracSobolev.toLp).integrable_mul (Lp.memLp φ.toLp)
    have hnl_int : Integrable
        (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * φ.toLp x)
        volume := by
      have hmeas_nl : AEStronglyMeasurable
          (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * φ.toLp x)
          volume :=
        (((Lp.aestronglyMeasurable u.toFracSobolev.toLp).norm.aemeasurable.pow_const
          (q - 2)).aestronglyMeasurable.mul
          (Lp.aestronglyMeasurable u.toFracSobolev.toLp)).mul (Lp.aestronglyMeasurable φ.toLp)
      have hu_q : MemLp (u.toFracSobolev.toLp : E → ℝ) (ENNReal.ofReal q) volume := by
        rcases lt_or_eq_of_le hN with hN_lt | hN_eq
        · exact memLp_of_le_critExp hs hN_lt hq.1.le (by
            rw [critExp_def]
            exact ((lt_div_iff₀ (sub_pos.mpr hN_lt)).mpr (by linarith [hq.2])).le) u.toFracSobolev
        · exact memLp_of_finrank_le hN_eq.ge hq.1.le u.toFracSobolev
      have hint_uq : Integrable (fun x : E ↦ |u.toFracSobolev.toLp x| ^ q) volume := by
        simpa [ENNReal.toReal_ofReal (zero_lt_two.trans hq.1).le] using
          hu_q.integrable_norm_rpow (ENNReal.ofReal_pos.mpr (zero_lt_two.trans hq.1)).ne'
            ENNReal.ofReal_ne_top
      refine (hint_uq.const_mul ((2 * α + 1) * L ^ (2 * α))).mono' hmeas_nl ?_
      filter_upwards [hφ_le] with x hx2
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      have hpow_q : |u.toFracSobolev.toLp x| ^ (q - 2) *
          (|u.toFracSobolev.toLp x| * |u.toFracSobolev.toLp x|) =
          |u.toFracSobolev.toLp x| ^ q := by
        rcases eq_or_lt_of_le (abs_nonneg (u.toFracSobolev.toLp x)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hq2.ne', Real.zero_rpow (zero_lt_two.trans hq.1).ne', zero_mul]
        · rw [← sq, ← Real.rpow_natCast, ← Real.rpow_add hpos, Nat.cast_ofNat, sub_add_cancel]
      exact (mul_le_mul_of_nonneg_left hx2 (by positivity)).trans_eq (by rw [← hpow_q]; ring)
    have hcomb_int : Integrable (fun x : E ↦
        ((lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
          |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x) * φ.toLp x) volume :=
      (((hl2_int.const_mul lam).sub hpot_int).add hnl_int).congr
        (.of_forall fun x ↦ by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have heq_dir : u.toFracSobolev.fracDirichletForm φ =
        ∫ x : E, ((lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
          |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x) * φ.toLp x := by
      have hinner : ⟪u.toFracSobolev.toLp, φ.toLp⟫_ℝ =
          ∫ x : E, u.toFracSobolev.toLp x * φ.toLp x := by
        rw [L2.inner_def]; exact integral_congr_ae (.of_forall fun _ ↦ by simp [mul_comm])
      rw [harmonicSchrodingerForm_eq] at hweak; dsimp only [φH] at hweak; rw [hinner] at hweak
      have hsub_int : Integrable (fun x : E ↦
          lam * (u.toFracSobolev.toLp x * φ.toLp x) -
            ‖x‖ ^ 2 * u.toFracSobolev.toLp x * φ.toLp x) volume :=
        (hl2_int.const_mul lam).sub hpot_int
      have h1 : u.toFracSobolev.fracDirichletForm φ =
          lam * (∫ x : E, u.toFracSobolev.toLp x * φ.toLp x) -
            (∫ x : E, ‖x‖ ^ 2 * u.toFracSobolev.toLp x * φ.toLp x) +
            ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x * φ.toLp x := by
        linarith
      rw [h1, ← integral_const_mul, ← integral_sub (hl2_int.const_mul lam) hpot_int,
        ← integral_add hsub_int hnl_int]
      exact integral_congr_ae (.of_forall fun x ↦ by ring)
    rw [heq_dir, ← integral_const_mul]
    refine integral_mono_ae hcomb_int (hcg2_int.const_mul (2 * α + 1)) ?_
    filter_upwards [hφ_nn, hφ_zero, huφ_le] with x hx_nn hx_z hx_uφ
    rcases le_or_gt (u.toFracSobolev.toLp x) 0 with hneg | hpos
    · rw [hx_z hneg, mul_zero]; positivity
    · have h1 : lam - ‖x‖ ^ 2 ≤ max (lam - ‖x‖ ^ 2) 0 := le_max_left _ _
      have hpos_prod : 0 ≤ u.toFracSobolev.toLp x * φ.toLp x := mul_nonneg hpos.le hx_nn
      have hrew : ((lam - ‖x‖ ^ 2) * u.toFracSobolev.toLp x +
          |u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x) * φ.toLp x =
          ((lam - ‖x‖ ^ 2) + |u.toFracSobolev.toLp x| ^ (q - 2)) *
            (u.toFracSobolev.toLp x * φ.toLp x) := by ring
      rw [hrew]
      have hpt1 : ((lam - ‖x‖ ^ 2) + |u.toFracSobolev.toLp x| ^ (q - 2)) *
          (u.toFracSobolev.toLp x * φ.toLp x) ≤ c x * (u.toFracSobolev.toLp x * φ.toLp x) := by
        dsimp only [c]; gcongr
      rw [← hg_eq x] at hx_uφ
      exact hpt1.trans ((mul_le_mul_of_nonneg_left hx_uφ (hc_nn x)).trans_eq (by ring))
  refine ⟨hg_mem_qstar, ?_⟩
  have hg_le_ψ_norm : (eLpNorm g (ENNReal.ofReal qstar) volume).toReal ^ 2 ≤
      (α + 1) ^ 2 * (eLpNorm ψ.toLp (ENNReal.ofReal qstar) volume).toReal ^ 2 := by
    have hmono : eLpNorm g (ENNReal.ofReal qstar) volume ≤
        ENNReal.ofReal (α + 1) * eLpNorm ψ.toLp (ENNReal.ofReal qstar) volume := by
      rw [← Real.eNorm_eq_ofReal (by linarith : 0 ≤ α + 1),
        ← eLpNorm_const_smul (f := (ψ.toLp : E → ℝ)) (α + 1)]
      refine eLpNorm_mono_ae hg_meas ?_
      filter_upwards [hg_le_ψ] with x hx
      rw [Real.norm_of_nonneg (hg_nn x), Pi.smul_apply, smul_eq_mul, hg_eq]
      exact hx.trans (le_abs_self _)
    have hto := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hψ_sob.1.eLpNorm_lt_top.ne) hmono
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith)] at hto
    exact (pow_le_pow_left₀ ENNReal.toReal_nonneg hto 2).trans_eq (mul_pow _ _ 2)
  have h2α_le : (α + 1) ^ 2 * (2 * α + 1) ≤ 2 * (α + 1) ^ 3 := by nlinarith [sq_nonneg (α + 1)]
  have hsemi_bd : ψ.fracSeminormSq ≤
      (2 * α + 1) * ((C₀ + 1) * (eLpNorm g (ENNReal.ofReal qconj) volume).toReal ^ 2) :=
    hsemi_le.trans (hdir_le.trans (mul_le_mul_of_nonneg_left hcg2_le (by positivity)))
  have hsum_bd : ‖ψ.toLp‖ ^ 2 + ψ.fracSeminormSq ≤
      (2 * α + 1) * (C₀ + 2) * ((eLpNorm g 2 volume).toReal ^ 2 +
        (eLpNorm g (ENNReal.ofReal qconj) volume).toReal ^ 2) := by
    have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg
    nlinarith [sq_nonneg (eLpNorm g 2 volume).toReal,
      sq_nonneg (eLpNorm g (ENNReal.ofReal qconj) volume).toReal]
  have hrpow3 : (α + 1) ^ (3 : ℝ) = (α + 1) ^ 3 := by exact_mod_cast Real.rpow_natCast _ 3
  rw [hrpow3]
  have hS_nn : 0 ≤ (eLpNorm g 2 volume).toReal ^ 2 +
      (eLpNorm g (ENNReal.ofReal qconj) volume).toReal ^ 2 := by positivity
  have h1 : (eLpNorm g (ENNReal.ofReal qstar) volume).toReal ^ 2 ≤
      ((α + 1) ^ 2 * (2 * α + 1)) * (CS * (C₀ + 2)) *
        ((eLpNorm g 2 volume).toReal ^ 2 +
          (eLpNorm g (ENNReal.ofReal qconj) volume).toReal ^ 2) :=
    (hg_le_ψ_norm.trans (mul_le_mul_of_nonneg_left
      (hψ_sob.2.trans (mul_le_mul_of_nonneg_left hsum_bd hCS_pos.le)) (sq_nonneg _))).trans_eq
      (by ring)
  have h2 : ((α + 1) ^ 2 * (2 * α + 1)) * (CS * (C₀ + 2)) ≤
      (2 * (α + 1) ^ 3) * (CS * (C₀ + 2)) := by
    have hC₀_nn : 0 ≤ C₀ := ENNReal.toReal_nonneg; gcongr
  exact (h1.trans (mul_le_mul_of_nonneg_right h2 hS_nn)).trans_eq (by ring)

/-- **Global `L^∞` Moser bootstrap for harmonic-potential fractional Schrödinger equations.**
For `0 < s ≤ 1` and Sobolev-subcritical `2 < q < 2^*_s`, every weak solution
`u : HarmonicFracSobolev E hs` of `(-Δ)^s u + ‖x‖² u - λ u = |u|^{q - 2} u` belongs to `L^∞(E)`. -/
theorem memLp_top_of_isHarmonicWeakSolution [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    MemLp (u.toFracSobolev.toLp : E → ℝ) ⊤ volume := by
  by_cases hN_lt : (Module.finrank ℝ E : ℝ) < 2 * s
  · set g := FractionalSobolev.toZeroAtInfty hN_lt u.toFracSobolev
    have hbd : ∀ᵐ x : E ∂volume, ‖u.toFracSobolev.toLp x‖ ≤ ‖g.toBCF‖ := by
      filter_upwards [FractionalSobolev.coe_ae_eq_toZeroAtInfty hN_lt u.toFracSobolev] with x hx
      rw [hx]; exact BoundedContinuousFunction.norm_coe_le_norm g.toBCF x
    exact memLp_top_of_bound (Lp.aestronglyMeasurable u.toFracSobolev.toLp) ‖g.toBCF‖ hbd
  · have hN_ge : 2 * s ≤ (Module.finrank ℝ E : ℝ) := not_lt.mp hN_lt
    have hpos := memLp_top_posPart_of_isHarmonicWeakSolution hs₁ hN_ge hq hu
    have hneg := memLp_top_posPart_of_isHarmonicWeakSolution hs₁ hN_ge hq
      (isHarmonicWeakSolution_neg hu)
    have hneg' : MemLp (fun x : E ↦ max (-u.toFracSobolev.toLp x) 0) ⊤ volume := by
      refine hneg.ae_eq ?_
      filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp] with x hx
      rw [InhomogFracSobolev.toFracSobolev_neg, RealFracSobolev.toLp_neg, hx, Pi.neg_apply]
    refine (hpos.sub hneg').ae_eq (.of_forall fun x ↦ ?_)
    dsimp only [Pi.sub_apply]
    rcases le_total (u.toFracSobolev.toLp x) 0 with h | h
    · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
    · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]

end MainTheorem

end PaperLib.RealFracSobolev
