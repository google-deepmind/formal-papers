module

public import PaperLib.Analysis.FractionalSobolev.HarmonicVariationalIFT

import Mathlib.Topology.Sequences
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Birman–Schwinger Resolvent Continuity and Morse-Index-`1` Stability

Building on `PaperLib.Analysis.FractionalSobolev.HarmonicVariationalIFT`, this module develops
purely under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):

1. **Birman–Schwinger fixed-point dictionary and `λ`-resolvent norm continuity**:
   `IsHarmonicSobolevSubcritical.mono_s`, `truncFixedPoint_iff_nonneg_weakSolution`,
   `harmonicToLpQCLM_injective`, `nemytskiiDerivCLM_trunc_eq_power_of_nonneg`,
   `ker_resolvent_deriv_trivial_of_nondegenerate`, `harmonicShiftedResolventLpQTotal`, and
   `continuousOn_harmonicShiftedResolventLpQTotal`.
2. **Closedness and openness of `HasHarmonicMorseIndexOne` across `(s, λ)`**:
   `hasHarmonicMorseIndexOne_iff_ortho`, `morseIndexOne_of_seq_tendsto`, and
   `eventually_morseIndexOne_of_tendsto`.

## Main declarations

* `TauCeti.RealFracSobolev.IsHarmonicSobolevSubcritical.mono_s`,
  `TauCeti.RealFracSobolev.truncFixedPoint_iff_nonneg_weakSolution`,
  `TauCeti.RealFracSobolev.harmonicToLpQCLM_injective`,
  `TauCeti.RealFracSobolev.harmonicShiftedResolventLpQTotal`,
  `TauCeti.RealFracSobolev.continuousOn_harmonicShiftedResolventLpQTotal`.
* `TauCeti.RealFracSobolev.hasHarmonicMorseIndexOne_iff_ortho`,
  `TauCeti.RealFracSobolev.morseIndexOne_of_seq_tendsto`,
  `TauCeti.RealFracSobolev.eventually_morseIndexOne_of_tendsto`.

## References

* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

/-! ### 1. Birman–Schwinger Fixed-Point Dictionary and `λ`-Resolvent Continuity -/

section ResolventDictionary

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Monotonicity of Sobolev subcriticality in `s`: if `s₀ ≤ s` and `q` is subcritical at `s₀`,
then `q` is subcritical at `s`. -/
theorem IsHarmonicSobolevSubcritical.mono_s {s₀ s q : ℝ} (hle : s₀ ≤ s)
    (hq : IsHarmonicSobolevSubcritical E s₀ q) :
    IsHarmonicSobolevSubcritical E s q := by
  refine ⟨hq.1, ?_⟩
  have hq0 : 0 < q := by linarith [hq.1]
  have hsub : (Module.finrank ℝ E : ℝ) - 2 * s ≤ (Module.finrank ℝ E : ℝ) - 2 * s₀ := by linarith
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsub hq0.le) hq.2

/-- Equivalence between nonzero fixed points of the truncated Birman–Schwinger operator
`w = A_{s,λ}(N_+(w))` in `L^q(E)` and nonzero a.e.-nonnegative weak solutions in
`HarmonicFracSobolev E hs` (`0 < s ≤ 1`, `λ < λ_{1,s}`). -/
theorem truncFixedPoint_iff_nonneg_weakSolution [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    (w ≠ 0 ∧ harmonicShiftedResolventLpQ hs hq hlam (nemytskiiTrunc hq.1 w) = w) ↔
      ∃ u : HarmonicFracSobolev E hs,
        u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
          IsHarmonicWeakSolution q lam u ∧ harmonicToLpQCLM hs hq.1.le hq.2 u = w := by
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let hB := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam
  let D := harmonicDualOfLpConj (E := E) hs hq
  constructor
  · rintro ⟨hw_ne, hfp⟩
    let u : HarmonicFracSobolev E hs := hB.solutionOfFunctional (D (nemytskiiTrunc hq.1 w))
    have hJu : J u = w := hfp
    have hu_ne : u ≠ 0 := fun h0 ↦ hw_ne (by rw [← hJu, h0, map_zero])
    have htrunc : ∀ v : HarmonicFracSobolev E hs,
        harmonicShiftedFormCLM hs lam u v =
          ∫ x : E, (max (u.toFracSobolev.toLp x) 0) ^ (q - 1) * v.toFracSobolev.toLp x := by
      intro v
      rw [hB.apply_solutionOfFunctional_eq, harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiMap_coeFn_ae (isSubcritNemytskiiKernel_trunc hq.1) w,
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u] with x h1 h2
      have h2' : w x = u.toFracSobolev.toLp x := by rw [← hJu]; exact h2
      change (nemytskiiTrunc hq.1 w : E → ℝ) x * v.toFracSobolev.toLp x = _
      rw [nemytskiiTrunc_def, h1, h2']
    obtain ⟨hnn, hweak⟩ := nonneg_ae_of_truncatedWeakSolution hs₁ hq.1 hlam htrunc
    exact ⟨u, hu_ne, hnn, hweak, hJu⟩
  · rintro ⟨u, hu_ne, hnn, hweak, rfl⟩
    have hJu_ne : J u ≠ 0 := fun h0 ↦ by
      have hpos := integral_abs_rpow_pos_of_ne_zero hq hu_ne
      rw [← norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 u] at hpos
      change 0 < ‖J u‖ ^ q at hpos
      rw [h0, norm_zero, Real.zero_rpow (by linarith [hq.1])] at hpos
      exact lt_irrefl 0 hpos
    refine ⟨hJu_ne, ?_⟩
    have hu_eq : u = hB.solutionOfFunctional (D (nemytskiiTrunc hq.1 (J u))) := by
      refine hB.eq_solutionOfFunctional fun v ↦ ?_
      rw [harmonicShiftedFormCLM_apply, hweak v, harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [hnn, nemytskiiMap_coeFn_ae (isSubcritNemytskiiKernel_trunc hq.1) (J u),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u] with x hx h1 h2
      have h2' : (J u) x = u.toFracSobolev.toLp x := h2
      change _ = (nemytskiiTrunc hq.1 (J u) : E → ℝ) x * v.toFracSobolev.toLp x
      rw [nemytskiiTrunc_def, h1, h2', max_eq_left hx, abs_of_nonneg hx]
      by_cases hx0 : u.toFracSobolev.toLp x = 0
      · simp [hx0, Real.zero_rpow (by linarith [hq.1] : q - 1 ≠ 0)]
      · have hp : 0 < u.toFracSobolev.toLp x := lt_of_le_of_ne hx (Ne.symm hx0)
        calc (u.toFracSobolev.toLp x) ^ (q - 2) * u.toFracSobolev.toLp x * v.toFracSobolev.toLp x
            = (u.toFracSobolev.toLp x) ^ (q - 2) * (u.toFracSobolev.toLp x) ^ (1 : ℝ) *
                v.toFracSobolev.toLp x := by rw [Real.rpow_one]
          _ = (u.toFracSobolev.toLp x) ^ (q - 1) * v.toFracSobolev.toLp x := by
                rw [← Real.rpow_add hp]; congr 2; ring
    change J (hB.solutionOfFunctional (D (nemytskiiTrunc hq.1 (J u)))) = J u
    rw [← hu_eq]

/-- Injectivity of `harmonicToLpQCLM` on `HarmonicFracSobolev E hs`. -/
theorem harmonicToLpQCLM_injective [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q) [Fact (1 ≤ ENNReal.ofReal q)] :
    Function.Injective (harmonicToLpQCLM (E := E) hs hq.1.le hq.2) := by
  intro u₁ u₂ heq
  by_contra hne
  have hsub : harmonicToLpQCLM hs hq.1.le hq.2 (u₁ - u₂) = 0 := by rw [map_sub, heq, sub_self]
  have hpos := integral_abs_rpow_pos_of_ne_zero hq (sub_ne_zero.mpr hne)
  rw [← norm_harmonicToLpQCLM_rpow_eq_integral hs hq.1.le hq.2 (u₁ - u₂), hsub, norm_zero,
    Real.zero_rpow (by linarith [hq.1])] at hpos
  exact lt_irrefl 0 hpos

/-- On a.e.-nonnegative `w ∈ L^q(E)`, the truncated and signed power Nemytskii derivatives agree. -/
theorem nemytskiiDerivCLM_trunc_eq_power_of_nonneg {q : ℝ} (hq : 2 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)} (hnn : ∀ᵐ x : E ∂volume, 0 ≤ w x) :
    nemytskiiDerivCLM (isSubcritNemytskiiKernel_trunc hq) w =
      nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq) w := by
  ext1 h
  refine Lp.ext ?_
  filter_upwards [nemytskiiDerivCLM_coeFn_ae (isSubcritNemytskiiKernel_trunc hq) w h,
    nemytskiiDerivCLM_coeFn_ae (isSubcritNemytskiiKernel_power hq) w h, hnn] with x h1 h2 hx
  rw [h1, h2, max_eq_left hx, abs_of_nonneg hx]

/-- `IsHarmonicNondegenerate` implies triviality of the linearized Birman–Schwinger fixed-point
kernel in `L^q(E)`. -/
theorem ker_resolvent_deriv_trivial_of_nondegenerate [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {u : HarmonicFracSobolev E hs} (hnn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x)
    (hnd : IsHarmonicNondegenerate q lam u) :
    ∀ h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E),
      harmonicShiftedResolventLpQ hs hq hlam
        (nemytskiiDerivCLM (isSubcritNemytskiiKernel_trunc hq.1)
          (harmonicToLpQCLM hs hq.1.le hq.2 u) h) = h → h = 0 := by
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let hB := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam
  let D := harmonicDualOfLpConj (E := E) hs hq
  have hnn_J : ∀ᵐ x : E ∂volume, 0 ≤ (J u) x := by
    filter_upwards [harmonicToLpQCLM_ae hs hq.1.le hq.2 u, hnn] with x hx1 hx2
    change 0 ≤ (harmonicToLpQCLM hs hq.1.le hq.2 u) x
    rwa [hx1]
  intro h hh
  change harmonicShiftedResolventLpQ hs hq hlam
    (nemytskiiDerivCLM (isSubcritNemytskiiKernel_trunc hq.1) (J u) h) = h at hh
  rw [nemytskiiDerivCLM_trunc_eq_power_of_nonneg hq.1 hnn_J] at hh
  let g := nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq.1) (J u) h
  let v : HarmonicFracSobolev E hs := hB.solutionOfFunctional (D g)
  have hJv : J v = h := hh
  have hv0 : v = 0 := hnd v fun φ ↦ by
    have hBφ : harmonicShiftedFormCLM hs lam v φ = ∫ x : E, g x * φ.toFracSobolev.toLp x := by
      rw [hB.apply_solutionOfFunctional_eq, harmonicDualOfLpConj_apply]
    have hg_int : (∫ x : E, g x * φ.toFracSobolev.toLp x) =
        (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          v.toFracSobolev.toLp x * φ.toFracSobolev.toLp x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiDerivCLM_coeFn_ae (isSubcritNemytskiiKernel_power hq.1) (J u) h,
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u, harmonicToLpQCLM_ae hs hq.1.le hq.2 v]
        with x hg hu_ae hv_ae
      have hu' : (J u) x = u.toFracSobolev.toLp x := hu_ae
      have hv' : h x = v.toFracSobolev.toLp x := by rw [← hJv]; exact hv_ae
      change g x * φ.toFracSobolev.toLp x = _
      rw [hg, hu', hv']; ring
    rw [harmonicLinearizedForm_def, ← harmonicShiftedFormCLM_apply, hBφ, hg_int, sub_self]
  rw [← hJv, hv0, map_zero]

/-- Total `λ`-indexed Birman–Schwinger resolvent on `L^{q'}(E) →L[ℝ] L^q(E)` at fixed `s > 0`
(returning `0` for `λ ≥ harmonicFirstEigenvalue E hs`). -/
def harmonicShiftedResolventLpQTotal [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] (lam : ℝ) :
    Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E) := by
  classical
  exact if hlam : lam < harmonicFirstEigenvalue E hs then
    harmonicShiftedResolventLpQ hs hq hlam
  else 0

theorem harmonicShiftedResolventLpQTotal_eq [Nontrivial E] {s q lam : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    harmonicShiftedResolventLpQTotal hs hq lam = harmonicShiftedResolventLpQ hs hq hlam := by
  unfold harmonicShiftedResolventLpQTotal
  simp only [hlam, ↓reduceDIte]

/-- **Norm continuity of `λ ↦ harmonicShiftedResolventLpQTotal hs hq λ` on `(-∞, λ_{1,s})`**:
proved constructively via the resolvent identity for `harmonicShiftedFormCLM hs λ`. -/
theorem continuousOn_harmonicShiftedResolventLpQTotal [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    ContinuousOn (harmonicShiftedResolventLpQTotal (E := E) hs hq)
      (Iio (harmonicFirstEigenvalue E hs)) := by
  set Λ := harmonicFirstEigenvalue E hs
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let D := harmonicDualOfLpConj (E := E) hs hq
  intro lam₀ (hlam₀ : lam₀ < Λ)
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam₀
  set Klip : ℝ := 2 * (‖J‖ + 1) * (‖D‖ + 1) / c₀ ^ 2
  have hKlip_pos : 0 < Klip := by positivity
  set δ : ℝ := min ((Λ - lam₀) / 2) (min (c₀ / 2) (ε / Klip))
  have hδ_pos : 0 < δ :=
    lt_min (half_pos (sub_pos.mpr hlam₀)) (lt_min (half_pos hc₀_pos) (div_pos hε hKlip_pos))
  refine ⟨δ, hδ_pos, fun {lam} hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist
  have hlam : lam < Λ := by
    have h1 : |lam - lam₀| < (Λ - lam₀) / 2 := lt_of_lt_of_le hdist (min_le_left _ _)
    linarith [(abs_lt.mp h1).2]
  have hdiff_c₀ : |lam - lam₀| ≤ c₀ / 2 :=
    (lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))).le
  rw [harmonicShiftedResolventLpQTotal_eq hs hq hlam,
    harmonicShiftedResolventLpQTotal_eq hs hq hlam₀, dist_eq_norm]
  have hop : ‖harmonicShiftedResolventLpQ hs hq hlam -
      harmonicShiftedResolventLpQ hs hq hlam₀‖ ≤ Klip * |lam - lam₀| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun g ↦ ?_
    let hB := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam
    let hB₀ := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam₀
    let u := hB.solutionOfFunctional (D g)
    let u₀ := hB₀.solutionOfFunctional (D g)
    have hu₀_norm : ‖u₀‖ ≤ (‖D‖ + 1) * ‖g‖ / c₀ := by
      have h1 : c₀ * ‖u₀‖ ^ 2 ≤ D g u₀ := by
        have hc := hc₀ u₀; rw [mul_assoc, ← sq] at hc
        exact hc.trans_eq (hB₀.apply_solutionOfFunctional_eq (D g) u₀)
      have h2 : D g u₀ ≤ (‖D‖ + 1) * ‖g‖ * ‖u₀‖ := by
        have ha : D g u₀ ≤ ‖D g‖ * ‖u₀‖ := (le_abs_self _).trans ((D g).le_opNorm u₀)
        have hb : ‖D g‖ ≤ (‖D‖ + 1) * ‖g‖ :=
          (D.le_opNorm g).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg g))
        exact ha.trans (mul_le_mul_of_nonneg_right hb (norm_nonneg u₀))
      rw [le_div_iff₀ hc₀_pos]
      by_cases hu0 : ‖u₀‖ = 0
      · rw [hu0, zero_mul]; positivity
      · have hp : 0 < ‖u₀‖ := lt_of_le_of_ne (norm_nonneg u₀) (Ne.symm hu0)
        nlinarith
    have hdiff_coercive : (c₀ / 2) * ‖u - u₀‖ ^ 2 ≤
        harmonicShiftedFormCLM hs lam (u - u₀) (u - u₀) := by
      have hc := hc₀ (u - u₀); rw [mul_assoc, ← sq] at hc
      rw [harmonicShiftedFormCLM_self] at hc ⊢
      have hm_le : harmonicMass (u - u₀) ≤ ‖u - u₀‖ ^ 2 := by
        rw [norm_sq_eq_schrodingerEnergy_add_mass]
        linarith [harmonicSchrodingerEnergy_nonneg (u - u₀)]
      have habs : (lam - lam₀) * harmonicMass (u - u₀) ≤ (c₀ / 2) * ‖u - u₀‖ ^ 2 :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (harmonicMass_nonneg _)).trans
          (mul_le_mul hdiff_c₀ hm_le (harmonicMass_nonneg _) (by positivity))
      linarith
    have hres_id : harmonicShiftedFormCLM hs lam (u - u₀) (u - u₀) =
        (lam - lam₀) * ⟪u₀.toFracSobolev.toLp, (u - u₀).toFracSobolev.toLp⟫_ℝ := by
      have hu_eq := hB.apply_solutionOfFunctional_eq (D g) (u - u₀)
      have hu₀_eq := hB₀.apply_solutionOfFunctional_eq (D g) (u - u₀)
      have hexp : harmonicShiftedFormCLM hs lam (u - u₀) (u - u₀) =
          harmonicShiftedFormCLM hs lam u (u - u₀) -
            harmonicShiftedFormCLM hs lam u₀ (u - u₀) := by
        simp only [map_sub, sub_apply]; ring
      rw [hexp, hu_eq, ← hu₀_eq, harmonicShiftedFormCLM_apply, harmonicShiftedFormCLM_apply]
      ring
    have hinner_le : (lam - lam₀) * ⟪u₀.toFracSobolev.toLp, (u - u₀).toFracSobolev.toLp⟫_ℝ ≤
        |lam - lam₀| * ‖u₀‖ * ‖u - u₀‖ := by
      have hcs : |⟪u₀.toFracSobolev.toLp, (u - u₀).toFracSobolev.toLp⟫_ℝ| ≤
          ‖u₀‖ * ‖u - u₀‖ := by
        refine (abs_real_inner_le_norm _ _).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (norm_nonneg _))
        · have h1 : ‖u₀.toFracSobolev.toLp‖ ^ 2 ≤ ‖u₀‖ ^ 2 := by
            rw [← harmonicMass_eq_norm_toLp_sq, norm_sq_eq_schrodingerEnergy_add_mass]
            linarith [harmonicSchrodingerEnergy_nonneg u₀]
          exact le_of_sq_le_sq h1 (norm_nonneg _)
        · have h1 : ‖(u - u₀).toFracSobolev.toLp‖ ^ 2 ≤ ‖u - u₀‖ ^ 2 := by
            rw [← harmonicMass_eq_norm_toLp_sq, norm_sq_eq_schrodingerEnergy_add_mass]
            linarith [harmonicSchrodingerEnergy_nonneg (u - u₀)]
          exact le_of_sq_le_sq h1 (norm_nonneg _)
      calc (lam - lam₀) * ⟪u₀.toFracSobolev.toLp, (u - u₀).toFracSobolev.toLp⟫_ℝ
          ≤ |(lam - lam₀) * ⟪u₀.toFracSobolev.toLp, (u - u₀).toFracSobolev.toLp⟫_ℝ| :=
            le_abs_self _
        _ = |lam - lam₀| * |⟪u₀.toFracSobolev.toLp, (u - u₀).toFracSobolev.toLp⟫_ℝ| := abs_mul _ _
        _ ≤ |lam - lam₀| * (‖u₀‖ * ‖u - u₀‖) :=
            mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        _ = |lam - lam₀| * ‖u₀‖ * ‖u - u₀‖ := by ring
    have hu_diff : ‖u - u₀‖ ≤ 2 * |lam - lam₀| * ‖u₀‖ / c₀ := by
      rw [le_div_iff₀ hc₀_pos]
      by_cases hd0 : ‖u - u₀‖ = 0
      · rw [hd0, zero_mul]; positivity
      · have hp : 0 < ‖u - u₀‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd0)
        have h1 : (c₀ / 2) * ‖u - u₀‖ ^ 2 ≤ |lam - lam₀| * ‖u₀‖ * ‖u - u₀‖ :=
          hdiff_coercive.trans (hres_id.le.trans hinner_le)
        nlinarith
    change ‖J u - J u₀‖ ≤ _
    rw [← map_sub]
    calc ‖J (u - u₀)‖ ≤ (‖J‖ + 1) * ‖u - u₀‖ :=
          (J.le_opNorm _).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
      _ ≤ (‖J‖ + 1) * (2 * |lam - lam₀| * ((‖D‖ + 1) * ‖g‖ / c₀) / c₀) := by
          refine mul_le_mul_of_nonneg_left (hu_diff.trans ?_) (by positivity)
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hu₀_norm (by positivity)) hc₀_pos.le
      _ = Klip * |lam - lam₀| * ‖g‖ := by dsimp only [Klip]; field_simp [hc₀_pos.ne']
  have hlt_ε : Klip * |lam - lam₀| < ε := by
    have h := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_right _ _))
    exact (lt_div_iff₀' hKlip_pos).mp h
  exact lt_of_le_of_lt hop hlt_ε

end ResolventDictionary

/-! ### 3. Closedness and Openness of `HasHarmonicMorseIndexOne` Across `(s, λ)` -/

section MorseIndexStability

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

private lemma integral_weight_linComb_sq [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    (u v w : HarmonicFracSobolev E hs) (a b : ℝ) :
    (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      ((a • v + b • w).toFracSobolev.toLp x) ^ 2) =
      a ^ 2 * (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2) +
      2 * a * b * (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        v.toFracSobolev.toLp x * w.toFracSobolev.toLp x) +
      b ^ 2 * (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (w.toFracSobolev.toLp x) ^ 2) := by
  let f1 (x : E) : ℝ := a ^ 2 * (|u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2)
  let f2 (x : E) : ℝ := 2 * a * b * (|u.toFracSobolev.toLp x| ^ (q - 2) *
    v.toFracSobolev.toLp x * w.toFracSobolev.toLp x)
  let f3 (x : E) : ℝ := b ^ 2 * (|u.toFracSobolev.toLp x| ^ (q - 2) * (w.toFracSobolev.toLp x) ^ 2)
  have h1 : Integrable f1 volume :=
    ((integrable_rpow_sub_two_mul_mul hq u v v).congr
      (.of_forall fun _ ↦ by dsimp only; ring)).const_mul (a ^ 2)
  have h2 : Integrable f2 volume :=
    (integrable_rpow_sub_two_mul_mul hq u v w).const_mul (2 * a * b)
  have h3 : Integrable f3 volume :=
    ((integrable_rpow_sub_two_mul_mul hq u w w).congr
      (.of_forall fun _ ↦ by dsimp only; ring)).const_mul (b ^ 2)
  have hae : (fun x : E ↦ |u.toFracSobolev.toLp x| ^ (q - 2) *
      ((a • v + b • w).toFracSobolev.toLp x) ^ 2) =ᵐ[volume]
      fun x : E ↦ (f1 x + f2 x) + f3 x := by
    filter_upwards [Lp.coeFn_add (a • v).toFracSobolev.toLp (b • w).toFracSobolev.toLp,
      Lp.coeFn_smul a v.toFracSobolev.toLp, Lp.coeFn_smul b w.toFracSobolev.toLp]
      with x hadd hsa hsb
    dsimp only [f1, f2, f3]
    rw [InhomogFracSobolev.toFracSobolev_add, RealFracSobolev.toLp_add, hadd, Pi.add_apply]
    change |u.toFracSobolev.toLp x| ^ (q - 2) *
      ((a • v.toFracSobolev).toLp x + (b • w.toFracSobolev).toLp x) ^ 2 = _
    rw [RealFracSobolev.toLp_smul, RealFracSobolev.toLp_smul, hsa, hsb,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  rw [integral_congr_ae hae,
    integral_add (show Integrable (fun x ↦ f1 x + f2 x) volume from h1.add h2) h3,
    integral_add h1 h2]
  dsimp only [f1, f2, f3]
  rw [integral_const_mul, integral_const_mul, integral_const_mul]

/-- **Orthogonal-complement characterization of `HasHarmonicMorseIndexOne`**: for any nonzero weak
solution `u` (`hq : IsHarmonicSobolevSubcritical E s q`), `HasHarmonicMorseIndexOne q lam u` holds
if and only if `harmonicLinearizedQuadForm q lam u` is nonnegative on
`{v | harmonicShiftedFormCLM hs lam u v = 0}`. -/
theorem hasHarmonicMorseIndexOne_iff_ortho [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu_ne : u ≠ 0) (hu : IsHarmonicWeakSolution q lam u) :
    HasHarmonicMorseIndexOne q lam u ↔
      ∀ v : HarmonicFracSobolev E hs,
        harmonicShiftedFormCLM hs lam u v = 0 → 0 ≤ harmonicLinearizedQuadForm q lam u v := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hQ_pos : 0 < ∫ x : E, |u.toFracSobolev.toLp x| ^ q :=
    integral_abs_rpow_pos_of_ne_zero hq hu_ne
  have hBuu : harmonicShiftedFormCLM hs lam u u = ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
    have hn := isHarmonicWeakSolution_implies_nehari hq0.ne' hu
    rw [harmonicShiftedFormCLM_self]; rw [harmonicNehariFunctional_def] at hn; linarith
  have hLuu : harmonicLinearizedQuadForm q lam u u =
      -(q - 2) * harmonicShiftedFormCLM hs lam u u := by
    have hsq : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (u.toFracSobolev.toLp x) ^ 2) =
        ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
      refine integral_congr_ae (.of_forall fun x ↦ ?_)
      by_cases hx : u.toFracSobolev.toLp x = 0
      · simp [hx, Real.zero_rpow hq0.ne']
      · calc |u.toFracSobolev.toLp x| ^ (q - 2) * (u.toFracSobolev.toLp x) ^ 2
            = |u.toFracSobolev.toLp x| ^ (q - 2) * |u.toFracSobolev.toLp x| ^ (2 : ℝ) := by
              rw [Real.rpow_two, sq_abs]
          _ = |u.toFracSobolev.toLp x| ^ q := by
              rw [← Real.rpow_add (abs_pos.mpr hx)]; congr 1; ring
    rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self, hsq, ← hBuu]; ring
  have hLuu_neg : harmonicLinearizedQuadForm q lam u u < 0 := by rw [hLuu, hBuu]; nlinarith
  constructor
  · rintro ⟨_, ℓ, _, hℓ⟩ v hBuv
    by_cases hℓv : ℓ v = 0
    · exact hℓ v hℓv
    · let a : ℝ := ℓ v
      let b : ℝ := -ℓ u
      have hker : ℓ (a • u + b • v) = 0 := by simp [a, b, map_add, map_smul, smul_eq_mul]; ring
      have hnn := hℓ (a • u + b • v) hker
      have hexp : harmonicLinearizedQuadForm q lam u (a • u + b • v) =
          a ^ 2 * harmonicLinearizedQuadForm q lam u u +
            b ^ 2 * harmonicLinearizedQuadForm q lam u v := by
        have hB_exp : harmonicShiftedFormCLM hs lam (a • u + b • v) (a • u + b • v) =
            a ^ 2 * harmonicShiftedFormCLM hs lam u u +
              b ^ 2 * harmonicShiftedFormCLM hs lam v v := by
          simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
            Pi.smul_apply, smul_eq_mul]
          rw [harmonicShiftedFormCLM_symm hs lam v u, hBuv]; ring
        have hint_uv : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
            u.toFracSobolev.toLp x * v.toFracSobolev.toLp x) = 0 := by
          rw [← hu v, ← harmonicShiftedFormCLM_apply, hBuv]
        rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self, hB_exp,
          integral_weight_linComb_sq hq u u v a b, hint_uv, mul_zero, add_zero,
          harmonicLinearizedQuadForm_def, harmonicLinearizedQuadForm_def,
          ← harmonicShiftedFormCLM_self,
          ← harmonicShiftedFormCLM_self]; ring
      rw [hexp] at hnn
      by_contra hneg
      push Not at hneg
      have ha2 : 0 < a ^ 2 := sq_pos_of_ne_zero hℓv
      have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
      nlinarith
  · intro hortho
    refine ⟨hLuu_neg, harmonicShiftedFormCLM hs lam u, ?_, hortho⟩
    intro h0
    have : harmonicShiftedFormCLM hs lam u u = 0 := by rw [h0]; rfl
    linarith

private lemma lintegral_lp_rpow_eq {p : ℝ} (hp : 0 < p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume : Measure E)) :
    ∫⁻ x : E, ENNReal.ofReal |w x| ^ p = ENNReal.ofReal (‖w‖ ^ p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have heq : eLpNorm w (ENNReal.ofReal p) volume ^ p =
      ∫⁻ x : E, ENNReal.ofReal |w x| ^ p := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable w), hp_to, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    exact lintegral_congr fun x ↦ by rw [Real.eNorm_eq_ofReal_abs]
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp.le (Lp.eLpNorm_ne_top w)), heq]

theorem integral_lp_conj_pair_bound {q : ℝ} (hq : 2 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (a : Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E))
    (b : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    Integrable (fun x : E ↦ a x * b x) volume ∧ |∫ x : E, a x * b x| ≤ ‖a‖ * ‖b‖ := by
  have hq0 : 0 < q := by linarith
  have hqm1 : 0 < q - 1 := by linarith
  let q' := conjPowerExp q
  have hq'_pos : 0 < q' := div_pos hq0 hqm1
  have hconj : Real.HolderConjugate q' q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hqm1).mpr (by linarith), ?_⟩
    dsimp only [q']; rw [conjPowerExp_def]; field_simp [hq0.ne', hqm1.ne']; ring
  let A0 : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |a x|
  let B0 : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |b x|
  have hl := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (f := A0) (g := B0)
    (Lp.aestronglyMeasurable a).norm.aemeasurable.ennreal_ofReal
    (Lp.aestronglyMeasurable b).norm.aemeasurable.ennreal_ofReal
  rw [lintegral_lp_rpow_eq hq'_pos a, lintegral_lp_rpow_eq hq0 b,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (norm_nonneg a), ← Real.rpow_mul (norm_nonneg b),
    mul_one_div_cancel hq'_pos.ne', mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one,
    ← ENNReal.ofReal_mul (norm_nonneg a)] at hl
  have hpeq : (∫⁻ x : E, ‖a x * b x‖ₑ) = ∫⁻ x : E, (A0 * B0) x :=
    lintegral_congr fun x ↦ by
      dsimp only [A0, B0, Pi.mul_apply]
      rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  have hint : Integrable (fun x : E ↦ a x * b x) volume :=
    ⟨(Lp.aestronglyMeasurable a).mul (Lp.aestronglyMeasurable b),
      by rw [hasFiniteIntegral_def, hpeq]; exact hl.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hint, ?_⟩
  calc |∫ x : E, a x * b x| = ‖∫ x : E, a x * b x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x : E, ‖a x * b x‖ := norm_integral_le_integral_norm _
    _ = (∫⁻ x : E, ‖a x * b x‖ₑ).toReal :=
        integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
    _ ≤ ‖a‖ * ‖b‖ := by
        rw [hpeq]
        exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (norm_nonneg a) (norm_nonneg b)) hl

theorem tendsto_integral_lp_pair {q : ℝ} (hq : 2 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {g : ℕ → Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E)}
    {g₀ : Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E)}
    {f : ℕ → Lp ℝ (ENNReal.ofReal q) (volume : Measure E)}
    {f₀ : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)}
    (hg : Tendsto g atTop (𝓝 g₀)) (hf : Tendsto f atTop (𝓝 f₀)) :
    Tendsto (fun n ↦ ∫ x : E, (g n) x * (f n) x) atTop (𝓝 (∫ x : E, g₀ x * f₀ x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupp : Tendsto (fun n ↦ ‖g n - g₀‖ * ‖f n‖ + ‖g₀‖ * ‖f n - f₀‖) atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hg).mul hf.norm
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hf).const_mul ‖g₀‖
    simpa using h1.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hupp
  rw [Real.norm_eq_abs,
    ← integral_sub (integral_lp_conj_pair_bound hq (g n) (f n)).1
      (integral_lp_conj_pair_bound hq g₀ f₀).1]
  let d1 := g n - g₀
  let d2 := f n - f₀
  have hsplit : (fun x : E ↦ (g n) x * (f n) x - g₀ x * f₀ x) =ᵐ[volume]
      fun x : E ↦ d1 x * (f n) x + g₀ x * d2 x := by
    filter_upwards [Lp.coeFn_sub (g n) g₀, Lp.coeFn_sub (f n) f₀] with x hx1 hx2
    dsimp only [d1, d2]; rw [hx1, hx2, Pi.sub_apply, Pi.sub_apply]; ring
  rw [integral_congr_ae hsplit,
    integral_add (integral_lp_conj_pair_bound hq d1 (f n)).1
      (integral_lp_conj_pair_bound hq g₀ d2).1]
  exact (abs_add_le _ _).trans (add_le_add (integral_lp_conj_pair_bound hq d1 (f n)).2
    (integral_lp_conj_pair_bound hq g₀ d2).2)

theorem tendsto_clm_apply_seq {X Y : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    [SeminormedAddCommGroup Y] [NormedSpace ℝ Y]
    {T : ℕ → X →L[ℝ] Y} {T₀ : X →L[ℝ] Y} {x : ℕ → X} {x₀ : X}
    (hT : Tendsto T atTop (𝓝 T₀)) (hx : Tendsto x atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ T n (x n)) atTop (𝓝 (T₀ x₀)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hupp : Tendsto (fun n ↦ ‖T n - T₀‖ * ‖x n‖ + ‖T₀‖ * ‖x n - x₀‖) atTop (𝓝 0) := by
    have h1 := (tendsto_iff_norm_sub_tendsto_zero.mp hT).mul hx.norm
    have h2 := (tendsto_iff_norm_sub_tendsto_zero.mp hx).const_mul ‖T₀‖
    simpa using h1.add h2
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hupp
  calc ‖T n (x n) - T₀ x₀‖ = ‖(T n - T₀) (x n) + T₀ (x n - x₀)‖ := by
        congr 1; simp only [FunLike.coe_sub, Pi.sub_apply, map_sub]; abel
    _ ≤ ‖(T n - T₀) (x n)‖ + ‖T₀ (x n - x₀)‖ := norm_add_le _ _
    _ ≤ ‖T n - T₀‖ * ‖x n‖ + ‖T₀‖ * ‖x n - x₀‖ :=
        add_le_add ((T n - T₀).le_opNorm _) (T₀.le_opNorm _)

theorem exists_pos_norm_bound_of_tendsto {X : Type*} [SeminormedAddCommGroup X]
    {u : ℕ → X} {u₀ : X} (h : Tendsto u atTop (𝓝 u₀)) :
    ∃ M : ℝ, 0 < M ∧ ∀ n, ‖u n‖ ≤ M := by
  have hfin (K : ℕ) : ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ n < K, ‖u n‖ ≤ M₀ := by
    induction K with
    | zero => exact ⟨1, zero_lt_one, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
    | succ k ih =>
      obtain ⟨M₀, hM₀, hk⟩ := ih
      refine ⟨max M₀ ‖u k‖, lt_of_lt_of_le hM₀ (le_max_left _ _), fun n hn ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact (hk n hlt).trans (le_max_left _ _)
      · exact le_max_right _ _
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp h 1 zero_lt_one
  obtain ⟨M₀, hM₀, hle₀⟩ := hfin N
  refine ⟨max M₀ (‖u₀‖ + 1), lt_of_lt_of_le hM₀ (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N
  · exact (hle₀ n hn).trans (le_max_left _ _)
  · have hd : ‖u n - u₀‖ < 1 := by simpa [dist_eq_norm] using hN n (not_lt.mp hn)
    have h1 : ‖u n‖ ≤ ‖u₀‖ + 1 := by linarith [norm_le_insert' (u n) u₀]
    exact h1.trans (le_max_right _ _)

/-- **Closedness of `HasHarmonicMorseIndexOne` across `(s_n, λ_n) → (s₀, λ₀)`**: if `A_n → A₀` in
operator norm and `w_n = J_{s_n} u_n → w₀ = J_{s₀} u₀` strongly in `L^q(E)` along a sequence of
nonzero weak solutions with Morse index `1`, then `u₀` also has Morse index `1`. -/
theorem morseIndexOne_of_seq_tendsto [Nontrivial E] {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {s_seq lam_seq : ℕ → ℝ} {hs_seq : ∀ n, 0 < s_seq n}
    (hq_seq : ∀ n, IsHarmonicSobolevSubcritical E (s_seq n) q)
    (hlam_seq : ∀ n, lam_seq n < harmonicFirstEigenvalue E (hs_seq n))
    {u_seq : ∀ n, HarmonicFracSobolev E (hs_seq n)}
    (hu_ne_seq : ∀ n, u_seq n ≠ 0)
    (hu_weak_seq : ∀ n, IsHarmonicWeakSolution q (lam_seq n) (u_seq n))
    (hmorse_seq : ∀ n, HasHarmonicMorseIndexOne q (lam_seq n) (u_seq n))
    {s₀ lam₀ : ℝ} {hs₀ : 0 < s₀} (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs₀)
    {u₀ : HarmonicFracSobolev E hs₀} (hu₀_ne : u₀ ≠ 0)
    (hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀)
    (hA_lim : Tendsto (fun n ↦ harmonicShiftedResolventLpQ (hs_seq n) (hq_seq n) (hlam_seq n))
      atTop (𝓝 (harmonicShiftedResolventLpQ hs₀ hq₀ hlam₀)))
    (hw_lim : Tendsto (fun n ↦ harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (u_seq n))
      atTop (𝓝 (harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₀))) :
    HasHarmonicMorseIndexOne q lam₀ u₀ := by
  rw [hasHarmonicMorseIndexOne_iff_ortho hq₀ hu₀_ne hu₀_weak]
  intro v₀ hv₀_orth
  by_contra hneg
  push Not at hneg
  let J₀ := harmonicToLpQCLM (E := E) hs₀ hq₀.1.le hq₀.2
  let D₀ := harmonicDualOfLpConj (E := E) hs₀ hq₀
  let hB₀ := isCoercive_harmonicShiftedFormCLM (E := E) hs₀ hlam₀
  let A₀ := harmonicShiftedResolventLpQ hs₀ hq₀ hlam₀
  let w₀ := J₀ u₀
  let Kpow := isSubcritNemytskiiKernel_power hq₀.1
  let g₀ := nemytskiiDerivCLM Kpow w₀ (J₀ v₀)
  let z₀ : HarmonicFracSobolev E hs₀ := hB₀.solutionOfFunctional (D₀ g₀)
  have hBz₀_apply : ∀ φ : HarmonicFracSobolev E hs₀,
      harmonicShiftedFormCLM hs₀ lam₀ z₀ φ =
        (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          v₀.toFracSobolev.toLp x * φ.toFracSobolev.toLp x := fun φ ↦ by
    rw [hB₀.apply_solutionOfFunctional_eq, harmonicDualOfLpConj_apply, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow w₀ (J₀ v₀),
      harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 u₀,
      harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 v₀] with x hg hu hv
    have hu' : w₀ x = u₀.toFracSobolev.toLp x := hu
    have hv' : (J₀ v₀) x = v₀.toFracSobolev.toLp x := hv
    change g₀ x * φ.toFracSobolev.toLp x = _
    rw [hg, hu', hv']; ring
  have hBz₀_u₀ : harmonicShiftedFormCLM hs₀ lam₀ z₀ u₀ = 0 := by
    rw [hBz₀_apply u₀]
    have h1 : (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        v₀.toFracSobolev.toLp x * u₀.toFracSobolev.toLp x) =
        harmonicShiftedFormCLM hs₀ lam₀ u₀ v₀ := by
      rw [harmonicShiftedFormCLM_apply, hu₀_weak v₀]
      exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
    rw [h1, hv₀_orth, mul_zero]
  set α : ℝ := harmonicShiftedFormCLM hs₀ lam₀ v₀ v₀
  set β : ℝ := harmonicShiftedFormCLM hs₀ lam₀ z₀ v₀
  set γ : ℝ := harmonicShiftedFormCLM hs₀ lam₀ z₀ z₀
  set δ : ℝ :=
    (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) * (z₀.toFracSobolev.toLp x) ^ 2
  have hα_nn : 0 ≤ α := hB₀.apply_self_nonneg v₀
  have hβ_eq : β = (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
      (v₀.toFracSobolev.toLp x) ^ 2 := by
    dsimp only [β]; rw [hBz₀_apply v₀]; congr 1
    exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
  have hα_lt_β : α < β := by
    rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self] at hneg
    linarith [hβ_eq]
  have hβ_pos : 0 < β := lt_of_le_of_lt hα_nn hα_lt_β
  have hβ_lt_γ : β < γ := by
    have hdiff_nn : 0 ≤ harmonicShiftedFormCLM hs₀ lam₀ (z₀ - v₀) (z₀ - v₀) :=
      hB₀.apply_self_nonneg (z₀ - v₀)
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply,
      harmonicShiftedFormCLM_symm hs₀ lam₀ v₀ z₀] at hdiff_nn
    linarith
  have hcs_quad : γ ^ 2 ≤ β * δ := by
    have hqm1 : 0 < q - 1 := by linarith [hq₀.1]
    have hγ_eq : γ = (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        v₀.toFracSobolev.toLp x * z₀.toFracSobolev.toLp x := hBz₀_apply z₀
    have hnn_int : 0 ≤ (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        ((γ • v₀ + (-β) • z₀).toFracSobolev.toLp x) ^ 2 :=
      mul_nonneg hqm1.le (integral_nonneg fun x ↦ by positivity)
    rw [integral_weight_linComb_sq hq₀ u₀ v₀ z₀ γ (-β)] at hnn_int
    have hexp : (q - 1) *
        (γ ^ 2 * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) * (v₀.toFracSobolev.toLp x) ^ 2) +
        2 * γ * (-β) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          v₀.toFracSobolev.toLp x * z₀.toFracSobolev.toLp x) +
        (-β) ^ 2 * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (z₀.toFracSobolev.toLp x) ^ 2)) =
        β * (β * δ - γ ^ 2) := by
      have h1 : (q - 1) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (v₀.toFracSobolev.toLp x) ^ 2) = β := hβ_eq.symm
      have h2 : (q - 1) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          v₀.toFracSobolev.toLp x * z₀.toFracSobolev.toLp x) = γ := hγ_eq.symm
      have h3 : (q - 1) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          (z₀.toFracSobolev.toLp x) ^ 2) = δ := rfl
      linear_combination γ ^ 2 * h1 + 2 * γ * (-β) * h2 + (-β) ^ 2 * h3
    rw [hexp] at hnn_int
    nlinarith
  have hLz₀_neg : γ - δ < 0 := by
    have hγ_pos : 0 < γ := lt_trans hβ_pos hβ_lt_γ
    nlinarith
  let w_seq (n : ℕ) := harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (u_seq n)
  let A_seq (n : ℕ) := harmonicShiftedResolventLpQ (hs_seq n) (hq_seq n) (hlam_seq n)
  let ζ_seq (n : ℕ) :=
    (isCoercive_harmonicShiftedFormCLM (hs_seq n) (hlam_seq n)).solutionOfFunctional
      (harmonicDualOfLpConj (hs_seq n) (hq_seq n) g₀)
  let Q_seq (n : ℕ) : ℝ := ‖w_seq n‖ ^ q
  let c_seq (n : ℕ) : ℝ := (∫ x : E, g₀ x * w_seq n x) / Q_seq n
  let η_seq (n : ℕ) := ζ_seq n - c_seq n • u_seq n
  have hQ₀_pos : 0 < ‖w₀‖ ^ q := by
    dsimp only [w₀, J₀]
    rw [norm_harmonicToLpQCLM_rpow_eq_integral hs₀ hq₀.1.le hq₀.2 u₀]
    exact integral_abs_rpow_pos_of_ne_zero hq₀ hu₀_ne
  have hQ_lim : Tendsto Q_seq atTop (𝓝 (‖w₀‖ ^ q)) :=
    ((Real.continuous_rpow_const (by linarith [hq₀.1] : 0 ≤ q)).tendsto ‖w₀‖).comp hw_lim.norm
  have hgw₀ : (∫ x : E, g₀ x * w₀ x) = 0 := by
    have h1 : harmonicDualOfLpConj hs₀ hq₀ g₀ u₀ = harmonicShiftedFormCLM hs₀ lam₀ z₀ u₀ :=
      (hB₀.apply_solutionOfFunctional_eq (D₀ g₀) u₀).symm
    rw [hBz₀_u₀, harmonicDualOfLpConj_apply] at h1
    rw [← h1]
    refine integral_congr_ae ?_
    filter_upwards [harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 u₀] with x hx
    exact congrArg (g₀ x * ·) hx
  have hc_lim : Tendsto c_seq atTop (𝓝 0) := by
    have hnum := tendsto_integral_lp_pair hq₀.1 (tendsto_const_nhds (x := g₀)) hw_lim
    rw [hgw₀] at hnum
    have hdiv := hnum.div hQ_lim hQ₀_pos.ne'
    rw [zero_div] at hdiv
    exact hdiv
  have hAg_lim : Tendsto (fun n ↦ A_seq n g₀) atTop (𝓝 (A₀ g₀)) :=
    tendsto_clm_apply_seq hA_lim tendsto_const_nhds
  have hJη_eq : ∀ n,
      harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n) =
        A_seq n g₀ - c_seq n • w_seq n := fun n ↦ by
    dsimp only [η_seq]; rw [map_sub, map_smul]; rfl
  have hJη_lim : Tendsto
      (fun n ↦ harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n))
      atTop (𝓝 (A₀ g₀)) := by
    simp_rw [hJη_eq]
    simpa [zero_smul, sub_zero] using hAg_lim.sub (hc_lim.smul hw_lim)
  have hBη_orth : ∀ n, harmonicShiftedFormCLM (hs_seq n) (lam_seq n) (u_seq n) (η_seq n) = 0 := by
    intro n
    have hBuu_n : harmonicShiftedFormCLM (hs_seq n) (lam_seq n) (u_seq n) (u_seq n) = Q_seq n := by
      have hn := isHarmonicWeakSolution_implies_nehari (by linarith [hq₀.1] : q ≠ 0) (hu_weak_seq n)
      rw [harmonicShiftedFormCLM_self]; rw [harmonicNehariFunctional_def] at hn
      dsimp only [Q_seq, w_seq]; rw [norm_harmonicToLpQCLM_rpow_eq_integral]; linarith
    have hBuζ_n : harmonicShiftedFormCLM (hs_seq n) (lam_seq n) (u_seq n) (ζ_seq n) =
        ∫ x : E, g₀ x * w_seq n x := by
      rw [harmonicShiftedFormCLM_symm]
      rw [(isCoercive_harmonicShiftedFormCLM (hs_seq n) (hlam_seq n)).apply_solutionOfFunctional_eq,
        harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [harmonicToLpQCLM_ae (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (u_seq n)]
        with x hx
      exact congrArg (g₀ x * ·) hx.symm
    have hQn_pos : 0 < Q_seq n := by
      dsimp only [Q_seq, w_seq]; rw [norm_harmonicToLpQCLM_rpow_eq_integral]
      exact integral_abs_rpow_pos_of_ne_zero (hq_seq n) (hu_ne_seq n)
    dsimp only [η_seq, c_seq]
    simp only [map_sub, map_smul, smul_eq_mul, hBuζ_n, hBuu_n, div_mul_cancel₀ _ hQn_pos.ne',
      sub_self]
  have hLη_nn : ∀ n, 0 ≤ harmonicLinearizedQuadForm q (lam_seq n) (u_seq n) (η_seq n) := fun n ↦
    (hasHarmonicMorseIndexOne_iff_ortho (hq_seq n) (hu_ne_seq n) (hu_weak_seq n)).mp
      (hmorse_seq n) (η_seq n) (hBη_orth n)
  have hBη_eq : ∀ n, harmonicShiftedFormCLM (hs_seq n) (lam_seq n) (η_seq n) (η_seq n) =
      (∫ x : E, g₀ x * (A_seq n g₀) x) - (c_seq n) ^ 2 * Q_seq n := fun n ↦ by
    have hBuu_n : harmonicShiftedFormCLM (hs_seq n) (lam_seq n) (u_seq n) (u_seq n) = Q_seq n := by
      have hn := isHarmonicWeakSolution_implies_nehari (by linarith [hq₀.1] : q ≠ 0) (hu_weak_seq n)
      rw [harmonicShiftedFormCLM_self]; rw [harmonicNehariFunctional_def] at hn
      dsimp only [Q_seq, w_seq]; rw [norm_harmonicToLpQCLM_rpow_eq_integral]; linarith
    have hBζζ_n : harmonicShiftedFormCLM (hs_seq n) (lam_seq n) (ζ_seq n) (ζ_seq n) =
        ∫ x : E, g₀ x * (A_seq n g₀) x := by
      rw [(isCoercive_harmonicShiftedFormCLM (hs_seq n) (hlam_seq n)).apply_solutionOfFunctional_eq,
        harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [harmonicToLpQCLM_ae (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (ζ_seq n)]
        with x hx
      exact congrArg (g₀ x * ·) hx.symm
    have horth := hBη_orth n
    have hζ_split : ζ_seq n = η_seq n + c_seq n • u_seq n := by dsimp only [η_seq]; abel
    conv_lhs at hBζζ_n => rw [hζ_split]
    simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, harmonicShiftedFormCLM_symm (hs_seq n) (lam_seq n) (η_seq n) (u_seq n),
      horth, mul_zero, zero_add, add_zero, hBuu_n] at hBζζ_n
    linarith
  have hγ_int : γ = ∫ x : E, g₀ x * (A₀ g₀) x := by
    dsimp only [γ]
    rw [hB₀.apply_solutionOfFunctional_eq, harmonicDualOfLpConj_apply]
    refine integral_congr_ae ?_
    filter_upwards [harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 z₀] with x hx
    exact congrArg (g₀ x * ·) hx.symm
  have hδ_int : δ = ∫ x : E, (nemytskiiDerivCLM Kpow w₀ (A₀ g₀)) x * (A₀ g₀) x := by
    dsimp only [δ]
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow w₀ (A₀ g₀),
      harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 u₀,
      harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 z₀] with x hd hu hz
    have hu' : w₀ x = u₀.toFracSobolev.toLp x := hu
    have hz' : (A₀ g₀) x = z₀.toFracSobolev.toLp x := hz
    rw [hd, hu', hz']; ring
  have hDN_lim : Tendsto (fun n ↦ nemytskiiDerivCLM Kpow (w_seq n)
      (harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n)))
      atTop (𝓝 (nemytskiiDerivCLM Kpow w₀ (A₀ g₀))) :=
    tendsto_clm_apply_seq (((continuous_nemytskiiDerivCLM (E := E) Kpow).tendsto w₀).comp hw_lim)
      hJη_lim
  have hLη_eq : ∀ n, harmonicLinearizedQuadForm q (lam_seq n) (u_seq n) (η_seq n) =
      ((∫ x : E, g₀ x * (A_seq n g₀) x) - (c_seq n) ^ 2 * Q_seq n) -
        ∫ x : E, (nemytskiiDerivCLM Kpow (w_seq n)
          (harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n))) x *
          (harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n)) x := fun n ↦ by
    rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self, hBη_eq n]
    congr 1
    rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow (w_seq n)
        (harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n)),
      harmonicToLpQCLM_ae (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (u_seq n),
      harmonicToLpQCLM_ae (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (η_seq n)] with x hd hu hη
    have hu' : w_seq n x = (u_seq n).toFracSobolev.toLp x := hu
    rw [hd, hu', hη]; ring
  have hLη_lim : Tendsto (fun n ↦ harmonicLinearizedQuadForm q (lam_seq n) (u_seq n) (η_seq n))
      atTop (𝓝 (γ - δ)) := by
    simp_rw [hLη_eq]
    have h1 := (tendsto_integral_lp_pair hq₀.1 (tendsto_const_nhds (x := g₀)) hAg_lim).sub
      ((hc_lim.pow 2).mul hQ_lim)
    simp only [zero_pow (by norm_num : 2 ≠ 0), zero_mul, sub_zero, ← hγ_int] at h1
    have h2 := tendsto_integral_lp_pair hq₀.1 hDN_lim hJη_lim
    rw [← hδ_int] at h2
    exact h1.sub h2
  have hge0 : 0 ≤ γ - δ := ge_of_tendsto hLη_lim (.of_forall hLη_nn)
  linarith

private lemma exists_eigenpair_of_not_morseIndexOne [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {u : HarmonicFracSobolev E hs} (hu_ne : u ≠ 0) (hu : IsHarmonicWeakSolution q lam u)
    (hnot : ¬ HasHarmonicMorseIndexOne q lam u) :
    ∃ (h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) (μ : ℝ),
      ‖h‖ = 1 ∧ 1 < μ ∧
      (∫ x : E, nemytskiiPower hq.1 (harmonicToLpQCLM hs hq.1.le hq.2 u) x * h x) = 0 ∧
      harmonicShiftedResolventLpQ hs hq hlam
        (nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq.1)
          (harmonicToLpQCLM hs hq.1.le hq.2 u) h) = μ • h := by
  rw [hasHarmonicMorseIndexOne_iff_ortho hq hu_ne hu] at hnot
  push Not at hnot
  obtain ⟨v₀, hv₀_orth, hv₀_neg⟩ := hnot
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  let D := harmonicDualOfLpConj (E := E) hs hq
  let hB := isCoercive_harmonicShiftedFormCLM (E := E) hs hlam
  have hB_copy := hB
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := hB_copy
  let B := harmonicShiftedFormCLM (E := E) hs lam
  let Kpow := isSubcritNemytskiiKernel_power hq.1
  let w := J u
  let Q (v : HarmonicFracSobolev E hs) : ℝ :=
    (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) * (v.toFracSobolev.toLp x) ^ 2
  have hQ_eq_pair : ∀ v, Q v = ∫ x : E, nemytskiiDerivCLM Kpow w (J v) x * (J v) x := fun v ↦ by
    dsimp only [Q]; rw [← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow w (J v),
      harmonicToLpQCLM_ae hs hq.1.le hq.2 u, harmonicToLpQCLM_ae hs hq.1.le hq.2 v]
      with x hd hu_ae hv_ae
    have hu' : w x = u.toFracSobolev.toLp x := hu_ae
    have hv' : (J v) x = v.toFracSobolev.toLp x := hv_ae
    rw [hd, hu', hv']; ring
  have hQ_smul : ∀ (a : ℝ) (v : HarmonicFracSobolev E hs), Q (a • v) = a ^ 2 * Q v := fun a v ↦ by
    have h := integral_weight_linComb_sq hq u v 0 a 0
    simp only [zero_smul, add_zero, mul_zero, zero_pow (by norm_num : 2 ≠ 0)] at h
    dsimp only [Q]; rw [h]; ring
  have hQ_le : ∀ v, Q v ≤ ‖nemytskiiDerivCLM Kpow w‖ * ‖J‖ ^ 2 / c₀ * B v v := fun v ↦ by
    have h1 : Q v ≤ ‖nemytskiiDerivCLM Kpow w‖ * ‖J v‖ ^ 2 := by
      rw [hQ_eq_pair v]
      have hb := (integral_lp_conj_pair_bound hq.1 (nemytskiiDerivCLM Kpow w (J v)) (J v)).2
      exact (le_abs_self _).trans (hb.trans (by
        have hc := (nemytskiiDerivCLM Kpow w).le_opNorm (J v)
        nlinarith [norm_nonneg (J v)]))
    have h2 : ‖J v‖ ^ 2 ≤ ‖J‖ ^ 2 * ‖v‖ ^ 2 := by
      have hj := J.le_opNorm v
      nlinarith [norm_nonneg (J v), norm_nonneg v, norm_nonneg J]
    have h3 : ‖v‖ ^ 2 ≤ B v v / c₀ := by
      have hc := hc₀ v; rw [mul_assoc, ← sq] at hc
      exact (le_div_iff₀' hc₀_pos).mpr hc
    calc Q v ≤ ‖nemytskiiDerivCLM Kpow w‖ * (‖J‖ ^ 2 * (B v v / c₀)) :=
          h1.trans (mul_le_mul_of_nonneg_left
            (h2.trans (mul_le_mul_of_nonneg_left h3 (sq_nonneg _))) (norm_nonneg _))
      _ = ‖nemytskiiDerivCLM Kpow w‖ * ‖J‖ ^ 2 / c₀ * B v v := by ring
  have hv₀_B_pos : 0 < B v₀ v₀ := by
    have h1 : B v₀ v₀ < Q v₀ := by
      rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self] at hv₀_neg
      dsimp only [B, Q] at hv₀_neg ⊢; linarith
    have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
      rw [h0] at h1
      have hQ0 : Q 0 = 0 := by simpa using hQ_smul 0 v₀
      have hB0 : B 0 0 = 0 := by simp [B]
      linarith
    have hc := hc₀ v₀; rw [mul_assoc, ← sq] at hc
    exact lt_of_lt_of_le (mul_pos hc₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne))) hc
  let y₀ : HarmonicFracSobolev E hs := (Real.sqrt (B v₀ v₀))⁻¹ • v₀
  have hy₀_orth : B u y₀ = 0 := by
    dsimp only [y₀, B]; rw [map_smul, smul_eq_mul, hv₀_orth, mul_zero]
  have hy₀_B : B y₀ y₀ = 1 := by
    dsimp only [y₀, B]
    simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    have hsq : (Real.sqrt (B v₀ v₀))⁻¹ * ((Real.sqrt (B v₀ v₀))⁻¹ * B v₀ v₀) =
        ((Real.sqrt (B v₀ v₀)) ^ 2)⁻¹ * B v₀ v₀ := by ring
    rw [hsq, Real.sq_sqrt hv₀_B_pos.le, inv_mul_cancel₀ hv₀_B_pos.ne']
  have hy₀_Q : 1 < Q y₀ := by
    have hQv₀ : B v₀ v₀ < Q v₀ := by
      rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self] at hv₀_neg
      dsimp only [B, Q] at hv₀_neg ⊢; linarith
    rw [hQ_smul, inv_pow, Real.sq_sqrt hv₀_B_pos.le, inv_mul_eq_div, one_lt_div hv₀_B_pos]
    exact hQv₀
  set S : Set ℝ := {r : ℝ | ∃ v : HarmonicFracSobolev E hs, B u v = 0 ∧ B v v ≤ 1 ∧ r = Q v}
  have hS_ne : S.Nonempty := ⟨Q y₀, y₀, hy₀_orth, hy₀_B.le, rfl⟩
  have hS_bdd : BddAbove S := ⟨‖nemytskiiDerivCLM Kpow w‖ * ‖J‖ ^ 2 / c₀, by
    rintro _ ⟨v, _, hvB, rfl⟩
    calc Q v ≤ (‖nemytskiiDerivCLM Kpow w‖ * ‖J‖ ^ 2 / c₀) * B v v := hQ_le v
      _ ≤ (‖nemytskiiDerivCLM Kpow w‖ * ‖J‖ ^ 2 / c₀) * 1 :=
          mul_le_mul_of_nonneg_left hvB (by positivity)
      _ = ‖nemytskiiDerivCLM Kpow w‖ * ‖J‖ ^ 2 / c₀ := mul_one _⟩
  set μ := sSup S
  have hμ_gt1 : 1 < μ := lt_of_lt_of_le hy₀_Q (le_csSup hS_bdd ⟨y₀, hy₀_orth, hy₀_B.le, rfl⟩)
  have hseq : ∀ n : ℕ, ∃ v : HarmonicFracSobolev E hs,
      B u v = 0 ∧ B v v ≤ 1 ∧ μ - 1 / ((n : ℝ) + 1) < Q v := fun n ↦ by
    have hlt : μ - 1 / ((n : ℝ) + 1) < μ := sub_lt_self μ (by positivity)
    obtain ⟨r, ⟨v, horth, hBv, rfl⟩, hr⟩ := (lt_csSup_iff hS_bdd hS_ne).mp hlt
    exact ⟨v, horth, hBv, hr⟩
  choose vn hvn_orth hvn_B hvn_Q using hseq
  have hvn_norm : ∃ M : ℝ, ∀ n, ‖vn n‖ ≤ M := ⟨Real.sqrt (1 / c₀), fun n ↦ by
    have hc := hc₀ (vn n); rw [mul_assoc, ← sq] at hc
    have hsq : ‖vn n‖ ^ 2 ≤ (Real.sqrt (1 / c₀)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity)]
      exact (le_div_iff₀' hc₀_pos).mpr (hc.trans (hvn_B n))
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)⟩
  obtain ⟨v_star, ψ₁, hψ₁, hw_vn⟩ := InhomogFracSobolev.exists_weak_tendsto_subseq hvn_norm
  obtain ⟨Mnorm, hMnorm⟩ := hvn_norm
  obtain ⟨Kset, hKset, hKsub⟩ :=
    (isCompactOperator_harmonicToLpQCLM (E := E) hs hq.1.le hq.2).image_closedBall_subset_compact
      Mnorm
  obtain ⟨f_star, _, ψ₂, hψ₂, hf_lim⟩ := hKset.tendsto_subseq fun k ↦
    hKsub ⟨vn (ψ₁ k), mem_closedBall_zero_iff.mpr (hMnorm (ψ₁ k)), rfl⟩
  let φ := ψ₁ ∘ ψ₂
  have hφ_mono : StrictMono φ := hψ₁.comp hψ₂
  have hw_φ : Tendsto (fun m ↦ toWeakSpace ℝ _ (vn (φ m))) atTop
      (𝓝 (toWeakSpace ℝ _ v_star)) := hw_vn.comp hψ₂.tendsto_atTop
  have hJv_eq_f : J v_star = f_star := by
    let d := J v_star - f_star
    let gd := nemytskiiPower hq.1 d
    have hlim_weak : Tendsto (fun m ↦ D gd (vn (φ m))) atTop (𝓝 (D gd v_star)) :=
      (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_φ) (D gd)
    have hD_eq : ∀ y : HarmonicFracSobolev E hs, D gd y = ∫ x : E, gd x * (J y) x := fun y ↦ by
      rw [harmonicDualOfLpConj_apply]
      refine integral_congr_ae ?_
      filter_upwards [harmonicToLpQCLM_ae hs hq.1.le hq.2 y] with x hx
      exact congrArg (gd x * ·) hx.symm
    have hlim_strong : Tendsto (fun m ↦ D gd (vn (φ m))) atTop (𝓝 (∫ x : E, gd x * f_star x)) := by
      simp_rw [hD_eq]
      exact tendsto_integral_lp_pair hq.1 tendsto_const_nhds hf_lim
    have heq := tendsto_nhds_unique hlim_weak hlim_strong
    rw [hD_eq] at heq
    have hsub_int : (∫ x : E, gd x * d x) = 0 := by
      rw [← sub_eq_zero] at heq
      rw [← heq, ← integral_sub (integral_lp_conj_pair_bound hq.1 gd (J v_star)).1
        (integral_lp_conj_pair_bound hq.1 gd f_star).1]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (J v_star) f_star] with x hx
      dsimp only [d]; rw [hx, Pi.sub_apply, mul_sub]
    have hnorm_q : ‖d‖ ^ q = ∫ x : E, gd x * d x := by
      have hp0 : 0 < q := by linarith [hq.1]
      have h1 := lintegral_lp_rpow_eq hp0 d
      have hint_d : Integrable (fun x : E ↦ |d x| ^ q) volume := by
        refine (integral_lp_conj_pair_bound hq.1 gd d).1.congr ?_
        filter_upwards [nemytskiiMap_coeFn_ae Kpow d] with x hn
        dsimp only [gd]; rw [nemytskiiPower_def, hn]
        by_cases hx0 : d x = 0
        · simp [hx0, Real.zero_rpow hp0.ne']
        · calc |d x| ^ (q - 2) * d x * d x = |d x| ^ (q - 2) * |d x| ^ (2 : ℝ) := by
                rw [Real.rpow_two, sq_abs]; ring
            _ = |d x| ^ q := by rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
      have heq_int : (∫ x : E, gd x * d x) = ∫ x : E, |d x| ^ q := by
        refine integral_congr_ae ?_
        filter_upwards [nemytskiiMap_coeFn_ae Kpow d] with x hn
        dsimp only [gd]; rw [nemytskiiPower_def, hn]
        by_cases hx0 : d x = 0
        · simp [hx0, Real.zero_rpow hp0.ne']
        · calc |d x| ^ (q - 2) * d x * d x = |d x| ^ (q - 2) * |d x| ^ (2 : ℝ) := by
                rw [Real.rpow_two, sq_abs]; ring
            _ = |d x| ^ q := by rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
      rw [heq_int, ← ENNReal.toReal_ofReal (Real.rpow_nonneg (norm_nonneg d) q), ← h1,
        integral_eq_lintegral_of_nonneg_ae (.of_forall fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hint_d.aestronglyMeasurable]
      congr 1
      exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le
    rw [hsub_int] at hnorm_q
    have hd0 : ‖d‖ = 0 := by
      by_contra hne0
      exact (Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg d) (Ne.symm hne0)) q).ne' hnorm_q
    exact sub_eq_zero.mp (norm_eq_zero.mp hd0)
  subst hJv_eq_f
  have hv_star_orth : B u v_star = 0 := by
    have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_φ) (B u)
    exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun m ↦ (hvn_orth (φ m)).symm)
  have hv_star_B : B v_star v_star ≤ 1 := by
    have hlim := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hw_φ) (B v_star)
    have hineq : ∀ m, 2 * B v_star (vn (φ m)) - B v_star v_star ≤ 1 := fun m ↦ by
      have hnn := hB.apply_self_nonneg (vn (φ m) - v_star)
      simp only [B, map_sub, FunLike.coe_sub, Pi.sub_apply,
        harmonicShiftedFormCLM_symm hs lam (vn (φ m)) v_star] at hnn ⊢
      linarith [hvn_B (φ m)]
    have hlim2 : Tendsto (fun m ↦ 2 * B v_star (vn (φ m)) - B v_star v_star) atTop
        (𝓝 (2 * B v_star v_star - B v_star v_star)) :=
      (hlim.const_mul 2).sub tendsto_const_nhds
    linarith [le_of_tendsto hlim2 (.of_forall hineq)]
  have hQv_star : Q v_star = μ := by
    have hQ_lim : Tendsto (fun m ↦ Q (vn (φ m))) atTop (𝓝 (Q v_star)) := by
      simp_rw [hQ_eq_pair]
      exact tendsto_integral_lp_pair hq.1
        (((nemytskiiDerivCLM Kpow w).continuous.tendsto (J v_star)).comp hf_lim) hf_lim
    have hQ_sq : Tendsto (fun m ↦ Q (vn (φ m))) atTop (𝓝 μ) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
        (fun m ↦ (hvn_Q (φ m)).le)
        (fun m ↦ le_csSup hS_bdd ⟨vn (φ m), hvn_orth (φ m), hvn_B (φ m), rfl⟩)
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      simpa using tendsto_const_nhds.sub h1
    exact tendsto_nhds_unique hQ_lim hQ_sq
  have hv_star_B_eq : B v_star v_star = 1 := by
    by_contra hne1
    have hlt1 : B v_star v_star < 1 := lt_of_le_of_ne hv_star_B hne1
    have hposB : 0 < B v_star v_star := by
      have hQpos : 0 < Q v_star := by linarith [hQv_star, hμ_gt1]
      by_contra hle0
      have hB0 : B v_star v_star = 0 := le_antisymm (not_lt.mp hle0) (hB.apply_self_nonneg _)
      have hle := hQ_le v_star; rw [hB0, mul_zero] at hle; linarith
    let z := (Real.sqrt (B v_star v_star))⁻¹ • v_star
    have hz_orth : B u z = 0 := by
      dsimp only [z, B]; rw [map_smul, smul_eq_mul, hv_star_orth, mul_zero]
    have hz_B : B z z = 1 := by
      dsimp only [z, B]; simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      have hsq : (Real.sqrt (B v_star v_star))⁻¹ *
          ((Real.sqrt (B v_star v_star))⁻¹ * B v_star v_star) =
          ((Real.sqrt (B v_star v_star)) ^ 2)⁻¹ * B v_star v_star := by ring
      rw [hsq, Real.sq_sqrt hposB.le, inv_mul_cancel₀ hposB.ne']
    have hle_μ : Q z ≤ μ := le_csSup hS_bdd ⟨z, hz_orth, hz_B.le, rfl⟩
    dsimp only [z] at hle_μ
    rw [hQ_smul, inv_pow, Real.sq_sqrt hposB.le, hQv_star, inv_mul_eq_div,
      div_le_iff₀ hposB] at hle_μ
    nlinarith [hμ_gt1]
  have hEL_ortho : ∀ φ₀ : HarmonicFracSobolev E hs, B u φ₀ = 0 →
      (q - 1) * (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        v_star.toFracSobolev.toLp x * φ₀.toFracSobolev.toLp x) = μ * B v_star φ₀ := by
    intro φ₀ hφ_orth
    have hquad_le : ∀ t : ℝ, Q (v_star + t • φ₀) ≤ μ * B (v_star + t • φ₀) (v_star + t • φ₀) := by
      intro t
      set b := B (v_star + t • φ₀) (v_star + t • φ₀)
      by_cases hb0 : b = 0
      · have hle := hQ_le (v_star + t • φ₀)
        change Q (v_star + t • φ₀) ≤ _ * b at hle
        rw [hb0, mul_zero] at hle ⊢; exact hle
      · have hb_pos : 0 < b := lt_of_le_of_ne (hB.apply_self_nonneg _) (Ne.symm hb0)
        let z := (Real.sqrt b)⁻¹ • (v_star + t • φ₀)
        have hz_orth : B u z = 0 := by
          dsimp only [z, B]; rw [map_smul, map_add, map_smul, hv_star_orth, hφ_orth]; simp
        have hz_B : B z z = 1 := by
          dsimp only [z, B]; simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
          have hsq : (Real.sqrt b)⁻¹ * ((Real.sqrt b)⁻¹ * b) = ((Real.sqrt b) ^ 2)⁻¹ * b := by ring
          change (Real.sqrt b)⁻¹ * ((Real.sqrt b)⁻¹ * b) = 1
          rw [hsq, Real.sq_sqrt hb_pos.le, inv_mul_cancel₀ hb_pos.ne']
        have hle := le_csSup hS_bdd ⟨z, hz_orth, hz_B.le, rfl⟩
        dsimp only [z] at hle
        rw [hQ_smul, inv_pow, Real.sq_sqrt hb_pos.le, inv_mul_eq_div, div_le_iff₀ hb_pos] at hle
        exact hle
    set C1 := (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      v_star.toFracSobolev.toLp x * φ₀.toFracSobolev.toLp x
    have hpoly : ∀ t : ℝ, 2 * t * (C1 - μ * B v_star φ₀) +
        t ^ 2 * (Q φ₀ - μ * B φ₀ φ₀) ≤ 0 := fun t ↦ by
      have hB_exp : B (v_star + t • φ₀) (v_star + t • φ₀) =
          1 + 2 * t * B v_star φ₀ + t ^ 2 * B φ₀ φ₀ := by
        have h := hv_star_B_eq
        dsimp only [B] at h ⊢
        simp only [map_add, map_smul, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
          Pi.smul_apply, smul_eq_mul, harmonicShiftedFormCLM_symm hs lam φ₀ v_star]
        linarith [show t * (harmonicShiftedFormCLM hs lam v_star φ₀ +
          t * harmonicShiftedFormCLM hs lam φ₀ φ₀) =
          t * harmonicShiftedFormCLM hs lam v_star φ₀ +
          t ^ 2 * harmonicShiftedFormCLM hs lam φ₀ φ₀ by ring]
      have hQ_exp : Q (v_star + t • φ₀) = μ + 2 * t * C1 + t ^ 2 * Q φ₀ := by
        have hcomb := integral_weight_linComb_sq hq u v_star φ₀ 1 t
        rw [one_smul] at hcomb
        have hQv := hQv_star
        dsimp only [Q, C1] at hQv ⊢
        rw [hcomb]; linarith
      have hq_le := hquad_le t
      rw [hQ_exp, hB_exp] at hq_le
      linarith
    have hd0 : HasDerivAt (fun t : ℝ ↦ 2 * t * (C1 - μ * B v_star φ₀) +
        t ^ 2 * (Q φ₀ - μ * B φ₀ φ₀)) (2 * (C1 - μ * B v_star φ₀)) 0 := by
      have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * t * (C1 - μ * B v_star φ₀))
          (2 * (C1 - μ * B v_star φ₀)) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (C1 - μ * B v_star φ₀)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * (Q φ₀ - μ * B φ₀ φ₀)) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (Q φ₀ - μ * B φ₀ φ₀)
      exact (hd1.add hd2).congr_deriv (add_zero _)
    have hmax : IsLocalMax (fun t : ℝ ↦ 2 * t * (C1 - μ * B v_star φ₀) +
        t ^ 2 * (Q φ₀ - μ * B φ₀ φ₀)) 0 :=
      .of_forall fun t ↦ by simpa using hpoly t
    linarith [hmax.hasDerivAt_eq_zero hd0]
  have hEL_all : ∀ z : HarmonicFracSobolev E hs,
      B v_star z = μ⁻¹ * D (nemytskiiDerivCLM Kpow w (J v_star)) z := by
    intro z
    have hBuu_pos : 0 < B u u := by
      have hn := isHarmonicWeakSolution_implies_nehari (by linarith [hq.1] : q ≠ 0) hu
      rw [harmonicNehariFunctional_def] at hn
      have hp := integral_abs_rpow_pos_of_ne_zero hq hu_ne
      dsimp only [B]; rw [harmonicShiftedFormCLM_self]; linarith
    let c := B u z / B u u
    let φ₀ := z - c • u
    have hφ_orth : B u φ₀ = 0 := by
      dsimp only [φ₀, c]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hBuu_pos.ne', sub_self]
    have h1 := hEL_ortho φ₀ hφ_orth
    have hB_vφ : B v_star φ₀ = B v_star z := by
      dsimp only [φ₀, B]
      have horth := hv_star_orth; dsimp only [B] at horth
      rw [map_sub, map_smul, smul_eq_mul, harmonicShiftedFormCLM_symm hs lam v_star u,
        horth, mul_zero, sub_zero]
    have hInt_u : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
        v_star.toFracSobolev.toLp x * u.toFracSobolev.toLp x) = 0 := by
      have heq : (∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          v_star.toFracSobolev.toLp x * u.toFracSobolev.toLp x) = B u v_star := by
        dsimp only [B]; rw [harmonicShiftedFormCLM_apply, hu v_star]
        exact integral_congr_ae (.of_forall fun _ ↦ by dsimp only; ring)
      rw [heq, hv_star_orth]
    have hD_apply : ∀ y : HarmonicFracSobolev E hs,
        D (nemytskiiDerivCLM Kpow w (J v_star)) y =
          (q - 1) * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
            v_star.toFracSobolev.toLp x * y.toFracSobolev.toLp x := fun y ↦ by
      rw [harmonicDualOfLpConj_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow w (J v_star),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u, harmonicToLpQCLM_ae hs hq.1.le hq.2 v_star]
        with x hd hu_ae hv_ae
      have hu' : w x = u.toFracSobolev.toLp x := hu_ae
      have hv' : (J v_star) x = v_star.toFracSobolev.toLp x := hv_ae
      rw [hd, hu', hv']; ring
    have hDφ : D (nemytskiiDerivCLM Kpow w (J v_star)) φ₀ =
        D (nemytskiiDerivCLM Kpow w (J v_star)) z := by
      dsimp only [φ₀]
      rw [map_sub, map_smul, smul_eq_mul, hD_apply u, hInt_u, mul_zero, mul_zero, sub_zero]
    rw [← hD_apply φ₀, hDφ, hB_vφ] at h1
    have hμ_pos : 0 < μ := by linarith
    exact (eq_inv_mul_iff_mul_eq₀ hμ_pos.ne').mpr h1.symm
  have hv_sol :
      v_star = μ⁻¹ • hB.solutionOfFunctional (D (nemytskiiDerivCLM Kpow w (J v_star))) := by
    have hsol : v_star = hB.solutionOfFunctional (μ⁻¹ • D (nemytskiiDerivCLM Kpow w (J v_star))) :=
      hB.eq_solutionOfFunctional fun z ↦ by
        have h := hEL_all z; dsimp only [B] at h
        rw [h, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    rwa [map_smul] at hsol
  have hJv_ne : J v_star ≠ 0 := fun h0 ↦ by
    have hQ0 : Q v_star = 0 := by
      rw [hQ_eq_pair v_star, h0, map_zero]
      refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
      filter_upwards [Lp.coeFn_zero ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E)]
        with x hx
      rw [hx, Pi.zero_apply, zero_mul]
    linarith [hQv_star, hμ_gt1]
  have hJv_pos : 0 < ‖J v_star‖ := norm_pos_iff.mpr hJv_ne
  let h := (‖J v_star‖)⁻¹ • J v_star
  refine ⟨h, μ, ?_, hμ_gt1, ?_, ?_⟩
  · dsimp only [h]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hJv_pos.le),
      inv_mul_cancel₀ hJv_pos.ne']
  · dsimp only [h]
    have hae : (fun x : E ↦ nemytskiiPower hq.1 w x * ((‖J v_star‖)⁻¹ • J v_star) x) =ᵐ[volume]
        fun x : E ↦ (‖J v_star‖)⁻¹ *
          (|u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x *
            v_star.toFracSobolev.toLp x) := by
      filter_upwards [nemytskiiMap_coeFn_ae Kpow w,
        Lp.coeFn_smul (‖J v_star‖)⁻¹ (J v_star),
        harmonicToLpQCLM_ae hs hq.1.le hq.2 u,
        harmonicToLpQCLM_ae hs hq.1.le hq.2 v_star] with x hn hs_h hu_ae hv_ae
      have hu' : w x = u.toFracSobolev.toLp x := hu_ae
      have hv' : (J v_star) x = v_star.toFracSobolev.toLp x := hv_ae
      change nemytskiiMap Kpow w x * _ = _
      rw [hn, hs_h, Pi.smul_apply, smul_eq_mul, hu', hv']; ring
    have horth := hv_star_orth; dsimp only [B] at horth
    rw [integral_congr_ae hae, integral_const_mul, ← hu v_star,
      ← harmonicShiftedFormCLM_apply, horth, mul_zero]
  · dsimp only [h]
    rw [map_smul, map_smul]
    have hA_Jv : harmonicShiftedResolventLpQ hs hq hlam (nemytskiiDerivCLM Kpow w (J v_star)) =
        μ • J v_star := by
      have h1 := congrArg J hv_sol
      rw [map_smul] at h1
      change J v_star = μ⁻¹ • harmonicShiftedResolventLpQ hs hq hlam
        (nemytskiiDerivCLM Kpow w (J v_star)) at h1
      have hμ_ne : μ ≠ 0 := by linarith
      exact (inv_smul_eq_iff₀ hμ_ne).mp h1.symm
    change (‖J v_star‖)⁻¹ •
      harmonicShiftedResolventLpQ hs hq hlam (nemytskiiDerivCLM Kpow w (J v_star)) = _
    rw [hA_Jv, smul_comm]

/-- **Openness of `HasHarmonicMorseIndexOne` under `IsHarmonicNondegenerate`**: along any sequence
`(s_n, λ_n, u_n)` of nonzero weak solutions with `A_n → A₀` and `J_{s_n} u_n → J_{s₀} u₀` in
`L^q(E)`, if `u₀` has Morse index `1` and is nondegenerate, then `HasHarmonicMorseIndexOne` holds
eventually for `u_n`. -/
theorem eventually_morseIndexOne_of_tendsto [Nontrivial E] {q : ℝ}
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    {s_seq lam_seq : ℕ → ℝ} {hs_seq : ∀ n, 0 < s_seq n}
    (hq_seq : ∀ n, IsHarmonicSobolevSubcritical E (s_seq n) q)
    (hlam_seq : ∀ n, lam_seq n < harmonicFirstEigenvalue E (hs_seq n))
    {u_seq : ∀ n, HarmonicFracSobolev E (hs_seq n)}
    (hu_ne_seq : ∀ n, u_seq n ≠ 0)
    (hu_weak_seq : ∀ n, IsHarmonicWeakSolution q (lam_seq n) (u_seq n))
    {s₀ lam₀ : ℝ} {hs₀ : 0 < s₀} (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs₀)
    {u₀ : HarmonicFracSobolev E hs₀} (hu₀_ne : u₀ ≠ 0)
    (hu₀_weak : IsHarmonicWeakSolution q lam₀ u₀)
    (hmorse₀ : HasHarmonicMorseIndexOne q lam₀ u₀)
    (hnd₀ : IsHarmonicNondegenerate q lam₀ u₀)
    (hA_lim : Tendsto (fun n ↦ harmonicShiftedResolventLpQ (hs_seq n) (hq_seq n) (hlam_seq n))
      atTop (𝓝 (harmonicShiftedResolventLpQ hs₀ hq₀ hlam₀)))
    (hw_lim : Tendsto (fun n ↦ harmonicToLpQCLM (hs_seq n) (hq_seq n).1.le (hq_seq n).2 (u_seq n))
      atTop (𝓝 (harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₀))) :
    ∀ᶠ n in atTop, HasHarmonicMorseIndexOne q (lam_seq n) (u_seq n) := by
  by_contra hnot_ev
  rw [Filter.eventually_atTop] at hnot_ev
  push Not at hnot_ev
  have hex_sub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ k, ¬ HasHarmonicMorseIndexOne q (lam_seq (φ k)) (u_seq (φ k)) := by
    let build : ℕ → {n : ℕ // ¬ HasHarmonicMorseIndexOne q (lam_seq n) (u_seq n)} :=
      Nat.rec ⟨(hnot_ev 0).choose, (hnot_ev 0).choose_spec.2⟩ fun _ prev ↦
        ⟨(hnot_ev (prev.val + 1)).choose, (hnot_ev (prev.val + 1)).choose_spec.2⟩
    refine ⟨fun k ↦ (build k).val, strictMono_nat_of_lt_succ fun k ↦ ?_, fun k ↦ (build k).property⟩
    exact Nat.lt_of_succ_le (hnot_ev ((build k).val + 1)).choose_spec.1
  obtain ⟨φ, hφ, hnot_k⟩ := hex_sub
  have heig : ∀ k, ∃ (h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) (μ : ℝ),
      ‖h‖ = 1 ∧ 1 < μ ∧
      (∫ x : E, nemytskiiPower hq₀.1
        (harmonicToLpQCLM (hs_seq (φ k)) (hq_seq (φ k)).1.le (hq_seq (φ k)).2 (u_seq (φ k))) x *
          h x) = 0 ∧
      harmonicShiftedResolventLpQ (hs_seq (φ k)) (hq_seq (φ k)) (hlam_seq (φ k))
        (nemytskiiDerivCLM (isSubcritNemytskiiKernel_power hq₀.1)
          (harmonicToLpQCLM (hs_seq (φ k)) (hq_seq (φ k)).1.le (hq_seq (φ k)).2 (u_seq (φ k))) h) =
        μ • h := fun k ↦
    exists_eigenpair_of_not_morseIndexOne (hq_seq (φ k)) (hlam_seq (φ k))
      (hu_ne_seq (φ k)) (hu_weak_seq (φ k)) (hnot_k k)
  choose hk μk hhk_norm hμk_gt1 hhk_orth hhk_eq using heig
  let Kpow := isSubcritNemytskiiKernel_power hq₀.1
  let wk (k : ℕ) :=
    harmonicToLpQCLM (hs_seq (φ k)) (hq_seq (φ k)).1.le (hq_seq (φ k)).2 (u_seq (φ k))
  let Ak (k : ℕ) := harmonicShiftedResolventLpQ (hs_seq (φ k)) (hq_seq (φ k)) (hlam_seq (φ k))
  let w₀ := harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₀
  let A₀ := harmonicShiftedResolventLpQ hs₀ hq₀ hlam₀
  have hwk_lim : Tendsto wk atTop (𝓝 w₀) := hw_lim.comp hφ.tendsto_atTop
  have hAk_lim : Tendsto Ak atTop (𝓝 A₀) := hA_lim.comp hφ.tendsto_atTop
  let gk (k : ℕ) := nemytskiiDerivCLM Kpow (wk k) (hk k)
  have hDN_lim : Tendsto (fun k ↦ nemytskiiDerivCLM Kpow (wk k)) atTop
      (𝓝 (nemytskiiDerivCLM Kpow w₀)) :=
    ((continuous_nemytskiiDerivCLM (E := E) Kpow).tendsto w₀).comp hwk_lim
  obtain ⟨MD, hMD_pos, hMD⟩ := exists_pos_norm_bound_of_tendsto hDN_lim
  have hMg : ∀ k, ‖gk k‖ ≤ MD := fun k ↦ by
    calc ‖gk k‖ ≤ ‖nemytskiiDerivCLM Kpow (wk k)‖ * ‖hk k‖ :=
          (nemytskiiDerivCLM Kpow (wk k)).le_opNorm (hk k)
      _ = ‖nemytskiiDerivCLM Kpow (wk k)‖ := by rw [hhk_norm k, mul_one]
      _ ≤ MD := hMD k
  obtain ⟨MA, hMA_pos, hMA⟩ := exists_pos_norm_bound_of_tendsto hAk_lim
  have hμ_bdd : ∀ k, μk k ∈ Icc 1 (max 1 (MA * MD)) := fun k ↦ by
    refine ⟨(hμk_gt1 k).le, ?_⟩
    have h1 : μk k = ‖μk k • hk k‖ := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith [hμk_gt1 k]), hhk_norm k, mul_one]
    rw [h1, ← hhk_eq k]
    exact ((Ak k).le_opNorm (gk k)).trans
      ((mul_le_mul (hMA k) (hMg k) (norm_nonneg _) hMA_pos.le).trans (le_max_right _ _))
  obtain ⟨μ₀, hμ₀_mem, ψ₁, hψ₁, hμ_lim⟩ := isCompact_Icc.tendsto_subseq hμ_bdd
  obtain ⟨Kset, hKset, hKsub⟩ :=
    (isCompactOperator_harmonicShiftedResolventLpQ hs₀ hq₀ hlam₀).image_closedBall_subset_compact MD
  obtain ⟨y₀, _, ψ₂, hψ₂, hy_lim⟩ := hKset.tendsto_subseq fun m ↦
    hKsub ⟨gk (ψ₁ m), mem_closedBall_zero_iff.mpr (hMg (ψ₁ m)), rfl⟩
  let τ := ψ₁ ∘ ψ₂
  have hτ : StrictMono τ := hψ₁.comp hψ₂
  have hμ_τ : Tendsto (fun m ↦ μk (τ m)) atTop (𝓝 μ₀) := hμ_lim.comp hψ₂.tendsto_atTop
  have hAk_gk_lim : Tendsto (fun m ↦ Ak (τ m) (gk (τ m))) atTop (𝓝 y₀) := by
    have hdiff : Tendsto (fun m ↦ (Ak (τ m) - A₀) (gk (τ m))) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h0 : Tendsto (fun m ↦ ‖Ak (τ m) - A₀‖ * MD) atTop (𝓝 0) := by
        simpa using
          (tendsto_iff_norm_sub_tendsto_zero.mp (hAk_lim.comp hτ.tendsto_atTop)).mul_const MD
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h0
      rw [sub_zero]
      exact ((Ak (τ m) - A₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (hMg (τ m)) (norm_nonneg _))
    have hsum := hy_lim.add hdiff
    rw [add_zero] at hsum
    exact hsum.congr fun m ↦ by
      change A₀ (gk (τ m)) + (Ak (τ m) - A₀) (gk (τ m)) = Ak (τ m) (gk (τ m))
      rw [FunLike.coe_sub, Pi.sub_apply, add_sub_cancel]
  have hμ₀_pos : 0 < μ₀ := lt_of_lt_of_le zero_lt_one hμ₀_mem.1
  let h₀ := μ₀⁻¹ • y₀
  have hh_τ : Tendsto (fun m ↦ hk (τ m)) atTop (𝓝 h₀) := by
    have h1 := (hμ_τ.inv₀ hμ₀_pos.ne').smul hAk_gk_lim
    refine h1.congr fun m ↦ ?_
    rw [hhk_eq (τ m), inv_smul_smul₀ (by linarith [hμk_gt1 (τ m)] : μk (τ m) ≠ 0)]
  have hh₀_norm : ‖h₀‖ = 1 :=
    tendsto_nhds_unique hh_τ.norm (tendsto_const_nhds.congr fun m ↦ (hhk_norm (τ m)).symm)
  have hNw_lim : Tendsto (fun m ↦ nemytskiiPower hq₀.1 (wk (τ m))) atTop
      (𝓝 (nemytskiiPower hq₀.1 w₀)) :=
    ((hasStrictFDerivAt_nemytskiiMap Kpow w₀).continuousAt.tendsto).comp
      (hwk_lim.comp hτ.tendsto_atTop)
  have hh₀_orth : (∫ x : E, nemytskiiPower hq₀.1 w₀ x * h₀ x) = 0 :=
    tendsto_nhds_unique (tendsto_integral_lp_pair hq₀.1 hNw_lim hh_τ)
      (tendsto_const_nhds.congr fun m ↦ (hhk_orth (τ m)).symm)
  have hgk_τ : Tendsto (fun m ↦ gk (τ m)) atTop (𝓝 (nemytskiiDerivCLM Kpow w₀ h₀)) :=
    tendsto_clm_apply_seq (hDN_lim.comp hτ.tendsto_atTop) hh_τ
  have hA₀_eq : A₀ (nemytskiiDerivCLM Kpow w₀ h₀) = μ₀ • h₀ := by
    have hlhs : Tendsto (fun m ↦ Ak (τ m) (gk (τ m))) atTop
        (𝓝 (A₀ (nemytskiiDerivCLM Kpow w₀ h₀))) :=
      tendsto_clm_apply_seq (hAk_lim.comp hτ.tendsto_atTop) hgk_τ
    have hrhs : Tendsto (fun m ↦ μk (τ m) • hk (τ m)) atTop (𝓝 (μ₀ • h₀)) := hμ_τ.smul hh_τ
    exact tendsto_nhds_unique hlhs (hrhs.congr fun m ↦ (hhk_eq (τ m)).symm)
  let hB₀ := isCoercive_harmonicShiftedFormCLM (E := E) hs₀ hlam₀
  let D₀ := harmonicDualOfLpConj (E := E) hs₀ hq₀
  let J₀ := harmonicToLpQCLM (E := E) hs₀ hq₀.1.le hq₀.2
  let v₀ : HarmonicFracSobolev E hs₀ :=
    hB₀.solutionOfFunctional (D₀ (nemytskiiDerivCLM Kpow w₀ h₀))
  have hJv₀ : J₀ v₀ = μ₀ • h₀ := hA₀_eq
  have hv₀_ne : v₀ ≠ 0 := fun hv0 ↦ by
    have : ‖J₀ v₀‖ = 0 := by rw [hv0, map_zero, norm_zero]
    rw [hJv₀, norm_smul, Real.norm_of_nonneg hμ₀_pos.le, hh₀_norm, mul_one] at this
    exact hμ₀_pos.ne' this
  rcases eq_or_lt_of_le hμ₀_mem.1 with hμ1 | hμ_gt
  · subst hμ1
    rw [one_smul] at hJv₀
    refine hv₀_ne (hnd₀ v₀ fun φ₀ ↦ ?_)
    have hBφ := hB₀.apply_solutionOfFunctional_eq (D₀ (nemytskiiDerivCLM Kpow w₀ h₀)) φ₀
    rw [harmonicDualOfLpConj_apply] at hBφ
    rw [harmonicLinearizedForm_def, ← harmonicShiftedFormCLM_apply, hBφ]
    have hint_eq : (∫ x : E, nemytskiiDerivCLM Kpow w₀ h₀ x * φ₀.toFracSobolev.toLp x) =
        (q - 1) * ∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          v₀.toFracSobolev.toLp x * φ₀.toFracSobolev.toLp x := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow w₀ h₀,
        harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 u₀,
        harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 v₀] with x hd hu hv
      have hu' : w₀ x = u₀.toFracSobolev.toLp x := hu
      have hv' : h₀ x = v₀.toFracSobolev.toLp x := by rw [← hJv₀]; exact hv
      rw [hd, hu', hv']; ring
    rw [hint_eq, sub_self]
  · have hv₀_orth : harmonicShiftedFormCLM hs₀ lam₀ u₀ v₀ = 0 := by
      rw [harmonicShiftedFormCLM_apply, hu₀_weak v₀]
      have hae : (fun x : E ↦ |u₀.toFracSobolev.toLp x| ^ (q - 2) *
          u₀.toFracSobolev.toLp x * v₀.toFracSobolev.toLp x) =ᵐ[volume]
          fun x : E ↦ μ₀ * (nemytskiiPower hq₀.1 w₀ x * h₀ x) := by
        filter_upwards [nemytskiiMap_coeFn_ae Kpow w₀,
          harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 u₀,
          harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 v₀,
          Lp.coeFn_smul μ₀ h₀] with x hn hu hv hsm
        have hu' : w₀ x = u₀.toFracSobolev.toLp x := hu
        have hv' : v₀.toFracSobolev.toLp x = μ₀ * h₀ x := by
          rw [← hv]; change (J₀ v₀) x = _; rw [hJv₀, hsm, Pi.smul_apply, smul_eq_mul]
        change _ = μ₀ * (nemytskiiMap Kpow w₀ x * h₀ x)
        rw [hn, hu', hv']; ring
      rw [integral_congr_ae hae, integral_const_mul, hh₀_orth, mul_zero]
    have hL_nn := (hasHarmonicMorseIndexOne_iff_ortho hq₀ hu₀_ne hu₀_weak).mp hmorse₀ v₀ hv₀_orth
    have hBv₀_pos : 0 < harmonicShiftedFormCLM hs₀ lam₀ v₀ v₀ := by
      obtain ⟨c₀, hc₀_pos, hc₀⟩ := hB₀
      have hc := hc₀ v₀; rw [mul_assoc, ← sq] at hc
      exact lt_of_lt_of_le (mul_pos hc₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne))) hc
    have hBv₀_eq : harmonicShiftedFormCLM hs₀ lam₀ v₀ v₀ =
        μ₀ * ∫ x : E, nemytskiiDerivCLM Kpow w₀ h₀ x * h₀ x := by
      rw [hB₀.apply_solutionOfFunctional_eq, harmonicDualOfLpConj_apply, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 v₀, Lp.coeFn_smul μ₀ h₀]
        with x hv hsm
      have hv' : v₀.toFracSobolev.toLp x = μ₀ * h₀ x := by
        rw [← hv]; change (J₀ v₀) x = _; rw [hJv₀, hsm, Pi.smul_apply, smul_eq_mul]
      rw [hv']; ring
    have hQv₀_eq : (q - 1) * (∫ x : E, |u₀.toFracSobolev.toLp x| ^ (q - 2) *
        (v₀.toFracSobolev.toLp x) ^ 2) =
        μ₀ ^ 2 * ∫ x : E, nemytskiiDerivCLM Kpow w₀ h₀ x * h₀ x := by
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [nemytskiiDerivCLM_coeFn_ae Kpow w₀ h₀,
        harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 u₀,
        harmonicToLpQCLM_ae hs₀ hq₀.1.le hq₀.2 v₀,
        Lp.coeFn_smul μ₀ h₀] with x hd hu hv hsm
      have hu' : w₀ x = u₀.toFracSobolev.toLp x := hu
      have hv' : v₀.toFracSobolev.toLp x = μ₀ * h₀ x := by
        rw [← hv]; change (J₀ v₀) x = _; rw [hJv₀, hsm, Pi.smul_apply, smul_eq_mul]
      rw [hd, hu', hv']; ring
    rw [harmonicLinearizedQuadForm_def, ← harmonicShiftedFormCLM_self] at hL_nn
    have hI_pos : 0 < ∫ x : E, nemytskiiDerivCLM Kpow w₀ h₀ x * h₀ x := by
      nlinarith [hBv₀_pos, hBv₀_eq]
    have hμ_sq : μ₀ < μ₀ ^ 2 := by nlinarith
    nlinarith [mul_lt_mul_of_pos_right hμ_sq hI_pos]

end MorseIndexStability

end TauCeti.RealFracSobolev
