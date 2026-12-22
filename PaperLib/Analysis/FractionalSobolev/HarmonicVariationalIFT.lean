module

public import PaperLib.Analysis.FractionalSobolev.HarmonicGroundStates
public import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.InnerProductSpace.Variational.Fredholm
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Spectral Bifurcation, Truncated Maximum Principle, Nemytskii `C¹` Calculus, and Resolvents

Building on `PaperLib.Analysis.FractionalSobolev.HarmonicGroundStates`, this module develops
strictly under standard Lean axioms (`[propext, Classical.choice, Quot.sound]`):
1. Spectral bifurcation `harmonicMass (u_λ) → 0` and `‖u_λ‖ → 0` as `λ → λ_{1,s}⁻`.
2. Truncated positive-part maximum principle (`nonneg_ae_of_truncatedWeakSolution`), modulus
   ground states (`isHarmonicGroundState_harmonicAbs`), and nodal sign dichotomy.
3. Subcritical `L^q → L^{q'}` Nemytskii `C¹` calculus (`hasStrictFDerivAt_nemytskiiMap`) and
   Birman–Schwinger resolvents (`harmonicShiftedResolventLpQ`, `harmonicResolventLpQ`).

## Main declarations

* `TauCeti.RealFracSobolev.tendsto_harmonicMass_zero_nhdsLT`, `tendsto_norm_zero_nhdsLT`.
* `TauCeti.RealFracSobolev.harmonicPosPart`, `harmonicNegPart`,
  `nonneg_ae_of_truncatedWeakSolution`, `isHarmonicGroundState_harmonicAbs`,
  `sign_ae_of_continuous_rep_and_pos_abs`.
* `TauCeti.RealFracSobolev.IsSubcritNemytskiiKernel`, `nemytskiiMap`, `nemytskiiDerivCLM`,
  `continuous_nemytskiiDerivCLM`, `hasStrictFDerivAt_nemytskiiMap`, `harmonicDualOfLpConj`,
  `harmonicShiftedResolventLpQ`, `harmonicResolventLpQ`.

## References

* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

@[expose] public section

noncomputable section

open Bornology Filter MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

open PaperLib (RealFracSobolev)
open PaperLib.RealFracSobolev

namespace TauCeti.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Bifurcation of Ground States from the Bottom of the Spectrum -/

section Bifurcation

/-- **Bifurcation of ground-state mass at `λ_{1,s}`**: for any family
`u : ℝ → HarmonicFracSobolev E hs` that is a ground state for every
`λ < harmonicFirstEigenvalue E hs`, `harmonicMass (u λ) → 0` as
`λ → (harmonicFirstEigenvalue E hs)⁻`. -/
theorem tendsto_harmonicMass_zero_nhdsLT [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u : ℝ → HarmonicFracSobolev E hs}
    (hu : ∀ᶠ lam in 𝓝[<] (harmonicFirstEigenvalue E hs), IsHarmonicGroundState q lam (u lam)) :
    Tendsto (fun lam ↦ harmonicMass (u lam)) (𝓝[<] (harmonicFirstEigenvalue E hs)) (𝓝 0) := by
  set Λ := harmonicFirstEigenvalue E hs
  obtain ⟨φ₁, hφ₁_mass, hφ₁_energy⟩ := exists_harmonicPrincipalEigenfunction (E := E) hs
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by rw [h0, harmonicMass_zero] at hφ₁_mass; norm_num at hφ₁_mass
  set B₁ := ∫ x : E, |φ₁.toFracSobolev.toLp x| ^ q
  have hB₁_pos : 0 < B₁ := integral_abs_rpow_pos_of_ne_zero hq hφ₁_ne
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hq0 : 0 < q := by linarith [hq.1]
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  set upper : ℝ → ℝ := fun lam ↦ (Λ - lam) ^ (2 / (q - 2)) / B₁ ^ (2 / (q - 2))
  have hupper_lim : Tendsto upper (𝓝[<] Λ) (𝓝 0) := by
    have hsub : Tendsto (fun lam : ℝ ↦ Λ - lam) (𝓝[<] Λ) (𝓝 0) := by
      have hc : Continuous (fun lam : ℝ ↦ Λ - lam) := continuous_const.sub continuous_id
      simpa [sub_self] using (hc.tendsto Λ).mono_left nhdsWithin_le_nhds
    have hrpow : Tendsto (fun lam : ℝ ↦ (Λ - lam) ^ (2 / (q - 2))) (𝓝[<] Λ) (𝓝 0) := by
      have hc := (Real.continuous_rpow_const (div_nonneg zero_le_two hqm2.le)).tendsto 0
      rw [Real.zero_rpow (div_pos zero_lt_two hqm2).ne'] at hc
      exact (hc.comp hsub).congr fun _ ↦ rfl
    simpa [upper, zero_div] using hrpow.div_const (B₁ ^ (2 / (q - 2)))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim
    (.of_forall fun lam ↦ harmonicMass_nonneg (u lam)) ?_
  filter_upwards [hu, self_mem_nhdsWithin] with lam hulam (hlam_lt : lam < Λ)
  have hgap : 0 < Λ - lam := sub_pos.mpr hlam_lt
  have hA₁ : 0 < harmonicSchrodingerEnergy φ₁ - lam * harmonicMass φ₁ := by
    rw [hφ₁_energy, hφ₁_mass, mul_one]; exact hgap
  have hquot := harmonicActionFunctional_le_nehari_quotient hq.1 hulam φ₁ hA₁ hB₁_pos
  rw [hφ₁_energy, hφ₁_mass, mul_one] at hquot
  have hneh := isHarmonicWeakSolution_implies_nehari hq0.ne' hulam.2.1
  have hact_u : harmonicActionFunctional q lam (u lam) =
      (1 / 2 - 1 / q) * (harmonicSchrodingerEnergy (u lam) - lam * harmonicMass (u lam)) := by
    rw [harmonicActionFunctional_def]
    rw [harmonicNehariFunctional_def] at hneh
    have h1 : (∫ x : E, |(u lam).toFracSobolev.toLp x| ^ q) =
        harmonicSchrodingerEnergy (u lam) - lam * harmonicMass (u lam) := by linarith
    rw [h1]; ring
  rw [hact_u, mul_div_assoc] at hquot
  have hquad_le : harmonicSchrodingerEnergy (u lam) - lam * harmonicMass (u lam) ≤
      (Λ - lam) ^ (q / (q - 2)) / B₁ ^ (2 / (q - 2)) :=
    le_of_mul_le_mul_left hquot hcoef
  have hpoinc := harmonicFirstEigenvalue_mul_mass_le (u lam)
  have hmass_mul : (Λ - lam) * harmonicMass (u lam) ≤
      (Λ - lam) ^ (q / (q - 2)) / B₁ ^ (2 / (q - 2)) := by
    dsimp only [Λ] at hquad_le ⊢
    linarith
  have hexp : (Λ - lam) ^ (q / (q - 2)) = (Λ - lam) * (Λ - lam) ^ (2 / (q - 2)) := by
    conv_rhs => rw [show (Λ - lam) * (Λ - lam) ^ (2 / (q - 2)) =
      (Λ - lam) ^ (1 : ℝ) * (Λ - lam) ^ (2 / (q - 2)) by rw [Real.rpow_one]]
    rw [← Real.rpow_add hgap]; congr 1; field_simp [hqm2.ne']; ring
  rw [hexp, mul_div_assoc] at hmass_mul
  exact le_of_mul_le_mul_left hmass_mul hgap

/-- **Bifurcation in the harmonic energy norm**: `‖u λ‖ → 0` as
`λ → (harmonicFirstEigenvalue E hs)⁻` for every ground-state family `u`. -/
theorem tendsto_norm_zero_nhdsLT [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q) {u : ℝ → HarmonicFracSobolev E hs}
    (hu : ∀ᶠ lam in 𝓝[<] (harmonicFirstEigenvalue E hs), IsHarmonicGroundState q lam (u lam)) :
    Tendsto (fun lam ↦ ‖u lam‖) (𝓝[<] (harmonicFirstEigenvalue E hs)) (𝓝 0) := by
  set Λ := harmonicFirstEigenvalue E hs
  have hmass_lim := tendsto_harmonicMass_zero_nhdsLT hq hu
  obtain ⟨φ₁, hφ₁_mass, hφ₁_energy⟩ := exists_harmonicPrincipalEigenfunction (E := E) hs
  have hφ₁_ne : φ₁ ≠ 0 := fun h0 ↦ by rw [h0, harmonicMass_zero] at hφ₁_mass; norm_num at hφ₁_mass
  set B₁ := ∫ x : E, |φ₁.toFracSobolev.toLp x| ^ q
  have hB₁_pos : 0 < B₁ := integral_abs_rpow_pos_of_ne_zero hq hφ₁_ne
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hq0 : 0 < q := by linarith [hq.1]
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  have hquad_lim : Tendsto
      (fun lam ↦ harmonicSchrodingerEnergy (u lam) - lam * harmonicMass (u lam))
      (𝓝[<] Λ) (𝓝 0) := by
    set upper : ℝ → ℝ := fun lam ↦ (Λ - lam) ^ (q / (q - 2)) / B₁ ^ (2 / (q - 2))
    have hupper_lim : Tendsto upper (𝓝[<] Λ) (𝓝 0) := by
      have hsub : Tendsto (fun lam : ℝ ↦ Λ - lam) (𝓝[<] Λ) (𝓝 0) := by
        have hc : Continuous (fun lam : ℝ ↦ Λ - lam) := continuous_const.sub continuous_id
        simpa [sub_self] using (hc.tendsto Λ).mono_left nhdsWithin_le_nhds
      have hrpow : Tendsto (fun lam : ℝ ↦ (Λ - lam) ^ (q / (q - 2))) (𝓝[<] Λ) (𝓝 0) := by
        have hc := (Real.continuous_rpow_const (div_nonneg hq0.le hqm2.le)).tendsto 0
        rw [Real.zero_rpow (div_pos hq0 hqm2).ne'] at hc
        exact (hc.comp hsub).congr fun _ ↦ rfl
      simpa [upper, zero_div] using hrpow.div_const (B₁ ^ (2 / (q - 2)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam_lt : lam < Λ)
      obtain ⟨c, hc_pos, hc⟩ := isCoercive_harmonicShiftedFormCLM hs hlam_lt
      rw [← harmonicShiftedFormCLM_self]
      exact le_trans (by positivity) (hc (u lam))
    · filter_upwards [hu, self_mem_nhdsWithin] with lam hulam (hlam_lt : lam < Λ)
      have hA₁ : 0 < harmonicSchrodingerEnergy φ₁ - lam * harmonicMass φ₁ := by
        rw [hφ₁_energy, hφ₁_mass, mul_one]; linarith
      have hquot := harmonicActionFunctional_le_nehari_quotient hq.1 hulam φ₁ hA₁ hB₁_pos
      rw [hφ₁_energy, hφ₁_mass, mul_one] at hquot
      have hneh := isHarmonicWeakSolution_implies_nehari hq0.ne' hulam.2.1
      have hact_u : harmonicActionFunctional q lam (u lam) =
          (1 / 2 - 1 / q) * (harmonicSchrodingerEnergy (u lam) - lam * harmonicMass (u lam)) := by
        rw [harmonicActionFunctional_def]
        rw [harmonicNehariFunctional_def] at hneh
        have h1 : (∫ x : E, |(u lam).toFracSobolev.toLp x| ^ q) =
            harmonicSchrodingerEnergy (u lam) - lam * harmonicMass (u lam) := by linarith
        rw [h1]; ring
      rw [hact_u, mul_div_assoc] at hquot
      exact le_of_mul_le_mul_left hquot hcoef
  have hid_lim : Tendsto (fun lam : ℝ ↦ lam) (𝓝[<] Λ) (𝓝 Λ) :=
    continuous_id.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hnorm_sq : Tendsto (fun lam ↦ ‖u lam‖ ^ 2) (𝓝[<] Λ) (𝓝 0) := by
    have hsum := (hquad_lim.add (hid_lim.mul hmass_lim)).add hmass_lim
    simp only [mul_zero, add_zero] at hsum
    refine hsum.congr fun lam ↦ ?_
    rw [norm_sq_eq_schrodingerEnergy_add_mass]; ring
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hnorm_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun lam ↦ Real.sqrt_sq (norm_nonneg (u lam))

end Bifurcation

/-! ### 2. Positive Parts, Truncated Positivity, Modulus Ground State, and Sign Dichotomy -/

section PosPartAndModulus

/-- Positive part `u_+ = (u + |u|) / 2` in `HarmonicFracSobolev E hs` (`0 < s ≤ 1`). -/
def harmonicPosPart {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (u : HarmonicFracSobolev E hs) :
    HarmonicFracSobolev E hs :=
  (1 / 2 : ℝ) • (u + harmonicAbs hs₁ u)

/-- Negative part `u_- = (|u| - u) / 2` in `HarmonicFracSobolev E hs` (`0 < s ≤ 1`). -/
def harmonicNegPart {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (u : HarmonicFracSobolev E hs) :
    HarmonicFracSobolev E hs :=
  (1 / 2 : ℝ) • (harmonicAbs hs₁ u - u)

theorem harmonicPosPart_toLp_ae {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    (harmonicPosPart hs₁ u).toFracSobolev.toLp =ᵐ[volume]
      fun x : E ↦ max (u.toFracSobolev.toLp x) 0 := by
  unfold harmonicPosPart
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (u + harmonicAbs hs₁ u).toFracSobolev.toLp,
    Lp.coeFn_add u.toFracSobolev.toLp (harmonicAbs hs₁ u).toFracSobolev.toLp,
    harmonicAbs_toLp_ae hs₁ u] with x hsm hadd habs
  change ((1 / 2 : ℝ) • (u + harmonicAbs hs₁ u).toFracSobolev).toLp x = _
  rw [RealFracSobolev.toLp_smul, hsm, Pi.smul_apply, InhomogFracSobolev.toFracSobolev_add,
    RealFracSobolev.toLp_add, hadd, Pi.add_apply, habs, smul_eq_mul]
  rcases le_total 0 (u.toFracSobolev.toLp x) with hnn | hnp
  · rw [abs_of_nonneg hnn, max_eq_left hnn]; ring
  · rw [abs_of_nonpos hnp, max_eq_right hnp]; ring

theorem harmonicNegPart_toLp_ae {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    (harmonicNegPart hs₁ u).toFracSobolev.toLp =ᵐ[volume]
      fun x : E ↦ max (-u.toFracSobolev.toLp x) 0 := by
  unfold harmonicNegPart
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (harmonicAbs hs₁ u - u).toFracSobolev.toLp,
    Lp.coeFn_sub (harmonicAbs hs₁ u).toFracSobolev.toLp u.toFracSobolev.toLp,
    harmonicAbs_toLp_ae hs₁ u] with x hsm hsub habs
  change ((1 / 2 : ℝ) • (harmonicAbs hs₁ u - u).toFracSobolev).toLp x = _
  rw [RealFracSobolev.toLp_smul, hsm, Pi.smul_apply, InhomogFracSobolev.toFracSobolev_sub,
    RealFracSobolev.toLp_sub, hsub, Pi.sub_apply, habs, smul_eq_mul]
  rcases le_total 0 (u.toFracSobolev.toLp x) with hnn | hnp
  · rw [abs_of_nonneg hnn, max_eq_right (neg_nonpos.mpr hnn)]; ring
  · rw [abs_of_nonpos hnp, max_eq_left (neg_nonneg.mpr hnp)]; ring

theorem harmonicPosPart_sub_negPart {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    harmonicPosPart hs₁ u - harmonicNegPart hs₁ u = u := by
  unfold harmonicPosPart harmonicNegPart
  module

theorem harmonicPosPart_add_negPart {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (u : HarmonicFracSobolev E hs) :
    harmonicPosPart hs₁ u + harmonicNegPart hs₁ u = harmonicAbs hs₁ u := by
  unfold harmonicPosPart harmonicNegPart
  module

theorem harmonicShiftedFormCLM_posPart_negPart_nonpos {s : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1)
    (lam : ℝ) (u : HarmonicFracSobolev E hs) :
    harmonicShiftedFormCLM hs lam (harmonicPosPart hs₁ u) (harmonicNegPart hs₁ u) ≤ 0 := by
  set up := harmonicPosPart hs₁ u
  set um := harmonicNegPart hs₁ u
  have hmul0 : ∀ᵐ x : E ∂volume,
      up.toFracSobolev.toLp x * um.toFracSobolev.toLp x = 0 := by
    filter_upwards [harmonicPosPart_toLp_ae hs₁ u, harmonicNegPart_toLp_ae hs₁ u] with x hp hm
    rw [hp, hm]
    rcases le_total 0 (u.toFracSobolev.toLp x) with hnn | hnp
    · rw [max_eq_right (neg_nonpos.mpr hnn), mul_zero]
    · rw [max_eq_right hnp, zero_mul]
  have hl2_zero : ⟪up.toFracSobolev.toLp, um.toFracSobolev.toLp⟫_ℝ = 0 := by
    rw [inner_toLp_eq_integral]
    exact (integral_congr_ae hmul0).trans (integral_zero E ℝ)
  have hpot_zero : (∫ x : E, ‖x‖ ^ 2 * up.toFracSobolev.toLp x * um.toFracSobolev.toLp x) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
    filter_upwards [hmul0] with x hx
    rw [mul_assoc, hx, mul_zero]
  have habs_le := harmonicKineticEnergy_abs_le hs₁ u
  rw [← harmonicPosPart_add_negPart hs₁ u] at habs_le
  conv_rhs at habs_le => rw [← harmonicPosPart_sub_negPart hs₁ u]
  have hsum : harmonicSchrodingerEnergy (up + um) ≤ harmonicSchrodingerEnergy (up - um) := by
    have hpot_eq : harmonicPotentialEnergy (up + um) = harmonicPotentialEnergy (up - um) := by
      rw [harmonicPosPart_add_negPart, harmonicPosPart_sub_negPart, harmonicPotentialEnergy_abs]
    rw [harmonicSchrodingerEnergy_def, harmonicSchrodingerEnergy_def, hpot_eq]
    linarith
  have hexp_add : harmonicSchrodingerEnergy (up + um) =
      harmonicSchrodingerEnergy up + 2 * harmonicSchrodingerForm up um +
        harmonicSchrodingerEnergy um := by
    have h := harmonicShiftedFormCLM_self hs 0 (up + um)
    simp only [zero_mul, sub_zero] at h
    rw [← h]
    simp only [map_add, FunLike.coe_add, Pi.add_apply, harmonicShiftedFormCLM_apply,
      zero_mul, sub_zero, harmonicSchrodingerForm_self]
    linarith [harmonicSchrodingerForm_symm up um]
  have hexp_sub : harmonicSchrodingerEnergy (up - um) =
      harmonicSchrodingerEnergy up - 2 * harmonicSchrodingerForm up um +
        harmonicSchrodingerEnergy um := by
    have h := harmonicShiftedFormCLM_self hs 0 (up - um)
    simp only [zero_mul, sub_zero] at h
    rw [← h]
    simp only [map_sub, FunLike.coe_sub, Pi.sub_apply, harmonicShiftedFormCLM_apply,
      zero_mul, sub_zero, harmonicSchrodingerForm_self]
    linarith [harmonicSchrodingerForm_symm up um]
  rw [harmonicShiftedFormCLM_apply, hl2_zero, mul_zero, sub_zero]
  linarith

/-- **Automatic nonnegativity of truncated weak solutions**: for `0 < s ≤ 1`, `2 < q`, and
`lam < harmonicFirstEigenvalue E hs`, every `u ∈ HarmonicFracSobolev E hs` satisfying
`∀ v, B_λ(u, v) = ∫ (max (u x) 0)^{q-1} v(x) dx` is a.e. nonnegative and solves
`IsHarmonicWeakSolution q lam u`. -/
theorem nonneg_ae_of_truncatedWeakSolution [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq2 : 2 < q) (hlam : lam < harmonicFirstEigenvalue E hs)
    {u : HarmonicFracSobolev E hs}
    (htrunc : ∀ v : HarmonicFracSobolev E hs,
      harmonicShiftedFormCLM hs lam u v =
        ∫ x : E, (max (u.toFracSobolev.toLp x) 0) ^ (q - 1) * v.toFracSobolev.toLp x) :
    (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧ IsHarmonicWeakSolution q lam u := by
  have hqm1 : 0 < q - 1 := by linarith
  set up := harmonicPosPart hs₁ u
  set um := harmonicNegPart hs₁ u
  have hrhs0 : (∫ x : E, (max (u.toFracSobolev.toLp x) 0) ^ (q - 1) *
      um.toFracSobolev.toLp x) = 0 := by
    refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
    filter_upwards [harmonicNegPart_toLp_ae hs₁ u] with x hm
    rw [hm]
    rcases le_total 0 (u.toFracSobolev.toLp x) with hnn | hnp
    · rw [max_eq_right (neg_nonpos.mpr hnn), mul_zero]
    · rw [max_eq_right hnp, Real.zero_rpow hqm1.ne', zero_mul]
  have htest := (htrunc um).trans hrhs0
  conv_lhs at htest => rw [← harmonicPosPart_sub_negPart hs₁ u]
  simp only [map_sub, FunLike.coe_sub, Pi.sub_apply] at htest
  have hcross := harmonicShiftedFormCLM_posPart_negPart_nonpos hs₁ lam u
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM hs hlam
  have hc_um := hc₀ um
  rw [mul_assoc, ← sq] at hc_um
  have hum_sq : ‖um‖ ^ 2 ≤ 0 := by
    have hB_um : harmonicShiftedFormCLM hs lam um um ≤ 0 := by linarith
    nlinarith
  have hum0 : um = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hum_sq (sq_nonneg _)))
  have hu_eq : u = up := by
    have h := harmonicPosPart_sub_negPart hs₁ u
    dsimp only [up, um] at hum0 ⊢
    rw [hum0, sub_zero] at h
    exact h.symm
  have hnn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x := by
    rw [hu_eq]
    filter_upwards [harmonicPosPart_toLp_ae hs₁ u] with x hx
    rw [hx]; exact le_max_right _ _
  refine ⟨hnn, fun v ↦ ?_⟩
  rw [← harmonicShiftedFormCLM_apply hs lam u v, htrunc v]
  refine integral_congr_ae ?_
  filter_upwards [hnn] with x hx
  rw [max_eq_left hx, abs_of_nonneg hx]
  by_cases hx0 : u.toFracSobolev.toLp x = 0
  · simp [hx0, Real.zero_rpow hqm1.ne']
  · have hpos : 0 < u.toFracSobolev.toLp x := lt_of_le_of_ne hx (Ne.symm hx0)
    calc (u.toFracSobolev.toLp x) ^ (q - 1) * v.toFracSobolev.toLp x
        = (u.toFracSobolev.toLp x) ^ (q - 2) * (u.toFracSobolev.toLp x) ^ (1 : ℝ) *
            v.toFracSobolev.toLp x := by
          rw [← Real.rpow_add hpos]; congr 2; ring
      _ = (u.toFracSobolev.toLp x) ^ (q - 2) * u.toFracSobolev.toLp x *
            v.toFracSobolev.toLp x := by rw [Real.rpow_one]

/-- **Modulus invariance of ground states**: for `0 < s ≤ 1`,
`hq : IsHarmonicSobolevSubcritical E s q`, and `lam < harmonicFirstEigenvalue E hs`, if `w` is a
harmonic ground state, then `harmonicAbs hs₁ w` is also a nonnegative harmonic ground state. -/
theorem isHarmonicGroundState_harmonicAbs [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {w : HarmonicFracSobolev E hs}
    (hw : IsHarmonicGroundState q lam w) :
    IsHarmonicGroundState q lam (harmonicAbs hs₁ w) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  set u := harmonicAbs hs₁ w
  set B := harmonicShiftedFormCLM (E := E) hs lam
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := isCoercive_harmonicShiftedFormCLM hs hlam
  have hw_neh := isHarmonicWeakSolution_implies_nehari hq0.ne' hw.2.1
  have hQ_pos : 0 < ∫ x : E, |w.toFracSobolev.toLp x| ^ q :=
    integral_abs_rpow_pos_of_ne_zero hq hw.1
  have hu_q_eq : (∫ x : E, |u.toFracSobolev.toLp x| ^ q) =
      ∫ x : E, |w.toFracSobolev.toLp x| ^ q := by
    refine integral_congr_ae ?_
    filter_upwards [harmonicAbs_toLp_ae hs₁ w] with x hx
    rw [hx, abs_abs]
  have hu_ne : u ≠ 0 := fun h0 ↦ by
    rw [h0, InhomogFracSobolev.toFracSobolev_zero, RealFracSobolev.toLp_zero] at hu_q_eq
    have hz : (∫ x : E, |(0 : Lp ℝ 2 (volume : Measure E)) x| ^ q) = 0 := by
      refine (integral_congr_ae ?_).trans (integral_zero E ℝ)
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure E)] with x hx
      rw [hx, Pi.zero_apply, abs_zero, Real.zero_rpow hq0.ne']
    linarith
  have hBw_eq_Q : B w w = ∫ x : E, |w.toFracSobolev.toLp x| ^ q := by
    rw [harmonicShiftedFormCLM_self]
    rw [harmonicNehariFunctional_def] at hw_neh
    linarith
  have hBu_le : B u u ≤ B w w := by
    rw [harmonicShiftedFormCLM_self, harmonicShiftedFormCLM_self, harmonicSchrodingerEnergy_def,
      harmonicSchrodingerEnergy_def, harmonicPotentialEnergy_abs, harmonicMass_abs]
    linarith [harmonicKineticEnergy_abs_le hs₁ w]
  have hBu_pos : 0 < B u u := by
    have hc_u := hc₀ u
    rw [mul_assoc, ← sq] at hc_u
    exact lt_of_lt_of_le (mul_pos hc₀_pos (sq_pos_of_pos (norm_pos_iff.mpr hu_ne))) hc_u
  have hBu_eq : B u u = B w w := by
    have hquot := harmonicActionFunctional_le_nehari_quotient hq.1 hw u
      (by rwa [← harmonicShiftedFormCLM_self]) (hu_q_eq ▸ hQ_pos)
    have hw_act : harmonicActionFunctional q lam w = (1 / 2 - 1 / q) * B w w := by
      rw [harmonicActionFunctional_def, ← harmonicShiftedFormCLM_self, ← hBw_eq_Q]; ring
    rw [hw_act, ← harmonicShiftedFormCLM_self, hu_q_eq, ← hBw_eq_Q, mul_div_assoc] at hquot
    have hdiv := le_of_mul_le_mul_left hquot hcoef
    have hmul : B w w * (B w w) ^ (2 / (q - 2)) ≤ (B u u) ^ (q / (q - 2)) :=
      (le_div_iff₀ (Real.rpow_pos_of_pos (hBw_eq_Q ▸ hQ_pos) _)).mp hdiv
    have hpow_w : B w w * (B w w) ^ (2 / (q - 2)) = (B w w) ^ (q / (q - 2)) := by
      conv_lhs => rw [show B w w * (B w w) ^ (2 / (q - 2)) =
        (B w w) ^ (1 : ℝ) * (B w w) ^ (2 / (q - 2)) by rw [Real.rpow_one]]
      rw [← Real.rpow_add (hBw_eq_Q ▸ hQ_pos)]; congr 1; field_simp [hqm2.ne']; ring
    rw [hpow_w] at hmul
    have hge : B w w ≤ B u u := by
      have hp := Real.rpow_le_rpow (Real.rpow_nonneg (hBw_eq_Q ▸ hQ_pos).le _) hmul
        (div_nonneg hqm2.le hq0.le)
      rwa [← Real.rpow_mul (hBw_eq_Q ▸ hQ_pos).le, ← Real.rpow_mul hBu_pos.le,
        show q / (q - 2) * ((q - 2) / q) = 1 by field_simp [hq0.ne', hqm2.ne'],
        Real.rpow_one, Real.rpow_one] at hp
    exact le_antisymm hBu_le hge
  have hu_act_eq : harmonicActionFunctional q lam u = harmonicActionFunctional q lam w := by
    rw [harmonicActionFunctional_def, harmonicActionFunctional_def, ← harmonicShiftedFormCLM_self,
      ← harmonicShiftedFormCLM_self, hBu_eq, hu_q_eq]
  have hu_weak : IsHarmonicWeakSolution q lam u := fun φ ↦ by
    set g : ℝ → ℝ := fun t ↦ ∫ x : E, |(u + t • φ).toFracSobolev.toLp x| ^ q
    set Q₀ : ℝ := ∫ x : E, |u.toFracSobolev.toLp x| ^ q
    have hQ₀_pos : 0 < Q₀ := hu_q_eq ▸ hQ_pos
    have hg0 : g 0 = Q₀ := by simp [g, Q₀]
    have hBu_Q₀ : B u u = Q₀ := hBu_eq.trans (hBw_eq_Q.trans hu_q_eq.symm)
    have hg_deriv : HasDerivAt g
        (q * ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
          u.toFracSobolev.toLp x * φ.toFracSobolev.toLp x) 0 :=
      hasDerivAt_integral_abs_rpow_harmonic hq u φ
    set num : ℝ → ℝ := fun t ↦ B u u + 2 * t * B u φ + t ^ 2 * B φ φ
    have hnum_eq : ∀ t : ℝ, num t =
        harmonicSchrodingerEnergy (u + t • φ) - lam * harmonicMass (u + t • φ) := fun t ↦ by
      rw [← harmonicShiftedFormCLM_self]
      simp only [num, map_add, map_smul, FunLike.coe_add, Pi.add_apply,
        FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [harmonicShiftedFormCLM_symm hs lam φ u]; ring
    have hnum0 : num 0 = Q₀ := by simp [num, hBu_Q₀]
    have hnum_deriv : HasDerivAt num (2 * B u φ) 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ B u u + 2 * t * B u φ) (2 * B u φ) 0 := by
        simpa using (((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const (B u φ)).const_add (B u u)
      have h2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 * B φ φ) 0 0 := by
        simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (B φ φ)
      exact (h1.add h2).congr_deriv (add_zero _)
    have hnum_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < num t :=
      hnum_deriv.continuousAt.tendsto.eventually (hnum0 ▸ lt_mem_nhds hQ₀_pos)
    have hg_pos : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < g t :=
      hg_deriv.continuousAt.tendsto.eventually (hg0 ▸ lt_mem_nhds hQ₀_pos)
    set R : ℝ → ℝ := fun t ↦ (1 / 2 - 1 / q) * (num t) ^ (q / (q - 2)) / (g t) ^ (2 / (q - 2))
    have hR0 : R 0 = harmonicActionFunctional q lam w := by
      dsimp only [R]
      rw [hnum0, hg0, mul_div_assoc, ← Real.rpow_sub hQ₀_pos,
        show q / (q - 2) - 2 / (q - 2) = 1 by rw [← sub_div, div_self hqm2.ne'],
        Real.rpow_one, ← hu_act_eq, harmonicActionFunctional_def, ← harmonicShiftedFormCLM_self,
        hBu_Q₀]
      dsimp only [Q₀]; ring
    have hR_min : IsLocalMin R 0 := by
      filter_upwards [hnum_pos, hg_pos] with t hnt hgt
      rw [hR0]
      have hle := harmonicActionFunctional_le_nehari_quotient hq.1 hw (u + t • φ)
        (hnum_eq t ▸ hnt) hgt
      rwa [← hnum_eq t] at hle
    set p1 := q / (q - 2)
    set p2 := 2 / (q - 2)
    set Iφ := ∫ x : E, |u.toFracSobolev.toLp x| ^ (q - 2) *
      u.toFracSobolev.toLp x * φ.toFracSobolev.toLp x
    have hd_num : HasDerivAt (fun t ↦ (num t) ^ p1) (p1 * Q₀ ^ (p1 - 1) * (2 * B u φ)) 0 := by
      have hc := (Real.hasDerivAt_rpow_const (p := p1)
        (Or.inl (hnum0 ▸ hQ₀_pos.ne'))).comp 0 hnum_deriv
      exact (hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hnum0])
    have hd_den : HasDerivAt (fun t ↦ (g t) ^ p2) (p2 * Q₀ ^ (p2 - 1) * (q * Iφ)) 0 := by
      have hc := (Real.hasDerivAt_rpow_const (p := p2)
        (Or.inl (hg0 ▸ hQ₀_pos.ne'))).comp 0 hg_deriv
      exact (hc.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by rw [hg0])
    have hden0_ne : (g 0) ^ p2 ≠ 0 := (Real.rpow_pos_of_pos (hg0 ▸ hQ₀_pos) _).ne'
    have hd_R : HasDerivAt R
        ((1 / 2 - 1 / q) * ((p1 * Q₀ ^ (p1 - 1) * (2 * B u φ) * (g 0) ^ p2 -
          (num 0) ^ p1 * (p2 * Q₀ ^ (p2 - 1) * (q * Iφ))) / ((g 0) ^ p2) ^ 2)) 0 := by
      simpa [R, mul_div_assoc] using (hd_num.div hd_den hden0_ne).const_mul (1 / 2 - 1 / q)
    have hz := hR_min.hasDerivAt_eq_zero hd_R
    rw [hnum0, hg0] at hz
    have hden2_ne : (Q₀ ^ p2) ^ 2 ≠ 0 := pow_ne_zero 2 (Real.rpow_pos_of_pos hQ₀_pos _).ne'
    have hz1 : p1 * Q₀ ^ (p1 - 1) * (2 * B u φ) * Q₀ ^ p2 -
        Q₀ ^ p1 * (p2 * Q₀ ^ (p2 - 1) * (q * Iφ)) = 0 :=
      (div_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left hcoef.ne')).resolve_right hden2_ne
    have hp_exp1 : Q₀ ^ (p1 - 1) * Q₀ ^ p2 = Q₀ ^ (p1 + p2 - 1) := by
      rw [← Real.rpow_add hQ₀_pos]; congr 1; ring
    have hp_exp2 : Q₀ ^ p1 * Q₀ ^ (p2 - 1) = Q₀ ^ (p1 + p2 - 1) := by
      rw [← Real.rpow_add hQ₀_pos]; congr 1; ring
    have hfac : p1 * Q₀ ^ (p1 - 1) * (2 * B u φ) * Q₀ ^ p2 -
        Q₀ ^ p1 * (p2 * Q₀ ^ (p2 - 1) * (q * Iφ)) =
        Q₀ ^ (p1 + p2 - 1) * (p1 * (2 * B u φ) - p2 * (q * Iφ)) := by
      calc p1 * Q₀ ^ (p1 - 1) * (2 * B u φ) * Q₀ ^ p2 -
            Q₀ ^ p1 * (p2 * Q₀ ^ (p2 - 1) * (q * Iφ))
          = p1 * (2 * B u φ) * (Q₀ ^ (p1 - 1) * Q₀ ^ p2) -
            p2 * (q * Iφ) * (Q₀ ^ p1 * Q₀ ^ (p2 - 1)) := by ring
        _ = Q₀ ^ (p1 + p2 - 1) * (p1 * (2 * B u φ) - p2 * (q * Iφ)) := by
          rw [hp_exp1, hp_exp2]; ring
    rw [hfac] at hz1
    have hz2 := (mul_eq_zero.mp hz1).resolve_left (Real.rpow_pos_of_pos hQ₀_pos _).ne'
    dsimp only [p1, p2] at hz2
    field_simp [hqm2.ne'] at hz2
    have hBI : B u φ = Iφ := by nlinarith
    rwa [harmonicShiftedFormCLM_apply] at hBI
  refine ⟨hu_ne, hu_weak, fun z hz_ne hz_neh ↦ ?_⟩
  rw [hu_act_eq]
  exact hw.2.2 z hz_ne hz_neh

/-- **Topological nodal sign dichotomy**: if `w` has a continuous representative `f : E → ℝ` and
`|w|` has a strictly positive continuous representative `g : E → ℝ`, then either `0 < w` a.e. or
`0 < -w` a.e. on connected `E`. -/
theorem sign_ae_of_continuous_rep_and_pos_abs {s : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) {w : HarmonicFracSobolev E hs} {f g : E → ℝ}
    (hf_cont : Continuous f) (hf_ae : (w.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f)
    (hg_cont : Continuous g) (hg_pos : ∀ x : E, 0 < g x)
    (hg_ae : ((harmonicAbs hs₁ w).toFracSobolev.toLp : E → ℝ) =ᵐ[volume] g) :
    (∀ᵐ x : E ∂volume, 0 < w.toFracSobolev.toLp x) ∨
      (∀ᵐ x : E ∂volume, 0 < (-w).toFracSobolev.toLp x) := by
  have habs_ae : (fun x : E ↦ |f x|) =ᵐ[volume] g := by
    filter_upwards [hf_ae, harmonicAbs_toLp_ae hs₁ w, hg_ae] with x hfx habs hgx
    rw [← hfx, ← habs, hgx]
  have habs_eq : (fun x : E ↦ |f x|) = g :=
    (Continuous.ae_eq_iff_eq volume (continuous_abs.comp hf_cont) hg_cont).mp habs_ae
  have hne0 : ∀ x : E, f x ≠ 0 := fun x h0 ↦ by
    have hp := hg_pos x
    rw [← habs_eq] at hp
    dsimp only at hp
    simp [h0] at hp
  rcases lt_or_gt_of_ne (hne0 0) with hneg0 | hpos0
  · right
    have hall_neg : ∀ x : E, f x < 0 := fun x ↦ by
      by_contra hge
      have hgt : 0 < f x := lt_of_le_of_ne (not_lt.mp hge) (hne0 x).symm
      have hmem : (0 : ℝ) ∈ Icc (f 0) (f x) := ⟨hneg0.le, hgt.le⟩
      obtain ⟨y, -, hy0⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ x)
        hf_cont.continuousOn hmem
      exact hne0 y hy0
    filter_upwards [Lp.coeFn_neg w.toFracSobolev.toLp, hf_ae] with x hneg hfx
    change 0 < (-w.toFracSobolev).toLp x
    rw [RealFracSobolev.toLp_neg, hneg, Pi.neg_apply, hfx]
    exact neg_pos.mpr (hall_neg x)
  · left
    have hall_pos : ∀ x : E, 0 < f x := fun x ↦ by
      by_contra hle
      have hlt : f x < 0 := lt_of_le_of_ne (not_lt.mp hle) (hne0 x)
      have hmem : (0 : ℝ) ∈ Icc (f x) (f 0) := ⟨hlt.le, hpos0.le⟩
      obtain ⟨y, -, hy0⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ 0)
        hf_cont.continuousOn hmem
      exact hne0 y hy0
    filter_upwards [hf_ae] with x hfx
    rw [hfx]; exact hall_pos x

end PosPartAndModulus

/-! ### 3. Subcritical `L^q → L^{q'}` Nemytskii `C¹` Calculus and Birman–Schwinger Resolvents -/

section NemytskiiAndResolvent

/-- Conjugate exponent `q' = q / (q - 1)` for `q > 2`. -/
abbrev conjPowerExp (q : ℝ) : ℝ := q / (q - 1)

theorem conjPowerExp_def (q : ℝ) : conjPowerExp q = q / (q - 1) := rfl

/-- Scalar kernel interface for subcritical `(q - 1)`-homogeneous Nemytskii maps `L^q → L^{q'}`. -/
structure IsSubcritNemytskiiKernel (q : ℝ) (φ φ' : ℝ → ℝ) : Prop where
  hq : 2 < q
  cont_φ : Continuous φ
  cont_φ' : Continuous φ'
  hasDeriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t
  bound_φ : ∀ t : ℝ, |φ t| ≤ |t| ^ (q - 1)
  bound_φ' : ∀ t : ℝ, |φ' t| ≤ (q - 1) * |t| ^ (q - 2)
  holder_φ' : ∀ a b : ℝ,
    |φ' a - φ' b| ≤
      if q ≤ 3 then (q - 1) * |a - b| ^ (q - 2)
      else (q - 1) * (q - 2) * (|a| + |b|) ^ (q - 3) * |a - b|

private lemma rpow_sub_le_rpow_abs_sub {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ |a - b| ^ p := by
  have subadd : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → (x + y) ^ p ≤ x ^ p + y ^ p := fun x y hx hy ↦ by
    by_cases hx0 : x = 0
    · simp [hx0, Real.zero_rpow hp0.ne']
    by_cases hy0 : y = 0
    · simp [hy0, Real.zero_rpow hp0.ne']
    have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    have hpos : 0 < x + y := add_pos hx_pos hy_pos
    have h1 : x / (x + y) ≤ (x / (x + y)) ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (div_pos hx_pos hpos) (div_le_one_of_le₀ (by linarith) hpos.le) hp1
    have h2 : y / (x + y) ≤ (y / (x + y)) ^ p := by
      simpa [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge
        (div_pos hy_pos hpos) (div_le_one_of_le₀ (by linarith) hpos.le) hp1
    have hsum : 1 ≤ (x / (x + y)) ^ p + (y / (x + y)) ^ p := by
      have hadd : x / (x + y) + y / (x + y) = 1 := by rw [← add_div, div_self hpos.ne']
      linarith
    rwa [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, ← add_div,
      one_le_div (Real.rpow_pos_of_pos hpos p)] at hsum
  rcases le_total a b with hab | hba
  · have h1 : b ^ p ≤ (b - a) ^ p + a ^ p := by
      simpa [sub_add_cancel] using subadd (b - a) a (sub_nonneg.mpr hab) ha
    rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab hp0.le)),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub]
    linarith
  · have h1 : a ^ p ≤ (a - b) ^ p + b ^ p := by
      simpa [sub_add_cancel] using subadd (a - b) b (sub_nonneg.mpr hba) hb
    rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hb hba hp0.le)),
      abs_of_nonneg (sub_nonneg.mpr hba)]
    linarith

private lemma rpow_sub_le_mul_abs_sub_of_one_lt {p : ℝ} (hp1 : 1 < p)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |a ^ p - b ^ p| ≤ p * (a + b) ^ (p - 1) * |a - b| := by
  have hp1_pos : 0 < p - 1 := sub_pos.mpr hp1
  wlog hab : a ≤ b generalizing a b
  · simpa [abs_sub_comm, add_comm] using this hb ha (le_of_not_ge hab)
  by_cases heq : a = b
  · simp [heq]
  have hlt : a < b := lt_of_le_of_ne hab heq
  have hd : ∀ x ∈ Ioo a b, HasDerivAt (fun t : ℝ ↦ t ^ p) (p * x ^ (p - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_le_of_lt ha hx.1).ne')
  have hc : ContinuousOn (fun t : ℝ ↦ t ^ p) (Icc a b) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ p)).continuousOn
  obtain ⟨c, hc_mem, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ p)
    (fun x ↦ p * x ^ (p - 1)) hlt hc fun x hx ↦ hd x hx
  have hdiff : b ^ p - a ^ p = p * c ^ (p - 1) * (b - a) :=
    ((eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hmvt).symm
  rw [abs_of_nonpos (sub_nonpos.mpr (Real.rpow_le_rpow ha hab (by linarith))),
    abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, neg_sub, hdiff]
  have hc_le : c ≤ a + b := by linarith [hc_mem.2, ha]
  have hrp : c ^ (p - 1) ≤ (a + b) ^ (p - 1) :=
    Real.rpow_le_rpow (le_trans ha hc_mem.1.le) hc_le hp1_pos.le
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity))
    (sub_nonneg.mpr hab)

/-- Signed power kernel `t ↦ |t|^{q-2} t` satisfies `IsSubcritNemytskiiKernel`. -/
theorem isSubcritNemytskiiKernel_power {q : ℝ} (hq : 2 < q) :
    IsSubcritNemytskiiKernel q (fun t ↦ |t| ^ (q - 2) * t)
      (fun t ↦ (q - 1) * |t| ^ (q - 2)) := by
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq
  have hqm1 : 0 < q - 1 := by linarith
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_abs.rpow_const fun _ ↦ Or.inr hqm2.le).mul continuous_id
  · exact continuous_const.mul (continuous_abs.rpow_const fun _ ↦ Or.inr hqm2.le)
  · intro r
    by_cases hr0 : r = 0
    · subst hr0
      rw [abs_zero, Real.zero_rpow hqm2.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
        have h0 := (continuous_abs.rpow_const fun _ ↦ Or.inr hqm2.le).tendsto 0
        rw [abs_zero, Real.zero_rpow hqm2.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
        abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _),
        mul_left_comm |t|⁻¹, inv_mul_cancel₀ (abs_pos.mpr ht).ne', mul_one]
    · rcases lt_or_gt_of_ne hr0 with hneg | hpos
      · have hc := ((Real.hasDerivAt_rpow_const (p := q - 1)
            (Or.inl (neg_pos.mpr hneg).ne')).comp r (hasDerivAt_neg r)).neg
        refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [gt_mem_nhds hneg] with s hs
          change |s| ^ (q - 2) * s = -((-s) ^ (q - 1))
          rw [abs_of_neg hs, show q - 1 = (q - 2) + 1 by ring,
            Real.rpow_add (neg_pos.mpr hs), Real.rpow_one]; ring
        · rw [show q - 1 - 1 = q - 2 by ring, abs_of_neg hneg]; ring
      · have hc := Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hpos.ne')
        refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
        · filter_upwards [lt_mem_nhds hpos] with s hs
          rw [abs_of_pos hs, show q - 1 = (q - 2) + 1 by ring,
            Real.rpow_add hs, Real.rpow_one]
        · rw [show q - 1 - 1 = q - 2 by ring, abs_of_pos hpos]
  · intro t
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
    by_cases ht0 : t = 0
    · simp [ht0, Real.zero_rpow hqm1.ne']
    · exact le_of_eq <| calc
        |t| ^ (q - 2) * |t| = |t| ^ (q - 2) * |t| ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = |t| ^ (q - 1) := by rw [← Real.rpow_add (abs_pos.mpr ht0)]; congr 1; ring
  · intro t
    rw [abs_mul, abs_of_pos hqm1, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg t) _)]
  · intro a b
    rw [← mul_sub, abs_mul, abs_of_pos hqm1]
    split_ifs with hq3
    · have h1 := rpow_sub_le_rpow_abs_sub hqm2 (by linarith) (abs_nonneg a) (abs_nonneg b)
      have h2 := Real.rpow_le_rpow (abs_nonneg _) (abs_abs_sub_abs_le_abs_sub a b) hqm2.le
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hqm1.le
    · have hp1 : 1 < q - 2 := by linarith
      have h1 := rpow_sub_le_mul_abs_sub_of_one_lt hp1 (abs_nonneg a) (abs_nonneg b)
      rw [show q - 2 - 1 = q - 3 by ring] at h1
      have h2 : |(|a| - |b|)| ≤ |a - b| := abs_abs_sub_abs_le_abs_sub a b
      calc (q - 1) * |(|a| ^ (q - 2) - |b| ^ (q - 2))|
          ≤ (q - 1) * ((q - 2) * (|a| + |b|) ^ (q - 3) * |a - b|) :=
            mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))) hqm1.le
        _ = (q - 1) * (q - 2) * (|a| + |b|) ^ (q - 3) * |a - b| := by ring

/-- Truncated positive power kernel `t ↦ (max t 0)^{q-1}` satisfies `IsSubcritNemytskiiKernel`. -/
theorem isSubcritNemytskiiKernel_trunc {q : ℝ} (hq : 2 < q) :
    IsSubcritNemytskiiKernel q (fun t ↦ (max t 0) ^ (q - 1))
      (fun t ↦ (q - 1) * (max t 0) ^ (q - 2)) := by
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq
  have hqm1 : 0 < q - 1 := by linarith
  refine ⟨hq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hqm1.le
  · exact continuous_const.mul
      ((continuous_id.max continuous_const).rpow_const fun _ ↦ Or.inr hqm2.le)
  · intro r
    rcases lt_trichotomy r 0 with hneg | rfl | hpos
    · rw [max_eq_right hneg.le, Real.zero_rpow hqm2.ne', mul_zero]
      refine (hasDerivAt_const r (0 : ℝ)).congr_of_eventuallyEq ?_
      filter_upwards [gt_mem_nhds hneg] with s hs
      rw [max_eq_right hs.le, Real.zero_rpow hqm1.ne']
    · rw [max_self, Real.zero_rpow hqm2.ne', mul_zero, hasDerivAt_iff_tendsto_slope_zero]
      have hlim : Tendsto (fun t : ℝ ↦ |t| ^ (q - 2)) (𝓝[≠] 0) (𝓝 0) := by
        have h0 := (continuous_abs.rpow_const fun _ ↦ Or.inr hqm2.le).tendsto 0
        rw [abs_zero, Real.zero_rpow hqm2.ne'] at h0
        exact h0.mono_left nhdsWithin_le_nhds
      refine squeeze_zero_norm' ?_ hlim
      filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
      rw [zero_add, max_self, Real.zero_rpow hqm1.ne', sub_zero, smul_eq_mul, Real.norm_eq_abs]
      rcases lt_or_gt_of_ne ht with hlt | hgt
      · rw [max_eq_right hlt.le, Real.zero_rpow hqm1.ne', mul_zero, abs_zero]
        positivity
      · rw [max_eq_left hgt.le, abs_mul, abs_inv, abs_of_pos hgt,
          abs_of_pos (Real.rpow_pos_of_pos hgt _), show q - 1 = 1 + (q - 2) by ring,
          Real.rpow_add hgt, Real.rpow_one, inv_mul_cancel_left₀ hgt.ne']
    · have hc := Real.hasDerivAt_rpow_const (p := q - 1) (Or.inl hpos.ne')
      refine (hc.congr_of_eventuallyEq ?_).congr_deriv ?_
      · filter_upwards [lt_mem_nhds hpos] with s hs
        rw [max_eq_left hs.le]
      · rw [show q - 1 - 1 = q - 2 by ring, max_eq_left hpos.le]
  · intro t
    rw [abs_of_nonneg (Real.rpow_nonneg (le_max_right t 0) _)]
    exact Real.rpow_le_rpow (le_max_right t 0) (max_le (le_abs_self t) (abs_nonneg t)) hqm1.le
  · intro t
    rw [abs_mul, abs_of_pos hqm1, abs_of_nonneg (Real.rpow_nonneg (le_max_right t 0) _)]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (le_max_right t 0) (max_le (le_abs_self t) (abs_nonneg t)) hqm2.le)
      hqm1.le
  · intro a b
    have hmax_lip : |max a 0 - max b 0| ≤ |a - b| := by
      rcases le_total 0 a with ha | ha <;> rcases le_total 0 b with hb | hb
      · rw [max_eq_left ha, max_eq_left hb]
      · rw [max_eq_left ha, max_eq_right hb, sub_zero, abs_of_nonneg ha,
          abs_of_nonneg (by linarith)]; linarith
      · rw [max_eq_right ha, max_eq_left hb, zero_sub, abs_neg, abs_of_nonneg hb,
          abs_of_nonpos (by linarith)]; linarith
      · rw [max_eq_right ha, max_eq_right hb]; simp
    have hmax_sum : max a 0 + max b 0 ≤ |a| + |b| :=
      add_le_add (max_le (le_abs_self a) (abs_nonneg a)) (max_le (le_abs_self b) (abs_nonneg b))
    rw [← mul_sub, abs_mul, abs_of_pos hqm1]
    split_ifs with hq3
    · have h1 := rpow_sub_le_rpow_abs_sub hqm2 (by linarith) (le_max_right a 0) (le_max_right b 0)
      have h2 := Real.rpow_le_rpow (abs_nonneg _) hmax_lip hqm2.le
      exact mul_le_mul_of_nonneg_left (h1.trans h2) hqm1.le
    · have hp1 : 1 < q - 2 := by linarith
      have h1 := rpow_sub_le_mul_abs_sub_of_one_lt hp1 (le_max_right a 0) (le_max_right b 0)
      rw [show q - 2 - 1 = q - 3 by ring] at h1
      have h3 : (max a 0 + max b 0) ^ (q - 3) ≤ (|a| + |b|) ^ (q - 3) :=
        Real.rpow_le_rpow (add_nonneg (le_max_right a 0) (le_max_right b 0)) hmax_sum (by linarith)
      have hstep : |max a 0 ^ (q - 2) - max b 0 ^ (q - 2)| ≤
          (q - 2) * (|a| + |b|) ^ (q - 3) * |a - b| :=
        h1.trans (mul_le_mul (mul_le_mul_of_nonneg_left h3 (by positivity)) hmax_lip
          (abs_nonneg _) (by positivity))
      calc (q - 1) * |max a 0 ^ (q - 2) - max b 0 ^ (q - 2)|
          ≤ (q - 1) * ((q - 2) * (|a| + |b|) ^ (q - 3) * |a - b|) :=
            mul_le_mul_of_nonneg_left hstep hqm1.le
        _ = (q - 1) * (q - 2) * (|a| + |b|) ^ (q - 3) * |a - b| := by ring

theorem fact_one_le_conjPowerExp {q : ℝ} (hq : 2 < q) :
    Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal ((one_le_div (by linarith)).mpr (by linarith))

theorem fact_one_le_ofReal_q {q : ℝ} (hq : 2 < q) :
    Fact (1 ≤ ENNReal.ofReal q) := by
  refine ⟨?_⟩
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma norm_lp_rpow_eq_lintegral {p : ℝ} (hp : 0 < p)
    (w : Lp ℝ (ENNReal.ofReal p) (volume : Measure E)) :
    ∫⁻ x : E, ENNReal.ofReal (|w x| ^ p) = ENNReal.ofReal (‖w‖ ^ p) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp).ne'
  have hp_to : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have heq : eLpNorm w (ENNReal.ofReal p) volume ^ p =
      ∫⁻ x : E, ENNReal.ofReal (|w x| ^ p) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top
      (Lp.aestronglyMeasurable w), hp_to, one_div, ← ENNReal.rpow_mul,
      inv_mul_cancel₀ hp.ne', ENNReal.rpow_one]
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp.le]
  rw [Lp.norm_def, ENNReal.toReal_rpow,
    ENNReal.ofReal_toReal (ENNReal.rpow_ne_top_of_nonneg hp.le (Lp.eLpNorm_ne_top w)), heq]

theorem toLp_conj_bound {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {f : E → ℝ} (hf_meas : AEStronglyMeasurable f volume) {C : ℝ} (hC : 0 ≤ C)
    {w h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)}
    (hpt : ∀ᵐ x : E ∂volume, |f x| ≤ C * |w x| ^ (q - 2) * |h x|) :
    ∃ hf_mem : MemLp f (ENNReal.ofReal (conjPowerExp q)) volume,
      ‖hf_mem.toLp f‖ ≤ C * ‖w‖ ^ (q - 2) * ‖h‖ := by
  have hq0 : 0 < q := by linarith
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq
  have hqm1 : 0 < q - 1 := by linarith
  set q' := conjPowerExp q
  have hq'_pos : 0 < q' := div_pos hq0 hqm1
  have hq'_ne0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'_pos).ne'
  have hq'_to : (ENNReal.ofReal q').toReal = q' := ENNReal.toReal_ofReal hq'_pos.le
  have htriple : Real.HolderTriple (q / (q - 2)) q q' := by
    refine ⟨?_, div_pos hq0 hqm2, hq0⟩
    dsimp only [q', conjPowerExp]
    field_simp [hq0.ne', hqm2.ne', hqm1.ne']; ring
  set F : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|w x| ^ (q - 2))
  set G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |h x|
  have hF_m : AEMeasurable F volume :=
    ((Lp.aestronglyMeasurable w).norm.aemeasurable.pow_const (q - 2)).ennreal_ofReal
  have hG_m : AEMeasurable G volume := (Lp.aestronglyMeasurable h).norm.aemeasurable.ennreal_ofReal
  have hhold := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr htriple volume hF_m hG_m
  have hF_int : (∫⁻ x : E, F x ^ (q / (q - 2))) = ENNReal.ofReal (‖w‖ ^ q) := by
    rw [← norm_lp_rpow_eq_lintegral hq0 w]
    refine lintegral_congr fun x ↦ ?_
    dsimp only [F]
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg hq0.le hqm2.le), ← Real.rpow_mul (abs_nonneg _),
      mul_div_cancel₀ _ hqm2.ne']
  have hG_int : (∫⁻ x : E, G x ^ q) = ENNReal.ofReal (‖h‖ ^ q) := by
    rw [← norm_lp_rpow_eq_lintegral hq0 h]
    exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le
  rw [hF_int, hG_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← Real.rpow_mul (norm_nonneg w), ← Real.rpow_mul (norm_nonneg h),
    show q * (1 / (q / (q - 2))) = q - 2 by field_simp [hq0.ne', hqm2.ne'],
    show q * (1 / q) = 1 by field_simp [hq0.ne'], Real.rpow_one,
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg w) _)] at hhold
  have hpoint_enn : ∀ᵐ x : E ∂volume,
      ‖f x‖ₑ ^ q' ≤ ENNReal.ofReal (C ^ q') * ((F * G) x ^ q') := by
    filter_upwards [hpt] with x hx
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'_pos.le]
    have hrhs := Real.rpow_le_rpow (abs_nonneg _) hx hq'_pos.le
    rw [Real.mul_rpow (mul_nonneg hC (Real.rpow_nonneg (abs_nonneg _) _)) (abs_nonneg _),
      Real.mul_rpow hC (Real.rpow_nonneg (abs_nonneg _) _)] at hrhs
    refine (ENNReal.ofReal_le_ofReal hrhs).trans_eq ?_
    dsimp only [F, G, Pi.mul_apply]
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) hq'_pos.le,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'_pos.le]
    ring
  have hel_le : eLpNorm f (ENNReal.ofReal q') volume ≤
      ENNReal.ofReal (C * ‖w‖ ^ (q - 2) * ‖h‖) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'_ne0 ENNReal.ofReal_ne_top hf_meas, hq'_to]
    have hlint := (lintegral_mono_ae hpoint_enn).trans_eq
      (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
    have hrp := ENNReal.rpow_le_rpow hlint (one_div_nonneg.mpr hq'_pos.le)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq'_pos.le),
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC _) (one_div_nonneg.mpr hq'_pos.le),
      ← Real.rpow_mul hC, mul_one_div_cancel hq'_pos.ne', Real.rpow_one] at hrp
    exact hrp.trans ((mul_le_mul_of_nonneg_left hhold bot_le).trans_eq
      (by rw [← ENNReal.ofReal_mul hC, mul_assoc]))
  have hmem : MemLp f (ENNReal.ofReal q') volume :=
    (memLp_iff_eLpNorm_of_ne_zero hq'_ne0).mpr (hel_le.trans_lt ENNReal.ofReal_lt_top)
  refine ⟨hmem, ?_⟩
  rw [Lp.norm_toLp]
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) hel_le

/-- `L^q → L^{q'}` Nemytskii operator associated to a kernel `IsSubcritNemytskiiKernel q φ φ'`. -/
def nemytskiiMap {q : ℝ} {φ φ' : ℝ → ℝ} (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) :=
  (toLp_conj_bound hK.hq (hK.cont_φ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
    zero_le_one (w := w) (h := w) (.of_forall fun x ↦ by
      have hb := hK.bound_φ (w x)
      rw [one_mul]
      by_cases hx0 : w x = 0
      · simpa [hx0, Real.zero_rpow (by linarith [hK.hq] : q - 1 ≠ 0)] using hb
      · exact hb.trans_eq <| calc
          |w x| ^ (q - 1) = |w x| ^ (q - 2) * |w x| ^ (1 : ℝ) := by
            rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
          _ = |w x| ^ (q - 2) * |w x| := by rw [Real.rpow_one])).1.toLp (fun x ↦ φ (w x))

theorem nemytskiiMap_coeFn_ae {q : ℝ} {φ φ' : ℝ → ℝ} (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    (nemytskiiMap hK w : E → ℝ) =ᵐ[volume] fun x : E ↦ φ (w x) :=
  MemLp.coeFn_toLp _

theorem norm_nemytskiiMap_le {q : ℝ} {φ φ' : ℝ → ℝ} (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)]
    (w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    ‖nemytskiiMap hK w‖ ≤ ‖w‖ ^ (q - 1) := by
  have h := (toLp_conj_bound hK.hq
    (hK.cont_φ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w))
    zero_le_one (w := w) (h := w) (.of_forall fun x ↦ by
      have hb := hK.bound_φ (w x)
      rw [one_mul]
      by_cases hx0 : w x = 0
      · simpa [hx0, Real.zero_rpow (by linarith [hK.hq] : q - 1 ≠ 0)] using hb
      · exact hb.trans_eq <| calc
          |w x| ^ (q - 1) = |w x| ^ (q - 2) * |w x| ^ (1 : ℝ) := by
            rw [← Real.rpow_add (abs_pos.mpr hx0)]; congr 1; ring
          _ = |w x| ^ (q - 2) * |w x| := by rw [Real.rpow_one])).2
  have hn : 1 * ‖w‖ ^ (q - 2) * ‖w‖ = ‖w‖ ^ (q - 1) := by
    rw [one_mul]
    by_cases hw0 : ‖w‖ = 0
    · rw [hw0, mul_zero, Real.zero_rpow (by linarith [hK.hq] : q - 1 ≠ 0)]
    · have hp : 0 < ‖w‖ := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw0)
      calc ‖w‖ ^ (q - 2) * ‖w‖ = ‖w‖ ^ (q - 2) * ‖w‖ ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = ‖w‖ ^ (q - 1) := by rw [← Real.rpow_add hp]; congr 1; ring
  exact h.trans_eq hn

/-- Linearized Nemytskii operator `h ↦ (x ↦ φ'(w x) * h x)` in `L^q(E) →L[ℝ] L^{q'}(E)`. -/
def nemytskiiDerivCLM {q : ℝ} {φ φ' : ℝ → ℝ} (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (w : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    Lp ℝ (ENNReal.ofReal q) (volume : Measure E) →L[ℝ]
      Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) :=
  let rawMem (h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
      MemLp (fun x ↦ φ' (w x) * h x) (ENNReal.ofReal (conjPowerExp q)) volume :=
    (toLp_conj_bound hK.hq (f := fun x ↦ φ' (w x) * h x)
      ((hK.cont_φ'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).mul
        (Lp.aestronglyMeasurable h))
      (by linarith [hK.hq] : 0 ≤ q - 1) (w := w) (h := h)
      (.of_forall fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hK.bound_φ' (w x)) (abs_nonneg _))).1
  LinearMap.mkContinuous
    { toFun := fun h ↦ (rawMem h).toLp (fun x ↦ φ' (w x) * h x)
      map_add' := fun h₁ h₂ ↦ Lp.ext <| by
        filter_upwards [MemLp.coeFn_toLp (rawMem (h₁ + h₂)),
          Lp.coeFn_add ((rawMem h₁).toLp _) ((rawMem h₂).toLp _),
          MemLp.coeFn_toLp (rawMem h₁), MemLp.coeFn_toLp (rawMem h₂),
          Lp.coeFn_add h₁ h₂] with x ha hb hc hd he
        rw [ha, hb, Pi.add_apply, hc, hd, he, Pi.add_apply, mul_add]
      map_smul' := fun c h ↦ Lp.ext <| by
        rw [RingHom.id_apply]
        filter_upwards [MemLp.coeFn_toLp (rawMem (c • h)),
          Lp.coeFn_smul c ((rawMem h).toLp _),
          MemLp.coeFn_toLp (rawMem h), Lp.coeFn_smul c h] with x ha hb hc hd
        rw [ha, hb, Pi.smul_apply, hc, hd, Pi.smul_apply, smul_eq_mul, smul_eq_mul]; ring }
    ((q - 1) * ‖w‖ ^ (q - 2))
    fun h ↦ (toLp_conj_bound hK.hq (f := fun x ↦ φ' (w x) * h x)
      ((hK.cont_φ'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).mul
        (Lp.aestronglyMeasurable h))
      (by linarith [hK.hq] : 0 ≤ q - 1) (w := w) (h := h)
      (.of_forall fun x ↦ by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_right (hK.bound_φ' (w x)) (abs_nonneg _))).2

theorem nemytskiiDerivCLM_coeFn_ae {q : ℝ} {φ φ' : ℝ → ℝ} (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (w h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    (nemytskiiDerivCLM hK w h : E → ℝ) =ᵐ[volume] fun x : E ↦ φ' (w x) * h x := by
  unfold nemytskiiDerivCLM
  simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  exact MemLp.coeFn_toLp _

private lemma norm_holder_triple_bound {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)]
    {f : E → ℝ} (hf_m : AEStronglyMeasurable f volume)
    (S D h : Lp ℝ (ENNReal.ofReal q) (volume : Measure E))
    (hpt : ∀ᵐ x : E ∂volume,
      |f x| ≤
        (if q ≤ 3 then (q - 1) * |D x| ^ (q - 2)
         else (q - 1) * (q - 2) * |S x| ^ (q - 3) * |D x|) * |h x|) :
    ∃ hf_mem : MemLp f (ENNReal.ofReal (conjPowerExp q)) volume,
      ‖hf_mem.toLp f‖ ≤
        (if q ≤ 3 then (q - 1) * ‖D‖ ^ (q - 2)
         else (q - 1) * (q - 2) * ‖S‖ ^ (q - 3) * ‖D‖) * ‖h‖ := by
  have hqm1 : 0 ≤ q - 1 := by linarith
  split_ifs with hq3
  · refine toLp_conj_bound hq hf_m hqm1 (w := D) (h := h) ?_
    filter_upwards [hpt] with x hx
    simpa only [hq3, ↓reduceIte] using hx
  · have hq0 : 0 < q := by linarith
    have hq3_pos : 0 < q - 3 := by linarith
    have hqm2 : 0 < q - 2 := by linarith
    set q' := conjPowerExp q
    have hq'_pos : 0 < q' := div_pos hq0 (by linarith)
    have hq'_ne0 : ENNReal.ofReal q' ≠ 0 := (ENNReal.ofReal_pos.mpr hq'_pos).ne'
    have hq'_to : (ENNReal.ofReal q').toReal = q' := ENNReal.toReal_ofReal hq'_pos.le
    set A : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (|S x| ^ (q - 3))
    set B : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |D x|
    set G : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |h x|
    have hA_m : AEMeasurable A volume :=
      ((Lp.aestronglyMeasurable S).norm.aemeasurable.pow_const (q - 3)).ennreal_ofReal
    have hB_m : AEMeasurable B volume :=
      (Lp.aestronglyMeasurable D).norm.aemeasurable.ennreal_ofReal
    have hG_m : AEMeasurable G volume :=
      (Lp.aestronglyMeasurable h).norm.aemeasurable.ennreal_ofReal
    have ht1 : Real.HolderTriple (q / (q - 3)) q (q / (q - 2)) := by
      refine ⟨?_, div_pos hq0 hq3_pos, hq0⟩
      field_simp [hq0.ne', hq3_pos.ne', hqm2.ne']; ring
    have ht2 : Real.HolderTriple (q / (q - 2)) q q' := by
      refine ⟨?_, div_pos hq0 hqm2, hq0⟩
      dsimp only [q', conjPowerExp]
      field_simp [hq0.ne', hqm2.ne', (by linarith : q - 1 ≠ 0)]; ring
    have hh1 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr ht1 volume hA_m hB_m
    have hh2 := ENNReal.lintegral_Lp_mul_le_Lq_mul_Lr ht2 volume (hA_m.mul hB_m) hG_m
    have hA_int : (∫⁻ x : E, A x ^ (q / (q - 3))) = ENNReal.ofReal (‖S‖ ^ q) := by
      rw [← norm_lp_rpow_eq_lintegral hq0 S]
      refine lintegral_congr fun x ↦ ?_
      dsimp only [A]
      rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (by positivity),
        ← Real.rpow_mul (abs_nonneg _), mul_div_cancel₀ _ hq3_pos.ne']
    have hB_int : (∫⁻ x : E, B x ^ q) = ENNReal.ofReal (‖D‖ ^ q) := by
      rw [← norm_lp_rpow_eq_lintegral hq0 D]
      exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le
    have hG_int : (∫⁻ x : E, G x ^ q) = ENNReal.ofReal (‖h‖ ^ q) := by
      rw [← norm_lp_rpow_eq_lintegral hq0 h]
      exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le
    rw [hA_int, hB_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg S), ← Real.rpow_mul (norm_nonneg D),
      show q * (1 / (q / (q - 3))) = q - 3 by field_simp [hq0.ne', hq3_pos.ne'],
      show q * (1 / q) = 1 by field_simp [hq0.ne'], Real.rpow_one,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg S) _)] at hh1
    rw [hG_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg h), show q * (1 / q) = 1 by field_simp [hq0.ne'],
      Real.rpow_one] at hh2
    have hh_comb : (∫⁻ x : E, ((A * B) * G) x ^ q') ^ (1 / q') ≤
        ENNReal.ofReal (‖S‖ ^ (q - 3) * ‖D‖ * ‖h‖) :=
      hh2.trans ((mul_le_mul_of_nonneg_right hh1 bot_le).trans_eq
        (ENNReal.ofReal_mul (by positivity)).symm)
    set C₀ := (q - 1) * (q - 2)
    have hC₀ : 0 ≤ C₀ := by positivity
    have hpoint_enn : ∀ᵐ x : E ∂volume,
        ‖f x‖ₑ ^ q' ≤ ENNReal.ofReal (C₀ ^ q') * (((A * B) * G) x ^ q') := by
      filter_upwards [hpt] with x hx
      simp only [hq3, ↓reduceIte] at hx
      have hx' : |f x| ≤ C₀ * |S x| ^ (q - 3) * |D x| * |h x| := by
        dsimp only [C₀]; linarith
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'_pos.le]
      have hrhs := Real.rpow_le_rpow (abs_nonneg _) hx' hq'_pos.le
      rw [Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow (by positivity) (abs_nonneg _),
        Real.mul_rpow hC₀ (by positivity)] at hrhs
      refine (ENNReal.ofReal_le_ofReal hrhs).trans_eq ?_
      dsimp only [A, B, G, Pi.mul_apply]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
        ENNReal.mul_rpow_of_nonneg _ _ hq'_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hq'_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'_pos.le,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'_pos.le]
      ring
    have hel_le : eLpNorm f (ENNReal.ofReal q') volume ≤
        ENNReal.ofReal (C₀ * ‖S‖ ^ (q - 3) * ‖D‖ * ‖h‖) := by
      rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hq'_ne0 ENNReal.ofReal_ne_top hf_m, hq'_to]
      have hlint := (lintegral_mono_ae hpoint_enn).trans_eq
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
      have hrp := ENNReal.rpow_le_rpow hlint (one_div_nonneg.mpr hq'_pos.le)
      rw [ENNReal.mul_rpow_of_nonneg _ _ (one_div_nonneg.mpr hq'_pos.le),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) (one_div_nonneg.mpr hq'_pos.le),
        ← Real.rpow_mul hC₀, mul_one_div_cancel hq'_pos.ne', Real.rpow_one] at hrp
      exact hrp.trans ((mul_le_mul_of_nonneg_left hh_comb bot_le).trans_eq
        (by rw [← ENNReal.ofReal_mul hC₀]; ring_nf))
    have hmem : MemLp f (ENNReal.ofReal q') volume :=
      (memLp_iff_eLpNorm_of_ne_zero hq'_ne0).mpr (hel_le.trans_lt ENNReal.ofReal_lt_top)
    refine ⟨hmem, ?_⟩
    rw [Lp.norm_toLp]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hel_le

private lemma norm_abs_toLp_eq {p : ℝ}
    (u : Lp ℝ (ENNReal.ofReal p) (volume : Measure E)) :
    ‖(Lp.memLp u).abs.toLp _‖ = ‖u‖ := by
  rw [Lp.norm_toLp, Lp.norm_def]; congr 1
  exact eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable u).norm
    (Lp.aestronglyMeasurable u) (.of_forall fun _ ↦ by simp)

/-- Norm continuity of `w ↦ nemytskiiDerivCLM hK w`. -/
theorem continuous_nemytskiiDerivCLM {q : ℝ} {φ φ' : ℝ → ℝ}
    (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    Continuous (nemytskiiDerivCLM (E := E) hK) := by
  rw [continuous_iff_continuousAt]
  intro w₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hqm2 : 0 < q - 2 := sub_pos.mpr hK.hq
  have hqm1 : 0 < q - 1 := by linarith [hK.hq]
  have hop : ∀ w, ‖nemytskiiDerivCLM hK w - nemytskiiDerivCLM hK w₀‖ ≤
      if q ≤ 3 then (q - 1) * ‖w - w₀‖ ^ (q - 2)
      else (q - 1) * (q - 2) * (‖w‖ + ‖w₀‖) ^ (q - 3) * ‖w - w₀‖ := fun w ↦ by
    have hbound_nn : 0 ≤
        if q ≤ 3 then (q - 1) * ‖w - w₀‖ ^ (q - 2)
        else (q - 1) * (q - 2) * (‖w‖ + ‖w₀‖) ^ (q - 3) * ‖w - w₀‖ := by
      split_ifs with hq3
      · positivity
      · have : 0 < q - 3 := by linarith
        positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hbound_nn fun h ↦ ?_
    set S := (Lp.memLp w).abs.toLp _ + (Lp.memLp w₀).abs.toLp _
    have hS_norm : ‖S‖ ≤ ‖w‖ + ‖w₀‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_abs_toLp_eq, norm_abs_toLp_eq])
    obtain ⟨hm, hle⟩ := norm_holder_triple_bound hK.hq
      (f := fun x ↦ (φ' (w x) - φ' (w₀ x)) * h x)
      (((hK.cont_φ'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w)).sub
        (hK.cont_φ'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w₀))).mul
        (Lp.aestronglyMeasurable h))
      S (w - w₀) h (by
        filter_upwards [Lp.coeFn_add ((Lp.memLp w).abs.toLp _) ((Lp.memLp w₀).abs.toLp _),
          MemLp.coeFn_toLp (Lp.memLp w).abs, MemLp.coeFn_toLp (Lp.memLp w₀).abs,
          Lp.coeFn_sub w w₀] with x hs1 hs2 hs3 hsub
        have hS_eq : |S x| = |w x| + |w₀ x| := by
          rw [hs1, Pi.add_apply, hs2, hs3]
          exact abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
        rw [abs_mul, hS_eq, hsub, Pi.sub_apply]
        exact mul_le_mul_of_nonneg_right (hK.holder_φ' (w x) (w₀ x)) (abs_nonneg _))
    have heq : nemytskiiDerivCLM hK w h - nemytskiiDerivCLM hK w₀ h = hm.toLp _ := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (nemytskiiDerivCLM hK w h) (nemytskiiDerivCLM hK w₀ h),
        nemytskiiDerivCLM_coeFn_ae hK w h, nemytskiiDerivCLM_coeFn_ae hK w₀ h,
        MemLp.coeFn_toLp hm] with x h1 h2 h3 h4
      rw [h1, Pi.sub_apply, h2, h3, h4, sub_mul]
    rw [FunLike.coe_sub, Pi.sub_apply, heq]
    refine hle.trans ?_
    split_ifs with hq3
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg S) hS_norm (by linarith))
          (by positivity)) (norm_nonneg _)) (norm_nonneg _)
  by_cases hq3 : q ≤ 3
  · have hlim : Tendsto (fun r : ℝ ↦ (q - 1) * r ^ (q - 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hqm2.ne'] using
        ((Real.continuous_rpow_const hqm2.le).tendsto 0).const_mul (q - 1)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim ε hε
    refine ⟨δ, hδ_pos, fun {w} hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have h1 := hop w
    simp only [hq3, ↓reduceIte] at h1
    have h2 := hδ (x := ‖w - w₀‖)
      (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg (w - w₀))]; exact hw)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    exact lt_of_le_of_lt h1 h2
  · set M := (q - 1) * (q - 2) * (2 * ‖w₀‖ + 1) ^ (q - 3)
    have hq3_pos : 0 < q - 3 := by linarith
    refine ⟨min 1 (ε / (M + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun {w} hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hw1 : ‖w - w₀‖ < 1 := lt_of_lt_of_le hw (min_le_left _ _)
    have hw2 : ‖w - w₀‖ < ε / (M + 1) := lt_of_lt_of_le hw (min_le_right _ _)
    have hsum_le : ‖w‖ + ‖w₀‖ ≤ 2 * ‖w₀‖ + 1 := by linarith [norm_sub_norm_le w w₀]
    have h1 := hop w
    simp only [hq3, ↓reduceIte] at h1
    have hrp : (‖w‖ + ‖w₀‖) ^ (q - 3) ≤ (2 * ‖w₀‖ + 1) ^ (q - 3) :=
      Real.rpow_le_rpow (by positivity) hsum_le hq3_pos.le
    have hle_M : (q - 1) * (q - 2) * (‖w‖ + ‖w₀‖) ^ (q - 3) * ‖w - w₀‖ ≤ M * ‖w - w₀‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrp (by positivity)) (norm_nonneg _)
    have hlt_ε : (M + 1) * ‖w - w₀‖ < ε := (lt_div_iff₀' (by positivity)).mp hw2
    nlinarith [norm_nonneg (w - w₀)]

/-- **Strict Fréchet differentiability of `nemytskiiMap hK`** everywhere on `L^q(E)`. -/
theorem hasStrictFDerivAt_nemytskiiMap {q : ℝ} {φ φ' : ℝ → ℝ}
    (hK : IsSubcritNemytskiiKernel q φ φ')
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (w₀ : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) :
    HasStrictFDerivAt (nemytskiiMap (E := E) hK) (nemytskiiDerivCLM hK w₀) w₀ := by
  rw [HasStrictFDerivAt, hasFDerivAtFilter_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  have hqm2 : 0 < q - 2 := sub_pos.mpr hK.hq
  have hqm1 : 0 < q - 1 := by linarith [hK.hq]
  have herr_bound : ∀ w₁ w₂ : Lp ℝ (ENNReal.ofReal q) (volume : Measure E),
      ‖nemytskiiMap hK w₁ - nemytskiiMap hK w₂ - nemytskiiDerivCLM hK w₀ (w₁ - w₂)‖ ≤
        (if q ≤ 3 then (q - 1) * (‖w₁ - w₀‖ + ‖w₂ - w₀‖) ^ (q - 2)
         else (q - 1) * (q - 2) * (‖w₁‖ + ‖w₂‖ + 2 * ‖w₀‖) ^ (q - 3) *
           (‖w₁ - w₀‖ + ‖w₂ - w₀‖)) * ‖w₁ - w₂‖ := fun w₁ w₂ ↦ by
    set D := (Lp.memLp (w₁ - w₀)).abs.toLp _ + (Lp.memLp (w₂ - w₀)).abs.toLp _
    set S := ((Lp.memLp w₁).abs.toLp _ + (Lp.memLp w₂).abs.toLp _) +
      (2 : ℝ) • (Lp.memLp w₀).abs.toLp _
    have hD_norm : ‖D‖ ≤ ‖w₁ - w₀‖ + ‖w₂ - w₀‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_abs_toLp_eq, norm_abs_toLp_eq])
    have hS_norm : ‖S‖ ≤ ‖w₁‖ + ‖w₂‖ + 2 * ‖w₀‖ := by
      refine (norm_add_le _ _).trans ?_
      have h12 : ‖(Lp.memLp w₁).abs.toLp _ + (Lp.memLp w₂).abs.toLp _‖ ≤ ‖w₁‖ + ‖w₂‖ :=
        (norm_add_le _ _).trans_eq (by rw [norm_abs_toLp_eq, norm_abs_toLp_eq])
      have h3 : ‖(2 : ℝ) • (Lp.memLp w₀).abs.toLp _‖ = 2 * ‖w₀‖ := by
        rw [norm_smul, Real.norm_of_nonneg zero_le_two, norm_abs_toLp_eq]
      linarith
    set rem : E → ℝ := fun x ↦ φ (w₁ x) - φ (w₂ x) - φ' (w₀ x) * (w₁ x - w₂ x)
    have hrem_m : AEStronglyMeasurable rem volume :=
      (((hK.cont_φ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w₁)).sub
        (hK.cont_φ.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w₂))).sub
        ((hK.cont_φ'.comp_aestronglyMeasurable (Lp.aestronglyMeasurable w₀)).mul
          ((Lp.aestronglyMeasurable w₁).sub (Lp.aestronglyMeasurable w₂))))
    have hD_ae : (D : E → ℝ) =ᵐ[volume] fun x ↦ |w₁ x - w₀ x| + |w₂ x - w₀ x| := by
      filter_upwards [Lp.coeFn_add ((Lp.memLp (w₁ - w₀)).abs.toLp _)
          ((Lp.memLp (w₂ - w₀)).abs.toLp _),
        MemLp.coeFn_toLp (Lp.memLp (w₁ - w₀)).abs, MemLp.coeFn_toLp (Lp.memLp (w₂ - w₀)).abs,
        Lp.coeFn_sub w₁ w₀, Lp.coeFn_sub w₂ w₀] with x h1 h2 h3 h4 h5
      rw [h1, Pi.add_apply, h2, h3, Pi.abs_apply, Pi.abs_apply, h4, h5,
        Pi.sub_apply, Pi.sub_apply]
    have hS_ae : (S : E → ℝ) =ᵐ[volume] fun x ↦ |w₁ x| + |w₂ x| + 2 * |w₀ x| := by
      filter_upwards [Lp.coeFn_add ((Lp.memLp w₁).abs.toLp _ + (Lp.memLp w₂).abs.toLp _)
          ((2 : ℝ) • (Lp.memLp w₀).abs.toLp _),
        Lp.coeFn_add ((Lp.memLp w₁).abs.toLp _) ((Lp.memLp w₂).abs.toLp _),
        Lp.coeFn_smul (2 : ℝ) ((Lp.memLp w₀).abs.toLp _),
        MemLp.coeFn_toLp (Lp.memLp w₁).abs, MemLp.coeFn_toLp (Lp.memLp w₂).abs,
        MemLp.coeFn_toLp (Lp.memLp w₀).abs] with x h1 h2 h3 h4 h5 h6
      rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.smul_apply, h4, h5, h6, smul_eq_mul]; rfl
    obtain ⟨hm, hle⟩ := norm_holder_triple_bound hK.hq hrem_m S D (w₁ - w₂) (by
      filter_upwards [hD_ae, hS_ae, Lp.coeFn_sub w₁ w₂] with x hDx hSx hsub12
      dsimp only [rem]
      rw [hsub12, Pi.sub_apply]
      by_cases heq_x : w₁ x = w₂ x
      · simp [heq_x]
      have hScalar : ∃ ξ : ℝ,
          φ (w₁ x) - φ (w₂ x) = φ' ξ * (w₁ x - w₂ x) ∧
          |ξ - w₀ x| ≤ |w₁ x - w₀ x| + |w₂ x - w₀ x| ∧
          |ξ| ≤ |w₁ x| + |w₂ x| := by
        rcases lt_or_gt_of_ne heq_x with hlt | hgt
        · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope φ φ' hlt
            hK.cont_φ.continuousOn fun s _ ↦ hK.hasDeriv s
          have hd : φ (w₁ x) - φ (w₂ x) = φ' ξ * (w₁ x - w₂ x) := by
            have := (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hmvt; linarith
          refine ⟨ξ, hd, ?_, ?_⟩
          · rw [abs_le]; constructor <;>
              linarith [le_abs_self (w₁ x - w₀ x), neg_abs_le (w₁ x - w₀ x),
                le_abs_self (w₂ x - w₀ x), neg_abs_le (w₂ x - w₀ x), hξ.1, hξ.2]
          · rw [abs_le]; constructor <;>
              linarith [le_abs_self (w₁ x), neg_abs_le (w₁ x), le_abs_self (w₂ x),
                neg_abs_le (w₂ x), abs_nonneg (w₁ x), abs_nonneg (w₂ x), hξ.1, hξ.2]
        · obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope φ φ' hgt
            hK.cont_φ.continuousOn fun s _ ↦ hK.hasDeriv s
          have hd : φ (w₁ x) - φ (w₂ x) = φ' ξ * (w₁ x - w₂ x) := by
            have := (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hmvt; linarith
          refine ⟨ξ, hd, ?_, ?_⟩
          · rw [abs_le]; constructor <;>
              linarith [le_abs_self (w₁ x - w₀ x), neg_abs_le (w₁ x - w₀ x),
                le_abs_self (w₂ x - w₀ x), neg_abs_le (w₂ x - w₀ x), hξ.1, hξ.2]
          · rw [abs_le]; constructor <;>
              linarith [le_abs_self (w₁ x), neg_abs_le (w₁ x), le_abs_self (w₂ x),
                neg_abs_le (w₂ x), abs_nonneg (w₁ x), abs_nonneg (w₂ x), hξ.1, hξ.2]
      obtain ⟨ξ, hd, hξ_D, hξ_S⟩ := hScalar
      have hD_abs : |D x| = |w₁ x - w₀ x| + |w₂ x - w₀ x| := by
        rw [hDx, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
      have hS_abs : |S x| = |w₁ x| + |w₂ x| + 2 * |w₀ x| := by
        rw [hSx, abs_of_nonneg (by positivity)]
      rw [hd, show φ' ξ * (w₁ x - w₂ x) - φ' (w₀ x) * (w₁ x - w₂ x) =
        (φ' ξ - φ' (w₀ x)) * (w₁ x - w₂ x) by ring, abs_mul, hD_abs, hS_abs]
      refine mul_le_mul_of_nonneg_right ((hK.holder_φ' ξ (w₀ x)).trans ?_) (abs_nonneg _)
      split_ifs with hq3
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (abs_nonneg _) hξ_D hqm2.le) (by linarith [hK.hq])
      · have hsum_ξ : |ξ| + |w₀ x| ≤ |w₁ x| + |w₂ x| + 2 * |w₀ x| := by
          linarith [abs_nonneg (w₀ x)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) hsum_ξ (by linarith)) (by positivity))
          hξ_D (abs_nonneg _) (by positivity))
    have heq : nemytskiiMap hK w₁ - nemytskiiMap hK w₂ -
        nemytskiiDerivCLM hK w₀ (w₁ - w₂) = hm.toLp rem := Lp.ext <| by
      filter_upwards [Lp.coeFn_sub (nemytskiiMap hK w₁ - nemytskiiMap hK w₂)
          (nemytskiiDerivCLM hK w₀ (w₁ - w₂)),
        Lp.coeFn_sub (nemytskiiMap hK w₁) (nemytskiiMap hK w₂),
        nemytskiiMap_coeFn_ae hK w₁, nemytskiiMap_coeFn_ae hK w₂,
        nemytskiiDerivCLM_coeFn_ae hK w₀ (w₁ - w₂), Lp.coeFn_sub w₁ w₂,
        MemLp.coeFn_toLp hm] with x h1 h2 h3 h4 h5 h6 h7
      rw [h1, Pi.sub_apply, h2, Pi.sub_apply, h3, h4, h5, h6, Pi.sub_apply, h7]
    rw [heq]
    refine hle.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    split_ifs with hq3
    · exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg D) hD_norm hqm2.le) (by linarith [hK.hq])
    · exact mul_le_mul (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (norm_nonneg S) hS_norm (by linarith)) (by positivity))
        hD_norm (norm_nonneg D) (by positivity)
  by_cases hq3 : q ≤ 3
  · have hlim : Tendsto (fun r : ℝ ↦ (q - 1) * (2 * r) ^ (q - 2)) (𝓝 0) (𝓝 0) := by
      have hc0 : Continuous (fun r : ℝ ↦ (q - 1) * (2 * r) ^ (q - 2)) :=
        continuous_const.mul
          ((continuous_const.mul continuous_id).rpow_const fun _ ↦ Or.inr hqm2.le)
      simpa [Real.zero_rpow hqm2.ne'] using hc0.tendsto 0
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hlim c hc
    have hnhds : Metric.ball w₀ δ ×ˢ Metric.ball w₀ δ ∈ 𝓝 (w₀, w₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds w₀ hδ_pos) (Metric.ball_mem_nhds w₀ hδ_pos)
    filter_upwards [hnhds] with p ⟨hp1, hp2⟩
    rw [mem_ball, dist_eq_norm] at hp1 hp2
    have hb := herr_bound p.1 p.2
    simp only [hq3, ↓reduceIte] at hb
    set r := max ‖p.1 - w₀‖ ‖p.2 - w₀‖
    have hr_lt : r < δ := max_lt hp1 hp2
    have hr_nn : 0 ≤ r := le_trans (norm_nonneg _) (le_max_left _ _)
    have hsum_le : ‖p.1 - w₀‖ + ‖p.2 - w₀‖ ≤ 2 * r := by
      linarith [le_max_left ‖p.1 - w₀‖ ‖p.2 - w₀‖, le_max_right ‖p.1 - w₀‖ ‖p.2 - w₀‖]
    have hrp : (q - 1) * (‖p.1 - w₀‖ + ‖p.2 - w₀‖) ^ (q - 2) ≤ (q - 1) * (2 * r) ^ (q - 2) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hsum_le hqm2.le)
        (by linarith [hK.hq])
    have hlt_c : (q - 1) * (2 * r) ^ (q - 2) < c := by
      have h := hδ (by rw [Real.dist_eq, sub_zero, abs_of_nonneg hr_nn]; exact hr_lt)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact hb.trans (mul_le_mul_of_nonneg_right (hrp.trans hlt_c.le) (norm_nonneg _))
  · have hq3_pos : 0 < q - 3 := by linarith
    set M := (q - 1) * (q - 2) * (4 * ‖w₀‖ + 2) ^ (q - 3)
    set δ := min 1 (c / (2 * M + 1))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hc (by positivity))
    have hnhds : Metric.ball w₀ δ ×ˢ Metric.ball w₀ δ ∈ 𝓝 (w₀, w₀) :=
      prod_mem_nhds (Metric.ball_mem_nhds w₀ hδ_pos) (Metric.ball_mem_nhds w₀ hδ_pos)
    filter_upwards [hnhds] with p ⟨hp1, hp2⟩
    rw [mem_ball, dist_eq_norm] at hp1 hp2
    have hb := herr_bound p.1 p.2
    simp only [hq3, ↓reduceIte] at hb
    have h1_one : ‖p.1 - w₀‖ < 1 := lt_of_lt_of_le hp1 (min_le_left _ _)
    have h2_one : ‖p.2 - w₀‖ < 1 := lt_of_lt_of_le hp2 (min_le_left _ _)
    have hS_le : ‖p.1‖ + ‖p.2‖ + 2 * ‖w₀‖ ≤ 4 * ‖w₀‖ + 2 := by
      linarith [norm_sub_norm_le p.1 w₀, norm_sub_norm_le p.2 w₀]
    have hrp : (q - 1) * (q - 2) * (‖p.1‖ + ‖p.2‖ + 2 * ‖w₀‖) ^ (q - 3) ≤ M :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hS_le hq3_pos.le)
        (by positivity)
    have hsum_δ : ‖p.1 - w₀‖ + ‖p.2 - w₀‖ < 2 * (c / (2 * M + 1)) := by
      linarith [lt_of_lt_of_le hp1 (min_le_right _ _), lt_of_lt_of_le hp2 (min_le_right _ _)]
    have hcoef_le : (q - 1) * (q - 2) * (‖p.1‖ + ‖p.2‖ + 2 * ‖w₀‖) ^ (q - 3) *
        (‖p.1 - w₀‖ + ‖p.2 - w₀‖) ≤ c := by
      have h1 := mul_le_mul_of_nonneg_right hrp
        (add_nonneg (norm_nonneg (p.1 - w₀)) (norm_nonneg (p.2 - w₀)))
      have h2 : (2 * M + 1) * (‖p.1 - w₀‖ + ‖p.2 - w₀‖) ≤ 2 * c := by
        have hlt_div : ‖p.1 - w₀‖ + ‖p.2 - w₀‖ < 2 * c / (2 * M + 1) := by
          ring_nf at hsum_δ ⊢; exact hsum_δ
        linarith [(lt_div_iff₀' (by positivity : 0 < 2 * M + 1)).mp hlt_div]
      have hM_nn : 0 ≤ M := by positivity
      nlinarith [norm_nonneg (p.1 - w₀), norm_nonneg (p.2 - w₀)]
    exact hb.trans (mul_le_mul_of_nonneg_right hcoef_le (norm_nonneg _))

/-- Signed power Nemytskii map `w ↦ |w|^{q-2} w` from `L^q(E)` to `L^{q'}(E)`. -/
def nemytskiiPower {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℝ (ENNReal.ofReal q) (volume : Measure E) →
      Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) :=
  nemytskiiMap (isSubcritNemytskiiKernel_power hq)

theorem nemytskiiPower_def {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    nemytskiiPower (E := E) hq = nemytskiiMap (isSubcritNemytskiiKernel_power hq) := rfl

/-- Truncated positive power Nemytskii map `w ↦ (max w 0)^{q-1}` from `L^q(E)` to `L^{q'}(E)`. -/
def nemytskiiTrunc {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    Lp ℝ (ENNReal.ofReal q) (volume : Measure E) →
      Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) :=
  nemytskiiMap (isSubcritNemytskiiKernel_trunc hq)

theorem nemytskiiTrunc_def {q : ℝ} (hq : 2 < q) [Fact (1 ≤ ENNReal.ofReal q)] :
    nemytskiiTrunc (E := E) hq = nemytskiiMap (isSubcritNemytskiiKernel_trunc hq) := rfl

/-- Pairing `g ∈ L^{q'}(E)` against `harmonicToLpQCLM` as a continuous linear map into
`StrongDual ℝ (HarmonicFracSobolev E hs)`. -/
def harmonicDualOfLpConj [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) →L[ℝ]
      StrongDual ℝ (HarmonicFracSobolev E hs) := by
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm1 : 0 < q - 1 := by linarith [hq.1]
  set q' := conjPowerExp q
  have hq'_pos : 0 < q' := div_pos hq0 hqm1
  have hconj : Real.HolderConjugate q' q := by
    rw [Real.holderConjugate_iff]
    refine ⟨(one_lt_div hqm1).mpr (by linarith), ?_⟩
    dsimp only [q', conjPowerExp]
    field_simp [hq0.ne', hqm1.ne']; ring
  let J := harmonicToLpQCLM (E := E) hs hq.1.le hq.2
  have hholder : ∀ (g : Lp ℝ (ENNReal.ofReal q') (volume : Measure E))
      (f : Lp ℝ (ENNReal.ofReal q) (volume : Measure E)),
      Integrable (fun x : E ↦ g x * f x) volume ∧
        |∫ x : E, g x * f x| ≤ ‖g‖ * ‖f‖ := fun g f ↦ by
    set G0 : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |g x|
    set F0 : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |f x|
    have hlint := ENNReal.lintegral_mul_le_Lp_mul_Lq volume hconj (f := G0) (g := F0)
      (Lp.aestronglyMeasurable g).norm.aemeasurable.ennreal_ofReal
      (Lp.aestronglyMeasurable f).norm.aemeasurable.ennreal_ofReal
    have hg_int : (∫⁻ x : E, G0 x ^ q') = ENNReal.ofReal (‖g‖ ^ q') := by
      rw [← norm_lp_rpow_eq_lintegral hq'_pos g]
      exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq'_pos.le
    have hf_int : (∫⁻ x : E, F0 x ^ q) = ENNReal.ofReal (‖f‖ ^ q) := by
      rw [← norm_lp_rpow_eq_lintegral hq0 f]
      exact lintegral_congr fun x ↦ ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq0.le
    rw [hg_int, hf_int, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
      ← Real.rpow_mul (norm_nonneg g), ← Real.rpow_mul (norm_nonneg f),
      mul_one_div_cancel hq'_pos.ne', mul_one_div_cancel hq0.ne', Real.rpow_one, Real.rpow_one,
      ← ENNReal.ofReal_mul (norm_nonneg g)] at hlint
    have hprod_eq : (∫⁻ x : E, ‖g x * f x‖ₑ) = ∫⁻ x : E, (G0 * F0) x :=
      lintegral_congr fun x ↦ by
        dsimp only [G0, F0, Pi.mul_apply]
        rw [Real.eNorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
    have hint : Integrable (fun x : E ↦ g x * f x) volume :=
      ⟨(Lp.aestronglyMeasurable g).mul (Lp.aestronglyMeasurable f),
        by rw [hasFiniteIntegral_def, hprod_eq]; exact hlint.trans_lt ENNReal.ofReal_lt_top⟩
    refine ⟨hint, ?_⟩
    calc |∫ x : E, g x * f x| = ‖∫ x : E, g x * f x‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ x : E, ‖g x * f x‖ := norm_integral_le_integral_norm _
      _ = (∫⁻ x : E, ‖g x * f x‖ₑ).toReal :=
          integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable
      _ ≤ ‖g‖ * ‖f‖ := by
          rw [hprod_eq]
          exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg (norm_nonneg g) (norm_nonneg f)) hlint
  refine LinearMap.mkContinuous
    { toFun := fun g ↦ LinearMap.mkContinuous
        { toFun := fun v ↦ ∫ x : E, g x * (J v) x
          map_add' := fun v₁ v₂ ↦ by
            have h1 := (hholder g (J v₁)).1
            have h2 := (hholder g (J v₂)).1
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add (J v₁) (J v₂)] with x hx
            rw [map_add, hx, Pi.add_apply, mul_add]
          map_smul' := fun c v ↦ by
            rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c (J v)] with x hx
            rw [map_smul, hx, Pi.smul_apply, smul_eq_mul]; ring }
        (‖g‖ * ‖J‖)
        (fun v ↦ by
          rw [Real.norm_eq_abs]
          exact (hholder g (J v)).2.trans
            (by nlinarith [J.le_opNorm v, norm_nonneg g]))
      map_add' := fun g₁ g₂ ↦ by
        ext v
        simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          FunLike.coe_add, Pi.add_apply, ← integral_add (hholder g₁ (J v)).1 (hholder g₂ (J v)).1]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add g₁ g₂] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c g ↦ by
        ext v
        simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
          RingHom.id_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c g] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    ‖J‖
    (fun g ↦ ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg J) (norm_nonneg g))
      fun v ↦ by
        simp only [LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
        exact (hholder g (J v)).2.trans
          (by have := J.le_opNorm v; nlinarith [norm_nonneg g]))

@[simp]
theorem harmonicDualOfLpConj_apply [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (g : Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E))
    (v : HarmonicFracSobolev E hs) :
    harmonicDualOfLpConj hs hq g v =
      ∫ x : E, g x * v.toFracSobolev.toLp x := by
  change (∫ x : E, g x * (harmonicToLpQCLM hs hq.1.le hq.2 v) x) = _
  refine integral_congr_ae ?_
  filter_upwards [harmonicToLpQCLM_ae hs hq.1.le hq.2 v] with x hx
  rw [hx]

/-- Constructive Birman–Schwinger resolvent `((-Δ)^s + ‖x‖² - λ)^{-1} : L^{q'}(E) →L[ℝ] L^q(E)`
for `0 < s`, `IsHarmonicSobolevSubcritical E s q`, and `λ < harmonicFirstEigenvalue E hs`. -/
def harmonicShiftedResolventLpQ [Nontrivial E] {s q lam : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E) :=
  (harmonicToLpQCLM hs hq.1.le hq.2).comp
    ((isCoercive_harmonicShiftedFormCLM hs hlam).solutionOfFunctional.comp
      (harmonicDualOfLpConj hs hq))

theorem isCompactOperator_harmonicShiftedResolventLpQ [Nontrivial E] {s q lam : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q) (hlam : lam < harmonicFirstEigenvalue E hs)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    IsCompactOperator (harmonicShiftedResolventLpQ (E := E) hs hq hlam) :=
  (isCompactOperator_harmonicToLpQCLM hs hq.1.le hq.2).comp_clm _

variable (E) in
/-- Total `s`-indexed Birman–Schwinger resolvent `((-Δ)^s + ‖x‖² + 1)^{-1} : L^{q'}(E) →L[ℝ] L^q(E)`
at `λ = -1` (returning `0` outside `{s > 0 ∧ IsHarmonicSobolevSubcritical E s q}`), living in a
single `s`-independent Banach operator space so `s`-continuity is a plain norm `ContinuousOn`. -/
def harmonicResolventLpQ [Nontrivial E] (s q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    Lp ℝ (ENNReal.ofReal (conjPowerExp q)) (volume : Measure E) →L[ℝ]
      Lp ℝ (ENNReal.ofReal q) (volume : Measure E) := by
  classical
  exact if hs : 0 < s then
    if hq : IsHarmonicSobolevSubcritical E s q then
      harmonicShiftedResolventLpQ hs hq
        (lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs))
    else 0
  else 0

theorem harmonicResolventLpQ_eq [Nontrivial E] {s q : ℝ} (hs : 0 < s)
    (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    harmonicResolventLpQ E s q =
      harmonicShiftedResolventLpQ hs hq
        (lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs)) := by
  unfold harmonicResolventLpQ
  simp only [hs, hq, ↓reduceDIte]

end NemytskiiAndResolvent

end TauCeti.RealFracSobolev
