module

public import PaperLib.Analysis.FractionalSobolev.HarmonicContinuation

import PaperLib.Meta.Megatheorem
import Mathlib.Topology.Sequences
import PaperLib.Analysis.FractionalSobolev.HarmonicOrbitalStability
import PaperLib.Analysis.FractionalSobolev.HarmonicOrbitalInstability
import PaperLib.Analysis.FractionalSobolev.HarmonicRegularity
import PaperLib.Analysis.FractionalSobolev.HarmonicResolventContinuity
import PaperLib.Analysis.FractionalSobolev.HarmonicMaxPrinciple
import PaperLib.Analysis.FractionalSobolev.ContinuousEmbedding
import TauCeti.Analysis.Normed.Operator.Compact.RieszTheory

/-!
# Canonical Elliptic, Spectral, and Dynamical Pillars under Harmonic Trapping

Building on `PaperLib.Analysis.FractionalSobolev.HarmonicContinuation`, `HarmonicRegularity`,
`HarmonicMaxPrinciple`, `HarmonicOrbitalStability`, and `HarmonicOrbitalInstability`, this leaf
pillar module provides:

1. **Standard-Lean-axiom results** (`[propext, Classical.choice, Quot.sound]`): Pohožaev
   elimination, `λ → -∞` zero-mass asymptotics, resolvent norm continuity, fixed-`s` continuation,
   fractional continuation/Cauchy predicates, continuous representatives
   (`harmonicFracSchrodinger_continuous_rep`), strong maximum principle
   (`harmonicFracSchrodinger_strong_max_principle`), global positive ground-state branch existence
   and mass/norm asymptotics, negative-slope Grillakis–Shatah–Strauss orbital stability
   (`grillakisShatahStrauss_harmonicFracNLS_stability_of_neg_slope`), and positive-slope orbital
   instability (`grillakisShatahStrauss_harmonicFracNLS_instability_of_pos_slope`).
2. **Four atomic published elliptic, spectral, and dynamical pillars (`megatheorem`)**:
   - `harmonicFracSchrodinger_pohozaev` (Chang–Wang 2013; Ros-Oton–Serra 2014; Secchi 2016;
     Ambrosio 2021; `s = 1`: Zhang 2000; Fukuizumi 2001; Cazenave 2003),
   - `hiroseOhta_harmonicSchrodinger_unique_positive` (`s = 1`, `λ < λ_{1,1}`: Gidas–Ni–Nirenberg
     1981; Li–Ni 1993; Hirose–Ohta, *JDE* **178** (2002) & *Funkcial. Ekvac.* **50** (2007);
     Shioji–Watanabe, *JDE* **255** (2013), Thm. 1 & §4),
   - `stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate` (`s = 1`: Gidas–Ni–Nirenberg 1981;
     Li–Ni 1993; Kabeya–Tanaka 1999; Fukuizumi 2001; Hirose–Ohta 2002, 2007;
     Stanislavova–Stefanov, *J. Evol. Equ.* **21** (2021)),
   - `cazenaveOh_harmonicNLS_localWellPosed_one` (`s = 1`: Oh 1989, Thm. 2.5; Cazenave 2003).
3. **Corollaries (`@[megatheorem_corollary]`)**: `(s, λ) = (1, -1)` uniqueness
   (`hiroseOhta_harmonicSchrodinger_unique_positive_one`), compact-interval `L^q` *a priori* bound
   (`gidasSpruck_harmonicFracSchrodinger_apriori_lp_bound`), unconditional `s = 1` uniqueness, `C¹`
   regularity, and orbital stability/instability, and conditional `0 < s ≤ 1` uniqueness, `C¹`
   regularity, and orbital stability/instability.

## Main definitions

* `PaperLib.RealFracSobolev.IsHarmonicMorseOneNondegenerate`,
  `PaperLib.RealFracSobolev.HasHarmonicMorseOneLpBounded`,
  `PaperLib.RealFracSobolev.HasHarmonicFracNLSLocalWellPosed`,
  `PaperLib.RealFracSobolev.harmonicGroundStateBranch`.

## Main results

* `PaperLib.RealFracSobolev.tendsto_harmonicMass_zero_atBot`,
  `PaperLib.RealFracSobolev.harmonicResolventLpQ_continuousOn`,
  `PaperLib.RealFracSobolev.harmonicFracSchrodinger_continuous_rep`,
  `PaperLib.RealFracSobolev.harmonicFracSchrodinger_strong_max_principle`,
  `PaperLib.RealFracSobolev.grillakisShatahStrauss_harmonicFracNLS_stability_of_neg_slope`,
  `PaperLib.RealFracSobolev.grillakisShatahStrauss_harmonicFracNLS_instability_of_pos_slope`.
* `PaperLib.RealFracSobolev.harmonicFracSchrodinger_pohozaev`,
  `PaperLib.RealFracSobolev.hiroseOhta_harmonicSchrodinger_unique_positive`,
  `PaperLib.RealFracSobolev.stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate`,
  `PaperLib.RealFracSobolev.cazenaveOh_harmonicNLS_localWellPosed_one`.
* `PaperLib.RealFracSobolev.hiroseOhta_harmonicSchrodinger_unique_positive_one`,
  `PaperLib.RealFracSobolev.gidasSpruck_harmonicFracSchrodinger_apriori_lp_bound`,
  `PaperLib.RealFracSobolev.existsUnique_positiveHarmonicGroundState_one`,
  `PaperLib.RealFracSobolev.existsUnique_positiveHarmonicGroundState`,
  `PaperLib.RealFracSobolev.isHarmonicOrbitallyStable_branch_of_deriv_mass_neg`,
  `PaperLib.RealFracSobolev.isHarmonicOrbitallyUnstable_branch_of_deriv_mass_pos`.

## References

* Y.-G. Oh, *Cauchy problem and Ehrenfest's law of nonlinear Schrödinger equations with
  potentials*, J. Differential Equations **81** (1989), no. 2, 255–274 (Theorem 2.5).
* T. Cazenave, *Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics **10**,
  Amer. Math. Soc. (2003), Ch. 8, §9.2, and Theorem 9.2.6.
* M. Grillakis, J. Shatah, and W. Strauss, *Stability theory of solitary waves in the presence of
  symmetry, I*, J. Funct. Anal. **74** (1987), 160–197.
* B. Gidas, W.-M. Ni, and L. Nirenberg, Math. Anal. Appl. Part A, Adv. in Math. Suppl. Stud. **7a**,
  Academic Press (1981), 369–402; Y. Li and W.-M. Ni, Comm. Partial Differential Equations **18**
  (1993), no. 5–6, 1043–1054.
* Y. Kabeya and K. Tanaka, *Uniqueness of positive radial solutions of semilinear elliptic
  equations in $\mathbb{R}^N$ and Séré's non-degeneracy condition*, Comm. Partial Differential
  Equations **24** (1999), no. 3–4, 563–598 (doi:10.1080/03605309908821434).
* M. Hirose and M. Ohta, *J. Differential Equations* **178** (2002), no. 2, 519–540 (MR1879836);
  *Funkcial. Ekvac.* **50** (2007), no. 1, 67–100 (MR2328533).
* N. Shioji and K. Watanabe, *A generalized Pohožaev identity and uniqueness of positive radial
  solutions of $\Delta u + g(r) u + h(r) u^p = 0$*, J. Differential Equations **255** (2013),
  no. 12, 4448–4475 (Theorem 1 and Section 4; doi:10.1016/j.jde.2013.08.017, MR3117395).
* M. Stanislavova and A. G. Stefanov, *Ground states for the nonlinear Schrödinger equation under
  a general trapping potential*, J. Evol. Equ. **21** (2021), 671–697.
* X. Chang and Z.-Q. Wang, *Nonlinearity* **26** (2013), 479–494; X. Ros-Oton and J. Serra, *Arch.
  Ration. Mech. Anal.* **213** (2014), 587–628; S. Secchi, *Topol. Methods Nonlinear Anal.* **47**
  (2016), 19–41; R. L. Frank, E. Lenzmann, and L. Silvestre, *Comm. Pure Appl. Math.* **69**
  (2016), 1671–1726; V. Ambrosio, Birkhäuser (2021); J. Zhang, *Z. Angew. Math. Phys.* **51**
  (2000), 498–503; R. Fukuizumi, *Discrete Contin. Dyn. Syst.* **7** (2001), 525–544; M. Ohta,
  *Funkcial. Ekvac.* **61** (2018), 135–143 (doi:10.1619/fesi.61.135).
* L. Silvestre, *Comm. Pure Appl. Math.* **60** (2007), no. 1, 67–112; X. Cabré and Y. Sire,
  *Ann. Inst. H. Poincaré Anal. Non Linéaire* **31** (2014), no. 1, 23–53; M. M. Fall and V. Felli,
  *Comm. Partial Differential Equations* **39** (2014), no. 2, 354–397.
* H. Brézis and T. Kato, *J. Math. Pures Appl. (9)* **58** (1979), no. 2, 137–151; D. Gilbarg and
  N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer (2001),
  Ch. 8.
* B. Gidas and J. Spruck, *Comm. Pure Appl. Math.* **34** (1981), 525–598 (Thm. 1.2) and *Comm.
  Partial Differential Equations* **6** (1981), 883–901 (Thm. 1.1); A. Bahri and P.-L. Lions,
  *Comm. Pure Appl. Math.* **45** (1992), 1205–1215 (Thm. 1).
* T. Kato, *Perturbation Theory for Linear Operators*, Springer (1995), Ch. VI, §§2–3; K. Yosida,
  *Functional Analysis*, Springer (1980), Ch. IX, §11.
* Hichem Hajaiej, Linjie Song, *Comment on the Uniqueness of the Ground State Solutions of a
  Fractional NLS with a Harmonic Potential*, arXiv:2209.05389 (2022) (source licensed under CC
  BY 4.0).
-/

public section

noncomputable section

open Bornology Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal InnerProductSpace NNReal Real Topology

open TauCeti.RealFracSobolev

namespace PaperLib.RealFracSobolev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### 1. Standard-Lean-Axiom Pohožaev, Continuation, and Predicates -/

section StandardAxiomConsequences

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem harmonicSubcritical_denom_pos {s q : ℝ} (hq : IsHarmonicSobolevSubcritical E s q) :
    0 < 2 * (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) - 2 * s) * q :=
  sub_pos.mpr hq.2

omit [MeasurableSpace E] [BorelSpace E] in
theorem harmonicSupercritical_numer_pos [Nontrivial E] {s q : ℝ}
    (hq_sup : 2 + 4 * s / (Module.finrank ℝ E : ℝ) < q) :
    0 < (q - 2) * (Module.finrank ℝ E : ℝ) - 4 * s := by
  have hNpos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have h1 : 4 * s / (Module.finrank ℝ E : ℝ) < q - 2 := by linarith
  rw [div_lt_iff₀ hNpos] at h1
  linarith

/-- Sign symmetry of `IsHarmonicGroundState`: if `u` is a harmonic ground state, so is `-u`. -/
theorem IsHarmonicGroundState.neg {s q lam : ℝ} {hs : 0 < s} {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicGroundState q lam u) :
    IsHarmonicGroundState q lam (-u) := by
  have hact_neg : harmonicActionFunctional q lam (-u) = harmonicActionFunctional q lam u := by
    have h1 : (-u : HarmonicFracSobolev E hs) = (-1 : ℝ) • u := (neg_one_smul ℝ u).symm
    have hq_eq : (∫ x : E, |(-u).toFracSobolev.toLp x| ^ q) =
        ∫ x : E, |u.toFracSobolev.toLp x| ^ q := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp] with x hx
      change |(-u.toFracSobolev).toLp x| ^ q = _
      rw [RealFracSobolev.toLp_neg, hx, Pi.neg_apply, abs_neg]
    rw [harmonicActionFunctional_def, harmonicActionFunctional_def, hq_eq, h1,
      harmonicSchrodingerEnergy_def,
      harmonicSchrodingerEnergy_def, harmonicKineticEnergy_smul, harmonicPotentialEnergy_smul,
      harmonicMass_smul]
    ring
  refine ⟨neg_ne_zero.mpr hu.1, fun v ↦ ?_, fun w hw_ne hw_neh ↦ ?_⟩
  · rw [← harmonicShiftedFormCLM_apply, map_neg, neg_apply, harmonicShiftedFormCLM_apply, hu.2.1 v,
      ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg u.toFracSobolev.toLp] with x hx
    change -(|u.toFracSobolev.toLp x| ^ (q - 2) * u.toFracSobolev.toLp x *
      v.toFracSobolev.toLp x) =
      |(-u.toFracSobolev).toLp x| ^ (q - 2) * (-u.toFracSobolev).toLp x *
        v.toFracSobolev.toLp x
    rw [RealFracSobolev.toLp_neg, hx, Pi.neg_apply, abs_neg]; ring
  · rw [hact_neg]
    exact hu.2.2 w hw_ne hw_neh

/-- **Unconditional `λ → -∞` zero-mass asymptotics under standard Lean axioms**: for all `N ≥ 1`,
`0 < s`, and `2 + 4s / N < q < 2^*_s`, any family `u : ℝ → HarmonicFracSobolev E hs` that is a
ground state for all sufficiently negative `λ` satisfies `harmonicMass (u λ) → 0` as `λ → -∞`. -/
theorem tendsto_harmonicMass_zero_atBot [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hq : IsHarmonicSobolevSubcritical E s q)
    (hq_sup : 2 + 4 * s / (Module.finrank ℝ E : ℝ) < q)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu : ∀ᶠ lam in atBot, IsHarmonicGroundState q lam (u lam)) :
    Tendsto (fun lam ↦ harmonicMass (u lam)) atBot (𝓝 0) := by
  let N : ℝ := (Module.finrank ℝ E : ℝ)
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hnum_pos : 0 < (q - 2) * N - 4 * s := harmonicSupercritical_numer_pos hq_sup
  have hden_pos : 0 < 2 * N - (N - 2 * s) * q := harmonicSubcritical_denom_pos hq
  let k_rat : ℝ := ((q - 2) * N - 4 * s) / (2 * N - (N - 2 * s) * q)
  have hk_pos : 0 < k_rat := div_pos hnum_pos hden_pos
  have h1k_pos : 0 < 1 + k_rat := by linarith
  have h1k_eq : 1 + k_rat = 2 * s * (q - 2) / (2 * N - (N - 2 * s) * q) := by
    dsimp only [k_rat]; rw [one_add_div hden_pos.ne']; congr 1; ring
  obtain ⟨g, hg_ne, -⟩ := exists_nonzero_harmonicFracSobolev (E := E) hs
  have hg_Q_pos : 0 < ∫ x : E, |g.toFracSobolev.toLp x| ^ q :=
    integral_abs_rpow_pos_of_ne_zero hq hg_ne
  set Qg := ∫ x : E, |g.toFracSobolev.toLp x| ^ q
  set Eg := harmonicKineticEnergy g + harmonicPotentialEnergy g + harmonicMass g
  have hEg_pos : 0 < Eg :=
    add_pos_of_pos_of_nonneg (harmonicSchrodingerEnergy_pos_of_ne_zero hg_ne)
      (harmonicMass_nonneg g)
  let α : ℝ := ((q - 2) * N - 4 * s) / (2 * s * (q - 2))
  have hα_pos : 0 < α := div_pos hnum_pos (by positivity)
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  let C₀ : ℝ := (2 / (1 + k_rat)) * ((1 / 2 - 1 / q) * (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2))))
  have h_upper : ∀ᶠ lam in atBot, harmonicMass (u lam) ≤ C₀ * (-lam) ^ (-α) := by
    filter_upwards [hu, eventually_le_atBot (-1 : ℝ)] with lam hulam hlam1
    have hneglam_ge1 : 1 ≤ -lam := by linarith
    have hneglam_pos : 0 < -lam := by linarith
    have hpoh := pohozaev_of_isHarmonicGroundState hq hulam
    have hneh := isHarmonicWeakSolution_implies_nehari hq0.ne' hulam.2.1
    set Ku := harmonicKineticEnergy (u lam)
    set Pu := harmonicPotentialEnergy (u lam)
    set Mu := harmonicMass (u lam)
    set Qu := ∫ x : E, |(u lam).toFracSobolev.toLp x| ^ q
    have hneh_eq : Ku + Pu - lam * Mu = Qu := by
      rw [harmonicNehariFunctional_def, harmonicSchrodingerEnergy_def] at hneh; linarith
    have hpoh_eq : (N - 2 * s) * Ku + (N + 2) * Pu - lam * N * Mu = (2 * N / q) * Qu := hpoh
    have helim : 2 * (1 + s) * Pu - 2 * s * lam * Mu = (2 * N / q - (N - 2 * s)) * Qu := by
      linear_combination hpoh_eq - (N - 2 * s) * hneh_eq
    have hact_u : harmonicActionFunctional q lam (u lam) = (1 / 2 - 1 / q) * Qu := by
      rw [harmonicActionFunctional_def, harmonicSchrodingerEnergy_def]
      dsimp only [Ku, Pu, Mu, Qu]; linarith [hneh_eq]
    have hlow : ((1 + k_rat) * ((-lam) / 2)) * Mu ≤ harmonicActionFunctional q lam (u lam) := by
      have hid : ((1 + k_rat) / (4 * s)) * (2 * N / q - (N - 2 * s)) = 1 / 2 - 1 / q := by
        rw [h1k_eq, div_sub' hq0.ne', mul_comm q (N - 2 * s)]
        set D0 := 2 * N - (N - 2 * s) * q; field_simp [hs.ne', hq0.ne', hden_pos.ne']; ring
      have hact_form : harmonicActionFunctional q lam (u lam) =
          ((1 + s) / (2 * s)) * (1 + k_rat) * Pu + ((1 + k_rat) * ((-lam) / 2)) * Mu := by
        rw [hact_u, ← hid, mul_assoc, ← helim]; field_simp [hs.ne']; ring
      have hPu_nn : 0 ≤ ((1 + s) / (2 * s)) * (1 + k_rat) * Pu :=
        mul_nonneg (by positivity) (harmonicPotentialEnergy_nonneg (u lam))
      linarith
    let R : ℝ := (-lam) ^ (1 / (2 * s))
    have hR_pos : 0 < R := Real.rpow_pos_of_pos hneglam_pos _
    let v := harmonicDilate hR_pos g
    have hR_kin : R ^ (2 * s - N) = (-lam) ^ (1 - N / (2 * s)) := by
      dsimp only [R]; rw [← Real.rpow_mul hneglam_pos.le]; congr 1; field_simp [hs.ne']
    have hR_pot : R ^ (-N - 2) = (-lam) ^ (-N / (2 * s) - 1 / s) := by
      dsimp only [R]; rw [← Real.rpow_mul hneglam_pos.le]; congr 1; field_simp [hs.ne']
    have hR_mass : R ^ (-N) = (-lam) ^ (-N / (2 * s)) := by
      dsimp only [R]; rw [← Real.rpow_mul hneglam_pos.le]; congr 1; ring
    have hAv_eq : harmonicSchrodingerEnergy v - lam * harmonicMass v =
        (-lam) ^ (1 - N / (2 * s)) * harmonicKineticEnergy g +
          (-lam) ^ (-N / (2 * s) - 1 / s) * harmonicPotentialEnergy g +
          (-lam) ^ (1 - N / (2 * s)) * harmonicMass g := by
      dsimp only [v]
      rw [harmonicSchrodingerEnergy_def, harmonicKineticEnergy_dilate hR_pos g,
        harmonicPotentialEnergy_dilate hR_pos g, harmonicMass_dilate hR_pos g]
      change R ^ (2 * s - N) * harmonicKineticEnergy g +
        R ^ (-N - 2) * harmonicPotentialEnergy g - lam * (R ^ (-N) * harmonicMass g) = _
      rw [hR_kin, hR_pot, hR_mass]
      have hm_term : -lam * ((-lam) ^ (-N / (2 * s)) * harmonicMass g) =
          (-lam) ^ (1 - N / (2 * s)) * harmonicMass g := by
        nth_rw 1 [← Real.rpow_one (-lam)]
        rw [← mul_assoc, ← Real.rpow_add hneglam_pos]; congr 2; ring
      linarith
    have hAv_pos : 0 < harmonicSchrodingerEnergy v - lam * harmonicMass v := by
      rw [hAv_eq]
      have hp1 : 0 < (-lam) ^ (1 - N / (2 * s)) := Real.rpow_pos_of_pos hneglam_pos _
      have hp2 : 0 < (-lam) ^ (-N / (2 * s) - 1 / s) := Real.rpow_pos_of_pos hneglam_pos _
      have hP_pos := harmonicPotentialEnergy_pos_of_ne_zero hg_ne
      have hK_nn := harmonicKineticEnergy_nonneg g
      have hM_nn := harmonicMass_nonneg g
      nlinarith
    have hAv_le : harmonicSchrodingerEnergy v - lam * harmonicMass v ≤
        (-lam) ^ (1 - N / (2 * s)) * Eg := by
      rw [hAv_eq]
      have hpot_le : (-lam) ^ (-N / (2 * s) - 1 / s) ≤ (-lam) ^ (1 - N / (2 * s)) := by
        refine Real.rpow_le_rpow_of_exponent_le hneglam_ge1 ?_
        have : 0 ≤ 1 / s := one_div_nonneg.mpr hs.le
        rw [neg_div]; linarith
      have hP_nn := harmonicPotentialEnergy_nonneg g
      dsimp only [Eg]; nlinarith
    have hQv_eq : (∫ x : E, |v.toFracSobolev.toLp x| ^ q) = (-lam) ^ (-N / (2 * s)) * Qg := by
      dsimp only [v, Qg]; rw [integral_abs_rpow_harmonicDilate hR_pos g]; change R ^ (-N) * Qg = _
      rw [hR_mass]
    have hQv_pos : 0 < ∫ x : E, |v.toFracSobolev.toLp x| ^ q := by
      rw [hQv_eq]; exact mul_pos (Real.rpow_pos_of_pos hneglam_pos _) hg_Q_pos
    have hhigh := harmonicActionFunctional_le_nehari_quotient hq.1 hulam v hAv_pos hQv_pos
    have hquot_le : (1 / 2 - 1 / q) *
        (harmonicSchrodingerEnergy v - lam * harmonicMass v) ^ (q / (q - 2)) /
          (∫ x : E, |v.toFracSobolev.toLp x| ^ q) ^ (2 / (q - 2)) ≤
        (-lam) ^ (1 - α) * ((1 / 2 - 1 / q) *
          (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2)))) := by
      rw [hQv_eq, Real.mul_rpow (Real.rpow_nonneg hneglam_pos.le _) hg_Q_pos.le,
        ← Real.rpow_mul hneglam_pos.le]
      have hnum_le : (harmonicSchrodingerEnergy v - lam * harmonicMass v) ^ (q / (q - 2)) ≤
          (-lam) ^ ((1 - N / (2 * s)) * (q / (q - 2))) * Eg ^ (q / (q - 2)) :=
        (Real.rpow_le_rpow hAv_pos.le hAv_le (div_nonneg hq0.le hqm2.le)).trans_eq <| by
          rw [Real.mul_rpow (Real.rpow_nonneg hneglam_pos.le _) hEg_pos.le,
            ← Real.rpow_mul hneglam_pos.le]
      have hexp_eq : (1 - N / (2 * s)) * (q / (q - 2)) - (-N / (2 * s)) * (2 / (q - 2)) =
          1 - α := by dsimp only [α]; field_simp [hs.ne', hqm2.ne']; ring
      calc (1 / 2 - 1 / q) *
              (harmonicSchrodingerEnergy v - lam * harmonicMass v) ^ (q / (q - 2)) /
            ((-lam) ^ (-N / (2 * s) * (2 / (q - 2))) * Qg ^ (2 / (q - 2)))
          ≤ (1 / 2 - 1 / q) *
              ((-lam) ^ ((1 - N / (2 * s)) * (q / (q - 2))) * Eg ^ (q / (q - 2))) /
            ((-lam) ^ (-N / (2 * s) * (2 / (q - 2))) * Qg ^ (2 / (q - 2))) := by gcongr
        _ = (1 / 2 - 1 / q) * (((-lam) ^ ((1 - N / (2 * s)) * (q / (q - 2))) /
              (-lam) ^ (-N / (2 * s) * (2 / (q - 2)))) *
              (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2)))) := by ring
        _ = (-lam) ^ (1 - α) *
              ((1 / 2 - 1 / q) * (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2)))) := by
            rw [← Real.rpow_sub hneglam_pos, hexp_eq]; ring
    have hchain := hlow.trans (hhigh.trans hquot_le)
    have hdiv_pos : 0 < (1 + k_rat) * ((-lam) / 2) := by positivity
    refine ((le_div_iff₀' hdiv_pos).mpr hchain).trans_eq ?_
    have hrpow1 : (-lam) ^ (1 - α) / (-lam) = (-lam) ^ (-α) := by
      rw [← Real.rpow_sub_one hneglam_pos.ne', show 1 - α - 1 = -α by ring]
    dsimp only [C₀]
    calc (-lam) ^ (1 - α) * ((1 / 2 - 1 / q) * (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2)))) /
          ((1 + k_rat) * (-lam / 2))
        = ((-lam) ^ (1 - α) / (-lam)) * ((2 / (1 + k_rat)) *
            ((1 / 2 - 1 / q) * (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2))))) := by
          field_simp [hneglam_pos.ne', h1k_pos.ne']
      _ = (2 / (1 + k_rat)) * ((1 / 2 - 1 / q) * (Eg ^ (q / (q - 2)) / Qg ^ (2 / (q - 2)))) *
          (-lam) ^ (-α) := by rw [hrpow1]; ring
  have htend_rhs : Tendsto (fun lam : ℝ ↦ C₀ * (-lam) ^ (-α)) atBot (𝓝 0) := by
    simpa [mul_zero] using
      ((tendsto_rpow_neg_atTop hα_pos).comp tendsto_neg_atBot_atTop).const_mul C₀
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htend_rhs
    (.of_forall fun lam ↦ harmonicMass_nonneg (u lam)) h_upper

/-- **Fixed-order `λ`-continuation uniqueness under standard Lean axioms**: at any fixed order
`0 < s₀ ≤ 1`, if `(s₀, -1)` has at most one nonzero a.e.-nonnegative Morse-index-`1` weak
solution, every such solution along `uIcc (-1) lam₀` is nondegenerate, and `L^q` *a priori* bounds
hold on `uIcc (-1) lam₀`, then `(s₀, lam₀)` has at most one nonzero a.e.-nonnegative
Morse-index-`1` weak solution. -/
theorem subsingleton_posMorseOne_of_fixed_order [Nontrivial E] {s₀ q lam₀ : ℝ} {hs₀ : 0 < s₀}
    (hs₁ : s₀ ≤ 1) (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs₀)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))]
    (huniq_neg1 : (posMorseOneLpSet (E := E) s₀ q (-1)).Subsingleton)
    (hapriori_lam : ∃ C : ℝ, ∀ lam ∈ uIcc (-1) lam₀,
      ∀ w ∈ posMorseOneLpSet (E := E) s₀ q lam, ‖w‖ ≤ C)
    (hnd_s₀ : ∀ {lam : ℝ}, lam ∈ uIcc (-1) lam₀ →
      ∀ u : HarmonicFracSobolev E hs₀,
        u ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) →
        IsHarmonicWeakSolution q lam u → HasHarmonicMorseIndexOne q lam u →
        IsHarmonicNondegenerate q lam u) :
    ∀ u₁ u₂ : HarmonicFracSobolev E hs₀,
      u₁ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₁.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₁ → HasHarmonicMorseIndexOne q lam₀ u₁ →
      u₂ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₂.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₂ → HasHarmonicMorseIndexOne q lam₀ u₂ →
      u₁ = u₂ := by
  classical
  set a := min (-1) lam₀
  set b := max (-1) lam₀
  have hab : a ≤ b := min_le_max
  have hb_lt : b < harmonicFirstEigenvalue E hs₀ :=
    max_lt (lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs₀)) hlam₀
  have hlam_lt : ∀ t ∈ Icc a b, t < harmonicFirstEigenvalue E hs₀ := fun _ ht ↦
    lt_of_le_of_lt ht.2 hb_lt
  let A_of := harmonicShiftedResolventLpQTotal (E := E) hs₀ hq₀
  have hA_eq : ∀ (t : ℝ) (ht : t ∈ Icc a b),
      A_of t = harmonicShiftedResolventLpQ hs₀ hq₀ (hlam_lt t ht) := fun t ht ↦
    harmonicShiftedResolventLpQTotal_eq hs₀ hq₀ (hlam_lt t ht)
  have hA_cont : ContinuousOn A_of (Icc a b) :=
    (continuousOn_harmonicShiftedResolventLpQTotal hs₀ hq₀).mono hlam_lt
  have hend : (posMorseOneLpSet (E := E) s₀ q a).Subsingleton ∨
      (posMorseOneLpSet (E := E) s₀ q b).Subsingleton := by
    rcases le_total (-1) lam₀ with hle | hge
    · left; simpa [a, min_eq_left hle] using huniq_neg1
    · right; simpa [b, max_eq_left hge] using huniq_neg1
  let dir : ℝ := if (posMorseOneLpSet (E := E) s₀ q a).Subsingleton then 1 else -1
  let base : ℝ := if (posMorseOneLpSet (E := E) s₀ q a).Subsingleton then a else b
  let θ (r : ℝ) : ℝ := base + dir * r
  have hθ_mem : ∀ r ∈ Icc 0 (b - a), θ r ∈ Icc a b := fun r ⟨hr0, hr1⟩ ↦ by
    dsimp only [θ, base, dir]; split_ifs <;> constructor <;> linarith
  have hθ_cont : Continuous θ := continuous_const.add (continuous_const.mul continuous_id)
  let F (r : ℝ) := posMorseOneLpSet (E := E) s₀ q (θ r)
  have hF0 : (F 0).Subsingleton := by
    dsimp only [F, θ, base, dir]
    split_ifs with ha_sub
    · simpa using ha_sub
    · simpa using hend.resolve_left ha_sub
  obtain ⟨Cap, hCap⟩ := hapriori_lam
  set Cpos : ℝ := max Cap 1
  obtain ⟨MA, hMA_pos, hMA⟩ : ∃ MA : ℝ, 0 < MA ∧ ∀ t ∈ Icc a b, ‖A_of t‖ ≤ MA := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hA_cont).isBounded.exists_norm_le
    exact ⟨max M 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun t ht ↦ le_trans (hM _ ⟨t, ht, rfl⟩) (le_max_left _ _)⟩
  let Ktr := isSubcritNemytskiiKernel_trunc hq₀.1
  have hcomp_F : ∀ (r_seq : ℕ → ℝ)
      (w_seq : ℕ → Lp ℝ (ENNReal.ofReal q) (volume : Measure E)) (r₀ : ℝ),
      (∀ n, r_seq n ∈ Icc 0 (b - a) ∧ w_seq n ∈ F (r_seq n)) →
      Tendsto r_seq atTop (𝓝 r₀) →
      ∃ w₀ ∈ F r₀, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ Tendsto (w_seq ∘ ψ) atTop (𝓝 w₀) := by
    intro r_seq w_seq r₀ hseq hr_lim
    have hr₀ : r₀ ∈ Icc 0 (b - a) :=
      isClosed_Icc.mem_of_tendsto hr_lim (.of_forall fun n ↦ (hseq n).1)
    have ht₀ : θ r₀ ∈ Icc a b := hθ_mem r₀ hr₀
    have ht_seq : ∀ n, θ (r_seq n) ∈ Icc a b := fun n ↦ hθ_mem (r_seq n) (hseq n).1
    have ht_lim : Tendsto (fun n ↦ θ (r_seq n)) atTop (𝓝 (θ r₀)) :=
      (hθ_cont.tendsto r₀).comp hr_lim
    have hAt_lim : Tendsto (fun n ↦ A_of (θ (r_seq n))) atTop (𝓝 (A_of (θ r₀))) :=
      (hA_cont (θ r₀) ht₀).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨ht_lim, .of_forall ht_seq⟩)
    have hdata : ∀ n, ∃ u : HarmonicFracSobolev E hs₀,
        u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
        IsHarmonicWeakSolution q (θ (r_seq n)) u ∧
        HasHarmonicMorseIndexOne q (θ (r_seq n)) u ∧
        harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u = w_seq n := by
      intro n; obtain ⟨hs', _, u, hu_ne, hnn, hweak, hmorse, hJu⟩ := (hseq n).2
      have hhs : hs' = hs₀ := Subsingleton.elim _ _; subst hhs
      exact ⟨u, hu_ne, hnn, hweak, hmorse, hJu⟩
    choose un hun_ne hun_nn hun_weak hun_morse hun_J using hdata
    have hw_fp : ∀ n,
        w_seq n ≠ 0 ∧ A_of (θ (r_seq n)) (nemytskiiTrunc hq₀.1 (w_seq n)) = w_seq n := by
      intro n; rw [hA_eq (θ (r_seq n)) (ht_seq n)]
      exact (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq₀ (hlam_lt _ (ht_seq n))
        (w_seq n)).mpr ⟨un n, hun_ne n, hun_nn n, hun_weak n, hun_J n⟩
    have hw_lower : ∀ n, (1 / MA) ^ (1 / (q - 2)) ≤ ‖w_seq n‖ := fun n ↦ by
      have hw_pos : 0 < ‖w_seq n‖ := norm_pos_iff.mpr (hw_fp n).1
      have h1 : ‖w_seq n‖ ≤ MA * ‖w_seq n‖ ^ (q - 1) := by
        calc ‖w_seq n‖ = ‖A_of (θ (r_seq n)) (nemytskiiTrunc hq₀.1 (w_seq n))‖ :=
              congrArg norm (hw_fp n).2.symm
          _ ≤ ‖A_of (θ (r_seq n))‖ * ‖nemytskiiTrunc hq₀.1 (w_seq n)‖ :=
              (A_of (θ (r_seq n))).le_opNorm _
          _ ≤ MA * ‖w_seq n‖ ^ (q - 1) :=
              mul_le_mul (hMA _ (ht_seq n)) (norm_nemytskiiMap_le Ktr (w_seq n))
                (norm_nonneg _) hMA_pos.le
      have hpow : ‖w_seq n‖ ^ (q - 1) = ‖w_seq n‖ * ‖w_seq n‖ ^ (q - 2) := by
        nth_rw 2 [← Real.rpow_one ‖w_seq n‖]; rw [← Real.rpow_add hw_pos]; congr 1; ring
      rw [hpow] at h1
      have h2 : 1 / MA ≤ ‖w_seq n‖ ^ (q - 2) :=
        (div_le_iff₀' hMA_pos).mpr (le_of_mul_le_mul_left (by linarith) hw_pos)
      have hqm2 : 0 < q - 2 := sub_pos.mpr hq₀.1
      have h3 := Real.rpow_le_rpow (by positivity) h2 (one_div_nonneg.mpr hqm2.le)
      rwa [← Real.rpow_mul hw_pos.le, mul_one_div_cancel hqm2.ne', Real.rpow_one] at h3
    let g_seq (n : ℕ) := nemytskiiTrunc hq₀.1 (w_seq n)
    have hg_bdd : ∀ n, ‖g_seq n‖ ≤ Cpos ^ (q - 1) := fun n ↦ by
      have hmem_u : θ (r_seq n) ∈ uIcc (-1) lam₀ := by rw [uIcc]; exact ht_seq n
      have hw_le : ‖w_seq n‖ ≤ Cpos :=
        (hCap (θ (r_seq n)) hmem_u (w_seq n) (hseq n).2).trans (le_max_left _ _)
      exact (norm_nemytskiiMap_le Ktr (w_seq n)).trans
        (Real.rpow_le_rpow (norm_nonneg _) hw_le (by linarith [hq₀.1]))
    have hcomp₀ : IsCompactOperator (A_of (θ r₀)) := by
      rw [hA_eq (θ r₀) ht₀]; exact isCompactOperator_harmonicShiftedResolventLpQ _ _ _
    obtain ⟨Kset, hKset, hKsub⟩ := hcomp₀.image_closedBall_subset_compact (Cpos ^ (q - 1))
    obtain ⟨w₀, _, ψ, hψ, hy_lim⟩ := hKset.tendsto_subseq fun n ↦
      hKsub ⟨g_seq n, mem_closedBall_zero_iff.mpr (hg_bdd n), rfl⟩
    have hw_sub_lim : Tendsto (w_seq ∘ ψ) atTop (𝓝 w₀) := by
      have hdiff : Tendsto (fun k ↦ (A_of (θ (r_seq (ψ k))) - A_of (θ r₀)) (g_seq (ψ k)))
          atTop (𝓝 0) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have h0 : Tendsto (fun k ↦ ‖A_of (θ (r_seq (ψ k))) - A_of (θ r₀)‖ * Cpos ^ (q - 1))
            atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp
            (hAt_lim.comp hψ.tendsto_atTop)).mul_const (Cpos ^ (q - 1))
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h0
        rw [sub_zero]
        exact ((A_of (θ (r_seq (ψ k))) - A_of (θ r₀)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_left (hg_bdd (ψ k)) (norm_nonneg _))
      have hsum := hy_lim.add hdiff
      rw [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      change A_of (θ r₀) (g_seq (ψ k)) +
        (A_of (θ (r_seq (ψ k))) - A_of (θ r₀)) (g_seq (ψ k)) = w_seq (ψ k)
      rw [FunLike.coe_sub, Pi.sub_apply, add_sub_cancel]; exact (hw_fp (ψ k)).2
    have hw₀_ne : w₀ ≠ 0 := by
      have hge := ge_of_tendsto hw_sub_lim.norm (.of_forall fun k ↦ hw_lower (ψ k))
      have hpos : 0 < (1 / MA) ^ (1 / (q - 2)) :=
        Real.rpow_pos_of_pos (div_pos zero_lt_one hMA_pos) _
      exact norm_pos_iff.mp (lt_of_lt_of_le hpos hge)
    have hw₀_fp : harmonicShiftedResolventLpQ hs₀ hq₀ (hlam_lt (θ r₀) ht₀)
        (nemytskiiTrunc hq₀.1 w₀) = w₀ := by
      rw [← hA_eq (θ r₀) ht₀]
      have hlhs := tendsto_clm_apply_seq (hAt_lim.comp hψ.tendsto_atTop)
        (((hasStrictFDerivAt_nemytskiiMap Ktr w₀).continuousAt.tendsto).comp hw_sub_lim)
      exact tendsto_nhds_unique hlhs (hw_sub_lim.congr fun k ↦ (hw_fp (ψ k)).2.symm)
    obtain ⟨u₀, hu₀_ne, hu₀_nn, hu₀_weak, hJu₀⟩ :=
      (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq₀ (hlam_lt (θ r₀) ht₀) w₀).mp
        ⟨hw₀_ne, hw₀_fp⟩
    have hmorse₀ : HasHarmonicMorseIndexOne q (θ r₀) u₀ :=
      morseIndexOne_of_seq_tendsto
        (fun _ ↦ hq₀) (fun k ↦ hlam_lt _ (ht_seq (ψ k)))
        (fun k ↦ hun_ne (ψ k)) (fun k ↦ hun_weak (ψ k)) (fun k ↦ hun_morse (ψ k))
        hq₀ (hlam_lt (θ r₀) ht₀) hu₀_ne hu₀_weak
        (by
          rw [← hA_eq (θ r₀) ht₀]
          exact (hAt_lim.comp hψ.tendsto_atTop).congr fun k ↦
            hA_eq (θ (r_seq (ψ k))) (ht_seq (ψ k)))
        (by rw [hJu₀]; exact hw_sub_lim.congr fun k ↦ (hun_J (ψ k)).symm)
    exact ⟨w₀, ⟨hs₀, hq₀, u₀, hu₀_ne, hu₀_nn, hu₀_weak, hmorse₀, hJu₀⟩, ψ, hψ, hw_sub_lim⟩
  have hloc_both : ∀ r₀ ∈ Icc 0 (b - a), ∀ w₀ ∈ F r₀,
      (∃ δ > 0, ∃ γ : ℝ → Lp ℝ (ENNReal.ofReal q) (volume : Measure E),
        ContinuousWithinAt γ (Icc 0 (b - a)) r₀ ∧ γ r₀ = w₀ ∧
        ∀ r ∈ Icc 0 (b - a), |r - r₀| < δ → γ r ∈ F r) ∧
      (∃ δ > 0, ∃ rad > 0, ∀ r ∈ Icc 0 (b - a), |r - r₀| < δ →
        (F r ∩ Metric.closedBall w₀ rad).Subsingleton) := by
    intro r₀ hr₀ w₀ hw₀
    have ht₀ : θ r₀ ∈ Icc a b := hθ_mem r₀ hr₀
    obtain ⟨hs', _, u₀, hu₀_ne, hu₀_nn, hu₀_weak, hmorse₀, hJu₀⟩ := hw₀
    have hhs : hs₀ = hs' := Subsingleton.elim _ _; subst hhs
    have hnd₀ := hnd_s₀ (by rw [uIcc]; exact ht₀) u₀ hu₀_ne hu₀_nn hu₀_weak hmorse₀
    have hw₀_fp := (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq₀ (hlam_lt (θ r₀) ht₀) w₀).mpr
      ⟨u₀, hu₀_ne, hu₀_nn, hu₀_weak, hJu₀⟩
    have hker₀ : ∀ h, (A_of ∘ θ) r₀ (nemytskiiDerivCLM Ktr w₀ h) = h → h = 0 := by
      simp only [Function.comp_apply, hA_eq (θ r₀) ht₀, ← hJu₀]
      exact ker_resolvent_deriv_trivial_of_nondegenerate hq₀ (hlam_lt (θ r₀) ht₀) hu₀_nn hnd₀
    have hAθ_cont : ContinuousWithinAt (A_of ∘ θ) (Icc 0 (b - a)) r₀ :=
      (hA_cont (θ r₀) ht₀).comp hθ_cont.continuousWithinAt hθ_mem
    have hAθ_comp : IsCompactOperator ((A_of ∘ θ) r₀) := by
      simp only [Function.comp_apply, hA_eq (θ r₀) ht₀]
      exact isCompactOperator_harmonicShiftedResolventLpQ _ _ _
    obtain ⟨δ₁, hδ₁_pos, rad, hrad_pos, γ, hγ_0, hγ_cont, hγ_spec, hγ_uniq⟩ :=
      exists_local_fixedPoint_of_continuousWithinAt Ktr hr₀ hAθ_cont hAθ_comp
        (by
          rw [Function.comp_apply, hA_eq (θ r₀) ht₀,
            show nemytskiiMap Ktr w₀ = nemytskiiTrunc hq₀.1 w₀ from rfl]
          exact hw₀_fp.2)
        hker₀
    have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_fp.1
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousWithinAt_iff.mp hγ_cont (‖w₀‖ / 2)
      (half_pos hw₀_pos)
    set δ₃ := min δ₁ δ₂
    have hδ₃_pos : 0 < δ₃ := lt_min hδ₁_pos hδ₂_pos
    have hγ_sol : ∀ (r : ℝ) (hr : r ∈ Icc 0 (b - a)), |r - r₀| < δ₃ →
        ∃ u : HarmonicFracSobolev E hs₀,
          u ≠ 0 ∧ (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
          IsHarmonicWeakSolution q (θ r) u ∧
          harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u = γ r := by
      intro r hr hrd
      have h1 : |r - r₀| < δ₁ := lt_of_lt_of_le hrd (min_le_left _ _)
      have h2 : dist r r₀ < δ₂ := by
        rw [Real.dist_eq]; exact lt_of_lt_of_le hrd (min_le_right _ _)
      have hdist_γ : ‖γ r - w₀‖ < ‖w₀‖ / 2 := by simpa [dist_eq_norm, hγ_0] using hδ₂ hr h2
      have hγ_ne : γ r ≠ 0 := fun h0 ↦ by rw [h0, zero_sub, norm_neg] at hdist_γ; linarith
      have hfp := (hγ_spec r hr h1).2
      simp only [Function.comp_apply, hA_eq (θ r) (hθ_mem r hr)] at hfp
      exact (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq₀ (hlam_lt _ (hθ_mem r hr))
        (γ r)).mp ⟨hγ_ne, hfp⟩
    have hev_morse : ∃ δ₄ > 0, δ₄ ≤ δ₃ ∧ ∀ r : ℝ, r ∈ Icc 0 (b - a) → |r - r₀| < δ₄ →
        ∀ u : HarmonicFracSobolev E hs₀,
          u ≠ 0 → IsHarmonicWeakSolution q (θ r) u →
          harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u = γ r →
          HasHarmonicMorseIndexOne q (θ r) u := by
      by_contra hno; push Not at hno
      have hbad : ∀ n : ℕ, ∃ r : ℝ, r ∈ Icc 0 (b - a) ∧
          |r - r₀| < min δ₃ (1 / ((n : ℝ) + 1)) ∧
          ∃ u : HarmonicFracSobolev E hs₀,
            u ≠ 0 ∧ IsHarmonicWeakSolution q (θ r) u ∧
            harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u = γ r ∧
            ¬ HasHarmonicMorseIndexOne q (θ r) u := fun n ↦
        hno (min δ₃ (1 / ((n : ℝ) + 1))) (lt_min hδ₃_pos (by positivity)) (min_le_left _ _)
      choose rn hrn hrn_d un hun_ne hun_weak hun_J hun_not using hbad
      have hrn_lim : Tendsto rn atTop (𝓝 r₀) := by
        rw [Metric.tendsto_atTop]; intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt (K := ℝ) hε
        refine ⟨N, fun n hn ↦ ?_⟩
        rw [Real.dist_eq]
        have hcast : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by
          linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn]
        exact lt_of_lt_of_le (lt_of_lt_of_le (hrn_d n) (min_le_right _ _))
          ((one_div_le_one_div_of_le (by positivity) hcast).trans hN.le)
      have hrn_nhdsW : Tendsto rn atTop (𝓝[Icc 0 (b - a)] r₀) :=
        tendsto_nhdsWithin_iff.mpr ⟨hrn_lim, .of_forall hrn⟩
      have hA_rn : Tendsto (fun n ↦ harmonicShiftedResolventLpQ hs₀ hq₀
          (hlam_lt (θ (rn n)) (hθ_mem (rn n) (hrn n))))
          atTop (𝓝 (harmonicShiftedResolventLpQ hs₀ hq₀ (hlam_lt (θ r₀) ht₀))) := by
        rw [← hA_eq (θ r₀) ht₀]
        exact (hAθ_cont.tendsto.comp hrn_nhdsW).congr fun n ↦
          hA_eq (θ (rn n)) (hθ_mem (rn n) (hrn n))
      have hJ_rn : Tendsto (fun n ↦ harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 (un n))
          atTop (𝓝 (harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₀)) := by
        simp_rw [hun_J, hJu₀]; exact hγ_0 ▸ hγ_cont.tendsto.comp hrn_nhdsW
      have hev := eventually_morseIndexOne_of_tendsto
        (fun _ ↦ hq₀) (fun n ↦ hlam_lt _ (hθ_mem (rn n) (hrn n)))
        hun_ne hun_weak hq₀ (hlam_lt (θ r₀) ht₀) hu₀_ne hu₀_weak hmorse₀ hnd₀ hA_rn hJ_rn
      obtain ⟨n, hn⟩ := hev.exists
      exact hun_not n hn
    obtain ⟨δ₄, hδ₄_pos, hδ₄_le, hδ₄_morse⟩ := hev_morse
    refine ⟨⟨δ₄, hδ₄_pos, γ, hγ_cont, hγ_0, fun r hr hrd ↦ ?_⟩,
      ⟨δ₁, hδ₁_pos, rad, hrad_pos, fun r hr hrd w₁ ⟨hw₁F, hw₁B⟩ w₂ ⟨hw₂F, hw₂B⟩ ↦ ?_⟩⟩
    · obtain ⟨u, hu_ne, hu_nn, hu_weak, hJu⟩ := hγ_sol r hr (lt_of_lt_of_le hrd hδ₄_le)
      exact ⟨hs₀, hq₀, u, hu_ne, hu_nn, hu_weak, hδ₄_morse r hr hrd u hu_ne hu_weak hJu, hJu⟩
    · obtain ⟨hs1, _, u₁, hu₁_ne, hu₁_nn, hu₁_weak, _, hJu₁⟩ := hw₁F
      obtain ⟨hs2, _, u₂, hu₂_ne, hu₂_nn, hu₂_weak, _, hJu₂⟩ := hw₂F
      have hhs1 : hs₀ = hs1 := Subsingleton.elim _ _
      have hhs2 : hs₀ = hs2 := Subsingleton.elim _ _
      subst hhs1; subst hhs2
      have hfp1 := (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq₀ (hlam_lt _ (hθ_mem r hr))
        w₁).mpr ⟨u₁, hu₁_ne, hu₁_nn, hu₁_weak, hJu₁⟩
      have hfp2 := (truncFixedPoint_iff_nonneg_weakSolution hs₁ hq₀ (hlam_lt _ (hθ_mem r hr))
        w₂).mpr ⟨u₂, hu₂_ne, hu₂_nn, hu₂_weak, hJu₂⟩
      have heq1 := hγ_uniq r hr hrd w₁ hw₁B (by
        rw [Function.comp_apply, hA_eq (θ r) (hθ_mem r hr),
          show nemytskiiMap Ktr w₁ = nemytskiiTrunc hq₀.1 w₁ from rfl]; exact hfp1.2)
      have heq2 := hγ_uniq r hr hrd w₂ hw₂B (by
        rw [Function.comp_apply, hA_eq (θ r) (hθ_mem r hr),
          show nemytskiiMap Ktr w₂ = nemytskiiTrunc hq₀.1 w₂ from rfl]; exact hfp2.2)
      exact heq1.trans heq2.symm
  have hall := subsingleton_of_compact_continuation (sub_nonneg.mpr hab) F hF0 hcomp_F
    (fun r₀ hr₀ w₀ hw₀ ↦ (hloc_both r₀ hr₀ w₀ hw₀).1)
    (fun r₀ hr₀ w₀ hw₀ ↦ (hloc_both r₀ hr₀ w₀ hw₀).2)
  have hlam₀_mem : lam₀ ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  set r_end : ℝ := if (posMorseOneLpSet (E := E) s₀ q a).Subsingleton
    then lam₀ - a else b - lam₀
  have hr_end : r_end ∈ Icc 0 (b - a) := by
    dsimp only [r_end]; split_ifs <;> constructor <;> linarith [hlam₀_mem.1, hlam₀_mem.2]
  have hθ_end : θ r_end = lam₀ := by dsimp only [θ, base, dir, r_end]; split_ifs <;> ring
  have hlam₀_sub : (posMorseOneLpSet (E := E) s₀ q lam₀).Subsingleton := by
    simpa only [F, hθ_end] using hall r_end hr_end
  intro u₁ u₂ hu₁_ne hu₁_nn hu₁_w hu₁_m hu₂_ne hu₂_nn hu₂_w hu₂_m
  have hw_eq : harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₁ =
      harmonicToLpQCLM hs₀ hq₀.1.le hq₀.2 u₂ :=
    hlam₀_sub ⟨hs₀, hq₀, u₁, hu₁_ne, hu₁_nn, hu₁_w, hu₁_m, rfl⟩
      ⟨hs₀, hq₀, u₂, hu₂_ne, hu₂_nn, hu₂_w, hu₂_m, rfl⟩
  exact harmonicToLpQCLM_injective hs₀ hq₀ hw_eq

section ExplicitCarrier

variable (E)

/-- Spectral nondegeneracy property at fractional order `s`: every nonzero a.e.-nonnegative
subcritical Morse-index-`1` weak solution of `((-Δ)^s + ‖x‖² - λ) u = |u|^{q - 2} u` (`λ < λ_{1,s}`)
has trivial linearized kernel `IsHarmonicNondegenerate q lam u`. -/
@[expose]
def IsHarmonicMorseOneNondegenerate (s : ℝ) : Prop :=
  ∀ {q lam : ℝ} (hs : 0 < s), IsHarmonicSobolevSubcritical E s q →
    lam < harmonicFirstEigenvalue E hs →
    ∀ u : HarmonicFracSobolev E hs,
      u ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam u → HasHarmonicMorseIndexOne q lam u →
      IsHarmonicNondegenerate q lam u

/-- Compact-box `L^q(E)` *a priori* boundedness property above fractional order `s₀`: on every
compact box `[s_lo, s_hi] × [a, b]` with `s₀ ≤ s_lo ≤ s_hi ≤ 1` and `b < λ_{1,s}` for all
`s ∈ [s_lo, s_hi]`, all nonzero a.e.-nonnegative Morse-index-`1` weak solutions are uniformly
bounded in `L^q(E)`. -/
@[expose]
def HasHarmonicMorseOneLpBounded [Nontrivial E] (s₀ q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] : Prop :=
  ∀ {s_lo s_hi a b : ℝ}, s₀ ≤ s_lo → s_lo ≤ s_hi → s_hi ≤ 1 → a ≤ b →
    (∀ s : ℝ, s ∈ Icc s_lo s_hi → ∃ hs : 0 < s, b < harmonicFirstEigenvalue E hs) →
    ∃ C : ℝ, ∀ s ∈ Icc s_lo s_hi, ∀ lam ∈ Icc a b,
      ∀ w ∈ posMorseOneLpSet (E := E) s q lam, ‖w‖ ≤ C

end ExplicitCarrier

theorem IsHarmonicMorseOneNondegenerate_def (s : ℝ) :
    IsHarmonicMorseOneNondegenerate E s =
      ∀ {q lam : ℝ} (hs : 0 < s), IsHarmonicSobolevSubcritical E s q →
        lam < harmonicFirstEigenvalue E hs →
        ∀ u : HarmonicFracSobolev E hs,
          u ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) →
          IsHarmonicWeakSolution q lam u → HasHarmonicMorseIndexOne q lam u →
          IsHarmonicNondegenerate q lam u :=
  rfl

theorem HasHarmonicMorseOneLpBounded_def [Nontrivial E] (s₀ q : ℝ)
    [Fact (1 ≤ ENNReal.ofReal q)] :
    HasHarmonicMorseOneLpBounded E s₀ q =
      ∀ {s_lo s_hi a b : ℝ}, s₀ ≤ s_lo → s_lo ≤ s_hi → s_hi ≤ 1 → a ≤ b →
        (∀ s : ℝ, s ∈ Icc s_lo s_hi → ∃ hs : 0 < s, b < harmonicFirstEigenvalue E hs) →
        ∃ C : ℝ, ∀ s ∈ Icc s_lo s_hi, ∀ lam ∈ Icc a b,
          ∀ w ∈ posMorseOneLpSet (E := E) s q lam, ‖w‖ ≤ C :=
  rfl

/-- Energy-space local Cauchy well-posedness with blow-up alternative for the focusing fractional
NLS with harmonic potential `i ∂_t ψ = (-Δ)^s ψ + ‖x‖² ψ - |ψ|^{q - 2} ψ` on
`ComplexHarmonicFracSobolev E hs`: every initial datum `ψ₀` admits a forward weak energy solution
`(T, ψ)` continuous into `ComplexHarmonicFracSobolev E hs` conserving Hamiltonian energy and
satisfying the maximal-lifespan blow-up alternative. -/
@[expose]
def HasHarmonicFracNLSLocalWellPosed {s : ℝ} (hs : 0 < s) (q : ℝ) : Prop :=
  ∀ ψ₀ : ComplexHarmonicFracSobolev E hs,
    ∃ (T : ℝ≥0∞) (ψ : ℝ → ComplexHarmonicFracSobolev E hs),
      ψ 0 = ψ₀ ∧
      IsHarmonicFracNLSSolutionOn hs q T ψ ∧
      ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
      (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
        (ψ t).hamiltonianEnergy q = (ψ 0).hamiltonianEnergy q) ∧
      (T < ⊤ → ¬ ∃ M : ℝ, ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ‖ψ t‖ ≤ M)

theorem HasHarmonicFracNLSLocalWellPosed_def {s : ℝ} (hs : 0 < s) (q : ℝ) :
    HasHarmonicFracNLSLocalWellPosed (E := E) hs q =
      ∀ ψ₀ : ComplexHarmonicFracSobolev E hs,
        ∃ (T : ℝ≥0∞) (ψ : ℝ → ComplexHarmonicFracSobolev E hs),
          ψ 0 = ψ₀ ∧
          IsHarmonicFracNLSSolutionOn hs q T ψ ∧
          ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
          (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
            (ψ t).hamiltonianEnergy q = (ψ 0).hamiltonianEnergy q) ∧
          (T < ⊤ → ¬ ∃ M : ℝ, ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ‖ψ t‖ ≤ M) :=
  rfl

private theorem nonvacuity_harmonicSubcritical_real_one :
    IsHarmonicSobolevSubcritical ℝ 1 7 ∧
      2 + 4 * (1 : ℝ) / (Module.finrank ℝ ℝ : ℝ) < 7 ∧
      0 < 2 * (Module.finrank ℝ ℝ : ℝ) - ((Module.finrank ℝ ℝ : ℝ) - 2 * 1) * 7 ∧
      0 < (7 - 2) * (Module.finrank ℝ ℝ : ℝ) - 4 * 1 ∧
      (-1 : ℝ) < harmonicFirstEigenvalue ℝ zero_lt_one ∧
      1 ≤ ENNReal.ofReal (7 : ℝ) ∧
      1 ≤ ENNReal.ofReal (conjPowerExp 7) ∧
      ∃ u : HarmonicFracSobolev ℝ zero_lt_one,
        u ≠ 0 ∧ ∀ᵐ x : ℝ ∂volume, 0 ≤ u.toFracSobolev.toLp x := by
  have hsub : IsHarmonicSobolevSubcritical ℝ 1 7 := by
    refine ⟨by norm_num, ?_⟩; rw [Module.finrank_self]; norm_num
  have hsup : 2 + 4 * (1 : ℝ) / (Module.finrank ℝ ℝ : ℝ) < 7 := by
    rw [Module.finrank_self]; norm_num
  have hden := harmonicSubcritical_denom_pos hsub
  have hnum := harmonicSupercritical_numer_pos hsup
  have hlam : (-1 : ℝ) < harmonicFirstEigenvalue ℝ zero_lt_one :=
    lt_trans (by norm_num) (harmonicFirstEigenvalue_pos zero_lt_one)
  have hq1 : 1 ≤ ENNReal.ofReal (7 : ℝ) := (fact_one_le_ofReal_q hsub.1).out
  have hqc : 1 ≤ ENNReal.ofReal (conjPowerExp 7) := (fact_one_le_conjPowerExp hsub.1).out
  exact ⟨hsub, hsup, hden, hnum, hlam, hq1, hqc,
    exists_nonzero_harmonicFracSobolev (E := ℝ) zero_lt_one⟩

private theorem nonvacuity_hiroseOhta_real_one :
    IsHarmonicSobolevSubcritical ℝ 1 7 ∧
      ∃ u : HarmonicFracSobolev ℝ zero_lt_one,
        u ≠ 0 ∧ (∀ᵐ x : ℝ ∂volume, 0 ≤ u.toFracSobolev.toLp x) ∧
        IsHarmonicWeakSolution 7 (-1) u ∧ HasHarmonicMorseIndexOne 7 (-1) u ∧
        ∃ (hfact : Fact (1 ≤ ENNReal.ofReal (7 : ℝ))),
          ∃ w ∈ @posMorseOneLpSet ℝ _ _ _ _ _ _ 1 7 (-1) hfact, w ≠ 0 := by
  have hsub : IsHarmonicSobolevSubcritical ℝ 1 7 := nonvacuity_harmonicSubcritical_real_one.1
  have hlam : (-1 : ℝ) < harmonicFirstEigenvalue ℝ zero_lt_one :=
    nonvacuity_harmonicSubcritical_real_one.2.2.2.2.1
  have hfact : Fact (1 ≤ ENNReal.ofReal (7 : ℝ)) := fact_one_le_ofReal_q hsub.1
  obtain ⟨u, hu_gs, hu_nn⟩ := exists_nonneg_harmonicGroundState zero_lt_one le_rfl hsub hlam
  have hmorse : HasHarmonicMorseIndexOne 7 (-1) u :=
    hasHarmonicMorseIndexOne_of_isHarmonicGroundState hsub hu_gs
  refine ⟨hsub, u, hu_gs.1, hu_nn, hu_gs.2.1, hmorse, hfact,
    harmonicToLpQCLM zero_lt_one hsub.1.le hsub.2 u,
    ⟨zero_lt_one, hsub, u, hu_gs.1, hu_nn, hu_gs.2.1, hmorse, rfl⟩, ?_⟩
  intro h0
  exact hu_gs.1 (harmonicToLpQCLM_injective zero_lt_one hsub (h0.trans (map_zero _).symm))

/-- Hypothesis sharpness (standard Lean axioms): dropping a.e.-nonnegativity in
`hiroseOhta_harmonicSchrodinger_unique_positive` fails because `u` and `-u` are distinct nonzero
Morse-index-`1` weak solutions. -/
private theorem sharpness_hiroseOhta_needs_nonneg :
    ∃ u : HarmonicFracSobolev ℝ zero_lt_one,
      u ≠ 0 ∧ -u ≠ 0 ∧ u ≠ -u ∧
      IsHarmonicWeakSolution 7 (-1) u ∧ HasHarmonicMorseIndexOne 7 (-1) u ∧
      IsHarmonicWeakSolution 7 (-1) (-u) ∧ HasHarmonicMorseIndexOne 7 (-1) (-u) := by
  have hsub : IsHarmonicSobolevSubcritical ℝ 1 7 := nonvacuity_harmonicSubcritical_real_one.1
  have hlam : (-1 : ℝ) < harmonicFirstEigenvalue ℝ zero_lt_one :=
    nonvacuity_harmonicSubcritical_real_one.2.2.2.2.1
  obtain ⟨u, hu_gs, -⟩ := exists_nonneg_harmonicGroundState zero_lt_one le_rfl hsub hlam
  have hneg_gs : IsHarmonicGroundState 7 (-1) (-u) := IsHarmonicGroundState.neg hu_gs
  have hne_neg : u ≠ -u := fun h ↦ by
    have h2 : (2 : ℝ) • u = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
    exact hu_gs.1 ((smul_eq_zero.mp h2).resolve_left two_ne_zero)
  exact ⟨u, hu_gs.1, hneg_gs.1, hne_neg, hu_gs.2.1,
    hasHarmonicMorseIndexOne_of_isHarmonicGroundState hsub hu_gs,
    hneg_gs.2.1, hasHarmonicMorseIndexOne_of_isHarmonicGroundState hsub hneg_gs⟩

private theorem nonvacuity_harmonicFracSchrodinger_continuous_rep_one :
    ∃ u : HarmonicFracSobolev ℝ zero_lt_one,
      u ≠ 0 ∧ IsHarmonicWeakSolution 7 (-1) u ∧
      ∃ f : ℝ → ℝ, Continuous f ∧ (u.toFracSobolev.toLp : ℝ → ℝ) =ᵐ[volume] f := by
  obtain ⟨-, u, hu_ne, -, hu_weak, -⟩ := nonvacuity_hiroseOhta_real_one
  have hdim : (Module.finrank ℝ ℝ : ℝ) < 2 * (1 : ℝ) := by
    rw [Module.finrank_self]; norm_num
  exact ⟨u, hu_ne, hu_weak, FractionalSobolev.toZeroAtInfty hdim u.toFracSobolev,
    (FractionalSobolev.toZeroAtInfty hdim u.toFracSobolev).continuous,
    FractionalSobolev.coe_ae_eq_toZeroAtInfty hdim u.toFracSobolev⟩

end StandardAxiomConsequences

/-! ### 2. Canonical Published Elliptic, Spectral, and Dynamical Pillars -/

section CanonicalPillars

/-- **Stationary fractional Pohožaev identity** (`0 < s < 1`: X. Chang and Z.-Q. Wang,
*Nonlinearity* **26** (2013), 479–494, Prop. 4.1; X. Ros-Oton and J. Serra, *Arch. Ration. Mech.
Anal.* **213** (2014), 587–628, Thm. 1.1 & §6; S. Secchi, *Topol. Methods Nonlinear Anal.* **47**
(2016), 19–41; V. Ambrosio, *Nonlinear Fractional Schrödinger Equations in $\mathbb{R}^N$*,
Birkhäuser (2021); `s = 1`: J. Zhang, *Z. Angew. Math. Phys.* **51** (2000), 498–503;
R. Fukuizumi, *Discrete Contin. Dyn. Syst.* **7** (2001), 525–544; T. Cazenave, *Semilinear
Schrödinger Equations*, Courant Lecture Notes **10**, AMS (2003), Ch. 8 & §9.2): every weak
solution `u ∈ HarmonicFracSobolev E hs` (`0 < s ≤ 1`, `2 < q < 2^*_s`) satisfies
`HarmonicPohozaevIdentity q lam u`. -/
megatheorem harmonicFracSchrodinger_pohozaev [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    HarmonicPohozaevIdentity q lam u

/-- **De Giorgi–Moser–Silvestre and Brézis–Kato continuous representative** (`0 < s < 1`:
L. Silvestre, *Comm. Pure Appl. Math.* **60** (2007), no. 1, 67–112, Theorem 1.1; X. Cabré and
Y. Sire, *Ann. Inst. H. Poincaré Anal. Non Linéaire* **31** (2014), no. 1, 23–53, Section 4;
`s = 1`: H. Brézis and T. Kato, *J. Math. Pures Appl. (9)* **58** (1979), no. 2, 137–151,
Theorem 2.3; D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second
Order*, Springer (2001), Ch. 8, Theorems 8.15 and 8.22): proved directly under standard Lean axioms
via `HarmonicMoser` and `HarmonicRegularity`. -/
theorem harmonicFracSchrodinger_continuous_rep [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu : IsHarmonicWeakSolution q lam u) :
    ∃ f : E → ℝ, Continuous f ∧ (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] f :=
  exists_continuous_rep_of_isHarmonicWeakSolution hs₁ hq hu

/-- **Strong maximum principle for harmonic-potential fractional Schrödinger equations**, derived
under standard Lean axioms from `harmonicFracSchrodinger_continuous_rep` via
`HarmonicMaxPrinciple`. -/
theorem harmonicFracSchrodinger_strong_max_principle [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) {u : HarmonicFracSobolev E hs}
    (hu_ne : u ≠ 0) (hnn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x)
    (hu : IsHarmonicWeakSolution q lam u) :
    ∃ g : E → ℝ, Continuous g ∧ (∀ x : E, 0 < g x) ∧
      (u.toFracSobolev.toLp : E → ℝ) =ᵐ[volume] g := by
  obtain ⟨f, hf_cont, hf_ae⟩ := harmonicFracSchrodinger_continuous_rep hs₁ hq hu
  exact exists_pos_continuous_rep_of_continuous_rep hs₁ hu_ne hnn hu hf_cont hf_ae

/-- **Hirose–Ohta / Shioji–Watanabe uniqueness of positive solutions for the local harmonic
Schrödinger equation (`s = 1`, `λ < λ_{1,1}`)** (moving-plane radial symmetry: B. Gidas, W.-M. Ni,
and L. Nirenberg, Math. Anal. Appl. Part A, Adv. in Math. Suppl. Stud. **7a**, Academic Press
(1981), 369–402; Y. Li and W.-M. Ni, *Comm. Partial Differential Equations* **18** (1993),
no. 5–6, 1043–1054; radial uniqueness: M. Hirose and M. Ohta, *J. Differential Equations* **178**
(2002), no. 2, 519–540, Theorem 1 (MR1879836); *Funkcial. Ekvac.* **50** (2007), no. 1, 67–100,
Theorem 1.1 (MR2328533); general frequency uniqueness: N. Shioji and K. Watanabe, *J. Differential
Equations* **255** (2013), no. 12, 4448–4475, Theorem 1 and Section 4,
doi:10.1016/j.jde.2013.08.017 (MR3117395)): at `s = 1` with `2 < q < 2^*_1` and `λ < λ_{1,1}`,
there is at most one nonzero a.e.-nonnegative Morse-index-`1` weak solution of
`-Δ u + ‖x‖² u - λ u = |u|^{q - 2} u` in `HarmonicFracSobolev E zero_lt_one`. -/
megatheorem hiroseOhta_harmonicSchrodinger_unique_positive [Nontrivial E] {q lam : ℝ}
    (hq : IsHarmonicSobolevSubcritical E 1 q)
    (hlam : lam < harmonicFirstEigenvalue E zero_lt_one)
    {u₁ u₂ : HarmonicFracSobolev E zero_lt_one}
    (hu₁_ne : u₁ ≠ 0) (hu₁_nn : ∀ᵐ x : E ∂volume, 0 ≤ u₁.toFracSobolev.toLp x)
    (hu₁_weak : IsHarmonicWeakSolution q lam u₁)
    (hu₁_morse : HasHarmonicMorseIndexOne q lam u₁)
    (hu₂_ne : u₂ ≠ 0) (hu₂_nn : ∀ᵐ x : E ∂volume, 0 ≤ u₂.toFracSobolev.toLp x)
    (hu₂_weak : IsHarmonicWeakSolution q lam u₂)
    (hu₂_morse : HasHarmonicMorseIndexOne q lam u₂) :
    u₁ = u₂

/-- **Hirose–Ohta uniqueness at the local harmonic oscillator endpoint `(s, λ) = (1, -1)`**,
obtained by specializing `hiroseOhta_harmonicSchrodinger_unique_positive` to `λ = -1`. -/
@[megatheorem_corollary]
theorem hiroseOhta_harmonicSchrodinger_unique_positive_one [Nontrivial E] {q : ℝ}
    (hq : IsHarmonicSobolevSubcritical E 1 q)
    {u₁ u₂ : HarmonicFracSobolev E zero_lt_one}
    (hu₁_ne : u₁ ≠ 0) (hu₁_nn : ∀ᵐ x : E ∂volume, 0 ≤ u₁.toFracSobolev.toLp x)
    (hu₁_weak : IsHarmonicWeakSolution q (-1) u₁)
    (hu₁_morse : HasHarmonicMorseIndexOne q (-1) u₁)
    (hu₂_ne : u₂ ≠ 0) (hu₂_nn : ∀ᵐ x : E ∂volume, 0 ≤ u₂.toFracSobolev.toLp x)
    (hu₂_weak : IsHarmonicWeakSolution q (-1) u₂)
    (hu₂_morse : HasHarmonicMorseIndexOne q (-1) u₂) :
    u₁ = u₂ :=
  hiroseOhta_harmonicSchrodinger_unique_positive hq
    (lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos zero_lt_one))
    hu₁_ne hu₁_nn hu₁_weak hu₁_morse hu₂_ne hu₂_nn hu₂_weak hu₂_morse

/-- **Kabeya–Tanaka / Hirose–Ohta / Stanislavova–Stefanov local harmonic Schrödinger
nondegeneracy (`s = 1`)** (moving-plane radial symmetry: B. Gidas, W.-M. Ni, and L. Nirenberg,
Adv. in Math. Suppl. Stud. **7a** (1981), 369–402; Y. Li and W.-M. Ni, *Comm. Partial
Differential Equations* **18** (1993), no. 5–6, 1043–1054; radial nondegeneracy and harmonic
standing waves: Y. Kabeya and K. Tanaka, *Comm. Partial Differential Equations* **24** (1999),
no. 3–4, 563–598 (doi:10.1080/03605309908821434); R. Fukuizumi, *Discrete Contin. Dyn. Syst.*
**7** (2001), 525–544; M. Hirose and M. Ohta, *J. Differential Equations* **178** (2002), no. 2,
519–540 (MR1879836); *Funkcial. Ekvac.* **50** (2007), no. 1, 67–100 (MR2328533); trapping
commutator and Sturm nondegeneracy: M. Stanislavova and A. G. Stefanov, *J. Evol. Equ.* **21**
(2021), 671–697, Proposition 3 and Lemma 4): at `s = 1` (`λ < λ_{1,1}`), every nonzero
a.e.-nonnegative subcritical Morse-index-`1` weak solution of `-Δ u + ‖x‖² u - λ u = |u|^{q - 2} u`
is nondegenerate. -/
megatheorem stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate [Nontrivial E]
    {s q lam : ℝ} {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {u : HarmonicFracSobolev E hs}
    (hu_ne : u ≠ 0) (hnn : ∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x)
    (hu : IsHarmonicWeakSolution q lam u) (hmorse : HasHarmonicMorseIndexOne q lam u) :
    IsHarmonicNondegenerate q lam u

/-- **Kato–Yosida fractional Birman–Schwinger resolvent norm continuity** (T. Kato, *Perturbation
Theory for Linear Operators*, Springer (1995), Ch. VI, §§2–3; K. Yosida, *Functional Analysis*,
Springer (1980), Ch. IX, §11): `s ↦ ((-Δ)^s + ‖x‖² + 1)^{-1}` is norm-continuous on `[s₀, 1]`
into `L^{q'}(E) →L[ℝ] L^q(E)`, proved in
`PaperLib.Analysis.FractionalSobolev.HarmonicResolventContinuity`. -/
theorem harmonicResolventLpQ_continuousOn [Nontrivial E] {s₀ q : ℝ} (hs₀ : 0 < s₀)
    (hs₁ : s₀ ≤ 1) (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal (conjPowerExp q))] :
    ContinuousOn (fun s ↦ harmonicResolventLpQ E s q) (Icc s₀ 1) :=
  continuousOn_harmonicResolventLpQ hs₀ hs₁ hq₀

/-- **Uniform local harmonic Schrödinger `L^q` *a priori* bound (`s = 1`)**: at `s = 1` with
`2 < q < 2^*_1` and `a ≤ b < λ_{1,1}`, every nonzero a.e.-nonnegative Morse-index-`1` weak solution
at `λ ∈ [a, b]` coincides with the ground state by `hiroseOhta_harmonicSchrodinger_unique_positive`
and is uniformly bounded in `L^q(E)` by testing the Nehari fiber quotient against a fixed ground
state at `b`. -/
@[megatheorem_corollary]
theorem gidasSpruck_harmonicFracSchrodinger_apriori_lp_bound [Nontrivial E]
    {q a b : ℝ} (hab : a ≤ b) (hq : IsHarmonicSobolevSubcritical E 1 q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hlam_upper : b < harmonicFirstEigenvalue E zero_lt_one) :
    ∃ C : ℝ, ∀ lam ∈ Icc a b, ∀ u : HarmonicFracSobolev E zero_lt_one,
      u ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam u → HasHarmonicMorseIndexOne q lam u →
      ‖harmonicToLpQCLM zero_lt_one hq.1.le hq.2 u‖ ≤ C := by
  have _ := hab
  have hq0 : 0 < q := by linarith [hq.1]
  have hqm2 : 0 < q - 2 := sub_pos.mpr hq.1
  have hcoef : 0 < 1 / 2 - 1 / q := sub_pos.mpr (one_div_lt_one_div_of_lt zero_lt_two hq.1)
  obtain ⟨v₀, hv₀_gs, -⟩ := exists_nonneg_harmonicGroundState zero_lt_one le_rfl hq hlam_upper
  set Q₀ : ℝ := ∫ x : E, |v₀.toFracSobolev.toLp x| ^ q
  have hQ₀_pos : 0 < Q₀ := integral_abs_rpow_pos_of_ne_zero hq hv₀_gs.1
  have hv₀_neh := isHarmonicWeakSolution_implies_nehari hq0.ne' hv₀_gs.2.1
  rw [harmonicNehariFunctional_def, sub_eq_zero] at hv₀_neh
  set A₀ : ℝ := harmonicSchrodingerEnergy v₀ - a * harmonicMass v₀
  refine ⟨(A₀ ^ (q / (q - 2)) / Q₀ ^ (2 / (q - 2))) ^ (1 / q),
    fun lam hlam u hu_ne hu_nn hu_w hu_m ↦ ?_⟩
  have hlam_lt : lam < harmonicFirstEigenvalue E zero_lt_one := lt_of_le_of_lt hlam.2 hlam_upper
  obtain ⟨u_gs, hgs, hgs_nn⟩ := exists_nonneg_harmonicGroundState zero_lt_one le_rfl hq hlam_lt
  have hu_eq : u = u_gs := hiroseOhta_harmonicSchrodinger_unique_positive hq hlam_lt
    hu_ne hu_nn hu_w hu_m hgs.1 hgs_nn hgs.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hgs)
  subst hu_eq
  have hA_ge : Q₀ ≤ harmonicSchrodingerEnergy v₀ - lam * harmonicMass v₀ := by
    dsimp only [Q₀]; rw [← hv₀_neh]; nlinarith [hlam.2, harmonicMass_nonneg v₀]
  have hA_le : harmonicSchrodingerEnergy v₀ - lam * harmonicMass v₀ ≤ A₀ := by
    dsimp only [A₀]; nlinarith [hlam.1, harmonicMass_nonneg v₀]
  have hbound := harmonicActionFunctional_le_nehari_quotient hq.1 hgs v₀
    (lt_of_lt_of_le hQ₀_pos hA_ge) hQ₀_pos
  have huneh := isHarmonicWeakSolution_implies_nehari hq0.ne' hgs.2.1
  rw [harmonicNehariFunctional_def, sub_eq_zero] at huneh
  rw [show harmonicActionFunctional q lam u =
      (1 / 2 - 1 / q) * ∫ x : E, |u.toFracSobolev.toLp x| ^ q by
        rw [harmonicActionFunctional_def, huneh]; ring] at hbound
  have hq_int_le : (∫ x : E, |u.toFracSobolev.toLp x| ^ q) ≤
      A₀ ^ (q / (q - 2)) / Q₀ ^ (2 / (q - 2)) := by
    refine le_of_mul_le_mul_left (hbound.trans ?_) hcoef
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow (lt_of_lt_of_le hQ₀_pos hA_ge).le hA_le (by positivity))
      (Real.rpow_nonneg hQ₀_pos.le _)) hcoef.le
  rw [← norm_harmonicToLpQCLM_rpow_eq_integral zero_lt_one hq.1.le hq.2 u] at hq_int_le
  rw [show ‖harmonicToLpQCLM zero_lt_one hq.1.le hq.2 u‖ =
      (‖harmonicToLpQCLM zero_lt_one hq.1.le hq.2 u‖ ^ q) ^ (1 / q) by
        rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hq0.ne', Real.rpow_one]]
  exact Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hq_int_le (by positivity)

/-- **Oh–Cazenave energy-space local Cauchy well-posedness for the harmonic NLS (`s = 1`)**
(Y.-G. Oh, *J. Differential Equations* **81** (1989), no. 2, 255–274, Thm. 2.5; T. Cazenave,
*Semilinear Schrödinger Equations*, Courant Lecture Notes in Mathematics **10**, Amer. Math. Soc.
(2003), Theorem 9.2.6): at `s = 1` (`2 < q < 2^*_1`), `i ∂_t ψ = -Δ ψ + ‖x‖² ψ - |ψ|^{q - 2} ψ`
is locally well-posed in `H¹(E; ℂ) ∩ L²(E, ‖x‖² dx)` with energy conservation and the maximal
lifespan blow-up alternative. -/
megatheorem cazenaveOh_harmonicNLS_localWellPosed_one [Nontrivial E]
    {s q : ℝ} {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q) :
    HasHarmonicFracNLSLocalWellPosed (E := E) hs q

/-- **Grillakis–Shatah–Strauss / Stanislavova–Stefanov orbital stability criterion**
(proved under standard Lean axioms in `HarmonicOrbitalStability`):
negative mass slope `d/dλ ‖u_λ‖_{L²}² < 0` implies orbital stability. -/
theorem grillakisShatahStrauss_harmonicFracNLS_stability_of_neg_slope [Nontrivial E]
    {s q lam₀ : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : deriv (fun lam ↦ harmonicMass (u lam)) lam₀ < 0) :
    IsHarmonicOrbitallyStable hs q (u lam₀) :=
  orbitalStable_of_neg_slope hs₁ hq hlam₀ hu_branch hnd hu_diff hslope

/-- **Grillakis–Shatah–Strauss orbital instability criterion under local Cauchy well-posedness**
(M. Grillakis, J. Shatah, and W. Strauss, *J. Funct. Anal.* **74** (1987), 160–197, Theorem 3;
R. Fukuizumi, *Discrete Contin. Dyn. Syst.* **7** (2001), 525–544, Theorem 1.1; M. Ohta,
*Funkcial. Ekvac.* **61** (2018), 135–143, Theorem 1): under energy-space local Cauchy
well-posedness (`HasHarmonicFracNLSLocalWellPosed hs q`), positive mass slope
`d/dλ ‖u_λ‖_{L²}² > 0` implies orbital instability. -/
theorem grillakisShatahStrauss_harmonicFracNLS_instability_of_pos_slope [Nontrivial E]
    {s q lam₀ : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlwp : HasHarmonicFracNLSLocalWellPosed (E := E) hs q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    {u : ℝ → HarmonicFracSobolev E hs}
    (hu_branch : ∀ lam < harmonicFirstEigenvalue E hs,
      IsPositiveHarmonicGroundState q lam (u lam))
    (hnd : IsHarmonicNondegenerate q lam₀ (u lam₀))
    (hu_diff : DifferentiableAt ℝ u lam₀)
    (hslope : 0 < deriv (fun lam ↦ harmonicMass (u lam)) lam₀) :
    IsHarmonicOrbitallyUnstable hs q (u lam₀) :=
  orbitalUnstable_of_pos_slope hs₁ hq hlwp hlam₀ hu_branch hnd hu_diff hslope

end CanonicalPillars

/-! ### 3. Global Positive Ground-State Branch, Uniqueness, `C¹` Regularity, and Stability -/

section GroundStateBranchCorollaries

/-- Existence of a strictly positive harmonic ground state for all `0 < s ≤ 1`, `2 < q < 2^*_s`,
and `λ < harmonicFirstEigenvalue E hs`. -/
theorem exists_positive_harmonicGroundState [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    ∃ u : HarmonicFracSobolev E hs, IsPositiveHarmonicGroundState q lam u := by
  obtain ⟨u, hu_gs, hu_nn⟩ := exists_nonneg_harmonicGroundState hs hs₁ hq hlam
  obtain ⟨g, _, hg_pos, hg_ae⟩ :=
    harmonicFracSchrodinger_strong_max_principle hs₁ hq hu_gs.1 hu_nn hu_gs.2.1
  exact ⟨u, hu_gs, hg_ae.mono fun x hx ↦ hx.symm ▸ hg_pos x⟩

/-- Canonical positive ground-state branch `λ ↦ u_λ ∈ HarmonicFracSobolev E hs` (returning `0`
outside `s ≤ 1 ∧ IsHarmonicSobolevSubcritical E s q ∧ λ < harmonicFirstEigenvalue E hs`). -/
def harmonicGroundStateBranch [Nontrivial E] {s : ℝ} (hs : 0 < s) (q lam : ℝ) :
    HarmonicFracSobolev E hs := by
  classical
  exact if h : s ≤ 1 ∧ IsHarmonicSobolevSubcritical E s q ∧
      lam < harmonicFirstEigenvalue E hs then
    (exists_positive_harmonicGroundState h.1 h.2.1 h.2.2).choose
  else 0

@[simp]
theorem harmonicGroundStateBranch_of_not_le_one [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : 1 < s) :
    harmonicGroundStateBranch (E := E) hs q lam = 0 := by
  have hnot : ¬ (s ≤ 1 ∧ IsHarmonicSobolevSubcritical E s q ∧
      lam < harmonicFirstEigenvalue E hs) := fun h ↦ absurd h.1 (not_le.mpr hs₁)
  unfold harmonicGroundStateBranch
  simp only [hnot, ↓reduceDIte]

theorem isPositiveHarmonicGroundState_branch [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    IsPositiveHarmonicGroundState q lam (harmonicGroundStateBranch (E := E) hs q lam) := by
  have hcond : s ≤ 1 ∧ IsHarmonicSobolevSubcritical E s q ∧
      lam < harmonicFirstEigenvalue E hs := ⟨hs₁, hq, hlam⟩
  unfold harmonicGroundStateBranch
  simp only [hcond]
  exact (exists_positive_harmonicGroundState hs₁ hq hlam).choose_spec

theorem tendsto_harmonicGroundStateBranch_mass_nhdsLT [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) :
    Tendsto (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      (𝓝[<] (harmonicFirstEigenvalue E hs)) (𝓝 0) :=
  tendsto_harmonicMass_zero_nhdsLT hq
    (eventually_nhdsWithin_of_forall fun _ hlam ↦
      (isPositiveHarmonicGroundState_branch hs₁ hq hlam).1)

theorem tendsto_harmonicGroundStateBranch_norm_nhdsLT [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q) :
    Tendsto (fun lam ↦ ‖harmonicGroundStateBranch (E := E) hs q lam‖)
      (𝓝[<] (harmonicFirstEigenvalue E hs)) (𝓝 0) :=
  tendsto_norm_zero_nhdsLT hq
    (eventually_nhdsWithin_of_forall fun _ hlam ↦
      (isPositiveHarmonicGroundState_branch hs₁ hq hlam).1)

theorem tendsto_harmonicGroundStateBranch_mass_atBot [Nontrivial E] {s q : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hq_sup : 2 + 4 * s / (Module.finrank ℝ E : ℝ) < q) :
    Tendsto (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      atBot (𝓝 0) := by
  refine tendsto_harmonicMass_zero_atBot hq hq_sup ?_
  filter_upwards [eventually_lt_atBot (harmonicFirstEigenvalue E hs)] with lam hlam
  exact (isPositiveHarmonicGroundState_branch hs₁ hq hlam).1

/-- Unconditional local (`s = 1`) spectral nondegeneracy of nonzero a.e.-nonnegative
Morse-index-`1` weak solutions. -/
@[megatheorem_corollary]
theorem isHarmonicMorseOneNondegenerate_one [Nontrivial E] :
    IsHarmonicMorseOneNondegenerate E 1 := fun hs hq hlam u hu_ne hnn hu hmorse ↦
  stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate (hs := hs) (u := u) rfl hq hlam hu_ne
    hnn hu hmorse

/-- Unconditional local (`s = 1`) compact-box `L^q(E)` *a priori* boundedness of nonzero
a.e.-nonnegative Morse-index-`1` weak solutions. -/
@[megatheorem_corollary]
theorem hasHarmonicMorseOneLpBounded_one [Nontrivial E] {q : ℝ}
    (hq : IsHarmonicSobolevSubcritical E 1 q) [Fact (1 ≤ ENNReal.ofReal q)] :
    HasHarmonicMorseOneLpBounded E 1 q := by
  intro s_lo s_hi a b hlo horder hhi hab hlam
  have hlo1 : s_lo = 1 := le_antisymm (horder.trans hhi) hlo
  have hhi1 : s_hi = 1 := le_antisymm hhi (hlo.trans horder)
  subst hlo1; subst hhi1
  obtain ⟨hs1, hb⟩ := hlam 1 ⟨le_rfl, le_rfl⟩
  rw [Subsingleton.elim hs1 zero_lt_one] at hb
  obtain ⟨C, hC⟩ := gidasSpruck_harmonicFracSchrodinger_apriori_lp_bound hab hq hb
  refine ⟨C, fun s hs_mem lam hlam_mem w hw ↦ ?_⟩
  have hs_eq : s = 1 := le_antisymm hs_mem.2 hs_mem.1
  subst hs_eq
  rcases hw with ⟨hs', _, u, hu_ne, hu_nn, hu_w, hu_m, rfl⟩
  have hhs : hs' = zero_lt_one := Subsingleton.elim _ _
  subst hhs
  exact hC lam hlam_mem u hu_ne hu_nn hu_w hu_m

/-- Unconditional local (`s = 1`) energy-space Cauchy well-posedness for the focusing harmonic
NLS. -/
@[megatheorem_corollary]
theorem hasHarmonicFracNLSLocalWellPosed_one [Nontrivial E] {q : ℝ}
    (hq : IsHarmonicSobolevSubcritical E 1 q) :
    HasHarmonicFracNLSLocalWellPosed (E := E) zero_lt_one q :=
  cazenaveOh_harmonicNLS_localWellPosed_one rfl hq

/-- The `L^q(E)` image set `posMorseOneLpSet 1 q (-1)` of nonzero a.e.-nonnegative Morse-index-`1`
weak solutions at `(s, λ) = (1, -1)` is a subsingleton. -/
@[megatheorem_corollary]
theorem subsingleton_posMorseOneLpSet_one [Nontrivial E] {q : ℝ} [Fact (1 ≤ ENNReal.ofReal q)] :
    (posMorseOneLpSet (E := E) 1 q (-1)).Subsingleton := by
  rintro w₁ ⟨hs₁, hq₁, u₁, hu₁_ne, hu₁_nn, hu₁_w, hu₁_m, hJu₁⟩
    w₂ ⟨hs₂, hq₂, u₂, hu₂_ne, hu₂_nn, hu₂_w, hu₂_m, hJu₂⟩
  have h1 : hs₁ = zero_lt_one := Subsingleton.elim _ _
  have h2 : hs₂ = zero_lt_one := Subsingleton.elim _ _
  subst h1; subst h2
  have heq : u₁ = u₂ :=
    hiroseOhta_harmonicSchrodinger_unique_positive_one hq₁ hu₁_ne hu₁_nn hu₁_w hu₁_m
      hu₂_ne hu₂_nn hu₂_w hu₂_m
  rw [← hJu₁, ← hJu₂, heq]

/-- **Unconditional local (`s = 1`) uniqueness** of nonzero a.e.-nonnegative Morse-index-`1` weak
solutions in `HarmonicFracSobolev E hs` (`s = 1`, `2 < q < 2^*_1`, `λ₀ < λ_{1,1}`). -/
@[megatheorem_corollary]
theorem subsingleton_nonneg_morseOne_harmonicWeakSolution_one [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    ∀ u₁ u₂ : HarmonicFracSobolev E hs,
      u₁ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₁.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₁ → HasHarmonicMorseIndexOne q lam₀ u₁ →
      u₂ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₂.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₂ → HasHarmonicMorseIndexOne q lam₀ u₂ →
      u₁ = u₂ := by
  subst hs₁
  have hhs : hs = zero_lt_one := Subsingleton.elim _ _
  subst hhs
  exact fun _ _ h1 h2 h3 h4 h5 h6 h7 h8 ↦
    hiroseOhta_harmonicSchrodinger_unique_positive hq hlam₀ h1 h2 h3 h4 h5 h6 h7 h8

/-- **Unconditional local (`s = 1`) existence and uniqueness** of a strictly positive harmonic
ground state (`2 < q < 2^*_1`, `λ < λ_{1,1}`). -/
@[megatheorem_corollary]
theorem existsUnique_positiveHarmonicGroundState_one [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    ∃! u : HarmonicFracSobolev E hs, IsPositiveHarmonicGroundState q lam u := by
  have hu := isPositiveHarmonicGroundState_branch (E := E) hs₁.le hq hlam
  refine ⟨harmonicGroundStateBranch hs q lam, hu, fun v hv ↦ ?_⟩
  exact subsingleton_nonneg_morseOne_harmonicWeakSolution_one hs₁ hq hlam v
    (harmonicGroundStateBranch hs q lam)
    hv.1.1 (hv.2.mono fun _ hx ↦ hx.le) hv.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hv.1)
    hu.1.1 (hu.2.mono fun _ hx ↦ hx.le) hu.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hu.1)

@[megatheorem_corollary]
theorem eq_harmonicGroundStateBranch_of_nonneg_groundState_one [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {v : HarmonicFracSobolev E hs}
    (hv : IsHarmonicGroundState q lam v) (hnn : ∀ᵐ x : E ∂volume, 0 ≤ v.toFracSobolev.toLp x) :
    v = harmonicGroundStateBranch hs q lam := by
  have hbr := isPositiveHarmonicGroundState_branch (E := E) hs₁.le hq hlam
  exact subsingleton_nonneg_morseOne_harmonicWeakSolution_one hs₁ hq hlam v
    (harmonicGroundStateBranch hs q lam)
    hv.1 hnn hv.2.1 (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hv)
    hbr.1.1 (hbr.2.mono fun _ hx ↦ hx.le) hbr.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hbr.1)

@[megatheorem_corollary]
theorem eq_or_eq_neg_harmonicGroundStateBranch_of_isHarmonicGroundState_one [Nontrivial E]
    {s q lam : ℝ} {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {w : HarmonicFracSobolev E hs}
    (hw : IsHarmonicGroundState q lam w) :
    w = harmonicGroundStateBranch hs q lam ∨ w = -harmonicGroundStateBranch hs q lam := by
  have habs_gs := isHarmonicGroundState_harmonicAbs hs₁.le hq hlam hw
  obtain ⟨f, hf_cont, hf_ae⟩ := harmonicFracSchrodinger_continuous_rep hs₁.le hq hw.2.1
  obtain ⟨g, hg_cont, hg_pos, hg_ae⟩ :=
    harmonicFracSchrodinger_strong_max_principle hs₁.le hq habs_gs.1
      (harmonicAbs_nonneg_ae hs₁.le w) habs_gs.2.1
  rcases sign_ae_of_continuous_rep_and_pos_abs hs₁.le hf_cont hf_ae hg_cont hg_pos hg_ae with
    hpos | hneg
  · left
    exact eq_harmonicGroundStateBranch_of_nonneg_groundState_one hs₁ hq hlam hw
      (hpos.mono fun _ hx ↦ hx.le)
  · right
    have heq := eq_harmonicGroundStateBranch_of_nonneg_groundState_one hs₁ hq hlam
      (IsHarmonicGroundState.neg hw) (hneg.mono fun _ hx ↦ hx.le)
    exact neg_eq_iff_eq_neg.mp heq

@[megatheorem_corollary]
theorem isHarmonicNondegenerate_branch_one [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    IsHarmonicNondegenerate q lam (harmonicGroundStateBranch (E := E) hs q lam) := by
  have hbr := isPositiveHarmonicGroundState_branch (E := E) hs₁.le hq hlam
  exact stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate hs₁ hq hlam hbr.1.1
    (hbr.2.mono fun _ hx ↦ hx.le) hbr.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hbr.1)

@[megatheorem_corollary]
theorem hasStrictFDerivAt_harmonicGroundStateBranch_one [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    ∃ u' : ℝ →L[ℝ] HarmonicFracSobolev E hs,
      HasStrictFDerivAt (harmonicGroundStateBranch (E := E) hs q) u' lam₀ :=
  hasStrictFDerivAt_of_unique_nondegenerate_branch hs₁.le hq hlam₀
    (fun _ hlam ↦
      let hbr := isPositiveHarmonicGroundState_branch (E := E) hs₁.le hq hlam
      ⟨hbr.1, hbr.2.mono fun _ hx ↦ hx.le⟩)
    (fun _ _ hv_gs hv_nn ↦ eq_harmonicGroundStateBranch_of_nonneg_groundState_one hs₁ hq hlam₀
      hv_gs hv_nn)
    (isHarmonicNondegenerate_branch_one hs₁ hq hlam₀)

@[megatheorem_corollary]
theorem differentiableAt_harmonicGroundStateBranch_one [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    DifferentiableAt ℝ (harmonicGroundStateBranch (E := E) hs q) lam₀ :=
  (hasStrictFDerivAt_harmonicGroundStateBranch_one hs₁ hq hlam₀).choose_spec.differentiableAt

@[megatheorem_corollary]
theorem differentiableAt_harmonicGroundStateBranch_mass_one [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    DifferentiableAt ℝ (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      lam₀ :=
  differentiableAt_harmonicMass_of_differentiableAt
    (differentiableAt_harmonicGroundStateBranch_one hs₁ hq hlam₀)

@[megatheorem_corollary]
theorem isHarmonicOrbitallyStable_branch_of_deriv_mass_neg_one [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    (hslope : deriv (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      lam₀ < 0) :
    IsHarmonicOrbitallyStable hs q (harmonicGroundStateBranch (E := E) hs q lam₀) :=
  grillakisShatahStrauss_harmonicFracNLS_stability_of_neg_slope hs₁.le hq hlam₀
    (fun _ hlam ↦ isPositiveHarmonicGroundState_branch hs₁.le hq hlam)
    (isHarmonicNondegenerate_branch_one hs₁ hq hlam₀)
    (differentiableAt_harmonicGroundStateBranch_one hs₁ hq hlam₀)
    hslope

@[megatheorem_corollary]
theorem isHarmonicOrbitallyUnstable_branch_of_deriv_mass_pos_one [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s = 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    (hslope : 0 < deriv (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      lam₀) :
    IsHarmonicOrbitallyUnstable hs q (harmonicGroundStateBranch (E := E) hs q lam₀) :=
  grillakisShatahStrauss_harmonicFracNLS_instability_of_pos_slope hs₁.le hq
    (cazenaveOh_harmonicNLS_localWellPosed_one hs₁ hq) hlam₀
    (fun _ hlam ↦ isPositiveHarmonicGroundState_branch hs₁.le hq hlam)
    (isHarmonicNondegenerate_branch_one hs₁ hq hlam₀)
    (differentiableAt_harmonicGroundStateBranch_one hs₁ hq hlam₀)
    hslope

/-- Uniqueness of nonzero a.e.-nonnegative Morse-index-`1` weak solutions in
`HarmonicFracSobolev E hs₀` (`0 < s₀ ≤ 1`, `2 < q < 2^*_{s₀}`, `λ₀ < λ_{1,s₀}`) proved via two-leg
`(1, -1) → (s₀, -1) → (s₀, λ₀)` continuation under explicit fractional nondegeneracy on `(0, 1)`
and compact-box `L^q` boundedness above `s₀`. -/
@[megatheorem_corollary]
theorem subsingleton_nonneg_morseOne_harmonicWeakSolution [Nontrivial E] {s₀ q lam₀ : ℝ}
    {hs₀ : 0 < s₀} (hs₁ : s₀ ≤ 1) (hq₀ : IsHarmonicSobolevSubcritical E s₀ q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s₀ q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs₀) :
    ∀ u₁ u₂ : HarmonicFracSobolev E hs₀,
      u₁ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₁.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₁ → HasHarmonicMorseIndexOne q lam₀ u₁ →
      u₂ ≠ 0 → (∀ᵐ x : E ∂volume, 0 ≤ u₂.toFracSobolev.toLp x) →
      IsHarmonicWeakSolution q lam₀ u₂ → HasHarmonicMorseIndexOne q lam₀ u₂ →
      u₁ = u₂ := by
  have : Fact (1 ≤ ENNReal.ofReal (conjPowerExp q)) := fact_one_le_conjPowerExp hq₀.1
  have hapriori_s : ∃ C : ℝ, ∀ s ∈ Icc s₀ 1,
      ∀ w ∈ posMorseOneLpSet (E := E) s q (-1), ‖w‖ ≤ C := by
    obtain ⟨C, hC⟩ := hapriori le_rfl hs₁ le_rfl (le_refl (-1)) fun s hs ↦
      ⟨lt_of_lt_of_le hs₀ hs.1,
        lt_trans (by norm_num : (-1 : ℝ) < 0)
          (harmonicFirstEigenvalue_pos (lt_of_lt_of_le hs₀ hs.1))⟩
    exact ⟨C, fun s hs w hw ↦ hC s hs (-1) ⟨le_rfl, le_rfl⟩ w hw⟩
  have hapriori_lam : ∃ C : ℝ, ∀ lam ∈ uIcc (-1) lam₀,
      ∀ w ∈ posMorseOneLpSet (E := E) s₀ q lam, ‖w‖ ≤ C := by
    have hb_lt : max (-1) lam₀ < harmonicFirstEigenvalue E hs₀ :=
      max_lt (lt_trans (by norm_num : (-1 : ℝ) < 0) (harmonicFirstEigenvalue_pos hs₀)) hlam₀
    obtain ⟨C, hC⟩ := hapriori le_rfl le_rfl hs₁ min_le_max fun s hs ↦ by
      have hseq : s = s₀ := le_antisymm hs.2 hs.1
      subst hseq
      exact ⟨hs₀, hb_lt⟩
    exact ⟨C, fun lam hlam w hw ↦ hC s₀ ⟨le_rfl, le_rfl⟩ lam (by rwa [← uIcc]) w hw⟩
  exact subsingleton_posMorseOne_of_continuation hs₁ hq₀ hlam₀
    subsingleton_posMorseOneLpSet_one
    (harmonicResolventLpQ_continuousOn hs₀ hs₁ hq₀)
    hapriori_s hapriori_lam
    fun {s lam} hs hs_le1 hq_s hlam_s u hu_ne hnn hweak hmorse ↦ by
      rcases lt_or_eq_of_le hs_le1 with hs_lt1 | hs_eq1
      · exact hnd s hs hs_lt1 hs hq_s hlam_s u hu_ne hnn hweak hmorse
      · exact stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate hs_eq1 hq_s hlam_s hu_ne
          hnn hweak hmorse

/-- Existence and uniqueness of a strictly positive harmonic ground state for `0 < s ≤ 1`,
`2 < q < 2^*_s`, and `λ < harmonicFirstEigenvalue E hs` under fractional continuation hypotheses. -/
@[megatheorem_corollary]
theorem existsUnique_positiveHarmonicGroundState [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    ∃! u : HarmonicFracSobolev E hs, IsPositiveHarmonicGroundState q lam u := by
  have hu := isPositiveHarmonicGroundState_branch (E := E) hs₁ hq hlam
  refine ⟨harmonicGroundStateBranch hs q lam, hu, fun v hv ↦ ?_⟩
  exact subsingleton_nonneg_morseOne_harmonicWeakSolution hs₁ hq hnd hapriori hlam v
    (harmonicGroundStateBranch hs q lam)
    hv.1.1 (hv.2.mono fun _ hx ↦ hx.le) hv.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hv.1)
    hu.1.1 (hu.2.mono fun _ hx ↦ hx.le) hu.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hu.1)

@[megatheorem_corollary]
theorem eq_harmonicGroundStateBranch_of_nonneg_groundState [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {v : HarmonicFracSobolev E hs}
    (hv : IsHarmonicGroundState q lam v) (hnn : ∀ᵐ x : E ∂volume, 0 ≤ v.toFracSobolev.toLp x) :
    v = harmonicGroundStateBranch hs q lam := by
  have hbr := isPositiveHarmonicGroundState_branch (E := E) hs₁ hq hlam
  exact subsingleton_nonneg_morseOne_harmonicWeakSolution hs₁ hq hnd hapriori hlam v
    (harmonicGroundStateBranch hs q lam)
    hv.1 hnn hv.2.1 (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hv)
    hbr.1.1 (hbr.2.mono fun _ hx ↦ hx.le) hbr.1.2.1
    (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hbr.1)

@[megatheorem_corollary]
theorem eq_harmonicGroundStateBranch_of_isPositiveHarmonicGroundState [Nontrivial E] {s q lam : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {v : HarmonicFracSobolev E hs}
    (hv : IsPositiveHarmonicGroundState q lam v) :
    v = harmonicGroundStateBranch hs q lam :=
  eq_harmonicGroundStateBranch_of_nonneg_groundState hs₁ hq hnd hapriori hlam hv.1
    (hv.2.mono fun _ hx ↦ hx.le)

/-- **Full ground-state uniqueness up to global sign (`w = u_λ ∨ w = -u_λ`)**: every ground state
`w ∈ HarmonicFracSobolev E hs` (`0 < s ≤ 1`, `2 < q < 2^*_s`, `λ < λ_{1,s}`) equals either
`harmonicGroundStateBranch hs q lam` or `-harmonicGroundStateBranch hs q lam`. -/
@[megatheorem_corollary]
theorem eq_or_eq_neg_harmonicGroundStateBranch_of_isHarmonicGroundState [Nontrivial E]
    {s q lam : ℝ} {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam : lam < harmonicFirstEigenvalue E hs) {w : HarmonicFracSobolev E hs}
    (hw : IsHarmonicGroundState q lam w) :
    w = harmonicGroundStateBranch hs q lam ∨ w = -harmonicGroundStateBranch hs q lam := by
  have habs_gs := isHarmonicGroundState_harmonicAbs hs₁ hq hlam hw
  obtain ⟨f, hf_cont, hf_ae⟩ := harmonicFracSchrodinger_continuous_rep hs₁ hq hw.2.1
  obtain ⟨g, hg_cont, hg_pos, hg_ae⟩ :=
    harmonicFracSchrodinger_strong_max_principle hs₁ hq habs_gs.1
      (harmonicAbs_nonneg_ae hs₁ w) habs_gs.2.1
  rcases sign_ae_of_continuous_rep_and_pos_abs hs₁ hf_cont hf_ae hg_cont hg_pos hg_ae with
    hpos | hneg
  · left
    exact eq_harmonicGroundStateBranch_of_nonneg_groundState hs₁ hq hnd hapriori hlam hw
      (hpos.mono fun _ hx ↦ hx.le)
  · right
    have heq := eq_harmonicGroundStateBranch_of_nonneg_groundState hs₁ hq hnd hapriori hlam
      (IsHarmonicGroundState.neg hw) (hneg.mono fun _ hx ↦ hx.le)
    exact neg_eq_iff_eq_neg.mp heq

@[megatheorem_corollary]
theorem isHarmonicNondegenerate_branch [Nontrivial E] {s q lam : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hlam : lam < harmonicFirstEigenvalue E hs) :
    IsHarmonicNondegenerate q lam (harmonicGroundStateBranch (E := E) hs q lam) := by
  have hbr := isPositiveHarmonicGroundState_branch (E := E) hs₁ hq hlam
  rcases lt_or_eq_of_le hs₁ with hs_lt1 | hs_eq1
  · exact hnd s hs hs_lt1 hs hq hlam (harmonicGroundStateBranch hs q lam) hbr.1.1
      (hbr.2.mono fun _ hx ↦ hx.le) hbr.1.2.1
      (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hbr.1)
  · exact stanislavovaStefanov_harmonicFracSchrodinger_nondegenerate hs_eq1 hq hlam hbr.1.1
      (hbr.2.mono fun _ hx ↦ hx.le) hbr.1.2.1
      (hasHarmonicMorseIndexOne_of_isHarmonicGroundState hq hbr.1)

@[megatheorem_corollary]
theorem hasStrictFDerivAt_harmonicGroundStateBranch [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    ∃ u' : ℝ →L[ℝ] HarmonicFracSobolev E hs,
      HasStrictFDerivAt (harmonicGroundStateBranch (E := E) hs q) u' lam₀ :=
  hasStrictFDerivAt_of_unique_nondegenerate_branch hs₁ hq hlam₀
    (fun _ hlam ↦
      let hbr := isPositiveHarmonicGroundState_branch (E := E) hs₁ hq hlam
      ⟨hbr.1, hbr.2.mono fun _ hx ↦ hx.le⟩)
    (fun _ _ hv_gs hv_nn ↦ eq_harmonicGroundStateBranch_of_nonneg_groundState hs₁ hq hnd hapriori
      hlam₀ hv_gs hv_nn)
    (isHarmonicNondegenerate_branch hs₁ hq hnd hlam₀)

@[megatheorem_corollary]
theorem differentiableAt_harmonicGroundStateBranch [Nontrivial E] {s q lam₀ : ℝ} {hs : 0 < s}
    (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    DifferentiableAt ℝ (harmonicGroundStateBranch (E := E) hs q) lam₀ :=
  (hasStrictFDerivAt_harmonicGroundStateBranch hs₁ hq hnd hapriori
    hlam₀).choose_spec.differentiableAt

@[megatheorem_corollary]
theorem differentiableAt_harmonicGroundStateBranch_mass [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs) :
    DifferentiableAt ℝ (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      lam₀ :=
  differentiableAt_harmonicMass_of_differentiableAt
    (differentiableAt_harmonicGroundStateBranch hs₁ hq hnd hapriori hlam₀)

@[megatheorem_corollary]
theorem isHarmonicOrbitallyStable_branch_of_deriv_mass_neg [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    (hslope : deriv (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      lam₀ < 0) :
    IsHarmonicOrbitallyStable hs q (harmonicGroundStateBranch (E := E) hs q lam₀) :=
  grillakisShatahStrauss_harmonicFracNLS_stability_of_neg_slope hs₁ hq hlam₀
    (fun _ hlam ↦ isPositiveHarmonicGroundState_branch hs₁ hq hlam)
    (isHarmonicNondegenerate_branch hs₁ hq hnd hlam₀)
    (differentiableAt_harmonicGroundStateBranch hs₁ hq hnd hapriori hlam₀)
    hslope

@[megatheorem_corollary]
theorem isHarmonicOrbitallyUnstable_branch_of_deriv_mass_pos [Nontrivial E] {s q lam₀ : ℝ}
    {hs : 0 < s} (hs₁ : s ≤ 1) (hq : IsHarmonicSobolevSubcritical E s q)
    [Fact (1 ≤ ENNReal.ofReal q)]
    (hnd : ∀ τ : ℝ, 0 < τ → τ < 1 → IsHarmonicMorseOneNondegenerate E τ)
    (hapriori : HasHarmonicMorseOneLpBounded E s q)
    (hlwp : HasHarmonicFracNLSLocalWellPosed (E := E) hs q)
    (hlam₀ : lam₀ < harmonicFirstEigenvalue E hs)
    (hslope : 0 < deriv (fun lam ↦ harmonicMass (harmonicGroundStateBranch (E := E) hs q lam))
      lam₀) :
    IsHarmonicOrbitallyUnstable hs q (harmonicGroundStateBranch (E := E) hs q lam₀) :=
  grillakisShatahStrauss_harmonicFracNLS_instability_of_pos_slope hs₁ hq hlwp hlam₀
    (fun _ hlam ↦ isPositiveHarmonicGroundState_branch hs₁ hq hlam)
    (isHarmonicNondegenerate_branch hs₁ hq hnd hlam₀)
    (differentiableAt_harmonicGroundStateBranch hs₁ hq hnd hapriori hlam₀)
    hslope

@[megatheorem_corollary]
private theorem nonvacuity_cazenaveOh_harmonicNLS_one :
    HasHarmonicFracNLSLocalWellPosed (E := ℝ) zero_lt_one 7 ∧
      ∃ ψ₀ : ComplexHarmonicFracSobolev ℝ zero_lt_one, ψ₀ ≠ 0 ∧
        ∃ (T : ℝ≥0∞) (ψ : ℝ → ComplexHarmonicFracSobolev ℝ zero_lt_one),
          0 < T ∧
          ψ 0 = ψ₀ ∧
          IsHarmonicFracNLSSolutionOn zero_lt_one 7 T ψ ∧
          ContinuousOn ψ {t : ℝ | 0 ≤ t ∧ ENNReal.ofReal t < T} ∧
          (∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T},
            (ψ t).hamiltonianEnergy 7 = (ψ 0).hamiltonianEnergy 7) ∧
          (T < ⊤ → ¬ ∃ M : ℝ, ∀ t ∈ {τ : ℝ | 0 ≤ τ ∧ ENNReal.ofReal τ < T}, ‖ψ t‖ ≤ M) := by
  have hsub : IsHarmonicSobolevSubcritical ℝ 1 7 := nonvacuity_harmonicSubcritical_real_one.1
  have hlwp : HasHarmonicFracNLSLocalWellPosed (E := ℝ) zero_lt_one 7 :=
    cazenaveOh_harmonicNLS_localWellPosed_one rfl hsub
  obtain ⟨u₀, hu₀_ne, -⟩ := exists_nonzero_harmonicFracSobolev (E := ℝ) zero_lt_one
  let ψ₀ : ComplexHarmonicFracSobolev ℝ zero_lt_one := ComplexHarmonicFracSobolev.ofReal u₀
  have hψ₀_ne : ψ₀ ≠ 0 := fun h ↦ hu₀_ne (congrArg ComplexHarmonicFracSobolev.re h)
  obtain ⟨T, ψ, h0, hsol, hcont, henergy, hblow⟩ := hlwp ψ₀
  exact ⟨hlwp, ψ₀, hψ₀_ne, T, ψ, hsol.1, h0, hsol, hcont, henergy, hblow⟩

end GroundStateBranchCorollaries

end PaperLib.RealFracSobolev
