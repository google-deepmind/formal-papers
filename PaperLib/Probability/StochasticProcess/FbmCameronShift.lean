module

public import PaperLib.Probability.StochasticProcess.FbmCameronMartin

import Mathlib.MeasureTheory.Constructions.Projective
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Fractional Brownian Motion: Cameron–Martin Shift Theorem and Lower Bounds

For Hurst parameter `0 < H < 1 / 2`, this module builds the path-space Cameron–Martin shift
theorem, joint sign symmetry, and symmetric-event / Hölder-ball lower bounds for fractional
Brownian motion on `[0, 1]` on top of the Paley–Wiener embedding `fbmPaleyWiener` and
Cameron–Martin path map `fbmCMPath` from `FbmCameronMartin`:

1. **Path measurability and exponential-martingale normalization**: constructs a
   product-measurable modification of `(X_t)_{t ∈ [0, 1]}` (`aemeasurable_pathOnIcc`) and proves
   that the Cameron–Martin tilted measure with density `exp (Z - ‖u‖² / 2)` is a probability
   measure (`isProbabilityMeasure_withDensity_fbmPaleyWiener`).
2. **Cameron–Martin shift theorem**: proves the finite-dimensional law-shift identity via
   jointly Gaussian characteristic functions (`fbm_cameronMartin_finiteDim_shift`), lifts it to
   full path space `Set.Icc (0 : ℝ≥0) 1 → ℝ` by uniqueness of projective limits
   (`fbm_cameronMartin_shift_measure`), and deduces the negative-shift identity
   (`fbm_cameronMartin_shift_measure_sub`).
3. **Joint sign symmetry and Hölder-ball lower bound**: proves joint sign symmetry of `(X, Z)`
   on symmetric measurable path events (`fbm_joint_sign_symmetry`), derives the factor
   `(1 / 2) * exp (-‖u‖² / 2)` lower bound for shifted symmetric events
   (`fbm_cameronMartin_shift_symmetric_lower`), and specializes it to `γ`-Hölder balls on `[0, 1]`
   (`fbm_cameronMartin_shift_holderBall_lower`).

## Main declarations

* `ProbabilityTheory.IsFractionalBrownianMotion.aemeasurable_pathOnIcc`,
  `ProbabilityTheory.isProbabilityMeasure_withDensity_fbmPaleyWiener`,
  `ProbabilityTheory.fbm_cameronMartin_finiteDim_shift`,
  `ProbabilityTheory.fbm_cameronMartin_shift_measure`,
  `ProbabilityTheory.fbm_cameronMartin_shift_measure_sub`.
* `ProbabilityTheory.fbm_joint_sign_symmetry`,
  `ProbabilityTheory.fbm_cameronMartin_shift_symmetric_lower`,
  `ProbabilityTheory.fbm_cameronMartin_shift_holderBall_lower`.

## References

* Horatio Boedihardjo, Xi Geng, *On the lack of Gaussian tail for rough line integrals along
  fractional Brownian paths*, arXiv:2206.12161 (2023) (source licensed under CC0 1.0).
-/

public section

noncomputable section

namespace ProbabilityTheory

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace NNReal Real

/-! ### Private measure-theoretic and Gaussian shift helpers -/

section PrivateHelpers

private abbrev UnitIcc : Type := Set.Icc (0 : ℝ≥0) 1

private lemma isProbMap {Ω α : Type*} {mΩ : MeasurableSpace Ω} [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → α} (hf : AEMeasurable f P) :
    IsProbabilityMeasure (P.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private lemma integral_exp_mul_cexp_of_jointGaussian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z S : Ω → ℝ} (hZ : MemLp Z 2 P) (hS : MemLp S 2 P)
    (hcomb : ∀ a b : ℝ, HasLaw (fun ω ↦ a * Z ω + b * S ω)
      (gaussianReal 0 (∫ ω, (a * Z ω + b * S ω) ^ 2 ∂P).toNNReal) P) :
    ∫ ω, (Real.exp (Z ω - (∫ ω', Z ω' ^ 2 ∂P) / 2) : ℂ) *
        Complex.exp ((S ω : ℂ) * Complex.I) ∂P =
      Complex.exp (((∫ ω', Z ω' * S ω' ∂P : ℝ) : ℂ) * Complex.I -
        ((∫ ω', S ω' ^ 2 ∂P : ℝ) : ℂ) / 2) := by
  set vZ : ℝ := ∫ ω', Z ω' ^ 2 ∂P
  set vS : ℝ := ∫ ω', S ω' ^ 2 ∂P
  set c : ℝ := ∫ ω', Z ω' * S ω' ∂P
  have hvZ_nn : 0 ≤ vZ := integral_nonneg fun _ ↦ sq_nonneg _
  have hvS_nn : 0 ≤ vS := integral_nonneg fun _ ↦ sq_nonneg _
  have hlawZ : HasLaw Z (gaussianReal 0 vZ.toNNReal) P := by simpa [vZ] using hcomb 1 0
  have hlawS : HasLaw S (gaussianReal 0 vS.toNNReal) P := by simpa [vS] using hcomb 0 1
  rcases hvS_nn.eq_or_lt with hvS0 | hvS_pos
  · have hS0 : S =ᵐ[P] fun _ ↦ (0 : ℝ) := by
      have h := hlawS; rw [← hvS0, Real.toNNReal_zero, gaussianReal_zero_var] at h
      exact h.ae_eq_of_dirac
    have hc0 : c = 0 := by
      change ∫ ω', Z ω' * S ω' ∂P = 0
      rw [integral_congr_ae (hS0.mono fun ω hω ↦ show Z ω * S ω = 0 by simp [hω]), integral_zero]
    rw [hc0, ← hvS0, integral_congr_ae (hS0.mono fun ω hω ↦ show
      (Real.exp (Z ω - vZ / 2) : ℂ) * Complex.exp ((S ω : ℂ) * Complex.I) =
        Complex.ofRealCLM (Real.exp (Z ω - vZ / 2)) by simp [hω])]
    have hsplit : (fun ω ↦ Real.exp (Z ω - vZ / 2)) =
        fun ω ↦ Real.exp (-(vZ / 2)) * Real.exp (1 * Z ω) := by
      ext ω; rw [one_mul, ← Real.exp_add]; ring_nf
    have hint : Integrable (fun ω ↦ Real.exp (Z ω - vZ / 2)) P := by
      rw [hsplit]; exact (mgf_pos_iff.mp (mgf_gaussianReal hlawZ 1 ▸ Real.exp_pos _)).const_mul _
    rw [ContinuousLinearMap.integral_comp_comm _ hint, hsplit, integral_const_mul, ← mgf,
      mgf_gaussianReal hlawZ 1]
    simp only [one_pow, mul_one, zero_add, Real.coe_toNNReal _ hvZ_nn, ← Real.exp_add]
    ring_nf; simp
  · set α : ℝ := c / vS
    let U : Ω → ℝ := fun ω ↦ Z ω - α * S ω
    have hU : MemLp U 2 P := hZ.sub (hS.const_mul α)
    set vU : ℝ := ∫ ω', U ω' ^ 2 ∂P
    have hvU_nn : 0 ≤ vU := integral_nonneg fun _ ↦ sq_nonneg _
    have hαvS : α * vS = c := div_mul_cancel₀ c hvS_pos.ne'
    have hZS_int : Integrable (fun ω' ↦ Z ω' * S ω') P := hZ.integrable_mul hS
    have hUS_orth : ∫ ω', U ω' * S ω' ∂P = 0 := by
      rw [show (fun ω' ↦ U ω' * S ω') = fun ω' ↦ Z ω' * S ω' - α * S ω' ^ 2 by
            ext; dsimp [U]; ring,
        integral_sub hZS_int (hS.integrable_sq.const_mul α), integral_const_mul]
      linarith
    have hvZ_eq : vZ = vU + α ^ 2 * vS := by
      have h2 : vU = vZ - 2 * α * c + α ^ 2 * vS := by
        change ∫ ω', U ω' ^ 2 ∂P = _
        have hsub : Integrable (fun ω' ↦ Z ω' ^ 2 - 2 * α * (Z ω' * S ω')) P :=
          hZ.integrable_sq.sub (hZS_int.const_mul (2 * α))
        rw [show (fun ω' ↦ U ω' ^ 2) =
              fun ω' ↦ (Z ω' ^ 2 - 2 * α * (Z ω' * S ω')) + α ^ 2 * S ω' ^ 2
            by ext; dsimp [U]; ring,
          integral_add hsub (hS.integrable_sq.const_mul _),
          integral_sub hZ.integrable_sq (hZS_int.const_mul _),
          integral_const_mul, integral_const_mul]
      have hαc : α * c = α ^ 2 * vS := by rw [← hαvS]; ring
      linarith
    have hcomb_US (a b : ℝ) : HasLaw (fun ω ↦ a * U ω + b * S ω)
        (gaussianReal 0 (a ^ 2 * vU + b ^ 2 * vS).toNNReal) P := by
      have heq_fn : (fun ω ↦ a * U ω + b * S ω) = fun ω ↦ a * Z ω + (b - a * α) * S ω := by
        ext ω; dsimp [U]; ring
      have hUS_int : Integrable (fun ω' ↦ U ω' * S ω') P := hU.integrable_mul hS
      have hsq : ∫ ω, (a * Z ω + (b - a * α) * S ω) ^ 2 ∂P = a ^ 2 * vU + b ^ 2 * vS := by
        have ha : Integrable (fun ω ↦ a ^ 2 * U ω ^ 2 + 2 * a * b * (U ω * S ω)) P :=
          (hU.integrable_sq.const_mul _).add (hUS_int.const_mul _)
        rw [show (fun ω ↦ (a * Z ω + (b - a * α) * S ω) ^ 2) = fun ω ↦
            (a ^ 2 * U ω ^ 2 + 2 * a * b * (U ω * S ω)) + b ^ 2 * S ω ^ 2 by
              ext; dsimp [U]; ring,
          integral_add ha (hS.integrable_sq.const_mul _),
          integral_add (hU.integrable_sq.const_mul _) (hUS_int.const_mul _),
          integral_const_mul, integral_const_mul, integral_const_mul, hUS_orth]; ring
      have h := hcomb a (b - a * α)
      rwa [← heq_fn, hsq] at h
    have hlawU : HasLaw U (gaussianReal 0 vU.toNNReal) P := by simpa using hcomb_US 1 0
    have hind : IndepFun U S P := by
      rw [ProbabilityTheory.indepFun_iff_charFun_prod hlawU.aemeasurable hlawS.aemeasurable]
      intro t
      have hm2 : AEMeasurable (fun ω ↦ WithLp.toLp 2 (U ω, S ω)) P :=
        (MeasurableEquiv.toLp 2 (ℝ × ℝ)).measurable.comp_aemeasurable
          (hlawU.aemeasurable.prodMk hlawS.aemeasurable)
      rw [charFun_apply, integral_map hm2 (by fun_prop), hlawU.map_eq, hlawS.map_eq,
        charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
      have hinner (ω : Ω) :
          ⟪WithLp.toLp 2 (U ω, S ω), t⟫_ℝ = t.ofLp.1 * U ω + t.ofLp.2 * S ω := by
        simp [WithLp.prod_inner_apply, mul_comm]
      simp_rw [hinner]
      have h1 : (∫ ω, Complex.exp (((t.ofLp.1 * U ω + t.ofLp.2 * S ω : ℝ) : ℂ) * Complex.I) ∂P) =
          charFun (P.map (fun ω ↦ t.ofLp.1 * U ω + t.ofLp.2 * S ω)) 1 := by
        rw [charFun_apply_real, integral_map (hcomb_US _ _).aemeasurable (by fun_prop)]; simp
      rw [h1, (hcomb_US _ _).map_eq, charFun_gaussianReal,
        show (((t.ofLp.1 ^ 2 * vU + t.ofLp.2 ^ 2 * vS).toNNReal : ℝ≥0) : ℂ) =
          ((t.ofLp.1 ^ 2 * vU + t.ofLp.2 ^ 2 * vS : ℝ) : ℂ) by
            exact_mod_cast Real.coe_toNNReal _ (by positivity),
        show ((vU.toNNReal : ℝ≥0) : ℂ) = (vU : ℂ) by exact_mod_cast Real.coe_toNNReal _ hvU_nn,
        show ((vS.toNNReal : ℝ≥0) : ℂ) = (vS : ℂ) by exact_mod_cast Real.coe_toNNReal _ hvS_nn]
      congr 1; push_cast; ring
    let νU := gaussianReal 0 vU.toNNReal
    let νS := gaussianReal 0 vS.toNNReal
    have hjoint : HasLaw (fun ω ↦ (U ω, S ω)) (νU.prod νS) P := by
      refine ⟨hlawU.aemeasurable.prodMk hlawS.aemeasurable, ?_⟩
      rw [(indepFun_iff_map_prod_eq_prod_map_map hlawU.aemeasurable hlawS.aemeasurable).mp hind,
        hlawU.map_eq, hlawS.map_eq]
    let F : ℝ × ℝ → ℂ := fun x ↦
      ((Real.exp (-(vZ / 2)) : ℝ) : ℂ) *
        (((Real.exp x.1 : ℝ) : ℂ) *
          (((Real.exp (α * x.2) : ℝ) : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I)))
    have hF_eq : (fun ω ↦ (Real.exp (Z ω - vZ / 2) : ℂ) *
        Complex.exp ((S ω : ℂ) * Complex.I)) = F ∘ fun ω ↦ (U ω, S ω) := by
      ext ω; dsimp only [Function.comp_apply, F, U]
      rw [show (Real.exp (Z ω - vZ / 2) : ℂ) = ((Real.exp (-(vZ / 2)) : ℝ) : ℂ) *
            ((Real.exp (Z ω - α * S ω) : ℝ) : ℂ) * ((Real.exp (α * S ω) : ℝ) : ℂ) by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
            congr 2; ring]
      ring
    rw [hF_eq, hjoint.integral_comp (by fun_prop : Continuous F).aestronglyMeasurable]
    simp only [F]
    rw [integral_const_mul, integral_prod_mul (f := fun u : ℝ ↦ ((Real.exp u : ℝ) : ℂ))
      (g := fun s : ℝ ↦ ((Real.exp (α * s) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I))]
    have hU_int : (∫ u : ℝ, ((Real.exp u : ℝ) : ℂ) ∂νU) = Complex.exp ((vU : ℂ) / 2) := by
      simpa [complexMGF, Complex.ofReal_exp, Real.coe_toNNReal _ hvU_nn] using
        complexMGF_id_gaussianReal (μ := 0) (v := vU.toNNReal) 1
    have hS_int :
        (∫ s : ℝ, ((Real.exp (α * s) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I) ∂νS) =
          Complex.exp (((α : ℂ) + Complex.I) ^ 2 * (vS : ℂ) / 2) := by
      have h1 := complexMGF_id_gaussianReal (μ := 0) (v := vS.toNNReal) ((α : ℂ) + Complex.I)
      have hfn : (fun s : ℝ ↦ ((Real.exp (α * s) : ℝ) : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) =
          fun s : ℝ ↦ Complex.exp (((α : ℂ) + Complex.I) * (s : ℂ)) := by
        ext s
        rw [show ((Real.exp (α * s) : ℝ) : ℂ) = Complex.exp ((α * s : ℝ) : ℂ) from
          Complex.ofReal_exp _, ← Complex.exp_add]
        congr 1; push_cast; ring
      rw [hfn]; simpa [complexMGF, Real.coe_toNNReal _ hvS_nn, mul_comm] using h1
    rw [hU_int, hS_int, show ((Real.exp (-(vZ / 2)) : ℝ) : ℂ) = Complex.exp ((-(vZ / 2) : ℝ) : ℂ)
        from Complex.ofReal_exp _, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    have hc_c : (c : ℂ) = (α : ℂ) * (vS : ℂ) := by exact_mod_cast hαvS.symm
    have hvZ_c : (vZ : ℂ) = (vU : ℂ) + (α : ℂ) ^ 2 * (vS : ℂ) := by exact_mod_cast hvZ_eq
    push_cast; rw [hvZ_c, hc_c]; ring_nf; rw [Complex.I_sq]; ring

private def dyadicUnitIcc (n : ℕ) (x : ℝ) : UnitIcc :=
  let k : ℕ := min (2 ^ n) (Nat.floor ((2 : ℝ) ^ n * x))
  ⟨⟨(k : ℝ) / (2 : ℝ) ^ n, by positivity⟩, zero_le, by
    change (k : ℝ) / (2 : ℝ) ^ n ≤ 1
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.min_le_left _ _⟩

private lemma tendsto_dyadicUnitIcc {t : UnitIcc} :
    Tendsto (fun n ↦ dyadicUnitIcc n (t.val : ℝ)) atTop (𝓝 t) := by
  rw [tendsto_subtype_rng, ← NNReal.tendsto_coe]
  have ht0 : (0 : ℝ) ≤ (t.val : ℝ) := t.val.coe_nonneg
  have ht1 : (t.val : ℝ) ≤ 1 := NNReal.coe_le_one.mpr t.property.2
  have hval (n : ℕ) : ((dyadicUnitIcc n (t.val : ℝ)).val : ℝ) =
      (Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)) : ℝ) / (2 : ℝ) ^ n := by
    have hmul : (2 : ℝ) ^ n * (t.val : ℝ) ≤ (2 : ℝ) ^ n :=
      mul_le_of_le_one_right (by positivity) ht1
    have hle : Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)) ≤ 2 ^ n :=
      Nat.floor_le_of_le (by exact_mod_cast hmul)
    simp [dyadicUnitIcc, min_eq_right hle]
    rfl
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, hval n]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hfl1 : (Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)) : ℝ) ≤ (2 : ℝ) ^ n * (t.val : ℝ) :=
    Nat.floor_le (by positivity)
  have hfl2 : (2 : ℝ) ^ n * (t.val : ℝ) < (Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)) : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hdiff : |(Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)) : ℝ) / (2 : ℝ) ^ n - (t.val : ℝ)| ≤
      1 / (2 : ℝ) ^ n := by
    rw [abs_le]
    constructor
    · have hlt : (2 : ℝ) ^ n * (t.val : ℝ) - 1 < (Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)) : ℝ) := by
        linarith
      have hdiv := (div_lt_div_iff_of_pos_right hpow).mpr hlt
      rw [sub_div, mul_div_cancel_left₀ _ hpow.ne'] at hdiv
      linarith
    · have hdiv := (div_le_div_iff_of_pos_right hpow).mpr hfl1
      rw [mul_div_cancel_left₀ _ hpow.ne'] at hdiv
      have hpos : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ n := by positivity
      linarith
  refine hdiff.trans_lt ?_
  rw [show 1 / (2 : ℝ) ^ n = (1 / 2 : ℝ) ^ n by simp]
  exact (pow_le_pow_of_le_one (by positivity) (by norm_num) hn).trans_lt hN

end PrivateHelpers

/-! ### 1. Path measurability and Cameron–Martin shift theorem -/

section CameronMartinShift

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- Every fractional Brownian motion yields an `AEMeasurable` path map
`ω ↦ (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω)` into the product space `Set.Icc (0 : ℝ≥0) 1 → ℝ`. -/
theorem IsFractionalBrownianMotion.aemeasurable_pathOnIcc
    (hX : IsFractionalBrownianMotion H X P) :
    AEMeasurable (fun ω (t : Set.Icc (0 : ℝ≥0) 1) ↦ X t.val ω) P := by
  let Q01 : Type := {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1}
  let qToIcc (q : Q01) : UnitIcc :=
    ⟨⟨(q.val : ℝ), by exact_mod_cast q.property.1⟩, zero_le, by
      change (q.val : ℝ) ≤ 1; exact_mod_cast q.property.2⟩
  let Y (q : Q01) : Ω → ℝ := (hX.aemeasurable (qToIcc q).val).mk (X (qToIcc q).val)
  have hY_meas (q : Q01) : Measurable (Y q) := (hX.aemeasurable (qToIcc q).val).measurable_mk
  have hY_ae (q : Q01) : X (qToIcc q).val =ᵐ[P] Y q := (hX.aemeasurable (qToIcc q).val).ae_eq_mk
  let dyadicQ (n : ℕ) (t : UnitIcc) : Q01 :=
    let k : ℕ := min (2 ^ n) (Nat.floor ((2 : ℝ) ^ n * (t.val : ℝ)))
    ⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity, by
      rw [div_le_one (by positivity)]; exact_mod_cast Nat.min_le_left _ _⟩
  have hqToIcc_dyadic (n : ℕ) (t : UnitIcc) :
      qToIcc (dyadicQ n t) = dyadicUnitIcc n (t.val : ℝ) := by
    apply Subtype.ext; apply NNReal.eq
    simp [qToIcc, dyadicQ, dyadicUnitIcc]
  let X' : UnitIcc → Ω → ℝ := fun t ω ↦
    (Filter.limsup (fun n ↦ ENNReal.ofReal (Y (dyadicQ n t) ω)) atTop).toReal -
      (Filter.limsup (fun n ↦ ENNReal.ofReal (-(Y (dyadicQ n t) ω))) atTop).toReal
  have hX'_meas (t : UnitIcc) : Measurable (X' t) :=
    (ENNReal.measurable_toReal.comp (Measurable.limsup fun n ↦ (hY_meas _).ennreal_ofReal)).sub
      (ENNReal.measurable_toReal.comp
        (Measurable.limsup fun n ↦ (hY_meas _).neg.ennreal_ofReal))
  refine ⟨fun ω t ↦ X' t ω, measurable_pi_iff.mpr hX'_meas, ?_⟩
  filter_upwards [hX.ae_continuous, ae_all_iff.mpr hY_ae] with ω hcont hq
  ext t
  have htend : Tendsto (fun n ↦ Y (dyadicQ n t) ω) atTop (𝓝 (X t.val ω)) := by
    have h1 :
        Tendsto (fun n ↦ X (dyadicUnitIcc n (t.val : ℝ)).val ω) atTop (𝓝 (X t.val ω)) :=
      (hcont.continuousAt.tendsto).comp
        (continuous_subtypeVal.continuousAt.tendsto.comp (tendsto_dyadicUnitIcc (t := t)))
    refine h1.congr fun n ↦ ?_
    rw [← hqToIcc_dyadic n t, hq (dyadicQ n t)]
  have hpos : Filter.limsup (fun n ↦ ENNReal.ofReal (Y (dyadicQ n t) ω)) atTop =
      ENNReal.ofReal (X t.val ω) :=
    ((ENNReal.continuous_ofReal.tendsto (X t.val ω)).comp htend).limsup_eq
  have hneg : Filter.limsup (fun n ↦ ENNReal.ofReal (-(Y (dyadicQ n t) ω))) atTop =
      ENNReal.ofReal (-(X t.val ω)) :=
    ((ENNReal.continuous_ofReal.tendsto (-(X t.val ω))).comp htend.neg).limsup_eq
  dsimp only [X']
  rw [hpos, hneg]
  rcases le_or_gt 0 (X t.val ω) with hnn | hlt
  · rw [ENNReal.toReal_ofReal hnn, ENNReal.ofReal_eq_zero.mpr (by linarith), ENNReal.toReal_zero,
      sub_zero]
  · rw [ENNReal.ofReal_eq_zero.mpr hlt.le, ENNReal.toReal_zero,
      ENNReal.toReal_ofReal (by linarith), zero_sub, neg_neg]

private lemma integrable_exp_fbmPaleyWiener (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1) :
    Integrable (fun ω ↦ Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2)) P ∧
      ∫ ω, Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2) ∂P = 1 := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  have hlaw := hasLaw_fbmPaleyWiener hH0 hH1 hX u
  have hmgf := mgf_gaussianReal hlaw 1
  simp only [mul_one, zero_add, one_pow] at hmgf
  have hsplit : (fun ω ↦ Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2)) =
      fun ω ↦ Real.exp (-(‖u‖ ^ 2 / 2)) * Real.exp (1 * (fbmPaleyWiener hH0 hH1 hX u) ω) := by
    ext ω; rw [one_mul, ← Real.exp_add]; ring_nf
  have hint1 : Integrable (fun ω ↦ Real.exp (1 * (fbmPaleyWiener hH0 hH1 hX u) ω)) P :=
    mgf_pos_iff.mp (hmgf ▸ Real.exp_pos _)
  refine ⟨hsplit ▸ hint1.const_mul _, ?_⟩
  rw [hsplit, integral_const_mul, ← mgf, hmgf, ← Real.exp_add]
  change Real.exp (-(‖u‖ ^ 2 / 2) + ‖u‖ ^ 2 / 2) = 1
  rw [neg_add_cancel, Real.exp_zero]

/-- The Cameron–Martin tilted measure
`P.withDensity (fun ω ↦ ENNReal.ofReal (Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖² / 2)))`
is a probability measure on `Ω`. -/
theorem isProbabilityMeasure_withDensity_fbmPaleyWiener (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1) :
    IsProbabilityMeasure
      (P.withDensity fun ω ↦
        ENNReal.ofReal (Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2))) := by
  obtain ⟨hint, hexp⟩ := integrable_exp_fbmPaleyWiener hH0 hH1 hX u
  exact ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hint (.of_forall fun _ ↦ (Real.exp_pos _).le),
      hexp, ENNReal.ofReal_one]⟩

/-- **Finite-dimensional Cameron–Martin law shift**: under the tilted probability measure
`Q = P.withDensity (ofReal ∘ exp (Z - ‖u‖² / 2))`, every finite-dimensional coordinate marginal
`ω ↦ (X_{t_i}(ω))_{i ∈ I}` has the same law as the shifted marginal
`ω ↦ (X_{t_i}(ω) + fbmCMPath u t_i)_{i ∈ I}` under `P`. -/
theorem fbm_cameronMartin_finiteDim_shift (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    (I : Finset (Set.Icc (0 : ℝ≥0) 1)) :
    (P.withDensity fun ω ↦
        ENNReal.ofReal (Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2))).map
      (fun ω (i : I) ↦ X i.val.val ω) =
    P.map (fun ω (i : I) ↦ X i.val.val ω + fbmCMPath u i.val) := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fbmPaleyWiener hH0 hH1 hX u
  let w : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.exp (Z ω - ‖u‖ ^ 2 / 2))
  let Q : Measure Ω := P.withDensity w
  have : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_fbmPaleyWiener hH0 hH1 hX u
  have hQ_ac : Q ≪ P := withDensity_absolutelyContinuous P w
  have hZ_meas : Measurable Z := (Lp.stronglyMeasurable (fbmPaleyWiener hH0 hH1 hX u)).measurable
  have hw_meas : Measurable w := ((hZ_meas.sub measurable_const).exp).ennreal_ofReal
  have hXI_P : AEMeasurable (fun ω (i : I) ↦ X i.val.val ω) P :=
    AEMeasurable.of_eval fun i ↦ hX.aemeasurable i.val.val
  have hXI_Q : AEMeasurable (fun ω (i : I) ↦ X i.val.val ω) Q := hXI_P.mono_ac hQ_ac
  have hXI_sh : AEMeasurable (fun ω (i : I) ↦ X i.val.val ω + fbmCMPath u i.val) P :=
    AEMeasurable.of_eval fun i ↦ (hX.aemeasurable i.val.val).add aemeasurable_const
  apply (MeasurableEquiv.toLp 2 (I → ℝ)).map_measurableEquiv_injective
  have := isProbMap (P := Q) hXI_Q
  have := isProbMap (P := Q.map (fun ω (i : I) ↦ X i.val.val ω))
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.aemeasurable
  have := isProbMap (P := P) hXI_sh
  have := isProbMap (P := P.map (fun ω (i : I) ↦ X i.val.val ω + fbmCMPath u i.val))
    (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.aemeasurable
  refine Measure.ext_of_charFun (funext fun c ↦ ?_)
  let S : Ω → ℝ := fun ω ↦ ∑ i : I, c i * X i.val.val ω
  have hS_mem : MemLp S 2 P :=
    memLp_finsetSum Finset.univ fun i _ ↦ (hX.memLp_two i.val.val).const_mul (c i)
  have hZ_mem : MemLp Z 2 P := Lp.memLp (fbmPaleyWiener hH0 hH1 hX u)
  have hvZ : ∫ ω, Z ω ^ 2 ∂P = ‖u‖ ^ 2 := by
    rw [show (fun ω ↦ Z ω ^ 2) = fun ω ↦ Z ω * Z ω by ext; ring,
      integral_fbmPaleyWiener_mul, real_inner_self_eq_norm_sq]
  have hZS : ∫ ω, Z ω * S ω ∂P = ∑ i : I, c i * fbmCMPath u i.val := by
    have hterm (i : I) : Integrable (fun ω ↦ c i * (Z ω * X i.val.val ω)) P :=
      (hZ_mem.integrable_mul (hX.memLp_two i.val.val)).const_mul (c i)
    rw [show (fun ω ↦ Z ω * S ω) = fun ω ↦ ∑ i : I, c i * (Z ω * X i.val.val ω) by
        ext ω; dsimp [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      integral_finsetSum Finset.univ fun i _ ↦ hterm i]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_const_mul, fbmCMPath_eq_integral hX]
  have hcomb := hasLaw_add_fbmPaleyWiener_sum hH0 hH1 hX u I (fun i ↦ c i)
  have hinner_Q (ω : Ω) :
      ⟪MeasurableEquiv.toLp 2 (I → ℝ) (fun i : I ↦ X i.val.val ω), c⟫_ℝ = S ω := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      MeasurableEquiv.coe_toLp, S]
  have hinner_sh (ω : Ω) :
      ⟪MeasurableEquiv.toLp 2 (I → ℝ) (fun i : I ↦ X i.val.val ω + fbmCMPath u i.val), c⟫_ℝ =
        S ω + ∑ i : I, c i * fbmCMPath u i.val := by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      MeasurableEquiv.coe_toLp, S, mul_add, Finset.sum_add_distrib]
  rw [charFun_apply, charFun_apply,
    integral_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.aemeasurable (by fun_prop),
    integral_map (MeasurableEquiv.toLp 2 (I → ℝ)).measurable.aemeasurable (by fun_prop),
    integral_map hXI_Q (by fun_prop), integral_map hXI_sh (by fun_prop)]
  simp_rw [hinner_Q, hinner_sh]
  rw [integral_withDensity_eq_integral_toReal_smul hw_meas
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    show (fun ω ↦ (w ω).toReal • Complex.exp ((S ω : ℂ) * Complex.I)) =
      fun ω ↦ (Real.exp (Z ω - (∫ ω', Z ω' ^ 2 ∂P) / 2) : ℂ) *
        Complex.exp ((S ω : ℂ) * Complex.I) by
      ext ω; dsimp only [w]; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Complex.real_smul, hvZ],
    integral_exp_mul_cexp_of_jointGaussian hZ_mem hS_mem hcomb, hZS]
  have hlawS : HasLaw S (gaussianReal 0 (∫ ω', S ω' ^ 2 ∂P).toNNReal) P := by
    simpa [S] using hcomb 0 1
  have hpull : (fun ω ↦ Complex.exp (((S ω + ∑ i : I, c i * fbmCMPath u i.val : ℝ) : ℂ) *
      Complex.I)) =
      fun ω ↦ Complex.exp (((∑ i : I, c i * fbmCMPath u i.val : ℝ) : ℂ) * Complex.I) *
        Complex.exp ((S ω : ℂ) * Complex.I) := by
    ext ω; rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [hpull, integral_const_mul,
    show (∫ ω, Complex.exp ((S ω : ℂ) * Complex.I) ∂P) = charFun (P.map S) 1 by
      rw [charFun_apply_real, integral_map hlawS.aemeasurable (by fun_prop)]; simp,
    hlawS.map_eq, charFun_gaussianReal,
    show (((∫ ω', S ω' ^ 2 ∂P).toNNReal : ℝ≥0) : ℂ) = ((∫ ω', S ω' ^ 2 ∂P : ℝ) : ℂ) by
      exact_mod_cast Real.coe_toNNReal _ (integral_nonneg fun _ ↦ sq_nonneg _),
    ← Complex.exp_add]
  congr 1; simp [sub_eq_add_neg]

/-- **Full path-space Cameron–Martin shift theorem** for fractional Brownian motion on `[0, 1]`:
for every `u : FbmSobolevSpace H hH0 hH1` and measurable path event
`A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)`,
`P {X + fbmCMPath u ∈ A} = ∫⁻_{X ∈ A} ofReal (exp (Z - ‖u‖² / 2)) ∂P`. -/
theorem fbm_cameronMartin_shift_measure (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    {A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)} (hA : MeasurableSet A) :
    P {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω + fbmCMPath u t) ∈ A} =
      ∫⁻ ω in {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω) ∈ A},
        ENNReal.ofReal (Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2)) ∂P := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let w : Ω → ℝ≥0∞ :=
    fun ω ↦ ENNReal.ofReal (Real.exp ((fbmPaleyWiener hH0 hH1 hX u) ω - ‖u‖ ^ 2 / 2))
  let Q : Measure Ω := P.withDensity w
  have : IsProbabilityMeasure Q := isProbabilityMeasure_withDensity_fbmPaleyWiener hH0 hH1 hX u
  let Φ : Ω → (UnitIcc → ℝ) := fun ω t ↦ X t.val ω
  let shift : (UnitIcc → ℝ) → (UnitIcc → ℝ) := fun f t ↦ f t + fbmCMPath u t
  have hshift_meas : Measurable shift :=
    measurable_pi_iff.mpr fun t ↦ (measurable_pi_apply t).add measurable_const
  have hΦ_P : AEMeasurable Φ P := hX.aemeasurable_pathOnIcc
  have hΦ_Q : AEMeasurable Φ Q := hΦ_P.mono_ac (withDensity_absolutelyContinuous P w)
  have hΦ_sh : AEMeasurable (shift ∘ Φ) P := hshift_meas.comp_aemeasurable hΦ_P
  let μ₁ : Measure (UnitIcc → ℝ) := Q.map Φ
  let μ₂ : Measure (UnitIcc → ℝ) := P.map (shift ∘ Φ)
  have := isProbMap (P := Q) hΦ_Q
  have := isProbMap (P := P) hΦ_sh
  have hlaw_eq : μ₁ = μ₂ := by
    let F : ∀ I : Finset UnitIcc, Measure (I → ℝ) := fun I ↦ μ₂.map I.restrict
    have hF_fin (I : Finset UnitIcc) : IsFiniteMeasure (F I) := Measure.isFiniteMeasure_map _ _
    refine IsProjectiveLimit.unique (P := F) (fun I ↦ ?_) (fun _ ↦ rfl)
    dsimp only [μ₁, μ₂, F]
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hΦ_Q,
      AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict I).aemeasurable hΦ_sh]
    exact fbm_cameronMartin_finiteDim_shift hH0 hH1 hX u I
  calc P {ω | (fun t : UnitIcc ↦ X t.val ω + fbmCMPath u t) ∈ A}
      = μ₂ A := (Measure.map_apply_of_aemeasurable hΦ_sh hA).symm
    _ = μ₁ A := by rw [hlaw_eq]
    _ = Q {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A} := Measure.map_apply_of_aemeasurable hΦ_Q hA
    _ = ∫⁻ ω in {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A}, w ω ∂P := withDensity_apply' w _

/-- **Negative-shift Cameron–Martin formula**:
`P {X - fbmCMPath u ∈ A} = ∫⁻_{X ∈ A} ofReal (exp (-Z - ‖u‖² / 2)) ∂P`. -/
theorem fbm_cameronMartin_shift_measure_sub (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    {A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)} (hA : MeasurableSet A) :
    P {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω - fbmCMPath u t) ∈ A} =
      ∫⁻ ω in {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω) ∈ A},
        ENNReal.ofReal (Real.exp (-((fbmPaleyWiener hH0 hH1 hX u) ω) - ‖u‖ ^ 2 / 2)) ∂P := by
  have h := fbm_cameronMartin_shift_measure hH0 hH1 hX (-u) hA
  simp only [fbmCMPath_neg, neg_apply, ← sub_eq_add_neg, norm_neg] at h
  rw [h]
  refine lintegral_congr_ae ?_
  have hneg_ae : (fbmPaleyWiener hH0 hH1 hX (-u) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ -((fbmPaleyWiener hH0 hH1 hX u) ω) := by
    rw [map_neg]; exact Lp.coeFn_neg (fbmPaleyWiener hH0 hH1 hX u)
  exact (ae_restrict_of_ae hneg_ae).mono fun ω hω ↦ by dsimp only; rw [hω]

end CameronMartinShift

/-! ### 2. Joint sign symmetry and symmetric-event / Hölder-ball lower bounds -/

section SymmetricLowerBounds

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} {H : ℝ} {X : ℝ≥0 → Ω → ℝ}

/-- **Joint sign symmetry of `(X, fbmPaleyWiener u)`**: for any symmetric measurable path event
`A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)`, the events `{X ∈ A ∧ 0 ≤ Z}` and `{X ∈ A ∧ Z ≤ 0}` have
equal probability under `P`. -/
theorem fbm_joint_sign_symmetry (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    {A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)} (hA : MeasurableSet A)
    (hA_symm : ∀ y, -y ∈ A ↔ y ∈ A) :
    P {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω) ∈ A ∧
        0 ≤ (fbmPaleyWiener hH0 hH1 hX u) ω} =
      P {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω) ∈ A ∧
        (fbmPaleyWiener hH0 hH1 hX u) ω ≤ 0} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fbmPaleyWiener hH0 hH1 hX u
  have hZ_meas : Measurable Z := (Lp.stronglyMeasurable (fbmPaleyWiener hH0 hH1 hX u)).measurable
  let Ξ : Ω → (Option UnitIcc → ℝ) := fun ω o ↦ Option.elim o (Z ω) (fun t ↦ X t.val ω)
  let negMap : (Option UnitIcc → ℝ) → (Option UnitIcc → ℝ) := fun g o ↦ -(g o)
  have hneg_meas : Measurable negMap :=
    measurable_pi_iff.mpr fun o ↦ (measurable_pi_apply o).neg
  have hΞ_ae : AEMeasurable Ξ P := by
    let toOpt : (UnitIcc → ℝ) × ℝ → (Option UnitIcc → ℝ) :=
      fun p o ↦ Option.elim o p.2 (fun t ↦ p.1 t)
    have htoOpt : Measurable toOpt := measurable_pi_iff.mpr fun o ↦ by
      cases o with
      | none => exact measurable_snd
      | some t => exact (measurable_pi_apply t).comp measurable_fst
    exact htoOpt.comp_aemeasurable (hX.aemeasurable_pathOnIcc.prodMk hZ_meas.aemeasurable)
  have hΞ_neg_ae : AEMeasurable (negMap ∘ Ξ) P := hneg_meas.comp_aemeasurable hΞ_ae
  have := isProbMap (P := P) hΞ_ae
  have := isProbMap (P := P) hΞ_neg_ae
  have hlaw_opt : P.map (negMap ∘ Ξ) = P.map Ξ := by
    let F : ∀ J : Finset (Option UnitIcc), Measure (J → ℝ) := fun J ↦ (P.map Ξ).map J.restrict
    have hF_fin (J : Finset (Option UnitIcc)) : IsFiniteMeasure (F J) :=
      Measure.isFiniteMeasure_map _ _
    refine IsProjectiveLimit.unique (P := F) (fun J ↦ ?_) (fun _ ↦ rfl)
    classical
    dsimp only [F]
    rw [AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable hΞ_neg_ae,
      AEMeasurable.map_map_of_aemeasurable (Finset.measurable_restrict J).aemeasurable hΞ_ae]
    apply (MeasurableEquiv.toLp 2 (J → ℝ)).map_measurableEquiv_injective
    have hm1 : AEMeasurable (J.restrict ∘ (negMap ∘ Ξ)) P :=
      (Finset.measurable_restrict J).comp_aemeasurable hΞ_neg_ae
    have hm2 : AEMeasurable (J.restrict ∘ Ξ) P :=
      (Finset.measurable_restrict J).comp_aemeasurable hΞ_ae
    have := isProbMap (P := P) hm1
    have := isProbMap (P := P.map (J.restrict ∘ (negMap ∘ Ξ)))
      (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable
    have := isProbMap (P := P) hm2
    have := isProbMap (P := P.map (J.restrict ∘ Ξ))
      (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable
    refine Measure.ext_of_charFun (funext fun v ↦ ?_)
    let I : Finset UnitIcc := J.preimage Option.some (Option.some_injective _).injOn
    let a : ℝ := if h : none ∈ J then v ⟨none, h⟩ else 0
    let w : I → ℝ := fun i ↦ v ⟨some i.val, Finset.mem_preimage.mp i.property⟩
    let W : Ω → ℝ := fun ω ↦ a * Z ω + 1 * ∑ i : I, w i * X i.val.val ω
    have hinner (ω : Ω) :
        ⟪MeasurableEquiv.toLp 2 (J → ℝ) ((J.restrict ∘ Ξ) ω), v⟫_ℝ = W ω := by
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        MeasurableEquiv.coe_toLp, Function.comp_apply, Finset.restrict_def]
      have hsplit : ∑ j : J, v.ofLp j * Ξ ω j.val =
          a * Z ω + ∑ i : I, w i * X i.val.val ω := by
        have hsum_some : ∑ j ∈ Finset.univ.filter (fun j : J ↦ j.val ≠ none),
            v.ofLp j * Ξ ω j.val = ∑ i : I, w i * X i.val.val ω := by
          refine Finset.sum_bij
            (fun (j : J) (hj : j ∈ Finset.univ.filter (fun j : J ↦ j.val ≠ none)) ↦
              (⟨Option.get j.val (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hj).2),
                Finset.mem_preimage.mpr (by simp [Option.some_get])⟩ : I))
            (fun _ _ ↦ Finset.mem_univ _)
            (fun j₁ hj₁ j₂ hj₂ hEq ↦ by
              apply Subtype.ext
              have h1 : j₁.val = some (Option.get j₁.val
                  (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hj₁).2)) :=
                (Option.some_get _).symm
              have h2 : j₂.val = some (Option.get j₂.val
                  (Option.isSome_iff_ne_none.mpr (Finset.mem_filter.mp hj₂).2)) :=
                (Option.some_get _).symm
              rw [h1, h2]
              exact congrArg Option.some (Subtype.mk.inj hEq))
            (fun i _ ↦ ⟨⟨some i.val, Finset.mem_preimage.mp i.property⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Option.some_ne_none _⟩,
              Subtype.ext rfl⟩)
            (fun j hj ↦ by
              have hne : j.val ≠ none := (Finset.mem_filter.mp hj).2
              rcases j with ⟨_ | t, hj_mem⟩
              · exact (hne rfl).elim
              · simp [Ξ, w])
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun j : J ↦ j.val = none)]
        have hnone : ∑ j ∈ Finset.univ.filter (fun j : J ↦ j.val = none),
            v.ofLp j * Ξ ω j.val = a * Z ω := by
          by_cases h0 : none ∈ J
          · rw [show Finset.univ.filter (fun j : J ↦ j.val = none) = {⟨none, h0⟩} by
              ext j; simp [Subtype.ext_iff]]
            simp [a, h0, Ξ]
          · rw [show Finset.univ.filter (fun j : J ↦ j.val = none) = ∅ by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.notMem_empty, iff_false]
              exact fun h ↦ h0 (h ▸ j.property)]
            simp [a, h0]
        rw [hnone, hsum_some]
      simpa [W] using hsplit
    have hinner_neg (ω : Ω) :
        ⟪MeasurableEquiv.toLp 2 (J → ℝ) ((J.restrict ∘ (negMap ∘ Ξ)) ω), v⟫_ℝ = -(W ω) := by
      rw [← hinner ω]
      simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
        MeasurableEquiv.coe_toLp, Function.comp_apply, Finset.restrict_def, negMap,
        mul_neg, Finset.sum_neg_distrib]
    have hlawW : HasLaw W (gaussianReal 0 (∫ ω, W ω ^ 2 ∂P).toNNReal) P :=
      hasLaw_add_fbmPaleyWiener_sum hH0 hH1 hX u I w a 1
    rw [charFun_apply, charFun_apply,
      integral_map (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable (by fun_prop),
      integral_map (MeasurableEquiv.toLp 2 (J → ℝ)).measurable.aemeasurable (by fun_prop),
      integral_map hm1 (by fun_prop), integral_map hm2 (by fun_prop)]
    simp_rw [hinner_neg, hinner]
    have h1 : (∫ ω, Complex.exp (((-W ω : ℝ) : ℂ) * Complex.I) ∂P) = charFun (P.map W) (-1) := by
      rw [charFun_apply_real, integral_map hlawW.aemeasurable (by fun_prop)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      exact congrArg Complex.exp (by push_cast; ring)
    have h2 : (∫ ω, Complex.exp (((W ω : ℝ) : ℂ) * Complex.I) ∂P) = charFun (P.map W) 1 := by
      rw [charFun_apply_real, integral_map hlawW.aemeasurable (by fun_prop)]
      simp
    rw [h1, h2, hlawW.map_eq, charFun_gaussianReal, charFun_gaussianReal]; simp
  let B : Set (Option UnitIcc → ℝ) :=
    {g | (fun t : UnitIcc ↦ g (some t)) ∈ A ∧ 0 ≤ g none}
  have hB_meas : MeasurableSet B :=
    (hA.preimage (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (some t))).inter
      (measurableSet_Ici.preimage (measurable_pi_apply none))
  have hB_eq := congrArg (fun μ ↦ μ B) hlaw_opt
  rw [Measure.map_apply_of_aemeasurable hΞ_neg_ae hB_meas,
    Measure.map_apply_of_aemeasurable hΞ_ae hB_meas] at hB_eq
  have hpre1 : (negMap ∘ Ξ) ⁻¹' B =
      {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A ∧ Z ω ≤ 0} := by
    ext ω
    simp only [Set.mem_preimage, Function.comp_apply, B, Set.mem_ofPred_eq, negMap, Ξ,
      Option.elim_some, Option.elim_none, Left.nonneg_neg_iff]
    exact and_congr_left fun _ ↦ hA_symm (fun t : UnitIcc ↦ X t.val ω)
  have hpre2 : Ξ ⁻¹' B = {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A ∧ 0 ≤ Z ω} := by
    ext ω; simp [B, Ξ]
  rw [hpre1, hpre2] at hB_eq
  exact hB_eq.symm

/-- **Cameron–Martin lower bound for shifted symmetric path events**: for any symmetric measurable
path event `A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)` and `u : FbmSobolevSpace H hH0 hH1`,
`(1 / 2) * exp (-‖u‖² / 2) * P.real {X ∈ A} ≤ P.real {X - fbmCMPath u ∈ A}`. -/
theorem fbm_cameronMartin_shift_symmetric_lower (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    {A : Set (Set.Icc (0 : ℝ≥0) 1 → ℝ)} (hA : MeasurableSet A)
    (hA_symm : ∀ y, -y ∈ A ↔ y ∈ A) :
    (1 / 2 : ℝ) * Real.exp (-(‖u‖ ^ 2) / 2) *
        P.real {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω) ∈ A} ≤
      P.real {ω | (fun t : Set.Icc (0 : ℝ≥0) 1 ↦ X t.val ω - fbmCMPath u t) ∈ A} := by
  have : IsProbabilityMeasure P := hX.isProbabilityMeasure
  let Z : Ω → ℝ := fbmPaleyWiener hH0 hH1 hX u
  let E : Set Ω := {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A}
  let E_le : Set Ω := {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A ∧ Z ω ≤ 0}
  let E_ge : Set Ω := {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A ∧ 0 ≤ Z ω}
  have hcov : E ⊆ E_le ∪ E_ge := fun ω hω ↦
    (le_total (Z ω) 0).imp (fun h ↦ ⟨hω, h⟩) (fun h ↦ ⟨hω, h⟩)
  have hsymm : P E_ge = P E_le := fbm_joint_sign_symmetry hH0 hH1 hX u hA hA_symm
  have hhalf : P E ≤ 2 * P E_le := by
    calc P E ≤ P (E_le ∪ E_ge) := measure_mono hcov
      _ ≤ P E_le + P E_ge := measure_union_le E_le E_ge
      _ = 2 * P E_le := by rw [hsymm, two_mul]
  have hhalf_real : (1 / 2 : ℝ) * P.real E ≤ P.real E_le := by
    have h2 : P.real E ≤ 2 * P.real E_le := by
      have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (measure_ne_top P _))
        hhalf
      simpa [Measure.real, ENNReal.toReal_mul] using htr
    linarith
  have hshift := fbm_cameronMartin_shift_measure_sub hH0 hH1 hX u hA
  have hlow : ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2) / 2)) * P E_le ≤
      P {ω | (fun t : UnitIcc ↦ X t.val ω - fbmCMPath u t) ∈ A} := by
    rw [hshift]
    calc ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2) / 2)) * P E_le
        = ∫⁻ _ in E_le, ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2) / 2)) ∂P := by
            rw [setLIntegral_const]
      _ ≤ ∫⁻ ω in E_le, ENNReal.ofReal (Real.exp (-(Z ω) - ‖u‖ ^ 2 / 2)) ∂P := by
            have hZ_le_meas : MeasurableSet {ω | Z ω ≤ 0} :=
              show MeasurableSet (Z ⁻¹' Set.Iic 0) from
                measurableSet_Iic.preimage
                  (Lp.stronglyMeasurable (fbmPaleyWiener hH0 hH1 hX u)).measurable
            have hae_Z : ∀ᵐ ω ∂(P.restrict {ω | Z ω ≤ 0}),
                ENNReal.ofReal (Real.exp (-(‖u‖ ^ 2) / 2)) ≤
                  ENNReal.ofReal (Real.exp (-(Z ω) - ‖u‖ ^ 2 / 2)) :=
              ae_restrict_of_forall_mem hZ_le_meas fun ω hω ↦
                ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
                  have hle : Z ω ≤ 0 := hω
                  linarith))
            exact lintegral_mono_ae
              (ae_restrict_of_ae_restrict_of_subset (fun _ hω ↦ hω.2) hae_Z)
      _ ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp (-(Z ω) - ‖u‖ ^ 2 / 2)) ∂P :=
            lintegral_mono_set fun _ hω ↦ hω.1
  have hlow_real : Real.exp (-(‖u‖ ^ 2) / 2) * P.real E_le ≤
      P.real {ω | (fun t : UnitIcc ↦ X t.val ω - fbmCMPath u t) ∈ A} := by
    have htr := ENNReal.toReal_mono (measure_ne_top P _) hlow
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le] at htr
  calc (1 / 2 : ℝ) * Real.exp (-(‖u‖ ^ 2) / 2) * P.real E
      = Real.exp (-(‖u‖ ^ 2) / 2) * ((1 / 2 : ℝ) * P.real E) := by ring
    _ ≤ Real.exp (-(‖u‖ ^ 2) / 2) * P.real E_le :=
        mul_le_mul_of_nonneg_left hhalf_real (Real.exp_pos _).le
    _ ≤ P.real {ω | (fun t : UnitIcc ↦ X t.val ω - fbmCMPath u t) ∈ A} := hlow_real

private lemma holder_on_Icc_iff_rat {f : UnitIcc → ℝ} (hf : Continuous f)
    {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    (∀ s t : UnitIcc, |f t - f s| ≤ r * |(t.val : ℝ) - (s.val : ℝ)| ^ γ) ↔
      ∀ p q : {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1},
        |f ⟨⟨(q.val : ℝ), by exact_mod_cast q.property.1⟩, zero_le, by
            change (q.val : ℝ) ≤ 1; exact_mod_cast q.property.2⟩ -
          f ⟨⟨(p.val : ℝ), by exact_mod_cast p.property.1⟩, zero_le, by
            change (p.val : ℝ) ≤ 1; exact_mod_cast p.property.2⟩| ≤
          r * |(q.val : ℝ) - (p.val : ℝ)| ^ γ := by
  constructor
  · intro h p q; exact h _ _
  · intro h s t
    let dyadicQ (n : ℕ) (x : UnitIcc) : {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1} :=
      let k : ℕ := min (2 ^ n) (Nat.floor ((2 : ℝ) ^ n * (x.val : ℝ)))
      ⟨(k : ℚ) / (2 : ℚ) ^ n, by positivity, by
        rw [div_le_one (by positivity)]; exact_mod_cast Nat.min_le_left _ _⟩
    have hpt (n : ℕ) :
        |f (dyadicUnitIcc n (t.val : ℝ)) - f (dyadicUnitIcc n (s.val : ℝ))| ≤
          r * |((dyadicUnitIcc n (t.val : ℝ)).val : ℝ) -
            ((dyadicUnitIcc n (s.val : ℝ)).val : ℝ)| ^ γ := by
      have hst := h (dyadicQ n s) (dyadicQ n t)
      have hqeq (x : UnitIcc) :
          (⟨⟨((dyadicQ n x).val : ℝ), by exact_mod_cast (dyadicQ n x).property.1⟩, zero_le, by
            change ((dyadicQ n x).val : ℝ) ≤ 1
            exact_mod_cast (dyadicQ n x).property.2⟩ : UnitIcc) =
            dyadicUnitIcc n (x.val : ℝ) := by
        apply Subtype.ext; apply NNReal.eq
        simp [dyadicQ, dyadicUnitIcc]
      have hval (x : UnitIcc) :
          ((dyadicQ n x).val : ℝ) = ((dyadicUnitIcc n (x.val : ℝ)).val : ℝ) := by
        simp [dyadicQ, dyadicUnitIcc]
        rfl
      rwa [hqeq t, hqeq s, hval t, hval s] at hst
    have hlhs :
        Tendsto (fun n ↦ |f (dyadicUnitIcc n (t.val : ℝ)) - f (dyadicUnitIcc n (s.val : ℝ))|)
        atTop (𝓝 |f t - f s|) :=
      (((hf.continuousAt.tendsto.comp (tendsto_dyadicUnitIcc (t := t))).sub
        (hf.continuousAt.tendsto.comp (tendsto_dyadicUnitIcc (t := s)))).abs)
    have hrhs : Tendsto (fun n ↦
        r * |((dyadicUnitIcc n (t.val : ℝ)).val : ℝ) -
          ((dyadicUnitIcc n (s.val : ℝ)).val : ℝ)| ^ γ)
        atTop (𝓝 (r * |(t.val : ℝ) - (s.val : ℝ)| ^ γ)) := by
      have ht_coe :
          Tendsto (fun n ↦ ((dyadicUnitIcc n (t.val : ℝ)).val : ℝ)) atTop (𝓝 (t.val : ℝ)) :=
        (NNReal.continuous_coe.continuousAt.tendsto.comp
          (continuous_subtypeVal.continuousAt.tendsto.comp (tendsto_dyadicUnitIcc (t := t))))
      have hs_coe :
          Tendsto (fun n ↦ ((dyadicUnitIcc n (s.val : ℝ)).val : ℝ)) atTop (𝓝 (s.val : ℝ)) :=
        (NNReal.continuous_coe.continuousAt.tendsto.comp
          (continuous_subtypeVal.continuousAt.tendsto.comp (tendsto_dyadicUnitIcc (t := s))))
      exact (((ht_coe.sub hs_coe).abs).rpow_const (Or.inr hγ.le)).const_mul r
    exact le_of_tendsto_of_tendsto hlhs hrhs (.of_forall hpt)

/-- **Hölder-ball Cameron–Martin lower bound** for fractional Brownian motion on `[0, 1]`: for
every `u : FbmSobolevSpace H hH0 hH1`, `γ > 0`, and `r : ℝ`,
`(1 / 2) * exp (-‖u‖² / 2) * P.real {X ∈ B_γ(0, r)} ≤ P.real {X - fbmCMPath u ∈ B_γ(0, r)}`. -/
theorem fbm_cameronMartin_shift_holderBall_lower (hH0 : 0 < H) (hH1 : H < 1 / 2)
    (hX : IsFractionalBrownianMotion H X P) (u : FbmSobolevSpace H hH0 hH1)
    {γ : ℝ} (hγ : 0 < γ) (r : ℝ) :
    (1 / 2 : ℝ) * Real.exp (-(‖u‖ ^ 2) / 2) *
        P.real {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |X t.toNNReal ω - X s.toNNReal ω| ≤ r * |t - s| ^ γ} ≤
      P.real {ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) ∧
        ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
          |(X t.toNNReal ω -
              fbmCMPath u ⟨t.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩) -
           (X s.toNNReal ω -
              fbmCMPath u ⟨s.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩)| ≤
            r * |t - s| ^ γ} := by
  let Q01 : Type := {q : ℚ // (0 : ℚ) ≤ q ∧ q ≤ 1}
  let qToIcc (q : Q01) : UnitIcc :=
    ⟨⟨(q.val : ℝ), by exact_mod_cast q.property.1⟩, zero_le, by
      change (q.val : ℝ) ≤ 1; exact_mod_cast q.property.2⟩
  let A : Set (UnitIcc → ℝ) :=
    {y | ∀ p q : Q01, |y (qToIcc q) - y (qToIcc p)| ≤ r * |(q.val : ℝ) - (p.val : ℝ)| ^ γ}
  have hA_meas : MeasurableSet A := by
    have hEq : A = ⋂ p : Q01, ⋂ q : Q01,
        (fun y : UnitIcc → ℝ ↦ |y (qToIcc q) - y (qToIcc p)|) ⁻¹'
          Set.Iic (r * |(q.val : ℝ) - (p.val : ℝ)| ^ γ) := by
      ext y; simp [A]
    rw [hEq]
    refine MeasurableSet.iInter fun p ↦ MeasurableSet.iInter fun q ↦
      measurableSet_Iic.preimage (continuous_abs.measurable.comp
        ((measurable_pi_apply (qToIcc q)).sub (measurable_pi_apply (qToIcc p))))
  have hA_symm : ∀ y, -y ∈ A ↔ y ∈ A := fun y ↦ by
    simp only [A, Set.mem_ofPred_eq, Pi.neg_apply]
    refine forall₂_congr fun p q ↦ ?_
    rw [show -y (qToIcc q) - -y (qToIcc p) = -(y (qToIcc q) - y (qToIcc p)) by ring, abs_neg]
  have hS0_ae :
      ({ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) ∧
          ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
            |X t.toNNReal ω - X s.toNNReal ω| ≤ r * |t - s| ^ γ} : Set Ω) =ᵐ[P]
        {ω | (fun t : UnitIcc ↦ X t.val ω) ∈ A} := by
    filter_upwards [hX.ae_continuous] with ω hcont
    have hcontOn : ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) :=
      (hcont.comp continuous_real_toNNReal).continuousOn
    have hcontIcc : Continuous (fun t : UnitIcc ↦ X t.val ω) := hcont.comp continuous_subtypeVal
    refine ⟨fun ⟨_, hhol⟩ p q ↦ ?_, fun hrat ↦ ⟨hcontOn, fun s hs t ht ↦ ?_⟩⟩
    · have hp : (p.val : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by exact_mod_cast p.property.1, by exact_mod_cast p.property.2⟩
      have hq : (q.val : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩
      have h1 := hhol (p.val : ℝ) hp (q.val : ℝ) hq
      have hpeq : (p.val : ℝ).toNNReal = (qToIcc p).val := by
        apply NNReal.eq
        rw [Real.coe_toNNReal (p.val : ℝ) hp.1]
        rfl
      have hqeq : (q.val : ℝ).toNNReal = (qToIcc q).val := by
        apply NNReal.eq
        rw [Real.coe_toNNReal (q.val : ℝ) hq.1]
        rfl
      simpa [hpeq, hqeq] using h1
    · have hall := (holder_on_Icc_iff_rat hcontIcc hγ r).mpr hrat
      let si : UnitIcc := ⟨s.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      let ti : UnitIcc := ⟨t.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
      simpa [si, ti, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1] using hall si ti
  have hSu_ae :
      ({ω | ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) ∧
          ∀ s (hs : s ∈ Set.Icc (0 : ℝ) 1), ∀ t (ht : t ∈ Set.Icc (0 : ℝ) 1),
            |(X t.toNNReal ω -
                fbmCMPath u ⟨t.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩) -
             (X s.toNNReal ω -
                fbmCMPath u ⟨s.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩)| ≤
              r * |t - s| ^ γ} : Set Ω) =ᵐ[P]
        {ω | (fun t : UnitIcc ↦ X t.val ω - fbmCMPath u t) ∈ A} := by
    filter_upwards [hX.ae_continuous] with ω hcont
    have hcontOn : ContinuousOn (fun t : ℝ ↦ X t.toNNReal ω) (Set.Icc 0 1) :=
      (hcont.comp continuous_real_toNNReal).continuousOn
    have hcontIcc : Continuous (fun t : UnitIcc ↦ X t.val ω - fbmCMPath u t) :=
      (hcont.comp continuous_subtypeVal).sub (fbmCMPath u).continuous
    refine ⟨fun ⟨_, hhol⟩ p q ↦ ?_, fun hrat ↦ ⟨hcontOn, fun s hs t ht ↦ ?_⟩⟩
    · have hp : (p.val : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by exact_mod_cast p.property.1, by exact_mod_cast p.property.2⟩
      have hq : (q.val : ℝ) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨by exact_mod_cast q.property.1, by exact_mod_cast q.property.2⟩
      have h1 := hhol (p.val : ℝ) hp (q.val : ℝ) hq
      have hpeq : (p.val : ℝ).toNNReal = (qToIcc p).val := by
        apply NNReal.eq
        rw [Real.coe_toNNReal (p.val : ℝ) hp.1]
        rfl
      have hqeq : (q.val : ℝ).toNNReal = (qToIcc q).val := by
        apply NNReal.eq
        rw [Real.coe_toNNReal (q.val : ℝ) hq.1]
        rfl
      have hp_icc : (⟨(p.val : ℝ).toNNReal, zero_le,
          Real.toNNReal_le_iff_le_coe.mpr hp.2⟩ : UnitIcc) = qToIcc p :=
        Subtype.ext hpeq
      have hq_icc : (⟨(q.val : ℝ).toNNReal, zero_le,
          Real.toNNReal_le_iff_le_coe.mpr hq.2⟩ : UnitIcc) = qToIcc q :=
        Subtype.ext hqeq
      simpa [hpeq, hqeq, hp_icc, hq_icc] using h1
    · have hall := (holder_on_Icc_iff_rat hcontIcc hγ r).mpr hrat
      let si : UnitIcc := ⟨s.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr hs.2⟩
      let ti : UnitIcc := ⟨t.toNNReal, zero_le, Real.toNNReal_le_iff_le_coe.mpr ht.2⟩
      simpa [si, ti, Real.coe_toNNReal s hs.1, Real.coe_toNNReal t ht.1] using hall si ti
  rw [measureReal_congr hS0_ae, measureReal_congr hSu_ae]
  exact fbm_cameronMartin_shift_symmetric_lower hH0 hH1 hX u hA_meas hA_symm

end SymmetricLowerBounds

end ProbabilityTheory
