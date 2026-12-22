module

public import PaperLib.NumberTheory.ClassFieldHecke.Linnik.SmoothKernel

import TauCeti.NumberTheory.ArithmeticDirichletSeries.Cancellation.Nonvanishing
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.SubgroupConductor.Rat
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Rational-Modulus Conductor, Stark Bound, and Explicit-Formula Contour Bounds

We develop the rational-modulus ray class character, conductor, effective Stark Siegel-zero,
zero-multiplicity, prime vs. prime-power decomposition, origin, and left vertical-line bounds over
`ℚ` used in Linnik's theorem.

## Main declarations

- `TauCeti.LFunctions.modulusAnalyticConductor_ratModulus`,
  `TauCeti.LFunctions.absNorm_conductor_of_le_ratModulus`,
  `TauCeti.LFunctions.card_rayClassCharacter_ratModulus`,
  `TauCeti.LFunctions.norm_character_inv_apply`,
  `TauCeti.LFunctions.stark_rayClass_ratModulus`:
  conductor, cardinality, and effective Stark Siegel-zero bounds for `ratModulus d hd`.
- `TauCeti.LFunctions.analyticAt_rayClassHeckeL`,
  `TauCeti.LFunctions.divisor_toNat_rayClassHeckeL`,
  `TauCeti.LFunctions.rayClassHeckeL_eq_zero_of_pos_analyticOrderNatAt`,
  `TauCeti.LFunctions.analyticOrderNatAt_rayClassHeckeL_eq_one_of_simple`:
  analyticity and zero-multiplicity helpers.
- `TauCeti.LFunctions.rayClassLogDerivCoeff_rat_prime_of_gt`,
  `TauCeti.LFunctions.sum_inv_mul_rayClassLogDerivCoeff_rat_prime`,
  `TauCeti.LFunctions.norm_rayClassLogDerivCoeff_rat_le_and_primePow`,
  `TauCeti.LFunctions.lhs_re_le_of_no_prime_modEq`:
  prime vs. prime-power decomposition over `ℚ`.
- `TauCeti.LFunctions.left_vertical_sum_norm_le`,
  `TauCeti.LFunctions.origin_sum_norm_le`,
  `TauCeti.LFunctions.lhs_origin_left_power_saving`:
  explicit-formula left vertical-line (`Re(s) = -1/2`), origin (`s = 0`), and power-saving bounds.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory _root_.NumberField Real Set
open TauCeti TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields TauCeti.LFunctions
open scoped BigOperators nonZeroDivisors NumberField Topology

namespace TauCeti.LFunctions

/-! ### Section 1: Rational Modulus, Analytic Conductor, Zero Multiplicity, and Stark's Bound -/

/-- The analytic conductor of `ratModulus d hd` over `ℚ` equals `d`. -/
theorem modulusAnalyticConductor_ratModulus {d : ℕ} (hd : d ≠ 0) :
    modulusAnalyticConductor ℚ (ratModulus d hd) = d := by
  rw [modulusAnalyticConductor_def, NumberField.discr_rat, Int.natAbs_one, one_mul,
    Module.finrank_self, one_pow, mul_one, absNorm_ratModulus_finitePart]

/-- Every primitive ray class character induced from `ratModulus d hd` has conductor norm `≤ d`. -/
theorem absNorm_conductor_of_le_ratModulus {d : ℕ} (hd : d ≠ 0)
    (χ : RayClassCharacter (ratModulus d hd)) :
    Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart ≤ d :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
    (dvd_ratModulus_iff.mp (PrimitiveRayClassCharacter.conductor_of_dvd χ))

/-- The number of ray class characters modulo `ratModulus d hd` equals `d.totient`. -/
theorem card_rayClassCharacter_ratModulus {d : ℕ} (hd : d ≠ 0) :
    Fintype.card (RayClassCharacter (ratModulus d hd)) = d.totient := by
  let _ : Fintype (RayClassGroup (ratModulus d hd)) := Fintype.ofFinite _
  have : NeZero (Monoid.exponent (RayClassGroup (ratModulus d hd)) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  have hc : Fintype.card (RayClassCharacter (ratModulus d hd)) =
      Nat.card (RayClassGroup (ratModulus d hd)) := by
    simpa using CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity
      (RayClassGroup (ratModulus d hd)) ℂ
  exact hc.trans (card_rayClassGroup_ratModulus hd)

/-- The inverse value of a ray class character at any class has complex norm `1`. -/
theorem norm_character_inv_apply {K : Type} [Field K] [NumberField K] {𝔪 : Modulus K}
    (χ : RayClassCharacter 𝔪) (c : RayClassGroup 𝔪) :
    ‖(((χ c)⁻¹ : ℂˣ) : ℂ)‖ = 1 := by
  have hpow : ((((χ c)⁻¹ : ℂˣ) : ℂ)) ^ Monoid.exponent (RayClassGroup 𝔪) = 1 := by
    rw [← Units.val_pow_eq_pow_val, ← map_inv, ← map_pow,
      Monoid.pow_exponent_eq_one, map_one, Units.val_one]
  exact Complex.norm_eq_one_of_pow_eq_one hpow Monoid.exponent_ne_zero_of_finite

/-- Effective Stark lower bound for a real zero of a quadratic ray class L-function over `ℚ`. -/
theorem stark_rayClass_ratModulus :
    ∃ c_Stark : ℝ, 0 < c_Stark ∧
      ∀ {d : ℕ} (hd : d ≠ 0)
        {χ₁ : RayClassCharacter (ratModulus d hd)}, IsRealGaloisChar χ₁ →
          ∀ {β₁ : ℝ}, 0 < β₁ → β₁ < 1 → rayClassHeckeL χ₁ (β₁ : ℂ) = 0 →
            c_Stark / ((d : ℝ) ^ 2 * Real.log (d : ℝ)) ≤ 1 - β₁ := by
  obtain ⟨c_Stark, hc_pos, hStark⟩ :=
    heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨c_Stark, hc_pos, fun {d} hd {χ₁} hreal {β₁} hβ0 hβ1 hzero ↦ ?_⟩
  have hχ₁_ne : χ₁ ≠ 1 := fun h1 ↦
    dedekindZetaC_rat_ne_zero_of_Ioo hβ0 hβ1 (by simpa [h1] using hzero)
  have hfin_gt : 1 < Module.finrank ℚ (rayClassField (ratModulus d hd)) := by
    rw [finrank_rayClassField]
    obtain ⟨g, hg⟩ : ∃ g : RayClassGroup (ratModulus d hd), χ₁ g ≠ 1 := by
      by_contra! hall; exact hχ₁_ne (MonoidHom.ext hall)
    have : Nontrivial (RayClassGroup (ratModulus d hd)) := ⟨⟨g, 1, fun h ↦ hg (h ▸ map_one χ₁)⟩⟩
    exact Finite.one_lt_card
  have hQ_ge2 : 2 ≤ abelianAnalyticConductor ℚ (rayClassField (ratModulus d hd)) :=
    two_le_abelianAnalyticConductor_of_one_lt_finrank ℚ _ hfin_gt
  have hQ_le : abelianAnalyticConductor ℚ (rayClassField (ratModulus d hd)) ≤ d := by
    rw [abelianAnalyticConductor_def, NumberField.discr_rat, Int.natAbs_one, one_mul,
      Module.finrank_self, one_pow, mul_one, maxConductorNorm_le_iff]
    intro ψ; rw [primitiveArtinCharacter_rayClassField]
    exact absNorm_conductor_of_le_ratModulus hd _
  have hreal' : IsRealGaloisChar ((rayClassFieldCharEquiv (ratModulus d hd)).symm χ₁) := by
    rw [isRealGaloisChar_iff] at hreal ⊢; rw [← map_pow, hreal, map_one]
  have hL_zero : abelianHeckeL ℚ (rayClassField (ratModulus d hd))
      ((rayClassFieldCharEquiv (ratModulus d hd)).symm χ₁) (β₁ : ℂ) = 0 := by
    rwa [abelianHeckeL_def, primitiveArtinCharacter_rayClassFieldCharEquiv_symm,
      ← rayClassHeckeL_def]
  have hst := hStark ℚ (rayClassField (ratModulus d hd)) hQ_ge2 hreal' hβ0 hβ1 hL_zero
  set Qr : ℝ := (abelianAnalyticConductor ℚ (rayClassField (ratModulus d hd)) : ℝ)
  have hQ2 : (2 : ℝ) ≤ Qr := Nat.ofNat_le_cast.mpr hQ_ge2
  have hQd : Qr ≤ (d : ℝ) := Nat.cast_le.mpr hQ_le
  have hlogQ_pos : 0 < Real.log Qr := Real.log_pos (by linarith)
  exact (div_le_div_of_nonneg_left hc_pos.le (mul_pos (by positivity) hlogQ_pos)
    (mul_le_mul (pow_le_pow_left₀ (by linarith) hQd 2)
      (Real.log_le_log (by linarith) hQd) hlogQ_pos.le (by positivity))).trans hst

/-- Every ray class Hecke L-function is analytic at every complex point `ρ ≠ 1`. -/
theorem analyticAt_rayClassHeckeL {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    AnalyticAt ℂ (rayClassHeckeL χ) ρ := by
  have hc := heckeContinuation_and_zeroExplicit_corollaries.{0, 0}
  by_cases hχ : χ = 1
  · subst hχ; rw [rayClassHeckeL_one]; exact hc.1 K ρ hρ1
  · have hne : (PrimitiveRayClassCharacter.of χ).character ≠ 1 := fun h1 ↦
      hχ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h1, map_one])
    rw [rayClassHeckeL_def]; exact (hc.2.2.1 hne).analyticAt ρ

/-- At any `ρ ≠ 1`, the nonnegative divisor multiplicity of `rayClassHeckeL χ` equals
`analyticOrderNatAt`. -/
theorem divisor_toNat_rayClassHeckeL {K : Type} [Field K] [NumberField K]
    {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {ρ : ℂ} (hρ1 : ρ ≠ 1) :
    (MeromorphicOn.divisor (rayClassHeckeL χ) Set.univ ρ).toNat =
      analyticOrderNatAt (rayClassHeckeL χ) ρ := by
  have hfm : MeromorphicOn (rayClassHeckeL χ) Set.univ := by
    rw [rayClassHeckeL_def]; exact (meromorphicNFOn_heckeLFunctionC _).meromorphicOn
  rw [MeromorphicOn.divisor_eq_analyticOrderNatAt hfm
    (analyticAt_rayClassHeckeL χ hρ1) (Set.mem_univ ρ), Int.toNat_natCast]

/-- Positive `analyticOrderNatAt` at `ρ ≠ 1` implies `rayClassHeckeL χ ρ = 0`. -/
theorem rayClassHeckeL_eq_zero_of_pos_analyticOrderNatAt {K : Type} [Field K]
    [NumberField K] {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {ρ : ℂ} (hρ1 : ρ ≠ 1)
    (hord : 0 < analyticOrderNatAt (rayClassHeckeL χ) ρ) :
    rayClassHeckeL χ ρ = 0 := by
  by_contra hnz
  have h0 : analyticOrderNatAt (rayClassHeckeL χ) ρ = 0 := by
    rw [analyticOrderNatAt, (analyticAt_rayClassHeckeL χ hρ1).analyticOrderAt_eq_zero.mpr hnz]; rfl
  omega

/-- A simple real zero `β₁ < 1` of `rayClassHeckeL χ` has `analyticOrderNatAt = 1`. -/
theorem analyticOrderNatAt_rayClassHeckeL_eq_one_of_simple {K : Type} [Field K]
    [NumberField K] {𝔪 : Modulus K} (χ : RayClassCharacter 𝔪) {β₁ : ℝ} (hβ1 : β₁ < 1)
    (hz : rayClassHeckeL χ (β₁ : ℂ) = 0) (hd : deriv (rayClassHeckeL χ) (β₁ : ℂ) ≠ 0) :
    analyticOrderNatAt (rayClassHeckeL χ) (β₁ : ℂ) = 1 := by
  have hne1 : (β₁ : ℂ) ≠ 1 := fun h ↦ hβ1.ne (Complex.ofReal_inj.mp (by simpa using h))
  have han := analyticAt_rayClassHeckeL χ hne1
  have hne_top : analyticOrderAt (rayClassHeckeL χ) (β₁ : ℂ) ≠ ⊤ := fun htop ↦ by
    have hgt : (1 : ℝ) < (2 : ℂ).re := by norm_num
    have h2_ne : rayClassHeckeL χ 2 ≠ 0 := by
      rw [rayClassHeckeL_def, heckeContinuation_and_zeroExplicit_corollaries.{0, 0}.2.2.2.1 _ hgt,
        ← TauCeti.continuedLFunctionOfWeight_eq_LSeries _ hgt]
      exact TauCeti.continuedLFunctionOfWeight_ne_zero_of_one_lt_re _ hgt
    have hanOn : AnalyticOnNhd ℂ (rayClassHeckeL χ) {(1 : ℂ)}ᶜ :=
      fun z hz ↦ analyticAt_rayClassHeckeL χ hz
    exact h2_ne <| hanOn.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      (isConnected_compl_singleton_of_one_lt_rank
        (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num) 1).isPreconnected
      hne1 (analyticOrderAt_eq_top.mp htop) (by norm_num)
  obtain ⟨g, hg_an, hg_ne, hev⟩ := han.analyticOrderAt_ne_top.mp hne_top
  rcases hord : analyticOrderNatAt (rayClassHeckeL χ) (β₁ : ℂ) with _ | _ | k
  · have hself := hev.self_of_nhds; dsimp only at hself
    rw [hord, pow_zero, one_smul] at hself; exact absurd (hself.symm.trans hz) hg_ne
  · rfl
  · exfalso; rw [hord] at hev
    have hev' : rayClassHeckeL χ =ᶠ[𝓝 (β₁ : ℂ)]
        fun z : ℂ ↦ (z - (β₁ : ℂ)) * ((z - (β₁ : ℂ)) ^ (k + 1) * g z) :=
      hev.mono fun z hz ↦ by simpa [pow_succ', mul_assoc, smul_eq_mul] using hz
    have hds : DifferentiableAt ℂ (fun z : ℂ ↦ z - (β₁ : ℂ)) (β₁ : ℂ) :=
      differentiableAt_id.sub (differentiableAt_const _)
    exact hd <| by
      rw [hev'.deriv_eq, deriv_fun_mul hds ((hds.fun_pow (k + 1)).fun_mul hg_an.differentiableAt)]
      simp

/-! ### Section 2: Character Orthogonality and Prime vs. Prime-Power Decomposition over `ℚ` -/

/-- For a prime `p > d`, `rayClassLogDerivCoeff χ p` evaluates `χ` at the prime ideal above `p`
times `Real.log p`. -/
theorem rayClassLogDerivCoeff_rat_prime_of_gt {d p : ℕ} (hd : d ≠ 0) (hp : p.Prime)
    (hdp : d < p) (χ : RayClassCharacter (ratModulus d hd)) :
    ∃ I_p : integralIdealsPrimeTo (ratModulus d hd),
      Ideal.absNorm (I_p : Ideal (𝓞 ℚ)) = p ∧
      rayClassLogDerivCoeff χ p = (χ (idealClass (ratModulus d hd) I_p) : ℂ) * Real.log p := by
  obtain ⟨v, hv_norm⟩ := Rat.HeightOneSpectrum.exists_absNorm_eq hp
  let J : (Ideal (𝓞 ℚ))⁰ := ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩
  have hd_notMem : (d : 𝓞 ℚ) ∉ v.asIdeal := by
    rw [Rat.HeightOneSpectrum.natCast_mem_iff_absNorm_asIdeal_dvd, hv_norm]
    exact fun hdvd ↦ by have := Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hdvd; omega
  have hv_primeTo : v.asIdeal ∈ integralIdealsPrimeTo (ratModulus d hd) :=
    asIdeal_mem_integralIdealsPrimeTo_ratModulus_iff.mpr hd_notMem
  refine ⟨⟨v.asIdeal, hv_primeTo⟩, hv_norm, ?_⟩
  have hv_not_supp : v ∉ (ratModulus d hd).support := by rwa [mem_ratModulus_support_iff]
  have hw_eq : (PrimitiveRayClassCharacter.of χ).character.toMultiplicativeIdealWeight v.asIdeal =
      (χ (idealClass (ratModulus d hd) ⟨v.asIdeal, hv_primeTo⟩) : ℂ) := by
    have h1 := congrArg (fun w : UnitaryIdealWeight ℚ ↦ w.val v.asIdeal)
      (PrimitiveRayClassCharacter.toUnitaryIdealWeight_eq_restrictAway_of χ)
    rw [RayClassCharacter.val_toUnitaryIdealWeight, UnitaryIdealWeight.val_restrictAway,
      MultiplicativeIdealWeight.restrictAway_apply,
      ite_eq_left (Ideal.isPrimeTo_asIdeal_iff.mpr hv_not_supp),
      RayClassCharacter.val_toUnitaryIdealWeight,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo χ
        (Ideal.isPrimeTo_asIdeal_iff.mpr hv_not_supp),
      RayClassCharacter.onIdeals_apply] at h1
    exact h1.symm
  rw [rayClassLogDerivCoeff_def, normCoeff_eq_sum_absNormFiber,
    show Ideal.absNormFiber (𝓞 ℚ) p = {J} by
      simpa [J, hv_norm] using absNormFiber_rat_absNorm J,
    Finset.sum_singleton, IdealArithmeticFunction.vonMangoldtTransform_apply,
    UnitaryIdealWeight.toIdealArithmeticFunction_apply, RayClassCharacter.val_toUnitaryIdealWeight,
    show (J : Ideal (𝓞 ℚ)) = v.asIdeal from rfl, hw_eq,
    IdealArithmeticFunction.vonMangoldt_apply_prime v.prime]
  simp [J, hv_norm]

/-- Character orthogonality detects primes `p > d` in the residue class `a mod d`. -/
theorem sum_inv_mul_rayClassLogDerivCoeff_rat_prime {d a p : ℕ} (hd : d ≠ 0)
    (hcop : Nat.Coprime a d) (hp : p.Prime) (hdp : d < p) :
    ∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ ((ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)))⁻¹ : ℂˣ) : ℂ) *
          rayClassLogDerivCoeff χ p =
      if p ≡ a [MOD d] then (d.totient : ℂ) * (Real.log p : ℂ) else 0 := by
  classical
  set 𝔪 := ratModulus d hd
  set c_a : RayClassGroup 𝔪 := (ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)
  have : NeZero (Monoid.exponent (RayClassGroup 𝔪) : ℂ) :=
    ⟨Nat.cast_ne_zero.mpr Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨I_p, hIp_norm, _⟩ := rayClassLogDerivCoeff_rat_prime_of_gt hd hp hdp 1
  have hcoeff_all (χ : RayClassCharacter 𝔪) :
      rayClassLogDerivCoeff χ p = (χ (idealClass 𝔪 I_p) : ℂ) * (Real.log p : ℂ) := by
    obtain ⟨I_p', hIp'_norm, hIp'_coeff⟩ := rayClassLogDerivCoeff_rat_prime_of_gt hd hp hdp χ
    have hI_eq : I_p' = I_p := Subtype.ext <| by
      rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I_p' : Ideal (𝓞 ℚ)),
        ← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (I_p : Ideal (𝓞 ℚ)), hIp'_norm, hIp_norm]
    rwa [hI_eq] at hIp'_coeff
  rw [show (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ p) =
      (∑ χ : RayClassCharacter 𝔪,
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) * ((χ (idealClass 𝔪 I_p) : ℂˣ) : ℂ)) * (Real.log p : ℂ) by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun χ _ ↦ by rw [hcoeff_all χ, mul_assoc],
    CommGroup.sum_inv_mul_monoidHom_apply_eq_ite, card_rayClassGroup_ratModulus hd]
  have hclass_iff : idealClass 𝔪 I_p = c_a ↔ p ≡ a [MOD d] := by
    rw [← (ratModulusEquivZMod d hd).apply_eq_iff_eq, MulEquiv.apply_symm_apply, Units.ext_iff,
      coe_ratModulusEquivZMod_idealClass, hIp_norm, ZMod.coe_unitOfCoprime,
      ZMod.natCast_eq_natCast_iff]
  by_cases hmod : p ≡ a [MOD d] <;> simp [hclass_iff, hmod]

/-- The log-derivative coefficient modulo `ratModulus d hd` has norm `≤ Real.log n` and vanishes on
non-prime integers unless `n` is a higher prime power. -/
theorem norm_rayClassLogDerivCoeff_rat_le_and_primePow {d n : ℕ} (hd : d ≠ 0)
    (χ : RayClassCharacter (ratModulus d hd)) :
    ‖rayClassLogDerivCoeff χ n‖ ≤ Real.log (n : ℝ) ∧
      (¬ n.Prime → rayClassLogDerivCoeff χ n ≠ 0 → ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n) := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [rayClassLogDerivCoeff_def]
  · let J_int : Ideal (𝓞 ℚ) := (Ideal.span {(n : ℤ)}).map Rat.ringOfIntegersEquiv.symm
    have hJ_norm : Ideal.absNorm J_int = n := by
      rw [Ideal.absNorm_map_of_ringEquiv, Ideal.absNorm_span_singleton]; simp
    let J : (Ideal (𝓞 ℚ))⁰ :=
      ⟨J_int, by rw [← Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors, hJ_norm]; exact hn0⟩
    set w := (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight
    have hval : rayClassLogDerivCoeff χ n = w.toIdealArithmeticFunction J *
        (IdealArithmeticFunction.vonMangoldt : IdealArithmeticFunction ℚ) J := by
      rw [rayClassLogDerivCoeff_def, normCoeff_eq_sum_absNormFiber,
        show Ideal.absNormFiber (𝓞 ℚ) n = {J} by
          simpa [J, hJ_norm] using absNormFiber_rat_absNorm J,
        Finset.sum_singleton, IdealArithmeticFunction.vonMangoldtTransform_apply]
    refine ⟨?_, fun hnp hnz ↦ ?_⟩
    · rw [hval, norm_mul, UnitaryIdealWeight.toIdealArithmeticFunction_apply]
      exact (mul_le_mul (w.norm_le_one _) (IdealArithmeticFunction.norm_vonMangoldt_le_log J)
        (norm_nonneg _) zero_le_one).trans_eq
        (by rw [one_mul, show Ideal.absNorm (J : Ideal (𝓞 ℚ)) = n from hJ_norm])
    · rw [hval] at hnz
      obtain ⟨P, m, hP, hm_pos, hpow⟩ :=
        IdealArithmeticFunction.vonMangoldt_ne_zero_iff.mp (right_ne_zero_of_mul hnz)
      let vP : HeightOneSpectrum (𝓞 ℚ) := ⟨P, Ideal.isPrime_of_prime hP, hP.ne_zero⟩
      have hq_prime : (Ideal.absNorm P).Prime := by
        change (Ideal.absNorm vP.asIdeal).Prime
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact Rat.HeightOneSpectrum.prime_natGenerator vP
      have hqm : (Ideal.absNorm P) ^ m = n := by rw [← map_pow, hpow]; exact hJ_norm
      have hm2 : 2 ≤ m := by
        by_contra! hm_lt; have hm1 : m = 1 := by omega
        rw [hm1, pow_one] at hqm; exact hnp (hqm ▸ hq_prime)
      exact ⟨Ideal.absNorm P, m, hq_prime, hm2, hqm⟩

private lemma card_higher_primePow_le {x : ℝ} (hx : 4 ≤ x)
    [DecidablePred fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n] :
    ((Finset.filter (fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n)
        (Finset.Icc 1 ⌊x⌋₊)).card : ℝ) ≤ 2 * x ^ (1 / 2 : ℝ) * Real.log x := by
  set N := ⌊x⌋₊
  set S := Finset.filter (fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n) (Finset.Icc 1 N)
  set B : Finset (ℕ × ℕ) := Finset.Icc 2 (Nat.sqrt N) ×ˢ Finset.Icc 2 (Nat.log 2 N)
  have hsub : S ⊆ B.image (fun p : ℕ × ℕ ↦ p.1 ^ p.2) := by
    intro n hn; simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨_, hnN⟩, q, m, hqp, hm2, rfl⟩ := hn
    exact Finset.mem_image.mpr ⟨(q, m), Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hqp.two_le, Nat.le_sqrt.mpr <|
        (sq q).symm.trans_le ((Nat.pow_le_pow_right hqp.pos hm2).trans hnN)⟩,
      Finset.mem_Icc.mpr ⟨hm2, Nat.le_log_of_pow_le (by decide)
        ((Nat.pow_le_pow_left hqp.two_le m).trans hnN)⟩⟩, rfl⟩
  have hcard_nat : S.card ≤ Nat.sqrt N * Nat.log 2 N :=
    (Finset.card_le_card hsub).trans <| Finset.card_image_le.trans <|
      (Finset.card_product _ _).trans_le <| by
        simp only [Nat.card_Icc]; exact Nat.mul_le_mul (by omega) (by omega)
  have hx_pos : 0 < x := by linarith
  have hN_pos : 1 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hsqrt_le : (Nat.sqrt N : ℝ) ≤ x ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le <| by
      calc ((Nat.sqrt N : ℝ)) ^ 2 = ((Nat.sqrt N * Nat.sqrt N : ℕ) : ℝ) := by push_cast; ring
        _ ≤ x := (Nat.cast_le.mpr (Nat.sqrt_le N)).trans (Nat.floor_le hx_pos.le)
  have hlog2_le : (Nat.log 2 N : ℝ) ≤ 2 * Real.log x := by
    have hlog := Real.log_le_log (by positivity) <|
      (show (2 : ℝ) ^ Nat.log 2 N ≤ (N : ℝ) by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega)).trans (Nat.floor_le hx_pos.le)
    rw [Real.log_pow] at hlog
    nlinarith [Real.log_two_gt_d9, Nat.cast_nonneg (α := ℝ) (Nat.log 2 N)]
  calc (S.card : ℝ) ≤ (Nat.sqrt N : ℝ) * (Nat.log 2 N : ℝ) := by exact_mod_cast hcard_nat
    _ ≤ x ^ (1 / 2 : ℝ) * (2 * Real.log x) :=
        mul_le_mul hsqrt_le hlog2_le (Nat.cast_nonneg _) (by positivity)
    _ = 2 * x ^ (1 / 2 : ℝ) * Real.log x := by ring

/-- If no prime `p ≤ x` satisfies `p ≡ a [MOD d]`, the smoothed character sum is bounded by the
higher prime-power contribution. -/
theorem lhs_re_le_of_no_prime_modEq {d a ℓ : ℕ} (hd : d ≠ 0) (hcop : Nat.Coprime a d)
    (hℓ : 1 ≤ ℓ) {x : ℝ} (hx4 : 4 ≤ x) (hxd : (d : ℝ) < x ^ (1 / 2 : ℝ))
    (hno : ∀ p : ℕ, p.Prime → p ≡ a [MOD d] → ¬ (p : ℝ) ≤ x) :
    (∑ χ : RayClassCharacter (ratModulus d hd),
      (((χ ((ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)))⁻¹ : ℂˣ) : ℂ) *
        ((Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ))).re ≤
      4 * (ℓ : ℝ) * (d : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x := by
  classical
  set 𝔪 := ratModulus d hd
  set c_a : RayClassGroup 𝔪 := (ratModulusEquivZMod d hd).symm (ZMod.unitOfCoprime a hcop)
  have hx1 : 1 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  set N := ⌊x⌋₊
  have hfin_eq (χ : RayClassCharacter 𝔪) :
      (∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ)) =
        ∑ n ∈ Finset.Icc 1 N, rayClassLogDerivCoeff χ n *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    refine finsum_eq_sum_of_support_subset _ fun n hn ↦ ?_
    rw [Function.mem_support] at hn; rw [Finset.mem_coe, Finset.mem_Icc]
    have hn0 : n ≠ 0 := fun h ↦ by subst h; simp [rayClassLogDerivCoeff_def] at hn
    have hmem : Real.log (n : ℝ) / Real.log x ∈ Set.Icc (1 / 2 : ℝ) 1 := by
      by_contra hnot; exact hn (by simp [linnikWeight_eq_zero_of_notMem hℓ hnot])
    refine ⟨by omega, Nat.le_floor ?_⟩
    rw [← Real.exp_log (Nat.cast_pos.mpr (by omega)), ← Real.exp_log (zero_lt_one.trans hx1)]
    exact Real.exp_le_exp.mpr (by simpa using (div_le_iff₀ hlogx).mp hmem.2)
  have hswap :
      (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          ((Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, rayClassLogDerivCoeff χ n *
            (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ))) =
        (Real.log x : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
          (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
            (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    simp_rw [hfin_eq, ← mul_assoc, mul_comm (((_ : ℂˣ) : ℂ)) ((Real.log x : ℂ)⁻¹), mul_assoc,
      ← Finset.mul_sum]
    congr 1; simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ ↦ (Finset.sum_mul _ _ _).symm
  set S_pp := Finset.filter (fun n : ℕ ↦ ∃ q m : ℕ, q.Prime ∧ 2 ≤ m ∧ q ^ m = n) (Finset.Icc 1 N)
  have hsum_reduce :
      ∑ n ∈ Finset.Icc 1 N,
        (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ) =
      ∑ n ∈ S_pp,
        (∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun n hn hnS ↦ ?_).symm
    by_cases hmem : Real.log (n : ℝ) / Real.log x ∈ Set.Icc (1 / 2 : ℝ) 1
    · by_cases hnp : n.Prime
      · have hdn : d < n := Nat.cast_lt.mp <| hxd.trans_le <| by
          have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
          rw [Real.rpow_def_of_pos (by linarith), ← Real.exp_log hn_pos]
          exact Real.exp_le_exp.mpr (by linarith [(le_div_iff₀ hlogx).mp hmem.1])
        rw [sum_inv_mul_rayClassLogDerivCoeff_rat_prime hd hcop hnp hdn]
        by_cases hmod : n ≡ a [MOD d]
        · exact False.elim <| hno n hnp hmod
            ((Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2).trans (Nat.floor_le (by linarith)))
        · simp [hmod]
      · have hall0 (χ : RayClassCharacter 𝔪) : rayClassLogDerivCoeff χ n = 0 := by
          by_contra hnz
          exact hnS (Finset.mem_filter.mpr ⟨hn,
            (norm_rayClassLogDerivCoeff_rat_le_and_primePow hd χ).2 hnp hnz⟩)
        simp [hall0]
    · simp [linnikWeight_eq_zero_of_notMem hℓ hmem]
  have hterm_norm (n : ℕ) (hn : n ∈ S_pp) :
      ‖(∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n) *
          (linnikWeight ℓ (Real.log (n : ℝ) / Real.log x) : ℂ)‖ ≤
        (d : ℝ) * Real.log x * (2 * (ℓ : ℝ)) := by
    have hlogn_le : Real.log (n : ℝ) ≤ Real.log x :=
      Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1)
        ((Nat.cast_le.mpr (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2).trans
          (Nat.floor_le (by linarith)))
    have hsum_le :
        ‖∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n‖ ≤
          (d : ℝ) * Real.log x := by
      calc ‖∑ χ : RayClassCharacter 𝔪, (((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n‖
          ≤ ∑ χ : RayClassCharacter 𝔪, ‖(((χ c_a)⁻¹ : ℂˣ) : ℂ) * rayClassLogDerivCoeff χ n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _χ : RayClassCharacter 𝔪, Real.log x := Finset.sum_le_sum fun χ _ ↦ by
            rw [norm_mul, norm_character_inv_apply, one_mul]
            exact (norm_rayClassLogDerivCoeff_rat_le_and_primePow hd χ).1.trans hlogn_le
        _ ≤ (d : ℝ) * Real.log x := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              card_rayClassCharacter_ratModulus hd]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d)) hlogx.le
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (linnikWeight_nonneg hℓ _)]
    exact mul_le_mul hsum_le (linnikWeight_le hℓ _) (linnikWeight_nonneg hℓ _) (by positivity)
  rw [hswap, hsum_reduce]
  calc ((Real.log x : ℂ)⁻¹ * ∑ n ∈ S_pp, _).re
      ≤ ‖(Real.log x : ℂ)⁻¹ * ∑ n ∈ S_pp, _‖ := Complex.re_le_norm _
    _ ≤ (Real.log x)⁻¹ * ((S_pp.card : ℝ) * ((d : ℝ) * Real.log x * (2 * (ℓ : ℝ)))) := by
        rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hlogx.le]
        exact mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans <|
          (Finset.sum_le_sum hterm_norm).trans_eq (by simp)) (inv_nonneg.mpr hlogx.le)
    _ = 2 * (ℓ : ℝ) * (d : ℝ) * (S_pp.card : ℝ) := by field_simp [hlogx.ne']
    _ ≤ 2 * (ℓ : ℝ) * (d : ℝ) * (2 * x ^ (1 / 2 : ℝ) * Real.log x) :=
        mul_le_mul_of_nonneg_left (card_higher_primePow_le hx4) (by positivity)
    _ = 4 * (ℓ : ℝ) * (d : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x := by ring

/-! ### Section 3: Explicit-Formula Contour Bounds on `Re(s) = -1/2` and `s = 0` -/

/-- Bound for the summed vertical line integrals at `Re(s) = -1 / 2` in the explicit formula. -/
theorem left_vertical_sum_norm_le {d ℓ : ℕ} (hd : d ≠ 0) (hd2 : 2 ≤ d) (hℓ : 4 ≤ ℓ)
    {C_LO x : ℝ} (hCLO : 0 < C_LO) (hx : 1 < x)
    (hld : ∀ (χ : RayClassCharacter (ratModulus d hd)) (t : ℝ),
      ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log ((NumberField.discr ℚ).natAbs * Ideal.absNorm
            (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) +
          (Module.finrank ℚ ℚ : ℝ) * Real.log (|t| + 3)))
    (c_a : RayClassGroup (ratModulus d hd)) :
    ‖∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) * (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
              rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
            bilatLaplace (linnikWeight ℓ)
              (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ)))‖ ≤
      3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ *
        x ^ (-(1 / 4 : ℝ)) := by
  have hlogd_ge : (1 / 2 : ℝ) ≤ Real.log (d : ℝ) := by
    linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) (Nat.ofNat_le_cast.mpr hd2)]
  have hlogx : 0 < Real.log x := Real.log_pos hx
  set K_int : ℝ := 5 * C_LO * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ *
    x ^ (-(1 / 4 : ℝ))
  have hsingle (χ : RayClassCharacter (ratModulus d hd)) :
      ‖∫ t : ℝ, (-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
          rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace (linnikWeight ℓ)
          (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖ ≤ K_int * Real.pi := by
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul K_int)
      (Eventually.of_forall fun t ↦ ?_)).trans_eq
        (by rw [integral_const_mul, integral_univ_inv_one_add_sq])
    rw [norm_mul]
    have h1 := hld χ t
    rw [NumberField.discr_rat, Int.natAbs_one, Nat.cast_one, one_mul,
      Module.finrank_self, Nat.cast_one, one_mul] at h1
    have hcond_le : Real.log (Ideal.absNorm
        (PrimitiveRayClassCharacter.of χ).conductor.finitePart : ℝ) ≤ Real.log (d : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr <| Nat.one_le_iff_ne_zero.mpr <|
        mt Ideal.absNorm_eq_zero_iff.mp
          (PrimitiveRayClassCharacter.of χ).conductor.finitePart_ne_zero)
        (Nat.cast_le.mpr (absNorm_conductor_of_le_ratModulus hd χ))
    have hld' : ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
        rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        5 * C_LO * Real.log (d : ℝ) * (1 + |t|) := by
      have hlogt : Real.log (|t| + 3) ≤ 2 * (1 + |t|) := by
        linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < |t| + 3), abs_nonneg t]
      have h5 : Real.log (d : ℝ) + 2 * (1 + |t|) ≤ 5 * Real.log (d : ℝ) * (1 + |t|) := by
        nlinarith [abs_nonneg t, hlogd_ge]
      calc _ ≤ C_LO * (Real.log (d : ℝ) + 2 * (1 + |t|)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add hcond_le hlogt) hCLO.le)
        _ ≤ C_LO * (5 * Real.log (d : ℝ) * (1 + |t|)) := mul_le_mul_of_nonneg_left h5 hCLO.le
        _ = 5 * C_LO * Real.log (d : ℝ) * (1 + |t|) := by ring
    have hs_ge : (1 + |t|) / 4 ≤ ‖(-1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
      have hre : (1 / 2 : ℝ) ≤ ‖(-1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
        have h := Complex.abs_re_le_norm ((-1 / 2 : ℂ) + (t : ℂ) * Complex.I)
        rw [show |((-1 / 2 : ℂ) + (t : ℂ) * Complex.I).re| = 1 / 2 by simp; norm_num] at h
        exact h
      have him : |t| ≤ ‖(-1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ := by
        simpa using Complex.abs_im_le_norm ((-1 / 2 : ℂ) + (t : ℂ) * Complex.I)
      linarith
    have hs_rpow : ‖(-1 / 2 : ℂ) + (t : ℂ) * Complex.I‖ ^ (-(ℓ : ℝ)) ≤
        (4 : ℝ) ^ ℓ * (1 + |t|) ^ (-4 : ℝ) :=
      (Real.rpow_le_rpow_of_nonpos (by positivity) hs_ge
        (neg_nonpos.mpr (Nat.cast_nonneg ℓ))).trans <|
        (show ((1 + |t|) / 4) ^ (-(ℓ : ℝ)) = (4 : ℝ) ^ ℓ * (1 + |t|) ^ (-(ℓ : ℝ)) by
          rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity),
            Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
            Real.rpow_natCast, mul_comm]).trans_le <|
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
            (by exact_mod_cast (by omega : -(ℓ : ℤ) ≤ -4))) (by positivity)
    have ht_decay : (1 + |t|) * (1 + |t|) ^ (-4 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
      have h1t_pos : 0 < 1 + |t| := by positivity
      have hprod : (1 + |t|) * (1 + |t|) ^ (-4 : ℝ) = (1 + |t|) ^ (-3 : ℝ) := by
        rw [show (-3 : ℝ) = 1 + (-4 : ℝ) by norm_num, Real.rpow_add h1t_pos, Real.rpow_one]
      have hinv : (1 + |t|) ^ (-2 : ℝ) ≤ (1 + t ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg h1t_pos.le, Real.rpow_natCast]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_abs t, abs_nonneg t])
      exact hprod.trans_le ((Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t])
        (by norm_num)).trans hinv)
    calc ‖-(deriv (rayClassHeckeL χ) (-1 / 2 + (t : ℂ) * Complex.I) /
            rayClassHeckeL χ (-1 / 2 + (t : ℂ) * Complex.I))‖ *
          ‖bilatLaplace (linnikWeight ℓ) (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))‖
        ≤ (5 * C_LO * Real.log (d : ℝ) * (1 + |t|)) *
            (x ^ (-(1 / 4 : ℝ)) * (4 * (ℓ : ℝ) / Real.log x) ^ ℓ *
              ((4 : ℝ) ^ ℓ * (1 + |t|) ^ (-4 : ℝ))) :=
          mul_le_mul hld'
            ((norm_bilatLaplace_linnikWeight_neg_half_le (ℓ := ℓ) (by omega) hx t).trans
              (mul_le_mul_of_nonneg_left hs_rpow (by positivity)))
            (norm_nonneg _) (by positivity)
      _ = K_int * ((1 + |t|) * (1 + |t|) ^ (-4 : ℝ)) := by
          dsimp only [K_int]
          rw [show (16 * (ℓ : ℝ) / Real.log x) ^ ℓ =
              (4 * (ℓ : ℝ) / Real.log x) ^ ℓ * (4 : ℝ) ^ ℓ by
            rw [← mul_pow]; congr 1; ring]; ring
      _ ≤ K_int * (1 + t ^ 2)⁻¹ := mul_le_mul_of_nonneg_left ht_decay (by positivity)
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  calc ‖∑ χ : RayClassCharacter (ratModulus d hd), _‖
      ≤ ∑ χ : RayClassCharacter (ratModulus d hd), _ := norm_sum_le _ _
    _ ≤ ∑ _χ : RayClassCharacter (ratModulus d hd), (2 * Real.pi)⁻¹ * (K_int * Real.pi) :=
        Finset.sum_le_sum fun χ _ ↦ by
          rw [norm_mul, norm_character_inv_apply, one_mul, norm_mul, norm_inv,
            Complex.norm_real, Real.norm_of_nonneg hpi_pos.le]
          exact mul_le_mul_of_nonneg_left (hsingle χ) (inv_nonneg.mpr hpi_pos.le)
    _ = (Fintype.card (RayClassCharacter (ratModulus d hd)) : ℝ) * (K_int / 2) := by
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; congr 1
        field_simp [Real.pi_ne_zero]
    _ ≤ (d : ℝ) * (K_int / 2) := by
        rw [card_rayClassCharacter_ratModulus hd]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.totient_le d)) (by positivity)
    _ ≤ 3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ *
          x ^ (-(1 / 4 : ℝ)) := by
        dsimp only [K_int]; linarith [show 0 ≤ C_LO * (d : ℝ) * Real.log (d : ℝ) *
          (16 * (ℓ : ℝ) / Real.log x) ^ ℓ * x ^ (-(1 / 4 : ℝ)) by positivity]

/-- Bound for the summed `s = 0` zero-order contributions in the explicit formula. -/
theorem origin_sum_norm_le {d ℓ : ℕ} (hd : d ≠ 0) (hℓ : 1 ≤ ℓ)
    (hord0 : ∀ χ : RayClassCharacter (ratModulus d hd),
      analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ Module.finrank ℚ ℚ)
    (c_a : RayClassGroup (ratModulus d hd)) :
    ‖∑ χ : RayClassCharacter (ratModulus d hd),
        (((χ c_a)⁻¹ : ℂˣ) : ℂ) *
          ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) *
            bilatLaplace (linnikWeight ℓ) 0)‖ ≤ (d : ℝ) := by
  calc ‖∑ χ : RayClassCharacter (ratModulus d hd), _‖
      ≤ ∑ χ : RayClassCharacter (ratModulus d hd),
          ‖(((χ c_a)⁻¹ : ℂˣ) : ℂ) *
            ((analyticOrderNatAt (rayClassHeckeL χ) 0 : ℂ) * bilatLaplace (linnikWeight ℓ) 0)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _χ : RayClassCharacter (ratModulus d hd), (1 : ℝ) := Finset.sum_le_sum fun χ _ ↦ by
        rw [bilatLaplace_linnikWeight_zero hℓ, mul_one, norm_mul, norm_character_inv_apply,
          one_mul, Complex.norm_natCast]
        exact_mod_cast (by simpa using hord0 χ : analyticOrderNatAt (rayClassHeckeL χ) 0 ≤ 1)
    _ ≤ (d : ℝ) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
          card_rayClassCharacter_ratModulus hd]
        exact Nat.cast_le.mpr (Nat.totient_le d)

/-- Power-saving comparison of the prime-power LHS, origin, and left vertical-line bounds against
`d ^ (-1/2 - 2) * W_ℓ(-log x)`. -/
theorem lhs_origin_left_power_saving {d ℓ : ℕ} (hℓ4 : 4 ≤ ℓ)
    {C_LO L : ℝ} (hCLO : 0 < C_LO) (hL_ℓ : 2 * (ℓ : ℝ) + 10 ≤ L) (hd_real4 : (4 : ℝ) ≤ (d : ℝ))
    (hx_ge : Real.exp (2 * (ℓ : ℝ)) ≤ (d : ℝ) ^ L) :
    let x : ℝ := (d : ℝ) ^ L
    let α : ℝ := 1 / (4 * ((ℓ : ℝ) + 2))
    let F : ℝ := (bilatLaplace (linnikWeight ℓ) (-(Real.log x : ℂ))).re
    4 * (ℓ : ℝ) * (d : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x ≤
        (4 * (ℓ : ℝ) * (ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ (ℓ + 1) * α⁻¹ ^ (ℓ + 1)) *
          (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * F ∧
      (d : ℝ) ≤
        ((ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ) * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * F ∧
      3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ *
          x ^ (-(1 / 4 : ℝ)) ≤
        (3 * C_LO * (16 * (ℓ : ℝ)) ^ ℓ * (ℓ : ℝ) ^ (-((ℓ : ℝ))) * α⁻¹) *
          (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * F := by
  intro x α F
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : (0 : ℝ) < (d : ℝ) := by linarith
  have hL_gt1 : 1 < L := by linarith
  have hx1 : 1 < x := Real.one_lt_rpow (by linarith) (by linarith)
  have hx_pos : 0 < x := by linarith
  have hlogx : 0 < Real.log x := Real.log_pos hx1
  have hα_pos : 0 < α := by dsimp only [α]; positivity
  have hα_sum : α * ((ℓ : ℝ) + 1) ≤ 1 / 4 := by dsimp only [α]; field_simp; linarith
  have hF_pos : 0 < F := bilatLaplace_linnikWeight_neg_log_re_pos (by omega) hx1
  have hF_ge : ((ℓ : ℝ) / Real.log x) ^ ℓ * x ≤ F :=
    bilatLaplace_linnikWeight_neg_log_re_ge (ℓ := ℓ) (by omega) hx_ge
  have hlogd_bd : Real.log (d : ℝ) ≤ α⁻¹ * (d : ℝ) ^ α :=
    (Real.log_le_rpow_div (by positivity) hα_pos).trans_eq (div_eq_inv_mul _ _)
  have hlogx_bd : Real.log x ≤ L * α⁻¹ * (d : ℝ) ^ α := by
    rw [show Real.log x = L * Real.log (d : ℝ) from Real.log_rpow hd_pos L]; nlinarith [hlogd_bd]
  have hlogx_pow : (Real.log x) ^ ℓ ≤ (L * α⁻¹) ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α) := by
    calc (Real.log x) ^ ℓ ≤ (L * α⁻¹ * (d : ℝ) ^ α) ^ ℓ := pow_le_pow_left₀ hlogx.le hlogx_bd ℓ
      _ = (L * α⁻¹) ^ ℓ * ((d : ℝ) ^ α) ^ ℓ := by rw [mul_pow]
      _ = (L * α⁻¹) ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α) := by
          rw [← Real.rpow_natCast ((d : ℝ) ^ α) ℓ, ← Real.rpow_mul hd_pos.le, mul_comm α]
  have hinv_F : (d : ℝ) ^ L ≤ (ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ *
      (d : ℝ) ^ ((ℓ : ℝ) * α) * F := by
    have hpow : (Real.log x / (ℓ : ℝ)) ^ ℓ ≤ (ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ *
        (d : ℝ) ^ ((ℓ : ℝ) * α) := by
      have hℓinv : ((ℓ : ℝ) ^ ℓ)⁻¹ = (ℓ : ℝ) ^ (-((ℓ : ℝ))) := by
        rw [Real.rpow_neg hℓ_pos.le, Real.rpow_natCast]
      calc (Real.log x / (ℓ : ℝ)) ^ ℓ
          = (ℓ : ℝ) ^ (-((ℓ : ℝ))) * (Real.log x) ^ ℓ := by
            rw [div_pow, div_eq_mul_inv, hℓinv, mul_comm]
        _ ≤ (ℓ : ℝ) ^ (-((ℓ : ℝ))) * ((L * α⁻¹) ^ ℓ * (d : ℝ) ^ ((ℓ : ℝ) * α)) :=
            mul_le_mul_of_nonneg_left hlogx_pow (by positivity)
        _ = _ := by rw [mul_pow]; ring
    calc (d : ℝ) ^ L = x := rfl
      _ ≤ (Real.log x / (ℓ : ℝ)) ^ ℓ * F := by
          have := mul_le_mul_of_nonneg_left hF_ge (by positivity : 0 ≤ (Real.log x / (ℓ : ℝ)) ^ ℓ)
          rwa [← mul_assoc, ← mul_pow, show (Real.log x / (ℓ : ℝ)) * ((ℓ : ℝ) / Real.log x) = 1 by
            field_simp [hlogx.ne', hℓ_pos.ne'], one_pow, one_mul] at this
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow hF_pos.le
  have hpow_cmp (e1 e2 : ℝ) (he : e1 + e2 ≤ -(1 / 2 : ℝ) - 2 + L) :
      (d : ℝ) ^ e1 * (d : ℝ) ^ e2 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * (d : ℝ) ^ L := by
    rw [← Real.rpow_add hd_pos]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) he).trans_eq (Real.rpow_add hd_pos _ _)
  refine ⟨?_, ?_, ?_⟩
  · have hpow_d : (d : ℝ) * x ^ (1 / 2 : ℝ) * (d : ℝ) ^ α * (d : ℝ) ^ ((ℓ : ℝ) * α) ≤
        (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * (d : ℝ) ^ L := by
      have hx12 : (d : ℝ) * x ^ (1 / 2 : ℝ) * (d : ℝ) ^ α = (d : ℝ) ^ (1 + L / 2 + α) := by
        rw [show x ^ (1 / 2 : ℝ) = (d : ℝ) ^ (L / 2) by
          dsimp only [x]; rw [← Real.rpow_mul hd_pos.le]; ring_nf]
        rw [← Real.rpow_one_add' hd_pos.le (by positivity : 1 + L / 2 ≠ 0), ← Real.rpow_add hd_pos]
      rw [hx12]; exact hpow_cmp (1 + L / 2 + α) ((ℓ : ℝ) * α) (by linarith)
    calc 4 * (ℓ : ℝ) * (d : ℝ) * x ^ (1 / 2 : ℝ) * Real.log x
        ≤ 4 * (ℓ : ℝ) * (d : ℝ) * x ^ (1 / 2 : ℝ) * (L * α⁻¹ * (d : ℝ) ^ α) :=
          mul_le_mul_of_nonneg_left hlogx_bd (by positivity)
      _ = 4 * (ℓ : ℝ) * L * α⁻¹ * ((d : ℝ) * x ^ (1 / 2 : ℝ) * (d : ℝ) ^ α) := by ring
      _ ≤ 4 * (ℓ : ℝ) * L * α⁻¹ *
            (((d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * (d : ℝ) ^ L) * ((d : ℝ) ^ ((ℓ : ℝ) * α))⁻¹) :=
          mul_le_mul_of_nonneg_left
            ((le_mul_inv_iff₀ (Real.rpow_pos_of_pos hd_pos _)).mpr hpow_d) (by positivity)
      _ ≤ 4 * (ℓ : ℝ) * L * α⁻¹ * ((d : ℝ) ^ (-(1 / 2 : ℝ) - 2) *
            ((ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ * F)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity); rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_inv_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)).mpr (hinv_F.trans_eq (by ring)))
            (by positivity)
      _ = _ := by rw [pow_succ, pow_succ]; ring
  · have hpow_d : (d : ℝ) * (d : ℝ) ^ ((ℓ : ℝ) * α) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * (d : ℝ) ^ L :=
      (hpow_cmp 1 ((ℓ : ℝ) * α) (by linarith)).trans_eq' (by rw [Real.rpow_one])
    calc (d : ℝ) ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * (d : ℝ) ^ L * ((d : ℝ) ^ ((ℓ : ℝ) * α))⁻¹ :=
          (le_mul_inv_iff₀ (Real.rpow_pos_of_pos hd_pos _)).mpr hpow_d
      _ ≤ (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) * ((ℓ : ℝ) ^ (-((ℓ : ℝ))) * L ^ ℓ * α⁻¹ ^ ℓ * F) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left
            ((mul_inv_le_iff₀ (Real.rpow_pos_of_pos hd_pos _)).mpr (hinv_F.trans_eq (by ring)))
            (by positivity)
      _ = _ := by ring
  · have hdiv_F : (16 * (ℓ : ℝ) / Real.log x) ^ ℓ * x ^ (-(1 / 4 : ℝ)) ≤
        (16 : ℝ) ^ ℓ * x ^ (-(5 / 4 : ℝ)) * F := by
      have h1 : (16 * (ℓ : ℝ) / Real.log x) ^ ℓ = (16 : ℝ) ^ ℓ * ((ℓ : ℝ) / Real.log x) ^ ℓ := by
        rw [← mul_pow]; congr 1; ring
      have hx54 : x ^ (-(1 / 4 : ℝ)) = x ^ (-(5 / 4 : ℝ)) * x := by
        rw [← Real.rpow_add_one hx_pos.ne']; congr 1; norm_num
      calc (16 * (ℓ : ℝ) / Real.log x) ^ ℓ * x ^ (-(1 / 4 : ℝ))
          = (16 : ℝ) ^ ℓ * x ^ (-(5 / 4 : ℝ)) * (((ℓ : ℝ) / Real.log x) ^ ℓ * x) := by
            rw [h1, hx54]; ring
        _ ≤ (16 : ℝ) ^ ℓ * x ^ (-(5 / 4 : ℝ)) * F := by gcongr
    have hdx54 : (d : ℝ) * Real.log (d : ℝ) * x ^ (-(5 / 4 : ℝ)) ≤
        α⁻¹ * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) := by
      have h54 : x ^ (-(5 / 4 : ℝ)) = (d : ℝ) ^ (-(5 / 4 : ℝ) * L) := by
        dsimp only [x]; rw [← Real.rpow_mul hd_pos.le, mul_comm]
      have hα_le : α ≤ 1 / 4 := by nlinarith [hα_pos, hα_sum, hℓ_pos]
      calc (d : ℝ) * Real.log (d : ℝ) * x ^ (-(5 / 4 : ℝ))
          ≤ (d : ℝ) * (α⁻¹ * (d : ℝ) ^ α) * x ^ (-(5 / 4 : ℝ)) := by gcongr
        _ = α⁻¹ * ((d : ℝ) * (d : ℝ) ^ α * (d : ℝ) ^ (-(5 / 4 : ℝ) * L)) := by rw [h54]; ring
        _ = α⁻¹ * (d : ℝ) ^ (1 + α + -(5 / 4 : ℝ) * L) := by
            rw [← Real.rpow_one_add' hd_pos.le (by positivity : 1 + α ≠ 0), ← Real.rpow_add hd_pos]
        _ ≤ α⁻¹ * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)) (by positivity)
    calc 3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * (16 * (ℓ : ℝ) / Real.log x) ^ ℓ *
            x ^ (-(1 / 4 : ℝ))
        = 3 * C_LO * (d : ℝ) * Real.log (d : ℝ) *
            ((16 * (ℓ : ℝ) / Real.log x) ^ ℓ * x ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ 3 * C_LO * (d : ℝ) * Real.log (d : ℝ) * ((16 : ℝ) ^ ℓ * x ^ (-(5 / 4 : ℝ)) * F) := by
          gcongr
      _ = 3 * C_LO * (16 : ℝ) ^ ℓ * ((d : ℝ) * Real.log (d : ℝ) * x ^ (-(5 / 4 : ℝ))) * F := by
          ring
      _ ≤ 3 * C_LO * (16 : ℝ) ^ ℓ * (α⁻¹ * (d : ℝ) ^ (-(1 / 2 : ℝ) - 2)) * F := by gcongr
      _ ≤ _ := by
          have h16eq : (16 : ℝ) ^ ℓ = (16 * (ℓ : ℝ)) ^ ℓ * (ℓ : ℝ) ^ (-((ℓ : ℝ))) := by
            rw [mul_pow, Real.rpow_neg hℓ_pos.le, Real.rpow_natCast, mul_assoc,
              mul_inv_cancel₀ (pow_ne_zero ℓ hℓ_pos.ne'), mul_one]
          rw [h16eq]; ring_nf; exact le_rfl

end TauCeti.LFunctions
