module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.NumberTheory.ModularForms.Newforms.Newform

import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.RingHoms
import PaperLib.NumberTheory.ModularForms.DimensionTrace.AtkinLehnerLi
import PaperLib.NumberTheory.ModularForms.HilbertCuspRat
import PaperLib.NumberTheory.ModularityLifting.EllipticModularity.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Nebentypus.Prime.Basic
import TauCeti.NumberTheory.ModularForms.HeckeSlash.Prime
import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Classification
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.Vanishing
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Basic
import TauCeti.NumberTheory.ModularForms.Newforms.StrongMultiplicityOne.Nebentypus

/-!
# Classical-to-Hilbert Newform Bridge over $\mathbb{Q}$

Building on `PaperLib.NumberTheory.ModularForms.HilbertCuspRat`, this module constructs a
weight-two Hilbert newform over $\mathbb{Q}$ from any classical weight-two trivial-nebentypus
newform matching the $L$-series of an elliptic curve $E/\mathbb{Q}$ at its algorithmic conductor,
and deduces Hilbert modularity over $\mathbb{Q}$. All declarations are proved unconditionally under
standard Lean axioms.

## Main declarations

- `PaperLib.HilbertModular.hilbertNewformOfClassical`
- `PaperLib.HilbertModular.isHilbertModular_rat_of_newform_at_conductor`

## References

- G. Shimura, "The special values of the zeta functions associated with Hilbert modular forms",
  *Duke Math. J.* **45** (1978), 637–679.
- A. O. L. Atkin and J. Lehner, "Hecke operators on $\Gamma_0(m)$", *Math. Ann.* **185** (1970),
  134–160.
- W.-C. W. Li, "Newforms and functional equations", *Math. Ann.* **212** (1975), 285–315.
- F. Diamond and J. Shurman, *A First Course in Modular Forms*, Springer, 2005.
-/

public section

open scoped NumberField nonZeroDivisors MatrixGroups ModularForm
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup UpperHalfPlane

namespace PaperLib.HilbertModular

/-! ### Classical-to-Hilbert Newform Bridge over $\mathbb{Q}$ -/

private lemma span_nat_dvd_span_nat_iff (a b : ℕ) :
    Ideal.span {(a : 𝓞 ℚ)} ∣ Ideal.span {(b : 𝓞 ℚ)} ↔ a ∣ b := by
  rw [Ideal.span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨fun ⟨r, hr⟩ ↦ Int.ofNat_dvd.mp ⟨Rat.ringOfIntegersEquiv r, by
      simpa [map_mul, map_natCast] using congrArg Rat.ringOfIntegersEquiv hr⟩,
    fun ⟨k, hk⟩ ↦ ⟨(k : 𝓞 ℚ), by exact_mod_cast hk⟩⟩


private lemma heightOneSpectrum_rat_asIdeal_eq_span
    (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    q.asIdeal = Ideal.span {((Rat.HeightOneSpectrum.primesEquiv q : ℕ) : 𝓞 ℚ)} := by
  have hspan := Rat.HeightOneSpectrum.span_natGenerator q
  let e : 𝓞 ℚ ≃+* ℤ := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  have hback : q.asIdeal = (Ideal.map e.toRingHom q.asIdeal).map e.symm.toRingHom := by
    rw [Ideal.map_map]; convert (Ideal.map_id _).symm; ext x; simp
  have hspan' : Ideal.span {(Rat.HeightOneSpectrum.natGenerator q : ℤ)} =
      Ideal.map e.toRingHom q.asIdeal := hspan
  rw [hback, ← hspan', Ideal.map_span, Set.image_singleton]
  change Ideal.span {e.symm (Rat.HeightOneSpectrum.natGenerator q : ℤ)} =
    Ideal.span {(Rat.HeightOneSpectrum.natGenerator q : 𝓞 ℚ)}
  simp


private lemma not_dvd_rat_ideal_iff (N : ℕ) (q : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    ¬ q.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} ↔
      ((Rat.HeightOneSpectrum.primesEquiv q : ℕ)).Coprime N := by
  rw [heightOneSpectrum_rat_asIdeal_eq_span q, span_nat_dvd_span_nat_iff,
    (Rat.HeightOneSpectrum.primesEquiv q).prop.coprime_iff_not_dvd]


private lemma ideal_rat_eq_span_nat (I : Ideal (𝓞 ℚ)) (hI : I ≠ ⊥) :
    ∃ M : ℕ, 0 < M ∧ I = Ideal.span {(M : 𝓞 ℚ)} := by
  let J : Ideal ℤ := I.map Rat.ringOfIntegersEquiv.toRingHom
  obtain ⟨k, hk⟩ := IsPrincipalIdealRing.principal J
  have hk_ne : k ≠ 0 := fun h0 ↦ hI ((Ideal.map_eq_bot_iff_of_injective
    Rat.ringOfIntegersEquiv.injective).mp
      (by change J = ⊥; rw [hk, h0, Ideal.span_singleton_eq_bot]))
  refine ⟨k.natAbs, Int.natAbs_pos.mpr hk_ne, ?_⟩
  have hJ' : J = Ideal.span {((k.natAbs : ℕ) : ℤ)} := by
    rw [hk, Ideal.span_singleton_eq_span_singleton]; exact Int.associated_natAbs k
  have hback : I = J.map Rat.ringOfIntegersEquiv.symm.toRingHom := by
    dsimp [J]; rw [Ideal.map_map]; convert (Ideal.map_id I).symm; ext x; simp
  rw [hback, hJ', Ideal.map_span, Set.image_singleton]; congr 1; ext x; simp


private lemma algorithmicOggExponent_eq_of_ringEquiv
    {R₁ R₂ : Type*} [CommRing R₁] [IsDomain R₁] [IsDiscreteValuationRing R₁]
    [CommRing R₂] [IsDomain R₂] [IsDiscreteValuationRing R₂]
    [Algebra R₁ ℚ] [IsFractionRing R₁ ℚ] [PerfectField (IsLocalRing.ResidueField R₁)]
    [Algebra R₂ ℚ] [IsFractionRing R₂ ℚ] [PerfectField (IsLocalRing.ResidueField R₂)]
    (e : R₁ ≃+* R₂) (he : ∀ x : R₁, algebraMap R₂ ℚ (e x) = algebraMap R₁ ℚ x)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.algorithmicOggExponent R₁ = E.algorithmicOggExponent R₂ := by
  obtain ⟨W', D, ϖ, hmin₁, hD, hϖ, hterm₁⟩ :=
    WeierstrassCurve.exists_isTateTerminal_reductionSymbol R₁ E
  have : (W'.baseChange ℚ).IsMinimal R₁ := hmin₁
  have hbc : (W'.map e.toRingHom).baseChange ℚ = W'.baseChange ℚ := by
    rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]; congr 1; ext x; exact he x
  have hdvd_iff : ∀ (n : ℕ) (x : R₁), e ϖ ^ n ∣ e x ↔ ϖ ^ n ∣ x := fun n x ↦ by
    rw [← map_pow]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨e.symm y, e.injective (by simpa [map_mul] using hy)⟩,
      fun ⟨y, hy⟩ ↦ ⟨e y, by rw [hy, map_mul]⟩⟩
  have hterm₂ : (W'.map e.toRingHom).IsTateTerminal (e ϖ) (E.reductionSymbol R₁) :=
    (WeierstrassCurve.isTateTerminal_map_iff e.toRingHom hdvd_iff).mpr hterm₁
  have hϖ₂ : Irreducible (e ϖ) := MulEquiv.irreducible_iff e.toMulEquiv |>.mpr hϖ
  have hsym : E.reductionSymbol R₂ = E.reductionSymbol R₁ :=
    WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal D (hD.trans hbc.symm) hϖ₂ hterm₂
  have hΔ_ne : (W'.map e.toRingHom).Δ ≠ 0 := fun h0 ↦ by
    have hE : (D • E).Δ ≠ 0 := ((WeierstrassCurve.isElliptic_iff _).mp inferInstance).ne_zero
    have hbc0 : ((W'.map e.toRingHom).baseChange ℚ).Δ = 0 := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_Δ, h0, map_zero]
    rw [hbc, ← hD] at hbc0; exact hE hbc0
  have : ((W'.map e.toRingHom).baseChange ℚ).IsMinimal R₂ :=
    (WeierstrassCurve.isMinimal_baseChange_iff_exists_isTateTerminal hϖ₂ hΔ_ne).mpr
      ⟨1, E.reductionSymbol R₁, by simpa using hterm₂⟩
  have hval₁ := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
    R₁ E D hD
  have hval₂ := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
    R₂ E D (hD.trans hbc.symm)
  have hne : W'.Δ ≠ 0 := fun h0 ↦ hΔ_ne (by rw [WeierstrassCurve.map_Δ, h0, map_zero])
  obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.associated_pow_irreducible hne hϖ
  have haddVal : IsDiscreteValuationRing.addVal R₂ (W'.map e.toRingHom).Δ =
      IsDiscreteValuationRing.addVal R₁ W'.Δ := by
    rw [WeierstrassCurve.map_Δ]
    have h1 : W'.Δ = (u⁻¹ : R₁ˣ) * ϖ ^ n := by
      have hu' : W'.Δ * (u : R₁) = ϖ ^ n := hu
      calc W'.Δ = W'.Δ * ((u : R₁) * (u⁻¹ : R₁ˣ)) := by simp
        _ = (W'.Δ * (u : R₁)) * (u⁻¹ : R₁ˣ) := by ring
        _ = (u⁻¹ : R₁ˣ) * ϖ ^ n := by rw [hu', mul_comm]
    have h2 : e.toRingHom W'.Δ = (Units.map e.toMonoidHom u⁻¹ : R₂ˣ) * (e ϖ) ^ n := by
      change e W'.Δ = e (u⁻¹ : R₁ˣ) * (e ϖ) ^ n; rw [h1, map_mul, map_pow]
    rw [IsDiscreteValuationRing.addVal_def W'.Δ u⁻¹ hϖ n h1,
      IsDiscreteValuationRing.addVal_def (e.toRingHom W'.Δ) (Units.map e.toMonoidHom u⁻¹) hϖ₂ n h2]
  have hval_eq :
      E.localMinimalDiscriminantValuation R₁ = E.localMinimalDiscriminantValuation R₂ := by
    have : ((E.localMinimalDiscriminantValuation R₁ : ℕ) : ℕ∞) =
        ((E.localMinimalDiscriminantValuation R₂ : ℕ) : ℕ∞) := by rw [hval₁, hval₂, haddVal]
    exact_mod_cast this
  have hcast : (E.algorithmicOggExponent R₁ : ℤ) = (E.algorithmicOggExponent R₂ : ℤ) := by
    rw [WeierstrassCurve.natCast_algorithmicOggExponent,
      WeierstrassCurve.natCast_algorithmicOggExponent, hsym, hval_eq]
  exact_mod_cast hcast

private lemma algorithmicConductor_rat_eq_span (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.algorithmicConductor (𝓞 ℚ) =
      Ideal.span {(Ideal.absNorm (E.algorithmicConductor ℤ) : 𝓞 ℚ)} := by
  classical
  let N := Ideal.absNorm (E.algorithmicConductor ℤ)
  have hN_ne : N ≠ 0 := (Ideal.absNorm_eq_zero_iff.not).mpr (E.algorithmicConductor_ne_bot ℤ)
  have h1_ne := E.algorithmicConductor_ne_bot (𝓞 ℚ)
  have h2_ne : Ideal.span {(N : 𝓞 ℚ)} ≠ ⊥ := fun h0 ↦ hN_ne (by
    have h := congrArg Rat.ringOfIntegersEquiv (Ideal.span_singleton_eq_bot.mp h0)
    simp only [map_natCast, map_zero] at h; exact_mod_cast h)
  apply associated_iff_eq.mp
  rw [← Associates.mk_eq_mk_iff_associated]
  refine Associates.eq_of_eq_counts (Associates.mk_ne_zero.mpr h1_ne)
    (Associates.mk_ne_zero.mpr h2_ne) fun P hP ↦ ?_
  obtain ⟨I, rfl⟩ := Associates.mk_surjective P
  have hI_prime : Prime I :=
    Associates.prime_mk.mp (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP)
  let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
    ⟨I, Ideal.isPrime_of_prime hI_prime, Associates.mk_ne_zero.mp hP.ne_zero⟩
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have hp : (p : ℕ).Prime := p.prop
  let w : IsDedekindDomain.HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero) |>.mpr
      (Nat.prime_iff_prime_int.mp hp), by simp [hp.ne_zero]⟩
  have : v.asIdeal.IsPrime := v.isPrime
  have : w.asIdeal.IsPrime := w.isPrime
  have : IsDiscreteValuationRing (Localization.AtPrime v.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain (𝓞 ℚ) v.ne_bot _
  have : IsDiscreteValuationRing (Localization.AtPrime w.asIdeal) :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain ℤ w.ne_bot _
  have hv_span := heightOneSpectrum_rat_asIdeal_eq_span v
  have hmap_prime : v.asIdeal.map Rat.ringOfIntegersEquiv.toRingHom = w.asIdeal := by
    rw [hv_span, Ideal.map_span, Set.image_singleton]
    change Ideal.span {(Rat.ringOfIntegersEquiv ((p : ℕ) : 𝓞 ℚ))} = Ideal.span {(p : ℤ)}
    simp
  have hprime_map : v.asIdeal.primeCompl.map Rat.ringOfIntegersEquiv.toMonoidHom =
      w.asIdeal.primeCompl := by
    ext x
    change (∃ y, y ∉ v.asIdeal ∧ Rat.ringOfIntegersEquiv y = x) ↔ x ∉ w.asIdeal
    refine ⟨fun ⟨y, hy, hyx⟩ hmem ↦ hy ?_, fun hx ↦ ⟨Rat.ringOfIntegersEquiv.symm x, fun hy ↦
      hx (by rw [← hmap_prime]; simpa using
        Ideal.mem_map_of_mem Rat.ringOfIntegersEquiv.toRingHom hy),
      Rat.ringOfIntegersEquiv.apply_symm_apply x⟩⟩
    rw [← hmap_prime, ← hyx] at hmem
    exact ((Ideal.mem_map_iff_of_surjective _ Rat.ringOfIntegersEquiv.surjective).mp hmem).elim
      fun z ⟨hz, hzy⟩ ↦ (Rat.ringOfIntegersEquiv.injective hzy) ▸ hz
  let eLoc : Localization.AtPrime v.asIdeal ≃+* Localization.AtPrime w.asIdeal :=
    IsLocalization.ringEquivOfRingEquiv _ _ Rat.ringOfIntegersEquiv hprime_map
  have heLoc : ∀ x : Localization.AtPrime v.asIdeal,
      algebraMap (Localization.AtPrime w.asIdeal) ℚ (eLoc x) =
        algebraMap (Localization.AtPrime v.asIdeal) ℚ x := by
    have hhom : (algebraMap (Localization.AtPrime w.asIdeal) ℚ).comp eLoc.toRingHom =
        algebraMap (Localization.AtPrime v.asIdeal) ℚ := by
      apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
      have h : ((algebraMap (Localization.AtPrime w.asIdeal) ℚ).comp eLoc.toRingHom |>.comp
          (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal))).comp
          Rat.ringOfIntegersEquiv.symm.toRingHom =
          ((algebraMap (Localization.AtPrime v.asIdeal) ℚ).comp
          (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal))).comp
          Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
      exact RingHom.ext fun x ↦ by
        have hx := RingHom.congr_fun h (Rat.ringOfIntegersEquiv x)
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply] at hx; exact hx
    exact RingHom.congr_fun hhom
  have hogg := algorithmicOggExponent_eq_of_ringEquiv eLoc heLoc E
  have hlhs : (Associates.mk I).count (Associates.mk (E.algorithmicConductor (𝓞 ℚ))).factors =
      E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) := by
    simpa [v] using WeierstrassCurve.count_algorithmicConductor (𝓞 ℚ) E v
  have hle_iff : ∀ k : ℕ, k ≤ (Associates.mk I).count
      (Associates.mk (Ideal.span {(N : 𝓞 ℚ)})).factors ↔ (p : ℕ) ^ k ∣ N := fun k ↦ by
    rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero.mpr h2_ne) hP]
    change Associates.mk I ^ k ∣ Associates.mk (Ideal.span {(N : 𝓞 ℚ)}) ↔ (p : ℕ) ^ k ∣ N
    rw [← Associates.mk_pow, Associates.mk_dvd_mk]
    change v.asIdeal ^ k ∣ Ideal.span {(N : 𝓞 ℚ)} ↔ (p : ℕ) ^ k ∣ N
    rw [hv_span, Ideal.span_singleton_pow,
      show ((p : ℕ) : 𝓞 ℚ) ^ k = (((p : ℕ) ^ k : ℕ) : 𝓞 ℚ) by push_cast; rfl,
      span_nat_dvd_span_nat_iff]
  have hrhs : (Associates.mk I).count (Associates.mk (Ideal.span {(N : 𝓞 ℚ)})).factors =
      E.algorithmicOggExponent (Localization.AtPrime w.asIdeal) :=
    le_antisymm
      ((WeierstrassCurve.pow_dvd_absNorm_algorithmicConductor_iff (E := E) (p := p) (v := w)
        rfl _).mp ((hle_iff _).mp le_rfl))
      ((hle_iff _).mpr ((WeierstrassCurve.pow_dvd_absNorm_algorithmicConductor_iff
        (E := E) (p := p) (v := w) rfl _).mpr le_rfl))
  exact hlhs.trans (hogg.trans hrhs.symm)

private lemma natCard_residueField_adicCompletionIntegers_eq
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have : Fact (q : ℕ).Prime := ⟨q.prop⟩
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod q :=
    (IsLocalRing.ResidueField.mapEquiv
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
      PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

private lemma finsetProd_apply_one_and_prime {ι : Type*} (s : Finset ι)
    (g : ι → ArithmeticFunction ℤ) (hg1 : ∀ i, g i 1 = 1) {q : ℕ} (hq : q.Prime) :
    (∏ i ∈ s, g i) 1 = 1 ∧ (∏ i ∈ s, g i) q = ∑ i ∈ s, g i q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ArithmeticFunction.one_apply_ne hq.ne_one]
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact ⟨by rw [ArithmeticFunction.mul_apply, Nat.divisorsAntidiagonal_one, Finset.sum_singleton,
        hg1 a, ih.1, mul_one],
      by rw [ArithmeticFunction.mul_apply,
        Nat.sum_divisorsAntidiagonal (f := fun d e ↦ g a d * (∏ i ∈ t, g i) e), hq.divisors,
        Finset.sum_pair hq.ne_one.symm, Nat.div_one, Nat.div_self hq.pos, hg1 a, ih.1, one_mul,
        mul_one, ih.2, add_comm]⟩

private lemma coeff_one_localPowerSeries_eq_frobeniusTrace (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [Finite (IsLocalRing.ResidueField R)]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) :
    (W.localPowerSeries R).coeff 1 = ((W.minimal R).reduction R).frobeniusTrace := by
  have h0 : (W.localPolynomial R).coeff 0 = 1 := by
    by_cases h : (W.minimal R).HasGoodReduction R
    · rw [W.localPolynomial_eq_of_hasGoodReduction R h]; simp
    · rw [W.localPolynomial_eq_of_not_hasGoodReduction R h]; simp
  have h1 : (W.localPolynomial R).coeff 1 = -((W.minimal R).reduction R).frobeniusTrace := by
    by_cases h : (W.minimal R).HasGoodReduction R
    · rw [W.localPolynomial_eq_of_hasGoodReduction R h]; simp [Polynomial.coeff_one]
    · rw [W.localPolynomial_eq_of_not_hasGoodReduction R h]; simp [Polynomial.coeff_one]
  have hmul : (W.localPolynomial R : PowerSeries ℤ) * W.localPowerSeries R = 1 :=
    PowerSeries.mul_invOfUnit (W.localPolynomial R : PowerSeries ℤ) 1
      (by rw [Polynomial.constantCoeff_coe]; exact h0)
  have hc1 := congrArg (PowerSeries.coeff 1) hmul
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton, PowerSeries.coeff_one, ite_eq_right one_ne_zero] at hc1
  simp only [PowerSeries.coeff_zero_eq_constantCoeff, h0, one_mul,
    WeierstrassCurve.constantCoeff_localPowerSeries, mul_one, Polynomial.coeff_coe, h1] at hc1
  linarith

private lemma isUnit_adicCompletionIntegers_iff
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (x : v.adicCompletionIntegers ℚ) :
    IsUnit x ↔ Valued.v (x : v.adicCompletion ℚ) = 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    have hx : Valued.v (u.val : v.adicCompletion ℚ) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ v).mp u.val.property
    have hy : Valued.v ((u⁻¹ : _).val : v.adicCompletion ℚ) ≤ 1 :=
      (IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers (𝓞 ℚ) ℚ v).mp
        (u⁻¹ : _).val.property
    have hmul : Valued.v (u.val : v.adicCompletion ℚ) *
        Valued.v ((u⁻¹ : _).val : v.adicCompletion ℚ) = 1 := by
      rw [← map_mul]; change Valued.v ((u * u⁻¹ : _).val : v.adicCompletion ℚ) = 1
      rw [mul_inv_cancel]; exact map_one _
    exact le_antisymm hx (by
      by_contra hlt; push Not at hlt
      have h1 : (1 : WithZero (Multiplicative ℤ)) < 1 := calc
        (1 : WithZero (Multiplicative ℤ)) = Valued.v (u.val : v.adicCompletion ℚ) *
            Valued.v ((u⁻¹ : _).val : v.adicCompletion ℚ) := hmul.symm
        _ ≤ Valued.v (u.val : v.adicCompletion ℚ) * 1 := mul_le_mul_of_nonneg_left hy zero_le
        _ < 1 := by simpa using hlt
      exact lt_irrefl _ h1)
  · intro hv1
    have hx0 : (x : v.adicCompletion ℚ) ≠ 0 := fun h0 ↦ by
      rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hinv_mem : (x : v.adicCompletion ℚ)⁻¹ ∈ v.adicCompletionIntegers ℚ := by
      rw [IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers, map_inv₀, hv1, inv_one]
    exact isUnit_iff_exists_inv.mpr ⟨⟨(x : v.adicCompletion ℚ)⁻¹, hinv_mem⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩

private lemma lFunction_primesEquiv_eq_frobeniusTrace_localization (E : WeierstrassCurve ℚ)
    [E.IsElliptic] (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) =
      ((E.minimal (Localization.AtPrime v.asIdeal)).reduction
        (Localization.AtPrime v.asIdeal)).frobeniusTrace := by
  classical
  let q : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  have hq : (q : ℕ).Prime := q.prop; have : Fact (q : ℕ).Prime := ⟨hq⟩
  let qfun : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) → ℕ :=
    fun u ↦ Nat.card (IsLocalRing.ResidueField (u.adicCompletionIntegers ℚ))
  have hqfun_inj : Function.Injective qfun := fun u₁ u₂ h ↦ by
    dsimp [qfun] at h
    rw [natCard_residueField_adicCompletionIntegers_eq,
      natCard_residueField_adicCompletionIntegers_eq] at h
    exact Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext h)
  have : Northcott qfun := ⟨fun C ↦ (Set.finite_Iic C).preimage hqfun_inj.injOn⟩
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries qfun
    (fun u ↦ (E.baseChange (u.adicCompletion ℚ)).localPowerSeries (u.adicCompletionIntegers ℚ))
    (fun u ↦ (E.baseChange (u.adicCompletion ℚ)).constantCoeff_localPowerSeries
      (u.adicCompletionIntegers ℚ)) (q : ℕ)
  obtain ⟨s, hs_eq, hv_mem⟩ := (htend.and (Filter.eventually_ge_atTop ({v} : Finset _))).exists
  have hfin_res : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := by
    let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod (q : ℕ) :=
      (IsLocalRing.ResidueField.mapEquiv
        (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
        PadicInt.residueField
    exact Finite.of_equiv (ZMod (q : ℕ)) e.symm.toEquiv
  have hL_adic : E.LFunction (q : ℕ) =
      (((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)).reduction
        (v.adicCompletionIntegers ℚ)).frobeniusTrace := by
    have hprod := (finsetProd_apply_one_and_prime s
      (fun u ↦ (E.baseChange (u.adicCompletion ℚ)).localEulerFactor (u.adicCompletionIntegers ℚ))
      (fun u ↦ (E.baseChange (u.adicCompletion ℚ)).isMultiplicative_localEulerFactor
        (u.adicCompletionIntegers ℚ) |>.map_one) hq).2
    have hL : E.LFunction (q : ℕ) = ∑ u ∈ s,
        (E.baseChange (u.adicCompletion ℚ)).localEulerFactor
          (u.adicCompletionIntegers ℚ) (q : ℕ) := by
      have hs_eq' : (∏ u ∈ s, (E.baseChange (u.adicCompletion ℚ)).localEulerFactor
          (u.adicCompletionIntegers ℚ)) (q : ℕ) = E.LFunction (q : ℕ) := by
        rw [WeierstrassCurve.LFunction]; simp only [WeierstrassCurve.localEulerFactor]
        convert hs_eq using 2; congr 1; funext u; congr 2
        have halg : (u.instAlgebraAdicCompletion (K := ℚ)) = DivisionRing.toRatAlgebra :=
          Subsingleton.elim _ _
        rw [halg]
      rw [← hs_eq']; exact hprod
    have hsum : ∑ u ∈ s, (E.baseChange (u.adicCompletion ℚ)).localEulerFactor
        (u.adicCompletionIntegers ℚ) (q : ℕ) =
        (E.baseChange (v.adicCompletion ℚ)).localEulerFactor
          (v.adicCompletionIntegers ℚ) (q : ℕ) := by
      refine Finset.sum_eq_single v (fun u _ huv ↦ ?_) (fun hnv ↦ absurd (hv_mem (by simp)) hnv)
      rw [WeierstrassCurve.localEulerFactor, natCard_residueField_adicCompletionIntegers_eq,
        ArithmeticFunction.ofPowerSeries_apply (Rat.HeightOneSpectrum.primesEquiv u).prop.one_lt,
        Function.extend_apply']
      · rfl
      · rintro ⟨k, hk⟩
        have hk0 : k ≠ 0 := fun h0 ↦ hq.ne_one (by rw [h0, pow_zero] at hk; exact hk.symm)
        exact huv (Rat.HeightOneSpectrum.primesEquiv.injective (Subtype.ext
          ((Nat.prime_dvd_prime_iff_eq (Rat.HeightOneSpectrum.primesEquiv u).prop hq).mp
            (hk ▸ dvd_pow_self _ hk0))))
    rw [hL, hsum, WeierstrassCurve.localEulerFactor, natCard_residueField_adicCompletionIntegers_eq]
    simpa [pow_one] using (ArithmeticFunction.ofPowerSeries_apply_pow hq.one_lt
      ((E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)) 1).trans
      (coeff_one_localPowerSeries_eq_frobeniusTrace (v.adicCompletionIntegers ℚ)
        (E.baseChange (v.adicCompletion ℚ)))
  rw [hL_adic]
  let W := E.minimal (Localization.AtPrime v.asIdeal)
  have : W.IsElliptic := WeierstrassCurve.isElliptic_minimal (Localization.AtPrime v.asIdeal) E
  have halg : (v.instAlgebraAdicCompletion (K := ℚ)) = DivisionRing.toRatAlgebra :=
    Subsingleton.elim _ _
  have hWmin : (W.baseChange (v.adicCompletion ℚ)).IsMinimal (v.adicCompletionIntegers ℚ) := by
    have h := WeierstrassCurve.isMinimal_adicCompletionIntegers_baseChange v W; rwa [halg] at h
  obtain ⟨D₁, hD₁⟩ := WeierstrassCurve.exists_smul_eq_minimal (Localization.AtPrime v.asIdeal) E
  obtain ⟨D₂, hD₂⟩ := WeierstrassCurve.exists_smul_eq_minimal (v.adicCompletionIntegers ℚ)
    (E.baseChange (v.adicCompletion ℚ))
  have hD_rel : (D₁.baseChange (v.adicCompletion ℚ) * D₂⁻¹) •
      ((E.baseChange (v.adicCompletion ℚ)).minimal (v.adicCompletionIntegers ℚ)) =
      W.baseChange (v.adicCompletion ℚ) := by
    rw [mul_smul, ← hD₂, inv_smul_smul,
      WeierstrassCurve.smul_baseChange_eq_baseChange_smul_map (φ := RingHom.id ℚ) rfl D₁ E]
    simpa [WeierstrassCurve.map_id] using
      congrArg (fun C : WeierstrassCurve ℚ ↦ C.baseChange (v.adicCompletion ℚ)) hD₁
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul
    (v.adicCompletionIntegers ℚ) (D₁.baseChange (v.adicCompletion ℚ) * D₂⁻¹) hD_rel
  rw [← WeierstrassCurve.variableChange_frobeniusTrace _ C, hC]
  let φ₀ : 𝓞 ℚ →+* v.adicCompletionIntegers ℚ := algebraMap (𝓞 ℚ) (v.adicCompletionIntegers ℚ)
  have hval_φ₀ : ∀ r : 𝓞 ℚ, Valued.v ((φ₀ r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
      v.intValuation r := fun r ↦ by
    have h1 : ((φ₀ r : v.adicCompletionIntegers ℚ) : v.adicCompletion ℚ) =
        IsDedekindDomain.HeightOneSpectrum.adicCompletion.ofCompletion
          (WithVal.toVal (v.valuation ℚ) (algebraMap (𝓞 ℚ) ℚ r) : _) := rfl
    rw [h1, IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation' v,
      IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
  have hunit : ∀ u : v.asIdeal.primeCompl, IsUnit (φ₀ u.val) := fun u ↦ by
    rw [isUnit_adicCompletionIntegers_iff, hval_φ₀]; exact v.intValuation_eq_one_iff.mpr u.property
  let φ : Localization.AtPrime v.asIdeal →+* v.adicCompletionIntegers ℚ := IsLocalization.lift hunit
  let _ : Algebra (Localization.AtPrime v.asIdeal) (v.adicCompletionIntegers ℚ) := φ.toAlgebra
  have hcomp : (algebraMap (v.adicCompletionIntegers ℚ) (v.adicCompletion ℚ)).comp
      (algebraMap (Localization.AtPrime v.asIdeal) (v.adicCompletionIntegers ℚ)) =
      (algebraMap ℚ (v.adicCompletion ℚ)).comp (algebraMap (Localization.AtPrime v.asIdeal) ℚ) := by
    apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
    have hrat_hom_eq : ∀ f g : 𝓞 ℚ →+* v.adicCompletion ℚ, f = g := fun f g ↦ by
      have h : f.comp Rat.ringOfIntegersEquiv.symm.toRingHom =
          g.comp Rat.ringOfIntegersEquiv.symm.toRingHom := RingHom.ext_int _ _
      exact RingHom.ext fun x ↦ by
        have hx := RingHom.congr_fun h (Rat.ringOfIntegersEquiv x)
        simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
          RingEquiv.symm_apply_apply] at hx
        exact hx
    exact hrat_hom_eq _ _
  have : IsLocalHom (algebraMap (Localization.AtPrime v.asIdeal) (v.adicCompletionIntegers ℚ)) :=
    ⟨fun x hx ↦ by
      obtain ⟨⟨r, u⟩, rfl⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl x
      have hr : IsUnit (φ₀ r) := by
        have h1 : φ₀ r = φ₀ u.val * φ (IsLocalization.mk' (Localization.AtPrime v.asIdeal) r u) :=
          (IsLocalization.lift_mk'_spec hunit r _ u).mp rfl
        rw [h1]; exact (hunit u).mul hx
      have hr_not : r ∉ v.asIdeal := by
        rw [← v.intValuation_eq_one_iff, ← hval_φ₀]
        exact (isUnit_adicCompletionIntegers_iff v (φ₀ r)).mp hr
      exact isUnit_iff_exists_inv.mpr
        ⟨IsLocalization.mk' (Localization.AtPrime v.asIdeal) u.val ⟨r, hr_not⟩,
        by
          rw [← IsLocalization.mk'_mul, mul_comm r u.val]
          exact IsLocalization.mk'_self' (Localization.AtPrime v.asIdeal)⟩⟩
  rw [WeierstrassCurve.reduction_baseChange (Localization.AtPrime v.asIdeal)
    (v.adicCompletionIntegers ℚ) hcomp W]
  let fRes : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) →+*
      IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) := algebraMap _ _
  have hcard1 : Nat.card (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) = (q : ℕ) := by
    let e2 :=
      IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal (Localization.AtPrime v.asIdeal)
    have h1 : Ideal.absNorm v.asIdeal = (q : ℕ) := by
      rw [heightOneSpectrum_rat_asIdeal_eq_span v, Ideal.absNorm_span_singleton]
      have hnorm : Algebra.norm ℤ ((q : ℕ) : 𝓞 ℚ) = (q : ℤ) := by
        let e : 𝓞 ℚ ≃ₐ[ℤ] ℤ := AlgEquiv.ofCommutes Rat.ringOfIntegersEquiv fun _ ↦ by simp
        rw [← Algebra.norm_eq_of_algEquiv e]; simp [e]
      change (Algebra.norm ℤ ((q : ℕ) : 𝓞 ℚ)).natAbs = (q : ℕ); rw [hnorm]; simp
    have h2 : Nat.card (Localization.AtPrime v.asIdeal ⧸
        IsLocalRing.maximalIdeal (Localization.AtPrime v.asIdeal)) = Ideal.absNorm v.asIdeal := by
      rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
      exact (Nat.card_congr e2.toEquiv).symm
    exact h2.trans h1
  have : Fintype (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) := Fintype.ofFinite _
  have : Fintype (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) := Fintype.ofFinite _
  have hbij : Function.Bijective fRes :=
    (Fintype.bijective_iff_injective_and_card fRes).mpr ⟨fRes.injective, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard1,
        natCard_residueField_adicCompletionIntegers_eq v]⟩
  let eRes := RingEquiv.ofBijective fRes hbij
  simp only [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def]
  rw [Nat.card_congr eRes.toEquiv]; congr 2; congr 1
  let Wred := W.reduction (Localization.AtPrime v.asIdeal)
  let ePt : {p : IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) ×
      IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal) // Wred.toAffine.Equation p.1 p.2} ≃
      {p : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ×
        IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) //
        (Wred.baseChange (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ))).toAffine.Equation
          p.1 p.2} :=
    Equiv.subtypeEquiv (eRes.toEquiv.prodCongr eRes.toEquiv) fun p ↦ by
      have hmap : Wred.baseChange (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
          Wred.map eRes.toRingHom := rfl
      rw [hmap, WeierstrassCurve.Affine.equation_iff, WeierstrassCurve.Affine.equation_iff]
      simp [WeierstrassCurve.map, eRes, fRes, ← map_mul, ← map_add, ← map_pow]
  exact (Nat.card_congr ePt).symm

private noncomputable def hilbertNewformAtSpan
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [NeZero (Ideal.absNorm (E.algorithmicConductor ℤ))]
    (f : HeckeRing.GL2.Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2)
    (hfχ : f.χ = 1)
    (hf : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    _root_.HilbertModular.Newform ℚ
      (Ideal.span {(Ideal.absNorm (E.algorithmicConductor ℤ) : 𝓞 ℚ)}) := by
  let N := Ideal.absNorm (E.algorithmicConductor ℤ)
  have hcond : E.algorithmicConductor (𝓞 ℚ) = Ideal.span {(N : 𝓞 ℚ)} :=
    algorithmicConductor_rat_eq_span E
  let fΓ₀ : CuspForm ((Gamma0 N).map (mapGL ℝ)) 2 := f.toCuspFormGamma0 hfχ
  let F : _root_.HilbertModular.WeightTwoCuspForm ℚ (Ideal.span {(N : 𝓞 ℚ)}) :=
    classicalToRatWeightTwoCuspForm N fΓ₀
  have hNF_bot : NumberField (⊥ : IntermediateField ℚ ℂ) :=
    { to_charZero := inferInstance
      to_finiteDimensional :=
        Module.Finite.equiv (IntermediateField.botEquiv ℚ ℂ).symm.toLinearEquiv }
  exact
    { toCuspForm := F
      coeffField := ⊥
      numberField_coeffField := hNF_bot
      heckeEigenvalue := fun v ↦
        ((E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) : ℤ) : 𝓞 (⊥ : IntermediateField ℚ ℂ))
      level_ne_bot := hcond ▸ E.algorithmicConductor_ne_bot (𝓞 ℚ)
      coeffField_eq_adjoin_cofinite := fun S _ ↦ le_antisymm bot_le
        (IntermediateField.adjoin_le_iff.mpr fun _ hx ↦ by
          rcases Set.mem_range.mp hx with ⟨_, rfl⟩; exact intCast_mem _ _)
      heckeEigenvalue_bound := fun v _ σ ↦ by
        have htr := lFunction_primesEquiv_eq_frobeniusTrace_localization E v
        have hsq := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card
          ((E.minimal (Localization.AtPrime v.asIdeal)).reduction (Localization.AtPrime v.asIdeal))
        have hcard : Nat.card (IsLocalRing.ResidueField (Localization.AtPrime v.asIdeal)) =
            Ideal.absNorm v.asIdeal := by
          rw [Ideal.absNorm_apply, Submodule.cardQuot_apply]
          exact (Nat.card_congr (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal
            (Localization.AtPrime v.asIdeal)).toEquiv).symm
        rw [hcard] at hsq
        have hval : σ ((((E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) : ℤ) :
            𝓞 (⊥ : IntermediateField ℚ ℂ)) : (⊥ : IntermediateField ℚ ℂ))) =
            ((E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) : ℤ) : ℂ) := by simp
        rw [hval, htr, Complex.norm_intCast]
        let t : ℤ := ((E.minimal (Localization.AtPrime v.asIdeal)).reduction
          (Localization.AtPrime v.asIdeal)).frobeniusTrace
        change |(t : ℝ)| ≤ 2 * Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)
        have hsqR : (t : ℝ) ^ 2 ≤ (2 * Real.sqrt (Ideal.absNorm v.asIdeal : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; norm_num; exact_mod_cast hsq
        exact abs_le_of_sq_le_sq hsqR (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      fourierCoeffOne_toCuspForm := by
        rw [fourierCoeffOne_classicalToRatWeightTwoCuspForm N fΓ₀,
          HeckeRing.GL2.Newform.coe_toCuspFormGamma0 f hfχ, hf 1, WeierstrassCurve.LFunction_one]
        simp
      isHeckeEigenformAt_toCuspForm := fun v hvn ↦ by
        let p : ℕ := Rat.HeightOneSpectrum.primesEquiv v
        have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).prop
        have : NeZero (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := ⟨hp.ne_zero⟩
        rw [isHeckeEigenformAt_rat_iff N v hvn]
        have hrest : CuspForm.restrict (Gamma1_map_le_Gamma0_map N)
            (ratWeightTwoCuspFormToClassical N F) = f.toCuspForm := by
          rw [ratWeightTwoCuspFormToClassical_classicalToRat]
          exact HeckeRing.GL2.Newform.restrict_toCuspFormGamma0 f hfχ
        rw [hrest, f.heckeTCuspNat_eq_qExpansion_coeff_smul hp, hf p]; rfl
      not_mem_oldformSubmodule := fun hold ↦ by
        have hmem_old := ratWeightTwoCuspFormToClassical_mem_cuspFormsOld N hold
        rw [ratWeightTwoCuspFormToClassical_classicalToRat,
          HeckeRing.GL2.Newform.restrict_toCuspFormGamma0 f hfχ] at hmem_old
        have hzero : f.toCuspForm = 0 := Submodule.disjoint_def.mp
          (TauCeti.disjoint_cuspFormsOld_cuspFormsNew N 2) f.toCuspForm hmem_old f.isNew
        exact HeckeRing.GL2.Newform.toCuspFormGamma0_ne_zero f hfχ (by
          ext τ; rw [congrFun (HeckeRing.GL2.Newform.coe_toCuspFormGamma0 f hfχ) τ, hzero]; rfl)
      not_exists_lower_eigenform := fun m hm hm_dvd hm_ne g hg heig ↦ by
        obtain ⟨M, hM_pos, rfl⟩ := ideal_rat_eq_span_nat m hm
        have : NeZero M := ⟨hM_pos.ne'⟩
        have hMN : M ∣ N := (span_nat_dvd_span_nat_iff M N).mp hm_dvd
        have hMN_ne : M ≠ N := fun hEq ↦ hm_ne (by rw [hEq])
        let G := ratWeightTwoCuspFormToClassical M g
        have hG_ne : G ≠ 0 := fun h0 ↦
          hg (ratWeightTwoCuspFormToClassical_injective M (h0.trans (map_zero _).symm))
        let G₁ := CuspForm.restrict (Gamma1_map_le_Gamma0_map M) G
        let F_N := CuspForm.restrict (Subgroup.map_mono (Gamma1_le_Gamma1_of_dvd hMN)) G₁
        have hFN_ne : F_N ≠ 0 := fun h0 ↦
          hG_ne (by ext τ; exact congrFun (congrArg DFunLike.coe h0) τ)
        have hFN_old : F_N ∈ TauCeti.cuspFormsOld N 2 :=
          TauCeti.restrict_mem_cuspFormsOld hMN hMN_ne 2 G₁
        have hFN_char : F_N ∈ TauCeti.cuspFormCharSpace 2 (1 : (ZMod N)ˣ →* ℂˣ) := by
          let G_N := CuspForm.restrict (Subgroup.map_mono (Gamma0_le_Gamma0_of_dvd hMN)) G
          have h1 := ((TauCeti.cuspFormCharSpaceOneEquiv N 2).symm G_N).property
          rw [TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply G_N] at h1
          have hEq : F_N = CuspForm.restrict (Gamma1_map_le_Gamma0_map N) G_N := by ext τ; rfl
          rwa [hEq]
        have hFN_eig : ∀ (p : ℕ) (hp : p.Prime) (hpN : p.Coprime N),
            have : NeZero p := ⟨hp.ne_zero⟩
            HeckeRing.GL2.heckeTCuspNat 2 p F_N =
              f.eigenvalue ⟨p, hp.pos⟩ hpN • F_N := fun p hp hpN ↦ by
          have : NeZero p := ⟨hp.ne_zero⟩
          let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
            Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
          have hv_eq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p :=
            congrArg Subtype.val (Rat.HeightOneSpectrum.primesEquiv.apply_symm_apply ⟨p, hp⟩)
          have : NeZero (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := ⟨hv_eq ▸ hp.ne_zero⟩
          have hvn : ¬ v.asIdeal ∣ Ideal.span {(N : 𝓞 ℚ)} :=
            (not_dvd_rat_ideal_iff N v).mpr (hv_eq ▸ hpN)
          have hvm : ¬ v.asIdeal ∣ Ideal.span {(M : 𝓞 ℚ)} :=
            (not_dvd_rat_ideal_iff M v).mpr (hv_eq ▸ hpN.coprime_dvd_right hMN)
          have hg_eig := (isHeckeEigenformAt_rat_iff M v hvm _ g).mp (heig v hvn hvm)
          have hpM : p.Coprime M := hpN.coprime_dvd_right hMN
          ext τ
          have h1 := congrFun (HeckeRing.GL2.coe_heckeTCuspNat_prime 2 hp F_N) τ
          have h2 := congrFun (HeckeRing.GL2.coe_heckeTCuspNat_prime 2 hp G₁) τ
          have hd1 : TauCeti.diamondOpCuspNat 2 p F_N = F_N := by
            rw [TauCeti.diamondOpCuspNat_of_coprime 2 hpN]
            simpa using (TauCeti.mem_cuspFormCharSpace_iff 2 (1 : (ZMod N)ˣ →* ℂˣ) F_N).mp
              hFN_char (ZMod.unitOfCoprime p hpN)
          have hd2 : TauCeti.diamondOpCuspNat 2 p G₁ = G₁ := by
            rw [TauCeti.diamondOpCuspNat_of_coprime 2 hpM]
            have hG₁_char : G₁ ∈ TauCeti.cuspFormCharSpace 2 (1 : (ZMod M)ˣ →* ℂˣ) := by
              have h := ((TauCeti.cuspFormCharSpaceOneEquiv M 2).symm G).property
              rwa [TauCeti.coe_cuspFormCharSpaceOneEquiv_symm_apply G] at h
            simpa using (TauCeti.mem_cuspFormCharSpace_iff 2 (1 : (ZMod M)ˣ →* ℂˣ) G₁).mp
              hG₁_char (ZMod.unitOfCoprime p hpM)
          rw [hd1] at h1; rw [hd2] at h2
          have hLHS : (HeckeRing.GL2.heckeTCuspNat 2 p F_N) τ =
              (HeckeRing.GL2.heckeTCuspNat 2 p G₁) τ := by
            rw [h1, h2]; rfl
          have hf_eig : f.eigenvalue ⟨p, hp.pos⟩ hpN = (E.LFunction p : ℂ) := by
            rw [← f.qExpansion_coeff_eq_eigenvalue ⟨p, hp.pos⟩ hpN]; exact hf p
          have hg_eig' : HeckeRing.GL2.heckeTCuspNat 2 p G₁ =
              f.eigenvalue ⟨p, hp.pos⟩ hpN • G₁ := by
            rw [hf_eig]; simpa [hv_eq, G₁, G] using hg_eig
          rw [hLHS, hg_eig']; rfl
        obtain ⟨M', hM'nz, hM'dvd, g', _, _, hFN_span, huniq⟩ :=
          HeckeRing.GL2.Newform.exists_newform_mem_span_levelRaise_of_forall_heckeTCuspNat_eq_smul
            hFN_char hFN_ne (a := fun p hp hpN ↦ f.eigenvalue ⟨p, hp.pos⟩ hpN) hFN_eig
        have ⟨hNM', hfg'⟩ := huniq N inferInstance dvd_rfl f
          (by rw [hfχ]; ext; simp) (fun _ _ _ ↦ rfl)
        subst hNM'
        have hFN_new : F_N ∈ TauCeti.cuspFormsNew N 2 := by
          refine Submodule.span_le.mpr ?_ hFN_span
          rintro G₀ ⟨d, hdnz, hdN, rfl⟩
          have hd1 : d = 1 := by
            have hle := Nat.le_of_dvd (NeZero.pos N) hdN; nlinarith [NeZero.pos d, NeZero.pos N]
          subst hd1
          have hEq : TauCeti.CuspForm.levelRaise 1
              (TauCeti.Gamma1_map_le_conjAct_scaleGL_of_dvd hdN) g'.toCuspForm = f.toCuspForm := by
            ext τ; rw [TauCeti.CuspForm.levelRaise_apply]
            have hsc1 : TauCeti.scaleGL 1 • τ = τ := by
              ext; rw [UpperHalfPlane.coe_smul_of_det_pos (by simp)]
              simp [UpperHalfPlane.num, UpperHalfPlane.denom]
            rw [hsc1]; exact (congrFun hfg' τ).symm
          rw [hEq]; exact f.isNew
        exact hFN_ne (Submodule.disjoint_def.mp
          (TauCeti.disjoint_cuspFormsOld_cuspFormsNew N 2) F_N hFN_old hFN_new)
      badPrimeEigenvalue := fun v hvn ↦ by
        let p : ℕ := Rat.HeightOneSpectrum.primesEquiv v
        have hp : p.Prime := (Rat.HeightOneSpectrum.primesEquiv v).prop
        have hdir : f.dirichletLift = 1 := by
          rw [HeckeRing.GL2.Newform.dirichletLift_def, hfχ]; ext x; simp
        constructor
        · intro hp2
          have hp2N : p ^ 2 ∣ N := (span_nat_dvd_span_nat_iff (p ^ 2) N).mp (by
            simpa [heightOneSpectrum_rat_asIdeal_eq_span v, Ideal.span_singleton_pow] using hp2)
          have hfac : f.dirichletLift.FactorsThrough (N / p) := by
            rw [hdir]
            exact ⟨Nat.div_dvd_of_dvd (dvd_trans (dvd_pow_self p two_ne_zero) hp2N), 1, by simp⟩
          have h0 := f.qExpansion_coeff_prime_eq_zero_of_sq_dvd hp hp2N hfac
          rw [hf p] at h0; have hZ : E.LFunction p = 0 := by exact_mod_cast h0
          change ((E.LFunction p : ℤ) : 𝓞 (⊥ : IntermediateField ℚ ℂ)) = 0; rw [hZ]; simp
        · intro hnp2
          have hpN : p ∣ N := (span_nat_dvd_span_nat_iff p N).mp (by
            simpa [heightOneSpectrum_rat_asIdeal_eq_span v] using hvn)
          have hnp2N : ¬ p ^ 2 ∣ N := fun hp2N ↦ hnp2 (by
            rw [heightOneSpectrum_rat_asIdeal_eq_span v, Ideal.span_singleton_pow,
              show ((p : ℕ) : 𝓞 ℚ) ^ 2 = ((p ^ 2 : ℕ) : 𝓞 ℚ) by push_cast; rfl]
            exact (span_nat_dvd_span_nat_iff (p ^ 2) N).mpr hp2N)
          have hfac1 : N.factorization p = 1 := by
            have hge := (hp.dvd_iff_one_le_factorization (NeZero.ne N)).mp hpN
            have hlt : N.factorization p < 2 := by
              by_contra h2; push Not at h2
              exact hnp2N ((hp.pow_dvd_iff_le_factorization (NeZero.ne N)).mpr h2)
            omega
          have hcond0 : f.dirichletLift.conductor.factorization p = 0 := by
            rw [hdir, DirichletCharacter.conductor_one]; simp
          have hsq := f.qExpansion_coeff_prime_sq_of_factorization_eq_one hp hfac1 hcond0
          have hprimeTo : (TauCeti.primeToPart p f.dirichletLift) (p : ZMod _) = 1 := by
            rw [TauCeti.primeToPart_apply_prime_of_not_dvd hp f.dirichletLift
              (by rw [hdir, DirichletCharacter.conductor_one]; exact hp.not_dvd_one),
              hdir, DirichletCharacter.primitiveCharacter_one]
            have : Subsingleton (ZMod (1 : DirichletCharacter ℂ N).conductor) := by
              rw [DirichletCharacter.conductor_one]; infer_instance
            exact MulChar.one_apply (isUnit_of_subsingleton _)
          rw [hf p, hprimeTo] at hsq; simp only [sub_self, zpow_zero, mul_one] at hsq
          have hsqZ : (E.LFunction p) ^ 2 = 1 := by exact_mod_cast hsq
          rcases sq_eq_one_iff.mp hsqZ with h1 | hm1
          · left; change ((E.LFunction p : ℤ) : 𝓞 (⊥ : IntermediateField ℚ ℂ)) = 1; rw [h1]; simp
          · right
            change ((E.LFunction p : ℤ) : 𝓞 (⊥ : IntermediateField ℚ ℂ)) = -1; rw [hm1]; simp }

/-- Weight-two Hilbert newform over $\mathbb{Q}$ at the algorithmic conductor of an elliptic curve
$E/\mathbb{Q}$, constructed from a classical weight-two trivial-nebentypus newform whose
$q$-expansion matches `E.LFunction`. -/
noncomputable def hilbertNewformOfClassical
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [NeZero (Ideal.absNorm (E.algorithmicConductor ℤ))]
    (f : HeckeRing.GL2.Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2)
    (hfχ : f.χ = 1)
    (hf : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    _root_.HilbertModular.Newform ℚ (E.algorithmicConductor (𝓞 ℚ)) :=
  (algorithmicConductor_rat_eq_span E).symm ▸ hilbertNewformAtSpan E f hfχ hf

private lemma hilbertNewformOfClassical_coeffField_and_hecke
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [NeZero (Ideal.absNorm (E.algorithmicConductor ℤ))]
    (f : HeckeRing.GL2.Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2)
    (hfχ : f.χ = 1)
    (hf : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    (hilbertNewformOfClassical E f hfχ hf).coeffField = ⊥ ∧
      ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ),
        ((hilbertNewformOfClassical E f hfχ hf).heckeEigenvalue v :
          (hilbertNewformOfClassical E f hfχ hf).coeffField) =
        ((E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) : ℤ) :
          (hilbertNewformOfClassical E f hfχ hf).coeffField) := by
  have haux : ∀ (I : Ideal (𝓞 ℚ))
      (hI : Ideal.span {(Ideal.absNorm (E.algorithmicConductor ℤ) : 𝓞 ℚ)} = I)
      (g : _root_.HilbertModular.Newform ℚ
        (Ideal.span {(Ideal.absNorm (E.algorithmicConductor ℤ) : 𝓞 ℚ)})),
      g.coeffField = ⊥ →
      (∀ v, (g.heckeEigenvalue v : g.coeffField) =
        ((E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) : ℤ) : g.coeffField)) →
      (hI ▸ g).coeffField = ⊥ ∧
        ∀ v, ((hI ▸ g).heckeEigenvalue v : (hI ▸ g).coeffField) =
          ((E.LFunction (Rat.HeightOneSpectrum.primesEquiv v) : ℤ) : (hI ▸ g).coeffField) := by
    rintro _ rfl g h1 h2; exact ⟨h1, h2⟩
  exact haux (E.algorithmicConductor (𝓞 ℚ)) (algorithmicConductor_rat_eq_span E).symm
    (hilbertNewformAtSpan E f hfχ hf) rfl (fun _ ↦ by
      dsimp [hilbertNewformAtSpan]
      exact map_intCast (algebraMap (𝓞 (⊥ : IntermediateField ℚ ℂ)) (⊥ : IntermediateField ℚ ℂ)) _)

/-- **Classical-to-Hilbert modularity bridge over $\mathbb{Q}$**: if an elliptic curve
$E/\mathbb{Q}$
with nonzero conductor norm $N = \mathrm{Nm}(\mathfrak{n}(E/\mathbb{Z}))$ matches a classical
weight-two trivial-nebentypus newform of level $N$, then $E$ is Hilbert modular over $\mathbb{Q}$.
-/
theorem isHilbertModular_rat_of_newform_at_conductor
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    [NeZero (Ideal.absNorm (E.algorithmicConductor ℤ))]
    (f : HeckeRing.GL2.Newform (Ideal.absNorm (E.algorithmicConductor ℤ)) 2)
    (hfχ : f.χ = 1)
    (hf : ∀ n : ℕ, (UpperHalfPlane.qExpansion 1 f.toCuspForm).coeff n = (E.LFunction n : ℂ)) :
    E.IsHilbertModular ℚ := by
  rw [WeierstrassCurve.isHilbertModular_iff]
  have hcf := hilbertNewformOfClassical_coeffField_and_hecke E f hfχ hf
  refine ⟨hilbertNewformOfClassical E f hfχ hf, hcf.1, fun v hvn ↦ ⟨?_, ?_⟩⟩
  · exact not_not.mp ((WeierstrassCurve.dvd_algorithmicConductor_iff E v).not.mp hvn)
  · rw [hcf.2 v, lFunction_primesEquiv_eq_frobeniusTrace_localization E v]

end PaperLib.HilbertModular
