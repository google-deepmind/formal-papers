module

public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.LFunction.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.PointCount
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor

import PaperLib.NumberTheory.Langlands.NewformConductorInterop.AtkinLehnerNewform
import PaperLib.NumberTheory.ModularityLifting.EllipticModularityCorollaries
import TauCeti.AlgebraicGeometry.EllipticCurve.HasseBound
import TauCeti.NumberTheory.NumberField.Ideal.IntegersRat

/-!
# Conductor Identification and Local Reduction Bridge for Elliptic Curves over $\mathbb{Q}$

This module bridges the algorithmic conductor, local reduction types, Frobenius traces, and
$L$-function coefficients of an elliptic curve $E/\mathbb{Q}$ across the ring isomorphism
$\mathcal{O}_{\mathbb{Q}} \cong \mathbb{Z}$ and the local completion embeddings
$\mathcal{O}_{\mathbb{Q},v} \hookrightarrow \mathcal{O}_{\mathbb{Q}_v}$. Every theorem is proved
under standard Lean axioms.

## Main declarations

- `PaperLib.HilbertModular.algorithmicConductor_ringOfIntegers_rat_eq_span`: identifies
  `E.algorithmicConductor (𝓞 ℚ)` with `Ideal.span {(Ideal.absNorm (E.algorithmicConductor ℤ))}`.
- `PaperLib.HilbertModular.rat_goodReduction_frobeniusTrace_and_hasse`: at every prime
  $v \nmid \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$ of norm $p$, proves good reduction of
  `E.minimal (Localization.AtPrime v.asIdeal)`, equality of its Frobenius trace with
  `E.LFunction p`, and the Hasse bound $|a_p(E)| \le 2\sqrt{p}$.
- `PaperLib.HilbertModular.rat_badReduction_LFunction_eq`: at every prime
  $v \mid \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$ of norm $p$, proves $a_p(E) = 0$ when
  $v^2 \mid \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$ and $a_p(E) \in \{1, -1\}$ when
  $v \parallel \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$.

## References

- J. H. Silverman, *The Arithmetic of Elliptic Curves*, Graduate Texts in Mathematics 106,
  Springer-Verlag, New York, 1986. DOI: `10.1007/978-1-4757-1920-8`.
- J. H. Silverman, *Advanced Topics in the Arithmetic of Elliptic Curves*, Graduate Texts in
  Mathematics 151, Springer-Verlag, New York, 1994. DOI: `10.1007/978-1-4612-0851-8`.
-/

public section

open scoped NumberField

namespace PaperLib.HilbertModular

section ConductorAndLocalBridge

private lemma rat_ringOfIntegers_coe (r : 𝓞 ℚ) : (r : ℚ) = (Rat.ringOfIntegersEquiv r : ℚ) := by
  have hr : r = (Rat.ringOfIntegersEquiv r : 𝓞 ℚ) :=
    Rat.ringOfIntegersEquiv.injective (map_intCast Rat.ringOfIntegersEquiv _).symm
  conv_lhs => rw [hr]
  exact map_intCast (algebraMap (𝓞 ℚ) ℚ) (Rat.ringOfIntegersEquiv r)

private lemma addVal_map_ringEquiv {R S : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    (e : R ≃+* S) (x : R) :
    IsDiscreteValuationRing.addVal S (e x) = IsDiscreteValuationRing.addVal R x := by
  by_cases hx : x = 0
  · subst hx; simp
  · obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
    obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx hϖ
    have hϖS : Irreducible (e ϖ) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hϖ
    let uS : Sˣ := Units.map e.toMonoidHom u
    have huS : e (u : R) = (uS : S) := rfl
    rw [map_mul, map_pow, huS,
      AddValuation.map_mul, AddValuation.map_pow,
      AddValuation.map_mul, AddValuation.map_pow,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit uS,
      IsDiscreteValuationRing.addVal_eq_zero_of_unit u,
      IsDiscreteValuationRing.addVal_uniformizer hϖS,
      IsDiscreteValuationRing.addVal_uniformizer hϖ, zero_add]

private lemma ringEquiv_map_dvd_iff {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S)
    {a b : R} : e a ∣ e b ↔ a ∣ b :=
  ⟨fun ⟨c, hc⟩ ↦ ⟨e.symm c, e.injective (by simpa [map_mul] using hc)⟩,
   fun ⟨c, hc⟩ ↦ ⟨e c, by rw [hc, map_mul]⟩⟩

private lemma algorithmicOggExponent_eq_of_ringEquiv {R S : Type} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] [CommRing S] [IsDomain S] [IsDiscreteValuationRing S]
    [Algebra R ℚ] [IsFractionRing R ℚ] [Algebra S ℚ] [IsFractionRing S ℚ]
    [PerfectField (IsLocalRing.ResidueField R)] [PerfectField (IsLocalRing.ResidueField S)]
    (e : R ≃+* S) (he : (algebraMap S ℚ).comp e.toRingHom = algebraMap R ℚ)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.algorithmicOggExponent R = E.algorithmicOggExponent S := by
  obtain ⟨W', D, ϖ, hminR, hD, hϖ, hterm⟩ := E.exists_isTateTerminal_reductionSymbol R
  let W'' : WeierstrassCurve S := W'.map e.toRingHom
  have hϖ' : Irreducible (e ϖ) := (MulEquiv.irreducible_iff e.toMulEquiv).mpr hϖ
  have hbase : W''.baseChange ℚ = W'.baseChange ℚ := by
    ext <;> exact RingHom.congr_fun he _
  have hD' : D • E = W''.baseChange ℚ := hD.trans hbase.symm
  have hterm' : W''.IsTateTerminal (e ϖ) (E.reductionSymbol R) :=
    (WeierstrassCurve.isTateTerminal_map_iff e.toRingHom (fun n x ↦ by
      rw [← map_pow]; exact ringEquiv_map_dvd_iff e)).mpr hterm
  have hsym : E.reductionSymbol S = E.reductionSymbol R :=
    WeierstrassCurve.reductionSymbol_eq_of_isTateTerminal D hD' hϖ' hterm'
  have : (W''.baseChange ℚ).IsMinimal S := hterm'.isMinimal_baseChange hϖ'
  have hval : E.localMinimalDiscriminantValuation S = E.localMinimalDiscriminantValuation R := by
    have h1 := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
      S E D hD'
    have h2 := WeierstrassCurve.localMinimalDiscriminantValuation_eq_addVal_of_isMinimal_baseChange
      R E D hD
    have hΔ : W''.Δ = e W'.Δ := WeierstrassCurve.map_Δ W' e.toRingHom
    rw [hΔ, addVal_map_ringEquiv e W'.Δ, ← h2] at h1
    exact Nat.cast_injective (WithTop.coe_injective h1)
  have hcast : (E.algorithmicOggExponent R : ℤ) = (E.algorithmicOggExponent S : ℤ) := by
    rw [WeierstrassCurve.natCast_algorithmicOggExponent,
      WeierstrassCurve.natCast_algorithmicOggExponent, hsym, hval]
  exact Int.ofNat.inj hcast

/-- The algorithmic conductor of an elliptic curve $E/\mathbb{Q}$ over $\mathcal{O}_{\mathbb{Q}}$
equals the principal ideal generated by the absolute norm of its algorithmic conductor over
$\mathbb{Z}$ (proved under standard Lean axioms). -/
theorem algorithmicConductor_ringOfIntegers_rat_eq_span
    (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    E.algorithmicConductor (𝓞 ℚ) =
      Ideal.span {(Ideal.absNorm (E.algorithmicConductor ℤ) : 𝓞 ℚ)} := by
  let N₁ := Ideal.absNorm (E.algorithmicConductor (𝓞 ℚ))
  let N₂ := Ideal.absNorm (E.algorithmicConductor ℤ)
  have hN₁ : N₁ ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact E.algorithmicConductor_ne_bot (𝓞 ℚ)
  have hN₂ : N₂ ≠ 0 := by
    rw [ne_eq, Ideal.absNorm_eq_zero_iff]
    exact E.algorithmicConductor_ne_bot ℤ
  have hN_eq : N₁ = N₂ := by
    refine Nat.eq_of_factorization_eq hN₁ hN₂ fun p ↦ ?_
    by_cases hp : p.Prime
    · let v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ) :=
        Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
      let vZ : IsDedekindDomain.HeightOneSpectrum ℤ :=
        Rat.HeightOneSpectrum.primesEquiv.symm ⟨p, hp⟩
      have hv_norm : Ideal.absNorm v.asIdeal = p := by
        rw [Rat.HeightOneSpectrum.absNorm_asIdeal]
        exact congrArg Subtype.val
          ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
      have hvZ_span : vZ.asIdeal = Ideal.span {(p : ℤ)} := by
        have hgen : Rat.HeightOneSpectrum.natGenerator vZ = p :=
          congrArg Subtype.val
            ((Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).apply_symm_apply (⟨p, hp⟩ : Nat.Primes))
        have h1 := Rat.HeightOneSpectrum.span_natGenerator vZ
        rw [hgen] at h1
        rw [h1]
        have hid : Rat.IsIntegralClosure.intEquiv ℤ = RingEquiv.refl ℤ :=
          RingEquiv.ext fun z ↦
            RingHom.congr_fun (Subsingleton.elim (Rat.IsIntegralClosure.intEquiv ℤ).toRingHom
              (RingHom.id ℤ)) z
        rw [hid]; exact (Ideal.map_id vZ.asIdeal).symm
      have hv_span : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
        rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal, hv_norm]
      have hmap_submonoid :
          Submonoid.map Rat.ringOfIntegersEquiv.toRingHom.toMonoidHom v.asIdeal.primeCompl =
            vZ.asIdeal.primeCompl := by
        ext z
        simp only [Submonoid.mem_map, RingHom.toMonoidHom_eq_coe, Ideal.mem_primeCompl_iff]
        constructor
        · rintro ⟨a, ha, rfl⟩ hmem
          apply ha
          rw [hvZ_span, Ideal.mem_span_singleton] at hmem
          obtain ⟨c, hc⟩ := hmem
          rw [hv_span, Ideal.mem_span_singleton]
          refine ⟨Rat.ringOfIntegersEquiv.symm c, Rat.ringOfIntegersEquiv.injective ?_⟩
          simpa using hc
        · intro hz
          refine ⟨Rat.ringOfIntegersEquiv.symm z, ?_, Rat.ringOfIntegersEquiv.apply_symm_apply z⟩
          intro hmem
          apply hz
          rw [hv_span, Ideal.mem_span_singleton] at hmem
          obtain ⟨c, hc⟩ := hmem
          rw [hvZ_span, Ideal.mem_span_singleton]
          refine ⟨Rat.ringOfIntegersEquiv c, ?_⟩
          have := congrArg Rat.ringOfIntegersEquiv hc
          simpa using this
      let eLoc : Localization.AtPrime v.asIdeal ≃+* Localization.AtPrime vZ.asIdeal :=
        IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime v.asIdeal)
          (Localization.AtPrime vZ.asIdeal) Rat.ringOfIntegersEquiv hmap_submonoid
      have heLoc : (algebraMap (Localization.AtPrime vZ.asIdeal) ℚ).comp eLoc.toRingHom =
          algebraMap (Localization.AtPrime v.asIdeal) ℚ := by
        apply IsLocalization.ringHom_ext v.asIdeal.primeCompl
        ext a
        change (algebraMap (Localization.AtPrime vZ.asIdeal) ℚ)
            (eLoc (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) a)) =
          (algebraMap (Localization.AtPrime v.asIdeal) ℚ)
            (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) a)
        have h1 : eLoc (algebraMap (𝓞 ℚ) (Localization.AtPrime v.asIdeal) a) =
            algebraMap ℤ (Localization.AtPrime vZ.asIdeal) (Rat.ringOfIntegersEquiv a) :=
          IsLocalization.ringEquivOfRingEquiv_eq hmap_submonoid a
        rw [h1, ← IsScalarTower.algebraMap_apply ℤ (Localization.AtPrime vZ.asIdeal) ℚ,
          ← IsScalarTower.algebraMap_apply (𝓞 ℚ) (Localization.AtPrime v.asIdeal) ℚ]
        exact (rat_ringOfIntegers_coe a).symm
      have hogg : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) =
          E.algorithmicOggExponent (Localization.AtPrime vZ.asIdeal) :=
        algorithmicOggExponent_eq_of_ringEquiv eLoc heLoc E
      have hdvd_iff : ∀ k : ℕ, p ^ k ∣ N₁ ↔ p ^ k ∣ N₂ := fun k ↦ by
        have h1 : p ^ k ∣ N₁ ↔ v.asIdeal ^ k ∣ E.algorithmicConductor (𝓞 ℚ) := by
          conv_rhs =>
            rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self (E.algorithmicConductor (𝓞 ℚ))]
          rw [NumberTheory.ArtinNewformInterop.ratHeightOne_pow_dvd_span_iff, hv_norm]
        rw [h1, WeierstrassCurve.pow_dvd_algorithmicConductor_iff, hogg,
          ← WeierstrassCurve.pow_dvd_absNorm_algorithmicConductor_iff hvZ_span]
      apply le_antisymm
      · exact (hp.pow_dvd_iff_le_factorization hN₂).mp
          ((hdvd_iff (N₁.factorization p)).mp (Nat.ordProj_dvd N₁ p))
      · exact (hp.pow_dvd_iff_le_factorization hN₁).mp
          ((hdvd_iff (N₂.factorization p)).mpr (Nat.ordProj_dvd N₂ p))
    · rw [Nat.factorization_eq_zero_of_not_prime N₁ hp,
        Nat.factorization_eq_zero_of_not_prime N₂ hp]
  calc
    E.algorithmicConductor (𝓞 ℚ) = Ideal.span {(N₁ : 𝓞 ℚ)} :=
      (Rat.RingOfIntegers.ideal_span_absNorm_eq_self _).symm
    _ = Ideal.span {(N₂ : 𝓞 ℚ)} := by rw [hN_eq]

private lemma frobeniusTrace_map_ringEquiv {F₁ F₂ : Type*} [Field F₁] [Field F₂]
    [Finite F₁] [Finite F₂] (e : F₁ ≃+* F₂) (W : WeierstrassCurve F₁) :
    (W.map e.toRingHom).frobeniusTrace = W.frobeniusTrace := by
  rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.frobeniusTrace_def,
    WeierstrassCurve.pointCount_def, WeierstrassCurve.pointCount_def,
    Nat.card_congr e.symm.toEquiv]
  congr 2
  let eqv : { q : F₂ × F₂ // (W.map e.toRingHom).toAffine.Equation q.1 q.2 } ≃
      { q : F₁ × F₁ // W.toAffine.Equation q.1 q.2 } :=
    { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨e.symm x, e.symm y⟩, by
        rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
        apply e.injective
        simpa [map_add, map_mul, map_pow] using h⟩
      invFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨⟨e x, e y⟩, by
        rw [WeierstrassCurve.Affine.equation_iff] at h ⊢
        simpa [map_add, map_mul, map_pow] using congrArg e h⟩
      left_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (e.apply_symm_apply x)
        (e.apply_symm_apply y))
      right_inv := fun ⟨⟨x, y⟩, _⟩ ↦ Subtype.ext (Prod.ext (e.symm_apply_apply x)
        (e.symm_apply_apply y)) }
  exact congrArg (· + 1) (Nat.card_congr eqv)

private lemma weierstrass_baseChange_smul {K L : Type*} [Field K] [Field L] [Algebra K L]
    (C : WeierstrassCurve.VariableChange K) (W : WeierstrassCurve K) :
    (C • W).baseChange L = C.baseChange L • W.baseChange L := by
  ext <;> simp [WeierstrassCurve.baseChange, WeierstrassCurve.VariableChange.baseChange,
    WeierstrassCurve.variableChange_a₁, WeierstrassCurve.variableChange_a₂,
    WeierstrassCurve.variableChange_a₃, WeierstrassCurve.variableChange_a₄,
    WeierstrassCurve.variableChange_a₆, map_ofNat]

private lemma localCompletionHom (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) :
    let R := Localization.AtPrime v.asIdeal
    let Kv := v.adicCompletion ℚ
    let S := ↥(ValuativeRel.valuation Kv).integer
    ∃ fR' : R →+* S,
      IsLocalHom fR' ∧
      (algebraMap S Kv).comp fR' = (algebraMap ℚ Kv).comp (algebraMap R ℚ) ∧
      ∀ ϖ : R, Irreducible ϖ →
        Irreducible (fR' ϖ) ∧ ∀ (n : ℕ) (x : R), fR' ϖ ^ n ∣ fR' x ↔ ϖ ^ n ∣ x := by
  intro R Kv S
  let p := Ideal.absNorm v.asIdeal
  let Rv := v.adicCompletionIntegers ℚ
  let fR : R →+* Rv := IsLocalization.lift (M := v.asIdeal.primeCompl)
    (g := algebraMap (𝓞 ℚ) Rv) fun ⟨x, hx⟩ ↦
      (IsDedekindDomain.HeightOneSpectrum.isUnit_algebraMap_adicCompletionIntegers_iff v x).mpr hx
  have halg_rat :
      @algebraMap ℚ Kv _ _ (v.instAlgebraAdicCompletion (K := ℚ)) = algebraMap ℚ Kv :=
    Subsingleton.elim _ _
  have hval_alg : ∀ x : ℚ, Valued.v (algebraMap ℚ Kv x) = v.valuation ℚ x := fun x ↦ by
    rw [← halg_rat]
    exact v.valuedAdicCompletion_eq_valuation' x
  have halg_int : ∀ x : 𝓞 ℚ,
      (algebraMap Rv Kv) (algebraMap (𝓞 ℚ) Rv x) = algebraMap ℚ Kv (algebraMap (𝓞 ℚ) ℚ x) := by
    intro x
    rw [← halg_rat]
    exact (v.algebraMap_adicCompletion_eq_algebraMap_adicCompletionIntegers x).symm
  have hfR_loc : IsLocalHom fR := by
    refine ⟨fun x hx ↦ ?_⟩
    obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl x
    have ha_not : a ∉ v.asIdeal := by
      intro ha
      have hlt_a : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ a) < 1 := by
        rw [v.valuation_of_algebraMap, v.intValuation_lt_one_iff_mem]; exact ha
      have hval_s : v.valuation ℚ (algebraMap (𝓞 ℚ) ℚ s.val) = 1 := by
        rw [v.valuation_of_algebraMap]; exact v.intValuation_eq_one_iff.mpr s.property
      have hval_fR : Valued.v ((fR (IsLocalization.mk' R a s) : Rv) : Kv) < 1 := by
        have hspec := congrArg (fun z : Rv ↦ (z : Kv))
          (congrArg fR (IsLocalization.mk'_spec' R a s))
        have hfs : ((fR (algebraMap (𝓞 ℚ) R s.val) : Rv) : Kv) =
            algebraMap ℚ Kv (algebraMap (𝓞 ℚ) ℚ s.val) := by
          change (algebraMap Rv Kv) (fR (algebraMap (𝓞 ℚ) R s.val)) = _
          rw [IsLocalization.lift_eq]
          exact halg_int s.val
        have hfa : ((fR (algebraMap (𝓞 ℚ) R a) : Rv) : Kv) =
            algebraMap ℚ Kv (algebraMap (𝓞 ℚ) ℚ a) := by
          change (algebraMap Rv Kv) (fR (algebraMap (𝓞 ℚ) R a)) = _
          rw [IsLocalization.lift_eq]
          exact halg_int a
        rw [map_mul] at hspec
        change ((fR (algebraMap (𝓞 ℚ) R s.val) : Rv) : Kv) *
            ((fR (IsLocalization.mk' R a s) : Rv) : Kv) =
            ((fR (algebraMap (𝓞 ℚ) R a) : Rv) : Kv) at hspec
        rw [hfs, hfa] at hspec
        have hmul := congrArg Valued.v hspec
        rw [map_mul, hval_alg, hval_alg, hval_s, one_mul] at hmul
        exact hmul.symm ▸ hlt_a
      have hnu : ¬ IsUnit (fR (IsLocalization.mk' R a s)) := by
        intro hu
        obtain ⟨u, hu'⟩ := hu
        have h1 : Valued.v ((u : Rv) : Kv) * Valued.v ((u⁻¹ : Rvˣ) : Kv) = 1 := by
          rw [← map_mul]
          have hmul1 : ((u : Rv) : Kv) * ((u⁻¹ : Rvˣ) : Kv) = 1 := by
            have := congrArg (fun z : Rv ↦ (z : Kv)) (Units.mul_inv u)
            exact this
          rw [hmul1, map_one]
        have hle : Valued.v (((u⁻¹ : Rvˣ) : Kv)) ≤ 1 := u⁻¹.val.property
        rw [hu'] at h1
        have hlt1 : Valued.v ((fR (IsLocalization.mk' R a s) : Rv) : Kv) *
            Valued.v (((u⁻¹ : Rvˣ) : Kv)) < 1 :=
          (mul_le_mul_of_nonneg_left hle zero_le).trans_lt (by simpa using hval_fR)
        exact ne_of_lt hlt1 h1
      exact hnu hx
    refine isUnit_iff_exists_inv.mpr
      ⟨IsLocalization.mk' R s.val ⟨a, Ideal.mem_primeCompl_iff.mpr ha_not⟩, ?_⟩
    rw [← IsLocalization.mk'_mul, mul_comm a s.val]
    exact IsLocalization.mk'_self' R
  let eRv : Rv ≃+* S := RingEquiv.subringCongr (v.integer_eq_adicCompletionIntegers).symm
  let fR' : R →+* S := eRv.toRingHom.comp fR
  have : IsLocalHom eRv.toRingHom := ⟨fun _ hx ↦ by simpa using hx.map eRv.symm.toRingHom⟩
  have hfR'_loc : IsLocalHom fR' := RingHom.isLocalHom_comp eRv.toRingHom fR
  have hcomp_R : (algebraMap S Kv).comp fR' = (algebraMap ℚ Kv).comp (algebraMap R ℚ) := by
    refine IsLocalization.ringHom_ext v.asIdeal.primeCompl (RingHom.ext fun x ↦ ?_)
    simp only [RingHom.comp_apply, fR', RingEquiv.toRingHom_eq_coe]
    change (algebraMap S Kv) (eRv (fR (algebraMap (𝓞 ℚ) R x))) =
      (algebraMap ℚ Kv) ((IsLocalization.lift (M := v.asIdeal.primeCompl)
        (g := algebraMap (𝓞 ℚ) ℚ) _) (algebraMap (𝓞 ℚ) R x))
    rw [IsLocalization.lift_eq, IsLocalization.lift_eq]
    exact halg_int x
  refine ⟨fR', hfR'_loc, hcomp_R, fun ϖ hϖ ↦ ?_⟩
  have hϖ_nonunit : ¬ IsUnit ϖ := hϖ.not_isUnit
  have hϖ_ne : ϖ ≠ 0 := hϖ.ne_zero
  have hval_ϖ : v.valuation ℚ (algebraMap R ℚ ϖ) = WithZero.exp (-1 : ℤ) := by
    have hp_irred : Irreducible (algebraMap (𝓞 ℚ) R (p : 𝓞 ℚ)) := by
      have hmax : IsLocalRing.maximalIdeal R = Ideal.span {algebraMap (𝓞 ℚ) R (p : 𝓞 ℚ)} := by
        rw [← Localization.AtPrime.map_eq_maximalIdeal]
        refine le_antisymm ?_ ?_
        · rw [Ideal.map_le_iff_le_comap]
          intro a ha
          rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal,
            Ideal.mem_span_singleton] at ha
          obtain ⟨c, rfl⟩ := ha
          rw [Ideal.mem_comap, map_mul]
          exact Ideal.mul_mem_right _ _ (Ideal.subset_span rfl)
        · rw [Ideal.span_singleton_le_iff_mem]
          refine Ideal.mem_map_of_mem _ ?_
          rw [← Rat.RingOfIntegers.ideal_span_absNorm_eq_self v.asIdeal]
          exact Ideal.subset_span rfl
      exact (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr hmax
    obtain ⟨u, hu⟩ := IsDiscreteValuationRing.associated_of_irreducible R hp_irred hϖ
    have hu_val : v.valuation ℚ (algebraMap R ℚ (u : R)) = 1 := by
      obtain ⟨a, s, ha⟩ := IsLocalization.exists_mk'_eq v.asIdeal.primeCompl (u : R)
      have ha_not : a ∉ v.asIdeal := by
        intro hamem
        have hmem_max : (u : R) ∈ IsLocalRing.maximalIdeal R := by
          rw [← ha, ← Localization.AtPrime.map_eq_maximalIdeal]
          exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hamem)
        exact IsLocalRing.notMem_maximalIdeal.mpr u.isUnit hmem_max
      have hs0 : algebraMap (𝓞 ℚ) ℚ s.val ≠ 0 := by
        intro h0
        have : s.val = 0 := (FaithfulSMul.algebraMap_injective (𝓞 ℚ) ℚ) (by simpa using h0)
        exact s.property (this ▸ v.asIdeal.zero_mem)
      have hq : algebraMap R ℚ (u : R) = algebraMap (𝓞 ℚ) ℚ a / algebraMap (𝓞 ℚ) ℚ s.val := by
        rw [eq_div_iff hs0]
        have hspec := congrArg (algebraMap R ℚ) (ha ▸ IsLocalization.mk'_spec' R a s)
        rw [map_mul, ← IsScalarTower.algebraMap_apply (𝓞 ℚ) R ℚ,
          ← IsScalarTower.algebraMap_apply (𝓞 ℚ) R ℚ, mul_comm] at hspec
        exact hspec
      rw [hq, map_div₀, v.valuation_of_algebraMap, v.valuation_of_algebraMap,
        v.intValuation_eq_one_iff.mpr ha_not, v.intValuation_eq_one_iff.mpr s.property, div_one]
    have hmul : algebraMap R ℚ ϖ = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) * algebraMap R ℚ (u : R) := by
      rw [← hu, map_mul, ← IsScalarTower.algebraMap_apply (𝓞 ℚ) R ℚ]
    rw [hmul, map_mul, hu_val, mul_one]
    have hp_gen : (p : 𝓞 ℚ) = (Rat.HeightOneSpectrum.natGenerator v : 𝓞 ℚ) := by
      rw [show p = Ideal.absNorm v.asIdeal from rfl, Rat.HeightOneSpectrum.absNorm_asIdeal]
    rw [hp_gen, map_natCast]
    exact Rat.HeightOneSpectrum.valuation_natGenerator v
  have hval_S_eq : ∀ x : R,
      Valued.v ((algebraMap S Kv (fR' x)) : Kv) = v.valuation ℚ (algebraMap R ℚ x) := fun x ↦ by
    have h1 : algebraMap S Kv (fR' x) = algebraMap ℚ Kv (algebraMap R ℚ x) :=
      RingHom.congr_fun hcomp_R x
    rw [h1, hval_alg]
  have hϖS : Irreducible (fR' ϖ) := by
    rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
    have hnu : ¬ IsUnit (fR' ϖ) := fun hu ↦ hϖ_nonunit (isUnit_of_map_unit fR' ϖ hu)
    have hne : fR' ϖ ≠ 0 := by
      intro h0
      have := hval_S_eq ϖ
      rw [h0, map_zero, map_zero, hval_ϖ] at this
      exact WithZero.exp_ne_zero this.symm
    refine le_antisymm ?_ ?_
    · intro y hy
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy
      rw [Ideal.mem_span_singleton]
      by_cases hy0 : y = 0
      · exact ⟨0, by simp [hy0]⟩
      · have hy_lt : Valued.v (algebraMap S Kv y) < 1 := by
          have heq := ValuativeRel.isEquiv (Valued.v (R := Kv)) (ValuativeRel.valuation Kv)
          rw [← map_one (Valued.v (R := Kv)), heq.lt_iff_lt, map_one]
          exact Valuation.Integer.not_isUnit_iff_valuation_lt_one.mp hy
        have hq_le : Valued.v (algebraMap S Kv y / algebraMap S Kv (fR' ϖ)) ≤ 1 := by
          rw [map_div₀, hval_S_eq ϖ, hval_ϖ]
          have hy_ne : Valued.v (algebraMap S Kv y) ≠ 0 := by
            intro h0
            have := (Valuation.zero_iff _).mp h0
            exact hy0 ((IsFractionRing.injective S Kv) (by simpa using this))
          obtain ⟨m, hm⟩ := WithZero.ne_zero_iff_exists.mp hy_ne
          rw [← hm] at hy_lt ⊢
          have hm_le : m ≤ Multiplicative.ofAdd (-1 : ℤ) := by
            change Multiplicative.toAdd m ≤ -1
            have hlt0 : Multiplicative.toAdd m < 0 := WithZero.coe_lt_coe.mp hy_lt
            omega
          change ((m : WithZero (Multiplicative ℤ)) /
            ((Multiplicative.ofAdd (-1 : ℤ) : Multiplicative ℤ) :
              WithZero (Multiplicative ℤ))) ≤ 1
          rw [← WithZero.coe_div, ← WithZero.coe_one, WithZero.coe_le_coe]
          exact div_le_one'.mpr hm_le
        have hmem_S : algebraMap S Kv y / algebraMap S Kv (fR' ϖ) ∈
            (ValuativeRel.valuation Kv).integer := by
          rw [Valuation.mem_integer_iff]
          have heq := ValuativeRel.isEquiv (Valued.v (R := Kv)) (ValuativeRel.valuation Kv)
          rw [← map_one (ValuativeRel.valuation Kv), ← heq, map_one]
          exact hq_le
        refine ⟨⟨algebraMap S Kv y / algebraMap S Kv (fR' ϖ), hmem_S⟩, ?_⟩
        apply IsFractionRing.injective S Kv
        rw [map_mul]
        have hfne : algebraMap S Kv (fR' ϖ) ≠ 0 := fun h0 ↦
          hne ((IsFractionRing.injective S Kv) (by simpa using h0))
        exact (mul_div_cancel₀ _ hfne).symm
    · rw [Ideal.span_singleton_le_iff_mem, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      exact hnu
  refine ⟨hϖS, fun n x ↦ ⟨fun hdvd ↦ ?_, fun hdvd ↦ by
    rw [← map_pow]; exact map_dvd fR' hdvd⟩⟩
  by_cases hx0 : x = 0
  · simp [hx0]
  · obtain ⟨k, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    have hkn : n ≤ k := by
      obtain ⟨c, hc⟩ := hdvd
      have hc0 : c ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hc
        exact hx0 (by
          have : fR' (u * ϖ ^ k) = 0 := hc
          have hval0 := hval_S_eq (u * ϖ ^ k)
          rw [this, map_zero, map_zero] at hval0
          have := (Valuation.zero_iff _).mp hval0.symm
          exact (IsFractionRing.injective R ℚ) (by simpa using this))
      let uS : Sˣ := Units.map fR'.toMonoidHom u
      have huS : fR' (u : R) = (uS : S) := rfl
      have hval_c := congrArg (IsDiscreteValuationRing.addVal S) hc
      rw [map_mul, map_pow, huS, AddValuation.map_mul, AddValuation.map_pow,
        AddValuation.map_mul, AddValuation.map_pow,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit uS,
        IsDiscreteValuationRing.addVal_uniformizer hϖS, zero_add] at hval_c
      obtain ⟨m, hm⟩ : ∃ m : ℕ, IsDiscreteValuationRing.addVal S c = m :=
        ⟨(IsDiscreteValuationRing.addVal S c).untop (by
          intro htop; exact hc0 ((IsDiscreteValuationRing.addVal_eq_top_iff).mp htop)),
         (WithTop.coe_untop _ _).symm⟩
      rw [hm] at hval_c
      have hnat : k = n + m := by
        have h1 : (k : ℕ∞) = ((n + m : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using hval_c
        exact ENat.natCast_inj.mp h1
      omega
    refine ⟨u * ϖ ^ (k - n), ?_⟩
    rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hkn]

/-- At every height-one prime $v \nmid \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$ of norm $p$,
the minimal model of $E$ over $\mathcal{O}_{\mathbb{Q},v}$ has good reduction, its Frobenius trace
equals `E.LFunction p`, and $|a_p(E)| \le 2\sqrt{p}$ (proved under standard Lean axioms). -/
theorem rat_goodReduction_frobeniusTrace_and_hasse (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hndvd : ¬ v.asIdeal ∣ E.algorithmicConductor (𝓞 ℚ)) :
    let R := Localization.AtPrime v.asIdeal
    let p := Ideal.absNorm v.asIdeal
    (E.minimal R).HasGoodReduction R ∧
    ((E.minimal R).reduction R).frobeniusTrace = E.LFunction p ∧
    |(E.LFunction p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
  intro R p
  let Kv := v.adicCompletion ℚ
  let S := ↥(ValuativeRel.valuation Kv).integer
  have hp_eq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    rw [show p = Ideal.absNorm v.asIdeal from rfl, Rat.HeightOneSpectrum.absNorm_asIdeal]
    rfl
  have hL : E.LFunction p = (((E.baseChange Kv).minimal S).reduction S).frobeniusTrace := by
    rw [← hp_eq]
    exact WeierstrassCurve.LFunction_primesEquiv_eq_frobeniusTrace E v
  have hcard_R : Nat.card (IsLocalRing.ResidueField R) = p := by
    let e1 : 𝓞 ℚ ⧸ v.asIdeal ≃+* IsLocalRing.ResidueField R :=
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).toRingEquiv
    rw [Nat.card_congr e1.symm.toEquiv]
    exact (Ideal.absNorm_eq_natCard v.asIdeal).symm
  have hcard_S : Nat.card (IsLocalRing.ResidueField S) = p := by
    rw [Nat.card_congr v.residueFieldEquivAdicCompletion.symm.toEquiv]
    exact (Ideal.absNorm_eq_natCard v.asIdeal).symm
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Finite (IsLocalRing.ResidueField R) :=
    Finite.of_equiv (𝓞 ℚ ⧸ v.asIdeal)
      (IsLocalization.AtPrime.equivQuotMaximalIdeal v.asIdeal R).toEquiv
  have : Finite (IsLocalRing.ResidueField S) :=
    Finite.of_equiv (𝓞 ℚ ⧸ v.asIdeal) v.residueFieldEquivAdicCompletion.toEquiv
  obtain ⟨fR', hfR'_loc, hcomp_R, -⟩ := localCompletionHom v
  let _ : Algebra R S := fR'.toAlgebra
  have hgoodR : (E.minimal R).HasGoodReduction R :=
    not_not.mp ((E.dvd_algorithmicConductor_iff v).not.mp hndvd)
  have hgoodKv : ((E.minimal R).baseChange Kv).HasGoodReduction S :=
    WeierstrassCurve.HasGoodReduction.baseChange R S hcomp_R hgoodR
  have : ((E.minimal R).baseChange Kv).IsMinimal S := hgoodKv.toIsMinimal
  have : ((E.minimal R).baseChange Kv).IsElliptic := hgoodKv.isElliptic
  have hred_base : ((E.minimal R).baseChange Kv).reduction S =
      ((E.minimal R).reduction R).baseChange (IsLocalRing.ResidueField S) :=
    WeierstrassCurve.reduction_baseChange R S hcomp_R (E.minimal R)
  have htr_base : (((E.minimal R).baseChange Kv).reduction S).frobeniusTrace =
      ((E.minimal R).reduction R).frobeniusTrace := by
    let fRes : IsLocalRing.ResidueField R →+* IsLocalRing.ResidueField S :=
      IsLocalRing.ResidueField.map fR'
    let eRes : IsLocalRing.ResidueField R ≃+* IsLocalRing.ResidueField S :=
      RingEquiv.ofBijective fRes (Function.Injective.bijective_of_nat_card_le fRes.injective
        (by rw [hcard_R, hcard_S]))
    rw [hred_base]
    exact frobeniusTrace_map_ringEquiv eRes ((E.minimal R).reduction R)
  obtain ⟨C, hCE⟩ := E.exists_smul_eq_minimal R
  obtain ⟨C', hC'⟩ := (E.baseChange Kv).exists_smul_eq_minimal S
  have hlink : (C' * (C.baseChange Kv)⁻¹) • ((E.minimal R).baseChange Kv) =
      (E.baseChange Kv).minimal S := by
    rw [← hCE, weierstrass_baseChange_smul, mul_smul, inv_smul_smul, hC']
  obtain ⟨Cres, hCres⟩ :=
    WeierstrassCurve.exists_smul_reduction_eq_of_isMinimal_smul S _ hlink
  have htr_eq : ((E.minimal R).reduction R).frobeniusTrace = E.LFunction p := by
    rw [hL, ← hCres, WeierstrassCurve.variableChange_frobeniusTrace, htr_base]
  have hhasse : |(E.LFunction p : ℝ)| ≤ 2 * Real.sqrt (p : ℝ) := by
    have hsqZ := WeierstrassCurve.frobeniusTrace_sq_le_four_mul_card
      ((E.minimal R).reduction R)
    rw [hcard_R, htr_eq] at hsqZ
    have hsqR : ((E.LFunction p : ℝ)) ^ 2 ≤ 4 * (p : ℝ) := by exact_mod_cast hsqZ
    have hle : |((E.LFunction p : ℝ))| ≤ Real.sqrt (4 * (p : ℝ)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsqR
    have h4 : Real.sqrt (4 * (p : ℝ)) = 2 * Real.sqrt (p : ℝ) := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact hle.trans_eq h4
  exact ⟨hgoodR, htr_eq, hhasse⟩

private lemma hasMultiplicativeReduction_iff_of_isMinimal_smul {R : Type*} [CommRing R]
    [IsDomain R] [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K]
    [IsFractionRing R K] {W₁ W₂ : WeierstrassCurve K} (h₁ : W₁.IsMinimal R) (h₂ : W₂.IsMinimal R)
    [W₁.IsElliptic] (U : WeierstrassCurve.VariableChange K) (hU : U • W₁ = W₂) :
    W₂.HasMultiplicativeReduction R ↔ W₁.HasMultiplicativeReduction R := by
  have hΔ := WeierstrassCurve.valuation_Δ_eq_of_isMinimal_smul R U hU
  have hc4 := WeierstrassCurve.valuation_c₄_eq_of_isMinimal_smul R U hU
  exact ⟨fun hm ↦ ⟨hΔ ▸ hm.badReduction, hc4 ▸ hm.multiplicativeReduction⟩,
    fun hm ↦ ⟨hΔ.symm ▸ hm.badReduction, hc4.symm ▸ hm.multiplicativeReduction⟩⟩

/-- At every height-one prime $v \mid \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$ of norm $p$,
$a_p(E) = 0$ if $v^2 \mid \mathfrak{N}_{\mathcal{O}_{\mathbb{Q}}}(E)$ and $a_p(E) \in \{1, -1\}$
otherwise (proved under standard Lean axioms). -/
theorem rat_badReduction_LFunction_eq (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hdvd : v.asIdeal ∣ E.algorithmicConductor (𝓞 ℚ)) :
    let p := Ideal.absNorm v.asIdeal
    (v.asIdeal ^ 2 ∣ E.algorithmicConductor (𝓞 ℚ) → E.LFunction p = 0) ∧
    (¬ v.asIdeal ^ 2 ∣ E.algorithmicConductor (𝓞 ℚ) → E.LFunction p = 1 ∨ E.LFunction p = -1) := by
  intro p
  let R := Localization.AtPrime v.asIdeal
  let Kv := v.adicCompletion ℚ
  let S := ↥(ValuativeRel.valuation Kv).integer
  have hp_eq : (Rat.HeightOneSpectrum.primesEquiv v : ℕ) = p := by
    rw [show p = Ideal.absNorm v.asIdeal from rfl, Rat.HeightOneSpectrum.absNorm_asIdeal]
    rfl
  have hL : E.LFunction p = (((E.baseChange Kv).minimal S).reduction S).frobeniusTrace := by
    rw [← hp_eq]
    exact WeierstrassCurve.LFunction_primesEquiv_eq_frobeniusTrace E v
  have : Finite (𝓞 ℚ ⧸ v.asIdeal) := Ideal.finiteQuotientOfFreeOfNeBot v.asIdeal v.ne_bot
  have : Finite (IsLocalRing.ResidueField S) :=
    Finite.of_equiv (𝓞 ℚ ⧸ v.asIdeal) v.residueFieldEquivAdicCompletion.toEquiv
  obtain ⟨fR', hfR'_loc, hcomp_R, hfR'_dvd⟩ := localCompletionHom v
  obtain ⟨W', D, ϖ, -, hD, hϖ, hterm⟩ := E.exists_isTateTerminal_reductionSymbol R
  obtain ⟨hϖS, hdiv⟩ := hfR'_dvd ϖ hϖ
  have htermS : (W'.map fR').IsTateTerminal (fR' ϖ) (E.reductionSymbol R) :=
    (WeierstrassCurve.isTateTerminal_map_iff fR' hdiv).mpr hterm
  have hW'Q_ell : (W'.baseChange ℚ).IsElliptic := by
    rw [← hD]; infer_instance
  let _ : Algebra R Kv := ((algebraMap ℚ Kv).comp (algebraMap R ℚ)).toAlgebra
  have hcomm_S : (algebraMap S Kv).comp fR' = algebraMap R Kv := hcomp_R
  have hbase_Kv : W'.baseChange Kv = (D.baseChange Kv) • (E.baseChange Kv) := by
    have h1 : W'.baseChange Kv = (W'.baseChange ℚ).baseChange Kv := by
      ext <;> rfl
    rw [h1, ← hD, weierstrass_baseChange_smul]
  have hW'Kv_ell : (W'.baseChange Kv).IsElliptic := by
    rw [hbase_Kv]; infer_instance
  have h1S := WeierstrassCurve.IsTateTerminal.hasAdditiveReduction_minimal_baseChange_iff
    (R := S) (K := Kv) (A := R) (φ := fR') (W₀ := W') hcomm_S 1 hϖS (by simpa using htermS)
  have h2S := WeierstrassCurve.IsTateTerminal.hasMultiplicativeReduction_minimal_baseChange_iff
    (R := S) (K := Kv) (A := R) (φ := fR') (W₀ := W') hcomm_S 1 hϖS (by simpa using htermS)
  obtain ⟨C₁, hC₁⟩ := (E.baseChange Kv).exists_smul_eq_minimal S
  obtain ⟨C₂, hC₂⟩ := (W'.baseChange Kv).exists_smul_eq_minimal S
  have hlinkS : (C₁ * (D.baseChange Kv)⁻¹ * C₂⁻¹) • ((W'.baseChange Kv).minimal S) =
      (E.baseChange Kv).minimal S := by
    rw [← hC₂, ← hC₁, hbase_Kv, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  have : ((W'.baseChange Kv).minimal S).IsElliptic := (W'.baseChange Kv).isElliptic_minimal S
  have h1R := WeierstrassCurve.IsTateTerminal.hasAdditiveReduction_minimal_baseChange_iff
    (R := R) (K := ℚ) (A := R) (φ := RingHom.id R) (W₀ := W') rfl 1 hϖ (by simpa using hterm)
  have h2R := WeierstrassCurve.IsTateTerminal.hasMultiplicativeReduction_minimal_baseChange_iff
    (R := R) (K := ℚ) (A := R) (φ := RingHom.id R) (W₀ := W') rfl 1 hϖ (by simpa using hterm)
  obtain ⟨D₁, hD₁⟩ := E.exists_smul_eq_minimal R
  obtain ⟨D₂, hD₂⟩ := (W'.baseChange ℚ).exists_smul_eq_minimal R
  have hlinkR : (D₁ * D⁻¹ * D₂⁻¹) • ((W'.baseChange ℚ).minimal R) = E.minimal R := by
    rw [← hD₂, ← hD₁, ← hD, mul_smul, mul_smul, inv_smul_smul, inv_smul_smul]
  have : ((W'.baseChange ℚ).minimal R).IsElliptic := (W'.baseChange ℚ).isElliptic_minimal R
  constructor
  · intro hsq
    have hge2 : 2 ≤ E.algorithmicOggExponent R :=
      (WeierstrassCurve.pow_dvd_algorithmicConductor_iff E v 2).mp hsq
    have haddR : (E.minimal R).HasAdditiveReduction R :=
      (WeierstrassCurve.two_le_algorithmicOggExponent_iff E).mp hge2
    have hsym := h1R.mp
      ((WeierstrassCurve.hasAdditiveReduction_iff_of_isMinimal_smul R _ hlinkR).mp haddR)
    have haddS : ((E.baseChange Kv).minimal S).HasAdditiveReduction S :=
      (WeierstrassCurve.hasAdditiveReduction_iff_of_isMinimal_smul S _ hlinkS).mpr (h1S.mpr hsym)
    rw [hL]
    exact haddS.frobeniusTrace_reduction_eq_zero S
  · intro hnsq
    have hge1 : 1 ≤ E.algorithmicOggExponent R :=
      (WeierstrassCurve.pow_dvd_algorithmicConductor_iff E v 1).mp (by simpa using hdvd)
    have hlt2 : ¬ 2 ≤ E.algorithmicOggExponent R := fun h2 ↦
      hnsq ((WeierstrassCurve.pow_dvd_algorithmicConductor_iff E v 2).mpr h2)
    have heq1 : E.algorithmicOggExponent R = 1 := by omega
    have hmultR : (E.minimal R).HasMultiplicativeReduction R :=
      (WeierstrassCurve.algorithmicOggExponent_eq_one_iff E).mp heq1
    have hsym := h2R.mp
      ((hasMultiplicativeReduction_iff_of_isMinimal_smul inferInstance inferInstance _ hlinkR).mp
        hmultR)
    have hmultS : ((E.baseChange Kv).minimal S).HasMultiplicativeReduction S :=
      (hasMultiplicativeReduction_iff_of_isMinimal_smul inferInstance inferInstance _ hlinkS).mpr
        (h2S.mpr hsym)
    rw [hL]
    by_cases hsplit : ((E.baseChange Kv).minimal S).HasSplitMultiplicativeReduction S
    · left; exact hsplit.frobeniusTrace_reduction_eq_one S
    · right; exact hmultS.frobeniusTrace_reduction_eq_neg_one S hsplit

end ConductorAndLocalBridge

end PaperLib.HilbertModular
