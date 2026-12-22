module

public import PaperLib.RingTheory.Perfectoid.IntegralPermanence.Permanence
public import PaperLib.RingTheory.Perfectoid.IntegralPermanence.PreTilt
public import TauCeti.RingTheory.WittVector.Quotient

import TauCeti.RingTheory.Teichmuller

/-!
# Distinguished Witt Quotients, Integral Untilts, and Canonical Tilt Recovery

Fix a prime `p`. For a `(ϖ)`-adically complete perfect `𝔽_p`-algebra `S` and a distinguished Witt
vector `ξ ∈ WittVector p S` with `ξ.coeff 0 ∈ (Ideal.span {ϖ}).radical`, set
`A := WittVector p S ⧸ Ideal.span {ξ}`. Building on `TauCeti.RingTheory.WittVector.Quotient`
(`Ideal.wittVectorQuotientPEquiv`), `TauCeti.RingTheory.Perfectoid.Integral.Tilt`
(`IsIntegralPerfectoid.isAdicComplete_span_coeff_zero`), and
`TauCeti.RingTheory.Perfectoid.Integral.Untilt` (`Ideal.equivPreTiltQuotient`,
`WittVector.IsDistinguished.isIntegralPerfectoid_quotient`), this module formalizes the remaining
unfolding, nonunit, converse-reconstruction, and witness results:

1. **Radical principal completeness & `Perfection` quotient ring isomorphism**:
   `(ϖ)`-adic completeness passes to any `a ∈ (Ideal.span {ϖ}).radical`
   (`IsAdicComplete.span_singleton_of_mem_radical`), and `Perfection.quotientMulEquiv p I` upgrades
   in characteristic `p` to `Perfection.modIdealRingEquiv p I`.
2. **Mod-`p` nonunit & characteristic-`p` properties of `W(S) ⧸ (ξ)`**:
   `(p : A)` is a unit iff `ϖ` is a unit (`WittVector.IsDistinguished.isUnit_natCast_quotient_iff`),
   `S ⧸ Ideal.span {ξ.coeff 0}` has characteristic `p` under `[Fact ¬IsUnit (p : A)]`, and
   reduction of `I.equivPreTiltQuotient.symm` modulo `I.map constantCoeff` agrees with
   `I.wittVectorQuotientPEquiv (PreTilt.coeff 0 x)` (`Ideal.mk_equivPreTiltQuotient_symm`).
3. **Quotient equivalence `W(PreTilt B p) ⧸ ker θ_B ≃+* B` & converse reconstruction**:
   for integral perfectoid `B` with `¬IsUnit (p : B)` and `ker θ_B = (η)`, `PreTilt B p` is
   `(η.coeff 0)`-adically complete, `η` is distinguished, and `W(PreTilt B p) ⧸ (η) ≃+* B`,
   witnessed nontrivially in mixed characteristic on `PreTilt (powerBoundedSubring ℂ_[p]) p`.

## Main declarations

* `IsAdicComplete.span_singleton_of_mem_radical`, `Perfection.modIdealRingEquiv`
* `WittVector.IsDistinguished.span_pair_p_eq`,
  `WittVector.IsDistinguished.map_span_p_teichmuller_coeff_zero`,
  `WittVector.IsDistinguished.isUnit_natCast_quotient_iff`,
  `WittVector.IsDistinguished.not_isUnit_natCast_quotient_iff`,
  `WittVector.IsDistinguished.not_isUnit_natCast_quotient`,
  `WittVector.IsDistinguished.fact_not_isUnit_natCast_quotient`,
  `WittVector.IsDistinguished.charP_quotient_coeff_zero`,
  `WittVector.IsDistinguished.quotientKerFontaineThetaQuotientEquiv`
* `Ideal.mk_equivPreTiltQuotient_symm`
* `TauCeti.Perfectoid.IsIntegralPerfectoid.quotientKerFontaineThetaEquiv`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.quotientSpanFontaineThetaEquiv`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.untilt_converse_of_ker_fontaineTheta_eq_span`,
  `TauCeti.Perfectoid.exists_nontrivial_untilt_and_preTilt_recovery`

## References

* Gessica Alecci, Ihsane Hadeg, Franziska Jahnke, Margarete Ketelsen, Isabella Negrini,
  *Definability via the tilting correspondence*, arXiv:2605.23466 (2026) (source licensed under
  CC BY 4.0).
-/

public section

open Ideal

/-! ### Radical principal completeness and `Perfection` quotient ring isomorphism -/

/-- If a commutative ring `R` is `(ϖ)`-adically complete and separated and `a` lies in the radical
of `Ideal.span {ϖ}`, then `R` is `(a)`-adically complete and separated. -/
theorem IsAdicComplete.span_singleton_of_mem_radical {R : Type*} [CommRing R] {ϖ a : R}
    [IsAdicComplete (span {ϖ}) R] (ha : a ∈ (span {ϖ}).radical) :
    IsAdicComplete (span {a}) R := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact IsAdicComplete.of_subsingleton _ _
  obtain ⟨m, hm⟩ := ha
  rcases eq_or_ne m 0 with rfl | hm0
  · rw [pow_zero] at hm
    obtain ⟨c, hc⟩ := mem_span_singleton.mp hm
    exact (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ)
      (isUnit_iff_exists_inv.mpr ⟨c, hc.symm⟩)).elim
  · have : IsAdicComplete (span {a ^ m}) R := IsAdicComplete.span_singleton_of_mem hm
    rw [← span_singleton_pow] at this
    exact IsAdicComplete.of_pow_le_of_pow_le (I := span {a} ^ m) (k := m) (l := 1) le_rfl
      ((pow_one _).trans_le (Ideal.pow_le_self hm0))

namespace Perfection

section QuotientRingEquiv

variable (p : ℕ) [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] (I : Ideal R)
  [CharP (R ⧸ I) p] [IsAdicComplete I R]

/-- Over an `I`-adically complete `𝔽_p`-algebra `R` whose quotient `R ⧸ I` has characteristic `p`,
coordinatewise reduction modulo `I` upgrades `Perfection.quotientMulEquiv p I` to a ring
isomorphism `Perfection R p ≃+* Perfection (R ⧸ I) p` with inverse given by Teichmüller lifts. -/
noncomputable def modIdealRingEquiv : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  { quotientMulEquiv p I with
    map_add' := (map p (Ideal.Quotient.mk I)).map_add }

/-- Unfolding characterization of the underlying ring homomorphism of
`Perfection.modIdealRingEquiv`. -/
theorem modIdealRingEquiv_def :
    (modIdealRingEquiv p I).toRingHom = map p (Ideal.Quotient.mk I) := by rfl

/-- The underlying multiplicative equivalence of `Perfection.modIdealRingEquiv p I` is
`Perfection.quotientMulEquiv p I`. -/
@[simp, grind =]
theorem toMulEquiv_modIdealRingEquiv :
    (modIdealRingEquiv p I : Perfection R p ≃* Perfection (R ⧸ I) p) =
      quotientMulEquiv p I := by rfl

variable {p I}

/-- The `n`-th coordinate of `Perfection.modIdealRingEquiv p I x` is the quotient class of the
`n`-th coordinate of `x`. -/
@[simp, grind =]
theorem coeff_modIdealRingEquiv (x : Perfection R p) (n : ℕ) :
    coeff (R ⧸ I) p n (modIdealRingEquiv p I x) = Ideal.Quotient.mk I (coeff R p n x) := by rfl

/-- Evaluating the zeroth coordinate of `(Perfection.modIdealRingEquiv p I).symm` recovers the
Teichmüller lift `Perfection.teichmuller₀ p I`. -/
@[grind =]
theorem coeff_zero_modIdealRingEquiv_symm (x : Perfection (R ⧸ I) p) :
    coeff R p 0 ((modIdealRingEquiv p I).symm x) = teichmuller₀ p I x :=
  coeff_zero_symm_quotientMulEquiv x

/-- The `n`-th coordinate of `(Perfection.modIdealRingEquiv p I).symm x` is the Teichmüller lift
applied to the `n`-th iterated `p`-th root of `x`. -/
@[simp, grind =]
theorem coeff_modIdealRingEquiv_symm (x : Perfection (R ⧸ I) p) (n : ℕ) :
    coeff R p n ((modIdealRingEquiv p I).symm x) =
      teichmuller₀ p I ((pthRootMonoidHom (R ⧸ I) p)^[n] x) :=
  coeffMonoidHom_symm_quotientMulEquiv x n

end QuotientRingEquiv

end Perfection

/-! ### Distinguished Witt quotients and canonical tilt recovery -/

namespace WittVector.IsDistinguished

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]
  {ϖ : S} {ξ : WittVector p S}

local notation "𝕎" => WittVector p

/-- For a distinguished Witt vector `ξ = [ξ₀] + p u` over a perfect `𝔽_p`-algebra `S`, the ideal
`(ξ, p)` of `𝕎 S` coincides with `(p, [ξ₀])`. -/
theorem span_pair_p_eq (hξ : ξ.IsDistinguished) :
    span {ξ, (p : 𝕎 S)} = span {(p : 𝕎 S), teichmuller p (ξ.coeff 0)} := by
  obtain ⟨u, hu⟩ := isDistinguished_iff_exists_unit.mp hξ
  ext w
  simp only [mem_span_pair]
  exact ⟨fun ⟨a, b, hw⟩ ↦ ⟨a * u + b, a, by linear_combination hw - a * hu⟩,
    fun ⟨a, b, hw⟩ ↦ ⟨b, a - b * u, by linear_combination hw + b * hu⟩⟩

/-- In the quotient `𝕎 S ⧸ (ξ)` by a distinguished Witt vector `ξ`, the image of `(p, [ξ₀])` is
the principal ideal `(p)`. -/
theorem map_span_p_teichmuller_coeff_zero (hξ : ξ.IsDistinguished) :
    (span {(p : 𝕎 S), teichmuller p (ξ.coeff 0)}).map (Ideal.Quotient.mk (span {ξ})) =
      span {(p : 𝕎 S ⧸ span {ξ})} := by
  rw [← hξ.span_pair_p_eq, map_span, Set.image_pair, Ideal.Quotient.mk_singleton_self,
    span_insert_zero, map_natCast]

/-- Over a `(ϖ)`-adically complete perfect `𝔽_p`-algebra `S`, `(p : 𝕎 S ⧸ (ξ))` is a unit if and
only if `ϖ` is a unit of `S`. -/
theorem isUnit_natCast_quotient_iff (_hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    IsUnit (p : 𝕎 S ⧸ span {ξ}) ↔ IsUnit ϖ := by
  constructor
  · intro hp
    have hsubA : Subsingleton (ModP (𝕎 S ⧸ span {ξ}) p) :=
      Ideal.Quotient.subsingleton_iff.mpr
        (Ideal.eq_top_of_isUnit_mem _ (mem_span_singleton_self _) hp)
    have hsubS : Subsingleton (S ⧸ (span {ξ}).map (constantCoeff : 𝕎 S →+* S)) :=
      (span {ξ}).wittVectorQuotientPEquiv.symm.injective.subsingleton
    have hmap : (span {ξ}).map (constantCoeff : 𝕎 S →+* S) = span {ξ.coeff 0} := by
      simp [Ideal.map_span]
    have hu0 : IsUnit (ξ.coeff 0) :=
      span_singleton_eq_top.mp (hmap ▸ Ideal.Quotient.subsingleton_iff.mp hsubS)
    obtain ⟨m, hm⟩ := hξ₀
    exact isUnit_of_dvd_unit (mem_span_singleton.mp hm) (hu0.pow m)
  · intro hϖ
    have : Subsingleton S := by
      by_contra hnt
      rw [not_subsingleton_iff_nontrivial] at hnt
      exact IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ) hϖ
    have : Subsingleton (𝕎 S) :=
      (WittVector.teichmullerCoeff_injective (p := p) (R := S)).subsingleton
    have : Subsingleton (𝕎 S ⧸ span {ξ}) :=
      Ideal.Quotient.subsingleton_iff.mpr (Subsingleton.elim _ _)
    exact isUnit_of_subsingleton _

/-- Over a `(ϖ)`-adically complete perfect `𝔽_p`-algebra `S`, `(p : 𝕎 S ⧸ (ξ))` is a nonunit if and
only if `ϖ` is a nonunit of `S`. -/
theorem not_isUnit_natCast_quotient_iff (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] :
    ¬IsUnit (p : 𝕎 S ⧸ span {ξ}) ↔ ¬IsUnit ϖ :=
  (hξ.isUnit_natCast_quotient_iff hξ₀).not

/-- Over a nontrivial `(ϖ)`-adically complete perfect `𝔽_p`-algebra `S`, `(p : 𝕎 S ⧸ (ξ))` is not a
unit. -/
theorem not_isUnit_natCast_quotient (hξ : ξ.IsDistinguished) (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical)
    [IsAdicComplete (span {ϖ}) S] [Nontrivial S] :
    ¬IsUnit (p : 𝕎 S ⧸ span {ξ}) :=
  (hξ.not_isUnit_natCast_quotient_iff hξ₀).mpr
    (IsAdicComplete.not_isUnit_of_mem (mem_span_singleton_self ϖ))

/-- `Fact` wrapper for `not_isUnit_natCast_quotient` over a nontrivial `(ϖ)`-adically complete
perfect `𝔽_p`-algebra `S`. -/
theorem fact_not_isUnit_natCast_quotient (hξ : ξ.IsDistinguished)
    (hξ₀ : ξ.coeff 0 ∈ (span {ϖ}).radical) [IsAdicComplete (span {ϖ}) S] [Nontrivial S] :
    Fact ¬IsUnit (p : 𝕎 S ⧸ span {ξ}) :=
  ⟨hξ.not_isUnit_natCast_quotient hξ₀⟩

/-- When `p` is not a unit in `𝕎 S ⧸ (ξ)`, `S ⧸ (ξ₀)` has characteristic `p`. -/
theorem charP_quotient_coeff_zero (_hξ : ξ.IsDistinguished)
    [Fact ¬IsUnit (p : 𝕎 S ⧸ span {ξ})] :
    CharP (S ⧸ span {ξ.coeff 0}) p := by
  have : Nontrivial (ModP (𝕎 S ⧸ span {ξ}) p) := inferInstance
  have : Nontrivial (S ⧸ (span {ξ}).map (constantCoeff : 𝕎 S →+* S)) :=
    (span {ξ}).wittVectorQuotientPEquiv.symm.toEquiv.nontrivial
  have hmap : (span {ξ}).map (constantCoeff : 𝕎 S →+* S) = span {ξ.coeff 0} := by
    simp [Ideal.map_span]
  have : Nontrivial (S ⧸ span {ξ.coeff 0}) := hmap ▸ this
  exact (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).mpr
    (by rw [← map_natCast (Ideal.Quotient.mk _), CharP.cast_eq_zero S p, map_zero])

/-- Canonical ring isomorphism `𝕎 (PreTilt A p) ⧸ ker(θ_A) ≃+* A` for `A = 𝕎 S ⧸ (ξ)`. -/
noncomputable def quotientKerFontaineThetaQuotientEquiv (hξ : ξ.IsDistinguished)
    [IsAdicComplete (span {ξ.coeff 0}) S] [Fact ¬IsUnit (p : 𝕎 S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : 𝕎 S ⧸ span {ξ})}) (𝕎 S ⧸ span {ξ})] :
    𝕎 (PreTilt (𝕎 S ⧸ span {ξ}) p) ⧸
      RingHom.ker (WittVector.fontaineTheta (𝕎 S ⧸ span {ξ}) p) ≃+* 𝕎 S ⧸ span {ξ} :=
  have : TauCeti.Perfectoid.IsIntegralPerfectoid p (𝕎 S ⧸ span {ξ}) :=
    hξ.isIntegralPerfectoid_quotient
  RingHom.quotientKerEquivOfSurjective
    (TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
      (p := p) (A := 𝕎 S ⧸ span {ξ}))

/-- Unfolding characterization of
`WittVector.IsDistinguished.quotientKerFontaineThetaQuotientEquiv`. -/
theorem quotientKerFontaineThetaQuotientEquiv_def (hξ : ξ.IsDistinguished)
    [IsAdicComplete (span {ξ.coeff 0}) S] [Fact ¬IsUnit (p : 𝕎 S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : 𝕎 S ⧸ span {ξ})}) (𝕎 S ⧸ span {ξ})] :
    have : TauCeti.Perfectoid.IsIntegralPerfectoid p (𝕎 S ⧸ span {ξ}) :=
      hξ.isIntegralPerfectoid_quotient
    hξ.quotientKerFontaineThetaQuotientEquiv =
      RingHom.quotientKerEquivOfSurjective
        (TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineTheta
          (p := p) (A := 𝕎 S ⧸ span {ξ})) := by rfl

/-- Evaluating `quotientKerFontaineThetaQuotientEquiv` on the quotient class of `y` yields
`WittVector.fontaineTheta (𝕎 S ⧸ span {ξ}) p y`. -/
@[simp, grind =]
theorem quotientKerFontaineThetaQuotientEquiv_mk (hξ : ξ.IsDistinguished)
    [IsAdicComplete (span {ξ.coeff 0}) S] [Fact ¬IsUnit (p : 𝕎 S ⧸ span {ξ})]
    [IsAdicComplete (span {(p : 𝕎 S ⧸ span {ξ})}) (𝕎 S ⧸ span {ξ})]
    (y : 𝕎 (PreTilt (𝕎 S ⧸ span {ξ}) p)) :
    hξ.quotientKerFontaineThetaQuotientEquiv
        (Ideal.Quotient.mk (RingHom.ker (WittVector.fontaineTheta (𝕎 S ⧸ span {ξ}) p)) y) =
      WittVector.fontaineTheta (𝕎 S ⧸ span {ξ}) p y := by rfl

end WittVector.IsDistinguished

namespace Ideal

variable {p : ℕ} [Fact p.Prime] {S : Type*} [CommRing S] [CharP S p] [PerfectRing S p]

/-- Reducing `I.equivPreTiltQuotient.symm x` modulo `I.map constantCoeff` agrees with
`I.wittVectorQuotientPEquiv (PreTilt.coeff 0 x)`. -/
@[simp, grind =]
theorem mk_equivPreTiltQuotient_symm (I : Ideal (WittVector p S))
    [IsAdicComplete (I.map (WittVector.constantCoeff : WittVector p S →+* S)) S]
    [Fact ¬IsUnit (p : WittVector p S ⧸ I)] (x : PreTilt (WittVector p S ⧸ I) p) :
    Ideal.Quotient.mk (I.map (WittVector.constantCoeff : WittVector p S →+* S))
        (I.equivPreTiltQuotient.symm x) =
      I.wittVectorQuotientPEquiv (PreTilt.coeff 0 x) := by
  apply I.wittVectorQuotientPEquiv.symm.injective
  rw [I.wittVectorQuotientPEquiv_symm_mk, I.wittVectorQuotientPEquiv.symm_apply_apply]
  have h := I.equivPreTiltQuotient_coeff 0 (I.equivPreTiltQuotient.symm x)
  rw [Function.iterate_zero_apply, RingEquiv.apply_symm_apply] at h
  exact h.symm

end Ideal

/-! ### Converse reconstruction of integral perfectoid rings from `ker θ_B` -/

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

section Converse

variable {p : ℕ} [Fact p.Prime] {B : Type*} [CommRing B] [IsIntegralPerfectoid p B]
  [Fact ¬IsUnit (p : B)]

/-- For any integral perfectoid ring `B` at `p` with `¬IsUnit (p : B)`, Fontaine's surjective
homomorphism `θ_B` induces a canonical ring isomorphism
`WittVector p (PreTilt B p) ⧸ RingHom.ker (WittVector.fontaineTheta B p) ≃+* B`. -/
noncomputable def quotientKerFontaineThetaEquiv :
    WittVector p (PreTilt B p) ⧸ RingHom.ker (WittVector.fontaineTheta B p) ≃+* B :=
  RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := B))

/-- Unfolding characterization of
`TauCeti.Perfectoid.IsIntegralPerfectoid.quotientKerFontaineThetaEquiv`. -/
theorem quotientKerFontaineThetaEquiv_def :
    quotientKerFontaineThetaEquiv (p := p) (B := B) =
      RingHom.quotientKerEquivOfSurjective (surjective_fontaineTheta (p := p) (A := B)) := by rfl

/-- Evaluating `quotientKerFontaineThetaEquiv` on the quotient class of `w` yields
`WittVector.fontaineTheta B p w`. -/
@[simp, grind =]
theorem quotientKerFontaineThetaEquiv_mk (w : WittVector p (PreTilt B p)) :
    quotientKerFontaineThetaEquiv (p := p) (B := B)
        (Ideal.Quotient.mk (RingHom.ker (WittVector.fontaineTheta B p)) w) =
      WittVector.fontaineTheta B p w := by rfl

/-- For any integral perfectoid ring `B` at `p` with `¬IsUnit (p : B)` and any generator `η` of
`RingHom.ker (WittVector.fontaineTheta B p)`, Fontaine's homomorphism `θ_B` induces a canonical
ring isomorphism `WittVector p (PreTilt B p) ⧸ Ideal.span {η} ≃+* B`. -/
noncomputable def quotientSpanFontaineThetaEquiv {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    WittVector p (PreTilt B p) ⧸ span {η} ≃+* B :=
  (quotEquivOfEq hη.symm).trans (quotientKerFontaineThetaEquiv (p := p) (B := B))

/-- Unfolding characterization of
`TauCeti.Perfectoid.IsIntegralPerfectoid.quotientSpanFontaineThetaEquiv`. -/
theorem quotientSpanFontaineThetaEquiv_def {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    quotientSpanFontaineThetaEquiv hη =
      (quotEquivOfEq hη.symm).trans (quotientKerFontaineThetaEquiv (p := p) (B := B)) := by rfl

/-- Evaluating `quotientSpanFontaineThetaEquiv hη` on the quotient class of `w` yields
`WittVector.fontaineTheta B p w`. -/
@[simp, grind =]
theorem quotientSpanFontaineThetaEquiv_mk {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η})
    (w : WittVector p (PreTilt B p)) :
    quotientSpanFontaineThetaEquiv hη (Ideal.Quotient.mk (span {η}) w) =
      WittVector.fontaineTheta B p w := by
  rw [quotientSpanFontaineThetaEquiv_def, RingEquiv.trans_apply, quotEquivOfEq_mk,
    quotientKerFontaineThetaEquiv_mk]

/-- Combined converse reconstruction theorem: for every integral perfectoid ring `B` at `p` with
`¬IsUnit (p : B)` and every generator `η` of `RingHom.ker (WittVector.fontaineTheta B p)`,
`PreTilt B p` is `(η.coeff 0)`-adically complete and separated, `η` is distinguished in
`WittVector p (PreTilt B p)`, and `θ_B` induces `WittVector p (PreTilt B p) ⧸ Ideal.span {η} ≃+* B`.
-/
theorem untilt_converse_of_ker_fontaineTheta_eq_span {η : WittVector p (PreTilt B p)}
    (hη : RingHom.ker (WittVector.fontaineTheta B p) = span {η}) :
    IsAdicComplete (span {η.coeff 0}) (PreTilt B p) ∧
      η.IsDistinguished ∧
      ∃ e : WittVector p (PreTilt B p) ⧸ span {η} ≃+* B,
        ∀ w, e (Ideal.Quotient.mk (span {η}) w) = WittVector.fontaineTheta B p w :=
  ⟨isAdicComplete_span_coeff_zero hη,
    isDistinguished_of_ker_fontaineTheta_eq_span hη,
    quotientSpanFontaineThetaEquiv hη, quotientSpanFontaineThetaEquiv_mk hη⟩

end Converse

end TauCeti.Perfectoid.IsIntegralPerfectoid

/-! ### Nontrivial mixed-characteristic witness for untilt and tilt recovery -/

namespace TauCeti.Perfectoid

/-- Concrete nontrivial mixed-characteristic witness on
`S = PreTilt (powerBoundedSubring ℂ_[p]) p`: there exist `ϖ ∈ S` and a distinguished Witt vector
`ξ ∈ WittVector p S` with `ξ.coeff 0 ≠ 0` in `(Ideal.span {ϖ}).radical` such that `S` is nontrivial
and `(ϖ)`-adically complete, `A = WittVector p S ⧸ Ideal.span {ξ}` is nontrivial of mixed
characteristic (`(p : A) ≠ 0`, `¬IsUnit (p : A)`), `A` is integral perfectoid at `p`, and `S` is
canonically isomorphic to `PreTilt A p`. -/
theorem exists_nontrivial_untilt_and_preTilt_recovery (p : ℕ) [Fact p.Prime] :
    let O := TauCeti.Huber.powerBoundedSubring ℂ_[p]
    let : Fact ¬IsUnit (p : O) := ⟨IsIntegralPerfectoid.not_isUnit_natCast (p := p) (A := O)⟩
    let S := PreTilt O p
    Nontrivial S ∧
      ∃ (ϖ : S) (ξ : WittVector p S) (hpA : ¬IsUnit (p : WittVector p S ⧸ span {ξ})),
        let : Fact ¬IsUnit (p : WittVector p S ⧸ span {ξ}) := ⟨hpA⟩
        IsAdicComplete (span {ϖ}) S ∧
        ξ.IsDistinguished ∧
        ξ.coeff 0 ∈ (span {ϖ}).radical ∧
        ξ.coeff 0 ≠ 0 ∧
        Nontrivial (WittVector p S ⧸ span {ξ}) ∧
        (p : WittVector p S ⧸ span {ξ}) ≠ 0 ∧
        IsIntegralPerfectoid p (WittVector p S ⧸ span {ξ}) ∧
        Nonempty (S ≃+* PreTilt (WittVector p S ⧸ span {ξ}) p) := by
  let O := TauCeti.Huber.powerBoundedSubring ℂ_[p]
  have hpO : ¬IsUnit (p : O) := IsIntegralPerfectoid.not_isUnit_natCast (p := p) (A := O)
  let : Fact ¬IsUnit (p : O) := ⟨hpO⟩
  obtain ⟨ξ, hξ_ker⟩ := IsIntegralPerfectoid.isPrincipal_ker_fontaineTheta (p := p) (A := O)
  have hξ_dist : ξ.IsDistinguished :=
    IsIntegralPerfectoid.isDistinguished_of_ker_fontaineTheta_eq_span hξ_ker
  have hϖ_comp : IsAdicComplete (span {ξ.coeff 0}) (PreTilt O p) :=
    IsIntegralPerfectoid.isAdicComplete_span_coeff_zero hξ_ker
  have hξ0_rad : ξ.coeff 0 ∈ (span {ξ.coeff 0}).radical :=
    Ideal.le_radical (mem_span_singleton_self _)
  let eO : WittVector p (PreTilt O p) ⧸ span {ξ} ≃+* O :=
    IsIntegralPerfectoid.quotientSpanFontaineThetaEquiv hξ_ker
  have hntS : Nontrivial (PreTilt O p) :=
    CharP.nontrivial_of_char_ne_one (v := p) (Fact.out : p.Prime).ne_one
  have hntO : Nontrivial O := inferInstance
  have hntA : Nontrivial (WittVector p (PreTilt O p) ⧸ span {ξ}) := eO.toEquiv.nontrivial
  have hξ0_ne : ξ.coeff 0 ≠ 0 := by
    intro h0
    obtain ⟨u, hu⟩ := WittVector.isDistinguished_iff_exists_unit.mp hξ_dist
    rw [h0, WittVector.teichmuller_zero, zero_add] at hu
    have hp_mem :
        (p : WittVector p (PreTilt O p)) ∈ RingHom.ker (WittVector.fontaineTheta O p) := by
      rw [hξ_ker, mem_span_singleton]
      exact ⟨↑u⁻¹, by rw [hu, mul_assoc, u.mul_inv, mul_one]⟩
    rw [RingHom.mem_ker, map_natCast] at hp_mem
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (congrArg Subtype.val hp_mem : (p : ℂ_[p]) = 0)
  have hpA_ne : (p : WittVector p (PreTilt O p) ⧸ span {ξ}) ≠ 0 := by
    intro h0
    have hpO0 : (p : O) = 0 := by rw [← map_natCast eO, h0, map_zero]
    exact (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
      (congrArg Subtype.val hpO0 : (p : ℂ_[p]) = 0)
  let : IsAdicComplete (span {ξ.coeff 0}) (PreTilt O p) := hϖ_comp
  let : Nontrivial (PreTilt O p) := hntS
  have hpA : ¬IsUnit (p : WittVector p (PreTilt O p) ⧸ span {ξ}) :=
    hξ_dist.not_isUnit_natCast_quotient hξ0_rad
  let : Fact ¬IsUnit (p : WittVector p (PreTilt O p) ⧸ span {ξ}) := ⟨hpA⟩
  have hmap_comp : IsAdicComplete ((span {ξ}).map (WittVector.constantCoeff :
      WittVector p (PreTilt O p) →+* PreTilt O p)) (PreTilt O p) := by
    simpa only [Ideal.map_span, Set.image_singleton, WittVector.constantCoeff_apply] using hϖ_comp
  exact ⟨hntS, ξ.coeff 0, ξ, hpA, hϖ_comp, hξ_dist, hξ0_rad, hξ0_ne, hntA, hpA_ne,
    hξ_dist.isIntegralPerfectoid_quotient, ⟨(span {ξ}).equivPreTiltQuotient⟩⟩

end TauCeti.Perfectoid
