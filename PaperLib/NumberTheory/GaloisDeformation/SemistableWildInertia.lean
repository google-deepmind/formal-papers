module

public import PaperLib.NumberTheory.ModularForms.HilbertNewform
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Conductor
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic

import PaperLib.NumberTheory.GaloisDeformation.PotentialGoodInertia
import PaperLib.NumberTheory.GaloisDeformation.SupersingularTorsionObstruction
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.GoodReduction
import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.FormalGroup.Height.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisCohomology.DivisionField
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.IsSepClosed
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.AdicCompletion
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalModel.Valuation
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.Classification
import TauCeti.AlgebraicGeometry.EllipticCurve.QuadraticTwist.SplitMultiplicative
import TauCeti.AlgebraicGeometry.EllipticCurve.TateAlgorithm.Reduction.Curve
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.JInvariant
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Reduction
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Basic
import TauCeti.AlgebraicGeometry.EllipticCurve.TateCurve.Torsion.Galois
import TauCeti.NumberTheory.LocalField.AdicCompletion
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.NormalizedValuation
import TauCeti.NumberTheory.LocalField.RamificationGroup
import TauCeti.NumberTheory.LocalField.Unramified.Criterion

/-!
# Serre's Wild-Inertia Classification for Semistable Elliptic Curves

This module proves Serre's wild-inertia classification for a nontrivial proper Galois-invariant
`p`-torsion subgroup of an elliptic curve over `ℚ` that is semistable at an odd prime `p ≥ 3`:
either the local inertia group at `p` acts trivially on the invariant line, or it acts trivially on
the one-dimensional quotient. The proof uses only standard Lean axioms.

## Main results

- `PaperLib.NumberTheory.wild_inertia_trivial_on_sub_or_quot`: Serre's wild-inertia theorem at `p`
  for a semistable elliptic curve over `ℚ` with a reducible mod-`p` Galois representation (`p ≥ 3`).

## References

- J.-P. Serre, *Propriétés galoisiennes des points d'ordre fini des courbes elliptiques*,
  Invent. Math. 15 (1972), 259–331, §1.11–1.12. DOI: `10.1007/bf01405086`.
- J. H. Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., GTM 106, Springer (2009),
  Chapters IV and VII. DOI: `10.1007/978-0-387-09494-6`.
-/

public section

universe u

open scoped NumberField Pointwise

namespace PaperLib.NumberTheory

/-! ### Section 1: Finite `p`-group line dichotomy -/

private lemma natCard_addSubgroup_eq_prime
    {V : Type*} [AddCommGroup V] {p : ℕ} (hp : p.Prime)
    (hcardV : Nat.card V = p ^ 2) (H : AddSubgroup V) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤) :
    Nat.card H = p := by
  have _ : Finite V :=
    Nat.finite_of_card_ne_zero (by rw [hcardV]; exact pow_ne_zero 2 hp.ne_zero)
  have hdvd : Nat.card H ∣ p ^ 2 := by
    rw [← hcardV, ← Nat.card_congr (AddSubgroup.topEquiv (G := V)).toEquiv]
    exact AddSubgroup.card_dvd_of_le (le_top : H ≤ ⊤)
  have hne1 : Nat.card H ≠ 1 := fun h1 ↦ hH_bot (eq_bot_iff.mpr fun x hx ↦ by
    have _ : Subsingleton H := (Nat.card_eq_one_iff_unique.mp h1).1
    exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : H) 0))
  have hne_sq : Nat.card H ≠ p ^ 2 := fun hsq ↦ hH_top (eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨⟨y, hy⟩, hyx⟩ :=
      (Subtype.val_injective.bijective_of_nat_card_le (by rw [hsq, hcardV])).2 x
    exact hyx ▸ hy)
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  interval_cases k
  · simp only [pow_zero] at hk_eq; exact absurd hk_eq hne1
  · simpa using hk_eq
  · exact absurd hk_eq hne_sq

private lemma line_dichotomy_of_invariant_hom
    {G V W : Type*} [AddCommGroup V] [AddCommGroup W] {p : ℕ} (hp : p.Prime)
    (hcardV : Nat.card V = p ^ 2) (act : G → V →+ V)
    (H : AddSubgroup V) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ g : G, ∀ x ∈ H, act g x ∈ H)
    (f : V →+ W) (hker_bot : f.ker ≠ ⊥) (hker_top : f.ker ≠ ⊤)
    (hf_triv : ∀ g : G, ∀ x : V, f (act g x) = f x) :
    (∀ g : G, ∀ x ∈ H, act g x = x) ∨ (∀ g : G, ∀ x : V, act g x - x ∈ H) := by
  have _ : Finite V :=
    Nat.finite_of_card_ne_zero (by rw [hcardV]; exact pow_ne_zero 2 hp.ne_zero)
  have hH_card := natCard_addSubgroup_eq_prime hp hcardV H hH_bot hH_top
  have hK_card := natCard_addSubgroup_eq_prime hp hcardV f.ker hker_bot hker_top
  by_cases hHK : H = f.ker
  · right; intro g x; rw [hHK, AddMonoidHom.mem_ker, map_sub, hf_triv, sub_self]
  · left
    have hinf_bot : H ⊓ f.ker = ⊥ := by
      by_contra hne
      have hdvd : Nat.card ↥(H ⊓ f.ker) ∣ Nat.card H := AddSubgroup.card_dvd_of_le inf_le_left
      rw [hH_card, Nat.dvd_prime hp] at hdvd
      rcases hdvd with h1 | hp_eq
      · apply hne; rw [eq_bot_iff]; intro x hx
        have _ : Subsingleton ↥(H ⊓ f.ker) := (Nat.card_eq_one_iff_unique.mp h1).1
        exact congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : ↥(H ⊓ f.ker)) 0)
      · have hinf_eq_H : H ⊓ f.ker = H := le_antisymm inf_le_left fun x hx ↦ by
          let inc : ↥(H ⊓ f.ker) → H := fun y ↦ ⟨y.val, y.property.1⟩
          have hinj : Function.Injective inc := fun _ _ hab ↦
            Subtype.ext (congrArg (fun z : H ↦ z.val) hab)
          obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le (by rw [hp_eq, hH_card])).2 ⟨x, hx⟩
          have hyx : y.val = x := congrArg (fun z : H ↦ z.val) hy; exact hyx ▸ y.property
        have hH_le_K : H ≤ f.ker := by rw [← hinf_eq_H]; exact inf_le_right
        apply hHK; apply le_antisymm hH_le_K; intro x hx
        let inc : H → f.ker := fun y ↦ ⟨y.val, hH_le_K y.property⟩
        have hinj : Function.Injective inc := fun _ _ hab ↦
          Subtype.ext (congrArg (fun z : f.ker ↦ z.val) hab)
        obtain ⟨y, hy⟩ := (hinj.bijective_of_nat_card_le (by rw [hH_card, hK_card])).2 ⟨x, hx⟩
        have hyx : y.val = x := congrArg (fun z : f.ker ↦ z.val) hy; exact hyx ▸ y.property
    intro g x hx
    have hmem : act g x - x ∈ H ⊓ f.ker :=
      ⟨H.sub_mem (hH_inv g x hx) hx, show f (act g x - x) = 0 by rw [map_sub, hf_triv, sub_self]⟩
    rw [hinf_bot, AddSubgroup.mem_bot, sub_eq_zero] at hmem; exact hmem

private lemma dichotomy_of_equiv
    {G V₁ V₂ : Type*} [AddCommGroup V₁] [AddCommGroup V₂]
    (act₁ : G → V₁ →+ V₁) (act₂ : G → V₂ →+ V₂)
    (e : V₁ ≃+ V₂) (he : ∀ g x, e (act₁ g x) = act₂ g (e x))
    {H : AddSubgroup V₁} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ g, ∀ x ∈ H, act₁ g x ∈ H)
    (hres : ∀ (H' : AddSubgroup V₂), H' ≠ ⊥ → H' ≠ ⊤ → (∀ g, ∀ y ∈ H', act₂ g y ∈ H') →
      (∀ g, ∀ y ∈ H', act₂ g y = y) ∨ (∀ g y, act₂ g y - y ∈ H')) :
    (∀ g, ∀ x ∈ H, act₁ g x = x) ∨ (∀ g x, act₁ g x - x ∈ H) := by
  let H' : AddSubgroup V₂ := H.map e.toAddMonoidHom
  have hH'_bot : H' ≠ ⊥ := fun hbot ↦ hH_bot (eq_bot_iff.mpr fun x hx ↦ by
    have hx' : e x ∈ H' := ⟨x, hx, rfl⟩; rw [hbot, AddSubgroup.mem_bot] at hx'
    exact e.injective (by simpa using hx'))
  have hH'_top : H' ≠ ⊤ := fun htop ↦ hH_top (eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hyx⟩ := (htop ▸ trivial : e x ∈ H'); exact (e.injective hyx) ▸ hy)
  rcases hres H' hH'_bot hH'_top (by rintro g _ ⟨x, hx, rfl⟩; exact ⟨_, hH_inv g x hx, he g x⟩)
    with hL | hR
  · left; intro g x hx; exact e.injective (by rw [he g x]; exact hL g (e x) ⟨x, hx, rfl⟩)
  · right; intro g x
    have hmem := hR g (e x); rw [← he g x, ← map_sub] at hmem
    obtain ⟨y, hy, hyx⟩ := hmem; exact (e.injective hyx) ▸ hy

private noncomputable def addEquivOfNatCardEq
    {A B : Type*} [AddCommGroup A] [AddCommGroup B] {p : ℕ} (hp : p.Prime)
    (f : A →+ B) (hf : Function.Injective f) (hA : Nat.card A = p ^ 2) (hB : Nat.card B = p ^ 2) :
    A ≃+ B :=
  have _ : Finite A := Nat.finite_of_card_ne_zero (by rw [hA]; exact pow_ne_zero 2 hp.ne_zero)
  have _ : Finite B := Nat.finite_of_card_ne_zero (by rw [hB]; exact pow_ne_zero 2 hp.ne_zero)
  AddEquiv.ofBijective f (hf.bijective_of_nat_card_le (by rw [hA, hB]))

/-! ### Section 2: Local-global bridge and semistability over the completion -/

private lemma isUnit_valSubring_iff_valuation_eq_one
    {L : Type u} [Field L] [ValuativeRel L]
    (a : ↥(ValuativeRel.valuation L).valuationSubring) :
    IsUnit a ↔ ValuativeRel.valuation L a.val = 1 := by
  constructor
  · rintro ⟨u, hu⟩
    have hu' : IsUnit (⟨a.val, a.property⟩ : ↥(ValuativeRel.valuation L).integer) :=
      isUnit_iff_exists_inv.mpr ⟨⟨u.inv.val, u.inv.property⟩, Subtype.ext (by simp [← hu])⟩
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation L))).mp hu'
  · intro hv
    obtain ⟨u, hu⟩ := (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation L))).mpr hv
    exact isUnit_iff_exists_inv.mpr ⟨⟨u.inv.val, u.inv.property⟩, Subtype.ext (by simp [← hu])⟩

private def pointCast {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) : W₁.Point ≃+ W₂.Point :=
  h ▸ AddEquiv.refl _

private lemma pointCast_xCoord {F : Type*} [Field F] [DecidableEq F]
    {W₁ W₂ : WeierstrassCurve.Affine F} (h : W₁ = W₂) (P : W₁.Point) :
    (pointCast h P).xCoord = P.xCoord := by subst h; rfl

private lemma map_pointCast {F K : Type*} [Field F] [Field K] [DecidableEq K] [Algebra F K]
    {W₁ W₂ : WeierstrassCurve F} (h : W₁ = W₂) (f : K →ₐ[F] K)
    (P : (W₁.baseChange K).toAffine.Point) :
    WeierstrassCurve.Affine.Point.map f P =
      (pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h)).symm
        (WeierstrassCurve.Affine.Point.map f
          (pointCast (congrArg (fun E : WeierstrassCurve F ↦ (E.baseChange K).toAffine) h) P)) := by
  subst h; rfl

private lemma dvr_valuation_le_one_iff_isInteger
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K] (x : K) :
    (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal R)) x ≤ 1 ↔ IsLocalization.IsInteger R x := by
  constructor
  · intro h
    refine IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one K x fun w ↦ ?_
    have hw : w = IsDiscreteValuationRing.maximalIdeal R :=
      IsDedekindDomain.HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)
    rw [hw]; exact h
  · rintro ⟨r, rfl⟩
    rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
    exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one _ r

private lemma dvr_valuation_eq_one_imp_normalizedValuation_eq_one
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {x : K} (hx : (IsDedekindDomain.HeightOneSpectrum.valuation K
      (IsDiscreteValuationRing.maximalIdeal ↥(ValuativeRel.valuation K).integer)) x = 1)
    (hx0 : x ≠ 0) :
    TauCeti.normalizedValuation K (Units.mk0 x hx0) = 1 := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  rw [TauCeti.normalizedValuation_eq_one_iff]
  obtain ⟨⟨a, ha⟩, ha_eq⟩ := (dvr_valuation_le_one_iff_isInteger (R := O_K) x).mp (le_of_eq hx)
  obtain ⟨⟨b, hb⟩, hb_eq⟩ :=
    (dvr_valuation_le_one_iff_isInteger (R := O_K) x⁻¹).mp (by rw [map_inv₀, hx, inv_one])
  have hle1 : ValuativeRel.valuation K x ≤ 1 := by rw [← ha_eq]; exact ha
  have hle2 : ValuativeRel.valuation K x⁻¹ ≤ 1 := by rw [← hb_eq]; exact hb
  rw [map_inv₀] at hle2
  exact le_antisymm hle1
    ((inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0))).mp hle2)

private lemma isIntegral_of_hasGoodReduction
    {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    {W : WeierstrassCurve K} (hgood : W.HasGoodReduction R) :
    W.IsIntegral R := by
  simpa using ((WeierstrassCurve.isMinimal_iff R W).mp
    ((WeierstrassCurve.hasGoodReduction_iff R W).mp hgood).1).1

private lemma isElliptic_integralModel_of_hasGoodReduction
    {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer) :
    let O_K := ↥(ValuativeRel.valuation K).integer
    have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
    (W.integralModel O_K).IsElliptic := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
  have hΔ_eq : algebraMap O_K K (W.integralModel O_K).Δ = W.Δ := by
    rw [← WeierstrassCurve.map_Δ]
    exact congrArg WeierstrassCurve.Δ (WeierstrassCurve.baseChange_integralModel_eq O_K W)
  have hΔ_unit : IsUnit (W.integralModel O_K).Δ := by
    have h1 := dvr_valuation_eq_one_imp_normalizedValuation_eq_one
      ((WeierstrassCurve.hasGoodReduction_iff O_K W).mp hgood).2
      (by rw [← WeierstrassCurve.coe_Δ']; exact W.Δ'.ne_zero)
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.integer.integers (ValuativeRel.valuation K))).mpr
      (by rw [hΔ_eq]; exact (TauCeti.normalizedValuation_eq_one_iff _).mp h1)
  exact ⟨hΔ_unit.unit, hΔ_unit.unit_spec⟩

private lemma isElliptic_map {R S : Type*} [CommRing R] [CommRing S]
    (W : WeierstrassCurve R) [W.IsElliptic] (f : R →+* S) : (W.map f).IsElliptic :=
  ⟨Units.map f.toMonoidHom W.Δ', by
    change f W.Δ' = (W.map f).Δ; rw [WeierstrassCurve.map_Δ, WeierstrassCurve.coe_Δ']⟩

private def ringOfIntegersToValSubring
    {K L : Type u} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] :
    ↥(ValuativeRel.valuation K).integer →+* ↥(ValuativeRel.valuation L).valuationSubring where
  toFun a :=
    ⟨algebraMap K L a.val,
      (ValuativeExtension.valuation_algebraMap_le_one_iff a.val).mpr a.property⟩
  map_one' := Subtype.ext (map_one _)
  map_mul' a b := Subtype.ext (map_mul _ a.val b.val)
  map_zero' := Subtype.ext (map_zero _)
  map_add' a b := Subtype.ext (map_add _ a.val b.val)

private lemma isLocalHom_ringOfIntegersToValSubring
    {K L : Type u} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]
    [Algebra K L] [ValuativeExtension K L] :
    IsLocalHom (ringOfIntegersToValSubring (K := K) (L := L)) := ⟨fun a ha ↦ by
  have hv : ValuativeRel.valuation L (algebraMap K L a.val) = 1 :=
    (isUnit_valSubring_iff_valuation_eq_one (ringOfIntegersToValSubring a)).mp ha
  have ha_ne : a.val ≠ 0 := fun h0 ↦ by rw [h0, map_zero, map_zero] at hv; exact zero_ne_one hv
  have hinv : ValuativeRel.valuation K a.val⁻¹ ≤ 1 :=
    (ValuativeExtension.valuation_algebraMap_le_one_iff a.val⁻¹).mp
      (by rw [map_inv₀ (algebraMap K L), map_inv₀, hv, inv_one])
  rw [map_inv₀] at hinv
  exact (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.integer.integers (ValuativeRel.valuation K))).mpr (le_antisymm a.property
      ((inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr ha_ne))).mp hinv))⟩

private lemma local_prime_properties_rat
    {p : ℕ} (hp : p.Prime)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (hvp : (p : 𝓞 ℚ) ∈ v.asIdeal) :
    let K := v.adicCompletion ℚ
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    Multiplicative.toAdd (TauCeti.normalizedValuation K (Units.mk0 (p : K) hpK)) = 1 ∧
      CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p := by
  intro K hpK
  let e : 𝓞 ℚ ≃+* ℤ := Rat.ringOfIntegersEquiv
  have hspan : v.asIdeal = Ideal.span {(p : 𝓞 ℚ)} := by
    have hmax_int : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hmap_span : Ideal.map e.toRingHom (Ideal.span {(p : 𝓞 ℚ)}) = Ideal.span {(p : ℤ)} := by
      rw [Ideal.map_span, Set.image_singleton, map_natCast]
    have heq_int : Ideal.map e.toRingHom v.asIdeal =
        Ideal.map e.toRingHom (Ideal.span {(p : 𝓞 ℚ)}) :=
      ((hmax_int.eq_of_le (Ideal.map_isPrime_of_equiv e).ne_top
        (hmap_span ▸ Ideal.map_mono
          ((Ideal.span_singleton_le_iff_mem v.asIdeal).mpr hvp))).symm).trans hmap_span.symm
    ext x; constructor <;> intro hx
    · obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp
        (heq_int ▸ Ideal.mem_map_of_mem e.toRingHom hx); exact (e.injective hyx) ▸ hy
    · obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective).mp
        (heq_int.symm ▸ Ideal.mem_map_of_mem e.toRingHom hx); exact (e.injective hyx) ▸ hy
  have hp_ord : (v.valuation ℚ).ord (p : ℚ) = 1 := by
    have hval_p : (v.valuation ℚ) (p : ℚ) = WithZero.exp (-1 : ℤ) := by
      rw [show (p : ℚ) = algebraMap (𝓞 ℚ) ℚ (p : 𝓞 ℚ) by simp,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_if_neg _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
      have hcnt : Associates.count (Associates.mk v.asIdeal)
          (Associates.mk (Ideal.span {(p : 𝓞 ℚ)})).factors = 1 := by
        rw [← hspan]; exact Associates.count_self
          (Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible)
      simp [hcnt]
    rw [Valuation.ord_def, hval_p, WithZero.log_exp]; ring
  have hnorm_p :
      Multiplicative.toAdd (TauCeti.normalizedValuation K (Units.mk0 (p : K) hpK)) = 1 := by
    have h := toAdd_normalizedValuation_adicCompletion_algebraMap v (x := (p : ℚ))
      (Nat.cast_ne_zero.mpr hp.ne_zero)
    have hmap : @algebraMap ℚ (v.adicCompletion ℚ) _ _
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) (p : ℚ) =
        (p : K) := map_natCast _ p
    have hu : Units.mk0 (p : K) hpK = Units.mk0 (@algebraMap ℚ (v.adicCompletion ℚ) _ _
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) (p : ℚ))
        (by rw [hmap]; exact hpK) := Units.ext hmap.symm
    rw [hu]; exact h.trans hp_ord
  refine ⟨hnorm_p, ?_⟩
  let O_K := ↥(ValuativeRel.valuation K).integer
  have hp_mem_m : (p : O_K) ∈ IsLocalRing.maximalIdeal O_K := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]; rintro ⟨u, hu'⟩
    have hval1 : ValuativeRel.valuation K (p : K) = 1 := by
      have hcast : (p : K) = algebraMap O_K K (u : O_K) := by rw [hu']; simp [O_K]
      rw [hcast]; exact (Valuation.Integers.isUnit_iff_valuation_eq_one
        (Valuation.integer.integers (ValuativeRel.valuation K))).mp u.isUnit
    have h1 := (TauCeti.normalizedValuation_eq_one_iff (Units.mk0 (p : K) hpK)).mpr hval1
    rw [h1, toAdd_one] at hnorm_p; norm_num at hnorm_p
  have hp_res0 : (p : IsLocalRing.ResidueField O_K) = 0 := by
    simpa only [map_natCast] using (IsLocalRing.residue_eq_zero_iff (p : O_K)).mpr hp_mem_m
  have hdvd := (ringChar.spec (IsLocalRing.ResidueField O_K) p).mp hp_res0
  have hne1 : ringChar (IsLocalRing.ResidueField O_K) ≠ (1 : ℕ) := fun h1 ↦ by
    have h01 : ((1 : ℕ) : IsLocalRing.ResidueField O_K) = 0 := h1 ▸ ringChar.Nat.cast_ringChar
    rw [Nat.cast_one] at h01; exact one_ne_zero h01
  rw [← (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left hne1]
  exact ringChar.charP (IsLocalRing.ResidueField O_K)

private lemma isInteger_adicCompletion_iff_localization
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ)) (x : ℚ) :
    IsLocalization.IsInteger (ValuativeRel.valuation (v.adicCompletion ℚ)).integer
      (algebraMap ℚ (v.adicCompletion ℚ) x) ↔
      IsLocalization.IsInteger (Localization.AtPrime v.asIdeal) x := by
  let K := v.adicCompletion ℚ
  have hmem_iff :
      algebraMap ℚ K x ∈ (ValuativeRel.valuation K).integer ↔ (v.valuation ℚ) x ≤ 1 := by
    have heq := ValuativeRel.isEquiv (Valued.v (R := K)) (ValuativeRel.valuation K)
    have hring : algebraMap ℚ K = @algebraMap ℚ K _ _
        (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) :=
      RingHom.ext_rat _ _
    rw [hring, Valuation.mem_integer_iff, ← map_one (ValuativeRel.valuation K), ← heq, map_one,
      IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
    simp only [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [IsDedekindDomain.HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  constructor
  · rintro ⟨⟨y, hy⟩, hy_eq⟩
    have hx : (v.valuation ℚ) x ≤ 1 :=
      hmem_iff.mp (by have : algebraMap ℚ K x = y := hy_eq.symm; rwa [this])
    have hnum_den : (x.num : ℚ) / (x.den : ℚ) = x := Rat.num_div_den x
    have hden_nmem : (x.den : 𝓞 ℚ) ∉ v.asIdeal := fun hden_mem ↦ by
      have hden_lt : v.intValuation (x.den : 𝓞 ℚ) < 1 :=
        (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mpr hden_mem
      have hnum_le : v.intValuation (x.num : 𝓞 ℚ) ≤ v.intValuation (x.den : 𝓞 ℚ) := by
        have h1 : (v.valuation ℚ) (algebraMap (𝓞 ℚ) ℚ (x.num : 𝓞 ℚ)) /
            (v.valuation ℚ) (algebraMap (𝓞 ℚ) ℚ (x.den : 𝓞 ℚ)) ≤ 1 := by
          rw [← map_div₀]; simpa [hnum_den] using hx
        rw [IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
          IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap] at h1
        have hdp : 0 < v.intValuation (x.den : 𝓞 ℚ) := pos_iff_ne_zero.mpr
          (IsDedekindDomain.HeightOneSpectrum.intValuation_ne_zero v _
            (Nat.cast_ne_zero.mpr x.den_nz))
        rwa [div_le_one₀ hdp] at h1
      have hnum_mem : (x.num : 𝓞 ℚ) ∈ v.asIdeal :=
        (IsDedekindDomain.HeightOneSpectrum.intValuation_lt_one_iff_mem v _).mp
          (lt_of_le_of_lt hnum_le hden_lt)
      have hgcd : Int.gcd x.num (x.den : ℤ) = 1 := by
        simpa [Int.gcd] using Nat.Coprime.gcd_eq_one x.reduced
      obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
      have h1 : (u : 𝓞 ℚ) * (x.num : 𝓞 ℚ) + (w : 𝓞 ℚ) * (x.den : 𝓞 ℚ) = 1 := by exact_mod_cast huw
      exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (h1 ▸ v.asIdeal.add_mem (v.asIdeal.mul_mem_left _ hnum_mem)
          (v.asIdeal.mul_mem_left _ hden_mem)) isUnit_one)
    have hpc : (x.den : 𝓞 ℚ) ∈ v.asIdeal.primeCompl := hden_nmem
    refine ⟨IsLocalization.mk' (Localization.AtPrime v.asIdeal) (x.num : 𝓞 ℚ) ⟨_, hpc⟩, ?_⟩
    have hmul := congrArg (algebraMap (Localization.AtPrime v.asIdeal) ℚ)
      (IsLocalization.mk'_spec' (Localization.AtPrime v.asIdeal) (x.num : 𝓞 ℚ) ⟨_, hpc⟩)
    simp only [map_mul, map_intCast, map_natCast] at hmul
    exact (mul_left_cancel₀ (Nat.cast_ne_zero.mpr x.den_nz : (x.den : ℚ) ≠ 0)
      (by rw [hmul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr x.den_nz)])).trans hnum_den
  · rintro ⟨r, hr⟩
    obtain ⟨⟨a, s⟩, hs_eq⟩ := IsLocalization.mk'_surjective v.asIdeal.primeCompl r
    have hx_eq : x = algebraMap (𝓞 ℚ) ℚ a / algebraMap (𝓞 ℚ) ℚ s.val := by
      rw [← hr, ← hs_eq]
      have hmulQ := congrArg (algebraMap (Localization.AtPrime v.asIdeal) ℚ)
        (IsLocalization.mk'_spec' (Localization.AtPrime v.asIdeal) a s)
      simp only [map_mul, ← IsScalarTower.algebraMap_apply] at hmulQ
      have hs0 : algebraMap (𝓞 ℚ) ℚ s.val ≠ 0 := by
        rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective (𝓞 ℚ) ℚ)]
        exact nonZeroDivisors.ne_zero (Ideal.primeCompl_le_nonZeroDivisors v.asIdeal s.property)
      exact eq_div_of_mul_eq hs0 (by rw [mul_comm]; exact hmulQ)
    have hval : (v.valuation ℚ) x ≤ 1 := by
      rw [hx_eq, map_div₀, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap,
        IsDedekindDomain.HeightOneSpectrum.intValuation_eq_one_iff.mpr s.property, div_one]
      exact IsDedekindDomain.HeightOneSpectrum.intValuation_le_one v a
    exact ⟨⟨algebraMap ℚ K x, hmem_iff.mpr hval⟩, rfl⟩

private lemma hasGood_or_hasMult_adicCompletion_of_ogg_le_one
    (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hsemi : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) :
    ∃ C : WeierstrassCurve.VariableChange ℚ,
      let W := (C • E).baseChange (v.adicCompletion ℚ)
      let O_K := ↥(ValuativeRel.valuation (v.adicCompletion ℚ)).integer
      WeierstrassCurve.HasGoodReduction O_K W ∨
        WeierstrassCurve.HasMultiplicativeReduction O_K W := by
  let R := Localization.AtPrime v.asIdeal; let K := v.adicCompletion ℚ
  let O_K := ↥(ValuativeRel.valuation K).integer
  let valR := IsDedekindDomain.HeightOneSpectrum.valuation ℚ
    (IsDiscreteValuationRing.maximalIdeal R)
  let valK := IsDedekindDomain.HeightOneSpectrum.valuation K
    (IsDiscreteValuationRing.maximalIdeal O_K)
  have hval_le_iff : ∀ x : ℚ, valK (algebraMap ℚ K x) ≤ 1 ↔ valR x ≤ 1 := fun x ↦ by
    rw [dvr_valuation_le_one_iff_isInteger (R := O_K), dvr_valuation_le_one_iff_isInteger (R := R)]
    exact isInteger_adicCompletion_iff_localization v x
  have hval_eq1 : ∀ x : ℚ, valR x = 1 → valK (algebraMap ℚ K x) = 1 := fun x hx ↦ by
    have h2 : (valK (algebraMap ℚ K x))⁻¹ ≤ 1 := by
      rw [← map_inv₀, ← map_inv₀]; exact (hval_le_iff x⁻¹).mpr (by rw [map_inv₀, hx, inv_one])
    have hx0 : valK (algebraMap ℚ K x) ≠ 0 := fun h0 ↦ by
      have hxQ0 := (map_eq_zero_iff _ (algebraMap ℚ K).injective).mp ((Valuation.zero_iff _).mp h0)
      rw [hxQ0, map_zero] at hx; exact zero_ne_one hx
    exact le_antisymm ((hval_le_iff x).mpr hx.le) ((inv_le_one₀ (pos_iff_ne_zero.mpr hx0)).mp h2)
  have hval_lt1 : ∀ x : ℚ, valR x < 1 → valK (algebraMap ℚ K x) < 1 := fun x hx ↦
    lt_of_le_of_ne ((hval_le_iff x).mpr hx.le) fun heq ↦ by
      have hx0 : x ≠ 0 := fun h0 ↦ by rw [h0, map_zero, map_zero] at heq; exact zero_ne_one heq
      have h2 : (valR x)⁻¹ ≤ 1 := by
        rw [← map_inv₀]; exact (hval_le_iff x⁻¹).mp (by rw [map_inv₀, map_inv₀, heq, inv_one])
      exact not_lt_of_ge
        ((inv_le_one₀ (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hx0))).mp h2) hx
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_smul_eq_minimal R E
  have _ : (C • E).IsMinimal R := hC ▸ inferInstance
  have hbc_eq : @WeierstrassCurve.baseChange ℚ _ (C • E) K _
      (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v) =
      (C • E).baseChange K := congrArg (C • E).map (RingHom.ext_rat _ _)
  have hminK : ((C • E).baseChange K).IsMinimal O_K :=
    hbc_eq ▸ WeierstrassCurve.isMinimal_adicCompletion_baseChange v (C • E)
  refine ⟨C, ?_⟩
  have hsemiR : E.algorithmicOggExponent R ≤ 1 := hsemi
  rcases (by omega : E.algorithmicOggExponent R = 0 ∨ E.algorithmicOggExponent R = 1) with h0 | h1
  · left; rw [WeierstrassCurve.hasGoodReduction_iff]; refine ⟨hminK, ?_⟩
    change valK ((C • E).map (algebraMap ℚ K)).Δ = 1; rw [WeierstrassCurve.map_Δ]
    exact hval_eq1 _ ((WeierstrassCurve.hasGoodReduction_iff R (C • E)).mp
      (hC ▸ (WeierstrassCurve.algorithmicOggExponent_eq_zero_iff E).mp h0)).2
  · right; rw [WeierstrassCurve.hasMultiplicativeReduction_iff]
    have hmult' := (WeierstrassCurve.hasMultiplicativeReduction_iff R (C • E)).mp
      (hC ▸ (WeierstrassCurve.algorithmicOggExponent_eq_one_iff E).mp h1)
    refine ⟨hminK, ?_, ?_⟩
    · change valK ((C • E).map (algebraMap ℚ K)).Δ < 1; rw [WeierstrassCurve.map_Δ]
      exact hval_lt1 _ hmult'.2.1
    · change valK ((C • E).map (algebraMap ℚ K)).c₄ = 1; rw [WeierstrassCurve.map_c₄]
      exact hval_eq1 _ hmult'.2.2

private lemma natCard_torsionBy_of_divisionField_map_le
    {L : Type u} [Field L] [CharZero L]
    (W : WeierstrassCurve L) [W.IsElliptic] {p : ℕ} (hp : p.Prime)
    (M : IntermediateField L (AlgebraicClosure L)) [DecidableEq M]
    (hdiv_le : IntermediateField.map (separableClosure L (AlgebraicClosure L)).val
      (W.divisionField p) ≤ M) :
    Nat.card (AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ)) = p ^ 2 := by
  let Ω := AlgebraicClosure L; let _ : DecidableEq Ω := Classical.decEq _
  let f := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) M.val
  have hf_inj := WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) M.val
  let hmap : AddSubgroup.torsionBy (W.baseChange M).toAffine.Point (p : ℤ) →+
      AddSubgroup.torsionBy (W.baseChange Ω).toAffine.Point (p : ℤ) :=
    { toFun := fun P ↦ ⟨f P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero f)
      map_add' := fun P Q ↦ Subtype.ext (map_add f P.val Q.val) }
  have hmap_surj : Function.Surjective hmap := by
    intro ⟨Q, hQ⟩
    let j := (separableClosure L Ω).val
    let e_sep : SeparableClosure L ≃ₐ[L] Ω := AlgEquiv.ofBijective j
      ⟨j.injective, fun y ↦ ⟨⟨y, Algebra.IsSeparable.isSeparable L y⟩, rfl⟩⟩
    let Q_sep := WeierstrassCurve.Affine.Point.map (W' := W.toAffine) e_sep.symm.toAlgHom Q
    have hQ_sep_tor : Q_sep ∈ AddSubgroup.torsionBy
        (W.baseChange (SeparableClosure L)).toAffine.Point (p : ℤ) := by
      rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp hQ,
        map_zero]
    have hQ_eq : WeierstrassCurve.Affine.Point.map (W' := W.toAffine) j Q_sep = Q := by
      change WeierstrassCurve.Affine.Point.map (W' := W.toAffine) e_sep.toAlgHom
        (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) e_sep.symm.toAlgHom Q) = Q
      rw [WeierstrassCurve.Affine.Point.map_map]
      have hcomp : e_sep.toAlgHom.comp e_sep.symm.toAlgHom = AlgHom.id L Ω := by ext x; simp
      rw [hcomp]; cases Q with | zero => rfl | some _ => rfl
    have hcoords := (WeierstrassCurve.divisionField_le_iff.mp le_rfl) Q_sep hQ_sep_tor
    cases hQ_cases : Q_sep with
    | zero =>
      refine ⟨0, Subtype.ext ?_⟩; rw [hQ_cases] at hQ_eq; change f 0 = Q; rw [map_zero]
      exact (WeierstrassCurve.Affine.Point.map_zero j).symm.trans hQ_eq
    | @some x y hxy =>
      rw [hQ_cases, WeierstrassCurve.Affine.Point.xCoord_some,
        WeierstrassCurve.Affine.Point.yCoord_some] at hcoords
      have hxM : j x ∈ M := hdiv_le ⟨x, hcoords.1, rfl⟩
      have hyM : j y ∈ M := hdiv_le ⟨y, hcoords.2, rfl⟩
      have hxy_Ω : (W.baseChange Ω).toAffine.Nonsingular (j x) (j y) := by
        have h1 : W.baseChange Ω = (W.baseChange (SeparableClosure L)).map j := by
          change W.map (algebraMap L Ω) = (W.map (algebraMap L (SeparableClosure L))).map j
          rw [WeierstrassCurve.map_map]; exact congrArg W.map (j.comp_algebraMap).symm
        rw [h1]; exact (WeierstrassCurve.Affine.map_nonsingular _ j.injective x y).mpr hxy
      have hxy_M : (W.baseChange M).toAffine.Nonsingular ⟨j x, hxM⟩ ⟨j y, hyM⟩ := by
        have h1 : W.baseChange Ω = (W.baseChange M).map M.val := by
          change W.map (algebraMap L Ω) = (W.map (algebraMap L M)).map M.val
          rw [WeierstrassCurve.map_map]; exact congrArg W.map (M.val.comp_algebraMap).symm
        rw [h1] at hxy_Ω
        exact (WeierstrassCurve.Affine.map_nonsingular _ M.val.injective _ _).mp hxy_Ω
      let P : (W.baseChange M).toAffine.Point :=
        WeierstrassCurve.Affine.Point.some ⟨j x, hxM⟩ ⟨j y, hyM⟩ hxy_M
      have hfP : f P = Q := by
        rw [← hQ_eq, hQ_cases]; dsimp only [f, P]
        rw [WeierstrassCurve.Affine.Point.map_some, WeierstrassCurve.Affine.Point.map_some]; rfl
      refine ⟨⟨P, AddSubgroup.torsionBy.nsmul_iff.mpr (hf_inj (by
        rw [map_nsmul, map_zero, hfP]; exact AddSubgroup.torsionBy.nsmul_iff.mp hQ))⟩,
        Subtype.ext hfP⟩
  rw [Nat.card_congr (Equiv.ofBijective hmap
    ⟨fun _ _ h ↦ Subtype.ext (hf_inj (congrArg Subtype.val h)), hmap_surj⟩)]
  exact natCard_torsionPoints_eq W hp.ne_zero

/-! ### Section 3: Case 1 — Multiplicative reduction via Tate uniformization -/

private lemma isUnramified_of_smul_eq_quadraticTwist_tate
    {K L : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Algebra.IsQuadraticExtension K L] {p : ℕ} (hp3 : 3 ≤ p)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (W : WeierstrassCurve K)
    (hW_mult : W.HasMultiplicativeReduction ↥(ValuativeRel.valuation K).integer)
    (E_q : WeierstrassCurve K) (hEqc4_ne : E_q.c₄ ≠ 0)
    (hnorm_Eq : TauCeti.normalizedValuation K (Units.mk0 E_q.c₄ hEqc4_ne) = 1)
    (C : WeierstrassCurve.VariableChange K) (hCW : C • W = E_q.quadraticTwist L) :
    TauCeti.IsUnramified K L := by
  have _ : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  let O_K := ↥(ValuativeRel.valuation K).integer
  obtain ⟨θ, hθ_notMem, htw⟩ := WeierstrassCurve.exists_quadraticTwist_eq L E_q
  set t : K := Algebra.trace K L θ; set n : K := Algebra.norm K θ
  set d : K := t ^ 2 - 4 * n; set β : L := 2 * θ - algebraMap K L t
  have hβ_sq : β ^ 2 = algebraMap K L d := by
    have hquad' : θ ^ 2 - algebraMap K L t * θ + algebraMap K L n = 0 := by
      simpa [Algebra.smul_def, t, n] using
        Algebra.IsQuadraticExtension.sq_sub_trace_smul_add_norm_eq_zero K θ
    have hcalc : β ^ 2 =
        4 * (θ ^ 2 - algebraMap K L t * θ + algebraMap K L n) + algebraMap K L d := by
      simp only [β, d, map_sub, map_pow, map_mul, map_ofNat]; ring
    rw [hcalc, hquad', mul_zero, zero_add]
  have hd_ne : d ≠ 0 := fun hd0 ↦ by
    have hlin : 2 * θ - algebraMap K L t = 0 := sq_eq_zero_iff.mp
      (by rw [show (2 * θ - algebraMap K L t) ^ 2 = β ^ 2 from rfl, hβ_sq, hd0, map_zero])
    exact hθ_notMem ⟨t / 2, by
      rw [map_div₀, map_ofNat]; apply mul_left_cancel₀ (two_ne_zero : (2 : L) ≠ 0)
      rw [mul_div_cancel₀ _ two_ne_zero]; exact (sub_eq_zero.mp hlin).symm⟩
  have hc4_eq : (C.u⁻¹ : K) ^ 4 * W.c₄ = d ^ 2 * E_q.c₄ := by
    have hc4 := congrArg WeierstrassCurve.c₄ (hCW.trans htw)
    rw [WeierstrassCurve.variableChange_c₄, WeierstrassCurve.c₄_quadraticTwistOf] at hc4
    simpa [d] using hc4
  have hval_W := ((WeierstrassCurve.hasMultiplicativeReduction_iff O_K W).mp hW_mult).2.2
  have hWc4_ne : W.c₄ ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hval_W; exact zero_ne_one hval_W
  have hnorm_W := dvr_valuation_eq_one_imp_normalizedValuation_eq_one hval_W hWc4_ne
  have hunit_eq : C.u⁻¹ ^ 4 * Units.mk0 W.c₄ hWc4_ne =
      Units.mk0 d hd_ne ^ 2 * Units.mk0 E_q.c₄ hEqc4_ne := Units.ext (by simpa using hc4_eq)
  have hdvd_val : (2 : ℤ) ∣
      Multiplicative.toAdd (TauCeti.normalizedValuation K (Units.mk0 d hd_ne)) := by
    have hval := congrArg (fun x ↦ Multiplicative.toAdd (TauCeti.normalizedValuation K x)) hunit_eq
    simp only [map_mul, map_pow, hnorm_W, hnorm_Eq, mul_one, toAdd_pow, nsmul_eq_mul] at hval
    norm_cast at hval
    exact ⟨Multiplicative.toAdd (TauCeti.normalizedValuation K C.u⁻¹), by linarith⟩
  have hndvd : ¬ringChar (IsLocalRing.ResidueField O_K) ∣ 2 := by
    rw [ringChar.eq (IsLocalRing.ResidueField O_K) p]; intro hd
    have := Nat.le_of_dvd (by norm_num) hd; omega
  have hadj_top : IntermediateField.adjoin K ({β} : Set L) = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨c₁, c₂, rfl⟩ :=
      Algebra.IsQuadraticExtension.exists_eq_algebraMap_add_algebraMap_mul K L hθ_notMem x
    have hθ_mem : θ ∈ IntermediateField.adjoin K ({β} : Set L) := by
      have hθ_eq : θ = (β + algebraMap K L t) / 2 := by
        dsimp only [β]; rw [sub_add_cancel, mul_div_cancel_left₀ _ two_ne_zero]
      rw [hθ_eq]
      have h2mem : (2 : L) ∈ IntermediateField.adjoin K ({β} : Set L) := by
        simpa only [map_ofNat] using
          IntermediateField.algebraMap_mem (IntermediateField.adjoin K ({β} : Set L)) (2 : K)
      exact div_mem (add_mem (IntermediateField.mem_adjoin_simple_self K β)
        (IntermediateField.algebraMap_mem _ _)) h2mem
    exact add_mem (IntermediateField.algebraMap_mem _ _)
      (mul_mem (IntermediateField.algebraMap_mem _ _) hθ_mem)
  exact TauCeti.isUnramified_of_adjoin_eq_top_of_pow_eq (n := 2) hndvd hadj_top
    (a := Units.mk0 d hd_ne) hβ_sq hdvd_val

private lemma wild_inertia_of_tateCurve
    {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)]
    {p : ℕ} (hp : p.Prime)
    (q : Kˣ) (hq : @Norm.norm K (TauCeti.normalizedNormedField K).toNorm (q : K) < 1) :
    let E := @TauCeti.tateCurveAt K (TauCeti.normalizedNormedField K).toNormedCommRing
      (TauCeti.normalizedNormedField_completeSpace K)
      (TauCeti.normalizedNormedField_isUltrametricDist K) q hq
    ∀ (H : AddSubgroup (E.torsionPoints K p)), H ≠ ⊥ → H ≠ ⊤ →
      (∀ σ : TauCeti.inertiaSubgroup K, ∀ P ∈ H,
        Multiplicative.toAdd (E.modPGaloisRep K p σ.val) P ∈ H) →
      (∀ σ : TauCeti.inertiaSubgroup K, ∀ P ∈ H,
        Multiplicative.toAdd (E.modPGaloisRep K p σ.val) P = P) ∨
      (∀ σ : TauCeti.inertiaSubgroup K, ∀ P : E.torsionPoints K p,
        Multiplicative.toAdd (E.modPGaloisRep K p σ.val) P - P ∈ H) := by
  intro E H hH_bot hH_top hH_inv
  let N_K : NormedField K := TauCeti.normalizedNormedField K
  have hCS_K : CompleteSpace K := TauCeti.normalizedNormedField_completeSpace K
  have hU_K : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
  have _ : E.IsElliptic := TauCeti.isElliptic_tateCurveAt q hq
  let Ω := AlgebraicClosure K
  obtain ⟨u_val, hu_val⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K Ω (q : K)) hp.pos
  have hu_ne : u_val ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow hp.ne_zero] at hu_val
    exact ((map_ne_zero_iff _ (algebraMap K Ω).injective).mpr q.ne_zero) hu_val.symm
  have _ : NeZero (p : Ω) := ⟨by exact_mod_cast hp.ne_zero⟩
  obtain ⟨ζ_val, hζ_root⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic p Ω)
    (Polynomial.degree_cyclotomic_pos p Ω hp.pos).ne'
  have hζ_prim : IsPrimitiveRoot ζ_val p := (Polynomial.isRoot_cyclotomic_iff).mp hζ_root
  let M_div : IntermediateField K Ω :=
    IntermediateField.map (separableClosure K Ω).val (E.divisionField p)
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : FiniteDimensional K (E.divisionField p) :=
    WeierstrassCurve.finiteDimensional_divisionField E p
  have _ : FiniteDimensional K M_div :=
    Module.Finite.equiv (IntermediateField.equivMap (E.divisionField p) _).toLinearEquiv
  have _ : FiniteDimensional K (IntermediateField.adjoin K {u_val}) :=
    IntermediateField.adjoin.finiteDimensional ⟨Polynomial.X ^ p - Polynomial.C (q : K),
      Polynomial.monic_X_pow_sub_C _ hp.ne_zero, by simp [hu_val]⟩
  have _ : FiniteDimensional K (IntermediateField.adjoin K {ζ_val}) :=
    IntermediateField.adjoin.finiteDimensional ⟨Polynomial.X ^ p - 1,
      Polynomial.monic_X_pow_sub_C 1 hp.ne_zero, by simp [hζ_prim.pow_eq_one]⟩
  let M₀ : IntermediateField K Ω :=
    M_div ⊔ IntermediateField.adjoin K {u_val} ⊔ IntermediateField.adjoin K {ζ_val}
  have _ : FiniteDimensional K M₀ :=
    IntermediateField.finiteDimensional_sup (M_div ⊔ IntermediateField.adjoin K {u_val}) _
  let M : IntermediateField K Ω := IntermediateField.normalClosure K M₀ Ω
  have _ : FiniteDimensional K M := normalClosure.is_finiteDimensional K M₀ Ω
  have _ : Normal K M := normalClosure.normal K M₀ Ω
  let _ : DecidableEq M := Classical.decEq _
  let _ : ValuativeRel M := TauCeti.algebraicExtensionValuativeRel K M
  have _ : ValuativeExtension K M := TauCeti.algebraicExtension_valuativeExtension K M
  let N_M : NormedField M := TauCeti.algebraicExtensionNormedField K M
  let hNA_KM : @NormedAlgebra K M N_K N_M.toNormedDivisionRing.toNormedRing.toSeminormedRing :=
    { norm_smul_le := fun r x ↦ by
        let _ : NormedField M := N_M
        rw [Algebra.smul_def, norm_mul, TauCeti.algebraicExtensionNormedField_norm_algebraMap,
          TauCeti.normalizedNormedField_norm_def] }
  have hu_mem : u_val ∈ M :=
    ((le_sup_right.trans le_sup_left).trans (IntermediateField.le_normalClosure M₀))
      (IntermediateField.mem_adjoin_simple_self K u_val)
  have hζ_mem : ζ_val ∈ M :=
    (le_sup_right.trans (IntermediateField.le_normalClosure M₀))
      (IntermediateField.mem_adjoin_simple_self K ζ_val)
  let u_M : Mˣ := Units.mk0 ⟨u_val, hu_mem⟩ (fun h0 ↦ hu_ne (congrArg Subtype.val h0))
  have hu_M : u_M ^ p = Units.map (algebraMap K M : K →* M) q :=
    Units.ext (Subtype.ext (by simpa [u_M] using hu_val))
  let ζ_M : M := ⟨ζ_val, hζ_mem⟩
  have hζ_M_prim : IsPrimitiveRoot ζ_M p :=
    (IsPrimitiveRoot.map_iff_of_injective M.val.injective).mp hζ_prim
  let hmap : Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ) →+
      E.torsionPoints K p :=
    { toFun := fun P ↦ ⟨WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val P.val,
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, ← natCast_zsmul]; exact (congrArg _ P.property).trans (map_zero _))⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.val Q.val) }
  have hcard_Ω := natCard_torsionPoints_eq E hp.ne_zero
  let e_all : Submodule.torsionBy ℤ (E.baseChange M).toAffine.Point (p : ℤ) ≃+
      E.torsionPoints K p :=
    addEquivOfNatCardEq hp hmap
      (fun _ _ h ↦ Subtype.ext (WeierstrassCurve.Affine.Point.map_injective (W' := E.toAffine)
        M.val (congrArg Subtype.val h)))
      (natCard_torsionBy_of_divisionField_map_le E hp M
        ((le_sup_left.trans le_sup_left).trans (IntermediateField.le_normalClosure M₀)))
      hcard_Ω
  have hCS_M := TauCeti.algebraicExtensionNormedField_completeSpace K M
  have hU_M := TauCeti.algebraicExtensionNormedField_isUltrametricDist K M
  let tateExp := @TauCeti.tateTorsionExponent K N_K hCS_K hU_K M N_M hNA_KM hCS_M hU_M _ q hq p
  let expHom : E.torsionPoints K p →+ QuotSMulTop (p : ℤ) ℤ :=
    tateExp.toAddMonoidHom.comp e_all.symm.toAddMonoidHom
  have hker_top : expHom.ker ≠ ⊤ := fun htop ↦ by
    obtain ⟨Q, hQ⟩ := (@TauCeti.tateTorsionExponent_surjective K N_K hCS_K hU_K M N_M hNA_KM
      hCS_M hU_M _ q hq p u_M hu_M) (Submodule.Quotient.mk (1 : ℤ))
    have hmem : e_all Q ∈ expHom.ker := htop ▸ trivial
    rw [AddMonoidHom.mem_ker] at hmem
    have hQ0 : tateExp Q = 0 := by
      change tateExp (e_all.symm (e_all Q)) = 0 at hmem; rwa [e_all.symm_apply_apply] at hmem
    have h0 : (1 : ℤ) ∈ ((p : ℤ) • (⊤ : Submodule ℤ ℤ)) :=
      (Submodule.Quotient.mk_eq_zero _).mp (hQ.symm.trans hQ0)
    obtain ⟨k, _, hk⟩ := (Submodule.mem_smul_pointwise_iff_exists 1 (p : ℤ) ⊤).mp h0
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨k, by simpa [zsmul_eq_mul] using hk.symm⟩)
  have hker_bot : expHom.ker ≠ ⊥ := fun hbot ↦ by
    let ζ_rt : rootsOfUnity p M := ⟨Units.mk0 ζ_M (hζ_M_prim.ne_zero hp.ne_zero), by
      rw [mem_rootsOfUnity]; exact Units.ext (by simpa using hζ_M_prim.pow_eq_one)⟩
    have hζ_ne1 : ζ_rt ≠ 1 := fun h1 ↦
      hζ_M_prim.ne_one hp.one_lt (congrArg (fun x : rootsOfUnity p M ↦ ((x : Mˣ) : M)) h1)
    let Q := @TauCeti.tateRootsOfUnityHom K N_K hCS_K hU_K M N_M hNA_KM
      hCS_M hU_M _ q hq p (Additive.ofMul ζ_rt)
    have hQ_ne : Q ≠ 0 := fun h0 ↦ hζ_ne1 (Additive.ofMul.injective
      ((@TauCeti.tateRootsOfUnityHom_injective K N_K hCS_K hU_K M N_M hNA_KM
        hCS_M hU_M _ q hq p hp.ne_zero) (by simpa [Q] using h0)))
    have hmem : e_all Q ∈ expHom.ker := by
      rw [AddMonoidHom.mem_ker]; change tateExp (e_all.symm (e_all Q)) = 0
      rw [e_all.symm_apply_apply]
      exact @TauCeti.tateTorsionExponent_tateRootsOfUnityHom K N_K hCS_K hU_K M N_M hNA_KM
        hCS_M hU_M _ q hq p (Additive.ofMul ζ_rt)
    rw [hbot, AddSubgroup.mem_bot] at hmem
    exact hQ_ne (e_all.injective (by simpa using hmem))
  have hexp_triv : ∀ (σ : TauCeti.inertiaSubgroup K) (P : E.torsionPoints K p),
      expHom (Multiplicative.toAdd (E.modPGaloisRep K p σ.val) P) = expHom P := by
    intro σ P; obtain ⟨Q, rfl⟩ := e_all.surjective P
    let σM : Gal(M/K) := σ.val.restrictNormal M
    have hcont : @Continuous M M N_M.toUniformSpace.toTopologicalSpace
        N_M.toUniformSpace.toTopologicalSpace σM :=
      @AlgEquiv.continuous_of_valuativeExtension K _ _ _ _ M _ _ _ _ _
        (TauCeti.algebraicExtensionNormedFieldTopology K M)
        (TauCeti.algebraicExtension_isValuativeTopology K M) σM
    have hact_eq : Multiplicative.toAdd (E.modPGaloisRep K p σ.val) (e_all Q) =
        e_all (TauCeti.torsionByMap (p : ℤ)
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom).toIntLinearMap Q) := by
      apply Subtype.ext; rw [WeierstrassCurve.coe_modPGaloisRep_apply]
      have h1 : ((e_all Q : E.torsionPoints K p) : (E.baseChange Ω).toAffine.Point) =
          WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val Q.val := rfl
      have h2 : ((e_all (TauCeti.torsionByMap (p : ℤ)
          (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom).toIntLinearMap Q) :
          E.torsionPoints K p) : (E.baseChange Ω).toAffine.Point) =
          WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val
            (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) σM.toAlgHom Q.val) := by
        change WeierstrassCurve.Affine.Point.map (W' := E.toAffine) M.val
          (TauCeti.torsionByMap (p : ℤ) _ Q).val = _
        rw [TauCeti.coe_torsionByMap_apply]; rfl
      rw [h1, h2, WeierstrassCurve.Affine.Point.map_map, WeierstrassCurve.Affine.Point.map_map]
      have hcomp : σ.val.toAlgHom.comp M.val = M.val.comp σM.toAlgHom :=
        AlgHom.ext fun x ↦ (σ.val.restrictNormal_commutes M x).symm
      rw [hcomp]
    rw [hact_eq]
    change tateExp (e_all.symm (e_all _)) = tateExp (e_all.symm (e_all Q))
    rw [e_all.symm_apply_apply, e_all.symm_apply_apply]
    exact @TauCeti.tateTorsionExponent_torsionByMap K N_K hCS_K hU_K M N_M hNA_KM
      hCS_M hU_M _ q hq p M N_M hNA_KM hCS_M hU_M _ σM.toAlgHom hcont Q
  exact line_dichotomy_of_invariant_hom hp hcard_Ω
    (fun (σ : TauCeti.inertiaSubgroup K) ↦
      (Multiplicative.toAdd (E.modPGaloisRep K p σ.val)).toAddMonoidHom)
    H hH_bot hH_top hH_inv expHom hker_bot hker_top hexp_triv

private lemma wild_inertia_of_hasMultiplicativeReduction
    {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)]
    {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hW_mult : W.HasMultiplicativeReduction ↥(ValuativeRel.valuation K).integer)
    (H : AddSubgroup (W.torsionPoints K p)) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : TauCeti.inertiaSubgroup K, ∀ P ∈ H,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P ∈ H) :
    (∀ σ : TauCeti.inertiaSubgroup K, ∀ P ∈ H,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P = P) ∨
    (∀ σ : TauCeti.inertiaSubgroup K, ∀ P : W.torsionPoints K p,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P - P ∈ H) := by
  let _ : NormedField K := TauCeti.normalizedNormedField K
  have _ : CompleteSpace K := TauCeti.normalizedNormedField_completeSpace K
  have _ : IsUltrametricDist K := TauCeti.normalizedNormedField_isUltrametricDist K
  let O_K := ↥(ValuativeRel.valuation K).integer
  have hmult' := (WeierstrassCurve.hasMultiplicativeReduction_iff O_K W).mp hW_mult
  have hj_gt : 1 < ‖W.j‖ := by
    have hj_not_int : ¬ IsLocalization.IsInteger O_K W.j := fun hint ↦ by
      have hj_le := (dvr_valuation_le_one_iff_isInteger (R := O_K) W.j).mpr hint
      have hj_def : W.j = W.Δ⁻¹ * W.c₄ ^ 3 := by
        rw [WeierstrassCurve.j, Units.val_inv_eq_inv_val, WeierstrassCurve.coe_Δ']
      rw [hj_def, map_mul, map_inv₀, map_pow, hmult'.2.2, one_pow, mul_one] at hj_le
      have hΔ0 : (IsDedekindDomain.HeightOneSpectrum.valuation K
          (IsDiscreteValuationRing.maximalIdeal O_K)) W.Δ ≠ 0 := by
        rw [← WeierstrassCurve.coe_Δ']; exact (Valuation.ne_zero_iff _).mpr W.Δ'.ne_zero
      exact not_lt_of_ge ((inv_le_one₀ (pos_iff_ne_zero.mpr hΔ0)).mp hj_le) hmult'.2.1
    have hnotmem : W.j ∉ (ValuativeRel.valuation K).integer := fun hm ↦ hj_not_int ⟨⟨W.j, hm⟩, rfl⟩
    rw [TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one, not_le] at hnotmem
    rw [TauCeti.normalizedNormedField_norm_def]; exact_mod_cast hnotmem
  have hj0 : W.j ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hj_gt; linarith
  have hj1728 : W.j ≠ 1728 := fun h1728 ↦ by
    have h1 : ‖W.j‖ ≤ 1 := by
      rw [TauCeti.normalizedNormedField_norm_def, h1728]
      exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp
        (natCast_mem (ValuativeRel.valuation K).integer 1728)
    linarith
  let q : Kˣ := TauCeti.tateParameterOfJ W.j hj_gt
  have hq : ‖(q : K)‖ < 1 := TauCeti.norm_tateParameterOfJ_lt_one W.j hj_gt
  let E_q := TauCeti.tateCurveAt q hq
  have _ : E_q.IsElliptic := TauCeti.isElliptic_tateCurveAt q hq
  have hj_eq : E_q.j = W.j := TauCeti.j_tateCurveAt_tateParameterOfJ W.j hj_gt
  have hEqc4_norm : ‖E_q.c₄‖ = 1 := TauCeti.norm_tateCurveAt_c₄ q hq
  have hEqc4_ne : E_q.c₄ ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hEqc4_norm; norm_num at hEqc4_norm
  have hnorm_Eq : TauCeti.normalizedValuation K (Units.mk0 E_q.c₄ hEqc4_ne) = 1 := by
    rw [TauCeti.normalizedValuation_eq_one_iff, ← TauCeti.normalizedAbsoluteValue_eq_one_iff]
    rw [TauCeti.normalizedNormedField_norm_def] at hEqc4_norm; exact_mod_cast hEqc4_norm
  rcases WeierstrassCurve.exists_smul_eq_or_exists_smul_eq_quadraticTwist_of_j_eq
      (Ω := AlgebraicClosure K) E_q (hj_eq.symm ▸ hj0) (hj_eq.symm ▸ hj1728) W hj_eq.symm
    with ⟨C, hCW⟩ | ⟨L, _, C, hCW⟩
  · let e_vc := W.pointEquivVariableChange (AlgebraicClosure K) C
    let e_cast := pointCast (congrArg (fun E : WeierstrassCurve K ↦
      (E.baseChange (AlgebraicClosure K)).toAffine) hCW)
    refine dichotomy_of_equiv
      (fun σ : TauCeti.inertiaSubgroup K ↦
        (Multiplicative.toAdd (W.modPGaloisRep K p σ.val)).toAddMonoidHom)
      (fun σ : TauCeti.inertiaSubgroup K ↦
        (Multiplicative.toAdd (E_q.modPGaloisRep K p σ.val)).toAddMonoidHom)
      (AddEquiv.torsionByCongr (e_vc.symm.trans e_cast) (p : ℤ)) (fun σ P ↦ Subtype.ext (by
        rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_modPGaloisRep_apply,
          WeierstrassCurve.coe_modPGaloisRep_apply, AddEquiv.torsionByCongr_apply_coe]
        change e_cast (e_vc.symm (WeierstrassCurve.Affine.Point.map σ.val.toAlgHom P.val)) =
          WeierstrassCurve.Affine.Point.map σ.val.toAlgHom (e_cast (e_vc.symm P.val))
        rw [← WeierstrassCurve.map_pointEquivVariableChange_symm]
        exact (congrArg e_cast (map_pointCast hCW σ.val.toAlgHom (e_vc.symm P.val))).trans
          (e_cast.apply_symm_apply _)))
      hH_bot hH_top hH_inv (wild_inertia_of_tateCurve hp q hq)
  · have _ : Algebra.IsSeparable K ↥L := inferInstance
    let _ : ValuativeRel ↥L := TauCeti.algebraicExtensionValuativeRel K ↥L
    let _ : TopologicalSpace ↥L := TauCeti.algebraicExtensionNormedFieldTopology K ↥L
    have _ : IsNonarchimedeanLocalField ↥L :=
      TauCeti.finiteExtension_isNonarchimedeanLocalField K ↥L
    have _ : ValuativeExtension K ↥L := TauCeti.algebraicExtension_valuativeExtension K ↥L
    have hfixL : TauCeti.inertiaSubgroup K ≤ L.fixingSubgroup :=
      (TauCeti.inertiaSubgroup_le_fixingSubgroup_iff L).mpr
        (isUnramified_of_smul_eq_quadraticTwist_tate (L := ↥L) hp3 W hW_mult E_q hEqc4_ne
          hnorm_Eq C hCW)
    let e_vc := W.pointEquivVariableChange (AlgebraicClosure K) C
    let e_cast := pointCast (congrArg (fun E : WeierstrassCurve K ↦
      (E.baseChange (AlgebraicClosure K)).toAffine) hCW)
    let e_tw := WeierstrassCurve.quadraticTwistPointEquiv (↥L) E_q (AlgebraicClosure K)
    refine dichotomy_of_equiv
      (fun σ : TauCeti.inertiaSubgroup K ↦
        (Multiplicative.toAdd (W.modPGaloisRep K p σ.val)).toAddMonoidHom)
      (fun σ : TauCeti.inertiaSubgroup K ↦
        (Multiplicative.toAdd (E_q.modPGaloisRep K p σ.val)).toAddMonoidHom)
      (AddEquiv.torsionByCongr ((e_vc.symm.trans e_cast).trans e_tw) (p : ℤ))
      (fun σ P ↦ Subtype.ext (by
        rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.coe_toAddMonoidHom,
          AddEquiv.torsionByCongr_apply_coe, WeierstrassCurve.coe_modPGaloisRep_apply,
          WeierstrassCurve.coe_modPGaloisRep_apply, AddEquiv.torsionByCongr_apply_coe]
        let σL : AlgebraicClosure K →ₐ[↥L] AlgebraicClosure K :=
          { σ.val.toRingHom with
            commutes' := fun x ↦
              (IntermediateField.mem_fixingSubgroup_iff L σ.val).mp (hfixL σ.property)
                x.val x.property }
        change e_tw (e_cast (e_vc.symm (WeierstrassCurve.Affine.Point.map σ.val.toAlgHom P.val))) =
          WeierstrassCurve.Affine.Point.map σ.val.toAlgHom (e_tw (e_cast (e_vc.symm P.val)))
        rw [← WeierstrassCurve.map_pointEquivVariableChange_symm,
          (congrArg e_cast (map_pointCast hCW σ.val.toAlgHom (e_vc.symm P.val))).trans
            (e_cast.apply_symm_apply _)]
        exact WeierstrassCurve.quadraticTwistPointEquiv_map E_q (AlgebraicClosure K) σL
          (e_cast (e_vc.symm P.val))))
      hH_bot hH_top hH_inv (wild_inertia_of_tateCurve hp q hq)

/-! ### Section 4: Case 2 — Good ordinary reduction -/

private lemma reductionHom_map_eq_of_mem_ramZero
    {K F : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq F]
    [Algebra K F] [ValuativeExtension K F] [FiniteDimensional K F]
    (W : WeierstrassCurve K)
    (W_int_F : WeierstrassCurve ↥(ValuativeRel.valuation F).valuationSubring)
    (hW_F_eq : W.baseChange F = W_int_F.baseChange F)
    [(W.baseChange F).IsIntegral ↥(ValuativeRel.valuation F).valuationSubring]
    [((W.baseChange F).integralModel ↥(ValuativeRel.valuation F).valuationSubring).IsElliptic]
    [DecidableEq (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).valuationSubring)]
    (σF : Gal(F/K))
    (hσF_ram : σF ∈ TauCeti.LocalFieldsRamification.lowerRamificationGroup K F 0)
    (Q : (W.baseChange F).toAffine.Point) :
    WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
        (ValuativeRel.valuation F)
        (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σF.toAlgHom Q) =
      WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
        (ValuativeRel.valuation F) Q := by
  let O_F := ↥(ValuativeRel.valuation F).valuationSubring
  have hσF_le : ∀ x : F,
      ValuativeRel.valuation F (σF x) ≤ 1 ↔ ValuativeRel.valuation F x ≤ 1 := by
    intro x; constructor
    · intro h
      have h1 := (σF⁻¹ • (⟨σF x, h⟩ : ↥(ValuativeRel.valuation F).integer)).property
      have hval : (σF⁻¹ • (⟨σF x, h⟩ : ↥(ValuativeRel.valuation F).integer)).val = x :=
        σF.symm_apply_apply x
      rwa [← hval]
    · intro h; exact (σF • (⟨x, h⟩ : ↥(ValuativeRel.valuation F).integer)).property
  have hσF_res : ∀ (x : F) (hx : ValuativeRel.valuation F x ≤ 1),
      IsLocalRing.residue O_F ⟨σF x, (hσF_le x).mpr hx⟩ = IsLocalRing.residue O_F ⟨x, hx⟩ := by
    intro x hx
    have hdiff :=
      (TauCeti.LocalFieldsRamification.mem_lowerRamificationGroup_iff.mp hσF_ram) ⟨x, hx⟩
    rw [show ((0 : ℤ) + 1).toNat = 1 from rfl, pow_one] at hdiff
    have hdiff' : (⟨σF x, (hσF_le x).mpr hx⟩ : O_F) - ⟨x, hx⟩ ∈ IsLocalRing.maximalIdeal O_F := by
      rw [IsLocalRing.mem_maximalIdeal]; intro hu
      have hv1 := (isUnit_valSubring_iff_valuation_eq_one _).mp hu
      exact (IsLocalRing.mem_maximalIdeal _).mp hdiff
        ((Valuation.Integers.isUnit_iff_valuation_eq_one
          (Valuation.integer.integers (ValuativeRel.valuation F))).mpr hv1)
    exact sub_eq_zero.mp (by rw [← map_sub]; exact (IsLocalRing.residue_eq_zero_iff _).mpr hdiff')
  cases Q with
  | zero =>
    change WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
        (ValuativeRel.valuation F)
        (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σF.toAlgHom 0) = _
    rw [WeierstrassCurve.Affine.Point.map_zero]; rfl
  | @some x y hxy =>
    rw [WeierstrassCurve.Affine.Point.map_some]
    by_cases hx : ValuativeRel.valuation F x ≤ 1
    · have hσx : ValuativeRel.valuation F (σF.toAlgHom x) ≤ 1 := (hσF_le x).mpr hx
      have hy : ValuativeRel.valuation F y ≤ 1 := by
        by_contra hy_gt; push Not at hy_gt
        have heq := hxy.1; rw [WeierstrassCurve.Affine.equation_iff] at heq
        let vF := ValuativeRel.valuation F
        have ha_le : ∀ a : O_F, vF (algebraMap O_F F a) ≤ 1 := fun a ↦ a.property
        have hcoef : (W.baseChange F).a₁ = algebraMap O_F F W_int_F.a₁ ∧
            (W.baseChange F).a₂ = algebraMap O_F F W_int_F.a₂ ∧
            (W.baseChange F).a₃ = algebraMap O_F F W_int_F.a₃ ∧
            (W.baseChange F).a₄ = algebraMap O_F F W_int_F.a₄ ∧
            (W.baseChange F).a₆ = algebraMap O_F F W_int_F.a₆ := by
          rw [hW_F_eq]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
        have hrhs : vF (x ^ 3 + (W.baseChange F).a₂ * x ^ 2 + (W.baseChange F).a₄ * x +
            (W.baseChange F).a₆) ≤ 1 := by
          have h1 : vF (x ^ 3) ≤ 1 := by rw [map_pow]; exact pow_le_one₀ zero_le hx
          have h2 : vF ((W.baseChange F).a₂ * x ^ 2) ≤ 1 := by
            rw [map_mul, map_pow, hcoef.2.1]
            exact mul_le_one (ha_le _) (pow_le_one₀ zero_le hx)
          have h3 : vF ((W.baseChange F).a₄ * x) ≤ 1 := by
            rw [map_mul, hcoef.2.2.2.1]; exact mul_le_one (ha_le _) hx
          have h4 : vF (W.baseChange F).a₆ ≤ 1 := by rw [hcoef.2.2.2.2]; exact ha_le _
          exact (vF.map_add _ _).trans (max_le ((vF.map_add _ _).trans (max_le
            ((vF.map_add _ _).trans (max_le h1 h2)) h3)) h4)
        have hlt1 : vF ((W.baseChange F).a₁ * x * y) < vF (y ^ 2) := by
          rw [map_mul, map_mul, map_pow, sq, hcoef.1]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
            ((mul_le_one (ha_le _) hx).trans_lt hy_gt) le_rfl zero_le (zero_le.trans_lt hy_gt)
        have hlt2 : vF ((W.baseChange F).a₃ * y) < vF (y ^ 2) := by
          rw [map_mul, map_pow, sq, hcoef.2.2.1]
          exact mul_lt_mul_of_lt_of_le_of_nonneg_of_pos
            ((ha_le _).trans_lt hy_gt) le_rfl zero_le (zero_le.trans_lt hy_gt)
        have hlhs1 : vF (y ^ 2 + (W.baseChange F).a₁ * x * y) = vF (y ^ 2) :=
          vF.map_add_eq_of_lt_left hlt1
        have hlt2' : vF ((W.baseChange F).a₃ * y) < vF (y ^ 2 + (W.baseChange F).a₁ * x * y) := by
          rwa [hlhs1]
        have hlhs : vF (y ^ 2 + (W.baseChange F).a₁ * x * y + (W.baseChange F).a₃ * y) =
            vF (y ^ 2) := (vF.map_add_eq_of_lt_left hlt2').trans hlhs1
        change y ^ 2 + (W.baseChange F).a₁ * x * y + (W.baseChange F).a₃ * y = _ at heq
        rw [heq] at hlhs
        exact not_lt_of_ge hrhs (hlhs ▸ by rw [map_pow]; exact one_lt_pow₀ hy_gt (by norm_num))
      have hres_x : IsLocalRing.residue O_F ⟨σF.toAlgHom x, hσx⟩ =
          IsLocalRing.residue O_F ⟨x, hx⟩ := hσF_res x hx
      have hres_y : IsLocalRing.residue O_F ⟨σF.toAlgHom y, (hσF_le y).mpr hy⟩ =
          IsLocalRing.residue O_F ⟨y, hy⟩ := hσF_res y hy
      have hns_pt : (((W.baseChange F).integralModel O_F).map
          (IsLocalRing.residue O_F)).toAffine.Nonsingular
          (IsLocalRing.residue O_F ⟨x, hx⟩) (IsLocalRing.residue O_F ⟨y, hy⟩) := by
        have _ := isElliptic_map ((W.baseChange F).integralModel O_F) (IsLocalRing.residue O_F)
        rw [← WeierstrassCurve.Affine.equation_iff_nonsingular,
          WeierstrassCurve.Affine.equation_iff]
        have heq := hxy.1; rw [WeierstrassCurve.Affine.equation_iff] at heq
        have heqO : (⟨y, hy⟩ : O_F) ^ 2 + ((W.baseChange F).integralModel O_F).a₁ * ⟨x, hx⟩ *
            ⟨y, hy⟩ + ((W.baseChange F).integralModel O_F).a₃ * ⟨y, hy⟩ =
            ⟨x, hx⟩ ^ 3 + ((W.baseChange F).integralModel O_F).a₂ * ⟨x, hx⟩ ^ 2 +
            ((W.baseChange F).integralModel O_F).a₄ * ⟨x, hx⟩ +
            ((W.baseChange F).integralModel O_F).a₆ := by
          apply IsFractionRing.injective O_F F
          have hbc := WeierstrassCurve.baseChange_integralModel_eq O_F (W.baseChange F)
          have h1 :
              algebraMap O_F F ((W.baseChange F).integralModel O_F).a₁ = (W.baseChange F).a₁ :=
            congrArg WeierstrassCurve.a₁ hbc
          have h2 :
              algebraMap O_F F ((W.baseChange F).integralModel O_F).a₂ = (W.baseChange F).a₂ :=
            congrArg WeierstrassCurve.a₂ hbc
          have h3 :
              algebraMap O_F F ((W.baseChange F).integralModel O_F).a₃ = (W.baseChange F).a₃ :=
            congrArg WeierstrassCurve.a₃ hbc
          have h4 :
              algebraMap O_F F ((W.baseChange F).integralModel O_F).a₄ = (W.baseChange F).a₄ :=
            congrArg WeierstrassCurve.a₄ hbc
          have h6 :
              algebraMap O_F F ((W.baseChange F).integralModel O_F).a₆ = (W.baseChange F).a₆ :=
            congrArg WeierstrassCurve.a₆ hbc
          have hx_eq : algebraMap O_F F ⟨x, hx⟩ = x := rfl
          have hy_eq : algebraMap O_F F ⟨y, hy⟩ = y := rfl
          simp only [map_add, map_mul, map_pow, hx_eq, hy_eq, h1, h2, h3, h4, h6]; exact heq
        have hres_eq := congrArg (IsLocalRing.residue O_F) heqO
        simp only [map_add, map_mul, map_pow] at hres_eq; exact hres_eq
      have hns_pt' := hres_x ▸ hres_y ▸ hns_pt
      rw [WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one _ _ hσx hns_pt',
        WeierstrassCurve.Affine.Point.reductionHom_some_of_valuation_le_one _ _ hx hns_pt]
      exact (WeierstrassCurve.Affine.Point.some.injEq _ _ _ _ _ _).mpr ⟨hres_x, hres_y⟩
    · push Not at hx
      have hσx : 1 < ValuativeRel.valuation F (σF.toAlgHom x) := by
        rw [AlgEquiv.toAlgHom_apply, ← not_le, hσF_le, not_le]; exact hx
      rw [WeierstrassCurve.Affine.Point.reductionHom_some_of_one_lt _ _ hσx,
        WeierstrassCurve.Affine.Point.reductionHom_some_of_one_lt _ _ hx]

private lemma ker_reductionHom_torsionBy_ne_bot_of_isOrdinary
    {K F : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field F] [ValuativeRel F]
    [DecidableEq F] [Algebra K F] [ValuativeExtension K F]
    {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer)
    (hord : (let O_K := ↥(ValuativeRel.valuation K).integer
      have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
      ((W.integralModel O_K).map (IsLocalRing.residue O_K)).IsOrdinary p))
    [(W.baseChange F).IsIntegral ↥(ValuativeRel.valuation F).valuationSubring]
    [((W.baseChange F).integralModel ↥(ValuativeRel.valuation F).valuationSubring).IsElliptic]
    [DecidableEq (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).valuationSubring)]
    (hmodel_eq :
      let O_K := ↥(ValuativeRel.valuation K).integer
      have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
      (W.baseChange F).integralModel ↥(ValuativeRel.valuation F).valuationSubring =
        (W.integralModel O_K).map (ringOfIntegersToValSubring (K := K) (L := F)))
    (hcard_F : Nat.card (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)) = p ^ 2) :
    ((WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
        (ValuativeRel.valuation F)).comp
      (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)).subtype).ker ≠ ⊥ := by
  intro hbot; have _ : Fact p.Prime := ⟨hp⟩
  let O_K := ↥(ValuativeRel.valuation K).integer
  let O_F := ↥(ValuativeRel.valuation F).valuationSubring
  let k_F := IsLocalRing.ResidueField O_F
  let ι_O : O_K →+* O_F := ringOfIntegersToValSubring
  have _ : IsLocalHom ι_O := isLocalHom_ringOfIntegersToValSubring
  have _ : CharP k_F p :=
    (RingHom.charP_iff_charP (IsLocalRing.ResidueField.map ι_O) p).mp inferInstance
  have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
  let W_int : WeierstrassCurve O_K := W.integralModel O_K
  have _ : W_int.IsElliptic := isElliptic_integralModel_of_hasGoodReduction W hgood
  let W_red := W_int.map (IsLocalRing.residue O_K)
  have _ : W_red.IsElliptic := isElliptic_map W_int (IsLocalRing.residue O_K)
  let W_red_F := ((W.baseChange F).integralModel O_F).map (IsLocalRing.residue O_F)
  have _ : W_red_F.IsElliptic :=
    isElliptic_map ((W.baseChange F).integralModel O_F) (IsLocalRing.residue O_F)
  have hord_F : W_red_F.IsOrdinary p := by
    let _ : Algebra (IsLocalRing.ResidueField O_K) k_F :=
      (IsLocalRing.ResidueField.map ι_O).toAlgebra
    have hbc : W_red_F = W_red.baseChange k_F := by
      change ((W.baseChange F).integralModel O_F).map (IsLocalRing.residue O_F) =
        (W_int.map (IsLocalRing.residue O_K)).map (IsLocalRing.ResidueField.map ι_O)
      rw [hmodel_eq, WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
    rw [hbc]; exact (WeierstrassCurve.isOrdinary_baseChange_iff k_F).mpr hord
  let φp := TauCeti.Isogeny.mulByIntIsogenyOfNeZero W_red_F.toAffine
    (Int.natCast_ne_zero.mpr hp.ne_zero)
  have hker_le : Nat.card φp.ker ≤ p :=
    (TauCeti.Isogeny.card_ker_le_separableDegree φp).trans
      ((WeierstrassCurve.isOrdinary_iff_separableDegree_mulByIntIsogenyOfNeZero_eq p W_red_F
        hp).mp hord_F).le
  have _ : Finite φp.ker := by
    by_cases h0 : Nat.card φp.ker = 0
    · exfalso; have _ : Nonempty φp.ker := ⟨0⟩; exact Nat.card_pos.ne' h0
    · exact Nat.finite_of_card_ne_zero h0
  have _ : Finite (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_F]; exact pow_ne_zero 2 hp.ne_zero)
  let redF := WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
    (ValuativeRel.valuation F)
  have hself : W_red_F.toAffine = (W_red_F.baseChange k_F).toAffine :=
    (congrArg WeierstrassCurve.toAffine (WeierstrassCurve.map_id W_red_F)).symm
  let intoKer : AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ) → φp.ker :=
    fun Q ↦ ⟨pointCast hself (redF Q.val), by
      have hQ0 : (p : ℤ) • Q.val = 0 := by
        rw [natCast_zsmul]; exact AddSubgroup.torsionBy.nsmul_iff.mp Q.property
      rw [TauCeti.Isogeny.mem_ker_mulByIntIsogenyOfNeZero_iff, ← map_zsmul, ← map_zsmul,
        hQ0, map_zero, map_zero]⟩
  have hinj : Function.Injective intoKer := fun P Q h ↦ by
    have hmem : P - Q ∈ (redF.comp
        (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)).subtype).ker := by
      rw [AddMonoidHom.mem_ker]; change redF (P - Q).val = 0
      rw [AddSubgroup.coe_sub, map_sub, sub_eq_zero]
      exact (pointCast hself).injective (congrArg Subtype.val h)
    rw [hbot, AddSubgroup.mem_bot, sub_eq_zero] at hmem; exact hmem
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ))
  let _ := Fintype.ofFinite φp.ker
  have hle : Nat.card (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)) ≤
      Nat.card φp.ker := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective intoKer hinj
  rw [hcard_F] at hle; nlinarith [hp.two_le]

private lemma ker_reductionHom_torsionBy_ne_top_of_isOrdinary
    {K F : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K]
    [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [DecidableEq F]
    [Algebra K F] [ValuativeExtension K F]
    {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer)
    (hord : (let O_K := ↥(ValuativeRel.valuation K).integer
      have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
      ((W.integralModel O_K).map (IsLocalRing.residue O_K)).IsOrdinary p))
    [(W.baseChange F).IsIntegral ↥(ValuativeRel.valuation F).valuationSubring]
    [((W.baseChange F).integralModel ↥(ValuativeRel.valuation F).valuationSubring).IsElliptic]
    [DecidableEq (IsLocalRing.ResidueField ↥(ValuativeRel.valuation F).valuationSubring)]
    (hW_F_eq :
      let O_K := ↥(ValuativeRel.valuation K).integer
      have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
      W.baseChange F =
        ((W.integralModel O_K).map (ringOfIntegersToValSubring (K := K) (L := F))).baseChange F)
    (hcard_F : Nat.card (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)) = p ^ 2) :
    ((WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
        (ValuativeRel.valuation F)).comp
      (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)).subtype).ker ≠ ⊤ := by
  intro htop; have _ : Fact p.Prime := ⟨hp⟩
  let O_K := ↥(ValuativeRel.valuation K).integer
  let O_F := ↥(ValuativeRel.valuation F).valuationSubring
  have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
  let W_int : WeierstrassCurve O_K := W.integralModel O_K
  have _ : W_int.IsElliptic := isElliptic_integralModel_of_hasGoodReduction W hgood
  let W_red := W_int.map (IsLocalRing.residue O_K)
  have _ : W_red.IsElliptic := isElliptic_map W_int (IsLocalRing.residue O_K)
  have hheight1 : W_red.formalGroup.height p = 1 :=
    (WeierstrassCurve.isOrdinary_iff_height_formalGroup_eq_one W_red).mp hord
  let ι_O : O_K →+* O_F := ringOfIntegersToValSubring
  let W_int_F : WeierstrassCurve O_F := W_int.map ι_O
  have _ : W_int_F.IsElliptic := isElliptic_map W_int ι_O
  obtain ⟨zOf, hz_inj, _, hz_lt, hz_root⟩ :=
    exists_formalGroup_nsmulSeries_root_of_kerReduction W_int_F p
  have hcoeff := coeff_nsmulSeries_of_formalGroup_height W_int hheight1
  let N_F : NormedField F := TauCeti.normalizedNormedField F
  have hCS_F := TauCeti.normalizedNormedField_completeSpace F
  have hU_F := TauCeti.normalizedNormedField_isUltrametricDist F
  let c : ℕ → F := fun n ↦ algebraMap O_F F ((W_int_F.formalGroup.nsmulSeries p).coeff n)
  have hc_map : ∀ n, (W_int_F.formalGroup.nsmulSeries p).coeff n =
      ι_O ((W_int.formalGroup.nsmulSeries p).coeff n) := fun n ↦ by
    dsimp only [W_int_F]
    rw [WeierstrassCurve.map_formalGroup, ← FormalGroup.map_nsmulSeries, PowerSeries.coeff_map]
  have hc_le : ∀ n, @Norm.norm F N_F.toNorm (c n) ≤ 1 := fun n ↦ by
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.mem_integer_iff_normalizedAbsoluteValue_le_one _).mp
      ((W_int_F.formalGroup.nsmulSeries p).coeff n).property
  have hc_lt : ∀ n < p, @Norm.norm F N_F.toNorm (c n) < 1 := fun n hn ↦ by
    have hmem_mK := (IsLocalRing.residue_eq_zero_iff _).mp (hcoeff.2.2.1 n (by simpa using hn))
    have hval_lt_K : ValuativeRel.valuation K
        (algebraMap O_K K ((W_int.formalGroup.nsmulSeries p).coeff n)) < 1 :=
      lt_of_le_of_ne ((W_int.formalGroup.nsmulSeries p).coeff n).property fun h1 ↦
        ((IsLocalRing.mem_maximalIdeal _).mp hmem_mK)
          ((Valuation.Integers.isUnit_iff_valuation_eq_one
            (Valuation.integer.integers (ValuativeRel.valuation K))).mpr h1)
    have hval_lt_F : ValuativeRel.valuation F (c n) < 1 := by
      have hcn : c n = algebraMap K F
          (algebraMap O_K K ((W_int.formalGroup.nsmulSeries p).coeff n)) := by
        dsimp only [c]; rw [hc_map]; rfl
      rw [hcn]; exact (ValuativeExtension.valuation_algebraMap_lt_one_iff _).mpr hval_lt_K
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.normalizedAbsoluteValue_lt_one_iff _).mpr hval_lt_F
  have hc_eq : @Norm.norm F N_F.toNorm (c p) = 1 := by
    have huF : IsUnit ((W_int_F.formalGroup.nsmulSeries p).coeff p) := by
      rw [hc_map]; exact (by simpa using hcoeff.2.2.2 : IsUnit _).map ι_O
    rw [TauCeti.normalizedNormedField_norm_def]
    exact_mod_cast (TauCeti.normalizedAbsoluteValue_eq_one_iff _).mpr
      ((isUnit_valSubring_iff_valuation_eq_one _).mp huF)
  let castF := pointCast (congrArg WeierstrassCurve.toAffine hW_F_eq)
  let redF := WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
    (ValuativeRel.valuation F)
  let toRoot : AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ) → F := fun Q ↦
    zOf ⟨castF Q.val, by
      refine ⟨by rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.property, map_zero], ?_⟩
      have hred0 : redF Q.val = 0 :=
        (htop ▸ trivial : Q ∈ (redF.comp
          (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)).subtype).ker)
      rcases (WeierstrassCurve.Affine.Point.reductionHom_eq_zero_iff
          (ValuativeRel.valuation F) Q.val).mp hred0 with h0 | hgt
      · left; rw [h0, map_zero]
      · right; rwa [pointCast_xCoord]⟩
  have htoRoot_inj : Function.Injective toRoot := fun P Q h ↦
    Subtype.ext (castF.injective (congrArg Subtype.val (hz_inj h)))
  have _ : Finite (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)) :=
    Nat.finite_of_card_ne_zero (by rw [hcard_F]; exact pow_ne_zero 2 hp.ne_zero)
  let _ := Fintype.ofFinite (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ))
  let S : Finset F := Finset.univ.image toRoot
  have hS_le : S.card ≤ p := @card_roots_powerSeries_le F N_F hCS_F hU_F p c hc_le hc_lt hc_eq S
    (fun z hz ↦ by
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hz
      rw [TauCeti.normalizedNormedField_norm_def]; exact_mod_cast hz_lt _)
    (fun z hz ↦ by
      obtain ⟨Q, _, rfl⟩ := Finset.mem_image.mp hz
      convert hz_root _
      exact TauCeti.normalizedNormedField_topology_eq F)
  rw [Finset.card_image_of_injective _ htoRoot_inj, Finset.card_univ,
    ← Nat.card_eq_fintype_card, hcard_F] at hS_le
  nlinarith [hp.two_le]

private lemma wild_inertia_of_good_ordinary
    {K : Type u} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [DecidableEq (AlgebraicClosure K)]
    {p : ℕ} (hp : p.Prime)
    [CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p]
    (W : WeierstrassCurve K) [W.IsElliptic]
    (hgood : W.HasGoodReduction ↥(ValuativeRel.valuation K).integer)
    (hord : (let O_K := ↥(ValuativeRel.valuation K).integer
      have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
      ((W.integralModel O_K).map (IsLocalRing.residue O_K)).IsOrdinary p))
    (H : AddSubgroup (W.torsionPoints K p)) (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : TauCeti.inertiaSubgroup K, ∀ P ∈ H,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P ∈ H) :
    (∀ σ : TauCeti.inertiaSubgroup K, ∀ P ∈ H,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P = P) ∨
    (∀ σ : TauCeti.inertiaSubgroup K, ∀ P : W.torsionPoints K p,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P - P ∈ H) := by
  let O_K := ↥(ValuativeRel.valuation K).integer
  have _ : Fact p.Prime := ⟨hp⟩; have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
  let W_int : WeierstrassCurve O_K := W.integralModel O_K
  have _ : W_int.IsElliptic := isElliptic_integralModel_of_hasGoodReduction W hgood
  let Ω := AlgebraicClosure K
  let M_div : IntermediateField K Ω :=
    IntermediateField.map (separableClosure K Ω).val (W.divisionField p)
  have _ : FiniteDimensional K (W.divisionField p) :=
    WeierstrassCurve.finiteDimensional_divisionField W p
  have _ : FiniteDimensional K M_div :=
    Module.Finite.equiv (IntermediateField.equivMap (W.divisionField p) _).toLinearEquiv
  let F : IntermediateField K Ω := IntermediateField.normalClosure K M_div Ω
  have _ : FiniteDimensional K F := normalClosure.is_finiteDimensional K M_div Ω
  have _ : Normal K F := normalClosure.normal K M_div Ω
  let _ : DecidableEq F := Classical.decEq _
  let _ : ValuativeRel F := TauCeti.algebraicExtensionValuativeRel K F
  let _ : TopologicalSpace F := TauCeti.algebraicExtensionNormedFieldTopology K F
  have _ : IsNonarchimedeanLocalField F := TauCeti.finiteExtension_isNonarchimedeanLocalField K F
  have _ : ValuativeExtension K F := TauCeti.algebraicExtension_valuativeExtension K F
  let O_F := ↥(ValuativeRel.valuation F).valuationSubring
  let k_F := IsLocalRing.ResidueField O_F
  let _ : DecidableEq k_F := Classical.decEq _
  let ι_O : O_K →+* O_F := ringOfIntegersToValSubring
  let W_int_F : WeierstrassCurve O_F := W_int.map ι_O
  have hW_int_F_ell : W_int_F.IsElliptic := isElliptic_map W_int ι_O
  have hW_F_eq : W.baseChange F = W_int_F.baseChange F := by
    rw [← WeierstrassCurve.baseChange_integralModel_eq O_K W]
    change (W_int.map (algebraMap O_K K)).map (algebraMap K F) =
      (W_int.map ι_O).map (algebraMap O_F F)
    rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map]; congr 1
  have _ : (W.baseChange F).IsIntegral O_F :=
    (WeierstrassCurve.isIntegral_iff O_F (W.baseChange F)).mpr ⟨W_int_F, hW_F_eq⟩
  have hmodel_eq : (W.baseChange F).integralModel O_F = W_int_F :=
    WeierstrassCurve.map_injective (IsFractionRing.injective O_F F)
      ((WeierstrassCurve.baseChange_integralModel_eq O_F (W.baseChange F)).trans hW_F_eq)
  have _ : ((W.baseChange F).integralModel O_F).IsElliptic := hmodel_eq.symm ▸ hW_int_F_ell
  let hmap : AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ) →+ W.torsionPoints K p :=
    { toFun := fun P ↦ ⟨WeierstrassCurve.Affine.Point.map (W' := W.toAffine) F.val P.val,
        AddSubgroup.torsionBy.nsmul_iff.mpr (by
          rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero _)
      map_add' := fun P Q ↦ Subtype.ext (map_add _ P.val Q.val) }
  have hmap_inj : Function.Injective hmap := fun _ _ h ↦ Subtype.ext
    (WeierstrassCurve.Affine.Point.map_injective (W' := W.toAffine) F.val (congrArg Subtype.val h))
  have hcard_Ω := natCard_torsionPoints_eq W hp.ne_zero
  have hcard_F :=
    natCard_torsionBy_of_divisionField_map_le W hp F (IntermediateField.le_normalClosure M_div)
  let e_tor : AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ) ≃+
      W.torsionPoints K p := addEquivOfNatCardEq hp hmap hmap_inj hcard_F hcard_Ω
  let redF := WeierstrassCurve.Affine.Point.reductionHom (W := (W.baseChange F).toAffine)
    (ValuativeRel.valuation F)
  let redTor :=
    redF.comp (AddSubgroup.torsionBy (W.baseChange F).toAffine.Point (p : ℤ)).subtype
  let f : W.torsionPoints K p →+ _ := redTor.comp e_tor.symm.toAddMonoidHom
  have hf_triv : ∀ (σ : TauCeti.inertiaSubgroup K) (P : W.torsionPoints K p),
      f (Multiplicative.toAdd (W.modPGaloisRep K p σ.val) P) = f P := by
    intro σ P; obtain ⟨Q, rfl⟩ := e_tor.surjective P
    let σF : Gal(F/K) := σ.val.restrictNormal F
    have hact_eq : Multiplicative.toAdd (W.modPGaloisRep K p σ.val) (e_tor Q) =
        e_tor ⟨WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σF.toAlgHom Q.val,
          AddSubgroup.torsionBy.nsmul_iff.mpr (by
            rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp Q.property, map_zero])⟩ := by
      apply Subtype.ext; rw [WeierstrassCurve.coe_modPGaloisRep_apply]
      change WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.val.toAlgHom
          (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) F.val Q.val) =
        WeierstrassCurve.Affine.Point.map (W' := W.toAffine) F.val
          (WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σF.toAlgHom Q.val)
      rw [WeierstrassCurve.Affine.Point.map_map, WeierstrassCurve.Affine.Point.map_map,
        show σ.val.toAlgHom.comp F.val = F.val.comp σF.toAlgHom from
          AlgHom.ext fun x ↦ (σ.val.restrictNormal_commutes F x).symm]
    rw [hact_eq]
    change redF (e_tor.symm (e_tor _)).val = redF (e_tor.symm (e_tor Q)).val
    rw [e_tor.symm_apply_apply, e_tor.symm_apply_apply]
    exact reductionHom_map_eq_of_mem_ramZero (K := K) (F := F) W W_int_F hW_F_eq σF
      (TauCeti.restrictNormal_mem_lowerRamificationGroup_zero F σ.property) Q.val
  have hker_bot : f.ker ≠ ⊥ := fun hbot ↦
    ker_reductionHom_torsionBy_ne_bot_of_isOrdinary (K := K) (F := F) hp W hgood hord
      hmodel_eq hcard_F (eq_bot_iff.mpr fun Q hQ ↦ by
        have hmem : e_tor Q ∈ f.ker := by
          rw [AddMonoidHom.mem_ker]; change redTor (e_tor.symm (e_tor Q)) = 0
          rw [e_tor.symm_apply_apply]; exact hQ
        rw [hbot, AddSubgroup.mem_bot] at hmem
        exact e_tor.injective (hmem.trans (map_zero e_tor).symm))
  have hker_top : f.ker ≠ ⊤ := fun htop ↦
    ker_reductionHom_torsionBy_ne_top_of_isOrdinary (K := K) (F := F) hp W hgood hord
      hW_F_eq hcard_F (eq_top_iff.mpr fun Q _ ↦ by
        have hmem : e_tor Q ∈ f.ker := htop ▸ trivial
        rw [AddMonoidHom.mem_ker] at hmem
        change redTor (e_tor.symm (e_tor Q)) = 0 at hmem; rwa [e_tor.symm_apply_apply] at hmem)
  exact line_dichotomy_of_invariant_hom hp hcard_Ω
    (fun σ : TauCeti.inertiaSubgroup K ↦
      (Multiplicative.toAdd (W.modPGaloisRep K p σ.val)).toAddMonoidHom)
    H hH_bot hH_top hH_inv f hker_bot hker_top hf_triv

/-! ### Section 5: Main theorem -/

private lemma exists_galois_equiv_adicCompletion
    {F : Type*} [Field F] [NumberField F] [DecidableEq (AlgebraicClosure F)]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
    [DecidableEq (AlgebraicClosure (v.adicCompletion F))]
    (E : WeierstrassCurve F) [E.IsElliptic] (C : WeierstrassCurve.VariableChange F)
    {p : ℕ} (hp : p.Prime) :
    let K := v.adicCompletion F
    let W : WeierstrassCurve K := (C • E).baseChange K
    ∃ (resGal : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup F)
      (e_loc : E.torsionPoints F p ≃+ W.torsionPoints K p),
      (∀ σ : TauCeti.inertiaSubgroup K, resGal σ.val = WeierstrassCurve.restrictInertiaHom F v σ) ∧
      (∀ (σ : Field.absoluteGaloisGroup K) (P : E.torsionPoints F p),
        e_loc (Multiplicative.toAdd (E.modPGaloisRep F p (resGal σ)) P) =
          Multiplicative.toAdd (W.modPGaloisRep K p σ) (e_loc P)) := by
  let K := v.adicCompletion F
  let W : WeierstrassCurve K := (C • E).baseChange K
  let ι : AlgebraicClosure F →ₐ[F] AlgebraicClosure K := IsAlgClosed.lift
  let _ : Algebra (AlgebraicClosure F) (AlgebraicClosure K) := ι.toAlgebra
  have _ : IsScalarTower F (AlgebraicClosure F) (AlgebraicClosure K) :=
    IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  let resGal : Field.absoluteGaloisGroup K →* Field.absoluteGaloisGroup F :=
    (Field.absoluteGaloisGroup.mapOfAlgebra F K).toMonoidHom
  have hres_comm : ∀ (σ : Field.absoluteGaloisGroup K) (x : AlgebraicClosure F),
      ι (DFunLike.coe (F := Gal(AlgebraicClosure F/F)) (resGal σ) x) =
        DFunLike.coe (F := Gal(AlgebraicClosure K/K)) σ (ι x) := fun σ x ↦
    ((σ : Gal(AlgebraicClosure K/K)).restrictScalarsHom F).restrictNormal_commutes
      (AlgebraicClosure F) x
  have hres_inert : ∀ σ : TauCeti.inertiaSubgroup K,
      resGal σ.val = WeierstrassCurve.restrictInertiaHom F v σ := fun σ ↦
    AlgEquiv.ext fun x ↦ ι.injective
      ((hres_comm σ.val x).trans (WeierstrassCurve.restrictInertiaHom_commutes F v σ x).symm)
  let e_vc := E.pointEquivVariableChange (AlgebraicClosure F) C
  have hbase_eq : ((C • E).baseChange (AlgebraicClosure K)).toAffine =
      (W.baseChange (AlgebraicClosure K)).toAffine := by congr 1
  let map_ι : (E.baseChange (AlgebraicClosure F)).toAffine.Point →+
      (W.baseChange (AlgebraicClosure K)).toAffine.Point :=
    ((pointCast hbase_eq).toAddMonoidHom.comp
      (WeierstrassCurve.Affine.Point.map (W' := (C • E).toAffine) ι)).comp e_vc.symm.toAddMonoidHom
  have hmap_ι_inj : Function.Injective map_ι :=
    ((pointCast hbase_eq).injective.comp
      (WeierstrassCurve.Affine.Point.map_injective (W' := (C • E).toAffine) ι)).comp
      e_vc.symm.injective
  let htor_map : E.torsionPoints F p →+ W.torsionPoints K p :=
    { toFun := fun P ↦ ⟨map_ι P.val, AddSubgroup.torsionBy.nsmul_iff.mpr (by
        rw [← map_nsmul, AddSubgroup.torsionBy.nsmul_iff.mp P.property, map_zero])⟩
      map_zero' := Subtype.ext (map_zero map_ι)
      map_add' := fun P Q ↦ Subtype.ext (map_add map_ι P.val Q.val) }
  let e_loc : E.torsionPoints F p ≃+ W.torsionPoints K p :=
    addEquivOfNatCardEq hp htor_map
      (fun _ _ h ↦ Subtype.ext (hmap_ι_inj (congrArg Subtype.val h)))
      (natCard_torsionPoints_eq E hp.ne_zero) (natCard_torsionPoints_eq W hp.ne_zero)
  refine ⟨resGal, e_loc, hres_inert, fun σ P ↦ Subtype.ext ?_⟩
  change pointCast hbase_eq (WeierstrassCurve.Affine.Point.map (W' := (C • E).toAffine) ι
      (e_vc.symm ((Multiplicative.toAdd (E.modPGaloisRep F p (resGal σ)) P).val))) =
    (Multiplicative.toAdd (W.modPGaloisRep K p σ) (e_loc P)).val
  rw [WeierstrassCurve.coe_modPGaloisRep_apply F E p (resGal σ) P,
    WeierstrassCurve.coe_modPGaloisRep_apply K W p σ (e_loc P)]
  change pointCast hbase_eq (WeierstrassCurve.Affine.Point.map (W' := (C • E).toAffine) ι
      (e_vc.symm
        (WeierstrassCurve.Affine.Point.map (W' := E.toAffine) (resGal σ).toAlgHom P.val))) =
    WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom
      (pointCast hbase_eq (WeierstrassCurve.Affine.Point.map (W' := (C • E).toAffine) ι
        (e_vc.symm P.val)))
  rw [← WeierstrassCurve.map_pointEquivVariableChange_symm, WeierstrassCurve.Affine.Point.map_map,
    show ι.comp (resGal σ).toAlgHom = (σ.toAlgHom.restrictScalars F).comp ι from
      AlgHom.ext fun x ↦ hres_comm σ x, ← WeierstrassCurve.Affine.Point.map_map]
  generalize (WeierstrassCurve.Affine.Point.map (W' := (C • E).toAffine) ι (e_vc.symm P.val)) = Q
  cases Q with
  | zero =>
    change pointCast hbase_eq (WeierstrassCurve.Affine.Point.map (W' := (C • E).toAffine)
        (σ.toAlgHom.restrictScalars F) 0) =
      WeierstrassCurve.Affine.Point.map (W' := W.toAffine) σ.toAlgHom (pointCast hbase_eq 0)
    rw [map_zero, map_zero, map_zero]
  | @some x y hxy =>
    have hcast_some : ∀ {W₁ W₂ : WeierstrassCurve.Affine (AlgebraicClosure K)} (h : W₁ = W₂)
        (a b : AlgebraicClosure K) (hab : W₁.Nonsingular a b),
        pointCast h (WeierstrassCurve.Affine.Point.some a b hab) =
          WeierstrassCurve.Affine.Point.some a b (h ▸ hab) := fun h _ _ _ ↦ by subst h; rfl
    rw [WeierstrassCurve.Affine.Point.map_some, hcast_some, hcast_some,
      WeierstrassCurve.Affine.Point.map_some]; rfl

/-- **Serre's wild-inertia classification**: let `E / ℚ` be an elliptic curve that is semistable at
the prime `v` above an odd prime `p ≥ 3`, and let `H ≤ E(ℚ̄)[p]` be a nontrivial proper
`Gal(ℚ̄/ℚ)`-invariant subgroup. Then the local inertia subgroup at `v` acts trivially either on `H`
or on the quotient `E(ℚ̄)[p] / H`. -/
theorem wild_inertia_trivial_on_sub_or_quot
    [DecidableEq (AlgebraicClosure ℚ)]
    (E : WeierstrassCurve ℚ) [E.IsElliptic] {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p)
    {H : AddSubgroup (E.torsionPoints ℚ p)} (hH_bot : H ≠ ⊥) (hH_top : H ≠ ⊤)
    (hH_inv : ∀ σ : Field.absoluteGaloisGroup ℚ, ∀ P ∈ H,
      Multiplicative.toAdd (E.modPGaloisRep ℚ p σ) P ∈ H)
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 ℚ))
    (hvp : (p : 𝓞 ℚ) ∈ v.asIdeal)
    (hsemi : E.algorithmicOggExponent (Localization.AtPrime v.asIdeal) ≤ 1) :
    (∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P ∈ H,
      Multiplicative.toAdd
        (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P = P) ∨
    (∀ σ : TauCeti.inertiaSubgroup (v.adicCompletion ℚ), ∀ P : E.torsionPoints ℚ p,
      Multiplicative.toAdd
        (E.modPGaloisRep ℚ p (WeierstrassCurve.restrictInertiaHom ℚ v σ)) P - P ∈ H) := by
  let K := v.adicCompletion ℚ
  let _ : DecidableEq (AlgebraicClosure K) := Classical.decEq _
  obtain ⟨hp_unif, hchar_p⟩ := local_prime_properties_rat hp v hvp
  have _ : CharP (IsLocalRing.ResidueField ↥(ValuativeRel.valuation K).integer) p := hchar_p
  obtain ⟨C, hred⟩ := hasGood_or_hasMult_adicCompletion_of_ogg_le_one E v hsemi
  let W : WeierstrassCurve K := @WeierstrassCurve.baseChange ℚ _ (C • E) K _
    (IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v)
  have hW_eq : W = (C • E).baseChange K := congrArg (C • E).map (RingHom.ext_rat _ _)
  rw [← hW_eq] at hred
  have _ : W.IsElliptic := hW_eq.symm ▸ (inferInstance : ((C • E).baseChange K).IsElliptic)
  obtain ⟨resGal, e_loc, hres_inert, he_comm⟩ := exists_galois_equiv_adicCompletion v E C hp
  let H_loc : AddSubgroup (W.torsionPoints K p) := H.map e_loc.toAddMonoidHom
  have hH_loc_bot : H_loc ≠ ⊥ := fun hbot ↦ hH_bot (eq_bot_iff.mpr fun x hx ↦ by
    have hx' : e_loc x ∈ H_loc := ⟨x, hx, rfl⟩
    rw [hbot, AddSubgroup.mem_bot] at hx'; exact e_loc.injective (by simpa using hx'))
  have hH_loc_top : H_loc ≠ ⊤ := fun htop ↦ hH_top (eq_top_iff.mpr fun x _ ↦ by
    obtain ⟨y, hy, hyx⟩ := (htop ▸ trivial : e_loc x ∈ H_loc); exact (e_loc.injective hyx) ▸ hy)
  have hH_loc_inv : ∀ σ : Field.absoluteGaloisGroup K, ∀ Q ∈ H_loc,
      Multiplicative.toAdd (W.modPGaloisRep K p σ) Q ∈ H_loc := by
    rintro σ _ ⟨P, hP, rfl⟩; exact ⟨_, hH_inv (resGal σ) P hP, he_comm σ P⟩
  have hloc_dich : (∀ σ : TauCeti.inertiaSubgroup K, ∀ Q ∈ H_loc,
      Multiplicative.toAdd (W.modPGaloisRep K p σ.val) Q = Q) ∨
      (∀ σ : TauCeti.inertiaSubgroup K, ∀ Q : W.torsionPoints K p,
        Multiplicative.toAdd (W.modPGaloisRep K p σ.val) Q - Q ∈ H_loc) := by
    rcases hred with hgood | hmult
    · let O_K := ↥(ValuativeRel.valuation K).integer
      have _ : W.IsIntegral O_K := isIntegral_of_hasGoodReduction hgood
      by_cases hord : ((W.integralModel O_K).map (IsLocalRing.residue O_K)).IsOrdinary p
      · exact wild_inertia_of_good_ordinary hp W hgood hord H_loc hH_loc_bot hH_loc_top
          (fun σ ↦ hH_loc_inv σ.val)
      · exact False.elim (not_isSupersingular_of_galoisInvariant_torsionSubgroup hp hp_unif
          W hgood H_loc hH_loc_bot hH_loc_top hH_loc_inv
          ((WeierstrassCurve.not_isOrdinary).mp hord))
    · exact wild_inertia_of_hasMultiplicativeReduction hp hp3 W hmult H_loc hH_loc_bot hH_loc_top
        (fun σ ↦ hH_loc_inv σ.val)
  rcases hloc_dich with hL | hR
  · left; intro σ P hP
    exact e_loc.injective
      (by rw [← hres_inert σ, he_comm σ.val P]; exact hL σ (e_loc P) ⟨P, hP, rfl⟩)
  · right; intro σ P
    have hmem := hR σ (e_loc P); rw [← he_comm σ.val P, ← map_sub, hres_inert σ] at hmem
    obtain ⟨Q, hQ, hQP⟩ := hmem; exact (e_loc.injective hQP) ▸ hQ

end PaperLib.NumberTheory
