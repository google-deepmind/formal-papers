module

public import PaperLib.FieldTheory.FunctionField.Gonality
public import PaperLib.FieldTheory.Transcendence.LinearDisjointness

import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.Nullstellensatz
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.ConstantExtension.LinearDisjoint
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RiemannRoch
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Chevalley's Genus-Zero Constant-Descent Theorem

This module establishes Chevalley's genus-zero constant-descent theorem for one-variable algebraic
function fields:

* `TauCeti.IsFunctionField.mem_riemannRochSpace_nsmul_poles_map`: pole bounds `f ∈ L(n (z)_∞)` map
  forward along any extension `F' / k'` of a function field `F / k`, without requiring `F' / F` to
  be integral.
* `TauCeti.IsFunctionField.dim_nsmul_poles_le_of_linearDisjoint`: when `k'` and `F` are linearly
  disjoint over `k`, `ℓ_{F/k}(n (z)_∞) ≤ ℓ_{F'/k'}(n (z)_∞)`.
* `TauCeti.IsFunctionField.genus_eq_zero_of_constantCompositum_algEquiv_ratFunc`: over a perfect
  field `k` (in particular when `[CharZero k]`), if `F / k` becomes `M`-isomorphic to `RatFunc M`
  after a linearly disjoint constant extension `M / k` inside a common overfield `Ω`, then
  `genus k F = 0`.
* `TauCeti.IsFunctionField.exists_finiteDimensional_adjoin_eq_adjoin_simple`: over a perfect field
  `k` (in particular when `[CharZero k]`), when `F · M ≃ₐ[M] RatFunc M` for a linearly disjoint
  constant extension `M / k`, any finite generating tuple `c : Fin l → F` of `F / k` generates a
  simple transcendental extension `k₀(t)` over a finite subextension `k₀ / k` inside any
  algebraically closed extension `L` of `F / k`.

## Main declarations

* `TauCeti.IsFunctionField.mem_riemannRochSpace_nsmul_poles_map`
* `TauCeti.IsFunctionField.dim_nsmul_poles_le_of_linearDisjoint`
* `TauCeti.IsFunctionField.genus_eq_zero_of_constantCompositum_algEquiv_ratFunc`
* `TauCeti.IsFunctionField.exists_finiteDimensional_adjoin_eq_adjoin_simple`

## References

* Partha Kumbhakar, Varadharaj Ravi Srinivasan, *A note on internality of certain differential
  systems*, arXiv:2509.02439 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField IntermediateField.algebraAdjoinAdjoin Polynomial WithZero

namespace TauCeti.IsFunctionField

section ChevalleyGenusZero

open TauCeti AlgebraicGeometry

/-- Pole bounds `f ∈ L(n (z)_∞)` map forward along any extension of one-variable function
fields `F' / k'` over `F / k`, without requiring `F' / F` to be integral. -/
theorem mem_riemannRochSpace_nsmul_poles_map
    {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F') (n : ℕ) (z : Fˣ) {f : F}
    (hf : f ∈ riemannRochSpace (n • Divisor.poles hF z)) :
    algebraMap F F' f ∈
      riemannRochSpace (n • Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  have hf' : algebraMap F F' f ≠ 0 := by
    simpa using (algebraMap F F').injective.ne hf0
  rw [mem_riemannRochSpace_iff_neg_le_ord hf0] at hf
  rw [mem_riemannRochSpace_iff_neg_le_ord hf']
  intro P'
  let v₀ : Valuation F ℤᵐ⁰ := P'.valuation.comap (algebraMap F F')
  have hv₀_triv : v₀.IsTrivialOn k :=
    { eq_one := fun c hc ↦ by
        simp only [v₀, Valuation.comap_apply, ← IsScalarTower.algebraMap_apply k F F',
          IsScalarTower.algebraMap_apply k k' F']
        exact P'.isTrivialOn.eq_one (algebraMap k k' c) ((map_ne_zero (algebraMap k k')).mpr hc) }
  rcases eq_or_ne v₀.ordIndex 0 with hind0 | hind_ne
  · have hord_zero : ∀ x : F, P'.ord (algebraMap F F' x) = 0 := fun x ↦ by
      have h1 : Valuation.ord v₀ x = 0 := by
        obtain ⟨m, hm⟩ := v₀.ordIndex_dvd_ord x
        rw [hind0, Nat.cast_zero, zero_mul] at hm
        exact hm
      rwa [Valuation.ord_def, Valuation.comap_apply, ← Place.ord_def] at h1
    rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles]
    change -(n • (-P'.ord (algebraMap F F' (z : F)) ⊔ 0)) ≤ P'.ord (algebraMap F F' f)
    simp [hord_zero]
  · let P : Place k F :=
      { valuation := v₀.normalization
        valuation_surjective := v₀.normalization_surjective hind_ne
        isTrivialOn := hv₀_triv.normalization }
    have hscale : ∀ x : F, P'.ord (algebraMap F F' x) = (v₀.ordIndex : ℤ) * P.ord x := fun x ↦ by
      have h1 := v₀.ord_normalization_mul_ordIndex x
      have h2 : Valuation.ord v₀ x = P'.ord (algebraMap F F' x) := by
        rw [Valuation.ord_def, Valuation.comap_apply, ← Place.ord_def]
      have h3 : Valuation.ord v₀.normalization x = P.ord x := by
        rw [Valuation.ord_def, ← P.ord_def]
      rw [← h2, ← h1, h3, mul_comm]
    have hP := hf P
    rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles] at hP
    rw [WeilDivisor.coeff_nsmul, Divisor.coeff_poles]
    change -((n : ℤ) * (-P'.ord (algebraMap F F' (z : F)) ⊔ 0)) ≤ P'.ord (algebraMap F F' f)
    rw [hscale (z : F), hscale f]
    have he : (0 : ℤ) ≤ v₀.ordIndex := Nat.cast_nonneg _
    by_cases hz : P.ord (z : F) < 0
    · have h1 : -P.ord (z : F) ⊔ 0 = -P.ord (z : F) := sup_eq_left.mpr (by omega)
      have h2 : -((v₀.ordIndex : ℤ) * P.ord (z : F)) ⊔ 0 =
          -((v₀.ordIndex : ℤ) * P.ord (z : F)) := sup_eq_left.mpr (by nlinarith)
      rw [h1] at hP
      rw [h2]
      nlinarith
    · have h1 : -P.ord (z : F) ⊔ 0 = 0 := sup_eq_right.mpr (by omega)
      have h2 : -((v₀.ordIndex : ℤ) * P.ord (z : F)) ⊔ 0 = 0 :=
        sup_eq_right.mpr (by nlinarith)
      rw [h1] at hP
      rw [h2]
      nlinarith

/-- If `F' / k'` is a function field extending `F / k` such that `k'` and `F` are linearly
disjoint over `k`, then `ℓ_{F/k}(n (z)_∞) ≤ ℓ_{F'/k'}(n (z)_∞)`. -/
theorem dim_nsmul_poles_le_of_linearDisjoint
    {k k' F F' : Type*} [Field k] [Field k'] [Field F] [Field F']
    [Algebra k k'] [Algebra k F] [Algebra k' F'] [Algebra F F'] [Algebra k F']
    [IsScalarTower k k' F'] [IsScalarTower k F F']
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F')
    (H : (IsScalarTower.toAlgHom k k' F').fieldRange.LinearDisjoint F) (n : ℕ) (z : Fˣ) :
    (n • Divisor.poles hF z).dim ≤
      (n • Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)).dim := by
  set D := n • Divisor.poles hF z
  set D' := n • Divisor.poles hF' (Units.map (algebraMap F F' : F →* F') z)
  have := finiteDimensional_riemannRochSpace hF D
  have := finiteDimensional_riemannRochSpace hF' D'
  let b := Module.finBasis k (riemannRochSpace D)
  have hli : LinearIndependent k' (algebraMap F F' ∘ (Subtype.val ∘ b)) :=
    H.linearIndependent_algebraMap_comp
      (b.linearIndependent.map' (riemannRochSpace D).subtype (Submodule.ker_subtype _))
  let v : Fin (Module.finrank k (riemannRochSpace D)) → riemannRochSpace D' :=
    fun i ↦ ⟨algebraMap F F' (b i), hF.mem_riemannRochSpace_nsmul_poles_map hF' n z (b i).property⟩
  have hv : LinearIndependent k' v := .of_comp (riemannRochSpace D').subtype hli
  simpa [Divisor.dim_def] using hv.fintype_card_le_finrank

private lemma zariski_algHom_of_fg {K Ω : Type*} [Field K] [IsAlgClosed K] [Field Ω] [Algebra K Ω]
    (S : Finset Ω) : Nonempty (Algebra.adjoin K (S : Set Ω) →ₐ[K] K) := by
  classical
  let A := Algebra.adjoin K (S : Set Ω)
  let eqv : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let π : MvPolynomial (Fin S.card) K →ₐ[K] A :=
    MvPolynomial.aeval fun i ↦ (⟨(eqv i : Ω), Algebra.subset_adjoin (eqv i).property⟩ : A)
  have hπ_surj : Function.Surjective π := by
    rintro ⟨x, hx⟩
    induction hx using Algebra.adjoin_induction with
    | mem y hy =>
      exact ⟨MvPolynomial.X (eqv.symm ⟨y, hy⟩), Subtype.ext (by simp [π])⟩
    | algebraMap r =>
      exact ⟨MvPolynomial.C r, Subtype.ext (by simp [π])⟩
    | add y z _ _ ihy ihz =>
      obtain ⟨py, hpy⟩ := ihy
      obtain ⟨pz, hpz⟩ := ihz
      exact ⟨py + pz, Subtype.ext (by
        simp [map_add, congrArg Subtype.val hpy, congrArg Subtype.val hpz])⟩
    | mul y z _ _ ihy ihz =>
      obtain ⟨py, hpy⟩ := ihy
      obtain ⟨pz, hpz⟩ := ihz
      exact ⟨py * pz, Subtype.ext (by
        simp [map_mul, congrArg Subtype.val hpy, congrArg Subtype.val hpz])⟩
  have hker_ne_top : RingHom.ker π.toRingHom ≠ ⊤ := by
    intro htop
    have h1 : (1 : MvPolynomial (Fin S.card) K) ∈ RingHom.ker π.toRingHom :=
      htop ▸ Submodule.mem_top
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  obtain ⟨𝔪, h𝔪_max, hker_le⟩ := Ideal.exists_le_maximal _ hker_ne_top
  obtain ⟨pt, h𝔪_eq⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K h𝔪_max
  have hker_eval : RingHom.ker π.toRingHom ≤ RingHom.ker (MvPolynomial.aeval pt).toRingHom := by
    intro p hp
    have hp𝔪 : p ∈ 𝔪 := hker_le hp
    rwa [h𝔪_eq, MvPolynomial.mem_vanishingIdeal_singleton_iff] at hp𝔪
  let liftRing : A →+* K := RingHom.liftOfSurjective π.toRingHom hπ_surj
    ⟨(MvPolynomial.aeval pt).toRingHom, hker_eval⟩
  exact ⟨{ liftRing with
    commutes' := fun r ↦ by
      have h : π (MvPolynomial.C r) = algebraMap K A r := by simp [π]
      rw [← h]
      change liftRing (π.toRingHom (MvPolynomial.C r)) = r
      rw [RingHom.liftOfSurjective_comp_apply]
      simp }⟩

attribute [local instance] constantCompositumAlgebra in
private lemma isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc
    {k F M Ω : Type*} [Field k] [Field F] [Field M] [Field Ω]
    [Algebra k F] [Algebra k M] [Algebra k Ω] [Algebra F Ω] [Algebra M Ω]
    [IsScalarTower k F Ω] [IsScalarTower k M Ω]
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M) :
    IsIntegrallyClosedIn k F := by
  let F' := constantCompositum F M Ω
  have hMF'Ω : IsScalarTower M F' Ω := isScalarTower_constantCompositum F M Ω
  rw [isIntegrallyClosedIn_iff]
  refine ⟨(algebraMap k F).injective, fun {α} hα ↦ ?_⟩
  obtain ⟨p, hp0, hp⟩ := hα.isAlgebraic
  let rM : _root_.RatFunc M := e (algebraMap F F' α)
  have hrM_alg : IsAlgebraic M rM := by
    refine ⟨p.map (algebraMap k M), Polynomial.map_ne_zero hp0, ?_⟩
    have haeval : ∀ q : k[X], Polynomial.aeval rM (q.map (algebraMap k M)) =
        e (algebraMap F F' (Polynomial.aeval α q)) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.map_add, map_add, ha, hb]
      | monomial n c =>
        have hc : algebraMap M (_root_.RatFunc M) (algebraMap k M c) =
            e (algebraMap F F' (algebraMap k F c)) := by
          rw [← e.commutes]
          congr 1
          exact (algebraMap F' Ω).injective (by
            rw [← IsScalarTower.algebraMap_apply M F' Ω, ← IsScalarTower.algebraMap_apply k M Ω,
              ← IsScalarTower.algebraMap_apply F F' Ω, ← IsScalarTower.algebraMap_apply k F Ω])
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X, hc, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X,
          map_mul, map_pow, map_mul, map_pow]
    rw [haeval p, hp, map_zero, map_zero]
  have ⟨m, hm⟩ : ∃ m : M, rM = _root_.RatFunc.C m := by
    by_contra hne
    exact _root_.RatFunc.transcendental_of_ne_C rM hne hrM_alg
  have hα_eq_m : algebraMap F Ω α = algebraMap M Ω m := by
    have h1 : algebraMap F F' α = algebraMap M F' m := by
      apply e.injective
      rw [e.commutes, _root_.RatFunc.algebraMap_eq_C]
      exact hm
    have hval := congrArg (algebraMap F' Ω) h1
    rwa [← IsScalarTower.algebraMap_apply F F' Ω, ← IsScalarTower.algebraMap_apply M F' Ω] at hval
  have hmem_inf : algebraMap F Ω α ∈
      (IsScalarTower.toAlgHom k M Ω).fieldRange ⊓ (IsScalarTower.toAlgHom k F Ω).fieldRange :=
    ⟨⟨m, hα_eq_m.symm⟩, ⟨α, rfl⟩⟩
  rw [hdisj.inf_eq_bot, IntermediateField.mem_bot] at hmem_inf
  obtain ⟨c, hc⟩ := hmem_inf
  refine ⟨c, (algebraMap F Ω).injective ?_⟩
  rwa [← IsScalarTower.algebraMap_apply k F Ω]

private lemma exists_algHom_ratFunc_of_sub_ratFunc_isAlgClosed
    {K Ω_bar E : Type*} [Field K] [IsAlgClosed K] [Field Ω_bar]
    [Field E] [Algebra K Ω_bar] [Algebra K E]
    (ιE : E →ₐ[K] _root_.RatFunc Ω_bar) (T : Finset E) {zE : E} (hzE_T : zE ∈ T)
    (hzR_ne_C : ∀ c : Ω_bar, ιE zE ≠ _root_.RatFunc.C c) :
    ∃ f : Algebra.adjoin K (T : Set E) →ₐ[K] _root_.RatFunc K,
      Transcendental K (f ⟨zE, Algebra.subset_adjoin hzE_T⟩) := by
  classical
  let R_Ω := _root_.RatFunc Ω_bar
  let zR : R_Ω := ιE zE
  let Pz : Ω_bar[X] := zR.num
  let Qz : Ω_bar[X] := zR.denom
  have hQz_mon : Qz.Monic := _root_.RatFunc.monic_denom zR
  have hex_i₀ : ∃ i₀ : ℕ, Pz.coeff i₀ - Pz.coeff Qz.natDegree * Qz.coeff i₀ ≠ 0 := by
    by_contra! hall
    have hPz_eq : Pz = Polynomial.C (Pz.coeff Qz.natDegree) * Qz := by
      ext m
      rw [Polynomial.coeff_C_mul]
      exact sub_eq_zero.mp (hall m)
    apply hzR_ne_C (Pz.coeff Qz.natDegree)
    conv_lhs =>
      rw [← (ιE zE).num_div_denom]
      change algebraMap Ω_bar[X] R_Ω Pz / algebraMap Ω_bar[X] R_Ω Qz
      rw [hPz_eq, map_mul, _root_.RatFunc.algebraMap_C]
    exact mul_div_cancel_right₀ _ (_root_.RatFunc.algebraMap_ne_zero hQz_mon.ne_zero)
  obtain ⟨i₀, hi₀⟩ := hex_i₀
  let δ : Ω_bar := Pz.coeff i₀ - Pz.coeff Qz.natDegree * Qz.coeff i₀
  let S : Finset Ω_bar := {δ, δ⁻¹} ∪ T.biUnion fun g ↦
    let rg : R_Ω := ιE g
    (rg.num.support.image rg.num.coeff) ∪ (rg.denom.support.image rg.denom.coeff)
  obtain ⟨φ⟩ := zariski_algHom_of_fg (K := K) S
  let A := Algebra.adjoin K (S : Set Ω_bar)
  have hδ_mem : δ ∈ A := Algebra.subset_adjoin (by simp [S])
  have hδ_inv_mem : δ⁻¹ ∈ A := Algebra.subset_adjoin (by simp [S])
  have hφ_δ_ne : φ ⟨δ, hδ_mem⟩ ≠ 0 := by
    intro h0
    have hmul1 : (⟨δ, hδ_mem⟩ : A) * ⟨δ⁻¹, hδ_inv_mem⟩ = 1 :=
      Subtype.ext (mul_inv_cancel₀ hi₀)
    have h1 := congrArg φ hmul1
    rw [map_mul, h0, zero_mul, map_one] at h1
    exact zero_ne_one h1
  let ι_AX : A[X] →+* R_Ω :=
    (algebraMap Ω_bar[X] R_Ω).comp (Polynomial.mapRingHom A.val.toRingHom)
  have hι_AX_inj : Function.Injective ι_AX :=
    (_root_.RatFunc.algebraMap_injective Ω_bar).comp
      (Polynomial.map_injective _ Subtype.val_injective)
  have hι_monic_ne : ∀ {q : A[X]}, q.Monic → ι_AX q ≠ 0 := fun hq ↦
    _root_.RatFunc.algebraMap_ne_zero (hq.map A.val.toRingHom).ne_zero
  let Φ_AX : A[X] →+* _root_.RatFunc K :=
    (algebraMap K[X] (_root_.RatFunc K)).comp (Polynomial.mapRingHom φ.toRingHom)
  have hΦ_monic_ne : ∀ {q : A[X]}, q.Monic → Φ_AX q ≠ 0 := fun hq ↦
    _root_.RatFunc.algebraMap_ne_zero (hq.map φ.toRingHom).ne_zero
  let liftPoly (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A) : A[X] :=
    ∑ n ∈ p.support, Polynomial.monomial n ⟨p.coeff n, hp n⟩
  have hliftPoly_map : ∀ (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A),
      (liftPoly p hp).map A.val.toRingHom = p := fun p hp ↦ by
    simp only [liftPoly, Polynomial.map_sum, Polynomial.map_monomial]
    exact p.as_sum_support.symm
  have hliftPoly_monic : ∀ (p : Ω_bar[X]) (hp : ∀ n, p.coeff n ∈ A),
      p.Monic → (liftPoly p hp).Monic := fun p hp hmon ↦ by
    have hmap := hliftPoly_map p hp
    have hdeg : (liftPoly p hp).natDegree = p.natDegree := by
      conv_rhs => rw [← hmap]
      exact (Polynomial.natDegree_map_eq_of_injective (f := A.val.toRingHom)
        Subtype.val_injective (liftPoly p hp)).symm
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg]
    apply Subtype.ext
    have hcoeff : ((liftPoly p hp).map A.val.toRingHom).coeff p.natDegree = p.coeff p.natDegree :=
      congrArg (fun q ↦ q.coeff p.natDegree) hmap
    simpa [Polynomial.coeff_map] using hcoeff.trans hmon.leadingCoeff
  have hT_num_mem : ∀ g ∈ T, ∀ n, ((ιE g).num).coeff n ∈ A := fun g hg n ↦ by
    by_cases hn : ((ιE g).num).coeff n = 0
    · simp [hn]
    · apply Algebra.subset_adjoin
      simp only [S, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_image, Polynomial.mem_support_iff]
      exact Or.inr ⟨g, hg, Or.inl ⟨n, hn, rfl⟩⟩
  have hT_den_mem : ∀ g ∈ T, ∀ n, ((ιE g).denom).coeff n ∈ A := fun g hg n ↦ by
    by_cases hn : ((ιE g).denom).coeff n = 0
    · simp [hn]
    · apply Algebra.subset_adjoin
      simp only [S, Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion,
        Finset.mem_coe, Finset.mem_image, Polynomial.mem_support_iff]
      exact Or.inr ⟨g, hg, Or.inr ⟨n, hn, rfl⟩⟩
  let R₀ := Algebra.adjoin K (T : Set E)
  have hR₀_rep : ∀ r : R₀, ∃ (p q : A[X]), q.Monic ∧ ιE (r : E) = ι_AX p / ι_AX q := by
    rintro ⟨r, hr⟩
    induction hr using Algebra.adjoin_induction with
    | mem g hg =>
      let pg := liftPoly (ιE g).num (hT_num_mem g hg)
      let qg := liftPoly (ιE g).denom (hT_den_mem g hg)
      refine ⟨pg, qg, hliftPoly_monic _ _ (_root_.RatFunc.monic_denom (ιE g)), ?_⟩
      change ιE g = algebraMap Ω_bar[X] R_Ω (pg.map A.val.toRingHom) /
        algebraMap Ω_bar[X] R_Ω (qg.map A.val.toRingHom)
      rw [hliftPoly_map, hliftPoly_map, (ιE g).num_div_denom]
    | algebraMap c =>
      refine ⟨Polynomial.C ⟨algebraMap K Ω_bar c, A.algebraMap_mem c⟩, 1,
        Polynomial.monic_one, ?_⟩
      simp only [ι_AX, map_one, div_one, RingHom.comp_apply, Polynomial.coe_mapRingHom,
        Polynomial.map_C]
      rw [_root_.RatFunc.algebraMap_C, ← _root_.RatFunc.algebraMap_eq_C]
      change ιE (algebraMap K E c) = algebraMap Ω_bar R_Ω (algebraMap K Ω_bar c)
      rw [← IsScalarTower.algebraMap_apply K Ω_bar R_Ω]
      exact ιE.commutes c
    | add x y _ _ ihx ihy =>
      obtain ⟨p₁, q₁, hq₁, hx⟩ := ihx
      obtain ⟨p₂, q₂, hq₂, hy⟩ := ihy
      refine ⟨p₁ * q₂ + q₁ * p₂, q₁ * q₂, hq₁.mul hq₂, ?_⟩
      rw [map_add, hx, hy, div_add_div _ _ (hι_monic_ne hq₁) (hι_monic_ne hq₂), map_add,
        map_mul, map_mul, map_mul]
    | mul x y _ _ ihx ihy =>
      obtain ⟨p₁, q₁, hq₁, hx⟩ := ihx
      obtain ⟨p₂, q₂, hq₂, hy⟩ := ihy
      refine ⟨p₁ * p₂, q₁ * q₂, hq₁.mul hq₂, ?_⟩
      rw [map_mul, hx, hy, div_mul_div_comm, map_mul, map_mul]
  choose pR qR hqR_mon hR₀_eq using hR₀_rep
  have hrep_wd : ∀ {p₁ q₁ p₂ q₂ : A[X]}, q₁.Monic → q₂.Monic →
      ι_AX p₁ / ι_AX q₁ = ι_AX p₂ / ι_AX q₂ → Φ_AX p₁ / Φ_AX q₁ = Φ_AX p₂ / Φ_AX q₂ := by
    intro p₁ q₁ p₂ q₂ hq₁ hq₂ heq
    have hmul : p₁ * q₂ = p₂ * q₁ := hι_AX_inj (by
      rw [map_mul, map_mul]
      exact (div_eq_div_iff (hι_monic_ne hq₁) (hι_monic_ne hq₂)).mp heq)
    rw [div_eq_div_iff (hΦ_monic_ne hq₁) (hΦ_monic_ne hq₂), ← map_mul, ← map_mul, hmul]
  let f : R₀ →ₐ[K] _root_.RatFunc K :=
    { toFun := fun r ↦ Φ_AX (pR r) / Φ_AX (qR r)
      map_one' := by
        have h1 : ιE ((1 : R₀) : E) = ι_AX 1 / ι_AX 1 := by simp
        rw [hrep_wd (hqR_mon 1) Polynomial.monic_one ((hR₀_eq 1).symm.trans h1)]
        simp
      map_mul' := fun x y ↦ by
        have hxy : ιE ((x * y : R₀) : E) = ι_AX (pR x * pR y) / ι_AX (qR x * qR y) := by
          rw [Subalgebra.coe_mul, map_mul, hR₀_eq x, hR₀_eq y, div_mul_div_comm, map_mul, map_mul]
        rw [hrep_wd (hqR_mon (x * y)) ((hqR_mon x).mul (hqR_mon y))
          ((hR₀_eq (x * y)).symm.trans hxy), map_mul, map_mul, div_mul_div_comm]
      map_zero' := by
        have h0 : ιE ((0 : R₀) : E) = ι_AX 0 / ι_AX 1 := by simp
        rw [hrep_wd (hqR_mon 0) Polynomial.monic_one ((hR₀_eq 0).symm.trans h0)]
        simp
      map_add' := fun x y ↦ by
        have hxy : ιE ((x + y : R₀) : E) =
            ι_AX (pR x * qR y + qR x * pR y) / ι_AX (qR x * qR y) := by
          rw [Subalgebra.coe_add, map_add, hR₀_eq x, hR₀_eq y,
            div_add_div _ _ (hι_monic_ne (hqR_mon x)) (hι_monic_ne (hqR_mon y)),
            map_add, map_mul, map_mul, map_mul]
        rw [hrep_wd (hqR_mon (x + y)) ((hqR_mon x).mul (hqR_mon y))
          ((hR₀_eq (x + y)).symm.trans hxy), map_add, map_mul, map_mul, map_mul,
          ← div_add_div _ _ (hΦ_monic_ne (hqR_mon x)) (hΦ_monic_ne (hqR_mon y))]
      commutes' := fun c ↦ by
        let pc : A[X] := Polynomial.C ⟨algebraMap K Ω_bar c, A.algebraMap_mem c⟩
        have hc : ιE ((algebraMap K R₀ c : R₀) : E) = ι_AX pc / ι_AX 1 := by
          simp only [pc, ι_AX, map_one, div_one, RingHom.comp_apply, Polynomial.coe_mapRingHom,
            Polynomial.map_C]
          rw [_root_.RatFunc.algebraMap_C, ← _root_.RatFunc.algebraMap_eq_C]
          change ιE (algebraMap K E c) = algebraMap Ω_bar R_Ω (algebraMap K Ω_bar c)
          rw [← IsScalarTower.algebraMap_apply K Ω_bar R_Ω]
          exact ιE.commutes c
        rw [hrep_wd (hqR_mon _) Polynomial.monic_one ((hR₀_eq _).symm.trans hc)]
        simp [pc, Φ_AX, _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_eq_C] }
  let zR₀ : R₀ := ⟨zE, Algebra.subset_adjoin hzE_T⟩
  refine ⟨f, ?_⟩
  apply _root_.RatFunc.transcendental_of_ne_C (f zR₀)
  rintro ⟨c, hc⟩
  let pz := liftPoly Pz (hT_num_mem zE hzE_T)
  let qz := liftPoly Qz (hT_den_mem zE hzE_T)
  have hqz : qz.Monic := hliftPoly_monic _ _ hQz_mon
  have hzR_rep : ιE (zR₀ : E) = ι_AX pz / ι_AX qz := by
    change zR = algebraMap Ω_bar[X] R_Ω (pz.map A.val.toRingHom) /
      algebraMap Ω_bar[X] R_Ω (qz.map A.val.toRingHom)
    rw [hliftPoly_map, hliftPoly_map, zR.num_div_denom]
  have hfz_eq : f zR₀ = algebraMap K[X] (_root_.RatFunc K) (pz.map φ.toRingHom) /
      algebraMap K[X] (_root_.RatFunc K) (qz.map φ.toRingHom) :=
    hrep_wd (hqR_mon zR₀) hqz ((hR₀_eq zR₀).symm.trans hzR_rep)
  have hqz_mon_K : (qz.map φ.toRingHom).Monic := hqz.map φ.toRingHom
  have hqz_ne_K : algebraMap K[X] (_root_.RatFunc K) (qz.map φ.toRingHom) ≠ 0 :=
    _root_.RatFunc.algebraMap_ne_zero hqz_mon_K.ne_zero
  have hpoly_K : pz.map φ.toRingHom = Polynomial.C c * (qz.map φ.toRingHom) := by
    apply _root_.RatFunc.algebraMap_injective K
    rw [map_mul, _root_.RatFunc.algebraMap_C]
    exact (div_eq_iff hqz_ne_K).mp (hfz_eq.symm.trans hc)
  have hpz_coeff :
      ∀ m, (pz.map φ.toRingHom).coeff m = φ ⟨Pz.coeff m, hT_num_mem zE hzE_T m⟩ := by
    intro m
    rw [Polynomial.coeff_map]
    have h1 : (pz.coeff m : Ω_bar) = Pz.coeff m := by
      have h := congrArg (fun q ↦ q.coeff m) (hliftPoly_map Pz (hT_num_mem zE hzE_T))
      simpa [Polynomial.coeff_map] using h
    exact congrArg φ (Subtype.ext h1)
  have hqz_coeff :
      ∀ m, (qz.map φ.toRingHom).coeff m = φ ⟨Qz.coeff m, hT_den_mem zE hzE_T m⟩ := by
    intro m
    rw [Polynomial.coeff_map]
    have h1 : (qz.coeff m : Ω_bar) = Qz.coeff m := by
      have h := congrArg (fun q ↦ q.coeff m) (hliftPoly_map Qz (hT_den_mem zE hzE_T))
      simpa [Polynomial.coeff_map] using h
    exact congrArg φ (Subtype.ext h1)
  have hq_top : φ ⟨Qz.coeff Qz.natDegree, hT_den_mem zE hzE_T Qz.natDegree⟩ = 1 := by
    have h1 : (⟨Qz.coeff Qz.natDegree, hT_den_mem zE hzE_T Qz.natDegree⟩ : A) = 1 :=
      Subtype.ext hQz_mon.leadingCoeff
    rw [h1, map_one]
  have hc_eq : c = φ ⟨Pz.coeff Qz.natDegree, hT_num_mem zE hzE_T Qz.natDegree⟩ := by
    have h := congrArg (fun q ↦ q.coeff Qz.natDegree) hpoly_K
    rw [Polynomial.coeff_C_mul, hpz_coeff, hqz_coeff, hq_top, mul_one] at h
    exact h.symm
  have hi₀_eq : φ ⟨Pz.coeff i₀, hT_num_mem zE hzE_T i₀⟩ =
      c * φ ⟨Qz.coeff i₀, hT_den_mem zE hzE_T i₀⟩ := by
    have h := congrArg (fun q ↦ q.coeff i₀) hpoly_K
    rwa [Polynomial.coeff_C_mul, hpz_coeff, hqz_coeff] at h
  apply hφ_δ_ne
  have hδ_sub : (⟨δ, hδ_mem⟩ : A) = ⟨Pz.coeff i₀, hT_num_mem zE hzE_T i₀⟩ -
      ⟨Pz.coeff Qz.natDegree, hT_num_mem zE hzE_T Qz.natDegree⟩ *
      ⟨Qz.coeff i₀, hT_den_mem zE hzE_T i₀⟩ := Subtype.ext rfl
  rw [hδ_sub, map_sub, map_mul, ← hc_eq, hi₀_eq, sub_self]

private lemma algHom_injective_of_transcendental_image
    {K E L : Type*} [Field K] [Field E] [Field L] [Algebra K E] [Algebra K L]
    {zE : E} (hzE : Transcendental K zE) [FiniteDimensional K⟮zE⟯ E]
    {R₀ : Subalgebra K E} (hzR₀ : zE ∈ R₀) (f : R₀ →ₐ[K] L)
    (hfz_tr : Transcendental K (f ⟨zE, hzR₀⟩)) :
    Function.Injective f := by
  classical
  have : Algebra.IsIntegral K⟮zE⟯ E := Algebra.IsIntegral.of_finite K⟮zE⟯ E
  let zR₀ : R₀ := ⟨zE, hzR₀⟩
  rw [injective_iff_map_eq_zero]
  intro r hr0
  by_contra hr_ne
  have hrE_ne : (r : E) ≠ 0 := Subtype.coe_ne_coe.mpr hr_ne
  let μ := minpoly K⟮zE⟯ (r : E)
  have hμ_irr : Irreducible μ :=
    minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := K⟮zE⟯) (r : E))
  have hμ_mon : μ.Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral (R := K⟮zE⟯) (r : E))
  have hμ_aeval : Polynomial.aeval (r : E) μ = 0 := minpoly.aeval K⟮zE⟯ (r : E)
  have hμ_c0 : μ.coeff 0 ≠ 0 := by
    intro hc0
    obtain ⟨u, hu⟩ := Polynomial.X_dvd_iff.mpr hc0
    rcases hμ_irr.isUnit_or_isUnit hu with hX | hu_unit
    · exact Polynomial.not_isUnit_X hX
    · have hdeg : μ.natDegree = 1 := by
        rw [hu, Polynomial.natDegree_mul Polynomial.X_ne_zero hu_unit.ne_zero,
          Polynomial.natDegree_X, Polynomial.natDegree_eq_zero_of_isUnit hu_unit, add_zero]
      have hμ_X : μ = Polynomial.X := by
        ext m
        rcases m with _ | _ | m
        · simp [hc0]
        · have h1 : μ.coeff 1 = 1 := hdeg ▸ hμ_mon.coeff_natDegree
          simp [h1]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
            Polynomial.coeff_X_of_ne_one (by omega)]
      rw [hμ_X, Polynomial.aeval_X] at hμ_aeval
      exact hrE_ne hμ_aeval
  let ez := (_root_.RatFunc.algEquivOfTranscendental zE hzE).symm
  have hez_symm_poly : ∀ p : K[X],
      (ez.symm (algebraMap K[X] (_root_.RatFunc K) p) : E) = Polynomial.aeval zE p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c =>
      simp [ez, ← Polynomial.C_mul_X_pow_eq_monomial, _root_.RatFunc.algebraMap_C,
        _root_.RatFunc.algebraMap_X, ← _root_.RatFunc.algebraMap_eq_C,
        _root_.RatFunc.algEquivOfTranscendental_X]
  let m_deg := μ.natDegree
  let Dz : K[X] := ∏ k ∈ Finset.range (m_deg + 1), (ez (μ.coeff k)).denom
  let Ck : ℕ → K[X] := fun k ↦
    (ez (μ.coeff k)).num * ∏ j ∈ (Finset.range (m_deg + 1)).erase k, (ez (μ.coeff j)).denom
  have hCk_eq : ∀ k ∈ Finset.range (m_deg + 1),
      Polynomial.aeval zE (Ck k) = Polynomial.aeval zE Dz * (μ.coeff k : E) := by
    intro k hk
    have hrat : algebraMap K[X] (_root_.RatFunc K) (Ck k) =
        algebraMap K[X] (_root_.RatFunc K) Dz * ez (μ.coeff k) := by
      dsimp [Ck, Dz]
      rw [← Finset.mul_prod_erase (Finset.range (m_deg + 1)) _ hk, map_mul, map_mul]
      have hden : algebraMap K[X] (_root_.RatFunc K) (ez (μ.coeff k)).denom ≠ 0 :=
        _root_.RatFunc.algebraMap_ne_zero (ez (μ.coeff k)).denom_ne_zero
      have hnd := (div_eq_iff hden).mp (ez (μ.coeff k)).num_div_denom
      rw [hnd]
      ring
    have hval := congrArg (fun w ↦ (ez.symm w : E)) hrat
    simpa [map_mul, hez_symm_poly] using hval
  have hC0_ne : Ck 0 ≠ 0 := by
    have hnum0 : (ez (μ.coeff 0)).num ≠ 0 :=
      _root_.RatFunc.num_ne_zero ((map_ne_zero ez).mpr hμ_c0)
    exact mul_ne_zero hnum0 (Finset.prod_ne_zero_iff.mpr fun j _ ↦ (ez (μ.coeff j)).denom_ne_zero)
  have hsum_R₀ : ∑ k ∈ Finset.range (m_deg + 1), Polynomial.aeval zR₀ (Ck k) * r ^ k = 0 := by
    apply Subtype.ext
    push_cast
    change ∑ k ∈ Finset.range (m_deg + 1), Polynomial.aeval zE (Ck k) * (r : E) ^ k = 0
    have hrew : ∑ k ∈ Finset.range (m_deg + 1),
        Polynomial.aeval zE (Ck k) * (r : E) ^ k =
        Polynomial.aeval zE Dz *
          ∑ k ∈ Finset.range (m_deg + 1), (μ.coeff k : E) * (r : E) ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k hk ↦ by rw [hCk_eq k hk, mul_assoc]
    rw [hrew]
    have hμ_sum : (0 : E) =
        ∑ k ∈ Finset.range (m_deg + 1), (μ.coeff k : E) * (r : E) ^ k := by
      rw [← hμ_aeval, Polynomial.aeval_eq_sum_range]
      rfl
    rw [← hμ_sum, mul_zero]
  have hf_sum := congrArg f hsum_R₀
  rw [map_zero, map_sum] at hf_sum
  have hf_aeval : ∀ p : K[X], f (Polynomial.aeval zR₀ p) = Polynomial.aeval (f zR₀) p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, ha, hb]
    | monomial n c => simp [← Polynomial.C_mul_X_pow_eq_monomial]
  have hsplit : ∑ k ∈ Finset.range (m_deg + 1), f (Polynomial.aeval zR₀ (Ck k) * r ^ k) =
      Polynomial.aeval (f zR₀) (Ck 0) := by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, map_mul, map_pow, hr0, zero_pow (Nat.succ_ne_zero _),
      mul_zero, Finset.sum_const_zero, zero_add, hf_aeval]
  rw [hsplit] at hf_sum
  exact hfz_tr ⟨Ck 0, hC0_ne, hf_sum⟩

attribute [local instance] constantCompositumAlgebra in
/-- **Chevalley's genus-zero constant-descent theorem** (Chevalley 1963, Chapter V, §3,
Theorem 5): over a perfect field `k` (in particular in characteristic zero), if a one-variable
function field `F / k` becomes `M`-isomorphic to `RatFunc M` (via
`constantCompositumAlgebra F M Ω`) after a linearly disjoint constant extension `M / k` in a
common overfield `Ω`, then `genus k F = 0`. -/
theorem genus_eq_zero_of_constantCompositum_algEquiv_ratFunc
    {k F M Ω : Type*} [Field k] [PerfectField k] [Field F] [Field M] [Field Ω]
    [Algebra k F] [Algebra k M] [Algebra k Ω] [Algebra F Ω] [Algebra M Ω]
    [IsScalarTower k F Ω] [IsScalarTower k M Ω]
    (hF : IsFunctionField k F)
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M) :
    genus k F = 0 := by
  classical
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc hdisj e
  let F' := constantCompositum F M Ω
  have hMF'Ω : IsScalarTower M F' Ω := isScalarTower_constantCompositum F M Ω
  have hkF'Ω : IsScalarTower k F' Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' Ω,
      ← IsScalarTower.algebraMap_apply k F Ω]
  have hkMF' : IsScalarTower k M F' := IsScalarTower.of_algebraMap_eq fun a ↦
    (algebraMap F' Ω).injective (by
      rw [IsScalarTower.algebraMap_apply k F F', ← IsScalarTower.algebraMap_apply F F' Ω,
        ← IsScalarTower.algebraMap_apply k F Ω, ← IsScalarTower.algebraMap_apply M F' Ω,
        ← IsScalarTower.algebraMap_apply k M Ω])
  have hdisj' : (IsScalarTower.toAlgHom k M F').fieldRange.LinearDisjoint F := by
    have hdisj_F : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint F := by
      rw [IntermediateField.linearDisjoint_iff]
      rw [IntermediateField.linearDisjoint_iff', AlgHom.fieldRange_toSubalgebra] at hdisj
      exact hdisj
    let aM := Module.Basis.ofVectorSpace k M
    let bF := Module.Basis.ofVectorSpace k F
    let a_F' := aM.map (IsScalarTower.toAlgHom k M F').equivFieldRange.toLinearEquiv
    let a_Ω := aM.map (IsScalarTower.toAlgHom k M Ω).equivFieldRange.toLinearEquiv
    refine .of_basis_mul' a_F' bF (.of_comp (IsScalarTower.toAlgHom k F' Ω).toLinearMap ?_)
    convert hdisj_F.linearIndependent_mul' a_Ω.linearIndependent bF.linearIndependent using 1
    ext ⟨i, j⟩
    simp only [Function.comp_apply, a_F', a_Ω, Module.Basis.map_apply,
      AlgEquiv.toLinearEquiv_apply, AlgHom.equivFieldRange_apply_coe]
    change algebraMap F' Ω (algebraMap M F' (aM i) * algebraMap F F' (bF j)) = _
    rw [map_mul, ← IsScalarTower.algebraMap_apply M F' Ω, ← IsScalarTower.algebraMap_apply F F' Ω]
    rfl
  -- Embed `F` and `K_bar := AlgebraicClosure k` into `R_Ω := RatFunc (AlgebraicClosure M)`
  let Ω_bar := AlgebraicClosure M
  let K_bar := AlgebraicClosure k
  let ιK : K_bar →ₐ[k] Ω_bar := IsAlgClosed.lift
  let _ : Algebra K_bar Ω_bar := ιK.toAlgebra
  have hkKΩ_bar : IsScalarTower k K_bar Ω_bar :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ιK.commutes a).symm
  let R_Ω := _root_.RatFunc Ω_bar
  have hkKR_Ω : IsScalarTower k K_bar R_Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply k Ω_bar R_Ω, IsScalarTower.algebraMap_apply k K_bar Ω_bar,
      ← IsScalarTower.algebraMap_apply K_bar Ω_bar R_Ω]
  have hX_tr_M : Transcendental M (_root_.RatFunc.X : R_Ω) := by
    rintro ⟨p, hp0, hp⟩
    refine _root_.RatFunc.transcendental_X (K := Ω_bar)
      ⟨p.map (algebraMap M Ω_bar), Polynomial.map_ne_zero hp0, ?_⟩
    rwa [Polynomial.aeval_map_algebraMap]
  let μM : _root_.RatFunc M →ₐ[M] R_Ω :=
    (IntermediateField.val M⟮(_root_.RatFunc.X : R_Ω)⟯).comp
      (_root_.RatFunc.algEquivOfTranscendental (_root_.RatFunc.X : R_Ω) hX_tr_M).toAlgHom
  have hμM_X : μM _root_.RatFunc.X = _root_.RatFunc.X := by
    simp [μM, _root_.RatFunc.algEquivOfTranscendental_X]
  have hμM_poly : ∀ p : M[X], μM (algebraMap M[X] (_root_.RatFunc M) p) =
      algebraMap Ω_bar[X] R_Ω (p.map (algebraMap M Ω_bar)) := by
    intro p
    induction p using Polynomial.induction_on' with
    | add a b ha hb => simp [map_add, Polynomial.map_add, ha, hb]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_pow,
        Polynomial.map_C, Polynomial.map_X, map_mul, map_pow, _root_.RatFunc.algebraMap_C,
        _root_.RatFunc.algebraMap_X, ← _root_.RatFunc.algebraMap_eq_C, map_mul, map_pow,
        μM.commutes, hμM_X, map_mul, map_pow, _root_.RatFunc.algebraMap_C,
        _root_.RatFunc.algebraMap_X, ← _root_.RatFunc.algebraMap_eq_C,
        IsScalarTower.algebraMap_apply M Ω_bar R_Ω]
  let ψ_F : F →+* R_Ω := μM.toRingHom.comp (e.toRingHom.comp (algebraMap F F'))
  let _ : Algebra F R_Ω := ψ_F.toAlgebra
  have hkFR_Ω : IsScalarTower k F R_Ω := IsScalarTower.of_algebraMap_eq fun a ↦ by
    change algebraMap k R_Ω a = μM (e (algebraMap F F' (algebraMap k F a)))
    have h1 : algebraMap F F' (algebraMap k F a) = algebraMap M F' (algebraMap k M a) :=
      (algebraMap F' Ω).injective (by
        rw [← IsScalarTower.algebraMap_apply F F' Ω, ← IsScalarTower.algebraMap_apply k F Ω,
          ← IsScalarTower.algebraMap_apply M F' Ω, ← IsScalarTower.algebraMap_apply k M Ω])
    rw [h1, e.commutes, μM.commutes, IsScalarTower.algebraMap_apply M Ω_bar R_Ω,
      ← IsScalarTower.algebraMap_apply k M Ω_bar, ← IsScalarTower.algebraMap_apply k Ω_bar R_Ω]
  let E_bar := constantCompositum F K_bar R_Ω
  have hKER : IsScalarTower K_bar E_bar R_Ω := isScalarTower_constantCompositum F K_bar R_Ω
  have hkKE : IsScalarTower k K_bar E_bar := IsScalarTower.of_algebraMap_eq fun a ↦
    (algebraMap E_bar R_Ω).injective (by
      rw [IsScalarTower.algebraMap_apply k F E_bar, ← IsScalarTower.algebraMap_apply F E_bar R_Ω,
        ← IsScalarTower.algebraMap_apply k F R_Ω,
        ← IsScalarTower.algebraMap_apply K_bar E_bar R_Ω,
        ← IsScalarTower.algebraMap_apply k K_bar R_Ω])
  have hcomp_E : constantCompositum F K_bar E_bar = ⊤ :=
    (constantCompositum_eq_top_iff F K_bar R_Ω E_bar).mpr rfl
  have hE_bar : IsFunctionField K_bar E_bar := hF.of_constantCompositum_eq_top hcomp_E
  have hg_eq : genus K_bar E_bar = genus k F :=
    genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp_E
  -- Pick a transcendental element `z₀ ∈ F` and show its image `zR ∈ R_Ω` is nonconstant
  obtain ⟨z₀, hz₀⟩ := hF.exists_transcendental
  let zE : E_bar := algebraMap F E_bar z₀
  have : FaithfulSMul F E_bar :=
    (faithfulSMul_iff_algebraMap_injective F E_bar).mpr (RingHom.injective _)
  have hzE : Transcendental K_bar zE := hz₀.algebraMap_of_isAlgebraic
  have := hE_bar.finiteDimensional_adjoin hzE
  let zR : R_Ω := (zE : R_Ω)
  have hzR_ne_C : ∀ c : Ω_bar, zR ≠ _root_.RatFunc.C c := by
    intro c hc
    let rM : _root_.RatFunc M := e (algebraMap F F' z₀)
    have hrM_tr : Transcendental M rM := by
      have hz₀' : Transcendental M (algebraMap F F' z₀) := hdisj'.transcendental_algebraMap hz₀
      have heval_rM : ∀ q : M[X],
          e (Polynomial.aeval (algebraMap F F' z₀) q) = Polynomial.aeval rM q := by
        intro q
        induction q using Polynomial.induction_on' with
        | add a b ha hb => simp [map_add, ha, hb]
        | monomial n a =>
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, Polynomial.aeval_C,
            Polynomial.aeval_X, map_mul, map_pow, e.commutes, map_mul, map_pow,
            Polynomial.aeval_C, Polynomial.aeval_X]
      rintro ⟨p, hp0, hp⟩
      refine hz₀' ⟨p, hp0, e.injective ?_⟩
      rw [map_zero, heval_rM p, hp]
    have hzR_eq : zR = algebraMap Ω_bar[X] R_Ω (rM.num.map (algebraMap M Ω_bar)) /
        algebraMap Ω_bar[X] R_Ω (rM.denom.map (algebraMap M Ω_bar)) := by
      change μM rM = _
      conv_lhs => rw [← rM.num_div_denom]
      rw [map_div₀, hμM_poly, hμM_poly]
    have hden_mon : (rM.denom.map (algebraMap M Ω_bar)).Monic :=
      (_root_.RatFunc.monic_denom rM).map (algebraMap M Ω_bar)
    have hden_ne : algebraMap Ω_bar[X] R_Ω (rM.denom.map (algebraMap M Ω_bar)) ≠ 0 :=
      _root_.RatFunc.algebraMap_ne_zero hden_mon.ne_zero
    have hmul : rM.num.map (algebraMap M Ω_bar) =
        Polynomial.C c * (rM.denom.map (algebraMap M Ω_bar)) := by
      apply _root_.RatFunc.algebraMap_injective Ω_bar
      rw [map_mul, _root_.RatFunc.algebraMap_C]
      exact (div_eq_iff hden_ne).mp (hzR_eq.symm.trans hc)
    have hcop :
        IsCoprime (rM.num.map (algebraMap M Ω_bar)) (rM.denom.map (algebraMap M Ω_bar)) := by
      simpa using (_root_.RatFunc.isCoprime_num_denom rM).map
        (Polynomial.mapRingHom (algebraMap M Ω_bar))
    have hdvd : rM.denom.map (algebraMap M Ω_bar) ∣ rM.num.map (algebraMap M Ω_bar) :=
      ⟨Polynomial.C c, by rw [hmul, mul_comm]⟩
    have hunit : IsUnit (rM.denom.map (algebraMap M Ω_bar)) :=
      isUnit_of_dvd_one (hcop.symm.dvd_of_dvd_mul_left (by simpa using hdvd))
    have hden1 : rM.denom = 1 := by
      apply Polynomial.map_injective (algebraMap M Ω_bar) (algebraMap M Ω_bar).injective
      simpa using Polynomial.eq_one_of_monic_natDegree_zero hden_mon
        (Polynomial.natDegree_eq_zero_of_isUnit hunit)
    have hdeg_num : rM.num.natDegree = 0 := by
      rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap M Ω_bar).injective, hmul,
        hden1, Polynomial.map_one, mul_one, Polynomial.natDegree_C]
    let c₀ : M := rM.num.coeff 0
    have hrM_C : rM = _root_.RatFunc.C c₀ := by
      conv_lhs => rw [← rM.num_div_denom, hden1, map_one, div_one,
        Polynomial.eq_C_of_natDegree_eq_zero hdeg_num, _root_.RatFunc.algebraMap_C]
    exact hrM_tr ⟨Polynomial.X - Polynomial.C c₀,
      Polynomial.X_sub_C_ne_zero _, by
        rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hrM_C,
          _root_.RatFunc.algebraMap_eq_C, sub_self]⟩
  -- Specialize finitely many `Ω_bar`-coefficients into `K_bar`
  have := hE_bar.essFiniteType
  obtain ⟨T₀, hT₀⟩ := IntermediateField.fg_top K_bar E_bar
  let T : Finset E_bar := insert zE T₀
  have hzE_T : zE ∈ T := Finset.mem_insert_self zE T₀
  have hT_top : IntermediateField.adjoin K_bar (T : Set E_bar) = ⊤ := by
    refine top_unique (hT₀ ▸ IntermediateField.adjoin_le_iff.mpr fun x hx ↦ ?_)
    exact IntermediateField.subset_adjoin K_bar (T : Set E_bar)
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp hx)))
  let R₀ := Algebra.adjoin K_bar (T : Set E_bar)
  let zR₀ : R₀ := ⟨zE, Algebra.subset_adjoin hzE_T⟩
  obtain ⟨f, hfz_tr⟩ := exists_algHom_ratFunc_of_sub_ratFunc_isAlgClosed
    (IsScalarTower.toAlgHom K_bar E_bar R_Ω) T hzE_T hzR_ne_C
  have hf_inj : Function.Injective f :=
    algHom_injective_of_transcendental_image hzE (Algebra.subset_adjoin hzE_T) f hfz_tr
  -- Lift `f` to `IntermediateField.adjoin K_bar T = ⊤ ≃ E_bar`, apply Lüroth's theorem
  let f_lift : IntermediateField.adjoin K_bar (T : Set E_bar) →ₐ[K_bar] _root_.RatFunc K_bar :=
    IsFractionRing.liftAlgHom hf_inj
  let F_hom : E_bar →ₐ[K_bar] _root_.RatFunc K_bar :=
    f_lift.comp ((IntermediateField.equivOfEq hT_top).symm.toAlgHom.comp
      IntermediateField.topEquiv.symm.toAlgHom)
  have hF_hom_zE : F_hom zE = f zR₀ := by
    have h1 : ((IntermediateField.equivOfEq hT_top).symm (IntermediateField.topEquiv.symm zE)) =
        algebraMap R₀ (IntermediateField.adjoin K_bar (T : Set E_bar)) zR₀ :=
      Subtype.ext rfl
    change f_lift ((IntermediateField.equivOfEq hT_top).symm (IntermediateField.topEquiv.symm zE))
      = f zR₀
    rw [h1, IsFractionRing.liftAlgHom_apply, IsFractionRing.lift_algebraMap]
    rfl
  have hne_bot : F_hom.fieldRange ≠ ⊥ := by
    intro hbot
    have hmem : F_hom zE ∈ F_hom.fieldRange := ⟨zE, rfl⟩
    rw [hbot, IntermediateField.mem_bot, hF_hom_zE] at hmem
    obtain ⟨c, hc⟩ := hmem
    exact hfz_tr ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c, by
      rw [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, hc]
      exact sub_self _⟩
  have hrange_eq : F_hom.range = F_hom.fieldRange.toSubalgebra :=
    F_hom.fieldRange_toSubalgebra.symm
  let e_E_range : E_bar ≃ₐ[K_bar] F_hom.fieldRange :=
    (AlgEquiv.ofInjectiveField F_hom).trans (Subalgebra.equivOfEq _ _ hrange_eq)
  let e_rat : E_bar ≃ₐ[K_bar] _root_.RatFunc K_bar :=
    e_E_range.trans (_root_.RatFunc.Luroth.algEquiv hne_bot).symm
  have hgE_zero : genus K_bar E_bar = 0 :=
    (genus_eq_of_ringEquiv (RingEquiv.refl K_bar) e_rat.symm.toRingEquiv
      (fun c ↦ e_rat.symm.commutes c)).trans (genus_ratFunc K_bar)
  exact hg_eq.symm.trans hgE_zero

attribute [local instance] constantCompositumAlgebra in
/-- Over a perfect field `k` (in particular when `[CharZero k]`), if `F / k` is a one-variable
function field whose linearly disjoint compositum with `M / k` is isomorphic over `M` to
`RatFunc M`, then for any algebraically closed extension `L` of `F / k` and any finite generating
family `c : Fin l → F` of `F / k`, there exist a finite-dimensional intermediate field `k₀` of
`L / k` and a generator `t : L` transcendental over `k₀` such that `k₀(c) = k₀(t)`. -/
theorem exists_finiteDimensional_adjoin_eq_adjoin_simple
    {k F M Ω : Type*} [Field k] [PerfectField k] [Field F] [Field M] [Field Ω]
    [Algebra k F] [Algebra k M] [Algebra k Ω] [Algebra F Ω] [Algebra M Ω]
    [IsScalarTower k F Ω] [IsScalarTower k M Ω]
    (hF : IsFunctionField k F) (L : Type*) [Field L] [IsAlgClosed L]
    [Algebra k L] [Algebra F L] [IsScalarTower k F L]
    (hdisj : (IsScalarTower.toAlgHom k M Ω).fieldRange.LinearDisjoint
      (IsScalarTower.toAlgHom k F Ω).fieldRange)
    (e : constantCompositum F M Ω ≃ₐ[M] _root_.RatFunc M)
    {l : ℕ} (c : Fin l → F) (hc : IntermediateField.adjoin k (Set.range c) = ⊤) :
    ∃ (k₀ : IntermediateField k L) (_ : FiniteDimensional k k₀) (t : L),
      Transcendental k₀ t ∧
      IntermediateField.adjoin k₀ (Set.range (algebraMap F L ∘ c)) = k₀⟮t⟯ := by
  classical
  have hex : IsIntegrallyClosedIn k F :=
    isIntegrallyClosedIn_of_constantCompositum_algEquiv_ratFunc hdisj e
  have hgF : genus k F = 0 := hF.genus_eq_zero_of_constantCompositum_algEquiv_ratFunc hdisj e
  let K_bar := AlgebraicClosure k
  let ιK : K_bar →ₐ[k] L := IsAlgClosed.lift
  let _ : Algebra K_bar L := ιK.toAlgebra
  have htower : IsScalarTower k K_bar L :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (ιK.commutes a).symm
  let E_bar := constantCompositum F K_bar L
  have hKEL : IsScalarTower K_bar E_bar L := isScalarTower_constantCompositum F K_bar L
  have hkKE : IsScalarTower k K_bar E_bar := IsScalarTower.of_algebraMap_eq fun a ↦
    (algebraMap E_bar L).injective (by
      rw [IsScalarTower.algebraMap_apply k F E_bar, ← IsScalarTower.algebraMap_apply F E_bar L,
        ← IsScalarTower.algebraMap_apply k F L, ← IsScalarTower.algebraMap_apply K_bar E_bar L,
        ← IsScalarTower.algebraMap_apply k K_bar L])
  have hcoe_K : ∀ x : K_bar, ((algebraMap K_bar E_bar x : E_bar) : L) = ιK x := fun x ↦
    (IsScalarTower.algebraMap_apply K_bar E_bar L x).symm
  have hcoe_F : ∀ y : F, ((algebraMap F E_bar y : E_bar) : L) = algebraMap F L y := fun y ↦
    (IsScalarTower.algebraMap_apply F E_bar L y).symm
  have hcomp_bar : constantCompositum F K_bar E_bar = ⊤ :=
    (constantCompositum_eq_top_iff F K_bar L E_bar).mpr rfl
  have hE_bar : IsFunctionField K_bar E_bar := hF.of_constantCompositum_eq_top hcomp_bar
  have hgE_bar : genus K_bar E_bar = 0 :=
    (genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp_bar).trans hgF
  obtain ⟨P₀⟩ := Place.nonempty hE_bar
  have hdegP₀ : P₀.degree = 1 := P₀.degree_eq_one_of_isAlgClosed_of_isFunctionField hE_bar
  have heq_rat : Nonempty (E_bar ≃ₐ[K_bar] _root_.RatFunc K_bar) :=
    gonality_eq_one_iff.mp
      ((gonality_eq_one_iff_genus_eq_zero_and_exists_divisor_degree_eq_one hE_bar).mpr
        ⟨hgE_bar, WeilDivisor.ofPoint P₀, by simp [Divisor.degree_ofPoint, hdegP₀]⟩)
  obtain ⟨e_bar⟩ := heq_rat
  let t₀ : E_bar := e_bar.symm _root_.RatFunc.X
  let t : L := (t₀ : L)
  have ht₀_tr : Transcendental K_bar t₀ := by
    have heval : ∀ q : K_bar[X],
        Polynomial.aeval (_root_.RatFunc.X : _root_.RatFunc K_bar) q =
          e_bar (Polynomial.aeval t₀ q) := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [map_add, ha, hb]
      | monomial n a => simp [← Polynomial.C_mul_X_pow_eq_monomial, t₀]
    rintro ⟨p, hp0, hp⟩
    refine _root_.RatFunc.transcendental_X (K := K_bar) ⟨p, hp0, ?_⟩
    rw [heval p, hp, map_zero]
  have ht₀_adjoin : t₀ ∈ IntermediateField.adjoin K_bar (Set.range (algebraMap F E_bar ∘ c)) := by
    have htop := adjoin_image_eq_top_of_constantCompositum_eq_top (F' := E_bar) hc hcomp_bar
    rw [Set.range_comp, htop]
    exact IntermediateField.mem_top
  have hc_adjoin : ∀ i : Fin l, algebraMap F E_bar (c i) ∈ K_bar⟮t₀⟯ := fun i ↦ by
    have hgen : K_bar⟮t₀⟯ = ⊤ := by
      have hmap : (K_bar⟮(_root_.RatFunc.X : _root_.RatFunc K_bar)⟯).map e_bar.symm.toAlgHom =
          K_bar⟮t₀⟯ := by
        rw [IntermediateField.adjoin_map, Set.image_singleton]
        rfl
      rw [← hmap, _root_.RatFunc.adjoin_X]
      ext x
      simp only [IntermediateField.mem_map, IntermediateField.mem_top, true_and, iff_true]
      exact ⟨e_bar x, e_bar.symm_apply_apply x⟩
    rw [hgen]
    exact IntermediateField.mem_top
  obtain ⟨Pt, Qt, ht_eq⟩ :=
    PaperLib.IntermediateField.exists_mvPolynomial_div_of_mem_adjoin_range
      (K := K_bar) (X := algebraMap F E_bar ∘ c) ht₀_adjoin
  have hex_PQ : ∀ i : Fin l, ∃ (Pi Qi : K_bar[X]),
      Polynomial.aeval t₀ Qi ≠ 0 ∧ algebraMap F E_bar (c i) * Polynomial.aeval t₀ Qi =
        Polynomial.aeval t₀ Pi := fun i ↦ by
    obtain ⟨a, b, hab⟩ :=
      (IntermediateField.mem_adjoin_simple_iff K_bar _).mp (hc_adjoin i)
    by_cases hb0 : Polynomial.aeval t₀ b = 0
    · refine ⟨0, 1, by simp, ?_⟩
      simp [hb0, div_zero] at hab
      simp [hab]
    · exact ⟨a, b, hb0, (eq_div_iff hb0).mp hab⟩
  choose Pi Qi hQi_ne hci_eq using hex_PQ
  let S_coeff : Finset K_bar :=
    (Pt.support.image Pt.coeff) ∪ (Qt.support.image Qt.coeff) ∪
      (Finset.univ.biUnion fun i : Fin l ↦
        ((Pi i).support.image (Pi i).coeff) ∪ ((Qi i).support.image (Qi i).coeff))
  let k₀ : IntermediateField k L :=
    IntermediateField.adjoin k ((S_coeff.image ιK : Finset L) : Set L)
  have hfin_k₀ : FiniteDimensional k k₀ := by
    refine IntermediateField.finiteDimensional_adjoin fun α hα ↦ ?_
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hα
    obtain ⟨β, _, rfl⟩ := hα
    exact ((Algebra.IsAlgebraic.isAlgebraic (R := k) β).isIntegral).map ιK
  have hk₀_le : k₀ ≤ ιK.fieldRange := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hx
    obtain ⟨β, _, rfl⟩ := hx
    exact ⟨β, rfl⟩
  have ht_tr : Transcendental k₀ t := by
    let jAlg : k₀ →ₐ[k] K_bar :=
      ιK.equivFieldRange.symm.toAlgHom.comp (IntermediateField.inclusion hk₀_le)
    let j : k₀ →+* K_bar := jAlg.toRingHom
    have hj_inj : Function.Injective j :=
      ιK.equivFieldRange.symm.injective.comp (IntermediateField.inclusion hk₀_le).injective
    have ha_eq : ∀ a : k₀, ιK (j a) = (a : L) := fun a ↦ by
      have h1 := ιK.equivFieldRange.apply_symm_apply (IntermediateField.inclusion hk₀_le a)
      exact congrArg Subtype.val h1
    have hmap_eval : ∀ q : k₀[X], (Polynomial.aeval t₀ (q.map j) : L) = Polynomial.aeval t q := by
      intro q
      induction q using Polynomial.induction_on' with
      | add a b ha hb => simp [Polynomial.map_add, map_add, ha, hb]
      | monomial n a =>
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, map_pow, Polynomial.aeval_C,
          Polynomial.aeval_X]
        push_cast
        rw [hcoe_K, ha_eq, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        rfl
    rintro ⟨p, hp0, hp⟩
    refine ht₀_tr ⟨p.map j, (Polynomial.map_ne_zero_iff hj_inj).mpr hp0, ?_⟩
    apply (algebraMap E_bar L).injective
    rw [map_zero]
    exact (hmap_eval p).trans hp
  refine ⟨k₀, hfin_k₀, t, ht_tr, ?_⟩
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have hPi_mem : (Polynomial.aeval t₀ (Pi i) : L) ∈ k₀⟮t⟯ := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [Algebra.smul_def]
      push_cast
      refine k₀⟮t⟯.sum_mem fun d _ ↦ ?_
      have hcoeff_k₀ : ιK ((Pi i).coeff d) ∈ k₀ := by
        by_cases hc0 : (Pi i).coeff d = 0
        · simp [hc0]
        · apply IntermediateField.subset_adjoin
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          refine ⟨(Pi i).coeff d, ?_, rfl⟩
          simp only [S_coeff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Polynomial.mem_support_iff]
          exact Or.inr ⟨i, Or.inl ⟨d, hc0, rfl⟩⟩
      rw [hcoe_K]
      exact k₀⟮t⟯.mul_mem (k₀⟮t⟯.algebraMap_mem ⟨_, hcoeff_k₀⟩)
        (pow_mem (IntermediateField.mem_adjoin_simple_self k₀ t) d)
    have hQi_mem : (Polynomial.aeval t₀ (Qi i) : L) ∈ k₀⟮t⟯ := by
      rw [Polynomial.aeval_eq_sum_range]
      simp only [Algebra.smul_def]
      push_cast
      refine k₀⟮t⟯.sum_mem fun d _ ↦ ?_
      have hcoeff_k₀ : ιK ((Qi i).coeff d) ∈ k₀ := by
        by_cases hc0 : (Qi i).coeff d = 0
        · simp [hc0]
        · apply IntermediateField.subset_adjoin
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
          refine ⟨(Qi i).coeff d, ?_, rfl⟩
          simp only [S_coeff, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and,
            Finset.mem_image, Polynomial.mem_support_iff]
          exact Or.inr ⟨i, Or.inr ⟨d, hc0, rfl⟩⟩
      rw [hcoe_K]
      exact k₀⟮t⟯.mul_mem (k₀⟮t⟯.algebraMap_mem ⟨_, hcoeff_k₀⟩)
        (pow_mem (IntermediateField.mem_adjoin_simple_self k₀ t) d)
    have hval := congrArg Subtype.val (hci_eq i)
    have hQi_val : (Polynomial.aeval t₀ (Qi i) : L) ≠ 0 :=
      Subtype.coe_ne_coe.mpr (hQi_ne i)
    have hdiv : algebraMap F L (c i) =
        (Polynomial.aeval t₀ (Pi i) : L) / (Polynomial.aeval t₀ (Qi i) : L) :=
      eq_div_of_mul_eq hQi_val (by simpa [hcoe_F] using hval)
    change algebraMap F L (c i) ∈ k₀⟮t⟯
    rw [hdiv]
    exact k₀⟮t⟯.div_mem hPi_mem hQi_mem
  · rw [IntermediateField.adjoin_simple_le_iff]
    let R_c := IntermediateField.adjoin k₀ (Set.range (algebraMap F L ∘ c))
    have hPt_mem : (MvPolynomial.aeval (algebraMap F E_bar ∘ c) Pt : L) ∈ R_c := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      push_cast
      refine R_c.sum_mem fun m hm ↦ ?_
      have hcoeff_k₀ : ιK (Pt.coeff m) ∈ k₀ := by
        apply IntermediateField.subset_adjoin
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        refine ⟨Pt.coeff m, ?_, rfl⟩
        simp only [S_coeff, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inl ⟨m, hm, rfl⟩)
      rw [hcoe_K]
      refine R_c.mul_mem (R_c.algebraMap_mem ⟨_, hcoeff_k₀⟩) ?_
      refine R_c.prod_mem fun i _ ↦ pow_mem ?_ _
      simp only [Function.comp_apply, hcoe_F]
      exact IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩
    have hQt_mem : (MvPolynomial.aeval (algebraMap F E_bar ∘ c) Qt : L) ∈ R_c := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
      push_cast
      refine R_c.sum_mem fun m hm ↦ ?_
      have hcoeff_k₀ : ιK (Qt.coeff m) ∈ k₀ := by
        apply IntermediateField.subset_adjoin
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
        refine ⟨Qt.coeff m, ?_, rfl⟩
        simp only [S_coeff, Finset.mem_union, Finset.mem_image]
        exact Or.inl (Or.inr ⟨m, hm, rfl⟩)
      rw [hcoe_K]
      refine R_c.mul_mem (R_c.algebraMap_mem ⟨_, hcoeff_k₀⟩) ?_
      refine R_c.prod_mem fun i _ ↦ pow_mem ?_ _
      simp only [Function.comp_apply, hcoe_F]
      exact IntermediateField.subset_adjoin k₀ _ ⟨i, rfl⟩
    have hQt_ne : (MvPolynomial.aeval (algebraMap F E_bar ∘ c) Qt : L) ≠ 0 :=
      Subtype.coe_ne_coe.mpr ht_eq.1
    have ht_eq' : t = (MvPolynomial.aeval (algebraMap F E_bar ∘ c) Pt : L) /
        (MvPolynomial.aeval (algebraMap F E_bar ∘ c) Qt : L) :=
      eq_div_of_mul_eq hQt_ne (congrArg Subtype.val ht_eq.2)
    rw [ht_eq']
    exact R_c.div_mem hPt_mem hQt_mem

end ChevalleyGenusZero

end TauCeti.IsFunctionField
