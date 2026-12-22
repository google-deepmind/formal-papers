module

public import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.Basic
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Basic
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Discriminant
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.Residues
public import TauCeti.RingTheory.Polynomial.Monic.OfCoeff.ZMod

import PaperLib.AlgebraicGeometry.Real.VarietyDelineability.ResultantLength
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.RingTheory.PowerSeries.Order
import TauCeti.Analysis.Polynomial.Order

/-!
# Weierstrass Resultant Order and Complex Intersection Multiplicity Bridge

Connects the analytic vanishing order of the Sylvester resultant of two monic holomorphic
Weierstrass polynomials to the sum of local complex intersection multiplicities at the common
roots along the fiber, via formal Taylor series in `ℂ⟦T⟧`, bivariate truncation, and Chinese
remainder decomposition of Artinian quotients.

## Main declarations

- `PaperLib.AlgebraicGeometry.analyticOrderAt_resultant_bridge`: bounds the analytic vanishing
  order of the Sylvester resultant of two monic Weierstrass factors by the sum of local complex
  intersection multiplicities along the fiber, with equality when the first factor has a single
  root at `0`.

## References

* James H. Davenport, Matthew England, Scott McCallum, Ali K. Uncu, *Iterated Resultants and
  Rational Functions in Real Quantifier Elimination*, arXiv:2312.16210 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open AlgebraicGeometry Filter Function Metric Polynomial Set Topology IsDiscreteValuationRing
  TauCeti.Polynomial

namespace PaperLib.AlgebraicGeometry

private abbrev MP2 := MvPolynomial (Fin 2) ℂ

private abbrev PS := PowerSeries ℂ

private noncomputable abbrev X₂ (i : Fin 2) : MP2 := MvPolynomial.X i

private noncomputable abbrev C₂ (a : ℂ) : MP2 := MvPolynomial.C a

/-! ### 3. Power Series DVR, Taylor Homomorphism, and Bivariate Truncation -/

section PowerSeriesAndTaylor

private local instance instIsDiscreteValuationRingPowerSeriesComplex :
    IsDiscreteValuationRing (PowerSeries ℂ) :=
  IsDiscreteValuationRing.ofHasUnitMulPowIrreducibleFactorization
    PowerSeries.hasUnitMulPowIrreducibleFactorization

private theorem addVal_powerSeries_eq_order (a : PowerSeries ℂ) :
    IsDiscreteValuationRing.addVal (PowerSeries ℂ) a = a.order := by
  by_cases ha : a = 0
  · subst ha; simp
  · have hfac : PowerSeries.X ^ a.order.toNat * a.divXPowOrder = a :=
      PowerSeries.X_pow_order_mul_divXPowOrder
    conv_lhs => rw [← hfac]
    rw [IsDiscreteValuationRing.addVal_mul, IsDiscreteValuationRing.addVal_pow,
      IsDiscreteValuationRing.addVal_uniformizer PowerSeries.irreducible_X,
      IsDiscreteValuationRing.addVal_eq_zero_iff.2 (PowerSeries.isUnit_divided_by_X_pow_order ha),
      nsmul_eq_mul, mul_one, add_zero, PowerSeries.coe_toNat_order ha]

private theorem length_complex_eq_of_localRing {R M : Type*} [CommRing R] [IsLocalRing R]
    [Algebra ℂ R] [AddCommGroup M] [Module R M] [Module ℂ M] [IsScalarTower ℂ R M]
    (hres : Module.length ℂ (R ⧸ IsLocalRing.maximalIdeal R) = 1)
    {r : ℕ} (h : Module.length R M = (r : ℕ∞)) : Module.length ℂ M = (r : ℕ∞) := by
  induction r generalizing M with
  | zero => have : Subsingleton M := Module.length_eq_zero_iff.1 h; exact Module.length_eq_zero
  | succ r ih =>
    have hfin := Module.length_ne_top_iff.1 (h ▸ ENat.natCast_ne_top (r + 1))
    have : IsArtinian R M := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).2
    have hne : ({N : Submodule R M | N ≠ ⊥} : Set (Submodule R M)).Nonempty :=
      ⟨⊤, fun htop ↦ by
        have : Subsingleton M := ⟨fun x y ↦ sub_eq_zero.1 <|
          (Submodule.mem_bot R).1 (htop ▸ Submodule.mem_top)⟩
        have h0 : Module.length R M = 0 := Module.length_eq_zero
        rw [h] at h0; exact absurd h0 (by simp)⟩
    obtain ⟨S, hS_ne, hS_min⟩ := WellFounded.has_min (wellFounded_lt (α := Submodule R M)) _ hne
    have : IsSimpleModule R S :=
      isSimpleModule_iff_isAtom.2 ⟨hS_ne, fun T hTS ↦ by_contra fun hT ↦ hS_min T hT hTS⟩
    have hS_lenR : Module.length R S = 1 := Module.length_eq_one R S
    obtain ⟨x, hxS, hx0⟩ : ∃ x ∈ S, x ≠ 0 := by
      by_contra! hall; exact hS_ne (eq_bot_iff.2 fun x hx ↦ (Submodule.mem_bot R).2 (hall x hx))
    let f : R →ₗ[R] S := LinearMap.toSpanSingleton R S ⟨x, hxS⟩
    have hf_surj : Function.Surjective f := LinearMap.range_eq_top.1 <|
      (eq_bot_or_eq_top (LinearMap.range f)).resolve_left fun hbot ↦ hx0 <| by
        have h1 : (⟨x, hxS⟩ : S) ∈ LinearMap.range f := ⟨1, by simp [f]⟩
        rw [hbot, Submodule.mem_bot] at h1; exact congrArg Subtype.val h1
    have hf_ker_eq : (LinearMap.ker f : Ideal R) = IsLocalRing.maximalIdeal R := by
      refine IsLocalRing.eq_maximalIdeal ⟨⟨fun htop ↦ hx0 (by
        have h1 : (1 : R) ∈ LinearMap.ker f := htop ▸ Submodule.mem_top
        simpa [f] using h1), fun J hJ ↦ ?_⟩⟩
      have hne_bot : Submodule.map f J ≠ ⊥ := fun hbot ↦ by
        obtain ⟨r, hrJ, hrker⟩ := exists_mem_notMem_of_lt hJ
        have h0 : f r = 0 := (Submodule.mem_bot R).1 (hbot ▸ Submodule.mem_map_of_mem hrJ)
        exact hrker (LinearMap.mem_ker.2 h0)
      have htop_map : Submodule.map f J = ⊤ :=
        (eq_bot_or_eq_top (Submodule.map f J)).resolve_left hne_bot
      obtain ⟨r, hrJ, hfr⟩ :=
        Submodule.mem_map.1 (htop_map ▸ Submodule.mem_top : f 1 ∈ Submodule.map f J)
      have hsub_mem : 1 - r ∈ J := hJ.le (LinearMap.mem_ker.2 (by rw [map_sub, hfr, sub_self]))
      exact Ideal.eq_top_of_isUnit_mem J (by simpa using J.add_mem hsub_mem hrJ) isUnit_one
    have hS_lenC : Module.length ℂ S = 1 :=
      (LinearEquiv.length_eq (((Submodule.quotEquivOfEq _ _ hf_ker_eq.symm).trans
        (LinearMap.quotKerEquivOfSurjective f hf_surj)).restrictScalars ℂ)).symm.trans hres
    have hexact : Function.Exact S.subtype S.mkQ := LinearMap.exact_iff.2 (by simp)
    have haddR := Module.length_eq_add_of_exact S.subtype S.mkQ S.injective_subtype
      S.mkQ_surjective hexact
    have hquotR : Module.length R (M ⧸ S) = (r : ℕ∞) := by
      rw [h, hS_lenR] at haddR
      obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.1 (fun htop : Module.length R (M ⧸ S) = ⊤ ↦
        ENat.natCast_ne_top (r + 1) (by rw [htop, add_top] at haddR; exact haddR))
      rw [← hk] at haddR ⊢; norm_cast at haddR ⊢; omega
    rw [Module.length_eq_add_of_exact (S.subtype.restrictScalars ℂ) (S.mkQ.restrictScalars ℂ)
      S.injective_subtype S.mkQ_surjective hexact, hS_lenC, ih hquotR, add_comm]; norm_cast

private theorem length_complex_eq_length_powerSeries {M : Type*} [AddCommGroup M]
    [Module (PowerSeries ℂ) M] [Module ℂ M] [IsScalarTower ℂ (PowerSeries ℂ) M]
    {r : ℕ} (h : Module.length (PowerSeries ℂ) M = (r : ℕ∞)) : Module.length ℂ M = (r : ℕ∞) := by
  refine length_complex_eq_of_localRing ?_ h
  have hker : RingHom.ker (PowerSeries.constantCoeff (R := ℂ)) =
      IsLocalRing.maximalIdeal (PowerSeries ℂ) :=
    IsLocalRing.eq_maximalIdeal <| RingHom.ker_isMaximal_of_surjective _ fun c ↦
      ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩
  let f : PowerSeries ℂ →ₗ[ℂ] ℂ :=
    { toFun := PowerSeries.constantCoeff, map_add' := map_add _,
      map_smul' := fun _ _ ↦ by simp [Algebra.smul_def, PowerSeries.constantCoeff_C] }
  have hf_ker : LinearMap.ker f = (IsLocalRing.maximalIdeal (PowerSeries ℂ)).restrictScalars ℂ := by
    ext p; change p ∈ RingHom.ker (PowerSeries.constantCoeff (R := ℂ)) ↔ _; rw [hker]; rfl
  let e := (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f fun c ↦ ⟨PowerSeries.C c, PowerSeries.constantCoeff_C c⟩)
  exact (LinearEquiv.length_eq e).trans (by rw [Module.length_eq_finrank, Module.finrank_self]; rfl)

private theorem length_complex_eq_length_localization {t : ℕ} (w : Fin t → ℂ) {M : Type*}
    [AddCommGroup M] [Module (Localization.AtPrime (maximalIdealAt w)) M] [Module ℂ M]
    [IsScalarTower ℂ (Localization.AtPrime (maximalIdealAt w)) M] {r : ℕ}
    (h : Module.length (Localization.AtPrime (maximalIdealAt w)) M = (r : ℕ∞)) :
    Module.length ℂ M = (r : ℕ∞) := by
  refine length_complex_eq_of_localRing ?_ h
  let Rloc := Localization.AtPrime (maximalIdealAt w)
  have hunit : ∀ s : (maximalIdealAt w).primeCompl, IsUnit (MvPolynomial.eval w s.val) := fun s ↦
    isUnit_iff_ne_zero.2 (by
      have hs := s.property; rwa [Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff] at hs)
  let ev_loc : Rloc →+* ℂ := IsLocalization.lift hunit
  have hev_alg : ∀ c : ℂ, ev_loc (algebraMap ℂ Rloc c) = c := fun c ↦ by
    rw [IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin t) ℂ) Rloc,
      IsLocalization.lift_eq]; simp
  let f : Rloc →ₗ[ℂ] ℂ :=
    { toFun := ev_loc, map_add' := map_add ev_loc,
      map_smul' := fun c x ↦ by
        simp only [Algebra.smul_def, map_mul, hev_alg, RingHom.id_apply, Algebra.algebraMap_self] }
  have hf_surj : Function.Surjective f := fun c ↦ ⟨algebraMap ℂ Rloc c, hev_alg c⟩
  have hker_eq : RingHom.ker ev_loc = IsLocalRing.maximalIdeal Rloc :=
    IsLocalRing.eq_maximalIdeal (RingHom.ker_isMaximal_of_surjective ev_loc hf_surj)
  have hf_ker : LinearMap.ker f = (IsLocalRing.maximalIdeal Rloc).restrictScalars ℂ := by
    ext x; change x ∈ RingHom.ker ev_loc ↔ _; rw [hker_eq]; rfl
  let e := (Submodule.quotEquivOfEq _ _ hf_ker.symm).trans
    (LinearMap.quotKerEquivOfSurjective f hf_surj)
  exact (LinearEquiv.length_eq e).trans (by rw [Module.length_eq_finrank, Module.finrank_self]; rfl)

private theorem sum_range_antidiagonal_eq {M : Type*} [AddCommMonoid M] (K : ℕ)
    (g : ℕ → ℕ → M) (hg : ∀ i₁ i₂, K ≤ i₁ + i₂ → g i₁ i₂ = 0) :
    ∑ i ∈ Finset.range K, ∑ p ∈ Finset.antidiagonal i, g p.1 p.2 =
      ∑ i₁ ∈ Finset.range K, ∑ i₂ ∈ Finset.range K, g i₁ i₂ := by
  rw [← Finset.sum_product']
  have hsub : (Finset.range K).biUnion Finset.antidiagonal ⊆ Finset.range K ×ˢ Finset.range K := by
    intro ⟨i₁, i₂⟩ hp
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal,
      Finset.mem_product] at hp ⊢
    obtain ⟨i, hi, hadd⟩ := hp; omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) Finset.antidiagonal :=
    fun a _ b _ hab ↦ by
    change Disjoint (Finset.antidiagonal a) (Finset.antidiagonal b)
    rw [Finset.disjoint_left]; intro ⟨u, v⟩ hu hv
    rw [Finset.mem_antidiagonal] at hu hv; exact hab (hu.symm.trans hv)
  rw [← Finset.sum_biUnion hdisj]
  refine Finset.sum_subset hsub fun ⟨i₁, i₂⟩ _ hnot ↦ hg i₁ i₂ (by
    by_contra hlt; apply hnot
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_antidiagonal]
    exact ⟨i₁ + i₂, not_le.1 hlt, rfl⟩)

private noncomputable def powerSeriesTruncHom {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (K : ℕ) (hx : x ^ K = 0) : PowerSeries R →+* S where
  toFun p := ∑ i ∈ Finset.range K, f (PowerSeries.coeff i p) * x ^ i
  map_zero' := by simp
  map_add' p q := by simp [map_add, add_mul, Finset.sum_add_distrib]
  map_one' := by
    rcases Nat.eq_zero_or_pos K with rfl | hK
    · have : Subsingleton S := subsingleton_of_zero_eq_one (by simpa using hx.symm)
      exact Subsingleton.elim _ _
    · rw [Finset.sum_eq_single 0]
      · simp
      · intro i _ hi; simp [PowerSeries.coeff_one, hi]
      · intro h; exact absurd (Finset.mem_range.2 hK) h
  map_mul' p q := by
    have hpow_zero (i : ℕ) (hi : K ≤ i) : x ^ i = 0 := by
      rw [show x ^ i = x ^ K * x ^ (i - K) by rw [← pow_add, Nat.add_sub_of_le hi], hx, zero_mul]
    simp only [PowerSeries.coeff_mul, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    have hstep : ∑ i ∈ Finset.range K, ∑ a ∈ Finset.antidiagonal i,
        f (PowerSeries.coeff a.1 p) * f (PowerSeries.coeff a.2 q) * x ^ i =
        ∑ i ∈ Finset.range K, ∑ a ∈ Finset.antidiagonal i,
          f (PowerSeries.coeff a.1 p) * f (PowerSeries.coeff a.2 q) * x ^ (a.1 + a.2) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun a ha ↦ by
        rw [Finset.mem_antidiagonal.1 ha]
    rw [hstep, sum_range_antidiagonal_eq K
      (fun i₁ i₂ ↦ f (PowerSeries.coeff i₁ p) * f (PowerSeries.coeff i₂ q) * x ^ (i₁ + i₂))
      (fun i₁ i₂ h ↦ by rw [hpow_zero _ h, mul_zero]), Finset.sum_comm]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [pow_add]; ring

private theorem powerSeriesTruncHom_C {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (K : ℕ) (hx : x ^ K = 0) (r : R) :
    powerSeriesTruncHom f x K hx (PowerSeries.C r) = f r := by
  rcases Nat.eq_zero_or_pos K with rfl | hK
  · have : Subsingleton S := subsingleton_of_zero_eq_one (by simpa using hx.symm)
    exact Subsingleton.elim _ _
  · simp only [powerSeriesTruncHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro i _ hi; simp [PowerSeries.coeff_C, hi]
    · intro h; exact absurd (Finset.mem_range.2 hK) h

private theorem powerSeriesTruncHom_X {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : S) (K : ℕ) (hx : x ^ K = 0) :
    powerSeriesTruncHom f x K hx PowerSeries.X = x := by
  by_cases hK : K ≤ 1
  · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hK with rfl | rfl
    · have : Subsingleton S := subsingleton_of_zero_eq_one (by simpa using hx.symm)
      exact Subsingleton.elim _ _
    · simp only [powerSeriesTruncHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
        Finset.range_one, Finset.sum_singleton, PowerSeries.coeff_zero_X, map_zero, zero_mul]
      simpa using hx.symm
  · simp only [powerSeriesTruncHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
    rw [Finset.sum_eq_single 1]
    · simp
    · intro i _ hi; simp [PowerSeries.coeff_X, hi]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

private noncomputable def taylorSeriesAt (φ : ℂ → ℂ) (t₀ : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k ↦ iteratedDeriv k φ t₀ / (k.factorial : ℂ)

private theorem coeff_taylorSeriesAt (φ : ℂ → ℂ) (t₀ : ℂ) (k : ℕ) :
    PowerSeries.coeff k (taylorSeriesAt φ t₀) = iteratedDeriv k φ t₀ / (k.factorial : ℂ) :=
  PowerSeries.coeff_mk k _

private theorem taylorSeriesAt_congr {φ ψ : ℂ → ℂ} {t₀ : ℂ} (h : φ =ᶠ[𝓝 t₀] ψ) :
    taylorSeriesAt φ t₀ = taylorSeriesAt ψ t₀ := by
  ext k; simp only [coeff_taylorSeriesAt, (Filter.EventuallyEq.iteratedDeriv h k).eq_of_nhds]

private theorem taylorSeriesAt_const (c t₀ : ℂ) :
    taylorSeriesAt (fun _ ↦ c) t₀ = PowerSeries.C c := by
  ext k; rw [coeff_taylorSeriesAt, PowerSeries.coeff_C, iteratedDeriv_const]; cases k <;> simp

private theorem taylorSeriesAt_add {φ ψ : ℂ → ℂ} {t₀ : ℂ}
    (hφ : AnalyticAt ℂ φ t₀) (hψ : AnalyticAt ℂ ψ t₀) :
    taylorSeriesAt (fun t ↦ φ t + ψ t) t₀ = taylorSeriesAt φ t₀ + taylorSeriesAt ψ t₀ := by
  ext k; rw [map_add, coeff_taylorSeriesAt, coeff_taylorSeriesAt, coeff_taylorSeriesAt, ← add_div]
  congr 1; exact iteratedDeriv_fun_add (hφ.contDiffAt.of_le le_top) (hψ.contDiffAt.of_le le_top)

private theorem taylorSeriesAt_mul {φ ψ : ℂ → ℂ} {t₀ : ℂ}
    (hφ : AnalyticAt ℂ φ t₀) (hψ : AnalyticAt ℂ ψ t₀) :
    taylorSeriesAt (fun t ↦ φ t * ψ t) t₀ = taylorSeriesAt φ t₀ * taylorSeriesAt ψ t₀ := by
  ext n; rw [coeff_taylorSeriesAt, PowerSeries.coeff_mul]
  change iteratedDeriv n (φ * ψ) t₀ / (n.factorial : ℂ) = _
  rw [iteratedDeriv_mul (hφ.contDiffAt.of_le le_top) (hψ.contDiffAt.of_le le_top), Finset.sum_div,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i (taylorSeriesAt φ t₀) *
        PowerSeries.coeff j (taylorSeriesAt ψ t₀))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hfac : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n - i).factorial : ℂ) =
      (n.factorial : ℂ) := by
    exact_mod_cast
      Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have hi_ne : (i.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 i.factorial_ne_zero
  have hni_ne : ((n - i).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (n - i).factorial_ne_zero
  have hn_ne : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  simp only [coeff_taylorSeriesAt]; field_simp [hi_ne, hni_ne, hn_ne]; rw [← hfac]; ring

private theorem taylorSeriesAt_sum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {t₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) t₀) :
    taylorSeriesAt (fun t ↦ ∑ i ∈ s, f i t) t₀ = ∑ i ∈ s, taylorSeriesAt (f i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorSeriesAt_const]
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [taylorSeriesAt_add (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem taylorSeriesAt_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {t₀ : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) t₀) :
    taylorSeriesAt (fun t ↦ ∏ i ∈ s, f i t) t₀ = ∏ i ∈ s, taylorSeriesAt (f i) t₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [taylorSeriesAt_const]
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [taylorSeriesAt_mul (hf a (Finset.mem_insert_self a s))
      (Finset.analyticAt_fun_prod s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private theorem taylorSeriesAt_det {n : ℕ} {A : ℂ → Matrix (Fin n) (Fin n) ℂ} {t₀ : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun t ↦ A t i j) t₀) :
    taylorSeriesAt (fun t ↦ (A t).det) t₀ =
      (Matrix.of fun i j ↦ taylorSeriesAt (fun t ↦ A t i j) t₀).det := by
  simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  rw [taylorSeriesAt_sum Finset.univ fun σ _ ↦ analyticAt_const.fun_mul
    (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA (σ i) i)]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [taylorSeriesAt_mul analyticAt_const
      (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA (σ i) i),
    taylorSeriesAt_const, taylorSeriesAt_prod Finset.univ fun i _ ↦ hA (σ i) i]; simp

private theorem taylorSeriesAt_order {φ : ℂ → ℂ} {t₀ : ℂ} (hφ : AnalyticAt ℂ φ t₀) :
    (taylorSeriesAt φ t₀).order = analyticOrderAt φ t₀ := by
  refine ENat.eq_of_forall_natCast_le_iff fun k ↦ ?_
  rw [PowerSeries.le_order_iff, natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hφ]
  refine ⟨fun h j hj ↦ ?_, fun h j hj ↦ ?_⟩
  · have h0 := h j (Nat.cast_lt.2 hj); rw [coeff_taylorSeriesAt, div_eq_zero_iff] at h0
    exact h0.resolve_right (Nat.cast_ne_zero.2 j.factorial_ne_zero)
  · rw [coeff_taylorSeriesAt, h j (Nat.cast_lt.1 hj), zero_div]

private theorem analyticAt_iteratedDeriv_snd {φ : ℂ × ℂ → ℂ} {c : ℂ}
    (hφ : AnalyticAt ℂ φ (0, c)) (j : ℕ) :
    AnalyticAt ℂ (fun s : ℂ ↦ iteratedDeriv j (fun y : ℂ ↦ φ (s, y)) c) 0 := by
  obtain ⟨r, hr, hball⟩ := hφ.exists_ball_analyticOnNhd
  let v : Fin j → ℂ × ℂ := fun _ ↦ (0, 1)
  have hev_an : AnalyticAt ℂ (fun s : ℂ ↦ iteratedFDeriv ℂ j φ (s, c) v) 0 :=
    ((ContinuousMultilinearMap.apply ℂ _ ℂ v).analyticAt _).comp <|
      ((hball.iteratedFDeriv j) (0, c) (Metric.mem_ball_self hr)).comp_of_eq
        (analyticAt_id.prod analyticAt_const) rfl
  refine hev_an.congr ?_
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
  have hsc : (s, c) ∈ Metric.ball ((0 : ℂ), c) r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hs
  obtain ⟨p, ρ, hp⟩ := hball (s, c) hsc
  let u : ℂ →L[ℂ] (ℂ × ℂ) := ContinuousLinearMap.inr ℂ ℂ ℂ
  have h0 : HasFPowerSeriesAt (fun z : ℂ × ℂ ↦ φ ((s, c) + z)) p (u 0) := by
    rw [map_zero]; convert hp.hasFPowerSeriesAt.comp_sub (-(s, c)) using 1
    · ext z; rw [sub_neg_eq_add, add_comm]
    · rw [add_neg_cancel]
  obtain ⟨_, hline⟩ := h0.compContinuousLinearMap
  have hq : (p.compContinuousLinearMap u) j (fun _ ↦ (1 : ℂ)) = p j v := by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]; congr 1
  have h1 := hline.factorial_smul (1 : ℂ) j
  have hline_eq : ((fun z : ℂ × ℂ ↦ φ ((s, c) + z)) ∘ ⇑u) = fun y ↦ φ (s, c + y) :=
    funext fun y ↦ by simp [u]
  rw [hline_eq, hq, hp.factorial_smul (0, 1) j, ← iteratedDeriv_eq_iteratedFDeriv] at h1
  have hshift : iteratedDeriv j (fun y : ℂ ↦ φ (s, c + y)) 0 =
      iteratedDeriv j (fun y : ℂ ↦ φ (s, y)) c := by
    rw [show (fun y : ℂ ↦ φ (s, c + y)) = fun y ↦ φ (s, y + c) from funext fun y ↦ by
      simp [add_comm]]
    exact (congrFun (iteratedDeriv_comp_add_const j (fun y ↦ φ (s, y)) c) 0).trans
      (by rw [zero_add])
  exact hshift ▸ h1

private theorem analyticAt_snd_eventually {φ : ℂ × ℂ → ℂ} {c : ℂ} (hφ : AnalyticAt ℂ φ (0, c)) :
    ∀ᶠ s in 𝓝 (0 : ℂ), AnalyticAt ℂ (fun y : ℂ ↦ φ (s, y)) c := by
  obtain ⟨r, hr, hb⟩ := hφ.exists_ball_analyticOnNhd
  filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with s hs
  have hsc : (s, c) ∈ Metric.ball ((0 : ℂ), c) r := by
    simpa only [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg] using hs
  exact (hb (s, c) hsc).comp_of_eq (analyticAt_const.prod analyticAt_id) rfl

private noncomputable def bivarSeries (c : ℂ) (φ : ℂ × ℂ → ℂ) : PowerSeries (PowerSeries ℂ) :=
  PowerSeries.mk fun i ↦ PowerSeries.mk fun j ↦
    iteratedDeriv i (fun s : ℂ ↦ iteratedDeriv j (fun y : ℂ ↦ φ (s, y)) c / (j.factorial : ℂ)) 0 /
      (i.factorial : ℂ)

private theorem bivarSeries_congr {c : ℂ} {φ ψ : ℂ × ℂ → ℂ} (h : φ =ᶠ[𝓝 (0, c)] ψ) :
    bivarSeries c φ = bivarSeries c ψ := by
  ext i j; simp only [bivarSeries, PowerSeries.coeff_mk]
  have h1 : (fun s : ℂ ↦ iteratedDeriv j (fun y : ℂ ↦ φ (s, y)) c / (j.factorial : ℂ)) =ᶠ[𝓝 0]
      fun s ↦ iteratedDeriv j (fun y : ℂ ↦ ψ (s, y)) c / (j.factorial : ℂ) := by
    rw [nhds_prod_eq] at h; change ∀ᶠ p in 𝓝 (0 : ℂ) ×ˢ 𝓝 c, φ p = ψ p at h
    obtain ⟨p, hp, q, hq, hpq⟩ := Filter.eventually_prod_iff.1 h
    filter_upwards [hp] with s hs
    rw [(Filter.EventuallyEq.iteratedDeriv (hq.mono fun y hy ↦ hpq hs hy) j).eq_of_nhds]
  rw [(Filter.EventuallyEq.iteratedDeriv h1 i).eq_of_nhds]

private theorem bivarSeries_const (c a : ℂ) :
    bivarSeries c (fun _ ↦ a) = PowerSeries.C (PowerSeries.C a) := by
  ext i j; simp only [bivarSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C, iteratedDeriv_const]
  cases j with | zero => cases i <;> simp | succ j => simp; split_ifs <;> simp

private theorem bivarSeries_fst (c : ℂ) :
    bivarSeries c (fun p : ℂ × ℂ ↦ p.1) = PowerSeries.X := by
  ext i j; simp only [bivarSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X, iteratedDeriv_const]
  cases j with
  | zero =>
    have hid : iteratedDeriv i (fun s : ℂ ↦ s) 0 = if i = 1 then 1 else 0 := by
      change iteratedDeriv i id 0 = _; rw [iteratedDeriv_id]; rcases i with _ | _ | i <;> simp
    by_cases hi : i = 1
    · subst hi; simp [hid]
    · simp [hid, hi]
  | succ j => simp only [Nat.succ_ne_zero, ↓reduceIte, zero_div,
    iteratedDeriv_const]; split_ifs <;> simp

private theorem bivarSeries_snd (c : ℂ) :
    bivarSeries c (fun p : ℂ × ℂ ↦ p.2) = PowerSeries.C (PowerSeries.C c + PowerSeries.X) := by
  ext i j; simp only [bivarSeries, PowerSeries.coeff_mk, PowerSeries.coeff_C, map_add]
  cases i with
  | zero =>
    have hid : iteratedDeriv j (fun y : ℂ ↦ y) c =
        if j = 0 then c else if j = 1 then 1 else 0 := iteratedDeriv_id
    rcases j with _ | _ | j <;> simp [hid, PowerSeries.coeff_X]
  | succ i => simp [iteratedDeriv_const]

private theorem bivarSeries_of_fst (c : ℂ) (φ : ℂ → ℂ) :
    bivarSeries c (fun p : ℂ × ℂ ↦ φ p.1) = (taylorSeriesAt φ 0).map PowerSeries.C := by
  ext i j
  simp only [bivarSeries, PowerSeries.coeff_mk, PowerSeries.coeff_map, PowerSeries.coeff_C,
    coeff_taylorSeriesAt, iteratedDeriv_const]
  cases j <;> simp

private theorem bivarSeries_add {c : ℂ} {φ ψ : ℂ × ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ (0, c)) (hψ : AnalyticAt ℂ ψ (0, c)) :
    bivarSeries c (fun p ↦ φ p + ψ p) = bivarSeries c φ + bivarSeries c ψ := by
  ext i j; simp only [bivarSeries, map_add, PowerSeries.coeff_mk]
  have h1 : (fun s : ℂ ↦ iteratedDeriv j (fun y : ℂ ↦ φ (s, y) + ψ (s, y)) c / (j.factorial : ℂ))
      =ᶠ[𝓝 0] fun s ↦ iteratedDeriv j (fun y ↦ φ (s, y)) c / (j.factorial : ℂ) +
        iteratedDeriv j (fun y ↦ ψ (s, y)) c / (j.factorial : ℂ) := by
    filter_upwards [analyticAt_snd_eventually hφ, analyticAt_snd_eventually hψ] with s hφs hψs
    rw [iteratedDeriv_fun_add (hφs.contDiffAt.of_le le_top) (hψs.contDiffAt.of_le le_top), add_div]
  have hφj : AnalyticAt ℂ (fun s ↦ iteratedDeriv j (fun y ↦ φ (s, y)) c / (j.factorial : ℂ)) 0 :=
    (analyticAt_iteratedDeriv_snd hφ j).fun_div analyticAt_const
      (Nat.cast_ne_zero.2 j.factorial_ne_zero)
  have hψj : AnalyticAt ℂ (fun s ↦ iteratedDeriv j (fun y ↦ ψ (s, y)) c / (j.factorial : ℂ)) 0 :=
    (analyticAt_iteratedDeriv_snd hψ j).fun_div analyticAt_const
      (Nat.cast_ne_zero.2 j.factorial_ne_zero)
  simpa only [coeff_taylorSeriesAt, map_add] using
    congrArg (PowerSeries.coeff i) ((taylorSeriesAt_congr h1).trans (taylorSeriesAt_add hφj hψj))

private theorem bivarSeries_mul {c : ℂ} {φ ψ : ℂ × ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ (0, c)) (hψ : AnalyticAt ℂ ψ (0, c)) :
    bivarSeries c (fun p ↦ φ p * ψ p) = bivarSeries c φ * bivarSeries c ψ := by
  ext i j; rw [PowerSeries.coeff_mul, map_sum]
  simp only [PowerSeries.coeff_mul, bivarSeries, PowerSeries.coeff_mk]
  have h1 : (fun s : ℂ ↦ iteratedDeriv j (fun y : ℂ ↦ φ (s, y) * ψ (s, y)) c / (j.factorial : ℂ))
      =ᶠ[𝓝 0] fun s ↦ ∑ q ∈ Finset.antidiagonal j,
        (iteratedDeriv q.1 (fun y ↦ φ (s, y)) c / (q.1.factorial : ℂ)) *
        (iteratedDeriv q.2 (fun y ↦ ψ (s, y)) c / (q.2.factorial : ℂ)) := by
    filter_upwards [analyticAt_snd_eventually hφ, analyticAt_snd_eventually hψ] with s hφs hψs
    simpa only [coeff_taylorSeriesAt, PowerSeries.coeff_mul] using
      congrArg (PowerSeries.coeff j) (taylorSeriesAt_mul hφs hψs)
  have hq1 (k : ℕ) :
      AnalyticAt ℂ (fun s ↦ iteratedDeriv k (fun y ↦ φ (s, y)) c / (k.factorial : ℂ)) 0 :=
    (analyticAt_iteratedDeriv_snd hφ k).fun_div analyticAt_const
      (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  have hq2 (k : ℕ) :
      AnalyticAt ℂ (fun s ↦ iteratedDeriv k (fun y ↦ ψ (s, y)) c / (k.factorial : ℂ)) 0 :=
    (analyticAt_iteratedDeriv_snd hψ k).fun_div analyticAt_const
      (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  have hts : taylorSeriesAt (fun s ↦ ∑ q ∈ Finset.antidiagonal j,
        (iteratedDeriv q.1 (fun y ↦ φ (s, y)) c / (q.1.factorial : ℂ)) *
        (iteratedDeriv q.2 (fun y ↦ ψ (s, y)) c / (q.2.factorial : ℂ))) 0 =
      ∑ q ∈ Finset.antidiagonal j,
        taylorSeriesAt (fun s ↦ iteratedDeriv q.1 (fun y ↦ φ (s, y)) c / (q.1.factorial : ℂ)) 0 *
        taylorSeriesAt (fun s ↦ iteratedDeriv q.2 (fun y ↦ ψ (s, y)) c /
          (q.2.factorial : ℂ)) 0 := by
    rw [taylorSeriesAt_sum _ fun q _ ↦ (hq1 q.1).fun_mul (hq2 q.2)]
    exact Finset.sum_congr rfl fun q _ ↦ taylorSeriesAt_mul (hq1 q.1) (hq2 q.2)
  have ht := congrArg (PowerSeries.coeff i) ((taylorSeriesAt_congr h1).trans hts)
  simp only [coeff_taylorSeriesAt, map_sum, PowerSeries.coeff_mul] at ht
  rw [Finset.sum_comm] at ht; exact ht

private noncomputable def bivarIdeal (K M : ℕ) (c : ℂ) : Ideal (MvPolynomial (Fin 2) ℂ) :=
  Ideal.span ({MvPolynomial.X 0 ^ K, (MvPolynomial.X 1 - MvPolynomial.C c) ^ M} :
    Set (MvPolynomial (Fin 2) ℂ))

private noncomputable def bivarEvalHom (K M : ℕ) (c : ℂ) :
    PowerSeries (PowerSeries ℂ) →+* MvPolynomial (Fin 2) ℂ ⧸ bivarIdeal K M c :=
  let mk := Ideal.Quotient.mk (bivarIdeal K M c)
  have hx1 : (mk (MvPolynomial.X 1 - MvPolynomial.C c)) ^ M = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  have hx0 : (mk (MvPolynomial.X 0)) ^ K = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (Set.mem_insert _ _)
  powerSeriesTruncHom
    (powerSeriesTruncHom (mk.comp MvPolynomial.C) (mk (MvPolynomial.X 1 - MvPolynomial.C c)) M hx1)
    (mk (MvPolynomial.X 0)) K hx0

private theorem bivarEvalHom_bivarSeries_mvPolynomial (K M : ℕ) (c : ℂ)
    (H : MvPolynomial (Fin 2) ℂ) :
    bivarEvalHom K M c (bivarSeries c fun p ↦ MvPolynomial.eval ![p.1, p.2] H) =
      Ideal.Quotient.mk (bivarIdeal K M c) H := by
  have han (Q : MvPolynomial (Fin 2) ℂ) :
      AnalyticAt ℂ (fun p : ℂ × ℂ ↦ MvPolynomial.eval ![p.1, p.2] Q) (0, c) := by
    have hcoord : ∀ i : Fin 2, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (![p.1, p.2] : Fin 2 → ℂ) i) (0, c) :=
      fun i ↦ by fin_cases i; exacts [analyticAt_fst, analyticAt_snd]
    simpa only [MvPolynomial.aeval_eq_eval] using AnalyticAt.aeval_mvPolynomial hcoord Q
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.eval_C, bivarSeries_const, bivarEvalHom, powerSeriesTruncHom_C,
      RingHom.comp_apply]
  | add P₁ P₂ h₁ h₂ => simp only [map_add]; rw [bivarSeries_add (han P₁) (han P₂), map_add, h₁, h₂]
  | mul_X P i hP =>
    simp only [MvPolynomial.eval_X, map_mul]
    have hXi : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (![p.1, p.2] : Fin 2 → ℂ) i) (0, c) := by
      fin_cases i; exacts [analyticAt_fst, analyticAt_snd]
    rw [bivarSeries_mul (han P) hXi, map_mul, hP]; congr 1
    fin_cases i
    · change bivarEvalHom K M c (bivarSeries c fun p ↦ p.1) =
        Ideal.Quotient.mk (bivarIdeal K M c) (MvPolynomial.X 0)
      rw [bivarSeries_fst]; dsimp only [bivarEvalHom]; exact powerSeriesTruncHom_X _ _ _ _
    · change bivarEvalHom K M c (bivarSeries c fun p ↦ p.2) =
        Ideal.Quotient.mk (bivarIdeal K M c) (MvPolynomial.X 1)
      rw [bivarSeries_snd]; dsimp only [bivarEvalHom]
      rw [powerSeriesTruncHom_C, map_add, powerSeriesTruncHom_C, powerSeriesTruncHom_X]
      simp only [RingHom.comp_apply, map_sub]; ring

private theorem bivarEvalHom_bivarSeries_isUnit (K M : ℕ) {c : ℂ} {u : ℂ × ℂ → ℂ}
    (hu : AnalyticAt ℂ u (0, c)) (hu0 : u (0, c) ≠ 0) :
    IsUnit (bivarEvalHom K M c (bivarSeries c u)) := by
  have hmul : (fun p ↦ u p * (u p)⁻¹) =ᶠ[𝓝 (0, c)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [hu.continuousAt.eventually_ne hu0] with p hp; exact mul_inv_cancel₀ hp
  have hprod : bivarSeries c (fun p ↦ u p * (u p)⁻¹) =
      bivarSeries c u * bivarSeries c (fun p ↦ (u p)⁻¹) :=
    bivarSeries_mul hu (hu.inv hu0)
  refine isUnit_iff_exists_inv.2 ⟨bivarEvalHom K M c (bivarSeries c fun p ↦ (u p)⁻¹), ?_⟩
  rw [← map_mul, ← hprod, bivarSeries_congr hmul, bivarSeries_const, map_one, map_one, map_one]

private theorem bivarEvalHom_bivarSeries_of_fst (K M : ℕ) (c : ℂ) (φ : ℂ → ℂ) :
    bivarEvalHom K M c (bivarSeries c fun p ↦ φ p.1) =
      Ideal.Quotient.mk (bivarIdeal K M c)
        (∑ i ∈ Finset.range K, MvPolynomial.C (PowerSeries.coeff i (taylorSeriesAt φ 0)) *
          MvPolynomial.X 0 ^ i) := by
  rw [bivarSeries_of_fst, map_sum]; dsimp only [bivarEvalHom]
  change ∑ i ∈ Finset.range K, powerSeriesTruncHom _ _ M _
      (PowerSeries.coeff i ((taylorSeriesAt φ 0).map PowerSeries.C)) *
      (Ideal.Quotient.mk (bivarIdeal K M c) (MvPolynomial.X 0)) ^ i = _
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [PowerSeries.coeff_map, powerSeriesTruncHom_C]; simp only [RingHom.comp_apply, map_mul,
    map_pow]

end PowerSeriesAndTaylor

/-! ### 4. Core DVR + CRT Multiplicity Bridge -/

section CoreBridge

private theorem pow_maximalIdeal_le_of_length_eq {R : Type*} [CommRing R] [IsLocalRing R]
    {I : Ideal R} {m : ℕ} (hlen : Module.length R (R ⧸ I) = (m : ℕ∞)) :
    (IsLocalRing.maximalIdeal R) ^ (m + 1) ≤ I := by
  let 𝔪 := IsLocalRing.maximalIdeal R
  have hfin := Module.length_ne_top_iff.1 (hlen ▸ ENat.natCast_ne_top m)
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).1
  have := (isFiniteLength_iff_isNoetherian_isArtinian.1 hfin).2
  let M : ℕ → Submodule R (R ⧸ I) := fun k ↦ (𝔪 ^ k) • ⊤
  have hdec : ∀ k, M (k + 1) ≤ M k := fun k ↦ by
    change (𝔪 ^ (k + 1)) • ⊤ ≤ M k; rw [pow_succ', mul_smul]; exact Submodule.smul_le_right
  have hM_bot : M (m + 1) = ⊥ := by
    by_contra hne
    have hstrict : ∀ k < m + 1, M (k + 1) < M k := fun k hk ↦
      lt_of_le_of_ne (hdec k) fun heq ↦ hne <| by
        have hk_bot : M k = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson 𝔪 (M k)
          (IsNoetherian.noetherian _) (by
            have : 𝔪 • M k = M (k + 1) := by dsimp [M]; rw [pow_succ', mul_smul]
            rw [this, heq]) ((IsLocalRing.ringJacobson_eq_maximalIdeal R).symm ▸ le_rfl)
        have hmono : ∀ a b, a ≤ b → M b ≤ M a := fun a b hab ↦ by
          induction hab with | refl => exact le_rfl | step _ ih => exact (hdec _).trans ih
        exact le_bot_iff.1 ((hmono k (m + 1) hk.le).trans hk_bot.le)
    have hht : ∀ j ≤ m + 1, (j : ℕ∞) ≤ Order.height (M (m + 1 - j)) := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hsub : m + 1 - (j + 1) + 1 = m + 1 - j := by omega
        exact Order.add_one_le_of_lt ((ih (by omega)).trans_lt
          (Submodule.height_strictMono (hsub ▸ hstrict (m + 1 - (j + 1)) (by omega))))
    have hle : ((m + 1 : ℕ) : ℕ∞) ≤ Module.length R (R ⧸ I) := by
      rw [Module.length_eq_height]; exact (hht (m + 1) le_rfl).trans (Order.height_mono le_top)
    rw [hlen, Nat.cast_le] at hle; omega
  intro x hx; rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hmem : x • (1 : R ⧸ I) ∈ M (m + 1) := Submodule.smul_mem_smul hx Submodule.mem_top
  rwa [hM_bot, Submodule.mem_bot, Algebra.smul_def, mul_one] at hmem

private theorem iInf_sup_span_eq_of_prod_mem {R ι : Type*} [CommRing R]
    (I : Ideal R) (S : Finset ι) (f : ι → R)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → IsCoprime (f i) (f j))
    (hprod : (∏ i ∈ S, f i) ∈ I) :
    (⨅ i : S, (I ⊔ Ideal.span ({f i.val} : Set R))) = I := by
  classical
  have hinf : S.inf (fun i ↦ I ⊔ Ideal.span ({f i} : Set R)) = I := by
    induction S using Finset.induction_on generalizing I with
    | empty =>
      rw [Ideal.eq_top_of_isUnit_mem I (by simpa using hprod) isUnit_one]; simp
    | @insert a s ha ih =>
      let A := f a; let B := ∏ b ∈ s, f b
      have hAB_mem : A * B ∈ I := by simpa [A, B, Finset.prod_insert ha] using hprod
      have hAB_cop : IsCoprime A B := IsCoprime.prod_right fun b hb ↦
        hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) fun h ↦ ha (h ▸ hb)
      have hpair : (I ⊔ Ideal.span ({A} : Set R)) ⊓ (I ⊔ Ideal.span ({B} : Set R)) = I := by
        refine le_antisymm (fun x hx ↦ ?_) (le_inf le_sup_left le_sup_left)
        obtain ⟨i₁, hi₁, _, hy₁, hx₁⟩ := Submodule.mem_sup.1 hx.1
        obtain ⟨i₂, hi₂, _, hy₂, hx₂⟩ := Submodule.mem_sup.1 hx.2
        obtain ⟨r₁, rfl⟩ := Ideal.mem_span_singleton.1 hy₁
        obtain ⟨r₂, rfl⟩ := Ideal.mem_span_singleton.1 hy₂
        obtain ⟨u, v, huv⟩ := hAB_cop
        have hdec : x = i₂ * (u * A) + i₁ * (v * B) + (r₂ * u + r₁ * v) * (A * B) := by
          calc x = x * (u * A + v * B) := by rw [huv, mul_one]
            _ = (i₂ + B * r₂) * (u * A) + (i₁ + A * r₁) * (v * B) := by
              linear_combination -(u * A) * hx₂ - (v * B) * hx₁
            _ = _ := by ring
        rw [hdec]
        exact I.add_mem (I.add_mem (I.mul_mem_right _ hi₂) (I.mul_mem_right _ hi₁))
          (I.mul_mem_left _ hAB_mem)
      have hsub : s.inf (fun j ↦ I ⊔ Ideal.span ({f j} : Set R)) =
          I ⊔ Ideal.span ({B} : Set R) := by
        rw [← ih (I ⊔ Ideal.span ({B} : Set R))
          (fun i hi j hj hij ↦
            hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
          (Ideal.mem_sup_right (Ideal.subset_span rfl))]
        refine Finset.inf_congr rfl fun j hj ↦ ?_
        rw [sup_assoc, sup_eq_right.2
          (Ideal.span_singleton_le_span_singleton.2 (Finset.dvd_prod_of_mem f hj))]
      rw [Finset.inf_insert, hsub, hpair]
  have hle1 : (⨅ i : S, (I ⊔ Ideal.span ({f i.val} : Set R))) ≤
      S.inf (fun i ↦ I ⊔ Ideal.span ({f i} : Set R)) :=
    Finset.le_inf fun i hi ↦ iInf_le (fun j : S ↦ I ⊔ Ideal.span ({f j.val} : Set R)) ⟨i, hi⟩
  have hle2 : S.inf (fun i ↦ I ⊔ Ideal.span ({f i} : Set R)) ≤
      ⨅ i : S, (I ⊔ Ideal.span ({f i.val} : Set R)) :=
    le_iInf fun i ↦ Finset.inf_le (f := fun j ↦ I ⊔ Ideal.span ({f j} : Set R)) i.property
  exact le_antisymm (hle1.trans hinf.le) (hinf.ge.trans hle2)

private theorem length_pi_finset {ι : Type*} (S : Finset ι)
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)] :
    Module.length ℂ (∀ i : S, M i.val) = ∑ i ∈ S, Module.length ℂ (M i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Module.length_eq_zero]
  | @insert a s ha ih =>
    let e : (∀ i : (insert a s : Finset ι), M i.val) ≃ₗ[ℂ] (M a × ∀ j : s, M j.val) :=
      { toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
          fun j ↦ f ⟨j.val, Finset.mem_insert_of_mem j.property⟩),
        invFun := fun p i ↦ if h : i.val = a then cast (congrArg M h.symm) p.1 else
          p.2 ⟨i.val, (Finset.mem_insert.1 i.property).resolve_left h⟩,
        left_inv := fun f ↦ _root_.funext fun ⟨i, hi⟩ ↦ by
          by_cases h : i = a
          · subst h; simp
          · simp [h],
        right_inv := fun ⟨_, _⟩ ↦ Prod.ext (by simp) (_root_.funext fun ⟨j, hj⟩ ↦ by
          have hne : j ≠ a := fun h ↦ ha (h ▸ hj); simp [hne]),
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    rw [LinearEquiv.length_eq e, Module.length_prod, ih, Finset.sum_insert ha]

private noncomputable def truncSeries (K : ℕ) (s : PowerSeries ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ i ∈ Finset.range K, MvPolynomial.C (PowerSeries.coeff i s) * MvPolynomial.X 0 ^ i

private noncomputable def truncPoly (K : ℕ) (P : Polynomial (PowerSeries ℂ)) :
    MvPolynomial (Fin 2) ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1), truncSeries K (P.coeff k) * MvPolynomial.X 1 ^ k

private theorem length_powerSeries_quotient_eq_mvPoly_trunc (K : ℕ)
    (P Q : Polynomial (PowerSeries ℂ))
    (hXK : Polynomial.C (PowerSeries.X ^ K) ∈
      Ideal.span ({P, Q} : Set (Polynomial (PowerSeries ℂ)))) :
    Module.length ℂ (Polynomial (PowerSeries ℂ) ⧸
        Ideal.span ({P, Q} : Set (Polynomial (PowerSeries ℂ)))) =
      Module.length ℂ (MvPolynomial (Fin 2) ℂ ⧸
        Ideal.span ({MvPolynomial.X 0 ^ K, truncPoly K P, truncPoly K Q} :
          Set (MvPolynomial (Fin 2) ℂ))) := by
  let I_ps : Ideal (Polynomial (PowerSeries ℂ)) := Ideal.span ({P, Q} : Set _)
  let I_mv : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span ({MvPolynomial.X 0 ^ K, truncPoly K P, truncPoly K Q} : Set _)
  let mk_ps := Ideal.Quotient.mk I_ps; let mk_mv := Ideal.Quotient.mk I_mv
  have hx0 : (mk_mv (MvPolynomial.X 0)) ^ K = 0 := by
    rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
  let ψ := powerSeriesTruncHom (mk_mv.comp MvPolynomial.C) (mk_mv (MvPolynomial.X 0)) K hx0
  let Φ : Polynomial (PowerSeries ℂ) →+* MvPolynomial (Fin 2) ℂ ⧸ I_mv :=
    Polynomial.eval₂RingHom ψ (mk_mv (MvPolynomial.X 1))
  have hΦ_trunc (F : Polynomial (PowerSeries ℂ)) : Φ F = mk_mv (truncPoly K F) := by
    conv_lhs => rw [Polynomial.as_sum_range_C_mul_X_pow F]
    simp only [Φ, truncPoly, map_sum, map_mul, map_pow, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, Polynomial.eval₂_X]
    refine Finset.sum_congr rfl fun k _ ↦ by
      congr 1; simp [ψ, powerSeriesTruncHom, truncSeries, map_sum, map_mul, map_pow]
  have hΦ_ker : ∀ F ∈ I_ps, Φ F = 0 := fun F hF ↦ RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
    rintro x (rfl | rfl) <;>
      exact RingHom.mem_ker.2 (by
        rw [hΦ_trunc, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)))) hF
  let Φ_bar := Ideal.Quotient.lift I_ps Φ hΦ_ker
  let ι_mv : MvPolynomial (Fin 2) ℂ →+* Polynomial (PowerSeries ℂ) := MvPolynomial.eval₂Hom
    (Polynomial.C.comp PowerSeries.C) ![Polynomial.C PowerSeries.X, Polynomial.X]
  let Ψ : MvPolynomial (Fin 2) ℂ →+* Polynomial (PowerSeries ℂ) ⧸ I_ps := mk_ps.comp ι_mv
  have hι_truncSeries (s : PowerSeries ℂ) :
      mk_ps (ι_mv (truncSeries K s)) = mk_ps (Polynomial.C s) := by
    rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem]
    have hdvd : PowerSeries.X ^ K ∣
        (∑ i ∈ Finset.range K, PowerSeries.C (PowerSeries.coeff i s) * PowerSeries.X ^ i) - s := by
      rw [PowerSeries.X_pow_dvd_iff]; intro m hm; rw [map_sub, map_sum]
      have hsum : ∑ i ∈ Finset.range K,
          PowerSeries.coeff m (PowerSeries.C (PowerSeries.coeff i s) * PowerSeries.X ^ i) =
          PowerSeries.coeff m s := by
        rw [Finset.sum_eq_single m]
        · simp
        · intro i _ hi; simp [Ne.symm hi]
        · intro h; exact absurd (Finset.mem_range.2 hm) h
      rw [hsum, sub_self]
    obtain ⟨t, ht⟩ := hdvd
    have hval : ι_mv (truncSeries K s) = Polynomial.C (∑ i ∈ Finset.range K,
        PowerSeries.C (PowerSeries.coeff i s) * PowerSeries.X ^ i) := by
      simp [ι_mv, truncSeries, map_sum, map_mul, map_pow]
    rw [hval, ← map_sub, ht, map_mul]; exact I_ps.mul_mem_right _ hXK
  have hΨ_trunc (F : Polynomial (PowerSeries ℂ)) : Ψ (truncPoly K F) = mk_ps F := by
    conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow F]
    simp only [Ψ, truncPoly, RingHom.comp_apply, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun k _ ↦ by rw [hι_truncSeries]; simp [ι_mv]
  have hΨ_ker : ∀ H ∈ I_mv, Ψ H = 0 := fun H hH ↦ RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
    rintro x (rfl | rfl | rfl)
    · exact RingHom.mem_ker.2 (by
        have h0 : ι_mv (MvPolynomial.X 0 ^ K) = Polynomial.C (PowerSeries.X ^ K) := by
          rw [RingHom.map_pow ι_mv, show ι_mv (MvPolynomial.X 0) = Polynomial.C PowerSeries.X by
            simp [ι_mv], ← RingHom.map_pow Polynomial.C]
        rw [show Ψ (MvPolynomial.X 0 ^ K) = Ideal.Quotient.mk I_ps (ι_mv (MvPolynomial.X 0 ^ K))
          from rfl, h0]
        exact (Ideal.Quotient.eq_zero_iff_mem (I := I_ps)).2 hXK)
    · exact RingHom.mem_ker.2 ((hΨ_trunc P).trans
        ((Ideal.Quotient.eq_zero_iff_mem (I := I_ps)).2 (Ideal.subset_span (Set.mem_insert P _))))
    · exact RingHom.mem_ker.2 ((hΨ_trunc Q).trans
        ((Ideal.Quotient.eq_zero_iff_mem (I := I_ps)).2
          (Ideal.subset_span (Set.mem_insert_of_mem P (Set.mem_singleton Q))))))) hH
  let Ψ_bar := Ideal.Quotient.lift I_mv Ψ hΨ_ker
  have hΦΨ : ∀ y, Φ_bar (Ψ_bar y) = y := fun y ↦ by
    obtain ⟨H, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction H using MvPolynomial.induction_on with
    | C a =>
      change Φ (ι_mv (MvPolynomial.C a)) = mk_mv (MvPolynomial.C a)
      simp [Φ, ι_mv, ψ, powerSeriesTruncHom_C]
    | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
    | mul_X p j hp =>
      rw [map_mul, map_mul, map_mul, hp]; congr 1
      fin_cases j
      · change Φ (ι_mv (MvPolynomial.X 0)) = mk_mv (MvPolynomial.X 0)
        simp [Φ, ι_mv, ψ, powerSeriesTruncHom_X]
      · change Φ (ι_mv (MvPolynomial.X 1)) = mk_mv (MvPolynomial.X 1)
        simp [Φ, ι_mv]
  have hΨΦ : ∀ x, Ψ_bar (Φ_bar x) = x := fun x ↦ by
    obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ψ_bar (Φ F) = mk_ps F; rw [hΦ_trunc]; exact hΨ_trunc F
  let e : (Polynomial (PowerSeries ℂ) ⧸ I_ps) ≃ₗ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ I_mv) :=
    { toFun := Φ_bar, invFun := Ψ_bar, left_inv := hΨΦ, right_inv := hΦΨ,
      map_add' := map_add Φ_bar,
      map_smul' := fun c x ↦ by
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hL : c • Ideal.Quotient.mk I_ps F =
            Ideal.Quotient.mk I_ps (Polynomial.C (PowerSeries.C c) * F) := by
          change Ideal.Quotient.mk I_ps (c • F) = _
          rw [Algebra.smul_def]; rfl
        rw [hL]
        change Φ (Polynomial.C (PowerSeries.C c) * F) = c • Φ F
        rw [map_mul, show Φ (Polynomial.C (PowerSeries.C c)) = mk_mv (MvPolynomial.C c) by
          simp [Φ, ψ, powerSeriesTruncHom_C]]
        obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (Φ F)
        rw [← hp, ← map_mul, ← MvPolynomial.smul_eq_C_mul]; rfl }
  exact LinearEquiv.length_eq e

private theorem monicOfCoeff_coeff_analyticAt {a : ℕ} {c : Fin a → ℂ → ℂ} {t₀ : ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c i) t₀) (k : ℕ) :
    AnalyticAt ℂ (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff k) 0 := by
  by_cases hk : k < a
  · rw [show (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff k) =
      fun s ↦ c ⟨k, hk⟩ (t₀ + s) from _root_.funext fun s ↦
        TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨k, hk⟩]
    exact (hc ⟨k, hk⟩).comp_of_eq (analyticAt_const.add analyticAt_id) (by simp)
  · rcases eq_or_lt_of_le (not_lt.1 hk) with rfl | hgt
    · rw [show (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff a) =
        fun _ ↦ 1 from _root_.funext fun s ↦ TauCeti.Polynomial.coeff_monicOfCoeff_self _]
      exact analyticAt_const
    · rw [show (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff k) =
        fun _ ↦ 0 from _root_.funext fun s ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
          ((TauCeti.Polynomial.natDegree_monicOfCoeff (R := ℂ) _).symm ▸ hgt)]
      exact analyticAt_const

private theorem monicOfCoeff_coeff_taylorSeriesAt {a : ℕ} (c : Fin a → ℂ → ℂ) (t₀ : ℂ) (k : ℕ) :
    taylorSeriesAt (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff k) 0 =
      (TauCeti.Polynomial.monicOfCoeff fun i ↦ taylorSeriesAt (fun s ↦ c i (t₀ +
        s)) 0).coeff k := by
  by_cases hk : k < a
  · rw [show (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff k) =
      fun s ↦ c ⟨k, hk⟩ (t₀ + s) from _root_.funext fun s ↦
        TauCeti.Polynomial.coeff_monicOfCoeff _ ⟨k, hk⟩]
    exact (TauCeti.Polynomial.coeff_monicOfCoeff
      (fun i ↦ taylorSeriesAt (fun s ↦ c i (t₀ + s)) 0) ⟨k, hk⟩).symm
  · rcases eq_or_lt_of_le (not_lt.1 hk) with rfl | hgt
    · rw [show (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff a) =
        fun _ ↦ 1 from _root_.funext fun s ↦ TauCeti.Polynomial.coeff_monicOfCoeff_self _,
        taylorSeriesAt_const, map_one]
      exact (TauCeti.Polynomial.coeff_monicOfCoeff_self (R := PowerSeries ℂ) _).symm
    · rw [show (fun s ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c i (t₀ + s)).coeff k) =
        fun _ ↦ 0 from _root_.funext fun s ↦ Polynomial.coeff_eq_zero_of_natDegree_lt
          ((TauCeti.Polynomial.natDegree_monicOfCoeff (R := ℂ) _).symm ▸ hgt),
        taylorSeriesAt_const, map_zero]
      exact (Polynomial.coeff_eq_zero_of_natDegree_lt
        ((TauCeti.Polynomial.natDegree_monicOfCoeff (R := PowerSeries ℂ) _).symm ▸ hgt)).symm

private theorem bivarEvalHom_weierstrass {a : ℕ} {c_fn : Fin a → ℂ → ℂ} {t₀ c : ℂ}
    (hc : ∀ i, AnalyticAt ℂ (c_fn i) t₀) (K M : ℕ) :
    bivarEvalHom K M c (bivarSeries c fun p ↦
        (TauCeti.Polynomial.monicOfCoeff fun i ↦ c_fn i (t₀ + p.1)).eval p.2) =
      Ideal.Quotient.mk (bivarIdeal K M c)
        (truncPoly K (TauCeti.Polynomial.monicOfCoeff fun i ↦
          taylorSeriesAt (fun s ↦ c_fn i (t₀ + s)) 0)) := by
  let P_s (s : ℂ) : ℂ[X] := TauCeti.Polynomial.monicOfCoeff fun i ↦ c_fn i (t₀ + s)
  have hfn : (fun p : ℂ × ℂ ↦ (P_s p.1).eval p.2) =
      fun p ↦ ∑ k ∈ Finset.range (a + 1), (P_s p.1).coeff k * p.2 ^ k :=
    _root_.funext fun p ↦ Polynomial.eval_eq_sum_range' (p := P_s p.1) (n := a + 1) (by
      rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact Nat.lt_succ_self a) p.2
  have hterm_an (k : ℕ) : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (P_s p.1).coeff k * p.2 ^ k) (0, c) :=
    ((monicOfCoeff_coeff_analyticAt hc k).comp_of_eq analyticAt_fst rfl).fun_mul
      (analyticAt_snd.pow k)
  have hsum_bs (S : Finset ℕ) :
      bivarSeries c (fun p : ℂ × ℂ ↦ ∑ k ∈ S, (P_s p.1).coeff k * p.2 ^ k) =
        ∑ k ∈ S, bivarSeries c (fun p ↦ (P_s p.1).coeff k * p.2 ^ k) := by
    induction S using Finset.induction_on with
    | empty => simp [bivarSeries_const]
    | @insert k S hk ih =>
      simp only [Finset.sum_insert hk]
      rw [bivarSeries_add (hterm_an k) (Finset.analyticAt_fun_sum S fun j _ ↦ hterm_an j), ih]
  rw [hfn, hsum_bs, map_sum, truncPoly, TauCeti.Polynomial.natDegree_monicOfCoeff, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : bivarSeries c (fun p : ℂ × ℂ ↦ (P_s p.1).coeff k * p.2 ^ k) =
      bivarSeries c (fun p ↦ (P_s p.1).coeff k) * bivarSeries c (fun p ↦ p.2 ^ k) :=
    bivarSeries_mul ((monicOfCoeff_coeff_analyticAt hc k).comp_of_eq analyticAt_fst rfl)
      (analyticAt_snd.pow k)
  rw [hmul, map_mul, bivarEvalHom_bivarSeries_of_fst K M c (fun s ↦ (P_s s).coeff k),
    ← monicOfCoeff_coeff_taylorSeriesAt c_fn t₀ k]
  have hpow : bivarEvalHom K M c (bivarSeries c fun p : ℂ × ℂ ↦ p.2 ^ k) =
      Ideal.Quotient.mk (bivarIdeal K M c) (MvPolynomial.X 1 ^ k) := by
    rw [show (fun p : ℂ × ℂ ↦ p.2 ^ k) =
      fun p ↦ MvPolynomial.eval ![p.1, p.2] (MvPolynomial.X 1 ^ k)
      from _root_.funext fun p ↦ by simp]
    exact bivarEvalHom_bivarSeries_mvPolynomial K M c (MvPolynomial.X 1 ^ k)
  rw [hpow, map_mul]; rfl

private theorem length_bivar_quotient_le_and_eq {F' G' : MvPolynomial (Fin 2) ℂ} (c : ℂ)
    (K M : ℕ) :
    let I_c : Ideal (MvPolynomial (Fin 2) ℂ) :=
      Ideal.span ({MvPolynomial.X 0 ^ K, (MvPolynomial.X 1 - MvPolynomial.C c) ^ M, F', G'} :
        Set (MvPolynomial (Fin 2) ℂ))
    (Module.length ℂ (MvPolynomial (Fin 2) ℂ ⧸ I_c) ≤ complexIntersectionMult ![F', G'] ![0, c]) ∧
      (∀ m : ℕ, complexIntersectionMult ![F', G'] ![0, c] = (m : ℕ∞) →
        m + 1 ≤ K → m + 1 ≤ M →
        Module.length ℂ (MvPolynomial (Fin 2) ℂ ⧸ I_c) = (m : ℕ∞)) := by
  dsimp only
  let I_c : Ideal (MvPolynomial (Fin 2) ℂ) :=
    Ideal.span ({MvPolynomial.X 0 ^ K, (MvPolynomial.X 1 - MvPolynomial.C c) ^ M, F', G'} : Set _)
  let Rloc := Localization.AtPrime (maximalIdealAt (![0, c] : Fin 2 → ℂ))
  let φ := algebraMap (MvPolynomial (Fin 2) ℂ) Rloc
  let I_loc : Ideal Rloc := Ideal.span (Set.range fun i : Fin 2 ↦ φ (![F', G'] i))
  have hbiv_le : bivarIdeal K M c ≤ I_c := Ideal.span_le.2 (by
    rintro x (rfl | rfl) <;> exact Ideal.subset_span (by simp))
  have hunit_s : ∀ s : (maximalIdealAt (![0, c] : Fin 2 → ℂ)).primeCompl,
      IsUnit (Ideal.Quotient.mk I_c s.val) := fun s ↦ by
    have hs0 : MvPolynomial.eval ![0, c] s.val ≠ 0 := by
      have hs := s.property; rwa [Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff] at hs
    have hsan : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ MvPolynomial.eval ![p.1, p.2] s.val) (0, c) := by
      have hcoord : ∀ i : Fin 2, AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (![p.1, p.2] : Fin 2 →
        ℂ) i) (0, c) :=
        fun i ↦ by fin_cases i; exacts [analyticAt_fst, analyticAt_snd]
      exact (show (fun p : ℂ × ℂ ↦ MvPolynomial.eval ![p.1, p.2] s.val) =
        fun p ↦ MvPolynomial.aeval ![p.1,
          p.2] s.val from rfl) ▸ AnalyticAt.aeval_mvPolynomial hcoord s.val
    have hu_biv : IsUnit (Ideal.Quotient.mk (bivarIdeal K M c) s.val) := by
      rw [← bivarEvalHom_bivarSeries_mvPolynomial K M c s.val]
      exact bivarEvalHom_bivarSeries_isUnit K M hsan hs0
    simpa [Ideal.Quotient.factor_mk] using hu_biv.map (Ideal.Quotient.factor hbiv_le)
  let α_loc : Rloc →+* (MvPolynomial (Fin 2) ℂ ⧸ I_c) := IsLocalization.lift hunit_s
  have hα_ker : ∀ a ∈ I_loc, α_loc a = 0 := fun a ha ↦ RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]; change α_loc (φ (![F', G'] i)) = 0
    rw [IsLocalization.lift_eq, Ideal.Quotient.eq_zero_iff_mem]
    fin_cases i <;> exact Ideal.subset_span (by simp))) ha
  let α_bar := Ideal.Quotient.lift I_loc α_loc hα_ker
  have hα_surj : Function.Surjective α_bar := fun y ↦ by
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk I_loc (φ p), IsLocalization.lift_eq _ p⟩
  have hα_smul : ∀ (z : ℂ) (x : Rloc ⧸ I_loc), α_bar (z • x) = z • α_bar x := fun z x ↦ by
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hL : z • Ideal.Quotient.mk I_loc r =
      Ideal.Quotient.mk I_loc (algebraMap ℂ Rloc z * r) := by
      change Ideal.Quotient.mk I_loc (z • r) = _; rw [Algebra.smul_def]
    rw [hL]
    change α_loc (algebraMap ℂ Rloc z * r) = z • α_loc r
    rw [map_mul, IsScalarTower.algebraMap_apply ℂ (MvPolynomial (Fin 2) ℂ) Rloc,
      IsLocalization.lift_eq]
    obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (α_loc r)
    rw [← hp, ← map_mul, ← Algebra.smul_def]; rfl
  let α_lin : (Rloc ⧸ I_loc) →ₗ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ I_c) :=
    { toFun := α_bar, map_add' := map_add α_bar, map_smul' := hα_smul }
  constructor
  · by_cases htop : complexIntersectionMult ![F', G'] ![0, c] = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.1 htop; rw [← hm]
      rw [← length_complex_eq_length_localization ![0, c]
        (by rw [← complexIntersectionMult_def]; exact hm.symm)]
      exact Module.length_le_of_surjective α_lin hα_surj
  · intro m hm hKm hMm
    have hlenR : Module.length Rloc (Rloc ⧸ I_loc) = (m : ℕ∞) := by
      rw [← complexIntersectionMult_def]; exact hm
    have hlenC := length_complex_eq_length_localization ![0, c] hlenR
    have h𝔪_le := pow_maximalIdeal_le_of_length_eq hlenR
    have hpow_mem (p : MvPolynomial (Fin 2) ℂ) (hp : MvPolynomial.eval ![0, c] p = 0)
        (k : ℕ) (hk : m + 1 ≤ k) : φ (p ^ k) ∈ I_loc := by
      have hmax : φ p ∈ IsLocalRing.maximalIdeal Rloc := by
        rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
          IsLocalization.AtPrime.isUnit_to_map_iff Rloc (maximalIdealAt ![0, c]) p,
          Ideal.mem_primeCompl_iff, mem_maximalIdealAt_iff, not_not]; exact hp
      rw [show p ^ k = p ^ (m + 1) * p ^ (k - (m + 1)) by rw [← pow_add, Nat.add_sub_of_le hk],
        map_mul, map_pow]
      exact I_loc.mul_mem_right _ (h𝔪_le (Ideal.pow_mem_pow hmax (m + 1)))
    let β₀ : MvPolynomial (Fin 2) ℂ →+* (Rloc ⧸ I_loc) := (Ideal.Quotient.mk I_loc).comp φ
    have hβ_ker : ∀ p ∈ I_c, β₀ p = 0 := fun p hp ↦ RingHom.mem_ker.1 <| (Ideal.span_le.2 (by
      rintro x (rfl | rfl | rfl | rfl)
      · exact RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2
          (hpow_mem (MvPolynomial.X 0) (by simp) K hKm))
      · exact RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2
          (hpow_mem (MvPolynomial.X 1 - MvPolynomial.C c) (by simp) M hMm))
      · exact RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨0, rfl⟩))
      · exact RingHom.mem_ker.2 (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span ⟨1, rfl⟩)))) hp
    let β_bar := Ideal.Quotient.lift I_c β₀ hβ_ker
    have hαβ : ∀ y, α_bar (β_bar y) = y := fun y ↦ by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y; exact IsLocalization.lift_eq _ p
    have hβα_phi (p : MvPolynomial (Fin 2) ℂ) :
        β_bar (α_bar (Ideal.Quotient.mk I_loc (φ p))) = Ideal.Quotient.mk I_loc (φ p) := by
      have h1 : α_bar (Ideal.Quotient.mk I_loc (φ p)) = Ideal.Quotient.mk I_c p :=
        IsLocalization.lift_eq _ p
      rw [h1]; rfl
    have hβα : ∀ x, β_bar (α_bar x) = x := fun x ↦ by
      obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine Localization.induction_on r fun ⟨p, s⟩ ↦ ?_
      apply ((IsLocalization.map_units Rloc s).map (Ideal.Quotient.mk I_loc)).mul_left_cancel
      have hmk : φ s.val * Localization.mk p s = φ p := by
        rw [Localization.mk_eq_mk']; exact IsLocalization.mk'_spec' Rloc p s
      conv_lhs =>
        rw [← hβα_phi s.val, ← map_mul β_bar, ← map_mul α_bar,
          ← map_mul (Ideal.Quotient.mk I_loc), hmk]
      rw [← map_mul (Ideal.Quotient.mk I_loc), hmk]; exact hβα_phi p
    let e : (Rloc ⧸ I_loc) ≃ₗ[ℂ] (MvPolynomial (Fin 2) ℂ ⧸ I_c) :=
      { toFun := α_bar, invFun := β_bar, left_inv := hβα, right_inv := hαβ,
        map_add' := map_add α_bar, map_smul' := hα_smul }
    exact (LinearEquiv.length_eq e).symm.trans hlenC

/-- **Weierstrass resultant-order to intersection-multiplicity bridge**: for two bivariate complex
polynomials `F, G ∈ ℂ[y₀, y₁]` locally factored near `(t₀, c)` as monic Weierstrass polynomials
`P(t; y₁), Q(t; y₁)` times holomorphic units, if the resultant `t ↦ Res(P(t), Q(t))` has finite
analytic vanishing order `r` at `t₀`, then `r` is bounded above by the sum of local complex
intersection multiplicities of `(F, G)` at `(t₀, c)` over common roots `c` of `(P(t₀), Q(t₀))`,
and equals the multiplicity at `(t₀, 0)` when `0` is the unique root of `P(t₀)`. -/
theorem analyticOrderAt_resultant_bridge {F G : MvPolynomial (Fin 2) ℂ} {t₀ : ℂ}
    {a b : ℕ} {c₁ : Fin a → ℂ → ℂ} {c₂ : Fin b → ℂ → ℂ}
    (hc₁ : ∀ i, AnalyticAt ℂ (c₁ i) t₀) (hc₂ : ∀ j, AnalyticAt ℂ (c₂ j) t₀)
    (hu : ∀ c ∈ (TauCeti.Polynomial.monicOfCoeff fun i ↦ c₁ i t₀).roots.toFinset,
      ∃ u₁ u₂ : ℂ × ℂ → ℂ, AnalyticAt ℂ u₁ (t₀, c) ∧ u₁ (t₀, c) ≠ 0 ∧
        AnalyticAt ℂ u₂ (t₀, c) ∧ u₂ (t₀, c) ≠ 0 ∧
        (∀ᶠ p in 𝓝 (t₀, c), MvPolynomial.eval ![p.1, p.2] F =
          (TauCeti.Polynomial.monicOfCoeff fun i ↦ c₁ i p.1).eval p.2 * u₁ p) ∧
        (∀ᶠ p in 𝓝 (t₀, c), MvPolynomial.eval ![p.1, p.2] G =
          (TauCeti.Polynomial.monicOfCoeff fun j ↦ c₂ j p.1).eval p.2 * u₂ p))
    {r : ℕ}
    (hord : analyticOrderAt (fun t ↦
      (TauCeti.Polynomial.monicOfCoeff fun i ↦ c₁ i t).resultant
        (TauCeti.Polynomial.monicOfCoeff fun j ↦ c₂ j t)) t₀ = (r : ℕ∞)) :
    let P₀ := TauCeti.Polynomial.monicOfCoeff fun i ↦ c₁ i t₀
    let Q₀ := TauCeti.Polynomial.monicOfCoeff fun j ↦ c₂ j t₀
    ((r : ℕ∞) ≤ ∑ c ∈ P₀.roots.toFinset with Q₀.eval c = 0,
        complexIntersectionMult ![F, G] ![t₀, c]) ∧
      (∀ m₀ : ℕ, 0 < a → (∀ c ∈ P₀.roots.toFinset, c = 0) →
        complexIntersectionMult ![F, G] ![t₀, 0] = (m₀ : ℕ∞) → r = m₀) := by
  classical
  dsimp only
  let P_t (t : ℂ) : ℂ[X] := TauCeti.Polynomial.monicOfCoeff fun i ↦ c₁ i t
  let Q_t (t : ℂ) : ℂ[X] := TauCeti.Polynomial.monicOfCoeff fun j ↦ c₂ j t
  by_cases ha0 : a = 0
  · subst ha0
    have hR1 : (fun t ↦ (P_t t).resultant (Q_t t)) = fun _ ↦ (1 : ℂ) := funext fun t ↦ by
      have hP1 : P_t t = 1 :=
        (Polynomial.Monic.natDegree_eq_zero (TauCeti.Polynomial.monic_monicOfCoeff _)).1
          (TauCeti.Polynomial.natDegree_monicOfCoeff _)
      have : (P_t t).resultant (Q_t t) = (Polynomial.C (1 : ℂ)).resultant (Q_t t) 0 b := by
        simp [hP1]
      rw [this, Polynomial.resultant_C_left]; simp
    have hr0 : r = 0 := Nat.cast_injective (hord.symm.trans (by
      change analyticOrderAt (fun t ↦ (P_t t).resultant (Q_t t)) t₀ = 0; rw [hR1]; simp))
    exact ⟨by simp [hr0], fun _ hpos _ _ ↦ absurd hpos (by omega)⟩
  by_cases hb0 : b = 0
  · subst hb0
    have hQ1 (t : ℂ) : Q_t t = 1 :=
      (Polynomial.Monic.natDegree_eq_zero (TauCeti.Polynomial.monic_monicOfCoeff _)).1
        (TauCeti.Polynomial.natDegree_monicOfCoeff _)
    have hR1 : (fun t ↦ (P_t t).resultant (Q_t t)) = fun _ ↦ (1 : ℂ) := funext fun t ↦ by
      have : (P_t t).resultant (Q_t t) = (P_t t).resultant (Polynomial.C (1 : ℂ)) a 0 := by
        simp [hQ1 t]
      rw [this, Polynomial.resultant_C_right]; simp
    have hr0 : r = 0 := Nat.cast_injective (hord.symm.trans (by
      change analyticOrderAt (fun t ↦ (P_t t).resultant (Q_t t)) t₀ = 0; rw [hR1]; simp))
    refine ⟨by simp [hr0], fun m₀ ha_pos hroots hm₀ ↦ ?_⟩
    have h0_mem : (0 : ℂ) ∈ (P_t t₀).roots.toFinset := by
      have hcard : (P_t t₀).roots.card = a := by
        rw [← TauCeti.Polynomial.natDegree_monicOfCoeff (fun i ↦ c₁ i t₀)]
        exact (IsAlgClosed.splits (P_t t₀)).natDegree_eq_card_roots.symm
      obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (hcard.symm ▸ ha_pos)
      have hc' := Multiset.mem_toFinset.2 hc; rwa [hroots c hc'] at hc'
    obtain ⟨_, u₂, _, _, _, hu₂0, _, hG_eq⟩ := hu 0 h0_mem
    have hG0 : MvPolynomial.eval ![t₀, 0] G ≠ 0 := by
      have h0 := hG_eq.self_of_nhds; dsimp only at h0
      change MvPolynomial.eval ![t₀, 0] G = (Q_t t₀).eval 0 * u₂ (t₀, 0) at h0
      rw [hQ1 t₀, Polynomial.eval_one, one_mul] at h0; exact h0.symm ▸ hu₂0
    have hm0 : m₀ = 0 := by_contra fun hne ↦ hG0 <| (complexIntersectionMult_pos_iff.1
      (by rw [hm₀]; exact_mod_cast Nat.pos_of_ne_zero hne)) 1
    rw [hr0, hm0]
  let F' : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C t₀, MvPolynomial.X 1] F
  let G' : MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C t₀, MvPolynomial.X 1] G
  have heval_shift (H : MvPolynomial (Fin 2) ℂ) (s y : ℂ) :
      MvPolynomial.eval ![s, y]
        (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C t₀, MvPolynomial.X 1] H) =
        MvPolynomial.eval ![t₀ + s, y] H := by
    change MvPolynomial.aeval ![s, y] _ = MvPolynomial.aeval ![t₀ + s, y] H
    rw [MvPolynomial.comp_aeval_apply]
    exact congrArg (fun u ↦ MvPolynomial.aeval u H)
      (funext fun j ↦ by fin_cases j <;> simp [add_comm])
  have hmult_shift (c : ℂ) :
      complexIntersectionMult ![F', G'] ![0, c] = complexIntersectionMult ![F, G] ![t₀, c] := by
    have htr := complexIntersectionMult_translate ![F, G] ![0, c] ![t₀, 0]
    have hvec : (![0, c] : Fin 2 → ℂ) + ![t₀, 0] = ![t₀, c] := by ext j; fin_cases j <;> simp
    have hsys : (fun i : Fin 2 ↦ MvPolynomial.aeval
        (fun j : Fin 2 ↦ MvPolynomial.X j + MvPolynomial.C ((![t₀, 0] : Fin 2 → ℂ) j))
        (![F, G] i)) = ![F', G'] := _root_.funext fun i ↦ by
      fin_cases i <;>
        exact congrArg (fun u ↦ MvPolynomial.aeval u _)
          (_root_.funext fun j ↦ by fin_cases j <;> simp)
    rw [hvec, hsys] at htr; exact htr
  let Phat : Polynomial (PowerSeries ℂ) :=
    TauCeti.Polynomial.monicOfCoeff fun i ↦ taylorSeriesAt (fun s ↦ c₁ i (t₀ + s)) 0
  let Qhat : Polynomial (PowerSeries ℂ) :=
    TauCeti.Polynomial.monicOfCoeff fun j ↦ taylorSeriesAt (fun s ↦ c₂ j (t₀ + s)) 0
  have hPhat_deg : Phat.natDegree = a := TauCeti.Polynomial.natDegree_monicOfCoeff _
  have hQhat_deg : Qhat.natDegree = b := TauCeti.Polynomial.natDegree_monicOfCoeff _
  let A_syl (s : ℂ) : Matrix (Fin (a + b)) (Fin (a + b)) ℂ :=
    (P_t (t₀ + s)).sylvester (Q_t (t₀ + s)) a b
  have hA_an (i j : Fin (a + b)) : AnalyticAt ℂ (fun s ↦ A_syl s i j) 0 := by
    simp only [A_syl, Polynomial.sylvester, Matrix.of_apply]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) j
    · by_cases h : (j₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₁ : ℕ) + b
      · simpa [h] using monicOfCoeff_coeff_analyticAt hc₂ ((i : ℕ) - (j₁ : ℕ))
      · simpa [h] using analyticAt_const
    · by_cases h : (j₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₁ : ℕ) + a
      · simpa [h] using monicOfCoeff_coeff_analyticAt hc₁ ((i : ℕ) - (j₁ : ℕ))
      · simpa [h] using analyticAt_const
  have hR_eq (s : ℂ) : (P_t (t₀ + s)).resultant (Q_t (t₀ + s)) = (A_syl s).det := by
    simp only [Polynomial.resultant, A_syl, P_t, Q_t]
    rw [TauCeti.Polynomial.natDegree_monicOfCoeff, TauCeti.Polynomial.natDegree_monicOfCoeff]
  have hR_an : AnalyticAt ℂ (fun s ↦ (P_t (t₀ + s)).resultant (Q_t (t₀ + s))) 0 := by
    simp_rw [hR_eq, Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦
      analyticAt_const.fun_mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ hA_an (σ i) i)
  have hts_res : taylorSeriesAt (fun s ↦ (P_t (t₀ + s)).resultant (Q_t (t₀ + s))) 0 =
      Phat.resultant Qhat := by
    simp_rw [hR_eq]; rw [taylorSeriesAt_det hA_an]
    change (Matrix.of fun i j ↦ taylorSeriesAt (fun s ↦ A_syl s i j) 0).det =
      (Phat.sylvester Qhat Phat.natDegree Qhat.natDegree).det
    rw [hPhat_deg, hQhat_deg]; congr 1; apply Matrix.ext; intro i j
    simp only [A_syl, Polynomial.sylvester, Matrix.of_apply]
    refine Fin.addCases (fun j₁ ↦ ?_) (fun j₁ ↦ ?_) j
    · by_cases h : (j₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₁ : ℕ) + b
      · simpa [h] using monicOfCoeff_coeff_taylorSeriesAt c₂ t₀ ((i : ℕ) - (j₁ : ℕ))
      · simp [h, taylorSeriesAt_const]
    · by_cases h : (j₁ : ℕ) ≤ (i : ℕ) ∧ (i : ℕ) ≤ (j₁ : ℕ) + a
      · simpa [h] using monicOfCoeff_coeff_taylorSeriesAt c₁ t₀ ((i : ℕ) - (j₁ : ℕ))
      · simp [h, taylorSeriesAt_const]
  have hres_ord : (Phat.resultant Qhat).order = (r : ℕ∞) := by
    have htr : AnalyticAt ℂ (fun s : ℂ ↦ t₀ + s) 0 := analyticAt_const.add analyticAt_id
    have htr' : deriv (fun s : ℂ ↦ t₀ + s) 0 ≠ 0 := by
      rw [deriv_const_add', deriv_id'']; exact one_ne_zero
    rw [← hts_res, taylorSeriesAt_order hR_an,
      show (fun s ↦ (P_t (t₀ + s)).resultant (Q_t (t₀ + s))) =
        (fun t ↦ (P_t t).resultant (Q_t t)) ∘ (fun s ↦ t₀ + s) from rfl,
      analyticOrderAt_comp_of_deriv_ne_zero htr htr', add_zero, hord]
  have hres_ne : Phat.resultant Qhat ≠ 0 := fun h0 ↦ by
    rw [h0, PowerSeries.order_zero] at hres_ord; exact ENat.natCast_ne_top r hres_ord.symm
  have hlen_ps : Module.length ℂ (Polynomial (PowerSeries ℂ) ⧸
      Ideal.span ({Phat, Qhat} : Set (Polynomial (PowerSeries ℂ)))) = (r : ℕ∞) :=
    length_complex_eq_length_powerSeries <| by
      rw [length_quotient_span_pair_eq_addVal_resultant (TauCeti.Polynomial.monic_monicOfCoeff _)
        (TauCeti.Polynomial.monic_monicOfCoeff _) hres_ne, addVal_powerSeries_eq_order, hres_ord]
  have hXr_mem : Polynomial.C (PowerSeries.X ^ r) ∈
      Ideal.span ({Phat, Qhat} : Set (Polynomial (PowerSeries ℂ))) := by
    obtain ⟨_, _, _, _, hpq⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant Phat Qhat
      (le_refl Phat.natDegree) (le_refl Qhat.natDegree) (Or.inl (hPhat_deg ▸ ha0))
    have hres_mem : Polynomial.C (Phat.resultant Qhat) ∈
        Ideal.span ({Phat, Qhat} : Set (Polynomial (PowerSeries ℂ))) := by
      rw [← hpq]
      exact Ideal.add_mem _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert Phat _)))
        (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
    have hfac : PowerSeries.X ^ r * (Phat.resultant Qhat).divXPowOrder = Phat.resultant Qhat := by
      have htoNat : (Phat.resultant Qhat).order.toNat = r := by rw [hres_ord]; rfl
      rw [← htoNat]; exact PowerSeries.X_pow_order_mul_divXPowOrder
    obtain ⟨u_inv, hu_inv⟩ := (PowerSeries.isUnit_divided_by_X_pow_order hres_ne).exists_right_inv
    have hmul := Ideal.mul_mem_right (Polynomial.C u_inv) _ hres_mem
    rwa [← hfac, map_mul, mul_assoc, ← map_mul, hu_inv, map_one, mul_one] at hmul
  let S := (P_t t₀).roots.toFinset
  have hdecomp : ∀ (K M : ℕ), r ≤ K → K * a ≤ M →
      (r : ℕ∞) = ∑ c ∈ S, Module.length ℂ (MvPolynomial (Fin 2) ℂ ⧸
        Ideal.span ({MvPolynomial.X 0 ^ K, (MvPolynomial.X 1 - MvPolynomial.C c) ^ M, F', G'} :
          Set (MvPolynomial (Fin 2) ℂ))) := by
    intro K M hKr hMK
    by_cases hK0 : K = 0
    · subst hK0; obtain rfl : r = 0 := by omega
      symm; refine Finset.sum_eq_zero fun c _ ↦ ?_
      have htop : Ideal.span ({MvPolynomial.X 0 ^ 0, (MvPolynomial.X 1 - MvPolynomial.C c) ^ M,
          F', G'} : Set (MvPolynomial (Fin 2) ℂ)) = ⊤ :=
        Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (Set.mem_insert _ _)) (by simp)
      have : Subsingleton (MvPolynomial (Fin 2) ℂ ⧸ _) := Ideal.Quotient.subsingleton_iff.2 htop
      exact Module.length_eq_zero
    have hXK_mem : Polynomial.C (PowerSeries.X ^ K) ∈
        Ideal.span ({Phat, Qhat} : Set (Polynomial (PowerSeries ℂ))) := by
      rw [show PowerSeries.X ^ K = PowerSeries.X ^ r * PowerSeries.X ^ (K - r) by
        rw [← pow_add, Nat.add_sub_of_le hKr], map_mul]
      exact Ideal.mul_mem_right _ _ hXr_mem
    let I_mv : Ideal (MvPolynomial (Fin 2) ℂ) :=
      Ideal.span ({MvPolynomial.X 0 ^ K, truncPoly K Phat, truncPoly K Qhat} : Set _)
    have hlen_mv :=
      (length_powerSeries_quotient_eq_mvPoly_trunc K Phat Qhat hXK_mem).symm.trans hlen_ps
    have hP₀_prod : ∏ c ∈ S, (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ^
        (P_t t₀).rootMultiplicity c = Polynomial.aeval (MvPolynomial.X 1) (P_t t₀) := by
      have hfac : ((P_t t₀).roots.map fun c ↦ Polynomial.X - Polynomial.C c).prod = P_t t₀ :=
        Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq
          (TauCeti.Polynomial.monic_monicOfCoeff _)
          (IsAlgClosed.splits (P_t t₀)).natDegree_eq_card_roots.symm
      have h1 : P_t t₀ =
        ∏ c ∈ S, (Polynomial.X - Polynomial.C c) ^ (P_t t₀).rootMultiplicity c := by
        conv_lhs => rw [← hfac]
        rw [Finset.prod_multiset_map_count]; simp_rw [Polynomial.count_roots]; rfl
      conv_rhs => rw [h1]; simp [map_prod, map_pow]
    have hq_pow_mem : (Polynomial.aeval (MvPolynomial.X 1) (P_t t₀)) ^ K ∈ I_mv := by
      have hdiff_X0 : truncPoly K Phat - Polynomial.aeval (MvPolynomial.X 1) (P_t t₀) ∈
          Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) ℂ)) := by
        rw [← Ideal.Quotient.mk_eq_mk_iff_sub_mem]
        let J0 := Ideal.span ({MvPolynomial.X 0} : Set (MvPolynomial (Fin 2) ℂ))
        have hX0 : Ideal.Quotient.mk J0 (MvPolynomial.X 0) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)
        rw [truncPoly, hPhat_deg]
        conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (P_t t₀),
          TauCeti.Polynomial.natDegree_monicOfCoeff]
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        congr 1; rw [truncSeries, map_sum, Finset.sum_eq_single 0]
        · rw [map_mul, pow_zero, map_one, mul_one, ← monicOfCoeff_coeff_taylorSeriesAt c₁ t₀ k,
            coeff_taylorSeriesAt]
          simp; rfl
        · intro i _ hi; obtain ⟨i', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi
          rw [map_mul, pow_succ, map_mul, hX0, mul_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_range.2 (Nat.pos_of_ne_zero hK0)) h
      obtain ⟨H₀, hH₀⟩ := Ideal.mem_span_singleton.1 hdiff_X0
      rw [← Ideal.Quotient.eq_zero_iff_mem]
      have hq_eq : Polynomial.aeval (MvPolynomial.X 1) (P_t t₀) =
          truncPoly K Phat - MvPolynomial.X 0 * H₀ := by linear_combination -hH₀
      have htr0 : Ideal.Quotient.mk I_mv (truncPoly K Phat) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (by simp))
      have hX0K : Ideal.Quotient.mk I_mv (MvPolynomial.X 0) ^ K = 0 := by
        rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact Ideal.subset_span (by simp)
      have hneg : (-(Ideal.Quotient.mk I_mv (MvPolynomial.X 0 * H₀))) ^ K =
          (-1) ^ K * (Ideal.Quotient.mk I_mv (MvPolynomial.X 0 * H₀)) ^ K := by
        rw [← mul_pow]; congr 1; ring
      rw [hq_eq, map_pow, map_sub, htr0, zero_sub, hneg, map_mul, mul_pow, hX0K, zero_mul,
        mul_zero]
    have hprod_mem : (∏ c ∈ S, (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ^ M) ∈
        I_mv := by
      have hdvd : (Polynomial.aeval (MvPolynomial.X 1) (P_t t₀)) ^ K ∣
          ∏ c ∈ S, (MvPolynomial.X 1 - MvPolynomial.C c : MvPolynomial (Fin 2) ℂ) ^ M := by
        conv_lhs => rw [← hP₀_prod, ← Finset.prod_pow]
        refine Finset.prod_dvd_prod_of_dvd _ _ fun c _ ↦ ?_
        rw [← pow_mul]
        have hrm : (P_t t₀).rootMultiplicity c ≤ a := by
          rw [← TauCeti.Polynomial.natDegree_monicOfCoeff (fun i ↦ c₁ i t₀),
            ← Polynomial.count_roots]
          exact (Multiset.count_le_card c _).trans (Polynomial.card_roots' (P_t t₀))
        exact pow_dvd_pow _ (by rw [mul_comm]; exact (Nat.mul_le_mul_left K hrm).trans hMK)
      obtain ⟨q, hq⟩ := hdvd; rw [hq]; exact I_mv.mul_mem_right q hq_pow_mem
    have hcop_lin (c₁ c₂ : ℂ) (hne : c₁ ≠ c₂) :
        IsCoprime ((MvPolynomial.X 1 - MvPolynomial.C c₁ : MvPolynomial (Fin 2) ℂ) ^ M)
          ((MvPolynomial.X 1 - MvPolynomial.C c₂) ^ M) := IsCoprime.pow
      ⟨MvPolynomial.C ((c₂ - c₁)⁻¹), -MvPolynomial.C ((c₂ - c₁)⁻¹), by
        have hne' : c₂ - c₁ ≠ 0 := sub_ne_zero.2 hne.symm
        calc (MvPolynomial.C (c₂ - c₁)⁻¹ : MvPolynomial (Fin 2) ℂ) *
                (MvPolynomial.X 1 - MvPolynomial.C c₁) +
              -MvPolynomial.C (c₂ - c₁)⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C c₂)
            = MvPolynomial.C ((c₂ - c₁)⁻¹ * (c₂ - c₁)) := by rw [map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]⟩
    let f_id (c : ℂ) : Ideal (MvPolynomial (Fin 2) ℂ) :=
      I_mv ⊔ Ideal.span ({(MvPolynomial.X 1 - MvPolynomial.C c) ^ M} : Set _)
    have hiInf := iInf_sup_span_eq_of_prod_mem I_mv S
      (fun c ↦ (MvPolynomial.X 1 - MvPolynomial.C c) ^ M) (fun c₁ _ c₂ _ hne ↦ hcop_lin c₁ c₂ hne)
      hprod_mem
    have hpair_id : Pairwise (IsCoprime on fun c : S ↦ f_id c.val) := fun ⟨c₁, _⟩ ⟨c₂, _⟩ hne ↦ by
      obtain ⟨u, v, huv⟩ := hcop_lin c₁ c₂ fun h ↦ hne (Subtype.ext h)
      rw [Function.onFun, Ideal.isCoprime_iff_exists]
      exact ⟨_, Ideal.mem_sup_right (Ideal.mul_mem_left _ u (Ideal.subset_span rfl)),
        _, Ideal.mem_sup_right (Ideal.mul_mem_left _ v (Ideal.subset_span rfl)), huv⟩
    let e_crt := (Ideal.quotEquivOfEq hiInf.symm).trans
      (Ideal.quotientInfRingEquivPiQuotient (fun c : S ↦ f_id c.val) hpair_id)
    let e_lin : (MvPolynomial (Fin 2) ℂ ⧸ I_mv) ≃ₗ[ℂ] (∀ c : S,
      MvPolynomial (Fin 2) ℂ ⧸ f_id c.val) :=
      { toFun := e_crt, invFun := e_crt.symm, left_inv := e_crt.left_inv,
        right_inv := e_crt.right_inv, map_add' := map_add e_crt,
        map_smul' := fun z x ↦ by
          obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
          have hL : z • Ideal.Quotient.mk I_mv p =
            Ideal.Quotient.mk I_mv (MvPolynomial.C z * p) := by
            change Ideal.Quotient.mk I_mv (z • p) = _; rw [MvPolynomial.smul_eq_C_mul]
          rw [hL]; ext c
          change Ideal.Quotient.mk (f_id c.val) (MvPolynomial.C z * p) =
            z • Ideal.Quotient.mk (f_id c.val) p
          rw [← MvPolynomial.smul_eq_C_mul]; rfl }
    rw [← hlen_mv, LinearEquiv.length_eq e_lin,
      length_pi_finset S (fun c ↦ MvPolynomial (Fin 2) ℂ ⧸ f_id c)]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    obtain ⟨u₁, u₂, hu₁, hu₁0, hu₂, hu₂0, hF_eq, hG_eq⟩ := hu c hc
    have htr_p : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (t₀ + p.1, p.2)) (0, c) :=
      (analyticAt_const.add analyticAt_fst).prod analyticAt_snd
    have htr_td : Tendsto (fun p : ℂ × ℂ ↦ (t₀ + p.1, p.2)) (𝓝 (0, c)) (𝓝 (t₀, c)) := by
      simpa using htr_p.continuousAt.tendsto
    have hrel_gen {k : ℕ} {cf : Fin k → ℂ → ℂ} (hcf : ∀ i, AnalyticAt ℂ (cf i) t₀)
        {H : MvPolynomial (Fin 2) ℂ} {u : ℂ × ℂ → ℂ} (hu_an : AnalyticAt ℂ u (t₀, c))
        (hu0 : u (t₀, c) ≠ 0) (hHeq : ∀ᶠ p in 𝓝 (t₀, c), MvPolynomial.eval ![p.1, p.2] H =
          (TauCeti.Polynomial.monicOfCoeff fun i ↦ cf i p.1).eval p.2 * u p) :
        ∃ w : (MvPolynomial (Fin 2) ℂ ⧸ bivarIdeal K M c)ˣ,
          Ideal.Quotient.mk (bivarIdeal K M c)
            (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C t₀, MvPolynomial.X 1] H) =
          Ideal.Quotient.mk (bivarIdeal K M c)
            (truncPoly K (TauCeti.Polynomial.monicOfCoeff fun i ↦
              taylorSeriesAt (fun s ↦ cf i (t₀ + s)) 0)) * ↑w := by
      have hu'_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ u (t₀ + p.1, p.2)) (0, c) :=
        hu_an.comp_of_eq htr_p (by simp)
      have hP_an : AnalyticAt ℂ (fun p : ℂ × ℂ ↦
          (TauCeti.Polynomial.monicOfCoeff fun i ↦ cf i (t₀ + p.1)).eval p.2) (0, c) := by
        rw [show (fun p : ℂ × ℂ ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ cf i (t₀ +
          p.1)).eval p.2) =
          fun p ↦ ∑ j ∈ Finset.range (k + 1),
            (TauCeti.Polynomial.monicOfCoeff fun i ↦ cf i (t₀ + p.1)).coeff j * p.2 ^ j from
          _root_.funext fun p ↦ Polynomial.eval_eq_sum_range'
            (p := TauCeti.Polynomial.monicOfCoeff fun i ↦ cf i (t₀ + p.1)) (n := k + 1) (by
              rw [TauCeti.Polynomial.natDegree_monicOfCoeff]; exact Nat.lt_succ_self k) p.2]
        exact Finset.analyticAt_fun_sum _ fun j _ ↦
          ((monicOfCoeff_coeff_analyticAt hcf j).comp_of_eq analyticAt_fst rfl).fun_mul
            (analyticAt_snd.pow j)
      have hH'_ev : (fun p : ℂ × ℂ ↦ MvPolynomial.eval ![p.1, p.2]
          (MvPolynomial.aeval ![MvPolynomial.X 0 +
            MvPolynomial.C t₀, MvPolynomial.X 1] H)) =ᶠ[𝓝 (0, c)]
          fun p ↦ (TauCeti.Polynomial.monicOfCoeff fun i ↦ cf i (t₀ + p.1)).eval p.2 *
            u (t₀ + p.1, p.2) := by
        filter_upwards [htr_td.eventually hHeq] with p hp; rw [heval_shift]; exact hp
      obtain ⟨w, hw⟩ := bivarEvalHom_bivarSeries_isUnit K M hu'_an (by simpa using hu0)
      refine ⟨w, ?_⟩
      rw [hw, ← bivarEvalHom_bivarSeries_mvPolynomial K M c, bivarSeries_congr hH'_ev,
        bivarSeries_mul hP_an hu'_an, map_mul, bivarEvalHom_weierstrass hcf K M]
    obtain ⟨w₁, hF'_rel⟩ := hrel_gen hc₁ hu₁ hu₁0 hF_eq
    obtain ⟨w₂, hG'_rel⟩ := hrel_gen hc₂ hu₂ hu₂0 hG_eq
    have hmem_of_rel (A B : MvPolynomial (Fin 2) ℂ) (w : MvPolynomial (Fin 2) ℂ ⧸ bivarIdeal K M c)
        (hrel : Ideal.Quotient.mk (bivarIdeal K M c) A = Ideal.Quotient.mk (bivarIdeal K M c) B * w)
        (J : Ideal (MvPolynomial (Fin 2) ℂ)) (hbiv : bivarIdeal K M c ≤
          J) (hB : B ∈ J) : A ∈ J := by
      obtain ⟨q, hq⟩ := Ideal.Quotient.mk_surjective w
      rw [← hq, ← map_mul, Ideal.Quotient.mk_eq_mk_iff_sub_mem] at hrel
      rw [show A = (A - B * q) + B * q by ring]; exact J.add_mem (hbiv hrel) (J.mul_mem_right q hB)
    have hid_eq : f_id c = Ideal.span ({MvPolynomial.X 0 ^ K,
        (MvPolynomial.X 1 - MvPolynomial.C c) ^ M, F', G'} : Set (MvPolynomial (Fin 2) ℂ)) := by
      let J_rhs := Ideal.span ({MvPolynomial.X 0 ^ K,
        (MvPolynomial.X 1 - MvPolynomial.C c) ^ M, F', G'} : Set (MvPolynomial (Fin 2) ℂ))
      have hbiv_L : bivarIdeal K M c ≤ f_id c := Ideal.span_le.2 (by
        rintro x (rfl | rfl); exacts [Ideal.mem_sup_left (Ideal.subset_span (by simp)),
          Ideal.mem_sup_right (Ideal.subset_span rfl)])
      have hbiv_R : bivarIdeal K M c ≤ J_rhs := Ideal.span_le.2 (by
        rintro x (rfl | rfl) <;> exact Ideal.subset_span (by simp))
      refine le_antisymm (sup_le (Ideal.span_le.2 ?_) (Ideal.span_le.2 (by
          rintro x rfl; exact Ideal.subset_span (by simp)))) (Ideal.span_le.2 ?_)
      · rintro x (rfl | rfl | rfl)
        · exact Ideal.subset_span (by simp)
        · exact hmem_of_rel _ F' ↑(w₁⁻¹) (by rw [hF'_rel, mul_assoc, Units.mul_inv, mul_one])
            J_rhs hbiv_R (Ideal.subset_span (by simp))
        · exact hmem_of_rel _ G' ↑(w₂⁻¹) (by rw [hG'_rel, mul_assoc, Units.mul_inv, mul_one])
            J_rhs hbiv_R (Ideal.subset_span (by simp))
      · rintro x (rfl | rfl | rfl | rfl)
        · exact Ideal.mem_sup_left (Ideal.subset_span (by simp))
        · exact Ideal.mem_sup_right (Ideal.subset_span rfl)
        · exact hmem_of_rel F' (truncPoly K Phat) _ hF'_rel _ hbiv_L
            (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
        · exact hmem_of_rel G' (truncPoly K Qhat) _ hG'_rel _ hbiv_L
            (Ideal.mem_sup_left (Ideal.subset_span (by simp)))
    exact LinearEquiv.length_eq ((Submodule.quotEquivOfEq _ _ hid_eq).restrictScalars ℂ)
  constructor
  · rw [hdecomp r (r * a) le_rfl le_rfl]
    calc ∑ c ∈ S, Module.length ℂ (MvPolynomial (Fin 2) ℂ ⧸
          Ideal.span ({MvPolynomial.X 0 ^ r, (MvPolynomial.X 1 - MvPolynomial.C c) ^ (r * a),
            F', G'} : Set _))
        = ∑ c ∈ S with (Q_t t₀).eval c = 0, Module.length ℂ (MvPolynomial (Fin 2) ℂ ⧸
          Ideal.span ({MvPolynomial.X 0 ^ r, (MvPolynomial.X 1 - MvPolynomial.C c) ^ (r * a),
            F', G'} : Set _)) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun c hc ↦ ?_
          split_ifs with hQc
          · rfl
          · obtain ⟨_, u₂, _, _, _, hu₂0, _, hG_eq⟩ := hu c hc
            have hG_ne : MvPolynomial.eval ![t₀, c] G ≠ 0 := by
              rw [hG_eq.self_of_nhds]; exact mul_ne_zero hQc hu₂0
            have hm0 : complexIntersectionMult ![F', G'] ![0, c] = 0 := by
              rw [hmult_shift c]; by_contra hne
              exact hG_ne ((complexIntersectionMult_pos_iff.1 (pos_iff_ne_zero.2 hne)) 1)
            exact le_antisymm ((length_bivar_quotient_le_and_eq c r (r * a)).1.trans_eq hm0) bot_le
      _ ≤ ∑ c ∈ S with (Q_t t₀).eval c = 0, complexIntersectionMult ![F, G] ![t₀, c] :=
          Finset.sum_le_sum fun c _ ↦
            (length_bivar_quotient_le_and_eq c r (r * a)).1.trans_eq (hmult_shift c)
  · intro m₀ ha_pos hroots hm₀
    have hS_eq : S = {0} := by
      have hcard : (P_t t₀).roots.card = a := by
        rw [← TauCeti.Polynomial.natDegree_monicOfCoeff (fun i ↦ c₁ i t₀)]
        exact (IsAlgClosed.splits (P_t t₀)).natDegree_eq_card_roots.symm
      obtain ⟨c, hc⟩ := Multiset.card_pos_iff_exists_mem.1 (hcard.symm ▸ ha_pos)
      have h0S : (0 : ℂ) ∈ S := hroots c (Multiset.mem_toFinset.2 hc) ▸ Multiset.mem_toFinset.2 hc
      ext x; simp only [Finset.mem_singleton]; exact ⟨fun hx ↦ hroots x hx, fun hx ↦ hx ▸ h0S⟩
    let K := max r (m₀ + 1); let M := max (K * a) (m₀ + 1)
    have hdec := hdecomp K M (le_max_left _ _) (le_max_left _ _)
    rw [hS_eq, Finset.sum_singleton] at hdec
    exact Nat.cast_injective <| hdec.trans <|
      (length_bivar_quotient_le_and_eq (F' := F') (G' := G') 0 K M).2 m₀
        ((hmult_shift 0).trans hm₀) (le_max_right _ _) (le_max_right _ _)

end CoreBridge

end PaperLib.AlgebraicGeometry
