module

public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.MarkedIdeal
public import PaperLib.AlgebraicGeometry.ResolutionOfSingularities.TangentCone.Basic
public import TauCeti.RingTheory.TrivSqZeroExt

import TauCeti.AlgebraicGeometry.Blowup.BaseChange
import TauCeti.AlgebraicGeometry.EffectiveCartierDivisor.Stalk
import TauCeti.RingTheory.KrullDimension.Polynomial
import TauCeti.RingTheory.Localization.LocalizationLocalization
import TauCeti.RingTheory.Localization.Tower
import TauCeti.RingTheory.MvPolynomial.Ideal
import TauCeti.RingTheory.RegularLocalRing.OfQuotient
import TauCeti.RingTheory.RegularLocalRing.Quotient

/-!
# Regular-Center Blowups and Concrete Tangent-Cone Witnesses

Polynomial exceptional-divisor quotients and regularity of affine blowup charts of regular
parameter ideals (`IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient`,
`IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem`), global regularity and
principalization for blowups of regular schemes along regular closed subschemes
(`AlgebraicGeometry.Scheme.IdealSheafData.isRegular_blowup_of_isRegular_subscheme`,
`isPrincipalization_blowupToBase_of_isRegular_subscheme`), and concrete `ℚ` witnesses.

## Main declarations

* `IsRegularLocalRing.affineBlowup_eq_adjoin_ne`,
  `IsRegularLocalRing.affineBlowupQuotientAlgebra`,
  `IsRegularLocalRing.mvPolynomialAlgEquivAffineBlowupQuotient`,
  `IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem`.
* `AlgebraicGeometry.Scheme.IdealSheafData.isRegular_blowup_of_isRegular_subscheme`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isModification_blowupToBase_of_isRegular_subscheme`,
  `AlgebraicGeometry.Scheme.IdealSheafData.isPrincipalization_blowupToBase_of_isRegular_subscheme`.
* Concrete witnesses over `ℚ`: `AlgebraicGeometry.ratPolyOriginPrime`,
  `AlgebraicGeometry.ratPolyLocX`, `AlgebraicGeometry.dualNumberEpsRat`,
  `AlgebraicGeometry.dualNumberLocalOrder_not_mul`,
  `AlgebraicGeometry.affinePlaneOriginIdealSheaf`,
  `AlgebraicGeometry.not_isIso_blowupToBase_affinePlaneOriginIdealSheaf`.
-/

public section
universe u
open CategoryTheory AlgebraicGeometry MvPolynomial
open IsLocalRing TauCeti.Localization TauCeti.AlgebraicGeometry
open scoped Polynomial

/-! ### 1. Regularity of affine blowup charts of regular parameter ideals -/
private lemma localizationAtPrime_quotient_equiv {B : Type u} [CommRing B] {K P : Ideal B}
    [P.IsPrime] (hKP : K ≤ P) (hQ : (P.map (Ideal.Quotient.mk K)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])) :
    Nonempty ((Localization.AtPrime P ⧸ K.map (algebraMap B (Localization.AtPrime P))) ≃+*
      Localization.AtPrime (P.map (Ideal.Quotient.mk K))) := by
  let Q : Ideal (B ⧸ K) := P.map (Ideal.Quotient.mk K); have : Q.IsPrime := hQ
  have hc : Q.comap (Ideal.Quotient.mk K) = P := by
    rw [Ideal.comap_map_of_surjective' _ Ideal.Quotient.mk_surjective, Ideal.mk_ker,
      sup_eq_left.mpr hKP]
  have hs : Q.primeCompl = Algebra.algebraMapSubmonoid (B ⧸ K) P.primeCompl :=
    (Q.map_primeCompl_comap_of_surjective _ Ideal.Quotient.mk_surjective).symm.trans <| by
      ext y; simp only [Submonoid.mem_map, Algebra.algebraMapSubmonoid]
      exact exists_congr fun x ↦ and_congr_left fun _ ↦ by
        change x ∉ Q.comap (Ideal.Quotient.mk K) ↔ x ∉ P; rw [hc]
  have : IsLocalization Q.primeCompl
      (Localization.AtPrime P ⧸ K.map (algebraMap B (Localization.AtPrime P))) := hs ▸ inferInstance
  exact ⟨(IsLocalization.algEquiv Q.primeCompl _ (Localization.AtPrime Q)).toRingEquiv⟩

private lemma isRegularLocalRing_atPrime_of_isLocalization {B : Type u} (S : Type u) [CommRing B]
    [CommRing S] [IsRegularRing S] [Algebra B S] (M : Submonoid B) [IsLocalization M S]
    (P : Ideal B) [P.IsPrime] (hdisj : Disjoint (M : Set B) (P : Set B)) :
    IsRegularLocalRing (Localization.AtPrime P) :=
  let ⟨_, _, _, ⟨e⟩⟩ := IsLocalization.exists_ringEquiv_localization_atPrime M S P hdisj
  .of_ringEquiv e.symm

private lemma isLocalization_powers_algebraMap_affineBlowup {R₀ : Type u} [CommRing R₀]
    (I₀ : Ideal R₀) (a : R₀) : IsLocalization
      (Submonoid.powers (algebraMap R₀ (I₀.affineBlowup a (Localization.Away a)) a))
      (Localization.Away a) := by
  simpa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] using
    IsLocalization.isLocalization_algebraMapSubmonoid_of_injective
      (B := I₀.affineBlowup a (Localization.Away a)) (S := Localization.Away a)
      (Submonoid.powers a) Subtype.val_injective

namespace IsRegularLocalRing
section AffineBlowupCharts
variable {R : Type u} [CommRing R]
private lemma exists_homogenized {r : ℕ} (i₀ : Fin r) (I : Ideal R) (g : Fin r → R)
    (hg : ∀ j, g j ∈ I) {S : Type*} [CommRing S] [Algebra R S] [IsLocalization.Away (g i₀) S]
    (P : MvPolynomial {j : Fin r // j ≠ i₀} R) : ∃ (N : ℕ) (Q : MvPolynomial (Fin r) R),
      aeval (fun j : Fin r ↦ if h : j = i₀ then 1 else X ⟨j, h⟩)
        (MvPolynomial.map (Ideal.Quotient.mk I) Q) = MvPolynomial.map (Ideal.Quotient.mk I) P ∧
      ((aeval (fun j : Fin r ↦
        (⟨Polynomial.monomial 1 (g j), reesAlgebra.monomial_mem.mpr (by simpa using hg j)⟩ :
          reesAlgebra I)) Q : reesAlgebra I) : R[X]) = Polynomial.monomial N (aeval g Q) ∧
      algebraMap R S (aeval g Q) = algebraMap R S (g i₀) ^ N *
        aeval (fun j : {j : Fin r // j ≠ i₀} ↦ (divBy (g j.val) (g i₀) : S)) P := by
  induction P using MvPolynomial.induction_on with
  | C r₀ => exact ⟨0, C r₀, by rw [map_C, map_C, aeval_C]; rfl,
      by simp [Polynomial.algebraMap_eq, Polynomial.monomial_zero_left], by simp⟩
  | add p₁ p₂ ih₁ ih₂ =>
    obtain ⟨N₁, Q₁, hd₁, hr₁, ha₁⟩ := ih₁; obtain ⟨N₂, Q₂, hd₂, hr₂, ha₂⟩ := ih₂
    refine ⟨N₁ + N₂, X i₀ ^ N₂ * Q₁ + X i₀ ^ N₁ * Q₂, ?_, ?_, ?_⟩
    · simp only [map_add, map_mul, map_pow, map_X, aeval_X, ↓reduceDIte, one_pow, one_mul, hd₁, hd₂]
    · simp only [map_add, map_mul, map_pow, aeval_X, Subalgebra.coe_add, Subalgebra.coe_mul,
        Subalgebra.coe_pow, hr₁, hr₂, Polynomial.monomial_pow, one_mul,
        Polynomial.monomial_mul_monomial]
      rw [add_comm N₂ N₁, ← (Polynomial.monomial (N₁ + N₂)).map_add]
    · simp only [map_add, map_mul, map_pow, aeval_X, ha₁, ha₂]; ring
  | mul_X p j ih =>
    obtain ⟨N, Q, hd, hr, ha⟩ := ih; refine ⟨N + 1, Q * X j.val, ?_, ?_, ?_⟩
    · simp only [map_mul, map_X, hd, aeval_X]; congr 1
      split_ifs with h <;> [exact absurd h j.property; rfl]
    · simp only [map_mul, aeval_X, Subalgebra.coe_mul, hr, Polynomial.monomial_mul_monomial]
    · rw [map_mul, aeval_X, map_mul, ha, map_mul, aeval_X, pow_succ,
        ← algebraMap_mul_divBy (S := S) (g j.val) (g i₀)]; ring

/-- *Generator reduction for affine blowup charts* $R[I / x_{i_0}]$. -/
theorem affineBlowup_eq_adjoin_ne {d r : ℕ} (hr : r ≤ d) (x : Fin d → R) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r)
    (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away (x (Fin.castLE hr i₀)) S] :
    I.affineBlowup (x (Fin.castLE hr i₀)) S =
      Algebra.adjoin R (Set.range fun j : {j : Fin r // j ≠ i₀} ↦
        (divBy (x (Fin.castLE hr j.val)) (x (Fin.castLE hr i₀)) : S)) := by
  rw [Ideal.affineBlowup_eq_adjoin_of_span_eq hI.symm]
  refine le_antisymm (Algebra.adjoin_le ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    let j : Fin r := ⟨k.val, hk⟩; dsimp only; rw [← (Fin.ext rfl : Fin.castLE hr j = k)]
    by_cases hj : j = i₀
    · subst hj; rw [divBy_self]; exact one_mem _
    · exact Algebra.subset_adjoin ⟨⟨j, hj⟩, rfl⟩
  · rintro _ ⟨j, rfl⟩
    exact Algebra.subset_adjoin ⟨x
        (Fin.castLE hr j.val), ⟨Fin.castLE hr j.val, j.val.isLt, rfl⟩, rfl⟩

/-- Canonical $(R / I)$-algebra structure on $B / (x_{i_0} B)$ for $B = R[I / x_{i_0}]$. -/
noncomputable abbrev affineBlowupQuotientAlgebra {I : Ideal R} {a : R} (ha : a ∈ I) :
    Algebra (R ⧸ I) (I.affineBlowup a (Localization.Away a) ⧸
      Ideal.span {algebraMap R (I.affineBlowup a (Localization.Away a)) a}) :=
  Ideal.Quotient.algebraQuotientOfLEComap <| by
    rw [← Ideal.map_le_iff_le_comap, Ideal.map_algebraMap_affineBlowup ha]
variable [IsRegularLocalRing R]
private lemma param_ne_zero {d : ℕ} {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) (k : Fin d) : x k ≠ 0 := fun h0 ↦ by
  classical
  have hsum : ∑ i : Fin d, (if i = k then (1 : R) else 0) * x i ∈ maximalIdeal R ^ 2 := by
    simp [h0]
  have h1 := TauCeti.IsLocalRing.mem_maximalIdeal_of_sum_mul_mem_sq hx_span hx_rank hsum k
  simp only [↓reduceIte] at h1
  exact (maximalIdeal.isMaximal R).ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)

private lemma mvPolynomial_aeval_affineBlowup_bijective {d r : ℕ} (hr : r ≤ d)
    {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r) :
    let a := x (Fin.castLE hr i₀); let B := I.affineBlowup a (Localization.Away a)
    let J_B := Ideal.span {algebraMap R B a}
    let _ : Algebra (R ⧸ I) (B ⧸ J_B) := affineBlowupQuotientAlgebra
      (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.isLt, rfl⟩)
    Function.Bijective (aeval (R := R ⧸ I) fun j : {j : Fin r // j ≠ i₀} ↦
      Ideal.Quotient.mk J_B ⟨divBy (x (Fin.castLE hr j.val)) a, Ideal.divBy_mem_affineBlowup
        (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr j.val, j.val.isLt, rfl⟩)⟩) := by
  intro a B J_B _
  let g : Fin r → R := fun j ↦ x (Fin.castLE hr j)
  have hg (j : Fin r) : g j ∈ I := by
      rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr j, j.isLt, rfl⟩
  let u : {j : Fin r // j ≠ i₀} → B := fun j ↦
    ⟨divBy (g j.val) a, Ideal.divBy_mem_affineBlowup (hg j.val)⟩
  let ψ : MvPolynomial {j : Fin r // j ≠ i₀} (R ⧸ I) →ₐ[R ⧸ I] (B ⧸ J_B) :=
    aeval fun j ↦ Ideal.Quotient.mk J_B (u j)
  have hB_eq : B = Algebra.adjoin R (Set.range fun j : {j : Fin r // j ≠ i₀} ↦
      (divBy (g j.val) a : Localization.Away a)) :=
    affineBlowup_eq_adjoin_ne hr x hI i₀ (Localization.Away a)
  have hsurj : Function.Surjective ψ := by
    rintro ⟨b⟩
    have hsub : ∀ s ∈ Algebra.adjoin R (Set.range fun j : {j : Fin r // j ≠ i₀} ↦
        (divBy (g j.val) a : Localization.Away a)), ∀ hs : s ∈ B,
        Ideal.Quotient.mk J_B ⟨s, hs⟩ ∈ Set.range ψ := fun s hs_adj ↦ by
      induction hs_adj using Algebra.adjoin_induction with
      | mem _ hy => obtain ⟨j, rfl⟩ := hy; exact fun _ ↦ ⟨X j, aeval_X _ j⟩
      | algebraMap r₀ => exact fun _ ↦ ⟨C (Ideal.Quotient.mk I r₀), aeval_C _ _⟩
      | add _ _ hy₁ hy₂ ih₁ ih₂ =>
        intro _
        obtain ⟨p₁, hp₁⟩ := ih₁ (hB_eq.symm ▸ hy₁); obtain ⟨p₂, hp₂⟩ := ih₂ (hB_eq.symm ▸ hy₂)
        exact ⟨p₁ + p₂, by rw [map_add, hp₁, hp₂, ← map_add]; rfl⟩
      | mul _ _ hy₁ hy₂ ih₁ ih₂ =>
        intro _
        obtain ⟨p₁, hp₁⟩ := ih₁ (hB_eq.symm ▸ hy₁); obtain ⟨p₂, hp₂⟩ := ih₂ (hB_eq.symm ▸ hy₂)
        exact ⟨p₁ * p₂, by rw [map_mul, hp₁, hp₂, ← map_mul]; rfl⟩
    exact hsub b.val (hB_eq ▸ b.property) b.property
  have : IsRegularLocalRing (R ⧸ I) :=
    isRegularLocalRing_quotient_of_regularSystem hr hx_span hx_rank hI
  let eGr := mvPolynomialAlgEquivAssociatedGraded hr hx_span hx_rank hI
  refine ⟨(injective_iff_map_eq_zero ψ).mpr fun Pbar hPbar ↦ ?_, hsurj⟩
  obtain ⟨P, rfl⟩ := MvPolynomial.map_surjective _ Ideal.Quotient.mk_surjective Pbar
  have hPu : ψ (MvPolynomial.map (Ideal.Quotient.mk I) P) = Ideal.Quotient.mk J_B (aeval u P) :=
    MvPolynomial.induction_on (motive := fun p ↦ ψ (MvPolynomial.map (Ideal.Quotient.mk I) p) =
        Ideal.Quotient.mk J_B (aeval u p)) P
      (fun r₀ ↦ by rw [map_C]; exact (aeval_C _ _).trans (congrArg _ (aeval_C u r₀).symm))
      (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
      (fun _ _ hp ↦ by
        rw [map_mul, map_X, map_mul, hp]; dsimp only [ψ]; rw [aeval_X, map_mul, aeval_X, map_mul])
  rw [hPu, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at hPbar
  obtain ⟨z, hz⟩ := hPbar; obtain ⟨M, w, hw, hzw⟩ :=
      (Ideal.mem_affineBlowup_iff (hg i₀)).mp z.property
  obtain ⟨N, Q, hQ_dehom, hQ_rees, hQ_away⟩ :=
    exists_homogenized i₀ I g hg (S := Localization.Away a) P
  have hPu_coe : (aeval u P : Localization.Away a) =
      aeval (fun j : {j : Fin r // j ≠ i₀} ↦ (divBy (g j.val) a : Localization.Away a)) P :=
    MvPolynomial.induction_on (motive := fun p ↦ (aeval u p : Localization.Away a) =
        aeval (fun j : {j : Fin r // j ≠ i₀} ↦ (divBy (g j.val) a : Localization.Away a)) p) P
      (fun _ ↦ by simp) (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, Subalgebra.coe_add, h₁, h₂])
      (fun _ _ hp ↦ by rw [map_mul, map_mul, Subalgebra.coe_mul, hp, aeval_X, aeval_X])
  have hmul_away : algebraMap R (Localization.Away a) (a ^ M * aeval g Q) =
      algebraMap R (Localization.Away a) (a ^ (N + 1) * w) := by
    rw [map_mul, map_pow, hQ_away, ← hPu_coe]
    have hz_coe : (z : Localization.Away a) * algebraMap R _ a = _ := congrArg Subtype.val hz
    calc algebraMap R (Localization.Away a) a ^ M *
          (algebraMap R _ a ^ N * (aeval u P : Localization.Away a))
        = algebraMap R _ a ^ (N + 1) * (algebraMap R _ a ^ M * z.val) := by
          rw [← hz_coe, pow_succ]; ring
      _ = algebraMap R _ (a ^ (N + 1) * w) := by rw [hzw, map_mul, map_pow]
  obtain ⟨⟨_, k, rfl⟩, hk⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers a) (Localization.Away a)).mp hmul_away
  have ha_ne : a ≠ 0 := param_ne_zero hx_span hx_rank (Fin.castLE hr i₀)
  have hmem_pow : a ^ M * aeval g Q ∈ I ^ (M + N + 1) := by
    rw [mul_left_cancel₀ (pow_ne_zero k ha_ne) hk, show M + N + 1 = (N + 1) + M by omega, pow_add]
    exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i₀) (N + 1)) hw
  let vRees : Fin r → reesAlgebra I := fun j ↦
    ⟨Polynomial.monomial 1 (g j), reesAlgebra.monomial_mem.mpr (by simpa using hg j)⟩
  have hQ_mem : aeval g Q ∈ I ^ N := by
    have hmem_r := (mem_reesAlgebra_iff I _).mp (aeval vRees Q).property N
    rwa [hQ_rees, Polynomial.coeff_monomial_same] at hmem_r
  have heGr_Q : eGr (MvPolynomial.map (Ideal.Quotient.mk I) Q) =
      Ideal.AssociatedGraded.mk I N ⟨aeval g Q, hQ_mem⟩ := by
    have hcomp : reesAlgebra.toAssociatedGraded I (aeval vRees Q) =
        eGr (MvPolynomial.map (Ideal.Quotient.mk I) Q) :=
      MvPolynomial.induction_on
        (motive := fun q ↦ reesAlgebra.toAssociatedGraded I (aeval vRees q) =
          eGr (MvPolynomial.map (Ideal.Quotient.mk I) q)) Q
        (fun r₀ ↦ by
          rw [aeval_C, AlgHom.commutes, map_C, show eGr (C (Ideal.Quotient.mk I r₀)) =
              algebraMap (R ⧸ I) _ (Ideal.Quotient.mk I r₀) from eGr.commutes _,
            Ideal.AssociatedGraded.algebraMap_quotient_mk])
        (fun _ _ h₁ h₂ ↦ by rw [map_add, map_add, map_add, map_add, h₁, h₂])
        (fun _ j hp ↦ by
          rw [map_mul, map_mul, map_mul, map_X, map_mul, hp, aeval_X,
            reesAlgebra.toAssociatedGraded_monomial ((pow_one I).symm ▸ hg j)]
          dsimp only [eGr]
          rw [mvPolynomialAlgEquivAssociatedGraded_X])
    rw [← hcomp, show (aeval vRees Q : reesAlgebra I) =
      ⟨Polynomial.monomial N (aeval g Q), reesAlgebra.monomial_mem.mpr hQ_mem⟩ from
        Subtype.ext hQ_rees, reesAlgebra.toAssociatedGraded_monomial]
  have hprod_gr : eGr (X i₀ ^ M * MvPolynomial.map (Ideal.Quotient.mk I) Q) = 0 := by
    rw [map_mul, map_pow, show eGr (X i₀) = _ from
        mvPolynomialAlgEquivAssociatedGraded_X hr hx_span hx_rank hI i₀,
      Ideal.AssociatedGraded.mk_pow, Ideal.AssociatedGraded.mk_congr (Nat.mul_one M), heGr_Q,
      Ideal.AssociatedGraded.mk_mul_mk, Ideal.AssociatedGraded.mk_eq_zero_iff]
    exact hmem_pow
  have hQbar : MvPolynomial.map (Ideal.Quotient.mk I) Q = 0 :=
    (mul_eq_zero.mp (eGr.injective (hprod_gr.trans (map_zero eGr).symm))).resolve_left
      (pow_ne_zero M (X_ne_zero i₀))
  rw [← hQ_dehom, hQbar, map_zero]

/-- *Polynomial exceptional-divisor quotient* $(R / I)[U_j : j \ne i_0] \xrightarrow{\sim}
B / (x_{i_0} B)$ for $B = R[I / x_{i_0}]$. -/
noncomputable def mvPolynomialAlgEquivAffineBlowupQuotient {d r : ℕ} (hr : r ≤ d)
    {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r) :
    let a := x (Fin.castLE hr i₀); let B := I.affineBlowup a (Localization.Away a)
    let J_B := Ideal.span {algebraMap R B a}
    let _ : Algebra (R ⧸ I) (B ⧸ J_B) := affineBlowupQuotientAlgebra
      (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.isLt, rfl⟩)
    MvPolynomial {j : Fin r // j ≠ i₀} (R ⧸ I) ≃ₐ[R ⧸ I] (B ⧸ J_B) :=
  let a := x (Fin.castLE hr i₀); let B := I.affineBlowup a (Localization.Away a)
  let J_B := Ideal.span {algebraMap R B a}
  let _ : Algebra (R ⧸ I) (B ⧸ J_B) := affineBlowupQuotientAlgebra
    (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.isLt, rfl⟩)
  AlgEquiv.ofBijective (aeval (R := R ⧸ I) fun j : {j : Fin r // j ≠ i₀} ↦
    Ideal.Quotient.mk J_B ⟨divBy (x (Fin.castLE hr j.val)) a, Ideal.divBy_mem_affineBlowup
      (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr j.val, j.val.isLt, rfl⟩)⟩)
    (mvPolynomial_aeval_affineBlowup_bijective hr hx_span hx_rank hI i₀)

/-- `mvPolynomialAlgEquivAffineBlowupQuotient` sends `X j` to the quotient class of
`x (Fin.castLE hr j.1) / x (Fin.castLE hr i₀)` in `B / (x_{i₀} B)`. -/
theorem mvPolynomialAlgEquivAffineBlowupQuotient_X {d r : ℕ} (hr : r ≤ d)
    {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r)
    (j : {j : Fin r // j ≠ i₀}) :
    let a := x (Fin.castLE hr i₀); let B := I.affineBlowup a (Localization.Away a)
    let J_B := Ideal.span {algebraMap R B a}
    let _ : Algebra (R ⧸ I) (B ⧸ J_B) := affineBlowupQuotientAlgebra
      (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.isLt, rfl⟩)
    mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span hx_rank hI i₀ (X j) =
      Ideal.Quotient.mk J_B ⟨divBy (x (Fin.castLE hr j.val)) a, Ideal.divBy_mem_affineBlowup
        (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr j.val, j.val.isLt, rfl⟩)⟩ := by
  intro a B J_B _
  rw [mvPolynomialAlgEquivAffineBlowupQuotient, AlgEquiv.ofBijective_apply, aeval_X]

/-- The inverse of `mvPolynomialAlgEquivAffineBlowupQuotient` sends the quotient class of
`x (Fin.castLE hr j.1) / x (Fin.castLE hr i₀)` in `B / (x_{i₀} B)` back to `X j`. -/
theorem mvPolynomialAlgEquivAffineBlowupQuotient_symm_mk {d r : ℕ} (hr : r ≤ d)
    {x : Fin d → R} (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r)
    (j : {j : Fin r // j ≠ i₀}) :
    let a := x (Fin.castLE hr i₀); let B := I.affineBlowup a (Localization.Away a)
    let J_B := Ideal.span {algebraMap R B a}
    let _ : Algebra (R ⧸ I) (B ⧸ J_B) := affineBlowupQuotientAlgebra
      (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.isLt, rfl⟩)
    (mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span hx_rank hI i₀).symm
      (Ideal.Quotient.mk J_B ⟨divBy (x (Fin.castLE hr j.val)) a, Ideal.divBy_mem_affineBlowup
        (by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr j.val, j.val.isLt, rfl⟩)⟩) = X j := by
  intro a B J_B _
  exact (mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span hx_rank hI i₀).injective <| by
    rw [AlgEquiv.apply_symm_apply, mvPolynomialAlgEquivAffineBlowupQuotient_X]

/-- *Regularity of affine blowup charts of regular parameter ideals* $R[I / x_{i_0}]$. -/
theorem isRegularRing_affineBlowup_of_regularSystem {d r : ℕ} (hr : r ≤ d) {x : Fin d → R}
    (hx_span : Ideal.span (Set.range x) = maximalIdeal R)
    (hx_rank : (maximalIdeal R).spanFinrank = d) {I : Ideal R}
    (hI : I = Ideal.span (x '' {j : Fin d | (j : ℕ) < r})) (i₀ : Fin r) :
    IsRegularRing (I.affineBlowup (x (Fin.castLE hr i₀))
      (Localization.Away (x (Fin.castLE hr i₀)))) := by
  let a := x (Fin.castLE hr i₀); let S := Localization.Away a; let B := I.affineBlowup a S
  have ha_mem : a ∈ I := by rw [hI]; exact Ideal.subset_span ⟨Fin.castLE hr i₀, i₀.isLt, rfl⟩
  have hB_fg : B.FG := by
    classical
    dsimp only [B, a]; rw [affineBlowup_eq_adjoin_ne hr x hI i₀ S]
    exact ⟨Finset.univ.image (fun j : {j : Fin r // j ≠ i₀} ↦
      (divBy (x (Fin.castLE hr j.val)) a : S)),
      by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩
  have : Algebra.FiniteType R B := ⟨B.fg_top.mpr hB_fg⟩
  have : IsNoetherianRing B := Algebra.FiniteType.isNoetherianRing R B
  have : IsRegularLocalRing (R ⧸ I) :=
    isRegularLocalRing_quotient_of_regularSystem hr hx_span hx_rank hI
  have : IsRegularRing (R ⧸ I) := inferInstance
  have : IsRegularRing (MvPolynomial {j : Fin r // j ≠ i₀} (R ⧸ I)) := inferInstance
  let _ : Algebra (R ⧸ I) (B ⧸ Ideal.span {algebraMap R B a}) := affineBlowupQuotientAlgebra ha_mem
  have : IsRegularRing (B ⧸ Ideal.span {algebraMap R B a}) :=
    .of_ringEquiv (mvPolynomialAlgEquivAffineBlowupQuotient hr hx_span hx_rank hI i₀).toRingEquiv
  refine isRegularRing_iff.mpr fun P hP_prime ↦ ?_
  by_cases haP : algebraMap R B a ∈ P
  · exact @TauCeti.IsRegularLocalRing.localization_of_isRegularRing_quotient B _ _
      (algebraMap R B a) Ideal.isRegular_algebraMap_affineBlowup.mem_nonZeroDivisors
      ‹_› P hP_prime haP
  · have := isLocalization_powers_algebraMap_affineBlowup I a
    have : IsRegularRing R := inferInstance; have : IsRegularRing S := inferInstance
    refine isRegularLocalRing_atPrime_of_isLocalization S (Submonoid.powers (algebraMap R B a)) P
      (Set.disjoint_left.mpr fun b hb hbP ↦ ?_)
    obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff b (algebraMap R B a)).mp hb
    exact haP (hP_prime.mem_of_pow_mem n hbP)
end AffineBlowupCharts
end IsRegularLocalRing

/-! ### 2. Global regularity and principalization along regular closed subschemes -/
namespace AlgebraicGeometry.Scheme.IdealSheafData
section GlobalRegularBlowup
private lemma exists_isLocalization_affineBlowup_atPrime {R₀ : Type u} [CommRing R₀]
    (I₀ p₀ : Ideal R₀) [p₀.IsPrime] {a : R₀} (ha : a ∈ I₀) :
    let B₀ := I₀.affineBlowup a (Localization.Away a); let A := Localization.AtPrime p₀
    ∃ (_ : Algebra B₀ ((I₀.map (algebraMap R₀ A)).affineBlowup (algebraMap R₀ A a)
        (Localization.Away (algebraMap R₀ A a)))),
      IsLocalization (Submonoid.map (algebraMap R₀ B₀).toMonoidHom p₀.primeCompl)
        ((I₀.map (algebraMap R₀ A)).affineBlowup (algebraMap R₀ A a)
          (Localization.Away (algebraMap R₀ A a))) := by
  intro B₀ A
  let B_A := (I₀.map (algebraMap R₀ A)).affineBlowup (algebraMap R₀ A a)
    (Localization.Away (algebraMap R₀ A a))
  let φ : B₀ →ₐ[R₀] B_A := Ideal.affineBlowupLift I₀ a (Localization.Away a)
    (by rw [IsScalarTower.algebraMap_eq R₀ A B_A, ← Ideal.map_map,
          Ideal.map_algebraMap_affineBlowup (Ideal.mem_map_of_mem _ ha), RingHom.comp_apply])
    (by rw [IsScalarTower.algebraMap_apply R₀ A B_A a]
        exact Ideal.isRegular_algebraMap_affineBlowup.left)
  let _ : Algebra B₀ B_A := φ.toRingHom.toAlgebra
  have hcomm (r : R₀) : algebraMap B₀ B_A (algebraMap R₀ B₀ r) =
      algebraMap A B_A (algebraMap R₀ A r) :=
    (φ.commutes r).trans (IsScalarTower.algebraMap_apply R₀ A B_A r)
  refine ⟨‹_›, ⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, s, hs, rfl⟩; change IsUnit (algebraMap B₀ B_A (algebraMap R₀ B₀ s)); rw [hcomm]
    exact (IsLocalization.map_units A (⟨s, hs⟩ : p₀.primeCompl)).map (algebraMap A B_A)
  · intro z
    obtain ⟨k, y', hy', hzy'⟩ :=
      (Ideal.mem_affineBlowup_iff (Ideal.mem_map_of_mem (algebraMap R₀ A) ha)).mp z.property
    rw [← Ideal.map_pow, IsLocalization.mem_map_algebraMap_iff p₀.primeCompl A] at hy'
    obtain ⟨⟨⟨y, hy⟩, s⟩, hsy⟩ := hy'
    have hinv : algebraMap R₀ (Localization.Away a) a ^ k *
        (IsLocalization.Away.invSelf a ^ k * algebraMap R₀ _ y) = algebraMap R₀ _ y := by
      rw [← mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, one_mul]
    let w₀ : B₀ := ⟨_, (Ideal.mem_affineBlowup_iff ha).mpr ⟨k, y, hy, hinv⟩⟩
    have hw₀ : algebraMap R₀ B₀ a ^ k * w₀ = algebraMap R₀ B₀ y := Subtype.ext hinv
    refine ⟨(w₀, ⟨algebraMap R₀ B₀ s.val, s.val, s.property, rfl⟩),
      ((Ideal.isRegular_algebraMap_affineBlowup (I := I₀.map (algebraMap R₀ A))
        (a := algebraMap R₀ A a) (S := Localization.Away (algebraMap R₀ A a))).pow k).left ?_⟩
    change algebraMap A B_A (algebraMap R₀ A a) ^ k *
        (z * algebraMap B₀ B_A (algebraMap R₀ B₀ s.val)) =
      algebraMap A B_A (algebraMap R₀ A a) ^ k * algebraMap B₀ B_A w₀
    rw [hcomm s.val, show algebraMap A B_A (algebraMap R₀ A a) ^ k *
        (z * algebraMap A B_A (algebraMap R₀ A s.val)) =
        (algebraMap A B_A (algebraMap R₀ A a) ^ k * z) *
          algebraMap A B_A (algebraMap R₀ A s.val) by ring,
      show algebraMap A B_A (algebraMap R₀ A a) ^ k * z = algebraMap A B_A y' from
        Subtype.ext hzy', ← map_mul, hsy, ← hcomm y, ← hw₀, map_mul, map_pow, hcomm a]
  · intro b₁ b₂ heq
    obtain ⟨k₁, r₁, _, hb₁⟩ := (Ideal.mem_affineBlowup_iff ha).mp b₁.property
    obtain ⟨k₂, r₂, _, hb₂⟩ := (Ideal.mem_affineBlowup_iff ha).mp b₂.property
    let k := k₁ + k₂
    have hb₁' : algebraMap R₀ B₀ a ^ k * b₁ = algebraMap R₀ B₀ (a ^ k₂ * r₁) := Subtype.ext <| by
      change algebraMap R₀ (Localization.Away a) a ^ (k₁ + k₂) * b₁.val =
        algebraMap R₀ (Localization.Away a) (a ^ k₂ * r₁)
      rw [pow_add, mul_comm (algebraMap R₀ _ a ^ k₁), mul_assoc, hb₁, ← map_pow, ← map_mul]
    have hb₂' : algebraMap R₀ B₀ a ^ k * b₂ = algebraMap R₀ B₀ (a ^ k₁ * r₂) := Subtype.ext <| by
      change algebraMap R₀ (Localization.Away a) a ^ (k₁ + k₂) * b₂.val =
        algebraMap R₀ (Localization.Away a) (a ^ k₁ * r₂)
      rw [pow_add, mul_assoc, hb₂, ← map_pow, ← map_mul]
    have hr_eq : algebraMap A B_A (algebraMap R₀ A (a ^ k₂ * r₁)) =
        algebraMap A B_A (algebraMap R₀ A (a ^ k₁ * r₂)) := by
      rw [← hcomm, ← hcomm, ← hb₁', ← hb₂', map_mul, map_mul]
      exact congrArg (algebraMap B₀ B_A (algebraMap R₀ B₀ a ^ k) * ·) heq
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalization.eq_iff_exists
      (Submonoid.powers (algebraMap R₀ A a)) _).mp (congrArg Subtype.val hr_eq)
    simp only [← map_pow, ← map_mul] at hm
    obtain ⟨s, hs⟩ := (IsLocalization.eq_iff_exists p₀.primeCompl A).mp hm
    refine ⟨⟨algebraMap R₀ B₀ s.val, s.val, s.property, rfl⟩,
      ((Ideal.isRegular_algebraMap_affineBlowup (I := I₀) (a := a)
        (S := Localization.Away a)).pow (m + k)).left ?_⟩
    change algebraMap R₀ B₀ a ^ (m + k) * (algebraMap R₀ B₀ s.val * b₁) =
      algebraMap R₀ B₀ a ^ (m + k) * (algebraMap R₀ B₀ s.val * b₂)
    rw [show algebraMap R₀ B₀ a ^ (m + k) * (algebraMap R₀ B₀ s.val * b₁) =
          algebraMap R₀ B₀ (s.val * (a ^ m * (a ^ k₂ * r₁))) by
          rw [pow_add, map_mul, map_mul, map_pow, ← hb₁']; ring,
        show algebraMap R₀ B₀ a ^ (m + k) * (algebraMap R₀ B₀ s.val * b₂) =
          algebraMap R₀ B₀ (s.val * (a ^ m * (a ^ k₁ * r₂))) by
          rw [pow_add, map_mul, map_mul, map_pow, ← hb₂']; ring, hs]

private lemma isRegularRing_affineBlowup_atPrime {A : Type u} [CommRing A] [IsRegularLocalRing A]
    (J : Ideal A) [IsRegularLocalRing (A ⧸ J)] {a' : A} (ha' : a' ∈ J) :
    IsRegularRing (J.affineBlowup a' (Localization.Away a')) := by
  let B_A := J.affineBlowup a' (Localization.Away a')
  have : IsNoetherianRing B_A := by
    classical
    obtain ⟨t, ht⟩ := J.fg_of_isNoetherianRing
    have hfg : B_A.FG := ⟨t.image (fun z ↦ (divBy z a' : Localization.Away a')), by
      dsimp only [B_A]; rw [Ideal.affineBlowup_eq_adjoin_of_span_eq ht, Finset.coe_image]⟩
    have : Algebra.FiniteType A B_A := ⟨B_A.fg_top.mpr hfg⟩
    exact Algebra.FiniteType.isNoetherianRing A B_A
  refine isRegularRing_iff.mpr fun P hP_prime ↦ ?_
  by_cases ha'0 : a' = 0
  · subst ha'0
    have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (0 : A)) (0 : A)
    rw [map_zero, isUnit_zero_iff] at hu
    have : Subsingleton (Localization.Away (0 : A)) := subsingleton_of_zero_eq_one hu
    have : Subsingleton B_A := inferInstance
    exact False.elim (hP_prime.ne_top (Subsingleton.elim P ⊤))
  · obtain ⟨d, r, x, hr, hx_span, hx_rank, hJ⟩ := Ideal.exists_regularSystem_of_quotient J
    let s : Fin r → A := fun k ↦ x (Fin.castLE hr k)
    have hs_span : Ideal.span (Set.range s) = J := by
      rw [hJ]; congr 1; ext z; simp only [Set.mem_range, Set.mem_image, Set.mem_ofPred_eq, s]
      exact ⟨fun ⟨k, hk⟩ ↦ ⟨Fin.castLE hr k, k.isLt, hk⟩, fun ⟨j, hj, hzj⟩ ↦ ⟨⟨j.val, hj⟩, hzj⟩⟩
    let pt : Spec (.of B_A) := (⟨P, hP_prime⟩ : PrimeSpectrum B_A)
    let ι' := affineBlowupι (Localization.Away a') ha'
    obtain ⟨k, pt_k, hpt_k⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_opensRange_affineBlowupι (I := J) hs_span).ge
        (show ι' pt ∈ (⊤ : (Proj (reesAlgebra.grade J)).Opens) from trivial))
    have : IsRegularRing (J.affineBlowup (s k) (Localization.Away (s k))) :=
      IsRegularLocalRing.isRegularRing_affineBlowup_of_regularSystem hr hx_span hx_rank hJ k
    let ι_k := affineBlowupι (Localization.Away (s k))
      (hs_span ▸ Ideal.subset_span (Set.mem_range_self k))
    have hstalk_proj : IsRegularLocalRing ((Proj (reesAlgebra.grade J)).presheaf.stalk (ι' pt)) :=
      hpt_k ▸ (isRegularLocalRing_stalk_iff_of_isOpenImmersion ι_k pt_k).mpr inferInstance
    exact (isRegularLocalRing_stalk_Spec_iff (.of B_A) pt).mp
      ((isRegularLocalRing_stalk_iff_of_isOpenImmersion ι' pt).mp hstalk_proj)

private lemma isRegularLocalRing_stalk_affine_blowup {X : Scheme.{u}} [IsRegular X]
    (I : X.IdealSheafData) [IsRegular I.subscheme] {U_open : X.Opens} (hU : IsAffineOpen U_open)
    (y : Proj (reesAlgebra.grade (I.ideal ⟨U_open, hU⟩))) :
    IsRegularLocalRing ((Proj (reesAlgebra.grade (I.ideal ⟨U_open, hU⟩))).presheaf.stalk y) := by
  let U : X.affineOpens := ⟨U_open, hU⟩
  let R₀ : Type u := Γ(X, U_open); let I₀ : Ideal R₀ := I.ideal U
  have : IsRegularRing R₀ := IsRegular.component_regular U
  by_cases hxS : hU.fromSpec (Proj.toSpecCoeff (reesAlgebra.grade I₀) y) ∈ I.support
  · let p₀ : Ideal R₀ := (Proj.toSpecCoeff (reesAlgebra.grade I₀) y).asIdeal
    have : p₀.IsPrime := (Proj.toSpecCoeff (reesAlgebra.grade I₀) y).isPrime
    let A : Type u := Localization.AtPrime p₀
    have : IsRegularRing Γ(I.subscheme, I.subschemeι ⁻¹ᵁ U_open) :=
      IsRegular.component_regular ⟨_, hU.preimage I.subschemeι⟩
    have : IsRegularRing (R₀ ⧸ I₀) := .of_ringEquiv (I.subschemeObjIso U).commRingCatIsoToRingEquiv
    have hIp₀ : I₀ ≤ p₀ := by
      change Proj.toSpecCoeff (reesAlgebra.grade I₀) y ∈ PrimeSpectrum.zeroLocus (I₀ : Set R₀)
      rwa [← I.fromSpec_preimage_support hU]
    have : (p₀.map (Ideal.Quotient.mk I₀)).IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    obtain ⟨eQuotA⟩ := localizationAtPrime_quotient_equiv hIp₀
    have : IsRegularLocalRing (A ⧸ I₀.map (algebraMap R₀ A)) := .of_ringEquiv eQuotA.symm
    obtain ⟨⟨a, ha⟩, q, rfl⟩ := TopologicalSpace.Opens.mem_iSup.mp
      ((iSup_opensRange_affineBlowupι (I := I₀) (s := ((↑) : I₀ → R₀))
        (by rw [Subtype.range_coe, Ideal.span_eq])).ge
        (show y ∈ (⊤ : (Proj (reesAlgebra.grade I₀)).Opens) from trivial))
    let ι₀ := affineBlowupι (Localization.Away a) ha
    let B₀ := I₀.affineBlowup a (Localization.Away a)
    have : (PrimeSpectrum.asIdeal q).IsPrime := q.isPrime
    have hq_over : (PrimeSpectrum.asIdeal q).comap (algebraMap R₀ B₀) = p₀ := by
      have hc : (ι₀ ≫ Proj.toSpecCoeff (reesAlgebra.grade I₀)) q =
          Spec.map (CommRingCat.ofHom (algebraMap R₀ B₀)) q := by
        rw [toSpecCoeff_reesAlgebra, affineBlowupι_toSpecZero]
      exact congrArg PrimeSpectrum.asIdeal hc.symm
    let B_A := (I₀.map (algebraMap R₀ A)).affineBlowup (algebraMap R₀ A a)
      (Localization.Away (algebraMap R₀ A a))
    have : IsRegularRing B_A := isRegularRing_affineBlowup_atPrime _ (Ideal.mem_map_of_mem _ ha)
    obtain ⟨_, _⟩ := exists_isLocalization_affineBlowup_atPrime I₀ p₀ ha
    let M₀ := Submonoid.map (algebraMap R₀ B₀).toMonoidHom p₀.primeCompl
    have hdisj : Disjoint (M₀ : Set B₀) (PrimeSpectrum.asIdeal q : Set B₀) := by
      refine Set.disjoint_left.mpr ?_; rintro _ ⟨s, hs, rfl⟩ hsq; exact hs (hq_over ▸ hsq)
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion ι₀ q).mpr
      ((isRegularLocalRing_stalk_Spec_iff (.of B₀) q).mpr
        (isRegularLocalRing_atPrime_of_isLocalization B_A M₀ (PrimeSpectrum.asIdeal q) hdisj))
  · have hnot_zero : Proj.toSpecCoeff (reesAlgebra.grade I₀) y ∉
        PrimeSpectrum.zeroLocus (I₀ : Set R₀) := by rwa [← I.fromSpec_preimage_support hU]
    obtain ⟨a, ha, ha_not⟩ := Set.not_subset.mp
      (hnot_zero : ¬ (I₀ : Set R₀) ⊆ (Proj.toSpecCoeff (reesAlgebra.grade I₀) y).asIdeal)
    let B₀ := I₀.affineBlowup a (Localization.Away a)
    let ι₀ := affineBlowupι (Localization.Away a) ha
    have hy_pre : y ∈ (Proj.toSpecZero (reesAlgebra.grade I₀) ≫
        Spec.map (reesAlgebra.gradeZeroEquiv I₀).toCommRingCatIso.hom) ⁻¹ᵁ
        (PrimeSpectrum.basicOpen a : (Spec (.of R₀)).Opens) := by
      rw [← toSpecCoeff_reesAlgebra]; exact ha_not
    rw [← affineBlowupι_image_basicOpen (Localization.Away a) ha] at hy_pre
    obtain ⟨q, hq_mem, rfl⟩ := hy_pre
    have hq_not : algebraMap R₀ B₀ a ∉ (PrimeSpectrum.asIdeal q : Set B₀) := hq_mem
    have hq_prime : (PrimeSpectrum.asIdeal q).IsPrime := q.isPrime
    let b₀ : B₀ := algebraMap R₀ B₀ a
    have := isLocalization_powers_algebraMap_affineBlowup I₀ a
    have hdisj : Disjoint (Submonoid.powers b₀ : Set B₀) (PrimeSpectrum.asIdeal q : Set B₀) := by
      refine Set.disjoint_left.mpr fun b hb hbQ ↦ ?_
      obtain ⟨n, rfl⟩ := (Submonoid.mem_powers_iff b b₀).mp hb
      exact hq_not (hq_prime.mem_of_pow_mem n hbQ)
    exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion ι₀ q).mpr
      ((isRegularLocalRing_stalk_Spec_iff (.of B₀) q).mpr
        (isRegularLocalRing_atPrime_of_isLocalization (Localization.Away a)
          (Submonoid.powers b₀) (PrimeSpectrum.asIdeal q) hdisj))

/-- *Global blowup of a regular scheme along a regular closed subscheme.* If $X$ and
$V(\mathcal{I})$ are regular schemes, then $\mathrm{Bl}_{\mathcal{I}}(X)$ is a regular scheme. -/
theorem isRegular_blowup_of_isRegular_subscheme {X : Scheme.{u}} [IsRegular X]
    (I : X.IdealSheafData) [IsRegular I.subscheme] : IsRegular I.blowup := by
  have : IsLocallyNoetherian I.blowup := LocallyOfFiniteType.isLocallyNoetherian I.blowupToBase
  refine ⟨fun y ↦ ?_⟩
  obtain ⟨U, hU, hyU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (show I.blowupToBase y ∈ (⊤ : X.Opens) from trivial)
  obtain ⟨y₀, rfl⟩ : y ∈ (I.blowupChart hU).opensRange := I.opensRange_blowupChart hU ▸ hyU
  exact (isRegularLocalRing_stalk_iff_of_isOpenImmersion (I.blowupChart hU) y₀).mpr
    (isRegularLocalRing_stalk_affine_blowup I hU y₀)

/-- If $X$ is regular and $X \setminus V(\mathcal{I})$ is dense, $\pi_{\mathcal{I}}$ is a
modification. -/
theorem isModification_blowupToBase_of_isRegular_subscheme {X : Scheme.{u}} [IsRegular X]
    (I : X.IdealSheafData) (hI : Dense (I.support.compl : Set X)) :
    TauCeti.AlgebraicGeometry.IsModification I.blowupToBase :=
  I.isModification_blowupToBase_of_isLocallyNoetherian hI

/-- *Principalization by blowing up a regular closed subscheme* with dense complement. -/
theorem isPrincipalization_blowupToBase_of_isRegular_subscheme {X : Scheme.{u}} [IsRegular X]
    (I : X.IdealSheafData) [IsRegular I.subscheme] (hI : Dense (I.support.compl : Set X)) :
    IsPrincipalization I I.blowupToBase :=
  have : IsRegular I.blowup := I.isRegular_blowup_of_isRegular_subscheme
  I.isPrincipalization_blowupToBase hI
end GlobalRegularBlowup
end AlgebraicGeometry.Scheme.IdealSheafData

/-! ### 3. Concrete tangent-cone, dual-number, and blowup witnesses over `ℚ` -/
namespace AlgebraicGeometry
/-- The prime ideal $(X) \subset \mathbb{Q}[X]$ of the origin on $\mathbb{A}^1_{\mathbb{Q}}$. -/
@[expose] noncomputable def ratPolyOriginPrime : Ideal ℚ[X] := Ideal.span {Polynomial.X}

/-- Definitional unfolding of `ratPolyOriginPrime` as `Ideal.span {Polynomial.X}`. -/
theorem ratPolyOriginPrime_def : ratPolyOriginPrime = Ideal.span {Polynomial.X} := rfl

/-- $(X) \subset \mathbb{Q}[X]$ is a prime ideal. -/
instance instIsPrimeRatPolyOriginPrime : ratPolyOriginPrime.IsPrime :=
  (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := ℚ))).mpr Polynomial.prime_X

/-- The one-dimensional regular local ring $\mathbb{Q}[X]_{(X)}$. -/
abbrev ratPolyLocX : Type := Localization.AtPrime ratPolyOriginPrime

/-- $\mathbb{Q}[X]_{(X)}$ is a regular local ring. -/
scoped instance instIsRegularLocalRingRatPolyLocX : IsRegularLocalRing ratPolyLocX := inferInstance

/-- $\mathbb{Q}[X]_{(X)}$ has embedding dimension $1$. -/
@[simp, grind =] theorem spanFinrank_maximalIdeal_ratPolyLocX :
    (maximalIdeal ratPolyLocX).spanFinrank = 1 := by
  have hmax : maximalIdeal ratPolyLocX =
      Ideal.span {algebraMap ℚ[X] ratPolyLocX Polynomial.X} := by
    refine Localization.AtPrime.map_eq_maximalIdeal.symm.trans ?_
    exact (congrArg (Ideal.map (algebraMap ℚ[X] ratPolyLocX)) ratPolyOriginPrime_def).trans <| by
      rw [Ideal.map_span, Set.image_singleton]
  have hle1 : (maximalIdeal ratPolyLocX).spanFinrank ≤ 1 := by
    rw [hmax]; simpa using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton _)
  have hne_bot : maximalIdeal ratPolyLocX ≠ ⊥ := fun hbot ↦ by
    have hmem : algebraMap ℚ[X] ratPolyLocX Polynomial.X ∈ maximalIdeal ratPolyLocX := by
      rw [hmax]; exact Ideal.mem_span_singleton_self _
    have hinj : Function.Injective (algebraMap ℚ[X] ratPolyLocX) :=
      IsLocalization.injective ratPolyLocX ratPolyOriginPrime.primeCompl_le_nonZeroDivisors
    exact Polynomial.X_ne_zero (R := ℚ) (hinj ((Ideal.mem_bot.mp (hbot ▸ hmem)).trans
      (map_zero _).symm))
  have hpos : 0 < (maximalIdeal ratPolyLocX).spanFinrank :=
    Nat.pos_of_ne_zero fun h0 ↦ hne_bot <| by
      obtain ⟨x, hx⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
        (maximalIdeal ratPolyLocX).fg_of_isNoetherianRing 0).mp h0.le
      simpa using hx.symm
  omega

/-- The tangent cone algebra of $\mathbb{Q}[X]_{(X)}$ is a one-variable polynomial algebra over its
residue field. -/
theorem exists_tangentConeAlgEquiv_ratPolyLocX : Nontrivial ratPolyLocX ∧
      Nonempty (MvPolynomial (Fin 1) (ratPolyLocX ⧸ maximalIdeal ratPolyLocX) ≃ₐ[
        ratPolyLocX ⧸ maximalIdeal ratPolyLocX] (maximalIdeal ratPolyLocX).AssociatedGraded) := by
  obtain ⟨x, hx_span⟩ := (Submodule.FG.spanFinrank_le_iff_exists_fin_generating_family
    (maximalIdeal ratPolyLocX).fg_of_isNoetherianRing 1).mp spanFinrank_maximalIdeal_ratPolyLocX.le
  exact ⟨inferInstance, ⟨IsRegularLocalRing.tangentConeAlgEquivMvPolynomial hx_span
    spanFinrank_maximalIdeal_ratPolyLocX⟩⟩

/-- Multiplicativity of `Ideal.localOrder` on $\mathbb{Q}[X]_{(X)}$. -/
theorem localOrder_mul_ratPolyLocX (J₁ J₂ : Ideal ratPolyLocX) :
    (J₁ * J₂).localOrder = J₁.localOrder + J₂.localOrder :=
  Ideal.localOrder_mul J₁ J₂

/-- The square-zero element $\varepsilon := \mathrm{inr}(1) \in
\mathbb{Q}[\varepsilon]/(\varepsilon^2)$. -/
@[expose] def dualNumberEpsRat : TrivSqZeroExt ℚ ℚ := TrivSqZeroExt.inr 1

/-- Definitional unfolding of `dualNumberEpsRat` as `TrivSqZeroExt.inr 1`. -/
theorem dualNumberEpsRat_def : dualNumberEpsRat = TrivSqZeroExt.inr 1 := rfl

/-- On $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$, $(\varepsilon)$ has local order $1$. -/
@[simp, grind =] theorem localOrder_dualNumberEpsRat :
    (Ideal.span {dualNumberEpsRat}).localOrder = 1 := by
  have hmax : maximalIdeal (TrivSqZeroExt ℚ ℚ) = Ideal.span {dualNumberEpsRat} := by
    ext x; rw [TrivSqZeroExt.mem_maximalIdeal_iff, maximalIdeal_eq_bot, Ideal.mem_bot,
      Ideal.mem_span_singleton, dualNumberEpsRat_def]
    exact ⟨fun hx ↦ ⟨TrivSqZeroExt.inl x.snd, by ext <;> simp [hx]⟩, fun ⟨_, hc⟩ ↦ by rw [hc]; simp⟩
  have hsq : maximalIdeal (TrivSqZeroExt ℚ ℚ) ^ 2 = ⊥ := by
    rw [hmax, sq, Ideal.span_singleton_mul_span_singleton, dualNumberEpsRat_def,
      TrivSqZeroExt.inr_mul_inr, Ideal.span_singleton_zero]
  refine le_antisymm ?_ (by rw [← Nat.cast_one, Ideal.natCast_le_localOrder_iff, pow_one, hmax])
  by_contra! hlt
  have h2 : ((2 : ℕ) : ℕ∞) ≤ (Ideal.span {dualNumberEpsRat}).localOrder :=
    Order.add_one_le_of_lt hlt
  rw [Ideal.natCast_le_localOrder_iff, hsq, le_bot_iff, Ideal.span_singleton_eq_bot,
    dualNumberEpsRat_def] at h2
  exact one_ne_zero (by simpa using congrArg TrivSqZeroExt.snd h2 : (1 : ℚ) = 0)

/-- On $\mathbb{Q}[\varepsilon]/(\varepsilon^2)$, $(\varepsilon^2) = 0$ has local order $\top$. -/
@[simp, grind =] theorem localOrder_sq_dualNumberEpsRat :
    (Ideal.span {dualNumberEpsRat * dualNumberEpsRat}).localOrder = ⊤ := by
  rw [dualNumberEpsRat_def, TrivSqZeroExt.inr_mul_inr, Ideal.span_singleton_zero,
    Ideal.localOrder_bot]

/-- Witness that `[IsRegularLocalRing R]` is necessary in `localOrder_span_singleton_mul`. -/
theorem dualNumberLocalOrder_not_mul : Nontrivial (TrivSqZeroExt ℚ ℚ) ∧
      (Ideal.span {dualNumberEpsRat * dualNumberEpsRat}).localOrder ≠
        (Ideal.span {dualNumberEpsRat}).localOrder +
          (Ideal.span {dualNumberEpsRat}).localOrder := by
  refine ⟨inferInstance, ?_⟩
  rw [localOrder_sq_dualNumberEpsRat, localOrder_dualNumberEpsRat]; decide

/-- The ideal sheaf of $V(X_0, X_1)$ in $\mathbb{A}^2_{\mathbb{Q}} =
\mathrm{Spec}\,\mathbb{Q}[X_0, X_1]$. -/
@[expose] noncomputable def affinePlaneOriginIdealSheaf :
    (Spec (.of (MvPolynomial (Fin 2) ℚ))).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop
    ((Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℚ)).map
      (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom)

/-- Definitional unfolding of `affinePlaneOriginIdealSheaf`. -/
theorem affinePlaneOriginIdealSheaf_def :
    affinePlaneOriginIdealSheaf = Scheme.IdealSheafData.ofIdealTop
      ((Ideal.span {X 0, X 1} : Ideal (MvPolynomial (Fin 2) ℚ)).map
        (Scheme.ΓSpecIso (.of (MvPolynomial (Fin 2) ℚ))).inv.hom) := rfl

private lemma ker_constantCoeff_fin2_rat :
    RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) = Ideal.span {X 0, X 1} := by
  rw [ker_constantCoeff, idealOfVars]
  congr 1; ext f; simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi.symm; exact Or.inr hi.symm],
    by rintro (rfl | rfl) <;> [exact ⟨0, rfl⟩; exact ⟨1, rfl⟩]⟩

/-- The closed subscheme $V(X_0, X_1) \subseteq \mathbb{A}^2_{\mathbb{Q}}$ is a regular scheme. -/
scoped instance isRegular_subscheme_affinePlaneOriginIdealSheaf :
    IsRegular affinePlaneOriginIdealSheaf.subscheme := by
  let f : Spec (.of ℚ) ⟶ Spec (.of (MvPolynomial (Fin 2) ℚ)) :=
    Spec.map (CommRingCat.ofHom (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ))
  have : IsClosedImmersion f :=
    IsClosedImmersion.spec_of_surjective _ fun q ↦ ⟨C q, constantCoeff_C (Fin 2) q⟩
  have hker : f.ker = affinePlaneOriginIdealSheaf := by
    rw [Scheme.Hom.ker_Spec_map, CommRingCat.hom_ofHom, ker_constantCoeff_fin2_rat]; rfl
  exact hker ▸ .of_isOpenImmersion (inv f.toImage)

/-- Blowing up $\mathbb{A}^2_{\mathbb{Q}}$ along $V(X_0, X_1)$ produces a regular scheme. -/
scoped instance isRegular_blowup_affinePlaneOriginIdealSheaf :
    IsRegular affinePlaneOriginIdealSheaf.blowup :=
  affinePlaneOriginIdealSheaf.isRegular_blowup_of_isRegular_subscheme

private lemma dense_compl_support_affinePlaneOriginIdealSheaf :
    Dense (affinePlaneOriginIdealSheaf.support.compl :
      Set (Spec (.of (MvPolynomial (Fin 2) ℚ)))) := by
  let R2 : Type := MvPolynomial (Fin 2) ℚ; let X2 := Spec (.of R2)
  let topOpen : X2.affineOpens := ⟨⊤, isAffineOpen_top X2⟩
  refine affinePlaneOriginIdealSheaf.support.compl.isOpen.dense
    ⟨(⊥ : PrimeSpectrum R2), fun hη ↦ ?_⟩
  have hzero := (affinePlaneOriginIdealSheaf.mem_support_iff_of_mem (U := topOpen) trivial).mp hη
  have hX0 : (Scheme.ΓSpecIso (.of R2)).inv (X 0) ∈ affinePlaneOriginIdealSheaf.ideal topOpen := by
    simp only [affinePlaneOriginIdealSheaf, topOpen, Scheme.IdealSheafData.ofIdealTop_ideal,
      homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, Ideal.map_id]
    exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_insert _ _))
  have hnb := (X2.mem_zeroLocus_iff _ (⊥ : PrimeSpectrum R2)).mp hzero _ hX0
  rw [basicOpen_eq_of_affine] at hnb; exact hnb (X_ne_zero 0)

/-- $\mathrm{Bl}_{(X_0, X_1)}(\mathbb{A}^2_{\mathbb{Q}}) \to \mathbb{A}^2_{\mathbb{Q}}$ is a
modification. -/
theorem isModification_blowupToBase_affinePlaneOriginIdealSheaf :
    TauCeti.AlgebraicGeometry.IsModification affinePlaneOriginIdealSheaf.blowupToBase :=
  affinePlaneOriginIdealSheaf.isModification_blowupToBase_of_isRegular_subscheme
    dense_compl_support_affinePlaneOriginIdealSheaf

/-- $\mathrm{Bl}_{(X_0, X_1)}(\mathbb{A}^2_{\mathbb{Q}}) \to \mathbb{A}^2_{\mathbb{Q}}$ is a
principalization of $(X_0, X_1)$. -/
theorem isPrincipalization_blowupToBase_affinePlaneOriginIdealSheaf :
    IsPrincipalization affinePlaneOriginIdealSheaf affinePlaneOriginIdealSheaf.blowupToBase :=
  affinePlaneOriginIdealSheaf.isPrincipalization_blowupToBase_of_isRegular_subscheme
    dense_compl_support_affinePlaneOriginIdealSheaf

/-- $\mathrm{Bl}_{(X_0, X_1)}(\mathbb{A}^2_{\mathbb{Q}}) \to \mathbb{A}^2_{\mathbb{Q}}$ is not an
isomorphism of schemes. -/
theorem not_isIso_blowupToBase_affinePlaneOriginIdealSheaf :
    ¬ IsIso affinePlaneOriginIdealSheaf.blowupToBase := by
  rw [affinePlaneOriginIdealSheaf.isIso_blowupToBase_iff]; intro hCart
  let R2 : CommRingCat := .of (MvPolynomial (Fin 2) ℚ)
  let P₀ : Ideal R2 := (maximalIdeal ℚ).comap (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ)
  have : P₀.IsPrime := Ideal.IsPrime.comap _
  have hP₀_eq : (P₀ : Ideal (MvPolynomial (Fin 2) ℚ)) = Ideal.span {X 0, X 1} := by
    dsimp only [P₀]
    rw [maximalIdeal_eq_bot, ← RingHom.ker_eq_comap_bot, ker_constantCoeff_fin2_rat]
  have hCart' : (Scheme.IdealSheafData.ofIdealTop
      (P₀.map (Scheme.ΓSpecIso R2).inv.hom)).IsEffectiveCartier := by
    rwa [show P₀ = (Ideal.span {X 0, X 1} : Ideal R2) from hP₀_eq]
  obtain ⟨r, _, hspan⟩ :=
    Scheme.IdealSheafData.IsEffectiveCartier.exists_map_algebraMap_eq_span_singleton
      (R := R2) (J := P₀) hCart' P₀
  let LocP := Localization.AtPrime P₀
  have hle1 : (maximalIdeal LocP).spanFinrank ≤ 1 := by
    rw [Localization.AtPrime.map_eq_maximalIdeal.symm, hspan]
    simpa using Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton r)
  have hdim2 : ringKrullDim LocP = 2 := by
    change ringKrullDim (Localization.AtPrime
      ((maximalIdeal ℚ).comap (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ))) = 2
    rw [TauCeti.ringKrullDim_localization_comap_mvPolynomial_constantCoeff,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin]; rfl
  have hreg : ((maximalIdeal LocP).spanFinrank : WithBot ℕ∞) = 2 :=
    IsRegularLocalRing.spanFinrank_maximalIdeal.trans hdim2
  have hrank2 : (maximalIdeal LocP).spanFinrank = 2 := by exact_mod_cast hreg
  omega
end AlgebraicGeometry
