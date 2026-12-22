module

public import PaperLib.AlgebraicGeometry.ParahoricFlag.ProjQuotient
public import Mathlib.RingTheory.Extension.Presentation.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.RegularLocalRing.Polynomial
public import TauCeti.RingTheory.CohenMacaulay.Presentation
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.KrullDimension.Presentation
public import TauCeti.RingTheory.SerreCondition.Normal

import TauCeti.RingTheory.MvPolynomial.Ideal

/-!
# Projective Complete Intersections

This module proves the complete-intersection theorem (`completeIntersection_properties`): for
`2 ≤ d ≤ M`, a homogeneous complete intersection `X = Proj (k[X₀, …, X_M] ⧸ (f₁, …, f_{M-d}))`
defined by positive-degree homogeneous polynomials whose standard affine charts have Krull
dimension `≤ d` and satisfy Serre's condition `(R₁)` is projective over `k`, normal,
Cohen–Macaulay, integral, and of topological Krull dimension `d`.

The integrality argument uses Serre's criterion on the homogeneous coordinate ring `S` itself:
since the irrelevant maximal ideal has height `≥ d + 1 ≥ 3`, every height-`≤ 1` prime of `S`
misses some `X_i`, hence inherits regularity from the affine chart `A_i` via the Laurent-cone
isomorphism `S_{X_i} ≃ₐ[k] A_i[T, T⁻¹]`.
-/

public section

open CategoryTheory AlgebraicGeometry HomogeneousLocalization MvPolynomial
open scoped DirectSum

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry.Parahoric

universe u

section CompleteIntersection

variable {k : Type u} [Field k]

private theorem map_C_eq_ker_mapRingHom {A : Type u} [CommRing A] (r : Ideal A) :
    r.map Polynomial.C = RingHom.ker (Polynomial.mapRingHom (Ideal.Quotient.mk r)) := by
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
      Ideal.Quotient.eq_zero_iff_mem.mpr ha, map_zero]
  · intro f hf
    rw [RingHom.mem_ker, Polynomial.coe_mapRingHom] at hf
    rw [f.as_sum_support_C_mul_X_pow]
    refine Ideal.sum_mem _ fun n _ => Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
    have hcoeff := congrArg (fun p => p.coeff n) hf
    rw [Polynomial.coeff_map, Polynomial.coeff_zero] at hcoeff
    exact Ideal.Quotient.eq_zero_iff_mem.mp hcoeff

private theorem isPrime_map_C {A : Type u} [CommRing A] (r : Ideal A) [r.IsPrime] :
    (r.map Polynomial.C).IsPrime := by
  rw [map_C_eq_ker_mapRingHom]
  exact RingHom.ker_isPrime _

private theorem C_mem_map_C_iff {A : Type u} [CommRing A] (r : Ideal A) (a : A) :
    Polynomial.C a ∈ r.map Polynomial.C ↔ a ∈ r := by
  rw [map_C_eq_ker_mapRingHom, RingHom.mem_ker, Polynomial.coe_mapRingHom, Polynomial.map_C,
    Polynomial.C_eq_zero, Ideal.Quotient.eq_zero_iff_mem]

private theorem mem_idealOfVars_iff_eval_zero {σ : Type*} (p : MvPolynomial σ k) :
    p ∈ idealOfVars σ k ↔ eval (0 : σ → k) p = 0 := by
  rw [← MvPolynomial.ker_constantCoeff, RingHom.mem_ker, MvPolynomial.eval_zero]

/-- If `A` satisfies Serre's `(R₁)`, then `A[X]` satisfies `(R₁)`. -/
theorem satisfiesSerreR_one_polynomial {A : Type u} [CommRing A]
    (hR : Ring.SatisfiesSerreR 1 A) : Ring.SatisfiesSerreR 1 (Polynomial A) := by
  rw [Ring.satisfiesSerreR_iff] at hR ⊢
  intro p hp hht
  let q := p.comap Polynomial.C
  have hq_ht : q.height ≤ p.height := by
    have hmap_le : q.map Polynomial.C ≤ p := Ideal.map_comap_le
    refine le_trans ?_ (Ideal.height_mono hmap_le)
    let f : PrimeSpectrum A → PrimeSpectrum (Polynomial A) := fun r =>
      ⟨r.asIdeal.map Polynomial.C, by
        have _ : r.asIdeal.IsPrime := r.isPrime
        exact isPrime_map_C r.asIdeal⟩
    have hinj : Function.Injective f := by
      intro r₁ r₂ h
      ext a
      have h1 := congrArg (fun P : PrimeSpectrum (Polynomial A) => Polynomial.C a ∈ P.asIdeal) h
      simpa [f, C_mem_map_C_iff] using h1
    have hmono : Monotone f := fun _ _ h => Ideal.map_mono h
    have hst := hmono.strictMono_of_injective hinj
    change (⟨q, inferInstance⟩ : PrimeSpectrum A).asIdeal.height ≤
      (f ⟨q, inferInstance⟩).asIdeal.height
    rw [PrimeSpectrum.height_eq_orderHeight, PrimeSpectrum.height_eq_orderHeight]
    exact Order.height_le_height_apply_of_strictMono f hst ⟨q, inferInstance⟩
  have _ : IsRegularLocalRing (Localization.AtPrime q) := hR q (hq_ht.trans hht)
  let S := Polynomial (Localization.AtPrime q)
  let pc := Submonoid.map Polynomial.C.toMonoidHom q.primeCompl
  let _ : Algebra (Polynomial A) S := Polynomial.algebra A (Localization.AtPrime q)
  have _ : IsLocalization pc S := Polynomial.isLocalization _ _
  let pS := p.map (algebraMap (Polynomial A) S)
  have disj : Disjoint (pc : Set (Polynomial A)) (p : Set (Polynomial A)) :=
    Set.disjoint_left.mpr fun _ ⟨a, ha, hfa⟩ hp_mem =>
      ha (show Polynomial.C a ∈ p from hfa.symm ▸ hp_mem)
  have _ : pS.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint pc _ _ hp disj
  have _ : IsLocalization.AtPrime (Localization.AtPrime pS) p := by
    convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization pc
      (Localization.AtPrime pS) pS
    exact (IsLocalization.under_map_of_isPrime_disjoint pc _ hp disj).symm
  have eq : pS.comap Polynomial.C = IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
    rw [← IsLocalization.map_under q.primeCompl _ (pS.comap Polynomial.C),
      ← IsLocalization.map_under q.primeCompl _
        (IsLocalRing.maximalIdeal (Localization.AtPrime q))]
    simp only [Ideal.comap_comap, S, pS]
    rw [← Polynomial.algebraMap_eq (R := Localization.AtPrime q),
      ← IsScalarTower.algebraMap_eq A (Localization.AtPrime q)
        (Polynomial (Localization.AtPrime q)),
      IsScalarTower.algebraMap_eq A (Polynomial A) (Polynomial (Localization.AtPrime q)),
      ← Ideal.comap_comap, ← Ideal.under_def (Polynomial A),
      IsLocalization.under_map_of_isPrime_disjoint pc _ hp disj]
    simp [q, IsLocalization.AtPrime.under_maximalIdeal (Localization.AtPrime q) q]
  have _ := Polynomial.isRegularLocalRing_localization_atPrime_of_comap_eq_maximalIdeal
    (Localization.AtPrime q) pS eq
  exact IsRegularLocalRing.of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime pS)
      (Localization.AtPrime p)).toRingEquiv

/-- Ring isomorphisms preserve Serre's `(R₁)`. -/
theorem satisfiesSerreR_one_of_ringEquiv {A B : Type u} [CommRing A] [CommRing B]
    (e : A ≃+* B)
    (hR : Ring.SatisfiesSerreR 1 A) : Ring.SatisfiesSerreR 1 B := by
  rw [Ring.satisfiesSerreR_iff] at hR ⊢
  intro q hq hqht
  let q' := q.map (e.symm : B →+* A)
  have _ : q'.IsPrime := Ideal.map_isPrime_of_equiv e.symm
  have hq'ht : q'.height ≤ 1 := by
    rw [e.symm.height_map]
    exact hqht
  have _ := hR q' hq'ht
  have hmap_pc : Submonoid.map e.symm.toMonoidHom q.primeCompl = q'.primeCompl := by
    ext x
    simp only [Submonoid.mem_map, Ideal.mem_primeCompl_iff]
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      obtain ⟨z, hz, hzy⟩ := (Ideal.mem_map_iff_of_surjective _ e.symm.surjective).mp hmem
      exact hy (e.symm.injective hzy ▸ hz)
    · intro hx
      refine ⟨e x, fun hy => hx ?_, e.symm_apply_apply x⟩
      rw [← e.symm_apply_apply x]
      exact Ideal.mem_map_of_mem (e.symm : B →+* A) hy
  let eloc : Localization.AtPrime q ≃+* Localization.AtPrime q' :=
    IsLocalization.ringEquivOfRingEquiv (Localization.AtPrime q) (Localization.AtPrime q')
      e.symm hmap_pc
  exact IsRegularLocalRing.of_ringEquiv eloc.symm

/-- Canonical `k`-algebra isomorphism `(k[X₀, …, X_M] ⧸ I)_{X_i} ≃ₐ[k] A_i[T, T⁻¹]`, where
`A_i = k[Y₀, …, Y_{M-1}] ⧸ I|_{X_i = 1}`. -/
noncomputable def coneAwayEquivLaurent {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) (i : Fin (M + 1)) :
    Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) ≃ₐ[k]
      Localization.Away (Polynomial.X :
        Polynomial (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))) := by
  let S := MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal
  let Ai := MvPolynomial (Fin M) k ⧸
    I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))
  let L := Localization.Away (Polynomial.X : Polynomial Ai)
  let T : L := algebraMap (Polynomial Ai) L Polynomial.X
  have hT_unit : IsUnit T := IsLocalization.Away.algebraMap_isUnit Polynomial.X
  let cAi : Ai →ₐ[k] L :=
    (IsScalarTower.toAlgHom k (Polynomial Ai) L).comp (Polynomial.CAlgHom (R := k) (A := Ai))
  let v : Fin (M + 1) → L := i.insertNth 1 fun j => cAi (Ideal.Quotient.mk _ (X j))
  let φ₀ : MvPolynomial (Fin (M + 1)) k →ₐ[k] L :=
    aeval (i.insertNth T fun j => T * cAi (Ideal.Quotient.mk _ (X j)))
  have hφ₀_hom : ∀ (d : ℕ) (p : MvPolynomial (Fin (M + 1)) k), p.IsHomogeneous d →
      φ₀ p = T ^ d * cAi (Ideal.Quotient.mk _ (TauCeti.dehomogenize i p)) := fun d p hp => by
    have hvec : i.insertNth T (fun j => T * cAi (Ideal.Quotient.mk _ (X j))) =
        fun l => T * v l := by
      ext j
      refine Fin.succAboveCases i ?_ (fun l => ?_) j <;> simp [v]
    have hcomp : aeval v p = cAi (Ideal.Quotient.mk _ (TauCeti.dehomogenize i p)) := by
      dsimp only [v]
      rw [← TauCeti.aeval_dehomogenize]
      have heq : (aeval (fun j => cAi (Ideal.Quotient.mk _ (X j)))) =
          cAi.comp (Ideal.Quotient.mkₐ k _) := by
        ext j
        simp
        rfl
      exact AlgHom.congr_fun heq (TauCeti.dehomogenize i p)
    dsimp only [φ₀]
    rw [hvec, ← hcomp]
    simpa [aeval_def] using hp.eval₂_const_mul (algebraMap k L) v T
  have hφ₀_ker : ∀ p ∈ I.toIdeal, φ₀ p = 0 := fun p hp => by
    rw [← sum_homogeneousComponent p, map_sum]
    refine Finset.sum_eq_zero fun d _ => ?_
    have hpd : homogeneousComponent d p ∈ I.toIdeal :=
      homogeneousComponent_mem_of_mem I.isHomogeneous hp d
    have hmem : TauCeti.dehomogenize (R := k) i (homogeneousComponent d p) ∈
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)) :=
      Ideal.mem_map_of_mem (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)) hpd
    rw [hφ₀_hom d _ (homogeneousComponent_isHomogeneous d p),
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, mul_zero]
  let φS : S →ₐ[k] L := Ideal.Quotient.liftₐ I.toIdeal φ₀ hφ₀_ker
  have hφS_Xi : IsUnit (φS (Ideal.Quotient.mk I.toIdeal (X i))) := by
    change IsUnit (φ₀ (X i))
    simpa [φ₀] using hT_unit
  let fwd : Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) →ₐ[k] L :=
    IsLocalization.Away.liftAlgHom (Ideal.Quotient.mk I.toIdeal (X i)) hφS_Xi
  let toAwayS : Ai →ₐ[k] Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) :=
    (IsScalarTower.toAlgHom k (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i)))
      (Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)))).comp
      (I.awayEquivDehomogenize i).symm.toAlgHom
  let ψP : Polynomial Ai →ₐ[k] Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) :=
    Polynomial.eval₂AlgHom toAwayS (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)))
      fun _ => Commute.all _ _
  have hψP_X : IsUnit (ψP Polynomial.X) := by
    simpa [ψP] using IsLocalization.Away.algebraMap_isUnit
      (S := Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)))
      (Ideal.Quotient.mk I.toIdeal (X i))
  let bwd : L →ₐ[k] Localization.Away (Ideal.Quotient.mk I.toIdeal (X i)) :=
    IsLocalization.Away.liftAlgHom Polynomial.X hψP_X
  have hmul : ∀ j : Fin M,
      toAwayS (Ideal.Quotient.mk _ (X j)) *
        algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)) =
      algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j))) := fun j => by
    have hto : toAwayS (Ideal.Quotient.mk _ (X j)) =
        Localization.mk (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j)))
          ⟨Ideal.Quotient.mk I.toIdeal (X i), Submonoid.mem_powers _⟩ := by
      simp [toAwayS, I.awayEquivDehomogenize_symm_mk_X,
        HomogeneousLocalization.algebraMap_apply, Away.val_mk]
    rw [hto, ← Localization.mk_one_eq_algebraMap, Localization.mk_mul,
      ← Localization.mk_one_eq_algebraMap, Localization.mk_eq_mk_iff]
    refine Localization.r_iff_exists.mpr ⟨1, ?_⟩
    dsimp only [Submonoid.coe_mul, Submonoid.coe_one]
    ring
  have hfwd_X : ∀ l : Fin (M + 1),
      fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X l))) = φ₀ (X l) := fun l => by
    change IsLocalization.Away.lift (Ideal.Quotient.mk I.toIdeal (X i)) hφS_Xi
      (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X l))) = φ₀ (X l)
    rw [IsLocalization.Away.lift_eq]
    rfl
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply IsLocalization.algHom_ext (.powers (Polynomial.X : Polynomial Ai))
    apply Polynomial.algHom_ext'
    · apply Ideal.Quotient.algHom_ext
      apply MvPolynomial.algHom_ext
      intro j
      change fwd (bwd (algebraMap (Polynomial Ai) L (Polynomial.C (Ideal.Quotient.mk _ (X j))))) =
        cAi (Ideal.Quotient.mk _ (X j))
      have hb : bwd (algebraMap (Polynomial Ai) L (Polynomial.C (Ideal.Quotient.mk _ (X j)))) =
          toAwayS (Ideal.Quotient.mk _ (X j)) := by
        simp [bwd, ψP]
      rw [hb]
      apply hT_unit.mul_right_cancel
      have hT_eq : fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i))) = T := by
        rw [hfwd_X]; simp [φ₀]
      calc fwd (toAwayS (Ideal.Quotient.mk _ (X j))) * T
          = fwd (toAwayS (Ideal.Quotient.mk _ (X j)) *
              algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i))) := by
            rw [map_mul, hT_eq]
        _ = fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X (i.succAbove j)))) := by
            rw [hmul j]
        _ = T * cAi (Ideal.Quotient.mk _ (X j)) := by
            rw [hfwd_X]; simp [φ₀]
        _ = cAi (Ideal.Quotient.mk _ (X j)) * T := mul_comm _ _
    · change fwd (bwd (algebraMap (Polynomial Ai) L Polynomial.X)) = T
      have hb : bwd (algebraMap (Polynomial Ai) L Polynomial.X) =
          algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)) := by
        simp [bwd, ψP]
      rw [hb, hfwd_X]
      simp [φ₀]
  · apply IsLocalization.algHom_ext (.powers (Ideal.Quotient.mk I.toIdeal (X i)))
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro j
    change bwd (fwd (algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X j)))) =
      algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X j))
    rw [hfwd_X]
    refine Fin.succAboveCases i ?_ (fun l => ?_) j
    · simp [φ₀, T, bwd, ψP]
    · simp only [φ₀, aeval_X, Fin.insertNth_apply_succAbove, map_mul]
      have h1 : bwd T = algebraMap S _ (Ideal.Quotient.mk I.toIdeal (X i)) := by
        simp [T, bwd, ψP]
      have h2 : bwd (cAi (Ideal.Quotient.mk _ (X l))) = toAwayS (Ideal.Quotient.mk _ (X l)) := by
        simp [cAi, bwd, ψP]
      rw [h1, h2, mul_comm, hmul l]

@[simp]
theorem coneAwayEquivLaurent_algebraMap_mk_X {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k)) (i : Fin (M + 1)) :
    coneAwayEquivLaurent I i
        (algebraMap _ _ (Ideal.Quotient.mk I.toIdeal (X i))) =
      algebraMap (Polynomial (MvPolynomial (Fin M) k ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))) _
        Polynomial.X := by
  unfold coneAwayEquivLaurent
  rw [AlgEquiv.ofAlgHom_apply, IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
  change aeval _ (X i) = _
  simp

/-- If `I ⊆ (X₀, …, X_M)` is homogeneous and every chart `A_i` has Krull dimension `≤ d`, then the
homogeneous coordinate ring `k[X₀, …, X_M] ⧸ I` has Krull dimension `≤ d + 1`. -/
theorem ringKrullDim_cone_le {M d : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (hle : I.toIdeal ≤ idealOfVars (Fin (M + 1)) k)
    (hdim : ∀ i : Fin (M + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) ≤ d) :
    ringKrullDim (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal) ≤ (d + 1 : ℕ) := by
  let S := MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal
  have _ : Algebra.FiniteType k S := Algebra.FiniteType.of_surjective
    (Ideal.Quotient.mkₐ k I.toIdeal) Ideal.Quotient.mk_surjective
  have _ : IsJacobsonRing S := isJacobsonRing_of_finiteType (A := k)
  let ev0 : S →ₐ[k] k := Ideal.Quotient.liftₐ I.toIdeal (aeval (0 : Fin (M + 1) → k))
    fun p hp => (mem_idealOfVars_iff_eval_zero p).mp (hle hp)
  let irr : Ideal S := RingHom.ker ev0.toRingHom
  have hirr_max : irr.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap k S r, ev0.commutes r⟩
  have hirr_eq : irr = Ideal.span (Set.range fun i : Fin (M + 1) =>
      Ideal.Quotient.mk I.toIdeal (X i)) := by
    apply le_antisymm
    · intro x hx
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
      have hp : p ∈ idealOfVars (Fin (M + 1)) k := (mem_idealOfVars_iff_eval_zero p).mpr hx
      have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk I.toIdeal) hp
      rwa [idealOfVars, Ideal.map_span, ← Set.range_comp] at hmap
    · rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      change eval (0 : Fin (M + 1) → k) (X i) = 0
      simp
  have haway_dim : ∀ i : Fin (M + 1),
      ringKrullDim (Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))) ≤ (d + 1 : ℕ) := by
    intro i
    let Ai := MvPolynomial (Fin M) k ⧸
      I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))
    have _ : IsNoetherianRing Ai := inferInstance
    rw [ringKrullDim_eq_of_ringEquiv (coneAwayEquivLaurent I i).toRingEquiv]
    have hmono : Monotone (PrimeSpectrum.comap (algebraMap (Polynomial Ai)
        (Localization.Away (Polynomial.X : Polynomial Ai)))) := fun _ _ h => Ideal.comap_mono h
    have h1 : ringKrullDim (Localization.Away (Polynomial.X : Polynomial Ai)) ≤
        ringKrullDim (Polynomial Ai) :=
      Order.krullDim_le_of_strictMono _
        (hmono.strictMono_of_injective (PrimeSpectrum.localization_comap_injective
          (Localization.Away (Polynomial.X : Polynomial Ai))
          (.powers (Polynomial.X : Polynomial Ai))))
    refine h1.trans ?_
    rw [Polynomial.ringKrullDim_of_isNoetherianRing]
    exact (add_le_add (hdim i) le_rfl).trans_eq (by norm_cast)
  refine show (⨆ c : LTSeries (PrimeSpectrum S), (c.length : WithBot ℕ∞)) ≤ _ from iSup_le ?_
  intro c
  rcases Nat.eq_zero_or_pos c.length with h0 | hpos
  · rw [h0]
    exact WithBot.coe_le_coe.mpr zero_le
  by_cases htop : (c (Fin.last c.length)).asIdeal = irr
  · have hlt : (c ⟨c.length - 1, by omega⟩).asIdeal < irr := by
      rw [← htop]
      exact c.strictMono (show (⟨c.length - 1, by omega⟩ : Fin (c.length + 1)) <
        Fin.last c.length by simp [Fin.lt_def]; omega)
    have hnot : ¬ irr ≤ (c ⟨c.length - 1, by omega⟩).asIdeal := hlt.not_ge
    rw [hirr_eq, Ideal.span_le, Set.range_subset_iff] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    let B := Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))
    have hdisj : ∀ j : Fin c.length,
        Disjoint (Submonoid.powers (Ideal.Quotient.mk I.toIdeal (X i)) : Set S)
          (c j.castSucc).asIdeal := fun j => by
      have hle_j : (c j.castSucc).asIdeal ≤ (c ⟨c.length - 1, by omega⟩).asIdeal :=
        c.strictMono.monotone (show j.castSucc ≤ ⟨c.length - 1, by omega⟩ by
          simp [Fin.le_def]; omega)
      exact (Ideal.disjoint_powers_iff_notMem _ (c j.castSucc).isPrime.isRadical).mpr
        (fun hmem => hi (hle_j hmem))
    let qLast : Ideal B := (c ⟨c.length - 1, by omega⟩).asIdeal.map (algebraMap S B)
    have hqLast_prime : qLast.IsPrime :=
      IsLocalization.isPrime_of_isPrime_disjoint _ B _ (c ⟨c.length - 1, by omega⟩).isPrime
        (hdisj ⟨c.length - 1, by omega⟩)
    have hqLast_notMax : ¬ qLast.IsMaximal := by
      intro hmax
      have hu := ((IsLocalization.isMaximal_iff_isMaximal_disjoint B
        (Ideal.Quotient.mk I.toIdeal (X i)) qLast).mp hmax).1
      rw [IsLocalization.under_map_of_isPrime_disjoint (.powers _) B
        (c ⟨c.length - 1, by omega⟩).isPrime (hdisj ⟨c.length - 1, by omega⟩)] at hu
      exact hlt.ne (hu.eq_of_le hirr_max.ne_top hlt.le)
    obtain ⟨mB, hmB_max, hmB_le⟩ := Ideal.exists_le_maximal qLast hqLast_prime.ne_top
    have hqLast_lt : qLast < mB := lt_of_le_of_ne hmB_le fun h => hqLast_notMax (h ▸ hmB_max)
    let c' : LTSeries (PrimeSpectrum B) :=
      { length := c.length
        toFun := fun j =>
          if hj : j.val < c.length then
            ⟨(c ⟨j.val, by omega⟩).asIdeal.map (algebraMap S B),
              IsLocalization.isPrime_of_isPrime_disjoint _ B _ (c ⟨j.val, by omega⟩).isPrime
                (hdisj ⟨j.val, hj⟩)⟩
          else ⟨mB, hmB_max.isPrime⟩
        step := fun j => by
          simp only [Fin.val_castSucc, j.isLt, ↓reduceDIte]
          by_cases hj' : j.val + 1 < c.length
          · simp only [Fin.val_succ, hj', ↓reduceDIte]
            change (c j.castSucc).asIdeal.map (algebraMap S B) <
              (c ⟨j.val + 1, by omega⟩).asIdeal.map (algebraMap S B)
            refine lt_of_le_of_ne (Ideal.map_mono (c.strictMono (by
              simp [Fin.lt_def])).le) fun heq => ?_
            have hu := congrArg (Ideal.under S) heq
            rw [IsLocalization.under_map_of_isPrime_disjoint (.powers _) B
                (c j.castSucc).isPrime (hdisj j),
              IsLocalization.under_map_of_isPrime_disjoint (.powers _) B
                (c ⟨j.val + 1, by omega⟩).isPrime (hdisj ⟨j.val + 1, hj'⟩)] at hu
            exact (c.strictMono (show j.castSucc < ⟨j.val + 1, by omega⟩ by
              simp [Fin.lt_def])).ne (PrimeSpectrum.ext hu)
          · simp only [Fin.val_succ, hj', ↓reduceDIte]
            have hle_last : (c j.castSucc).asIdeal ≤ (c ⟨c.length - 1, by omega⟩).asIdeal :=
              c.strictMono.monotone (show j.castSucc ≤ ⟨c.length - 1, by omega⟩ by
                simp [Fin.le_def]; omega)
            exact lt_of_le_of_lt (Ideal.map_mono hle_last) hqLast_lt }
    exact (Order.LTSeries.length_le_krullDim c').trans (haway_dim i)
  · have hnot : ¬ irr ≤ (c (Fin.last c.length)).asIdeal := fun h =>
      htop (hirr_max.eq_of_le (c (Fin.last c.length)).isPrime.ne_top h).symm
    rw [hirr_eq, Ideal.span_le, Set.range_subset_iff] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    let B := Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))
    have hdisj : ∀ j : Fin (c.length + 1),
        Disjoint (Submonoid.powers (Ideal.Quotient.mk I.toIdeal (X i)) : Set S)
          (c j).asIdeal := fun j =>
      (Ideal.disjoint_powers_iff_notMem _ (c j).isPrime.isRadical).mpr fun hmem =>
        hi (c.strictMono.monotone (Fin.le_last j) hmem)
    let c' : LTSeries (PrimeSpectrum B) :=
      { length := c.length
        toFun := fun j => ⟨(c j).asIdeal.map (algebraMap S B),
          IsLocalization.isPrime_of_isPrime_disjoint _ B _ (c j).isPrime (hdisj j)⟩
        step := fun j => by
          change (c j.castSucc).asIdeal.map (algebraMap S B) <
            (c j.succ).asIdeal.map (algebraMap S B)
          refine lt_of_le_of_ne (Ideal.map_mono (c.strictMono j.castSucc_lt_succ).le)
            fun heq => ?_
          have hu := congrArg (Ideal.under S) heq
          rw [IsLocalization.under_map_of_isPrime_disjoint (.powers _) B
              (c j.castSucc).isPrime (hdisj j.castSucc),
            IsLocalization.under_map_of_isPrime_disjoint (.powers _) B
              (c j.succ).isPrime (hdisj j.succ)] at hu
          exact (c.strictMono j.castSucc_lt_succ).ne (PrimeSpectrum.ext hu) }
    exact (Order.LTSeries.length_le_krullDim c').trans (haway_dim i)

private theorem eq_zero_of_mul_eq_zero_of_graded_zero_unit {S : Type u} [CommRing S] [Algebra k S]
    (𝒜 : ℕ → Submodule k S) [GradedAlgebra 𝒜]
    (h0 : Function.Surjective (algebraMap k (𝒜 0)))
    {s x : S} (hs0_ne : (DirectSum.decompose 𝒜 s 0 : S) ≠ 0) (hsx : s * x = 0) : x = 0 := by
  classical
  obtain ⟨c, hc⟩ := h0 (DirectSum.decompose 𝒜 s 0)
  have hc_ne : c ≠ 0 := fun h => hs0_ne (by rw [← hc, h, map_zero]; rfl)
  have hs0_eq : (DirectSum.decompose 𝒜 s 0 : S) = algebraMap k S c := by
    rw [← hc]; rfl
  by_contra hx_ne
  have hsupp_ne : (DirectSum.decompose 𝒜 x).support.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hsum := DirectSum.sum_support_decompose 𝒜 x
    rw [h, Finset.sum_empty] at hsum
    exact hx_ne hsum.symm
  let e := (DirectSum.decompose 𝒜 x).support.min' hsupp_ne
  have he_mem : e ∈ (DirectSum.decompose 𝒜 x).support := Finset.min'_mem _ hsupp_ne
  have he_min : ∀ d ∈ (DirectSum.decompose 𝒜 x).support, e ≤ d :=
    fun d hd => Finset.min'_le _ d hd
  have hxe_ne : (DirectSum.decompose 𝒜 x e : S) ≠ 0 := by
    intro h0'
    exact (DFinsupp.mem_support_toFun _ _).mp he_mem (Subtype.ext h0')
  have hzero : GradedRing.proj 𝒜 e (s * x) = 0 := by
    rw [hsx, map_zero]
  have hprod : GradedRing.proj 𝒜 e (s * x) =
      (DirectSum.decompose 𝒜 s 0 : S) * (DirectSum.decompose 𝒜 x e : S) := by
    have hdecomp : s * x = ∑ a ∈ (DirectSum.decompose 𝒜 s).support,
        ∑ b ∈ (DirectSum.decompose 𝒜 x).support,
          (DirectSum.decompose 𝒜 s a : S) * (DirectSum.decompose 𝒜 x b : S) := by
      conv_lhs => rw [← DirectSum.sum_support_decompose 𝒜 s,
        ← DirectSum.sum_support_decompose 𝒜 x]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    have h0_mem : (0 : ℕ) ∈ (DirectSum.decompose 𝒜 s).support :=
      (DFinsupp.mem_support_toFun (DirectSum.decompose 𝒜 s) 0).mpr fun h =>
        hs0_ne (congrArg Subtype.val h)
    rw [hdecomp, map_sum, Finset.sum_eq_single 0]
    · rw [map_sum, Finset.sum_eq_single e]
      · have hmem : (DirectSum.decompose 𝒜 s 0 : S) * (DirectSum.decompose 𝒜 x e : S) ∈
            𝒜 (0 + e) :=
          SetLike.mul_mem_graded (DirectSum.decompose 𝒜 s 0).property
              (DirectSum.decompose 𝒜 x e).property
        rw [zero_add] at hmem
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem]
      · intro b _ hbe
        have hmem : (DirectSum.decompose 𝒜 s 0 : S) * (DirectSum.decompose 𝒜 x b : S) ∈
            𝒜 (0 + b) :=
          SetLike.mul_mem_graded (DirectSum.decompose 𝒜 s 0).property
              (DirectSum.decompose 𝒜 x b).property
        rw [zero_add] at hmem
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem hbe]
      · intro he_not; exact absurd he_mem he_not
    · intro a _ ha0
      rw [map_sum]
      refine Finset.sum_eq_zero fun b hb => ?_
      have hmem : (DirectSum.decompose 𝒜 s a : S) * (DirectSum.decompose 𝒜 x b : S) ∈
          𝒜 (a + b) :=
        SetLike.mul_mem_graded (DirectSum.decompose 𝒜 s a).property
            (DirectSum.decompose 𝒜 x b).property
      have hne : a + b ≠ e := by have := he_min b hb; omega
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hmem hne]
    · intro h0_not; exact absurd h0_mem h0_not
  rw [hprod, hs0_eq] at hzero
  have hmul0 : algebraMap k S c⁻¹ * (algebraMap k S c * (DirectSum.decompose 𝒜 x e : S)) = 0 := by
    rw [hzero, mul_zero]
  rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one, one_mul] at hmul0
  exact hxe_ne hmul0

/-- Every element of `S = k[X₀, …, X_M] ⧸ I` outside the irrelevant ideal `S₊` is a nonzerodivisor
on `S` (its degree-zero component lies in `kˣ`). -/
theorem eq_zero_of_mul_eq_zero_of_notMem_span_mk_X {M : ℕ}
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    {s x : MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal}
    (hs : s ∉ Ideal.span (Set.range fun i : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X i)))
    (hsx : s * x = 0) : x = 0 := by
  classical
  let S := MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal
  let irr : Ideal S :=
    Ideal.span (Set.range fun i : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X i))
  have hs0_ne : (DirectSum.decompose I.quotientGrading s 0 : S) ≠ 0 := by
    intro h0
    apply hs
    have hsum := DirectSum.sum_support_decompose I.quotientGrading s
    rw [← hsum]
    refine Ideal.sum_mem irr fun d _ => ?_
    rcases eq_or_ne d 0 with rfl | hd
    · rw [h0]; exact irr.zero_mem
    · have hmem : (DirectSum.decompose I.quotientGrading s d : S) ∈
          HomogeneousIdeal.irrelevant I.quotientGrading := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne _ (DirectSum.decompose I.quotientGrading s d).property hd]
      exact I.irrelevant_le_span_range_mk_X hmem
  exact eq_zero_of_mul_eq_zero_of_graded_zero_unit I.quotientGrading
    I.surjective_algebraMap_quotientGrading_zero hs0_ne hsx

/-- **Complete Intersection Theorem**: for `2 ≤ d ≤ M`, a homogeneous complete intersection
`X = Proj (k[X₀, …, X_M] ⧸ (f₁, …, f_{M-d}))` defined by positive-degree homogeneous polynomials
whose standard affine charts have Krull dimension `≤ d` and satisfy Serre's `(R₁)` is projective
over `k`, normal, Cohen–Macaulay, integral, and of topological Krull dimension `d`. -/
theorem completeIntersection_properties {M d : ℕ} (hd : 2 ≤ d) (hdM : d ≤ M)
    (fs : Fin (M - d) → MvPolynomial (Fin (M + 1)) k)
    (hdeg : ∀ j, ∃ e : ℕ, 0 < e ∧ (fs j).IsHomogeneous e)
    (I : HomogeneousIdeal (homogeneousSubmodule (Fin (M + 1)) k))
    (hI : I.toIdeal = Ideal.span (Set.range fs))
    (hdim : ∀ i : Fin (M + 1),
      ringKrullDim (MvPolynomial (Fin M) k ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) ≤ d)
    (hR1 : ∀ i : Fin (M + 1),
      Ring.SatisfiesSerreR 1
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))) :
    (Proj I.quotientGrading).IsProjectiveOver k ∧
      TauCeti.AlgebraicGeometry.IsNormalScheme (Proj I.quotientGrading) ∧
      (Proj I.quotientGrading).IsCohenMacaulay ∧
      IsIntegral (Proj I.quotientGrading) ∧
      topologicalKrullDim (Proj I.quotientGrading) = (d : WithBot ℕ∞) ∧
      IsDomain (MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal) := by
  let S := MvPolynomial (Fin (M + 1)) k ⧸ I.toIdeal
  have hI_le : I.toIdeal ≤ idealOfVars (Fin (M + 1)) k := by
    rw [hI, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    obtain ⟨e, he, hhom⟩ := hdeg j
    change fs j ∈ idealOfVars (Fin (M + 1)) k
    rw [mem_idealOfVars_iff_eval_zero]
    have h0 : eval (0 : Fin (M + 1) → k) (fs j) =
        (0 : k) ^ e * eval (0 : Fin (M + 1) → k) (fs j) := by
      simpa using hhom.eval_smul (0 : k) (0 : Fin (M + 1) → k)
    rw [zero_pow he.ne', zero_mul] at h0
    exact h0
  have hS_dim : ringKrullDim S ≤ (d + 1 : ℕ) := ringKrullDim_cone_le I hI_le hdim
  -- Presentation of each chart `A_i` by `M` variables and `M - d` relations
  let Pchart (i : Fin (M + 1)) :
      Algebra.Presentation k (MvPolynomial (Fin M) k ⧸
        I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))
        (Fin M) (Fin (M - d)) :=
    { __ := Algebra.Generators.ofSurjective
        (fun j : Fin M => Ideal.Quotient.mk
          (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) (X j))
        (by
          have heq : (aeval (fun j : Fin M =>
              Ideal.Quotient.mk
                (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))
                (X j))) =
              Ideal.Quotient.mkₐ k
                (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) := by
            ext j; simp
          rw [heq]
          exact Ideal.Quotient.mk_surjective)
      relation := fun j => TauCeti.dehomogenize i (fs j)
      span_range_relation_eq_ker := by
        have heq : (aeval (fun j : Fin M =>
            Ideal.Quotient.mk
              (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))
              (X j))) =
            Ideal.Quotient.mkₐ k
              (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) := by
          ext j; simp
        rw [Algebra.Generators.ker_eq_ker_aeval_val]
        change Ideal.span (Set.range (TauCeti.dehomogenize i ∘ fs)) =
          RingHom.ker (aeval (fun j : Fin M =>
            Ideal.Quotient.mk
              (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))
              (X j))).toRingHom
        rw [heq]
        change Ideal.span (Set.range (TauCeti.dehomogenize i ∘ fs)) =
          RingHom.ker (Ideal.Quotient.mk
            (I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))))
        rw [Ideal.mk_ker, hI, Ideal.map_span, ← Set.range_comp]
        rfl }
  have hPchart_dim : ∀ i, (Pchart i).dimension = d := fun i => by
    simp only [Algebra.Presentation.dimension, Nat.card_fin]
    omega
  have hchart_CM : ∀ i : Fin (M + 1),
      TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) := fun i => by
    refine TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ => ?_
    exact (Pchart i).isCohenMacaulay_localization (by simp)
      (by rw [hPchart_dim i]; exact hdim i) p
  -- Presentation of the cone `S` by `M + 1` variables and `M - d` relations
  let Pcone : Algebra.Presentation k S (Fin (M + 1)) (Fin (M - d)) :=
    { __ := Algebra.Generators.ofSurjective
        (fun j : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X j))
        (by
          have heq : (aeval (fun j : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X j))) =
              Ideal.Quotient.mkₐ k I.toIdeal := by ext j; simp
          rw [heq]
          exact Ideal.Quotient.mk_surjective)
      relation := fs
      span_range_relation_eq_ker := by
        have heq : (aeval (fun j : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X j))) =
            Ideal.Quotient.mkₐ k I.toIdeal := by ext j; simp
        rw [Algebra.Generators.ker_eq_ker_aeval_val]
        change Ideal.span (Set.range fs) =
          RingHom.ker (aeval (fun j : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X j))).toRingHom
        rw [heq]
        change Ideal.span (Set.range fs) = RingHom.ker (Ideal.Quotient.mk I.toIdeal)
        rw [Ideal.mk_ker, hI] }
  have hPcone_dim : Pcone.dimension = d + 1 := by
    simp only [Algebra.Presentation.dimension, Nat.card_fin]
    omega
  have hS_CM : TauCeti.Ring.IsCohenMacaulay S :=
    TauCeti.Ring.isCohenMacaulay_iff_forall_localization.mpr fun p _ =>
      Pcone.isCohenMacaulay_localization (by simp; omega) (by rw [hPcone_dim]; exact hS_dim) p
  -- Cone satisfies `(R₁)` because `ht(S₊) ≥ d + 1 ≥ 3`
  let irr : Ideal S :=
    Ideal.span (Set.range fun i : Fin (M + 1) => Ideal.Quotient.mk I.toIdeal (X i))
  have hirr_max : irr.IsMaximal := by
    let ev0 : S →ₐ[k] k := Ideal.Quotient.liftₐ I.toIdeal (aeval (0 : Fin (M + 1) → k))
      fun p hp => (mem_idealOfVars_iff_eval_zero p).mp (hI_le hp)
    have hker : RingHom.ker ev0.toRingHom = irr := by
      apply le_antisymm
      · intro x hx
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hmap := Ideal.mem_map_of_mem (Ideal.Quotient.mk I.toIdeal)
          ((mem_idealOfVars_iff_eval_zero p).mpr hx)
        rwa [idealOfVars, Ideal.map_span, ← Set.range_comp] at hmap
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        change eval (0 : Fin (M + 1) → k) (X i) = 0
        simp
    rw [← hker]
    exact RingHom.ker_isMaximal_of_surjective _ fun r => ⟨algebraMap k S r, ev0.commutes r⟩
  have hS_R1 : Ring.SatisfiesSerreR 1 S := by
    rw [Ring.satisfiesSerreR_iff]
    intro p hp hht
    have hnot : ¬ irr ≤ p := fun hle_p => by
      have heq : p = irr := (hirr_max.eq_of_le hp.ne_top hle_p).symm
      have hht_irr := Pcone.dimension_le_height_of_isMaximal irr
      rw [hPcone_dim, ← heq] at hht_irr
      have h3 : (3 : ℕ∞) ≤ p.height :=
        le_trans (by exact_mod_cast (show 3 ≤ d + 1 by omega)) hht_irr
      have h31 : (3 : ℕ∞) ≤ 1 := h3.trans hht
      norm_cast at h31
    dsimp only [irr] at hnot
    rw [Ideal.span_le, Set.range_subset_iff] at hnot
    push Not at hnot
    obtain ⟨i, hi⟩ := hnot
    let B := Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))
    have hdisj : Disjoint (Submonoid.powers (Ideal.Quotient.mk I.toIdeal (X i)) : Set S) p :=
      (Ideal.disjoint_powers_iff_notMem _ hp.isRadical).mpr hi
    have hB_R1 : Ring.SatisfiesSerreR 1 B := by
      let LP := Localization.Away (Polynomial.X :
        Polynomial (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))))
      have _ : IsNoetherianRing LP :=
        IsLocalization.isNoetherianRing
          (.powers (Polynomial.X :
            Polynomial (MvPolynomial (Fin M) k ⧸
              I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))))
          LP inferInstance
      have _ : IsNoetherianRing B :=
        IsLocalization.isNoetherianRing (.powers (Ideal.Quotient.mk I.toIdeal (X i))) B
          inferInstance
      exact satisfiesSerreR_one_of_ringEquiv (coneAwayEquivLaurent I i).symm.toRingEquiv
        ((satisfiesSerreR_one_polynomial (hR1 i)).localization (.powers Polynomial.X) _)
    let pB := p.map (algebraMap S B)
    have _ : pB.IsPrime := IsLocalization.isPrime_of_isPrime_disjoint _ B p hp hdisj
    have hpB_ht : pB.height ≤ 1 := by
      rw [IsLocalization.height_map_of_disjoint (.powers _) p hdisj]
      exact hht
    have _ : IsRegularLocalRing (Localization.AtPrime pB) :=
      (Ring.satisfiesSerreR_iff.mp hB_R1) pB hpB_ht
    have hpB_under : pB.under S = p :=
      IsLocalization.under_map_of_isPrime_disjoint (.powers _) B hp hdisj
    have _ : IsLocalization.AtPrime (Localization.AtPrime pB) p := by
      convert IsLocalization.isLocalization_isLocalization_atPrime_isLocalization
        (M := Submonoid.powers (Ideal.Quotient.mk I.toIdeal (X i))) (Localization.AtPrime pB) pB
      exact hpB_under.symm
    exact IsRegularLocalRing.of_ringEquiv
      (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime pB)
        (Localization.AtPrime p)).toRingEquiv
  -- By Serre's criterion on `S`, `S_{S₊}` is a domain; since `S ↪ S_{S₊}` is injective, `S` is too
  have hS_S2 : Module.SatisfiesSerreS 2 S S :=
    (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp hS_CM) 2
  have _ : irr.IsPrime := hirr_max.isPrime
  have hS_loc_dom : IsDomain (Localization.AtPrime irr) :=
    ((TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      |>.mpr ⟨hS_R1, hS_S2⟩) irr).1
  have hinj_irr : Function.Injective (algebraMap S (Localization.AtPrime irr)) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨⟨s, hs⟩, hsx⟩ := (IsLocalization.map_eq_zero_iff irr.primeCompl _ x).mp hx
    exact eq_zero_of_mul_eq_zero_of_notMem_span_mk_X I hs hsx
  have hS_dom : IsDomain S := hinj_irr.isDomain (algebraMap S (Localization.AtPrime irr))
  have hirr_ne : HomogeneousIdeal.irrelevant I.quotientGrading ≠ ⊥ := by
    intro hbot
    have hirr0 : irr = ⊥ := by
      rw [eq_bot_iff, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hx : Ideal.Quotient.mk I.toIdeal (X i) ∈
          HomogeneousIdeal.irrelevant I.quotientGrading := by
        rw [HomogeneousIdeal.mem_irrelevant_iff, GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne _ (I.mk_X_mem_quotientGrading i) one_ne_zero]
      change Ideal.Quotient.mk I.toIdeal (X i) ∈
        (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal at hx
      rwa [hbot, HomogeneousIdeal.toIdeal_bot] at hx
    have hht_irr := Pcone.dimension_le_height_of_isMaximal irr
    rw [hPcone_dim, hirr0, Ideal.height_bot] at hht_irr
    norm_cast at hht_irr
  -- Assemble all 5 properties of `Proj I.quotientGrading`
  let U : Fin (M + 1) → (Proj I.quotientGrading).Opens :=
    fun i => Proj.basicOpen I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
  have hcov : TopologicalSpace.IsOpenCover U := I.iSup_basicOpen_eq_top
  let 𝒰 := (Proj I.quotientGrading).openCoverOfIsOpenCover U hcov
  have hproj : (Proj I.quotientGrading).IsProjectiveOver k := isProjectiveOver_projQuotient I
  have hcm : (Proj I.quotientGrading).IsCohenMacaulay := by
    rw [Scheme.isCohenMacaulay_iff_openCover 𝒰]
    intro i
    have _ := hchart_CM i
    have _ : TauCeti.Ring.IsCohenMacaulay
        (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))) :=
      (I.awayEquivDehomogenize i).symm.toRingEquiv.isCohenMacaulay
    have _ : (Spec (.of
        (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))))).IsCohenMacaulay :=
      (Scheme.isCohenMacaulay_Spec_iff _).mpr inferInstance
    let eOpen := Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos
    exact @Scheme.IsCohenMacaulay.of_isOpenImmersion _ _ eOpen.hom
      (IsOpenImmersion.of_isIso eOpen.hom) _
  have hnorm : TauCeti.AlgebraicGeometry.IsNormalScheme (Proj I.quotientGrading) := by
    rw [TauCeti.AlgebraicGeometry.isNormalScheme_iff_openCover 𝒰]
    intro i
    have hS2_i : Module.SatisfiesSerreS 2
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) :=
      (TauCeti.Ring.isCohenMacaulay_iff_forall_satisfiesSerreS.mp (hchart_CM i)) 2
    have hnorm_Ai : TauCeti.AlgebraicGeometry.IsNormalScheme (Scheme.Spec.obj (Opposite.op (.of
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))))) := by
      change TauCeti.AlgebraicGeometry.IsNormalScheme (Spec (.of
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))))
      rw [TauCeti.AlgebraicGeometry.isNormalScheme_Spec_iff_forall_localization]
      exact (
  TauCeti.forall_isDomain_and_isIntegrallyClosed_iff_satisfiesSerreR_one_and_satisfiesSerreS_two
      ).mpr ⟨hR1 i, hS2_i⟩
    let eSpec :=
      Scheme.Spec.mapIso (I.awayEquivDehomogenize i).symm.toRingEquiv.toCommRingCatIso.op
    let eOpen := Proj.basicOpenIsoSpec I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))
      (I.mk_X_mem_quotientGrading i) one_pos
    exact @TauCeti.AlgebraicGeometry.IsNormalScheme.of_isOpenImmersion _ _
      (eOpen.hom ≫ eSpec.hom) (IsOpenImmersion.of_isIso (eOpen.hom ≫ eSpec.hom)) hnorm_Ai
  have hint : IsIntegral (Proj I.quotientGrading) :=
    Proj.isIntegral_of_isDomain I.quotientGrading hirr_ne
  have hdim_eq : topologicalKrullDim (Proj I.quotientGrading) = (d : WithBot ℕ∞) := by
    apply le_antisymm
    · have h1 := (Proj.topologicalKrullDim_add_one_le_ringKrullDim I.quotientGrading).trans hS_dim
      cases hval : topologicalKrullDim (Proj I.quotientGrading) with
      | bot => exact bot_le
      | coe n =>
        rw [hval] at h1
        have h1' : n + 1 ≤ (d : ℕ∞) + 1 := by exact_mod_cast h1
        cases n with
        | top => simp at h1'
        | coe m =>
          have h2 : m + 1 ≤ d + 1 := by exact_mod_cast h1'
          exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))
    · have hne_coord : ∃ i : Fin (M + 1), Ideal.Quotient.mk I.toIdeal (X i) ≠ 0 := by
        by_contra hall
        push Not at hall
        apply hirr_ne
        rw [eq_bot_iff]
        change (HomogeneousIdeal.irrelevant I.quotientGrading).toIdeal ≤
          (⊥ : HomogeneousIdeal I.quotientGrading).toIdeal
        rw [HomogeneousIdeal.toIdeal_bot]
        refine I.irrelevant_le_span_range_mk_X.trans ?_
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        exact Ideal.mem_bot.mpr (hall i)
      obtain ⟨i, hi_ne⟩ := hne_coord
      have hnt_B : Nontrivial (Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))) := by
        refine ⟨0, 1, fun h01 => ?_⟩
        have h10 : algebraMap S (Localization.Away (Ideal.Quotient.mk I.toIdeal (X i))) 1 = 0 := by
          rw [map_one]; exact h01.symm
        obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.map_eq_zero_iff
          (.powers (Ideal.Quotient.mk I.toIdeal (X i))) _ (1 : S)).mp h10
        rw [mul_one] at hn
        exact hi_ne (eq_zero_of_pow_eq_zero hn)
      have hnt_Ai : Nontrivial
          (MvPolynomial (Fin M) k ⧸
            I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) := by
        by_contra hsub
        rw [not_nontrivial_iff_subsingleton] at hsub
        have _ : Subsingleton (Localization.Away (Polynomial.X :
            Polynomial (MvPolynomial (Fin M) k ⧸
              I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))))) :=
          inferInstance
        exact not_subsingleton_iff_nontrivial.mpr hnt_B
          ((coneAwayEquivLaurent I i).toEquiv.subsingleton)
      obtain ⟨m, hm⟩ := Ideal.exists_maximal
        (MvPolynomial (Fin M) k ⧸
          I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i)))
      have hm_ht : (d : WithBot ℕ∞) ≤
          ringKrullDim (MvPolynomial (Fin M) k ⧸
            I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) := by
        have h1 := (Pchart i).dimension_le_height_of_isMaximal m
        rw [hPchart_dim i] at h1
        exact (WithBot.coe_le_coe.mpr h1).trans Ideal.height_le_ringKrullDim_of_isPrime
      have hopen : IsOpenImmersion (Proj.awayι I.quotientGrading
          (Ideal.Quotient.mk I.toIdeal (X i)) (I.mk_X_mem_quotientGrading i) one_pos) :=
        inferInstance
      have hle := hopen.base_open.isInducing.topologicalKrullDim_le
      have hspec : topologicalKrullDim
          (Spec (.of (Away I.quotientGrading (Ideal.Quotient.mk I.toIdeal (X i))))) =
          ringKrullDim (MvPolynomial (Fin M) k ⧸
            I.toIdeal.map (RingHomClass.toRingHom (TauCeti.dehomogenize (R := k) i))) := by
        change topologicalKrullDim (PrimeSpectrum _) = _
        rw [PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim,
          ringKrullDim_eq_of_ringEquiv (I.awayEquivDehomogenize i).toRingEquiv]
      exact hm_ht.trans (hspec ▸ hle)
  exact ⟨hproj, hnorm, hcm, hint, hdim_eq, hS_dom⟩

end CompleteIntersection

end AlgebraicGeometry.Parahoric
