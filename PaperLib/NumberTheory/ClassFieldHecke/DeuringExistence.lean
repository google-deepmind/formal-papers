/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.DeuringReduction
public import PaperLib.NumberTheory.ClassFieldHecke.IdealAction
import Mathlib.AlgebraicGeometry.EllipticCurve.IsomOfJ
import Mathlib.AlgebraicGeometry.EllipticCurve.ModelsWithJ
import Mathlib.FieldTheory.Finite.Extension
import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.AlgebraicGeometry.EllipticCurve.GaloisDescent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Differential
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Descent
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Naturality
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Twist.Descent

/-!
# Deuring's Existence Theorem over Finite Fields

This module proves `nonempty_curveFiber_of_fundamental`: for every ordinary Frobenius trace `t`
(`p ∤ t`, `t² < 4 q`) and fundamental discriminant `D_K` with `f² D_K = 4 q - t²`, there exists
an elliptic curve `W / F` with `W.frobeniusTrace = t` and `endDiscr W = D_K`, so
`IdealAction.curveFiber F t D_K` is nonempty.
-/

open WeierstrassCurve TauCeti TauCeti.Isogeny TauCeti.BurnsideMass TauCeti.EndomorphismOrder
  TauCeti.IdealAction TauCeti.DeuringReduction
open scoped WeierstrassCurve

namespace TauCeti.DeuringExistence

/-! ### 3. Base-Changed Frobenius and Curve Model over `F` -/

/-- For a curve `W` over a finite field `F` with `|F| = p ^ a`, the `a`-fold iterated Frobenius
map on an extension `K` fixes `W⁄K`, and the `a`-fold relative Frobenius isogeny coincides with
`baseChangeFrobenius K W`. -/
private lemma map_iterateFrobenius_baseChange_eq {F K : Type*} [Field F] [Finite F]
    [Field K] [Algebra F K] {p a : ℕ} [ExpChar K p] (hq : Nat.card F = p ^ a)
    (W : WeierstrassCurve F) :
    (W⁄K).map (iterateFrobenius K p a) = W⁄K := by
  let _ := Fintype.ofFinite F
  rw [WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
  congr 1
  ext x
  simp only [RingHom.comp_apply, iterateFrobenius_def, ← map_pow, ← hq,
    Nat.card_eq_fintype_card, FiniteField.pow_card]

private def castCodomain {K : Type*} [Field K] {U V V' : WeierstrassCurve.Affine K}
    (e : V = V') (φ : Isogeny U V) : Isogeny U V' :=
  e ▸ φ

private lemma iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius {F K : Type*}
    [Field F] [Finite F] [Field K] [Algebra F K] {p a : ℕ} [ExpChar K p]
    (hq : Nat.card F = p ^ a) (W : WeierstrassCurve F) :
    have he : (W⁄K).toAffine.map (iterateFrobenius K p a) = (W⁄K).toAffine :=
      congrArg WeierstrassCurve.toAffine (map_iterateFrobenius_baseChange_eq hq W)
    castCodomain he (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a) =
      baseChangeFrobenius K W.toAffine := by
  intro he
  have hcast : ∀ {V : WeierstrassCurve.Affine K}
      (e : (W⁄K).toAffine.map (iterateFrobenius K p a) = V)
      (ψ : Isogeny (W⁄K).toAffine V),
      ψ.fieldPullback V.genericX = (W⁄K).toAffine.genericX ^ p ^ a →
      ψ.fieldPullback V.genericY = (W⁄K).toAffine.genericY ^ p ^ a →
      castCodomain e (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a) = ψ := by
    rintro _ rfl ψ hX hY
    change iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a = ψ
    have hfp :
        (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback.toRingHom =
          ψ.fieldPullback.toRingHom :=
      WeierstrassCurve.Affine.FunctionField.ringHom_ext
        (fun c ↦ by
          change (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback
              (algebraMap K _ c) = ψ.fieldPullback (algebraMap K _ c)
          simp only [AlgHom.commutes])
        (by
          change (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback _ =
            ψ.fieldPullback _
          rw [fieldPullback_iterateRelativeFrobeniusIsogeny_genericX, hX])
        (by
          change (iterateRelativeFrobeniusIsogeny p (W⁄K).toAffine a).fieldPullback _ =
            ψ.fieldPullback _
          rw [fieldPullback_iterateRelativeFrobeniusIsogeny_genericY, hY])
    exact Isogeny.ext (AlgHom.ext fun x ↦ by
      rw [← fieldPullback_algebraMap, ← fieldPullback_algebraMap]
      exact RingHom.congr_fun hfp _)
  exact hcast he (baseChangeFrobenius K W.toAffine)
    (by rw [fieldPullback_baseChangeFrobenius_genericX, hq])
    (by rw [fieldPullback_baseChangeFrobenius_genericY, hq])

/-- Given a CM curve `(W_bar, φ_bar)` over `Kbar := AlgebraicClosure F` satisfying
`φ_bar² - b φ_bar + c = 0` with `f² (4 c - b²) = 4 |F| - t²`, `p ∤ t`, there is `W₁ / F`,
an aut `u` of `W₁⁄Kbar`, and `φ₁ ∈ End(W₁⁄Kbar)` with `φ₁² - b φ₁ + c = 0` where
`varCh u ∘ baseChangeFrobenius Kbar W₁ = u₀ • 1 + f • φ₁` (`2 u₀ = t - f b`). -/
private theorem exists_model_and_aut_comp_frobenius {F : Type*} [Field F] [Finite F]
    {p a : ℕ} (hp : p.Prime) [CharP F p] (hq : Nat.card F = p ^ a)
    {t b c : ℤ} {f : ℕ} (ht : ¬ (p : ℤ) ∣ t) (hf : 0 < f)
    (hdisc : b ^ 2 < 4 * c) (hnorm : (f : ℤ) ^ 2 * (4 * c - b ^ 2) = 4 * (p ^ a : ℤ) - t ^ 2)
    (W_bar : WeierstrassCurve (AlgebraicClosure F)) [W_bar.IsElliptic]
    (φ_bar : Hom W_bar.toAffine W_bar.toAffine)
    (hφ_bar : φ_bar ^ 2 - b • φ_bar + c • 1 = 0) :
    let Kbar := AlgebraicClosure F
    let u₀ : ℤ := (t - (f : ℤ) * b) / 2
    ∃ (W₁ : WeierstrassCurve F) (_ : W₁.IsElliptic)
      (u : VariableChange Kbar) (hu : u • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine)
      (φ₁ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine),
      φ₁ ^ 2 - b • φ₁ + c • 1 = 0 ∧
      Hom.ofIsogeny ((variableChangeIsogeny u hu).comp (baseChangeFrobenius Kbar W₁.toAffine)) =
        u₀ • 1 + (f : ℤ) • φ₁ := by
  classical
  let Kbar := AlgebraicClosure F
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  have _ : ExpChar Kbar p := ExpChar.prime hp
  have hpar : 2 ∣ (t - (f : ℤ) * b) := by
    have h4 : 4 ∣ (t - (f : ℤ) * b) * (t + (f : ℤ) * b) :=
      ⟨(p ^ a : ℤ) - (f : ℤ) ^ 2 * c, by linarith⟩
    have h2 : (2 : ℤ) ∣ (t - (f : ℤ) * b) * (t + (f : ℤ) * b) := dvd_trans (by decide) h4
    rcases Int.prime_two.dvd_or_dvd h2 with h | h
    · exact h
    · obtain ⟨k, hk⟩ := h
      exact ⟨k - (f : ℤ) * b, by linarith⟩
  let u₀ : ℤ := (t - (f : ℤ) * b) / 2
  have hu₀ : 2 * u₀ = t - (f : ℤ) * b := Int.mul_ediv_cancel' hpar
  have hnorm_u : u₀ * (t - u₀) + (f : ℤ) ^ 2 * c = (p ^ a : ℤ) := by
    have h2 : 2 * (t - u₀) = t + (f : ℤ) * b := by linarith
    have h1 : 4 * u₀ * (t - u₀) = t ^ 2 - (f : ℤ) ^ 2 * b ^ 2 := by
      calc 4 * u₀ * (t - u₀) = (2 * u₀) * (2 * (t - u₀)) := by ring
        _ = (t - (f : ℤ) * b) * (t + (f : ℤ) * b) := by rw [hu₀, h2]
        _ = t ^ 2 - (f : ℤ) ^ 2 * b ^ 2 := by ring
    linarith
  -- Pick `φ₀ ∈ {φ_bar, b • 1 - φ_bar}` so `(t - u₀) • 1 - f • φ₀` is separable.
  have hchoose : ∃ φ₀ : Hom W_bar.toAffine W_bar.toAffine,
      φ₀ ^ 2 - b • φ₀ + c • 1 = 0 ∧
      ((t - u₀) • 1 - (f : ℤ) • φ₀).pullbackDifferential
        (WeierstrassCurve.Affine.invariantDifferential W_bar.toAffine) ≠ 0 := by
    let πA : Hom W_bar.toAffine W_bar.toAffine := u₀ • 1 + (f : ℤ) • φ_bar
    let πB : Hom W_bar.toAffine W_bar.toAffine := (t - u₀) • 1 - (f : ℤ) • φ_bar
    have hsum : πA + πB = t • 1 := by
      dsimp only [πA, πB]
      rw [sub_smul]; abel
    have hdiff_ne : (t • (1 : Hom W_bar.toAffine W_bar.toAffine)).pullbackDifferential
        (WeierstrassCurve.Affine.invariantDifferential W_bar.toAffine) ≠ 0 := by
      rw [Hom.one_def, Hom.pullbackDifferential_zsmul_id_invariantDifferential]
      intro h0
      rw [WeierstrassCurve.Affine.zsmul_invariantDifferential_eq_zero_iff] at h0
      exact ht ((CharP.intCast_eq_zero_iff Kbar p t).mp h0)
    have hadd_ne : πA.pullbackDifferential
          (WeierstrassCurve.Affine.invariantDifferential W_bar.toAffine) +
        πB.pullbackDifferential
          (WeierstrassCurve.Affine.invariantDifferential W_bar.toAffine) ≠ 0 := by
      rw [← Hom.pullbackDifferential_add_invariantDifferential, hsum]; exact hdiff_ne
    by_cases hB : πB.pullbackDifferential
        (WeierstrassCurve.Affine.invariantDifferential W_bar.toAffine) ≠ 0
    · exact ⟨φ_bar, hφ_bar, hB⟩
    · push Not at hB
      have hA : πA.pullbackDifferential
          (WeierstrassCurve.Affine.invariantDifferential W_bar.toAffine) ≠ 0 := by
        rw [hB, add_zero] at hadd_ne; exact hadd_ne
      refine ⟨b • 1 - φ_bar, ?_, ?_⟩
      · have hsq : (b • 1 - φ_bar) ^ 2 = (b ^ 2) • 1 - (2 * b) • φ_bar + φ_bar ^ 2 := by
          simp only [sq, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, smul_sub,
            smul_smul, one_mul, mul_one]
          have h2b : (2 * b) • φ_bar = b • φ_bar + b • φ_bar := by rw [two_mul, add_smul]
          rw [h2b]; abel
        calc (b • 1 - φ_bar) ^ 2 - b • (b • 1 - φ_bar) + c • 1
            = φ_bar ^ 2 - b • φ_bar + c • 1 := by
              rw [hsq, smul_sub, smul_smul, ← sq, two_mul, add_smul]
              abel
          _ = 0 := hφ_bar
      · have heq : (t - u₀) • 1 - (f : ℤ) • (b • 1 - φ_bar) = πA := by
          dsimp only [πA]
          have hu_eq : t - u₀ - (f : ℤ) * b = u₀ := by linarith
          rw [smul_sub, smul_smul]
          calc (t - u₀) • (1 : Hom _ _) - (((f : ℤ) * b) • 1 - (f : ℤ) • φ_bar)
              = ((t - u₀) • 1 - ((f : ℤ) * b) • 1) + (f : ℤ) • φ_bar := by abel
            _ = (t - u₀ - (f : ℤ) * b) • 1 + (f : ℤ) • φ_bar := by rw [← sub_smul]
            _ = u₀ • 1 + (f : ℤ) • φ_bar := by rw [hu_eq]
        rwa [heq]
  obtain ⟨φ₀, hφ₀, hπB_diff⟩ := hchoose
  let π₀ : Hom W_bar.toAffine W_bar.toAffine := u₀ • 1 + (f : ℤ) • φ₀
  let π₀' : Hom W_bar.toAffine W_bar.toAffine := (t - u₀) • 1 - (f : ℤ) • φ₀
  have hprod : π₀ * π₀' = (p ^ a : ℤ) • 1 := by
    have hφsq : φ₀ * φ₀ = b • φ₀ - c • 1 := by
      rw [← sq]
      exact eq_sub_of_add_eq (by
        calc φ₀ ^ 2 + c • 1 = φ₀ ^ 2 - b • φ₀ + c • 1 + b • φ₀ := by abel
          _ = b • φ₀ := by rw [hφ₀, zero_add])
    dsimp only [π₀, π₀']
    rw [add_mul, mul_sub, mul_sub, smul_mul_smul_comm, smul_mul_smul_comm, smul_mul_smul_comm,
      smul_mul_smul_comm, one_mul, mul_one, one_mul, hφsq, smul_sub, smul_smul, smul_smul,
      ← sq]
    have hcoeff : (f : ℤ) * (t - u₀) - u₀ * (f : ℤ) - (f : ℤ) ^ 2 * b = 0 := by
      nlinarith [hu₀]
    calc (u₀ * (t - u₀)) • (1 : Hom W_bar.toAffine W_bar.toAffine) -
          (u₀ * (f : ℤ)) • φ₀ +
          (((f : ℤ) * (t - u₀)) • φ₀ -
            (((f : ℤ) ^ 2 * b) • φ₀ - ((f : ℤ) ^ 2 * c) • 1))
        = (u₀ * (t - u₀) + (f : ℤ) ^ 2 * c) • 1 +
            ((f : ℤ) * (t - u₀) - u₀ * (f : ℤ) - (f : ℤ) ^ 2 * b) • φ₀ := by
          simp only [add_smul, sub_smul]; abel
      _ = (p ^ a : ℤ) • 1 := by rw [hnorm_u, hcoeff, zero_smul, add_zero]
  have hπ₀_quad : π₀ ^ 2 - t • π₀ + (p ^ a : ℤ) • 1 = 0 := by
    have hsum : π₀ + π₀' = t • 1 := by dsimp [π₀, π₀']; rw [sub_smul]; abel
    have h1 : π₀ * (π₀ + π₀') = t • π₀ := by rw [hsum, mul_smul_comm, mul_one]
    rw [mul_add, hprod] at h1
    rw [sq]
    calc π₀ * π₀ - t • π₀ + (p ^ a : ℤ) • 1 =
          (π₀ * π₀ + (p ^ a : ℤ) • 1) - t • π₀ := by abel
      _ = 0 := sub_eq_zero.mpr h1
  have hπ₀'_quad : π₀' ^ 2 - t • π₀' + (p ^ a : ℤ) • 1 = 0 := by
    have hsum : π₀ + π₀' = t • 1 := by dsimp [π₀, π₀']; rw [sub_smul]; abel
    have h1 : (π₀ + π₀') * π₀' = t • π₀' := by rw [hsum, smul_mul_assoc, one_mul]
    rw [add_mul, hprod] at h1
    rw [sq]
    calc π₀' * π₀' - t • π₀' + (p ^ a : ℤ) • 1 =
          ((p ^ a : ℤ) • 1 + π₀' * π₀') - t • π₀' := by abel
      _ = 0 := sub_eq_zero.mpr h1
  have hdisc_t : t ^ 2 < 4 * (p ^ a : ℤ) := by nlinarith [sq_pos_of_pos (Int.natCast_pos.mpr hf)]
  have hdeg₀ : (π₀.degree : ℤ) = (p ^ a : ℤ) := degree_eq_of_quadratic hπ₀_quad hdisc_t
  have hdeg₀' : (π₀'.degree : ℤ) = (p ^ a : ℤ) :=
    degree_eq_of_quadratic hπ₀'_quad hdisc_t
  have hπ₀_ne : π₀ ≠ 0 := fun h ↦ by
    rw [h, Hom.degree_zero] at hdeg₀
    exact (pow_pos hp.pos a).ne' (by exact_mod_cast hdeg₀.symm)
  have hπ₀'_ne : π₀' ≠ 0 := fun h ↦ by
    rw [h, Hom.degree_zero] at hdeg₀'
    exact (pow_pos hp.pos a).ne' (by exact_mod_cast hdeg₀'.symm)
  obtain ⟨ι₀, hι₀⟩ := π₀.eq_zero_or_exists_ofIsogeny.resolve_left hπ₀_ne
  obtain ⟨ι₀', hι₀'⟩ := π₀'.eq_zero_or_exists_ofIsogeny.resolve_left hπ₀'_ne
  have hι₀_deg : ι₀.degree = p ^ a := by
    have : (ι₀.degree : ℤ) = (p ^ a : ℤ) := by
      rw [← Hom.degree_ofIsogeny, ← hι₀]; exact hdeg₀
    exact_mod_cast this
  have hι₀'_deg : ι₀'.degree = p ^ a := by
    have : (ι₀'.degree : ℤ) = (p ^ a : ℤ) := by
      rw [← Hom.degree_ofIsogeny, ← hι₀']; exact hdeg₀'
    exact_mod_cast this
  have hι₀'_sep :
      Algebra.IsSeparable ι₀'.fieldPullback.fieldRange W_bar.toAffine.FunctionField := by
    rw [isSeparable_iff_pullbackDifferential_ne_zero, ← Hom.pullbackDifferential_ofIsogeny,
      ← hι₀']
    exact hπB_diff
  have hι₀'_sepDeg : ι₀'.separableDegree = p ^ a := by
    rw [separableDegree_eq_degree_of_isSeparable, hι₀'_deg]
  have hcomp_pa : ι₀.comp ι₀' =
      mulByIntIsogenyOfNeZero W_bar.toAffine
        (pow_ne_zero a (mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← hι₀, ← hι₀', ← Hom.mul_def, hprod,
      ofIsogeny_mulByIntIsogeny]
    rfl
  have hsep_p_le : (mulByIntIsogenyOfNeZero W_bar.toAffine
      (mod_cast hp.ne_zero : (p : ℤ) ≠ 0)).separableDegree ≤ p := by
    rw [← separableDegree_verschiebungIsogeny p W_bar.toAffine]
    have hV := (verschiebungIsogeny p W_bar.toAffine).separableDegree_mul_inseparableDegree
    rw [degree_verschiebungIsogeny] at hV
    exact Nat.le_of_dvd hp.pos ⟨_, hV.symm⟩
  have hι₀_sepDeg : ι₀.separableDegree = 1 := by
    have hmul := congrArg Isogeny.separableDegree hcomp_pa
    rw [separableDegree_comp, hι₀'_sepDeg,
      separableDegree_mulByIntIsogenyOfNeZero_pow] at hmul
    have hle : ι₀.separableDegree * p ^ a ≤ 1 * p ^ a := by
      rw [hmul, one_mul]; exact Nat.pow_le_pow_left hsep_p_le a
    have hle1 : ι₀.separableDegree ≤ 1 := Nat.le_of_mul_le_mul_right hle (pow_pos hp.pos a)
    have hpos : 0 < ι₀.separableDegree := Nat.pos_of_ne_zero (by
      intro h0
      have h := ι₀.separableDegree_mul_inseparableDegree
      rw [h0, zero_mul, hι₀_deg] at h
      exact (pow_pos hp.pos a).ne' h.symm)
    omega
  have hι₀_insep : ι₀.inseparableDegree = p ^ a := by
    have h := ι₀.separableDegree_mul_inseparableDegree
    rwa [hι₀_sepDeg, one_mul, hι₀_deg] at h
  obtain ⟨χ, hχ, -⟩ :=
    existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p ι₀ hι₀_insep
  have _ := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hι₀_insep hχ
  have hχ_deg : χ.degree = 1 := by
    rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hι₀_sepDeg]
  have _ : (W_bar.toAffine.map (iterateFrobenius Kbar p a)).IsElliptic :=
    inferInstanceAs (W_bar.map (iterateFrobenius Kbar p a)).IsElliptic
  obtain ⟨C, hC, hχ_eq⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχ_deg
  have hj_pow : W_bar.j ^ Nat.card F = W_bar.j := by
    have _ : (W_bar.map (iterateFrobenius Kbar p a)).IsElliptic := inferInstance
    have hCE : C • W_bar.map (iterateFrobenius Kbar p a) = W_bar := hC
    have _ : (C • W_bar.map (iterateFrobenius Kbar p a)).IsElliptic := by
      rw [hCE]; infer_instance
    have hj' : (C • W_bar.map (iterateFrobenius Kbar p a)).j = W_bar.j := by
      simp only [hCE]
    rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j, iterateFrobenius_def,
      ← hq] at hj'
    exact hj'
  obtain ⟨j₀, hj₀⟩ := mem_range_algebraMap_of_pow_card_eq hj_pow
  let W₁ : WeierstrassCurve F := WeierstrassCurve.ofJ j₀
  have hW₁_ell : W₁.IsElliptic := inferInstance
  have hW₁_j : (W₁⁄Kbar).j = W_bar.j := by
    change (W₁.map (algebraMap F Kbar)).j = W_bar.j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.ofJ_j, hj₀]
  obtain ⟨C₀, hC₀⟩ :=
    WeierstrassCurve.exists_variableChange_of_j_eq W_bar (W₁⁄Kbar) hW₁_j.symm
  have hC₀_aff : C₀ • W_bar.toAffine = (W₁⁄Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hC₀
  have hC₀_inv : C₀⁻¹ • (W₁⁄Kbar).toAffine = W_bar.toAffine := by
    rw [← hC₀_aff, inv_smul_smul]
  let eC₀ := Hom.ofIsogeny (variableChangeIsogeny C₀ hC₀_aff)
  let eC₀i := Hom.ofIsogeny (variableChangeIsogeny C₀⁻¹ hC₀_inv)
  let φ₁ : Hom (W₁⁄Kbar).toAffine (W₁⁄Kbar).toAffine := eC₀.comp (φ₀.comp eC₀i)
  have hφ₁ : φ₁ ^ 2 - b • φ₁ + c • 1 = 0 := conjugate_quadratic C₀ hC₀_aff hφ₀
  -- Set `u = C₀ * C * (C₀.map σ_q)⁻¹` so `varCh u ∘ Fr = eC₀ ∘ ι₀ ∘ eC₀i`.
  let σq := iterateFrobenius Kbar p a
  have hW₁_fix : (W₁⁄Kbar).map σq = W₁⁄Kbar := map_iterateFrobenius_baseChange_eq hq W₁
  have hC₀σ : (C₀.map σq) • (W_bar.map σq) = W₁⁄Kbar := by
    rw [map_variableChange, hC₀, hW₁_fix]
  have hC₀σi : (C₀.map σq)⁻¹ • (W₁⁄Kbar).toAffine = (W_bar.map σq).toAffine := by
    rw [← congrArg WeierstrassCurve.toAffine hC₀σ, inv_smul_smul]
  let u : VariableChange Kbar := C₀ * C * (C₀.map σq)⁻¹
  have hu : u • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine := by
    dsimp only [u]
    rw [mul_smul, mul_smul, hC₀σi, hC, hC₀_aff]
  have hfr_nat :=
    iterateRelativeFrobeniusIsogeny_comp p (variableChangeIsogeny C₀⁻¹ hC₀_inv) a
  have hfr_W₁ :
      have he : (W₁⁄Kbar).toAffine.map σq = (W₁⁄Kbar).toAffine :=
        congrArg WeierstrassCurve.toAffine hW₁_fix
      castCodomain he (iterateRelativeFrobeniusIsogeny p (W₁⁄Kbar).toAffine a) =
        baseChangeFrobenius Kbar W₁.toAffine :=
    iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius hq W₁
  have hmap_vc : ∀ {V₁ V₂ : WeierstrassCurve.Affine Kbar} (D : VariableChange Kbar)
      (h1 : D • V₁ = V₂) (h2 : D.map σq • V₁.map σq = V₂.map σq),
      (variableChangeIsogeny D h1).map σq = variableChangeIsogeny (D.map σq) h2 := fun D h1 h2 ↦
    map_variableChangeIsogeny σq D h1 h2
  have hconj_isog :
      (variableChangeIsogeny u hu).comp (baseChangeFrobenius Kbar W₁.toAffine) =
        ((variableChangeIsogeny C₀ hC₀_aff).comp ι₀).comp
          (variableChangeIsogeny C₀⁻¹ hC₀_inv) := by
    have he : (W₁⁄Kbar).toAffine.map σq = (W₁⁄Kbar).toAffine :=
      congrArg WeierstrassCurve.toAffine hW₁_fix
    have hC₀m : C₀⁻¹.map σq • (W₁⁄Kbar).toAffine = W_bar.toAffine.map σq := by
      rwa [VariableChange.map_inv]
    have hC₀m' :
        C₀⁻¹.map σq • (W₁⁄Kbar).toAffine.map σq = W_bar.toAffine.map σq := by
      rw [map_variableChange]; exact congrArg (·.map σq) hC₀_inv
    have hcomm_cast :
        (iterateRelativeFrobeniusIsogeny p W_bar.toAffine a).comp
            (variableChangeIsogeny C₀⁻¹ hC₀_inv) =
          (variableChangeIsogeny (C₀⁻¹.map σq) hC₀m).comp
            (baseChangeFrobenius Kbar W₁.toAffine) := by
      rw [← hfr_W₁]
      have h1 : ∀ {V : WeierstrassCurve.Affine Kbar}
          (e : (W₁⁄Kbar).toAffine.map σq = V)
          (ψ : Isogeny (W₁⁄Kbar).toAffine ((W₁⁄Kbar).toAffine.map σq))
          (h1 : C₀⁻¹.map σq • (W₁⁄Kbar).toAffine.map σq = W_bar.toAffine.map σq)
          (h2 : C₀⁻¹.map σq • V = W_bar.toAffine.map σq),
          (variableChangeIsogeny (C₀⁻¹.map σq) h1).comp ψ =
            (variableChangeIsogeny (C₀⁻¹.map σq) h2).comp (castCodomain e ψ) := by
        rintro _ rfl _ _ _; rfl
      rw [hfr_nat, hmap_vc C₀⁻¹ hC₀_inv hC₀m']
      exact h1 he _ hC₀m' hC₀m
    rw [← hχ, ← hχ_eq, comp_assoc, comp_assoc, hcomm_cast, ← comp_assoc, ← comp_assoc,
      variableChangeIsogeny_comp, variableChangeIsogeny_comp]
    have hu_eq : C₀ * C * C₀⁻¹.map σq = u := by
      dsimp only [u]; rw [VariableChange.map_inv, mul_assoc]
    have hvc : variableChangeIsogeny u hu =
        variableChangeIsogeny (C₀ * C * C₀⁻¹.map σq) (by rw [hu_eq]; exact hu) :=
      (variableChangeIsogeny_inj _ _ _ _).2 hu_eq.symm
    exact congrArg (·.comp (baseChangeFrobenius Kbar W₁.toAffine)) hvc
  have hconj_hom :
      Hom.ofIsogeny ((variableChangeIsogeny u hu).comp (baseChangeFrobenius Kbar W₁.toAffine)) =
        u₀ • 1 + (f : ℤ) • φ₁ := by
    rw [hconj_isog, ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, ← hι₀,
      Hom.comp_assoc]
    have hR : eC₀.comp eC₀i = Hom.id (W₁⁄Kbar).toAffine := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_comp]
      have hv : ∀ {D : VariableChange Kbar}
          (hd : D • (W₁⁄Kbar).toAffine = (W₁⁄Kbar).toAffine),
          D = 1 → variableChangeIsogeny D hd = Isogeny.id (W₁⁄Kbar).toAffine := by
        rintro _ hd rfl; exact variableChangeIsogeny_one hd
      rw [hv _ (mul_inv_cancel C₀), Hom.id_def]
    dsimp only [π₀, φ₁, eC₀, eC₀i]
    rw [Hom.add_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add, Hom.comp_zsmul,
      Hom.comp_zsmul, Hom.one_def, Hom.id_comp, hR, ← Hom.one_def]
  exact ⟨W₁, hW₁_ell, u, hu, φ₁, hφ₁, hconj_hom⟩

/-! ### 4. Finite Galois Twist Descent -/

/-- Given a curve `W₁ / F` and a change of variables `u` over `Kbar := AlgebraicClosure F`
stabilizing `W₁⁄Kbar`, there exists a twist `W₂ / F` and `C : VariableChange Kbar` with
`C • (W₂⁄Kbar) = W₁⁄Kbar` such that `u = C * (C.map (iterateFrobenius Kbar p a))⁻¹`. -/
private theorem exists_twist_with_frobenius_eq {F : Type*} [Field F] [Finite F]
    {p a : ℕ} (hp : p.Prime) [CharP F p] (hq : Nat.card F = p ^ a)
    (W₁ : WeierstrassCurve F) [W₁.IsElliptic]
    (u : VariableChange (AlgebraicClosure F))
    (hu : u • (W₁⁄(AlgebraicClosure F)) = W₁⁄(AlgebraicClosure F)) :
    let Kbar := AlgebraicClosure F
    have _ : ExpChar Kbar p := ExpChar.prime (charP_of_injective_ringHom
      (algebraMap F Kbar).injective p |> fun _ ↦ hp)
    ∃ (W₂ : WeierstrassCurve F) (_ : W₂.IsElliptic) (C : VariableChange Kbar),
      C • (W₂⁄Kbar) = W₁⁄Kbar ∧
      u = C * (C.map (iterateFrobenius Kbar p a))⁻¹ := by
  classical
  let Kbar := AlgebraicClosure F
  have _ : Fact p.Prime := ⟨hp⟩
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  have _ : ExpChar Kbar p := ExpChar.prime hp
  let _ := Fintype.ofFinite F
  -- Adjoin the coordinates of `u` to `F` to obtain a finite intermediate field `E₀ ⊆ Kbar`.
  let S : Set Kbar := {(u.u : Kbar), ((u.u⁻¹ : Kbarˣ) : Kbar), u.r, u.s, u.t}
  have hS_fin : S.Finite :=
    (((Set.finite_singleton _).insert _).insert _).insert _ |>.insert _
  have _ : Finite S := hS_fin.to_subtype
  let E₀ : IntermediateField F Kbar := IntermediateField.adjoin F S
  have hE₀_fd : FiniteDimensional F E₀ :=
    IntermediateField.finiteDimensional_adjoin fun x _ ↦ Algebra.IsIntegral.isIntegral x
  have _ : Finite E₀ := Module.finite_of_finite F
  have hu_mem : (u.u : Kbar) ∈ E₀ := IntermediateField.subset_adjoin F S (by simp [S])
  have hui_mem : ((u.u⁻¹ : Kbarˣ) : Kbar) ∈ E₀ :=
    IntermediateField.subset_adjoin F S (by simp [S])
  have hr_mem : u.r ∈ E₀ := IntermediateField.subset_adjoin F S (by simp [S])
  have hs_mem : u.s ∈ E₀ := IntermediateField.subset_adjoin F S (by simp [S])
  have ht_mem : u.t ∈ E₀ := IntermediateField.subset_adjoin F S (by simp [S])
  let u₀_u : E₀ˣ :=
    { val := ⟨(u.u : Kbar), hu_mem⟩
      inv := ⟨((u.u⁻¹ : Kbarˣ) : Kbar), hui_mem⟩
      val_inv := Subtype.ext u.u.mul_inv
      inv_val := Subtype.ext u.u.inv_mul }
  let u₀ : VariableChange E₀ :=
    ⟨u₀_u, ⟨u.r, hr_mem⟩, ⟨u.s, hs_mem⟩, ⟨u.t, ht_mem⟩⟩
  have hu₀_map : u₀.map E₀.val.toRingHom = u := by
    ext <;> rfl
  have hu₀_stab : u₀ • (W₁⁄E₀) = W₁⁄E₀ := by
    have h1 :
        (u₀ • (W₁⁄E₀)).map E₀.val.toRingHom = (W₁⁄E₀).map E₀.val.toRingHom := by
      rw [← map_variableChange, hu₀_map]
      have hW : (W₁⁄E₀).map E₀.val.toRingHom = W₁⁄Kbar := by
        rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
        rfl
      rw [hW, hu]
    exact WeierstrassCurve.map_injective E₀.val.injective h1
  -- Build the finite-order cocycle `g : ℕ → VariableChange E₀` along `φq` on `E₀`.
  let d₀ : ℕ := Module.finrank F E₀
  have hd₀_pos : 0 < d₀ := Module.finrank_pos
  let φq : E₀ ≃ₐ[F] E₀ := FiniteField.frobeniusAlgEquivOfAlgebraic F E₀
  have hφq_pow : φq ^ d₀ = 1 := by
    dsimp only [d₀]
    rw [← FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic F E₀]
    exact pow_orderOf_eq_one φq
  let g : ℕ → VariableChange E₀ := Nat.rec 1 (fun _ acc ↦ u₀ * acc.map φq.toRingHom)
  have hg_zero : g 0 = 1 := rfl
  have hg_succ : ∀ k, g (k + 1) = u₀ * (g k).map φq.toRingHom := fun _ ↦ rfl
  have hg_add : ∀ j k, g (j + k) = g j * (g k).map (φq ^ j : E₀ ≃ₐ[F] E₀).toRingHom := by
    intro j
    induction j with
    | zero =>
      intro k
      simp only [zero_add, hg_zero, one_mul, pow_zero]
      exact (VariableChange.map_id (g k)).symm
    | succ j ih =>
      intro k
      rw [Nat.succ_add, hg_succ, ih k, VariableChange.map_mul, VariableChange.map_map,
        ← mul_assoc, ← hg_succ]
      congr 2
      ext x
      exact congrArg (Subtype.val : E₀ → Kbar) (by
        change φq ((φq ^ j) x) = (φq ^ (j + 1)) x
        rw [pow_succ', AlgEquiv.mul_apply])
  have hg_stab : ∀ k, g k • (W₁⁄E₀) = W₁⁄E₀ := by
    intro k
    induction k with
    | zero => rw [hg_zero, one_smul]
    | succ k ih =>
      rw [hg_succ, mul_smul]
      have hWφ : (W₁⁄E₀).map φq.toRingHom = W₁⁄E₀ :=
        WeierstrassCurve.map_baseChange W₁ φq.toAlgHom
      rw [← hWφ, map_variableChange, ih, hWφ, hu₀_stab]
  -- `N = g d₀` lies in the finite group `VariableChange E₀`, so `N ^ (orderOf N) = 1`.
  let N : VariableChange E₀ := g d₀
  have hfin_vc : Finite (VariableChange E₀) := by
    let e : VariableChange E₀ ≃ E₀ˣ × E₀ × E₀ × E₀ :=
      { toFun := fun C ↦ (C.u, C.r, C.s, C.t)
        invFun := fun p ↦ ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact Finite.of_equiv _ e.symm
  have hr_pos : 0 < orderOf N := orderOf_pos_iff.mpr (isOfFinOrder_of_finite N)
  let r : ℕ := orderOf N
  have hNr : N ^ r = 1 := pow_orderOf_eq_one N
  have hg_mul : ∀ m, g (m * d₀) = N ^ m := by
    intro m
    induction m with
    | zero => simp [hg_zero]
    | succ m ih =>
      rw [Nat.succ_mul, add_comm, hg_add, ih, hφq_pow]
      have hid : (N ^ m).map (1 : E₀ ≃ₐ[F] E₀).toRingHom = N ^ m := VariableChange.map_id _
      rw [hid, pow_succ']
  have hg_d : g (r * d₀) = 1 := by rw [hg_mul, hNr]
  -- Move to the cyclic Galois extension `E := FiniteField.Extension F p (r * d₀)`.
  let d : ℕ := r * d₀
  have _ : NeZero d := ⟨(Nat.mul_pos hr_pos hd₀_pos).ne'⟩
  let E := FiniteField.Extension F p d
  have hd_finrank : Module.finrank F E = d := FiniteField.finrank_extension F p d
  have hdiv : Module.finrank F E₀ ∣ Module.finrank F E := by
    rw [hd_finrank]; exact dvd_mul_left d₀ r
  obtain ⟨ι₀⟩ := FiniteField.nonempty_algHom_of_finrank_dvd hdiv
  let τ : Gal(E/F) := FiniteField.Extension.frob F p d
  have hτ_comm : ∀ x : E₀, τ (ι₀ x) = ι₀ (φq x) := fun x ↦ by
    rw [FiniteField.Extension.frob_apply, Nat.card_eq_fintype_card, ← map_pow]
    rfl
  have hτ_pow_comm : ∀ (k : ℕ) (x : E₀), (τ ^ k) (ι₀ x) = ι₀ ((φq ^ k) x) := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', AlgEquiv.mul_apply, ih, hτ_comm, pow_succ', AlgEquiv.mul_apply]
  have hτ_d : τ ^ d = 1 := by
    ext x
    rw [FiniteField.Extension.frob_iterate_apply, AlgEquiv.one_apply,
      ← FiniteField.natCard_extension F p d]
    let _ := Fintype.ofFinite E
    rw [Nat.card_eq_fintype_card]
    exact FiniteField.pow_card x
  let gE : ℕ → VariableChange E := fun k ↦ (g k).map ι₀.toRingHom
  have hgE_add : ∀ j k, gE (j + k) = gE j * (gE k).map (τ ^ j : Gal(E/F)).toRingHom := by
    intro j k
    dsimp only [gE]
    rw [hg_add j k, VariableChange.map_mul, VariableChange.map_map, VariableChange.map_map]
    congr 2
    ext x
    exact (hτ_pow_comm j x).symm
  have hgE_d : gE d = 1 := by dsimp only [gE, d]; rw [hg_d, VariableChange.map_one]
  have hgE_mod : ∀ k, gE (k % d) = gE k := by
    intro k
    have hdiv_eq : d * (k / d) + k % d = k := Nat.div_add_mod k d
    have hmul_d : ∀ m, gE (m * d) = 1 := by
      intro m
      induction m with
      | zero => simp [gE, hg_zero]
      | succ m ih =>
        rw [Nat.succ_mul, add_comm, hgE_add, hgE_d, ih, one_mul, VariableChange.map_one]
    conv_rhs => rw [← hdiv_eq, mul_comm, hgE_add, hmul_d, one_mul]
    have hpow : τ ^ (k / d * d) = 1 := by rw [mul_comm, pow_mul, hτ_d, one_pow]
    rw [hpow]
    exact (VariableChange.map_id _).symm
  -- Define the Galois 1-cocycle `f : Gal(E/F) → VariableChange E` via `f (τ ^ i) = gE i`.
  have hsurj : ∀ σ : Gal(E/F), ∃ i < d, τ ^ i = σ :=
    FiniteField.Extension.exists_frob_pow_eq F p d
  let idx : Gal(E/F) → ℕ := fun σ ↦ Classical.choose (hsurj σ)
  have hidx_spec : ∀ σ : Gal(E/F), τ ^ idx σ = σ :=
    fun σ ↦ (Classical.choose_spec (hsurj σ)).2
  let f : Gal(E/F) → VariableChange E := fun σ ↦ gE (idx σ)
  have hf_pow : ∀ k, f (τ ^ k) = gE k := by
    intro k
    dsimp only [f]
    have hord_τ : orderOf τ = d := by
      have h1 : τ = FiniteField.frobeniusAlgEquivOfAlgebraic F E := by
        ext x
        rw [FiniteField.Extension.frob_apply, Nat.card_eq_fintype_card]
        rfl
      rw [h1, FiniteField.orderOf_frobeniusAlgEquivOfAlgebraic, hd_finrank]
    have hpow_eq : τ ^ idx (τ ^ k) = τ ^ k := hidx_spec (τ ^ k)
    have hmod_eq : idx (τ ^ k) % d = k % d := by
      have hmod : idx (τ ^ k) ≡ k [MOD orderOf τ] := pow_eq_pow_iff_modEq.mp hpow_eq
      rw [hord_τ] at hmod
      exact hmod
    rw [← hgE_mod (idx (τ ^ k)), hmod_eq, hgE_mod]
  have hf_coc : ∀ σ₁ σ₂ : Gal(E/F),
      f (σ₁ * σ₂) = f σ₁ * (f σ₂).map (σ₁ : E →+* E) := by
    intro σ₁ σ₂
    obtain ⟨i, -, rfl⟩ := hsurj σ₁
    obtain ⟨j, -, rfl⟩ := hsurj σ₂
    rw [← pow_add, hf_pow, hf_pow, hf_pow, hgE_add]
    rfl
  have hf_stab : ∀ σ : Gal(E/F), f σ • (W₁⁄E) = W₁⁄E := by
    intro σ
    dsimp only [f, gE]
    have hW : (W₁⁄E₀).map ι₀.toRingHom = W₁⁄E := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; exact ι₀.comp_algebraMap
    rw [← hW, map_variableChange, hg_stab]
  have hf_lc : IsLocallyConstant f := by
    have _ : DiscreteTopology Gal(E/F) :=
      krullTopology_discreteTopology_of_finiteDimensional F E
    exact IsLocallyConstant.of_discrete f
  -- Apply Hilbert 90 for `VariableChange` and Galois descent for curves (`Twist/Descent.lean`).
  obtain ⟨C_E, hC_E⟩ := VariableChange.exists_eq_mul_map_inv hf_lc hf_coc
  have hfix : ∀ σ : Gal(E/F),
      (C_E⁻¹ • (W₁⁄E)).map (σ : E →+* E) = C_E⁻¹ • (W₁⁄E) := fun σ ↦ by
    have hσ : C_E.map (σ : E →+* E) = (f σ)⁻¹ * C_E := by rw [hC_E σ]; group
    have hWσ : (W₁⁄E).map (σ : E →+* E) = W₁⁄E :=
      WeierstrassCurve.map_baseChange W₁ σ.toAlgHom
    rw [← map_variableChange, VariableChange.map_inv, hσ, hWσ, mul_inv_rev, inv_inv, mul_smul,
      hf_stab]
  obtain ⟨W₂, hW₂_eq⟩ :=
    (WeierstrassCurve.mem_range_baseChange_iff_fixed (C_E⁻¹ • (W₁⁄E))).2 hfix
  have hC_E_smul : C_E • (W₂⁄E) = W₁⁄E := by
    have hW₂_eq' : W₂⁄E = C_E⁻¹ • (W₁⁄E) := hW₂_eq
    rw [hW₂_eq', smul_inv_smul]
  -- Embed `E →ₐ[E₀] Kbar` compatibly with `E₀ ⊆ Kbar` so `u₀.map ι₀ ↦ u`.
  let _ : Algebra E₀ E := ι₀.toRingHom.toAlgebra
  have hι₀_alg : ∀ x : E₀, algebraMap E₀ E x = ι₀ x := fun _ ↦ rfl
  let ιE : E →ₐ[E₀] Kbar := IsAlgClosed.lift
  have hιE_F : ∀ x : F, ιE (algebraMap F E x) = algebraMap F Kbar x := fun x ↦ by
    have h1 : algebraMap F E x = algebraMap E₀ E (algebraMap F E₀ x) := by
      rw [hι₀_alg, AlgHom.commutes]
    rw [h1, AlgHom.commutes]; rfl
  have hιE_E₀ : ∀ x : E₀, ιE (ι₀ x) = x.val := fun x ↦ by
    rw [← hι₀_alg, AlgHom.commutes]; rfl
  have hιE_τ : ∀ x : E, ιE (τ x) = iterateFrobenius Kbar p a (ιE x) := fun x ↦ by
    rw [FiniteField.Extension.frob_apply, hq, map_pow, iterateFrobenius_def]
  let C : VariableChange Kbar := C_E.map ιE.toRingHom
  have hC_smul : C • (W₂⁄Kbar) = W₁⁄Kbar := by
    have hW₂_map : (W₂⁄E).map ιE.toRingHom = W₂⁄Kbar := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; ext x; exact hιE_F x
    have hW₁_map : (W₁⁄E).map ιE.toRingHom = W₁⁄Kbar := by
      rw [WeierstrassCurve.baseChange, WeierstrassCurve.baseChange, WeierstrassCurve.map_map]
      congr 1; ext x; exact hιE_F x
    rw [← hW₂_map, ← hW₁_map, map_variableChange, hC_E_smul]
  have hW₂_ell : W₂.IsElliptic := by
    have h1 : (W₂⁄Kbar).IsElliptic := by
      have : (W₁⁄Kbar).IsElliptic := inferInstanceAs (W₁.map _).IsElliptic
      have h2 : (C⁻¹ • (W₁⁄Kbar)).IsElliptic := inferInstance
      rwa [← hC_smul, inv_smul_smul] at h2
    exact ⟨isUnit_iff_ne_zero.2 fun h0 ↦ h1.isUnit.ne_zero (by
      change (W₂.map (algebraMap F Kbar)).Δ = 0
      rw [WeierstrassCurve.map_Δ, h0, map_zero])⟩
  have hu_eq : u = C * (C.map (iterateFrobenius Kbar p a))⁻¹ := by
    have h1 := hC_E τ
    have hfτ : f τ = u₀.map ι₀.toRingHom := by
      have h1' : f (τ ^ 1) = gE 1 := hf_pow 1
      rw [pow_one] at h1'
      rw [h1']
      change (g (0 + 1)).map ι₀.toRingHom = u₀.map ι₀.toRingHom
      rw [hg_succ 0, hg_zero, VariableChange.map_one, mul_one]
    rw [hfτ] at h1
    have h2 := congrArg (VariableChange.map · ιE.toRingHom) h1
    rw [VariableChange.map_mul, VariableChange.map_inv, VariableChange.map_map,
      VariableChange.map_map] at h2
    have hL : u₀.map (ιE.toRingHom.comp ι₀.toRingHom) = u := by
      have hc : ιE.toRingHom.comp ι₀.toRingHom = E₀.val.toRingHom := RingHom.ext hιE_E₀
      rw [hc, hu₀_map]
    have hR :
        C_E.map (ιE.toRingHom.comp (τ : E →+* E)) = C.map (iterateFrobenius Kbar p a) := by
      dsimp only [C]
      rw [VariableChange.map_map]
      congr 1
      exact RingHom.ext hιE_τ
    rw [hL, hR] at h2
    exact h2
  exact ⟨W₂, hW₂_ell, C, hC_smul, hu_eq⟩

/-! ### 5. Main Deuring Existence Theorems -/

/-- **Deuring's existence theorem for ordinary fundamental orders**: for every finite field `F` of
characteristic `p`, ordinary trace `t` (`p ∤ t`, `t² < 4 |F|`), and fundamental discriminant
`D_K` with `f² D_K = 4 |F| - t²` (`f > 0`), the fiber `IdealAction.curveFiber F t D_K` is
nonempty. -/
public theorem nonempty_curveFiber_of_fundamental.{u}
    {F : Type u} [Field F] [Finite F] {p : ℕ} (hp : p.Prime) [CharP F p]
    {t : ℤ} {D_K f : ℕ} (ht : ¬ (p : ℤ) ∣ t) (hf : 0 < f) (hD_pos : 0 < D_K)
    (hD_mod : D_K % 4 = 0 ∨ D_K % 4 = 3)
    (hfund : ∀ d : ℕ, 0 < d → d ^ 2 ∣ D_K →
      ((D_K / d ^ 2) % 4 = 0 ∨ (D_K / d ^ 2) % 4 = 3) → d = 1)
    (hnorm : (f : ℤ) ^ 2 * (D_K : ℤ) = 4 * (Nat.card F : ℤ) - t ^ 2) :
    (IdealAction.curveFiber F t D_K).Nonempty := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨a, ha, hq_fin⟩ := FiniteField.card F p
  have hq : Nat.card F = p ^ (a : ℕ) := Nat.card_eq_fintype_card.trans hq_fin
  have ha_pos : 0 < (a : ℕ) := a.pos
  let b : ℤ := (D_K % 2 : ℕ)
  let c : ℤ := ((D_K + (D_K % 2) ^ 2) / 4 : ℕ)
  have h4c_sub : 4 * c - b ^ 2 = (D_K : ℤ) := by
    rcases hD_mod with h0 | h3
    · have h2 : D_K % 2 = 0 := by omega
      simp only [b, c, h2]; norm_num; omega
    · have h2 : D_K % 2 = 1 := by omega
      simp only [b, c, h2]; norm_num; omega
  have hdisc : b ^ 2 - 4 * c < 0 := by omega
  have hdisc_lt : b ^ 2 < 4 * c := by omega
  have hnorm' : (f : ℤ) ^ 2 * (4 * c - b ^ 2) = 4 * (p ^ (a : ℕ) : ℤ) - t ^ 2 := by
    rw [h4c_sub, hnorm, hq, Nat.cast_pow]
  -- Obtain a CM curve over `Kbar := AlgebraicClosure F`.
  let Kbar := AlgebraicClosure F
  have hcm_bar : ∃ (W_bar : WeierstrassCurve Kbar) (_ : W_bar.IsElliptic)
      (φ_bar : Hom W_bar.toAffine W_bar.toAffine), φ_bar ^ 2 - b • φ_bar + c • 1 = 0 := by
    by_cases hp2 : p = 2
    · subst hp2
      have h4q8 : (8 : ℤ) ∣ 4 * (Nat.card F : ℤ) := by
        rw [hq, Nat.cast_pow]
        have h2a : (2 : ℤ) ∣ (2 : ℤ) ^ (a : ℕ) := dvd_pow_self 2 ha_pos.ne'
        obtain ⟨k, hk⟩ := h2a
        exact ⟨k, by push_cast; rw [hk]; ring⟩
      have ht_odd : t % 2 = 1 := by omega
      have hD8 : D_K % 8 = 7 := by
        have ht2 : t ^ 2 % 8 = 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, t = 2 * k + 1 := ⟨t / 2, by omega⟩
          have : (2 * k + 1) ^ 2 = 4 * (k * (k + 1)) + 1 := by ring
          have hev : (2 : ℤ) ∣ k * (k + 1) := by
            rcases Int.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨j * (j + j + 1), by ring⟩
            · exact ⟨(2 * j + 1) * (j + 1), by ring⟩
          obtain ⟨m, hm⟩ := hev
          omega
        have hfD8 : ((f : ℤ) ^ 2 * (D_K : ℤ)) % 8 = 7 := by omega
        have hf_odd : f % 2 = 1 := by
          by_contra hev
          have h2f : 2 ∣ f := by omega
          obtain ⟨j, rfl⟩ := h2f
          have : ((2 * j : ℕ) : ℤ) ^ 2 * (D_K : ℤ) = 4 * ((j : ℤ) ^ 2 * (D_K : ℤ)) := by
            push_cast; ring
          omega
        have hf2 : ((f : ℤ) ^ 2) % 8 = 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, f = 2 * k + 1 := ⟨f / 2, by omega⟩
          have : ((2 * k + 1 : ℕ) : ℤ) ^ 2 = 4 * ((k : ℤ) * ((k : ℤ) + 1)) + 1 := by
            push_cast; ring
          have hev : (2 : ℤ) ∣ (k : ℤ) * ((k : ℤ) + 1) := by
            rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
            · exact ⟨(j : ℤ) * ((j : ℤ) + (j : ℤ) + 1), by push_cast; ring⟩
            · exact ⟨(2 * (j : ℤ) + 1) * ((j : ℤ) + 1), by push_cast; ring⟩
          obtain ⟨m, hm⟩ := hev
          omega
        have hmul_mod : (((f : ℤ) ^ 2 % 8) * ((D_K : ℤ) % 8)) % 8 = 7 := by
          rw [← Int.mul_emod, hfD8]
        rw [hf2, one_mul] at hmul_mod
        omega
      have hb1 : b = 1 := by dsimp [b]; omega
      have hc1 : c = ((1 + D_K : ℕ) / 4 : ℕ) := by
        have h2 : D_K % 2 = 1 := by omega
        simp only [c, h2]; congr 1; omega
      rw [hb1, hc1]
      exact exists_algClosed_cm_curve_of_char_two hD8
    · exact exists_algClosed_cm_curve_of_odd_prime hp hp2 hdisc
  obtain ⟨W_bar, hW_bar, φ_bar, hφ_bar⟩ := hcm_bar
  -- Descend the `j`-invariant to `W₁ / F` and express `π₀ = varCh u ∘ Fr_q`.
  obtain ⟨W₁, hW₁, u, hu_aff, φ₁, hφ₁, hπ₁_eq⟩ :=
    exists_model_and_aut_comp_frobenius hp hq ht hf hdisc_lt hnorm' W_bar φ_bar hφ_bar
  have hu : u • (W₁⁄Kbar) = W₁⁄Kbar := hu_aff
  -- Twist `W₁` by `u` to get `W₂ / F` with `C • (W₂⁄Kbar) = W₁⁄Kbar`.
  obtain ⟨W₂, hW₂, C, hC, hu_cob⟩ := exists_twist_with_frobenius_eq hp hq W₁ u hu
  have hC_aff : C • (W₂⁄Kbar).toAffine = (W₁⁄Kbar).toAffine :=
    congrArg WeierstrassCurve.toAffine hC
  have hCi_aff : C⁻¹ • (W₁⁄Kbar).toAffine = (W₂⁄Kbar).toAffine := by
    rw [← hC_aff, inv_smul_smul]
  have _ : CharP Kbar p := charP_of_injective_ringHom (algebraMap F Kbar).injective p
  have _ : ExpChar Kbar p := ExpChar.prime hp
  -- Conjugate `varCh u ∘ Fr_{W₁}` by `C⁻¹` to obtain `Fr_{W₂}`.
  let σq := iterateFrobenius Kbar p (a : ℕ)
  have hfr_conj :
      ((variableChangeIsogeny C⁻¹ hCi_aff).comp
          ((variableChangeIsogeny u hu_aff).comp (baseChangeFrobenius Kbar W₁.toAffine))).comp
          (variableChangeIsogeny C hC_aff) =
        baseChangeFrobenius Kbar W₂.toAffine := by
    have hW₁_fix := map_iterateFrobenius_baseChange_eq (K := Kbar) hq W₁
    have hW₂_fix := map_iterateFrobenius_baseChange_eq (K := Kbar) hq W₂
    have hFr₁ := iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius (K := Kbar) hq W₁
    have hFr₂ := iterateRelativeFrobeniusIsogeny_eq_baseChangeFrobenius (K := Kbar) hq W₂
    have hnat := iterateRelativeFrobeniusIsogeny_comp p (variableChangeIsogeny C hC_aff) (a : ℕ)
    have hCσ : C.map σq • (W₂⁄Kbar).toAffine = (W₁⁄Kbar).toAffine := by
      have h1 : (C.map σq) • ((W₂⁄Kbar).map σq) = (W₁⁄Kbar).map σq := by
        rw [map_variableChange, hC]
      rw [hW₁_fix, hW₂_fix] at h1
      exact congrArg WeierstrassCurve.toAffine h1
    have hstep :
        (baseChangeFrobenius Kbar W₁.toAffine).comp (variableChangeIsogeny C hC_aff) =
          (variableChangeIsogeny (C.map σq) hCσ).comp
            (baseChangeFrobenius Kbar W₂.toAffine) := by
      rw [← hFr₁, ← hFr₂]
      have hCm : C.map σq • (W₂⁄Kbar).toAffine.map σq = (W₁⁄Kbar).toAffine.map σq := by
        rw [map_variableChange]; exact congrArg (·.map σq) hC_aff
      have hcast : ∀ {V₁ V₂ : WeierstrassCurve.Affine Kbar}
          (f₁ : (W₁⁄Kbar).toAffine.map σq = V₁)
          (f₂ : (W₂⁄Kbar).toAffine.map σq = V₂)
          (ψ₁ : Isogeny (W₁⁄Kbar).toAffine ((W₁⁄Kbar).toAffine.map σq))
          (ψ₂ : Isogeny (W₂⁄Kbar).toAffine ((W₂⁄Kbar).toAffine.map σq))
          (hc₁ : C.map σq • (W₂⁄Kbar).toAffine.map σq = (W₁⁄Kbar).toAffine.map σq)
          (hc₂ : C.map σq • V₂ = V₁),
          ψ₁.comp (variableChangeIsogeny C hC_aff) =
            (variableChangeIsogeny (C.map σq) hc₁).comp ψ₂ →
          (castCodomain f₁ ψ₁).comp (variableChangeIsogeny C hC_aff) =
            (variableChangeIsogeny (C.map σq) hc₂).comp (castCodomain f₂ ψ₂) := by
        rintro _ _ rfl rfl _ _ _ _ h; exact h
      refine hcast (congrArg WeierstrassCurve.toAffine hW₁_fix)
        (congrArg WeierstrassCurve.toAffine hW₂_fix) _ _ hCm hCσ ?_
      rw [hnat, map_variableChangeIsogeny σq C hC_aff hCm]
    rw [comp_assoc, comp_assoc, hstep, ← comp_assoc, ← comp_assoc,
      variableChangeIsogeny_comp, variableChangeIsogeny_comp]
    have hid : C⁻¹ * u * C.map σq = 1 := by dsimp only [σq, Kbar]; rw [hu_cob]; group
    have hv : ∀ {D : VariableChange Kbar}
        (hd : D • (W₂⁄Kbar).toAffine = (W₂⁄Kbar).toAffine),
        D = 1 → variableChangeIsogeny D hd = Isogeny.id (W₂⁄Kbar).toAffine := by
      rintro _ hd rfl; exact variableChangeIsogeny_one hd
    rw [hv _ hid, id_comp]
  -- Conjugate `φ₁` to `φ₂ ∈ End(W₂⁄Kbar)` so `Fr_{W₂} = u₀ • 1 + f • φ₂`.
  let u₀ : ℤ := (t - (f : ℤ) * b) / 2
  have hu₀ : 2 * u₀ = t - (f : ℤ) * b := by
    have h4 : 4 ∣ (t - (f : ℤ) * b) * (t + (f : ℤ) * b) :=
      ⟨(p ^ (a : ℕ) : ℤ) - (f : ℤ) ^ 2 * c, by linarith⟩
    have h2 : (2 : ℤ) ∣ (t - (f : ℤ) * b) * (t + (f : ℤ) * b) := dvd_trans (by decide) h4
    have hpar : 2 ∣ (t - (f : ℤ) * b) := by
      rcases Int.prime_two.dvd_or_dvd h2 with h | h
      · exact h
      · obtain ⟨k, hk⟩ := h
        exact ⟨k - (f : ℤ) * b, by linarith⟩
    exact Int.mul_ediv_cancel' hpar
  let eCi := Hom.ofIsogeny (variableChangeIsogeny C⁻¹ hCi_aff)
  let eC := Hom.ofIsogeny (variableChangeIsogeny C hC_aff)
  let φ₂ : Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine := eCi.comp (φ₁.comp eC)
  have hφ₂ : φ₂ ^ 2 - b • φ₂ + c • 1 = 0 := by
    have h := conjugate_quadratic C⁻¹ hCi_aff hφ₁
    have hinv : variableChangeIsogeny C⁻¹⁻¹ (by rw [← hCi_aff, inv_smul_smul]) =
        variableChangeIsogeny C hC_aff :=
      (variableChangeIsogeny_inj _ _ _ _).2 (inv_inv C)
    simpa only [φ₂, eCi, eC, hinv] using h
  have hπ₂_eq : Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) =
      u₀ • 1 + (f : ℤ) • φ₂ := by
    have h1 := congrArg Hom.ofIsogeny hfr_conj
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, hπ₁_eq] at h1
    have hR : eCi.comp eC = Hom.id (W₂⁄Kbar).toAffine := by
      rw [Hom.ofIsogeny_comp_ofIsogeny, variableChangeIsogeny_inv_comp, Hom.id_def]
    rw [Hom.comp_assoc, Hom.add_comp, Hom.zsmul_comp, Hom.zsmul_comp, Hom.comp_add,
      Hom.comp_zsmul, Hom.comp_zsmul, Hom.one_def, Hom.id_comp, hR, ← Hom.one_def] at h1
    exact h1.symm
  -- Compare `π₂² - t π₂ + q = 0` with Frobenius's charpoly to deduce `trace = t`.
  have hπ₂_quad : Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) ^ 2 -
      t • Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) +
      (Nat.card F : ℤ) • 1 = 0 := by
    have hnorm_u : u₀ * (t - u₀) + (f : ℤ) ^ 2 * c = (Nat.card F : ℤ) := by
      rw [hq, Nat.cast_pow]
      have h2 : 2 * (t - u₀) = t + (f : ℤ) * b := by linarith
      have h1 : 4 * u₀ * (t - u₀) = t ^ 2 - (f : ℤ) ^ 2 * b ^ 2 := by
        calc 4 * u₀ * (t - u₀) = (2 * u₀) * (2 * (t - u₀)) := by ring
          _ = (t - (f : ℤ) * b) * (t + (f : ℤ) * b) := by rw [hu₀, h2]
          _ = t ^ 2 - (f : ℤ) ^ 2 * b ^ 2 := by ring
      linarith
    rw [hπ₂_eq]
    have hsq : (u₀ • 1 + (f : ℤ) • φ₂) ^ 2 =
        (u₀ ^ 2) • 1 + (2 * u₀ * (f : ℤ)) • φ₂ + ((f : ℤ) ^ 2) • (φ₂ ^ 2) := by
      simp only [sq, add_mul, mul_add, smul_mul_smul_comm, one_mul, mul_one]
      rw [← add_assoc, add_assoc ((u₀ * u₀) • (1 : Hom _ _)), ← add_smul,
        show (f : ℤ) * u₀ + u₀ * (f : ℤ) = 2 * u₀ * (f : ℤ) by ring]
    have hφsq : φ₂ ^ 2 = b • φ₂ - c • 1 := eq_sub_of_add_eq (by
      calc φ₂ ^ 2 + c • 1 = φ₂ ^ 2 - b • φ₂ + c • 1 + b • φ₂ := by abel
        _ = b • φ₂ := by rw [hφ₂, zero_add])
    rw [hsq, hφsq, smul_add, smul_sub, smul_smul, smul_smul, smul_smul, smul_smul]
    have hc1 : u₀ ^ 2 - (f : ℤ) ^ 2 * c - t * u₀ + (Nat.card F : ℤ) = 0 := by linarith
    have hc2 : 2 * u₀ * (f : ℤ) + (f : ℤ) ^ 2 * b - t * (f : ℤ) = 0 := by nlinarith [hu₀]
    calc (u₀ ^ 2) • (1 : Hom _ _) + (2 * u₀ * (f : ℤ)) • φ₂ +
            (((f : ℤ) ^ 2 * b) • φ₂ - ((f : ℤ) ^ 2 * c) • 1) -
          ((t * u₀) • 1 + (t * (f : ℤ)) • φ₂) + (Nat.card F : ℤ) • 1
        = (u₀ ^ 2 - (f : ℤ) ^ 2 * c - t * u₀ + (Nat.card F : ℤ)) • 1 +
            (2 * u₀ * (f : ℤ) + (f : ℤ) ^ 2 * b - t * (f : ℤ)) • φ₂ := by
          simp only [add_smul, sub_smul]; abel
      _ = 0 := by rw [hc1, hc2, zero_smul, zero_smul, add_zero]
  have hW₂_trace : W₂.frobeniusTrace = t := by
    have hcp := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W₂.toAffine
    have hcp_bar := congrArg (Hom.mapRingHom (W₁ := W₂.toAffine) (algebraMap F Kbar)) hcp
    simp only [Hom.mapRingHom_apply, Hom.comp_map, Hom.map_sub, Hom.map_zsmul, Hom.map_nsmul,
      Hom.id_map, Hom.ofIsogeny_map] at hcp_bar
    rw [← baseChangeFrobenius_def, ← Hom.mul_def, ← sq, ← Hom.one_def,
      ← natCast_zsmul] at hcp_bar
    have hcp_bar' : Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) ^ 2 =
        W₂.frobeniusTrace • Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) -
          (Nat.card F : ℤ) • 1 := hcp_bar
    have hsub : (W₂.frobeniusTrace - t) •
        Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) = 0 := by
      rw [sub_smul]
      set π := Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine)
      have h1 : W₂.frobeniusTrace • π - (Nat.card F : ℤ) • 1 - t • π +
          (Nat.card F : ℤ) • 1 = 0 := by
        rw [← hcp_bar']; exact hπ₂_quad
      calc W₂.frobeniusTrace • π - t • π
          = W₂.frobeniusTrace • π - (Nat.card F : ℤ) • 1 - t • π +
              (Nat.card F : ℤ) • 1 := by abel
        _ = 0 := h1
    rw [zsmul_eq_mul] at hsub
    have h0 := (mul_eq_zero.mp hsub).resolve_right (Hom.ofIsogeny_ne_zero _)
    rw [Int.cast_eq_zero] at h0
    linarith
  -- Descend `φ₂` from `Kbar` to `F` via `Isogeny.existsUnique_map_eq_iff_galoisFixed`.
  have hφ₂_ne : φ₂ ≠ 0 := fun h ↦ by
    rw [h, zero_pow two_ne_zero, smul_zero, sub_zero, zero_add, zsmul_eq_mul, mul_one,
      Int.cast_eq_zero] at hφ₂
    nlinarith [sq_nonneg b]
  obtain ⟨ψ₂, hψ₂⟩ := φ₂.eq_zero_or_exists_ofIsogeny.resolve_left hφ₂_ne
  have hηF_ne : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) - u₀ • 1 ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (Hom.mapRingHom (W₁ := W₂.toAffine) (algebraMap F Kbar)) h0
    simp only [map_sub, map_zsmul, map_one, map_zero, Hom.mapRingHom_apply,
      Hom.ofIsogeny_map] at h1
    rw [← baseChangeFrobenius_def] at h1
    have h1' : (Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) :
        Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine) - u₀ • 1 = 0 := h1
    rw [hπ₂_eq, add_sub_cancel_left, zsmul_eq_mul] at h1'
    have h1 := h1'
    have hf0 : ((f : ℤ) : Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine) ≠ 0 := by
      rw [Int.cast_ne_zero]; omega
    exact hφ₂_ne ((mul_eq_zero.mp h1).resolve_left hf0)
  obtain ⟨χF, hχF⟩ :=
    (Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) -
      u₀ • 1).eq_zero_or_exists_ofIsogeny.resolve_left hηF_ne
  have hf_ne : (f : ℤ) ≠ 0 := by omega
  have hf_comp : (mulByIntIsogenyOfNeZero (W₂⁄Kbar).toAffine hf_ne).comp ψ₂ =
      χF.map (algebraMap F Kbar) := by
    apply Hom.ofIsogeny_injective
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ofIsogeny_mulByIntIsogeny, Hom.zsmul_comp, Hom.id_comp,
      ← hψ₂]
    have h1 := congrArg (Hom.mapRingHom (W₁ := W₂.toAffine) (algebraMap F Kbar)) hχF
    simp only [map_sub, map_zsmul, map_one, Hom.mapRingHom_apply, Hom.ofIsogeny_map] at h1
    rw [← baseChangeFrobenius_def] at h1
    have h1' : (Hom.ofIsogeny (baseChangeFrobenius Kbar W₂.toAffine) :
        Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine) - u₀ • 1 =
      Hom.ofIsogeny (χF.map (algebraMap F Kbar)) := h1
    rw [hπ₂_eq, add_sub_cancel_left] at h1'
    exact h1'
  have _ : IsGalois F Kbar :=
    { to_isSeparable := inferInstance
      to_normal := inferInstance }
  have hψ₂_gal :
      ∀ σ : Kbar ≃ₐ[F] Kbar, ψ₂.galoisConj W₂ W₂ σ = ψ₂ := fun σ ↦ by
    have h1 := congrArg (fun ι : Isogeny (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine ↦
      ι.galoisConj W₂ W₂ σ) hf_comp
    rw [galoisConj_comp, galoisConj_map_algebraMap] at h1
    have hmf : mulByIntIsogenyOfNeZero (W₂⁄Kbar).toAffine hf_ne =
        (mulByIntIsogenyOfNeZero W₂.toAffine hf_ne).map (algebraMap F Kbar) := by
      rw [mulByIntIsogeny_map]; rfl
    have hmf_fix : (mulByIntIsogenyOfNeZero (W₂⁄Kbar).toAffine hf_ne).galoisConj W₂ W₂ σ =
        mulByIntIsogenyOfNeZero (W₂⁄Kbar).toAffine hf_ne := by
      rw [hmf, galoisConj_map_algebraMap]
    rw [hmf_fix, ← hf_comp] at h1
    apply Hom.ofIsogeny_injective
    have h2 := congrArg Hom.ofIsogeny h1
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny,
      ← Hom.mul_def, ← Hom.mul_def] at h2
    exact mul_left_cancel₀ (Hom.ofIsogeny_ne_zero _) h2
  obtain ⟨ψF, hψF, -⟩ :=
    (Isogeny.existsUnique_map_eq_iff_galoisFixed W₂ W₂ ψ₂).2 hψ₂_gal
  let φF : Hom W₂.toAffine W₂.toAffine := Hom.ofIsogeny ψF
  have hφF : φF * φF - b • φF + c • 1 = 0 := by
    apply Hom.map_injective (algebraMap F Kbar)
    have hL : (φF * φF - b • φF + c • 1).map (algebraMap F Kbar) =
        (φF.map (algebraMap F Kbar)) ^ 2 - b • (φF.map (algebraMap F Kbar)) + c • 1 := by
      rw [← Hom.mapRingHom_apply, map_add, map_sub, map_mul, map_zsmul, map_zsmul,
        map_one, ← sq]
      simp only [Hom.mapRingHom_apply]
    have hR : (0 : Hom W₂.toAffine W₂.toAffine).map (algebraMap F Kbar) = 0 := by
      rw [← Hom.mapRingHom_apply, map_zero]
    have hφF_map : (φF.map (algebraMap F Kbar) :
        Hom (W₂⁄Kbar).toAffine (W₂⁄Kbar).toAffine) = φ₂ :=
      (Hom.ofIsogeny_map ψF (algebraMap F Kbar)).trans
        ((congrArg (Hom.ofIsogeny (W₁ := (W₂⁄Kbar).toAffine) (W₂ := (W₂⁄Kbar).toAffine))
          hψF).trans hψ₂.symm)
    have hzero : (φF.map (algebraMap F Kbar)) ^ 2 -
        b • (φF.map (algebraMap F Kbar)) + c • 1 = 0 := by
      rw [hφF_map]; exact hφ₂
    exact (hL.trans hzero).trans hR.symm
  -- Conclude `endDiscr W₂ = D_K` using fundamentality of `D_K`.
  have hord_W₂ : ¬ (p : ℤ) ∣ W₂.frobeniusTrace := by rwa [hW₂_trace]
  have hπ_W₂ := frobenius_notMem_intCast_of_not_dvd_trace (W := W₂) hp hord_W₂
  obtain ⟨d, hd_pos, hd_eq⟩ :=
    QuadraticEnd.exists_sq_mul_endDiscr_eq_of_endomorphism hπ_W₂ hφF
    hdisc_lt
  have h4c_nat : (4 * c - b ^ 2).toNat = D_K := by omega
  rw [h4c_nat] at hd_eq
  have hd_dvd : d ^ 2 ∣ D_K := ⟨QuadraticEnd.endDiscr W₂ hπ_W₂, hd_eq.symm⟩
  have hdiv_eq : D_K / d ^ 2 = QuadraticEnd.endDiscr W₂ hπ_W₂ := by
    rw [← hd_eq, Nat.mul_div_cancel_left _ (pow_pos hd_pos 2)]
  have hd1 : d = 1 := hfund d hd_pos hd_dvd (hdiv_eq ▸ QuadraticEnd.endDiscr_mod_four hπ_W₂)
  have hend_eq : QuadraticEnd.endDiscr W₂ hπ_W₂ = D_K := by
    rw [hd1, one_pow, one_mul] at hd_eq; exact hd_eq
  refine ⟨Quotient.mk (isoSetoid F) ⟨W₂, hW₂⟩, ?_, ?_⟩
  · rw [IsoClass.frobeniusTrace_mk]; exact hW₂_trace
  · rw [isoClassEndDiscr_mk _ hπ_W₂, hend_eq]


end TauCeti.DeuringExistence
