module

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.AbsoluteIrreducibility
public import PaperLib.FieldTheory.Transcendence.PurelyTranscendental

import PaperLib.FieldTheory.IsAlgClosed.Projective
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.RatFunc.Luroth
import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
import TauCeti.Algebra.MvPolynomial.Units
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Multivariate Lüroth Theorem in Transcendence Degree One and Noether Specialization for Pencils

This module establishes two general theorems under standard Lean axioms:

1. **Multivariate Lüroth Theorem in Transcendence Degree 1**:
   Given an infinite field `F`, an index type `σ`, and an intermediate field `E` of
   `L = FractionRing (MvPolynomial σ F)` of transcendence degree `1` over `F` (equivalently,
   algebraic over `F⟮z⟯` for some transcendental `z : L`), `E` is simple (`∃ w : L, E = F⟮w⟯`,
   `IntermediateField.exists_adjoin_eq_of_trdeg_one`) and purely transcendental over `F`
   (`IntermediateField.isPurelyTranscendental_of_algebraic_over_adjoin_transcendental`,
   `IntermediateField.isPurelyTranscendental_of_trdeg_one`).

2. **Noether's Specialization Irreducibility Theorem for Pencils**:
   Over any field `F` and degree `d ≥ 2`, if homogeneous degree-`d` forms
   `f, g : MvPolynomial (Fin (n + 1)) F` have infinitely many fibers `f + C c * g` reducible (in
   particular if `F` is infinite and `∀ c : F, ¬ Irreducible (f + C c * g)`), then the generic
   member `f.map (algebraMap F (RatFunc F)) + C RatFunc.X * g.map (algebraMap F (RatFunc F))` is
   not absolutely irreducible
   (`MvPolynomial.not_isAbsolutelyIrreducible_pencil_of_forall_reducible`,
   `MvPolynomial.not_isAbsolutelyIrreducible_pencil_of_infinite`), and factors into homogeneous
   forms of degrees `i` and `d - i` (`1 ≤ i < d`) over `AlgebraicClosure (RatFunc F)`
   (`MvPolynomial.exists_isHomogeneous_mul_eq_pencil`).

3. **Concrete positive and negative witnesses under standard Lean axioms**:
   Bivariate transcendence-degree-`1` simple generation over `AlgebraicClosure ℚ`, failure of simple
   generation in transcendence degree `2`, finite-field point-vanishing obstruction over `ZMod 2`,
   reducible quadratic pencils over `AlgebraicClosure ℚ`, and sharpness witnesses for infinitude of
   the reducible fiber and `2 ≤ d`.

## Main declarations

- `IntermediateField.exists_adjoin_eq_of_forall_isAlgebraic`,
  `IntermediateField.isPurelyTranscendental_of_forall_isAlgebraic`,
  `IntermediateField.isPurelyTranscendental_of_algebraic_over_adjoin_transcendental`,
  `IntermediateField.exists_adjoin_eq_of_trdeg_one`,
  `IntermediateField.isPurelyTranscendental_of_trdeg_one`: multivariate Lüroth theorems for
  transcendence-degree-`1` intermediate fields of `FractionRing (MvPolynomial σ F)`.
- `MvPolynomial.exists_isHomogeneous_mul_eq_pencil`,
  `MvPolynomial.not_isAbsolutelyIrreducible_pencil_of_infinite`,
  `MvPolynomial.not_isAbsolutelyIrreducible_pencil_of_forall_reducible`,
  `MvPolynomial.exists_isHomogeneous_mul_eq_pencil_of_forall`: Noether's specialization
  irreducibility and factorization theorems for pencils.
- `IntermediateField.exists_bivariate_trdeg_one_purelyTranscendental_witness`,
  `IntermediateField.not_exists_adjoin_eq_fractionRing_fin_two`,
  `MvPolynomial.exists_ne_zero_eval_eq_zero_zmod_two`,
  `MvPolynomial.not_isAbsolutelyIrreducible_pencil_sq_witness`,
  `MvPolynomial.isAbsolutelyIrreducible_pencil_finite_reducible_witness`,
  `MvPolynomial.isAbsolutelyIrreducible_pencil_deg_one_witness`: positive and negative witnesses.

## References

* Shamil Asgarli, Dragos Ghioca, Zinovy Reichstein, *Linear system of hypersurfaces passing
  through a Galois orbit*, arXiv:2310.10361 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped IntermediateField Polynomial Cardinal

section MultivariateLuroth

namespace IntermediateField

private lemma exists_line_specialization_ratFunc {F σ : Type*} [Field F] [Infinite F]
    {pz qz qu : MvPolynomial σ F} (hqz : qz ≠ 0) (hqu : qu ≠ 0)
    (hnotC : ∀ c : F, pz ≠ MvPolynomial.C c * qz) :
    ∃ φ : MvPolynomial σ F →ₐ[F] F[X],
      φ qz ≠ 0 ∧ φ qu ≠ 0 ∧
      (∀ f : MvPolynomial σ F, (φ f).natDegree ≤ f.totalDegree) ∧
      Transcendental F
        (algebraMap F[X] (RatFunc F) (φ pz) / algebraMap F[X] (RatFunc F) (φ qz)) := by
  have hex_b : ∃ b : σ → F, MvPolynomial.eval b (qz * qu) ≠ 0 := by
    by_contra! hb
    exact mul_ne_zero hqz hqu
      (MvPolynomial.funext fun x ↦ by rw [hb x, map_zero (MvPolynomial.eval x)])
  obtain ⟨b, hb⟩ := hex_b
  rw [map_mul, mul_ne_zero_iff] at hb
  let c₀ : F := MvPolynomial.eval b pz / MvPolynomial.eval b qz
  have hR0 : (pz - MvPolynomial.C c₀ * qz) * qz * qu ≠ 0 :=
    mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr (hnotC c₀)) hqz) hqu
  have hex_x0 :
      ∃ x₀ : σ → F, MvPolynomial.eval x₀ ((pz - MvPolynomial.C c₀ * qz) * qz * qu) ≠ 0 := by
    by_contra! hx
    exact hR0 (MvPolynomial.funext fun x ↦ by rw [hx x, map_zero (MvPolynomial.eval x)])
  obtain ⟨x₀, hx₀⟩ := hex_x0
  simp only [map_mul, map_sub, MvPolynomial.eval_C, mul_ne_zero_iff, sub_ne_zero] at hx₀
  let a : σ → F := fun i ↦ x₀ i - b i
  let φ : MvPolynomial σ F →ₐ[F] F[X] :=
    MvPolynomial.aeval fun i ↦ Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X
  have hev0 (f : MvPolynomial σ F) : (φ f).eval 0 = MvPolynomial.eval b f := by
    have hcomp := MvPolynomial.comp_aeval_apply
      (f := fun i ↦ Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)
      (Polynomial.aeval (0 : F)) f
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_zero, add_zero,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coe_aeval_eq_eval] at hcomp
    rw [← MvPolynomial.aeval_eq_eval]
    exact hcomp
  have hev1 (f : MvPolynomial σ F) : (φ f).eval 1 = MvPolynomial.eval x₀ f := by
    have hcomp := MvPolynomial.comp_aeval_apply
      (f := fun i ↦ Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X)
      (Polynomial.aeval (1 : F)) f
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, mul_one,
      Algebra.algebraMap_self, RingHom.id_apply, Polynomial.coe_aeval_eq_eval, a,
      add_sub_cancel] at hcomp
    rw [← MvPolynomial.aeval_eq_eval]
    exact hcomp
  have hφqz : φ qz ≠ 0 := fun h ↦ hb.1 (by rw [← hev0, h, Polynomial.eval_zero])
  have hφqu : φ qu ≠ 0 := fun h ↦ hb.2 (by rw [← hev0, h, Polynomial.eval_zero])
  refine ⟨φ, hφqz, hφqu, fun f ↦ ?_, RatFunc.transcendental_of_ne_C _ ?_⟩
  · change (MvPolynomial.eval₂Hom Polynomial.C
      (fun i ↦ Polynomial.C (b i) + Polynomial.C (a i) * Polynomial.X) f).natDegree ≤
      f.totalDegree
    exact f.natDegree_eval₂_C_add_C_mul_X_le (RingHom.id F) b a
  · rintro ⟨c, hc⟩
    have hpoly : φ pz = Polynomial.C c * φ qz := by
      apply RatFunc.algebraMap_injective F
      rw [map_mul, RatFunc.algebraMap_C]
      exact (div_eq_iff (RatFunc.algebraMap_ne_zero hφqz)).mp hc
    have h0 : MvPolynomial.eval b pz = c * MvPolynomial.eval b qz := by
      simpa [hev0] using congrArg (Polynomial.eval 0) hpoly
    have h1 : MvPolynomial.eval x₀ pz = c * MvPolynomial.eval x₀ qz := by
      simpa [hev1] using congrArg (Polynomial.eval 1) hpoly
    exact hx₀.1.1 (by rw [h1, (eq_div_iff hb.1).mpr h0.symm])

private noncomputable def homogEval {F σ : Type*} [Field F] (p : F[X]) (D : ℕ)
    (num den : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ j ∈ Finset.range (D + 1), MvPolynomial.C (p.coeff j) * num ^ j * den ^ (D - j)

private lemma algHom_homogEval {F K σ : Type*} [Field F] [Field K] [Algebra F K]
    (ψ : MvPolynomial σ F →ₐ[F] K) {p : F[X]} {D : ℕ} (hp : p.natDegree ≤ D)
    {num den : MvPolynomial σ F} (hden : ψ den ≠ 0) :
    ψ (homogEval p D num den) = ψ den ^ D * Polynomial.aeval (ψ num / ψ den) p := by
  rw [homogEval, map_sum, Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjD : j ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [map_mul, map_mul, map_pow, map_pow, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    Algebra.smul_def, div_pow]
  have hpow : ψ num ^ j * ψ den ^ (D - j) = ψ den ^ D * (ψ num ^ j / ψ den ^ j) := by
    field_simp [hden]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hjD]
  rw [mul_assoc, hpow, mul_left_comm]

private lemma aeval_prod_denom_mul_ratFunc {F K' : Type*} [Field F] [Field K'] [Algebra F K']
    {y : K'} (hy : Transcendental F y) {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (r : ι → RatFunc F) {k : ι} (hk : k ∈ s) :
    Polynomial.aeval y (∏ j ∈ s, (r j).denom) *
        ((RatFunc.algEquivOfTranscendental y hy (r k) : F⟮y⟯) : K') =
      Polynomial.aeval y ((r k).num * ∏ j ∈ s.erase k, (r j).denom) := by
  rw [RatFunc.algEquivOfTranscendental_apply]
  have hdenom0 : Polynomial.aeval y (r k).denom ≠ 0 := fun h ↦
    (r k).denom_ne_zero ((_root_.transcendental_iff_injective.mp hy) (h.trans (map_zero _).symm))
  rw [← Finset.mul_prod_erase _ _ hk, map_mul, map_mul]
  field_simp [hdenom0]

private lemma algHom_eval_homog_sum {F K' σ : Type*} [Field F] [Field K'] [Algebra F K']
    (ψ : MvPolynomial σ F →ₐ[F] K') {pz qz pu qu : MvPolynomial σ F}
    (hqz : ψ qz ≠ 0) (hqu : ψ qu ≠ 0) {Dz Du : ℕ} {A : ℕ → F[X]}
    (hdeg : ∀ k ∈ Finset.range (Du + 1), (A k).natDegree ≤ Dz) :
    ψ (∑ k ∈ Finset.range (Du + 1), homogEval (A k) Dz pz qz * pu ^ k * qu ^ (Du - k)) =
      ψ qz ^ Dz * ψ qu ^ Du *
        ∑ k ∈ Finset.range (Du + 1),
          Polynomial.aeval (ψ pz / ψ qz) (A k) * (ψ pu / ψ qu) ^ k := by
  rw [map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ Du := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [map_mul, map_mul, map_pow, map_pow, algHom_homogEval ψ (hdeg k hk) hqz]
  have hu_eq : ψ pu ^ k * ψ qu ^ (Du - k) = ψ qu ^ Du * (ψ pu / ψ qu) ^ k := by
    rw [div_pow]
    field_simp [hqu]
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk_le]
  calc ψ qz ^ Dz * Polynomial.aeval (ψ pz / ψ qz) (A k) * ψ pu ^ k * ψ qu ^ (Du - k)
      = ψ qz ^ Dz * Polynomial.aeval (ψ pz / ψ qz) (A k) * (ψ pu ^ k * ψ qu ^ (Du - k)) := by ring
    _ = ψ qz ^ Dz * Polynomial.aeval (ψ pz / ψ qz) (A k) * (ψ qu ^ Du * (ψ pu / ψ qu) ^ k) := by
        rw [hu_eq]
    _ = ψ qz ^ Dz * ψ qu ^ Du * (Polynomial.aeval (ψ pz / ψ qz) (A k) * (ψ pu / ψ qu) ^ k) := by
        ring

private lemma minpoly_eval₂_specialization {F σ : Type*} [Field F]
    {pz qz pu qu : MvPolynomial σ F} {zL uL : FractionRing (MvPolynomial σ F)}
    (hqz : qz ≠ 0) (hqu : qu ≠ 0)
    (hz_eq : zL = algebraMap (MvPolynomial σ F) _ pz / algebraMap (MvPolynomial σ F) _ qz)
    (hu_eq : uL = algebraMap (MvPolynomial σ F) _ pu / algebraMap (MvPolynomial σ F) _ qu)
    (hz : Transcendental F zL) {φ : MvPolynomial σ F →ₐ[F] F[X]}
    (hφqz : φ qz ≠ 0) (hφqu : φ qu ≠ 0) {z₀ : RatFunc F} (hz₀ : Transcendental F z₀)
    (hz₀_eq : z₀ = algebraMap F[X] (RatFunc F) (φ pz) / algebraMap F[X] (RatFunc F) (φ qz)) :
    let u₀ : RatFunc F := algebraMap F[X] (RatFunc F) (φ pu) / algebraMap F[X] (RatFunc F) (φ qu)
    let ι₀ : F⟮zL⟯ ≃ₐ[F] F⟮z₀⟯ :=
      (RatFunc.algEquivOfTranscendental zL hz).symm.trans (RatFunc.algEquivOfTranscendental z₀ hz₀)
    let φ₀ : F⟮zL⟯ →+* RatFunc F := (F⟮z₀⟯.val.comp ι₀.toAlgHom).toRingHom
    Polynomial.eval₂ φ₀ u₀ (minpoly F⟮zL⟯ uL) = 0 := by
  classical
  intro u₀ ι₀ φ₀
  let L := FractionRing (MvPolynomial σ F)
  let M : F⟮zL⟯[X] := minpoly F⟮zL⟯ uL
  by_cases hM : M = 0
  · change Polynomial.eval₂ φ₀ u₀ M = 0
    rw [hM, Polynomial.eval₂_zero]
  let ez := RatFunc.algEquivOfTranscendental zL hz
  let ez₀ := RatFunc.algEquivOfTranscendental z₀ hz₀
  let r : ℕ → RatFunc F := fun k ↦ ez.symm (M.coeff k)
  let Dpoly : F[X] := ∏ k ∈ Finset.range (M.natDegree + 1), (r k).denom
  have hDpoly0 : Dpoly ≠ 0 := Finset.prod_ne_zero_iff.mpr fun k _ ↦ (r k).denom_ne_zero
  let A : ℕ → F[X] := fun k ↦
    (r k).num * ∏ j ∈ (Finset.range (M.natDegree + 1)).erase k, (r j).denom
  let Dz : ℕ := (Finset.range (M.natDegree + 1)).sup fun k ↦ (A k).natDegree
  let Du : ℕ := M.natDegree
  let H : MvPolynomial σ F :=
    ∑ k ∈ Finset.range (Du + 1), homogEval (A k) Dz pz qz * pu ^ k * qu ^ (Du - k)
  let ψ₁ : MvPolynomial σ F →ₐ[F] L := IsScalarTower.toAlgHom F (MvPolynomial σ F) L
  let ψ₂ : MvPolynomial σ F →ₐ[F] RatFunc F := (IsScalarTower.toAlgHom F F[X] (RatFunc F)).comp φ
  have hψ₁qz : ψ₁ qz ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hqz
  have hψ₁qu : ψ₁ qu ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hqu
  have hψ₂qz : ψ₂ qz ≠ 0 := RatFunc.algebraMap_ne_zero hφqz
  have hψ₂qu : ψ₂ qu ≠ 0 := RatFunc.algebraMap_ne_zero hφqu
  have hdeg : ∀ k ∈ Finset.range (Du + 1), (A k).natDegree ≤ Dz := fun k hk ↦
    Finset.le_sup (f := fun j ↦ (A j).natDegree) hk
  have hH_L : ψ₁ H = 0 := by
    rw [algHom_eval_homog_sum ψ₁ hψ₁qz hψ₁qu hdeg, show ψ₁ pz / ψ₁ qz = zL from hz_eq.symm,
      show ψ₁ pu / ψ₁ qu = uL from hu_eq.symm]
    have hsum : Polynomial.aeval zL Dpoly *
          ∑ k ∈ Finset.range (Du + 1), (M.coeff k : L) * uL ^ k =
        ∑ k ∈ Finset.range (Du + 1), Polynomial.aeval zL (A k) * uL ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [← mul_assoc, ← aeval_prod_denom_mul_ratFunc hz _ r hk]
      congr 2
      simp [r, ez]
    have hroot : ∑ k ∈ Finset.range (Du + 1), (M.coeff k : L) * uL ^ k = 0 := by
      have h2 : Polynomial.eval₂ (algebraMap F⟮zL⟯ L) uL M = 0 := by
        rw [← Polynomial.aeval_def]; exact minpoly.aeval F⟮zL⟯ uL
      rwa [Polynomial.eval₂_eq_sum_range] at h2
    have h0 : Polynomial.aeval zL Dpoly *
        ∑ k ∈ Finset.range (Du + 1), Polynomial.aeval zL (A k) * uL ^ k = 0 := by
      simp [← hsum, hroot]
    have hDpoly_z : Polynomial.aeval zL Dpoly ≠ 0 := fun h ↦
      hDpoly0 ((_root_.transcendental_iff_injective.mp hz) (h.trans (map_zero _).symm))
    rw [(mul_eq_zero.mp h0).resolve_left hDpoly_z, mul_zero]
  have hH_R : ψ₂ H = 0 := by
    have hH0 : H = 0 := IsFractionRing.injective (MvPolynomial σ F) L (by simpa [ψ₁] using hH_L)
    rw [hH0, map_zero]
  rw [algHom_eval_homog_sum ψ₂ hψ₂qz hψ₂qu hdeg, show ψ₂ pz / ψ₂ qz = z₀ from hz₀_eq.symm,
    show ψ₂ pu / ψ₂ qu = u₀ from rfl] at hH_R
  have hsum₂ : Polynomial.aeval z₀ Dpoly * Polynomial.eval₂ φ₀ u₀ M =
      ∑ k ∈ Finset.range (Du + 1), Polynomial.aeval z₀ (A k) * u₀ ^ k := by
    rw [Polynomial.eval₂_eq_sum_range, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← mul_assoc, ← aeval_prod_denom_mul_ratFunc hz₀ _ r hk]
    rfl
  have hDpoly_z₀ : Polynomial.aeval z₀ Dpoly ≠ 0 := fun h ↦
    hDpoly0 ((_root_.transcendental_iff_injective.mp hz₀) (h.trans (map_zero _).symm))
  have hsum0 : ∑ k ∈ Finset.range (Du + 1), Polynomial.aeval z₀ (A k) * u₀ ^ k = 0 :=
    (mul_eq_zero.mp hH_R).resolve_left (mul_ne_zero (pow_ne_zero _ hψ₂qz) (pow_ne_zero _ hψ₂qu))
  rw [← hsum₂, mul_eq_zero] at hsum0
  exact hsum0.resolve_left hDpoly_z₀

private lemma exists_adjoin_pair_eq_and_finrank_le {F σ : Type*} [Field F] [Infinite F]
    {z u : FractionRing (MvPolynomial σ F)} (hz : Transcendental F z) (hu : IsAlgebraic F⟮z⟯ u)
    {pz qz : MvPolynomial σ F} (hqz : qz ≠ 0)
    (hz_eq : z = algebraMap (MvPolynomial σ F) _ pz / algebraMap (MvPolynomial σ F) _ qz) :
    ∃ w ∈ F⟮z, u⟯,
      F⟮z, u⟯ = F⟮w⟯ ∧
      Module.finrank F⟮z⟯ ↥(extendScalars (show F⟮z⟯ ≤ F⟮z, u⟯ from
        adjoin.mono F _ _ (by simp))) ≤
        max pz.totalDegree qz.totalDegree := by
  let L := FractionRing (MvPolynomial σ F)
  have hnotC : ∀ c : F, pz ≠ MvPolynomial.C c * qz := fun c hc ↦ hz <| by
    have hz_c : z = algebraMap F L c := by
      rw [hz_eq, hc, map_mul, ← MvPolynomial.algebraMap_eq,
        ← IsScalarTower.algebraMap_apply F (MvPolynomial σ F) L,
        mul_div_cancel_right₀ _ ((map_ne_zero_iff _ (IsFractionRing.injective _ L)).mpr hqz)]
    rw [hz_c]
    exact isAlgebraic_algebraMap c
  obtain ⟨pu, qu, hqu, hu_eq⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ F) u
  have hqu0 : qu ≠ 0 := nonZeroDivisors.ne_zero hqu
  obtain ⟨φ, hφqz, hφqu, hdeg, hz₀⟩ := exists_line_specialization_ratFunc hqz hqu0 hnotC
  let z₀ : RatFunc F := algebraMap F[X] (RatFunc F) (φ pz) / algebraMap F[X] (RatFunc F) (φ qz)
  let u₀ : RatFunc F := algebraMap F[X] (RatFunc F) (φ pu) / algebraMap F[X] (RatFunc F) (φ qu)
  let ι₀ : F⟮z⟯ ≃ₐ[F] F⟮z₀⟯ :=
    (RatFunc.algEquivOfTranscendental z hz).symm.trans (RatFunc.algEquivOfTranscendental z₀ hz₀)
  let φ₀ : F⟮z⟯ →+* RatFunc F := (F⟮z₀⟯.val.comp ι₀.toAlgHom).toRingHom
  have heval0 : Polynomial.eval₂ φ₀ u₀ (minpoly F⟮z⟯ u) = 0 :=
    minpoly_eval₂_specialization hqz hqu0 hz_eq hu_eq.symm hz hφqz hφqu hz₀ rfl
  let e_root : F⟮z⟯⟮u⟯ ≃ₐ[F⟮z⟯] AdjoinRoot (minpoly F⟮z⟯ u) :=
    (IntermediateField.adjoinRootEquivAdjoin F⟮z⟯ hu.isIntegral).symm
  let ψ_sub : F⟮z⟯⟮u⟯ →ₐ[F] RatFunc F :=
    { toRingHom := (AdjoinRoot.lift φ₀ u₀ heval0).comp e_root.toRingHom
      commutes' := fun c ↦ by
        change AdjoinRoot.lift φ₀ u₀ heval0 (e_root (algebraMap F F⟮z⟯⟮u⟯ c)) =
          algebraMap F (RatFunc F) c
        rw [IsScalarTower.algebraMap_apply F F⟮z⟯ F⟮z⟯⟮u⟯ c, e_root.commutes]
        change AdjoinRoot.lift φ₀ u₀ heval0
            (AdjoinRoot.of (minpoly F⟮z⟯ u) (algebraMap F F⟮z⟯ c)) = _
        rw [AdjoinRoot.lift_of]
        change (F⟮z₀⟯.val (ι₀ (algebraMap F F⟮z⟯ c)) : RatFunc F) = _
        rw [ι₀.commutes, F⟮z₀⟯.val.commutes] }
  have hle_zu : F⟮z⟯ ≤ F⟮z, u⟯ := adjoin.mono F _ _ (by simp)
  have hres_eq : (F⟮z⟯⟮u⟯).restrictScalars F = F⟮z, u⟯ := by
    rw [restrictScalars_adjoin_eq_sup, ← Set.singleton_union, adjoin_union]
  let e_zu : F⟮z, u⟯ ≃ₐ[F] F⟮z⟯⟮u⟯ :=
    (equivOfEq hres_eq.symm).trans (AlgEquiv.refl : ((F⟮z⟯⟮u⟯).restrictScalars F) ≃ₐ[F] F⟮z⟯⟮u⟯)
  let ψ : F⟮z, u⟯ →ₐ[F] RatFunc F := ψ_sub.comp e_zu.toAlgHom
  let S : IntermediateField F (RatFunc F) := ψ.fieldRange
  have hψ_incl (x : F⟮z⟯) : ψ (inclusion hle_zu x) = (ι₀ x : RatFunc F) := by
    change AdjoinRoot.lift φ₀ u₀ heval0 (e_root (e_zu (inclusion hle_zu x))) = _
    have h_e : e_zu (inclusion hle_zu x) = algebraMap F⟮z⟯ F⟮z⟯⟮u⟯ x := Subtype.ext rfl
    rw [h_e, e_root.commutes]
    change AdjoinRoot.lift φ₀ u₀ heval0 (AdjoinRoot.of (minpoly F⟮z⟯ u) x) = _
    rw [AdjoinRoot.lift_of]
    rfl
  have hle_z₀S : F⟮z₀⟯ ≤ S := adjoin_simple_le_iff.mpr
    ⟨inclusion hle_zu ⟨z, mem_adjoin_simple_self F z⟩, by
      change ψ (inclusion hle_zu ⟨z, mem_adjoin_simple_self F z⟩) = z₀
      rw [hψ_incl]
      have hgen : ι₀ (AdjoinSimple.gen F z) = AdjoinSimple.gen F z₀ := by
        apply Subtype.ext
        have hX : ((RatFunc.algEquivOfTranscendental z₀ hz₀) RatFunc.X : RatFunc F) = z₀ :=
          RatFunc.algEquivOfTranscendental_X z₀ hz₀
        change ((RatFunc.algEquivOfTranscendental z₀ hz₀)
          ((RatFunc.algEquivOfTranscendental z hz).symm (AdjoinSimple.gen F z)) : RatFunc F) = _
        rw [RatFunc.algEquivOfTranscendental_symm_gen, hX]
        rfl
      simpa [AdjoinSimple.gen] using congrArg Subtype.val hgen⟩
  let g₀ : RatFunc F := RatFunc.Luroth.generator S
  obtain ⟨w₀, hw₀⟩ := AlgHom.mem_fieldRange.mp (RatFunc.Luroth.generator_mem (E := S))
  have hS_eq : S = F⟮g₀⟯ := RatFunc.Luroth.eq_adjoin_generator
  let w : L := (w₀ : L)
  have hzu_le : F⟮z, u⟯ ≤ F⟮w⟯ := by
    intro y hy
    have hmem_S : ψ ⟨y, hy⟩ ∈ F⟮g₀⟯ := hS_eq ▸ ⟨⟨y, hy⟩, rfl⟩
    have himg : F⟮w₀⟯.map ψ = F⟮g₀⟯ := by
      rw [adjoin_map, Set.image_singleton, show ψ w₀ = g₀ from hw₀]
    rw [← himg, mem_map] at hmem_S
    obtain ⟨y', hy', hy'_eq⟩ := hmem_S
    rw [ψ.injective hy'_eq] at hy'
    have hy_map : y ∈ F⟮w₀⟯.map F⟮z, u⟯.val := (mem_lift ⟨y, hy⟩).mpr hy'
    rwa [adjoin_map, Set.image_singleton] at hy_map
  refine ⟨w, w₀.property, le_antisymm hzu_le (adjoin_simple_le_iff.mpr w₀.property), ?_⟩
  let E₁ := extendScalars hle_zu
  let E₂ := extendScalars hle_z₀S
  let τ : E₁ ≃+* E₂ :=
    { toFun := fun x ↦ ⟨ψ ⟨x.val, x.property⟩, ⟨⟨x.val, x.property⟩, rfl⟩⟩
      invFun := fun y ↦ ⟨(ψ.equivFieldRange.symm ⟨y.val, y.property⟩).val,
        (ψ.equivFieldRange.symm ⟨y.val, y.property⟩).property⟩
      left_inv := fun x ↦ Subtype.ext <|
        congrArg Subtype.val (ψ.equivFieldRange.left_inv ⟨x.val, x.property⟩)
      right_inv := fun y ↦ Subtype.ext <| congrArg Subtype.val
        (ψ.equivFieldRange.right_inv ⟨y.val, y.property⟩)
      map_mul' := fun _ _ ↦ Subtype.ext (map_mul ψ _ _)
      map_add' := fun _ _ ↦ Subtype.ext (map_add ψ _ _) }
  have hfin_eq : Module.finrank F⟮z⟯ E₁ = Module.finrank F⟮z₀⟯ E₂ :=
    Algebra.finrank_eq_of_equiv_equiv ι₀.toRingEquiv τ
      (RingHom.ext fun x ↦ Subtype.ext (hψ_incl x).symm)
  have _ : FiniteDimensional F⟮z₀⟯ (RatFunc F) :=
    Module.finite_of_finrank_pos (by
      rw [RatFunc.finrank_eq_max_natDegree]
      by_contra! h0
      obtain ⟨c, hc⟩ := (z₀.eq_C_iff).mpr ⟨by omega, by omega⟩
      rw [← RatFunc.algebraMap_eq_C] at hc
      change Transcendental F z₀ at hz₀
      exact hz₀ (hc ▸ isAlgebraic_algebraMap c))
  have hfin_rat_le : Module.finrank F⟮z₀⟯ (RatFunc F) ≤ max pz.totalDegree qz.totalDegree := by
    rw [RatFunc.finrank_eq_max_natDegree]
    have hnum_le : z₀.num.natDegree ≤ pz.totalDegree := by
      by_cases hpz : φ pz = 0
      · have hz0 : z₀ = 0 := by simp [z₀, hpz]
        simp [hz0]
      · exact (Polynomial.natDegree_le_of_dvd (RatFunc.num_div_dvd (φ pz) hφqz) hpz).trans
          (hdeg pz)
    exact max_le_max hnum_le
      ((Polynomial.natDegree_le_of_dvd (RatFunc.denom_div_dvd (φ pz) (φ qz)) hφqz).trans (hdeg qz))
  exact hfin_eq.symm ▸ (Submodule.finrank_le E₂.toSubmodule).trans hfin_rat_le

private lemma transcendental_of_adjoin_le {F L : Type*} [Field F] [Field L] [Algebra F L]
    {z w : L} (hz : Transcendental F z) (hle : F⟮z⟯ ≤ F⟮w⟯) :
    Transcendental F w := fun hw ↦ hz <| by
  have _ : Algebra.IsAlgebraic F F⟮w⟯ := isAlgebraic_adjoin_simple hw.isIntegral
  exact (Algebra.IsAlgebraic.isAlgebraic (R := F)
    (⟨z, hle (mem_adjoin_simple_self F z)⟩ : F⟮w⟯)).algHom F⟮w⟯.val

private lemma exists_adjoin_eq_of_le_of_forall_isAlgebraic {F σ : Type*} [Field F] [Infinite F]
    {z : FractionRing (MvPolynomial σ F)} (hz : Transcendental F z)
    (E : IntermediateField F (FractionRing (MvPolynomial σ F)))
    (hle : F⟮z⟯ ≤ E) (halg : ∀ u ∈ E, IsAlgebraic F⟮z⟯ u) :
    ∃ w : FractionRing (MvPolynomial σ F), E = F⟮w⟯ := by
  classical
  obtain ⟨pz, qz, hqz, hz_eq⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ F) z
  have hqz0 : qz ≠ 0 := nonZeroDivisors.ne_zero hqz
  let S : Set ℕ := { d : ℕ | ∃ w ∈ E, ∃ hzw : F⟮z⟯ ≤ F⟮w⟯,
    Module.finrank F⟮z⟯ ↥(extendScalars hzw) = d }
  have hS_ne : S.Nonempty := ⟨_, z, hle (mem_adjoin_simple_self F z), le_refl _, rfl⟩
  have hS_bdd : BddAbove S := by
    refine ⟨max pz.totalDegree qz.totalDegree, ?_⟩
    rintro d ⟨w, hwE, hzw, rfl⟩
    have hzw_eq : F⟮z, w⟯ = F⟮w⟯ := by
      refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin.mono F _ _ (by simp))
      rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨hzw (mem_adjoin_simple_self F z), mem_adjoin_simple_self F w⟩
    have hzu_le : F⟮z⟯ ≤ F⟮z, w⟯ := adjoin.mono F _ _ (by simp)
    let eqv : ↥(extendScalars hzw) ≃ₗ[F⟮z⟯] ↥(extendScalars hzu_le) :=
      { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (mem_extendScalars _).mpr
          (hzw_eq ▸ (mem_extendScalars _).mp hx)⟩
        invFun := fun ⟨x, hx⟩ ↦ ⟨x, (mem_extendScalars _).mpr
          (hzw_eq.symm ▸ (mem_extendScalars _).mp hx)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    rw [eqv.finrank_eq]
    exact (exists_adjoin_pair_eq_and_finrank_le hz (halg w hwE) hqz0 hz_eq.symm).choose_spec.2.2
  obtain ⟨w₀, hw₀E, hzw₀, hd₀⟩ := Nat.sSup_mem hS_ne hS_bdd
  refine ⟨w₀, le_antisymm ?_ (adjoin_simple_le_iff.mpr hw₀E)⟩
  intro u huE
  have hw₀_tr : Transcendental F w₀ := transcendental_of_adjoin_le hz hzw₀
  have hu_alg_w₀ : IsAlgebraic F⟮w₀⟯ u :=
    (halg u huE).tower_top_of_subalgebra_le (A := F⟮z⟯.toSubalgebra) (B := F⟮w₀⟯.toSubalgebra) hzw₀
  obtain ⟨pw₀, qw₀, hqw₀, hw₀_eq⟩ := IsFractionRing.div_surjective (A := MvPolynomial σ F) w₀
  obtain ⟨w₁, hw₁_mem, heq_w₁, _⟩ :=
    exists_adjoin_pair_eq_and_finrank_le hw₀_tr hu_alg_w₀ (nonZeroDivisors.ne_zero hqw₀) hw₀_eq.symm
  have hw₀u_le_E : F⟮w₀, u⟯ ≤ E := by
    rw [adjoin_le_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨hw₀E, huE⟩
  have hw₁E : w₁ ∈ E := hw₀u_le_E hw₁_mem
  have hzw₁ : F⟮z⟯ ≤ F⟮w₁⟯ := hzw₀.trans (heq_w₁ ▸ adjoin.mono F _ _ (by simp))
  have hd₁_le : Module.finrank F⟮z⟯ ↥(extendScalars hzw₁) ≤ sSup S :=
    le_csSup hS_bdd ⟨w₁, hw₁E, hzw₁, rfl⟩
  have hfin_w₁ : FiniteDimensional F⟮z⟯ ↥(extendScalars hzw₁) := by
    have : FiniteDimensional F⟮z⟯ ↥F⟮z⟯⟮w₁⟯ :=
      adjoin.finiteDimensional (halg w₁ hw₁E).isIntegral
    have heq_ext : extendScalars hzw₁ = F⟮z⟯⟮w₁⟯ := by
      apply restrictScalars_injective F
      rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, sup_eq_right.mpr hzw₁]
    exact (equivOfEq heq_ext.symm).toLinearEquiv.finiteDimensional
  have hle_ext : extendScalars hzw₀ ≤ extendScalars hzw₁ := by
    rw [extendScalars_le_extendScalars_iff, ← heq_w₁]
    exact adjoin.mono F _ _ (by simp)
  have heq_ext : extendScalars hzw₀ = extendScalars hzw₁ :=
    @IntermediateField.eq_of_le_of_finrank_le F⟮z⟯ _ _ _ _ _ _ hfin_w₁ hle_ext (hd₀ ▸ hd₁_le)
  have hres := congrArg (restrictScalars F) heq_ext
  rw [extendScalars_restrictScalars, extendScalars_restrictScalars] at hres
  have hu_w₁ : u ∈ F⟮w₁⟯ := by rw [← heq_w₁]; exact subset_adjoin F _ (by simp)
  rw [hres]
  exact hu_w₁

/-- **Multivariate Lüroth theorem (simple generation from algebraicity over `F⟮z⟯`)**: over an
infinite field `F`, any intermediate field `E` of `FractionRing (MvPolynomial σ F) / F` all of
whose elements are algebraic over a simple transcendental subfield `F⟮z⟯` is generated over `F` by a
single element `w`. -/
theorem exists_adjoin_eq_of_forall_isAlgebraic {F σ : Type*} [Field F] [Infinite F]
    {z : FractionRing (MvPolynomial σ F)} (hz : Transcendental F z)
    (E : IntermediateField F (FractionRing (MvPolynomial σ F)))
    (halg : ∀ u ∈ E, IsAlgebraic F⟮z⟯ u) :
    ∃ w : FractionRing (MvPolynomial σ F), E = F⟮w⟯ := by
  let L := FractionRing (MvPolynomial σ F)
  let M : IntermediateField F L := E ⊔ F⟮z⟯
  have halg_M : ∀ u ∈ M, IsAlgebraic F⟮z⟯ u := by
    have hM_eq : M = (adjoin F⟮z⟯ (E : Set L)).restrictScalars F := by
      rw [restrictScalars_adjoin_eq_sup, adjoin_self, sup_comm]
    have halg_adj : Algebra.IsAlgebraic F⟮z⟯ (adjoin F⟮z⟯ (E : Set L)) :=
      isAlgebraic_adjoin fun x hx ↦ (halg x hx).isIntegral
    intro u hu
    have hu' : u ∈ adjoin F⟮z⟯ (E : Set L) := by
      rwa [← mem_restrictScalars F, ← hM_eq]
    exact isAlgebraic_iff.mp (@Algebra.IsAlgebraic.isAlgebraic _ _ _ _ _ halg_adj ⟨u, hu'⟩)
  obtain ⟨w₀, hM_w₀⟩ := exists_adjoin_eq_of_le_of_forall_isAlgebraic hz M le_sup_right halg_M
  have hw₀_tr : Transcendental F w₀ :=
    transcendental_of_adjoin_le hz (hM_w₀ ▸ (le_sup_right : F⟮z⟯ ≤ M))
  let e : RatFunc F ≃ₐ[F] F⟮w₀⟯ := RatFunc.algEquivOfTranscendental w₀ hw₀_tr
  have hEM : E ≤ F⟮w₀⟯ := hM_w₀ ▸ le_sup_left
  let E' : IntermediateField F (RatFunc F) := (restrict hEM).comap e.toAlgHom
  let g' : RatFunc F := RatFunc.Luroth.generator E'
  have hE'_eq : E' = F⟮g'⟯ := RatFunc.Luroth.eq_adjoin_generator
  let w : L := (e g' : L)
  refine ⟨w, ?_⟩
  have hcomap_eq : E'.map e.toAlgHom = restrict hEM := by
    ext y
    rw [mem_map]
    refine ⟨?_, fun hy ↦ ⟨e.symm y, ?_, e.apply_symm_apply y⟩⟩
    · rintro ⟨x, hx, rfl⟩
      exact hx
    · change e (e.symm y) ∈ restrict hEM
      rwa [e.apply_symm_apply]
  have h1 : (E'.map e.toAlgHom).map F⟮w₀⟯.val = E := by
    rw [hcomap_eq]
    exact lift_restrict hEM
  have h2 : (F⟮g'⟯.map e.toAlgHom).map F⟮w₀⟯.val = F⟮w⟯ := by
    rw [adjoin_map, Set.image_singleton, adjoin_map, Set.image_singleton]
    rfl
  rw [← h1, hE'_eq, h2]

/-- **Multivariate Lüroth theorem (pure transcendence from elementwise algebraicity)**: over an
infinite field `F`, any intermediate field `E` of `FractionRing (MvPolynomial σ F) / F` all of
whose elements are algebraic over a simple transcendental subfield `F⟮z⟯` is purely transcendental
over `F`. -/
theorem isPurelyTranscendental_of_forall_isAlgebraic {F σ : Type*} [Field F] [Infinite F]
    {z : FractionRing (MvPolynomial σ F)} (hz : Transcendental F z)
    (E : IntermediateField F (FractionRing (MvPolynomial σ F)))
    (halg : ∀ u ∈ E, IsAlgebraic F⟮z⟯ u) :
    PaperLib.Algebra.IsPurelyTranscendental F E := by
  by_cases hbot : E = ⊥
  · subst hbot
    exact PaperLib.AlgEquiv.isPurelyTranscendental (IntermediateField.botEquiv F _).symm
  · obtain ⟨w, rfl⟩ := exists_adjoin_eq_of_forall_isAlgebraic hz E halg
    have hw_tr : Transcendental F w := fun halg_w ↦ hbot <| by
      have hw_bot : w ∈ (⊥ : IntermediateField F (FractionRing (MvPolynomial σ F))) := by
        rw [← PaperLib.MvPolynomial.algebraicClosure_fractionRing_eq_bot F σ,
          mem_algebraicClosure_iff]
        exact halg_w
      exact adjoin_simple_eq_bot_iff.mpr hw_bot
    have hind : AlgebraicIndependent F (fun _ : Unit ↦ w) :=
      algebraicIndependent_unique_type_iff.mpr hw_tr
    have hpt := PaperLib.AlgebraicIndependent.isPurelyTranscendental_adjoin_range hind
    rwa [Set.range_const] at hpt

/-- **Multivariate Lüroth theorem (tower form)**: over an infinite field `F`, if an intermediate
field `E` of `FractionRing (MvPolynomial σ F) / F` contains `F⟮z⟯` for a transcendental element `z`
and `extendScalars hle` is algebraic over `F⟮z⟯`, then `E` is purely transcendental over `F`. -/
theorem isPurelyTranscendental_of_algebraic_over_adjoin_transcendental {F σ : Type*} [Field F]
    [Infinite F] {z : FractionRing (MvPolynomial σ F)} (hz : Transcendental F z)
    (E : IntermediateField F (FractionRing (MvPolynomial σ F)))
    (hle : F⟮z⟯ ≤ E) [Algebra.IsAlgebraic F⟮z⟯ ↥(extendScalars hle)] :
    PaperLib.Algebra.IsPurelyTranscendental F E := by
  refine isPurelyTranscendental_of_forall_isAlgebraic hz E fun u hu ↦ ?_
  exact isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨u, hu⟩ : extendScalars hle))

/-- **Multivariate Lüroth theorem (transcendence degree `1`, simple generation)**: over an infinite
field `F`, any intermediate field `E` of `FractionRing (MvPolynomial σ F) / F` of transcendence
degree `1` over `F` is generated over `F` by a single element `w`. -/
theorem exists_adjoin_eq_of_trdeg_one {F σ : Type*} [Field F] [Infinite F]
    (E : IntermediateField F (FractionRing (MvPolynomial σ F)))
    (htr : Algebra.trdeg F E = 1) :
    ∃ w : FractionRing (MvPolynomial σ F), E = F⟮w⟯ := by
  have _ : FaithfulSMul F E :=
    (faithfulSMul_iff_algebraMap_injective F E).mpr (algebraMap F E).injective
  obtain ⟨s, hs⟩ := _root_.exists_isTranscendenceBasis F E
  have hcard : #s = 1 := hs.cardinalMk_eq_trdeg.trans htr
  have hne : Nonempty s := Cardinal.mk_ne_zero_iff.mp (hcard.symm ▸ one_ne_zero)
  have hsub : Subsingleton s := Cardinal.le_one_iff_subsingleton.mp hcard.le
  obtain ⟨z₀⟩ := hne
  have hs_eq : s = {z₀.val} := Set.ext fun x ↦
    ⟨fun hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx⟩ z₀), fun hx ↦ hx ▸ z₀.property⟩
  let z : FractionRing (MvPolynomial σ F) := (z₀.val : FractionRing (MvPolynomial σ F))
  have hz_tr : Transcendental F z :=
    (transcendental_algebraMap_iff E.val.injective).mpr (hs.1.transcendental z₀)
  have _ : Algebra.IsAlgebraic F⟮z₀.val⟯ E := by
    have h := hs.isAlgebraic_field
    rwa [Subtype.range_val, hs_eq] at h
  let e_z : F⟮z₀.val⟯ ≃ₐ[F] F⟮z⟯ :=
    (equivMap F⟮z₀.val⟯ E.val).trans (equivOfEq (by rw [adjoin_map, Set.image_singleton]; rfl))
  have halg_all : ∀ u ∈ E, IsAlgebraic F⟮z⟯ u := fun u hu ↦ by
    obtain ⟨p, hp0, hp_eval⟩ := Algebra.IsAlgebraic.isAlgebraic (R := F⟮z₀.val⟯) (⟨u, hu⟩ : E)
    refine ⟨p.map e_z.toRingHom, Polynomial.map_ne_zero hp0, ?_⟩
    have hp_val : Polynomial.eval₂ (E.val.toRingHom.comp (algebraMap F⟮z₀.val⟯ E)) u p = 0 := by
      rw [Polynomial.aeval_def] at hp_eval
      simpa [Polynomial.hom_eval₂] using congrArg E.val.toRingHom hp_eval
    have hcomp : (algebraMap F⟮z⟯ (FractionRing (MvPolynomial σ F))).comp e_z.toRingHom =
        E.val.toRingHom.comp (algebraMap F⟮z₀.val⟯ E) := RingHom.ext fun ⟨x, _⟩ ↦ rfl
    rwa [Polynomial.aeval_def, Polynomial.eval₂_map, hcomp]
  exact exists_adjoin_eq_of_forall_isAlgebraic hz_tr E halg_all

/-- **Multivariate Lüroth theorem (transcendence degree `1`, pure transcendence)**: over an infinite
field `F`, any intermediate field `E` of `FractionRing (MvPolynomial σ F) / F` of transcendence
degree `1` over `F` is purely transcendental over `F`. -/
theorem isPurelyTranscendental_of_trdeg_one {F σ : Type*} [Field F] [Infinite F]
    (E : IntermediateField F (FractionRing (MvPolynomial σ F)))
    (htr : Algebra.trdeg F E = 1) :
    PaperLib.Algebra.IsPurelyTranscendental F E := by
  obtain ⟨w, rfl⟩ := exists_adjoin_eq_of_trdeg_one E htr
  have hw_tr : Transcendental F w := fun halg_w ↦ by
    have _ : Algebra.IsAlgebraic F F⟮w⟯ := isAlgebraic_adjoin_simple halg_w.isIntegral
    have h0 : Algebra.trdeg F F⟮w⟯ = 0 := _root_.trdeg_eq_zero
    rw [htr] at h0
    exact one_ne_zero h0
  have hind : AlgebraicIndependent F (fun _ : Unit ↦ w) :=
    algebraicIndependent_unique_type_iff.mpr hw_tr
  have hpt := PaperLib.AlgebraicIndependent.isPurelyTranscendental_adjoin_range hind
  rwa [Set.range_const] at hpt

end IntermediateField

end MultivariateLuroth

section NoetherSpecialization

namespace MvPolynomial

private abbrev degMonomials (n d : ℕ) : Type :=
  { s : Fin (n + 1) →₀ ℕ // s.degree = d }

private lemma mem_finsuppAntidiag_univ_iff (n d : ℕ) (s : Fin (n + 1) →₀ ℕ) :
    s ∈ Finset.univ.finsuppAntidiag d ↔ s.degree = d := by
  rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

private local instance instFintypeDegMonomialsSubfieldLuroth (n d : ℕ) :
    Fintype (degMonomials n d) :=
  Fintype.subtype (Finset.univ.finsuppAntidiag d) (mem_finsuppAntidiag_univ_iff n d)

private noncomputable def segreCoeffPoly (R : Type*) [CommRing R] (n i d : ℕ)
    (s : degMonomials n d) : MvPolynomial (degMonomials n i × degMonomials n (d - i)) R :=
  ∑ a : degMonomials n i, ∑ b : degMonomials n (d - i),
    if a.val + b.val = s.val then X (a, b) else 0

private lemma map_segreCoeffPoly {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (n i d : ℕ) (s : degMonomials n d) :
    (segreCoeffPoly R n i d s).map φ = segreCoeffPoly S n i d s := by
  simp only [segreCoeffPoly, map_sum, apply_ite (MvPolynomial.map φ), map_X, map_zero]

private lemma sum_monomial_coeff_eq_of_isHomogeneous {R : Type*} [CommRing R] {n d : ℕ}
    {A : MvPolynomial (Fin (n + 1)) R} (hA : A.IsHomogeneous d) :
    ∑ a : degMonomials n d, monomial a.val (A.coeff a.val) = A := by
  ext m
  rw [coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : m.degree = d
  · rw [Finset.sum_eq_single (⟨m, hm⟩ : degMonomials n d)]
    · simp
    · intro a _ ha
      have hne : m ≠ a.val := fun h ↦ ha (Subtype.ext h.symm)
      simp [hne]
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  · rw [hA.coeff_eq_zero hm]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    have hne : m ≠ a.val := fun h ↦ hm (h.symm ▸ a.property)
    simp [hne]

private lemma eval_segreCoeffPoly_eq_coeff_mul {R : Type*} [CommRing R] {n i d : ℕ}
    (α : degMonomials n i → R) (β : degMonomials n (d - i) → R)
    (s : degMonomials n d) :
    let A : MvPolynomial (Fin (n + 1)) R :=
      ∑ a : degMonomials n i, monomial a.val (α a)
    let B : MvPolynomial (Fin (n + 1)) R :=
      ∑ b : degMonomials n (d - i), monomial b.val (β b)
    eval (fun p : degMonomials n i × degMonomials n (d - i) ↦ α p.1 * β p.2)
      (segreCoeffPoly R n i d s) = (A * B).coeff s.val := by
  intro A B
  have hAB : A * B = ∑ a : degMonomials n i, ∑ b : degMonomials n (d - i),
      monomial (a.val + b.val) (α a * β b) := by
    simp only [A, B, Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    exact Finset.sum_comm
  rw [hAB, coeff_sum]
  simp only [segreCoeffPoly, map_sum, coeff_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  simp only [apply_ite (eval _), map_zero, eval_X, coeff_monomial]
  exact if_congr eq_comm rfl rfl

private noncomputable def segreProportionalPoly {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (i : ℕ) (s₁ s₂ : degMonomials n d) :
    MvPolynomial (degMonomials n i × degMonomials n (d - i)) R :=
  C (P.coeff s₂.val) * segreCoeffPoly R n i d s₁ - C (P.coeff s₁.val) * segreCoeffPoly R n i d s₂

private noncomputable def segreFactorIdeal {R : Type*} [CommRing R] {n : ℕ} (d : ℕ)
    (P : MvPolynomial (Fin (n + 1)) R) (i : ℕ) :
    Ideal (MvPolynomial (degMonomials n i × degMonomials n (d - i)) R) :=
  determinantalIdeal R (degMonomials n i) (degMonomials n (d - i)) (Fin 2) ⊔
    Ideal.span (Set.range fun q : degMonomials n d × degMonomials n d ↦
      segreProportionalPoly d P i q.1 q.2)

private lemma map_segreFactorIdeal {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {n : ℕ} (d : ℕ) (P : MvPolynomial (Fin (n + 1)) R) (i : ℕ) :
    (segreFactorIdeal d P i).map (MvPolynomial.map φ) = segreFactorIdeal d (P.map φ) i := by
  rw [segreFactorIdeal, segreFactorIdeal, Ideal.map_sup, map_determinantalIdeal, Ideal.map_span,
    ← Set.range_comp]
  congr 1
  simp only [Function.comp_def, segreProportionalPoly, map_sub, map_mul, map_C, coeff_map,
    map_segreCoeffPoly]

private lemma factor_of_ne_zero_mem_zeroLocus_segreFactorIdeal {K : Type*} [Field K] {n d i : ℕ}
    (hi : i ≤ d) {P : MvPolynomial (Fin (n + 1)) K} (hPhom : P.IsHomogeneous d) (hP0 : P ≠ 0)
    {x : degMonomials n i × degMonomials n (d - i) → K}
    (hx : x ∈ zeroLocus K (segreFactorIdeal d P i)) (hx0 : x ≠ 0) :
    ∃ A B : MvPolynomial (Fin (n + 1)) K,
      A.IsHomogeneous i ∧ B.IsHomogeneous (d - i) ∧ P = A * B := by
  obtain ⟨⟨a₀, b₀⟩, hab₀⟩ : ∃ p, x p ≠ 0 := Function.ne_iff.mp hx0
  have hminor (a : degMonomials n i) (b : degMonomials n (d - i)) :
      x (a, b) * x (a₀, b₀) = x (a, b₀) * x (a₀, b) := by
    have heval := hx _
      (Ideal.mem_sup_left (mvPolynomialMinor_mem_determinantalIdeal ![a, a₀] ![b, b₀]))
    change aeval (fun ij : degMonomials n i × degMonomials n (d - i) ↦
        (Matrix.of fun r c ↦ x (r, c)) ij.1 ij.2)
      (Matrix.mvPolynomialMinor K ![a, a₀] ![b, b₀]) = 0 at heval
    rw [Matrix.aeval_mvPolynomialMinor, Matrix.det_fin_two] at heval
    simpa [Matrix.submatrix_apply, sub_eq_zero] using heval
  let α : degMonomials n i → K := fun a ↦ x (a, b₀) / x (a₀, b₀)
  let β : degMonomials n (d - i) → K := fun b ↦ x (a₀, b)
  have hx_eq : x = fun p ↦ α p.1 * β p.2 := by
    ext ⟨a, b⟩
    dsimp only [α, β]
    rw [div_mul_eq_mul_div, eq_div_iff hab₀, hminor a b]
  let A₀ : MvPolynomial (Fin (n + 1)) K := ∑ a : degMonomials n i, monomial a.val (α a)
  let B₀ : MvPolynomial (Fin (n + 1)) K := ∑ b : degMonomials n (d - i), monomial b.val (β b)
  have hA₀_hom : A₀.IsHomogeneous i :=
    IsHomogeneous.sum _ _ _ fun a _ ↦ isHomogeneous_monomial (α a) a.property
  have hB₀_hom : B₀.IsHomogeneous (d - i) :=
    IsHomogeneous.sum _ _ _ fun b _ ↦ isHomogeneous_monomial (β b) b.property
  have hAB₀_hom : (A₀ * B₀).IsHomogeneous d := by
    simpa [Nat.add_sub_of_le hi] using hA₀_hom.mul hB₀_hom
  have hA₀_ne : A₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin (n + 1)) K ↦ q.coeff a₀.val) h0
    rw [coeff_sum, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_eq_single a₀] at hc
    · simp only [coeff_monomial, ↓reduceIte, α, div_self hab₀] at hc
      exact one_ne_zero hc
    · intro a _ ha
      simp [coeff_monomial, show a₀.val ≠ a.val from fun h ↦ ha (Subtype.ext h.symm)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hB₀_ne : B₀ ≠ 0 := by
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin (n + 1)) K ↦ q.coeff b₀.val) h0
    rw [coeff_sum, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply,
      Finset.sum_eq_single b₀] at hc
    · simp only [coeff_monomial, ↓reduceIte, β] at hc
      exact hab₀ hc
    · intro b _ hb
      simp [coeff_monomial, show b₀.val ≠ b.val from fun h ↦ hb (Subtype.ext h.symm)]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  obtain ⟨s₂', hs₂'⟩ := exists_coeff_ne_zero hP0
  let s₂ : degMonomials n d := ⟨s₂', by_contra fun hne ↦ hs₂' (hPhom.coeff_eq_zero hne)⟩
  have hprop (s₁ : degMonomials n d) :
      P.coeff s₂.val * (A₀ * B₀).coeff s₁.val = P.coeff s₁.val * (A₀ * B₀).coeff s₂.val := by
    have heval := hx _ (Ideal.mem_sup_right (Ideal.subset_span ⟨(s₁, s₂), rfl⟩))
    rw [aeval_eq_eval, hx_eq] at heval
    simp only [segreProportionalPoly, map_sub, map_mul, eval_C,
      eval_segreCoeffPoly_eq_coeff_mul] at heval
    exact sub_eq_zero.mp heval
  let μ : K := (A₀ * B₀).coeff s₂.val / P.coeff s₂.val
  have hμ0 : μ ≠ 0 := by
    intro hμ
    have hs₂_AB : (A₀ * B₀).coeff s₂.val = 0 := (div_eq_zero_iff.mp hμ).resolve_right hs₂'
    apply mul_ne_zero hA₀_ne hB₀_ne
    ext m
    by_cases hm : m.degree = d
    · have hp := hprop ⟨m, hm⟩
      rw [hs₂_AB, mul_zero] at hp
      exact (mul_eq_zero.mp hp).resolve_left hs₂'
    · exact hAB₀_hom.coeff_eq_zero hm
  have hAB_eq : A₀ * B₀ = C μ * P := by
    ext m
    rw [coeff_C_mul]
    by_cases hm : m.degree = d
    · have hp := hprop ⟨m, hm⟩
      have hs₂_ne : P.coeff s₂.val ≠ 0 := hs₂'
      refine mul_left_cancel₀ hs₂_ne ?_
      dsimp only [μ]
      rw [hp]
      field_simp [hs₂_ne]
    · rw [hAB₀_hom.coeff_eq_zero hm, hPhom.coeff_eq_zero hm, mul_zero]
  refine ⟨C μ⁻¹ * A₀, B₀, hA₀_hom.C_mul μ⁻¹, hB₀_hom, ?_⟩
  rw [mul_assoc, hAB_eq, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hμ0, C_1, one_mul]

private lemma eval_segreFactorIdeal_of_mul {E : Type*} [Field E] {n d i : ℕ}
    {A B : MvPolynomial (Fin (n + 1)) E} (hA : A.IsHomogeneous i) (hB : B.IsHomogeneous (d - i))
    {q : MvPolynomial (degMonomials n i × degMonomials n (d - i)) E}
    (hq : q ∈ segreFactorIdeal d (A * B) i) :
    eval (fun p : degMonomials n i × degMonomials n (d - i) ↦ A.coeff p.1.val * B.coeff p.2.val) q =
      0 := by
  let x : degMonomials n i × degMonomials n (d - i) → E := fun p ↦ A.coeff p.1.val * B.coeff p.2.val
  have hminor : determinantalIdeal E (degMonomials n i) (degMonomials n (d - i)) (Fin 2) ≤
      RingHom.ker (eval x) := by
    rw [determinantalIdeal_le_iff]
    intro row col
    rw [RingHom.mem_ker, ← aeval_eq_eval]
    change aeval (fun ij : degMonomials n i × degMonomials n (d - i) ↦
        (Matrix.of fun r c ↦ x (r, c)) ij.1 ij.2)
      (Matrix.mvPolynomialMinor E row col) = 0
    rw [Matrix.aeval_mvPolynomialMinor, Matrix.det_fin_two]
    simp only [Matrix.submatrix_apply, Matrix.of_apply, x]
    ring
  have hlin : Ideal.span (Set.range fun q : degMonomials n d × degMonomials n d ↦
      segreProportionalPoly d (A * B) i q.1 q.2) ≤ RingHom.ker (eval x) := by
    rw [Ideal.span_le]
    rintro _ ⟨⟨s₁, s₂⟩, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have hA_eq := sum_monomial_coeff_eq_of_isHomogeneous hA
    have hB_eq := sum_monomial_coeff_eq_of_isHomogeneous hB
    simp only [segreProportionalPoly, map_sub, map_mul, eval_C]
    have hev₁ := eval_segreCoeffPoly_eq_coeff_mul (n := n) (i := i) (d := d)
      (fun a ↦ A.coeff a.val) (fun b ↦ B.coeff b.val) s₁
    have hev₂ := eval_segreCoeffPoly_eq_coeff_mul (n := n) (i := i) (d := d)
      (fun a ↦ A.coeff a.val) (fun b ↦ B.coeff b.val) s₂
    dsimp only at hev₁ hev₂
    rw [hA_eq, hB_eq] at hev₁ hev₂
    rw [hev₁, hev₂]
    ring
  exact (RingHom.mem_ker (f := eval x)).mp ((sup_le hminor hlin) hq)

private lemma mem_poly_ideal_of_mem_ratFunc_ideal {F : Type*} [Field F] {τ : Type*}
    {I : Ideal (MvPolynomial τ F[X])} {q : MvPolynomial τ F[X]}
    (hq : q.map (algebraMap F[X] (RatFunc F)) ∈
      I.map (MvPolynomial.map (algebraMap F[X] (RatFunc F)))) :
    ∃ D : F[X], D ≠ 0 ∧ C D * q ∈ I := by
  let _ : Algebra (MvPolynomial τ F[X]) (MvPolynomial τ (RatFunc F)) :=
    MvPolynomial.algebraMvPolynomial
  have _ : IsLocalization ((nonZeroDivisors F[X]).map (C : F[X] →+* MvPolynomial τ F[X]))
      (MvPolynomial τ (RatFunc F)) :=
    MvPolynomial.isLocalization (nonZeroDivisors F[X]) (RatFunc F)
  have h_alg : algebraMap (MvPolynomial τ F[X]) (MvPolynomial τ (RatFunc F)) =
      MvPolynomial.map (algebraMap F[X] (RatFunc F)) := rfl
  rw [← h_alg, IsLocalization.algebraMap_mem_map_algebraMap_iff
    (M := (nonZeroDivisors F[X]).map (C : F[X] →+* MvPolynomial τ F[X]))] at hq
  obtain ⟨m, hm, hmq⟩ := hq
  obtain ⟨D, hD, rfl⟩ := Submonoid.mem_map.mp hm
  exact ⟨D, nonZeroDivisors.ne_zero hD, by simpa [Algebra.smul_def] using hmq⟩

private lemma exists_isHomogeneous_mul_eq_of_reducible {K : Type*} [Field K] {n d : ℕ}
    (hd : 2 ≤ d) {P : MvPolynomial (Fin (n + 1)) K} (hP_hom : P.IsHomogeneous d) (hP0 : P ≠ 0)
    (hred : ¬ Irreducible P) :
    ∃ i : ℕ, 1 ≤ i ∧ i < d ∧
      ∃ A B : MvPolynomial (Fin (n + 1)) K,
        A.IsHomogeneous i ∧ B.IsHomogeneous (d - i) ∧ P = A * B := by
  have hnu : ¬ IsUnit P := fun hu ↦ by
    have hdeg0 := (isUnit_iff_totalDegree_eq_zero hP0).mp hu
    rw [hP_hom.totalDegree hP0] at hdeg0
    omega
  rw [irreducible_iff] at hred
  push Not at hred
  obtain ⟨A, B, hP_eq, hnuA, hnuB⟩ := hred hnu
  have hAB0 : A * B ≠ 0 := hP_eq ▸ hP0
  have hA0 : A ≠ 0 := left_ne_zero_of_mul hAB0
  have hB0 : B ≠ 0 := right_ne_zero_of_mul hAB0
  have hA_hom : A.IsHomogeneous A.totalDegree := (hP_eq ▸ hP_hom).of_mul_left hB0
  have hB_hom : B.IsHomogeneous B.totalDegree := (hP_eq ▸ hP_hom).of_mul_right hA0
  have hdeg_sum : A.totalDegree + B.totalDegree = d := by
    rw [← totalDegree_mul_of_isDomain hA0 hB0, ← hP_eq, hP_hom.totalDegree hP0]
  have hA_pos : 1 ≤ A.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hnuA ((isUnit_iff_totalDegree_eq_zero hA0).mpr h0)
  have hB_pos : 1 ≤ B.totalDegree :=
    Nat.pos_of_ne_zero fun h0 ↦ hnuB ((isUnit_iff_totalDegree_eq_zero hB0).mpr h0)
  refine ⟨A.totalDegree, hA_pos, by omega, A, B, hA_hom, ?_, hP_eq⟩
  rwa [show d - A.totalDegree = B.totalDegree by omega]

private lemma pencil_contradiction_at_reducible_fiber {F : Type*} [Field F] {n d : ℕ}
    (hd : 2 ≤ d) {f g : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous d) (hg0 : g ≠ 0)
    (hinf : ({c : F | ¬ (f + C c * g).IsAbsolutelyIrreducible}).Infinite)
    (Ppoly : MvPolynomial (Fin (n + 1)) F[X])
    (hPpoly : Ppoly = f.map Polynomial.C + C Polynomial.X * g.map Polynomial.C)
    (hpow : ∀ i ∈ Finset.Ico 1 d, ∀ v : degMonomials n i × degMonomials n (d - i),
      ∃ m : ℕ, 0 < m ∧
        X v ^ m ∈ segreFactorIdeal d (Ppoly.map (algebraMap F[X] (RatFunc F))) i) :
    False := by
  classical
  have hclear : ∀ (i : { i : ℕ // i ∈ Finset.Ico 1 d })
      (v : degMonomials n i.val × degMonomials n (d - i.val)),
      ∃ (m : ℕ) (D : F[X]), 0 < m ∧ D ≠ 0 ∧ C D * X v ^ m ∈ segreFactorIdeal d Ppoly i.val := by
    intro ⟨i, hi⟩ v
    obtain ⟨m, hm_pos, hm_mem⟩ := hpow i hi v
    have hmem_map : (X v ^ m : MvPolynomial _ F[X]).map (algebraMap F[X] (RatFunc F)) ∈
        (segreFactorIdeal d Ppoly i).map (MvPolynomial.map (algebraMap F[X] (RatFunc F))) := by
      rw [map_segreFactorIdeal, map_pow, map_X]
      exact hm_mem
    obtain ⟨D, hD0, hDmem⟩ := mem_poly_ideal_of_mem_ratFunc_ideal hmem_map
    exact ⟨m, D, hm_pos, hD0, hDmem⟩
  choose m D _ hD0 hDmem using hclear
  obtain ⟨s₀, hs₀⟩ := exists_coeff_ne_zero hg0
  let D₀ : F[X] := Polynomial.C (g.coeff s₀) * Polynomial.X + Polynomial.C (f.coeff s₀)
  have hD₀ : D₀ ≠ 0 := fun h0 ↦ hs₀ <| by
    have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) h0
    simpa [D₀] using hc1
  let Dprod : F[X] := D₀ * ∏ i : { i : ℕ // i ∈ Finset.Ico 1 d }, ∏ v, D i v
  have hDprod : Dprod ≠ 0 := mul_ne_zero hD₀
    (Finset.prod_ne_zero_iff.mpr fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun v _ ↦ hD0 i v)
  obtain ⟨c, hc_red, hc_not_root⟩ :=
    (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hDprod)).nonempty
  have hc_eval : Dprod.eval c ≠ 0 := hc_not_root
  have hD₀_eval : D₀.eval c ≠ 0 := fun h0 ↦ hc_eval (by simp [Dprod, h0])
  have hfc_ne : f + C c * g ≠ 0 := fun h0 ↦ hD₀_eval <| by
    have hc_coeff := congrArg (fun q : MvPolynomial (Fin (n + 1)) F ↦ q.coeff s₀) h0
    rw [AddMonoidAlgebra.coeff_add, add_apply, coeff_C_mul, AddMonoidAlgebra.coeff_zero,
      FunLike.coe_zero, Pi.zero_apply] at hc_coeff
    dsimp only [D₀]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    linear_combination hc_coeff
  let Fbar := AlgebraicClosure F
  let fc : MvPolynomial (Fin (n + 1)) Fbar := (f + C c * g).map (algebraMap F Fbar)
  have hfc_ne' : fc ≠ 0 :=
    (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap F Fbar).injective)).mpr hfc_ne
  have hfc_red : ¬ Irreducible fc := (isAbsolutelyIrreducible_iff (f := f + C c * g)).not.mp hc_red
  obtain ⟨i, hi1, hid, A, B, hA_hom, hB_hom, hfc_eq⟩ :=
    exists_isHomogeneous_mul_eq_of_reducible hd ((hf.add (hg.C_mul c)).map _) hfc_ne' hfc_red
  have hfc_eq' : fc = A * B := hfc_eq
  obtain ⟨a₀', ha₀'⟩ := exists_coeff_ne_zero (left_ne_zero_of_mul (hfc_eq' ▸ hfc_ne'))
  obtain ⟨b₀', hb₀'⟩ := exists_coeff_ne_zero (right_ne_zero_of_mul (hfc_eq' ▸ hfc_ne'))
  let a₀ : degMonomials n i := ⟨a₀', by_contra fun hne ↦ ha₀' (hA_hom.coeff_eq_zero hne)⟩
  let b₀ : degMonomials n (d - i) := ⟨b₀', by_contra fun hne ↦ hb₀' (hB_hom.coeff_eq_zero hne)⟩
  let v₀ : degMonomials n i × degMonomials n (d - i) := (a₀, b₀)
  let i' : { i : ℕ // i ∈ Finset.Ico 1 d } := ⟨i, Finset.mem_Ico.mpr ⟨hi1, hid⟩⟩
  let φc : F[X] →+* Fbar := (algebraMap F Fbar).comp (Polynomial.evalRingHom c)
  have hPpoly_map : Ppoly.map φc = fc := by
    have hφc_C : φc.comp Polynomial.C = algebraMap F Fbar := by
      ext a; simp [φc, Polynomial.coe_evalRingHom]
    have hφc_X : φc Polynomial.X = algebraMap F Fbar c := by
      simp [φc, Polynomial.coe_evalRingHom]
    rw [hPpoly]
    change (f.map Polynomial.C + C Polynomial.X * g.map Polynomial.C).map φc =
      (f + C c * g).map (algebraMap F Fbar)
    simp only [map_add, map_mul, map_C, map_map, hφc_C, hφc_X]
  have hmem_fc : (C (D i' v₀) * X v₀ ^ m i' v₀).map φc ∈ segreFactorIdeal d fc i := by
    rw [← hPpoly_map, ← map_segreFactorIdeal φc]
    exact Ideal.mem_map_of_mem _ (hDmem i' v₀)
  have hev0 := eval_segreFactorIdeal_of_mul hA_hom hB_hom (hfc_eq' ▸ hmem_fc)
  simp only [map_mul, map_C, map_pow, map_X, eval_C, eval_X] at hev0
  have hDiv_eval : (D i' v₀).eval c ≠ 0 := fun h0 ↦ hc_eval <| by
    have hdvd₁ : D i' v₀ ∣ ∏ v, D i' v := Finset.dvd_prod_of_mem _ (Finset.mem_univ v₀)
    have hdvd₂ : (∏ v, D i' v) ∣ ∏ j : { i : ℕ // i ∈ Finset.Ico 1 d }, ∏ v, D j v :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ i')
    obtain ⟨q, hq⟩ := dvd_mul_of_dvd_right (hdvd₁.trans hdvd₂) D₀
    change Polynomial.eval c (D₀ * ∏ j, ∏ v, D j v) = 0
    rw [hq, Polynomial.eval_mul, h0, zero_mul]
  have hφc_ne : φc (D i' v₀) ≠ 0 := by
    change algebraMap F Fbar ((D i' v₀).eval c) ≠ 0
    exact (map_ne_zero_iff _ (algebraMap F Fbar).injective).mpr hDiv_eval
  exact (mul_ne_zero hφc_ne (pow_ne_zero _ (mul_ne_zero ha₀' hb₀'))) hev0

/-- **Noether specialization (factorization over `AlgebraicClosure (RatFunc F)`)**: over any field
`F` and degree `d ≥ 2`, if homogeneous degree-`d` forms `f, g : MvPolynomial (Fin (n + 1)) F` fail
to be absolutely irreducible on infinitely many fibers `f + C c * g`, then the generic pencil
member `f + T * g` factors over `AlgebraicClosure (RatFunc F)` into homogeneous polynomials of
positive degrees `i` and `d - i`. -/
theorem exists_isHomogeneous_mul_eq_pencil {F : Type*} [Field F] {n d : ℕ} (hd : 2 ≤ d)
    {f g : MvPolynomial (Fin (n + 1)) F} (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hinf : ({c : F | ¬ (f + C c * g).IsAbsolutelyIrreducible}).Infinite) :
    ∃ i : ℕ, 1 ≤ i ∧ i < d ∧
      ∃ A B : MvPolynomial (Fin (n + 1)) (AlgebraicClosure (RatFunc F)),
        A.IsHomogeneous i ∧ B.IsHomogeneous (d - i) ∧
        (f.map (algebraMap F (RatFunc F)) + C RatFunc.X * g.map (algebraMap F (RatFunc F))).map
          (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))) = A * B := by
  classical
  let K := RatFunc F
  let Ω := AlgebraicClosure K
  let P : MvPolynomial (Fin (n + 1)) K :=
    f.map (algebraMap F K) + C RatFunc.X * g.map (algebraMap F K)
  let Ppoly : MvPolynomial (Fin (n + 1)) F[X] :=
    f.map Polynomial.C + C Polynomial.X * g.map Polynomial.C
  have hP_eq_map : P = Ppoly.map (algebraMap F[X] K) := by
    have hcomp : (algebraMap F[X] K).comp Polynomial.C = algebraMap F K := by
      ext c; rw [RingHom.comp_apply, RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]
    have hX : algebraMap F[X] K Polynomial.X = RatFunc.X := RatFunc.algebraMap_X
    simp only [P, Ppoly, map_add, map_mul, map_C, map_map, hcomp, hX]
  have hP_hom : P.IsHomogeneous d := (hf.map _).add ((hg.map _).C_mul _)
  by_cases hg0 : g = 0
  · subst hg0
    simp only [map_zero, mul_zero, add_zero] at hinf ⊢
    obtain ⟨c, hc⟩ := hinf.nonempty
    simp only [Set.mem_ofPred_eq] at hc
    by_cases hf0 : f = 0
    · subst hf0
      refine ⟨1, le_rfl, by omega, 0, 0,
        isHomogeneous_zero _ _ _, isHomogeneous_zero _ _ _, by simp⟩
    · have hmap_ne : (f.map (algebraMap F K)).map (algebraMap K Ω) ≠ 0 := by
        rw [map_map]
        exact (map_ne_zero_iff _ (MvPolynomial.map_injective _
          ((algebraMap K Ω).comp (algebraMap F K)).injective)).mpr hf0
      have hmap_irr : ¬ Irreducible ((f.map (algebraMap F K)).map (algebraMap K Ω)) := fun hirr ↦
        hc ((isAbsolutelyIrreducible_map_iff (L := K)).mp (isAbsolutelyIrreducible_iff.mpr hirr))
      exact exists_isHomogeneous_mul_eq_of_reducible hd ((hf.map _).map _) hmap_ne hmap_irr
  have hP0 : P ≠ 0 := by
    intro h0
    obtain ⟨s, hs⟩ := exists_coeff_ne_zero hg0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin (n + 1)) K ↦ q.coeff s) h0
    simp only [P, AddMonoidAlgebra.coeff_add, add_apply, coeff_map, coeff_C_mul,
      AddMonoidAlgebra.coeff_zero, FunLike.coe_zero, Pi.zero_apply] at hcoeff
    dsimp only [K] at hcoeff
    simp only [RatFunc.algebraMap_eq_C] at hcoeff
    rw [← RatFunc.algebraMap_C, ← RatFunc.algebraMap_C, ← RatFunc.algebraMap_X, ← map_mul,
      ← map_add] at hcoeff
    have hpoly : Polynomial.C (f.coeff s) + Polynomial.X * Polynomial.C (g.coeff s) = 0 :=
      RatFunc.algebraMap_injective F (hcoeff.trans (map_zero _).symm)
    have hc1 := congrArg (fun p : F[X] ↦ p.coeff 1) hpoly
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, zero_add,
      Polynomial.coeff_X_mul, Polynomial.coeff_zero] at hc1
    exact hs hc1
  by_contra! hnofact
  have hsub (i : ℕ) (hi1 : 1 ≤ i) (hid : i < d) :
      zeroLocus Ω (segreFactorIdeal d P i) ⊆ {0} := by
    intro x hx
    by_contra hx0
    have hx' : x ∈ zeroLocus Ω (segreFactorIdeal d (P.map (algebraMap K Ω)) i) := by
      rw [← map_segreFactorIdeal (algebraMap K Ω)]
      intro q hq
      have hle : (segreFactorIdeal d P i).map (MvPolynomial.map (algebraMap K Ω)) ≤
          RingHom.ker (eval x) := by
        rw [Ideal.map_le_iff_le_comap]
        intro r hr
        rw [Ideal.mem_comap, RingHom.mem_ker, eval_map, ← aeval_def]
        exact hx r hr
      exact (RingHom.mem_ker (f := eval x)).mp (hle hq)
    have hPΩ_ne : P.map (algebraMap K Ω) ≠ 0 :=
      (map_ne_zero_iff _ (MvPolynomial.map_injective _ (algebraMap K Ω).injective)).mpr hP0
    obtain ⟨A, B, hA, hB, hAB⟩ := factor_of_ne_zero_mem_zeroLocus_segreFactorIdeal
      (le_of_lt hid) (hP_hom.map _) hPΩ_ne hx' (Set.mem_singleton_iff.not.mp hx0)
    exact hnofact i hi1 hid A B hA hB hAB
  have hpow : ∀ i ∈ Finset.Ico 1 d, ∀ v : degMonomials n i × degMonomials n (d - i),
      ∃ m : ℕ, 0 < m ∧ X v ^ m ∈ segreFactorIdeal d (Ppoly.map (algebraMap F[X] K)) i := by
    intro i hi
    have hi_mem := Finset.mem_Ico.mp hi
    rw [← hP_eq_map]
    exact ((projective_nullstellensatz_tfae (K := Ω) (segreFactorIdeal d P i)).out 1 4).mp
      (hsub i hi_mem.1 hi_mem.2)
  exact pencil_contradiction_at_reducible_fiber hd hf hg hg0 hinf Ppoly rfl hpow

/-- **Noether's specialization irreducibility theorem for pencils (infinite reducible locus)**: over
any field `F` and degree `d ≥ 2`, if homogeneous degree-`d` forms
`f, g : MvPolynomial (Fin (n + 1)) F` have infinitely many scalars `c : F` with `f + C c * g`
reducible, then the generic member
`f.map (algebraMap F (RatFunc F)) + C RatFunc.X * g.map (algebraMap F (RatFunc F))` is not
absolutely irreducible. -/
theorem not_isAbsolutelyIrreducible_pencil_of_infinite {F : Type*} [Field F] {n d : ℕ}
    (hd : 2 ≤ d) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hinf : ({c : F | ¬ Irreducible (f + C c * g)}).Infinite) :
    ¬ (f.map (algebraMap F (RatFunc F)) +
      C RatFunc.X * g.map (algebraMap F (RatFunc F))).IsAbsolutelyIrreducible := by
  have hinf' : ({c : F | ¬ (f + C c * g).IsAbsolutelyIrreducible}).Infinite :=
    hinf.mono fun c hc h_abs ↦ (Set.mem_ofPred_eq ▸ hc) h_abs.irreducible
  obtain ⟨i, hi1, hid, A, B, hA, hB, hAB⟩ := exists_isHomogeneous_mul_eq_pencil hd hf hg hinf'
  intro habs
  have hP_irr : Irreducible ((f.map (algebraMap F (RatFunc F)) +
      C RatFunc.X * g.map (algebraMap F (RatFunc F))).map
      (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F)))) :=
    habs.irreducible_map_algebraicClosure
  have hAB0 : A * B ≠ 0 := hAB ▸ hP_irr.ne_zero
  rcases hP_irr.isUnit_or_isUnit hAB with huA | huB
  · have h0 := (isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul hAB0)).mp huA
    rw [hA.totalDegree (left_ne_zero_of_mul hAB0)] at h0
    omega
  · have h0 := (isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul hAB0)).mp huB
    rw [hB.totalDegree (right_ne_zero_of_mul hAB0)] at h0
    omega

/-- **Noether's specialization irreducibility theorem for pencils (all fibers reducible)**: over
any infinite field `F` (in particular any algebraically closed field) and degree `d ≥ 2`, if
`f + C c * g` is reducible for every `c : F`, then the generic member
`f.map (algebraMap F (RatFunc F)) + C RatFunc.X * g.map (algebraMap F (RatFunc F))` is not
absolutely irreducible. -/
theorem not_isAbsolutelyIrreducible_pencil_of_forall_reducible {F : Type*} [Field F] [Infinite F]
    {n d : ℕ} (hd : 2 ≤ d) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hred : ∀ c : F, ¬ Irreducible (f + C c * g)) :
    ¬ (f.map (algebraMap F (RatFunc F)) +
      C RatFunc.X * g.map (algebraMap F (RatFunc F))).IsAbsolutelyIrreducible :=
  not_isAbsolutelyIrreducible_pencil_of_infinite hd hf hg
    (Set.infinite_univ.mono fun c _ ↦ hred c)

/-- **Noether's specialization factorization theorem (all fibers reducible)**: over any infinite
field `F` (in particular any algebraically closed field) and degree `d ≥ 2`, if `f + C c * g` is
reducible for every `c : F`, then `f + T * g` factors over `AlgebraicClosure (RatFunc F)` into
homogeneous polynomials of positive degrees `i` and `d - i`. -/
theorem exists_isHomogeneous_mul_eq_pencil_of_forall {F : Type*} [Field F] [Infinite F] {n d : ℕ}
    (hd : 2 ≤ d) {f g : MvPolynomial (Fin (n + 1)) F}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous d)
    (hred : ∀ c : F, ¬ Irreducible (f + C c * g)) :
    ∃ i : ℕ, 1 ≤ i ∧ i < d ∧
      ∃ A B : MvPolynomial (Fin (n + 1)) (AlgebraicClosure (RatFunc F)),
        A.IsHomogeneous i ∧ B.IsHomogeneous (d - i) ∧
        (f.map (algebraMap F (RatFunc F)) + C RatFunc.X * g.map (algebraMap F (RatFunc F))).map
          (algebraMap (RatFunc F) (AlgebraicClosure (RatFunc F))) = A * B :=
  exists_isHomogeneous_mul_eq_pencil hd hf hg
    (Set.infinite_univ.mono fun c _ h_abs ↦ hred c h_abs.irreducible)

end MvPolynomial

end NoetherSpecialization

section Witnesses

namespace IntermediateField

private lemma bivariate_trdeg_one_purelyTranscendental_aux (F : Type*) [Field F] [Infinite F] :
    let L := FractionRing (MvPolynomial (Fin 2) F)
    let x₀ := PaperLib.MvPolynomial.fractionRingX F (Fin 2) 0
    let x₁ := PaperLib.MvPolynomial.fractionRingX F (Fin 2) 1
    let t : L := x₀ / x₁
    let E : IntermediateField F L := F⟮t ^ 2, t ^ 3⟯
    Transcendental F (t ^ 2) ∧ F⟮t ^ 2⟯ < E ∧ E = F⟮t⟯ ∧
      PaperLib.Algebra.IsPurelyTranscendental F E := by
  intro L x₀ x₁ t E
  have hx₀0 : x₀ ≠ 0 := PaperLib.MvPolynomial.fractionRingX_ne_zero F 0
  have hx₁0 : x₁ ≠ 0 := PaperLib.MvPolynomial.fractionRingX_ne_zero F 1
  have ht0 : t ≠ 0 := div_ne_zero hx₀0 hx₁0
  have ht_tr : Transcendental F t := by
    have hx₁_tr : Transcendental F⟮x₀⟯ x₁ := algebraicIndependent_unique_type_iff.mp
      (PaperLib.MvPolynomial.algebraicIndependent_fractionRingX_finTwo_one_over_zero F)
    intro ht_alg
    have ht_alg' : IsAlgebraic F⟮x₀⟯ t := ht_alg.tower_top F⟮x₀⟯
    have : Algebra.IsAlgebraic F⟮x₀⟯ F⟮x₀⟯⟮t⟯ := isAlgebraic_adjoin_simple ht_alg'.isIntegral
    have hx₁_in : x₁ ∈ (F⟮x₀⟯⟮t⟯).restrictScalars F := by
      have hx₁_eq : x₁ = x₀ / t := by dsimp only [t]; field_simp [hx₀0, hx₁0]
      rw [hx₁_eq, restrictScalars_adjoin_eq_sup]
      exact div_mem (le_sup_left (a := F⟮x₀⟯) (b := F⟮t⟯) (mem_adjoin_simple_self F x₀))
        (le_sup_right (a := F⟮x₀⟯) (b := F⟮t⟯) (mem_adjoin_simple_self F t))
    exact hx₁_tr (isAlgebraic_iff.mp (Algebra.IsAlgebraic.isAlgebraic (⟨x₁, hx₁_in⟩ : F⟮x₀⟯⟮t⟯)))
  have ht_alg_sq : IsAlgebraic F⟮t ^ 2⟯ t := by
    refine ⟨Polynomial.X ^ 2 - Polynomial.C ⟨t ^ 2, mem_adjoin_simple_self F (t ^ 2)⟩,
      Polynomial.X_pow_sub_C_ne_zero (by decide : 0 < 2) _, ?_⟩
    simp
  have hz_tr : Transcendental F (t ^ 2) := fun halg_z ↦ ht_tr <| by
    have : Algebra.IsAlgebraic F F⟮t ^ 2⟯ := isAlgebraic_adjoin_simple halg_z.isIntegral
    have : Algebra.IsAlgebraic F⟮t ^ 2⟯ F⟮t ^ 2⟯⟮t⟯ :=
      isAlgebraic_adjoin_simple ht_alg_sq.isIntegral
    have htrans := Algebra.IsAlgebraic.trans F F⟮t ^ 2⟯ F⟮t ^ 2⟯⟮t⟯
    exact isAlgebraic_iff.mp (@Algebra.IsAlgebraic.isAlgebraic _ _ _ _ _ htrans
      (⟨t, mem_adjoin_simple_self F⟮t ^ 2⟯ t⟩ : (F⟮t ^ 2⟯⟮t⟯).restrictScalars F))
  have hE_eq_t : E = F⟮t⟯ := by
    refine le_antisymm (adjoin_le_iff.mpr ?_) (adjoin_simple_le_iff.mpr ?_)
    · rw [Set.insert_subset_iff, Set.singleton_subset_iff]
      exact ⟨pow_mem (mem_adjoin_simple_self F t) 2, pow_mem (mem_adjoin_simple_self F t) 3⟩
    · have ht_div : t = t ^ 3 / t ^ 2 := by
        rw [pow_succ', mul_div_cancel_right₀ _ (pow_ne_zero 2 ht0)]
      rw [ht_div]
      exact div_mem (subset_adjoin F _ (by simp)) (subset_adjoin F _ (by simp))
  have hlt : F⟮t ^ 2⟯ < E := by
    refine lt_of_le_of_ne (adjoin.mono F _ _ (by simp)) fun heq ↦ ?_
    let e := RatFunc.algEquivOfTranscendental t ht_tr
    have himg : (F⟮(RatFunc.X : RatFunc F) ^ 2⟯ : IntermediateField F (RatFunc F)).map e.toAlgHom =
        ⊤ := by
      rw [adjoin_map, Set.image_singleton]
      ext ⟨x, hx⟩
      simp only [mem_top, iff_true]
      have hx' : x ∈ F⟮t ^ 2⟯ := by rw [heq, hE_eq_t]; exact hx
      have hy : (⟨x, hx⟩ : F⟮t⟯) ∈ adjoin F {e ((RatFunc.X : RatFunc F) ^ 2)} := by
        rw [← mem_lift ⟨x, hx⟩]
        change x ∈ (adjoin F {e ((RatFunc.X : RatFunc F) ^ 2)}).map F⟮t⟯.val
        rw [adjoin_map, Set.image_singleton]
        simpa [e] using hx'
      exact hy
    have htop2 : (F⟮(RatFunc.X : RatFunc F) ^ 2⟯ : IntermediateField F (RatFunc F)) = ⊤ := by
      have hinv := congrArg (comap e.toAlgHom) himg
      rw [comap_map] at hinv
      refine hinv.trans (by
        ext x
        simp only [mem_top, iff_true]
        change e x ∈ (⊤ : IntermediateField F F⟮t⟯)
        exact mem_top)
    have hfin := PaperLib.RatFunc.finrank_over_adjoin_X_sq F
    rw [htop2, IntermediateField.finrank_top] at hfin
    omega
  have hle_t2 : F⟮t ^ 2⟯ ≤ E := hlt.le
  have heq_ext : extendScalars hle_t2 = F⟮t ^ 2⟯⟮t⟯ := by
    apply restrictScalars_injective F
    rw [extendScalars_restrictScalars, restrictScalars_adjoin_eq_sup, hE_eq_t,
      sup_eq_right.mpr (hle_t2.trans hE_eq_t.le)]
  have : Algebra.IsAlgebraic F⟮t ^ 2⟯ ↥(extendScalars hle_t2) :=
    heq_ext ▸ isAlgebraic_adjoin_simple ht_alg_sq.isIntegral
  exact ⟨hz_tr, hlt, hE_eq_t,
    isPurelyTranscendental_of_algebraic_over_adjoin_transcendental hz_tr E hle_t2⟩

/-- Positive bivariate witness for multivariate Lüroth's theorem: over `F := AlgebraicClosure ℚ`,
in `FractionRing (MvPolynomial (Fin 2) F)` with `t = x₀ / x₁`, the subfield `F⟮t ^ 2, t ^ 3⟯`
strictly contains `F⟮t ^ 2⟯`, equals `F⟮t⟯`, and is purely transcendental over `F`. -/
theorem exists_bivariate_trdeg_one_purelyTranscendental_witness :
    let F := AlgebraicClosure ℚ
    let L := FractionRing (MvPolynomial (Fin 2) F)
    let x₀ := PaperLib.MvPolynomial.fractionRingX F (Fin 2) 0
    let x₁ := PaperLib.MvPolynomial.fractionRingX F (Fin 2) 1
    let t : L := x₀ / x₁
    let E : IntermediateField F L := F⟮t ^ 2, t ^ 3⟯
    Transcendental F (t ^ 2) ∧ F⟮t ^ 2⟯ < E ∧ E = F⟮t⟯ ∧
      PaperLib.Algebra.IsPurelyTranscendental F E :=
  bivariate_trdeg_one_purelyTranscendental_aux (AlgebraicClosure ℚ)

/-- Sharpness of transcendence degree `1` in multivariate Lüroth's theorem: over
`F := AlgebraicClosure ℚ`, in `L = FractionRing (MvPolynomial (Fin 2) F)`, the full field
`(⊤ : IntermediateField F L)` has transcendence degree `2` over `F` and is not generated by a
single element `w`. -/
theorem not_exists_adjoin_eq_fractionRing_fin_two :
    let F := AlgebraicClosure ℚ
    let L := FractionRing (MvPolynomial (Fin 2) F)
    Algebra.trdeg F (⊤ : IntermediateField F L) = 2 ∧
      ¬ ∃ w : L, (⊤ : IntermediateField F L) = F⟮w⟯ := by
  intro F L
  have htr_L : Algebra.trdeg F L = 2 := by
    dsimp only [L]
    rw [PaperLib.MvPolynomial.trdeg_fractionRing F (Fin 2)]
    simp
  have htr_top : Algebra.trdeg F (⊤ : IntermediateField F L) = 2 := by
    rw [(IntermediateField.topEquiv (F := F) (E := L)).trdeg_eq, htr_L]
  refine ⟨htr_top, ?_⟩
  rintro ⟨w, hw⟩
  have htr_w : Algebra.trdeg F F⟮w⟯ ≤ 1 := by
    by_cases halg : IsAlgebraic F w
    · have _ : Algebra.IsAlgebraic F F⟮w⟯ := isAlgebraic_adjoin_simple halg.isIntegral
      rw [_root_.trdeg_eq_zero]
      exact zero_le_one
    · rw [Transcendental.trdeg_adjoin_eq_one halg]
  rw [← hw, htr_top] at htr_w
  norm_num at htr_w

end IntermediateField

namespace MvPolynomial

/-- Sharpness witness for `[Infinite F]` in affine line specialization: over `ZMod 2`, the nonzero
polynomial `X 0 * X 1 * (X 0 + X 1)` vanishes identically on `Fin 2 → ZMod 2`. -/
theorem exists_ne_zero_eval_eq_zero_zmod_two :
    ∃ p : MvPolynomial (Fin 2) (ZMod 2),
      p ≠ 0 ∧ ∀ v : Fin 2 → ZMod 2, eval v p = 0 := by
  refine ⟨X 0 * X 1 * (X 0 + X 1), ?_, fun v ↦ ?_⟩
  · intro h0
    have hcoeff := congrArg (fun q : MvPolynomial (Fin 2) (ZMod 2) ↦
      q.coeff (Finsupp.single 0 2 + Finsupp.single 1 1)) h0
    simp only [X, mul_add, monomial_mul_monomial, one_mul, AddMonoidAlgebra.coeff_add,
      add_apply, coeff_monomial, AddMonoidAlgebra.coeff_zero, FunLike.coe_zero,
      Pi.zero_apply] at hcoeff
    have h1 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 =
        Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 0 1 := by
      ext i; fin_cases i <;> simp
    have h2 : Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1 ≠
        Finsupp.single 0 1 + Finsupp.single 1 1 + Finsupp.single 1 1 := by
      intro heq
      have h0' := DFunLike.congr_fun heq 0
      simp at h0'
    rw [ite_eq_left h1, ite_eq_right h2, add_zero] at hcoeff
    exact one_ne_zero hcoeff
  · simp only [map_mul, map_add, eval_X]
    exact (by decide : ∀ a b : ZMod 2, a * b * (a + b) = 0) (v 0) (v 1)

/-- Positive witness for Noether's specialization theorem: over `F := AlgebraicClosure ℚ`, the
pencil `X 0 ^ 2 + C c * X 1 ^ 2` in `MvPolynomial (Fin 3) F` is reducible for every `c : F`, and
its generic member over `RatFunc F` is not absolutely irreducible. -/
theorem not_isAbsolutelyIrreducible_pencil_sq_witness :
    let F := AlgebraicClosure ℚ
    let f : MvPolynomial (Fin 3) F := X 0 ^ 2
    let g : MvPolynomial (Fin 3) F := X 1 ^ 2
    f.IsHomogeneous 2 ∧ g.IsHomogeneous 2 ∧ f ≠ 0 ∧ g ≠ 0 ∧
      (∀ c : F, ¬ Irreducible (f + C c * g)) ∧
      ¬ (f.map (algebraMap F (RatFunc F)) +
        C RatFunc.X * g.map (algebraMap F (RatFunc F))).IsAbsolutelyIrreducible := by
  intro F f g
  have hf_hom : f.IsHomogeneous 2 := isHomogeneous_X_pow 0 2
  have hg_hom : g.IsHomogeneous 2 := isHomogeneous_X_pow 1 2
  have hred : ∀ c : F, ¬ Irreducible (f + C c * g) := fun c hirr ↦ by
    have hdeg : (Polynomial.X ^ 2 + Polynomial.C c : F[X]).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_add_C (by decide : 0 < 2) c]
      decide
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (Polynomial.X ^ 2 + Polynomial.C c) hdeg
    rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at hr
    have hfac : f + C c * g = (X 0 - C r * X 1) * (X 0 + C r * X 1) := by
      rw [eq_neg_of_add_eq_zero_right hr, map_neg, map_pow]
      dsimp only [f, g]
      ring
    have hnu : ∀ s : F, ¬ IsUnit (X 0 + C s * X 1 : MvPolynomial (Fin 3) F) := fun s hu ↦ by
      have hne : (X 0 + C s * X 1 : MvPolynomial (Fin 3) F) ≠ 0 := fun h0 ↦ by
        simpa using congrArg (eval ![1, 0, 0]) h0
      have hhom : (X 0 + C s * X 1 : MvPolynomial (Fin 3) F).IsHomogeneous 1 :=
        (isHomogeneous_X F 0).add ((isHomogeneous_X F 1).C_mul s)
      have h0 := (isUnit_iff_totalDegree_eq_zero hne).mp hu
      rw [hhom.totalDegree hne] at h0
      exact one_ne_zero h0
    rcases hirr.isUnit_or_isUnit hfac with hu1 | hu2
    · exact hnu (-r) (by simpa [sub_eq_add_neg] using hu1)
    · exact hnu r hu2
  exact ⟨hf_hom, hg_hom, pow_ne_zero 2 (X_ne_zero 0), pow_ne_zero 2 (X_ne_zero 1), hred,
    not_isAbsolutelyIrreducible_pencil_of_forall_reducible le_rfl hf_hom hg_hom hred⟩

/-- Sharpness of infinitude of the reducible fiber in Noether's specialization theorem: over
`F := AlgebraicClosure ℚ`, the quadratic pencil `f + C c * g` with `f = X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2`
and `g = -(X 1 ^ 2 + X 2 ^ 2)` is reducible at `c = 1`, yet `f + C 0 * g` is irreducible and the
generic member `f_T + T * g_T` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_pencil_finite_reducible_witness :
    let F := AlgebraicClosure ℚ
    let f : MvPolynomial (Fin 3) F := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2
    let g : MvPolynomial (Fin 3) F := -(X 1 ^ 2 + X 2 ^ 2)
    f.IsHomogeneous 2 ∧ g.IsHomogeneous 2 ∧ f ≠ 0 ∧ g ≠ 0 ∧
      ¬ Irreducible (f + C 1 * g) ∧ Irreducible (f + C 0 * g) ∧
      (f.map (algebraMap F (RatFunc F)) +
        C RatFunc.X * g.map (algebraMap F (RatFunc F))).IsAbsolutelyIrreducible := by
  intro F f g
  have hf_hom : f.IsHomogeneous 2 :=
    ((isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)).add (isHomogeneous_X_pow 2 2)
  have hg_hom : g.IsHomogeneous 2 :=
    ((isHomogeneous_X_pow 1 2).add (isHomogeneous_X_pow 2 2)).neg
  have hg0 : g ≠ 0 := fun h0 ↦ by
    simpa [g] using congrArg (eval ![0, 1, 0]) h0
  have h1_red : ¬ Irreducible (f + C 1 * g) := by
    have heq : f + C 1 * g = (X 0 : MvPolynomial (Fin 3) F) * X 0 := by
      dsimp only [f, g]; simp only [C_1, one_mul]; ring
    rw [heq]
    intro hirr
    have hnu : ¬ IsUnit (X 0 : MvPolynomial (Fin 3) F) := fun hu ↦ by
      have h0 := (isUnit_iff_totalDegree_eq_zero (X_ne_zero 0)).mp hu
      rw [totalDegree_X] at h0
      exact one_ne_zero h0
    rcases hirr.isUnit_or_isUnit rfl with hu | hu <;> exact hnu hu
  have hf_diag : f = diagonalForm (1 : Fin 3 → F) 2 := by
    simp only [f, diagonalForm_def, Fin.sum_univ_three, Pi.one_apply, C_1, one_mul]
  have hf_abs : f.IsAbsolutelyIrreducible := by
    rw [hf_diag]
    exact isAbsolutelyIrreducible_diagonalForm le_rfl (by omega)
      (by norm_num : ((2 : ℕ) : F) ≠ 0) (fun _ ↦ one_ne_zero)
  let cvec : Fin 3 → RatFunc F := fun i ↦ if i = 0 then 1 else 1 - RatFunc.X
  have hgen_diag : f.map (algebraMap F (RatFunc F)) +
      C RatFunc.X * g.map (algebraMap F (RatFunc F)) = diagonalForm cvec 2 := by
    simp only [f, g, cvec, map_add, map_neg, map_pow, map_X, diagonalForm_def, Fin.sum_univ_three,
      Fin.isValue, ↓reduceIte, C_1, one_mul, Fin.reduceEq, C_sub]
    ring
  have hgen_abs : (f.map (algebraMap F (RatFunc F)) +
      C RatFunc.X * g.map (algebraMap F (RatFunc F))).IsAbsolutelyIrreducible := by
    rw [hgen_diag]
    have h1X : (1 - RatFunc.X : RatFunc F) ≠ 0 := fun h0 ↦
      RatFunc.transcendental_X (K := F) (sub_eq_zero.mp h0 ▸ isAlgebraic_one)
    refine isAbsolutelyIrreducible_diagonalForm le_rfl (by omega)
      (by norm_num : ((2 : ℕ) : RatFunc F) ≠ 0) fun i ↦ ?_
    fin_cases i <;> simp [cvec, h1X]
  exact ⟨hf_hom, hg_hom, hf_abs.ne_zero, hg0, h1_red, by simpa using hf_abs.irreducible, hgen_abs⟩

private lemma irreducible_X_add_C_mul_X {K : Type*} [Field K] (c : K) :
    Irreducible ((X 0 : MvPolynomial (Fin 2) K) + C c * X 1) := by
  let p : MvPolynomial (Fin 2) K := X 0 + C c * X 1
  have hp0 : p ≠ 0 := fun h0 ↦ by
    simpa [p] using congrArg (eval ![1, 0]) h0
  have hp_deg : p.totalDegree = 1 :=
    ((isHomogeneous_X K 0).add ((isHomogeneous_X K 1).C_mul c)).totalDegree hp0
  refine ⟨fun hu ↦ one_ne_zero (hp_deg ▸ (isUnit_iff_totalDegree_eq_zero hp0).mp hu),
    fun A B hAB ↦ ?_⟩
  have hAB0 : A * B ≠ 0 := hAB ▸ hp0
  have hsum : A.totalDegree + B.totalDegree = 1 := by
    rw [← totalDegree_mul_of_isDomain (left_ne_zero_of_mul hAB0) (right_ne_zero_of_mul hAB0),
      ← hAB, hp_deg]
  rcases (by omega : A.totalDegree = 0 ∨ B.totalDegree = 0) with h0 | h0
  · exact .inl ((isUnit_iff_totalDegree_eq_zero (left_ne_zero_of_mul hAB0)).mpr h0)
  · exact .inr ((isUnit_iff_totalDegree_eq_zero (right_ne_zero_of_mul hAB0)).mpr h0)

/-- Sharpness of `2 ≤ d` in Noether's specialization theorem: over any field `F`, the degree-`1`
pencil `X 0 + C c * X 1` in `MvPolynomial (Fin 2) F` is irreducible for every `c : F`, and its
generic member over `RatFunc F` is absolutely irreducible. -/
theorem isAbsolutelyIrreducible_pencil_deg_one_witness (F : Type*) [Field F] :
    let f : MvPolynomial (Fin 2) F := X 0
    let g : MvPolynomial (Fin 2) F := X 1
    f.IsHomogeneous 1 ∧ g.IsHomogeneous 1 ∧ f ≠ 0 ∧ g ≠ 0 ∧
      (∀ c : F, Irreducible (f + C c * g)) ∧
      (f.map (algebraMap F (RatFunc F)) +
        C RatFunc.X * g.map (algebraMap F (RatFunc F))).IsAbsolutelyIrreducible := by
  intro f g
  refine ⟨isHomogeneous_X F 0, isHomogeneous_X F 1, X_ne_zero 0, X_ne_zero 1,
    fun c ↦ irreducible_X_add_C_mul_X c, ?_⟩
  rw [isAbsolutelyIrreducible_iff]
  simp only [f, g, map_add, map_mul, map_C, map_X]
  exact irreducible_X_add_C_mul_X _

end MvPolynomial

end Witnesses
