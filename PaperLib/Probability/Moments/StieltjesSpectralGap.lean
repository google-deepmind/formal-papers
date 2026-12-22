module

public import PaperLib.Probability.Moments.StieltjesDeterminacyExt
public import Mathlib.MeasureTheory.Measure.Support

import PaperLib.Probability.Moments.ShohatTamarkin
import PaperLib.RingTheory.PowerSeries.StieltjesHankel

/-!
# Maximal Spectral Gap under Stieltjes Indeterminacy

This module establishes the positive-spectral-gap phenomenon for S-indeterminate Stieltjes
moment sequences on `[0, ∞)` under standard Lean axioms:

* `MeasureTheory.exists_pos_measure_Iio_eq_zero_of_ne`: any Stieltjes moment sequence admitting
  two distinct representing finite Borel measures on `[0, ∞)` also admits a representing measure
  supported on `[ξ, ∞)` for some `ξ > 0`.
* `MeasureTheory.existsUnique_maximal_gap_of_stieltjes_indeterminate`: the supremum `ξ^*` of lower
  support bounds of representing measures satisfies `0 < ξ^* < ∞`, there exists a unique
  representing measure `μ^*` supported on `[ξ^*, ∞)` (with `inf supp μ^* = ξ^*`), no representing
  measure has `inf supp μ > ξ^*`, and any representing measure with `inf supp μ = ξ^*` equals
  `μ^*`.

## Main declarations

* `MeasureTheory.exists_pos_measure_Iio_eq_zero_of_ne`
* `MeasureTheory.existsUnique_maximal_gap_of_stieltjes_indeterminate`

## References

* Alan D. Sokal, James Walrad, *Continued-fraction characterization of Stieltjes moment
  sequences with support in $[\xi, \infty)$*, arXiv:2404.12131 (2024) (source licensed under CC
  BY 4.0).
-/

public section

open PaperLib.Polynomial

open scoped BigOperators ENNReal NNReal Topology

section MaximalSpectralGap

open MeasureTheory Filter PowerSeries PaperLib.PowerSeries

private def stieltjesGapYZ (c : ℕ → ℝ) (ξ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (1, 1)
  | k + 1 =>
    let p := stieltjesGapYZ c ξ k
    let z' := p.2 - ξ * c (2 * k + 1) * p.1
    (p.1 + c (2 * k + 2) * z', z')

private lemma stieltjesGapYZ_zero (c : ℕ → ℝ) (ξ : ℝ) :
    stieltjesGapYZ c ξ 0 = (1, 1) := rfl

private lemma stieltjesGapYZ_succ_fst (c : ℕ → ℝ) (ξ : ℝ) (k : ℕ) :
    (stieltjesGapYZ c ξ (k + 1)).1 =
      (stieltjesGapYZ c ξ k).1 + c (2 * k + 2) * (stieltjesGapYZ c ξ (k + 1)).2 := rfl

private lemma stieltjesGapYZ_succ_snd (c : ℕ → ℝ) (ξ : ℝ) (k : ℕ) :
    (stieltjesGapYZ c ξ (k + 1)).2 =
      (stieltjesGapYZ c ξ k).2 - ξ * c (2 * k + 1) * (stieltjesGapYZ c ξ k).1 := rfl

private lemma continuous_stieltjesGapYZ (c : ℕ → ℝ) (k : ℕ) :
    Continuous (fun ξ : ℝ ↦ (stieltjesGapYZ c ξ k).1) ∧
      Continuous (fun ξ : ℝ ↦ (stieltjesGapYZ c ξ k).2) := by
  induction k with
  | zero => exact ⟨continuous_const, continuous_const⟩
  | succ k ih =>
    have hz : Continuous (fun ξ : ℝ ↦ (stieltjesGapYZ c ξ (k + 1)).2) := by
      simp_rw [stieltjesGapYZ_succ_snd]
      exact ih.2.sub ((continuous_id.mul continuous_const).mul ih.1)
    have hy : Continuous (fun ξ : ℝ ↦ (stieltjesGapYZ c ξ (k + 1)).1) := by
      simp_rw [stieltjesGapYZ_succ_fst]
      exact ih.1.add (continuous_const.mul hz)
    exact ⟨hy, hz⟩

private noncomputable def gapShiftedAlpha (c : ℕ → ℝ) (ξ : ℝ) (j : ℕ) : ℝ :=
  if j % 2 = 0 then
    let k := j / 2
    (stieltjesGapYZ c ξ (k + 1)).2 / (c (2 * k) * c (2 * k + 1) * (stieltjesGapYZ c ξ k).2)
  else
    let k := j / 2
    (stieltjesGapYZ c ξ k).2 / (c (2 * k + 1) * c (2 * k + 2) * (stieltjesGapYZ c ξ (k + 1)).2)

private lemma gapShiftedAlpha_even (c : ℕ → ℝ) (ξ : ℝ) (k : ℕ) :
    gapShiftedAlpha c ξ (2 * k) =
      (stieltjesGapYZ c ξ (k + 1)).2 / (c (2 * k) * c (2 * k + 1) * (stieltjesGapYZ c ξ k).2) := by
  simp [gapShiftedAlpha]

private lemma gapShiftedAlpha_odd (c : ℕ → ℝ) (ξ : ℝ) (k : ℕ) :
    gapShiftedAlpha c ξ (2 * k + 1) =
      (stieltjesGapYZ c ξ k).2 / (c (2 * k + 1) * c (2 * k + 2) * (stieltjesGapYZ c ξ (k + 1)).2) :=
  by simp [gapShiftedAlpha, show (2 * k + 1) / 2 = k by omega]

private lemma gapShiftedAlpha_pos {c : ℕ → ℝ} (hc_pos : ∀ k, 0 < c k) {ξ : ℝ}
    (hz_pos : ∀ k, 0 < (stieltjesGapYZ c ξ k).2) (j : ℕ) :
    0 < gapShiftedAlpha c ξ j := by
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul, gapShiftedAlpha_even]
    exact div_pos (hz_pos (k + 1)) (mul_pos (mul_pos (hc_pos _) (hc_pos _)) (hz_pos k))
  · rw [gapShiftedAlpha_odd]
    exact div_pos (hz_pos k) (mul_pos (mul_pos (hc_pos _) (hc_pos _)) (hz_pos (k + 1)))

private lemma stieltjesCFParam_gapShiftedAlpha {c : ℕ → ℝ} (hc0 : c 0 = 1)
    (hc_pos : ∀ k, 0 < c k) (ξ : ℝ)
    (hz_pos : ∀ k, 0 < (stieltjesGapYZ c ξ k).2) (k : ℕ) :
    stieltjesCFParam (gapShiftedAlpha c ξ) (2 * k) = c (2 * k) * (stieltjesGapYZ c ξ k).2 ^ 2 ∧
      stieltjesCFParam (gapShiftedAlpha c ξ) (2 * k + 1) =
        c (2 * k + 1) / ((stieltjesGapYZ c ξ k).2 * (stieltjesGapYZ c ξ (k + 1)).2) := by
  induction k with
  | zero =>
    have h0 : stieltjesCFParam (gapShiftedAlpha c ξ) 0 =
        c 0 * (stieltjesGapYZ c ξ 0).2 ^ 2 := by
      simp [stieltjesGapYZ_zero, hc0]
    refine ⟨h0, ?_⟩
    rw [Nat.mul_zero, zero_add, stieltjesCFParam_succ, stieltjesCFParam_zero, mul_one,
      show (0 : ℕ) = 2 * 0 by rfl, gapShiftedAlpha_even, Nat.mul_zero, zero_add, hc0,
      stieltjesGapYZ_zero, one_mul, one_mul, mul_one]
    have hc1 := (hc_pos 1).ne'
    have hz1 := (hz_pos 1).ne'
    field_simp
  | succ k ih =>
    have hc_ne : ∀ j, c j ≠ 0 := fun j ↦ (hc_pos j).ne'
    have hz_ne : ∀ j, (stieltjesGapYZ c ξ j).2 ≠ 0 := fun j ↦ (hz_pos j).ne'
    have heven : stieltjesCFParam (gapShiftedAlpha c ξ) (2 * (k + 1)) =
        c (2 * (k + 1)) * (stieltjesGapYZ c ξ (k + 1)).2 ^ 2 := by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, stieltjesCFParam_succ,
        gapShiftedAlpha_odd, ih.2, show 2 * k + 1 + 1 = 2 * k + 2 by omega]
      field_simp [hc_ne (2 * k + 1), hc_ne (2 * k + 2), hz_ne k, hz_ne (k + 1)]
    refine ⟨heven, ?_⟩
    rw [stieltjesCFParam_succ, heven, gapShiftedAlpha_even]
    field_simp [hc_ne (2 * (k + 1)), hc_ne (2 * (k + 1) + 1), hz_ne (k + 1), hz_ne (k + 2)]

private lemma xiBinomTransform_sFraction_gapShiftedAlpha {α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (ξ : ℝ) (hz_pos : ∀ k, 0 < (stieltjesGapYZ (stieltjesCFParam α) ξ k).2) :
    xiBinomTransform ξ (sFraction (gapShiftedAlpha (stieltjesCFParam α) ξ)) = sFraction α := by
  let c := stieltjesCFParam α
  have hc0 : c 0 = 1 := stieltjesCFParam_zero α
  have hc_pos : ∀ k, 0 < c k := stieltjesCFParam_pos hα
  have hc_ne : ∀ k, c k ≠ 0 := fun k ↦ (hc_pos k).ne'
  have hz_ne : ∀ k, (stieltjesGapYZ c ξ k).2 ≠ 0 := fun k ↦ (hz_pos k).ne'
  have hαc : ∀ k, α k = (c k * c (k + 1))⁻¹ := fun k ↦
    eq_inv_of_mul_eq_one_left (stieltjesCFParam_mul_succ hα k)
  rw [sFraction_eq_jFraction, xiBinomTransform_jFraction, sFraction_eq_jFraction]
  congr 1
  · funext k
    cases k with
    | zero =>
      change gapShiftedAlpha c ξ (2 * 0) + ξ = α 0
      rw [gapShiftedAlpha_even]
      simp only [Nat.mul_zero, zero_add, stieltjesGapYZ_succ_snd,
        stieltjesGapYZ_zero, hc0, one_mul, mul_one, hαc 0]
      have hc1 : c 1 ≠ 0 := hc_ne 1
      field_simp
      ring
    | succ k =>
      change gapShiftedAlpha c ξ (2 * k + 1) + gapShiftedAlpha c ξ (2 * (k + 1)) + ξ =
        α (2 * k + 1) + α (2 * k + 2)
      rw [hαc (2 * k + 1), hαc (2 * k + 2), gapShiftedAlpha_odd, gapShiftedAlpha_even,
        stieltjesGapYZ_succ_snd c ξ (k + 1), stieltjesGapYZ_succ_fst c ξ k]
      simp only [show 2 * (k + 1) = 2 * k + 2 by omega,
        show 2 * k + 1 + 1 = 2 * k + 2 by omega, show 2 * k + 2 + 1 = 2 * k + 3 by omega]
      set c1 := c (2 * k + 1)
      set c2 := c (2 * k + 2)
      set c3 := c (2 * k + 3)
      set yk := (stieltjesGapYZ c ξ k).1
      set zk := (stieltjesGapYZ c ξ k).2
      set zk1 := (stieltjesGapYZ c ξ (k + 1)).2
      have hc1 : c1 ≠ 0 := hc_ne (2 * k + 1)
      have hc2 : c2 ≠ 0 := hc_ne (2 * k + 2)
      have hc3 : c3 ≠ 0 := hc_ne (2 * k + 3)
      have hzk1 : zk1 ≠ 0 := hz_ne (k + 1)
      have hzk1_eq : zk1 = zk - ξ * c1 * yk := stieltjesGapYZ_succ_snd c ξ k
      field_simp
      rw [hzk1_eq]
      ring
  · funext k
    change gapShiftedAlpha c ξ (2 * k) * gapShiftedAlpha c ξ (2 * k + 1) = α (2 * k) * α (2 * k + 1)
    rw [gapShiftedAlpha_even, gapShiftedAlpha_odd, hαc (2 * k), hαc (2 * k + 1),
      show 2 * k + 1 + 1 = 2 * k + 2 by omega]
    field_simp [hc_ne (2 * k), hc_ne (2 * k + 1), hc_ne (2 * k + 2), hz_ne k, hz_ne (k + 1)]

private lemma mk_xiBinomSeq_neg_eq_gapShiftedAlpha {b α : ℕ → ℝ} (hα : ∀ k, 0 < α k)
    (hmk : mk b = sFraction α) (ξ : ℝ)
    (hz_pos : ∀ k, 0 < (stieltjesGapYZ (stieltjesCFParam α) ξ k).2) :
    mk (xiBinomSeq (-ξ) b) = sFraction (gapShiftedAlpha (stieltjesCFParam α) ξ) := by
  have htr := xiBinomTransform_sFraction_gapShiftedAlpha hα ξ hz_pos
  rw [← hmk] at htr
  have hinv := congrArg (xiBinomTransform (-ξ)) htr
  rw [xiBinomTransform_neg_xiBinomTransform, xiBinomTransform_def] at hinv
  have hfun : (fun k ↦ coeff k (mk b)) = b := funext fun k ↦ coeff_mk k b
  rw [hfun] at hinv
  exact hinv.symm

private lemma eq_of_jFraction_eq_of_ne_zero {F : Type*} [Field F] {γ₁ γ₂ β₁ β₂ : ℕ → F}
    (hβ : ∀ k, β₁ k ≠ 0) (heq : jFraction γ₁ β₁ = jFraction γ₂ β₂) :
    γ₁ = γ₂ ∧ β₁ = β₂ := by
  have hj_eq : ∀ k : ℕ,
      jFraction (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j)) =
        jFraction (fun j ↦ γ₂ (k + j)) (fun j ↦ β₂ (k + j)) →
      γ₁ k = γ₂ k ∧ β₁ k = β₂ k := fun k hJ ↦ by
    let J₁ := jFraction (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j))
    let J₂ := jFraction (fun j ↦ γ₂ (k + j)) (fun j ↦ β₂ (k + j))
    let J₁' := jFraction (fun j ↦ γ₁ (k + 1 + j)) (fun j ↦ β₁ (k + 1 + j))
    let J₂' := jFraction (fun j ↦ γ₂ (k + 1 + j)) (fun j ↦ β₂ (k + 1 + j))
    have htail1 : (fun j ↦ γ₁ (k + (j + 1))) = fun j ↦ γ₁ (k + 1 + j) :=
      funext fun j ↦ congrArg γ₁ (by omega)
    have htail2 : (fun j ↦ β₁ (k + (j + 1))) = fun j ↦ β₁ (k + 1 + j) :=
      funext fun j ↦ congrArg β₁ (by omega)
    have htail3 : (fun j ↦ γ₂ (k + (j + 1))) = fun j ↦ γ₂ (k + 1 + j) :=
      funext fun j ↦ congrArg γ₂ (by omega)
    have htail4 : (fun j ↦ β₂ (k + (j + 1))) = fun j ↦ β₂ (k + 1 + j) :=
      funext fun j ↦ congrArg β₂ (by omega)
    have hmul1 : J₁ * (1 - C (γ₁ k) * X - C (β₁ k) * X ^ 2 * J₁') = 1 := by
      simpa [J₁, J₁', htail1, htail2] using
        jFraction_mul_one_sub (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j))
    have hmul2 : J₂ * (1 - C (γ₂ k) * X - C (β₂ k) * X ^ 2 * J₂') = 1 := by
      simpa [J₂, J₂', htail3, htail4] using
        jFraction_mul_one_sub (fun j ↦ γ₂ (k + j)) (fun j ↦ β₂ (k + j))
    have hu : IsUnit J₁ := isUnit_jFraction _ _
    have hsub_fac : 1 - C (γ₁ k) * X - C (β₁ k) * X ^ 2 * J₁' =
        1 - C (γ₂ k) * X - C (β₂ k) * X ^ 2 * J₂' := by
      have hJ' : J₁ = J₂ := hJ
      rw [← hJ'] at hmul2
      exact hu.mul_right_inj.mp (hmul1.trans hmul2.symm)
    have hcoeff1 : ∀ (γ β : F) (J : F⟦X⟧),
        coeff 1 (1 - C γ * X - C β * X ^ 2 * J) = -γ := fun γ β J ↦ by
      have hX1 : coeff 1 (C γ * X) = γ := by
        rw [mul_comm, coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, constantCoeff_C]
      have hX2 : coeff 1 (C β * X ^ 2 * J) = 0 := by
        rw [show C β * X ^ 2 * J = X * (X * (C β * J)) by ring, coeff_succ_X_mul,
          coeff_zero_eq_constantCoeff_apply, map_mul, constantCoeff_X, zero_mul]
      rw [map_sub, map_sub, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero,
        hX1, hX2]
      ring
    have hcoeff2 : ∀ (γ β : F) (J : F⟦X⟧), constantCoeff J = 1 →
        coeff 2 (1 - C γ * X - C β * X ^ 2 * J) = -β := fun γ β J hJc ↦ by
      have hX1 : coeff 2 (C γ * X) = 0 := by
        rw [mul_comm, coeff_succ_X_mul, coeff_C,
          ite_eq_right_iff.mpr fun h ↦ absurd h Nat.one_ne_zero]
      have hX2 : coeff 2 (C β * X ^ 2 * J) = β := by
        rw [show C β * X ^ 2 * J = X * (X * (C β * J)) by ring, coeff_succ_X_mul,
          coeff_succ_X_mul, coeff_zero_eq_constantCoeff_apply, map_mul,
          constantCoeff_C, hJc, mul_one]
      rw [map_sub, map_sub, coeff_one, ite_eq_right_iff.mpr fun h ↦ absurd h (by decide),
        hX1, hX2]
      ring
    have hc1 := congrArg (coeff 1) hsub_fac
    rw [hcoeff1, hcoeff1] at hc1
    have hγk : γ₁ k = γ₂ k := neg_inj.mp hc1
    have hc2 := congrArg (coeff 2) hsub_fac
    rw [hcoeff2 _ _ _ (constantCoeff_jFraction _ _),
      hcoeff2 _ _ _ (constantCoeff_jFraction _ _)] at hc2
    have hβk : β₁ k = β₂ k := neg_inj.mp hc2
    exact ⟨hγk, hβk⟩
  have hrec : ∀ k : ℕ,
      jFraction (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j)) =
        jFraction (fun j ↦ γ₂ (k + j)) (fun j ↦ β₂ (k + j)) := by
    intro k
    induction k with
    | zero => simpa using heq
    | succ k ih =>
      obtain ⟨hγk, hβk⟩ := hj_eq k ih
      let J₁ := jFraction (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j))
      let J₁' := jFraction (fun j ↦ γ₁ (k + 1 + j)) (fun j ↦ β₁ (k + 1 + j))
      let J₂' := jFraction (fun j ↦ γ₂ (k + 1 + j)) (fun j ↦ β₂ (k + 1 + j))
      have htail1 : (fun j ↦ γ₁ (k + (j + 1))) = fun j ↦ γ₁ (k + 1 + j) :=
        funext fun j ↦ congrArg γ₁ (by omega)
      have htail2 : (fun j ↦ β₁ (k + (j + 1))) = fun j ↦ β₁ (k + 1 + j) :=
        funext fun j ↦ congrArg β₁ (by omega)
      have htail3 : (fun j ↦ γ₂ (k + (j + 1))) = fun j ↦ γ₂ (k + 1 + j) :=
        funext fun j ↦ congrArg γ₂ (by omega)
      have htail4 : (fun j ↦ β₂ (k + (j + 1))) = fun j ↦ β₂ (k + 1 + j) :=
        funext fun j ↦ congrArg β₂ (by omega)
      have hmul1 : J₁ * (1 - C (γ₁ k) * X - C (β₁ k) * X ^ 2 * J₁') = 1 := by
        simpa [J₁, J₁', htail1, htail2] using
          jFraction_mul_one_sub (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j))
      have hmul2 : J₁ * (1 - C (γ₁ k) * X - C (β₁ k) * X ^ 2 * J₂') = 1 := by
        have hJ' : J₁ = jFraction (fun j ↦ γ₂ (k + j)) (fun j ↦ β₂ (k + j)) := ih
        rw [hJ', hγk, hβk]
        simpa [J₂', htail3, htail4] using
          jFraction_mul_one_sub (fun j ↦ γ₂ (k + j)) (fun j ↦ β₂ (k + j))
      have hu := isUnit_jFraction (fun j ↦ γ₁ (k + j)) (fun j ↦ β₁ (k + j))
      have hsub_fac := hu.mul_right_inj.mp (hmul1.trans hmul2.symm)
      have hcancel : C (β₁ k) * X ^ 2 * J₁' = C (β₁ k) * X ^ 2 * J₂' := by
        linear_combination -hsub_fac
      have hne : C (β₁ k) * (X ^ 2 : F⟦X⟧) ≠ 0 := by
        refine mul_ne_zero (fun hC ↦ hβ k (by simpa using congrArg (coeff 0) hC))
          (pow_ne_zero 2 X_ne_zero)
      exact mul_left_cancel₀ hne hcancel
  exact ⟨funext fun k ↦ (hj_eq k (hrec k)).1, funext fun k ↦ (hj_eq k (hrec k)).2⟩

private lemma representsStieltjesMoment_map_sub {ρ : Measure ℝ} {b : ℕ → ℝ} {ξ : ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) (hIio : ρ (Set.Iio ξ) = 0) :
    RepresentsStieltjesMoment (ρ.map (fun x : ℝ ↦ x - ξ)) (xiBinomSeq (-ξ) b) := by
  have := hρ.isFiniteMeasure
  have hmeas : Measurable (fun x : ℝ ↦ x - ξ) := measurable_sub_const ξ
  have hfin : IsFiniteMeasure (ρ.map (fun x : ℝ ↦ x - ξ)) := ⟨by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top ρ Set.univ⟩
  have hIio0 : (ρ.map (fun x : ℝ ↦ x - ξ)) (Set.Iio 0) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio]
    convert hIio using 2
    ext x; simp
  refine ⟨hfin, hIio0, fun m ↦ ?_⟩
  have hpow_eq : (fun x : ℝ ↦ (x - ξ) ^ m) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), x ^ k * (-ξ) ^ (m - k) * (Nat.choose m k : ℝ) := by
    funext x; rw [sub_eq_add_neg, add_pow]
  have hterm_int : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ x ^ k * (-ξ) ^ (m - k) * (Nat.choose m k : ℝ)) ρ := fun k ↦ by
    have hmul : (fun x : ℝ ↦ x ^ k * (-ξ) ^ (m - k) * (Nat.choose m k : ℝ)) =
        fun x : ℝ ↦ ((Nat.choose m k : ℝ) * (-ξ) ^ (m - k)) * x ^ k := funext fun x ↦ by ring
    rw [hmul]
    exact (hρ.integrable_pow k).const_mul _
  have hint : Integrable (fun x : ℝ ↦ (x - ξ) ^ m) ρ :=
    hpow_eq ▸ integrable_finsetSum _ fun k _ ↦ hterm_int k
  refine ⟨(integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr hint, ?_⟩
  rw [integral_map hmeas.aemeasurable (by fun_prop), hpow_eq,
    integral_finsetSum _ fun k _ ↦ hterm_int k, xiBinomSeq_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hmul : (fun x : ℝ ↦ x ^ k * (-ξ) ^ (m - k) * (Nat.choose m k : ℝ)) =
      fun x : ℝ ↦ ((Nat.choose m k : ℝ) * (-ξ) ^ (m - k)) * x ^ k := funext fun x ↦ by ring
  rw [hmul, integral_const_mul, hρ.integral_pow_eq k]

private lemma infinite_support_of_ne {ρ₁ ρ₂ : Measure ℝ} {b : ℕ → ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ b) (hρ₂ : RepresentsStieltjesMoment ρ₂ b)
    (hne : ρ₁ ≠ ρ₂) : (Measure.support ρ₁).Infinite := by
  by_contra hfin
  rw [Set.not_infinite] at hfin
  have hord := hρ₁.representsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq hfin rfl
  obtain ⟨μ, _, huniq⟩ := existsUnique_representsHamburgerMoment_of_isHankelPosDefOfOrder hord
  exact hne ((huniq ρ₁ hρ₁.representsHamburgerMoment).trans
    (huniq ρ₂ hρ₂.representsHamburgerMoment).symm)

private lemma stieltjesGapYZ_pos_and_eq_of_shifted_measure {ρ μ : Measure ℝ} {b α : ℕ → ℝ}
    (hρ : RepresentsStieltjesMoment ρ b) (hα : ∀ k, 0 < α k) (hmk : mk b = sFraction α)
    (hinf : (Measure.support ρ).Infinite) {ξ : ℝ}
    (hμ : RepresentsStieltjesMoment μ b) (hIio : μ (Set.Iio ξ) = 0) :
    (∀ k, 0 < (stieltjesGapYZ (stieltjesCFParam α) ξ k).1 ∧
      0 < (stieltjesGapYZ (stieltjesCFParam α) ξ k).2) ∧
      mk (xiBinomSeq (-ξ) b) = sFraction (gapShiftedAlpha (stieltjesCFParam α) ξ) := by
  let c := stieltjesCFParam α
  have hc0 : c 0 = 1 := stieltjesCFParam_zero α
  have hc_pos : ∀ k, 0 < c k := stieltjesCFParam_pos hα
  have hαc : ∀ k, α k = (c k * c (k + 1))⁻¹ := fun k ↦
    eq_inv_of_mul_eq_one_left (stieltjesCFParam_mul_succ hα k)
  let ν : Measure ℝ := μ.map (fun x : ℝ ↦ x - ξ)
  have hmeas_sub : Measurable (fun x : ℝ ↦ x - ξ) := measurable_sub_const ξ
  let bStar := xiBinomSeq (-ξ) b
  have hν_rep : RepresentsStieltjesMoment ν bStar := representsStieltjesMoment_map_sub hμ hIio
  have hbStar0 : bStar 0 = 1 := by
    rw [show bStar 0 = b 0 from xiBinomSeq_zero _ _]
    simpa using congrArg (coeff 0) hmk
  have hν_inf : (Measure.support ν).Infinite := by
    by_contra hfin
    rw [Set.not_infinite] at hfin
    have hsub_supp : Measure.support μ ⊆ (fun x : ℝ ↦ x - ξ) ⁻¹' Measure.support ν := by
      intro x hx
      change (x - ξ) ∈ Measure.support ν
      rw [Measure.mem_support_iff_forall] at hx ⊢
      intro U hU
      have hpre := (continuous_sub_right ξ).continuousAt.preimage_mem_nhds
        (interior_mem_nhds.mpr hU)
      have hpos := hx _ hpre
      rw [← Measure.map_apply hmeas_sub isOpen_interior.measurableSet] at hpos
      exact hpos.trans_le (measure_mono interior_subset)
    have hμ_fin : (Measure.support μ).Finite :=
      (hfin.preimage fun _ _ _ _ hxy ↦ by linarith).subset hsub_supp
    have hord_μ := hμ.representsHamburgerMoment.isHankelPosDefOfOrder_of_ncard_support_eq hμ_fin rfl
    obtain ⟨μ₀, _, huniq⟩ := existsUnique_representsHamburgerMoment_of_isHankelPosDefOfOrder hord_μ
    have hρ_eq_μ : ρ = μ := (huniq ρ hρ.representsHamburgerMoment).trans
      (huniq μ hμ.representsHamburgerMoment).symm
    exact hinf (hρ_eq_μ ▸ hμ_fin)
  obtain ⟨c', β, _, hβ_nn, _, hmk_star⟩ :=
    exists_representsStieltjesMoment_iff_sFraction.mp ⟨ν, hν_rep⟩
  have hc'1 : c' = 1 := by simpa [hbStar0] using (congrArg (coeff 0) hmk_star).symm
  subst hc'1
  rw [map_one, one_mul] at hmk_star
  have hpos_ord :=
    hν_rep.representsHamburgerMoment.isHankelPosDefInfiniteOrder_of_infinite_support hν_inf
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ by
    refine lt_of_le_of_ne (hβ_nn k) fun h0 ↦ ?_
    let d : ℕ → ℝ := fun j ↦ match j with | 0 => 1 | j' + 1 => β j'
    have hst : stieltjesFraction d = mk bStar := by
      rw [stieltjesFraction_eq_C_mul_sFraction, hmk_star]; simp [d]
    have hdet0 := shiftedHankelDet_stieltjesFraction_zero_coeff_zero (R := ℝ) (c := d)
      (m := k + 1) (n := (k + 1 + 1) / 2 + 1) (by simpa [d] using h0.symm) le_rfl
    rw [hst, shiftedHankelDet_def] at hdet0
    have heqM : shiftedHankelMatrix (mk bStar) 0 ((k + 1 + 1) / 2 + 1) =
        hankelMatrix bStar ((k + 1 + 1) / 2 + 1) := by
      ext i j; simp [shiftedHankelMatrix_apply, MeasureTheory.hankelMatrix_apply]
    rw [heqM] at hdet0
    exact (hpos_ord _ (Nat.succ_pos _)).ne' hdet0
  let γβ : ℕ → ℝ := fun k ↦
    match k with | 0 => β 0 | k' + 1 => β (2 * k' + 1) + β (2 * k' + 2)
  let γα : ℕ → ℝ := fun k ↦
    match k with | 0 => α 0 | k' + 1 => α (2 * k' + 1) + α (2 * k' + 2)
  have hmk_b : mk bStar = xiBinomTransform (-ξ) (mk b) := by
    ext n; simp [bStar, coeff_xiBinomTransform, xiBinomSeq_apply]
  have hxj : xiBinomTransform ξ (sFraction β) = sFraction α := by
    rw [← hmk_star, hmk_b, xiBinomTransform_xiBinomTransform_neg, hmk]
  have hj_eq : jFraction (fun k ↦ γβ k + ξ) (fun k ↦ β (2 * k) * β (2 * k + 1)) =
      jFraction γα (fun k ↦ α (2 * k) * α (2 * k + 1)) := by
    rw [sFraction_eq_jFraction β, xiBinomTransform_jFraction, sFraction_eq_jFraction α] at hxj
    exact hxj
  obtain ⟨hγ, hβprod⟩ := eq_of_jFraction_eq_of_ne_zero
    (fun k ↦ mul_ne_zero (hβ_pos (2 * k)).ne' (hβ_pos (2 * k + 1)).ne') hj_eq
  have hrec : ∀ k : ℕ, 0 < (stieltjesGapYZ c ξ k).1 ∧ 0 < (stieltjesGapYZ c ξ k).2 ∧
      0 < (stieltjesGapYZ c ξ (k + 1)).2 ∧
      β (2 * k) = gapShiftedAlpha c ξ (2 * k) ∧
      β (2 * k + 1) = gapShiftedAlpha c ξ (2 * k + 1) := by
    intro k
    induction k with
    | zero =>
      have hy0 : (stieltjesGapYZ c ξ 0).1 = 1 := rfl
      have hz0 : (stieltjesGapYZ c ξ 0).2 = 1 := rfl
      have hγ0 : β 0 + ξ = α 0 := congrFun hγ 0
      have hβ0_eq : β 0 = gapShiftedAlpha c ξ 0 := by
        rw [hαc 0, hc0, one_mul] at hγ0
        change β 0 = gapShiftedAlpha c ξ (2 * 0)
        rw [gapShiftedAlpha_even]
        simp only [Nat.mul_zero, zero_add, hc0, hz0, one_mul, mul_one,
          stieltjesGapYZ_succ_snd, hy0]
        have hc1 : c 1 ≠ 0 := (hc_pos 1).ne'
        field_simp at hγ0 ⊢
        linarith
      have hz1_pos : 0 < (stieltjesGapYZ c ξ 1).2 := by
        have hpos := hβ_pos 0
        rw [hβ0_eq] at hpos
        change 0 < gapShiftedAlpha c ξ (2 * 0) at hpos
        rw [gapShiftedAlpha_even] at hpos
        simp only [Nat.mul_zero, zero_add, hc0, hz0, one_mul, mul_one] at hpos
        exact (div_pos_iff_of_pos_right (hc_pos 1)).mp hpos
      have hβp0 : β 0 * β 1 = α 0 * α 1 := congrFun hβprod 0
      have hβ1_eq : β 1 = gapShiftedAlpha c ξ 1 := by
        rw [hβ0_eq] at hβp0
        change gapShiftedAlpha c ξ (2 * 0) * β 1 = α 0 * α 1 at hβp0
        rw [gapShiftedAlpha_even, hαc 0, hαc 1] at hβp0
        simp only [Nat.mul_zero, zero_add, hc0, hz0, one_mul, mul_one] at hβp0
        change β 1 = gapShiftedAlpha c ξ (2 * 0 + 1)
        rw [gapShiftedAlpha_odd]
        simp only [Nat.mul_zero, zero_add, hz0]
        have hc1 : c 1 ≠ 0 := (hc_pos 1).ne'
        have hc2 : c 2 ≠ 0 := (hc_pos 2).ne'
        have hz1 : (stieltjesGapYZ c ξ 1).2 ≠ 0 := hz1_pos.ne'
        field_simp at hβp0 ⊢
        linear_combination hβp0
      exact ⟨by linarith, by linarith, hz1_pos, hβ0_eq, hβ1_eq⟩
    | succ k ih =>
      rcases ih with ⟨hyk, _, hzk1, _, hβ_odd⟩
      have hyk1 : 0 < (stieltjesGapYZ c ξ (k + 1)).1 := by
        rw [stieltjesGapYZ_succ_fst]
        exact add_pos hyk (mul_pos (hc_pos (2 * k + 2)) hzk1)
      have hγk1 : β (2 * k + 1) + β (2 * k + 2) + ξ = α (2 * k + 1) + α (2 * k + 2) :=
        congrFun hγ (k + 1)
      have hβ_even : β (2 * (k + 1)) = gapShiftedAlpha c ξ (2 * (k + 1)) := by
        rw [hβ_odd, gapShiftedAlpha_odd, hαc (2 * k + 1), hαc (2 * k + 2)] at hγk1
        simp only [show 2 * k + 1 + 1 = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega] at hγk1
        have hβ_sub : β (2 * (k + 1)) = (c (2 * k + 1) * c (2 * k + 2))⁻¹ +
            (c (2 * k + 2) * c (2 * k + 3))⁻¹ -
            (stieltjesGapYZ c ξ k).2 /
              (c (2 * k + 1) * c (2 * k + 2) * (stieltjesGapYZ c ξ (k + 1)).2) - ξ := by
          rw [show 2 * (k + 1) = 2 * k + 2 by omega]
          linarith [hγk1]
        rw [hβ_sub, gapShiftedAlpha_even, stieltjesGapYZ_succ_snd c ξ (k + 1),
          stieltjesGapYZ_succ_fst c ξ k]
        simp only [show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega]
        set c1 := c (2 * k + 1)
        set c2 := c (2 * k + 2)
        set c3 := c (2 * k + 3)
        set yk := (stieltjesGapYZ c ξ k).1
        set zk := (stieltjesGapYZ c ξ k).2
        set zk1 := (stieltjesGapYZ c ξ (k + 1)).2
        have hc1 : c1 ≠ 0 := (hc_pos (2 * k + 1)).ne'
        have hc2 : c2 ≠ 0 := (hc_pos (2 * k + 2)).ne'
        have hc3 : c3 ≠ 0 := (hc_pos (2 * k + 3)).ne'
        have hzk1' : zk1 ≠ 0 := hzk1.ne'
        have hzk1_eq : zk1 = zk - ξ * c1 * yk := stieltjesGapYZ_succ_snd c ξ k
        field_simp
        rw [hzk1_eq]
        ring
      have hzk2 : 0 < (stieltjesGapYZ c ξ (k + 2)).2 := by
        have hpos := hβ_pos (2 * (k + 1))
        rw [hβ_even, gapShiftedAlpha_even] at hpos
        exact (div_pos_iff_of_pos_right
          (mul_pos (mul_pos (hc_pos _) (hc_pos _)) hzk1)).mp hpos
      have hβpk1 : β (2 * (k + 1)) * β (2 * (k + 1) + 1) = α (2 * (k + 1)) * α (2 * (k + 1) + 1) :=
        congrFun hβprod (k + 1)
      have hβ_odd1 : β (2 * (k + 1) + 1) = gapShiftedAlpha c ξ (2 * (k + 1) + 1) := by
        rw [hβ_even, gapShiftedAlpha_even, hαc (2 * (k + 1)), hαc (2 * (k + 1) + 1)] at hβpk1
        rw [gapShiftedAlpha_odd]
        simp only [show 2 * (k + 1) = 2 * k + 2 by omega,
          show 2 * k + 2 + 1 = 2 * k + 3 by omega,
          show 2 * k + 2 + 2 = 2 * k + 4 by omega,
          show k + 1 + 1 = k + 2 by omega] at hβpk1 ⊢
        set c2 := c (2 * k + 2)
        set c3 := c (2 * k + 3)
        set c4 := c (2 * k + 4)
        set zk1 := (stieltjesGapYZ c ξ (k + 1)).2
        set zk2 := (stieltjesGapYZ c ξ (k + 2)).2
        have hc2 : c2 ≠ 0 := (hc_pos (2 * k + 2)).ne'
        have hc3 : c3 ≠ 0 := (hc_pos (2 * k + 3)).ne'
        have hc4 : c4 ≠ 0 := (hc_pos (2 * k + 4)).ne'
        have hzk1' : zk1 ≠ 0 := hzk1.ne'
        have hzk2' : zk2 ≠ 0 := hzk2.ne'
        field_simp at hβpk1 ⊢
        linear_combination hβpk1
      exact ⟨hyk1, hzk1, hzk2, hβ_even, hβ_odd1⟩
  refine ⟨fun k ↦ ⟨(hrec k).1, (hrec k).2.1⟩, ?_⟩
  rw [hmk_star]
  congr 1
  funext j
  rcases Nat.even_or_odd j with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [← two_mul]; exact (hrec k).2.2.2.1
  · exact (hrec k).2.2.2.2

private lemma representsStieltjesMoment_of_shifted {a : ℕ → ℝ} {ξ : ℝ} (hξ : 0 ≤ ξ) (ha0 : 0 < a 0)
    {ν : Measure ℝ} (hν : RepresentsStieltjesMoment ν (xiBinomSeq (-ξ) (fun n ↦ (a 0)⁻¹ * a n))) :
    ∃ μ : Measure ℝ, RepresentsStieltjesMoment μ a ∧ μ (Set.Iio ξ) = 0 := by
  let b : ℕ → ℝ := fun n ↦ (a 0)⁻¹ * a n
  have := hν.isFiniteMeasure
  let ν₀ : Measure ℝ := ENNReal.ofReal (a 0) • ν
  have hν₀ : RepresentsStieltjesMoment ν₀ (fun n ↦ a 0 * xiBinomSeq (-ξ) b n) :=
    hν.smul ha0.le
  have := hν₀.isFiniteMeasure
  let hmeas : Measurable (fun x : ℝ ↦ x + ξ) := measurable_add_const ξ
  let μ : Measure ℝ := ν₀.map (fun x : ℝ ↦ x + ξ)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.map_apply hmeas MeasurableSet.univ, Set.preimage_univ]
    exact measure_lt_top ν₀ Set.univ⟩
  have hμ_Iio_xi : μ (Set.Iio ξ) = 0 := by
    rw [Measure.map_apply hmeas measurableSet_Iio]
    convert hν₀.measure_Iio_zero using 2
    ext x; simp
  have hμ_Iio_zero : μ (Set.Iio 0) = 0 :=
    measure_mono_null (Set.Iio_subset_Iio hξ) hμ_Iio_xi
  refine ⟨μ, ⟨hμ_fin, hμ_Iio_zero, fun m ↦ ?_⟩, hμ_Iio_xi⟩
  have hpow_eq : (fun x : ℝ ↦ (x + ξ) ^ m) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (m + 1), x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ) := by
    funext x
    exact add_pow x ξ m
  have hterm_int : ∀ k : ℕ,
      Integrable (fun x : ℝ ↦ x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ)) ν₀ := fun k ↦ by
    have hmul : (fun x : ℝ ↦ x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ)) =
        fun x : ℝ ↦ ((Nat.choose m k : ℝ) * ξ ^ (m - k)) * x ^ k := funext fun x ↦ by ring
    rw [hmul]
    exact (hν₀.integrable_pow k).const_mul _
  have hint : Integrable (fun x : ℝ ↦ (x + ξ) ^ m) ν₀ :=
    hpow_eq ▸ integrable_finsetSum _ fun k _ ↦ hterm_int k
  refine ⟨(integrable_map_measure (by fun_prop) hmeas.aemeasurable).mpr hint, ?_⟩
  rw [integral_map hmeas.aemeasurable (by fun_prop), hpow_eq,
    integral_finsetSum _ fun k _ ↦ hterm_int k]
  have hsum : ∑ k ∈ Finset.range (m + 1),
        ∫ x : ℝ, x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ) ∂ν₀ =
      a 0 * xiBinomSeq ξ (xiBinomSeq (-ξ) b) m := by
    rw [xiBinomSeq_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hmul : (fun x : ℝ ↦ x ^ k * ξ ^ (m - k) * (Nat.choose m k : ℝ)) =
        fun x : ℝ ↦ ((Nat.choose m k : ℝ) * ξ ^ (m - k)) * x ^ k := funext fun x ↦ by ring
    rw [hmul, integral_const_mul, hν₀.integral_pow_eq k]
    ring
  rw [hsum, xiBinomSeq_xiBinomSeq, add_neg_cancel, xiBinomSeq_zero_param]
  simp [b, mul_inv_cancel_left₀ ha0.ne']

private lemma exists_gap_pos_of_summable {a : ℕ → ℝ} (ha0 : 0 < a 0) {α : ℕ → ℝ}
    (hα : ∀ k, 0 < α k) (hmk : mk (fun n ↦ (a 0)⁻¹ * a n) = sFraction α)
    (hsumm : Summable (stieltjesCFParam α)) :
    ∃ (ξ : ℝ) (μ : Measure ℝ), 0 < ξ ∧ RepresentsStieltjesMoment μ a ∧ μ (Set.Iio ξ) = 0 := by
  let b : ℕ → ℝ := fun n ↦ (a 0)⁻¹ * a n
  let c := stieltjesCFParam α
  have hc_pos : ∀ k, 0 < c k := stieltjesCFParam_pos hα
  have hsum_even : Summable (fun k ↦ c (2 * k + 2)) :=
    hsumm.comp_injective fun i j h ↦ by omega
  have hsum_odd : Summable (fun k ↦ c (2 * k + 1)) :=
    hsumm.comp_injective fun i j h ↦ by omega
  let S_even : ℝ := ∑' k : ℕ, c (2 * k + 2)
  let S_odd : ℝ := ∑' k : ℕ, c (2 * k + 1)
  have hSe : 0 ≤ S_even := tsum_nonneg fun k ↦ (hc_pos _).le
  have hSo : 0 ≤ S_odd := tsum_nonneg fun k ↦ (hc_pos _).le
  let ξ : ℝ := (2 * (1 + S_even) * (1 + S_odd))⁻¹
  have hξ_pos : 0 < ξ := by positivity
  have hbound : ∀ k : ℕ, ∀ j ≤ k,
      1 ≤ (stieltjesGapYZ c ξ j).1 ∧
      (stieltjesGapYZ c ξ j).1 ≤ 1 + ∑ r ∈ Finset.range j, c (2 * r + 2) ∧
      (1 / 2 : ℝ) ≤ (stieltjesGapYZ c ξ j).2 ∧
      (stieltjesGapYZ c ξ j).2 ≤ 1 := by
    intro k
    induction k with
    | zero =>
      intro j hj
      rw [Nat.le_zero.mp hj]
      simp only [stieltjesGapYZ_zero, Finset.range_zero, Finset.sum_empty, add_zero]
      norm_num
    | succ k ih =>
      intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt | rfl
      · exact ih j (Nat.lt_succ_iff.mp hlt)
      · have ihk := ih k le_rfl
        have hz_sum_all : ∀ n : ℕ, (stieltjesGapYZ c ξ n).2 =
            1 - ξ * ∑ r ∈ Finset.range n, c (2 * r + 1) * (stieltjesGapYZ c ξ r).1 := by
          intro n
          induction n with
          | zero => simp [stieltjesGapYZ_zero]
          | succ n ih_s =>
            rw [stieltjesGapYZ_succ_snd, ih_s, Finset.sum_range_succ, mul_add]
            ring
        have hz_sum := hz_sum_all (k + 1)
        have hsum_bd : ∑ r ∈ Finset.range (k + 1), c (2 * r + 1) * (stieltjesGapYZ c ξ r).1 ≤
            (1 + S_even) * S_odd := by
          have hterm : ∑ r ∈ Finset.range (k + 1), c (2 * r + 1) * (stieltjesGapYZ c ξ r).1 ≤
              ∑ r ∈ Finset.range (k + 1), c (2 * r + 1) * (1 + S_even) := by
            refine Finset.sum_le_sum fun r hr ↦ ?_
            have hrk : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
            have hr_le : (stieltjesGapYZ c ξ r).1 ≤ 1 + S_even := by
              have hts := hsum_even.sum_le_tsum (Finset.range r) fun i _ ↦ (hc_pos _).le
              have := (ih r hrk).2.1
              linarith
            exact mul_le_mul_of_nonneg_left hr_le (hc_pos _).le
          exact hterm.trans (by
            rw [← Finset.sum_mul, mul_comm _ (1 + S_even)]
            exact mul_le_mul_of_nonneg_left
              (hsum_odd.sum_le_tsum _ fun i _ ↦ (hc_pos _).le) (by linarith))
        have hsum_nn : 0 ≤ ∑ r ∈ Finset.range (k + 1),
            c (2 * r + 1) * (stieltjesGapYZ c ξ r).1 :=
          Finset.sum_nonneg fun r hr ↦ mul_nonneg (hc_pos _).le
            (zero_le_one.trans (ih r (Nat.lt_succ_iff.mp (Finset.mem_range.mp hr))).1)
        have hprod_le : ξ * ∑ r ∈ Finset.range (k + 1),
            c (2 * r + 1) * (stieltjesGapYZ c ξ r).1 ≤ 1 / 2 := by
          have h1 : ξ * ((1 + S_even) * S_odd) ≤ 1 / 2 := by
            dsimp only [ξ]
            have hpos_den : 0 < 2 * (1 + S_even) * (1 + S_odd) := by positivity
            rw [inv_mul_le_iff₀ hpos_den]
            nlinarith
          exact (mul_le_mul_of_nonneg_left hsum_bd hξ_pos.le).trans h1
        have hz_lo : (1 / 2 : ℝ) ≤ (stieltjesGapYZ c ξ (k + 1)).2 := by linarith [hz_sum, hprod_le]
        have hz_hi : (stieltjesGapYZ c ξ (k + 1)).2 ≤ 1 := by
          linarith [hz_sum, mul_nonneg hξ_pos.le hsum_nn]
        have hy_lo : 1 ≤ (stieltjesGapYZ c ξ (k + 1)).1 := by
          rw [stieltjesGapYZ_succ_fst]
          have := mul_nonneg (hc_pos (2 * k + 2)).le
            (by linarith [hz_lo] : 0 ≤ (stieltjesGapYZ c ξ (k + 1)).2)
          linarith [ihk.1]
        have hy_hi : (stieltjesGapYZ c ξ (k + 1)).1 ≤
            1 + ∑ r ∈ Finset.range (k + 1), c (2 * r + 2) := by
          rw [stieltjesGapYZ_succ_fst, Finset.sum_range_succ]
          have := mul_le_of_le_one_right (hc_pos (2 * k + 2)).le hz_hi
          linarith [ihk.2.1]
        exact ⟨hy_lo, hy_hi, hz_lo, hz_hi⟩
  have hz_pos : ∀ k, 0 < (stieltjesGapYZ c ξ k).2 := fun k ↦ by
    linarith [(hbound k k le_rfl).2.2.1]
  have hαStar_nn : ∀ j, 0 ≤ gapShiftedAlpha c ξ j := fun j ↦
    (gapShiftedAlpha_pos hc_pos hz_pos j).le
  have hmkStar := mk_xiBinomSeq_neg_eq_gapShiftedAlpha hα hmk ξ hz_pos
  obtain ⟨ν, hν⟩ := exists_representsStieltjesMoment_of_sFraction (c := 1) zero_le_one hαStar_nn
    (by simpa using hmkStar)
  obtain ⟨μ, hμ, hIio⟩ := representsStieltjesMoment_of_shifted hξ_pos.le ha0 hν
  exact ⟨ξ, μ, hξ_pos, hμ, hIio⟩

private lemma zero_lt_a0_of_ne {a : ℕ → ℝ} {ρ₁ ρ₂ : Measure ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hρ₂ : RepresentsStieltjesMoment ρ₂ a)
    (hne : ρ₁ ≠ ρ₂) : 0 < a 0 := by
  have := hρ₁.isFiniteMeasure
  have := hρ₂.isFiniteMeasure
  have hnn : 0 ≤ a 0 := by simp [← hρ₁.integral_pow_eq 0]
  refine lt_of_le_of_ne hnn fun h0 ↦ ?_
  have hzero : ∀ ρ : Measure ℝ, RepresentsStieltjesMoment ρ a → ρ = 0 := fun ρ hρ ↦ by
    have := hρ.isFiniteMeasure
    rw [← Measure.measure_univ_eq_zero]
    refine ((ENNReal.toReal_eq_zero_iff _).mp ?_).resolve_right (measure_ne_top ρ _)
    change ρ.real Set.univ = 0
    simpa [← h0] using hρ.integral_pow_eq 0
  exact hne ((hzero ρ₁ hρ₁).trans (hzero ρ₂ hρ₂).symm)

private lemma inf_support_le_of_represents {a : ℕ → ℝ} {μ : Measure ℝ}
    (hμ : RepresentsStieltjesMoment μ a) (ha0 : 0 < a 0) :
    μ (Set.Iio (sInf (Measure.support μ))) = 0 ∧
      sInf (Measure.support μ) ≤ a 1 / a 0 := by
  have := hμ.isFiniteMeasure
  have hne_supp : (Measure.support μ).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h0 : μ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Set.compl_empty, ← h]
      exact μ.measure_compl_support
    have ha0' : a 0 = 0 := by rw [← hμ.integral_pow_eq 0, h0]; simp
    linarith
  have hbdd : BddBelow (Measure.support μ) := ⟨0, fun x hx ↦ by
    by_contra hlt
    push Not at hlt
    have hpos := (Measure.mem_support_iff_forall x).mp hx (Set.Iio 0) (isOpen_Iio.mem_nhds hlt)
    exact hpos.ne' hμ.measure_Iio_zero⟩
  have hIio : μ (Set.Iio (sInf (Measure.support μ))) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) μ.measure_compl_support
    intro hxs
    exact (not_le_of_gt hx) (csInf_le hbdd hxs)
  have hae : ∀ᵐ x ∂μ, sInf (Measure.support μ) ≤ x := by
    rw [ae_iff]
    convert hIio using 2
    ext x; simp
  have hint_sub : ∫ x : ℝ, (x - sInf (Measure.support μ)) ∂μ =
      a 1 - sInf (Measure.support μ) * a 0 := by
    have h1 : Integrable (fun x : ℝ ↦ x) μ := by simpa using hμ.integrable_pow 1
    have h2 : Integrable (fun _ : ℝ ↦ sInf (Measure.support μ)) μ := integrable_const _
    rw [integral_sub h1 h2, integral_const, smul_eq_mul,
      show ∫ x : ℝ, x ∂μ = a 1 by simpa using hμ.integral_pow_eq 1,
      show μ.real Set.univ = a 0 by simpa using hμ.integral_pow_eq 0, mul_comm]
  have hnn : 0 ≤ a 1 - sInf (Measure.support μ) * a 0 := by
    rw [← hint_sub]
    exact integral_nonneg_of_ae (hae.mono fun x hx ↦ sub_nonneg.mpr hx)
  refine ⟨hIio, (le_div_iff₀ ha0).mpr (by linarith)⟩

/-- **S-indeterminacy implies a positive spectral gap**: if a sequence `a` admits two distinct
representing Borel measures on `[0, ∞)`, then `a` admits a representing measure supported on
`[ξ, ∞)` for some `ξ > 0`. -/
theorem MeasureTheory.exists_pos_measure_Iio_eq_zero_of_ne {a : ℕ → ℝ} {ρ₁ ρ₂ : Measure ℝ}
    (hρ₁ : RepresentsStieltjesMoment ρ₁ a) (hρ₂ : RepresentsStieltjesMoment ρ₂ a)
    (hne : ρ₁ ≠ ρ₂) :
    ∃ (ξ : ℝ) (μ : Measure ℝ), 0 < ξ ∧ RepresentsStieltjesMoment μ a ∧ μ (Set.Iio ξ) = 0 := by
  have ha0 : 0 < a 0 := zero_lt_a0_of_ne hρ₁ hρ₂ hne
  let b : ℕ → ℝ := fun n ↦ (a 0)⁻¹ * a n
  let ρ₁' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • ρ₁
  let ρ₂' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • ρ₂
  have hne' : ρ₁' ≠ ρ₂' := fun heq ↦ by
    have hback := congrArg (fun μ : Measure ℝ ↦ ENNReal.ofReal (a 0) • μ) heq
    simp only [ρ₁', ρ₂', smul_smul, ← ENNReal.ofReal_mul ha0.le, mul_inv_cancel₀ ha0.ne',
      ENNReal.ofReal_one, one_smul] at hback
    exact hne hback
  obtain ⟨α, hα, hmk, hsumm⟩ := summable_stieltjesCFParam_of_exists_ne
    (hρ₁.smul (inv_pos.mpr ha0).le) (hρ₂.smul (inv_pos.mpr ha0).le) hne' (by simp [ha0.ne'])
  exact exists_gap_pos_of_summable ha0 hα hmk hsumm

private lemma stieltjesGapYZ_gronwall_stability {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    (hsumm : Summable c) {ξstar : ℝ} (hξ_nn : 0 ≤ ξstar)
    (hy_le : ∀ k, 0 ≤ (stieltjesGapYZ c ξstar k).1 ∧
      (stieltjesGapYZ c ξstar k).1 ≤ 1 + ∑' j : ℕ, c (2 * j + 2))
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (k : ℕ) :
    |(stieltjesGapYZ c ξstar k).2 - (stieltjesGapYZ c (ξstar + δ) k).2| ≤
      δ * ((1 + ∑' j : ℕ, c (2 * j + 2)) *
        Real.exp (max 1 (ξstar + 1) * ∑' j : ℕ, c j)) := by
  let Y : ℝ := 1 + ∑' j : ℕ, c (2 * j + 2)
  let C : ℝ := max 1 (ξstar + 1)
  have hY : 1 ≤ Y := le_add_of_nonneg_right (tsum_nonneg fun j ↦ hc _)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCξ : ξstar + δ ≤ C := by linarith [hδ1, le_max_right (1 : ℝ) (ξstar + 1)]
  let e : ℕ → ℝ := fun m ↦ (stieltjesGapYZ c ξstar m).2 - (stieltjesGapYZ c (ξstar + δ) m).2
  let d : ℕ → ℝ := fun m ↦ (stieltjesGapYZ c ξstar m).1 - (stieltjesGapYZ c (ξstar + δ) m).1
  let W : ℕ → ℝ := fun m ↦ |e m| + |d m| + δ * Y
  have hstep : ∀ m, W (m + 1) ≤ Real.exp (c (2 * m + 2) + C * c (2 * m + 1)) * W m := fun m ↦ by
    have he_eq : e (m + 1) = e m + δ * c (2 * m + 1) * (stieltjesGapYZ c ξstar m).1 -
        (ξstar + δ) * c (2 * m + 1) * d m := by
      simp only [e, d, stieltjesGapYZ_succ_snd]
      ring
    have hd_eq : d (m + 1) = d m + c (2 * m + 2) * e (m + 1) := by
      simp only [e, d, stieltjesGapYZ_succ_fst]
      ring
    have he_bd : |e (m + 1)| ≤ |e m| + C * c (2 * m + 1) * (|d m| + δ * Y) := by
      calc
        |e (m + 1)|
          ≤ |e m| + |δ * c (2 * m + 1) * (stieltjesGapYZ c ξstar m).1| +
              |(ξstar + δ) * c (2 * m + 1) * d m| := by
            rw [he_eq]
            exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
        _ ≤ |e m| + C * c (2 * m + 1) * (δ * Y) + C * c (2 * m + 1) * |d m| := by
            gcongr
            · rw [abs_mul, abs_mul, abs_of_pos hδ0, abs_of_nonneg (hc _),
                abs_of_nonneg (hy_le m).1]
              have h1 : δ * c (2 * m + 1) * (stieltjesGapYZ c ξstar m).1 ≤
                  δ * c (2 * m + 1) * Y :=
                mul_le_mul_of_nonneg_left (hy_le m).2 (mul_nonneg hδ0.le (hc _))
              have h2 : δ * c (2 * m + 1) * Y ≤ C * c (2 * m + 1) * (δ * Y) := by
                have hpos : 0 ≤ c (2 * m + 1) * (δ * Y) :=
                  mul_nonneg (hc (2 * m + 1)) (mul_nonneg hδ0.le (by linarith))
                have hmul := mul_le_mul_of_nonneg_right hC1 hpos
                linarith
              exact h1.trans h2
            · have hle_abs : |ξstar + δ| ≤ C := by
                rw [abs_of_nonneg (add_nonneg hξ_nn hδ0.le)]
                exact hCξ
              rw [abs_mul, abs_mul, abs_of_nonneg (hc _)]
              exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_abs (hc _))
                (abs_nonneg _)
        _ = |e m| + C * c (2 * m + 1) * (|d m| + δ * Y) := by ring
    have hd_bd : |d (m + 1)| ≤ |d m| + c (2 * m + 2) * |e (m + 1)| := by
      rw [hd_eq]
      exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_nonneg (hc _)])
    have hmid : |e (m + 1)| + |d m| + δ * Y ≤ (1 + C * c (2 * m + 1)) * W m := by
      have h1 : |d m| + δ * Y ≤ W m := by dsimp [W]; linarith [abs_nonneg (e m)]
      have h2 : C * c (2 * m + 1) * (|d m| + δ * Y) ≤ C * c (2 * m + 1) * W m :=
        mul_le_mul_of_nonneg_left h1 (mul_nonneg (by linarith) (hc _))
      dsimp [W] at h1 h2 ⊢
      linarith [he_bd]
    have hW1 : W (m + 1) ≤ (1 + c (2 * m + 2)) * (|e (m + 1)| + |d m| + δ * Y) := by
      dsimp [W]
      have hpos : 0 ≤ |d m| + δ * Y :=
        add_nonneg (abs_nonneg (d m)) (mul_nonneg hδ0.le (by linarith))
      have _ := mul_nonneg (hc (2 * m + 2)) hpos
      linarith [hd_bd]
    have hexp1 : 1 + C * c (2 * m + 1) ≤ Real.exp (C * c (2 * m + 1)) := by
      linarith [Real.add_one_le_exp (C * c (2 * m + 1))]
    have hexp2 : 1 + c (2 * m + 2) ≤ Real.exp (c (2 * m + 2)) := by
      linarith [Real.add_one_le_exp (c (2 * m + 2))]
    have hmid_nn : 0 ≤ |e (m + 1)| + |d m| + δ * Y := by positivity
    calc
      W (m + 1) ≤ (1 + c (2 * m + 2)) * (|e (m + 1)| + |d m| + δ * Y) := hW1
      _ ≤ Real.exp (c (2 * m + 2)) * ((1 + C * c (2 * m + 1)) * W m) :=
          mul_le_mul hexp2 hmid hmid_nn (Real.exp_pos _).le
      _ ≤ Real.exp (c (2 * m + 2)) * (Real.exp (C * c (2 * m + 1)) * W m) := by gcongr
      _ = Real.exp (c (2 * m + 2) + C * c (2 * m + 1)) * W m := by
          rw [← mul_assoc, ← Real.exp_add]
  have hWk : ∀ m,
      W m ≤ Real.exp (∑ j ∈ Finset.range m, (c (2 * j + 2) + C * c (2 * j + 1))) *
        (δ * Y) := fun m ↦ by
    induction m with
    | zero => simp [W, e, d, stieltjesGapYZ_zero]
    | succ m ih =>
      rw [Finset.sum_range_succ, add_comm (∑ _ ∈ Finset.range m, _), Real.exp_add, mul_assoc]
      exact (hstep m).trans (mul_le_mul_of_nonneg_left ih (Real.exp_pos _).le)
  have hsum_le : ∑ j ∈ Finset.range k, (c (2 * j + 2) + C * c (2 * j + 1)) ≤ C * ∑' j : ℕ, c j := by
    have hterm : ∑ j ∈ Finset.range k, (c (2 * j + 2) + C * c (2 * j + 1)) ≤
        C * ∑ j ∈ Finset.range k, (c (2 * j + 1) + c (2 * j + 2)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have := mul_le_mul_of_nonneg_right hC1 (hc (2 * j + 2))
      linarith
    have hpair : ∑ j ∈ Finset.range k, (c (2 * j + 1) + c (2 * j + 2)) ≤
        ∑ i ∈ Finset.range (2 * k + 1), c i := by
      clear hstep hWk hterm
      induction k with
      | zero => simp [hc 0]
      | succ k ih =>
        rw [Finset.sum_range_succ, show 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 by omega,
          Finset.sum_range_succ, Finset.sum_range_succ]
        linarith
    have hts : ∑ i ∈ Finset.range (2 * k + 1), c i ≤ ∑' j : ℕ, c j :=
      hsumm.sum_le_tsum _ fun j _ ↦ hc j
    exact hterm.trans (mul_le_mul_of_nonneg_left (hpair.trans hts) (by linarith))
  have he_le : |e k| ≤ W k := by
    dsimp [W]
    linarith [abs_nonneg (d k), mul_nonneg hδ0.le (by linarith : 0 ≤ Y)]
  calc
    |e k| ≤ W k := he_le
    _ ≤ Real.exp (∑ j ∈ Finset.range k, (c (2 * j + 2) + C * c (2 * j + 1))) * (δ * Y) := hWk k
    _ ≤ Real.exp (C * ∑' j : ℕ, c j) * (δ * Y) :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le)
          (mul_nonneg hδ0.le (by linarith))
    _ = δ * (Y * Real.exp (C * ∑' j : ℕ, c j)) := by ring

/-- **Maximal spectral gap under S-indeterminacy**: for any S-indeterminate Stieltjes moment
sequence `a`, the supremum `ξ^*` of lower support bounds of representing measures satisfies
`0 < ξ^* < ∞`, there exists a unique representing measure `μ^*` supported on `[ξ^*, ∞)`,
`inf supp μ^* = ξ^*`, no representing measure has `inf supp μ > ξ^*`, and any representing
measure with `inf supp μ = ξ^*` equals `μ^*`. -/
theorem MeasureTheory.existsUnique_maximal_gap_of_stieltjes_indeterminate {a : ℕ → ℝ}
    {ρ₁ ρ₂ : Measure ℝ} (hρ₁ : RepresentsStieltjesMoment ρ₁ a)
    (hρ₂ : RepresentsStieltjesMoment ρ₂ a) (hne : ρ₁ ≠ ρ₂) :
    let Ξ : Set ℝ := {ξ : ℝ | ∃ μ : Measure ℝ, RepresentsStieltjesMoment μ a ∧ μ (Set.Iio ξ) = 0}
    let ξstar : ℝ := sSup Ξ
    0 < ξstar ∧
      (∃ μstar : Measure ℝ,
        (RepresentsStieltjesMoment μstar a ∧ μstar (Set.Iio ξstar) = 0) ∧
        sInf (Measure.support μstar) = ξstar ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a → μ (Set.Iio ξstar) = 0 → μ = μstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a → sInf (Measure.support μ) ≤ ξstar) ∧
        (∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a → sInf (Measure.support μ) = ξstar →
          μ = μstar)) := by
  intro Ξ ξstar
  have ha0 : 0 < a 0 := zero_lt_a0_of_ne hρ₁ hρ₂ hne
  let b : ℕ → ℝ := fun n ↦ (a 0)⁻¹ * a n
  let ρ₁' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • ρ₁
  let ρ₂' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • ρ₂
  have hρ₁' : RepresentsStieltjesMoment ρ₁' b := hρ₁.smul (inv_pos.mpr ha0).le
  have hρ₂' : RepresentsStieltjesMoment ρ₂' b := hρ₂.smul (inv_pos.mpr ha0).le
  have hne' : ρ₁' ≠ ρ₂' := fun heq ↦ by
    have hback := congrArg (fun μ : Measure ℝ ↦ ENNReal.ofReal (a 0) • μ) heq
    simp only [ρ₁', ρ₂', smul_smul, ← ENNReal.ofReal_mul ha0.le, mul_inv_cancel₀ ha0.ne',
      ENNReal.ofReal_one, one_smul] at hback
    exact hne hback
  have hb0 : b 0 = 1 := by simp [b, ha0.ne']
  obtain ⟨α, hα, hmk, hsumm⟩ := summable_stieltjesCFParam_of_exists_ne hρ₁' hρ₂' hne' hb0
  have hinf₁' : (Measure.support ρ₁').Infinite := infinite_support_of_ne hρ₁' hρ₂' hne'
  have hbdd : BddAbove Ξ := ⟨a 1 / a 0, by
    rintro ξ ⟨μ, hμ, hIio⟩
    have := hμ.isFiniteMeasure
    have hae : ∀ᵐ x ∂μ, ξ ≤ x := by
      rw [ae_iff]
      convert hIio using 2
      ext x; simp
    have hint_sub : ∫ x : ℝ, (x - ξ) ∂μ = a 1 - ξ * a 0 := by
      have h1 : Integrable (fun x : ℝ ↦ x) μ := by simpa using hμ.integrable_pow 1
      have h2 : Integrable (fun _ : ℝ ↦ ξ) μ := integrable_const ξ
      rw [integral_sub h1 h2, integral_const, smul_eq_mul,
        show ∫ x : ℝ, x ∂μ = a 1 by simpa using hμ.integral_pow_eq 1,
        show μ.real Set.univ = a 0 by simpa using hμ.integral_pow_eq 0, mul_comm]
    have hnn : 0 ≤ a 1 - ξ * a 0 := by
      rw [← hint_sub]
      exact integral_nonneg_of_ae (hae.mono fun x hx ↦ sub_nonneg.mpr hx)
    exact (le_div_iff₀ ha0).mpr (by linarith)⟩
  obtain ⟨ξ₀, μ₀, hξ₀_pos, hμ₀, hIio₀⟩ := exists_gap_pos_of_summable ha0 hα hmk hsumm
  have hξstar_pos : 0 < ξstar := lt_of_lt_of_le hξ₀_pos (le_csSup hbdd ⟨μ₀, hμ₀, hIio₀⟩)
  let c := stieltjesCFParam α
  have hc0 : c 0 = 1 := stieltjesCFParam_zero α
  have hc_pos : ∀ k, 0 < c k := stieltjesCFParam_pos hα
  have hyz_nonneg : ∀ k : ℕ,
      0 ≤ (stieltjesGapYZ c ξstar k).1 ∧ 0 ≤ (stieltjesGapYZ c ξstar k).2 := by
    have hseq : ∀ n : ℕ, ∃ ξn ∈ Ξ, ξstar - ((n : ℝ) + 1)⁻¹ < ξn ∧ 0 ≤ ξn := fun n ↦ by
      let δn : ℝ := min (ξstar / 2) ((n : ℝ) + 1)⁻¹
      have hδn : 0 < δn := lt_min (half_pos hξstar_pos) (by positivity)
      obtain ⟨ξn, hξn_mem, hξn_gt⟩ := exists_lt_of_lt_csSup
        (⟨ξ₀, μ₀, hμ₀, hIio₀⟩ : Ξ.Nonempty) (sub_lt_self ξstar hδn)
      refine ⟨ξn, hξn_mem, by linarith [min_le_right (ξstar / 2) ((n : ℝ) + 1)⁻¹], ?_⟩
      linarith [min_le_left (ξstar / 2) ((n : ℝ) + 1)⁻¹]
    choose ξseq hξseq_mem hξseq_gt _ using hseq
    have htend_ξ : Tendsto ξseq atTop (𝓝 ξstar) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le
        (by simpa only [sub_zero] using
          ((tendsto_const_nhds (x := ξstar)).sub tendsto_one_div_add_atTop_nhds_zero_nat :
            Tendsto (fun n : ℕ ↦ ξstar - 1 / ((n : ℝ) + 1)) atTop (𝓝 (ξstar - 0))))
        tendsto_const_nhds (fun n ↦ ?_) (fun n ↦ le_csSup hbdd (hξseq_mem n))
      simpa only [one_div] using (hξseq_gt n).le
    have hpos_seq : ∀ n k, 0 < (stieltjesGapYZ c (ξseq n) k).1 ∧
        0 < (stieltjesGapYZ c (ξseq n) k).2 := fun n k ↦ by
      rcases hξseq_mem n with ⟨μn, hμn, hIio_n⟩
      let μn' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • μn
      have hμn' : RepresentsStieltjesMoment μn' b := hμn.smul (inv_pos.mpr ha0).le
      have hIio_n' : μn' (Set.Iio (ξseq n)) = 0 := by simp [μn', hIio_n]
      exact (stieltjesGapYZ_pos_and_eq_of_shifted_measure hρ₁' hα hmk hinf₁' hμn' hIio_n').1 k
    intro k
    have hcont := continuous_stieltjesGapYZ c k
    have ht1 : Tendsto (fun n ↦ (stieltjesGapYZ c (ξseq n) k).1) atTop
        (𝓝 (stieltjesGapYZ c ξstar k).1) := hcont.1.continuousAt.tendsto.comp htend_ξ
    have ht2 : Tendsto (fun n ↦ (stieltjesGapYZ c (ξseq n) k).2) atTop
        (𝓝 (stieltjesGapYZ c ξstar k).2) := hcont.2.continuousAt.tendsto.comp htend_ξ
    exact ⟨ge_of_tendsto ht1 (Eventually.of_forall fun n ↦ (hpos_seq n k).1.le),
      ge_of_tendsto ht2 (Eventually.of_forall fun n ↦ (hpos_seq n k).2.le)⟩
  have hy_ge_one : ∀ k, 1 ≤ (stieltjesGapYZ c ξstar k).1 := fun k ↦ by
    induction k with
    | zero => simp [stieltjesGapYZ_zero]
    | succ k ih =>
      rw [stieltjesGapYZ_succ_fst]
      have hnn := mul_nonneg (hc_pos (2 * k + 2)).le (hyz_nonneg (k + 1)).2
      linarith
  have hz_pos_star : ∀ k, 0 < (stieltjesGapYZ c ξstar k).2 := fun k ↦ by
    cases k with
    | zero => simp [stieltjesGapYZ_zero]
    | succ k =>
      refine lt_of_le_of_ne (hyz_nonneg (k + 1)).2 fun h0 ↦ ?_
      have hnext := stieltjesGapYZ_succ_snd c ξstar (k + 1)
      rw [← h0, zero_sub] at hnext
      have hneg : (stieltjesGapYZ c ξstar (k + 2)).2 < 0 := by
        rw [show k + 2 = k + 1 + 1 by omega, hnext]
        have := mul_pos (mul_pos hξstar_pos (hc_pos (2 * (k + 1) + 1)))
          (zero_lt_one.trans_le (hy_ge_one (k + 1)))
        linarith
      exact hneg.not_ge (hyz_nonneg (k + 2)).2
  have hz_anti : ∀ k, (stieltjesGapYZ c ξstar (k + 1)).2 ≤ (stieltjesGapYZ c ξstar k).2 :=
    fun k ↦ by
      rw [stieltjesGapYZ_succ_snd]
      have hnn := mul_nonneg (mul_nonneg hξstar_pos.le (hc_pos (2 * k + 1)).le) (hyz_nonneg k).1
      linarith
  have hz_le_one : ∀ k, (stieltjesGapYZ c ξstar k).2 ≤ 1 := fun k ↦ by
    induction k with
    | zero => simp [stieltjesGapYZ_zero]
    | succ k ih => exact (hz_anti k).trans ih
  have hsum_even : Summable (fun k ↦ c (2 * k + 2)) :=
    hsumm.comp_injective fun i j h ↦ by omega
  let Y : ℝ := 1 + ∑' j : ℕ, c (2 * j + 2)
  have hy_le_Y : ∀ k, (stieltjesGapYZ c ξstar k).1 ≤ Y := fun k ↦ by
    have hsum : (stieltjesGapYZ c ξstar k).1 ≤ 1 + ∑ j ∈ Finset.range k, c (2 * j + 2) := by
      induction k with
      | zero => simp [stieltjesGapYZ_zero]
      | succ k ih =>
        rw [stieltjesGapYZ_succ_fst, Finset.sum_range_succ]
        have := mul_le_of_le_one_right (hc_pos (2 * k + 2)).le (hz_le_one (k + 1))
        linarith
    have hts := hsum_even.sum_le_tsum (Finset.range k) fun j _ ↦ (hc_pos _).le
    dsimp only [Y]
    linarith
  have hαStar_pos : ∀ j, 0 < gapShiftedAlpha c ξstar j := gapShiftedAlpha_pos hc_pos hz_pos_star
  have hmkStar := mk_xiBinomSeq_neg_eq_gapShiftedAlpha hα hmk ξstar hz_pos_star
  obtain ⟨νstar, hνstar⟩ := exists_representsStieltjesMoment_of_sFraction (c := 1) zero_le_one
    (fun j ↦ (hαStar_pos j).le) (by simpa only [map_one, one_mul] using hmkStar)
  obtain ⟨μstar, hμstar, hIio_star⟩ :=
    representsStieltjesMoment_of_shifted hξstar_pos.le ha0 hνstar
  have hz_inf_zero : ⨅ k : ℕ, (stieltjesGapYZ c ξstar k).2 = 0 := by
    let L : ℝ := ⨅ k : ℕ, (stieltjesGapYZ c ξstar k).2
    have hbdd_z : BddBelow (Set.range fun k ↦ (stieltjesGapYZ c ξstar k).2) :=
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (hz_pos_star k).le⟩
    have hL_nn : 0 ≤ L := le_ciInf fun k ↦ (hz_pos_star k).le
    refine le_antisymm ?_ hL_nn
    by_contra hL_pos
    push Not at hL_pos
    have hY_pos : 0 < Y := zero_lt_one.trans_le
      (le_add_of_nonneg_right (tsum_nonneg fun j ↦ (hc_pos _).le))
    let M : ℝ := Y * Real.exp (max 1 (ξstar + 1) * ∑' j : ℕ, c j)
    have hM_pos : 0 < M := by positivity
    let δ : ℝ := min 1 (L / (2 * M))
    have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hL_pos (by linarith))
    have hδ_le_one : δ ≤ 1 := min_le_left _ _
    have hz_delta_pos : ∀ k : ℕ, 0 < (stieltjesGapYZ c (ξstar + δ) k).2 := fun k ↦ by
      have hstab := stieltjesGapYZ_gronwall_stability (fun j ↦ (hc_pos j).le) hsumm
        hξstar_pos.le (fun j ↦ ⟨(hyz_nonneg j).1, hy_le_Y j⟩) hδ_pos hδ_le_one k
      have hδM : δ * M ≤ L / 2 := by
        calc
          δ * M ≤ (L / (2 * M)) * M := mul_le_mul_of_nonneg_right (min_le_right _ _) hM_pos.le
          _ = L / 2 := by field_simp [hM_pos.ne']
      have hL_le : L ≤ (stieltjesGapYZ c ξstar k).2 := ciInf_le hbdd_z k
      have hsub := (abs_le.mp (hstab.trans hδM)).2
      linarith
    have hmk_delta := mk_xiBinomSeq_neg_eq_gapShiftedAlpha hα hmk (ξstar + δ) hz_delta_pos
    obtain ⟨νd, hνd⟩ := exists_representsStieltjesMoment_of_sFraction (c := 1) zero_le_one
      (fun j ↦ (gapShiftedAlpha_pos hc_pos hz_delta_pos j).le)
      (by simpa only [map_one, one_mul] using hmk_delta)
    obtain ⟨μd, hμd, hIio_d⟩ :=
      representsStieltjesMoment_of_shifted (by linarith : 0 ≤ ξstar + δ) ha0 hνd
    linarith [le_csSup hbdd ⟨μd, hμd, hIio_d⟩]
  have htend_z_zero : Tendsto (fun k ↦ (stieltjesGapYZ c ξstar k).2) atTop (𝓝 0) := by
    rw [← hz_inf_zero]
    exact tendsto_atTop_ciInf (antitone_nat_of_succ_le hz_anti)
      ⟨0, by rintro _ ⟨k, rfl⟩; exact (hz_pos_star k).le⟩
  have hdiv_cStar : ¬ Summable (stieltjesCFParam (gapShiftedAlpha c ξstar)) := by
    intro hsumm_star
    let cStar := stieltjesCFParam (gapShiftedAlpha c ξstar)
    have hcStar_nn : ∀ j, 0 ≤ cStar j := fun j ↦ (stieltjesCFParam_pos hαStar_pos j).le
    have hsum_star_odd : Summable (fun k ↦ cStar (2 * k + 1)) :=
      hsumm_star.comp_injective fun i j h ↦ by omega
    have hpart_ge : ∀ N : ℕ, (ξstar * Y)⁻¹ * ((stieltjesGapYZ c ξstar N).2⁻¹ - 1) ≤
        ∑ k ∈ Finset.range N, cStar (2 * k + 1) := fun N ↦ by
      have hterm : ∀ k : ℕ, (ξstar * Y)⁻¹ *
            ((stieltjesGapYZ c ξstar (k + 1)).2⁻¹ - (stieltjesGapYZ c ξstar k).2⁻¹) ≤
          cStar (2 * k + 1) := fun k ↦ by
        have hzk := hz_pos_star k
        have hzk1 := hz_pos_star (k + 1)
        have hdiff_z : (stieltjesGapYZ c ξstar k).2 - (stieltjesGapYZ c ξstar (k + 1)).2 =
            ξstar * c (2 * k + 1) * (stieltjesGapYZ c ξstar k).1 := by
          rw [stieltjesGapYZ_succ_snd]; ring
        have hcs := (stieltjesCFParam_gapShiftedAlpha hc0 hc_pos ξstar hz_pos_star k).2
        have hyk_pos : 0 < (stieltjesGapYZ c ξstar k).1 := zero_lt_one.trans_le (hy_ge_one k)
        have heq_rhs : cStar (2 * k + 1) =
            (ξstar * (stieltjesGapYZ c ξstar k).1)⁻¹ *
              ((stieltjesGapYZ c ξstar (k + 1)).2⁻¹ - (stieltjesGapYZ c ξstar k).2⁻¹) := by
          dsimp only [cStar]
          rw [hcs]
          have hinv_diff : (stieltjesGapYZ c ξstar (k + 1)).2⁻¹ - (stieltjesGapYZ c ξstar k).2⁻¹ =
              ((stieltjesGapYZ c ξstar k).2 - (stieltjesGapYZ c ξstar (k + 1)).2) /
                ((stieltjesGapYZ c ξstar k).2 * (stieltjesGapYZ c ξstar (k + 1)).2) := by
            field_simp [hzk.ne', hzk1.ne']
          rw [hinv_diff, hdiff_z]
          field_simp [hξstar_pos.ne', hyk_pos.ne', hzk.ne', hzk1.ne']
        rw [heq_rhs]
        have hsub_nn : 0 ≤ (stieltjesGapYZ c ξstar (k + 1)).2⁻¹ - (stieltjesGapYZ c ξstar k).2⁻¹ :=
          sub_nonneg.mpr (inv_anti₀ hzk1 (hz_anti k))
        have hinv_le : (ξstar * Y)⁻¹ ≤ (ξstar * (stieltjesGapYZ c ξstar k).1)⁻¹ :=
          inv_anti₀ (mul_pos hξstar_pos hyk_pos)
            (mul_le_mul_of_nonneg_left (hy_le_Y k) hξstar_pos.le)
        exact mul_le_mul_of_nonneg_right hinv_le hsub_nn
      calc
        (ξstar * Y)⁻¹ * ((stieltjesGapYZ c ξstar N).2⁻¹ - 1)
          = (ξstar * Y)⁻¹ * ((stieltjesGapYZ c ξstar N).2⁻¹ - (stieltjesGapYZ c ξstar 0).2⁻¹) := by
              simp [stieltjesGapYZ_zero]
        _ = ∑ k ∈ Finset.range N, (ξstar * Y)⁻¹ *
              ((stieltjesGapYZ c ξstar (k + 1)).2⁻¹ - (stieltjesGapYZ c ξstar k).2⁻¹) := by
            rw [← Finset.mul_sum, Finset.sum_range_sub (fun k ↦ (stieltjesGapYZ c ξstar k).2⁻¹) N]
        _ ≤ ∑ k ∈ Finset.range N, cStar (2 * k + 1) := Finset.sum_le_sum fun k _ ↦ hterm k
    have htend_inv : Tendsto (fun N : ℕ ↦ (stieltjesGapYZ c ξstar N).2⁻¹) atTop atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        htend_z_zero (Eventually.of_forall hz_pos_star))
    have hY_pos : 0 < Y := by
      have := hy_le_Y 0
      simp only [stieltjesGapYZ_zero] at this
      linarith
    have htend_lhs :
        Tendsto (fun N : ℕ ↦ (ξstar * Y)⁻¹ * ((stieltjesGapYZ c ξstar N).2⁻¹ - 1))
          atTop atTop :=
      (htend_inv.atTop_add tendsto_const_nhds).const_mul_atTop
        (inv_pos.mpr (mul_pos hξstar_pos hY_pos))
    have hbd_rhs :
        ∀ N : ℕ, ∑ k ∈ Finset.range N, cStar (2 * k + 1) ≤ ∑' k : ℕ, cStar (2 * k + 1) :=
      fun N ↦ hsum_star_odd.sum_le_tsum _ fun k _ ↦ hcStar_nn _
    have htend_ts : Tendsto (fun _ : ℕ ↦ ∑' k : ℕ, cStar (2 * k + 1)) atTop atTop :=
      tendsto_atTop_mono (fun N ↦ (hpart_ge N).trans (hbd_rhs N)) htend_lhs
    exact not_tendsto_atTop_of_tendsto_nhds tendsto_const_nhds htend_ts
  have huniq_Iio : ∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a → μ (Set.Iio ξstar) = 0 →
      μ = μstar := fun μ hμ hIio_μ ↦ by
    let μ' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • μ
    let μstar' : Measure ℝ := ENNReal.ofReal (a 0)⁻¹ • μstar
    let ν' : Measure ℝ := μ'.map (fun x : ℝ ↦ x - ξstar)
    let νstar' : Measure ℝ := μstar'.map (fun x : ℝ ↦ x - ξstar)
    have hμ' : RepresentsStieltjesMoment μ' b := hμ.smul (inv_pos.mpr ha0).le
    have hμstar' : RepresentsStieltjesMoment μstar' b := hμstar.smul (inv_pos.mpr ha0).le
    have hmeas_sub : Measurable (fun x : ℝ ↦ x - ξstar) := measurable_sub_const ξstar
    have hν' : RepresentsStieltjesMoment ν' (xiBinomSeq (-ξstar) b) :=
      representsStieltjesMoment_map_sub hμ' (by simp [μ', hIio_μ])
    have hνstar' : RepresentsStieltjesMoment νstar' (xiBinomSeq (-ξstar) b) :=
      representsStieltjesMoment_map_sub hμstar' (by simp [μstar', hIio_star])
    have hν_eq : ν' = νstar' :=
      eq_of_representsStieltjesMoment_of_not_summable hν' hνstar' hαStar_pos hmkStar hdiv_cStar
    have hμ'_eq : μ' = μstar' := by
      have hmap := congrArg (Measure.map (fun x : ℝ ↦ x + ξstar)) hν_eq
      dsimp only [ν', νstar'] at hmap
      rw [Measure.map_map (measurable_add_const ξstar) hmeas_sub,
        Measure.map_map (measurable_add_const ξstar) hmeas_sub] at hmap
      have hid : ((fun x : ℝ ↦ x + ξstar) ∘ fun x : ℝ ↦ x - ξstar) = id := by
        funext x; dsimp; ring
      simpa [hid] using hmap
    have hback := congrArg (fun ρ : Measure ℝ ↦ ENNReal.ofReal (a 0) • ρ) hμ'_eq
    simpa [μ', μstar', smul_smul, ← ENNReal.ofReal_mul ha0.le, mul_inv_cancel₀ ha0.ne'] using hback
  have hinf_le : ∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a →
      sInf (Measure.support μ) ≤ ξstar := fun μ hμ ↦
    le_csSup hbdd ⟨μ, hμ, (inf_support_le_of_represents hμ ha0).1⟩
  have hinf_eq : sInf (Measure.support μstar) = ξstar := by
    refine le_antisymm (hinf_le μstar hμstar) ?_
    have hne_supp : (Measure.support μstar).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have h0 : μstar = 0 := by
        rw [← Measure.measure_univ_eq_zero, ← Set.compl_empty, ← h]
        exact μstar.measure_compl_support
      have ha0' : a 0 = 0 := by rw [← hμstar.integral_pow_eq 0, h0]; simp
      linarith
    refine le_csInf hne_supp fun x hx ↦ ?_
    by_contra hlt
    push Not at hlt
    have hpos := (Measure.mem_support_iff_forall x).mp hx (Set.Iio ξstar)
      (isOpen_Iio.mem_nhds hlt)
    exact hpos.ne' hIio_star
  have huniq_inf : ∀ μ : Measure ℝ, RepresentsStieltjesMoment μ a →
      sInf (Measure.support μ) = ξstar → μ = μstar := fun μ hμ hinf ↦
    huniq_Iio μ hμ (hinf ▸ (inf_support_le_of_represents hμ ha0).1)
  exact ⟨hξstar_pos, μstar, ⟨hμstar, hIio_star⟩, hinf_eq, huniq_Iio, hinf_le, huniq_inf⟩

end MaximalSpectralGap
