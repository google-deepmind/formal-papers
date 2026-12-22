/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Complex.FrankRouthHurwitz.HermiteBiehler

import Mathlib.Algebra.Polynomial.FieldDivision

/-!
# Frank's 1946 Euclidean Reduction and Division-Free Unnormalized Recurrence

Frank's 1946 polynomial-remainder reduction algorithm for complex Hurwitz stability and its
equivalent division-free determinantal recurrence (producing the diagonal pivots `a_p^(p)` without
rational-function division):

1. **Frank polynomial pair**: `Polynomial.frankPolyPair P = (Q₀, Q₁)` satisfying
   `i^{-n} P(i X) = Q₀(X) - i Q₁(X)`, with `Q₀` monic of degree `n = P.natDegree` and
   `deg Q₁ ≤ n - 1`, and Hermite–Biehler interlacing equivalence
   `Polynomial.isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair`.
2. **Frank Euclidean step and elimination**: `Polynomial.frankStep`, `Polynomial.frankElim`,
   `Polynomial.isComplexHurwitzStable_iff_frankElim`, and the iterated leading-coefficient criterion
   `Polynomial.isComplexHurwitzStable_iff_forall_frankLeadCoeff` (plus general nonzero form).
3. **Division-free unnormalized Frank recurrence**: `Polynomial.frankUnnormState` and
   `Polynomial.frankUnnormPivot`, proved strictly positively proportional along every prefix to
   `Polynomial.frankElim^[k] P` (`Polynomial.frankUnnormState_invariant`), yielding
   `Polynomial.isComplexHurwitzStable_iff_forall_frankUnnormPivot` and witnesses.

## Main declarations

* `Polynomial.frankPolyPair`, `Polynomial.frankLeadCoeff`: Frank's rotated polynomial pair
  `(Q₀, Q₁)` and extracted leading candidate `p₁ = Re(P.coeff (n - 1))`.
* `Polynomial.frankStep`, `Polynomial.frankElim`: single Euclidean reduction step
  `(Q₀, Q₁) ↦ (Q₁, -(Q₀ % Q₁))` and monic degree-reducing elimination `P ↦ frankElim P`.
* `Polynomial.isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair`,
  `Polynomial.frankStep_brandenInterlaces_iff`,
  `Polynomial.isComplexHurwitzStable_iff_frankElim`,
  `Polynomial.isComplexHurwitzStable_iff_forall_frankLeadCoeff`,
  `Polynomial.isComplexHurwitzStable_iff_forall_frankLeadCoeff_of_ne_zero`: Frank's 1946 criteria.
* `Polynomial.frankUnnormState`, `Polynomial.frankUnnormPivot`,
  `Polynomial.frankUnnormState_invariant`,
  `Polynomial.isComplexHurwitzStable_iff_forall_frankUnnormPivot`,
  `Polynomial.isComplexHurwitzStable_iff_forall_frankUnnormPivot_of_ne_zero`: division-free
  unnormalized recurrence and Hurwitz stability equivalence.
* `Polynomial.frankUnnormPivot_witness_stable_quadratic`,
  `Polynomial.not_isComplexHurwitzStable_witness_frankLead_pos_sharpness`: positive and
  sharpness witnesses.

## References

* Anthony Hastir, Riccardo Muolo, *A generalized Routh-Hurwitz criterion for the stability
  analysis of polynomials with complex coefficients: application to the PI-control of vibrating
  structures*, arXiv:2307.02823 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section FrankAlgorithm

/-- Frank's real/imaginary polynomial pair `(Q₀, Q₁)` with `i^{-n} P(i X) = Q₀(X) - i Q₁(X)`. -/
noncomputable def frankPolyPair (P : ℂ[X]) : ℝ[X] × ℝ[X] :=
  (rotRealPart (C ((-Complex.I) ^ P.natDegree) * P),
    rotImagPartNeg (C ((-Complex.I) ^ P.natDegree) * P))

/-- Definitional unfolding of `Polynomial.frankPolyPair`. -/
theorem frankPolyPair_def (P : ℂ[X]) :
    frankPolyPair P =
      (rotRealPart (C ((-Complex.I) ^ P.natDegree) * P),
        rotImagPartNeg (C ((-Complex.I) ^ P.natDegree) * P)) := rfl

private lemma neg_I_pow_mul_I_pow (k n : ℕ) (hk : k ≤ n) :
    (-Complex.I) ^ n * Complex.I ^ k = (-Complex.I) ^ (n - k) := by
  rw [show (-Complex.I) ^ n = (-Complex.I) ^ (n - k) * (-Complex.I) ^ k by
    rw [← pow_add, Nat.sub_add_cancel hk], mul_assoc, ← mul_pow]; simp

@[simp] theorem coeff_frankPolyPair_fst (P : ℂ[X]) (k : ℕ) :
    (frankPolyPair P).1.coeff k =
      if k ≤ P.natDegree then (P.coeff k * (-Complex.I) ^ (P.natDegree - k)).re else 0 := by
  rw [frankPolyPair_def, coeff_rotRealPart, coeff_C_mul]; split_ifs with hk
  · rw [mul_comm ((-Complex.I) ^ P.natDegree), mul_assoc, neg_I_pow_mul_I_pow k P.natDegree hk]
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]; simp

@[simp] theorem coeff_frankPolyPair_snd (P : ℂ[X]) (k : ℕ) :
    (frankPolyPair P).2.coeff k =
      if k ≤ P.natDegree then -(P.coeff k * (-Complex.I) ^ (P.natDegree - k)).im else 0 := by
  rw [frankPolyPair_def, coeff_rotImagPartNeg, coeff_C_mul]; split_ifs with hk
  · rw [mul_comm ((-Complex.I) ^ P.natDegree), mul_assoc, neg_I_pow_mul_I_pow k P.natDegree hk]
  · rw [coeff_eq_zero_of_natDegree_lt (not_le.mp hk)]; simp

/-- Complex identity `i^{-n} P(i X) = Q₀(X) - i Q₁(X)`. -/
theorem comp_I_mul_X_frankPolyPair (P : ℂ[X]) :
    (C ((-Complex.I) ^ P.natDegree) * P).comp (C Complex.I * X) =
      (frankPolyPair P).1.map (algebraMap ℝ ℂ) -
        C Complex.I * (frankPolyPair P).2.map (algebraMap ℝ ℂ) :=
  comp_I_mul_X_eq_rot _

/-- Recovering `P` from `frankPolyPair P` via `X ↦ -i X` and scaling by `i ^ P.natDegree`. -/
theorem eq_of_frankPolyPair (P : ℂ[X]) :
    P = C (Complex.I ^ P.natDegree) *
      (((frankPolyPair P).1.map (algebraMap ℝ ℂ) -
        C Complex.I * (frankPolyPair P).2.map (algebraMap ℝ ℂ)).comp (-C Complex.I * X)) := by
  rw [← comp_I_mul_X_frankPolyPair P, comp_assoc]
  have hid : (C Complex.I * X : ℂ[X]).comp (-C Complex.I * X) = X := by
    rw [mul_comp, C_comp, X_comp]
    calc C Complex.I * (-C Complex.I * X) = -(C Complex.I * C Complex.I) * X := by ring
      _ = X := by rw [← C_mul, Complex.I_mul_I, map_neg, map_one]; ring
  rw [hid, comp_X, ← mul_assoc, ← C_mul, ← mul_pow]; simp

/-- For monic `P`, `(frankPolyPair P).1` is monic of degree `P.natDegree`. -/
theorem monic_frankPolyPair_fst {P : ℂ[X]} (hmon : P.Monic) :
    (frankPolyPair P).1.Monic ∧ (frankPolyPair P).1.natDegree = P.natDegree := by
  have hle : (frankPolyPair P).1.natDegree ≤ P.natDegree :=
    natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
      rw [coeff_frankPolyPair_fst, ite_eq_right (not_le.mpr hk)]
  have hcoeff : (frankPolyPair P).1.coeff P.natDegree = 1 := by
    rw [coeff_frankPolyPair_fst, ite_eq_left le_rfl, Nat.sub_self, pow_zero, mul_one]
    change P.leadingCoeff.re = 1; rw [hmon.leadingCoeff, Complex.one_re]
  have hdeg : (frankPolyPair P).1.natDegree = P.natDegree :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero))
  exact ⟨by rw [Monic, leadingCoeff, hdeg, hcoeff], hdeg⟩

/-- For monic `P` of degree `n ≥ 1`, `(frankPolyPair P).2` has degree at most `n - 1`. -/
theorem natDegree_frankPolyPair_snd_lt {P : ℂ[X]} (hmon : P.Monic) (hn : 1 ≤ P.natDegree) :
    (frankPolyPair P).2.natDegree ≤ P.natDegree - 1 :=
  natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
    rw [coeff_frankPolyPair_snd]; by_cases hkn : k ≤ P.natDegree
    · have hkeq : k = P.natDegree := by omega
      subst hkeq; rw [ite_eq_left le_rfl, Nat.sub_self, pow_zero, mul_one]
      change -P.leadingCoeff.im = 0; rw [hmon.leadingCoeff, Complex.one_im, neg_zero]
    · exact ite_eq_right hkn

/-- For monic `P` of degree `0`, `(frankPolyPair P).2 = 0`. -/
theorem frankPolyPair_snd_of_natDegree_zero {P : ℂ[X]} (hmon : P.Monic) (hn : P.natDegree = 0) :
    (frankPolyPair P).2 = 0 := by
  ext k; rw [coeff_frankPolyPair_snd, coeff_zero]; split_ifs with hk
  · have hkeq : k = 0 := by omega
    subst hkeq; rw [hn, Nat.sub_self, pow_zero, mul_one, eq_one_of_monic_natDegree_zero hmon hn]
    simp
  · rfl

/-- The leading candidate coefficient `p₁ = Re(P.coeff (n - 1))` extracted by Frank's algorithm. -/
noncomputable def frankLeadCoeff (P : ℂ[X]) : ℝ :=
  if 0 < P.natDegree then (frankPolyPair P).2.coeff (P.natDegree - 1) else 0

/-- Definitional unfolding of `Polynomial.frankLeadCoeff`. -/
theorem frankLeadCoeff_def (P : ℂ[X]) :
    frankLeadCoeff P =
      if 0 < P.natDegree then (frankPolyPair P).2.coeff (P.natDegree - 1) else 0 := rfl

@[simp] theorem frankLeadCoeff_eq_re_coeff {P : ℂ[X]} (hn : 1 ≤ P.natDegree) :
    frankLeadCoeff P = (P.coeff (P.natDegree - 1)).re := by
  rw [frankLeadCoeff_def, ite_eq_left (by omega : 0 < P.natDegree), coeff_frankPolyPair_snd,
    ite_eq_left (by omega), show P.natDegree - (P.natDegree - 1) = 1 by omega, pow_one]; simp

/-- For monic complex Hurwitz-stable `P` of degree `n ≥ 1`, `0 < frankLeadCoeff P`. -/
theorem IsComplexHurwitzStable.frankLeadCoeff_pos {P : ℂ[X]}
    (hP : P.IsComplexHurwitzStable) (hmon : P.Monic) (hn : 1 ≤ P.natDegree) :
    0 < frankLeadCoeff P := by
  rw [frankLeadCoeff_eq_re_coeff hn]; exact hP.re_coeff_pred_pos_of_monic hmon hn

/-- **Frank–Hermite–Biehler Interlacing Equivalence** for monic complex polynomials. -/
theorem isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair {P : ℂ[X]} (hmon : P.Monic) :
    P.IsComplexHurwitzStable ↔
      (frankPolyPair P).2.BrandenInterlaces (frankPolyPair P).1 ∧
        IsCoprime (frankPolyPair P).1 (frankPolyPair P).2 := by
  set Q₀ := (frankPolyPair P).1; set Q₁ := (frankPolyPair P).2
  set P₀ : ℂ[X] := C ((-Complex.I) ^ P.natDegree) * P
  have hc0 : (-Complex.I) ^ P.natDegree ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)
  have hP_iff_P₀ : P.IsComplexHurwitzStable ↔ P₀.IsComplexHurwitzStable :=
    (isComplexHurwitzStable_C_mul_iff hc0 P).symm
  have hQ₀_mon := monic_frankPolyPair_fst hmon
  constructor
  · intro hP; have hP₀ := hP_iff_P₀.mp hP
    have hQ₀_pos : Q₀.IsPosLeadRealRooted :=
      ⟨hP₀.splits_rotRealPart, hQ₀_mon.1.leadingCoeff ▸ zero_lt_one⟩
    have hcop := hP₀.isCoprime_rotRealPart_rotImagPartNeg
    change IsCoprime Q₀ Q₁ at hcop
    rcases Nat.eq_zero_or_pos P.natDegree with h0 | hn
    · refine ⟨?_, hcop⟩; rw [show Q₁ = 0 from frankPolyPair_snd_of_natDegree_zero hmon h0]
      exact brandenInterlaces_zero_left hQ₀_pos
    · have hp₁ : 0 < Q₁.coeff (P.natDegree - 1) := by
        have h1 := hP.frankLeadCoeff_pos hmon hn
        rwa [frankLeadCoeff_def, ite_eq_left (by omega : 0 < P.natDegree)] at h1
      have hQ₁_deg : Q₁.natDegree = P.natDegree - 1 :=
        le_antisymm (natDegree_frankPolyPair_snd_lt hmon hn) (le_natDegree_of_ne_zero hp₁.ne')
      have hQ₁_pos : Q₁.IsPosLeadRealRooted :=
        ⟨hP₀.splits_rotImagPartNeg, by rwa [leadingCoeff, hQ₁_deg]⟩
      have hP₀_deg : P₀.natDegree = P.natDegree := natDegree_C_mul hc0
      exact ⟨brandenInterlaces_of_im_div_nonpos hQ₁_pos hQ₀_pos
        (fun z hz ↦ (hP₀.im_div_rot_neg (by rw [hP₀_deg]; exact hn) hz).le), hcop⟩
  · rintro ⟨hint, hcop⟩; rcases Nat.eq_zero_or_pos P.natDegree with h0 | _
    · rw [eq_one_of_monic_natDegree_zero hmon h0]; exact isComplexHurwitzStable_one
    · have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ by
        rw [h0, isCoprime_zero_right] at hcop
        have hdeg0 := natDegree_eq_zero_of_isUnit hcop; rw [hQ₀_mon.2] at hdeg0; omega
      have hint' := hint
      rcases hint' with ⟨h0, _⟩ | ⟨hQ₀0, _⟩ | ⟨hQ₁_pos, hQ₀_pos, _⟩
      · exact (hQ₁0 h0).elim
      · exact (hQ₀_mon.1.ne_zero hQ₀0).elim
      · rw [hP_iff_P₀]
        exact isComplexHurwitzStable_of_splits_im_div_nonpos (comp_I_mul_X_frankPolyPair P)
          hQ₀_pos.splits hQ₀_pos.ne_zero hcop
          (fun z hz ↦ im_div_nonpos_of_brandenInterlaces hQ₁_pos hQ₀_pos hint hz)

/-- Frank's Euclidean reduction step `(Q₀, Q₁) ↦ (Q₁, -(Q₀ % Q₁))`. -/
noncomputable def frankStep (Q₀ Q₁ : ℝ[X]) : ℝ[X] × ℝ[X] := (Q₁, -(Q₀ % Q₁))

/-- Definitional unfolding of `Polynomial.frankStep`. -/
theorem frankStep_def (Q₀ Q₁ : ℝ[X]) : frankStep Q₀ Q₁ = (Q₁, -(Q₀ % Q₁)) := rfl

/-- Division identity `Q₀ = (Q₀ / Q₁) * Q₁ - (frankStep Q₀ Q₁).2`. -/
theorem eq_div_mul_sub_frankStep (Q₀ Q₁ : ℝ[X]) :
    Q₀ = (Q₀ / Q₁) * Q₁ - (frankStep Q₀ Q₁).2 := by
  rw [frankStep_def, sub_neg_eq_add, mul_comm, EuclideanDomain.div_add_mod]

private lemma div_mod_unique_of_ne_zero {Q₀ Q₁ q r : ℝ[X]} (hQ₁0 : Q₁ ≠ 0)
    (heq : Q₀ = Q₁ * q + r) (hlt : r.degree < Q₁.degree) : q = Q₀ / Q₁ ∧ r = Q₀ % Q₁ := by
  have hdiv := EuclideanDomain.div_add_mod Q₀ Q₁
  have hdiff : Q₁ * (q - Q₀ / Q₁) = Q₀ % Q₁ - r := by
    rw [mul_sub, eq_sub_of_add_eq heq.symm, eq_sub_of_add_eq hdiv]; ring
  have hq : q = Q₀ / Q₁ := by
    by_contra hne
    have hge : Q₁.degree ≤ (Q₁ * (q - Q₀ / Q₁)).degree := by
      rw [degree_mul, degree_eq_natDegree hQ₁0, degree_eq_natDegree (sub_ne_zero.mpr hne)]
      exact le_add_of_nonneg_right (by simp)
    rw [hdiff] at hge; exact not_lt_of_ge hge
      (lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_mod_lt Q₀ hQ₁0) hlt))
  refine ⟨hq, ?_⟩; rw [hq, sub_self, mul_zero] at hdiff; exact (sub_eq_zero.mp hdiff.symm).symm

/-- **Frank Step Interlacing Equivalence**. -/
theorem frankStep_brandenInterlaces_iff {Q₀ Q₁ : ℝ[X]} (hQ₁0 : Q₁ ≠ 0)
    (hdeg : Q₀.natDegree = Q₁.natDegree + 1) (hQ₀_lead : 0 < Q₀.leadingCoeff)
    (hQ₁_lead : 0 < Q₁.leadingCoeff) :
    (Q₁.BrandenInterlaces Q₀ ∧ IsCoprime Q₀ Q₁) ↔
      ((frankStep Q₀ Q₁).2.BrandenInterlaces Q₁ ∧ IsCoprime Q₁ (frankStep Q₀ Q₁).2) := by
  set Q₂ := (frankStep Q₀ Q₁).2; have hQ₀0 : Q₀ ≠ 0 := leadingCoeff_ne_zero.mp hQ₀_lead.ne'
  have hdiv_eq := eq_div_mul_sub_frankStep Q₀ Q₁
  have hcop_iff : IsCoprime Q₀ Q₁ ↔ IsCoprime Q₁ Q₂ :=
    ⟨fun ⟨u, v, huv⟩ ↦ ⟨u * (Q₀ / Q₁) + v, -u, by
        calc (u * (Q₀ / Q₁) + v) * Q₁ + (-u) * Q₂ = u * ((Q₀ / Q₁) * Q₁ - Q₂) + v * Q₁ := by ring
          _ = u * Q₀ + v * Q₁ := by rw [← hdiv_eq]
          _ = 1 := huv⟩,
     fun ⟨u, v, huv⟩ ↦ ⟨-v, u + v * (Q₀ / Q₁), by
        calc (-v) * Q₀ + (u + v * (Q₀ / Q₁)) * Q₁
            = (-v) * ((Q₀ / Q₁) * Q₁ - Q₂) + (u + v * (Q₀ / Q₁)) * Q₁ := by rw [← hdiv_eq]
          _ = u * Q₁ + v * Q₂ := by ring
          _ = 1 := huv⟩⟩
  rw [hcop_iff]; constructor
  · rintro ⟨hint, hcop⟩; refine ⟨?_, hcop⟩; have hint' := hint
    rcases hint' with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨hQ₁_pos, hQ₀_pos, _⟩
    · exact (hQ₁0 h0).elim
    · exact (hQ₀0 h0).elim
    · rcases Nat.eq_zero_or_pos Q₁.natDegree with h1_0 | _
      · have hunit : IsUnit Q₁ := isUnit_iff_degree_eq_zero.mpr
          (by rw [degree_eq_natDegree hQ₁0, h1_0]; rfl)
        have hQ₂_zero : Q₂ = 0 := by
          change (frankStep Q₀ Q₁).2 = 0
          rw [frankStep_def, EuclideanDomain.mod_eq_zero.mpr hunit.dvd, neg_zero]
        exact hQ₂_zero ▸ brandenInterlaces_zero_left hQ₁_pos
      · have hcop01 : IsCoprime Q₁ Q₀ := (hcop_iff.mpr hcop).symm
        have hnd₁ := (BrandenInterlaces.hasInterlacingRoots hint hQ₁0 hQ₀0).nodup_left_of_isCoprime
          hQ₁0 hQ₀0 hcop01
        have hlen₁ := length_sortedRootsDesc_of_splits hQ₁_pos.splits
        have hsign : ∀ (k : ℕ) (hk : k < Q₁.sortedRootsDesc.length),
            (0 : ℝ) < (-1 : ℝ) ^ k * Q₂.eval Q₁.sortedRootsDesc[k] := fun k hk ↦ by
          have hr : Q₁.eval Q₁.sortedRootsDesc[k] = 0 :=
            (mem_roots hQ₁0).mp (mem_sortedRootsDesc.mp (List.getElem_mem hk))
          have hQ₂_eval : Q₂.eval Q₁.sortedRootsDesc[k] = -Q₀.eval Q₁.sortedRootsDesc[k] := by
            have := congrArg (fun p : ℝ[X] ↦ p.eval Q₁.sortedRootsDesc[k]) hdiv_eq
            simp only [eval_sub, eval_mul, hr, mul_zero, zero_sub] at this; linarith
          have hs := eval_sortedRootsDesc_right_sign_pos_of_brandenInterlaces_of_isCoprime
            hQ₁_pos hQ₀_pos hcop01 hint hk
          rw [pow_succ] at hs; rw [hQ₂_eval]; linarith
        have hQ₂_pos0 : (0 : ℝ) < Q₂.eval Q₁.sortedRootsDesc[0] := by simpa using hsign 0 (by omega)
        have hQ₂0 : Q₂ ≠ 0 := fun h0 ↦ by simp [h0] at hQ₂_pos0
        have hQ₂_deg_lt : Q₂.natDegree < Q₁.natDegree := by
          have hlt2 : Q₂.degree < Q₁.degree := by
            rw [show Q₂ = -(Q₀ % Q₁) from rfl, degree_neg]; exact degree_mod_lt Q₀ hQ₁0
          rwa [degree_eq_natDegree hQ₂0, degree_eq_natDegree hQ₁0, Nat.cast_lt] at hlt2
        rcases Nat.eq_zero_or_pos (Q₁.natDegree - 1) with _ | _
        · have hQ₂_deg0 : Q₂.natDegree = 0 := by omega
          have hQ₂_lead : 0 < Q₂.leadingCoeff := by
            have hval : Q₂.eval Q₁.sortedRootsDesc[0] = Q₂.coeff 0 := by
              conv_lhs => rw [eq_C_of_natDegree_eq_zero hQ₂_deg0]; simp
            rw [leadingCoeff, hQ₂_deg0]; linarith
          exact (brandenInterlaces_of_eval_sortedRootsDesc_sign hQ₁_pos hnd₁ hQ₂_lead
            (Or.inr (by omega)) hsign).2
        · have hmul : ∀ (k : ℕ) (hk : k + 1 < Q₁.sortedRootsDesc.length),
              Q₂.eval Q₁.sortedRootsDesc[k] * Q₂.eval Q₁.sortedRootsDesc[k + 1] < 0 := fun k hk ↦ by
            have := mul_pos (hsign k (by omega)) (hsign (k + 1) hk)
            have hpow : (-1 : ℝ) ^ k * (-1 : ℝ) ^ (k + 1) = -1 := by
              rw [pow_succ, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
            nlinarith
          have hchoose : ∃ r : Fin (Q₁.sortedRootsDesc.length - 1) → ℝ, StrictAnti r ∧
              (∀ i, Q₂.eval (r i) = 0) ∧
              ∀ i, Q₁.sortedRootsDesc[i.val + 1] < r i ∧ r i < Q₁.sortedRootsDesc[i.val] := by
            have hmid : ∀ i : Fin (Q₁.sortedRootsDesc.length - 1), ∃ r,
                Q₁.sortedRootsDesc[i.val + 1] < r ∧ r < Q₁.sortedRootsDesc[i.val] ∧
                  Q₂.eval r = 0 := fun i ↦ by
              have hlt := sortedRootsDesc_strictAnti_of_nodup hnd₁ (by omega) (by omega)
                (Nat.lt_succ_self i.val)
              have hneg := hmul i.val (by omega)
              rcases lt_or_gt_of_ne (left_ne_zero_of_mul hneg.ne) with hu | hu
              · obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Ioo' hlt.le
                  Q₂.continuous.continuousOn ⟨hu, by nlinarith⟩; exact ⟨r, h1, h2, hr⟩
              · obtain ⟨r, ⟨h1, h2⟩, hr⟩ := intermediate_value_Ioo hlt.le
                  Q₂.continuous.continuousOn ⟨by nlinarith, hu⟩; exact ⟨r, h1, h2, hr⟩
            choose r hgt hlt hzero using hmid
            exact ⟨r, fun i j hij ↦ lt_trans (hlt j) (lt_of_le_of_lt
              (sortedRootsDesc_antitone (by omega) (by omega) (by omega)) (hgt i)),
              hzero, fun i ↦ ⟨hgt i, hlt i⟩⟩
          obtain ⟨r, hanti, hzero, hbd⟩ := hchoose
          let S := Finset.univ.image r
          have hS_sub : S ⊆ Q₂.roots.toFinset := fun x hx ↦ by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
            exact Multiset.mem_toFinset.mpr ((mem_roots hQ₂0).mpr (hzero i))
          have hS_card : S.card = Q₁.sortedRootsDesc.length - 1 := by
            rw [Finset.card_image_of_injective _ hanti.injective, Finset.card_univ,
              Fintype.card_fin]
          have hcard_ub := card_roots' Q₂; have htoFin_le := Multiset.toFinset_card_le Q₂.roots
          have hS_le := Finset.card_le_card hS_sub; rw [hS_card] at hS_le
          have hcard_eq : Q₂.roots.card = Q₂.natDegree := by omega
          have hsplits₂ : Q₂.Splits := splits_iff_card_roots.mpr hcard_eq
          have hS_eq : S = Q₂.roots.toFinset :=
            Finset.eq_of_subset_of_card_le hS_sub (by rw [hS_card]; omega)
          have h0_lt : 0 < Q₁.sortedRootsDesc.length := by omega
          have hprod_pos : (0 : ℝ) < (Q₂.roots.map fun t ↦ Q₁.sortedRootsDesc[0] - t).prod := by
            refine Multiset.prod_pos fun x hx ↦ ?_
            rcases Multiset.mem_map.mp hx with ⟨t, ht, rfl⟩
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (hS_eq ▸ Multiset.mem_toFinset.mpr ht)
            have hi : (i : ℕ) < Q₁.sortedRootsDesc.length :=
              Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)
            exact sub_pos.mpr
              (lt_of_lt_of_le (hbd i).2 (sortedRootsDesc_antitone h0_lt hi (Nat.zero_le i.val)))
          have hQ₂_lead : 0 < Q₂.leadingCoeff :=
            pos_of_mul_pos_left (by rwa [← hsplits₂.eval_eq_prod_roots]) hprod_pos.le
          exact (brandenInterlaces_of_eval_sortedRootsDesc_sign hQ₁_pos hnd₁ hQ₂_lead
            (Or.inr (by omega)) hsign).2
  · rintro ⟨hint, hcop⟩; refine ⟨?_, hcop⟩
    have hQ₁_pos : Q₁.IsPosLeadRealRooted := by
      rcases hint with ⟨_, rfl | h1⟩ | ⟨h0, _⟩ | ⟨_, h1, _⟩
      · exact (hQ₁0 rfl).elim
      · exact h1
      · exact (hQ₁0 h0).elim
      · exact h1
    have hdiv_ne : Q₀ / Q₁ ≠ 0 := fun h0 ↦ by
      have hmod : Q₀ = Q₀ % Q₁ := by
        have := EuclideanDomain.div_add_mod Q₀ Q₁; rw [h0, mul_zero, zero_add] at this
        exact this.symm
      have hlt : Q₀.degree < Q₁.degree := hmod ▸ degree_mod_lt Q₀ hQ₁0
      rw [degree_eq_natDegree hQ₀0, degree_eq_natDegree hQ₁0, Nat.cast_lt] at hlt; omega
    have hmod_lt : (Q₀ % Q₁).degree < (Q₁ * (Q₀ / Q₁)).degree :=
      lt_of_lt_of_le (degree_mod_lt Q₀ hQ₁0) (by
        rw [degree_mul, degree_eq_natDegree hQ₁0, degree_eq_natDegree hdiv_ne]
        exact le_add_of_nonneg_right (by simp))
    have hQ₀_eq : Q₀ = Q₁ * (Q₀ / Q₁) + Q₀ % Q₁ := (EuclideanDomain.div_add_mod Q₀ Q₁).symm
    have hdiv_deg : (Q₀ / Q₁).natDegree = 1 := by
      have hdeg_eq : Q₀.natDegree = (Q₁ * (Q₀ / Q₁)).natDegree := by
        conv_lhs => rw [hQ₀_eq]; rw [natDegree_add_eq_left_of_degree_lt hmod_lt]
      rw [natDegree_mul hQ₁0 hdiv_ne] at hdeg_eq; omega
    have hdiv_lead : 0 < (Q₀ / Q₁).leadingCoeff := by
      have hlead_eq : Q₀.leadingCoeff = Q₁.leadingCoeff * (Q₀ / Q₁).leadingCoeff := by
        conv_lhs => rw [hQ₀_eq]; rw [add_comm, leadingCoeff_add_of_degree_lt hmod_lt,
          leadingCoeff_mul]
      rw [hlead_eq] at hQ₀_lead; exact pos_of_mul_pos_right hQ₀_lead hQ₁_lead.le
    have hdiv_form : Q₀ / Q₁ = C (Q₀ / Q₁).leadingCoeff * X + C ((Q₀ / Q₁).coeff 0) := by
      have h1 := eq_X_add_C_of_natDegree_le_one hdiv_deg.le; rwa [← hdiv_deg, ← leadingCoeff] at h1
    have him_pos : ∀ z : ℂ, 0 < z.im → 0 < (aeval z Q₀ / aeval z Q₁).im := fun z hz ↦ by
      have hQ₁_ne : aeval z Q₁ ≠ 0 := by
        rw [hQ₁_pos.splits.eq_prod_roots, map_mul, map_multiset_prod, aeval_C]
        refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (leadingCoeff_ne_zero.mpr hQ₁0))
          (Multiset.prod_ne_zero fun h0 ↦ ?_)
        rcases Multiset.mem_map.mp h0 with ⟨_, hq, hq0⟩
        rcases Multiset.mem_map.mp hq with ⟨_, _, rfl⟩
        simp only [map_sub, aeval_X, aeval_C] at hq0
        have := congrArg Complex.im hq0; simp at this; linarith
      have hrel : aeval z Q₀ / aeval z Q₁ =
          ((Q₀ / Q₁).leadingCoeff : ℂ) * z + ((Q₀ / Q₁).coeff 0 : ℂ) -
            aeval z Q₂ / aeval z Q₁ := by
        rw [div_eq_iff hQ₁_ne]
        have hev := congrArg (fun p : ℝ[X] ↦ aeval z p) hdiv_eq
        simp only [map_sub, map_mul] at hev; rw [hev, sub_mul, div_mul_cancel₀ _ hQ₁_ne]
        congr 1; conv_lhs => rw [hdiv_form]; simp [Complex.coe_algebraMap]
      rw [hrel, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.ofReal_im, zero_mul, add_zero, add_zero]
      have h2 : (aeval z Q₂ / aeval z Q₁).im ≤ 0 := by
        by_cases hQ₂0 : Q₂ = 0; · simp [hQ₂0]
        · have hQ₂_pos : Q₂.IsPosLeadRealRooted := by
            rcases hint with ⟨h0, _⟩ | ⟨h0, _⟩ | ⟨h2, _, _⟩
            · exact (hQ₂0 h0).elim
            · exact (hQ₁0 h0).elim
            · exact h2
          exact im_div_nonpos_of_brandenInterlaces hQ₂_pos hQ₁_pos hint hz
      linarith [mul_pos hdiv_lead hz]
    have hQ₀_splits : Q₀.Splits := splits_of_aeval_complex_ne_zero hQ₀0 fun z hz h0 ↦ by
      have := him_pos z hz; rw [h0, zero_div, Complex.zero_im] at this; exact lt_irrefl 0 this
    exact brandenInterlaces_of_im_div_nonpos hQ₁_pos ⟨hQ₀_splits, hQ₀_lead⟩ fun z hz ↦ by
      rw [show aeval z Q₁ / aeval z Q₀ = (aeval z Q₀ / aeval z Q₁)⁻¹ by rw [inv_div],
        Complex.inv_im]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (him_pos z hz).le)
        (Complex.normSq_nonneg _)

/-- Frank's degree-reducing transformation `P ↦ frankElim P`. -/
noncomputable def frankElim (P : ℂ[X]) : ℂ[X] :=
  C ((frankLeadCoeff P : ℝ)⁻¹ : ℂ) * C (Complex.I ^ (P.natDegree - 1)) *
    (((frankPolyPair P).2.map (algebraMap ℝ ℂ) -
        C Complex.I * (frankStep (frankPolyPair P).1 (frankPolyPair P).2).2.map
          (algebraMap ℝ ℂ)).comp (-C Complex.I * X))

/-- Definitional unfolding of `Polynomial.frankElim`. -/
theorem frankElim_def (P : ℂ[X]) :
    frankElim P =
      C ((frankLeadCoeff P : ℝ)⁻¹ : ℂ) * C (Complex.I ^ (P.natDegree - 1)) *
        (((frankPolyPair P).2.map (algebraMap ℝ ℂ) -
            C Complex.I * (frankStep (frankPolyPair P).1 (frankPolyPair P).2).2.map
              (algebraMap ℝ ℂ)).comp (-C Complex.I * X)) := rfl

/-- For monic `P` of degree `n ≥ 1` with `frankLeadCoeff P ≠ 0`, `frankElim P` is monic of
degree `n - 1` and its `frankPolyPair` is `(C p₁⁻¹ * Q₁, C p₁⁻¹ * Q₂)`. -/
theorem monic_natDegree_frankElim {P : ℂ[X]} (hmon : P.Monic) (hn : 1 ≤ P.natDegree)
    (hp₁ : frankLeadCoeff P ≠ 0) :
    (frankElim P).Monic ∧ (frankElim P).natDegree = P.natDegree - 1 ∧
      frankPolyPair (frankElim P) =
        (C (frankLeadCoeff P)⁻¹ * (frankPolyPair P).2,
          C (frankLeadCoeff P)⁻¹ * (frankStep (frankPolyPair P).1 (frankPolyPair P).2).2) := by
  set n := P.natDegree; set Q₀ := (frankPolyPair P).1; set Q₁ := (frankPolyPair P).2
  set Q₂ := (frankStep Q₀ Q₁).2; set p₁ := frankLeadCoeff P
  have hp₁_coeff : Q₁.coeff (n - 1) = p₁ := by
    rw [show p₁ = frankLeadCoeff P from rfl, frankLeadCoeff_def,
      ite_eq_left (by omega : 0 < P.natDegree)]
  have hQ₁_deg : Q₁.natDegree = n - 1 :=
    le_antisymm (natDegree_frankPolyPair_snd_lt hmon hn) (le_natDegree_of_ne_zero (hp₁_coeff ▸ hp₁))
  have hQ₁0 : Q₁ ≠ 0 := fun h0 ↦ hp₁ (by simp [← hp₁_coeff, h0])
  set R : ℂ[X] := Q₁.map (algebraMap ℝ ℂ) - C Complex.I * Q₂.map (algebraMap ℝ ℂ)
  have hR_Q₁ : (Q₁.map (algebraMap ℝ ℂ)).natDegree = n - 1 := by
    rw [natDegree_map_eq_of_injective Complex.ofReal_injective Q₁, hQ₁_deg]
  have hR_lt : (-C Complex.I * Q₂.map (algebraMap ℝ ℂ)).degree <
      (Q₁.map (algebraMap ℝ ℂ)).degree := by
    rw [neg_mul, degree_neg]; by_cases hQ₂0 : Q₂ = 0
    · simp only [hQ₂0, Polynomial.map_zero, mul_zero, degree_zero]
      exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp fun h ↦ hQ₁0
        (map_injective (algebraMap ℝ ℂ) Complex.ofReal_injective (by simpa using h)))
    · rw [degree_C_mul Complex.I_ne_zero, degree_map_eq_of_injective Complex.ofReal_injective Q₂,
        degree_map_eq_of_injective Complex.ofReal_injective Q₁,
        show Q₂ = -(Q₀ % Q₁) from rfl, degree_neg]
      exact degree_mod_lt Q₀ hQ₁0
  have hR_deg : R.natDegree = n - 1 := by
    rw [show R = -C Complex.I * Q₂.map (algebraMap ℝ ℂ) + Q₁.map (algebraMap ℝ ℂ) by
        simp [R]; ring, natDegree_add_eq_right_of_degree_lt hR_lt, hR_Q₁]
  have hR_lead : R.leadingCoeff = (p₁ : ℂ) := by
    rw [show R = -C Complex.I * Q₂.map (algebraMap ℝ ℂ) + Q₁.map (algebraMap ℝ ℂ) by
        simp [R]; ring, leadingCoeff_add_of_degree_lt hR_lt,
      leadingCoeff_map_of_injective Complex.ofReal_injective Q₁, leadingCoeff, hQ₁_deg, hp₁_coeff]
    rfl
  have hlin_deg : (-C Complex.I * X : ℂ[X]).natDegree = 1 := by
    rw [neg_mul, natDegree_neg, natDegree_C_mul Complex.I_ne_zero, natDegree_X]
  have hsc_ne : ((p₁⁻¹ : ℝ) : ℂ) * Complex.I ^ (n - 1) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero hp₁)) (pow_ne_zero _ Complex.I_ne_zero)
  have hE_eq : frankElim P =
      C (((p₁⁻¹ : ℝ) : ℂ) * Complex.I ^ (n - 1)) * R.comp (-C Complex.I * X) := by
    rw [frankElim_def, C_mul]; simp only [Complex.ofReal_inv]; rfl
  have hE_deg : (frankElim P).natDegree = n - 1 := by
    rw [hE_eq, natDegree_C_mul hsc_ne, natDegree_comp, hR_deg, hlin_deg, mul_one]
  have hE_mon : (frankElim P).Monic := by
    rw [Monic, hE_eq, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_comp (by rw [hlin_deg]; exact one_ne_zero), hR_lead, hR_deg,
      show (-C Complex.I * X : ℂ[X]).leadingCoeff = -Complex.I by
        rw [neg_mul, leadingCoeff_neg, leadingCoeff_C_mul_X]]
    calc (((p₁⁻¹ : ℝ) : ℂ) * Complex.I ^ (n - 1)) * ((p₁ : ℂ) * (-Complex.I) ^ (n - 1))
        = (((p₁⁻¹ * p₁ : ℝ) : ℂ)) * (Complex.I * (-Complex.I)) ^ (n - 1) := by
          rw [mul_pow]; simp only [Complex.ofReal_mul]; ring
      _ = 1 := by rw [inv_mul_cancel₀ hp₁]; simp
  refine ⟨hE_mon, hE_deg, ?_⟩
  have hrot : (C ((-Complex.I) ^ (frankElim P).natDegree) * frankElim P).comp (C Complex.I * X) =
      (C p₁⁻¹ * Q₁).map (algebraMap ℝ ℂ) - C Complex.I * (C p₁⁻¹ * Q₂).map (algebraMap ℝ ℂ) := by
    rw [hE_deg, hE_eq, ← mul_assoc, ← C_mul]
    have hpow1 :
        (-Complex.I) ^ (n - 1) * (((p₁⁻¹ : ℝ) : ℂ) * Complex.I ^ (n - 1)) = (p₁⁻¹ : ℂ) := by
      calc (-Complex.I) ^ (n - 1) * (((p₁⁻¹ : ℝ) : ℂ) * Complex.I ^ (n - 1))
          = (p₁⁻¹ : ℂ) * ((-Complex.I * Complex.I) ^ (n - 1)) := by
            rw [mul_pow]; simp only [Complex.ofReal_inv]; ring
        _ = (p₁⁻¹ : ℂ) := by simp
    rw [hpow1, mul_comp, C_comp, comp_assoc]
    have hid : (-C Complex.I * X : ℂ[X]).comp (C Complex.I * X) = X := by
      rw [mul_comp, neg_comp, C_comp, X_comp]
      calc -(C Complex.I) * (C Complex.I * X) = -(C Complex.I * C Complex.I) * X := by ring
        _ = X := by rw [← C_mul, Complex.I_mul_I, map_neg, map_one]; ring
    rw [hid, comp_X]; simp only [R, mul_sub, Polynomial.map_mul, Polynomial.map_C,
      Complex.coe_algebraMap, Complex.ofReal_inv]; ring
  have hpair := eq_rot_of_comp_I_mul_X hrot
  rw [frankPolyPair_def]; exact Prod.ext hpair.1.symm hpair.2.symm

/-- **Frank's 1946 Main Step Theorem**. -/
theorem isComplexHurwitzStable_iff_frankElim {P : ℂ[X]} (hmon : P.Monic) (hn : 1 ≤ P.natDegree) :
    P.IsComplexHurwitzStable ↔ 0 < frankLeadCoeff P ∧ (frankElim P).IsComplexHurwitzStable := by
  set Q₀ := (frankPolyPair P).1; set Q₁ := (frankPolyPair P).2; set p₁ := frankLeadCoeff P
  have hQ₀_mon := monic_frankPolyPair_fst hmon
  have hQ₀_lead : 0 < Q₀.leadingCoeff := by rw [hQ₀_mon.1.leadingCoeff]; exact zero_lt_one
  have hp₁_coeff : Q₁.coeff (P.natDegree - 1) = p₁ := by
    rw [show p₁ = frankLeadCoeff P from rfl, frankLeadCoeff_def,
      ite_eq_left (by omega : 0 < P.natDegree)]
  have step_iff : ∀ hp₁_pos : 0 < p₁,
      (Q₁.BrandenInterlaces Q₀ ∧ IsCoprime Q₀ Q₁) ↔
        ((C p₁⁻¹ * (frankStep Q₀ Q₁).2).BrandenInterlaces (C p₁⁻¹ * Q₁) ∧
          IsCoprime (C p₁⁻¹ * Q₁) (C p₁⁻¹ * (frankStep Q₀ Q₁).2)) := by
    intro hp₁_pos
    have hQ₁_deg : Q₁.natDegree = P.natDegree - 1 :=
      le_antisymm (natDegree_frankPolyPair_snd_lt hmon hn)
        (le_natDegree_of_ne_zero (hp₁_coeff ▸ hp₁_pos.ne'))
    have hQ₁_lead : 0 < Q₁.leadingCoeff := by rwa [leadingCoeff, hQ₁_deg, hp₁_coeff]
    rw [frankStep_brandenInterlaces_iff (leadingCoeff_ne_zero.mp hQ₁_lead.ne')
      (by rw [hQ₀_mon.2, hQ₁_deg]; omega) hQ₀_lead hQ₁_lead]
    have hp₁_inv_pos : 0 < p₁⁻¹ := inv_pos.mpr hp₁_pos
    have hunit : IsUnit (C p₁⁻¹ : ℝ[X]) := isUnit_C.mpr (isUnit_iff_ne_zero.mpr hp₁_inv_pos.ne')
    refine ⟨fun ⟨hi, hc⟩ ↦ ⟨(hi.mul_C_left hp₁_inv_pos).mul_C_right hp₁_inv_pos,
        (isCoprime_mul_unit_left_left hunit Q₁ _).mpr
          ((isCoprime_mul_unit_left_right hunit Q₁ _).mpr hc)⟩,
      fun ⟨hi, hc⟩ ↦ ⟨?_, (isCoprime_mul_unit_left_right hunit Q₁ _).mp
        ((isCoprime_mul_unit_left_left hunit Q₁ _).mp hc)⟩⟩
    have h1 := (hi.mul_C_left hp₁_pos).mul_C_right hp₁_pos
    have hc1 : C p₁ * (C p₁⁻¹ * Q₁) = Q₁ := by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hp₁_pos.ne', C_1, one_mul]
    have hc2 : C p₁ * (C p₁⁻¹ * (frankStep Q₀ Q₁).2) = (frankStep Q₀ Q₁).2 := by
      rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hp₁_pos.ne', C_1, one_mul]
    rwa [hc1, hc2] at h1
  constructor
  · intro hP; have hp₁_pos : 0 < p₁ := hP.frankLeadCoeff_pos hmon hn; refine ⟨hp₁_pos, ?_⟩
    obtain ⟨hE_mon, _, hE_pair⟩ := monic_natDegree_frankElim hmon hn hp₁_pos.ne'
    rw [isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair hE_mon, hE_pair]
    exact (step_iff hp₁_pos).mp
      ((isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair hmon).mp hP)
  · rintro ⟨hp₁_pos, hE⟩
    obtain ⟨hE_mon, _, hE_pair⟩ := monic_natDegree_frankElim hmon hn hp₁_pos.ne'
    have hEst := (isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair hE_mon).mp hE
    rw [hE_pair] at hEst; rw [isComplexHurwitzStable_iff_brandenInterlaces_frankPolyPair hmon]
    exact (step_iff hp₁_pos).mpr hEst

/-- **Iterated Frank Criterion** for monic complex polynomials. -/
theorem isComplexHurwitzStable_iff_forall_frankLeadCoeff {P : ℂ[X]} (hmon : P.Monic) :
    P.IsComplexHurwitzStable ↔ ∀ k < P.natDegree, 0 < frankLeadCoeff (frankElim^[k] P) := by
  suffices ∀ n (Q : ℂ[X]), Q.Monic → Q.natDegree = n →
      (Q.IsComplexHurwitzStable ↔ ∀ k < n, 0 < frankLeadCoeff (frankElim^[k] Q)) from
    this P.natDegree P hmon rfl
  intro n; induction n with
  | zero => intro Q hQ hdeg; exact ⟨fun _ k hk ↦ (by omega), fun _ ↦
      (eq_one_of_monic_natDegree_zero hQ hdeg) ▸ isComplexHurwitzStable_one⟩
  | succ m ih =>
    intro Q hQ hdeg; have hn : 1 ≤ Q.natDegree := by omega
    rw [isComplexHurwitzStable_iff_frankElim hQ hn]; constructor
    · rintro ⟨hp0, hE⟩ k hk; cases k with
      | zero => simpa using hp0
      | succ j => obtain ⟨hE_mon, hE_deg, _⟩ := monic_natDegree_frankElim hQ hn hp0.ne'
                  simpa [Function.iterate_succ_apply] using
                    (ih (frankElim Q) hE_mon (by omega)).mp hE j (by omega)
    · intro hforall
      have hp0 : 0 < frankLeadCoeff Q := by simpa using hforall 0 (Nat.zero_lt_succ m)
      obtain ⟨hE_mon, hE_deg, _⟩ := monic_natDegree_frankElim hQ hn hp0.ne'
      refine ⟨hp0, (ih (frankElim Q) hE_mon (by omega)).mpr fun j hj ↦ ?_⟩
      simpa [Function.iterate_succ_apply] using hforall (j + 1) (by omega)

/-- General nonzero complex polynomial version of the iterated Frank criterion. -/
theorem isComplexHurwitzStable_iff_forall_frankLeadCoeff_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    P.IsComplexHurwitzStable ↔
      ∀ k < P.natDegree, 0 < frankLeadCoeff (frankElim^[k] (C P.leadingCoeff⁻¹ * P)) := by
  have hinv : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP)
  have hmon : (C P.leadingCoeff⁻¹ * P).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP)]
  rw [← isComplexHurwitzStable_C_mul_iff hinv P,
    isComplexHurwitzStable_iff_forall_frankLeadCoeff hmon, natDegree_C_mul hinv]

/-! ### Division-Free Unnormalized Frank Recurrence -/

/-- Division-free polynomial-pair state `(A_k, R_k)` eliminating rational division from Frank's
Euclidean reduction. -/
noncomputable def frankUnnormState (P : ℂ[X]) : ℕ → ℝ[X] × ℝ[X]
  | 0 =>
    let Q := frankPolyPair P
    (Q.2, C (Q.2.coeff (P.natDegree - 1)) * Q.1 - X * Q.2)
  | k + 1 =>
    let st := frankUnnormState P k
    let d := P.natDegree - 1 - k
    let α := st.1.coeff d
    let β := st.2.coeff d
    let A' := C β * st.1 - C α * st.2
    let α' := A'.coeff (d - 1)
    (A', C α' * st.1 - C α * X * A')

@[simp] theorem frankUnnormState_zero (P : ℂ[X]) :
    frankUnnormState P 0 =
      ((frankPolyPair P).2, C ((frankPolyPair P).2.coeff (P.natDegree - 1)) * (frankPolyPair P).1 -
        X * (frankPolyPair P).2) := rfl

@[simp] theorem frankUnnormState_succ (P : ℂ[X]) (k : ℕ) :
    frankUnnormState P (k + 1) =
      let st := frankUnnormState P k
      let d := P.natDegree - 1 - k
      let α := st.1.coeff d
      let β := st.2.coeff d
      let A' := C β * st.1 - C α * st.2
      let α' := A'.coeff (d - 1)
      (A', C α' * st.1 - C α * X * A') := rfl

/-- The `k`-th division-free diagonal pivot `a_{k+1}^{(k+1)} = (frankUnnormState P k).1.coeff
(P.natDegree - 1 - k)`. -/
noncomputable def frankUnnormPivot (P : ℂ[X]) (k : ℕ) : ℝ :=
  (frankUnnormState P k).1.coeff (P.natDegree - 1 - k)

/-- Definitional unfolding of `Polynomial.frankUnnormPivot`. -/
theorem frankUnnormPivot_def (P : ℂ[X]) (k : ℕ) :
    frankUnnormPivot P k = (frankUnnormState P k).1.coeff (P.natDegree - 1 - k) := rfl

@[simp] theorem frankUnnormPivot_zero (P : ℂ[X]) :
    frankUnnormPivot P 0 = (frankPolyPair P).2.coeff (P.natDegree - 1) := by
  simp [frankUnnormPivot_def]

private lemma natDegree_le_pred_of_natDegree_le_of_coeff_eq_zero {p : ℝ[X]} {d : ℕ}
    (hd : 1 ≤ d) (hle : p.natDegree ≤ d) (hc : p.coeff d = 0) : p.natDegree ≤ d - 1 := by
  refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
  by_cases hmd : m = d
  · subst hmd; exact hc
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

/-- Inductive invariant relating `frankUnnormState P k` and `frankUnnormPivot P k` to
`frankElim^[k] P` along every strictly positive prefix `∀ j < k, 0 < frankUnnormPivot P j`. -/
theorem frankUnnormState_invariant {P : ℂ[X]} (hmon : P.Monic) :
    ∀ {k : ℕ}, k < P.natDegree → (∀ j < k, 0 < frankUnnormPivot P j) →
      (frankElim^[k] P).Monic ∧
      (frankElim^[k] P).natDegree = P.natDegree - k ∧
      (∀ j < k, 0 < frankLeadCoeff (frankElim^[j] P)) ∧
      (∃ c > 0, (frankUnnormState P k).1 = C c * (frankPolyPair (frankElim^[k] P)).2 ∧
        (frankUnnormState P k).1.natDegree ≤ P.natDegree - 1 - k) ∧
      (0 < frankUnnormPivot P k →
        ∃ d₀ > 0, ∃ s₀ > 0,
          (frankUnnormState P k).2 =
            C d₀ * (frankPolyPair (frankElim^[k] P)).1 - C s₀ * X * (frankUnnormState P k).1 ∧
          (frankUnnormState P k).2.natDegree ≤ P.natDegree - 1 - k) := by
  intro k; induction k with
  | zero =>
    intro hk _
    have hQ₁_deg := natDegree_frankPolyPair_snd_lt hmon (by omega)
    refine ⟨hmon, by simp, fun j hj ↦ by omega,
      ⟨1, one_pos, by simp, hQ₁_deg⟩, fun hpos ↦ ?_⟩
    set Q₀ := (frankPolyPair P).1; set Q₁ := (frankPolyPair P).2
    have hQ₀_mon := monic_frankPolyPair_fst hmon
    have hpiv : Q₁.coeff (P.natDegree - 1) = frankUnnormPivot P 0 := (frankUnnormPivot_zero P).symm
    refine ⟨frankUnnormPivot P 0, hpos, 1, one_pos, ?_, ?_⟩
    · rw [frankUnnormState_zero, hpiv]; simp
    · refine natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      rw [frankUnnormState_zero]
      change (C (Q₁.coeff (P.natDegree - 1)) * Q₀ - X * Q₁).coeff (r + 1) = 0
      rw [coeff_sub, coeff_C_mul, coeff_X_mul]
      by_cases hrP : r + 1 = P.natDegree
      · have hQ₀n : Q₀.coeff (r + 1) = 1 := hrP ▸ (hQ₀_mon.2 ▸ hQ₀_mon.1.leadingCoeff)
        have hr_eq : r = P.natDegree - 1 := by omega
        rw [hQ₀n, mul_one, hr_eq, sub_self]
      · have h1 : Q₀.coeff (r + 1) = 0 := coeff_eq_zero_of_natDegree_lt (by rw [hQ₀_mon.2]; omega)
        have h2 : Q₁.coeff r = 0 := coeff_eq_zero_of_natDegree_lt (by omega)
        simp [h1, h2]
  | succ k ih =>
    intro hk hprev
    have hαk : 0 < frankUnnormPivot P k := hprev k (Nat.lt_succ_self k)
    obtain ⟨hEk_mon, hEk_deg, hleads, ⟨c, hc, hAk_eq, hAk_deg⟩, hR⟩ :=
      ih (by omega) fun j hj ↦ hprev j (Nat.lt_trans hj (Nat.lt_succ_self k))
    obtain ⟨d₀, hd₀, s₀, hs₀, hRk_eq, hRk_deg⟩ := hR hαk
    set n := P.natDegree; set d := n - 1 - k
    set E := frankElim^[k] P; set U₀ := (frankPolyPair E).1; set U₁ := (frankPolyPair E).2
    set A := (frankUnnormState P k).1; set R := (frankUnnormState P k).2
    have hd_pos : 1 ≤ d := by omega
    have hEd_eq : E.natDegree - 1 = d := by omega
    have hp₁_eq : frankLeadCoeff E = U₁.coeff d := by
      rw [frankLeadCoeff_def, ite_eq_left (by omega : 0 < E.natDegree), hEd_eq]
    have hαk_eq : frankUnnormPivot P k = c * frankLeadCoeff E := by
      rw [frankUnnormPivot_def]
      change A.coeff d = c * frankLeadCoeff E
      rw [hAk_eq, coeff_C_mul, hp₁_eq]
    have hp₁ : 0 < frankLeadCoeff E := pos_of_mul_pos_right (hαk_eq ▸ hαk) hc.le
    obtain ⟨hE'_mon, hE'_deg, hE'_pair⟩ := monic_natDegree_frankElim hEk_mon (by omega) hp₁.ne'
    have hleads' : ∀ j < k + 1, 0 < frankLeadCoeff (frankElim^[j] P) := fun j hj ↦ by
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
      · exact hleads j hlt
      · exact hp₁
    set α := A.coeff d; set β := R.coeff d
    set A' := C β * A - C α * R
    have hA'_st : (frankUnnormState P (k + 1)).1 = A' := by rw [frankUnnormState_succ]
    have hA'_deg : A'.natDegree ≤ n - 1 - (k + 1) := by
      rw [show n - 1 - (k + 1) = d - 1 by omega]
      refine natDegree_le_pred_of_natDegree_le_of_coeff_eq_zero hd_pos ?_ ?_
      · exact (natDegree_sub_le _ _).trans (max_le
          (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hAk_deg))
          (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hRk_deg)))
      · simp only [A', coeff_sub, coeff_C_mul, α, β]; ring
    have hU₀_mon := monic_frankPolyPair_fst hEk_mon
    have hU₁_deg : U₁.natDegree = d := by
      rw [← hEd_eq]
      exact le_antisymm (natDegree_frankPolyPair_snd_lt hEk_mon (by omega))
        (le_natDegree_of_ne_zero (by rw [hEd_eq, ← hp₁_eq]; exact hp₁.ne'))
    have hU₁_ne : U₁ ≠ 0 := leadingCoeff_ne_zero.mp (by
      rw [leadingCoeff, hU₁_deg, ← hp₁_eq]; exact hp₁.ne')
    set K := c * d₀ * frankLeadCoeff E
    have hK_pos : 0 < K := mul_pos (mul_pos hc hd₀) hp₁
    have hα_val : α = c * frankLeadCoeff E := by
      change A.coeff d = _; rw [← hαk_eq, frankUnnormPivot_def]
    have hid_A' : A' = C (-K) * U₀ + (C β * C c + C (c ^ 2 * frankLeadCoeff E * s₀) * X) * U₁ := by
      simp only [A', hAk_eq, hRk_eq, hα_val, map_neg, map_mul, map_pow, K]; ring
    have hdiv_eq : U₀ =
        U₁ * (C K⁻¹ * (C β * C c + C (c ^ 2 * frankLeadCoeff E * s₀) * X)) +
          (-(C K⁻¹ * A')) := by
      have hKK : C K⁻¹ * C K = (1 : ℝ[X]) := by rw [← C_mul, inv_mul_cancel₀ hK_pos.ne', C_1]
      calc U₀ = (C K⁻¹ * C K) * U₀ := by rw [hKK, one_mul]
        _ = C K⁻¹ * (C K * U₀) := by ring
        _ = U₁ * (C K⁻¹ * (C β * C c + C (c ^ 2 * frankLeadCoeff E * s₀) * X)) +
              (-(C K⁻¹ * A')) := by rw [hid_A', map_neg]; ring
    have hrem_lt : (-(C K⁻¹ * A')).degree < U₁.degree := by
      rw [degree_neg]
      by_cases hA'0 : A' = 0
      · simp only [hA'0, mul_zero, degree_zero]
        exact bot_lt_iff_ne_bot.mpr (mt degree_eq_bot.mp hU₁_ne)
      · have hKinv_ne : K⁻¹ ≠ 0 := inv_ne_zero hK_pos.ne'
        have hdeg_ca : (C K⁻¹ * A').natDegree = A'.natDegree := natDegree_C_mul hKinv_ne
        rw [degree_eq_natDegree (mul_ne_zero (C_ne_zero.mpr hKinv_ne) hA'0), hdeg_ca,
          degree_eq_natDegree hU₁_ne, hU₁_deg, Nat.cast_lt]
        omega
    have hstep_eq : (frankStep U₀ U₁).2 = C K⁻¹ * A' := by
      rw [frankStep_def, ← (div_mod_unique_of_ne_zero hU₁_ne hdiv_eq hrem_lt).2, neg_neg]
    have hA'_pair : A' = C (K * frankLeadCoeff E) * (frankPolyPair (frankElim E)).2 := by
      rw [hE'_pair]; dsimp only
      rw [hstep_eq, ← mul_assoc, ← C_mul, mul_assoc K, mul_inv_cancel₀ hp₁.ne', mul_one,
        ← mul_assoc, ← C_mul, mul_inv_cancel₀ hK_pos.ne', C_1, one_mul]
    rw [Function.iterate_succ_apply']
    refine ⟨hE'_mon, by rw [hE'_deg, hEk_deg]; omega, hleads',
      ⟨K * frankLeadCoeff E, mul_pos hK_pos hp₁, hA'_st ▸ hA'_pair, hA'_st ▸ hA'_deg⟩,
      fun hα' ↦ ?_⟩
    set α' := frankUnnormPivot P (k + 1)
    have hα'_eq : A'.coeff (d - 1) = α' := by
      rw [show α' = frankUnnormPivot P (k + 1) from rfl, frankUnnormPivot_def, hA'_st,
        show n - 1 - (k + 1) = d - 1 by omega]
    have hR'_st : (frankUnnormState P (k + 1)).2 = C α' * A - C α * X * A' := by
      rw [frankUnnormState_succ]; dsimp only
      have hA'eq : C (R.coeff d) * A - C (A.coeff d) * R = A' := rfl
      rw [hA'eq, hα'_eq]
    have hA_U₀' : A = C α * (frankPolyPair (frankElim E)).1 := by
      rw [hE'_pair]; dsimp only
      rw [← mul_assoc, ← C_mul, hα_val, mul_assoc, mul_inv_cancel₀ hp₁.ne', mul_one, hAk_eq]
    refine ⟨α' * α, mul_pos hα' (hα_val ▸ mul_pos hc hp₁), α, hα_val ▸ mul_pos hc hp₁, ?_, ?_⟩
    · rw [hR'_st, hA_U₀', ← hA'_st, C_mul]; ring
    · rw [show n - 1 - (k + 1) = d - 1 by omega, hR'_st]
      refine natDegree_le_pred_of_natDegree_le_of_coeff_eq_zero hd_pos ?_ ?_
      · refine (natDegree_sub_le _ _).trans (max_le
          (natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact hAk_deg)) ?_)
        have hcx : (C α * X).natDegree ≤ 1 :=
          natDegree_mul_le.trans (by rw [natDegree_C, zero_add]; exact natDegree_X_le)
        exact natDegree_mul_le.trans (by omega)
      · have hd1 : d = (d - 1) + 1 := by omega
        have hAd1 : A.coeff d = α := rfl
        rw [coeff_sub, coeff_C_mul, mul_assoc (C α) X A', coeff_C_mul]
        conv_lhs => arg 2; arg 2; rw [hd1]
        rw [coeff_X_mul, hAd1, hα'_eq]; ring

/-- **Division-Free Iterated Frank Criterion**: a monic complex polynomial `P` is complex Hurwitz
stable if and only if all `P.natDegree` division-free pivots `frankUnnormPivot P k` are positive. -/
theorem isComplexHurwitzStable_iff_forall_frankUnnormPivot {P : ℂ[X]} (hmon : P.Monic) :
    P.IsComplexHurwitzStable ↔ ∀ k < P.natDegree, 0 < frankUnnormPivot P k := by
  rw [isComplexHurwitzStable_iff_forall_frankLeadCoeff hmon]
  suffices hpref : ∀ m ≤ P.natDegree,
      (∀ k < m, 0 < frankLeadCoeff (frankElim^[k] P)) ↔
        (∀ k < m, 0 < frankUnnormPivot P k) from hpref P.natDegree le_rfl
  intro m hm; induction m with
  | zero => simp
  | succ m ih =>
    have hlt_eq : ∀ {f : ℕ → ℝ}, (∀ k < m + 1, 0 < f k) ↔ (∀ k < m, 0 < f k) ∧ 0 < f m := fun {f} ↦
      ⟨fun h ↦ ⟨fun k hk ↦ h k (by omega), h m (Nat.lt_succ_self m)⟩, fun ⟨h1, h2⟩ k hk ↦ by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl; exacts [h1 k hlt, h2]⟩
    rw [hlt_eq, hlt_eq, ih (by omega)]
    refine ⟨fun ⟨hpiv, hlead⟩ ↦ ⟨hpiv, ?_⟩, fun ⟨hpiv, hupiv⟩ ↦ ⟨hpiv, ?_⟩⟩
    · obtain ⟨_, hEdeg, _, ⟨c, hc, hAeq, _⟩, _⟩ :=
        frankUnnormState_invariant hmon (by omega) hpiv
      have hd : P.natDegree - 1 - m = (frankElim^[m] P).natDegree - 1 := by omega
      rwa [frankUnnormPivot_def, hAeq, coeff_C_mul, hd,
        show (frankPolyPair (frankElim^[m] P)).2.coeff ((frankElim^[m] P).natDegree - 1) =
            frankLeadCoeff (frankElim^[m] P) by
          rw [frankLeadCoeff_def, ite_eq_left (by omega)], mul_pos_iff_of_pos_left hc]
    · obtain ⟨_, hEdeg, _, ⟨c, hc, hAeq, _⟩, _⟩ :=
        frankUnnormState_invariant hmon (by omega) hpiv
      have hd : P.natDegree - 1 - m = (frankElim^[m] P).natDegree - 1 := by omega
      have hpos : 0 < c * frankLeadCoeff (frankElim^[m] P) := by
        rwa [frankUnnormPivot_def, hAeq, coeff_C_mul, hd,
          show (frankPolyPair (frankElim^[m] P)).2.coeff ((frankElim^[m] P).natDegree - 1) =
              frankLeadCoeff (frankElim^[m] P) by
            rw [frankLeadCoeff_def, ite_eq_left (by omega)]] at hupiv
      exact pos_of_mul_pos_right hpos hc.le

/-- General nonzero complex polynomial version of the division-free iterated Frank criterion. -/
theorem isComplexHurwitzStable_iff_forall_frankUnnormPivot_of_ne_zero {P : ℂ[X]} (hP : P ≠ 0) :
    P.IsComplexHurwitzStable ↔
      ∀ k < P.natDegree, 0 < frankUnnormPivot (C P.leadingCoeff⁻¹ * P) k := by
  have hinv : P.leadingCoeff⁻¹ ≠ 0 := inv_ne_zero (leadingCoeff_ne_zero.mpr hP)
  have hmon : (C P.leadingCoeff⁻¹ * P).Monic := by
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hP)]
  rw [← isComplexHurwitzStable_C_mul_iff hinv P,
    isComplexHurwitzStable_iff_forall_frankUnnormPivot hmon, natDegree_C_mul hinv]

/-! #### Positive and Sharpness Witnesses -/

/-- Positive witness: `P = X + C (1 + Complex.I)` has positive pivot `frankUnnormPivot P 0 = 1`. -/
theorem frankUnnormPivot_witness_linear :
    frankUnnormPivot (X + C (1 + Complex.I) : ℂ[X]) 0 = 1 := by
  have hdeg : (X + C (1 + Complex.I) : ℂ[X]).natDegree = 1 := by compute_degree!
  rw [frankUnnormPivot_zero, hdeg, Nat.sub_self, coeff_frankPolyPair_snd, hdeg]
  simp

/-- Sharpness witness: `P = X^2 + (1 + 2i) X + (-3 + i)` has `0 < frankLeadCoeff P` yet is not
complex Hurwitz stable (root `1 - i`). -/
theorem not_isComplexHurwitzStable_witness_frankLead_pos_sharpness :
    0 < frankLeadCoeff (X ^ 2 + C (1 + 2 * Complex.I) * X + C (-3 + Complex.I) : ℂ[X]) ∧
      ¬ (X ^ 2 + C (1 + 2 * Complex.I) * X + C (-3 + Complex.I) : ℂ[X]).IsComplexHurwitzStable := by
  set P : ℂ[X] := X ^ 2 + C (1 + 2 * Complex.I) * X + C (-3 + Complex.I)
  have hdeg : P.natDegree = 2 := by
    have hle : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
    have hP2 : P.coeff 2 = 1 := by
      simp only [P, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]; norm_num
    exact le_antisymm hle (le_natDegree_of_ne_zero (by simp [hP2]))
  refine ⟨by rw [frankLeadCoeff_eq_re_coeff (by omega), hdeg]; simp [P], fun hP ↦ ?_⟩
  have hev : P.eval (1 - Complex.I) = 0 := by
    simp only [P, eval_add, eval_pow, eval_X, eval_mul, eval_C]
    ring_nf; simp only [Complex.I_sq]; ring
  have hre := hP.re_neg_of_eval_eq_zero hev; simp only [Complex.sub_re, Complex.one_re,
    Complex.I_re, sub_zero] at hre; linarith

end FrankAlgorithm

end Polynomial
