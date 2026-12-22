/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Dual.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Charpoly
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Degree
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Hom
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Factorisation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.RelativeFrobenius.Supersingular
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
public import TauCeti.AlgebraicGeometry.EllipticCurve.NormalForms
public import PaperLib.NumberTheory.ClassFieldHecke.BurnsideMass
public import PaperLib.NumberTheory.ClassFieldHecke.HurwitzIdentity

/-!
# Supersingular Mass Formulas, Odd-Degree Trace-Zero Structure, and Small-Prime Counts

This module establishes the supersingular inputs required for Schoof's finite-field counting
theorems:
1. `isSupersingular_j_pow_sq`: every supersingular elliptic curve in characteristic `p` satisfies
   `W.j ^ (p ^ 2) = W.j`.
2. `frobeniusTrace_eq_zero_of_isSupersingular_odd` and
   `exists_endomorphism_sq_eq_neg_prime_of_isSupersingular_odd`: for prime `p ≥ 5` and odd
   degree `|F| = p ^ (2k + 1)`, every supersingular curve has Frobenius trace `0` and admits an
   `F`-endomorphism `γ` with `γ * γ = -p • 1` and `p ^ k • γ = π`.
3. `sum_two_div_autCard_ordinary_eq_of_two_or_three`: for `p ∈ {2, 3}`, the ordinary Burnside
   mass equals `ordHurwitzSum p r`.
4. Explicit trace-`0` class counts for `p = 2` (`= 1`) and `p = 3` (`= 2`) over odd-degree finite
   fields.
-/

open WeierstrassCurve TauCeti TauCeti.BurnsideMass TauCeti.Isogeny
open scoped BigOperators

namespace TauCeti.SupersingularMass

/-! ### 1. Supersingular `j`-Invariance and Odd-Degree `p ≥ 5` Structure -/

/-- Two elliptic curves over a field `F` with the same `j`-invariant are either both supersingular
or both ordinary at `p`. -/
public theorem isSupersingular_iff_of_j_eq {F : Type*} [Field F] {p : ℕ}
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic] (hj : W₁.j = W₂.j) :
    W₁.IsSupersingular p ↔ W₂.IsSupersingular p := by
  set Ω := AlgebraicClosure F
  have h1 : (W₁.baseChange Ω).IsElliptic := inferInstanceAs (W₁.map _).IsElliptic
  have h2 : (W₂.baseChange Ω).IsElliptic := inferInstanceAs (W₂.map _).IsElliptic
  have hjΩ : (W₁.baseChange Ω).j = (W₂.baseChange Ω).j := by
    change (W₁.map (algebraMap F Ω)).j = (W₂.map (algebraMap F Ω)).j
    rw [WeierstrassCurve.map_j, WeierstrassCurve.map_j, hj]
  obtain ⟨C, hC⟩ := WeierstrassCurve.exists_variableChange_of_j_eq
    (W₁.baseChange Ω) (W₂.baseChange Ω) hjΩ
  rw [← W₁.isSupersingular_baseChange_iff Ω, ← W₂.isSupersingular_baseChange_iff Ω,
    ← hC]
  exact (WeierstrassCurve.isSupersingular_variableChange_iff
    (C := C) (W := W₁.baseChange Ω)).symm

/-- Every supersingular elliptic curve `W` over a field `K` of prime characteristic `p` satisfies
`W.j ^ (p ^ 2) = W.j`. -/
public theorem isSupersingular_j_pow_sq {K : Type*} [Field K] {p : ℕ} [ExpChar K p]
    (W : WeierstrassCurve K) [W.IsElliptic] (hW : W.IsSupersingular p) :
    W.j ^ (p ^ 2) = W.j := by
  have hp0 : (p : ℤ) ≠ 0 := mod_cast expChar_ne_zero K p
  set φ := mulByIntIsogenyOfNeZero W.toAffine (n := p) hp0
  have hsep : φ.separableDegree = 1 :=
    (isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_eq_one p W).mp hW
  have hdeg : φ.degree = p ^ 2 := by
    simp [φ]
  have hins : φ.inseparableDegree = p ^ 2 := by
    have hmul := φ.separableDegree_mul_inseparableDegree
    rw [hsep, one_mul, hdeg] at hmul
    exact hmul
  obtain ⟨χ, hχ, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p φ hins
  have hχsep := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hins hχ
  have hχdeg : χ.degree = 1 := by
    rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hχ, hsep]
  have hEtw : (W.toAffine.map (iterateFrobenius K p 2)).IsElliptic :=
    inferInstanceAs (W.map (iterateFrobenius K p 2)).IsElliptic
  obtain ⟨C, hC, -⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one χ hχdeg
  have hCE : C • W.map (iterateFrobenius K p 2) = W := hC
  have hj' : (C • W.map (iterateFrobenius K p 2)).j = W.j := by
    congr 1
  rw [WeierstrassCurve.variableChange_j, WeierstrassCurve.map_j] at hj'
  simpa [iterateFrobenius_def] using hj'

/-- Parallelogram law for the degree on `End_F(W)`: `deg(f + g) + deg(f - g) = 2 deg f + 2 deg g`.
-/
private theorem degree_add_add_degree_sub {F : Type*} [Field F] {W : WeierstrassCurve.Affine F}
    [W.IsElliptic] (f g : Hom W W) :
    (f + g).degree + (f - g).degree = 2 * f.degree + 2 * g.degree := by
  have h1 : ((f + g).degree : ℤ) + ((f - g).degree : ℤ) =
      2 * (f.degree : ℤ) + 2 * (g.degree : ℤ) := by
    let Q := Hom.degreeForm W W
    have hadd : Q (f + g) = Q f + Q g + QuadraticMap.polar Q f g :=
      QuadraticMap.map_add Q f g
    have hsub : Q (f - g) = Q f + Q g - QuadraticMap.polar Q f g := by
      rw [sub_eq_add_neg, QuadraticMap.map_add Q, QuadraticMap.map_neg Q,
        QuadraticMap.polar_neg_right, sub_eq_add_neg]
    have hsum : Q (f + g) + Q (f - g) = 2 * Q f + 2 * Q g := by linarith
    simpa only [Q, Hom.degreeForm_apply] using hsum
  exact_mod_cast h1

/-- Over a finite field `F` with `|F| = p ^ (2k + 1)` and prime `p ≥ 5`, every supersingular
elliptic curve `W / F` has Frobenius trace `0`. -/
public theorem frobeniusTrace_eq_zero_of_isSupersingular_odd {F : Type*} [Field F] [Finite F]
    {p k : ℕ} (hp : p.Prime) [ExpChar F p] (hp5 : 5 ≤ p) (hq : Nat.card F = p ^ (2 * k + 1))
    (W : WeierstrassCurve F) [W.IsElliptic] (hW : W.IsSupersingular p) :
    W.frobeniusTrace = 0 := by
  have hpi : IsPurelyInseparable (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange
      W.toAffine.FunctionField :=
    (isSupersingular_iff_isPurelyInseparable_dualFrobeniusIsogeny p W).mp hW
  have hins : (dualFrobeniusIsogeny W.toAffine).inseparableDegree = p ^ (2 * k + 1) := by
    rw [inseparableDegree_eq_degree_of_isPurelyInseparable, degree_dualFrobeniusIsogeny, hq]
  have hle : (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange ≤
      (frobeniusIsogeny W.toAffine).fieldPullback.fieldRange := by
    calc (dualFrobeniusIsogeny W.toAffine).fieldPullback.fieldRange
        ≤ (iterateRelativeFrobeniusIsogeny p W.toAffine (2 * k + 1)).fieldPullback.fieldRange :=
          (fieldRange_le_fieldRange_iterateRelativeFrobeniusIsogeny_iff p _).2 (by rw [hins])
      _ ≤ (frobeniusIsogeny W.toAffine).fieldPullback.fieldRange :=
          (fieldRange_iterateRelativeFrobeniusIsogeny_le_iff p W.toAffine (2 * k + 1)).2
            fun z ↦ AlgHom.mem_fieldRange.2
              ⟨z, by rw [fieldPullback_frobeniusIsogeny_apply, hq]⟩
  obtain ⟨u, hu, -⟩ := (existsUnique_comp_eq_iff_fieldRange_le _ _).2 hle
  have hudeg : u.degree = 1 := by
    have hdeg := congrArg Isogeny.degree hu
    rw [Isogeny.degree_comp, degree_frobeniusIsogeny, degree_dualFrobeniusIsogeny] at hdeg
    exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (hdeg.trans (one_mul _).symm)
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  set U := Hom.ofIsogeny u
  have hUπ : U * π = Hom.ofIsogeny (dualFrobeniusIsogeny W.toAffine) := by
    rw [Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, hu]
  have hsum : (1 + U) * π = W.frobeniusTrace • (1 : Hom W.toAffine W.toAffine) := by
    rw [add_mul, one_mul, hUπ, Hom.one_def]
    exact ofIsogeny_frobeniusIsogeny_add_ofIsogeny_dualFrobeniusIsogeny W.toAffine
  have hdeg_eq : (1 + U).degree * p ^ (2 * k + 1) = W.frobeniusTrace.natAbs ^ 2 := by
    have h := congrArg Hom.degree hsum
    rw [Hom.mul_def, Hom.degree_comp, Hom.degree_ofIsogeny, degree_frobeniusIsogeny, hq,
      Hom.degree_zsmul, Hom.one_def, Hom.degree_id, mul_one] at h
    exact h
  have hle4 : (1 + U).degree ≤ 4 := by
    have hpar := degree_add_add_degree_sub (1 : Hom W.toAffine W.toAffine) U
    have h1deg : (1 : Hom W.toAffine W.toAffine).degree = 1 := by
      rw [Hom.one_def, Hom.degree_id]
    rw [h1deg, Hom.degree_ofIsogeny, hudeg] at hpar
    omega
  have hzero : (1 + U).degree = 0 := by
    by_contra hne
    have hltp : (1 + U).degree < p := by omega
    have hndvd : ¬ p ∣ (1 + U).degree := Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hne) hltp
    have hval := congrArg (fun n : ℕ ↦ n.factorization p) hdeg_eq
    rw [Nat.factorization_mul hne (pow_ne_zero _ hp.ne_zero), add_apply,
      Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add,
      Nat.Prime.factorization_pow hp, Finsupp.single_eq_same,
      Nat.factorization_pow, smul_apply, smul_eq_mul] at hval
    omega
  rw [hzero, zero_mul] at hdeg_eq
  have habs : W.frobeniusTrace.natAbs = 0 := by
    nlinarith [sq_nonneg W.frobeniusTrace.natAbs]
  exact Int.natAbs_eq_zero.mp habs

/-- Over a finite field `F` with `|F| = p ^ (2k + 1)` and prime `p ≥ 5`, every supersingular
elliptic curve `W / F` admits an `F`-endomorphism `γ` with `γ * γ = -p • 1` and
`p ^ k • γ = π`. -/
public theorem exists_endomorphism_sq_eq_neg_prime_of_isSupersingular_odd {F : Type*} [Field F]
    [Finite F] {p k : ℕ} (hp : p.Prime) [ExpChar F p] (hp5 : 5 ≤ p)
    (hq : Nat.card F = p ^ (2 * k + 1)) (W : WeierstrassCurve F) [W.IsElliptic]
    (hW : W.IsSupersingular p) :
    ∃ γ : Hom W.toAffine W.toAffine,
      γ * γ = -(p : ℤ) • (1 : Hom W.toAffine W.toAffine) ∧
      ((p ^ k : ℕ) : ℤ) • γ = Hom.ofIsogeny (frobeniusIsogeny W.toAffine) := by
  have htr : W.frobeniusTrace = 0 :=
    frobeniusTrace_eq_zero_of_isSupersingular_odd hp hp5 hq W hW
  set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
  have hπ2 : π * π = -((p ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
    have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
    rw [htr, zero_zsmul, zero_sub, hq, ← Hom.mul_def, ← Hom.one_def, ← natCast_zsmul,
      ← neg_smul] at h
    exact h
  have hpk0 : ((p ^ k : ℕ) : ℤ) ≠ 0 := by positivity
  set μ := mulByIntIsogenyOfNeZero W.toAffine hpk0
  have hμsep : μ.separableDegree = 1 := by
    rcases eq_or_ne k 0 with rfl | hk
    · have hμ1 : μ = Isogeny.id W.toAffine := by
        simp [μ]
      rw [hμ1, separableDegree_id]
    · have hμpow : μ = mulByIntIsogenyOfNeZero W.toAffine
          (pow_ne_zero k (mod_cast expChar_ne_zero F p : (p : ℤ) ≠ 0)) :=
        (mulByIntIsogeny_inj W.toAffine _ _).2 (by simp)
      rw [hμpow]
      exact (isSupersingular_iff_separableDegree_mulByIntIsogenyOfNeZero_pow_eq_one p W hk).mp hW
  have hμdeg : μ.degree = p ^ (2 * k) := by
    simp only [μ, degree_mulByIntIsogenyOfNeZero, Int.natAbs_natCast, ← pow_mul, mul_comm k 2]
  have hμins : μ.inseparableDegree = p ^ (2 * k) := by
    have h := μ.separableDegree_mul_inseparableDegree
    rw [hμsep, one_mul, hμdeg] at h
    exact h
  obtain ⟨v, hv, -⟩ := existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq p μ hμins
  have hvsep := isSeparable_of_comp_iterateRelativeFrobeniusIsogeny_eq hμins hv
  have hvdeg : v.degree = 1 := by
    rw [degree_eq_separableDegree_of_comp_iterateRelativeFrobeniusIsogeny_eq hv, hμsep]
  have hEtw : (W.toAffine.map (iterateFrobenius F p (2 * k))).IsElliptic :=
    inferInstanceAs (W.map (iterateFrobenius F p (2 * k))).IsElliptic
  obtain ⟨C, hC, hvC⟩ := exists_variableChangeIsogeny_eq_of_degree_eq_one v hvdeg
  let vInv : Isogeny W.toAffine (W.toAffine.map (iterateFrobenius F p (2 * k))) :=
    variableChangeIsogeny C⁻¹ (by conv_lhs => rw [← hC]; exact inv_smul_smul C _)
  have hvInv_comp : vInv.comp v = Isogeny.id (W.toAffine.map (iterateFrobenius F p (2 * k))) := by
    rw [← hvC]
    exact variableChangeIsogeny_inv_comp C hC _
  have hdvd : p ^ (2 * k) ∣ (frobeniusIsogeny W.toAffine).inseparableDegree := by
    rw [inseparableDegree_frobeniusIsogeny, hq]
    exact pow_dvd_pow p (by omega)
  obtain ⟨f', hf', -⟩ :=
    (existsUnique_comp_iterateRelativeFrobeniusIsogeny_eq_iff p
      (frobeniusIsogeny W.toAffine)).2 hdvd
  let g : Isogeny W.toAffine W.toAffine := f'.comp vInv
  have hgμ : g.comp μ = frobeniusIsogeny W.toAffine := by
    rw [← hv, ← Isogeny.comp_assoc, show g.comp v = f' from by
      rw [Isogeny.comp_assoc, hvInv_comp, Isogeny.comp_id], hf']
  have hsmul : ((p ^ k : ℕ) : ℤ) • Hom.ofIsogeny g = π := by
    have h := congrArg Hom.ofIsogeny hgμ
    rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def] at h
    have hμhom : Hom.ofIsogeny μ =
        ((p ^ k : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
      simp only [μ, mulByIntIsogenyOfNeZero, ofIsogeny_mulByIntIsogeny, Hom.one_def]
    rw [hμhom, mul_smul_comm, mul_one] at h
    exact h
  refine ⟨Hom.ofIsogeny g, ?_, hsmul⟩
  have hsq : ((p ^ (2 * k) : ℕ) : ℤ) • (Hom.ofIsogeny g * Hom.ofIsogeny g) =
      ((p ^ (2 * k) : ℕ) : ℤ) • (-(p : ℤ) • (1 : Hom W.toAffine W.toAffine)) := by
    calc ((p ^ (2 * k) : ℕ) : ℤ) • (Hom.ofIsogeny g * Hom.ofIsogeny g)
        = (((p ^ k : ℕ) : ℤ) • Hom.ofIsogeny g) *
            (((p ^ k : ℕ) : ℤ) • Hom.ofIsogeny g) := by
          rw [smul_mul_smul_comm]
          congr 1
          push_cast
          rw [← pow_add, two_mul]
      _ = π * π := by rw [hsmul]
      _ = -((p ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := hπ2
      _ = ((p ^ (2 * k) : ℕ) : ℤ) • (-(p : ℤ) • (1 : Hom W.toAffine W.toAffine)) := by
          rw [smul_smul]
          congr 1
          push_cast
          rw [pow_succ]
          ring
  have hp2k0 : ((p ^ (2 * k) : ℕ) : ℤ) ≠ 0 := by positivity
  exact smul_right_injective (Hom W.toAffine W.toAffine) hp2k0 hsq

/-! ### 2. Ordinary Burnside Mass for `p = 2` and `p = 3` -/

/-- For `p ∈ {2, 3}` and any `r ≥ 1`, the ordinary Burnside mass over a finite field `F` with
`|F| = p ^ r` equals `ordHurwitzSum p r`. -/
public theorem sum_two_div_autCard_ordinary_eq_of_two_or_three {F : Type*} [Field F] [Fintype F]
    [Fintype (IsoClass F)] {p r : ℕ}
    [DecidablePred fun c : IsoClass F ↦ c.IsSupersingular p]
    (hp : p.Prime) [CharP F p] (hp23 : p = 2 ∨ p = 3) (hr : 1 ≤ r)
    (hq : Fintype.card F = p ^ r) :
    ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
      (2 : ℚ) / (c.autCard : ℚ) = ordHurwitzSum p r := by
  classical
  have hss_iff : ∀ c : IsoClass F, c.IsSupersingular p ↔ c.j = 0 := fun c ↦ by
    refine Quotient.inductionOn c fun E ↦ ?_
    have := E.property
    rw [IsoClass.isSupersingular_mk, IsoClass.j_mk]
    rcases hp23 with rfl | rfl
    · exact isSupersingular_iff_j_eq_zero_of_char_two
    · exact isSupersingular_iff_j_eq_zero_of_char_three
  have hsplit :
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ ¬ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ)) +
      (∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ)) =
      ∑ c : IsoClass F, (2 : ℚ) / (c.autCard : ℚ) := by
    rw [add_comm]
    exact Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c : IsoClass F ↦ c.IsSupersingular p) (fun c ↦ (2 : ℚ) / (c.autCard : ℚ))
  have hss :
      ∑ c ∈ (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p),
        (2 : ℚ) / (c.autCard : ℚ) = 2 := by
    rw [show (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.IsSupersingular p) =
        (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.j = 0) by
      ext c; simp [hss_iff c]]
    exact sum_two_div_autCard_j_eq (0 : F)
  have htot : ∑ c : IsoClass F, (2 : ℚ) / (c.autCard : ℚ) = 2 * (p : ℚ) ^ r := by
    rw [sum_two_div_autCard_eq, hq]; push_cast; rfl
  have hord : 2 * (p : ℚ) ^ r - ordHurwitzSum p r = 2 := by
    have hp3 : p ≤ 3 := by omega
    rcases Nat.even_or_odd r with heven | hodd
    · have h := two_mul_pow_sub_ordHurwitzSum_eq_of_even hp heven (by omega)
      simp only [show ¬ 5 ≤ p by omega, ↓reduceIte] at h
      simpa using h
    · have h := two_mul_pow_sub_ordHurwitzSum_eq_of_odd hp hodd
      simp only [hp3, ↓reduceIte] at h
      simpa using h
  linarith

/-! ### 3. Explicit Odd-Degree Trace-Zero Counts for `p = 2` and `p = 3` -/

section SmallPrimeTraceZero

/-- Over a finite field `F` with `|F| = 2 ^ (2k + 1)`, the cubing map `x ↦ x ^ 3` is bijective. -/
private lemma bijective_cube_of_card_two_pow_odd {F : Type*} [Field F] [Fintype F]
    {k : ℕ} (hq : Fintype.card F = 2 ^ (2 * k + 1)) :
    Function.Bijective (fun x : F ↦ x ^ 3) := by
  refine (Finite.injective_iff_bijective (f := fun x : F ↦ x ^ 3)).mp fun x y hxy ↦ ?_
  dsimp only at hxy
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    clear hq
    induction k with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hcop : Nat.Coprime 3 (Fintype.card F - 1) := by
    rw [hq]
    have hpos : 1 ≤ 2 ^ (2 * k + 1) := Nat.one_le_pow _ 2 (by decide)
    have hmod1 : (2 ^ (2 * k + 1) - 1) % 3 = 1 := by omega
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_three]
    omega
  by_cases hx0 : x = 0
  · subst hx0
    exact (by simpa using hxy.symm : y = 0).symm
  · have hy0 : y ≠ 0 := fun h ↦ hx0 (by simpa [h] using hxy)
    have hq1 : 1 < Fintype.card F - 1 ∨ Fintype.card F = 2 := by
      rw [hq]
      cases k with
      | zero => right; norm_num
      | succ n =>
        left
        have : 8 ≤ 2 ^ (2 * (n + 1) + 1) := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ 2 ^ (2 * (n + 1) + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rcases hq1 with hgt1 | hq2
    · set n := Fintype.card F - 1
      have : NeZero n := ⟨by omega⟩
      let u : (ZMod n)ˣ := ZMod.unitOfCoprime 3 hcop
      let m : ℕ := (u⁻¹ : ZMod n).val
      have hm : (3 * m) % n = 1 := by
        have h1 : ((3 * m : ℕ) : ZMod n) = 1 := by
          push_cast
          have hval : ((m : ℕ) : ZMod n) = (u⁻¹ : ZMod n) := ZMod.natCast_zmod_val _
          rw [hval]
          change (u : ZMod n) * (u⁻¹ : ZMod n) = 1
          exact Units.mul_inv u
        have h2 := congrArg ZMod.val h1
        have hone : ZMod.val (1 : ZMod n) = 1 := by
          rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt hgt1]
        rw [ZMod.val_natCast, hone] at h2
        exact h2
      have hpow : ∀ z : F, z ≠ 0 → (z ^ 3) ^ m = z := fun z hz ↦ by
        rw [← pow_mul]
        have hdiv := (Nat.div_add_mod (3 * m) n).symm
        rw [hm] at hdiv
        rw [hdiv, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one z hz, one_pow,
          one_mul, pow_one]
      rw [← hpow x hx0, ← hpow y hy0, hxy]
    · have h1 : ∀ z : F, z ≠ 0 → z = 1 := fun z hz ↦ by
        have := FiniteField.pow_card_sub_one_eq_one z hz
        rw [hq2] at this; simpa using this
      rw [h1 x hx0, h1 y hy0]

/-- Card of kernel times card of range equals domain cardinality for a finite additive hom. -/
private lemma card_ker_mul_card_range_addHom {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    [Fintype A] (φ : A →+ B) [Fintype φ.ker] [Fintype φ.range] :
    Fintype.card φ.ker * Fintype.card φ.range = Fintype.card A := by
  classical
  have heq : Fintype.card φ.range = Fintype.card (A ⧸ φ.ker) :=
    Fintype.card_congr (QuotientAddGroup.quotientKerEquivRange φ).toEquiv.symm
  rw [heq, mul_comm, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
    ← Nat.card_eq_fintype_card]
  exact (AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup φ.ker).symm

/-- Over a finite field `F` with `|F| = 2 ^ (2k + 1)`, there is exactly **one** `F`-isomorphism
class of elliptic curves with Frobenius trace `0`. -/
public theorem card_frobeniusTrace_zero_of_char_two_odd {F : Type*} [Field F] [Fintype F]
    [Fintype (IsoClass F)] {k : ℕ} [CharP F 2] (hq : Fintype.card F = 2 ^ (2 * k + 1)) :
    ((Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0)).card = 1 := by
  classical
  have h2F : (2 : F) = 0 := CharP.cast_eq_zero F 2
  have hadd_self : ∀ a : F, a + a = 0 := fun a ↦ by
    have : a + a = (2 : F) * a := by ring
    rw [this, h2F, zero_mul]
  have hneg_eq : ∀ a : F, -a = a := fun a ↦ by
    rw [← add_zero (-a), ← hadd_self a, ← add_assoc, neg_add_cancel, zero_add]
  have hcb := bijective_cube_of_card_two_pow_odd hq
  -- The candidate curves `⟨0, 0, 1, a₄, a₆⟩` are all elliptic in characteristic `2`.
  have hEll001 : ∀ a₄ a₆ : F, (⟨0, 0, 1, a₄, a₆⟩ : WeierstrassCurve F).IsElliptic :=
    fun a₄ a₆ ↦ by
      rw [WeierstrassCurve.isElliptic_iff]
      have hΔ : (⟨0, 0, 1, a₄, a₆⟩ : WeierstrassCurve F).Δ = 1 := by
        simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
          WeierstrassCurve.b₆, WeierstrassCurve.b₈]
        linear_combination (-14 - 108 * a₆ - 216 * a₆ ^ 2 - 32 * a₄ ^ 3) * h2F
      rw [hΔ]; exact isUnit_one
  let E₀ : EllipticCurveF F := ⟨⟨0, 0, 1, 0, 0⟩, hEll001 0 0⟩
  -- `E₀` has Frobenius trace `0`.
  have hE₀_tr : E₀.val.frobeniusTrace = 0 := by
    rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have hcard : Fintype.card {P : F × F // E₀.val.toAffine.Equation P.1 P.2} =
        Fintype.card F := by
      let e := Equiv.ofBijective _ hcb
      refine Fintype.card_congr
        { toFun := fun P ↦ P.val.2
          invFun := fun y ↦ ⟨⟨e.symm (y ^ 2 + y), y⟩, by
            rw [WeierstrassCurve.Affine.equation_iff]
            have hsymm : (e.symm (y ^ 2 + y)) ^ 3 = y ^ 2 + y := e.apply_symm_apply _
            simp only [E₀]; linear_combination -hsymm⟩
          left_inv := fun ⟨⟨x, y⟩, h⟩ ↦ by
            rw [WeierstrassCurve.Affine.equation_iff] at h
            have hcub : x ^ 3 = y ^ 2 + y := by
              simp only [E₀] at h; linear_combination -h
            apply Subtype.ext; apply Prod.ext
            · exact e.injective (by simpa [e] using hcub.symm)
            · rfl
          right_inv := fun y ↦ rfl }
    rw [hcard]; push_cast; ring
  -- `⟨0, 0, 1, 1, b⟩` has nonzero Frobenius trace via `σ = ⟨1, 1, 1, 0⟩` with `σ² = -1`.
  have hE12_tr_ne : ∀ b : F,
      (⟨0, 0, 1, 1, b⟩ : WeierstrassCurve F).frobeniusTrace ≠ 0 := by
    intro b htr
    let W : WeierstrassCurve F := ⟨0, 0, 1, 1, b⟩
    have hEllW : W.IsElliptic := hEll001 1 b
    let C : VariableChange F := ⟨1, 1, 1, 0⟩
    have hCW : C • W = W := by
      ext
      · simp [C, W, variableChange_a₁, h2F]
      · simp [C, W, variableChange_a₂]; linear_combination h2F
      · simp [C, W, variableChange_a₃]
      · simp [C, W, variableChange_a₄]; linear_combination h2F
      · simp [C, W, variableChange_a₆]; linear_combination h2F
    let σI : Isogeny W.toAffine W.toAffine := variableChangeIsogeny C hCW
    let σ : Hom W.toAffine W.toAffine := Hom.ofIsogeny σI
    have hC2 : C * C = W.negVariableChange := by
      have hnegu : (-1 : Fˣ) = 1 := Units.ext (by simp [hneg_eq])
      ext
      · simp [C, VariableChange.mul_def, hnegu]
      · simp [C, VariableChange.mul_def, hadd_self]
      · simp [C, W, VariableChange.mul_def, hadd_self]
      · simp [C, W, VariableChange.mul_def, hneg_eq]
    have hCW_neg : W.negVariableChange • W.toAffine = W.toAffine := by
      rw [← hC2, mul_smul, hCW, hCW]
    have hσ2 : σ * σ = -1 := by
      rw [Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny]
      have hcomp : σI.comp σI = variableChangeIsogeny W.negVariableChange hCW_neg := by
        have h := (variableChangeIsogeny_comp C C hCW hCW).symm
        simp [σI, hC2]
      rw [hcomp, variableChangeIsogeny_negVariableChange]
      have hneg : negIsogeny W.toAffine = (negIsogeny W.toAffine).comp (Isogeny.id W.toAffine) :=
        (Isogeny.comp_id _).symm
      rw [hneg, ← Hom.neg_ofIsogeny, ← Hom.id_def, ← Hom.one_def]
    set π := Hom.ofIsogeny (frobeniusIsogeny W.toAffine)
    have hcomm : π * σ = σ * π := by
      rw [Hom.mul_def, Hom.mul_def, Hom.ofIsogeny_comp_ofIsogeny, Hom.ofIsogeny_comp_ofIsogeny,
        frobeniusIsogeny_comp]
    have hπ2 : π * π = -((2 ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
      have h := ofIsogeny_frobeniusIsogeny_comp_ofIsogeny_frobeniusIsogeny W.toAffine
      rw [htr, zero_zsmul, zero_sub, Nat.card_eq_fintype_card, hq, ← Hom.mul_def, ← Hom.one_def,
        ← natCast_zsmul, ← neg_smul] at h
      exact h
    set x := π * σ
    have hxdeg : x.degree = 2 ^ (2 * k + 1) := by
      change (π * σ).degree = 2 ^ (2 * k + 1)
      rw [Hom.mul_def, Hom.degree_comp, Hom.degree_ofIsogeny, Hom.degree_ofIsogeny,
        degree_frobeniusIsogeny, degree_variableChangeIsogeny, Nat.card_eq_fintype_card, hq,
        mul_one]
    have hx2 : x * x = ((2 ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
      calc x * x = π * (σ * π) * σ := by simp only [x, mul_assoc]
        _ = (π * π) * (σ * σ) := by rw [← hcomm]; simp only [x, mul_assoc]
        _ = (-((2 ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine)) * (-1) := by
            rw [hπ2, hσ2]
        _ = ((2 ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) := by
            simp only [neg_smul, mul_neg, mul_one, neg_neg]
    set a : ℤ := QuadraticMap.polar (fun h : Hom W.toAffine W.toAffine ↦ (h.degree : ℤ)) x 1
    have hchar : x * x = a • x - (x.degree : ℤ) • (1 : Hom W.toAffine W.toAffine) :=
      Hom.mul_self_eq_polar_smul_sub_degree x
    have hax : a • x = ((2 * 2 ^ (2 * k + 1) : ℕ) : ℤ) •
        (1 : Hom W.toAffine W.toAffine) := by
      rw [hx2, hxdeg] at hchar
      have hsub : a • x = ((2 ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) +
          ((2 ^ (2 * k + 1) : ℕ) : ℤ) • (1 : Hom W.toAffine W.toAffine) :=
        eq_add_of_sub_eq hchar.symm
      rw [hsub, ← add_smul]
      congr 1; push_cast; ring
    have hdeg_eq := congrArg Hom.degree hax
    rw [Hom.degree_zsmul, hxdeg, Hom.degree_zsmul, Hom.one_def, Hom.degree_id, mul_one,
      Int.natAbs_natCast] at hdeg_eq
    have ha2 : a.natAbs ^ 2 = 2 ^ (2 * k + 3) := by
      have hqpos : 0 < 2 ^ (2 * k + 1) := by positivity
      have h1 : a.natAbs ^ 2 * 2 ^ (2 * k + 1) = 2 ^ (2 * k + 3) * 2 ^ (2 * k + 1) := by
        calc a.natAbs ^ 2 * 2 ^ (2 * k + 1) = (2 * 2 ^ (2 * k + 1)) ^ 2 := hdeg_eq
          _ = 2 ^ (2 * k + 3) * 2 ^ (2 * k + 1) := by ring
      exact Nat.eq_of_mul_eq_mul_right hqpos h1
    have hval := congrArg (fun n : ℕ ↦ n.factorization 2) ha2
    rw [Nat.factorization_pow, smul_apply, smul_eq_mul,
      Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same] at hval
    omega
  -- Show that `1 ∉ Im(t ↦ t² + t)` and `Im(t ↦ t² + t)` has index `2`.
  have h1_not_im : ∀ t : F, t ^ 2 + t ≠ 1 := by
    intro t ht
    have ht4 : t ^ 4 = t := by
      have ht2 : t ^ 2 = t + 1 := by linear_combination ht - hadd_self t
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (t + 1) ^ 2 := by rw [ht2]
        _ = t ^ 2 + 1 := by linear_combination t * h2F
        _ = t := by rw [ht2]; linear_combination hadd_self (1 : F)
    have htpow : t ^ (2 ^ (2 * k)) = t := by
      clear hq hcb hE₀_tr hE12_tr_ne
      induction k with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_mul, ih,
          show (2 : ℕ) ^ 2 = 4 from rfl, ht4]
    have hcard_t : t ^ (2 ^ (2 * k + 1)) = t := by
      rw [← hq]; exact FiniteField.pow_card t
    rw [pow_succ, pow_mul, htpow] at hcard_t
    have h10 : (1 : F) = 0 := by linear_combination -ht + hcard_t + hadd_self t
    exact one_ne_zero h10
  have hAS : ∀ x : F, (∃ t : F, t ^ 2 + t = x) ∨ (∃ t : F, t ^ 2 + t = x + 1) := by
    let φ : F →+ F :=
      { toFun := fun t ↦ t ^ 2 + t
        map_zero' := by simp
        map_add' := fun a b ↦ by linear_combination a * b * h2F }
    have hker : ∀ t : F, φ t = 0 ↔ t = 0 ∨ t = 1 := fun t ↦ by
      change t ^ 2 + t = 0 ↔ _
      have : t ^ 2 + t = t * (t - 1) := by linear_combination t * h2F
      rw [this, mul_eq_zero, sub_eq_zero]
    have hcard_ker : Fintype.card (φ.ker) = 2 := by
      have hset : (Finset.univ.filter (fun t : F ↦ φ t = 0)) = {0, 1} := by
        ext t; simp [hker]
      rw [show Fintype.card φ.ker = (Finset.univ.filter (fun t : F ↦ φ t = 0)).card from
        Fintype.card_subtype _, hset, Finset.card_pair zero_ne_one]
    have hcard_rg : Fintype.card φ.range * 2 = Fintype.card F := by
      rw [← hcard_ker, mul_comm]
      exact card_ker_mul_card_range_addHom φ
    let S₁ : Finset F := Finset.univ.filter (fun y : F ↦ y ∈ φ.range)
    let S₂ : Finset F := S₁.image (· + 1)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_image] at hy2
      obtain ⟨z, hz1, rfl⟩ := hy2
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and,
        AddMonoidHom.mem_range] at hy1 hz1
      obtain ⟨t₁, ht₁⟩ := hy1
      obtain ⟨t₂, ht₂⟩ := hz1
      have hsum : φ (t₁ + t₂) = 1 := by
        rw [map_add, ht₁, ht₂]
        linear_combination hadd_self z
      exact h1_not_im (t₁ + t₂) hsum
    have hcard_union : (S₁ ∪ S₂).card = Fintype.card F := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S₁ (add_left_injective 1), ← mul_two]
      have hS1 : S₁.card = Fintype.card φ.range := by
        simp [S₁, Fintype.card_subtype]
      rw [hS1, hcard_rg]
    have huniv : S₁ ∪ S₂ = Finset.univ := Finset.eq_univ_of_card _ hcard_union
    intro x
    have hx : x ∈ S₁ ∪ S₂ := huniv ▸ Finset.mem_univ x
    rcases Finset.mem_union.mp hx with h1 | h2
    · left
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_range] at h1
      exact h1
    · right
      rw [Finset.mem_image] at h2
      obtain ⟨z, hz, rfl⟩ := h2
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_range] at hz
      obtain ⟨t, ht⟩ := hz
      change t ^ 2 + t = z at ht
      exact ⟨t, by rw [ht]; linear_combination -hadd_self (1 : F)⟩
  have hAS4 : ∀ x : F, (∃ s : F, s ^ 4 + s = x) ∨ (∃ s : F, s ^ 4 + s = x + 1) := by
    let ψ : F →+ F :=
      { toFun := fun s ↦ s ^ 4 + s
        map_zero' := by simp
        map_add' := fun a b ↦ by
          have h4 : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
            have h2 : (a + b) ^ 2 = a ^ 2 + b ^ 2 := by linear_combination a * b * h2F
            calc (a + b) ^ 4 = ((a + b) ^ 2) ^ 2 := by ring
              _ = (a ^ 2 + b ^ 2) ^ 2 := by rw [h2]
              _ = a ^ 4 + b ^ 4 := by linear_combination a ^ 2 * b ^ 2 * h2F
          linear_combination h4 }
    have hker : ∀ s : F, ψ s = 0 ↔ s = 0 ∨ s = 1 := fun s ↦ by
      constructor
      · intro hs
        have hs4 : s ^ 4 = s := by
          change s ^ 4 + s = 0 at hs; linear_combination hs - hadd_self s
        have hspow : s ^ (2 ^ (2 * k)) = s := by
          clear hq hcb hE₀_tr hE12_tr_ne h1_not_im hAS
          induction k with
          | zero => simp
          | succ n ih =>
            rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add, pow_mul, ih,
              show (2 : ℕ) ^ 2 = 4 from rfl, hs4]
        have hcard_s : s ^ (2 ^ (2 * k + 1)) = s := by
          rw [← hq]; exact FiniteField.pow_card s
        rw [pow_succ, pow_mul, hspow] at hcard_s
        have hfac : s * (s - 1) = 0 := by linear_combination hcard_s
        rcases mul_eq_zero.mp hfac with h0 | h1
        · left; exact h0
        · right; exact sub_eq_zero.mp h1
      · rintro (rfl | rfl)
        · simp [ψ]
        · change (1 : F) ^ 4 + 1 = 0; simpa using hadd_self (1 : F)
    have h1_not : ∀ s : F, ψ s ≠ 1 := fun s hs ↦ by
      have : (s ^ 2 + s) ^ 2 + (s ^ 2 + s) = 1 := by
        have h2 : (s ^ 2 + s) ^ 2 = s ^ 4 + s ^ 2 := by linear_combination s ^ 3 * h2F
        change s ^ 4 + s = 1 at hs
        linear_combination h2 + hs + s ^ 2 * h2F
      exact h1_not_im (s ^ 2 + s) this
    have hcard_ker : Fintype.card (ψ.ker) = 2 := by
      have hset : (Finset.univ.filter (fun s : F ↦ ψ s = 0)) = {0, 1} := by
        ext s; simp [hker]
      rw [show Fintype.card ψ.ker = (Finset.univ.filter (fun s : F ↦ ψ s = 0)).card from
        Fintype.card_subtype _, hset, Finset.card_pair zero_ne_one]
    have hcard_rg : Fintype.card ψ.range * 2 = Fintype.card F := by
      rw [← hcard_ker, mul_comm]; exact card_ker_mul_card_range_addHom ψ
    let S₁ : Finset F := Finset.univ.filter (fun y : F ↦ y ∈ ψ.range)
    let S₂ : Finset F := S₁.image (· + 1)
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rw [Finset.mem_image] at hy2
      obtain ⟨z, hz1, rfl⟩ := hy2
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and,
        AddMonoidHom.mem_range] at hy1 hz1
      obtain ⟨s₁, hs₁⟩ := hy1
      obtain ⟨s₂, hs₂⟩ := hz1
      exact h1_not (s₁ + s₂) (by rw [map_add, hs₁, hs₂]; linear_combination hadd_self z)
    have huniv : S₁ ∪ S₂ = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective S₁ (add_left_injective 1), ← mul_two,
        show S₁.card = Fintype.card ψ.range by simp [S₁, Fintype.card_subtype], hcard_rg]
    intro x
    rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ x) with h1 | h2
    · left
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_range] at h1
      exact h1
    · right
      rw [Finset.mem_image] at h2
      obtain ⟨z, hz, rfl⟩ := h2
      simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, AddMonoidHom.mem_range] at hz
      obtain ⟨s, hs⟩ := hz
      change s ^ 4 + s = z at hs
      exact ⟨s, by rw [hs]; linear_combination -hadd_self (1 : F)⟩
  -- Every trace-0 class equals `⟦E₀⟧`.
  let c₀ : IsoClass F := Quotient.mk (isoSetoid (F := F)) E₀
  have hset : (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0) =
      {c₀} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine Quotient.inductionOn c fun E ↦ ?_
    have hEllE := E.property
    rw [IsoClass.frobeniusTrace_mk]
    constructor
    · intro htr
      have hss : E.val.IsSupersingular 2 := by
        rw [isSupersingular_iff_dvd_frobeniusTrace, htr]; exact dvd_zero 2
      have hj : E.val.j = 0 := isSupersingular_iff_j_eq_zero_of_char_two.mp hss
      have hc4 : E.val.c₄ = 0 := by
        rw [WeierstrassCurve.j, mul_eq_zero] at hj
        exact eq_zero_of_pow_eq_zero (hj.resolve_left (Units.ne_zero _))
      have ha₁ : E.val.a₁ = 0 := by
        have h : E.val.c₄ = E.val.a₁ ^ 4 := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄]
          linear_combination (4 * E.val.a₁ ^ 2 * E.val.a₂ + 8 * E.val.a₂ ^ 2 - 24 * E.val.a₄ -
            12 * E.val.a₁ * E.val.a₃) * h2F
        rw [h] at hc4
        exact eq_zero_of_pow_eq_zero hc4
      have ha₃ : E.val.a₃ ≠ 0 := by
        intro h0
        have hΔ0 : E.val.Δ = 0 := by
          simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈, ha₁, h0]
          linear_combination (-8 * E.val.a₂ ^ 2 * (4 * E.val.a₂ * E.val.a₆ - E.val.a₄ ^ 2) -
            32 * E.val.a₄ ^ 3 - 216 * E.val.a₆ ^ 2 + 144 * E.val.a₂ * E.val.a₄ * E.val.a₆) * h2F
        exact hEllE.isUnit.ne_zero hΔ0
      -- Step 1: scale `a₃` to `1` via `u ^ 3 = a₃`.
      obtain ⟨u0, hu0⟩ := hcb.2 E.val.a₃
      have hu0_ne : u0 ≠ 0 := fun h ↦ ha₃ (by simpa [h] using hu0.symm)
      let C₁ : VariableChange F := ⟨Units.mk0 u0 hu0_ne, 0, 0, 0⟩
      let W₁ := C₁ • E.val
      have hW₁a₁ : W₁.a₁ = 0 := by simp [W₁, C₁, variableChange_a₁, ha₁]
      have hW₁a₃ : W₁.a₃ = 1 := by
        simp only [W₁, C₁, variableChange_a₃, ha₁, add_zero, mul_zero]
        change (u0⁻¹) ^ 3 * E.val.a₃ = 1
        rw [← hu0, ← mul_pow, inv_mul_cancel₀ hu0_ne, one_pow]
      -- Step 2: kill `a₂` via `C₂ = ⟨1, W₁.a₂, 0, 0⟩`.
      let C₂ : VariableChange F := ⟨1, W₁.a₂, 0, 0⟩
      let W₂ := C₂ • W₁
      have hW₂a₁ : W₂.a₁ = 0 := by simp [W₂, C₂, variableChange_a₁, hW₁a₁]
      have hW₂a₂ : W₂.a₂ = 0 := by
        simp only [W₂, C₂, variableChange_a₂, hW₁a₁, Units.val_one, inv_one]
        linear_combination 2 * W₁.a₂ * h2F
      have hW₂a₃ : W₂.a₃ = 1 := by
        simp [W₂, C₂, variableChange_a₃, hW₁a₁, hW₁a₃]
      -- Step 3: reduce `a₄` to `0` or `1` via `C₃ = ⟨1, s^2, s, 0⟩`.
      have hred_s : ∃ s : F, W₂.a₄ + s ^ 4 + s = 0 ∨ W₂.a₄ + s ^ 4 + s = 1 := by
        rcases hAS4 W₂.a₄ with ⟨s, hs⟩ | ⟨s, hs⟩
        · exact ⟨s, Or.inl (by linear_combination hs + hadd_self W₂.a₄)⟩
        · exact ⟨s, Or.inr (by linear_combination hs + hadd_self W₂.a₄)⟩
      obtain ⟨s, hs⟩ := hred_s
      let C₃ : VariableChange F := ⟨1, s ^ 2, s, 0⟩
      let W₃ := C₃ • W₂
      have hW₃a₁ : W₃.a₁ = 0 := by
        simp only [W₃, C₃, variableChange_a₁, hW₂a₁, Units.val_one, inv_one]
        linear_combination s * h2F
      have hW₃a₂ : W₃.a₂ = 0 := by
        simp only [W₃, C₃, variableChange_a₂, hW₂a₁, hW₂a₂, Units.val_one, inv_one]
        linear_combination s ^ 2 * h2F
      have hW₃a₃ : W₃.a₃ = 1 := by
        simp [W₃, C₃, variableChange_a₃, hW₂a₁, hW₂a₃]
      have hW₃a₄ : W₃.a₄ = 0 ∨ W₃.a₄ = 1 := by
        have h : W₃.a₄ = W₂.a₄ + s ^ 4 + s := by
          simp only [W₃, C₃, variableChange_a₄, hW₂a₁, hW₂a₂, hW₂a₃,
            Units.val_one, inv_one]
          linear_combination (s ^ 4 - s) * h2F
        rw [h]; exact hs
      -- Step 4: reduce `a₆` to `0` or `1` via `C₄ = ⟨1, 0, 0, t⟩`.
      have hred_t : ∃ t : F, W₃.a₆ - t - t ^ 2 = 0 ∨ W₃.a₆ - t - t ^ 2 = 1 := by
        rcases hAS W₃.a₆ with ⟨t, ht⟩ | ⟨t, ht⟩
        · exact ⟨t, Or.inl (by linear_combination -ht)⟩
        · exact ⟨t, Or.inr (by linear_combination -ht - hadd_self (1 : F))⟩
      obtain ⟨t, ht⟩ := hred_t
      let C₄ : VariableChange F := ⟨1, 0, 0, t⟩
      let W₄ := C₄ • W₃
      have hW₄_eq : W₄ = ⟨0, 0, 1, W₃.a₄, W₃.a₆ - t - t ^ 2⟩ := by
        ext
        · simp [W₄, C₄, variableChange_a₁, hW₃a₁]
        · simp [W₄, C₄, variableChange_a₂, hW₃a₁, hW₃a₂]
        · simp [W₄, C₄, variableChange_a₃, hW₃a₁, hW₃a₃, h2F]
        · simp [W₄, C₄, variableChange_a₄, hW₃a₁, hW₃a₂, hW₃a₃]
        · simp only [W₄, C₄, variableChange_a₆, hW₃a₃, Units.val_one, inv_one]
          ring
      have hiso4 : (C₄ * C₃ * C₂ * C₁) • E.val = W₄ := by
        simp only [mul_smul, W₄, W₃, W₂, W₁]
      have htr4 : W₄.frobeniusTrace = 0 := by
        rw [← hiso4, WeierstrassCurve.variableChange_frobeniusTrace, htr]
      rcases hW₃a₄ with h40 | h41
      · rcases ht with h60 | h61
        · rw [h40, h60] at hW₄_eq
          exact Quotient.sound (s := isoSetoid (F := F))
            ⟨C₄ * C₃ * C₂ * C₁, hiso4.trans hW₄_eq⟩
        · rw [h40, h61] at hW₄_eq
          let C₅ : VariableChange F := ⟨1, 1, 1, 0⟩
          have hC₅ : C₅ • W₄ = E₀.val := by
            rw [hW₄_eq]
            ext
            · simp [C₅, E₀, variableChange_a₁, h2F]
            · simp [C₅, E₀, variableChange_a₂]; linear_combination h2F
            · simp [C₅, E₀, variableChange_a₃]
            · simp [C₅, E₀, variableChange_a₄]; linear_combination h2F
            · simp [C₅, E₀, variableChange_a₆]; linear_combination h2F
          exact Quotient.sound (s := isoSetoid (F := F))
            ⟨C₅ * (C₄ * C₃ * C₂ * C₁), by rw [mul_smul, hiso4, hC₅]⟩
      · rw [h41] at hW₄_eq
        rw [hW₄_eq] at htr4
        exact absurd htr4 (hE12_tr_ne _)
    · intro hEq
      obtain ⟨C, hC⟩ := Quotient.exact (s := isoSetoid (F := F)) hEq
      rw [← WeierstrassCurve.variableChange_frobeniusTrace E.val C, hC, hE₀_tr]
  rw [hset, Finset.card_singleton]

/-- Over a finite field `F` with `|F| = 3 ^ (2k + 1)`, there are exactly **two** `F`-isomorphism
classes of elliptic curves with Frobenius trace `0`. -/
public theorem card_frobeniusTrace_zero_of_char_three_odd {F : Type*} [Field F] [Fintype F]
    [Fintype (IsoClass F)] {k : ℕ} [CharP F 3] (hq : Fintype.card F = 3 ^ (2 * k + 1)) :
    ((Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0)).card = 2 := by
  classical
  have h3F : (3 : F) = 0 := CharP.cast_eq_zero F 3
  have h2F : (2 : F) ≠ 0 := by
    intro h0
    have := Nat.le_of_dvd (by decide) ((CharP.cast_eq_zero_iff F 3 2).mp (by simpa using h0))
    omega
  have hmod4 : Fintype.card F % 4 = 3 := by
    rw [hq]
    clear hq
    induction k with
    | zero => decide
    | succ n ih =>
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hcard3 : 3 ≤ Fintype.card F := by
    rw [hq]
    exact le_trans (by decide : 3 ≤ 3 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  have hhalf_odd : Odd ((Fintype.card F - 1) / 2) := by
    refine ⟨(Fintype.card F - 3) / 4, ?_⟩
    omega
  have h2half : 2 * ((Fintype.card F - 1) / 2) = Fintype.card F - 1 := by omega
  -- `-1` is not a square in `F`.
  have hneg1_nsq : ¬ IsSquare (-1 : F) := by
    rintro ⟨a, ha⟩
    have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
    have h1 : (-1 : F) ^ ((Fintype.card F - 1) / 2) = 1 := by
      rw [ha, ← sq, ← pow_mul, h2half, FiniteField.pow_card_sub_one_eq_one a ha0]
    rw [Odd.neg_one_pow hhalf_odd] at h1
    exact h2F (by linear_combination -h1)
  -- Every nonzero `a ∈ F` has either `a` or `-a` a square, and every square is a 4th power.
  have hsq_or_neg_sq : ∀ a : F, a ≠ 0 → IsSquare a ∨ IsSquare (-a) := by
    intro a ha0
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 a ha0))
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp (hg (-1))
    have hn_odd : ¬ (2 : ℤ) ∣ n := by
      rintro ⟨r, rfl⟩
      apply hneg1_nsq
      refine ⟨((g ^ r : Fˣ) : F), ?_⟩
      have : (g ^ r : Fˣ) * (g ^ r : Fˣ) = -1 := by rw [← zpow_add, ← two_mul, hn]
      simpa using (congrArg Units.val this).symm
    rcases Int.even_or_odd m with ⟨r, hm'⟩ | ⟨r, hm'⟩
    · left
      refine ⟨((g ^ r : Fˣ) : F), ?_⟩
      have : (g ^ r : Fˣ) * (g ^ r : Fˣ) = Units.mk0 a ha0 := by
        rw [← zpow_add, ← hm', hm]
      simpa using (congrArg Units.val this).symm
    · right
      obtain ⟨s, hs⟩ :=
        (Int.even_or_odd n).resolve_left fun ⟨s, hs⟩ ↦ hn_odd ⟨s, by omega⟩
      let t : ℤ := r + s + 1
      have ht : t + t = m + n := by omega
      refine ⟨((g ^ t : Fˣ) : F), ?_⟩
      have : (g ^ t : Fˣ) * (g ^ t : Fˣ) = -(Units.mk0 a ha0) := by
        rw [← zpow_add, ht, zpow_add, hm, hn]; simp
      simpa using (congrArg Units.val this).symm
  have hfourth : ∀ a : F, a ≠ 0 → ∃ u : Fˣ, (u : F) ^ 4 = a ∨ (u : F) ^ 4 = -a := by
    intro a ha0
    rcases hsq_or_neg_sq a ha0 with ⟨b, hb⟩ | ⟨b, hb⟩
    · have hb0 : b ≠ 0 := fun h ↦ ha0 (by simp [hb, h])
      rcases hsq_or_neg_sq b hb0 with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hu0 : u ≠ 0 := fun h ↦ hb0 (by simp [hu, h])
        exact ⟨Units.mk0 u hu0, Or.inl (by
          change u ^ 4 = a; rw [hb, hu]; ring)⟩
      · have hu0 : u ≠ 0 := fun h ↦ hb0 (by
          have : -b = 0 := by simp [hu, h]
          exact neg_eq_zero.mp this)
        exact ⟨Units.mk0 u hu0, Or.inl (by
          have hb' : b = -(u * u) := by linear_combination -hu
          change u ^ 4 = a; rw [hb, hb']; ring)⟩
    · have hb0 : b ≠ 0 := fun h ↦ ha0 (by
        have : -a = 0 := by simp [hb, h]
        exact neg_eq_zero.mp this)
      rcases hsq_or_neg_sq b hb0 with ⟨u, hu⟩ | ⟨u, hu⟩
      · have hu0 : u ≠ 0 := fun h ↦ hb0 (by simp [hu, h])
        exact ⟨Units.mk0 u hu0, Or.inr (by
          change u ^ 4 = -a; rw [hb, hu]; ring)⟩
      · have hu0 : u ≠ 0 := fun h ↦ hb0 (by
          have : -b = 0 := by simp [hu, h]
          exact neg_eq_zero.mp this)
        exact ⟨Units.mk0 u hu0, Or.inr (by
          have hb' : b = -(u * u) := by linear_combination -hu
          change u ^ 4 = -a; rw [hb, hb']; ring)⟩
  -- For any `c ∈ F`, `#{y | y² = c} + #{y | y² = -c} = 2`.
  have hcnt_pair : ∀ c : F,
      (Finset.univ.filter (fun y : F ↦ y ^ 2 = c)).card +
      (Finset.univ.filter (fun y : F ↦ y ^ 2 = -c)).card = 2 := by
    intro c
    by_cases hc0 : c = 0
    · subst hc0
      have h0 : Finset.univ.filter (fun y : F ↦ y ^ 2 = 0) = {0} := by ext y; simp
      rw [neg_zero, h0, Finset.card_singleton]
    · have hcard_of_sq : ∀ d : F, d ≠ 0 → IsSquare d →
          (Finset.univ.filter (fun y : F ↦ y ^ 2 = d)).card = 2 := by
        rintro d hd ⟨y₀, hy₀⟩
        have hy₀0 : y₀ ≠ 0 := fun h ↦ hd (by simp [hy₀, h])
        have hne : y₀ ≠ -y₀ := fun heq ↦
          hy₀0 ((mul_eq_zero.mp (by linear_combination heq : (2 : F) * y₀ = 0)).resolve_left
            h2F)
        have hset : Finset.univ.filter (fun y : F ↦ y ^ 2 = d) = {y₀, -y₀} := by
          ext y; simp [hy₀, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hne]
      have hcard_of_nsq : ∀ d : F, ¬ IsSquare d →
          (Finset.univ.filter (fun y : F ↦ y ^ 2 = d)).card = 0 := fun d hnsq ↦ by
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro y _ hy; exact hnsq ⟨y, by rw [← sq, hy]⟩
      rcases hsq_or_neg_sq c hc0 with h1 | h2
      · have hnsq : ¬ IsSquare (-c) := by
          intro h2; obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          have ha0 : a ≠ 0 := fun h ↦ hc0 (by simp [ha, h])
          refine hneg1_nsq ⟨b / a, ?_⟩
          field_simp [ha0]; linear_combination hb + ha
        rw [hcard_of_sq c hc0 h1, hcard_of_nsq (-c) hnsq]
      · have hnsq : ¬ IsSquare c := by
          intro h1; obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
          have ha0 : a ≠ 0 := fun h ↦ hc0 (by simp [ha, h])
          refine hneg1_nsq ⟨b / a, ?_⟩
          field_simp [ha0]; linear_combination hb + ha
        rw [hcard_of_nsq c hnsq, hcard_of_sq (-c) (neg_ne_zero.mpr hc0) h2]
  -- Define `E₁ : y² = x³ + x` and `E₂ : y² = x³ - x`.
  have hEllShort : ∀ a₄ a₆ : F, a₄ ≠ 0 →
      (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve F).IsElliptic := fun a₄ a₆ ha₄ ↦ by
    rw [WeierstrassCurve.isElliptic_iff]
    have hΔ : (⟨0, 0, 0, a₄, a₆⟩ : WeierstrassCurve F).Δ = -a₄ ^ 3 := by
      simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
        WeierstrassCurve.b₆, WeierstrassCurve.b₈]
      linear_combination (-21 * a₄ ^ 3 - 144 * a₆ ^ 2) * h3F
    rw [hΔ]; exact (neg_ne_zero.mpr (pow_ne_zero 3 ha₄)).isUnit
  let E₁ : EllipticCurveF F := ⟨⟨0, 0, 0, 1, 0⟩, hEllShort 1 0 one_ne_zero⟩
  let E₂ : EllipticCurveF F :=
    ⟨⟨0, 0, 0, -1, 0⟩, hEllShort (-1) 0 (neg_ne_zero.mpr one_ne_zero)⟩
  -- Both `E₁` and `E₂` have Frobenius trace `0`.
  have htr_odd_poly : ∀ ε : F,
      (⟨0, 0, 0, ε, 0⟩ : WeierstrassCurve F).frobeniusTrace = 0 := by
    intro ε
    rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
      Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    have haff : Fintype.card {P : F × F //
        (⟨0, 0, 0, ε, 0⟩ : WeierstrassCurve F).toAffine.Equation P.1 P.2} =
        ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card := by
      have heq : Fintype.card {P : F × F //
          (⟨0, 0, 0, ε, 0⟩ : WeierstrassCurve F).toAffine.Equation P.1 P.2} =
          Fintype.card (Σ x : F, {y : F // y ^ 2 = x ^ 3 + ε * x}) := by
        refine Fintype.card_congr
          { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, ?_⟩⟩
            invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, ?_⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
        · rw [WeierstrassCurve.Affine.equation_iff] at h; simpa using h
        · rw [WeierstrassCurve.Affine.equation_iff]; simpa using h
      rw [heq, Fintype.card_sigma]
      exact Finset.sum_congr rfl fun x _ ↦ Fintype.card_subtype _
    have h2S : 2 * ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card =
        2 * Fintype.card F := by
      have hneg_sum : ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card =
          ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = -(x ^ 3 + ε * x))).card := by
        refine Fintype.sum_equiv (Equiv.neg F) _ _ fun x ↦ ?_
        congr 1; ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.neg_apply]
        have : (-x) ^ 3 + ε * (-x) = -(x ^ 3 + ε * x) := by ring
        rw [this, neg_neg]
      calc 2 * ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card
          = (∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card) +
            (∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = -(x ^ 3 + ε * x))).card) := by
              rw [two_mul, ← hneg_sum]
        _ = ∑ x : F, ((Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card +
              (Finset.univ.filter (fun y : F ↦ y ^ 2 = -(x ^ 3 + ε * x))).card) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ _x : F, 2 := Finset.sum_congr rfl fun x _ ↦ hcnt_pair (x ^ 3 + ε * x)
        _ = 2 * Fintype.card F := by
            rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    have hS : ∑ x : F, (Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 + ε * x)).card =
        Fintype.card F := by omega
    rw [haff, hS]; push_cast; ring
  -- `E₁` and `E₂` are non-isomorphic over `F`.
  let c₁ : IsoClass F := Quotient.mk (isoSetoid (F := F)) E₁
  let c₂ : IsoClass F := Quotient.mk (isoSetoid (F := F)) E₂
  have hE12_ne : c₁ ≠ c₂ := by
    intro hEq
    obtain ⟨C, hC⟩ := Quotient.exact (s := isoSetoid (F := F)) hEq
    have : E₁.val.IsShortNF := ⟨rfl, rfl, rfl⟩
    have : (C • E₁.val).IsShortNF := by rw [hC]; exact ⟨rfl, rfl, rfl⟩
    have ha4 := WeierstrassCurve.variableChange_a₄_of_isShortNF E₁.val C
      (isRegular_iff_ne_zero.mpr h2F)
    rw [hC] at ha4
    simp only [E₁, E₂, mul_one] at ha4
    exact hneg1_nsq ⟨(↑C.u⁻¹ : F) ^ 2, by rw [ha4]; ring⟩
  -- Every trace-0 class is `c₁` or `c₂`.
  have hset : (Finset.univ : Finset (IsoClass F)).filter (fun c ↦ c.frobeniusTrace = 0) =
      {c₁, c₂} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine Quotient.inductionOn c fun E ↦ ?_
    have hEllE := E.property
    rw [IsoClass.frobeniusTrace_mk]
    constructor
    · intro htr
      have hss : E.val.IsSupersingular 3 := by
        rw [isSupersingular_iff_dvd_frobeniusTrace, htr]; exact dvd_zero 3
      have hj : E.val.j = 0 := isSupersingular_iff_j_eq_zero_of_char_three.mp hss
      -- Complete the square to `a₁ = a₃ = 0`.
      let _ : Invertible (2 : F) := invertibleOfNonzero h2F
      let C₁ := E.val.toCharNeTwoNF
      let W₁ := C₁ • E.val
      have hW₁nf : W₁.IsCharNeTwoNF := inferInstance
      have hW₁a₁ : W₁.a₁ = 0 := hW₁nf.a₁
      have hW₁a₃ : W₁.a₃ = 0 := hW₁nf.a₃
      have hW₁j : W₁.j = 0 := by rw [WeierstrassCurve.variableChange_j, hj]
      have hW₁c4 : W₁.c₄ = 0 := by
        rw [WeierstrassCurve.j, mul_eq_zero] at hW₁j
        exact eq_zero_of_pow_eq_zero (hW₁j.resolve_left (Units.ne_zero _))
      have hW₁a₂ : W₁.a₂ = 0 := by
        have h : W₁.c₄ = W₁.a₂ ^ 2 := by
          simp only [WeierstrassCurve.c₄, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            hW₁a₁, hW₁a₃]
          linear_combination (5 * W₁.a₂ ^ 2 - 16 * W₁.a₄) * h3F
        rw [h] at hW₁c4
        exact eq_zero_of_pow_eq_zero hW₁c4
      have hW₁a₄ : W₁.a₄ ≠ 0 := by
        intro h0
        have hΔ0 : W₁.Δ = 0 := by
          simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
            WeierstrassCurve.b₆, WeierstrassCurve.b₈, hW₁a₁, hW₁a₂, hW₁a₃, h0]
          linear_combination (-144 * W₁.a₆ ^ 2) * h3F
        have hEllW₁ : W₁.IsElliptic := inferInstance
        exact hEllW₁.isUnit.ne_zero hΔ0
      -- Scale `a₄` to `1` or `-1`.
      obtain ⟨u, hu⟩ := hfourth W₁.a₄ hW₁a₄
      let C₂ : VariableChange F := ⟨u, 0, 0, 0⟩
      let W₂ := C₂ • W₁
      have hW₂a₁ : W₂.a₁ = 0 := by simp [W₂, C₂, variableChange_a₁]
      have hW₂a₂ : W₂.a₂ = 0 := by simp [W₂, C₂, variableChange_a₂, hW₁a₂]
      have hW₂a₃ : W₂.a₃ = 0 := by simp [W₂, C₂, variableChange_a₃]
      have hW₂a₄ : W₂.a₄ = 1 ∨ W₂.a₄ = -1 := by
        have h : W₂.a₄ = (u⁻¹ : F) ^ 4 * W₁.a₄ := by
          simp [W₂, C₂, variableChange_a₄, hW₁a₂]
        rw [h]
        rcases hu with h1 | hm1
        · left
          rw [← h1, ← mul_pow, inv_mul_cancel₀ (Units.ne_zero u), one_pow]
        · right
          have h1 : W₁.a₄ = -(u : F) ^ 4 := by linear_combination hm1
          rw [h1, mul_neg, ← mul_pow, inv_mul_cancel₀ (Units.ne_zero u), one_pow]
      rcases hW₂a₄ with h41 | h4m1
      · -- `a₄ = 1`: `r ↦ r³ + r` is injective (hence bijective), kill `a₆`.
        have hinj : Function.Injective (fun r : F ↦ r ^ 3 + r) := by
          intro r₁ r₂ heq
          have hdiff : (r₁ - r₂) ^ 3 + (r₁ - r₂) = 0 := by
            have hcub : (r₁ - r₂) ^ 3 = r₁ ^ 3 - r₂ ^ 3 := by
              linear_combination (-r₁ ^ 2 * r₂ + r₁ * r₂ ^ 2) * h3F
            linear_combination hcub + heq
          have hfac : (r₁ - r₂) * ((r₁ - r₂) ^ 2 + 1) = 0 := by linear_combination hdiff
          rcases mul_eq_zero.mp hfac with h0 | hsq
          · exact sub_eq_zero.mp h0
          · exfalso; exact hneg1_nsq ⟨r₁ - r₂, by linear_combination -hsq⟩
        obtain ⟨r, hr⟩ := ((Finite.injective_iff_bijective.mp hinj).2) (-W₂.a₆)
        let C₃ : VariableChange F := ⟨1, r, 0, 0⟩
        have hC₃ : C₃ • W₂ = E₁.val := by
          ext
          · simp [C₃, E₁, variableChange_a₁, hW₂a₁]
          · simp [C₃, E₁, variableChange_a₂, hW₂a₁, hW₂a₂, h3F]
          · simp [C₃, E₁, variableChange_a₃, hW₂a₁, hW₂a₃]
          · simp only [C₃, E₁, variableChange_a₄, hW₂a₁, hW₂a₂, hW₂a₃, h41,
              Units.val_one, inv_one]
            linear_combination r ^ 2 * h3F
          · simp only [C₃, E₁, variableChange_a₆, hW₂a₂, hW₂a₃, h41,
              Units.val_one, inv_one]
            linear_combination hr
        left
        exact Quotient.sound (s := isoSetoid (F := F))
          ⟨C₃ * C₂ * C₁, by rw [mul_smul, mul_smul]; exact hC₃⟩
      · -- `a₄ = -1`: if `∃ r, r³ - r + a₆ = 0`, transform to `E₂`;
        -- otherwise the Frobenius trace is odd (`≠ 0`).
        by_cases hroot : ∃ r : F, r ^ 3 - r + W₂.a₆ = 0
        · obtain ⟨r, hr⟩ := hroot
          let C₃ : VariableChange F := ⟨1, r, 0, 0⟩
          have hC₃ : C₃ • W₂ = E₂.val := by
            ext
            · simp [C₃, E₂, variableChange_a₁, hW₂a₁]
            · simp [C₃, E₂, variableChange_a₂, hW₂a₁, hW₂a₂, h3F]
            · simp [C₃, E₂, variableChange_a₃, hW₂a₁, hW₂a₃]
            · simp only [C₃, E₂, variableChange_a₄, hW₂a₁, hW₂a₂, hW₂a₃, h4m1,
                Units.val_one, inv_one]
              linear_combination r ^ 2 * h3F
            · simp only [C₃, E₂, variableChange_a₆, hW₂a₂, hW₂a₃, h4m1,
                Units.val_one, inv_one]
              linear_combination hr
          right
          exact Quotient.sound (s := isoSetoid (F := F))
            ⟨C₃ * C₂ * C₁, by rw [mul_smul, mul_smul]; exact hC₃⟩
        · exfalso
          push Not at hroot
          have htr2 : W₂.frobeniusTrace = 0 := by
            rw [show W₂ = (C₂ * C₁) • E.val by simp [W₂, W₁, mul_smul],
              WeierstrassCurve.variableChange_frobeniusTrace, htr]
          rw [WeierstrassCurve.frobeniusTrace_def, WeierstrassCurve.pointCount_def,
            Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at htr2
          have haff_even :
              Even (Fintype.card {P : F × F // W₂.toAffine.Equation P.1 P.2}) := by
            have hcard : Fintype.card {P : F × F // W₂.toAffine.Equation P.1 P.2} =
                ∑ x : F, (Finset.univ.filter (fun y : F ↦
                  y ^ 2 = x ^ 3 - x + W₂.a₆)).card := by
              have heq : Fintype.card {P : F × F // W₂.toAffine.Equation P.1 P.2} =
                  Fintype.card (Σ x : F, {y : F // y ^ 2 = x ^ 3 - x + W₂.a₆}) := by
                refine Fintype.card_congr
                  { toFun := fun ⟨⟨x, y⟩, h⟩ ↦ ⟨x, ⟨y, ?_⟩⟩
                    invFun := fun ⟨x, ⟨y, h⟩⟩ ↦ ⟨⟨x, y⟩, ?_⟩
                    left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
                    right_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl }
                · rw [WeierstrassCurve.Affine.equation_iff, hW₂a₁, hW₂a₂, hW₂a₃,
                    h4m1] at h
                  linear_combination h
                · rw [WeierstrassCurve.Affine.equation_iff, hW₂a₁, hW₂a₂, hW₂a₃, h4m1]
                  linear_combination h
              rw [heq, Fintype.card_sigma]
              exact Finset.sum_congr rfl fun x _ ↦ Fintype.card_subtype _
            rw [hcard]
            refine Finset.even_sum _ fun x _ ↦ ?_
            have hne0 : x ^ 3 - x + W₂.a₆ ≠ 0 := hroot x
            by_cases hsq : IsSquare (x ^ 3 - x + W₂.a₆)
            · obtain ⟨y₀, hy₀⟩ := hsq
              have hy₀0 : y₀ ≠ 0 := fun h ↦ hne0 (by simp [hy₀, h])
              have hne : y₀ ≠ -y₀ := fun heq ↦ by
                have h2y : (2 : F) * y₀ = 0 := by linear_combination heq
                exact hy₀0 ((mul_eq_zero.mp h2y).resolve_left h2F)
              have hset : Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x + W₂.a₆) =
                  {y₀, -y₀} := by
                ext y; simp [hy₀, ← sq, sq_eq_sq_iff_eq_or_eq_neg]
              rw [hset, Finset.card_pair hne]; exact even_two
            · have hset :
                  Finset.univ.filter (fun y : F ↦ y ^ 2 = x ^ 3 - x + W₂.a₆) = ∅ := by
                rw [Finset.filter_eq_empty_iff]
                intro y _ hy; exact hsq ⟨y, by rw [← sq, hy]⟩
              rw [hset, Finset.card_empty]; exact ⟨0, rfl⟩
          obtain ⟨m, hm⟩ := haff_even
          have hcard_odd : Odd (Fintype.card F) := ⟨(Fintype.card F - 1) / 2, by omega⟩
          obtain ⟨n, hn⟩ := hcard_odd
          omega
    · rintro (hEq | hEq)
      · obtain ⟨C, hC⟩ := Quotient.exact (s := isoSetoid (F := F)) hEq
        rw [← WeierstrassCurve.variableChange_frobeniusTrace E.val C, hC]
        exact htr_odd_poly 1
      · obtain ⟨C, hC⟩ := Quotient.exact (s := isoSetoid (F := F)) hEq
        rw [← WeierstrassCurve.variableChange_frobeniusTrace E.val C, hC]
        exact htr_odd_poly (-1)
  rw [hset, Finset.card_pair hE12_ne]

end SmallPrimeTraceZero

end TauCeti.SupersingularMass
