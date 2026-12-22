module

public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.Algebra.Polynomial.RealNonnegative

import PaperLib.Algebra.Polynomial.QuarticResolvent
import PaperLib.FieldTheory.IsRealClosed.Polynomial

/-!
# Quartic Polynomial Positivity and Non-Negativity Criteria

This module establishes exact coefficient and discriminant characterizations of pointwise
non-negativity (`Polynomial.IsNonnegRealPoly`) and strict pointwise positivity
(`Polynomial.IsPosRealPoly`) over `ℝ` for depressed monic quartics, general monic quartics via
Tschirnhaus depression, and unit-constant-term quartics
`Polynomial.unitQuarticPoly b₃ b₂ b₁` (`X ^ 4 + C (4 * b₃) * X ^ 3 + C (6 * b₂) * X ^ 2 +
C (4 * b₁) * X + 1`) in the regime `b₂ ≤ 1`, together with boundary and sharpness witnesses in
`ℝ[X]`.

## Main declarations

- `Polynomial.isNonnegRealPoly_depressedQuartic_iff`,
  `Polynomial.isPosRealPoly_depressedQuartic_iff`
- `Polynomial.isNonnegRealPoly_comp_X_sub_C_iff`, `Polynomial.isPosRealPoly_comp_X_sub_C_iff`,
  `Polynomial.isNonnegRealPoly_monic_quartic_iff`, `Polynomial.isPosRealPoly_monic_quartic_iff`
- `Polynomial.unitQuarticPoly`, `Polynomial.unitQuarticPoly_def`,
  `Polynomial.unitQuarticPoly_eq_quarticPoly`, `Polynomial.eval_unitQuarticPoly`,
  `Polynomial.monic_unitQuarticPoly`, `Polynomial.natDegree_unitQuarticPoly`,
  `Polynomial.quarticDisc_unitQuartic`, `Polynomial.quarticPolyDisc_unitQuarticPoly`
- `Polynomial.isNonnegRealPoly_unitQuarticPoly_iff`,
  `Polynomial.isPosRealPoly_unitQuarticPoly_iff`
- `Polynomial.unitQuarticPoly_zero_neg_third_zero_psd_not_pd`,
  `Polynomial.unitQuarticPoly_half_half_half_pd_disc_zero`,
  `Polynomial.unitQuarticPoly_zero_two_zero_pd`,
  `Polynomial.unitQuarticPoly_gt_one_not_psd`,
  `Polynomial.unitQuarticPoly_one_zero_zero_not_psd`

## References

* Li Ye, Yisheng Song, *Positive Definiteness of $4$th Order $3$-Dimensional Symmetric Tensors
  with entries $-1$, $0$, $1$*, arXiv:2503.03127 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Polynomial

section CommonHelpers

private lemma isPosRealPoly_of_isNonnegRealPoly_of_quarticPolyDisc_ne_zero {P : ℝ[X]}
    (hdeg : P.natDegree = 4) (hnonneg : P.IsNonnegRealPoly) (hdisc : P.quarticPolyDisc ≠ 0) :
    P.IsPosRealPoly := by
  rw [isPosRealPoly_iff_isNonnegRealPoly_and_forall_not_isRoot]
  refine ⟨hnonneg, fun x hx ↦ ?_⟩
  have hP0 : P ≠ 0 := by rintro rfl; simp at hdeg
  have hsep : P.Separable := (quarticPolyDisc_ne_zero_iff_separable hdeg).mp hdisc
  have hm_pos : 0 < P.rootMultiplicity x := (rootMultiplicity_pos hP0).mpr hx
  obtain ⟨k, hk⟩ := hnonneg.even_rootMultiplicity hP0 x
  have hm_ge : 2 ≤ P.rootMultiplicity x := by omega
  have hdvd : (X - C x) * (X - C x) ∣ P := by
    rw [← sq]
    exact (pow_dvd_pow (X - C x) hm_ge).trans (pow_rootMultiplicity_dvd P x)
  have hunit : IsUnit (X - C x) := hsep.squarefree (X - C x) hdvd
  have hdeg0 : (X - C x).natDegree = 0 := natDegree_eq_zero_of_isUnit hunit
  rw [natDegree_X_sub_C] at hdeg0
  omega

private lemma monic_quartic_eq_mul_quadratics_of_isNonnegRealPoly {P : ℝ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 4) (hnonneg : P.IsNonnegRealPoly) :
    ∃ c₁ c₀ d₁ d₀ : ℝ,
      c₁ ^ 2 - 4 * c₀ ≤ 0 ∧ d₁ ^ 2 - 4 * d₀ ≤ 0 ∧
        P = (X ^ 2 + C c₁ * X + C c₀) * (X ^ 2 + C d₁ * X + C d₀) := by
  have hcard : P.monicNonnegQuadraticFactors.card = 2 := by
    have h := two_mul_card_monicNonnegQuadraticFactors hmon hnonneg
    omega
  obtain ⟨q₁, q₂, hQ⟩ := Multiset.card_eq_two.mp hcard
  have hq₁ : q₁.IsMonicNonnegQuadratic := mem_monicNonnegQuadraticFactors (by rw [hQ]; simp)
  have hq₂ : q₂.IsMonicNonnegQuadratic := mem_monicNonnegQuadraticFactors (by rw [hQ]; simp)
  obtain ⟨hm₁, hd₁, hdisc₁⟩ := isMonicNonnegQuadratic_iff_discrim_le_zero.mp hq₁
  obtain ⟨hm₂, hd₂, hdisc₂⟩ := isMonicNonnegQuadratic_iff_discrim_le_zero.mp hq₂
  rw [discrim] at hdisc₁ hdisc₂
  refine ⟨q₁.coeff 1, q₁.coeff 0, q₂.coeff 1, q₂.coeff 0, by linarith, by linarith, ?_⟩
  have hq₁_eq := monic_natDegree_eq_two_eq hm₁ hd₁
  have hq₂_eq := monic_natDegree_eq_two_eq hm₂ hd₂
  conv_lhs =>
    rw [← prod_monicNonnegQuadraticFactors hmon hnonneg, hQ, Multiset.insert_eq_cons,
      Multiset.prod_cons, Multiset.prod_singleton, hq₁_eq, hq₂_eq]

private lemma quarticPolyDisc_shifted_two_roots_mul_pos_const {u v d : ℝ} :
    ((X - C u) * (X - C v) * (X ^ 2 + C d)).quarticPolyDisc =
      -4 * d * (u - v) ^ 2 * (u ^ 2 + d) ^ 2 * (v ^ 2 + d) ^ 2 := by
  have heq : (X - C u) * (X - C v) * (X ^ 2 + C d) =
      quarticPoly 1 (-(u + v)) (u * v + d) (-d * (u + v)) (d * u * v) := by
    simp only [quarticPoly_def, C_1, C_neg, C_add, C_mul]; ring1
  rw [heq, quarticPolyDisc_quarticPoly, quarticDisc_def]
  ring1

private lemma quarticPolyDisc_two_roots_mul_irreducible_neg {r₁ r₂ c₁ c₀ : ℝ}
    (hne : r₁ ≠ r₂) (hd : discrim 1 c₁ c₀ < 0) :
    ((X - C r₁) * (X - C r₂) * (X ^ 2 + C c₁ * X + C c₀)).quarticPolyDisc < 0 := by
  set P : ℝ[X] := (X - C r₁) * (X - C r₂) * (X ^ 2 + C c₁ * X + C c₀)
  have hdeg_le : P.natDegree ≤ 4 := by
    have hP : P = quarticPoly 1 (c₁ - r₁ - r₂) (c₀ - (r₁ + r₂) * c₁ + r₁ * r₂)
        (-(r₁ + r₂) * c₀ + r₁ * r₂ * c₁) (r₁ * r₂ * c₀) := by
      simp only [P, quarticPoly_def, C_1, C_neg, C_add, C_sub, C_mul]; ring1
    exact hP ▸ natDegree_quarticPoly_le _ _ _ _ _
  set d : ℝ := c₀ - c₁ ^ 2 / 4
  have hd_pos : 0 < d := by rw [discrim] at hd; simp only [d]; linarith
  have hshift : P.comp (X - C (c₁ / 2)) =
      (X - C (r₁ + c₁ / 2)) * (X - C (r₂ + c₁ / 2)) * (X ^ 2 + C d) := by
    apply Polynomial.funext
    intro x
    simp only [P, d, eval_comp, eval_mul, eval_sub, eval_add, eval_pow, eval_X, eval_C]
    ring1
  rw [← quarticPolyDisc_comp_X_sub_C hdeg_le (c₁ / 2), hshift,
    quarticPolyDisc_shifted_two_roots_mul_pos_const]
  have hdiff : 0 < (r₁ + c₁ / 2 - (r₂ + c₁ / 2)) ^ 2 :=
    sq_pos_of_ne_zero (by intro h; apply hne; linarith)
  have h1 : 0 < (r₁ + c₁ / 2) ^ 2 + d := by positivity
  have h2 : 0 < (r₂ + c₁ / 2) ^ 2 + d := by positivity
  have hpos : 0 < 4 * d * (r₁ + c₁ / 2 - (r₂ + c₁ / 2)) ^ 2 *
      ((r₁ + c₁ / 2) ^ 2 + d) ^ 2 * ((r₂ + c₁ / 2) ^ 2 + d) ^ 2 := by positivity
  linarith

private lemma exists_four_roots_of_monic_natDegree_four_of_not_isNonnegRealPoly {P : ℝ[X]}
    (hmon : P.Monic) (hdeg : P.natDegree = 4) (hdisc : 0 ≤ P.quarticPolyDisc)
    (hnot : ¬ P.IsNonnegRealPoly) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, P = (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄) := by
  obtain ⟨Q, hQ, hP⟩ := exists_prod_linear_mul_quadratics_of_isRealClosed hmon.ne_zero
  rw [hmon.leadingCoeff, C_1, one_mul] at hP
  have hQ_irr : ∀ q ∈ Q, q.IsMonicIrreducibleQuadratic := by
    intro q hq
    exact isMonicIrreducibleQuadratic_iff.mpr ⟨(hQ q hq).1, (hQ q hq).2.2, (hQ q hq).2.1⟩
  have hQ_mon : ∀ q ∈ Q, q.Monic := fun q hq ↦ (hQ q hq).1
  have hQm : Q.prod.Monic := monic_multisetProd hQ_mon
  have hl_mon : (P.roots.map fun r ↦ X - C r).prod.Monic := monic_multisetProd_X_sub_C P.roots
  have hdeg_Q : Q.prod.natDegree = 2 * Q.card := by
    rw [natDegree_multiset_prod_of_monic (t := Q) hQ_mon]
    have hmap : Q.map natDegree = Multiset.replicate Q.card 2 := by
      rw [Multiset.eq_replicate]
      refine ⟨by simp, fun d hd ↦ ?_⟩
      obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
      exact (hQ q hq).2.2
    rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_comm]
  have hcard : P.roots.card + 2 * Q.card = 4 := by
    have hmul := natDegree_mul hl_mon.ne_zero hQm.ne_zero
    rw [← hP, hdeg, natDegree_multiset_prod_X_sub_C_eq_card, hdeg_Q] at hmul
    exact hmul.symm
  have hQ_le : Q.card ≤ 2 := by omega
  interval_cases hQc : Q.card
  · have hQ0 : Q = 0 := Multiset.card_eq_zero.mp hQc
    have hr4 : P.roots.card = 4 := by omega
    obtain ⟨r₁, r₂, r₃, r₄, hr⟩ := Multiset.card_eq_four.mp hr4
    refine ⟨r₁, r₂, r₃, r₄, ?_⟩
    rw [hP, hQ0, Multiset.prod_zero, mul_one, hr]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
      Multiset.map_singleton, Multiset.prod_singleton, mul_assoc]
  · obtain ⟨q, hq⟩ := Multiset.card_eq_one.mp hQc
    have hr2 : P.roots.card = 2 := by omega
    obtain ⟨r₁, r₂, hr⟩ := Multiset.card_eq_two.mp hr2
    have hq_irr : q.IsMonicIrreducibleQuadratic := hQ_irr q (hq ▸ Multiset.mem_singleton_self q)
    obtain ⟨hq_mon, hq_nd, hq_disc⟩ := isMonicIrreducibleQuadratic_iff_discrim_lt_zero.mp hq_irr
    have hq_eq : q = X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0) :=
      monic_natDegree_eq_two_eq hq_mon hq_nd
    have hP_eq : P = (X - C r₁) * (X - C r₂) * (X ^ 2 + C (q.coeff 1) * X + C (q.coeff 0)) := by
      rw [hP, hq, hr, ← hq_eq]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.prod_cons,
        Multiset.map_singleton, Multiset.prod_singleton, mul_assoc]
    have hne : r₁ ≠ r₂ := by
      rintro rfl
      apply hnot
      have hsq : P = (X - C r₁) ^ 2 * q := by rw [hP_eq, ← hq_eq]; ring1
      rw [hsq]
      exact (isNonnegRealPoly_X_sub_C_sq r₁).mul hq_irr.isPosRealPoly.isNonnegRealPoly
    have hneg := quarticPolyDisc_two_roots_mul_irreducible_neg hne hq_disc
    rw [← hP_eq] at hneg
    linarith
  · have hr0 : P.roots = 0 := Multiset.card_eq_zero.mp (by omega)
    exfalso
    apply hnot
    have hPQ : P = Q.prod := by rw [hP, hr0, Multiset.map_zero, Multiset.prod_zero, one_mul]
    rw [hPQ]
    exact (isPosRealPoly_multisetProd fun q hq ↦ (hQ_irr q hq).isPosRealPoly).isNonnegRealPoly

end CommonHelpers

section DepressedQuartic

private lemma depressedQuartic_factor_params {p q r : ℝ}
    (hnonneg : (X ^ 4 + C p * X ^ 2 + C q * X + C r : ℝ[X]).IsNonnegRealPoly) :
    ∃ s a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
      X ^ 4 + C p * X ^ 2 + C q * X + C r =
        (X ^ 2 + C s * X + C (a + s ^ 2 / 4)) * (X ^ 2 - C s * X + C (b + s ^ 2 / 4)) := by
  set P : ℝ[X] := X ^ 4 + C p * X ^ 2 + C q * X + C r
  have hP_eq : P = quarticPoly 1 0 p q r := by simp only [P, quarticPoly_def, C_1, C_0]; ring1
  have hmon : P.Monic := hP_eq ▸ monic_quarticPoly_one 0 p q r
  have hdeg : P.natDegree = 4 := hP_eq ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero 0 p q r
  obtain ⟨c₁, c₀, d₁, d₀, hc, hd, hprod⟩ :=
    monic_quartic_eq_mul_quadratics_of_isNonnegRealPoly hmon hdeg hnonneg
  have hmatch : quarticPoly 1 0 p q r =
      quarticPoly 1 (c₁ + d₁) (c₀ + d₀ + c₁ * d₁) (c₁ * d₀ + d₁ * c₀) (c₀ * d₀) := by
    calc quarticPoly 1 0 p q r = P := hP_eq.symm
      _ = (X ^ 2 + C c₁ * X + C c₀) * (X ^ 2 + C d₁ * X + C d₀) := hprod
      _ = quarticPoly 1 (c₁ + d₁) (c₀ + d₀ + c₁ * d₁) (c₁ * d₀ + d₁ * c₀) (c₀ * d₀) := by
        simp only [quarticPoly_def, C_1, C_add, C_mul]; ring1
  obtain ⟨-, hsum, -, -, -⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
  have hd₁_eq : d₁ = -c₁ := by linarith
  refine ⟨c₁, c₀ - c₁ ^ 2 / 4, d₀ - c₁ ^ 2 / 4, by linarith, by rw [hd₁_eq] at hd; linarith, ?_⟩
  rw [hprod, hd₁_eq]
  apply Polynomial.funext
  intro x
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  ring1

private lemma depressedQuartic_factor_params_pos {p q r : ℝ}
    (hpos : (X ^ 4 + C p * X ^ 2 + C q * X + C r : ℝ[X]).IsPosRealPoly) :
    ∃ s a b : ℝ, 0 < a ∧ 0 < b ∧
      X ^ 4 + C p * X ^ 2 + C q * X + C r =
        (X ^ 2 + C s * X + C (a + s ^ 2 / 4)) * (X ^ 2 - C s * X + C (b + s ^ 2 / 4)) := by
  obtain ⟨s, a, b, ha, hb, hfac⟩ := depressedQuartic_factor_params hpos.isNonnegRealPoly
  refine ⟨s, a, b, ?_, ?_, hfac⟩
  · by_contra hle
    have ha0 : a = 0 := le_antisymm (not_lt.mp hle) ha
    have heval := hpos (-s / 2)
    rw [hfac, ha0] at heval
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at heval
    have hzero : (-s / 2) ^ 2 + s * (-s / 2) + (0 + s ^ 2 / 4) = 0 := by ring
    rw [hzero, zero_mul] at heval
    exact lt_irrefl 0 heval
  · by_contra hle
    have hb0 : b = 0 := le_antisymm (not_lt.mp hle) hb
    have heval := hpos (s / 2)
    rw [hfac, hb0] at heval
    simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C] at heval
    have hzero : (s / 2) ^ 2 - s * (s / 2) + (0 + s ^ 2 / 4) = 0 := by ring
    rw [hzero, mul_zero] at heval
    exact lt_irrefl 0 heval

private lemma quarticDisc_depressed_of_quadratic_prod (s a b : ℝ) :
    quarticDisc 1 0 (a + b - s ^ 2 / 2) (s * (b - a))
        ((a + s ^ 2 / 4) * (b + s ^ 2 / 4)) =
      16 * a * b * ((a - b) ^ 2 + 2 * s ^ 2 * (a + b) + s ^ 4) ^ 2 := by
  rw [quarticDisc_depressed]
  ring1

private lemma depressedQuartic_coeffs_of_factor {p q r s a b : ℝ}
    (hfac : X ^ 4 + C p * X ^ 2 + C q * X + C r =
      (X ^ 2 + C s * X + C (a + s ^ 2 / 4)) * (X ^ 2 - C s * X + C (b + s ^ 2 / 4))) :
    p = a + b - s ^ 2 / 2 ∧ q = s * (b - a) ∧ r = (a + s ^ 2 / 4) * (b + s ^ 2 / 4) := by
  have hmatch : quarticPoly 1 0 p q r =
      quarticPoly 1 0 (a + b - s ^ 2 / 2) (s * (b - a))
        ((a + s ^ 2 / 4) * (b + s ^ 2 / 4)) := by
    calc quarticPoly 1 0 p q r = X ^ 4 + C p * X ^ 2 + C q * X + C r := by
          simp only [quarticPoly_def, C_1, C_0]; ring1
      _ = (X ^ 2 + C s * X + C (a + s ^ 2 / 4)) *
            (X ^ 2 - C s * X + C (b + s ^ 2 / 4)) := hfac
      _ = quarticPoly 1 0 (a + b - s ^ 2 / 2) (s * (b - a))
            ((a + s ^ 2 / 4) * (b + s ^ 2 / 4)) := by
          apply Polynomial.funext
          intro x
          simp only [quarticPoly_def, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
          ring1
  obtain ⟨-, -, hp, hq, hr⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
  exact ⟨hp, hq, hr⟩

/-- Coefficient and discriminant characterization of pointwise non-negativity for a depressed
monic real quartic `X ^ 4 + C p * X ^ 2 + C q * X + C r`. -/
theorem isNonnegRealPoly_depressedQuartic_iff (p q r : ℝ) :
    (X ^ 4 + C p * X ^ 2 + C q * X + C r : ℝ[X]).IsNonnegRealPoly ↔
      0 ≤ quarticDisc 1 0 p q r ∧ (0 ≤ p ∨ p ^ 2 - 4 * r ≤ 0) := by
  set P : ℝ[X] := X ^ 4 + C p * X ^ 2 + C q * X + C r
  have hP_eq : P = quarticPoly 1 0 p q r := by simp only [P, quarticPoly_def, C_1, C_0]; ring1
  have hmon : P.Monic := hP_eq ▸ monic_quarticPoly_one 0 p q r
  have hdeg : P.natDegree = 4 := hP_eq ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero 0 p q r
  constructor
  · intro hnonneg
    obtain ⟨s, a, b, ha, hb, hfac⟩ := depressedQuartic_factor_params hnonneg
    obtain ⟨rfl, rfl, rfl⟩ := depressedQuartic_coeffs_of_factor hfac
    refine ⟨?_, ?_⟩
    · rw [quarticDisc_depressed_of_quadratic_prod]
      positivity
    · rcases le_or_gt 0 (a + b - s ^ 2 / 2) with hp | hp
      · exact Or.inl hp
      · refine Or.inr ?_
        have hid : (a + b - s ^ 2 / 2) ^ 2 - 4 * ((a + s ^ 2 / 4) * (b + s ^ 2 / 4)) =
            4 * (a + b - s ^ 2 / 2) * (a + b) - 3 * (a + b) ^ 2 - 4 * a * b := by ring1
        rw [hid]
        nlinarith
  · rintro ⟨hdisc, hp_or⟩
    by_contra hnot
    have hP_disc : 0 ≤ P.quarticPolyDisc := by rwa [hP_eq, quarticPolyDisc_quarticPoly]
    obtain ⟨r₁, r₂, r₃, r₄, hfac⟩ :=
      exists_four_roots_of_monic_natDegree_four_of_not_isNonnegRealPoly hmon hdeg hP_disc hnot
    have hmatch : quarticPoly 1 0 p q r =
        quarticPoly 1 (-(r₁ + r₂ + r₃ + r₄))
          (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
          (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
          (r₁ * r₂ * r₃ * r₄) := by
      rw [← prod_four_X_sub_C_eq, ← hfac, hP_eq]
    obtain ⟨-, hsum, hp_eq, hq_eq, hr_eq⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
    have hr₄ : r₄ = -(r₁ + r₂ + r₃) := by linarith
    have hp_sq : -2 * p = r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 := by
      rw [hp_eq]
      linear_combination -(r₁ + r₂ + r₃ + r₄) * hsum
    rcases hp_or with hp | hpr
    · have hzero : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 + r₄ ^ 2 = 0 := by
        nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₃, sq_nonneg r₄]
      have hr₁ : r₁ = 0 := by nlinarith [sq_nonneg r₂, sq_nonneg r₃, sq_nonneg r₄]
      have hr₂ : r₂ = 0 := by nlinarith [sq_nonneg r₁, sq_nonneg r₃, sq_nonneg r₄]
      have hr₃ : r₃ = 0 := by nlinarith [sq_nonneg r₁, sq_nonneg r₂, sq_nonneg r₄]
      have hr₄0 : r₄ = 0 := by linarith
      apply hnot
      rw [hfac, hr₁, hr₂, hr₃, hr₄0]
      intro x
      simp only [C_0, sub_zero, eval_mul, eval_X]
      rw [show x * x * x * x = (x * x) * (x * x) by ring1]
      exact mul_self_nonneg _
    · set s₁ : ℝ := r₁ + r₂
      set s₂ : ℝ := r₁ + r₃
      set s₃ : ℝ := r₂ + r₃
      have hpr_id : p ^ 2 - 4 * r =
          s₁ ^ 2 * s₂ ^ 2 + s₂ ^ 2 * s₃ ^ 2 + s₃ ^ 2 * s₁ ^ 2 := by
        rw [hp_eq, hr_eq, hr₄]; simp only [s₁, s₂, s₃]; ring1
      rw [hpr_id] at hpr
      have hs12 : s₁ * s₂ = 0 := by
        have hsq : (s₁ * s₂) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (s₂ * s₃), sq_nonneg (s₃ * s₁)]
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have hs23 : s₂ * s₃ = 0 := by
        have hsq : (s₂ * s₃) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (s₁ * s₂), sq_nonneg (s₃ * s₁)]
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have hs31 : s₃ * s₁ = 0 := by
        have hsq : (s₃ * s₁) ^ 2 ≤ 0 := by nlinarith [sq_nonneg (s₁ * s₂), sq_nonneg (s₂ * s₃)]
        exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
      have hsq_nonneg : ∀ u : ℝ, P = (X - C u) ^ 2 * (X + C u) ^ 2 → False := by
        intro u hPu
        apply hnot
        rw [hPu]
        intro x
        simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_C]
        positivity
      rcases mul_eq_zero.mp hs12 with hs₁0 | hs₂0
      · have hr2 : r₂ = -r₁ := by dsimp [s₁] at hs₁0; linarith
        rcases mul_eq_zero.mp hs23 with hs₂0' | hs₃0
        · have hr3 : r₃ = -r₁ := by dsimp [s₂] at hs₂0'; linarith
          refine hsq_nonneg r₁ ?_
          rw [hfac, hr2, hr3, show r₄ = r₁ by linarith]; simp only [C_neg]; ring1
        · have hr3 : r₃ = r₁ := by dsimp [s₃] at hs₃0; linarith
          refine hsq_nonneg r₁ ?_
          rw [hfac, hr2, hr3, show r₄ = -r₁ by linarith]; simp only [C_neg]; ring1
      · have hr3 : r₃ = -r₁ := by dsimp [s₂] at hs₂0; linarith
        rcases mul_eq_zero.mp hs31 with hs₃0 | hs₁0
        · have hr2 : r₂ = r₁ := by dsimp [s₃] at hs₃0; linarith
          refine hsq_nonneg r₁ ?_
          rw [hfac, hr2, hr3, show r₄ = -r₁ by linarith]; simp only [C_neg]; ring1
        · have hr2 : r₂ = -r₁ := by dsimp [s₁] at hs₁0; linarith
          refine hsq_nonneg r₁ ?_
          rw [hfac, hr2, hr3, show r₄ = r₁ by linarith]; simp only [C_neg]; ring1

/-- Coefficient and discriminant characterization of strict pointwise positivity for a depressed
monic real quartic `X ^ 4 + C p * X ^ 2 + C q * X + C r`. -/
theorem isPosRealPoly_depressedQuartic_iff (p q r : ℝ) :
    (X ^ 4 + C p * X ^ 2 + C q * X + C r : ℝ[X]).IsPosRealPoly ↔
      (0 < quarticDisc 1 0 p q r ∧ (0 ≤ p ∨ p ^ 2 - 4 * r ≤ 0)) ∨
        (q = 0 ∧ 0 < p ∧ p ^ 2 = 4 * r) := by
  set P : ℝ[X] := X ^ 4 + C p * X ^ 2 + C q * X + C r
  have hP_eq : P = quarticPoly 1 0 p q r := by simp only [P, quarticPoly_def, C_1, C_0]; ring1
  have hdeg : P.natDegree = 4 := hP_eq ▸ natDegree_quarticPoly_of_ne_zero one_ne_zero 0 p q r
  constructor
  · intro hpos
    obtain ⟨hdisc, hp_or⟩ := (isNonnegRealPoly_depressedQuartic_iff p q r).mp hpos.isNonnegRealPoly
    rcases lt_or_eq_of_le hdisc with hdisc_pos | hdisc_zero
    · exact Or.inl ⟨hdisc_pos, hp_or⟩
    · refine Or.inr ?_
      obtain ⟨s, a, b, ha, hb, hfac⟩ := depressedQuartic_factor_params_pos hpos
      obtain ⟨rfl, rfl, rfl⟩ := depressedQuartic_coeffs_of_factor hfac
      rw [quarticDisc_depressed_of_quadratic_prod] at hdisc_zero
      have hmid : (a - b) ^ 2 + 2 * s ^ 2 * (a + b) + s ^ 4 = 0 := by
        have hsq : ((a - b) ^ 2 + 2 * s ^ 2 * (a + b) + s ^ 4) ^ 2 = 0 := by
          have hab_pos : 0 < 16 * a * b := by positivity
          exact (mul_eq_zero.mp hdisc_zero.symm).resolve_left hab_pos.ne'
        exact sq_eq_zero_iff.mp hsq
      have hab_nonneg : 0 ≤ a + b := by linarith
      have h2s_nonneg : 0 ≤ 2 * s ^ 2 * (a + b) := mul_nonneg (by positivity) hab_nonneg
      have hs4_nonneg : 0 ≤ s ^ 4 := by positivity
      have hab_sq_nonneg : 0 ≤ (a - b) ^ 2 := sq_nonneg _
      have hs0 : s = 0 := by
        have hs4 : s ^ 4 = 0 := by linarith
        exact (pow_eq_zero_iff (by decide : 4 ≠ 0)).mp hs4
      have hab : a = b := by
        have hsq : (a - b) ^ 2 = 0 := by linarith
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hp_pos' : 0 < a + b - s ^ 2 / 2 := by rw [hs0]; linarith
      refine ⟨by rw [hs0, zero_mul], hp_pos', ?_⟩
      rw [hs0, hab]
      ring1
  · rintro (⟨hdisc_pos, hp_or⟩ | ⟨hq0, hp_pos, hpr⟩)
    · have hnonneg : P.IsNonnegRealPoly :=
        (isNonnegRealPoly_depressedQuartic_iff p q r).mpr ⟨hdisc_pos.le, hp_or⟩
      have hP_disc : P.quarticPolyDisc ≠ 0 := by
        rw [hP_eq, quarticPolyDisc_quarticPoly]
        exact hdisc_pos.ne'
      exact isPosRealPoly_of_isNonnegRealPoly_of_quarticPolyDisc_ne_zero hdeg hnonneg hP_disc
    · have hr_eq : r = (p / 2) ^ 2 := by linarith
      have hCp : C p = 2 * C (p / 2) := by rw [← C_ofNat, ← C_mul]; congr 1; ring1
      have hsq : P = (X ^ 2 + C (p / 2)) ^ 2 := by
        rw [show P = X ^ 4 + C p * X ^ 2 + C ((p / 2) ^ 2) by
          simp only [P, hq0, hr_eq, C_0, zero_mul, add_zero], hCp, C_pow]
        ring1
      rw [hsq]
      intro x
      simp only [eval_pow, eval_add, eval_X, eval_C]
      have hpos_in : 0 < x ^ 2 + p / 2 := by nlinarith [sq_nonneg x]
      exact pow_pos hpos_in 2

end DepressedQuartic

section GeneralMonicQuartic

/-- Composition with `X - C c` preserves pointwise non-negativity of real polynomials. -/
theorem isNonnegRealPoly_comp_X_sub_C_iff {f : ℝ[X]} (c : ℝ) :
    (f.comp (X - C c)).IsNonnegRealPoly ↔ f.IsNonnegRealPoly := by
  simp only [isNonnegRealPoly_iff, eval_comp, eval_sub, eval_X, eval_C]
  exact ⟨fun h x ↦ by simpa using h (x + c), fun h x ↦ h (x - c)⟩

/-- Composition with `X - C c` preserves strict pointwise positivity of real polynomials. -/
theorem isPosRealPoly_comp_X_sub_C_iff {f : ℝ[X]} (c : ℝ) :
    (f.comp (X - C c)).IsPosRealPoly ↔ f.IsPosRealPoly := by
  simp only [isPosRealPoly_iff, eval_comp, eval_sub, eval_X, eval_C]
  exact ⟨fun h x ↦ by simpa using h (x + c), fun h x ↦ h (x - c)⟩

private lemma quarticDisc_tschirnhaus (b₃ b₂ b₁ b₀ : ℝ) :
    quarticDisc 1 0 (b₂ - 3 * b₃ ^ 2 / 8) (b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8)
        (b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256) =
      quarticDisc 1 b₃ b₂ b₁ b₀ := by
  have hf_eq : X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ =
      quarticPoly 1 b₃ b₂ b₁ b₀ := by simp only [quarticPoly_def, C_1, one_mul]
  have hf_deg : (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ : ℝ[X]).natDegree ≤ 4 :=
    hf_eq ▸ natDegree_quarticPoly_le _ _ _ _ _
  have hd := quarticPolyDisc_comp_X_sub_C hf_deg (b₃ / 4)
  rw [monic_quartic_comp_X_sub_C_quarter,
    show X ^ 4 + C (b₂ - 3 * b₃ ^ 2 / 8) * X ^ 2 + C (b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8) * X +
      C (b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256) =
      quarticPoly 1 0 (b₂ - 3 * b₃ ^ 2 / 8) (b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8)
        (b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256) by
      simp only [quarticPoly_def, C_1, C_0]; ring1,
    quarticPolyDisc_quarticPoly, hf_eq, quarticPolyDisc_quarticPoly] at hd
  exact hd

/-- Coefficient and discriminant characterization of pointwise non-negativity for a general monic
real quartic `X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀`. -/
theorem isNonnegRealPoly_monic_quartic_iff (b₃ b₂ b₁ b₀ : ℝ) :
    (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ : ℝ[X]).IsNonnegRealPoly ↔
      0 ≤ quarticDisc 1 b₃ b₂ b₁ b₀ ∧
        (3 * b₃ ^ 2 ≤ 8 * b₂ ∨
          3 * b₃ ^ 4 - 16 * b₃ ^ 2 * b₂ + 16 * b₂ ^ 2 + 16 * b₃ * b₁ - 64 * b₀ ≤ 0) := by
  set p : ℝ := b₂ - 3 * b₃ ^ 2 / 8
  set r : ℝ := b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256
  rw [← isNonnegRealPoly_comp_X_sub_C_iff (b₃ / 4), monic_quartic_comp_X_sub_C_quarter,
    isNonnegRealPoly_depressedQuartic_iff, quarticDisc_tschirnhaus]
  have hp_iff : 0 ≤ p ↔ 3 * b₃ ^ 2 ≤ 8 * b₂ := by
    simp only [p]; constructor <;> intro h <;> linarith
  have hpr_id : p ^ 2 - 4 * r =
      (3 * b₃ ^ 4 - 16 * b₃ ^ 2 * b₂ + 16 * b₂ ^ 2 + 16 * b₃ * b₁ - 64 * b₀) / 16 := by
    simp only [p, r]; ring1
  have hpr_iff : p ^ 2 - 4 * r ≤ 0 ↔
      3 * b₃ ^ 4 - 16 * b₃ ^ 2 * b₂ + 16 * b₂ ^ 2 + 16 * b₃ * b₁ - 64 * b₀ ≤ 0 := by
    rw [hpr_id]; constructor <;> intro h <;> linarith
  rw [hp_iff, hpr_iff]

/-- Coefficient and discriminant characterization of strict pointwise positivity for a general
monic real quartic `X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀`. -/
theorem isPosRealPoly_monic_quartic_iff (b₃ b₂ b₁ b₀ : ℝ) :
    (X ^ 4 + C b₃ * X ^ 3 + C b₂ * X ^ 2 + C b₁ * X + C b₀ : ℝ[X]).IsPosRealPoly ↔
      (0 < quarticDisc 1 b₃ b₂ b₁ b₀ ∧
        (3 * b₃ ^ 2 ≤ 8 * b₂ ∨
          3 * b₃ ^ 4 - 16 * b₃ ^ 2 * b₂ + 16 * b₂ ^ 2 + 16 * b₃ * b₁ - 64 * b₀ ≤ 0)) ∨
        (8 * b₁ = b₃ * (4 * b₂ - b₃ ^ 2) ∧ 3 * b₃ ^ 2 < 8 * b₂ ∧
          64 * b₀ = (4 * b₂ - b₃ ^ 2) ^ 2) := by
  set p : ℝ := b₂ - 3 * b₃ ^ 2 / 8
  set q : ℝ := b₁ - b₃ * b₂ / 2 + b₃ ^ 3 / 8
  set r : ℝ := b₀ - b₃ * b₁ / 4 + b₃ ^ 2 * b₂ / 16 - 3 * b₃ ^ 4 / 256
  rw [← isPosRealPoly_comp_X_sub_C_iff (b₃ / 4), monic_quartic_comp_X_sub_C_quarter,
    isPosRealPoly_depressedQuartic_iff, quarticDisc_tschirnhaus]
  have hp_le_iff : 0 ≤ p ↔ 3 * b₃ ^ 2 ≤ 8 * b₂ := by
    simp only [p]; constructor <;> intro h <;> linarith
  have hp_lt_iff : 0 < p ↔ 3 * b₃ ^ 2 < 8 * b₂ := by
    simp only [p]; constructor <;> intro h <;> linarith
  have hq_iff : q = 0 ↔ 8 * b₁ = b₃ * (4 * b₂ - b₃ ^ 2) := by
    simp only [q]
    exact ⟨fun h ↦ by linear_combination 8 * h, fun h ↦ by linear_combination h / 8⟩
  have hpr_id : p ^ 2 - 4 * r =
      (3 * b₃ ^ 4 - 16 * b₃ ^ 2 * b₂ + 16 * b₂ ^ 2 + 16 * b₃ * b₁ - 64 * b₀) / 16 := by
    simp only [p, r]; ring1
  have hpr_le_iff : p ^ 2 - 4 * r ≤ 0 ↔
      3 * b₃ ^ 4 - 16 * b₃ ^ 2 * b₂ + 16 * b₂ ^ 2 + 16 * b₃ * b₁ - 64 * b₀ ≤ 0 := by
    rw [hpr_id]; constructor <;> intro h <;> linarith
  have hpr_eq_iff : q = 0 → (p ^ 2 = 4 * r ↔ 64 * b₀ = (4 * b₂ - b₃ ^ 2) ^ 2) := by
    intro hq
    have h8 : 8 * b₁ = b₃ * (4 * b₂ - b₃ ^ 2) := hq_iff.mp hq
    have hid : 16 * (p ^ 2 - 4 * r) = (4 * b₂ - b₃ ^ 2) ^ 2 - 64 * b₀ +
        2 * b₃ * (8 * b₁ - b₃ * (4 * b₂ - b₃ ^ 2)) := by
      simp only [p, r]; ring1
    rw [h8, sub_self, mul_zero, add_zero] at hid
    constructor <;> intro h <;> linarith
  rw [hp_le_iff, hpr_le_iff]
  refine or_congr Iff.rfl ⟨?_, ?_⟩
  · rintro ⟨hq0, hp_lt, hpr⟩
    exact ⟨hq_iff.mp hq0, hp_lt_iff.mp hp_lt, (hpr_eq_iff hq0).mp hpr⟩
  · rintro ⟨hb1, hp_lt, hb0⟩
    have hq0 : q = 0 := hq_iff.mpr hb1
    exact ⟨hq0, hp_lt_iff.mpr hp_lt, (hpr_eq_iff hq0).mpr hb0⟩

end GeneralMonicQuartic

section UnitQuartic

/-- The monic quartic polynomial with binomial-scaled coefficients and constant term `1`:
`X ^ 4 + C (4 * b₃) * X ^ 3 + C (6 * b₂) * X ^ 2 + C (4 * b₁) * X + 1`. -/
noncomputable def unitQuarticPoly (b₃ b₂ b₁ : ℝ) : ℝ[X] :=
  X ^ 4 + C (4 * b₃) * X ^ 3 + C (6 * b₂) * X ^ 2 + C (4 * b₁) * X + 1

/-- Definitional unfolding of `Polynomial.unitQuarticPoly`. -/
theorem unitQuarticPoly_def (b₃ b₂ b₁ : ℝ) :
    unitQuarticPoly b₃ b₂ b₁ =
      X ^ 4 + C (4 * b₃) * X ^ 3 + C (6 * b₂) * X ^ 2 + C (4 * b₁) * X + 1 := rfl

/-- Presentation of `Polynomial.unitQuarticPoly` as a `Polynomial.quarticPoly`. -/
theorem unitQuarticPoly_eq_quarticPoly (b₃ b₂ b₁ : ℝ) :
    unitQuarticPoly b₃ b₂ b₁ = quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 := by
  simp only [unitQuarticPoly_def, quarticPoly_def, C_1, one_mul]

/-- Pointwise evaluation formula for `Polynomial.unitQuarticPoly`. -/
@[simp, grind =]
theorem eval_unitQuarticPoly (b₃ b₂ b₁ x : ℝ) :
    (unitQuarticPoly b₃ b₂ b₁).eval x =
      x ^ 4 + 4 * b₃ * x ^ 3 + 6 * b₂ * x ^ 2 + 4 * b₁ * x + 1 := by
  simp only [unitQuarticPoly_def, eval_add, eval_mul, eval_pow, eval_X, eval_C, eval_one]

/-- Every `Polynomial.unitQuarticPoly` is monic. -/
theorem monic_unitQuarticPoly (b₃ b₂ b₁ : ℝ) : (unitQuarticPoly b₃ b₂ b₁).Monic :=
  unitQuarticPoly_eq_quarticPoly b₃ b₂ b₁ ▸ monic_quarticPoly_one _ _ _ _

/-- Every `Polynomial.unitQuarticPoly` has natural degree `4`. -/
@[simp, grind =]
theorem natDegree_unitQuarticPoly (b₃ b₂ b₁ : ℝ) :
    (unitQuarticPoly b₃ b₂ b₁).natDegree = 4 :=
  unitQuarticPoly_eq_quarticPoly b₃ b₂ b₁ ▸
    natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _

/-- Explicit invariant factorization of `Polynomial.quarticDisc 1 (4 * b₃) (6 * b₂) (4 * b₁) 1`
over any commutative ring. -/
theorem quarticDisc_unitQuartic {R : Type*} [CommRing R] (b₃ b₂ b₁ : R) :
    quarticDisc (1 : R) (4 * b₃) (6 * b₂) (4 * b₁) 1 =
      256 * ((1 - 4 * b₃ * b₁ + 3 * b₂ ^ 2) ^ 3 -
        27 * (b₂ + 2 * b₃ * b₂ * b₁ - b₂ ^ 3 - b₁ ^ 2 - b₃ ^ 2) ^ 2) := by
  rw [quarticDisc_def]
  ring1

/-- Discriminant of `Polynomial.unitQuarticPoly` in normalized invariant form. -/
@[simp, grind =]
theorem quarticPolyDisc_unitQuarticPoly (b₃ b₂ b₁ : ℝ) :
    (unitQuarticPoly b₃ b₂ b₁).quarticPolyDisc =
      256 * ((1 - 4 * b₃ * b₁ + 3 * b₂ ^ 2) ^ 3 -
        27 * (b₂ + 2 * b₃ * b₂ * b₁ - b₂ ^ 3 - b₁ ^ 2 - b₃ ^ 2) ^ 2) := by
  rw [unitQuarticPoly_eq_quarticPoly, quarticPolyDisc_quarticPoly, quarticDisc_unitQuartic]

private lemma unitQuartic_all_same_sign_false {b₃ b₂ b₁ r₁ r₂ r₃ r₄ : ℝ} (hb₂ : b₂ ≤ 1)
    (hP : unitQuarticPoly b₃ b₂ b₁ =
      (X - C r₁) * (X - C r₂) * (X - C r₃) * (X - C r₄))
    (h34 : 0 < r₃ * r₄) (h24 : 0 < r₂ * r₄) (h23 : 0 < r₂ * r₃)
    (hnot : ¬ (unitQuarticPoly b₃ b₂ b₁).IsNonnegRealPoly) : False := by
  have hmatch : quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 =
      quarticPoly 1 (-(r₁ + r₂ + r₃ + r₄))
        (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
        (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
        (r₁ * r₂ * r₃ * r₄) := by
    rw [← prod_four_X_sub_C_eq, ← hP, unitQuarticPoly_eq_quarticPoly]
  obtain ⟨-, -, hb₂_eq, -, hprod⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
  have hid : 6 * (b₂ - 1) =
      (r₁ * r₂ - 1) ^ 2 * (r₃ * r₄) + (r₁ * r₃ - 1) ^ 2 * (r₂ * r₄) +
        (r₁ * r₄ - 1) ^ 2 * (r₂ * r₃) := by
    have h1 : (r₁ * r₂ - 1) ^ 2 * (r₃ * r₄) =
        r₁ * r₂ * (r₁ * r₂ * r₃ * r₄) - 2 * (r₁ * r₂ * r₃ * r₄) + r₃ * r₄ := by ring1
    have h2 : (r₁ * r₃ - 1) ^ 2 * (r₂ * r₄) =
        r₁ * r₃ * (r₁ * r₂ * r₃ * r₄) - 2 * (r₁ * r₂ * r₃ * r₄) + r₂ * r₄ := by ring1
    have h3 : (r₁ * r₄ - 1) ^ 2 * (r₂ * r₃) =
        r₁ * r₄ * (r₁ * r₂ * r₃ * r₄) - 2 * (r₁ * r₂ * r₃ * r₄) + r₂ * r₃ := by ring1
    rw [h1, h2, h3, ← hprod, mul_sub, mul_one, hb₂_eq]
    ring1
  have ht1 : 0 ≤ (r₁ * r₂ - 1) ^ 2 * (r₃ * r₄) := mul_nonneg (sq_nonneg _) h34.le
  have ht2 : 0 ≤ (r₁ * r₃ - 1) ^ 2 * (r₂ * r₄) := mul_nonneg (sq_nonneg _) h24.le
  have ht3 : 0 ≤ (r₁ * r₄ - 1) ^ 2 * (r₂ * r₃) := mul_nonneg (sq_nonneg _) h23.le
  have hle : 6 * (b₂ - 1) ≤ 0 := by linarith
  have hz1 : (r₁ * r₂ - 1) ^ 2 * (r₃ * r₄) = 0 := by linarith
  have hz2 : (r₁ * r₃ - 1) ^ 2 * (r₂ * r₄) = 0 := by linarith
  have hz3 : (r₁ * r₄ - 1) ^ 2 * (r₂ * r₃) = 0 := by linarith
  have h12 : r₁ * r₂ = 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz1).resolve_right h34.ne'))
  have h13 : r₁ * r₃ = 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz2).resolve_right h24.ne'))
  have h14 : r₁ * r₄ = 1 :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz3).resolve_right h23.ne'))
  have hr₁0 : r₁ ≠ 0 := fun h ↦ by simp [h] at h12
  have h23_eq : r₂ = r₃ := mul_left_cancel₀ hr₁0 (h12.trans h13.symm)
  have h24_eq : r₂ = r₄ := mul_left_cancel₀ hr₁0 (h12.trans h14.symm)
  have hr23_1 : r₂ * r₃ = 1 := by
    have hmul : (r₁ * r₄) * (r₂ * r₃) = 1 := by linear_combination -hprod
    rw [h14, one_mul] at hmul
    exact hmul
  have hr2_sq : r₂ ^ 2 = 1 := by rw [sq, ← h23_eq] at *; exact hr23_1
  have hr1_eq_r2 : r₁ = r₂ := by
    have hmul : r₁ * r₂ = r₂ * r₂ := by rw [← sq, hr2_sq, h12]
    exact mul_right_cancel₀ (fun h ↦ by simp [h] at h12) hmul
  apply hnot
  rw [hP, ← hr1_eq_r2, ← h23_eq, ← h24_eq, hr1_eq_r2]
  intro x
  simp only [eval_mul, eval_sub, eval_X, eval_C]
  rw [show (x - r₂) * (x - r₂) * (x - r₂) * (x - r₂) = ((x - r₂) ^ 2) ^ 2 by ring1]
  exact sq_nonneg _

private lemma unitQuartic_two_pos_two_neg_id {b₃ b₂ b₁ q₁ p₁ p₂ : ℝ} (hq₁ : q₁ ≠ 0)
    (hb₃ : 4 * b₃ = p₂ - p₁) (hb₁ : 4 * q₁ * b₁ = p₂ * q₁ ^ 2 - p₁)
    (hb₂ : 6 * q₁ * b₂ = q₁ ^ 2 + 1 - q₁ * p₁ * p₂) :
    16 * q₁ ^ 2 * (6 * b₂ + 2 - (b₃ - b₁) ^ 2) =
      16 * q₁ ^ 2 * (4 - p₁ * p₂) - (q₁ - 1) ^ 2 * ((p₁ + q₁ * p₂) ^ 2 - 16 * q₁) := by
  have hb₃' : b₃ = (p₂ - p₁) / 4 := by linarith only [hb₃]
  have hb₁' : b₁ = (p₂ * q₁ ^ 2 - p₁) / (4 * q₁) := by field_simp; linarith only [hb₁]
  have hb₂' : b₂ = (q₁ ^ 2 + 1 - q₁ * p₁ * p₂) / (6 * q₁) := by field_simp; linarith only [hb₂]
  rw [hb₃', hb₁', hb₂']; field_simp; ring1

private lemma unitQuartic_two_pos_two_neg_false {b₃ b₂ b₁ a b c d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hbd : (b₃ - b₁) ^ 2 ≤ 6 * b₂ + 2)
    (hP : unitQuarticPoly b₃ b₂ b₁ = (X - C a) * (X - C b) * (X + C c) * (X + C d))
    (hnot : ¬ (unitQuarticPoly b₃ b₂ b₁).IsNonnegRealPoly) : False := by
  have hmatch : quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 =
      quarticPoly 1 (c + d - (a + b)) (a * b + c * d - (a + b) * (c + d))
        ((c + d) * (a * b) - (a + b) * (c * d)) (a * b * (c * d)) := by
    calc quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 = unitQuarticPoly b₃ b₂ b₁ :=
          (unitQuarticPoly_eq_quarticPoly _ _ _).symm
      _ = (X - C a) * (X - C b) * (X + C c) * (X + C d) := hP
      _ = quarticPoly 1 (c + d - (a + b)) (a * b + c * d - (a + b) * (c + d))
          ((c + d) * (a * b) - (a + b) * (c * d)) (a * b * (c * d)) := by
        simp only [quarticPoly_def, C_1, C_sub, C_add, C_mul]; ring1
  obtain ⟨-, hb₃_eq, hb₂_eq, hb₁_eq, hprod⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
  set q₁ : ℝ := a * b
  set p₁ : ℝ := a + b
  set p₂ : ℝ := c + d
  have hq₁_pos : 0 < q₁ := mul_pos ha hb
  have hcd_eq : q₁ * (c * d) = 1 := by simp only [q₁]; linear_combination -hprod
  have hp₁_sq : p₁ ^ 2 = (a - b) ^ 2 + 4 * q₁ := by simp only [p₁, q₁]; ring1
  have hp₂_sq : q₁ * p₂ ^ 2 = q₁ * (c - d) ^ 2 + 4 := by
    have h0 : q₁ * p₂ ^ 2 = q₁ * (c - d) ^ 2 + 4 * (q₁ * (c * d)) := by simp only [p₂]; ring1
    rwa [hcd_eq, mul_one] at h0
  have hmul_sq : 16 ≤ p₁ ^ 2 * p₂ ^ 2 := by
    have h1 : 4 * q₁ ≤ p₁ ^ 2 := by linarith only [hp₁_sq, sq_nonneg (a - b)]
    have h2 : 4 ≤ q₁ * p₂ ^ 2 := by
      have hcd_nonneg : 0 ≤ q₁ * (c - d) ^ 2 := mul_nonneg hq₁_pos.le (sq_nonneg _)
      linarith only [hp₂_sq, hcd_nonneg]
    nlinarith only [h1, h2, hq₁_pos, sq_nonneg p₁]
  have hp₁₂ : 4 ≤ p₁ * p₂ := by
    have hdiff : (4 - p₁ * p₂) * (4 + p₁ * p₂) ≤ 0 := by nlinarith only [hmul_sq]
    have hsum : 0 < 4 + p₁ * p₂ := by
      have hp₁_pos : 0 < p₁ := add_pos ha hb
      have hp₂_pos : 0 < p₂ := add_pos hc hd
      nlinarith only [hp₁_pos, hp₂_pos]
    linarith only [nonpos_of_mul_nonpos_left hdiff hsum]
  have h4b₁q : 4 * q₁ * b₁ = p₂ * q₁ ^ 2 - p₁ := by
    calc 4 * q₁ * b₁ = q₁ * (4 * b₁) := by ring1
      _ = q₁ * (p₂ * (a * b) - p₁ * (c * d)) := by rw [hb₁_eq]
      _ = p₂ * q₁ ^ 2 - p₁ * (q₁ * (c * d)) := by simp only [q₁]; ring1
      _ = p₂ * q₁ ^ 2 - p₁ := by rw [hcd_eq, mul_one]
  have h6b₂q : 6 * q₁ * b₂ = q₁ ^ 2 + 1 - q₁ * p₁ * p₂ := by
    calc 6 * q₁ * b₂ = q₁ * (6 * b₂) := by ring1
      _ = q₁ * (a * b + c * d - p₁ * p₂) := by rw [hb₂_eq]
      _ = q₁ ^ 2 + q₁ * (c * d) - q₁ * p₁ * p₂ := by simp only [q₁]; ring1
      _ = q₁ ^ 2 + 1 - q₁ * p₁ * p₂ := by rw [hcd_eq]
  have hid := unitQuartic_two_pos_two_neg_id hq₁_pos.ne' hb₃_eq h4b₁q h6b₂q
  have hlhs : 0 ≤ 16 * q₁ ^ 2 * (6 * b₂ + 2 - (b₃ - b₁) ^ 2) := by
    have hnonneg : 0 ≤ 6 * b₂ + 2 - (b₃ - b₁) ^ 2 := by linarith only [hbd]
    positivity
  have hrhs1 : 16 * q₁ ^ 2 * (4 - p₁ * p₂) ≤ 0 := by
    have hneg : 4 - p₁ * p₂ ≤ 0 := by linarith only [hp₁₂]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
  have hrhs2 : 0 ≤ (q₁ - 1) ^ 2 * ((p₁ + q₁ * p₂) ^ 2 - 16 * q₁) := by
    have hquad_nonneg : 0 ≤ (p₁ + q₁ * p₂) ^ 2 - 16 * q₁ := by
      rw [show (p₁ + q₁ * p₂) ^ 2 - 16 * q₁ = (p₁ - q₁ * p₂) ^ 2 + 4 * q₁ * (p₁ * p₂ - 4) by
        ring1]
      nlinarith only [sq_nonneg (p₁ - q₁ * p₂), hq₁_pos, hp₁₂]
    exact mul_nonneg (sq_nonneg _) hquad_nonneg
  have h16_eq : 16 * q₁ ^ 2 * (4 - p₁ * p₂) = 0 := by linarith only [hid, hlhs, hrhs1, hrhs2]
  have hp₁₂_eq : p₁ * p₂ = 4 := by
    have hq₁sq : 16 * q₁ ^ 2 ≠ 0 := by positivity
    linarith only [(mul_eq_zero.mp h16_eq).resolve_left hq₁sq]
  have hsum0 : q₁ * (a - b) ^ 2 * (c - d) ^ 2 + 4 * (a - b) ^ 2 +
      4 * q₁ ^ 2 * (c - d) ^ 2 = 0 := by
    have heq : ((a - b) ^ 2 + 4 * q₁) * (q₁ * (c - d) ^ 2 + 4) = 16 * q₁ := by
      rw [← hp₁_sq, ← hp₂_sq]
      calc p₁ ^ 2 * (q₁ * p₂ ^ 2) = q₁ * (p₁ * p₂) ^ 2 := by ring1
        _ = 16 * q₁ := by rw [hp₁₂_eq]; ring1
    have hexp : ((a - b) ^ 2 + 4 * q₁) * (q₁ * (c - d) ^ 2 + 4) =
        q₁ * (a - b) ^ 2 * (c - d) ^ 2 + 4 * (a - b) ^ 2 +
          4 * q₁ ^ 2 * (c - d) ^ 2 + 16 * q₁ := by ring1
    linarith only [heq, hexp]
  have ht0 : 0 ≤ q₁ * (a - b) ^ 2 * (c - d) ^ 2 := by positivity
  have ht1 : 0 ≤ 4 * (a - b) ^ 2 := by positivity
  have ht2 : 0 ≤ 4 * q₁ ^ 2 * (c - d) ^ 2 := by positivity
  have hab_eq : a = b := by
    have hsq : (a - b) ^ 2 = 0 := by linarith only [hsum0, ht0, ht1, ht2]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hcd_eq' : c = d := by
    have hsq : q₁ ^ 2 * (c - d) ^ 2 = 0 := by linarith only [hsum0, ht0, ht1, ht2]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hsq).resolve_left (by positivity)))
  have hsq : (X - C b) * (X - C b) * (X + C d) * (X + C d) = ((X - C b) * (X + C d)) ^ 2 := by
    ring1
  apply hnot
  rw [hP, hab_eq, hcd_eq', hsq]
  intro x
  rw [eval_pow]
  exact sq_nonneg _

/-- Exact coefficient and discriminant characterization of pointwise non-negativity for
`Polynomial.unitQuarticPoly b₃ b₂ b₁` under `b₂ ≤ 1`. -/
theorem isNonnegRealPoly_unitQuarticPoly_iff {b₃ b₂ b₁ : ℝ} (hb₂ : b₂ ≤ 1) :
    (unitQuarticPoly b₃ b₂ b₁).IsNonnegRealPoly ↔
      -1 / 3 ≤ b₂ ∧ b₂ ≤ 1 ∧ (b₃ - b₁) ^ 2 ≤ 6 * b₂ + 2 ∧
        27 * (b₂ + 2 * b₃ * b₂ * b₁ - b₂ ^ 3 - b₁ ^ 2 - b₃ ^ 2) ^ 2 ≤
          (1 - 4 * b₃ * b₁ + 3 * b₂ ^ 2) ^ 3 := by
  set P : ℝ[X] := unitQuarticPoly b₃ b₂ b₁
  have hmon : P.Monic := monic_unitQuarticPoly b₃ b₂ b₁
  have hdeg : P.natDegree = 4 := natDegree_unitQuarticPoly b₃ b₂ b₁
  constructor
  · intro hnonneg
    obtain ⟨c₁, c₀, d₁, d₀, hc, hd, hprod⟩ :=
      monic_quartic_eq_mul_quadratics_of_isNonnegRealPoly hmon hdeg hnonneg
    set u : ℝ := c₁ / 2
    set w : ℝ := d₁ / 2
    set v₁ : ℝ := c₀
    set v₂ : ℝ := d₀
    have hmatch : quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 =
        quarticPoly 1 (2 * u + 2 * w) (v₁ + v₂ + 4 * u * w)
          (2 * u * v₂ + 2 * w * v₁) (v₁ * v₂) := by
      calc quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 = P :=
            (unitQuarticPoly_eq_quarticPoly _ _ _).symm
        _ = (X ^ 2 + C c₁ * X + C c₀) * (X ^ 2 + C d₁ * X + C d₀) := hprod
        _ = quarticPoly 1 (2 * u + 2 * w) (v₁ + v₂ + 4 * u * w)
            (2 * u * v₂ + 2 * w * v₁) (v₁ * v₂) := by
          apply Polynomial.funext
          intro x
          simp only [quarticPoly_def, eval_add, eval_mul, eval_pow, eval_X, eval_C,
            u, w, v₁, v₂]
          ring1
    obtain ⟨-, hb₃_eq, hb₂_eq, hb₁_eq, hv_prod⟩ :=
      (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
    have hu_sq : u ^ 2 ≤ v₁ := by simp only [u, v₁]; linarith
    have hw_sq : w ^ 2 ≤ v₂ := by simp only [w, v₂]; linarith
    have hv₁_pos : 0 < v₁ := by
      have hv₁_ne : v₁ ≠ 0 := fun h ↦ by simp [h] at hv_prod
      exact lt_of_le_of_ne (le_trans (sq_nonneg u) hu_sq) hv₁_ne.symm
    have hv₂_eq : v₂ = 1 / v₁ := by
      have h := hv_prod.symm; field_simp [hv₁_pos.ne'] at h ⊢; linarith
    have hw_mul : v₁ ^ 2 * w ^ 2 ≤ v₁ := by
      have hmul : v₁ * (v₁ * w ^ 2) ≤ v₁ * (v₁ * v₂) := by
        nlinarith [mul_le_mul_of_nonneg_left hw_sq (by positivity : 0 ≤ v₁ ^ 2)]
      nlinarith [hv_prod]
    have huw_sq : (u * w) ^ 2 ≤ 1 := by
      calc (u * w) ^ 2 = u ^ 2 * w ^ 2 := by ring1
        _ ≤ v₁ * v₂ := mul_le_mul hu_sq hw_sq (sq_nonneg w) hv₁_pos.le
        _ = 1 := hv_prod.symm
    have huw_ge : -1 ≤ u * w := by
      have hdiff : (u * w - 1) * (u * w + 1) ≤ 0 := by linarith
      nlinarith [sq_nonneg (u * w + 1)]
    have hb₃' : b₃ = (u + w) / 2 := by linarith [hb₃_eq]
    have hb₁' : b₁ = (u + w * v₁ ^ 2) / (2 * v₁) := by
      rw [hv₂_eq] at hb₁_eq; field_simp [hv₁_pos.ne'] at hb₁_eq ⊢; linarith
    have hb₂' : b₂ = (v₁ ^ 2 + 1 + 4 * v₁ * u * w) / (6 * v₁) := by
      rw [hv₂_eq] at hb₂_eq; field_simp [hv₁_pos.ne'] at hb₂_eq ⊢; linarith
    have hid : 4 * v₁ ^ 2 * (6 * b₂ + 2 - (b₃ - b₁) ^ 2) =
        (v₁ - 1) ^ 2 * (2 * (v₁ - u ^ 2) + 2 * (v₁ - v₁ ^ 2 * w ^ 2) + (u + v₁ * w) ^ 2) +
          16 * v₁ ^ 2 * (1 + u * w) := by
      rw [hb₃', hb₁', hb₂']; field_simp [hv₁_pos.ne']; ring1
    have hrhs_nonneg : 0 ≤ (v₁ - 1) ^ 2 *
        (2 * (v₁ - u ^ 2) + 2 * (v₁ - v₁ ^ 2 * w ^ 2) + (u + v₁ * w) ^ 2) +
          16 * v₁ ^ 2 * (1 + u * w) := by
      have h1 : 0 ≤ 2 * (v₁ - u ^ 2) + 2 * (v₁ - v₁ ^ 2 * w ^ 2) + (u + v₁ * w) ^ 2 := by
        nlinarith [sq_nonneg (u + v₁ * w)]
      have h2 : 0 ≤ 16 * v₁ ^ 2 * (1 + u * w) := by nlinarith [sq_nonneg v₁]
      exact add_nonneg (mul_nonneg (sq_nonneg _) h1) h2
    have hbd : (b₃ - b₁) ^ 2 ≤ 6 * b₂ + 2 := by
      have hmul : 0 ≤ 4 * v₁ ^ 2 * (6 * b₂ + 2 - (b₃ - b₁) ^ 2) := hid.symm ▸ hrhs_nonneg
      have hv₁sq_pos : 0 < 4 * v₁ ^ 2 := by positivity
      linarith [nonneg_of_mul_nonneg_right hmul hv₁sq_pos]
    have hm13 : -1 / 3 ≤ b₂ := by linarith [sq_nonneg (b₃ - b₁)]
    have hdisc_gen : 0 ≤ quarticDisc 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 := by
      have hp := (isNonnegRealPoly_monic_quartic_iff (4 * b₃) (6 * b₂) (4 * b₁) 1).mp ?_
      · exact hp.1
      · simpa only [C_1, P, unitQuarticPoly_def] using hnonneg
    rw [quarticDisc_unitQuartic] at hdisc_gen
    exact ⟨hm13, hb₂, hbd, by linarith⟩
  · rintro ⟨hm13, -, hbd, hdisc⟩
    by_contra hnot
    have hP_disc : 0 ≤ P.quarticPolyDisc := by rw [quarticPolyDisc_unitQuarticPoly]; linarith
    obtain ⟨r₁, r₂, r₃, r₄, hfac⟩ :=
      exists_four_roots_of_monic_natDegree_four_of_not_isNonnegRealPoly hmon hdeg hP_disc hnot
    dsimp only [P] at hfac hnot
    have hmatch : quarticPoly 1 (4 * b₃) (6 * b₂) (4 * b₁) 1 =
        quarticPoly 1 (-(r₁ + r₂ + r₃ + r₄))
          (r₁ * r₂ + r₁ * r₃ + r₁ * r₄ + r₂ * r₃ + r₂ * r₄ + r₃ * r₄)
          (-(r₁ * r₂ * r₃ + r₁ * r₂ * r₄ + r₁ * r₃ * r₄ + r₂ * r₃ * r₄))
          (r₁ * r₂ * r₃ * r₄) := by
      rw [← prod_four_X_sub_C_eq, ← hfac, unitQuarticPoly_eq_quarticPoly]
    obtain ⟨-, -, -, -, hprod⟩ := (quarticPoly_eq_iff _ _ _ _ _ _ _ _ _ _).mp hmatch
    have h01 : 0 < (r₁ * r₂) * (r₃ * r₄) := by linarith
    rcases mul_pos_iff.mp h01 with ⟨h12, h34⟩ | ⟨h12, h34⟩
    · rcases mul_pos_iff.mp h12 with ⟨hr₁, hr₂⟩ | ⟨hr₁, hr₂⟩ <;>
        rcases mul_pos_iff.mp h34 with ⟨hr₃, hr₄⟩ | ⟨hr₃, hr₄⟩
      · exact unitQuartic_all_same_sign_false hb₂ hfac h34 (mul_pos hr₂ hr₄) (mul_pos hr₂ hr₃) hnot
      · exact unitQuartic_two_pos_two_neg_false hr₁ hr₂ (neg_pos.mpr hr₃) (neg_pos.mpr hr₄) hbd
          (by rw [hfac]; simp only [C_neg]; ring1) hnot
      · exact unitQuartic_two_pos_two_neg_false hr₃ hr₄ (neg_pos.mpr hr₁) (neg_pos.mpr hr₂) hbd
          (by rw [hfac]; simp only [C_neg]; ring1) hnot
      · exact unitQuartic_all_same_sign_false hb₂ hfac h34 (mul_pos_of_neg_of_neg hr₂ hr₄)
          (mul_pos_of_neg_of_neg hr₂ hr₃) hnot
    · rcases mul_neg_iff.mp h12 with ⟨hr₁, hr₂⟩ | ⟨hr₁, hr₂⟩ <;>
        rcases mul_neg_iff.mp h34 with ⟨hr₃, hr₄⟩ | ⟨hr₃, hr₄⟩
      · exact unitQuartic_two_pos_two_neg_false hr₁ hr₃ (neg_pos.mpr hr₂) (neg_pos.mpr hr₄) hbd
          (by rw [hfac]; simp only [C_neg]; ring1) hnot
      · exact unitQuartic_two_pos_two_neg_false hr₁ hr₄ (neg_pos.mpr hr₂) (neg_pos.mpr hr₃) hbd
          (by rw [hfac]; simp only [C_neg]; ring1) hnot
      · exact unitQuartic_two_pos_two_neg_false hr₂ hr₃ (neg_pos.mpr hr₁) (neg_pos.mpr hr₄) hbd
          (by rw [hfac]; simp only [C_neg]; ring1) hnot
      · exact unitQuartic_two_pos_two_neg_false hr₂ hr₄ (neg_pos.mpr hr₁) (neg_pos.mpr hr₃) hbd
          (by rw [hfac]; simp only [C_neg]; ring1) hnot

/-- Exact coefficient and discriminant characterization of strict pointwise positivity for
`Polynomial.unitQuarticPoly b₃ b₂ b₁` under `b₂ ≤ 1`. -/
theorem isPosRealPoly_unitQuarticPoly_iff {b₃ b₂ b₁ : ℝ} (hb₂ : b₂ ≤ 1) :
    (unitQuarticPoly b₃ b₂ b₁).IsPosRealPoly ↔
      (1 / 3 ≤ b₂ ∧ b₂ < 1 ∧ 2 * b₃ ^ 2 + 1 = 3 * b₂ ∧ b₃ = b₁) ∨
        (-1 / 3 < b₂ ∧ b₂ ≤ 1 ∧ (b₃ - b₁) ^ 2 ≤ 6 * b₂ + 2 ∧
          27 * (b₂ + 2 * b₃ * b₂ * b₁ - b₂ ^ 3 - b₁ ^ 2 - b₃ ^ 2) ^ 2 <
            (1 - 4 * b₃ * b₁ + 3 * b₂ ^ 2) ^ 3) := by
  set P : ℝ[X] := unitQuarticPoly b₃ b₂ b₁
  have hdeg : P.natDegree = 4 := natDegree_unitQuarticPoly b₃ b₂ b₁
  constructor
  · intro hpos
    obtain ⟨hm13, _, hbd, hdisc⟩ :=
      (isNonnegRealPoly_unitQuarticPoly_iff hb₂).mp hpos.isNonnegRealPoly
    rcases lt_or_eq_of_le hdisc with hdisc_lt | hdisc_eq
    · refine Or.inr ⟨?_, hb₂, hbd, hdisc_lt⟩
      rcases lt_or_eq_of_le hm13 with hgt | heq
      · exact hgt
      · exfalso
        have hb31 : b₃ = b₁ := by
          have hsq : (b₃ - b₁) ^ 2 ≤ 0 := by linarith
          exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
        have hp1 : 0 < P.eval 1 := hpos 1
        have hm1 : 0 < P.eval (-1) := hpos (-1)
        have hmul_pos : 0 < P.eval 1 * P.eval (-1) := mul_pos hp1 hm1
        have hmul_val : P.eval 1 * P.eval (-1) = -64 * b₃ ^ 2 := by
          simp only [P, eval_unitQuarticPoly, ← heq, hb31]
          ring1
        rw [hmul_val] at hmul_pos
        nlinarith [sq_nonneg b₃]
    · refine Or.inl ?_
      have hpos_mon :
          (X ^ 4 + C (4 * b₃) * X ^ 3 + C (6 * b₂) * X ^ 2 + C (4 * b₁) * X + C 1 :
            ℝ[X]).IsPosRealPoly := by
        simpa only [C_1, P, unitQuarticPoly_def] using hpos
      rw [isPosRealPoly_monic_quartic_iff, quarticDisc_unitQuartic, ← hdisc_eq, sub_self,
        mul_zero, lt_self_iff_false, false_and, false_or] at hpos_mon
      obtain ⟨hb1_syz, hb32_lt, hb0_syz⟩ := hpos_mon
      have hsq_one : (3 * b₂ - 2 * b₃ ^ 2) ^ 2 = 1 := by linear_combination -hb0_syz / 64
      have hpos_diff : 0 < 3 * b₂ - 2 * b₃ ^ 2 := by linarith [sq_nonneg b₃]
      have heq_one : 3 * b₂ - 2 * b₃ ^ 2 = 1 := by
        have hfac : (3 * b₂ - 2 * b₃ ^ 2 - 1) * (3 * b₂ - 2 * b₃ ^ 2 + 1) = 0 := by
          linear_combination hsq_one
        rcases mul_eq_zero.mp hfac with h1 | h2
        · linarith
        · linarith
      have hb3_b1 : b₃ = b₁ := by
        have h32 : 32 * b₁ = 32 * b₃ * (3 * b₂ - 2 * b₃ ^ 2) := by linear_combination hb1_syz
        rw [heq_one, mul_one] at h32
        linarith
      exact ⟨by linarith [sq_nonneg b₃], by linarith, by linarith, hb3_b1⟩
  · rintro (⟨_, hb₂_lt, hsyz, rfl⟩ | ⟨hm13, _, hbd, hdisc⟩)
    · have hb₂_eq : 6 * b₂ = 4 * b₃ ^ 2 + 2 := by linarith
      have hP_sq : P = (X ^ 2 + C (2 * b₃) * X + 1) ^ 2 := by
        simp only [P, unitQuarticPoly_def]
        rw [show C (6 * b₂) = C (4 * b₃ ^ 2 + 2) by rw [hb₂_eq]]
        simp only [C_add, C_mul, C_pow, C_ofNat]
        ring1
      have hb₃_sq : b₃ ^ 2 < 1 := by linarith
      rw [hP_sq]
      intro x
      simp only [eval_pow, eval_add, eval_mul, eval_X, eval_C, eval_one]
      have hpos_in : 0 < x ^ 2 + 2 * b₃ * x + 1 := by
        have hcomp : x ^ 2 + 2 * b₃ * x + 1 = (x + b₃) ^ 2 + (1 - b₃ ^ 2) := by ring1
        rw [hcomp]
        nlinarith [sq_nonneg (x + b₃)]
      exact pow_pos hpos_in 2
    · have hnonneg : P.IsNonnegRealPoly :=
        (isNonnegRealPoly_unitQuarticPoly_iff hb₂).mpr ⟨hm13.le, hb₂, hbd, hdisc.le⟩
      have hP_disc : P.quarticPolyDisc ≠ 0 := by
        rw [quarticPolyDisc_unitQuarticPoly]
        linarith
      exact isPosRealPoly_of_isNonnegRealPoly_of_quarticPolyDisc_ne_zero hdeg hnonneg hP_disc

end UnitQuartic

section Witnesses

/-- Boundary PSD-not-PD witness: `unitQuarticPoly 0 (-1 / 3) 0 = (X - 1) ^ 2 * (X + 1) ^ 2` is
pointwise non-negative on `ℝ` yet vanishes at `1`. -/
theorem unitQuarticPoly_zero_neg_third_zero_psd_not_pd :
    (unitQuarticPoly 0 (-1 / 3) 0).IsNonnegRealPoly ∧
      ¬ (unitQuarticPoly 0 (-1 / 3) 0).IsPosRealPoly := by
  refine ⟨(isNonnegRealPoly_unitQuarticPoly_iff (by norm_num)).mpr (by norm_num), fun hpos ↦ ?_⟩
  have h1 := hpos 1
  simp only [eval_unitQuarticPoly] at h1
  norm_num at h1

/-- Vanishing-discriminant PD witness: `unitQuarticPoly (1 / 2) (1 / 2) (1 / 2)` equals
`(X ^ 2 + X + 1) ^ 2`, so it is strictly positive everywhere on `ℝ` while its quartic
discriminant vanishes. -/
theorem unitQuarticPoly_half_half_half_pd_disc_zero :
    (unitQuarticPoly (1 / 2) (1 / 2) (1 / 2)).IsPosRealPoly ∧
      (unitQuarticPoly (1 / 2) (1 / 2) (1 / 2)).quarticPolyDisc = 0 := by
  refine ⟨(isPosRealPoly_unitQuarticPoly_iff (by norm_num)).mpr ?_, ?_⟩
  · left; norm_num
  · simp only [quarticPolyDisc_unitQuarticPoly]; norm_num

/-- Sharpness witness outside the `b₂ ≤ 1` regime: `unitQuarticPoly 0 2 0` equals
`(X ^ 2 + 1) ^ 2 + 10 * X ^ 2`, so it is strictly positive everywhere on `ℝ` even though `1 < 2`. -/
theorem unitQuarticPoly_zero_two_zero_pd :
    (unitQuarticPoly 0 2 0).IsPosRealPoly ∧ (1 : ℝ) < 2 := by
  refine ⟨fun x ↦ ?_, by norm_num⟩
  simp only [eval_unitQuarticPoly]
  have hid : x ^ 4 + 4 * 0 * x ^ 3 + 6 * 2 * x ^ 2 + 4 * 0 * x + 1 =
      (x ^ 2 + 1) ^ 2 + 10 * x ^ 2 := by ring1
  rw [hid]
  positivity

/-- Sharpness witness for `b₂ ≤ 1`: `unitQuarticPoly (-27 / 16) (101 / 48) (-27 / 16)` has
`1 < 101 / 48`, satisfies both the `(b₃ - b₁) ^ 2 ≤ 6 * b₂ + 2` and strict positive discriminant
inequalities, yet fails to be pointwise non-negative on `ℝ` (at `x = 1 / 3`). -/
theorem unitQuarticPoly_gt_one_not_psd :
    (1 : ℝ) < 101 / 48 ∧
      ((-27 / 16 : ℝ) - (-27 / 16)) ^ 2 ≤ 6 * (101 / 48) + 2 ∧
      27 * ((101 / 48 : ℝ) + 2 * (-27 / 16) * (101 / 48) * (-27 / 16) -
        (101 / 48) ^ 3 - (-27 / 16) ^ 2 - (-27 / 16) ^ 2) ^ 2 <
        (1 - 4 * (-27 / 16) * (-27 / 16) + 3 * (101 / 48) ^ 2) ^ 3 ∧
      ¬ (unitQuarticPoly (-27 / 16) (101 / 48) (-27 / 16)).IsNonnegRealPoly := by
  refine ⟨by norm_num, by norm_num, by norm_num, fun hnonneg ↦ ?_⟩
  have hval := hnonneg (1 / 3)
  simp only [eval_unitQuarticPoly] at hval
  norm_num at hval

/-- Discriminant-failure non-PSD witness: `unitQuarticPoly 1 0 0` satisfies
`(b₃ - b₁) ^ 2 ≤ 6 * b₂ + 2` yet fails the discriminant inequality and is not pointwise
non-negative on `ℝ`. -/
theorem unitQuarticPoly_one_zero_zero_not_psd :
    ((1 : ℝ) - 0) ^ 2 ≤ 6 * 0 + 2 ∧
      (1 - 4 * (1 : ℝ) * 0 + 3 * 0 ^ 2) ^ 3 <
        27 * ((0 : ℝ) + 2 * 1 * 0 * 0 - 0 ^ 3 - 0 ^ 2 - 1 ^ 2) ^ 2 ∧
      ¬ (unitQuarticPoly 1 0 0).IsNonnegRealPoly := by
  refine ⟨by norm_num, by norm_num, fun hnonneg ↦ ?_⟩
  have hval := hnonneg (-1)
  simp only [eval_unitQuarticPoly] at hval
  norm_num at hval

end Witnesses

end Polynomial
