module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic

import PaperLib.Algebra.Polynomial.RealNonnegative
import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Order

/-!
# Four-Square Lawrence Prism Representation for Univariate Quadratic Pencils

This module formalizes the four-square Lawrence prism matrix factorization for real univariate
polynomial quadratic pencils `A(t) + 2 B(t) u + C(t) u^2` that are globally nonnegative on
`ℝ × ℝ`:

1. **Singular determinant case (`A * C = B ^ 2`)**: proved via `EuclideanDomain.gcd` in `ℝ[X]`,
   squarefree/square coprime factorization, real root multiplicity parity (`IsNonnegRealPoly`),
   and the univariate sum-of-two-squares theorem
   (`Polynomial.exists_eq_add_sq_of_forall_eval_nonneg`).
2. **Nonsingular determinant case (`A * C - B ^ 2 ≠ 0`)**: proved by lifting to Hermitian
   `2 × 2` polynomial matrices over `ℂ[X]` and factoring `M = Fᴴᶜ * F` by strong induction on
   `(M.det).natDegree`, using `CFC.sqrt` + Euclidean reduction in the constant-determinant base
   case and complex root extraction + unitary congruence + division by `(X - C z₀)` /
   `(X - C (star z₀))` in the inductive step, followed by real/imaginary stacking.
3. **Coefficient, matrix, and pointwise forms**: `exists_four_sq_repr_of_quad_nonneg`,
   `exists_four_by_two_matrix_of_quad_nonneg`, and `exists_four_sq_eval_of_quad_nonneg`, together
   with degree bounds `(p k).natDegree ≤ m`, `(q k).natDegree ≤ m` and nontrivial positive and
   negative witnesses.

## Main declarations

* `Optimization.SumOfSquares.exists_four_sq_repr_of_quad_nonneg`,
  `Optimization.SumOfSquares.exists_four_by_two_matrix_of_quad_nonneg`,
  `Optimization.SumOfSquares.exists_four_sq_eval_of_quad_nonneg`,
  `Optimization.SumOfSquares.four_sq_lawrence_prism_pos_witness`,
  `Optimization.SumOfSquares.four_sq_lawrence_prism_neg_witness`.

## References

* Amir Ali Ahmadi, Grigoriy Blekherman, Pablo A. Parrilo, *Convex Ternary Quartics Are
  SOS-Convex*, arXiv:2404.14440 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Optimization.SumOfSquares

section FourSquareLawrencePrism

private def mat2 {α : Type*} (a b c d : α) : Matrix (Fin 2) (Fin 2) α :=
  Matrix.of fun i j ↦ if i = 0 then (if j = 0 then a else b) else (if j = 0 then c else d)

private lemma coeff_sq_two_mul_of_natDegree_le {g : Polynomial ℝ} {M : ℕ}
    (hg : g.natDegree ≤ M) : (g ^ 2).coeff (2 * M) = g.coeff M ^ 2 := by
  rw [sq, Polynomial.coeff_mul, Finset.sum_eq_single (M, M)]
  · rw [sq]
  · rintro ⟨a, b⟩ hab hne
    have hsum : a + b = 2 * M := Finset.mem_antidiagonal.mp hab
    have hgt : M < a ∨ M < b := by
      by_contra hle; push Not at hle; apply hne; ext <;> dsimp only <;> omega
    rcases hgt with ha | hb
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt ha), zero_mul]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hg.trans_lt hb), mul_zero]
  · intro hnot
    exact absurd (Finset.mem_antidiagonal.mpr (two_mul M).symm) hnot

private lemma natDegree_le_of_eq_sum_sq {s m : ℕ} {S : Polynomial ℝ} {f : Fin s → Polynomial ℝ}
    (hS : S.natDegree ≤ 2 * m) (heq : S = ∑ k : Fin s, f k ^ 2) :
    ∀ k : Fin s, (f k).natDegree ≤ m := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨k₁, hk₁⟩ := hnot
  let M : ℕ := Finset.univ.sup fun k : Fin s ↦ (f k).natDegree
  have hM_gt : m < M := hk₁.trans_le
    (Finset.le_sup (f := fun k : Fin s ↦ (f k).natDegree) (Finset.mem_univ k₁))
  obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup Finset.univ
    ⟨k₁, Finset.mem_univ k₁⟩ fun k : Fin s ↦ (f k).natDegree
  have hfk₀_ne : f k₀ ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hk₀; omega
  have hcoeff0 : S.coeff (2 * M) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hS.trans_lt (by omega))
  have hsum_coeff : S.coeff (2 * M) = ∑ k : Fin s, (f k).coeff M ^ 2 := by
    rw [heq, Polynomial.finsetSum_coeff]
    exact Finset.sum_congr rfl fun k _ ↦ coeff_sq_two_mul_of_natDegree_le
      (Finset.le_sup (f := fun j : Fin s ↦ (f j).natDegree) (Finset.mem_univ k))
  rw [hcoeff0, eq_comm] at hsum_coeff
  have hk₀_zero := sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg ((f k).coeff M)).mp hsum_coeff k₀
      (Finset.mem_univ k₀))
  rw [show M = (f k₀).natDegree from hk₀] at hk₀_zero
  exact Polynomial.leadingCoeff_ne_zero.mpr hfk₀_ne hk₀_zero

private lemma posSemidef_quadMatrix_of_quad_nonneg {A B C : Polynomial ℝ}
    (hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) (t : ℝ) :
    ((mat2 A B B C).map (Polynomial.eval t)).PosSemidef := by
  have hC : 0 ≤ C.eval t := by
    by_contra hlt
    push Not at hlt
    let c : ℝ := -C.eval t
    have hc : 0 < c := neg_pos.mpr hlt
    let u : ℝ := max 1 ((|A.eval t| + 2 * |B.eval t| + 1) / c)
    have hu1 : 1 ≤ u := le_max_left _ _
    have hu2 : (|A.eval t| + 2 * |B.eval t| + 1) / c ≤ u := le_max_right _ _
    have hcu : |A.eval t| + 2 * |B.eval t| + 1 ≤ c * u := by
      have h' := (div_le_iff₀ hc).mp hu2; linarith
    have hQu := hQ t u
    have hA_le : A.eval t ≤ |A.eval t| := le_abs_self _
    have hB_le : 2 * B.eval t * u ≤ 2 * |B.eval t| * u := by
      have : B.eval t ≤ |B.eval t| := le_abs_self _; nlinarith
    have hcu2 : (|A.eval t| + 2 * |B.eval t| + 1) * u ≤ c * u ^ 2 := by nlinarith
    have hu_sq : |A.eval t| + 1 ≤ (|A.eval t| + 1) * u := by nlinarith [abs_nonneg (A.eval t)]
    have hC_eq : C.eval t = -c := (neg_neg (C.eval t)).symm
    nlinarith [abs_nonneg (A.eval t), abs_nonneg (B.eval t)]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · rw [Matrix.isHermitian_iff_isSymm]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [mat2]
  · have hquad : star v ⬝ᵥ (((mat2 A B B C).map (Polynomial.eval t)) *ᵥ v) =
        A.eval t * v 0 ^ 2 + 2 * B.eval t * v 0 * v 1 + C.eval t * v 1 ^ 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.map_apply,
        mat2, Matrix.of_apply]
      simp; ring
    rw [hquad]
    by_cases hv0 : v 0 = 0
    · rw [hv0, zero_pow two_ne_zero, mul_zero, mul_zero, zero_mul, add_zero, zero_add]
      exact mul_nonneg hC (sq_nonneg _)
    · have h := mul_nonneg (sq_nonneg (v 0)) (hQ t (v 1 / v 0))
      have heq : v 0 ^ 2 * (A.eval t + 2 * B.eval t * (v 1 / v 0) +
          C.eval t * (v 1 / v 0) ^ 2) =
          A.eval t * v 0 ^ 2 + 2 * B.eval t * v 0 * v 1 + C.eval t * v 1 ^ 2 := by
        field_simp [hv0]
      rwa [← heq]

private lemma isNonneg_of_quad_nonneg {A B C : Polynomial ℝ}
    (hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) :
    (∀ t : ℝ, 0 ≤ A.eval t) ∧ (∀ t : ℝ, 0 ≤ C.eval t) := by
  have hpsd := posSemidef_quadMatrix_of_quad_nonneg hQ
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · simpa [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2] using
      (hpsd t).dotProduct_mulVec_nonneg ![1, 0]
  · simpa [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2] using
      (hpsd t).dotProduct_mulVec_nonneg ![0, 1]

private lemma isRelPrime_gcd_div {a b : Polynomial ℝ} (ha : a ≠ 0) :
    let d := EuclideanDomain.gcd a b
    let a' := a / d
    let b' := b / d
    a = d * a' ∧ b = d * b' ∧ IsRelPrime a' b' := by
  let d := EuclideanDomain.gcd a b
  have hd_ne : d ≠ 0 := fun hd0 ↦ ha (EuclideanDomain.gcd_eq_zero_iff.mp hd0).1
  obtain ⟨a', ha'⟩ := EuclideanDomain.gcd_dvd_left a b
  obtain ⟨b', hb'⟩ := EuclideanDomain.gcd_dvd_right a b
  have ha'_eq : a / d = a' := by rw [ha', mul_div_cancel_left₀ _ hd_ne]
  have hb'_eq : b / d = b' := by rw [hb', mul_div_cancel_left₀ _ hd_ne]
  refine ⟨by rw [ha'_eq, ← ha'], by rw [hb'_eq, ← hb'], fun k hk1 hk2 ↦ ?_⟩
  rw [ha'_eq] at hk1; rw [hb'_eq] at hk2
  have hdk : d * k ∣ d := EuclideanDomain.dvd_gcd
    (ha' ▸ mul_dvd_mul_left d hk1) (hb' ▸ mul_dvd_mul_left d hk2)
  rcases hdk with ⟨m, hm⟩
  exact isUnit_iff_dvd_one.mpr ⟨m, mul_left_cancel₀ hd_ne <| by
    calc d * 1 = d := mul_one d
      _ = d * k * m := hm
      _ = d * (k * m) := by ring⟩

private lemma exists_sq_of_isRelPrime_mul_eq_sq {g h b₀ : Polynomial ℝ}
    (hg : g ≠ 0) (hcop : IsRelPrime g h) (heq : g * h = b₀ ^ 2) :
    ∃ (u : ℝ) (s : Polynomial ℝ), u ≠ 0 ∧ s ≠ 0 ∧ g = Polynomial.C u * s ^ 2 := by
  let s := EuclideanDomain.gcd g b₀
  have hs_ne : s ≠ 0 := fun hs0 ↦ hg (EuclideanDomain.gcd_eq_zero_iff.mp hs0).1
  obtain ⟨hg', hb', hcop_g'_b'⟩ := isRelPrime_gcd_div (b := b₀) hg
  set g' := g / s
  set b' := b₀ / s
  have hmul : g' * h = s * b' ^ 2 := mul_left_cancel₀ hs_ne <| by
    calc s * (g' * h) = (s * g') * h := by ring
      _ = g * h := by rw [← hg']
      _ = b₀ ^ 2 := heq
      _ = (s * b') ^ 2 := by rw [← hb']
      _ = s * (s * b' ^ 2) := by ring
  have hg'_dvd_s : g' ∣ s :=
    (hcop_g'_b'.pow_right (n := 2)).dvd_of_dvd_mul_right ⟨h, hmul.symm⟩
  have hs_dvd_g' : s ∣ g' :=
    (hcop.of_dvd_left (EuclideanDomain.gcd_dvd_left g b₀)).dvd_of_dvd_mul_right ⟨b' ^ 2, hmul⟩
  obtain ⟨uP, huP⟩ := hs_dvd_g'
  obtain ⟨vP, hvP⟩ := hg'_dvd_s
  have huv : uP * vP = 1 := mul_left_cancel₀ hs_ne <| by
    calc s * (uP * vP) = (s * uP) * vP := by ring
      _ = g' * vP := by rw [← huP]
      _ = s := hvP.symm
      _ = s * 1 := (mul_one s).symm
  have huP_unit : IsUnit uP := ⟨⟨uP, vP, huv, by rw [mul_comm, huv]⟩, rfl⟩
  obtain ⟨u, -, hu_eq⟩ := Polynomial.isUnit_iff.mp huP_unit
  rw [← hu_eq] at huP huP_unit
  refine ⟨u, s, Polynomial.C_ne_zero.mp huP_unit.ne_zero, hs_ne, ?_⟩
  rw [hg', huP]; ring

private lemma pos_of_factor_nonneg {P f s : Polynomial ℝ} {u : ℝ}
    (hP_ne : P ≠ 0) (hP0 : ∀ t : ℝ, 0 ≤ P.eval t) (hf_mon : f.Monic)
    (hfac : P = f * (Polynomial.C u * s ^ 2)) : 0 < u := by
  have hlc_pos : 0 < P.leadingCoeff :=
    (Polynomial.isNonnegRealPoly_iff.mpr hP0).leadingCoeff_pos hP_ne
  rw [hfac, Polynomial.leadingCoeff_mul, hf_mon.leadingCoeff, one_mul,
    Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_pow] at hlc_pos
  exact pos_of_mul_pos_left hlc_pos (sq_nonneg s.leadingCoeff)

private lemma lawrence_prism_det_zero {A B C : Polynomial ℝ}
    (hA0 : ∀ t : ℝ, 0 ≤ A.eval t) (hC0 : ∀ t : ℝ, 0 ≤ C.eval t)
    (hdet0 : A * C - B ^ 2 = 0) :
    ∃ p q : Fin 4 → Polynomial ℝ,
      A = ∑ k : Fin 4, p k ^ 2 ∧ B = ∑ k : Fin 4, p k * q k ∧ C = ∑ k : Fin 4, q k ^ 2 := by
  have hAC : A * C = B ^ 2 := sub_eq_zero.mp hdet0
  by_cases hA_eq : A = 0
  · subst hA_eq
    have hB0 : B = 0 := by simpa using hAC.symm
    subst hB0
    obtain ⟨c₁, c₂, rfl⟩ := Polynomial.exists_eq_add_sq_of_forall_eval_nonneg hC0
    refine ⟨fun _ ↦ 0, fun k ↦ if k = 0 then c₁ else if k = 1 then c₂ else 0,
      by simp, by simp, by simp [Fin.sum_univ_four]⟩
  · by_cases hC_eq : C = 0
    · subst hC_eq
      have hB0 : B = 0 := by simpa using hAC.symm
      subst hB0
      obtain ⟨a₁, a₂, rfl⟩ := Polynomial.exists_eq_add_sq_of_forall_eval_nonneg hA0
      refine ⟨fun k ↦ if k = 0 then a₁ else if k = 1 then a₂ else 0, fun _ ↦ 0,
        by simp [Fin.sum_univ_four], by simp, by simp⟩
    · let d₀ := EuclideanDomain.gcd A C
      let f := normalize d₀
      have hf_ne : f ≠ 0 := fun hf0 ↦
        hA_eq (EuclideanDomain.gcd_eq_zero_iff.mp (normalize_eq_zero.mp hf0)).1
      have hf_mon : f.Monic := Polynomial.monic_normalize fun h0 ↦
        hA_eq (EuclideanDomain.gcd_eq_zero_iff.mp h0).1
      have hf_dvd_A : f ∣ A := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left A C)
      have hf_dvd_C : f ∣ C := normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_right A C)
      obtain ⟨g, hg⟩ := hf_dvd_A
      obtain ⟨h, hh⟩ := hf_dvd_C
      have hg_ne : g ≠ 0 := fun hg0 ↦ hA_eq (by simp [hg, hg0])
      have hh_ne : h ≠ 0 := fun hh0 ↦ hC_eq (by simp [hh, hh0])
      have hcop_gh : IsRelPrime g h := fun k hk1 hk2 ↦ by
        have hdk : f * k ∣ d₀ :=
          EuclideanDomain.dvd_gcd (hg ▸ mul_dvd_mul_left f hk1) (hh ▸ mul_dvd_mul_left f hk2)
        have hfk : f * k ∣ f := hdk.trans (associated_normalize d₀).dvd
        rcases hfk with ⟨m, hm⟩
        exact isUnit_iff_dvd_one.mpr ⟨m, mul_left_cancel₀ hf_ne <| by
          calc f * 1 = f := mul_one f
            _ = f * k * m := hm
            _ = f * (k * m) := by ring⟩
      have hf_dvd_B : f ∣ B := by
        let d := EuclideanDomain.gcd f B
        have hd_ne : d ≠ 0 := fun hd0 ↦ hf_ne (EuclideanDomain.gcd_eq_zero_iff.mp hd0).1
        obtain ⟨hf', hB', hcop_d⟩ := isRelPrime_gcd_div (b := B) hf_ne
        set f' := f / d
        set B' := B / d
        have hf'₁ : f = d * f' := hf'
        have hB'₁ : B = d * B' := hB'
        have hf'_dvd : f' ^ 2 ∣ B' ^ 2 := by
          refine ⟨g * h, mul_left_cancel₀ (pow_ne_zero 2 hd_ne) ?_⟩
          calc d ^ 2 * B' ^ 2 = (d * B') ^ 2 := by ring
            _ = B ^ 2 := by rw [← hB'₁]
            _ = A * C := hAC.symm
            _ = (f * g) * (f * h) := by rw [hg, hh]
            _ = (d * f') ^ 2 * (g * h) := by rw [hf'₁]; ring
            _ = d ^ 2 * (f' ^ 2 * (g * h)) := by ring
        have hf'_sq_unit : IsUnit (f' ^ 2) := isUnit_iff_dvd_one.mpr <|
          ((hcop_d.pow_right (n := 2)).pow_left (m := 2)).dvd_of_dvd_mul_left
            (by simpa using hf'_dvd)
        have hf'_unit : IsUnit f' :=
          isUnit_of_dvd_one (dvd_trans ⟨f', sq f'⟩ (isUnit_iff_dvd_one.mp hf'_sq_unit))
        obtain ⟨k, hk⟩ := isUnit_iff_dvd_one.mp hf'_unit
        exact ⟨k * B', by
          calc B = d * B' := hB'₁
            _ = d * (f' * k) * B' := by rw [← hk, mul_one]
            _ = (d * f') * (k * B') := by ring
            _ = f * (k * B') := by rw [← hf'₁]⟩
      obtain ⟨b₀, hb₀⟩ := hf_dvd_B
      have hgh_eq : g * h = b₀ ^ 2 := mul_left_cancel₀ (pow_ne_zero 2 hf_ne) <| by
        calc f ^ 2 * (g * h) = (f * g) * (f * h) := by ring
          _ = A * C := by rw [← hg, ← hh]
          _ = B ^ 2 := hAC
          _ = (f * b₀) ^ 2 := by rw [hb₀]
          _ = f ^ 2 * b₀ ^ 2 := by ring
      obtain ⟨u₁, s₁, hu₁_ne, hs₁_ne, hgs₁⟩ :=
        exists_sq_of_isRelPrime_mul_eq_sq hg_ne hcop_gh hgh_eq
      obtain ⟨u₂, s₂, hu₂_ne, hs₂_ne, hhs₂⟩ :=
        exists_sq_of_isRelPrime_mul_eq_sq hh_ne hcop_gh.symm (by rw [mul_comm, hgh_eq])
      have hu₁_pos : 0 < u₁ := pos_of_factor_nonneg hA_eq hA0 hf_mon (by rw [hg, hgs₁])
      have hu₂_pos : 0 < u₂ := pos_of_factor_nonneg hC_eq hC0 hf_mon (by rw [hh, hhs₂])
      have hf_even_mult : ∀ r : ℝ, Even (f.rootMultiplicity r) := fun r ↦ by
        have hAmult := (Polynomial.isNonnegRealPoly_iff.mpr hA0).even_rootMultiplicity hA_eq r
        have hg_ne' : Polynomial.C u₁ * s₁ ^ 2 ≠ 0 :=
          mul_ne_zero (Polynomial.C_ne_zero.mpr hu₁_ne) (pow_ne_zero 2 hs₁_ne)
        rw [hg, hgs₁, Polynomial.rootMultiplicity_mul (mul_ne_zero hf_ne hg_ne'),
          Polynomial.rootMultiplicity_mul hg_ne', Polynomial.rootMultiplicity_C, zero_add,
          sq, Polynomial.rootMultiplicity_mul (mul_ne_zero hs₁_ne hs₁_ne)] at hAmult
        obtain ⟨k, hk⟩ := hAmult
        exact ⟨k - s₁.rootMultiplicity r, by omega⟩
      have hf_even_deg : Even f.natDegree := by
        by_contra hodd
        obtain ⟨r, hr⟩ := Polynomial.exists_odd_rootMultiplicity_of_odd_natDegree
          (Nat.not_even_iff_odd.mp hodd)
        exact Nat.not_even_iff_odd.mpr hr (hf_even_mult r)
      have h4 : f = 0 ∨ (0 < f.leadingCoeff ∧ Even f.natDegree ∧
          ∀ r : ℝ, Even (f.rootMultiplicity r)) :=
        Or.inr ⟨by rw [hf_mon.leadingCoeff]; exact zero_lt_one, hf_even_deg, hf_even_mult⟩
      have hf_nonneg : ∀ t : ℝ, 0 ≤ f.eval t :=
        ((Polynomial.forall_eval_nonneg_tfae f).out 1 4).mpr h4
      obtain ⟨r₁, r₂, hfr⟩ := Polynomial.exists_eq_add_sq_of_forall_eval_nonneg hf_nonneg
      have hb₀_sq : b₀ ^ 2 = (Polynomial.C (Real.sqrt u₁ * Real.sqrt u₂) * s₁ * s₂) ^ 2 := by
        have hu1 : Polynomial.C u₁ = Polynomial.C (Real.sqrt u₁) ^ 2 := by
          rw [← Polynomial.C_pow, Real.sq_sqrt hu₁_pos.le]
        have hu2 : Polynomial.C u₂ = Polynomial.C (Real.sqrt u₂) ^ 2 := by
          rw [← Polynomial.C_pow, Real.sq_sqrt hu₂_pos.le]
        rw [← hgh_eq, hgs₁, hhs₂, hu1, hu2, Polynomial.C_mul]
        ring
      let ε : ℝ := if b₀ = Polynomial.C (Real.sqrt u₁ * Real.sqrt u₂) * s₁ * s₂ then 1 else -1
      have hε_sq : ε ^ 2 = 1 := by dsimp [ε]; split_ifs <;> norm_num
      have hb₀_eq : b₀ = Polynomial.C (ε * (Real.sqrt u₁ * Real.sqrt u₂)) * s₁ * s₂ := by
        by_cases hpos : b₀ = Polynomial.C (Real.sqrt u₁ * Real.sqrt u₂) * s₁ * s₂
        · simp only [ε, hpos, ↓reduceIte, one_mul]
        · have hneg := (sq_eq_sq_iff_eq_or_eq_neg.mp hb₀_sq).resolve_left hpos
          simp only [ε, hpos, ↓reduceIte, neg_mul, one_mul, Polynomial.C_neg]
          rw [hneg]
      let p : Fin 4 → Polynomial ℝ := fun k ↦ match k with
        | 0 => Polynomial.C (Real.sqrt u₁) * s₁ * r₁
        | 1 => Polynomial.C (Real.sqrt u₁) * s₁ * r₂
        | 2 => 0
        | 3 => 0
      let q : Fin 4 → Polynomial ℝ := fun k ↦ match k with
        | 0 => Polynomial.C (ε * Real.sqrt u₂) * s₂ * r₁
        | 1 => Polynomial.C (ε * Real.sqrt u₂) * s₂ * r₂
        | 2 => 0
        | 3 => 0
      refine ⟨p, q, ?_, ?_, ?_⟩
      · rw [Fin.sum_univ_four]
        change A = (Polynomial.C (Real.sqrt u₁) * s₁ * r₁) ^ 2 +
            (Polynomial.C (Real.sqrt u₁) * s₁ * r₂) ^ 2 + 0 ^ 2 + 0 ^ 2
        have hu1 : Polynomial.C u₁ = Polynomial.C (Real.sqrt u₁) ^ 2 := by
          rw [← Polynomial.C_pow, Real.sq_sqrt hu₁_pos.le]
        rw [hg, hgs₁, hfr, hu1]; ring
      · rw [Fin.sum_univ_four]
        change B = Polynomial.C (Real.sqrt u₁) * s₁ * r₁ *
            (Polynomial.C (ε * Real.sqrt u₂) * s₂ * r₁) +
            Polynomial.C (Real.sqrt u₁) * s₁ * r₂ *
            (Polynomial.C (ε * Real.sqrt u₂) * s₂ * r₂) + 0 * 0 + 0 * 0
        rw [hb₀, hb₀_eq, hfr, Polynomial.C_mul, Polynomial.C_mul, Polynomial.C_mul]; ring
      · rw [Fin.sum_univ_four]
        change C = (Polynomial.C (ε * Real.sqrt u₂) * s₂ * r₁) ^ 2 +
            (Polynomial.C (ε * Real.sqrt u₂) * s₂ * r₂) ^ 2 + 0 ^ 2 + 0 ^ 2
        have hC_sq : Polynomial.C (ε * Real.sqrt u₂) ^ 2 = Polynomial.C u₂ := by
          rw [← Polynomial.C_pow, mul_pow, hε_sq, one_mul, Real.sq_sqrt hu₂_pos.le]
        rw [hh, hhs₂, hfr, ← hC_sq]; ring

private noncomputable def polyConj : Polynomial ℂ →+* Polynomial ℂ :=
  Polynomial.mapRingHom (starRingEnd ℂ)

private lemma polyConj_polyConj (p : Polynomial ℂ) : polyConj (polyConj p) = p := by
  dsimp only [polyConj]; rw [Polynomial.coe_mapRingHom, Polynomial.map_map]; simp

private lemma polyConj_C (z : ℂ) : polyConj (Polynomial.C z) = Polynomial.C (star z) := by
  simp [polyConj]

private lemma polyConj_X_sub_C (z : ℂ) :
    polyConj (Polynomial.X - Polynomial.C z) = Polynomial.X - Polynomial.C (star z) := by
  simp [polyConj]

private lemma natDegree_polyConj (p : Polynomial ℂ) : (polyConj p).natDegree = p.natDegree :=
  Polynomial.natDegree_map _

private lemma eval_polyConj (p : Polynomial ℂ) (z : ℂ) :
    (polyConj p).eval z = star (p.eval (star z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.eval_add, hp, hq, star_add]
  | monomial n a =>
    simp only [polyConj, Polynomial.coe_mapRingHom, Polynomial.map_monomial,
      Polynomial.eval_monomial, starRingEnd_apply, star_mul', star_pow, star_star]

private lemma eval_polyConj_ofReal (p : Polynomial ℂ) (t : ℝ) :
    (polyConj p).eval (t : ℂ) = star (p.eval (t : ℂ)) := by
  rw [eval_polyConj]; simp

private noncomputable def rePoly (p : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).re

private noncomputable def imPoly (p : Polynomial ℂ) : Polynomial ℝ :=
  ∑ k ∈ p.support, Polynomial.monomial k (p.coeff k).im

private lemma rePoly_coeff (p : Polynomial ℂ) (n : ℕ) : (rePoly p).coeff n = (p.coeff n).re := by
  classical
  dsimp only [rePoly]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma imPoly_coeff (p : Polynomial ℂ) (n : ℕ) : (imPoly p).coeff n = (p.coeff n).im := by
  classical
  dsimp only [imPoly]
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_monomial_apply]
  rw [Finset.sum_ite_eq]
  by_cases hn : n ∈ p.support
  · simp [hn]
  · simp [hn, Polynomial.notMem_support_iff.mp hn]

private lemma rePoly_add_I_mul_imPoly (p : Polynomial ℂ) :
    (rePoly p).map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * (imPoly p).map (algebraMap ℝ ℂ) =
      p := by
  ext n
  simp only [Polynomial.coeff_add, Polynomial.coeff_map, Polynomial.coeff_C_mul,
    rePoly_coeff, imPoly_coeff, Algebra.algebraMap_eq_smul_one, Complex.real_smul, mul_one]
  rw [mul_comm Complex.I _]
  exact Complex.re_add_im (p.coeff n)

private lemma eq_map_rePoly_of_polyConj_eq {p : Polynomial ℂ} (hp : polyConj p = p) :
    p = (rePoly p).map (algebraMap ℝ ℂ) := by
  ext n
  have hcoeff := congrArg (fun q : Polynomial ℂ ↦ q.coeff n) hp
  simp only [polyConj, Polynomial.coe_mapRingHom, Polynomial.coeff_map, starRingEnd_apply] at hcoeff
  have him : (p.coeff n).im = 0 := Complex.conj_eq_iff_im.mp hcoeff
  simp only [Polynomial.coeff_map, rePoly_coeff, Algebra.algebraMap_eq_smul_one,
    Complex.real_smul, mul_one]
  exact Complex.ext rfl (by simpa using him)

private lemma rePoly_real_add_I_mul (x y : Polynomial ℝ) :
    rePoly (x.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * y.map (algebraMap ℝ ℂ)) = x := by
  ext n; simp [rePoly_coeff]

private noncomputable def polyMatConj {m n : Type*}
    (P : Matrix m n (Polynomial ℂ)) : Matrix n m (Polynomial ℂ) :=
  Pᵀ.map polyConj

private lemma polyMatConj_apply {m n : Type*} (P : Matrix m n (Polynomial ℂ)) (i : n) (j : m) :
    polyMatConj P i j = polyConj (P j i) := rfl

private lemma polyMatConj_conj {m n : Type*} (P : Matrix m n (Polynomial ℂ)) :
    polyMatConj (polyMatConj P) = P := by
  refine Matrix.ext fun i j ↦ ?_; simp [polyMatConj_apply, polyConj_polyConj]

private lemma polyMatConj_mul {m n k : Type*} [Fintype n]
    (P : Matrix m n (Polynomial ℂ)) (Q : Matrix n k (Polynomial ℂ)) :
    polyMatConj (P * Q) = polyMatConj Q * polyMatConj P := by
  refine Matrix.ext fun i j ↦ ?_
  rw [polyMatConj_apply, Matrix.mul_apply, map_sum]
  simp_rw [map_mul, mul_comm (polyConj (P j _))]
  rfl

private lemma polyMatConj_one {m : Type*} [DecidableEq m] :
    polyMatConj (1 : Matrix m m (Polynomial ℂ)) = 1 := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases h : i = j
  · subst h; simp [polyMatConj_apply]
  · simp [polyMatConj_apply, h, Ne.symm h]

private lemma polyMatConj_map_C {m n : Type*} (U : Matrix m n ℂ) :
    polyMatConj (U.map (Polynomial.C : ℂ →+* Polynomial ℂ)) =
      Uᴴ.map (Polynomial.C : ℂ →+* Polynomial ℂ) := by
  refine Matrix.ext fun i j ↦ ?_; simp [polyMatConj_apply, polyConj_C]

private lemma map_eval_polyMatConj_ofReal {m n : Type*} (P : Matrix m n (Polynomial ℂ)) (t : ℝ) :
    (polyMatConj P).map (Polynomial.eval (t : ℂ)) = (P.map (Polynomial.eval (t : ℂ)))ᴴ := by
  refine Matrix.ext fun i j ↦ ?_; simp [polyMatConj_apply, eval_polyConj_ofReal]

private lemma map_eval_mul {m n k : Type*} [Fintype n] (z : ℂ)
    (A : Matrix m n (Polynomial ℂ)) (B : Matrix n k (Polynomial ℂ)) :
    (A * B).map (Polynomial.eval z) = A.map (Polynomial.eval z) * B.map (Polynomial.eval z) := by
  refine Matrix.ext fun i j ↦ ?_
  simp only [Matrix.map_apply, Matrix.mul_apply]
  change Polynomial.evalRingHom z (∑ r, A i r * B r j) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp

private lemma det_polyMatConj {m : Type*} [Fintype m] [DecidableEq m]
    (P : Matrix m m (Polynomial ℂ)) : (polyMatConj P).det = polyConj P.det := by
  change Matrix.det (polyConj.mapMatrix Pᵀ) = polyConj P.det
  rw [← polyConj.map_det Pᵀ, Matrix.det_transpose]

private lemma base_det_const_pos {M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (hH : polyMatConj M = M) (hdet : M.det ≠ 0) (hdeg0 : M.det.natDegree = 0)
    (hpsd : ∀ t : ℝ, (M.map (Polynomial.eval (t : ℂ))).PosSemidef) :
    ∃ c : ℝ, 0 < c ∧ M.det = Polynomial.C (c : ℂ) := by
  have hconj : polyConj M.det = M.det := by rw [← det_polyMatConj, hH]
  have hdet_eq : M.det = (rePoly M.det).map (algebraMap ℝ ℂ) :=
    eq_map_rePoly_of_polyConj_eq hconj
  have hre_ne : rePoly M.det ≠ 0 := fun h0 ↦ hdet (by rw [hdet_eq, h0, Polynomial.map_zero])
  have hre_C : rePoly M.det = Polynomial.C ((rePoly M.det).coeff 0) :=
    Polynomial.eq_C_of_natDegree_eq_zero (by rwa [hdet_eq, Polynomial.natDegree_map] at hdeg0)
  have hdet0 := (hpsd 0).det_nonneg
  have hev : (M.map (Polynomial.eval ((0 : ℝ) : ℂ))).det = ((rePoly M.det).coeff 0 : ℂ) := by
    have hM0 : (M.map (Polynomial.eval ((0 : ℝ) : ℂ))).det =
        (M.det).eval ((0 : ℝ) : ℂ) := by
      change Matrix.det ((Polynomial.evalRingHom ((0 : ℝ) : ℂ)).mapMatrix M) =
        (Polynomial.evalRingHom ((0 : ℝ) : ℂ)) M.det
      exact ((Polynomial.evalRingHom ((0 : ℝ) : ℂ)).map_det M).symm
    conv_lhs => rw [hM0, hdet_eq, hre_C, Polynomial.map_C, Polynomial.eval_C]
    rfl
  rw [hev, RCLike.nonneg_iff] at hdet0
  have hc_ne : (rePoly M.det).coeff 0 ≠ 0 := fun h0 ↦ hre_ne (by rw [hre_C, h0, Polynomial.C_0])
  refine ⟨(rePoly M.det).coeff 0, lt_of_le_of_ne (by simpa using hdet0.1) hc_ne.symm, ?_⟩
  conv_lhs => rw [hdet_eq, hre_C, Polynomial.map_C]
  rfl

private lemma complex_psd_const_factor {Q : Matrix (Fin 2) (Fin 2) ℂ} (hQ : Q.PosSemidef) :
    ∃ F : Matrix (Fin 2) (Fin 2) ℂ, Q = Fᴴ * F := by
  classical
  open scoped MatrixOrder in
  let R := CFC.sqrt Q
  have hR_psd : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Q)
  refine ⟨R, ?_⟩
  rw [hR_psd.isHermitian.eq, CFC.sqrt_mul_sqrt_self Q hQ.nonneg]

private lemma det_const_reduce_step {c : ℝ}
    (M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ))
    (hH : polyMatConj M = M) (hdet_c : M.det = Polynomial.C (c : ℂ))
    (hpsd : ∀ t : ℝ, (M.map (Polynomial.eval (t : ℂ))).PosSemidef)
    (hM11_ne : M 1 1 ≠ 0) (hle : (M 1 1).natDegree ≤ (M 0 0).natDegree)
    (hpos : 1 ≤ (M 0 0).natDegree) (hc_pos : 0 < c) :
    ∃ M' Uinv : Matrix (Fin 2) (Fin 2) (Polynomial ℂ),
      polyMatConj M' = M' ∧ M'.det = M.det ∧
        (∀ t : ℝ, (M'.map (Polynomial.eval (t : ℂ))).PosSemidef) ∧
        M = polyMatConj Uinv * M' * Uinv ∧
        (M' 0 0).natDegree < (M 0 0).natDegree ∧ M' 1 1 = M 1 1 := by
  let q : Polynomial ℂ := M 0 1 / M 1 1
  let r : Polynomial ℂ := M 0 1 % M 1 1
  have hdiv : M 1 1 * q + r = M 0 1 := by
    simpa [mul_comm] using EuclideanDomain.div_add_mod (M 0 1) (M 1 1)
  let U := mat2 (1 : Polynomial ℂ) 0 (-polyConj q) 1
  let Uinv := mat2 (1 : Polynomial ℂ) 0 (polyConj q) 1
  have hUU : U * Uinv = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [U, Uinv, mat2, Matrix.mul_apply, Fin.sum_univ_two]
  let M' : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := polyMatConj U * M * U
  have hM'_H : polyMatConj M' = M' := by
    dsimp only [M']; rw [polyMatConj_mul, polyMatConj_mul, polyMatConj_conj, hH, Matrix.mul_assoc]
  have hM'_det : M'.det = M.det := by
    dsimp only [M']; rw [Matrix.det_mul, Matrix.det_mul, det_polyMatConj]
    have hU_det : U.det = 1 := by simp [U, mat2, Matrix.det_fin_two]
    rw [hU_det, map_one, one_mul, mul_one]
  have hM'_psd : ∀ t : ℝ, (M'.map (Polynomial.eval (t : ℂ))).PosSemidef := fun t ↦ by
    have hmap : M'.map (Polynomial.eval (t : ℂ)) =
        (U.map (Polynomial.eval (t : ℂ)))ᴴ * M.map (Polynomial.eval (t : ℂ)) *
          U.map (Polynomial.eval (t : ℂ)) := by
      dsimp only [M']; rw [map_eval_mul, map_eval_mul, map_eval_polyMatConj_ofReal]
    rw [hmap]; exact (hpsd t).conjTranspose_mul_mul_same _
  have hM'01 : M' 0 1 = r := by
    have h01 : M' 0 1 = M 0 1 - q * M 1 1 := by
      simp only [M', Matrix.mul_apply, Fin.sum_univ_two, polyMatConj_apply, U, mat2,
        Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero, map_one,
        map_neg, polyConj_polyConj]
      ring
    rw [h01]; exact sub_eq_of_eq_add' (by rw [← hdiv]; ring)
  have hM'11 : M' 1 1 = M 1 1 := by
    simp only [M', Matrix.mul_apply, Fin.sum_univ_two, polyMatConj_apply, U, mat2,
      Matrix.of_apply, Fin.isValue, one_ne_zero, ↓reduceIte, map_zero, map_one]
    ring
  have hM'10 : M' 1 0 = polyConj r := by
    have h := congrFun (congrFun hM'_H 1) 0; simpa [polyMatConj_apply, hM'01] using h.symm
  have hM'_det_eq : M' 0 0 * M 1 1 = r * polyConj r + Polynomial.C (c : ℂ) := by
    have h := hM'_det.trans hdet_c
    rw [Matrix.det_fin_two, hM'01, hM'10, hM'11] at h
    rw [sub_eq_iff_eq_add.mp h, add_comm]
  have hM'00_ne : M' 0 0 ≠ 0 := by
    intro h0
    have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hM'_det_eq
    rw [h0, zero_mul, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, eval_polyConj, star_zero] at hev
    have hre := congrArg Complex.re hev
    have hn : 0 ≤ (r.eval 0 * star (r.eval 0)).re := by
      rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      exact Complex.normSq_nonneg _
    simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hre
    linarith
  have hM'00_lt : (M' 0 0).natDegree < (M 0 0).natDegree := by
    by_cases hr0 : r = 0
    · rw [hr0, zero_mul, zero_add] at hM'_det_eq
      have hdeg_prod := Polynomial.natDegree_mul hM'00_ne hM11_ne
      rw [hM'_det_eq, Polynomial.natDegree_C] at hdeg_prod; omega
    · have hr_lt : r.natDegree < (M 1 1).natDegree := by
        have hlt := Polynomial.degree_mod_lt (M 0 1) hM11_ne
        change r.degree < (M 1 1).degree at hlt
        rwa [Polynomial.degree_eq_natDegree hr0, Polynomial.degree_eq_natDegree hM11_ne,
          Nat.cast_lt] at hlt
      have hdeg_prod := Polynomial.natDegree_mul hM'00_ne hM11_ne
      rw [hM'_det_eq] at hdeg_prod
      have hle_rhs : (r * polyConj r + Polynomial.C (c : ℂ)).natDegree ≤ 2 * r.natDegree := by
        refine (Polynomial.natDegree_add_le _ _).trans ?_
        rw [Polynomial.natDegree_C, Nat.max_zero]
        have hrc_ne : polyConj r ≠ 0 := fun h0 ↦ hr0 <| by
          have h' := congrArg polyConj h0; rwa [polyConj_polyConj, map_zero] at h'
        rw [Polynomial.natDegree_mul hr0 hrc_ne, natDegree_polyConj, two_mul]
      omega
  refine ⟨M', Uinv, hM'_H, hM'_det, hM'_psd, ?_, hM'00_lt, hM'11⟩
  calc M = 1 * M * 1 := by simp
    _ = (polyMatConj Uinv * polyMatConj U) * M * (U * Uinv) := by
        rw [← polyMatConj_mul, hUU, polyMatConj_one]
    _ = polyMatConj Uinv * M' * Uinv := by simp only [M', Matrix.mul_assoc]

private lemma complex_factor_of_det_const_step {n : ℕ} :
    ∀ M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ),
      (M 0 0).natDegree + (M 1 1).natDegree ≤ n →
      polyMatConj M = M → M.det ≠ 0 → M.det.natDegree = 0 →
      (∀ t : ℝ, (M.map (Polynomial.eval (t : ℂ))).PosSemidef) →
      ∃ F : Matrix (Fin 2) (Fin 2) (Polynomial ℂ), M = polyMatConj F * F := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hn hH hdet hdeg0 hpsd
    obtain ⟨c, hc_pos, hc_eq⟩ := base_det_const_pos hH hdet hdeg0 hpsd
    have hM10 : M 1 0 = polyConj (M 0 1) := by
      have h := congrFun (congrFun hH 1) 0; simpa [polyMatConj_apply] using h.symm
    have hdet_eq : M 0 0 * M 1 1 = M 0 1 * polyConj (M 0 1) + Polynomial.C (c : ℂ) := by
      have h := hc_eq; rw [Matrix.det_fin_two, hM10] at h
      rw [sub_eq_iff_eq_add.mp h, add_comm]
    have hprod_ne : M 0 0 * M 1 1 ≠ 0 := by
      intro h0
      have hev := congrArg (fun p : Polynomial ℂ ↦ p.eval 0) hdet_eq
      rw [h0, Polynomial.eval_zero, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        eval_polyConj, star_zero] at hev
      have hre := congrArg Complex.re hev
      have hn0 : 0 ≤ ((M 0 1).eval 0 * star ((M 0 1).eval 0)).re := by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        exact Complex.normSq_nonneg _
      simp only [Complex.zero_re, Complex.add_re, Complex.ofReal_re] at hre; linarith
    have hM00_ne : M 0 0 ≠ 0 := left_ne_zero_of_mul hprod_ne
    have hM11_ne : M 1 1 ≠ 0 := right_ne_zero_of_mul hprod_ne
    by_cases hsum0 : (M 0 0).natDegree + (M 1 1).natDegree = 0
    · have hd00 : (M 0 0).natDegree = 0 := by omega
      have hd11 : (M 1 1).natDegree = 0 := by omega
      have hM00_C := Polynomial.eq_C_of_natDegree_eq_zero hd00
      have hM11_C := Polynomial.eq_C_of_natDegree_eq_zero hd11
      have hM01_deg0 : (M 0 1).natDegree = 0 := by
        by_cases h01 : M 0 1 = 0
        · simp [h01]
        · have hmul_C : M 0 1 * polyConj (M 0 1) =
              Polynomial.C ((M 0 0).coeff 0 * (M 1 1).coeff 0 - (c : ℂ)) := by
            rw [eq_sub_of_add_eq hdet_eq.symm]
            conv_lhs => rw [hM00_C, hM11_C]
            rw [← Polynomial.C_mul, ← Polynomial.C_sub]
          have hdeg_lhs := Polynomial.natDegree_mul h01 fun h ↦ h01 <| by
            have h' := congrArg polyConj h; rwa [polyConj_polyConj, map_zero] at h'
          rw [hmul_C, Polynomial.natDegree_C, natDegree_polyConj] at hdeg_lhs; omega
      have hM10_deg0 : (M 1 0).natDegree = 0 := by rw [hM10, natDegree_polyConj, hM01_deg0]
      let Q : Matrix (Fin 2) (Fin 2) ℂ := M.map (Polynomial.eval 0)
      have hQ_eq : M = Q.map Polynomial.C := by
        refine Matrix.ext fun i j ↦ ?_
        have hij : (M i j).natDegree = 0 := by fin_cases i <;> fin_cases j <;> assumption
        have hMij : M i j = Polynomial.C ((M i j).eval 0) := by
          have hC := Polynomial.eq_C_of_natDegree_eq_zero hij
          nth_rw 1 [hC]
          nth_rw 2 [hC]
          simp
        simpa [Q] using hMij
      obtain ⟨F₀, hF₀⟩ := complex_psd_const_factor (hpsd 0)
      refine ⟨F₀.map Polynomial.C, ?_⟩
      have hmap : polyMatConj (F₀.map Polynomial.C) * F₀.map Polynomial.C =
          (F₀ᴴ * F₀).map Polynomial.C := by
        rw [polyMatConj_map_C]
        refine Matrix.ext fun i j ↦ ?_
        rw [Matrix.map_apply, Matrix.mul_apply, Matrix.mul_apply, map_sum]
        exact Finset.sum_congr rfl fun r _ ↦ by simp [Matrix.map_apply]
      rw [hmap, ← hF₀]; exact hQ_eq
    · by_cases hle : (M 1 1).natDegree ≤ (M 0 0).natDegree
      · obtain ⟨M', Uinv, hM'_H, hM'_det, hM'_psd, hfac, hM'00_lt, hM'11⟩ :=
          det_const_reduce_step M hH hc_eq hpsd hM11_ne hle (by omega) hc_pos
        obtain ⟨F', hF'⟩ := ih ((M' 0 0).natDegree + (M' 1 1).natDegree) (by rw [hM'11]; omega)
          M' le_rfl hM'_H (hM'_det ▸ hdet) (hM'_det ▸ hdeg0) hM'_psd
        refine ⟨F' * Uinv, ?_⟩
        simp only [hfac, hF', polyMatConj_mul, Matrix.mul_assoc]
      · have hlt_deg : (M 0 0).natDegree < (M 1 1).natDegree := not_le.mp hle
        let S := mat2 (0 : Polynomial ℂ) 1 1 0
        have hSS : S * S = 1 := by
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;> simp [S, mat2, Matrix.mul_apply, Fin.sum_univ_two]
        have hS_conj : polyMatConj S = S := by
          refine Matrix.ext fun i j ↦ ?_
          fin_cases i <;> fin_cases j <;> simp [S, mat2, polyMatConj_apply]
        let Ms : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := S * M * S
        have hMs_H : polyMatConj Ms = Ms := by
          dsimp only [Ms]; rw [polyMatConj_mul, polyMatConj_mul, hS_conj, hH, Matrix.mul_assoc]
        have hMs_det : Ms.det = M.det := by
          dsimp only [Ms]; have hSd : S.det = -1 := by simp [S, mat2, Matrix.det_fin_two]
          rw [Matrix.det_mul, Matrix.det_mul, hSd]; ring
        have hMs_psd : ∀ t : ℝ, (Ms.map (Polynomial.eval (t : ℂ))).PosSemidef := fun t ↦ by
          have hmap : Ms.map (Polynomial.eval (t : ℂ)) =
              (S.map (Polynomial.eval (t : ℂ)))ᴴ * M.map (Polynomial.eval (t : ℂ)) *
                S.map (Polynomial.eval (t : ℂ)) := by
            dsimp only [Ms]; nth_rw 1 [← hS_conj]
            rw [map_eval_mul, map_eval_mul, map_eval_polyMatConj_ofReal]
          rw [hmap]; exact (hpsd t).conjTranspose_mul_mul_same _
        have hMs00 : Ms 0 0 = M 1 1 := by simp [Ms, S, mat2, Matrix.mul_apply]
        have hMs11 : Ms 1 1 = M 0 0 := by simp [Ms, S, mat2, Matrix.mul_apply]
        obtain ⟨M'', Uinv, hM''_H, hM''_det, hM''_psd, hfac, hM''00_lt, hM''11⟩ :=
          det_const_reduce_step Ms hMs_H (hMs_det.trans hc_eq) hMs_psd
            (by rw [hMs11]; exact hM00_ne) (by rw [hMs00, hMs11]; omega)
            (by rw [hMs00]; omega) hc_pos
        obtain ⟨F'', hF''⟩ := ih ((M'' 0 0).natDegree + (M'' 1 1).natDegree)
          (by rw [hM''11, hMs11]; rw [hMs00] at hM''00_lt; omega)
          M'' le_rfl hM''_H (hM''_det ▸ hMs_det ▸ hdet) (hM''_det ▸ hMs_det ▸ hdeg0) hM''_psd
        refine ⟨F'' * Uinv * S, ?_⟩
        have hM_eq : M = S * Ms * S := by
          calc M = (S * S) * M * (S * S) := by rw [hSS, one_mul, mul_one]
            _ = S * Ms * S := by simp only [Ms, Matrix.mul_assoc]
        rw [hM_eq, hfac, hF'']; nth_rw 1 [← hS_conj]
        simp only [polyMatConj_mul, Matrix.mul_assoc]

private lemma exists_nonzero_ker_of_det_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    (hdet : M.det = 0) : ∃ w : Fin 2 → ℂ, w ≠ 0 ∧ M *ᵥ w = 0 := by
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  have had : a * d = b * c := sub_eq_zero.mp (by simpa [Matrix.det_fin_two] using hdet)
  by_cases hab : a ≠ 0 ∨ b ≠ 0
  · refine ⟨![-b, a], fun h0 ↦ hab.elim (fun ha ↦ ha (by simpa using congrFun h0 1))
        (fun hb ↦ hb (neg_eq_zero.mp (by simpa using congrFun h0 0))), ?_⟩
    rw [funext_iff, Fin.forall_fin_two]
    constructor
    · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, a, b]; ring
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, Pi.zero_apply]
      change c * -b + d * a = 0
      rw [show c * -b + d * a = a * d - b * c by ring, sub_eq_zero.mpr had]
  · push Not at hab
    by_cases hcd : c ≠ 0 ∨ d ≠ 0
    · refine ⟨![-d, c], fun h0 ↦ hcd.elim (fun hc ↦ hc (by simpa using congrFun h0 1))
          (fun hd ↦ hd (neg_eq_zero.mp (by simpa using congrFun h0 0))), ?_⟩
      rw [funext_iff, Fin.forall_fin_two]
      constructor
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, show M 0 0 = 0 from hab.1,
          show M 0 1 = 0 from hab.2]
      · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, c, d]; ring
    · push Not at hcd
      refine ⟨![1, 0], fun h0 ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h0 0), ?_⟩
      rw [funext_iff, Fin.forall_fin_two]
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, show M 0 0 = 0 from hab.1,
        show M 0 1 = 0 from hab.2, show M 1 0 = 0 from hcd.1, show M 1 1 = 0 from hcd.2]

private lemma unitary_from_unit_vec {M : Matrix (Fin 2) (Fin 2) ℂ}
    (v : Fin 2 → ℂ) (hv_norm : star (v 0) * v 0 + star (v 1) * v 1 = 1) (hv_mul : M *ᵥ v = 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U.det = 1 ∧ (Uᴴ * M * U) 0 1 = 0 ∧ (Uᴴ * M * U) 1 1 = 0 := by
  let U := mat2 (star (v 1)) (v 0) (-star (v 0)) (v 1)
  have hU_mul : Uᴴ * U = 1 := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨?_, ?_⟩
      · simp only [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_two, ↓reduceIte, one_ne_zero, star_neg, star_star]
        have h00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := rfl
        rw [h00]; linear_combination hv_norm
      · simp [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    · refine ⟨?_, ?_⟩
      · simp [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
      · simp only [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_two, one_ne_zero, ↓reduceIte]
        simpa using hv_norm
  have hU_det : U.det = 1 := by
    simp only [U, mat2, Matrix.det_fin_two, Matrix.of_apply, ↓reduceIte, one_ne_zero]
    linear_combination hv_norm
  have hU_mul' : U * Uᴴ = 1 := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨?_, ?_⟩
      · simp only [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_two, ↓reduceIte, one_ne_zero, star_star]
        have h00 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1 := rfl
        rw [h00]; linear_combination hv_norm
      · simp [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
    · refine ⟨?_, ?_⟩
      · simp [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]; ring
      · simp only [U, mat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
          Fin.sum_univ_two, one_ne_zero, ↓reduceIte, star_neg, star_star]
        have h11 : (1 : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := rfl
        rw [h11]; linear_combination hv_norm
  have hcol : ∀ i : Fin 2, (Uᴴ * M * U) i 1 = ∑ k : Fin 2, Uᴴ i k * (M *ᵥ v) k := fun i ↦ by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, U, mat2,
      Matrix.of_apply, ↓reduceIte, one_ne_zero]
    ring
  exact ⟨U, hU_mul, hU_mul', hU_det, by rw [hcol 0, hv_mul]; simp, by rw [hcol 1, hv_mul]; simp⟩

private lemma exists_unitary_col_one_of_mulVec_eq_zero {M : Matrix (Fin 2) (Fin 2) ℂ}
    {w : Fin 2 → ℂ} (hw : w ≠ 0) (hmul : M *ᵥ w = 0) :
    ∃ U : Matrix (Fin 2) (Fin 2) ℂ,
      Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ U.det = 1 ∧ (Uᴴ * M * U) 0 1 = 0 ∧ (Uᴴ * M * U) 1 1 = 0 := by
  have hnorm_pos : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
    by_contra hle
    have h0 : ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 = 0 := le_antisymm (not_lt.mp hle) (by positivity)
    have h0sq : ‖w 0‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖w 1‖]) (sq_nonneg _)
    have h1sq : ‖w 1‖ ^ 2 = 0 := le_antisymm (by linarith [sq_nonneg ‖w 0‖]) (sq_nonneg _)
    have hw0 : w 0 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h0sq)
    have hw1 : w 1 = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp h1sq)
    exact hw (funext fun i ↦ by fin_cases i <;> assumption)
  let n : ℝ := Real.sqrt (‖w 0‖ ^ 2 + ‖w 1‖ ^ 2)
  have hn_pos : 0 < n := Real.sqrt_pos.mpr hnorm_pos
  let v : Fin 2 → ℂ := fun i ↦ ((n⁻¹ : ℝ) : ℂ) * w i
  have hv_norm : star (v 0) * v 0 + star (v 1) * v 1 = 1 := by
    have hstar : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hstar, hstar]
    have hn_sq : n ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := Real.sq_sqrt hnorm_pos.le
    exact_mod_cast show ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 by
      simp only [v, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hn_pos),
        mul_pow, ← mul_add, inv_pow, hn_sq, inv_mul_cancel₀ hnorm_pos.ne']
  have hv_mul : M *ᵥ v = 0 := by
    have hsm : v = ((n⁻¹ : ℝ) : ℂ) • w := rfl; rw [hsm, Matrix.mulVec_smul, hmul, smul_zero]
  exact unitary_from_unit_vec v hv_norm hv_mul

private lemma hermitian_psd_root_reduction {M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ)}
    (hH : polyMatConj M = M) (hdet : M.det ≠ 0) (hdeg_pos : 0 < M.det.natDegree)
    (hpsd : ∀ t : ℝ, (M.map (Polynomial.eval (t : ℂ))).PosSemidef) :
    ∃ M₁ T : Matrix (Fin 2) (Fin 2) (Polynomial ℂ),
      polyMatConj M₁ = M₁ ∧ M₁.det ≠ 0 ∧ M₁.det.natDegree < M.det.natDegree ∧
        (∀ t : ℝ, (M₁.map (Polynomial.eval (t : ℂ))).PosSemidef) ∧
        M = polyMatConj T * M₁ * T := by
  have hdet_deg : 0 < M.det.degree := by
    rw [Polynomial.degree_eq_natDegree hdet]; exact_mod_cast hdeg_pos
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdet_deg
  have hM0_det : (M.map (Polynomial.eval z₀)).det = 0 := by
    change Matrix.det ((Polynomial.evalRingHom z₀).mapMatrix M) = 0
    rw [← (Polynomial.evalRingHom z₀).map_det M]
    simpa [Polynomial.IsRoot.def] using hz₀
  obtain ⟨w, hw_ne, hmw⟩ := exists_nonzero_ker_of_det_eq_zero hM0_det
  obtain ⟨U, _, hUhU, hU_det, hcol0, hcol1⟩ :=
    exists_unitary_col_one_of_mulVec_eq_zero hw_ne hmw
  let UC : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := U.map Polynomial.C
  let UH : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := Uᴴ.map Polynomial.C
  have hUC_UH : UC * UH = 1 := by
    refine Matrix.ext fun i j ↦ ?_
    have h := congrFun (congrFun hUhU i) j
    simp only [UC, UH, Matrix.mul_apply, Matrix.map_apply, ← Polynomial.C_mul,
      ← map_sum Polynomial.C]
    rw [Matrix.mul_apply] at h
    rw [h]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hUC_conj : polyMatConj UC = UH := polyMatConj_map_C U
  let M' : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := UH * M * UC
  have hM'_H : polyMatConj M' = M' := by
    dsimp only [M']; rw [polyMatConj_mul, polyMatConj_mul, hUC_conj, ← hUC_conj, polyMatConj_conj,
      hH, Matrix.mul_assoc]
  have hM'_det : M'.det = M.det := by
    dsimp only [M']
    have hUC_det : UC.det = Polynomial.C U.det :=
      ((Polynomial.C : ℂ →+* Polynomial ℂ).map_det U).symm
    rw [Matrix.det_mul, Matrix.det_mul, ← hUC_conj, det_polyMatConj, hUC_det, hU_det, map_one,
      map_one, one_mul, mul_one]
  have hM'_psd : ∀ t : ℝ, (M'.map (Polynomial.eval (t : ℂ))).PosSemidef := fun t ↦ by
    have hmap : M'.map (Polynomial.eval (t : ℂ)) = Uᴴ * M.map (Polynomial.eval (t : ℂ)) * U := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [M', Matrix.map_apply, Matrix.mul_apply, UC, UH]
      change Polynomial.evalRingHom (t : ℂ) (∑ x, (∑ y, Polynomial.C (Uᴴ i y) * M y x) *
        Polynomial.C (U x j)) = _
      simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [hmap]; exact (hpsd t).conjTranspose_mul_mul_same U
  have hM'01_root : (M' 0 1).IsRoot z₀ := by
    have hev : (M' 0 1).eval z₀ = (Uᴴ * M.map (Polynomial.eval z₀) * U) 0 1 := by
      simp only [M', Matrix.mul_apply, Matrix.map_apply, UC, UH]
      change Polynomial.evalRingHom z₀ (∑ x, (∑ y, Polynomial.C (Uᴴ 0 y) * M y x) *
        Polynomial.C (U x 1)) = _
      simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [Polynomial.IsRoot.def, hev, hcol0]
  have hM'11_root : (M' 1 1).IsRoot z₀ := by
    have hev : (M' 1 1).eval z₀ = (Uᴴ * M.map (Polynomial.eval z₀) * U) 1 1 := by
      simp only [M', Matrix.mul_apply, Matrix.map_apply, UC, UH]
      change Polynomial.evalRingHom z₀ (∑ x, (∑ y, Polynomial.C (Uᴴ 1 y) * M y x) *
        Polynomial.C (U x 1)) = _
      simp only [map_sum, map_mul, Polynomial.coe_evalRingHom, Polynomial.eval_C]
    rw [Polynomial.IsRoot.def, hev, hcol1]
  let L : Polynomial ℂ := Polynomial.X - Polynomial.C z₀
  let Ls : Polynomial ℂ := polyConj L
  have hLs_eq : Ls = Polynomial.X - Polynomial.C (star z₀) := polyConj_X_sub_C z₀
  obtain ⟨B₁, hB₁⟩ := Polynomial.dvd_iff_isRoot.mpr hM'01_root
  have hM'10 : M' 1 0 = Ls * polyConj B₁ := by
    have h := congrFun (congrFun hM'_H 1) 0; simp only [polyMatConj_apply] at h
    rw [← h, hB₁, map_mul]
  have hM'11_conj : polyConj (M' 1 1) = M' 1 1 := by
    have h := congrFun (congrFun hM'_H 1) 1; simpa [polyMatConj_apply] using h
  have hM'11_ne : M' 1 1 ≠ 0 := by
    intro h0
    have hev : ∀ t : ℝ, (M' 0 1).eval (t : ℂ) = 0 := fun t ↦ by
      have hd := (hM'_psd t).det_nonneg
      have h10 : M' 1 0 = polyConj (M' 0 1) := by
        have h := congrFun (congrFun hM'_H 1) 0; simpa [polyMatConj_apply] using h.symm
      have heval : (M'.map (Polynomial.eval (t : ℂ))).det =
          -(Complex.normSq ((M' 0 1).eval (t : ℂ)) : ℂ) := by
        rw [Matrix.det_fin_two]
        simp only [Matrix.map_apply, h0, Polynomial.eval_zero, mul_zero, zero_sub, h10,
          eval_polyConj_ofReal]
        rw [Complex.star_def, Complex.mul_conj]
      rw [heval, RCLike.nonneg_iff] at hd
      exact Complex.normSq_eq_zero.mp
        (le_antisymm (by simpa using hd.1) (Complex.normSq_nonneg _))
    have h01 : M' 0 1 = 0 := by
      by_contra hne
      let S : Finset ℂ := (Finset.range ((M' 0 1).natDegree + 1)).image (Nat.cast : ℕ → ℂ)
      have hcard : (M' 0 1).natDegree < S.card := by
        rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]; omega
      exact hne (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero' (M' 0 1) S
        (fun z hz ↦ by rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩; simpa using hev k) hcard)
    exact hdet (hM'_det ▸ by rw [Matrix.det_fin_two, h0, h01]; simp)
  have hM'11_dvd : Ls * L ∣ M' 1 1 := by
    by_cases hzim : z₀.im = 0
    · let r : ℝ := z₀.re
      have hz_eq : z₀ = (r : ℂ) := Complex.ext rfl hzim
      have hLsL_eq : Ls * L = (Polynomial.X - Polynomial.C (r : ℂ)) ^ 2 := by
        have hsr : star (r : ℂ) = (r : ℂ) := by simp
        dsimp only [L]
        rw [hLs_eq, hz_eq, hsr, sq]
      rw [hLsL_eq]
      let C₀ : Polynomial ℝ := rePoly (M' 1 1)
      have hC₀_eq : M' 1 1 = C₀.map (algebraMap ℝ ℂ) :=
        eq_map_rePoly_of_polyConj_eq hM'11_conj
      have hC₀_ne : C₀ ≠ 0 := fun h0 ↦ hM'11_ne (by rw [hC₀_eq, h0, Polynomial.map_zero])
      have hC₀_nonneg : C₀.IsNonnegRealPoly := fun t ↦ by
        have hdiag := (hM'_psd t).diag_nonneg (i := 1)
        have hev : (M'.map (Polynomial.eval (t : ℂ))) 1 1 = ((C₀.eval t : ℝ) : ℂ) := by
          rw [Matrix.map_apply, hC₀_eq, Polynomial.eval_map, ← Complex.coe_algebraMap,
            Polynomial.eval₂_hom]
        rw [hev, RCLike.nonneg_iff] at hdiag; simpa using hdiag.1
      have hC₀_root : C₀.IsRoot r := by
        rw [Polynomial.IsRoot.def]
        have h := hM'11_root
        rw [Polynomial.IsRoot.def, hz_eq, hC₀_eq, Polynomial.eval_map, ← Complex.coe_algebraMap,
          Polynomial.eval₂_hom] at h
        exact (algebraMap ℝ ℂ).injective (by simpa using h)
      have hm_pos : 0 < C₀.rootMultiplicity r :=
        (Polynomial.rootMultiplicity_pos hC₀_ne).mpr hC₀_root
      obtain ⟨k, hk⟩ := hC₀_nonneg.even_rootMultiplicity hC₀_ne r
      have hm2 : 2 ≤ C₀.rootMultiplicity r := by omega
      have hdvd_real := dvd_trans (_root_.pow_dvd_pow (Polynomial.X - Polynomial.C r) hm2)
        (Polynomial.pow_rootMultiplicity_dvd C₀ r)
      rw [hC₀_eq]
      simpa using Polynomial.map_dvd (algebraMap ℝ ℂ) hdvd_real
    · have hLs_root : (M' 1 1).IsRoot (star z₀) := by
        rw [Polynomial.IsRoot.def, ← hM'11_conj, eval_polyConj, star_star]
        have h : (M' 1 1).eval z₀ = 0 := hM'11_root; rw [h, star_zero]
      have hcop : IsCoprime Ls L := by
        have hne : star z₀ - z₀ ≠ 0 := fun h0 ↦ hzim <| by
          have him := congrArg Complex.im h0
          simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at him
          linarith
        refine ⟨-Polynomial.C (star z₀ - z₀)⁻¹, Polynomial.C (star z₀ - z₀)⁻¹, ?_⟩
        rw [hLs_eq]; dsimp only [L]
        calc -Polynomial.C (star z₀ - z₀)⁻¹ * (Polynomial.X - Polynomial.C (star z₀)) +
              Polynomial.C (star z₀ - z₀)⁻¹ * (Polynomial.X - Polynomial.C z₀)
            = Polynomial.C (star z₀ - z₀)⁻¹ *
                (Polynomial.C (star z₀) - Polynomial.C z₀) := by ring
          _ = Polynomial.C ((star z₀ - z₀)⁻¹ * (star z₀ - z₀)) := by
              rw [← Polynomial.C_sub, ← Polynomial.C_mul]
          _ = 1 := by rw [inv_mul_cancel₀ hne, map_one]
      exact hcop.mul_dvd (hLs_eq ▸ Polynomial.dvd_iff_isRoot.mpr hLs_root)
        (Polynomial.dvd_iff_isRoot.mpr hM'11_root)
  obtain ⟨C₁, hC₁⟩ := hM'11_dvd
  let M₁ := mat2 (M' 0 0) B₁ (polyConj B₁) C₁
  let D := mat2 (1 : Polynomial ℂ) 0 0 L
  have hD_fac : M' = polyMatConj D * M₁ * D := by
    rw [← Matrix.ext_iff, Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨?_, ?_⟩
      · simp [M₁, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, polyMatConj_apply]
      · simp only [M₁, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, polyMatConj_apply,
          Matrix.of_apply, ↓reduceIte, one_ne_zero, map_one, map_zero, one_mul, zero_mul, add_zero]
        rw [hB₁]; dsimp only [L]; ring
    · refine ⟨?_, ?_⟩
      · simp only [M₁, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, polyMatConj_apply,
          Matrix.of_apply, one_ne_zero, ↓reduceIte, map_zero, zero_mul, mul_one, zero_add]
        rw [hM'10]; dsimp only [Ls]; ring
      · simp only [M₁, D, mat2, Matrix.mul_apply, Fin.sum_univ_two, polyMatConj_apply,
          Matrix.of_apply, one_ne_zero, ↓reduceIte, map_zero, zero_mul, zero_add]
        rw [hC₁]; dsimp only [Ls]; ring
  have hLsL_ne : Ls * L ≠ 0 :=
    mul_ne_zero (hLs_eq ▸ Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)
  have hC₁_conj : polyConj C₁ = C₁ := mul_left_cancel₀ hLsL_ne <| by
    calc Ls * L * polyConj C₁ = polyConj (Ls * L * C₁) := by
          rw [map_mul, map_mul, polyConj_polyConj]; ring
      _ = polyConj (M' 1 1) := by rw [← hC₁]
      _ = M' 1 1 := hM'11_conj
      _ = Ls * L * C₁ := hC₁
  have hM₁_H : polyMatConj M₁ = M₁ := by
    refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j
    · simpa [M₁, mat2, polyMatConj_apply] using congrFun (congrFun hM'_H 0) 0
    · simp [M₁, mat2, polyMatConj_apply, polyConj_polyConj]
    · simp [M₁, mat2, polyMatConj_apply]
    · simp [M₁, mat2, polyMatConj_apply, hC₁_conj]
  have hM₁_det_mul : M'.det = (Ls * L) * M₁.det := by
    rw [hD_fac, Matrix.det_mul, Matrix.det_mul, det_polyMatConj]
    have hD_det : D.det = L := by simp [D, mat2, Matrix.det_fin_two]
    rw [hD_det]; change polyConj L * M₁.det * L = Ls * L * M₁.det; ring
  have hM₁_det_ne : M₁.det ≠ 0 := fun h0 ↦ hdet (by rw [← hM'_det, hM₁_det_mul, h0, mul_zero])
  have hM₁_det_deg : M₁.det.natDegree < M.det.natDegree := by
    have hLsL_deg : (Ls * L).natDegree = 2 := by
      rw [Polynomial.natDegree_mul (hLs_eq ▸ Polynomial.X_sub_C_ne_zero _)
        (Polynomial.X_sub_C_ne_zero _), hLs_eq, Polynomial.natDegree_X_sub_C,
        Polynomial.natDegree_X_sub_C]
    rw [← hM'_det, hM₁_det_mul, Polynomial.natDegree_mul hLsL_ne hM₁_det_ne, hLsL_deg]; omega
  have hM₁_psd : ∀ t : ℝ, (M₁.map (Polynomial.eval (t : ℂ))).PosSemidef := by
    have hpsd_ne : ∀ t : ℝ, (t : ℂ) ≠ z₀ → (M₁.map (Polynomial.eval (t : ℂ))).PosSemidef :=
      fun t htz ↦ by
        have hsub : (t : ℂ) - z₀ ≠ 0 := sub_ne_zero.mpr htz
        let Dtinv : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 0 ((t : ℂ) - z₀)⁻¹
        have hDinv : D.map (Polynomial.eval (t : ℂ)) * Dtinv = 1 := by
          refine Matrix.ext fun i j ↦ ?_; fin_cases i <;> fin_cases j <;>
            simp [D, Dtinv, mat2, L, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hsub]
        have hDinvH : Dtinvᴴ * (D.map (Polynomial.eval (t : ℂ)))ᴴ = 1 := by
          rw [← Matrix.conjTranspose_mul, hDinv, Matrix.conjTranspose_one]
        have hDt : M'.map (Polynomial.eval (t : ℂ)) =
            (D.map (Polynomial.eval (t : ℂ)))ᴴ * M₁.map (Polynomial.eval (t : ℂ)) *
              D.map (Polynomial.eval (t : ℂ)) := by
          conv_lhs => rw [hD_fac]
          rw [map_eval_mul, map_eval_mul, map_eval_polyMatConj_ofReal]
        have heq : M₁.map (Polynomial.eval (t : ℂ)) =
            Dtinvᴴ * M'.map (Polynomial.eval (t : ℂ)) * Dtinv := by
          rw [hDt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hDinvH, one_mul,
            Matrix.mul_assoc, hDinv, mul_one]
        rw [heq]; exact (hM'_psd t).conjTranspose_mul_mul_same Dtinv
    intro t
    by_cases htz : (t : ℂ) = z₀
    · refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
      · have hH1 := map_eval_polyMatConj_ofReal M₁ t; rw [hM₁_H] at hH1; exact hH1.symm
      · let f : ℝ → ℂ := fun s ↦ star y ⬝ᵥ (M₁.map (Polynomial.eval (s : ℂ)) *ᵥ y)
        have hf_eq : f = fun s : ℝ ↦ star (y 0) * ((M₁ 0 0).eval (s : ℂ) * y 0 +
            (M₁ 0 1).eval (s : ℂ) * y 1) + star (y 1) * ((M₁ 1 0).eval (s : ℂ) * y 0 +
            (M₁ 1 1).eval (s : ℂ) * y 1) := by
          ext s
          simp only [f, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.map_apply,
            Pi.star_apply]
        have hf_cont : Continuous f := by rw [hf_eq]; fun_prop
        let seq : ℕ → ℝ := fun k ↦ t + 1 / ((k : ℝ) + 1)
        have hseq_tend : Filter.Tendsto seq Filter.atTop (nhds t) := by
          have ht : Filter.Tendsto seq Filter.atTop (nhds (t + 0)) :=
            tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
          rwa [add_zero] at ht
        have hft_tend := hf_cont.continuousAt.tendsto.comp hseq_tend
        have hnonneg_k : ∀ k : ℕ, 0 ≤ (f (seq k)).re ∧ (f (seq k)).im = 0 := fun k ↦ by
          have hne : (seq k : ℂ) ≠ z₀ := fun heq ↦ by
            have hre := Complex.ofReal_injective (heq.trans htz.symm)
            have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
            dsimp [seq] at hre; linarith
          exact RCLike.nonneg_iff.mp ((hpsd_ne (seq k) hne).dotProduct_mulVec_nonneg y)
        exact RCLike.nonneg_iff.mpr
          ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hft_tend)
            (Filter.Eventually.of_forall fun k ↦ (hnonneg_k k).1),
          tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp hft_tend)
            (tendsto_const_nhds.congr fun k ↦ (hnonneg_k k).2.symm)⟩
    · exact hpsd_ne t htz
  refine ⟨M₁, D * UH, hM₁_H, hM₁_det_ne, hM₁_det_deg, hM₁_psd, ?_⟩
  have hUH_conj : polyMatConj UH = UC := by rw [← hUC_conj, polyMatConj_conj]
  calc M = UC * M' * UH := by
        dsimp only [M']; rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUC_UH, one_mul,
          Matrix.mul_assoc, hUC_UH, mul_one]
    _ = polyMatConj (D * UH) * M₁ * (D * UH) := by
        simp only [hD_fac, polyMatConj_mul, hUH_conj, Matrix.mul_assoc]

private lemma complex_factor_of_hermitian_psd :
    ∀ n : ℕ, ∀ M : Matrix (Fin 2) (Fin 2) (Polynomial ℂ),
      M.det.natDegree ≤ n → polyMatConj M = M → M.det ≠ 0 →
      (∀ t : ℝ, (M.map (Polynomial.eval (t : ℂ))).PosSemidef) →
      ∃ F : Matrix (Fin 2) (Fin 2) (Polynomial ℂ), M = polyMatConj F * F := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro M hdeg_le hH hdet hpsd
    rcases Nat.eq_zero_or_pos M.det.natDegree with hdeg0 | hdeg_pos
    · exact complex_factor_of_det_const_step M le_rfl hH hdet hdeg0 hpsd
    · obtain ⟨M₁, T, hM₁_H, hM₁_det, hM₁_deg, hM₁_psd, hfac⟩ :=
        hermitian_psd_root_reduction hH hdet hdeg_pos hpsd
      obtain ⟨F₁, hF₁⟩ := ih M₁.det.natDegree (by omega) M₁ le_rfl hM₁_H hM₁_det hM₁_psd
      refine ⟨F₁ * T, ?_⟩
      simp only [hfac, hF₁, polyMatConj_mul, Matrix.mul_assoc]

private lemma real_psd_map_ofReal_psd {A : Matrix (Fin 2) (Fin 2) ℝ} (hA : A.PosSemidef) :
    (A.map (algebraMap ℝ ℂ)).PosSemidef := by
  have hsym : ∀ i j : Fin 2, A j i = A i j := fun i j ↦ by
    have := congrFun (congrFun hA.isHermitian i) j
    simpa [Matrix.conjTranspose_apply, star_trivial] using this
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun y ↦ ?_
  · refine Matrix.ext fun i j ↦ ?_; simp [Matrix.conjTranspose_apply, hsym i j]
  · let yre : Fin 2 → ℝ := fun i ↦ (y i).re
    let yim : Fin 2 → ℝ := fun i ↦ (y i).im
    have h00 : (A.map (algebraMap ℝ ℂ) *ᵥ y) 0 = (A 0 0 : ℂ) * y 0 + (A 0 1 : ℂ) * y 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h10 : (A.map (algebraMap ℝ ℂ) *ᵥ y) 1 = (A 1 0 : ℂ) * y 0 + (A 1 1 : ℂ) * y 1 := by
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have heq : star y ⬝ᵥ ((A.map (algebraMap ℝ ℂ)) *ᵥ y) =
        ((yre ⬝ᵥ (A *ᵥ yre) + yim ⬝ᵥ (A *ᵥ yim) : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [dotProduct, Fin.sum_univ_two, h00, h10]
        simp only [Pi.star_apply, Complex.star_def, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, Matrix.mulVec, dotProduct, Fin.sum_univ_two, yre, yim]
        ring
      · rw [dotProduct, Fin.sum_univ_two, h00, h10]
        simp only [Pi.star_apply, Complex.star_def, Complex.add_re, Complex.add_im,
          Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
          Complex.ofReal_im, yre, yim]
        rw [hsym 0 1]; ring
    rw [heq, RCLike.nonneg_iff]
    exact ⟨add_nonneg (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg yre)
      (by simpa [star_trivial] using hA.dotProduct_mulVec_nonneg yim), by simp⟩

private lemma lawrence_prism_det_ne_zero {A B C : Polynomial ℝ}
    (hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2)
    (hdet : A * C - B ^ 2 ≠ 0) :
    ∃ p q : Fin 4 → Polynomial ℝ,
      A = ∑ k : Fin 4, p k ^ 2 ∧ B = ∑ k : Fin 4, p k * q k ∧ C = ∑ k : Fin 4, q k ^ 2 := by
  let M : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) := mat2 A B B C
  let φ : Polynomial ℝ →+* Polynomial ℂ := Polynomial.mapRingHom (algebraMap ℝ ℂ)
  let MC : Matrix (Fin 2) (Fin 2) (Polynomial ℂ) := M.map φ
  have hMC_H : polyMatConj MC = MC := by
    have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext; simp
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;>
      simp [MC, M, mat2, polyMatConj_apply, φ, polyConj, Polynomial.map_map, hcomp]
  have hMC_det : MC.det ≠ 0 := by
    have hd : MC.det = φ M.det := (φ.map_det M).symm
    have hM_det : M.det = A * C - B ^ 2 := by simp [M, mat2, Matrix.det_fin_two, sq]
    rw [hd, hM_det]
    intro h0
    apply hdet
    exact Polynomial.map_injective (algebraMap ℝ ℂ) (algebraMap ℝ ℂ).injective
      (by simpa [φ] using h0)
  have hMC_psd : ∀ t : ℝ, (MC.map (Polynomial.eval (t : ℂ))).PosSemidef := fun t ↦ by
    have hmap : MC.map (Polynomial.eval (t : ℂ)) =
        (M.map (Polynomial.eval t)).map (algebraMap ℝ ℂ) := by
      refine Matrix.ext fun i j ↦ ?_
      simp only [MC, Matrix.map_apply, φ, Polynomial.coe_mapRingHom, Polynomial.eval_map]
      exact Polynomial.eval₂_hom _ _
    rw [hmap]; exact real_psd_map_ofReal_psd (posSemidef_quadMatrix_of_quad_nonneg hQ t)
  obtain ⟨F, hF⟩ := complex_factor_of_hermitian_psd MC.det.natDegree MC le_rfl hMC_H hMC_det hMC_psd
  let R : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) := F.map rePoly
  let I : Matrix (Fin 2) (Fin 2) (Polynomial ℝ) := F.map imPoly
  have hM_eq : M = Rᵀ * R + Iᵀ * I := by
    have hF_split : ∀ r s : Fin 2,
        F r s = (R r s).map (algebraMap ℝ ℂ) +
          Polynomial.C Complex.I * (I r s).map (algebraMap ℝ ℂ) :=
      fun r s ↦ (rePoly_add_I_mul_imPoly (F r s)).symm
    have hFc_split : ∀ r s : Fin 2,
        polyConj (F r s) = (R r s).map (algebraMap ℝ ℂ) -
          Polynomial.C Complex.I * (I r s).map (algebraMap ℝ ℂ) := fun r s ↦ by
      conv_lhs => rw [hF_split r s]
      simp only [map_add, map_mul, polyConj_C, Complex.star_def, Complex.conj_I, Polynomial.C_neg]
      have hcm : ∀ p : Polynomial ℝ, polyConj (p.map (algebraMap ℝ ℂ)) = p.map (algebraMap ℝ ℂ) :=
        fun p ↦ by
          have hcomp : (starRingEnd ℂ).comp (algebraMap ℝ ℂ) = algebraMap ℝ ℂ := by ext; simp
          simp [polyConj, Polynomial.map_map, hcomp]
      rw [hcm, hcm]; ring
    refine Matrix.ext fun i j ↦ ?_
    have hij := congrFun (congrFun hF i) j
    simp only [MC, Matrix.map_apply, φ, Polynomial.coe_mapRingHom, Matrix.mul_apply,
      polyMatConj_apply] at hij
    have hsum : ∑ k : Fin 2, polyConj (F k i) * F k j =
        ((∑ k : Fin 2, (R k i * R k j + I k i * I k j)).map (algebraMap ℝ ℂ)) +
          Polynomial.C Complex.I *
            ((∑ k : Fin 2, (R k i * I k j - I k i * R k j)).map (algebraMap ℝ ℂ)) := by
      simp only [Polynomial.map_sum, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hFc_split k i, hF_split k j]
      have hI2 : (Polynomial.C Complex.I : Polynomial ℂ) ^ 2 = -1 := by
        rw [← Polynomial.C_pow, Complex.I_sq, Polynomial.C_neg, Polynomial.C_1]
      calc ((R k i).map (algebraMap ℝ ℂ) - Polynomial.C Complex.I * (I k i).map (algebraMap ℝ ℂ)) *
              ((R k j).map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * (I k j).map (algebraMap ℝ ℂ))
          = (R k i).map (algebraMap ℝ ℂ) * (R k j).map (algebraMap ℝ ℂ) -
              (Polynomial.C Complex.I) ^ 2 *
                ((I k i).map (algebraMap ℝ ℂ) * (I k j).map (algebraMap ℝ ℂ)) +
              Polynomial.C Complex.I *
                ((R k i).map (algebraMap ℝ ℂ) * (I k j).map (algebraMap ℝ ℂ) -
                  (I k i).map (algebraMap ℝ ℂ) * (R k j).map (algebraMap ℝ ℂ)) := by ring
        _ = _ := by rw [hI2]; ring
    have hre := congrArg rePoly (hij.trans hsum)
    have hre_map : rePoly (((M i j).map (algebraMap ℝ ℂ))) = M i j := by ext n; simp [rePoly_coeff]
    rw [hre_map, rePoly_real_add_I_mul] at hre
    rw [Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.transpose_apply]
    rw [hre, Fin.sum_univ_two]; ring
  let p : Fin 4 → Polynomial ℝ := fun k ↦ match k with
    | 0 => R 0 0
    | 1 => R 1 0
    | 2 => I 0 0
    | 3 => I 1 0
  let q : Fin 4 → Polynomial ℝ := fun k ↦ match k with
    | 0 => R 0 1
    | 1 => R 1 1
    | 2 => I 0 1
    | 3 => I 1 1
  refine ⟨p, q, ?_, ?_, ?_⟩
  · have h00 := congrFun (congrFun hM_eq 0) 0
    simp only [M, mat2, Matrix.of_apply, ↓reduceIte, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h00
    rw [Fin.sum_univ_four]
    change A = R 0 0 ^ 2 + R 1 0 ^ 2 + I 0 0 ^ 2 + I 1 0 ^ 2
    rw [h00]; ring
  · have h01 := congrFun (congrFun hM_eq 0) 1
    simp only [M, mat2, Matrix.of_apply, ↓reduceIte, one_ne_zero, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h01
    rw [Fin.sum_univ_four]
    change B = R 0 0 * R 0 1 + R 1 0 * R 1 1 + I 0 0 * I 0 1 + I 1 0 * I 1 1
    rw [h01]; ring
  · have h11 := congrFun (congrFun hM_eq 1) 1
    simp only [M, mat2, Matrix.of_apply, one_ne_zero, ↓reduceIte, Matrix.add_apply,
      Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] at h11
    rw [Fin.sum_univ_four]
    change C = R 0 1 ^ 2 + R 1 1 ^ 2 + I 0 1 ^ 2 + I 1 1 ^ 2
    rw [h11]; ring

/-- **Four-Square Lawrence Prism Representation (coefficient form)**: if `A, B, C : ℝ[X]` satisfy
`A.natDegree ≤ 2 * m`, `C.natDegree ≤ 2 * m`, and
`0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2` for all `(t, u) ∈ ℝ × ℝ`, then there exist
`p, q : Fin 4 → ℝ[X]` of degree at most `m` such that `A = ∑ k, p k ^ 2`, `B = ∑ k, p k * q k`,
and `C = ∑ k, q k ^ 2`. (In particular, `B.natDegree ≤ 2 * m` holds automatically.) -/
theorem exists_four_sq_repr_of_quad_nonneg {m : ℕ} {A B C : Polynomial ℝ}
    (hA : A.natDegree ≤ 2 * m) (hC : C.natDegree ≤ 2 * m)
    (hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) :
    ∃ p q : Fin 4 → Polynomial ℝ,
      (∀ k, (p k).natDegree ≤ m ∧ (q k).natDegree ≤ m) ∧
        A = ∑ k : Fin 4, p k ^ 2 ∧
        B = ∑ k : Fin 4, p k * q k ∧
        C = ∑ k : Fin 4, q k ^ 2 := by
  obtain ⟨hA0, hC0⟩ := isNonneg_of_quad_nonneg hQ
  obtain ⟨p, q, hp, hB, hq⟩ :=
    if hdet : A * C - B ^ 2 = 0 then lawrence_prism_det_zero hA0 hC0 hdet
    else lawrence_prism_det_ne_zero hQ hdet
  refine ⟨p, q, fun k ↦ ⟨natDegree_le_of_eq_sum_sq hA hp k, natDegree_le_of_eq_sum_sq hC hq k⟩,
    hp, hB, hq⟩

/-- **Four-Square Lawrence Prism Representation (matrix form)**: under the hypotheses of
`exists_four_sq_repr_of_quad_nonneg`, the `2 × 2` symmetric polynomial matrix
`Matrix.of ![![A, B], ![B, C]]` factors as `Wᵀ * W` for a `4 × 2` polynomial matrix `W` whose
entries all have `natDegree ≤ m`. -/
theorem exists_four_by_two_matrix_of_quad_nonneg {m : ℕ} {A B C : Polynomial ℝ}
    (hA : A.natDegree ≤ 2 * m) (hC : C.natDegree ≤ 2 * m)
    (hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) :
    ∃ W : Matrix (Fin 4) (Fin 2) (Polynomial ℝ),
      (∀ k j, (W k j).natDegree ≤ m) ∧
        Matrix.of ![![A, B], ![B, C]] = Wᵀ * W := by
  obtain ⟨p, q, hdeg, hp, hB, hq⟩ := exists_four_sq_repr_of_quad_nonneg hA hC hQ
  refine ⟨Matrix.of fun k j ↦ if j = 0 then p k else q k, fun k j ↦ ?_, ?_⟩
  · fin_cases j
    · simpa using (hdeg k).1
    · simpa using (hdeg k).2
  · rw [← Matrix.ext_iff, Fin.forall_fin_two]
    constructor <;> rw [Fin.forall_fin_two]
    · refine ⟨?_, ?_⟩
      · simpa [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hp
      · simpa [Matrix.mul_apply, Matrix.transpose_apply] using hB
    · refine ⟨?_, ?_⟩
      · simpa [Matrix.mul_apply, Matrix.transpose_apply, mul_comm] using hB
      · simpa [Matrix.mul_apply, Matrix.transpose_apply, ← sq] using hq

/-- **Four-Square Lawrence Prism Representation (pointwise sum-of-squares form)**: under the
hypotheses of `exists_four_sq_repr_of_quad_nonneg`, the quadratic pencil decomposes pointwise as
`∑ k : Fin 4, ((p k).eval t + (q k).eval t * u) ^ 2` with `(p k).natDegree ≤ m` and
`(q k).natDegree ≤ m`. -/
theorem exists_four_sq_eval_of_quad_nonneg {m : ℕ} {A B C : Polynomial ℝ}
    (hA : A.natDegree ≤ 2 * m) (hC : C.natDegree ≤ 2 * m)
    (hQ : ∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) :
    ∃ p q : Fin 4 → Polynomial ℝ,
      (∀ k, (p k).natDegree ≤ m ∧ (q k).natDegree ≤ m) ∧
        ∀ t u : ℝ, A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2 =
          ∑ k : Fin 4, ((p k).eval t + (q k).eval t * u) ^ 2 := by
  obtain ⟨p, q, hdeg, hp, hB, hq⟩ := exists_four_sq_repr_of_quad_nonneg hA hC hQ
  refine ⟨p, q, hdeg, fun t u ↦ ?_⟩
  have hev_sum : ∀ f : Fin 4 → Polynomial ℝ,
      (∑ k : Fin 4, f k).eval t = ∑ k : Fin 4, (f k).eval t :=
    fun f ↦ map_sum (Polynomial.evalRingHom t) f Finset.univ
  have hAp : A.eval t = ∑ k : Fin 4, (p k).eval t ^ 2 := by
    rw [hp, hev_sum]; exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hBp : 2 * B.eval t * u = ∑ k : Fin 4, 2 * (p k).eval t * (q k).eval t * u := by
    rw [hB, hev_sum, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_assoc]
  have hCp : C.eval t * u ^ 2 = ∑ k : Fin 4, (q k).eval t ^ 2 * u ^ 2 := by
    rw [hq, hev_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hAp, hBp, hCp, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ by ring

/-- Positive non-vacuity witness for `exists_four_sq_repr_of_quad_nonneg`:
`A = X ^ 2 + 1`, `B = X`, `C = X ^ 2 + 1` satisfies the degree-`2` quadratic-pencil nonnegativity
hypotheses and admits an explicit four-square factorization with `natDegree ≤ 1`. -/
theorem four_sq_lawrence_prism_pos_witness :
    let A : Polynomial ℝ := Polynomial.X ^ 2 + 1
    let B : Polynomial ℝ := Polynomial.X
    let C : Polynomial ℝ := Polynomial.X ^ 2 + 1
    A.natDegree ≤ 2 * 1 ∧ C.natDegree ≤ 2 * 1 ∧
      (∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) ∧
      ∃ p q : Fin 4 → Polynomial ℝ,
        (∀ k, (p k).natDegree ≤ 1 ∧ (q k).natDegree ≤ 1) ∧
          A = ∑ k : Fin 4, p k ^ 2 ∧
          B = ∑ k : Fin 4, p k * q k ∧
          C = ∑ k : Fin 4, q k ^ 2 := by
  have hnonneg : ∀ t u : ℝ, 0 ≤ (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval t +
      2 * (Polynomial.X : Polynomial ℝ).eval t * u +
      (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval t * u ^ 2 := fun t u ↦ by
    simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    nlinarith [sq_nonneg (t + u), sq_nonneg (t * u - 1)]
  exact ⟨by simp, by simp, hnonneg,
    exists_four_sq_repr_of_quad_nonneg (by simp) (by simp) hnonneg⟩

/-- Negative non-tautology witness for `exists_four_sq_repr_of_quad_nonneg`:
`A = 1`, `B = 0`, `C = -1` fails quadratic-pencil nonnegativity and admits no four-square
matrix factorization. -/
theorem four_sq_lawrence_prism_neg_witness :
    let A : Polynomial ℝ := 1
    let B : Polynomial ℝ := 0
    let C : Polynomial ℝ := -1
    ¬ (∀ t u : ℝ, 0 ≤ A.eval t + 2 * B.eval t * u + C.eval t * u ^ 2) ∧
      ¬ ∃ p q : Fin 4 → Polynomial ℝ,
        A = ∑ k : Fin 4, p k ^ 2 ∧ B = ∑ k : Fin 4, p k * q k ∧ C = ∑ k : Fin 4, q k ^ 2 := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · have h02 := h 0 2
    simp only [Polynomial.eval_one, Polynomial.eval_zero, Polynomial.eval_neg, mul_zero] at h02
    norm_num at h02
  · rintro ⟨_, q, -, -, hC⟩
    have hev := congrArg (fun r : Polynomial ℝ ↦ r.eval 0) hC
    change (-1 : Polynomial ℝ).eval 0 = (Polynomial.evalRingHom 0) (∑ k : Fin 4, q k ^ 2) at hev
    rw [map_sum] at hev
    simp only [Polynomial.eval_neg, Polynomial.eval_one, Polynomial.coe_evalRingHom,
      Polynomial.eval_pow] at hev
    have hnonneg : (0 : ℝ) ≤ ∑ k : Fin 4, (q k).eval 0 ^ 2 :=
      Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    linarith

end FourSquareLawrencePrism

end Optimization.SumOfSquares
