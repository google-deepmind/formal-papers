module

public import PaperLib.NumericalAnalysis.Approximation.Lagrange

import PaperLib.NumericalAnalysis.Approximation.Equioscillation.Basic

/-!
# Remez Reference System and Single-Point Exchange Monotonicity

This module develops the barycentric and normalized convex weights of an `(n + 2)`-point Remez
reference tuple on a compact real interval `Set.Icc a b`, proves unique solvability and explicit
convex-combination level formulas for the Remez reference system, bounds `|remezLevel|` by
`Polynomial.bestUniformError`, and proves strict monotonicity of `|remezLevel|` under
single-point Remez exchange.

## Main declarations

* `Polynomial.remezBarycentricWeight` and `Polynomial.remezConvexWeight`: the barycentric weights
  `∏_{j ≠ k} (t_k - t_j)^{-1}` and normalized convex weights `|μ_k| / ∑_j |μ_j|` of an
  `(n + 2)`-point Remez reference tuple.
* `Polynomial.sum_remezBarycentricWeight_mul_eval_eq_zero`: barycentric annihilation of degree-`n`
  polynomial evaluations along `n + 2` strictly increasing nodes.
* `Polynomial.existsUnique_remezSystem`, `Polynomial.remezPolynomial`, `Polynomial.remezLevel`,
  `Polynomial.remezLevel_eq`, and `Polynomial.remezLevel_eq_sum_sub_eval`: unique solvability and
  explicit level formulas for the Remez reference system.
* `Polynomial.abs_remezLevel_le_bestUniformError` and `Polynomial.exists_remezExchange_lt_abs`:
  lower bound on `Polynomial.bestUniformError` and single-point exchange strict monotonicity.

## References

* Nathan A. Judd, Amedeo Roberto Esposito, *On the Impossibility of Estimating the Average
  Mixing Time*, arXiv:2610.10860 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Polynomial

namespace Polynomial

/-! ### Remez Reference System and Single-Point Exchange -/

private lemma negOnePow_mul_self (k : ℕ) : ((-1 : ℝ) ^ k) * ((-1 : ℝ) ^ k) = 1 := by
  rw [← mul_pow]; norm_num

private lemma abs_sign_mul_negOnePow {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    |σ * (-1) ^ k| = 1 := by
  rcases hσ with rfl | rfl <;> simp

private lemma sign_mul_negOnePow_cases {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (k : ℕ) :
    σ * (-1) ^ k = 1 ∨ σ * (-1) ^ k = -1 := by
  rcases hσ with rfl | rfl <;> rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]

private lemma opp_of_sign_ne {s u : ℝ} (hs : s = 1 ∨ s = -1) (hu : u = 1 ∨ u = -1) (hne : s ≠ u) :
    s = -u := by
  rcases hs with rfl | rfl <;> rcases hu with rfl | rfl <;>
    first | exact absurd rfl hne | norm_num

private lemma degree_lt_card_fin_of_mem_degreeLE {n m : ℕ} (hnm : n < m) {p : ℝ[X]}
    (hp : p ∈ Polynomial.degreeLE ℝ n) :
    p.degree < (Finset.univ : Finset (Fin m)).card := by
  rw [Finset.card_univ, Fintype.card_fin]
  exact (Polynomial.mem_degreeLE.mp hp).trans_lt (by norm_cast)

/-- The barycentric weights `∏_{j ≠ k} (t_k - t_j)^{-1}` of an `(n + 2)`-point Remez reference
tuple `t : Fin (n + 2) → ℝ`. -/
noncomputable def remezBarycentricWeight {n : ℕ} (t : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : ℝ :=
  ∏ j ∈ Finset.univ.erase k, (t k - t j)⁻¹

/-- Definitional unfolding of `Polynomial.remezBarycentricWeight`. -/
theorem remezBarycentricWeight_def {n : ℕ} (t : Fin (n + 2) → ℝ) (k : Fin (n + 2)) :
    remezBarycentricWeight t k = ∏ j ∈ Finset.univ.erase k, (t k - t j)⁻¹ := by rfl

/-- The normalized convex weights `|μ_k| / ∑_j |μ_j|` of an `(n + 2)`-point Remez reference tuple
`t : Fin (n + 2) → ℝ`. -/
noncomputable def remezConvexWeight {n : ℕ} (t : Fin (n + 2) → ℝ) (k : Fin (n + 2)) : ℝ :=
  |remezBarycentricWeight t k| / ∑ j, |remezBarycentricWeight t j|

/-- Definitional unfolding of `Polynomial.remezConvexWeight`. -/
theorem remezConvexWeight_def {n : ℕ} (t : Fin (n + 2) → ℝ) (k : Fin (n + 2)) :
    remezConvexWeight t k =
      |remezBarycentricWeight t k| / ∑ j, |remezBarycentricWeight t j| := by rfl

/-- **Barycentric annihilation**: for `n + 2` strictly increasing nodes `t`, the barycentric
weights `Polynomial.remezBarycentricWeight t` annihilate the nodal evaluations of every polynomial
of degree at most `n`. -/
theorem sum_remezBarycentricWeight_mul_eval_eq_zero {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht_mono : StrictMono t) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) :
    ∑ k : Fin (n + 2), remezBarycentricWeight t k * p.eval (t k) = 0 := by
  have hdeg_lt := degree_lt_card_fin_of_mem_degreeLE (m := n + 2) (by omega) hp
  have hcoeff0 : p.coeff (n + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_degree_lt
      ((Polynomial.mem_degreeLE.mp hp).trans_lt (by norm_cast; omega))
  have hsum := Lagrange.coeff_eq_sum ht_mono.injective.injOn hdeg_lt
  rw [Finset.card_univ, Fintype.card_fin, show n + 2 - 1 = n + 1 by omega, hcoeff0, eq_comm] at hsum
  convert hsum using 2 with k
  rw [remezBarycentricWeight_def, Finset.prod_inv_distrib, mul_comm, div_eq_mul_inv]

private lemma remezBarycentricWeight_sign_and_pos {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht_mono : StrictMono t) (k : Fin (n + 2)) :
    (-1 : ℝ) ^ (n + 1) * remezBarycentricWeight t k =
        (-1) ^ (k : ℕ) * |remezBarycentricWeight t k| ∧
      0 < |remezBarycentricWeight t k| := by
  have hpos_abs : 0 < |remezBarycentricWeight t k| := by
    rw [remezBarycentricWeight_def, Finset.abs_prod]
    exact Finset.prod_pos fun j hj ↦
      abs_pos.mpr
        (inv_ne_zero (sub_ne_zero.mpr (ht_mono.injective.ne (Finset.mem_erase.mp hj).1.symm)))
  refine ⟨?_, hpos_abs⟩
  let S₁ : Finset (Fin (n + 2)) := Finset.Iio k
  let S₂ : Finset (Fin (n + 2)) := Finset.Ioi k
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun j hj1 hj2 ↦
    lt_asymm (Finset.mem_Iio.mp hj1) (Finset.mem_Ioi.mp hj2)
  have hunion : S₁ ∪ S₂ = Finset.univ.erase k := by
    ext j
    simp only [S₁, S₂, Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi, Finset.mem_erase,
      Finset.mem_univ, and_true, ne_eq]
    exact ⟨by rintro (h | h); exacts [h.ne, h.ne'], fun hne ↦ lt_or_gt_of_ne hne⟩
  have hcard1 : S₁.card = (k : ℕ) := Fin.card_Iio k
  have hcard2 : S₂.card = n + 1 - (k : ℕ) := by
    have hcard_erase : (Finset.univ.erase k).card = n + 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]; omega
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_erase, hcard1] at hu; omega
  have hprod1 : ∏ j ∈ S₁, (t k - t j)⁻¹ = ∏ j ∈ S₁, |(t k - t j)⁻¹| :=
    Finset.prod_congr rfl fun j hj ↦
      (abs_of_pos (inv_pos.mpr (sub_pos.mpr (ht_mono (Finset.mem_Iio.mp hj))))).symm
  have hprod2 : ∏ j ∈ S₂, (t k - t j)⁻¹ =
      (-1) ^ (n + 1 - (k : ℕ)) * ∏ j ∈ S₂, |(t k - t j)⁻¹| := by
    have htmp : ∏ j ∈ S₂, (t k - t j)⁻¹ = ∏ j ∈ S₂, (-1 : ℝ) * |(t k - t j)⁻¹| :=
      Finset.prod_congr rfl fun j hj ↦ by
        rw [abs_of_neg (inv_lt_zero.mpr (sub_neg.mpr (ht_mono (Finset.mem_Ioi.mp hj))))]; ring
    rw [htmp, Finset.prod_mul_distrib, Finset.prod_const, hcard2]
  have hmu : remezBarycentricWeight t k =
      (-1) ^ (n + 1 - (k : ℕ)) * |remezBarycentricWeight t k| := by
    rw [remezBarycentricWeight_def, Finset.abs_prod, ← hunion, Finset.prod_union hdisj,
      Finset.prod_union hdisj, hprod1, hprod2]; ring
  have hpow : (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 - (k : ℕ)) = (-1 : ℝ) ^ (k : ℕ) := by
    rw [← pow_add, show n + 1 + (n + 1 - (k : ℕ)) = 2 * (n + 1 - (k : ℕ)) + (k : ℕ) by omega,
      pow_add, pow_mul]
    norm_num
  have hlhs_eq : (-1 : ℝ) ^ (n + 1) * remezBarycentricWeight t k =
      ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ (n + 1 - (k : ℕ))) * |remezBarycentricWeight t k| := by
    nth_rewrite 1 [hmu]; ring
  rw [hlhs_eq, hpow]

/-- Each normalized Remez convex weight `Polynomial.remezConvexWeight t k` is strictly positive for
strictly increasing nodes `t`. -/
theorem remezConvexWeight_pos {n : ℕ} {t : Fin (n + 2) → ℝ} (ht_mono : StrictMono t)
    (k : Fin (n + 2)) :
    0 < remezConvexWeight t k :=
  div_pos (remezBarycentricWeight_sign_and_pos ht_mono k).2
    (Finset.sum_pos (fun j _ ↦ (remezBarycentricWeight_sign_and_pos ht_mono j).2)
      Finset.univ_nonempty)

/-- The normalized Remez convex weights sum to `1` for strictly increasing nodes `t`. -/
@[simp, grind =]
theorem sum_remezConvexWeight {n : ℕ} {t : Fin (n + 2) → ℝ} (ht_mono : StrictMono t) :
    ∑ k : Fin (n + 2), remezConvexWeight t k = 1 := by
  have hdenom_pos : 0 < ∑ j : Fin (n + 2), |remezBarycentricWeight t j| :=
    Finset.sum_pos (fun j _ ↦ (remezBarycentricWeight_sign_and_pos ht_mono j).2)
      Finset.univ_nonempty
  simp_rw [remezConvexWeight_def, div_eq_mul_inv, ← Finset.sum_mul]
  exact mul_inv_cancel₀ hdenom_pos.ne'

private lemma sum_remezConvexWeight_mul_negOnePow_eval_eq_zero {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht_mono : StrictMono t) {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) :
    ∑ k : Fin (n + 2), remezConvexWeight t k * (-1) ^ (k : ℕ) * p.eval (t k) = 0 := by
  have hterm : ∀ k : Fin (n + 2), remezConvexWeight t k * (-1) ^ (k : ℕ) * p.eval (t k) =
      ((-1 : ℝ) ^ (n + 1) / ∑ j, |remezBarycentricWeight t j|) *
        (remezBarycentricWeight t k * p.eval (t k)) := fun k ↦ by
    rw [remezConvexWeight_def]
    have hs := (remezBarycentricWeight_sign_and_pos ht_mono k).1
    calc |remezBarycentricWeight t k| / (∑ j, |remezBarycentricWeight t j|) *
          (-1) ^ (k : ℕ) * p.eval (t k)
        = ((-1) ^ (k : ℕ) * |remezBarycentricWeight t k|) /
            (∑ j, |remezBarycentricWeight t j|) * p.eval (t k) := by ring
      _ = ((-1 : ℝ) ^ (n + 1) / ∑ j, |remezBarycentricWeight t j|) *
            (remezBarycentricWeight t k * p.eval (t k)) := by rw [← hs]; ring
  simp_rw [hterm, ← Finset.mul_sum, sum_remezBarycentricWeight_mul_eval_eq_zero ht_mono hp,
    mul_zero]

private lemma eq_sum_remezConvexWeight_of_alt {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {n : ℕ}
    {t : Fin (n + 2) → ℝ} (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    {p : ℝ[X]} (hp : p ∈ Polynomial.degreeLE ℝ n) {η : ℝ}
    (hsys : ∀ k : Fin (n + 2), f ⟨t k, ht k⟩ - p.eval (t k) = (-1) ^ (k : ℕ) * η) :
    η = ∑ k : Fin (n + 2), remezConvexWeight t k * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ := by
  have h1 : ∀ k : Fin (n + 2),
      remezConvexWeight t k * (-1) ^ (k : ℕ) * (f ⟨t k, ht k⟩ - p.eval (t k)) =
        remezConvexWeight t k * η := fun k ↦ by
    rw [hsys k]
    calc remezConvexWeight t k * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * η)
        = remezConvexWeight t k * (((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * η) := by ring
      _ = remezConvexWeight t k * η := by rw [negOnePow_mul_self, one_mul]
  have hrhs : ∑ k : Fin (n + 2),
      remezConvexWeight t k * (-1) ^ (k : ℕ) * (f ⟨t k, ht k⟩ - p.eval (t k)) = η := by
    simp_rw [h1, ← Finset.sum_mul, sum_remezConvexWeight ht_mono, one_mul]
  rw [← hrhs]
  simp_rw [mul_sub, Finset.sum_sub_distrib,
    sum_remezConvexWeight_mul_negOnePow_eval_eq_zero ht_mono hp, sub_zero]

/-- **Unique solvability of the Remez reference system**: for `n + 2` strictly increasing nodes `t`
in `Set.Icc a b`, there exists a unique pair `(p_R, η_R) ∈ Polynomial.degreeLE ℝ n × ℝ` solving
`f(t_k) - p_R(t_k) = (-1)^k η_R` for all `k : Fin (n + 2)`. -/
theorem existsUnique_remezSystem {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {n : ℕ}
    {t : Fin (n + 2) → ℝ} (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    ∃! pη : Polynomial.degreeLE ℝ n × ℝ,
      ∀ k : Fin (n + 2), f ⟨t k, ht k⟩ - pη.1.val.eval (t k) = (-1) ^ (k : ℕ) * pη.2 := by
  have hdenom_pos : 0 < ∑ j : Fin (n + 2), |remezBarycentricWeight t j| :=
    Finset.sum_pos (fun j _ ↦ (remezBarycentricWeight_sign_and_pos ht_mono j).2)
      Finset.univ_nonempty
  set η₀ : ℝ := ∑ k : Fin (n + 2), remezConvexWeight t k * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩
  let r₀ : Fin (n + 2) → ℝ := fun k ↦ f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀
  let p₀ : ℝ[X] := Lagrange.interpolate Finset.univ t r₀
  have hinjOn : Set.InjOn t (Finset.univ : Finset (Fin (n + 2))) := ht_mono.injective.injOn
  have hp₀_eval : ∀ k : Fin (n + 2), p₀.eval (t k) = r₀ k := fun k ↦
    Lagrange.eval_interpolate_at_node r₀ hinjOn (Finset.mem_univ k)
  have hp₀_deg_le_succ : p₀.degree ≤ ((n + 1 : ℕ) : WithBot ℕ) := by
    have hle := Lagrange.degree_interpolate_le r₀ hinjOn
    rwa [Finset.card_univ, Fintype.card_fin] at hle
  have hp₀_coeff : p₀.coeff (n + 1) = 0 := by
    have hsum := Lagrange.coeff_eq_sum hinjOn (Lagrange.degree_interpolate_lt r₀ hinjOn)
    rw [Finset.card_univ, Fintype.card_fin, show n + 2 - 1 = n + 1 by omega] at hsum
    have hsum' : p₀.coeff (n + 1) = ∑ k : Fin (n + 2), remezBarycentricWeight t k * r₀ k := by
      rw [hsum]; refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hp₀_eval k, remezBarycentricWeight_def, Finset.prod_inv_distrib, mul_comm, div_eq_mul_inv]
    have hmul0 : (-1 : ℝ) ^ (n + 1) * p₀.coeff (n + 1) = 0 := by
      rw [hsum', Finset.mul_sum]
      have hterm : ∀ k : Fin (n + 2), (-1 : ℝ) ^ (n + 1) * (remezBarycentricWeight t k * r₀ k) =
          |remezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ -
            |remezBarycentricWeight t k| * η₀ := fun k ↦ by
        calc (-1 : ℝ) ^ (n + 1) * (remezBarycentricWeight t k * r₀ k)
            = ((-1) ^ (k : ℕ) * |remezBarycentricWeight t k|) *
                (f ⟨t k, ht k⟩ - (-1) ^ (k : ℕ) * η₀) := by
                  rw [← mul_assoc, (remezBarycentricWeight_sign_and_pos ht_mono k).1]
          _ = |remezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ -
                |remezBarycentricWeight t k| * (((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * η₀) := by ring
          _ = |remezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ -
                |remezBarycentricWeight t k| * η₀ := by rw [negOnePow_mul_self, one_mul]
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]
      have hη_mul : (∑ k : Fin (n + 2), |remezBarycentricWeight t k|) * η₀ =
          ∑ k : Fin (n + 2), |remezBarycentricWeight t k| * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ := by
        simp only [η₀, remezConvexWeight_def, Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hdenom_pos.ne']
      linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero _ (by norm_num))
  have hp₀_mem : p₀ ∈ Polynomial.degreeLE ℝ n := by
    rw [Polynomial.mem_degreeLE]; by_contra! hgt
    have hdeg_eq : p₀.degree = ((n + 1 : ℕ) : WithBot ℕ) := by
      rcases h : p₀.degree with _ | d
      · rw [h] at hgt; exact absurd hgt (not_lt_of_ge bot_le)
      · rw [h] at hgt hp₀_deg_le_succ
        have := Nat.cast_lt.mp hgt; have := Nat.cast_le.mp hp₀_deg_le_succ
        exact congrArg Nat.cast (by omega : d = n + 1)
    have hne0 : p₀ ≠ 0 := Polynomial.degree_ne_bot.mp (by rw [hdeg_eq]; exact WithBot.coe_ne_bot)
    have hlc := Polynomial.leadingCoeff_ne_zero.mpr hne0
    rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hdeg_eq] at hlc
    exact hlc hp₀_coeff
  refine ⟨(⟨p₀, hp₀_mem⟩, η₀), fun k ↦ by dsimp only; rw [hp₀_eval k]; dsimp only [r₀]; ring, ?_⟩
  rintro ⟨⟨p, hp⟩, η⟩ hsys
  have hη_eq : η = η₀ := eq_sum_remezConvexWeight_of_alt f ht_mono ht hp hsys
  have hp_eq : p = p₀ :=
    Polynomial.eq_of_degrees_lt_of_eval_index_eq Finset.univ hinjOn
      (degree_lt_card_fin_of_mem_degreeLE (by omega) hp)
      (degree_lt_card_fin_of_mem_degreeLE (by omega) hp₀_mem) fun k _ ↦ by
        have hk := hsys k; rw [hη_eq] at hk; rw [hp₀_eval k]; dsimp only [r₀]; linarith
  ext1; · exact Subtype.ext hp_eq
  exact hη_eq

/-- The degree-`n` Remez reference polynomial `p_R` associated with `f : C(Set.Icc a b, ℝ)` and
strictly increasing nodes `t : Fin (n + 2) → ℝ` in `Set.Icc a b`. -/
noncomputable def remezPolynomial (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) : ℝ[X] :=
  (existsUnique_remezSystem f ht_mono ht).choose.1.val

/-- Definitional unfolding of `Polynomial.remezPolynomial`. -/
theorem remezPolynomial_def (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    remezPolynomial a b n f t ht_mono ht =
      (existsUnique_remezSystem f ht_mono ht).choose.1.val := by rfl

/-- `Polynomial.remezPolynomial` has degree at most `n`. -/
theorem remezPolynomial_mem_degreeLE (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    remezPolynomial a b n f t ht_mono ht ∈ Polynomial.degreeLE ℝ n :=
  (existsUnique_remezSystem f ht_mono ht).choose.1.property

/-- The signed Remez reference level `η_R` associated with `f : C(Set.Icc a b, ℝ)` and strictly
increasing nodes `t : Fin (n + 2) → ℝ` in `Set.Icc a b`. -/
noncomputable def remezLevel (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) : ℝ :=
  (existsUnique_remezSystem f ht_mono ht).choose.2

/-- Definitional unfolding of `Polynomial.remezLevel`. -/
theorem remezLevel_def (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    remezLevel a b n f t ht_mono ht =
      (existsUnique_remezSystem f ht_mono ht).choose.2 := by rfl

/-- Defining alternating residual equations of `(remezPolynomial, remezLevel)` on the reference
tuple `t`. -/
@[simp]
theorem remezSystem_spec (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    (k : Fin (n + 2)) :
    f ⟨t k, ht k⟩ - (remezPolynomial a b n f t ht_mono ht).eval (t k) =
      (-1) ^ (k : ℕ) * remezLevel a b n f t ht_mono ht :=
  (existsUnique_remezSystem f ht_mono ht).choose_spec.1 k

/-- Explicit convex-combination formula for `Polynomial.remezLevel`. -/
theorem remezLevel_eq (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    remezLevel a b n f t ht_mono ht =
      ∑ k : Fin (n + 2), remezConvexWeight t k * (-1) ^ (k : ℕ) * f ⟨t k, ht k⟩ :=
  eq_sum_remezConvexWeight_of_alt f ht_mono ht
    (remezPolynomial_mem_degreeLE a b n f t ht_mono ht)
    (remezSystem_spec a b n f t ht_mono ht)

/-- For every polynomial `q ∈ Polynomial.degreeLE ℝ n`, `Polynomial.remezLevel` equals the signed
convex combination of the residual `f - q` at the reference nodes `t`. -/
theorem remezLevel_eq_sum_sub_eval (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    {q : ℝ[X]} (hq : q ∈ Polynomial.degreeLE ℝ n) :
    remezLevel a b n f t ht_mono ht =
      ∑ k : Fin (n + 2),
        remezConvexWeight t k * (-1) ^ (k : ℕ) * (f ⟨t k, ht k⟩ - q.eval (t k)) := by
  have hq_zero := sum_remezConvexWeight_mul_negOnePow_eval_eq_zero ht_mono hq
  simp_rw [mul_sub, Finset.sum_sub_distrib, hq_zero, sub_zero]
  exact remezLevel_eq a b n f t ht_mono ht

private lemma sign_of_real_mul_self (y : ℝ) : (if 0 ≤ y then (1 : ℝ) else -1) * y = |y| := by
  split_ifs with h0
  · rw [one_mul, abs_of_nonneg h0]
  · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h0)]

private lemma sign_of_real_cases (y : ℝ) :
    (if 0 ≤ y then (1 : ℝ) else -1) = 1 ∨ (if 0 ≤ y then (1 : ℝ) else -1) = -1 := by
  split_ifs <;> simp

/-- The magnitude `|remezLevel|` of any Remez reference level bounds
`Polynomial.bestUniformError a b n f` from below. -/
theorem abs_remezLevel_le_bestUniformError (a b : ℝ) (n : ℕ) (f : C(Set.Icc a b, ℝ))
    (t : Fin (n + 2) → ℝ) (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) :
    |remezLevel a b n f t ht_mono ht| ≤ bestUniformError a b n f := by
  classical
  set η := remezLevel a b n f t ht_mono ht
  refine le_bestUniformError_of_forall_le_alternating f
    (remezPolynomial_mem_degreeLE a b n f t ht_mono ht) ht_mono ht (sign_of_real_cases η) fun k ↦ ?_
  have hspec : f ⟨t k, ht k⟩ - (remezPolynomial a b n f t ht_mono ht).eval (t k) =
      (-1) ^ (k : ℕ) * η := remezSystem_spec a b n f t ht_mono ht k
  rw [hspec]
  have heq : (if 0 ≤ η then (1 : ℝ) else -1) * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * η) = |η| := by
    calc (if 0 ≤ η then (1 : ℝ) else -1) * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * η)
        = ((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * ((if 0 ≤ η then (1 : ℝ) else -1) * η) := by ring
      _ = |η| := by rw [negOnePow_mul_self, one_mul, sign_of_real_mul_self]
  exact heq.ge

private lemma card_inter_image_of_erase {n : ℕ} {t t' : Fin (n + 2) → ℝ} (ht_mono : StrictMono t)
    {tStar : ℝ} (htStar_not : ∀ k, tStar ≠ t k) (k_in k_out : Fin (n + 2)) (hk_in : t' k_in = tStar)
    (hmap : ∀ i ≠ k_in, ∃ j ≠ k_out, t' i = t j) (hsurj : ∀ j ≠ k_out, ∃ i, t' i = t j) :
    ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = n + 1 := by
  have heq : (Finset.univ.image t') ∩ (Finset.univ.image t) =
      (Finset.univ.erase k_out).image t := by
    ext y; simp only [Finset.mem_inter, Finset.mem_image, Finset.mem_erase, Finset.mem_univ,
      true_and, and_true, ne_eq]
    refine ⟨?_, fun ⟨j, hj, hy⟩ ↦ by obtain ⟨i, hi⟩ := hsurj j hj; exact ⟨⟨i, hi.trans hy⟩, j, hy⟩⟩
    rintro ⟨⟨i, hi_eq⟩, ⟨j, rfl⟩⟩
    by_cases hi : i = k_in
    · subst hi; exact absurd (hk_in.symm.trans hi_eq) (htStar_not j)
    · obtain ⟨j', hj', htj⟩ := hmap i hi; exact ⟨j', hj', htj.symm.trans hi_eq⟩
  rw [heq, Finset.card_image_of_injOn ht_mono.injective.injOn,
    Finset.card_erase_of_mem (Finset.mem_univ k_out), Finset.card_univ, Fintype.card_fin]; omega

private lemma strictMono_update_of_lt_gt {m : ℕ} {t : Fin m → ℝ} (ht_mono : StrictMono t)
    (k₀ : Fin m) (x : ℝ) (hleft : ∀ i < k₀, t i < x) (hright : ∀ i, k₀ < i → x < t i) :
    StrictMono (Function.update t k₀ x) := by
  intro i j hij
  by_cases hi : i = k₀
  · subst hi; rw [Function.update_self, Function.update_of_ne hij.ne']; exact hright j hij
  · by_cases hj : j = k₀
    · subst hj; rw [Function.update_of_ne hi, Function.update_self]; exact hleft i hij
    · rw [Function.update_of_ne hi, Function.update_of_ne hj]; exact ht_mono hij

private lemma exists_gap_index_of_between {n : ℕ} {t : Fin (n + 2) → ℝ}
    {x : ℝ} (hx_not : ∀ k, x ≠ t k) (hgt0 : t 0 < x) (hlt_last : x < t (Fin.last (n + 1))) :
    ∃ j : Fin (n + 1), t j.castSucc < x ∧ x < t j.succ := by
  let S : Finset (Fin (n + 2)) := Finset.univ.filter fun k ↦ t k < x
  have h0_mem : (0 : Fin (n + 2)) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt0⟩
  have hne_S : S.Nonempty := ⟨0, h0_mem⟩
  let k_max : Fin (n + 2) := S.max' hne_S
  have hk_lt_x : t k_max < x := (Finset.mem_filter.mp (Finset.max'_mem S hne_S)).2
  rcases Fin.eq_castSucc_or_eq_last k_max with ⟨j, hj_eq⟩ | hlast
  · refine ⟨j, hj_eq ▸ hk_lt_x, ?_⟩
    have hnot_lt : ¬ (t j.succ < x) := fun hlt ↦ by
      have hle : j.succ ≤ k_max :=
        Finset.le_max' S j.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      rw [hj_eq] at hle
      exact not_le_of_gt j.castSucc_lt_succ hle
    exact lt_of_le_of_ne (le_of_not_gt hnot_lt) (hx_not j.succ)
  · rw [hlast] at hk_lt_x; exact absurd hk_lt_x (not_lt_of_gt hlt_last)

private lemma exists_singlePointExchange_nodes {a b : ℝ} {n : ℕ} {t : Fin (n + 2) → ℝ}
    (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b) {tStar : ℝ}
    (htStar : tStar ∈ Set.Icc a b) {g : ℝ → ℝ} {A : ℝ} (hA : 0 ≤ A) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (hg_nodes : ∀ k : Fin (n + 2), σ * (-1) ^ (k : ℕ) * g (t k) = A)
    (hgt_star : A < |g tStar|) :
    ∃ (t' : Fin (n + 2) → ℝ) (σ' : ℝ) (k₀ : Fin (n + 2)),
      StrictMono t' ∧ (∀ k, t' k ∈ Set.Icc a b) ∧
      t' k₀ = tStar ∧
      ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = n + 1 ∧
      (σ' = 1 ∨ σ' = -1) ∧
      (∀ k : Fin (n + 2), A ≤ σ' * (-1) ^ (k : ℕ) * g (t' k)) ∧
      σ' * (-1) ^ (k₀ : ℕ) * g (t' k₀) = |g tStar| := by
  classical
  have htStar_not : ∀ k : Fin (n + 2), tStar ≠ t k := fun k heq ↦ by
    have habs_k := congrArg abs (hg_nodes k)
    rw [abs_mul, abs_sign_mul_negOnePow hσ k, one_mul, abs_of_nonneg hA] at habs_k
    exact lt_irrefl A (by rwa [heq, habs_k] at hgt_star)
  let sStar : ℝ := if 0 ≤ g tStar then 1 else -1
  have hsStar : sStar = 1 ∨ sStar = -1 := sign_of_real_cases (g tStar)
  have hsStar_mul : sStar * g tStar = |g tStar| := sign_of_real_mul_self (g tStar)
  have hneg_σ : -σ = 1 ∨ -σ = -1 := by rcases hσ with rfl | rfl <;> simp
  have hex_update : ∀ (k₀ : Fin (n + 2)),
      (∀ i, i < k₀ → t i < tStar) → (∀ i, k₀ < i → tStar < t i) →
      sStar = σ * (-1) ^ (k₀ : ℕ) →
      ∃ (t' : Fin (n + 2) → ℝ) (σ' : ℝ) (k₁ : Fin (n + 2)),
        StrictMono t' ∧ (∀ k, t' k ∈ Set.Icc a b) ∧ t' k₁ = tStar ∧
        ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = n + 1 ∧ (σ' = 1 ∨ σ' = -1) ∧
        (∀ k : Fin (n + 2), A ≤ σ' * (-1) ^ (k : ℕ) * g (t' k)) ∧
        σ' * (-1) ^ (k₁ : ℕ) * g (t' k₁) = |g tStar| := by
    intro k₀ hL hR hmatch
    let t' := Function.update t k₀ tStar
    have ht'_mem : ∀ k, t' k ∈ Set.Icc a b := fun k ↦ by
      by_cases hk : k = k₀; · subst hk; simpa [t'] using htStar
      · simpa [t', hk] using ht k
    refine ⟨t', σ, k₀, strictMono_update_of_lt_gt ht_mono k₀ tStar hL hR, ht'_mem, by simp [t'],
      card_inter_image_of_erase ht_mono htStar_not k₀ k₀ (by simp [t'])
        (fun i hi ↦ ⟨i, hi, Function.update_of_ne hi _ _⟩)
        (fun j hj ↦ ⟨j, Function.update_of_ne hj _ _⟩), hσ, fun k ↦ ?_,
      by simp only [t', Function.update_self, ← hmatch, hsStar_mul]⟩
    by_cases hk : k = k₀
    · subst hk
      simp only [t', Function.update_self, ← hmatch, hsStar_mul]; exact hgt_star.le
    · simp only [t', Function.update_of_ne hk, hg_nodes k, le_rfl]
  by_cases hlt0 : tStar < t 0
  · by_cases hmatch : sStar = σ * (-1) ^ ((0 : Fin (n + 2)) : ℕ)
    · exact hex_update 0 (fun i hi ↦ absurd hi (Fin.not_lt_zero i))
        (fun i hi ↦ hlt0.trans (ht_mono hi)) hmatch
    · have hsStar_opp : sStar = -σ := by
        simpa using opp_of_sign_ne hsStar (sign_mul_negOnePow_cases hσ 0) (by simpa using hmatch)
      let t' : Fin (n + 2) → ℝ := Fin.cons tStar (t ∘ Fin.castSucc)
      refine ⟨t', -σ, 0, ?_, ?_, by simp [t'], ?_, hneg_σ, fun k ↦ ?_,
        by simp only [t', Fin.cons_zero, Fin.val_zero, pow_zero, mul_one, ← hsStar_opp, hsStar_mul]⟩
      · refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simpa [t'] using hlt0
        · simpa [t'] using ht_mono k'.castSucc_lt_succ
      · intro k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simpa [t'] using htStar
        · simpa [t'] using ht k'.castSucc
      · refine card_inter_image_of_erase ht_mono htStar_not 0 (Fin.last (n + 1)) (by simp [t'])
          (fun i hi ↦ ?_) (fun j hj ↦ ?_)
        · rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i', rfl⟩
          · exact absurd rfl hi
          · exact ⟨i'.castSucc, (Fin.castSucc_lt_last i').ne, rfl⟩
        · rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
          · exact ⟨j'.succ, rfl⟩
          · exact absurd rfl hj
      · rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k', rfl⟩
        · simpa [t', ← hsStar_opp, hsStar_mul] using hgt_star.le
        · simp only [t', Fin.cons_succ, Function.comp_apply, Fin.val_succ, pow_succ]
          rw [show -σ * ((-1 : ℝ) ^ (k' : ℕ) * -1) * g (t k'.castSucc) =
            σ * (-1) ^ (k'.castSucc : ℕ) * g (t k'.castSucc) by rw [Fin.val_castSucc]; ring,
            hg_nodes k'.castSucc]
  · by_cases hgt_last : t (Fin.last (n + 1)) < tStar
    · by_cases hmatch : sStar = σ * (-1) ^ ((Fin.last (n + 1)) : ℕ)
      · exact hex_update (Fin.last (n + 1)) (fun i hi ↦ (ht_mono hi).trans hgt_last)
          (fun i hi ↦ absurd hi (not_lt_of_ge (Fin.le_last i))) hmatch
      · have hsStar_opp : sStar = -σ * (-1) ^ (n + 1) := by
          linarith [opp_of_sign_ne hsStar (sign_mul_negOnePow_cases hσ (n + 1))
            (by simpa using hmatch)]
        let t' : Fin (n + 2) → ℝ := Fin.snoc (t ∘ Fin.succ) tStar
        refine ⟨t', -σ, Fin.last (n + 1), ?_, ?_, by simp [t'], ?_, hneg_σ, fun k ↦ ?_,
          by simp only [t', Fin.snoc_last, Fin.val_last, ← hsStar_opp, hsStar_mul]⟩
        · refine Fin.strictMono_iff_lt_succ.mpr fun k ↦ ?_
          rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
          · simp only [t', Fin.snoc_castSucc, Fin.succ_castSucc, Function.comp_apply]
            exact ht_mono (Fin.succ_lt_succ_iff.mpr k'.castSucc_lt_succ)
          · simp only [t', Fin.snoc_castSucc, Fin.succ_last, Fin.snoc_last, Function.comp_apply]
            exact hgt_last
        · intro k; rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
          · simpa [t'] using ht k'.succ
          · simpa [t'] using htStar
        · refine card_inter_image_of_erase ht_mono htStar_not (Fin.last (n + 1)) 0 (by simp [t'])
            (fun i hi ↦ ?_) (fun j hj ↦ ?_)
          · rcases Fin.eq_castSucc_or_eq_last i with ⟨i', rfl⟩ | rfl
            · exact ⟨i'.succ, Fin.succ_ne_zero i', by simp [t']⟩
            · exact absurd rfl hi
          · rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
            · exact absurd rfl hj
            · exact ⟨j'.castSucc, by simp [t']⟩
        · rcases Fin.eq_castSucc_or_eq_last k with ⟨k', rfl⟩ | rfl
          · simp only [t', Fin.snoc_castSucc, Function.comp_apply, Fin.val_castSucc]
            rw [show -σ * (-1 : ℝ) ^ (k' : ℕ) * g (t k'.succ) =
              σ * (-1) ^ (k'.succ : ℕ) * g (t k'.succ) by rw [Fin.val_succ, pow_succ]; ring,
              hg_nodes k'.succ]
          · simpa [t', ← hsStar_opp, hsStar_mul] using hgt_star.le
    · have hgt0 : t 0 < tStar := lt_of_le_of_ne (le_of_not_gt hlt0) (htStar_not 0).symm
      have hlt_last : tStar < t (Fin.last (n + 1)) :=
        lt_of_le_of_ne (le_of_not_gt hgt_last) (htStar_not _)
      obtain ⟨j, hj_left, hj_right⟩ := exists_gap_index_of_between htStar_not hgt0 hlt_last
      by_cases hmatch : sStar = σ * (-1) ^ (j.castSucc : ℕ)
      · exact hex_update j.castSucc (fun i hi ↦ (ht_mono hi).trans hj_left)
          (fun i hi ↦ hj_right.trans_le (ht_mono.monotone (Fin.castSucc_lt_iff_succ_le.mp hi)))
          hmatch
      · have hsStar_succ : sStar = σ * (-1) ^ (j.succ : ℕ) := by
          have hopp := opp_of_sign_ne hsStar (sign_mul_negOnePow_cases hσ j.castSucc) hmatch
          rw [Fin.val_succ, pow_succ, ← Fin.val_castSucc, hopp]; ring
        exact hex_update j.succ
          (fun i hi ↦ (ht_mono.monotone (Fin.le_castSucc_iff.mpr hi)).trans_lt hj_left)
          (fun i hi ↦ hj_right.trans (ht_mono hi)) hsStar_succ

/-- **Single-point Remez exchange strict monotonicity**: whenever `tStar ∈ Set.Icc a b` has
strictly larger residual magnitude `|f(tStar) - p_R(tStar)| > |η_R|` than the current Remez level,
replacing a single node of `t` with `tStar` produces a strictly increasing reference tuple `t'` in
`Set.Icc a b` with strictly larger Remez level `|η_{R'}| > |η_R|`. -/
theorem exists_remezExchange_lt_abs {a b : ℝ} (f : C(Set.Icc a b, ℝ)) {n : ℕ}
    {t : Fin (n + 2) → ℝ} (ht_mono : StrictMono t) (ht : ∀ k, t k ∈ Set.Icc a b)
    {tStar : ℝ} (htStar : tStar ∈ Set.Icc a b)
    (hgt : |remezLevel a b n f t ht_mono ht| <
      |f ⟨tStar, htStar⟩ - (remezPolynomial a b n f t ht_mono ht).eval tStar|) :
    ∃ (t' : Fin (n + 2) → ℝ) (ht'_mono : StrictMono t') (ht' : ∀ k, t' k ∈ Set.Icc a b),
      tStar ∈ Set.range t' ∧
      ((Finset.univ.image t') ∩ (Finset.univ.image t)).card = n + 1 ∧
      |remezLevel a b n f t ht_mono ht| < |remezLevel a b n f t' ht'_mono ht'| := by
  classical
  let pR := remezPolynomial a b n f t ht_mono ht
  let ηR := remezLevel a b n f t ht_mono ht
  let g : ℝ → ℝ := fun x ↦ if hx : x ∈ Set.Icc a b then f ⟨x, hx⟩ - pR.eval x else 0
  have hg_mem : ∀ {x : ℝ} (hx : x ∈ Set.Icc a b), g x = f ⟨x, hx⟩ - pR.eval x := fun hx ↦
    dite_eq_left hx
  let σ : ℝ := if 0 ≤ ηR then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := sign_of_real_cases ηR
  have hg_nodes : ∀ k : Fin (n + 2), σ * (-1) ^ (k : ℕ) * g (t k) = |ηR| := fun k ↦ by
    rw [hg_mem (ht k), show f ⟨t k, ht k⟩ - pR.eval (t k) = (-1) ^ (k : ℕ) * ηR from
      remezSystem_spec a b n f t ht_mono ht k]
    calc σ * (-1) ^ (k : ℕ) * ((-1) ^ (k : ℕ) * ηR)
        = ((-1) ^ (k : ℕ) * (-1) ^ (k : ℕ)) * (σ * ηR) := by ring
      _ = |ηR| := by rw [negOnePow_mul_self, one_mul, sign_of_real_mul_self]
  have hgt_g : |ηR| < |g tStar| := by rwa [hg_mem htStar]
  obtain ⟨t', σ', k₀, ht'_mono, ht', ht'_k0, hcard, hσ', hge_all, heq_k0⟩ :=
    exists_singlePointExchange_nodes ht_mono ht htStar (abs_nonneg ηR) hσ hg_nodes hgt_g
  refine ⟨t', ht'_mono, ht', ⟨k₀, ht'_k0⟩, hcard, ?_⟩
  have hη'_eq := remezLevel_eq_sum_sub_eval a b n f t' ht'_mono ht'
    (remezPolynomial_mem_degreeLE a b n f t ht_mono ht)
  have hσ'_η' : σ' * remezLevel a b n f t' ht'_mono ht' =
      ∑ k : Fin (n + 2), remezConvexWeight t' k * (σ' * (-1) ^ (k : ℕ) * g (t' k)) := by
    rw [hη'_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    change σ' * (remezConvexWeight t' k * (-1) ^ (k : ℕ) * (f ⟨t' k, ht' k⟩ - pR.eval (t' k))) = _
    rw [← hg_mem (ht' k)]; ring
  have hsum_gt : |ηR| <
      ∑ k : Fin (n + 2), remezConvexWeight t' k * (σ' * (-1) ^ (k : ℕ) * g (t' k)) := by
    have hsum_const : |ηR| = ∑ k : Fin (n + 2), remezConvexWeight t' k * |ηR| := by
      rw [← Finset.sum_mul, sum_remezConvexWeight ht'_mono, one_mul]
    rw [hsum_const]
    refine Finset.sum_lt_sum
      (fun k _ ↦ mul_le_mul_of_nonneg_left (hge_all k) (remezConvexWeight_pos ht'_mono k).le)
      ⟨k₀, Finset.mem_univ k₀, ?_⟩
    rw [heq_k0]
    exact mul_lt_mul_of_pos_left hgt_g (remezConvexWeight_pos ht'_mono k₀)
  have habs_σ' : |σ'| = 1 := by rcases hσ' with rfl | rfl <;> simp
  calc |ηR|
      < σ' * remezLevel a b n f t' ht'_mono ht' := by linarith [hσ'_η', hsum_gt]
    _ ≤ |σ' * remezLevel a b n f t' ht'_mono ht'| := le_abs_self _
    _ = |remezLevel a b n f t' ht'_mono ht'| := by rw [abs_mul, habs_σ', one_mul]

end Polynomial
end
