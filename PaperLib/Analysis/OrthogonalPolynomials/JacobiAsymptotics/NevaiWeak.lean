module

public import PaperLib.Analysis.OrthogonalPolynomials.JacobiRecurrence
public import PaperLib.Analysis.OrthogonalPolynomials.SturmLiouvilleDarboux

import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Measure

/-!
# Nevai Class Weak Asymptotics of Orthonormal Polynomials and Interior Jacobi Rates

Develops Van Assche's weak convergence theorem for squared orthonormal polynomials in the Nevai
class `M(b₀, a₀)` with convergent symmetric three-term recurrence coefficients, together with its
specialization to classical orthonormal Jacobi polynomials on `[-1, 1]` and two-sided `Θ(n⁻¹)`
asymptotics for weighted interior `L²` integrals of unnormalized Jacobi polynomials.

## Main declarations

* `MeasureTheory.exists_ae_abs_le_of_threeTermRecurrence`: uniform almost-everywhere support bound
  for any orthonormal polynomial family satisfying a three-term recurrence with convergent
  coefficients.
* `MeasureTheory.tendsto_integral_pow_mul_sq_of_threeTermRecurrence`: moment convergence of
  `∫ x ^ k * p_n(x)² dμ` to the shifted arcsine moment on `[b₀ - 2 a₀, b₀ + 2 a₀]`.
* `MeasureTheory.tendsto_integral_mul_sq_of_continuous_of_threeTermRecurrence`: Van Assche weak
  convergence of `∫ f(x) p_n(x)² dμ` for bounded continuous test functions `f : ℝ → ℝ`.
* `Polynomial.hasFiniteMoments_jacobiMeasure`,
  `Polynomial.isOrthonormalPolySystem_orthonormalJacobiPoly`,
  `Polynomial.tendsto_integral_orthonormalJacobiPoly_sq_mul`: classical Jacobi specialization on
  `[-1, 1]` for `-1 < α`, `-1 < β` and any `f` continuous on `[-1, 1]`.
* `Polynomial.tendsto_mul_jacobiNormSq`,
  `Polynomial.jacobiNormSq_isTheta`,
  `Polynomial.integral_jacobiWeight_mul_continuous_isTheta`,
  `Polynomial.integral_jacobiWeight_mul_Icc_isTheta`: exact limit `n * h_n^{(α, β)} → 2^{α + β}`
  and two-sided `Θ(n⁻¹)` asymptotics for weighted Jacobi squared integrals on `[-1, 1]` and
  interior subintervals `[a, b] ⊆ (-1, 1)`.
* `Polynomial.tendsto_integral_legendre_orthonormal_sq`,
  `MeasureTheory.shifted_arcsine_integral_inv_one_add_sq_ne`: positive Legendre specialization and
  negative off-centered sharpness witness at `a₀ = 1 / 2`, `b₀ = 3`.

## References

* Leonardo Cunha, Gauthier Gidel, Fabian Pedregosa, Damien Scieur, Courtney Paquette, *Only
  Tails Matter: Average-Case Universality and Robustness in the Convex Regime*, arXiv:2206.09901
  (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Asymptotics ENNReal Nat Topology

namespace MeasureTheory

/-! ### Section 1: Finite-stencil recurrence, uniform support bound, and Nevai moments -/

section Stencil

private def recStepCoeff (a b : ℕ → ℝ) (m : ℕ) (r : ℤ) : ℝ :=
  if r = -1 then if m = 0 then 0 else a m
  else if r = 0 then b m else if r = 1 then a (m + 1) else 0

private lemma recStepCoeff_neg_one (a b : ℕ → ℝ) (m : ℕ) :
    recStepCoeff a b m (-1) = if m = 0 then 0 else a m := by simp [recStepCoeff]

private lemma recStepCoeff_zero (a b : ℕ → ℝ) (m : ℕ) :
    recStepCoeff a b m 0 = b m := by simp [recStepCoeff]

private lemma recStepCoeff_one (a b : ℕ → ℝ) (m : ℕ) :
    recStepCoeff a b m 1 = a (m + 1) := by simp [recStepCoeff]

private lemma recStepCoeff_of_abs_gt_one (a b : ℕ → ℝ) (m : ℕ) {r : ℤ}
    (hr : r ∉ ({-1, 0, 1} : Finset ℤ)) : recStepCoeff a b m r = 0 := by
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
  simp [recStepCoeff, hr.1, hr.2.1, hr.2.2]

private lemma abs_recStepCoeff_le {a b : ℕ → ℝ} {A B : ℝ} (hA0 : 0 ≤ A)
    (ha : ∀ n, |a n| ≤ A) (hb : ∀ n, |b n| ≤ B) (m : ℕ) (r : ℤ) :
    |recStepCoeff a b m r| ≤
      if r = -1 then A else if r = 0 then B else if r = 1 then A else 0 := by
  dsimp only [recStepCoeff]; split_ifs; · simpa using hA0
  · exact ha m
  · exact hb m
  · exact ha (m + 1)
  · simp

private lemma X_mul_shiftedPoly_eq_sum {p : ℕ → ℝ[X]} {a b : ℕ → ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1))) (m : ℤ) :
    X * shiftedPoly p m = ∑ r ∈ ({-1, 0, 1} : Finset ℤ),
      C (if 0 ≤ m then recStepCoeff a b m.toNat r else 0) * shiftedPoly p (m + r) := by
  by_cases hm : 0 ≤ m
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    simp only [hm, ↓reduceIte, Int.toNat_natCast, shiftedPoly_natCast]
    rw [show ({-1, 0, 1} : Finset ℤ) = insert (-1) (insert 0 {1}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      recStepCoeff_neg_one, recStepCoeff_zero, recStepCoeff_one, add_zero, shiftedPoly_natCast,
      show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega, shiftedPoly_natCast, hrec k]
    cases k with
    | zero => simp only [Nat.cast_zero, zero_add, ↓reduceIte, map_zero, zero_mul, add_zero]; ring
    | succ k' =>
      have hk' : (k' + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero k'
      rw [ite_eq_right hk', ite_eq_right hk', Nat.add_sub_cancel,
        show ((k' + 1 : ℕ) : ℤ) + -1 = (k' : ℤ) by omega, shiftedPoly_natCast]; ring
  · rw [shiftedPoly_of_neg (not_le.mp hm), mul_zero]
    exact (Finset.sum_eq_zero fun _ _ ↦ by simp [hm]).symm

private def stencilConv (step : ℤ → ℤ → ℝ) : ℕ → ℤ → ℝ
  | 0, j => if j = 0 then 1 else 0
  | k + 1, j => ∑ r ∈ ({-1, 0, 1} : Finset ℤ), stencilConv step k (j - r) * step (j - r) r

private lemma stencilConv_eq_zero_of_lt_natAbs (step : ℤ → ℤ → ℝ) :
    ∀ (k : ℕ) (j : ℤ), k < j.natAbs → stencilConv step k j = 0
  | 0, j, hj => by
    have hj0 : j ≠ 0 := fun h ↦ by subst h; simp at hj
    simp [stencilConv, hj0]
  | k + 1, j, hj => Finset.sum_eq_zero fun r hr ↦ by
    have hr_abs : r.natAbs ≤ 1 := by fin_cases hr <;> decide
    rw [stencilConv_eq_zero_of_lt_natAbs step k (j - r) (by omega), zero_mul]

private lemma sum_stencilConv_reindex {M : Type*} [AddCommMonoid M] (step : ℤ → ℤ → ℝ)
    (v : ℤ → ℝ → M) (hv0 : ∀ j, v j 0 = 0) (hv_add : ∀ j x y, v j (x + y) = v j x + v j y)
    (k : ℕ) :
    (∑ i ∈ Finset.Icc (-(k : ℤ)) k,
      ∑ r ∈ ({-1, 0, 1} : Finset ℤ), v (i + r) (stencilConv step k i * step i r)) =
    ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1), v j (stencilConv step (k + 1) j) := by
  have hinner : ∀ i ∈ Finset.Icc (-(k : ℤ)) k,
      ∑ r ∈ ({-1, 0, 1} : Finset ℤ), v (i + r) (stencilConv step k i * step i r) =
      ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1), ∑ r ∈ ({-1, 0, 1} : Finset ℤ),
        if i = j - r then v j (stencilConv step k i * step i r) else 0 := fun i hi ↦ by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hi_mem : i + r ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1) := by
      rw [Finset.mem_Icc] at hi ⊢
      have hr_bdd : -1 ≤ r ∧ r ≤ 1 := by fin_cases hr <;> decide
      push_cast; omega
    rw [Finset.sum_eq_single (i + r)]
    · simp
    · intro j _ hj; exact ite_eq_right (show i ≠ j - r by omega)
    · intro hnot; exact (hnot hi_mem).elim
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_comm]
  have hsum_r : ∀ r ∈ ({-1, 0, 1} : Finset ℤ),
      (∑ i ∈ Finset.Icc (-(k : ℤ)) k,
        if i = j - r then v j (stencilConv step k i * step i r) else 0) =
      v j (stencilConv step k (j - r) * step (j - r) r) := fun r _ ↦ by
    by_cases hmem : j - r ∈ Finset.Icc (-(k : ℤ)) k
    · rw [Finset.sum_eq_single (j - r)]; · simp
      · intro i _ hi; exact ite_eq_right hi
      · intro hnot; exact (hnot hmem).elim
    · have hz : ∀ i ∈ Finset.Icc (-(k : ℤ)) k,
          (if i = j - r then v j (stencilConv step k i * step i r) else 0) = 0 :=
        fun i hi ↦ ite_eq_right (fun (heq : i = j - r) ↦ hmem (heq ▸ hi))
      rw [Finset.sum_eq_zero hz, stencilConv_eq_zero_of_lt_natAbs step k (j - r)
        (by rw [Finset.mem_Icc] at hmem; omega), zero_mul, hv0]
  rw [Finset.sum_congr rfl hsum_r, stencilConv]
  have hmap : ∀ s : Finset ℤ, ∀ f : ℤ → ℝ, v j (∑ r ∈ s, f r) = ∑ r ∈ s, v j (f r) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [hv0]
    | insert r s hrs ih => rw [Finset.sum_insert hrs, hv_add, ih, Finset.sum_insert hrs]
  exact (hmap _ _).symm

private def recStepAt (a b : ℕ → ℝ) (n : ℕ) (s r : ℤ) : ℝ :=
  if 0 ≤ (n : ℤ) + s then recStepCoeff a b ((n : ℤ) + s).toNat r else 0

private def recPowCoeff (a b : ℕ → ℝ) (k n : ℕ) (j : ℤ) : ℝ :=
  stencilConv (recStepAt a b n) k j

private lemma X_pow_mul_eq_sum_recPowCoeff {p : ℕ → ℝ[X]} {a b : ℕ → ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1))) :
    ∀ (k n : ℕ), X ^ k * p n =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, C (recPowCoeff a b k n j) * shiftedPoly p ((n : ℤ) + j)
  | 0, n => by simp [recPowCoeff, stencilConv]
  | k + 1, n => by
    rw [pow_succ', mul_assoc, X_pow_mul_eq_sum_recPowCoeff hrec k n, Finset.mul_sum]
    have hexp : ∀ i ∈ Finset.Icc (-(k : ℤ)) k,
        X * (C (recPowCoeff a b k n i) * shiftedPoly p ((n : ℤ) + i)) =
          ∑ r ∈ ({-1, 0, 1} : Finset ℤ),
            C (stencilConv (recStepAt a b n) k i * recStepAt a b n i r) *
              shiftedPoly p ((n : ℤ) + (i + r)) := fun i _ ↦ by
      rw [mul_left_comm X, X_mul_shiftedPoly_eq_sum hrec ((n : ℤ) + i), Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by rw [← mul_assoc, ← map_mul, add_assoc]; rfl
    rw [Finset.sum_congr rfl hexp]
    exact sum_stencilConv_reindex (recStepAt a b n)
      (fun j c ↦ C c * shiftedPoly p ((n : ℤ) + j))
      (fun _ ↦ by simp) (fun _ _ _ ↦ by rw [map_add, add_mul]) k

private lemma integral_pow_mul_sq_eq_recPowCoeff {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hμ : HasFiniteMoments μ) (hp : IsOrthonormalPolySystem μ p) {a b : ℕ → ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1))) (k n : ℕ) :
    ∫ x, x ^ k * ((p n).eval x) ^ 2 ∂μ = recPowCoeff a b k n 0 := by
  have heq : ∫ x, x ^ k * ((p n).eval x) ^ 2 ∂μ = polyInner μ (X ^ k * p n) (p n) := by
    rw [polyInner_def]
    refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
    simp only [eval_mul, eval_pow, eval_X, sq]; ring
  rw [heq, X_pow_mul_eq_sum_recPowCoeff hrec k n, polyInner_sum_left hμ]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · rw [add_zero, shiftedPoly_natCast, polyInner_C_mul_left, hp.polyInner_self, mul_one]
  · intro j _ hj0
    by_cases hnj : 0 ≤ (n : ℤ) + j
    · rw [shiftedPoly_of_nonneg hnj, polyInner_C_mul_left, hp.polyInner_ne (by omega), mul_zero]
    · rw [shiftedPoly_of_neg (not_le.mp hnj), mul_zero, polyInner_zero_left]
  · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim

/-! #### Constant-stencil recurrence and Chebyshev integral identity -/

private def constStepCoeff (a₀ b₀ : ℝ) (r : ℤ) : ℝ :=
  if r = -1 then a₀ else if r = 0 then b₀ else if r = 1 then a₀ else 0

private def constPowCoeff (a₀ b₀ : ℝ) (k : ℕ) (j : ℤ) : ℝ :=
  stencilConv (fun _ r ↦ constStepCoeff a₀ b₀ r) k j

private lemma tendsto_recStepCoeff {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (s r : ℤ) :
    Tendsto (fun n : ℕ ↦ recStepAt a b n s r) atTop (𝓝 (constStepCoeff a₀ b₀ r)) := by
  let N₀ : ℕ := s.natAbs + 1
  have hshift : Tendsto (fun n : ℕ ↦ ((n : ℤ) + s).toNat) atTop atTop :=
    tendsto_atTop_atTop.mpr fun M ↦ ⟨M + N₀, fun n hn ↦ by omega⟩
  by_cases hr1 : r = -1
  · subst hr1; simp only [constStepCoeff, ↓reduceIte]
    refine (ha.comp hshift).congr' ?_
    filter_upwards [eventually_ge_atTop N₀] with n hn
    dsimp only [Function.comp_apply, recStepAt]
    rw [ite_eq_left (by omega : 0 ≤ (n : ℤ) + s), recStepCoeff_neg_one, ite_eq_right (by omega)]
  · by_cases hr0 : r = 0
    · subst hr0; rw [show constStepCoeff a₀ b₀ 0 = b₀ by simp [constStepCoeff]]
      refine (hb.comp hshift).congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      dsimp only [Function.comp_apply, recStepAt]
      rw [ite_eq_left (by omega : 0 ≤ (n : ℤ) + s), recStepCoeff_zero]
    · by_cases hrp1 : r = 1
      · subst hrp1; rw [show constStepCoeff a₀ b₀ 1 = a₀ by simp [constStepCoeff]]
        refine ((ha.comp (tendsto_add_atTop_nat 1)).comp hshift).congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with n hn
        dsimp only [Function.comp_apply, recStepAt]
        rw [ite_eq_left (by omega : 0 ≤ (n : ℤ) + s), recStepCoeff_one]
      · rw [show constStepCoeff a₀ b₀ r = 0 by simp [constStepCoeff, hr1, hr0, hrp1]]
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_ge_atTop N₀] with n hn
        dsimp only [recStepAt]
        rw [ite_eq_left (by omega : 0 ≤ (n : ℤ) + s), recStepCoeff_of_abs_gt_one]
        simp [hr1, hr0, hrp1]

private lemma tendsto_recPowCoeff {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    ∀ (k : ℕ) (j : ℤ),
      Tendsto (fun n : ℕ ↦ recPowCoeff a b k n j) atTop (𝓝 (constPowCoeff a₀ b₀ k j))
  | 0, j => by simp only [recPowCoeff, constPowCoeff, stencilConv]; exact tendsto_const_nhds
  | k + 1, j => by
    simp only [recPowCoeff, constPowCoeff, stencilConv]
    exact tendsto_finsetSum _ fun r _ ↦
      (tendsto_recPowCoeff ha hb k (j - r)).mul (tendsto_recStepCoeff ha hb (j - r) r)

private lemma sum_abs_recPowCoeff_le {a b : ℕ → ℝ} {A B : ℝ} (hA0 : 0 ≤ A) (hB0 : 0 ≤ B)
    (ha : ∀ n, |a n| ≤ A) (hb : ∀ n, |b n| ≤ B) :
    ∀ (k n : ℕ), ∑ j ∈ Finset.Icc (-(k : ℤ)) k, |recPowCoeff a b k n j| ≤ (2 * A + B) ^ k
  | 0, _ => by simp [recPowCoeff, stencilConv]
  | k + 1, n => by
    let w : ℤ → ℝ := fun r ↦ if r = -1 then A else if r = 0 then B else if r = 1 then A else 0
    have hw_nn : ∀ r : ℤ, 0 ≤ w r := fun r ↦ by dsimp only [w]; split_ifs <;> linarith
    have hterm : ∀ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1),
        |recPowCoeff a b (k + 1) n j| ≤
          ∑ r ∈ ({-1, 0, 1} : Finset ℤ), |recPowCoeff a b k n (j - r)| * w r := fun j _ ↦ by
      simp only [recPowCoeff, stencilConv, recStepAt]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun r _ ↦ ?_)
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hpos : 0 ≤ (n : ℤ) + (j - r)
      · rw [ite_eq_left hpos]; exact abs_recStepCoeff_le hA0 ha hb _ r
      · rw [ite_eq_right hpos, abs_zero]; exact hw_nn r
    have hswap : (∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1),
          ∑ r ∈ ({-1, 0, 1} : Finset ℤ), |recPowCoeff a b k n (j - r)| * w r) =
        ∑ r ∈ ({-1, 0, 1} : Finset ℤ),
          (∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1), |recPowCoeff a b k n (j - r)|) * w r := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul _ _ _).symm
    have hmid : (∑ r ∈ ({-1, 0, 1} : Finset ℤ),
          (∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1), |recPowCoeff a b k n (j - r)|) * w r) ≤
        ∑ r ∈ ({-1, 0, 1} : Finset ℤ), (2 * A + B) ^ k * w r :=
      Finset.sum_le_sum fun r hr ↦ mul_le_mul_of_nonneg_right (by
        have hbij : ∑ j ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ)) (k + 1), |recPowCoeff a b k n (j - r)| =
            ∑ i ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ) - r) ((k + 1 : ℕ) - r), |recPowCoeff a b k n i| :=
          Finset.sum_bij (fun j _ ↦ j - r) (fun _ hj ↦ by rw [Finset.mem_Icc] at hj ⊢; omega)
            (fun _ _ _ _ h ↦ by omega) (fun i hi ↦ by
              rw [Finset.mem_Icc] at hi
              exact ⟨i + r, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ rfl)
        have hsub : ∑ i ∈ Finset.Icc (-((k + 1 : ℕ) : ℤ) - r) ((k + 1 : ℕ) - r),
              |recPowCoeff a b k n i| =
            ∑ i ∈ Finset.Icc (-(k : ℤ)) k, |recPowCoeff a b k n i| := by
          symm; refine Finset.sum_subset (fun i hi ↦ ?_) (fun i _ hnot ↦ ?_)
          · rw [Finset.mem_Icc] at hi ⊢
            have hr_bdd : -1 ≤ r ∧ r ≤ 1 := by fin_cases hr <;> decide
            push_cast; omega
          · rw [recPowCoeff, stencilConv_eq_zero_of_lt_natAbs _ k i
              (by rw [Finset.mem_Icc] at hnot; omega), abs_zero]
        rw [hbij, hsub]; exact sum_abs_recPowCoeff_le hA0 hB0 ha hb k n) (hw_nn r)
    refine (Finset.sum_le_sum hterm).trans (hswap.trans_le (hmid.trans_eq ?_))
    rw [show ({-1, 0, 1} : Finset ℤ) = insert (-1) (insert 0 {1}) from rfl,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    dsimp only [w]
    simp only [↓reduceIte, show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
      show (1 : ℤ) ≠ 0 by decide]; ring

private lemma shifted_chebyshevT_pow_eq_sum_constPowCoeff (a₀ b₀ x : ℝ) :
    ∀ k : ℕ, (b₀ + 2 * a₀ * x) ^ k =
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, constPowCoeff a₀ b₀ k j * (Chebyshev.T ℝ j).eval x
  | 0 => by simp [constPowCoeff, stencilConv]
  | k + 1 => by
    have hstep_T : ∀ i : ℤ, (b₀ + 2 * a₀ * x) * (Chebyshev.T ℝ i).eval x =
        ∑ r ∈ ({-1, 0, 1} : Finset ℤ), constStepCoeff a₀ b₀ r * (Chebyshev.T ℝ (i + r)).eval x :=
      fun i ↦ by
        have hmul := congrArg (eval x) (Chebyshev.T_mul_T ℝ i 1)
        simp only [eval_add, eval_mul, eval_ofNat, Chebyshev.T_one, eval_X] at hmul
        rw [show ({-1, 0, 1} : Finset ℤ) = insert (-1) (insert 0 {1}) from rfl,
          Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
        dsimp only [constStepCoeff]
        simp only [↓reduceIte, show (0 : ℤ) ≠ -1 by decide, show (1 : ℤ) ≠ -1 by decide,
          show (1 : ℤ) ≠ 0 by decide, add_zero, show i + -1 = i - 1 by omega]
        linear_combination a₀ * hmul
    rw [pow_succ', shifted_chebyshevT_pow_eq_sum_constPowCoeff a₀ b₀ x k, Finset.mul_sum]
    have hexp : ∀ i ∈ Finset.Icc (-(k : ℤ)) k,
        (b₀ + 2 * a₀ * x) * (constPowCoeff a₀ b₀ k i * (Chebyshev.T ℝ i).eval x) =
          ∑ r ∈ ({-1, 0, 1} : Finset ℤ),
            (stencilConv (fun _ r ↦ constStepCoeff a₀ b₀ r) k i * constStepCoeff a₀ b₀ r) *
              (Chebyshev.T ℝ (i + r)).eval x := fun i _ ↦ by
      rw [mul_left_comm, hstep_T i, Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ ↦ by dsimp only [constPowCoeff]; ring
    rw [Finset.sum_congr rfl hexp]
    exact sum_stencilConv_reindex (fun _ r ↦ constStepCoeff a₀ b₀ r)
      (fun j c ↦ c * (Chebyshev.T ℝ j).eval x) (fun _ ↦ by simp) (fun _ _ _ ↦ add_mul _ _ _) k

private lemma integral_one_div_sqrt_one_sub_sq :
    ∫ u in (-1 : ℝ)..1, (1 : ℝ) / Real.sqrt (1 - u ^ 2) = Real.pi := by
  have h0 := Chebyshev.integral_eval_T_real_measureT_zero
  rw [Chebyshev.integral_measureT] at h0
  have hc : (∫ u in (-1 : ℝ)..1, (1 : ℝ) / Real.sqrt (1 - u ^ 2)) =
      ∫ u in (-1 : ℝ)..1, (Chebyshev.T ℝ 0).eval u * √(1 - u ^ 2)⁻¹ :=
    intervalIntegral.integral_congr fun u _ ↦ by simp [Real.sqrt_inv, div_eq_mul_inv]
  rw [hc, h0]

private lemma constPowCoeff_zero_eq_arcsine_moment (a₀ b₀ : ℝ) (k : ℕ) :
    constPowCoeff a₀ b₀ k 0 =
      (1 / Real.pi) * ∫ u in (-1 : ℝ)..1, (b₀ + 2 * a₀ * u) ^ k / Real.sqrt (1 - u ^ 2) := by
  have hint_T : ∀ j : ℤ, Integrable (fun u : ℝ ↦ (Chebyshev.T ℝ j).eval u) Chebyshev.measureT :=
    fun j ↦ Chebyshev.integrable_measureT (Chebyshev.T ℝ j).continuous.continuousOn
  have heq : (fun u : ℝ ↦ (b₀ + 2 * a₀ * u) ^ k) = fun u : ℝ ↦
      ∑ j ∈ Finset.Icc (-(k : ℤ)) k, constPowCoeff a₀ b₀ k j * (Chebyshev.T ℝ j).eval u :=
    funext fun u ↦ shifted_chebyshevT_pow_eq_sum_constPowCoeff a₀ b₀ u k
  have hm : ∫ u, (b₀ + 2 * a₀ * u) ^ k ∂Chebyshev.measureT = Real.pi * constPowCoeff a₀ b₀ k 0 := by
    rw [heq, integral_finsetSum _ fun j _ ↦ (hint_T j).const_mul _, Finset.sum_eq_single (0 : ℤ)]
    · rw [integral_const_mul, Chebyshev.integral_eval_T_real_measureT_zero, mul_comm]
    · intro j _ hj0
      rw [integral_const_mul, Chebyshev.integral_eval_T_real_measureT_of_ne_zero hj0, mul_zero]
    · intro hnot; exact (hnot (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)).elim
  have hmeas : ∫ u, (b₀ + 2 * a₀ * u) ^ k ∂Chebyshev.measureT =
      ∫ u in (-1 : ℝ)..1, (b₀ + 2 * a₀ * u) ^ k / Real.sqrt (1 - u ^ 2) := by
    rw [Chebyshev.integral_measureT]
    exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sqrt_inv, div_eq_mul_inv]
  rw [← hmeas, hm]; field_simp [Real.pi_ne_zero]

/-! #### Uniform support bound from bounded three-term recurrence -/

private lemma exists_abs_le_of_tendsto (u : ℕ → ℝ) {L : ℝ} (hu : Tendsto u atTop (𝓝 L)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, |u n| ≤ C := by
  obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (c := (0 : ℝ)).mp
    (Metric.isBounded_range_of_tendsto u hu)
  refine ⟨max 0 R, le_max_left 0 R, fun n ↦ ?_⟩
  have hn : u n ∈ Metric.closedBall (0 : ℝ) R := hR ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hn
  exact hn.trans (le_max_right 0 R)

/-- Uniform almost-everywhere support bound for any orthonormal polynomial family `p : ℕ → ℝ[X]`
satisfying a symmetric three-term recurrence with convergent coefficients `a_n → a₀` and
`b_n → b₀`. -/
theorem exists_ae_abs_le_of_threeTermRecurrence {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hμ : HasFiniteMoments μ) (hp : IsOrthonormalPolySystem μ p) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1)))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) :
    ∃ M > 0, ∀ n : ℕ, ∀ᵐ x ∂μ, (p n).eval x ≠ 0 → |x| ≤ M := by
  obtain ⟨A, hA0, ha_bdd⟩ := exists_abs_le_of_tendsto a ha
  obtain ⟨B, hB0, hb_bdd⟩ := exists_abs_le_of_tendsto b hb
  let M : ℝ := 2 * A + B + 1
  refine ⟨M, by dsimp only [M]; linarith, fun n ↦ ?_⟩
  have hmom_le : ∀ k : ℕ, ∫ x, x ^ (2 * k) * ((p n).eval x) ^ 2 ∂μ ≤ (2 * A + B) ^ (2 * k) :=
    fun k ↦ by
      rw [integral_pow_mul_sq_eq_recPowCoeff hμ hp hrec (2 * k) n]
      have h0_mem : (0 : ℤ) ∈ Finset.Icc (-((2 * k : ℕ) : ℤ)) (2 * k) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      exact (le_abs_self _).trans ((Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) h0_mem).trans
        (sum_abs_recPowCoeff_le hA0 hB0 ha_bdd hb_bdd (2 * k) n))
  have h_eps : ∀ m : ℕ, ∀ᵐ x ∂μ, (p n).eval x ≠ 0 → |x| ≤ M + 1 / ((m : ℝ) + 1) := fun m ↦ by
    let R : ℝ := M + 1 / ((m : ℝ) + 1)
    have hR_gt : 2 * A + B < R := by
      dsimp only [R, M]
      have : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith
    have hR_pos : 0 < R := by linarith
    let S : Set ℝ := {x : ℝ | R < |x|}
    have hS_meas : MeasurableSet S := measurableSet_lt measurable_const continuous_abs.measurable
    let g : ℝ → ℝ := S.indicator fun x ↦ ((p n).eval x) ^ 2
    have hg_nonneg : 0 ≤ g := fun x ↦ Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
    have hg_int : Integrable g μ := (hp.integrable_sq n).indicator hS_meas
    have hg_bound : ∀ k : ℕ, ∫ x, g x ∂μ ≤ ((2 * A + B) / R) ^ (2 * k) := fun k ↦ by
      have hpoint : ∀ x : ℝ, R ^ (2 * k) * g x ≤ x ^ (2 * k) * ((p n).eval x) ^ 2 := fun x ↦ by
        by_cases hx : x ∈ S
        · dsimp only [g]; rw [Set.indicator_of_mem hx]
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          simpa only [pow_mul, sq_abs] using pow_le_pow_left₀ hR_pos.le (le_of_lt hx) (2 * k)
        · dsimp only [g]; rw [Set.indicator_of_notMem hx, mul_zero]
          exact mul_nonneg (by rw [pow_mul]; exact pow_nonneg (sq_nonneg x) k) (sq_nonneg _)
      have hint_rhs : Integrable (fun x : ℝ ↦ x ^ (2 * k) * ((p n).eval x) ^ 2) μ := by
        simpa only [eval_mul, eval_pow, eval_X, sq] using
          integrable_mul_eval_of_hasFiniteMoments hμ (X ^ (2 * k)) (p n * p n)
      have hmul_int := integral_mono (hg_int.const_mul (R ^ (2 * k))) hint_rhs hpoint
      rw [integral_const_mul] at hmul_int
      rw [div_pow, le_div_iff₀ (pow_pos hR_pos (2 * k)), mul_comm]
      exact hmul_int.trans (hmom_le k)
    have htend : Tendsto (fun k : ℕ ↦ ((2 * A + B) / R) ^ (2 * k)) atTop (𝓝 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg (by linarith) hR_pos.le)
        ((div_lt_one hR_pos).mpr hR_gt)).comp (tendsto_id.const_mul_atTop' (by norm_num : 0 < 2))
    have hint_eq0 : ∫ x, g x ∂μ = 0 :=
      le_antisymm (ge_of_tendsto htend (Eventually.of_forall hg_bound)) (integral_nonneg hg_nonneg)
    have hae_zero : g =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hg_nonneg hg_int).mp hint_eq0
    filter_upwards [hae_zero] with x hx hp_ne
    by_contra hgt
    have hgx : g x = ((p n).eval x) ^ 2 := Set.indicator_of_mem (not_le.mp hgt : x ∈ S) _
    exact hp_ne (sq_eq_zero_iff.mp (by simpa [hgx] using hx))
  rw [← ae_all_iff] at h_eps
  filter_upwards [h_eps] with x hx hp_ne
  have hlim : Tendsto (fun m : ℕ ↦ M + 1 / ((m : ℝ) + 1)) atTop (𝓝 (M + 0)) :=
    tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦ hx m hp_ne)

/-- **Nevai moment convergence**: for any Borel measure `μ` on `ℝ` with finite moments and any
orthonormal polynomial system `p : ℕ → ℝ[X]` satisfying the symmetric three-term recurrence with
`a_n → a₀` and `b_n → b₀`, the `k`-th moments of `p_n(x)² dμ(x)` converge to the `k`-th moment of
the shifted arcsine law on `[b₀ - 2 a₀, b₀ + 2 a₀]`. -/
theorem tendsto_integral_pow_mul_sq_of_threeTermRecurrence {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hμ : HasFiniteMoments μ) (hp : IsOrthonormalPolySystem μ p) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1)))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (k : ℕ) :
    Tendsto (fun n ↦ ∫ x, x ^ k * ((p n).eval x) ^ 2 ∂μ) atTop
      (𝓝 ((1 / Real.pi) * ∫ u in (-1 : ℝ)..1, (b₀ + 2 * a₀ * u) ^ k / Real.sqrt (1 - u ^ 2))) := by
  simp_rw [integral_pow_mul_sq_eq_recPowCoeff hμ hp hrec k, ← constPowCoeff_zero_eq_arcsine_moment]
  exact tendsto_recPowCoeff ha hb k 0

end Stencil

/-! ### Section 2: Van Assche weak convergence for bounded continuous test functions -/

section WeakConvergence

private lemma tendsto_integral_eval_mul_sq_of_threeTermRecurrence {μ : Measure ℝ} {p : ℕ → ℝ[X]}
    (hμ : HasFiniteMoments μ) (hp : IsOrthonormalPolySystem μ p) {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1)))
    (ha : Tendsto a atTop (𝓝 a₀)) (hb : Tendsto b atTop (𝓝 b₀)) (q : ℝ[X]) :
    Tendsto (fun n ↦ ∫ x, q.eval x * ((p n).eval x) ^ 2 ∂μ) atTop
      (𝓝 ((1 / Real.pi) * ∫ u in (-1 : ℝ)..1,
        q.eval (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2))) := by
  have hpoly_eq : ∀ x : ℝ, q.eval x = ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * x ^ k :=
    fun x ↦ by conv_lhs => rw [q.as_sum_range_C_mul_X_pow]; simp [eval_finsetSum]
  have hlhs : ∀ n : ℕ, ∫ x, q.eval x * ((p n).eval x) ^ 2 ∂μ =
      ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * ∫ x, x ^ k * ((p n).eval x) ^ 2 ∂μ :=
    fun n ↦ by
      have hfun : (fun x : ℝ ↦ q.eval x * ((p n).eval x) ^ 2) = fun x : ℝ ↦
          ∑ k ∈ Finset.range (q.natDegree + 1), q.coeff k * (x ^ k * ((p n).eval x) ^ 2) := by
        ext x; rw [hpoly_eq x, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
      rw [hfun, integral_finsetSum _ fun k _ ↦ Integrable.const_mul (by
        simpa only [eval_mul, eval_pow, eval_X, sq] using
          integrable_mul_eval_of_hasFiniteMoments hμ (X ^ k) (p n * p n)) (q.coeff k)]
      exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul _ _
  have hrhs : (1 / Real.pi) *
        (∫ u in (-1 : ℝ)..1, q.eval (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2)) =
      ∑ k ∈ Finset.range (q.natDegree + 1),
        q.coeff k * ((1 / Real.pi) *
          ∫ u in (-1 : ℝ)..1, (b₀ + 2 * a₀ * u) ^ k / Real.sqrt (1 - u ^ 2)) := by
    have hfun : (fun u : ℝ ↦ q.eval (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2)) = fun u : ℝ ↦
        ∑ k ∈ Finset.range (q.natDegree + 1),
          q.coeff k * ((b₀ + 2 * a₀ * u) ^ k / Real.sqrt (1 - u ^ 2)) := by
      ext u; rw [hpoly_eq (b₀ + 2 * a₀ * u), Finset.sum_div]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_div_assoc _ _ _
    have hint_k : ∀ k ∈ Finset.range (q.natDegree + 1),
        IntervalIntegrable
          (fun u : ℝ ↦ q.coeff k * ((b₀ + 2 * a₀ * u) ^ k / Real.sqrt (1 - u ^ 2)))
          volume (-1) 1 := fun k _ ↦ by
      have hc : ContinuousOn (fun u : ℝ ↦ q.coeff k * (b₀ + 2 * a₀ * u) ^ k)
          (Set.uIcc (-1 : ℝ) 1) := by fun_prop
      exact (Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hc).congr
        fun u _ ↦ by rw [Real.sqrt_inv]; ring
    rw [hfun, intervalIntegral.integral_finsetSum hint_k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [intervalIntegral.integral_const_mul]; ring
  simp_rw [hlhs, hrhs]
  exact tendsto_finsetSum _ fun k _ ↦
    (tendsto_integral_pow_mul_sq_of_threeTermRecurrence hμ hp hrec ha hb k).const_mul (q.coeff k)

/-- **Van Assche weak convergence in the Nevai class `M(b₀, a₀)`** (Van Assche 1995):
if `μ` is a real Borel measure with finite moments, `p : ℕ → ℝ[X]` is an orthonormal polynomial
system for `μ` satisfying the symmetric three-term recurrence with `a_n → a₀` (`0 < a₀`) and
`b_n → b₀`, and `f : ℝ → ℝ` is continuous and bounded, then
`∫ f(x) p_n(x)² dμ(x) → (1 / π) ∫_{-1}^1 f(b₀ + 2 a₀ u) / √(1 - u²) du`. -/
theorem tendsto_integral_mul_sq_of_continuous_of_threeTermRecurrence {μ : Measure ℝ}
    {p : ℕ → ℝ[X]} (hμ : HasFiniteMoments μ) (hp : IsOrthonormalPolySystem μ p)
    {a b : ℕ → ℝ} {a₀ b₀ : ℝ}
    (hrec : ∀ n, X * p n = C (a (n + 1)) * p (n + 1) + C (b n) * p n +
      (if n = 0 then 0 else C (a n) * p (n - 1)))
    (ha : Tendsto a atTop (𝓝 a₀)) (ha₀ : 0 < a₀) (hb : Tendsto b atTop (𝓝 b₀))
    {f : ℝ → ℝ} (hf : Continuous f) (hf_bdd : ∃ B, ∀ x, |f x| ≤ B) :
    Tendsto (fun n ↦ ∫ x, f x * ((p n).eval x) ^ 2 ∂μ) atTop
      (𝓝 ((1 / Real.pi) *
        ∫ u in (-1 : ℝ)..1, f (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2))) := by
  obtain ⟨B, hB⟩ := hf_bdd
  obtain ⟨M₀, hM₀_pos, hsupp⟩ := exists_ae_abs_le_of_threeTermRecurrence hμ hp hrec ha hb
  let M : ℝ := max M₀ (|b₀| + 2 * a₀)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨q, hq⟩ := exists_polynomial_near_of_continuousOn (-M) M f hf.continuousOn (ε / 3)
    (by positivity)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
    (tendsto_integral_eval_mul_sq_of_threeTermRecurrence hμ hp hrec ha hb q) (ε / 3) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  let In_f : ℝ := ∫ x, f x * ((p n).eval x) ^ 2 ∂μ
  let In_q : ℝ := ∫ x, q.eval x * ((p n).eval x) ^ 2 ∂μ
  let L_f : ℝ := (1 / Real.pi) * ∫ u in (-1 : ℝ)..1, f (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2)
  let L_q : ℝ :=
    (1 / Real.pi) * ∫ u in (-1 : ℝ)..1, q.eval (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2)
  have hint_f : Integrable (fun x : ℝ ↦ f x * ((p n).eval x) ^ 2) μ :=
    (hp.integrable_sq n).bdd_mul hf.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hB x)
  have hint_q : Integrable (fun x : ℝ ↦ q.eval x * ((p n).eval x) ^ 2) μ := by
    simpa only [eval_mul, sq] using integrable_mul_eval_of_hasFiniteMoments hμ q (p n * p n)
  have hdiff_n : |In_f - In_q| ≤ ε / 3 := by
    dsimp only [In_f, In_q]; rw [← integral_sub hint_f hint_q]
    have hae_le : ∀ᵐ x ∂μ,
        ‖f x * ((p n).eval x) ^ 2 - q.eval x * ((p n).eval x) ^ 2‖ ≤
          (ε / 3) * ((p n).eval x) ^ 2 := by
      filter_upwards [hsupp n] with x hx
      by_cases hp0 : (p n).eval x = 0
      · simp [hp0]
      · have hxM : x ∈ Set.Icc (-M) M := abs_le.mp ((hx hp0).trans (le_max_left _ _))
        have hqx : |f x - q.eval x| ≤ ε / 3 := by rw [abs_sub_comm]; exact (hq x hxM).le
        rw [← sub_mul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ((p n).eval x))]
        exact mul_le_mul_of_nonneg_right hqx (sq_nonneg _)
    have hnorm_le := (norm_integral_le_integral_norm _).trans
      (integral_mono_ae (hint_f.sub hint_q).norm ((hp.integrable_sq n).const_mul _) hae_le)
    rw [Real.norm_eq_abs, integral_const_mul] at hnorm_le
    have h1 : ∫ x, ((p n).eval x) ^ 2 ∂μ = 1 := by
      simpa only [polyInner_def, sq] using hp.polyInner_self n
    exact hnorm_le.trans_eq (by rw [h1, mul_one])
  have hdiff_L : |L_q - L_f| ≤ ε / 3 := by
    have hmeas_eq : ∀ g : ℝ → ℝ,
        ∫ u in (-1 : ℝ)..1, g (b₀ + 2 * a₀ * u) / Real.sqrt (1 - u ^ 2) =
          ∫ u, g (b₀ + 2 * a₀ * u) ∂Chebyshev.measureT := fun g ↦ by
      rw [Chebyshev.integral_measureT]
      exact intervalIntegral.integral_congr fun u _ ↦ by rw [Real.sqrt_inv, div_eq_mul_inv]
    dsimp only [L_q, L_f]
    rw [hmeas_eq (fun y ↦ q.eval y), hmeas_eq f, ← mul_sub]
    have hint_qm : Integrable (fun u : ℝ ↦ q.eval (b₀ + 2 * a₀ * u)) Chebyshev.measureT :=
      Chebyshev.integrable_measureT (by fun_prop)
    have hint_fm : Integrable (fun u : ℝ ↦ f (b₀ + 2 * a₀ * u)) Chebyshev.measureT :=
      Chebyshev.integrable_measureT (by fun_prop)
    rw [← integral_sub hint_qm hint_fm, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos)]
    have hae_m : ∀ᵐ u ∂Chebyshev.measureT,
        ‖q.eval (b₀ + 2 * a₀ * u) - f (b₀ + 2 * a₀ * u)‖ ≤ ε / 3 := by
      filter_upwards [TauCeti.ae_mem_Icc_measureT] with u hu
      have hu_abs : |u| ≤ 1 := abs_le.mpr hu
      have hy_abs : |b₀ + 2 * a₀ * u| ≤ M := by
        refine (abs_add_le b₀ (2 * a₀ * u)).trans ?_
        rw [abs_mul (2 * a₀) u, abs_of_pos (by positivity : 0 < 2 * a₀)]
        have hu2 : 2 * a₀ * |u| ≤ 2 * a₀ := by nlinarith
        exact (add_le_add_right hu2 |b₀|).trans (le_max_right _ _)
      rw [Real.norm_eq_abs]; exact (hq _ (abs_le.mp hy_abs)).le
    have hmass : ∫ _ : ℝ, (ε / 3) ∂Chebyshev.measureT = (ε / 3) * Real.pi := by
      have h0 := Chebyshev.integral_eval_T_real_measureT_zero
      simp only [Chebyshev.T_zero, eval_one] at h0
      rw [show (fun _ : ℝ ↦ (ε / 3)) = fun _ : ℝ ↦ (ε / 3) * (1 : ℝ) by ext; ring,
        integral_const_mul, h0]
    have hle_int : |∫ u, (q.eval (b₀ + 2 * a₀ * u) - f (b₀ + 2 * a₀ * u)) ∂Chebyshev.measureT| ≤
        (ε / 3) * Real.pi := by
      rw [← Real.norm_eq_abs]
      exact (norm_integral_le_integral_norm _).trans
        ((integral_mono_ae (hint_qm.sub hint_fm).norm (integrable_const _) hae_m).trans_eq hmass)
    exact (mul_le_mul_of_nonneg_left hle_int (one_div_nonneg.mpr Real.pi_pos.le)).trans_eq
      (by field_simp [Real.pi_ne_zero])
  have hmid : |In_q - L_q| < ε / 3 := by simpa only [Real.dist_eq] using hN n hn
  rw [Real.dist_eq, show In_f - L_f = (In_f - In_q) + (In_q - L_q) + (L_q - L_f) by ring]
  linarith [(abs_add_le (In_f - In_q + (In_q - L_q)) (L_q - L_f)).trans
    (add_le_add_left (abs_add_le _ _) _)]

end WeakConvergence

end MeasureTheory

/-! ### Section 3: Classical Jacobi weak asymptotics and interior `Θ(n⁻¹)` rates -/

namespace Polynomial

section JacobiSpecialization

/-- The Jacobi weight measure `jacobiMeasure α β` has finite moments for `-1 < α` and `-1 < β`. -/
theorem hasFiniteMoments_jacobiMeasure {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    HasFiniteMoments (jacobiMeasure α β) :=
  hasFiniteMoments_iff.mpr (integrable_pow_jacobiMeasure hα hβ)

/-- The orthonormal Jacobi polynomials `orthonormalJacobiPoly α β` form an orthonormal polynomial
system with respect to `jacobiMeasure α β` for `-1 < α` and `-1 < β`. -/
theorem isOrthonormalPolySystem_orthonormalJacobiPoly {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    IsOrthonormalPolySystem (jacobiMeasure α β) (orthonormalJacobiPoly α β) :=
  isOrthonormalPolySystem_iff.mpr
    ⟨fun n ↦ memLp_two_eval_jacobiMeasure hα hβ (orthonormalJacobiPoly α β n), fun m n ↦ by
      rw [polyInner_def]
      exact integral_orthonormalJacobiPoly_mul_jacobiMeasure hα hβ m n⟩

/-- **Weak-star arcsine asymptotics of orthonormal Jacobi polynomials**: for `-1 < α`, `-1 < β`,
and any `f : ℝ → ℝ` continuous on `[-1, 1]`,
`∫_{-1}^1 (1 - x)^α (1 + x)^β f(x) p_n^{(α, β)}(x)² dx → (1 / π) ∫_{-1}^1 f(x) / √(1 - x²) dx`. -/
theorem tendsto_integral_orthonormalJacobiPoly_sq_mul {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1)) :
    Tendsto (fun n ↦ ∫ x in (-1 : ℝ)..1,
      (1 - x) ^ α * (1 + x) ^ β * f x * ((orthonormalJacobiPoly α β n).eval x) ^ 2) atTop
      (𝓝 ((1 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x / Real.sqrt (1 - x ^ 2))) := by
  let clamp : ℝ → ℝ := fun x ↦ max (-1) (min 1 x)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Set.Icc (-1 : ℝ) 1 := fun x ↦
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_id : ∀ x ∈ Set.Icc (-1 : ℝ) 1, clamp x = x := fun x hx ↦ by
    dsimp only [clamp]; rw [min_eq_right hx.2, max_eq_right hx.1]
  let g : ℝ → ℝ := fun x ↦ f (clamp x)
  have hg_cont : Continuous g := hf.comp_continuous hclamp_cont hclamp_mem
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hg_bdd : ∃ B₀, ∀ x : ℝ, |g x| ≤ B₀ :=
    ⟨B, fun x ↦ by simpa only [Real.norm_eq_abs] using hB (clamp x) (hclamp_mem x)⟩
  have hgen := MeasureTheory.tendsto_integral_mul_sq_of_continuous_of_threeTermRecurrence
    (hasFiniteMoments_jacobiMeasure hα hβ) (isOrthonormalPolySystem_orthonormalJacobiPoly hα hβ)
    (X_mul_orthonormalJacobiPoly hα hβ) (tendsto_orthonormalJacobiRecA hα hβ)
    (by norm_num : (0 : ℝ) < 1 / 2) (tendsto_orthonormalJacobiRecB hα hβ) hg_cont hg_bdd
  have hlim_eq : (∫ u in (-1 : ℝ)..1, g (0 + 2 * (1 / 2) * u) / Real.sqrt (1 - u ^ 2)) =
      ∫ x in (-1 : ℝ)..1, f x / Real.sqrt (1 - x ^ 2) := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hu
    rw [show (0 : ℝ) + 2 * (1 / 2) * u = u by ring]; dsimp only [g]; rw [hclamp_id u hu]
  rw [hlim_eq] at hgen
  refine hgen.congr fun n ↦ ?_
  rw [integral_jacobiMeasure_eq_intervalIntegral]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hx
  dsimp only [g]; rw [hclamp_id x hx, jacobiWeight_def]; ring

end JacobiSpecialization

section JacobiThetaRates

private lemma isTheta_inv_nat_of_bounds {u : ℕ → ℝ} {c C : ℝ} (hc : 0 < c)
    (hb : ∀ᶠ n : ℕ in atTop, c * ((n : ℝ))⁻¹ ≤ u n ∧ u n ≤ C * ((n : ℝ))⁻¹) :
    u =Θ[atTop] fun n : ℕ ↦ ((n : ℝ))⁻¹ := by
  refine ⟨Asymptotics.IsBigO.of_bound C ?_, Asymptotics.IsBigO.of_bound c⁻¹ ?_⟩ <;>
    filter_upwards [eventually_ge_atTop (1 : ℕ), hb] with n hn hbn
  · rw [Real.norm_of_nonneg (le_trans (by positivity) hbn.1),
      Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    exact hbn.2
  · rw [Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)),
      Real.norm_of_nonneg (le_trans (by positivity) hbn.1)]
    exact (by field_simp [hc.ne'] : ((n : ℝ))⁻¹ = c⁻¹ * (c * ((n : ℝ))⁻¹)).trans_le
      (mul_le_mul_of_nonneg_left hbn.1 (inv_nonneg.mpr hc.le))

private lemma isTheta_and_bounds_of_tendsto_mul {u : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * u n) atTop (𝓝 L)) :
    (u =Θ[atTop] fun n : ℕ ↦ ((n : ℝ))⁻¹) ∧
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        c * ((n : ℝ))⁻¹ ≤ u n ∧ u n ≤ C * ((n : ℝ))⁻¹ := by
  have hbounds : ∀ᶠ n : ℕ in atTop, (L / 2) * ((n : ℝ))⁻¹ ≤ u n ∧ u n ≤ (2 * L) * ((n : ℝ))⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℕ),
      hlim.eventually (Ioi_mem_nhds (half_lt_self hL)),
      hlim.eventually (Iio_mem_nhds (by linarith : L < 2 * L))] with n hn hlo hhi
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact ⟨by rw [mul_comm (L / 2), inv_mul_le_iff₀ hn_pos]; exact hlo.le,
      by rw [mul_comm (2 * L), le_inv_mul_iff₀ hn_pos]; exact hhi.le⟩
  exact ⟨isTheta_inv_nat_of_bounds (half_pos hL) hbounds,
    L / 2, 2 * L, half_pos hL, by positivity, hbounds⟩

private lemma tendsto_gamma_add_one_div_factorial_mul_rpow {x : ℝ} (hx : -1 < x) :
    Tendsto (fun n : ℕ ↦ Real.Gamma ((n : ℝ) + x + 1) / ((n ! : ℝ) * (n : ℝ) ^ x))
      atTop (𝓝 1) := by
  let y : ℝ := x + 1
  have hy : 0 < y := by dsimp only [y]; linarith
  have hGamma_ne : Real.Gamma y ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
  have hexp := (Real.continuous_exp.tendsto (Real.log (Real.Gamma y))).comp
    (Real.BohrMollerup.tendsto_log_gamma hy)
  rw [Real.exp_log (Real.Gamma_pos_of_pos hy)] at hexp
  have hdiv := (hexp.div_const (Real.Gamma y)).inv₀ (div_self hGamma_ne ▸ one_ne_zero)
  rw [div_self hGamma_ne, inv_one] at hdiv
  have hlin : Tendsto (fun n : ℕ ↦ 1 + y / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat y)
  rw [add_zero] at hlin
  have hcomb := hdiv.div hlin one_ne_zero; rw [div_one] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnfac_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  have hprod_gamma : ∀ k : ℕ, Real.Gamma (y + k) =
      Real.Gamma y * ∏ j ∈ Finset.range k, (y + j) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k' ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih, Nat.cast_succ, ← add_assoc,
        Real.Gamma_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k']), mul_comm]
  have hprod_n_pos : 0 < ∏ j ∈ Finset.range n, (y + (j : ℝ)) :=
    Finset.prod_pos fun j _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) j]
  have hyn_pos : 0 < y + (n : ℝ) := by linarith
  have hexp_seq : Real.exp (Real.BohrMollerup.logGammaSeq y n) =
      ((n : ℝ) ^ y * (n ! : ℝ)) / ((∏ j ∈ Finset.range n, (y + (j : ℝ))) * (y + (n : ℝ))) := by
    rw [Real.BohrMollerup.logGammaSeq, Real.exp_sub, Real.exp_add,
      mul_comm y (Real.log n), ← Real.rpow_def_of_pos hn_pos,
      Real.exp_log hnfac_pos, Real.exp_sum, Finset.prod_range_succ, Real.exp_log hyn_pos]
    congr 2
    exact Finset.prod_congr rfl fun j _ ↦ Real.exp_log (by linarith [Nat.cast_nonneg (α := ℝ) j])
  dsimp only [Pi.div_apply, Function.comp_apply]
  rw [hexp_seq, show (n : ℝ) ^ y = (n : ℝ) ^ x * (n : ℝ) by
      dsimp only [y]; rw [Real.rpow_add hn_pos, Real.rpow_one],
    show (n : ℝ) + x + 1 = y + n by dsimp only [y]; ring, hprod_gamma n,
    show 1 + y / (n : ℝ) = (y + (n : ℝ)) / (n : ℝ) by field_simp [hn_pos.ne']; ring]
  field_simp [hGamma_ne, hn_pos.ne', hnfac_pos.ne', hprod_n_pos.ne', hyn_pos.ne',
    (Real.rpow_pos_of_pos hn_pos x).ne']

/-- Exact asymptotic limit `n * jacobiNormSq α β n → 2 ^ (α + β)` as `n → ∞` for `-1 < α` and
`-1 < β`. -/
theorem tendsto_mul_jacobiNormSq {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * jacobiNormSq α β n) atTop (𝓝 (2 ^ (α + β))) := by
  have hpref : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (α + β + 1) / (2 + (α + β + 1) / (n : ℝ)))
      atTop (𝓝 ((2 : ℝ) ^ (α + β + 1) / (2 + 0))) :=
    tendsto_const_nhds.div
      (tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)) (by norm_num)
  rw [show (2 : ℝ) ^ (α + β + 1) / (2 + 0) = 2 ^ (α + β) by
    rw [add_zero, Real.rpow_add two_pos (α + β) 1, Real.rpow_one,
      mul_div_cancel_right₀ _ two_ne_zero]] at hpref
  have hA := tendsto_gamma_add_one_div_factorial_mul_rpow hα
  have hB := tendsto_gamma_add_one_div_factorial_mul_rpow hβ
  have hAB1 := tendsto_gamma_add_one_div_factorial_mul_rpow (x := α + β + 1) (by linarith)
  have hlin : Tendsto (fun n : ℕ ↦ 1 + (α + β + 1) / (n : ℝ)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [add_zero] at hlin
  have hAB : Tendsto (fun n : ℕ ↦
      Real.Gamma ((n : ℝ) + α + β + 1) / ((n ! : ℝ) * (n : ℝ) ^ (α + β))) atTop (𝓝 1) := by
    have hq := hAB1.div hlin one_ne_zero; rw [div_one] at hq
    refine hq.congr' ?_
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hpos_arg : 0 < (n : ℝ) + α + β + 1 := by linarith
    dsimp only [Pi.div_apply]
    rw [show (n : ℝ) + (α + β + 1) + 1 = ((n : ℝ) + α + β + 1) + 1 by ring,
      Real.Gamma_add_one hpos_arg.ne', Real.rpow_add hn_pos (α + β) 1, Real.rpow_one,
      show 1 + (α + β + 1) / (n : ℝ) = ((n : ℝ) + α + β + 1) / (n : ℝ) by
        field_simp [hn_pos.ne']; ring]
    field_simp [hn_pos.ne', hpos_arg.ne', Nat.cast_ne_zero.mpr n.factorial_ne_zero,
      (Real.rpow_pos_of_pos hn_pos (α + β)).ne']
  have hall := (hpref.mul (hA.mul hB)).div hAB one_ne_zero
  rw [mul_one, mul_one, div_one] at hall
  refine hall.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  dsimp only [Pi.div_apply]
  rw [jacobiNormSq_eq hα hβ n (Or.inl (by omega)), Real.rpow_add hn_pos α β,
    show 2 + (α + β + 1) / (n : ℝ) = (2 * (n : ℝ) + α + β + 1) / (n : ℝ) by
      field_simp [hn_pos.ne']; ring]
  field_simp [hn_pos.ne', Nat.cast_ne_zero.mpr n.factorial_ne_zero,
    (Real.rpow_pos_of_pos hn_pos α).ne', (Real.rpow_pos_of_pos hn_pos β).ne',
    (by linarith : 2 * (n : ℝ) + α + β + 1 ≠ 0),
    (Real.Gamma_pos_of_pos (by linarith : 0 < (n : ℝ) + α + β + 1)).ne']

/-- Two-sided `Θ(n⁻¹)` asymptotics for `jacobiNormSq α β n` for `-1 < α` and `-1 < β`. -/
theorem jacobiNormSq_isTheta {α β : ℝ} (hα : -1 < α) (hβ : -1 < β) :
    (fun n : ℕ ↦ jacobiNormSq α β n) =Θ[atTop] (fun n : ℕ ↦ ((n : ℝ))⁻¹) :=
  (isTheta_and_bounds_of_tendsto_mul (Real.rpow_pos_of_pos two_pos _)
    (tendsto_mul_jacobiNormSq hα hβ)).1

/-- **Two-sided `Θ(n⁻¹)` asymptotics of weighted Jacobi squared integrals**: for `-1 < α`,
`-1 < β`, and any `f : ℝ → ℝ` continuous on `[-1, 1]` with a positive arcsine integral
`0 < ∫ x in (-1)..1, f x / √(1 - x ^ 2)`, the weighted `L²` integral
`n ↦ ∫ x in (-1)..1, (1 - x) ^ α * (1 + x) ^ β * f x * (jacobiPoly ℝ α β n).eval x ^ 2` is
`Θ(n⁻¹)` (both as `=Θ[atTop]` and with explicit positive constants `c, C > 0`). -/
theorem integral_jacobiWeight_mul_continuous_isTheta {α β : ℝ} (hα : -1 < α) (hβ : -1 < β)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc (-1) 1))
    (hpos : 0 < ∫ x in (-1 : ℝ)..1, f x / Real.sqrt (1 - x ^ 2)) :
    ((fun n : ℕ ↦ ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * f x * ((jacobiPoly ℝ α β n).eval x) ^ 2) =Θ[atTop]
      fun n : ℕ ↦ ((n : ℝ))⁻¹) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ))⁻¹ ≤ ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * f x * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in (-1 : ℝ)..1,
        (1 - x) ^ α * (1 + x) ^ β * f x * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C * ((n : ℝ))⁻¹ := by
  let I_f : ℝ := (1 / Real.pi) * ∫ x in (-1 : ℝ)..1, f x / Real.sqrt (1 - x ^ 2)
  have hIf_pos : 0 < I_f := mul_pos (one_div_pos.mpr Real.pi_pos) hpos
  refine isTheta_and_bounds_of_tendsto_mul
    (mul_pos (Real.rpow_pos_of_pos two_pos (α + β)) hIf_pos) ?_
  refine ((tendsto_mul_jacobiNormSq hα hβ).mul
    (tendsto_integral_orthonormalJacobiPoly_sq_mul hα hβ hf)).congr fun n ↦ ?_
  rw [mul_assoc, ← intervalIntegral.integral_const_mul]
  congr 1
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  have hpos_h : 0 < jacobiNormSq α β n := jacobiNormSq_pos hα hβ n
  have hsq_h : jacobiNormSq α β n * ((Real.sqrt (jacobiNormSq α β n))⁻¹) ^ 2 = 1 := by
    rw [inv_pow, Real.sq_sqrt hpos_h.le, mul_inv_cancel₀ hpos_h.ne']
  rw [orthonormalJacobiPoly_def, eval_mul, eval_C, mul_pow]
  linear_combination
    ((1 - x) ^ α * (1 + x) ^ β * f x * ((jacobiPoly ℝ α β n).eval x) ^ 2) * hsq_h

/-- **Interior subinterval `Θ(n⁻¹)` asymptotics of classical Jacobi polynomials**: for `-1 < α`,
`-1 < β`, and any proper interior subinterval `[a, b] ⊆ (-1, 1)` with `a < b`, the
Jacobi-weighted `L²` integral of `jacobiPoly ℝ α β n` over `a..b` is `Θ(n⁻¹)`. -/
theorem integral_jacobiWeight_mul_Icc_isTheta {α β a b : ℝ} (hα : -1 < α) (hβ : -1 < β)
    (ha : -1 < a) (hab : a < b) (hb : b < 1) :
    ((fun n : ℕ ↦ ∫ x in a..b,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2) =Θ[atTop]
      fun n : ℕ ↦ ((n : ℝ))⁻¹) ∧
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      c * ((n : ℝ))⁻¹ ≤ ∫ x in a..b,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in a..b,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C * ((n : ℝ))⁻¹ := by
  let m : ℝ := (a + b) / 2
  let r : ℝ := (b - a) / 2
  have hr : 0 < r := by dsimp only [r]; linarith
  let bump : ℝ → ℝ := fun x ↦ max 0 (1 - |x - m| / r)
  have hbump_cont : Continuous bump :=
    continuous_const.max
      (continuous_const.sub ((continuous_id.sub continuous_const).abs.div_const r))
  have hbump_le_one : ∀ x : ℝ, bump x ≤ 1 := fun x ↦
    max_le zero_le_one (by linarith [div_nonneg (abs_nonneg (x - m)) hr.le])
  have hbump_zero : ∀ x : ℝ, x ≤ a ∨ b ≤ x → bump x = 0 := fun x hx ↦ by
    have hge : r ≤ |x - m| := by
      rcases hx with hxa | hxb
      · rw [abs_of_nonpos (by dsimp only [m]; linarith)]; dsimp only [m, r]; linarith
      · rw [abs_of_nonneg (by dsimp only [m]; linarith)]; dsimp only [m, r]; linarith
    exact max_eq_left (by linarith [(one_le_div hr).mpr hge])
  have hbump_pos_arc : 0 < ∫ x in (-1 : ℝ)..1, bump x / Real.sqrt (1 - x ^ 2) := by
    let g : ℝ → ℝ := fun x ↦ bump x / Real.sqrt (1 - x ^ 2)
    have hg_int : IntervalIntegrable g volume (-1) 1 :=
      (Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul
        hbump_cont.continuousOn).congr fun x _ ↦ by
          dsimp only [g]; rw [Real.sqrt_inv, div_eq_mul_inv]
    have hg_nn : 0 ≤ᵐ[volume.restrict (Set.uIoc (-1 : ℝ) 1)] g :=
      Eventually.of_forall fun x ↦ div_nonneg (le_max_left 0 _) (Real.sqrt_nonneg _)
    rw [intervalIntegral.integral_pos_iff_support_of_nonneg_ae' hg_nn hg_int]
    refine ⟨by norm_num, ?_⟩
    have hm_in : m ∈ Set.Ioo (-1 : ℝ) 1 := by dsimp only [m]; constructor <;> linarith
    have hg_cont : ContinuousOn g (Set.Ioo (-1 : ℝ) 1) :=
      hbump_cont.continuousOn.div
        (Real.continuous_sqrt.comp (continuous_const.sub (continuous_pow 2))).continuousOn
        fun x hx ↦ (Real.sqrt_pos.mpr (by nlinarith [hx.1, hx.2])).ne'
    have hgm_pos : 0 < g m := by
      dsimp only [g, bump]
      rw [sub_self, abs_zero, zero_div, sub_zero, max_eq_right zero_le_one]
      exact div_pos zero_lt_one (Real.sqrt_pos.mpr (by nlinarith [hm_in.1, hm_in.2]))
    exact ((hg_cont.isOpen_inter_preimage isOpen_Ioo isOpen_Ioi).measure_pos volume
      ⟨m, hm_in, hgm_pos⟩).trans_le (measure_mono fun x hx ↦
        ⟨Function.mem_support.mpr hx.2.ne', Set.Ioo_subset_Ioc_self hx.1⟩)
  obtain ⟨_, c₁, _, hc₁_pos, _, hlow_ev⟩ :=
    integral_jacobiWeight_mul_continuous_isTheta hα hβ hbump_cont.continuousOn hbump_pos_arc
  obtain ⟨_, _, C₂, _, hC₂_pos, hhigh_ev⟩ :=
    integral_jacobiWeight_mul_continuous_isTheta hα hβ (f := fun _ ↦ (1 : ℝ)) continuousOn_const
      (by rw [MeasureTheory.integral_one_div_sqrt_one_sub_sq]; exact Real.pi_pos)
  have hsub_uIcc : ∀ u v : ℝ, -1 ≤ u → u ≤ v → v ≤ 1 → Set.uIcc u v ⊆ Set.uIcc (-1 : ℝ) 1 :=
    fun u v hu huv hv ↦ by
      rw [Set.uIcc_of_le huv, Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
      exact Set.Icc_subset_Icc hu hv
  have hbounds : ∀ᶠ n : ℕ in atTop,
      c₁ * ((n : ℝ))⁻¹ ≤ ∫ x in a..b,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ∧
      ∫ x in a..b,
        (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2 ≤
        C₂ * ((n : ℝ))⁻¹ := by
    filter_upwards [hlow_ev, hhigh_ev] with n hlo hhi
    let F_bump : ℝ → ℝ := fun x ↦
      (1 - x) ^ α * (1 + x) ^ β * bump x * ((jacobiPoly ℝ α β n).eval x) ^ 2
    let F_one : ℝ → ℝ := fun x ↦ (1 - x) ^ α * (1 + x) ^ β * ((jacobiPoly ℝ α β n).eval x) ^ 2
    have hc_b : ContinuousOn (fun x : ℝ ↦ bump x * ((jacobiPoly ℝ α β n).eval x) ^ 2)
        (Set.Icc (-1) 1) := (hbump_cont.mul ((jacobiPoly ℝ α β n).continuous.pow 2)).continuousOn
    have hc_o : ContinuousOn (fun x : ℝ ↦ ((jacobiPoly ℝ α β n).eval x) ^ 2) (Set.Icc (-1) 1) :=
      ((jacobiPoly ℝ α β n).continuous.pow 2).continuousOn
    have hFb_int : IntervalIntegrable F_bump volume (-1) 1 :=
      (intervalIntegrable_jacobiWeight_mul hα hβ hc_b).congr fun _ _ ↦ by dsimp only [F_bump]; ring
    have hFo_int : IntervalIntegrable F_one volume (-1) 1 :=
      intervalIntegrable_jacobiWeight_mul hα hβ hc_o
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hFb_int.mono_set (hsub_uIcc (-1) a le_rfl ha.le (by linarith)))
      (hFb_int.mono_set (hsub_uIcc a 1 ha.le (by linarith) le_rfl))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hFb_int.mono_set (hsub_uIcc a b ha.le hab.le hb.le))
      (hFb_int.mono_set (hsub_uIcc b 1 (by linarith) hb.le le_rfl))
    have hz_l : ∫ x in (-1 : ℝ)..a, F_bump x = 0 := by
      rw [intervalIntegral.integral_of_le ha.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp only [F_bump]; rw [hbump_zero x (Or.inl hx.2)]; ring
    have hz_r : ∫ x in b..1, F_bump x = 0 := by
      rw [intervalIntegral.integral_of_le hb.le]
      exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        dsimp only [F_bump]; rw [hbump_zero x (Or.inr hx.1.le)]; ring
    have hlow_n : ∫ x in (-1 : ℝ)..1, F_bump x ≤ ∫ x in a..b, F_one x := by
      rw [← hsplit1, ← hsplit2, hz_l, hz_r, zero_add, add_zero]
      refine intervalIntegral.integral_mono_on hab.le
        (hFb_int.mono_set (hsub_uIcc a b ha.le hab.le hb.le))
        (hFo_int.mono_set (hsub_uIcc a b ha.le hab.le hb.le)) fun x hx ↦ ?_
      have hw_nn : 0 ≤ (1 - x) ^ α * (1 + x) ^ β :=
        (jacobiWeight_def α β x) ▸ jacobiWeight_nonneg α β ⟨by linarith [hx.1], by linarith [hx.2]⟩
      dsimp only [F_bump, F_one]
      simpa only [mul_one] using mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hbump_le_one x) hw_nn) (sq_nonneg _)
    have hhigh_n : ∫ x in a..b, F_one x ≤
        ∫ x in (-1 : ℝ)..1,
          (1 - x) ^ α * (1 + x) ^ β * (1 : ℝ) * ((jacobiPoly ℝ α β n).eval x) ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le]
      refine (setIntegral_mono_set hFo_int.1 ?_ (Eventually.of_forall fun x hx ↦
        ⟨by linarith [hx.1], by linarith [hx.2]⟩)).trans_eq ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        dsimp only [F_one]; rw [← jacobiWeight_def]
        exact mul_nonneg (jacobiWeight_nonneg α β (Set.Ioc_subset_Icc_self hx)) (sq_nonneg _)
      · rw [← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
        exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [F_one]; ring
    exact ⟨hlo.1.trans hlow_n, hhigh_n.trans hhi.2⟩
  exact ⟨isTheta_inv_nat_of_bounds hc₁_pos hbounds, c₁, C₂, hc₁_pos, hC₂_pos, hbounds⟩

end JacobiThetaRates

/-! ### Section 4: Positive Legendre specialization and negative off-centered sharpness witness -/

section Witnesses

/-- Positive specialization witness (Legendre `α = β = 0`, `f = 1`): the unweighted `L²([-1, 1])`
mass of squared orthonormal Legendre polynomials converges to `1`. -/
theorem tendsto_integral_legendre_orthonormal_sq :
    Tendsto (fun n ↦ ∫ x in (-1 : ℝ)..1, ((orthonormalJacobiPoly 0 0 n).eval x) ^ 2) atTop
      (𝓝 1) := by
  have h := tendsto_integral_orthonormalJacobiPoly_sq_mul (α := 0) (β := 0)
    (by norm_num) (by norm_num) (f := fun _ ↦ (1 : ℝ)) continuousOn_const
  rw [MeasureTheory.integral_one_div_sqrt_one_sub_sq, one_div_mul_cancel Real.pi_ne_zero] at h
  exact h.congr fun n ↦ intervalIntegral.integral_congr fun x _ ↦ by simp

end Witnesses

end Polynomial

namespace MeasureTheory

/-- Negative sharpness witness for the center/scale shift in the Nevai class `M(b₀, a₀)`:
when `a₀ = 1 / 2` and `b₀ = 3` (supporting interval `[2, 4]` rather than `[-1, 1]`), the bounded
continuous test function `f(x) = (1 + x²)⁻¹` has strictly smaller shifted arcsine limit on `[2, 4]`
than the unshifted `[-1, 1]` arcsine integral. -/
theorem shifted_arcsine_integral_inv_one_add_sq_ne :
    let f : ℝ → ℝ := fun x ↦ (1 + x ^ 2)⁻¹
    (1 / Real.pi) *
        (∫ u in (-1 : ℝ)..1, f ((3 : ℝ) + 2 * (1 / 2 : ℝ) * u) / Real.sqrt (1 - u ^ 2)) ≠
      (1 / Real.pi) * (∫ u in (-1 : ℝ)..1, f u / Real.sqrt (1 - u ^ 2)) := by
  intro f heq
  have hint_eq := mul_left_cancel₀ (one_div_ne_zero Real.pi_ne_zero) heq
  have hint_w : ∀ g : ℝ → ℝ, Continuous g →
      IntervalIntegrable (fun u : ℝ ↦ g u / Real.sqrt (1 - u ^ 2)) volume (-1) 1 := fun g hg ↦
    (Chebyshev.intervalIntegrable_sqrt_one_sub_sq_inv.continuousOn_mul hg.continuousOn).congr
      fun u _ ↦ by rw [Real.sqrt_inv, div_eq_mul_inv]
  have hf_cont : Continuous f :=
    (continuous_const.add (continuous_pow 2)).inv₀
      fun x ↦ (by linarith [sq_nonneg x] : 1 + x ^ 2 ≠ 0)
  have hf_shift : Continuous (fun u : ℝ ↦ f ((3 : ℝ) + 2 * (1 / 2 : ℝ) * u)) :=
    hf_cont.comp (by fun_prop)
  have hup : ∫ u in (-1 : ℝ)..1, f ((3 : ℝ) + 2 * (1 / 2 : ℝ) * u) / Real.sqrt (1 - u ^ 2) ≤
      (1 / 5 : ℝ) * Real.pi := by
    refine (intervalIntegral.integral_mono_on (by norm_num) (hint_w _ hf_shift)
      ((hint_w _ continuous_const).const_mul (1 / 5)) fun u hu ↦ ?_).trans_eq
      (by rw [intervalIntegral.integral_const_mul, integral_one_div_sqrt_one_sub_sq])
    have hy : 2 ≤ (3 : ℝ) + 2 * (1 / 2 : ℝ) * u := by linarith [hu.1]
    have hfu : f ((3 : ℝ) + 2 * (1 / 2 : ℝ) * u) ≤ 1 / 5 := by
      dsimp only [f]; rw [one_div (5 : ℝ)]
      exact inv_anti₀ (by norm_num : (0 : ℝ) < 5) (by nlinarith)
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hfu (Real.sqrt_nonneg _)
  have hlo : (1 / 2 : ℝ) * Real.pi ≤ ∫ u in (-1 : ℝ)..1, f u / Real.sqrt (1 - u ^ 2) := by
    refine (by rw [intervalIntegral.integral_const_mul, integral_one_div_sqrt_one_sub_sq] :
      (1 / 2 : ℝ) * Real.pi = _).trans_le (intervalIntegral.integral_mono_on (by norm_num)
        ((hint_w _ continuous_const).const_mul (1 / 2)) (hint_w _ hf_cont) fun u hu ↦ ?_)
    have hfu : (1 / 2 : ℝ) ≤ f u := by
      dsimp only [f]; rw [one_div]
      exact inv_anti₀ (by linarith [sq_nonneg u]) (by nlinarith [hu.1, hu.2])
    simpa only [mul_one_div] using div_le_div_of_nonneg_right hfu (Real.sqrt_nonneg _)
  linarith [Real.pi_pos]

end MeasureTheory
