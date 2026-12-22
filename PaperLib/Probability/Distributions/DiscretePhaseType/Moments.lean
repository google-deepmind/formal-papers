module

public import PaperLib.Probability.Distributions.DiscretePhaseType.Basic
public import PaperLib.Probability.Moments.Central
public import Mathlib.Algebra.Group.ForwardDiff

import Mathlib.Probability.ProbabilityMassFunction.Integrals
import TauCeti.RingTheory.Polynomial.Pochhammer

/-!
# Discrete Phase-Type Distributions: Binomial Neumann Series and Moments

Geometric tail decay, $L^q$ integrability of all orders, the matrix binomial Neumann series,
exact falling-factorial, shifted falling-factorial, and forward-difference raw moment formulas
for discrete phase-type distributions $\mathrm{PH}(p, P)$, together with a concrete two-phase
upper-triangular witness.

## Main declarations

* `ProbabilityTheory.hasSum_choose_mul_pow_of_perronRoot_lt_one`,
  `ProbabilityTheory.commute_inv_one_sub_of_perronRoot_lt_one`,
  `ProbabilityTheory.mul_inv_one_sub_pow_of_perronRoot_lt_one`: matrix binomial Neumann series
  $\sum_{k=0}^\infty \binom{k + m}{m} P^k = (I - P)^{-(m + 1)}$ and fundamental-matrix
  commutation when `P.perronRoot < 1`.
* `ProbabilityTheory.exists_discretePhaseTypeProb_le_geom`,
  `ProbabilityTheory.summable_pow_mul_discretePhaseTypeProb`,
  `ProbabilityTheory.memLp_id_map_cast_discretePhaseTypeMeasure`: subcritical geometric tail
  decay and $L^q$ moments of every finite order.
* `ProbabilityTheory.factorialMoment_zero_id_map_cast_discretePhaseTypeMeasure`,
  `ProbabilityTheory.factorialMoment_id_map_cast_discretePhaseTypeMeasure`,
  `ProbabilityTheory.integral_descPochhammer_sub_one_discretePhaseTypeMeasure`,
  `ProbabilityTheory.moment_id_map_cast_discretePhaseTypeMeasure`: exact falling-factorial,
  shifted falling-factorial, and forward-difference raw moment identities.
* `ProbabilityTheory.exists_discretePhaseType_fin_two_witness`: non-degenerate two-phase
  upper-triangular witness on `Fin 2`.

## References

* Ludwig Frank, *Moment Generating Stirling Numbers of the first kind and Applications*,
  arXiv:2310.12607 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset Function MeasureTheory Polynomial
open scoped ENNReal fwdDiff Matrix MeasureTheory NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Binomial Neumann series, geometric decay, $L^q$ integrability, and moments -/

section Moments

section FintypeOnly
variable {ι : Type*} [Fintype ι]

private lemma hasSum_bilinear_of_hasSum_matrix {f : ℕ → Matrix ι ι ℝ} {S : Matrix ι ι ℝ}
    (hf : HasSum f S) (u v : ι → ℝ) :
    HasSum (fun k ↦ (u ᵥ* f k) ⬝ᵥ v) ((u ᵥ* S) ⬝ᵥ v) := by
  have hsum := hasSum_sum (s := (univ : Finset ι)) fun i _ ↦
    hasSum_sum (s := (univ : Finset ι)) fun j _ ↦
      (((Pi.hasSum.mp (Pi.hasSum.mp hf i) j).mul_right (v j)).mul_left (u i))
  have heq : ∀ X : Matrix ι ι ℝ, (u ᵥ* X) ⬝ᵥ v = ∑ i, ∑ j, u i * (X i j * v j) := fun X ↦ by
    simp only [dotProduct, Matrix.vecMul]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by
      rw [sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
  simpa only [← heq] using hsum

end FintypeOnly

private lemma sum_range_choose_hockey_stick (m k : ℕ) :
    ∑ u ∈ range (k + 1), (u + m).choose m = (k + (m + 1)).choose (m + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show k + 1 + (m + 1) = (k + 1 + m) + 1 by omega,
      Nat.choose_succ_succ' (k + 1 + m) m, show k + 1 + m = k + (m + 1) by omega, add_comm]

private lemma summable_norm_pow_shift_mul_geom {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (d m : ℕ) :
    Summable (fun k : ℕ ↦ ((k + d : ℕ) : ℝ) ^ m * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  have hshift := (summable_nat_add_iff d).mpr
    (summable_pow_mul_geometric_of_norm_lt_one (R := ℝ) m hnorm)
  convert hshift.mul_right (q ^ d)⁻¹ using 1
  ext k; rw [pow_add, mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero d hq0.ne')]

private lemma cauchy_tsum_real {f g : ℕ → ℝ} (hf : Summable (fun k ↦ ‖f k‖))
    (hg : Summable (fun k ↦ ‖g k‖)) :
    Summable (fun k ↦ ∑ u ∈ range (k + 1), f u * g (k - u)) ∧
      (∑' u, f u) * (∑' v, g v) = ∑' k, ∑ u ∈ range (k + 1), f u * g (k - u) := by
  have hprod : Summable (fun p : ℕ × ℕ ↦ ‖f p.1 * g p.2‖) := by
    simpa only [norm_mul] using
      hf.mul_of_nonneg hg (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  exact ⟨summable_sum_mul_range_of_summable_mul hprod.of_norm,
    tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hf hg⟩

private lemma descPochhammer_eval_zero_of_pos {d : ℕ} (hd : 0 < d) :
    (descPochhammer ℝ d).eval (0 : ℝ) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [show (0 : ℝ) = (-1 : ℝ) + 1 by ring, TauCeti.descPochhammer_succ_eval_add_one]; ring

private lemma add_one_pow_eq_sum_fwdDiff_descPochhammer (m : ℕ) :
    ∃ c : ℕ → ℝ, (∀ y : ℝ, (y + 1) ^ m = ∑ r ∈ range (m + 1), c r * (descPochhammer ℝ r).eval y) ∧
      ∀ r ∈ range (m + 1), c r * (r.factorial : ℝ) = Δ_[1]^[r] (fun t : ℝ ↦ (t + 1) ^ m) 0 := by
  let c : ℕ → ℝ := fun j ↦ ∑ k ∈ range (m + 1), (m.choose k : ℝ) * (k.stirlingSecond j : ℝ)
  have hexp : ∀ y : ℝ, (y + 1) ^ m = ∑ j ∈ range (m + 1), c j * (descPochhammer ℝ j).eval y := by
    intro y; rw [add_pow]
    calc ∑ k ∈ range (m + 1), y ^ k * 1 ^ (m - k) * (m.choose k : ℝ)
        = ∑ k ∈ range (m + 1), (m.choose k : ℝ) *
            ∑ j ∈ range (m + 1), (k.stirlingSecond j : ℝ) * (descPochhammer ℝ j).eval y :=
          sum_congr rfl fun k hk ↦ by
            rw [one_pow, mul_one, mul_comm (y ^ k),
              TauCeti.pow_eq_sum_stirlingSecond_mul_descPochhammer_eval k y]; congr 1
            refine sum_subset (Finset.range_mono
              (Nat.succ_le_succ (Nat.lt_succ_iff.mp (mem_range.mp hk)))) fun j _ hjk ↦ ?_
            simp [Nat.stirlingSecond_eq_zero_of_lt (Nat.lt_of_not_ge fun hle ↦
              hjk (mem_range.mpr (Nat.lt_succ_of_le hle)))]
      _ = ∑ j ∈ range (m + 1), c j * (descPochhammer ℝ j).eval y := by
          simp_rw [mul_sum]; rw [sum_comm]
          exact sum_congr rfl fun _ _ ↦ by simp_rw [← mul_assoc]; exact (sum_mul _ _ _).symm
  refine ⟨c, hexp, fun r hr ↦ ?_⟩
  rw [show (fun t : ℝ ↦ (t + 1) ^ m) =
      ∑ j ∈ range (m + 1), c j • (fun t : ℝ ↦ (descPochhammer ℝ j).eval t) by
    ext t; simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hexp t,
    fwdDiff_iter_finsetSum, Finset.sum_apply]; symm
  rw [sum_eq_single r]
  · simp only [fwdDiff_iter_const_smul, TauCeti.fwdDiff_iter_descPochhammer_eval, Pi.smul_apply,
      smul_eq_mul, Nat.descFactorial_self, Nat.sub_self, descPochhammer_zero, eval_one, mul_one]
  · intro j _ hjr
    simp only [fwdDiff_iter_const_smul, TauCeti.fwdDiff_iter_descPochhammer_eval, Pi.smul_apply,
      smul_eq_mul]
    rcases lt_or_gt_of_ne hjr with hlt | hgt
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt]; simp
    · rw [descPochhammer_eval_zero_of_pos (Nat.sub_pos_of_lt hgt)]; ring
  · exact fun hr' ↦ absurd hr hr'

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma inv_one_sub_mul_self_of_perronRoot_lt_one {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) : (1 - P)⁻¹ * (1 - P) = 1 :=
  (1 - P).nonsing_inv_mul ((1 - P).isUnit_iff_isUnit_det.mp
    (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ))

private lemma self_mul_inv_one_sub_of_perronRoot_lt_one {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) : (1 - P) * (1 - P)⁻¹ = 1 :=
  (1 - P).mul_nonsing_inv ((1 - P).isUnit_iff_isUnit_det.mp
    (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ))

private lemma summable_norm_choose_mul_pow_apply {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1)
    (m : ℕ) (i j : ι) :
    Summable (fun k : ℕ ↦ ‖((k + m).choose m : ℝ) * (P ^ k) i j‖) := by
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_)
    ((summable_norm_pow_shift_mul_geom hq0 hq1 m m).mul_left C)
  have hchoose_nat : (k + m).choose m ≤ (k + m) ^ m :=
    (Nat.le_mul_of_pos_left _ (Nat.factorial_pos m)).trans <|
      (Nat.descFactorial_eq_factorial_mul_choose (k + m) m).symm ▸ Nat.descFactorial_le_pow _ _
  rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_eq_abs]
  calc ((k + m).choose m : ℝ) * |(P ^ k) i j|
      ≤ ((k + m : ℕ) : ℝ) ^ m * (C * q ^ k) :=
        mul_le_mul (by exact_mod_cast hchoose_nat) (hbound k i j) (abs_nonneg _) (by positivity)
    _ = C * (((k + m : ℕ) : ℝ) ^ m * q ^ k) := by ring

/-- **Binomial Neumann series**: whenever `P.perronRoot < 1`, for every `m : ℕ`,
`∑' k, C(k + m, m) • P ^ k = ((1 - P)⁻¹) ^ (m + 1)`. -/
theorem hasSum_choose_mul_pow_of_perronRoot_lt_one {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1)
    (m : ℕ) : HasSum (fun k : ℕ ↦ ((k + m).choose m : ℝ) • P ^ k) (((1 - P)⁻¹) ^ (m + 1)) := by
  induction m with
  | zero => simpa using Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
  | succ m ih =>
    refine Pi.hasSum.mpr fun i ↦ Pi.hasSum.mpr fun j ↦ ?_
    have hsum_target := (summable_norm_choose_mul_pow_apply hρ (m + 1) i j).of_norm
    suffices ∑' k : ℕ, ((k + (m + 1)).choose (m + 1) : ℝ) * (P ^ k) i j =
        (((1 - P)⁻¹) ^ (m + 2)) i j by
      simpa only [Matrix.smul_apply, smul_eq_mul] using this ▸ hsum_target.hasSum
    have h1 := Matrix.hasSum_pow_inv_one_sub_of_perronRoot_lt_one hρ
    rw [pow_succ ((1 - P)⁻¹) (m + 1), Matrix.mul_apply]
    have hnorm_g : ∀ a : ι, Summable (fun v : ℕ ↦ ‖(P ^ v) a j‖) := fun a ↦ by
      simpa using summable_norm_choose_mul_pow_apply hρ 0 a j
    have hcauchy : ∀ a : ι, (((1 - P)⁻¹) ^ (m + 1)) i a * ((1 - P)⁻¹) a j =
        ∑' k : ℕ, ∑ u ∈ range (k + 1),
          (((u + m).choose m : ℝ) * (P ^ u) i a) * (P ^ (k - u)) a j := fun a ↦ by
      have hia : ∑' u : ℕ, ((u + m).choose m : ℝ) * (P ^ u) i a = (((1 - P)⁻¹) ^ (m + 1)) i a := by
        simpa only [Matrix.smul_apply, smul_eq_mul] using
          (Pi.hasSum.mp (Pi.hasSum.mp ih i) a).tsum_eq
      rw [← hia, ← (Pi.hasSum.mp (Pi.hasSum.mp h1 a) j).tsum_eq]
      exact (cauchy_tsum_real (summable_norm_choose_mul_pow_apply hρ m i a) (hnorm_g a)).2
    simp_rw [hcauchy]; rw [← Summable.tsum_finsetSum fun a _ ↦
      (cauchy_tsum_real (summable_norm_choose_mul_pow_apply hρ m i a) (hnorm_g a)).1]; symm
    refine tsum_congr fun k ↦ ?_; rw [sum_comm]
    calc ∑ u ∈ range (k + 1), ∑ a : ι, (((u + m).choose m : ℝ) * (P ^ u) i a) * (P ^ (k - u)) a j
        = ∑ u ∈ range (k + 1), ((u + m).choose m : ℝ) *
            ∑ a : ι, (P ^ u) i a * (P ^ (k - u)) a j :=
          sum_congr rfl fun u _ ↦ by rw [mul_sum]; exact sum_congr rfl fun _ _ ↦ by ring
      _ = ∑ u ∈ range (k + 1), ((u + m).choose m : ℝ) * (P ^ k) i j :=
          sum_congr rfl fun u hu ↦ by
            rw [← Matrix.mul_apply, ← pow_add,
              Nat.add_sub_of_le (Nat.lt_succ_iff.mp (mem_range.mp hu))]
      _ = ((k + (m + 1)).choose (m + 1) : ℝ) * (P ^ k) i j := by
          rw [← sum_mul]; exact_mod_cast congrArg (· * (P ^ k) i j)
            (congrArg (Nat.cast (R := ℝ)) (sum_range_choose_hockey_stick m k))

/-- When `P.perronRoot < 1`, `P` commutes with its fundamental matrix `(1 - P)⁻¹`. -/
theorem commute_inv_one_sub_of_perronRoot_lt_one {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1) :
    Commute P (1 - P)⁻¹ := by
  have hl := self_mul_inv_one_sub_of_perronRoot_lt_one hρ
  have hr := inv_one_sub_mul_self_of_perronRoot_lt_one hρ
  rw [sub_mul, one_mul] at hl; rw [mul_sub, mul_one] at hr
  have hsub : (1 - P)⁻¹ - P * (1 - P)⁻¹ = (1 - P)⁻¹ - (1 - P)⁻¹ * P := hl.trans hr.symm
  change P * (1 - P)⁻¹ = (1 - P)⁻¹ * P
  calc P * (1 - P)⁻¹ = (1 - P)⁻¹ - ((1 - P)⁻¹ - P * (1 - P)⁻¹) := by abel
    _ = (1 - P)⁻¹ - ((1 - P)⁻¹ - (1 - P)⁻¹ * P) := by rw [hsub]
    _ = (1 - P)⁻¹ * P := by abel

/-- When `P.perronRoot < 1`, `(P * (1 - P)⁻¹) ^ r = P ^ r * (1 - P)⁻¹ ^ r` for every `r : ℕ`. -/
theorem mul_inv_one_sub_pow_of_perronRoot_lt_one {P : Matrix ι ι ℝ} (hρ : P.perronRoot < 1)
    (r : ℕ) : (P * (1 - P)⁻¹) ^ r = P ^ r * (1 - P)⁻¹ ^ r :=
  (commute_inv_one_sub_of_perronRoot_lt_one hρ).mul_pow r

private lemma abs_vecMul_pow_dotProduct_le {P : Matrix ι ι ℝ} {C₀ q : ℝ}
    (hbound : ∀ k i j, |(P ^ k) i j| ≤ C₀ * q ^ k) (u v : ι → ℝ) (n : ℕ) :
    |(u ᵥ* P ^ n) ⬝ᵥ v| ≤ ((∑ i : ι, ∑ j : ι, |u i| * |v j|) * C₀) * q ^ n := by
  have hexp : (u ᵥ* P ^ n) ⬝ᵥ v = ∑ i : ι, ∑ j : ι, u i * (P ^ n) i j * v j := by
    simp only [dotProduct, Matrix.vecMul]; rw [sum_comm]
    exact sum_congr rfl fun _ _ ↦ by rw [sum_mul]
  calc |(u ᵥ* P ^ n) ⬝ᵥ v|
      ≤ ∑ i : ι, ∑ j : ι, |u i * (P ^ n) i j * v j| := by
        rw [hexp]
        exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun _ _ ↦ abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i : ι, ∑ j : ι, |u i| * (C₀ * q ^ n) * |v j| :=
        sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]; exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hbound n i j) (abs_nonneg _)) (abs_nonneg _)
    _ = ((∑ i : ι, ∑ j : ι, |u i| * |v j|) * C₀) * q ^ n := by
        simp only [sum_mul]; exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring

/-- Subcritical geometric decay of `discretePhaseTypeProb p P n` and `(p ᵥ* P ^ n) ⬝ᵥ 1`. -/
theorem exists_discretePhaseTypeProb_le_geom (p : ι → ℝ) {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) : ∃ C > 0, ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∀ n : ℕ,
      |discretePhaseTypeProb p P n| ≤ C * q ^ n ∧ |(p ᵥ* P ^ n) ⬝ᵥ 1| ≤ C * q ^ n := by
  obtain ⟨C₀, hC₀, q, ⟨hq0, hq1⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  let S₁ : ℝ := ∑ i : ι, ∑ j : ι, |p i| * |((1 - P) *ᵥ (1 : ι → ℝ)) j|
  let S₂ : ℝ := ∑ i : ι, ∑ j : ι, |p i| * |(1 : ι → ℝ) j|
  let C : ℝ := 1 + |1 - ∑ i, p i| + S₁ * C₀ * q⁻¹ + S₂ * C₀
  have hS₁ : 0 ≤ S₁ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  have hS₂ : 0 ≤ S₂ := sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ by positivity
  refine ⟨C, by positivity, q, ⟨hq0, hq1⟩, fun n ↦ ⟨?_, ?_⟩⟩
  · cases n with
    | zero =>
      simp only [discretePhaseTypeProb_zero, pow_zero, mul_one, C]
      linarith [mul_nonneg (mul_nonneg hS₁ hC₀.le) (inv_nonneg.mpr hq0.le), mul_nonneg hS₂ hC₀.le]
    | succ m =>
      rw [discretePhaseTypeProb_succ]
      have hb := abs_vecMul_pow_dotProduct_le hbound p ((1 - P) *ᵥ 1) m
      have hqm : (S₁ * C₀) * q ^ m = (S₁ * C₀ * q⁻¹) * q ^ (m + 1) := by
        rw [pow_succ', mul_assoc (S₁ * C₀), ← mul_assoc q⁻¹, inv_mul_cancel₀ hq0.ne', one_mul]
      have hC₁ : S₁ * C₀ * q⁻¹ ≤ C := by
        dsimp only [C]
        linarith [abs_nonneg (1 - ∑ i, p i), mul_nonneg hS₂ hC₀.le]
      exact (hb.trans_eq hqm).trans (mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hq0.le _))
  · have hC₂ : S₂ * C₀ ≤ C := by
      dsimp only [C]
      linarith [abs_nonneg (1 - ∑ i, p i),
        mul_nonneg (mul_nonneg hS₁ hC₀.le) (inv_nonneg.mpr hq0.le)]
    exact (abs_vecMul_pow_dotProduct_le hbound p 1 n).trans
      (mul_le_mul_of_nonneg_right hC₂ (pow_nonneg hq0.le _))

private lemma summable_pow_mul_abs_discretePhaseTypeProb (p : ι → ℝ) {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * |discretePhaseTypeProb p P n|) := by
  obtain ⟨C, _, q, ⟨hq0, hq1⟩, hbound⟩ := exists_discretePhaseTypeProb_le_geom p hρ
  have hnorm : ‖q‖ < 1 := by rwa [Real.norm_of_nonneg hq0.le]
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    ((summable_pow_mul_geometric_of_norm_lt_one k hnorm).mul_left C)
  calc (n : ℝ) ^ k * |discretePhaseTypeProb p P n|
      ≤ (n : ℝ) ^ k * (C * q ^ n) := mul_le_mul_of_nonneg_left (hbound n).1 (by positivity)
    _ = C * ((n : ℝ) ^ k * q ^ n) := by ring

/-- Whenever `P.perronRoot < 1`, `∑' n, (n : ℝ) ^ k * discretePhaseTypeProb p P n` is summable. -/
theorem summable_pow_mul_discretePhaseTypeProb (p : ι → ℝ) {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) (k : ℕ) :
    Summable (fun n : ℕ ↦ (n : ℝ) ^ k * discretePhaseTypeProb p P n) := by
  refine Summable.of_norm ?_; simpa only [norm_mul,
    Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg _) k), Real.norm_eq_abs] using
      summable_pow_mul_abs_discretePhaseTypeProb p hρ k

private lemma hasSum_discretePhaseTypeProb_shift_choose (p : ι → ℝ) {P : Matrix ι ι ℝ}
    (hρ : P.perronRoot < 1) (d m : ℕ) :
    HasSum (fun k : ℕ ↦ discretePhaseTypeProb p P (k + d + 1) * ((k + m).choose m : ℝ))
      ((p ᵥ* (P ^ d * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1) := by
  have hbinom := hasSum_bilinear_of_hasSum_matrix
    (hasSum_choose_mul_pow_of_perronRoot_lt_one hρ m) (p ᵥ* P ^ d) ((1 - P) *ᵥ 1)
  rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, pow_succ ((1 - P)⁻¹) m, Matrix.mul_assoc,
    inv_one_sub_mul_self_of_perronRoot_lt_one hρ, Matrix.mul_one, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul] at hbinom
  refine hbinom.congr_fun fun k ↦ ?_; rw [discretePhaseTypeProb_succ]
  simp only [Matrix.vecMul_smul, smul_dotProduct, smul_eq_mul, Matrix.vecMul_vecMul, ← pow_add,
    Nat.add_comm d k]; ring

section MeasureMoments

variable {p : ι → ℝ} {P : Matrix ι ι ℝ} (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1)

private lemma integrable_of_summable_discretePhaseTypeMeasure (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) {f : ℕ → ℝ}
    (hf : Summable (fun n : ℕ ↦ ‖f n‖ * discretePhaseTypeProb p P n)) :
    Integrable f (discretePhaseTypeMeasure p P hp0 hp1 hP hρ) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_def, lintegral_countable']
  have hnn : ∀ n : ℕ, 0 ≤ ‖f n‖ * discretePhaseTypeProb p P n := fun n ↦
    mul_nonneg (norm_nonneg _) (discretePhaseTypeProb_nonneg hp0 hp1 hP n)
  simp_rw [← ofReal_norm, discretePhaseTypeMeasure_singleton, ← ENNReal.ofReal_mul (norm_nonneg _)]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hf]; exact ENNReal.ofReal_lt_top

private lemma integral_map_cast_discretePhaseTypeMeasure (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) (g : ℝ → ℝ) (hg : Continuous g)
    (hf : Summable (fun n : ℕ ↦ ‖g n‖ * discretePhaseTypeProb p P n)) :
    ∫ x : ℝ, g x ∂((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      ∑' n : ℕ, discretePhaseTypeProb p P n * g n := by
  rw [integral_map Measurable.of_discrete.aemeasurable hg.aestronglyMeasurable]
  have hint := integrable_of_summable_discretePhaseTypeMeasure hp0 hp1 hP hρ hf
  rw [discretePhaseTypeMeasure_def] at hint ⊢; rw [PMF.integral_eq_tsum _ _ hint]
  exact tsum_congr fun n ↦ by
    rw [discretePhaseTypePMF_apply,
      ENNReal.toReal_ofReal (discretePhaseTypeProb_nonneg hp0 hp1 hP n), smul_eq_mul]

/-- The real-cast phase-type distribution has finite `L^q` moments for every `q : ℝ≥0`. -/
theorem memLp_id_map_cast_discretePhaseTypeMeasure (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) (q : ℝ≥0) :
    MemLp (id : ℝ → ℝ) q ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) := by
  let μ := discretePhaseTypeMeasure p P hp0 hp1 hP hρ
  let k : ℕ := max 1 ⌈(q : ℝ)⌉₊
  have hpow_int : Integrable (fun n : ℕ ↦ ‖((n : ℕ) : ℝ)‖ ^ k) μ := by
    refine integrable_of_summable_discretePhaseTypeMeasure hp0 hp1 hP hρ ?_
    convert summable_pow_mul_abs_discretePhaseTypeProb p hρ k using 1; ext n
    rw [Real.norm_of_nonneg (Nat.cast_nonneg n),
      Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg n) k),
      abs_of_nonneg (discretePhaseTypeProb_nonneg hp0 hp1 hP n)]
  have hm : AEStronglyMeasurable (fun x : ℝ ↦ ‖x‖ ^ (k : ℝ)) (μ.map Nat.cast) :=
    ((continuous_norm.rpow_const fun _ ↦
      Or.inr (Nat.cast_nonneg k)).measurable).aestronglyMeasurable
  have hmap_int : Integrable (fun x : ℝ ↦ ‖x‖ ^ (k : ℝ)) (μ.map Nat.cast) := by
    rw [integrable_map_measure hm Measurable.of_discrete.aemeasurable]
    simpa only [Function.comp_def, Real.rpow_natCast] using hpow_int
  have hLp_k : MemLp (id : ℝ → ℝ) (k : ℕ) (μ.map Nat.cast) := by
    rw [← integrable_norm_rpow_iff aestronglyMeasurable_id
      (by positivity) (ENNReal.natCast_ne_top k)]
    simpa only [id_eq, ENNReal.toReal_natCast] using hmap_int
  have hq_le : (q : ℝ) ≤ (k : ℝ) :=
    (Nat.le_ceil (q : ℝ)).trans (Nat.cast_le.mpr (le_max_right 1 _))
  exact hLp_k.mono_exponent (ENNReal.coe_le_coe.mpr (by exact_mod_cast hq_le))

/-- Zeroth falling-factorial moment of the real-cast discrete phase-type distribution equals `1`. -/
@[grind =]
theorem factorialMoment_zero_id_map_cast_discretePhaseTypeMeasure
    (hP : P.IsRowSubstochastic) (hρ : P.perronRoot < 1) :
    factorialMoment id 0 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) = 1 :=
  factorialMoment_zero_right_prob id _

/-- **Falling-factorial moments of a discrete phase-type distribution**: for every `m ≥ 1`,
`F_m(X) = m! * ((p ᵥ* (P ^ (m - 1) * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1)`. -/
theorem factorialMoment_id_map_cast_discretePhaseTypeMeasure (hP : P.IsRowSubstochastic)
    (hρ : P.perronRoot < 1) {m : ℕ} (hm : 1 ≤ m) :
    factorialMoment id m ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      (m.factorial : ℝ) * ((p ᵥ* (P ^ (m - 1) * (1 - P)⁻¹ ^ m)) ⬝ᵥ 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hm; clear hm
  have hsumm : Summable (fun n : ℕ ↦ ‖(descPochhammer ℝ (d + 1)).eval (n : ℝ)‖ *
      discretePhaseTypeProb p P n) := by
    simp_rw [descPochhammer_eval_eq_descFactorial]
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (discretePhaseTypeProb_nonneg hp0 hp1 hP n))
      (fun n ↦ ?_) (summable_pow_mul_discretePhaseTypeProb p hρ (d + 1))
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le_pow n (d + 1))
      (discretePhaseTypeProb_nonneg hp0 hp1 hP n)
  rw [factorialMoment_def]; simp only [id_eq]
  rw [integral_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ _
    (descPochhammer ℝ (d + 1)).continuous hsumm]; simp_rw [descPochhammer_eval_eq_descFactorial]
  suffices HasSum (fun n : ℕ ↦ discretePhaseTypeProb p P n * (n.descFactorial (d + 1) : ℝ))
      (((d + 1).factorial : ℝ) * ((p ᵥ* (P ^ d * (1 - P)⁻¹ ^ (d + 1))) ⬝ᵥ 1)) from this.tsum_eq
  rw [← hasSum_nat_add_iff' (d + 1),
    sum_eq_zero (fun n hn ↦ by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hn)]; simp),
    sub_zero]
  convert (hasSum_discretePhaseTypeProb_shift_choose p hρ d (d + 1)).mul_left
      (((d + 1).factorial : ℝ)) using 1; ext k
  have hfac : ((k + (d + 1)).descFactorial (d + 1) : ℝ) =
      ((d + 1).factorial : ℝ) * ((k + (d + 1)).choose (d + 1) : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (k + (d + 1)) (d + 1)
  rw [hfac, show k + (d + 1) = k + d + 1 by omega]; ring

/-- **Shifted falling-factorial moments when `∑ i, p i = 1`**: for every `r : ℕ`,
`∫ x, (descPochhammer ℝ r).eval (x - 1) ∂(μ.map Nat.cast)` equals
`r! * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1)`. -/
theorem integral_descPochhammer_sub_one_discretePhaseTypeMeasure (hp_sum : ∑ i, p i = 1)
    (hP : P.IsRowSubstochastic) (hρ : P.perronRoot < 1) (r : ℕ) :
    ∫ x : ℝ, (descPochhammer ℝ r).eval (x - 1)
        ∂((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      (r.factorial : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
  have hev : ∀ u : ℕ, (descPochhammer ℝ r).eval ((((u + 1 : ℕ) : ℝ)) - 1) =
      (u.descFactorial r : ℝ) := fun u ↦ by
    push_cast; rw [add_sub_cancel_right, descPochhammer_eval_eq_descFactorial]
  have hsumm : Summable (fun n : ℕ ↦ ‖(descPochhammer ℝ r).eval (((n : ℕ) : ℝ) - 1)‖ *
      discretePhaseTypeProb p P n) := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun u ↦ mul_nonneg (norm_nonneg _)
        (discretePhaseTypeProb_nonneg hp0 hp1 hP (u + 1))) (fun u ↦ ?_)
      ((summable_nat_add_iff 1).mpr (summable_pow_mul_discretePhaseTypeProb p hρ r))
    rw [hev u, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (discretePhaseTypeProb_nonneg hp0 hp1 hP (u + 1))
    calc (u.descFactorial r : ℝ) ≤ (u : ℝ) ^ r := by exact_mod_cast Nat.descFactorial_le_pow u r
      _ ≤ ((u + 1 : ℕ) : ℝ) ^ r := by gcongr; exact_mod_cast Nat.le_succ u
  rw [integral_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ
    (fun x : ℝ ↦ (descPochhammer ℝ r).eval (x - 1)) (by fun_prop) hsumm]
  suffices HasSum (fun n : ℕ ↦ discretePhaseTypeProb p P n *
      (descPochhammer ℝ r).eval (((n : ℕ) : ℝ) - 1))
      ((r.factorial : ℝ) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1)) from this.tsum_eq
  rw [← hasSum_nat_add_iff' 1]
  simp only [sum_range_one, discretePhaseTypeProb_zero, hp_sum, sub_self, zero_mul, sub_zero, hev]
  rw [← hasSum_nat_add_iff' r,
    sum_eq_zero (fun u hu ↦ by rw [Nat.descFactorial_eq_zero_iff_lt.mpr (mem_range.mp hu)]; simp),
    sub_zero, mul_inv_one_sub_pow_of_perronRoot_lt_one hρ r]
  convert (hasSum_discretePhaseTypeProb_shift_choose p hρ r r).mul_left (r.factorial : ℝ) using 1
  ext k
  have hfac : ((k + r).descFactorial r : ℝ) = (r.factorial : ℝ) * ((k + r).choose r : ℝ) := by
    exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (k + r) r
  rw [hfac]; ring

/-- **Raw moments of a discrete phase-type distribution when `∑ i, p i = 1`**: for all `m : ℕ`,
`moment id m (μ.map Nat.cast)` expands via forward differences of `t ↦ (t + 1) ^ m` at `0`. -/
theorem moment_id_map_cast_discretePhaseTypeMeasure (hp_sum : ∑ i, p i = 1)
    (hP : P.IsRowSubstochastic) (hρ : P.perronRoot < 1) (m : ℕ) :
    moment id m ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
      ∑ r ∈ range (m + 1),
        (Δ_[1]^[r] (fun t : ℝ ↦ (t + 1) ^ m) 0) * ((p ᵥ* (P * (1 - P)⁻¹) ^ r) ⬝ᵥ 1) := by
  let ν := (discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map (Nat.cast : ℕ → ℝ)
  obtain ⟨c, hexp, hc⟩ := add_one_pow_eq_sum_fwdDiff_descPochhammer m
  have hfn : (fun x : ℝ ↦ x ^ m) =
      fun x ↦ ∑ r ∈ range (m + 1), c r * (descPochhammer ℝ r).eval (x - 1) :=
    funext fun x ↦ by simpa only [sub_add_cancel] using hexp (x - 1)
  have hLp : MemLp (fun x : ℝ ↦ x - 1) (max m 1 : ℕ) ν := by
    have hid : MemLp (id : ℝ → ℝ) (max m 1 : ℕ) ν := by
      simpa only [ENNReal.coe_natCast] using
        memLp_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ (max m 1 : ℕ)
    exact hid.sub (memLp_const 1)
  have hdesc := integrable_descPochhammer_eval_of_memLp hLp
  rw [moment_def]; simp only [Pi.pow_apply, id_eq]
  rw [hfn, integral_finsetSum (range (m + 1)) fun r hr ↦
    (hdesc r (Nat.lt_succ_iff.mp (mem_range.mp hr))).const_mul (c r)]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [integral_const_mul,
    integral_descPochhammer_sub_one_discretePhaseTypeMeasure hp0 hp1 hp_sum hP hρ r,
    ← mul_assoc, hc r hr]

end MeasureMoments

end Moments

/-! ### 2. Concrete two-phase upper-triangular witness on `Fin 2` -/

section Witness

/-- Non-degenerate `Fin 2` witness for discrete phase-type distributions with reducible
upper-triangular substochastic matrix `P = [[1/2, 1/4], [0, 1/3]]` and initial distribution
`p = ![1/2, 1/2]`: `P` is row-substochastic with `P.perronRoot < 1`, `p_X(0) = 0`,
`p_X(1) = 11 / 24`, first raw moment `17 / 8`, and second falling-factorial moment `37 / 8`. -/
theorem exists_discretePhaseType_fin_two_witness :
    let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 4], ![0, 1 / 3]]
    let p : Fin 2 → ℝ := ![(1 / 2 : ℝ), 1 / 2]
    ∃ (hp0 : ∀ i, 0 ≤ p i) (hp1 : ∑ i, p i ≤ 1) (hP : P.IsRowSubstochastic)
      (hρ : P.perronRoot < 1),
      discretePhaseTypeProb p P 0 = 0 ∧ discretePhaseTypeProb p P 1 = 11 / 24 ∧
        moment id 1 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) = 17 / 8 ∧
        factorialMoment id 2 ((discretePhaseTypeMeasure p P hp0 hp1 hP hρ).map Nat.cast) =
          37 / 8 := by
  intro P p
  have hp0 : ∀ i : Fin 2, 0 ≤ p i := fun i ↦ by fin_cases i <;> norm_num [p]
  have hp_sum : ∑ i : Fin 2, p i = 1 := by norm_num [p, Fin.sum_univ_two]
  have hp1 : ∑ i : Fin 2, p i ≤ 1 := hp_sum.le
  have hP : P.IsRowSubstochastic := by
    rw [Matrix.isRowSubstochastic_def]
    exact ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P],
      fun i ↦ by fin_cases i <;> norm_num [P, Fin.sum_univ_two]⟩
  have hρ : P.perronRoot < 1 := by
    refine Matrix.perronRoot_lt_one_of_forall_exists_pow_rowSum_lt_one hP fun i ↦
      ⟨1, Nat.one_pos, ?_⟩
    rw [pow_one]; fin_cases i <;> norm_num [P, Fin.sum_univ_two]
  have hinv : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - P)⁻¹ =
      Matrix.of ![![(2 : ℝ), 3 / 4], ![0, 3 / 2]] :=
    Matrix.inv_eq_right_inv <| by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
  refine ⟨hp0, hp1, hP, hρ, ?_, ?_, ?_, ?_⟩
  · rw [discretePhaseTypeProb_zero, hp_sum, sub_self]
  · rw [show (1 : ℕ) = 0 + 1 from rfl, discretePhaseTypeProb_succ, pow_zero]
    norm_num [p, P, Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · rw [← factorialMoment_one,
      factorialMoment_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ le_rfl, hinv]
    norm_num [p, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · rw [factorialMoment_id_map_cast_discretePhaseTypeMeasure hp0 hp1 hP hρ (by omega),
      show 2 - 1 = 1 from rfl, pow_one, sq, hinv]
    norm_num [p, P, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end Witness

end ProbabilityTheory
