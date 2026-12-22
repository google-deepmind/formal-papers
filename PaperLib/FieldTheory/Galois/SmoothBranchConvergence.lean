module

public import PaperLib.FieldTheory.Galois.CurveSpecialization
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import TauCeti.Algebra.Polynomial.Bivariate.Basic
import TauCeti.Algebra.Polynomial.Bivariate.Evaluation
import TauCeti.Algebra.Polynomial.Bivariate.PowerGraphs
import TauCeti.Algebra.Polynomial.Bivariate.SchwartzZippel
import TauCeti.Algebra.Polynomial.Bivariate.Specialization
import TauCeti.Algebra.Polynomial.Bivariate.Vanishing

/-!
# Cauchy Majorant Convergence of Formal Newton–Hensel Branches over `ℂ`

Over `ℂ`, a formal power series `f ∈ ℂ[[X]]` satisfying a geometric coefficient bound
`‖coeff n f‖ ≤ C · Rⁿ` (`HasGeomBound f R`) defines an absolutely convergent series
`evalPS f u = ∑' n, coeff n f * uⁿ` on the open disk `‖u‖ < R⁻¹`, compatible with
addition, subtraction, Cauchy multiplication, and evaluation of polynomials and finite linear
products `∏ i ∈ s, (X - C (φ i))`.

Applying a Cauchy majorant induction with `1 / n²` convolution weights proves that for every
bivariate polynomial `F ∈ ℂ[X][Y]` with `F(0, 0) = 0` and `(∂_Y F)(0, 0) ≠ 0`, the formal
Newton–Hensel branch `Polynomial.smoothBranchSeries F` (from
`PaperLib.FieldTheory.Galois.CurveSpecialization`) satisfies a geometric coefficient bound
(`hasGeomBound_smoothBranchSeries`).

## Main declarations

- `PaperLib.FieldTheory.Galois.HasGeomBound`, `PaperLib.FieldTheory.Galois.evalPS`,
  `PaperLib.FieldTheory.Galois.evalPS_eq_tsum`: geometrically bounded complex power series and
  their `tsum` evaluation.
- `HasGeomBound.mono`, `hasGeomBound_C`, `hasGeomBound_zero`, `hasGeomBound_one`,
  `HasGeomBound.add`, `HasGeomBound.neg`, `HasGeomBound.sub`, `HasGeomBound.mul`,
  `HasGeomBound.summable_norm`, `HasGeomBound.summable`: closure and absolute summability
  properties.
- `evalPS_C`, `evalPS_zero`, `evalPS_one`, `evalPS_add`, `evalPS_neg`, `evalPS_sub`,
  `evalPS_mul`, `evalPS_aeval_polynomial`, `exists_geomBound_prod_X_sub_C`: evaluation
  homomorphisms and finite linear products.
- `PaperLib.FieldTheory.Galois.hasGeomBound_smoothBranchSeries`: Cauchy majorant convergence of
  `Polynomial.smoothBranchSeries F` over `ℂ`.
-/

public section

open Polynomial
open scoped Polynomial.Bivariate

namespace PaperLib.FieldTheory.Galois

/-! ### 1. Geometrically bounded complex power series -/

section GeomBoundSeries

/-- A formal power series `f ∈ ℂ[[X]]` has a geometric coefficient bound of radius `R⁻¹`. -/
@[expose] def HasGeomBound (f : PowerSeries ℂ) (R : ℝ) : Prop :=
  0 < R ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ‖PowerSeries.coeff n f‖ ≤ C * R ^ n

/-- Evaluation of a complex formal power series `f` at `u : ℂ` as a `tsum`. -/
@[expose] noncomputable def evalPS (f : PowerSeries ℂ) (u : ℂ) : ℂ :=
  ∑' n : ℕ, PowerSeries.coeff n f * u ^ n

/-- Definitional unfolding lemma for `evalPS` as a `tsum`. -/
theorem evalPS_eq_tsum (f : PowerSeries ℂ) (u : ℂ) :
    evalPS f u = ∑' n : ℕ, PowerSeries.coeff n f * u ^ n := rfl

theorem HasGeomBound.mono {f : PowerSeries ℂ} {R₁ R₂ : ℝ}
    (hf : HasGeomBound f R₁) (hR : R₁ ≤ R₂) : HasGeomBound f R₂ := by
  rcases hf with ⟨hR₁, C, hC, hbound⟩
  refine ⟨lt_of_lt_of_le hR₁ hR, C, hC, fun n ↦ (hbound n).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁.le hR n) hC

theorem hasGeomBound_C (c : ℂ) {R : ℝ} (hR : 0 < R) :
    HasGeomBound (PowerSeries.C c) R := by
  refine ⟨hR, ‖c‖, norm_nonneg c, fun n ↦ ?_⟩
  rcases n with _ | n
  · simp
  · simp only [PowerSeries.coeff_succ_C, norm_zero]
    positivity

theorem hasGeomBound_zero {R : ℝ} (hR : 0 < R) :
    HasGeomBound (0 : PowerSeries ℂ) R := by
  simpa only [map_zero] using hasGeomBound_C 0 hR

theorem hasGeomBound_one {R : ℝ} (hR : 0 < R) :
    HasGeomBound (1 : PowerSeries ℂ) R := by
  simpa only [map_one] using hasGeomBound_C 1 hR

theorem HasGeomBound.add {f g : PowerSeries ℂ} {R : ℝ}
    (hf : HasGeomBound f R) (hg : HasGeomBound g R) : HasGeomBound (f + g) R := by
  rcases hf with ⟨hR, C₁, hC₁, h₁⟩
  rcases hg with ⟨-, C₂, hC₂, h₂⟩
  refine ⟨hR, C₁ + C₂, add_nonneg hC₁ hC₂, fun n ↦ ?_⟩
  rw [map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (h₁ n) (h₂ n))

theorem HasGeomBound.neg {f : PowerSeries ℂ} {R : ℝ}
    (hf : HasGeomBound f R) : HasGeomBound (-f) R := by
  rcases hf with ⟨hR, C, hC, h⟩
  exact ⟨hR, C, hC, fun n ↦ by simpa [map_neg] using h n⟩

theorem HasGeomBound.sub {f g : PowerSeries ℂ} {R : ℝ}
    (hf : HasGeomBound f R) (hg : HasGeomBound g R) : HasGeomBound (f - g) R := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

private lemma nat_add_one_le_two_pow (n : ℕ) : (n + 1 : ℝ) ≤ 2 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    have h1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    push_cast
    rw [pow_succ']
    linarith

theorem HasGeomBound.mul {f g : PowerSeries ℂ} {R : ℝ}
    (hf : HasGeomBound f R) (hg : HasGeomBound g R) : HasGeomBound (f * g) (2 * R) := by
  rcases hf with ⟨hR, C₁, hC₁, h₁⟩
  rcases hg with ⟨-, C₂, hC₂, h₂⟩
  refine ⟨by positivity, C₁ * C₂, mul_nonneg hC₁ hC₂, fun n ↦ ?_⟩
  rw [PowerSeries.coeff_mul]
  calc ‖∑ p ∈ Finset.antidiagonal n, PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖
      ≤ ∑ p ∈ Finset.antidiagonal n, ‖PowerSeries.coeff p.1 f * PowerSeries.coeff p.2 g‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ Finset.antidiagonal n, C₁ * C₂ * R ^ n := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        rw [norm_mul]
        have hsum := Finset.mem_antidiagonal.mp hp
        calc ‖PowerSeries.coeff p.1 f‖ * ‖PowerSeries.coeff p.2 g‖
            ≤ (C₁ * R ^ p.1) * (C₂ * R ^ p.2) :=
              mul_le_mul (h₁ p.1) (h₂ p.2) (norm_nonneg _) (by positivity)
          _ = C₁ * C₂ * R ^ (p.1 + p.2) := by rw [pow_add]; ring
          _ = C₁ * C₂ * R ^ n := by rw [hsum]
    _ = ((Finset.antidiagonal n).card : ℝ) * (C₁ * C₂ * R ^ n) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = ((n + 1 : ℕ) : ℝ) * (C₁ * C₂ * R ^ n) := by rw [Finset.Nat.card_antidiagonal]
    _ ≤ 2 ^ n * (C₁ * C₂ * R ^ n) := by
        have h2 := nat_add_one_le_two_pow n
        push_cast
        exact mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = C₁ * C₂ * (2 * R) ^ n := by rw [mul_pow]; ring

theorem HasGeomBound.summable_norm {f : PowerSeries ℂ} {R : ℝ}
    (hf : HasGeomBound f R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    Summable fun n : ℕ ↦ ‖PowerSeries.coeff n f * u ^ n‖ := by
  rcases hf with ⟨hR, C, hC, hbound⟩
  have hgeom : Summable fun n : ℕ ↦ C * (‖u‖ * R) ^ n :=
    (summable_geometric_of_lt_one (by positivity) hu).mul_left C
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hgeom
  rw [norm_mul, norm_pow, mul_pow]
  calc ‖PowerSeries.coeff n f‖ * ‖u‖ ^ n
      ≤ (C * R ^ n) * ‖u‖ ^ n := mul_le_mul_of_nonneg_right (hbound n) (by positivity)
    _ = C * (‖u‖ ^ n * R ^ n) := by ring

theorem HasGeomBound.summable {f : PowerSeries ℂ} {R : ℝ}
    (hf : HasGeomBound f R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    Summable fun n : ℕ ↦ PowerSeries.coeff n f * u ^ n :=
  (hf.summable_norm hu).of_norm

theorem evalPS_C (c u : ℂ) : evalPS (PowerSeries.C c) u = c := by
  unfold evalPS
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    simp [PowerSeries.coeff_C, hn]

theorem evalPS_zero (u : ℂ) : evalPS 0 u = 0 := by
  simpa only [map_zero] using evalPS_C 0 u

theorem evalPS_one (u : ℂ) : evalPS 1 u = 1 := by
  simpa only [map_one] using evalPS_C 1 u

theorem evalPS_add {f g : PowerSeries ℂ} {R : ℝ} (hf : HasGeomBound f R)
    (hg : HasGeomBound g R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    evalPS (f + g) u = evalPS f u + evalPS g u := by
  unfold evalPS
  simp_rw [map_add, add_mul]
  exact (hf.summable hu).tsum_add (hg.summable hu)

theorem evalPS_neg (f : PowerSeries ℂ) (u : ℂ) :
    evalPS (-f) u = -evalPS f u := by
  unfold evalPS
  simp_rw [map_neg, neg_mul]
  exact tsum_neg

theorem evalPS_sub {f g : PowerSeries ℂ} {R : ℝ} (hf : HasGeomBound f R)
    (hg : HasGeomBound g R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    evalPS (f - g) u = evalPS f u - evalPS g u := by
  rw [sub_eq_add_neg, evalPS_add hf hg.neg hu, evalPS_neg, sub_eq_add_neg]

theorem evalPS_mul {f g : PowerSeries ℂ} {R : ℝ} (hf : HasGeomBound f R)
    (hg : HasGeomBound g R) {u : ℂ} (hu : ‖u‖ * R < 1) :
    evalPS (f * g) u = evalPS f u * evalPS g u := by
  unfold evalPS
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm
    (hf.summable_norm hu) (hg.summable_norm hu)]
  congr 1
  ext n
  rw [PowerSeries.coeff_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum := Finset.mem_antidiagonal.mp hp
  rw [← hsum, pow_add]
  ring

private lemma coeff_aeval_X_eq (p : Polynomial ℂ) (n : ℕ) :
    PowerSeries.coeff n (Polynomial.aeval (PowerSeries.X : PowerSeries ℂ) p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial k c =>
    rw [aeval_monomial, PowerSeries.algebraMap_eq, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow, coeff_monomial]
    split_ifs <;> grind

theorem evalPS_aeval_polynomial (p : Polynomial ℂ) (u : ℂ) :
    evalPS (Polynomial.aeval (PowerSeries.X : PowerSeries ℂ) p) u = p.eval u := by
  unfold evalPS
  simp_rw [coeff_aeval_X_eq]
  rw [tsum_eq_sum (s := Finset.range (p.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range]
  · intro n hn
    rw [Finset.mem_range, not_lt] at hn
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem exists_geomBound_prod_X_sub_C {ι : Type*} (s : Finset ι)
    (φ : ι → PowerSeries ℂ) {R : ℝ} (hR : 0 < R) (hφ : ∀ i ∈ s, HasGeomBound (φ i) R) :
    ∃ R' : ℝ, R ≤ R' ∧
      (∀ k, HasGeomBound ((∏ i ∈ s, (X - C (φ i))).coeff k) R') ∧
      (∀ u : ℂ, ‖u‖ * R' < 1 → ∀ k,
        evalPS ((∏ i ∈ s, (X - C (φ i))).coeff k) u =
          (∏ i ∈ s, (X - C (evalPS (φ i) u))).coeff k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨R, le_rfl, fun k ↦ ?_, fun u _ k ↦ ?_⟩
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs
      · exact hasGeomBound_one hR
      · exact hasGeomBound_zero hR
    · simp only [Finset.prod_empty, coeff_one]
      split_ifs
      · exact evalPS_one u
      · exact evalPS_zero u
  | insert a s ha ih =>
    have hφs : ∀ i ∈ s, HasGeomBound (φ i) R := fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    have hφa : HasGeomBound (φ a) R := hφ a (Finset.mem_insert_self a s)
    obtain ⟨R₁, hRR₁, hgb₁, hev₁⟩ := ih hφs
    have hR₁ : 0 < R₁ := lt_of_lt_of_le hR hRR₁
    have hφa₁ : HasGeomBound (φ a) R₁ := hφa.mono hRR₁
    refine ⟨2 * R₁, by linarith, fun k ↦ ?_, fun u hu k ↦ ?_⟩
    · rw [Finset.prod_insert ha, sub_mul, coeff_sub]
      set P := ∏ i ∈ s, (X - C (φ i))
      have hsub2 : HasGeomBound (φ a * P.coeff k) (2 * R₁) := hφa₁.mul (hgb₁ k)
      rcases k with _ | k
      · rw [coeff_X_mul_zero, coeff_C_mul]
        exact (hasGeomBound_zero (by positivity : 0 < 2 * R₁)).sub hsub2
      · rw [coeff_X_mul, coeff_C_mul]
        exact ((hgb₁ k).mono (by linarith)).sub hsub2
    · have hu₁ : ‖u‖ * R₁ < 1 := by
        have : 0 ≤ ‖u‖ * R₁ := by positivity
        linarith
      rw [Finset.prod_insert ha, Finset.prod_insert ha, sub_mul, sub_mul, coeff_sub, coeff_sub]
      set P := ∏ i ∈ s, (X - C (φ i))
      have h2 : HasGeomBound (φ a * P.coeff k) (2 * R₁) := hφa₁.mul (hgb₁ k)
      rcases k with _ | k
      · rw [coeff_X_mul_zero, coeff_X_mul_zero, coeff_C_mul, coeff_C_mul,
          evalPS_sub (hasGeomBound_zero (by positivity)) h2 hu, evalPS_zero,
          evalPS_mul hφa₁ (hgb₁ 0) hu₁, hev₁ u hu₁ 0]
      · rw [coeff_X_mul, coeff_X_mul, coeff_C_mul, coeff_C_mul,
          evalPS_sub ((hgb₁ k).mono (by linarith)) h2 hu,
          evalPS_mul hφa₁ (hgb₁ (k + 1)) hu₁, hev₁ u hu₁ k, hev₁ u hu₁ (k + 1)]

/-! ### 2. Cauchy majorant geometric bound for `Polynomial.smoothBranchSeries` -/

private lemma sum_inv_sq_le_two (N : ℕ) :
    ∑ k ∈ Finset.Icc 1 N, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rcases N with _ | N
    · norm_num
    · have hmem : N + 2 ∉ Finset.Icc 1 (N + 1) := by simp
      have hIcc : Finset.Icc 1 (N + 2) = insert (N + 2) (Finset.Icc 1 (N + 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      -- Directly prove the sharper bound `2 - 1 / (N + 1)` via telescoping
      suffices h : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (M : ℝ) by
        exact (h (N + 2) (by omega)).trans (by
          have : (0 : ℝ) < (N + 2 : ℕ) := by positivity
          have : (0 : ℝ) < 1 / ((N + 2 : ℕ) : ℝ) := by positivity
          linarith)
      intro M hM
      induction M with
      | zero => omega
      | succ M ihM =>
        rcases eq_or_ne M 0 with rfl | hM0
        · norm_num
        · have hIcc' : Finset.Icc 1 (M + 1) = insert (M + 1) (Finset.Icc 1 M) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : M + 1 ∉ Finset.Icc 1 M := by simp
          rw [hIcc', Finset.sum_insert hnot]
          have hstep := ihM (by omega)
          have hMpos : (0 : ℝ) < M := by positivity
          have hM1pos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
          have htel : (1 : ℝ) / ((M + 1 : ℕ) : ℝ) ^ 2 ≤
              1 / (M : ℝ) - 1 / ((M + 1 : ℕ) : ℝ) := by
            rw [div_sub_div _ _ hMpos.ne' hM1pos.ne']
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            push_cast
            nlinarith
          linarith

private lemma sum_antidiagonal_inv_sq_le (m : ℕ) (hm : 2 ≤ m) :
    ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
      ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) ≤ 16 / (m : ℝ) ^ 2 := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hterm : ∀ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
      ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) ≤
        (4 / (m : ℝ) ^ 2) * (1 / (p.1 : ℝ) ^ 2 + 1 / (p.2 : ℝ) ^ 2) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    rcases hp with ⟨hsum, hp1, hp2⟩
    have hp1_pos : (0 : ℝ) < p.1 := by positivity
    have hp2_pos : (0 : ℝ) < p.2 := by positivity
    have hsplit : m ≤ 2 * p.1 ∨ m ≤ 2 * p.2 := by omega
    rcases hsplit with h1 | h2
    · have h1r : (m : ℝ) ≤ 2 * (p.1 : ℝ) := by exact_mod_cast h1
      have hsq : (1 : ℝ) / (p.1 : ℝ) ^ 2 ≤ 4 / (m : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)
          ≤ (4 / (m : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
        _ ≤ (4 / (m : ℝ) ^ 2) * (1 / (p.1 : ℝ) ^ 2 + 1 / (p.2 : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [show (0 : ℝ) ≤ 1 / (p.1 : ℝ) ^ 2 by positivity]
    · have h2r : (m : ℝ) ≤ 2 * (p.2 : ℝ) := by exact_mod_cast h2
      have hsq : (1 : ℝ) / (p.2 : ℝ) ^ 2 ≤ 4 / (m : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      calc (1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)
          ≤ (1 / (p.1 : ℝ) ^ 2) * (4 / (m : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (4 / (m : ℝ) ^ 2) * (1 / (p.1 : ℝ) ^ 2) := by ring
        _ ≤ (4 / (m : ℝ) ^ 2) * (1 / (p.1 : ℝ) ^ 2 + 1 / (p.2 : ℝ) ^ 2) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [show (0 : ℝ) ≤ 1 / (p.2 : ℝ) ^ 2 by positivity]
  calc ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
        ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)
      ≤ ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
          (4 / (m : ℝ) ^ 2) * (1 / (p.1 : ℝ) ^ 2 + 1 / (p.2 : ℝ) ^ 2) :=
        Finset.sum_le_sum hterm
    _ = (4 / (m : ℝ) ^ 2) *
          ((∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
              (1 : ℝ) / (p.1 : ℝ) ^ 2) +
            ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
              (1 : ℝ) / (p.2 : ℝ) ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ (4 / (m : ℝ) ^ 2) * (2 + 2) := by
        refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (by positivity)
        · have hinj : Set.InjOn Prod.fst
              ((Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) : Set (ℕ × ℕ)) := by
            intro p hp q hq hpq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp hq
            exact Prod.ext hpq (by omega)
          have hsub : ((Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)).image Prod.fst
              ⊆ Finset.Icc 1 m := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
            simp only [Finset.mem_Icc]; omega
          calc ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
                (1 : ℝ) / (p.1 : ℝ) ^ 2
              = ∑ x ∈ ((Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)).image Prod.fst,
                  (1 : ℝ) / (x : ℝ) ^ 2 :=
                (Finset.sum_image (f := fun x : ℕ ↦ (1 : ℝ) / (x : ℝ) ^ 2) hinj).symm
            _ ≤ ∑ x ∈ Finset.Icc 1 m, (1 : ℝ) / (x : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ ≤ 2 := sum_inv_sq_le_two m
        · have hinj : Set.InjOn Prod.snd
              ((Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) : Set (ℕ × ℕ)) := by
            intro p hp q hq hpq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hp hq
            exact Prod.ext (by omega) hpq
          have hsub : ((Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)).image Prod.snd
              ⊆ Finset.Icc 1 m := by
            intro x hx
            rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
            simp only [Finset.mem_Icc]; omega
          calc ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
                (1 : ℝ) / (p.2 : ℝ) ^ 2
              = ∑ x ∈ ((Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2)).image Prod.snd,
                  (1 : ℝ) / (x : ℝ) ^ 2 :=
                (Finset.sum_image (f := fun x : ℕ ↦ (1 : ℝ) / (x : ℝ) ^ 2) hinj).symm
            _ ≤ ∑ x ∈ Finset.Icc 1 m, (1 : ℝ) / (x : ℝ) ^ 2 :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
            _ ≤ 2 := sum_inv_sq_le_two m
    _ = 16 / (m : ℝ) ^ 2 := by ring

private lemma coeff_zero_pow_eq_zero_of_coeff_zero {ζ : PowerSeries ℂ}
    (h0 : PowerSeries.coeff 0 ζ = 0) : ∀ j ≥ 1, PowerSeries.coeff 0 (ζ ^ j) = 0 := by
  intro j hj
  rcases j with _ | j
  · omega
  · rw [pow_succ, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff, h0, mul_zero]

private lemma norm_coeff_pow_le_of_inv_sq {ζ : PowerSeries ℂ} {ε R : ℝ}
    (hε : 0 < ε) (hR : 0 < R) (h0 : PowerSeries.coeff 0 ζ = 0)
    (n : ℕ) (ih : ∀ k, 1 ≤ k → k < n → ‖PowerSeries.coeff k ζ‖ ≤ ε * R ^ k / (k : ℝ) ^ 2) :
    ∀ j, 1 ≤ j → ∀ m, m ≤ n → (j = 1 → m < n) →
      ‖PowerSeries.coeff m (ζ ^ j)‖ ≤
        if m = 0 then 0 else (16 : ℝ) ^ (j - 1) * ε ^ j * R ^ m / (m : ℝ) ^ 2 := by
  intro j
  induction j with
  | zero => intro hj; omega
  | succ j ihj =>
    intro _ m hm hmn
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [coeff_zero_pow_eq_zero_of_coeff_zero h0 (j + 1) (by omega)]
    · simp only [hm0, ↓reduceIte]
      rcases eq_or_ne j 0 with rfl | hj0
      · simpa using ih m (by omega) (hmn rfl)
      · rw [pow_succ, PowerSeries.coeff_mul]
        have hfilt : ∑ p ∈ Finset.antidiagonal m,
              PowerSeries.coeff p.1 (ζ ^ j) * PowerSeries.coeff p.2 ζ =
            ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
              PowerSeries.coeff p.1 (ζ ^ j) * PowerSeries.coeff p.2 ζ := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hpnot ↦ ?_
          simp only [Finset.mem_filter, hp, true_and, not_and_or, not_le] at hpnot
          rcases hpnot with h1 | h2
          · have : p.1 = 0 := by omega
            rw [this, coeff_zero_pow_eq_zero_of_coeff_zero h0 j (by omega), zero_mul]
          · have : p.2 = 0 := by omega
            rw [this, h0, mul_zero]
        rw [hfilt]
        rcases lt_or_ge m 2 with hm1 | hm2
        · have hemp : (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro p hp
            have hsum := Finset.mem_antidiagonal.mp hp
            omega
          rw [hemp, Finset.sum_empty, norm_zero]
          positivity
        · calc ‖∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
                  PowerSeries.coeff p.1 (ζ ^ j) * PowerSeries.coeff p.2 ζ‖
              ≤ ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
                  ‖PowerSeries.coeff p.1 (ζ ^ j) * PowerSeries.coeff p.2 ζ‖ :=
                norm_sum_le _ _
            _ ≤ ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
                  ((16 : ℝ) ^ (j - 1) * ε ^ (j + 1) * R ^ m) *
                    (((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2)) := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
                rcases hp with ⟨hsum, hp1, hp2⟩
                rw [norm_mul]
                have h1 := ihj (by omega) p.1 (by omega) (fun _ ↦ by omega)
                have hp1_ne : p.1 ≠ 0 := by omega
                simp only [hp1_ne, ↓reduceIte] at h1
                have h2 := ih p.2 hp2 (by omega)
                calc ‖PowerSeries.coeff p.1 (ζ ^ j)‖ * ‖PowerSeries.coeff p.2 ζ‖
                    ≤ ((16 : ℝ) ^ (j - 1) * ε ^ j * R ^ p.1 / (p.1 : ℝ) ^ 2) *
                        (ε * R ^ p.2 / (p.2 : ℝ) ^ 2) :=
                      mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
                  _ = ((16 : ℝ) ^ (j - 1) * ε ^ (j + 1) * R ^ (p.1 + p.2)) *
                        ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by
                      rw [pow_add, pow_succ]; ring
                  _ = ((16 : ℝ) ^ (j - 1) * ε ^ (j + 1) * R ^ m) *
                        ((1 / (p.1 : ℝ) ^ 2) * (1 / (p.2 : ℝ) ^ 2)) := by rw [hsum]
            _ = ((16 : ℝ) ^ (j - 1) * ε ^ (j + 1) * R ^ m) *
                  ∑ p ∈ (Finset.antidiagonal m).filter (fun p ↦ 1 ≤ p.1 ∧ 1 ≤ p.2),
                    ((1 : ℝ) / (p.1 : ℝ) ^ 2) * ((1 : ℝ) / (p.2 : ℝ) ^ 2) := by
                rw [← Finset.mul_sum]
            _ ≤ ((16 : ℝ) ^ (j - 1) * ε ^ (j + 1) * R ^ m) * (16 / (m : ℝ) ^ 2) :=
                mul_le_mul_of_nonneg_left (sum_antidiagonal_inv_sq_le m hm2) (by positivity)
            _ = (16 : ℝ) ^ j * ε ^ (j + 1) * R ^ m / (m : ℝ) ^ 2 := by
                have h16 : (16 : ℝ) ^ (j - 1) * 16 = (16 : ℝ) ^ j := by
                  conv_rhs => rw [show j = j - 1 + 1 by omega, pow_succ]
                rw [← mul_div_assoc, show (16 : ℝ) ^ (j - 1) * ε ^ (j + 1) * R ^ m * 16 =
                  ((16 : ℝ) ^ (j - 1) * 16) * ε ^ (j + 1) * R ^ m by ring, h16]

/-- **Cauchy majorant convergence of `Polynomial.smoothBranchSeries`**: over `ℂ`, if
`F(0, 0) = 0` and `(∂_Y F)(0, 0) ≠ 0`, then `smoothBranchSeries F` satisfies a geometric
coefficient bound. -/
theorem hasGeomBound_smoothBranchSeries {F : ℂ[X][Y]}
    (h0 : F.evalEval 0 0 = 0) (h1 : (derivative F).evalEval 0 0 ≠ 0) :
    ∃ R : ℝ, HasGeomBound (smoothBranchSeries F) R := by
  set ζ := smoothBranchSeries F
  have hζ0 : PowerSeries.coeff 0 ζ = 0 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact constantCoeff_smoothBranchSeries F
  have haev : aevalAeval (PowerSeries.X : PowerSeries ℂ) ζ F = 0 :=
    aevalAeval_smoothBranchSeries h0 h1
  have hF10_ne : (F.coeff 1).coeff 0 ≠ 0 := by
    simpa [evalEval, C_0, ← coeff_zero_eq_eval_zero, coeff_derivative] using h1
  set D := F.natDegree
  set N := (Finset.range (D + 1)).sup fun j ↦ (F.coeff j).natDegree
  set B₀ := (Finset.range (D + 1)).sup' (Finset.nonempty_range_add_one) fun j ↦
    (Finset.range (N + 1)).sup' (Finset.nonempty_range_add_one) fun i ↦
      ‖((F.coeff j).coeff i) / ((F.coeff 1).coeff 0)‖
  set B := B₀ + 1
  have hB_pos : 0 < B := by
    have : 0 ≤ B₀ := by
      have h0D : 0 ∈ Finset.range (D + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ D)
      have h0N : 0 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
      exact le_trans (norm_nonneg _) ((Finset.le_sup' (f := fun i ↦
        ‖((F.coeff 0).coeff i) / ((F.coeff 1).coeff 0)‖) h0N).trans
        (Finset.le_sup' (f := fun j ↦ (Finset.range (N + 1)).sup' _ fun i ↦
          ‖((F.coeff j).coeff i) / ((F.coeff 1).coeff 0)‖) h0D))
    linarith
  have hcoeff_bound : ∀ j i, ‖((F.coeff j).coeff i) / ((F.coeff 1).coeff 0)‖ ≤ B := by
    intro j i
    by_cases hj : j ≤ D
    · by_cases hi : i ≤ N
      · have hj' : j ∈ Finset.range (D + 1) := Finset.mem_range.mpr (by omega)
        have hi' : i ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have hle1 := Finset.le_sup' (f := fun i ↦
          ‖((F.coeff j).coeff i) / ((F.coeff 1).coeff 0)‖) hi'
        have hle2 := Finset.le_sup' (f := fun j ↦
          (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one fun i ↦
            ‖((F.coeff j).coeff i) / ((F.coeff 1).coeff 0)‖) hj'
        linarith
      · have hdeg : (F.coeff j).natDegree ≤ N :=
          Finset.le_sup (f := fun k ↦ (F.coeff k).natDegree) (Finset.mem_range.mpr (by omega))
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div, norm_zero]
        exact hB_pos.le
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),
        Polynomial.coeff_zero, zero_div, norm_zero]
      exact hB_pos.le
  set ε : ℝ := 1 / (48 * ((D : ℝ) + 1) * B + 32)
  have hε_pos : 0 < ε := by positivity
  have h16ε : 16 * ε ≤ 1 := by
    dsimp only [ε]
    rw [mul_one_div, div_le_one (by positivity)]
    nlinarith
  have hε_small : (D : ℝ) * B * (16 * ε) ≤ 1 / 3 := by
    dsimp only [ε]
    have hden : 0 < 48 * ((D : ℝ) + 1) * B + 32 := by positivity
    rw [show (D : ℝ) * B * (16 * (1 / (48 * ((D : ℝ) + 1) * B + 32))) =
      (16 * (D : ℝ) * B) / (48 * ((D : ℝ) + 1) * B + 32) by ring]
    rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 3)]
    nlinarith
  set R : ℝ := max 1 (max (3 * B * ((N : ℝ) + 1) ^ 2 / ε)
    (3 * ((D : ℝ) + 1) * ((N : ℝ) + 1) * B * ((N : ℝ) + 1) ^ 2))
  have hR_ge1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := lt_of_lt_of_le one_pos hR_ge1
  have hR_j0 : 3 * B * ((N : ℝ) + 1) ^ 2 / ε ≤ R :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hR_cross : 3 * ((D : ℝ) + 1) * ((N : ℝ) + 1) * B * ((N : ℝ) + 1) ^ 2 ≤ R :=
    (le_max_right _ _).trans (le_max_right _ _)
  -- Main strong induction: `‖coeff n ζ‖ ≤ ε * R ^ n / n ^ 2` for all `n ≥ 1`.
  have hind : ∀ n : ℕ, 1 ≤ n → ‖PowerSeries.coeff n ζ‖ ≤ ε * R ^ n / (n : ℝ) ^ 2 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro hn
      have h0eq := congrArg (PowerSeries.coeff n) haev
      rw [map_zero, aevalAeval_eq_eval₂, eval₂_eq_sum_range, map_sum] at h0eq
      -- Rewrite each summand using `coeff_mul` and `coeff_aeval_X_eq`
      have hsum_eq : ∑ j ∈ Finset.range (D + 1),
            PowerSeries.coeff n (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j) = 0 :=
        h0eq
      -- Extract the `(j = 1, i = 0)` term: `(F.coeff 1).coeff 0 * coeff n ζ`
      have h1mem : 1 ∈ Finset.range (D + 1) := by
        rw [Finset.mem_range]
        by_contra hlt
        have hD0 : D = 0 := by omega
        have hF1 : F.coeff 1 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        exact hF10_ne (by simp [hF1])
      have hterm1 : PowerSeries.coeff n
            (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff 1) * ζ ^ 1) =
          (F.coeff 1).coeff 0 * PowerSeries.coeff n ζ +
            ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
              (F.coeff 1).coeff p.1 * PowerSeries.coeff p.2 ζ := by
        rw [pow_one, PowerSeries.coeff_mul, ← Finset.add_sum_erase _ _
          (Finset.mem_antidiagonal (a := (0, n)).mpr (zero_add n))]
        simp_rw [coeff_aeval_X_eq]
      rw [← Finset.add_sum_erase _ _ h1mem, hterm1, add_assoc] at hsum_eq
      have hcoeff_eq : PowerSeries.coeff n ζ =
          -(∑ p ∈ (Finset.antidiagonal n).erase (0, n),
              ((F.coeff 1).coeff p.1 / (F.coeff 1).coeff 0) * PowerSeries.coeff p.2 ζ +
            ∑ j ∈ (Finset.range (D + 1)).erase 1,
              PowerSeries.coeff n (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j) /
                (F.coeff 1).coeff 0) := by
        have h1' : (F.coeff 1).coeff 0 * PowerSeries.coeff n ζ =
            -(∑ p ∈ (Finset.antidiagonal n).erase (0, n),
                (F.coeff 1).coeff p.1 * PowerSeries.coeff p.2 ζ +
              ∑ j ∈ (Finset.range (D + 1)).erase 1,
                PowerSeries.coeff n
                  (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j)) :=
          eq_neg_of_add_eq_zero_left hsum_eq
        apply mul_left_cancel₀ hF10_ne
        rw [h1']
        rw [mul_neg, mul_add, Finset.mul_sum, Finset.mul_sum]
        congr 1
        congr 1
        · refine Finset.sum_congr rfl fun p _ ↦ ?_
          field_simp [hF10_ne]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          field_simp [hF10_ne]
      -- Split `(range (D + 1)).erase 1` into `j = 0` and `j ≥ 2`
      have h0mem : 0 ∈ (Finset.range (D + 1)).erase 1 := by
        rw [Finset.mem_erase, Finset.mem_range]; omega
      rw [hcoeff_eq, norm_neg]
      have hpow_bd := norm_coeff_pow_le_of_inv_sq hε_pos hR_pos hζ0 n (fun k hk hkn ↦ ih k hkn hk)
      -- Bound part A: `j = 0` term
      have hpartA : ‖PowerSeries.coeff n
            (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff 0) * ζ ^ 0) /
              (F.coeff 1).coeff 0‖ ≤ (1 / 3) * (ε * R ^ n / (n : ℝ) ^ 2) := by
        rw [pow_zero, mul_one, coeff_aeval_X_eq]
        by_cases hnN : n ≤ N
        · have h1leR : R ^ 1 ≤ R ^ n := pow_le_pow_right₀ hR_ge1 hn
          have hnsq : (n : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 := by
            have : (n : ℝ) ≤ (N : ℝ) + 1 := by exact_mod_cast (by omega : n ≤ N + 1)
            nlinarith
          have hB_le : B ≤ (1 / 3) * (ε * R / ((N : ℝ) + 1) ^ 2) := by
            have h1' : 3 * B * ((N : ℝ) + 1) ^ 2 ≤ ε * R := by
              rwa [div_le_iff₀ hε_pos, mul_comm R ε] at hR_j0
            have h3 : (0 : ℝ) < 3 * ((N : ℝ) + 1) ^ 2 := by positivity
            rw [show (1 / 3 : ℝ) * (ε * R / ((N : ℝ) + 1) ^ 2) =
              (ε * R) / (3 * ((N : ℝ) + 1) ^ 2) by field_simp]
            rw [le_div_iff₀ h3]
            linarith
          calc ‖(F.coeff 0).coeff n / (F.coeff 1).coeff 0‖
              ≤ B := hcoeff_bound 0 n
            _ ≤ (1 / 3) * (ε * R / ((N : ℝ) + 1) ^ 2) := hB_le
            _ ≤ (1 / 3) * (ε * R ^ n / (n : ℝ) ^ 2) := by
                refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                rw [div_le_div_iff₀ (by positivity) (by positivity)]
                have hR1 : R ≤ R ^ n := by simpa using h1leR
                calc ε * R * (n : ℝ) ^ 2
                    ≤ ε * R * ((N : ℝ) + 1) ^ 2 :=
                      mul_le_mul_of_nonneg_left hnsq (by positivity)
                  _ ≤ ε * R ^ n * ((N : ℝ) + 1) ^ 2 :=
                      mul_le_mul_of_nonneg_right
                        (mul_le_mul_of_nonneg_left hR1 hε_pos.le) (by positivity)
        · have hdeg0 : (F.coeff 0).natDegree ≤ N :=
            Finset.le_sup (f := fun k ↦ (F.coeff k).natDegree)
              (Finset.mem_range.mpr (Nat.zero_lt_succ D))
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div, norm_zero]
          positivity
      -- Helper for a single `(j ≥ 1, i ≥ 1)` term with `i + m = n`, `i ≤ N`, `m ≥ 1`
      have hcross_term : ∀ j, 1 ≤ j → ∀ p ∈ Finset.antidiagonal n, 1 ≤ p.1 →
          ‖((F.coeff j).coeff p.1 / (F.coeff 1).coeff 0) * PowerSeries.coeff p.2 (ζ ^ j)‖ ≤
            if p.1 ≤ N then B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R else 0 := by
        intro j hj p hp hp1
        have hsum := Finset.mem_antidiagonal.mp hp
        by_cases hp1N : p.1 ≤ N
        · simp only [hp1N, ↓reduceIte]
          rcases eq_or_ne p.2 0 with hp20 | hp20
          · rw [hp20, coeff_zero_pow_eq_zero_of_coeff_zero hζ0 j hj, mul_zero, norm_zero]
            positivity
          · rw [norm_mul]
            have hbd := hpow_bd j hj p.2 (by omega) (fun _ ↦ by omega)
            simp only [hp20, ↓reduceIte] at hbd
            have h16eps : (16 : ℝ) ^ (j - 1) * ε ^ j ≤ ε := by
              have : (16 : ℝ) ^ (j - 1) * ε ^ j = ε * (16 * ε) ^ (j - 1) := by
                rw [mul_pow, ← mul_assoc, mul_comm ε, mul_assoc, ← pow_succ']
                congr 2; omega
              rw [this]
              exact mul_le_of_le_one_right hε_pos.le (pow_le_one₀ (by positivity) h16ε)
            have hRpow : R ^ p.2 ≤ R ^ n / R := by
              rw [le_div_iff₀ hR_pos, ← pow_succ]
              exact pow_le_pow_right₀ hR_ge1 (by omega)
            have hnsq : (n : ℝ) ≤ ((N : ℝ) + 1) * (p.2 : ℝ) := by
              have hp2ge : (1 : ℝ) ≤ (p.2 : ℝ) := by exact_mod_cast (by omega : 1 ≤ p.2)
              have hp1le : (p.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hp1N
              have hnr : (n : ℝ) = (p.1 : ℝ) + (p.2 : ℝ) := by exact_mod_cast hsum.symm
              nlinarith
            have hinv : 1 / (p.2 : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2 := by
              rw [div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith
            calc ‖(F.coeff j).coeff p.1 / (F.coeff 1).coeff 0‖ * ‖PowerSeries.coeff p.2 (ζ ^ j)‖
                ≤ B * ((16 : ℝ) ^ (j - 1) * ε ^ j * R ^ p.2 / (p.2 : ℝ) ^ 2) :=
                  mul_le_mul (hcoeff_bound j p.1) hbd (norm_nonneg _) hB_pos.le
              _ = B * ((16 : ℝ) ^ (j - 1) * ε ^ j) * R ^ p.2 * (1 / (p.2 : ℝ) ^ 2) := by ring
              _ ≤ B * ε * (R ^ n / R) * (((N : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) := by
                  have h1' : B * ((16 : ℝ) ^ (j - 1) * ε ^ j) ≤ B * ε :=
                    mul_le_mul_of_nonneg_left h16eps hB_pos.le
                  have h2' : B * ((16 : ℝ) ^ (j - 1) * ε ^ j) * R ^ p.2 ≤ B * ε * (R ^ n / R) :=
                    mul_le_mul h1' hRpow (by positivity) (by positivity)
                  exact mul_le_mul h2' hinv (by positivity) (by positivity)
              _ = B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R := by ring
        · simp only [hp1N, ↓reduceIte]
          by_cases hjD : j ≤ D
          · have hdegj : (F.coeff j).natDegree ≤ N :=
              Finset.le_sup (f := fun k ↦ (F.coeff k).natDegree)
                (Finset.mem_range.mpr (by omega))
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), zero_div, zero_mul, norm_zero]
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : F.natDegree < j),
              Polynomial.coeff_zero, zero_div, zero_mul, norm_zero]
      -- Sum of `i ≥ 1` terms for any fixed `j ≥ 1`
      have hcross_sum : ∀ j, 1 ≤ j →
          ∑ p ∈ (Finset.antidiagonal n).erase (0, n),
            ‖((F.coeff j).coeff p.1 / (F.coeff 1).coeff 0) * PowerSeries.coeff p.2 (ζ ^ j)‖ ≤
            ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R) := by
        intro j hj
        have hle := Finset.sum_le_sum fun p hp ↦
          hcross_term j hj p (Finset.mem_of_mem_erase hp) (by
            have hne := (Finset.mem_erase.mp hp).1
            have hsum := Finset.mem_antidiagonal.mp (Finset.mem_of_mem_erase hp)
            by_contra hp1
            have hp10 : p.1 = 0 := by omega
            have hp2n : p.2 = n := by omega
            exact hne (Prod.ext (x := p) (y := (0, n)) hp10 hp2n))
        refine hle.trans ?_
        rw [← Finset.sum_filter]
        rw [Finset.sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have hcard : (((Finset.antidiagonal n).erase (0, n)).filter (fun p ↦ p.1 ≤ N)).card ≤
            N + 1 := by
          have hinj : Set.InjOn Prod.fst
              ((((Finset.antidiagonal n).erase (0, n)).filter
                (fun p ↦ p.1 ≤ N)) : Set (ℕ × ℕ)) := by
            intro p hp q hq hpq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_erase,
              Finset.mem_antidiagonal] at hp hq
            exact Prod.ext hpq (by omega)
          calc (((Finset.antidiagonal n).erase (0, n)).filter (fun p ↦ p.1 ≤ N)).card
              = ((((Finset.antidiagonal n).erase (0, n)).filter (fun p ↦ p.1 ≤ N)).image
                  Prod.fst).card := (Finset.card_image_of_injOn hinj).symm
            _ ≤ (Finset.range (N + 1)).card := by
                refine Finset.card_le_card fun x hx ↦ ?_
                rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
                simp only [Finset.mem_filter] at hp
                exact Finset.mem_range.mpr (by omega)
            _ = N + 1 := Finset.card_range (N + 1)
        exact_mod_cast hcard
      -- Bound `(i = 0, j ≥ 2)` term
      have hi0_term : ∀ j, 2 ≤ j →
          ‖((F.coeff j).coeff 0 / (F.coeff 1).coeff 0) * PowerSeries.coeff n (ζ ^ j)‖ ≤
            B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2) := by
        intro j hj
        rw [norm_mul]
        have hbd := hpow_bd j (by omega) n le_rfl (fun h ↦ by omega)
        have hn0 : n ≠ 0 := by omega
        simp only [hn0, ↓reduceIte] at hbd
        have h16eps : (16 : ℝ) ^ (j - 1) * ε ^ j ≤ (16 * ε) * ε := by
          obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
          have : (16 : ℝ) ^ (2 + k - 1) * ε ^ (2 + k) = (16 * ε) * ε * (16 * ε) ^ k := by
            rw [show 2 + k - 1 = k + 1 by omega, mul_pow, pow_add, pow_succ]
            ring
          rw [this]
          exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h16ε)
        calc ‖(F.coeff j).coeff 0 / (F.coeff 1).coeff 0‖ * ‖PowerSeries.coeff n (ζ ^ j)‖
            ≤ B * ((16 : ℝ) ^ (j - 1) * ε ^ j * R ^ n / (n : ℝ) ^ 2) :=
              mul_le_mul (hcoeff_bound j 0) hbd (norm_nonneg _) hB_pos.le
          _ ≤ B * ((16 * ε) * ε * R ^ n / (n : ℝ) ^ 2) := by
              refine mul_le_mul_of_nonneg_left ?_ hB_pos.le
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_right h16eps (by positivity)) (by positivity)
          _ = B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2) := by ring
      -- Combine everything!
      rw [← Finset.add_sum_erase _ _ h0mem]
      set S2 := ((Finset.range (D + 1)).erase 1).erase 0
      have hS2_ge2 : ∀ j ∈ S2, 2 ≤ j := by
        intro j hj
        simp only [S2, Finset.mem_erase, Finset.mem_range] at hj
        omega
      have hS2_card : S2.card ≤ D := by
        have hsub : S2 ⊆ (Finset.range (D + 1)).erase 0 :=
          Finset.erase_subset_erase 0 (Finset.erase_subset 1 _)
        calc S2.card ≤ ((Finset.range (D + 1)).erase 0).card := Finset.card_le_card hsub
          _ = D := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.zero_lt_succ D)),
                Finset.card_range]
              omega
      have hS2_split : ∀ j ∈ S2,
          ‖PowerSeries.coeff n (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j) /
              (F.coeff 1).coeff 0‖ ≤
            B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2) +
              ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R) := by
        intro j hj
        rw [PowerSeries.coeff_mul, div_eq_mul_inv, Finset.sum_mul]; simp_rw [← div_eq_mul_inv]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_antidiagonal (a := (0, n)).mpr (zero_add n))]
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [coeff_aeval_X_eq, mul_div_right_comm]
          exact hi0_term j (hS2_ge2 j hj)
        · refine (norm_sum_le _ _).trans ?_
          have heq : ∀ p ∈ (Finset.antidiagonal n).erase (0, n),
              ‖PowerSeries.coeff p.1 (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j)) *
                  PowerSeries.coeff p.2 (ζ ^ j) / (F.coeff 1).coeff 0‖ =
                ‖((F.coeff j).coeff p.1 / (F.coeff 1).coeff 0) * PowerSeries.coeff p.2 (ζ ^ j)‖ :=
            fun p _ ↦ by rw [coeff_aeval_X_eq, mul_div_right_comm]
          rw [Finset.sum_congr rfl heq]
          exact hcross_sum j (by have := hS2_ge2 j hj; omega)
      have hnorm1 : ‖∑ p ∈ (Finset.antidiagonal n).erase (0, n),
            ((F.coeff 1).coeff p.1 / (F.coeff 1).coeff 0) * PowerSeries.coeff p.2 ζ‖ ≤
          ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R) := by
        refine (norm_sum_le _ _).trans ?_
        simpa only [pow_one] using hcross_sum 1 le_rfl
      have hnormS2 : ‖∑ j ∈ S2,
            PowerSeries.coeff n (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j) /
              (F.coeff 1).coeff 0‖ ≤
          (D : ℝ) * (B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2)) +
            (D : ℝ) * (((N : ℝ) + 1) *
              (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R)) := by
        calc ‖∑ j ∈ S2, _‖
            ≤ ∑ j ∈ S2, ‖PowerSeries.coeff n
                (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j) /
                  (F.coeff 1).coeff 0‖ := norm_sum_le _ _
          _ ≤ ∑ _j ∈ S2, (B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2) +
                ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R)) :=
              Finset.sum_le_sum hS2_split
          _ = (S2.card : ℝ) * (B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2) +
                ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (D : ℝ) * (B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2) +
                ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hS2_card) (by positivity)
          _ = _ := by ring
      have hcross_tot : ((D : ℝ) + 1) *
            (((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R)) ≤
          (1 / 3) * (ε * R ^ n / (n : ℝ) ^ 2) := by
        have h1' : ((D : ℝ) + 1) * ((N : ℝ) + 1) * B * ((N : ℝ) + 1) ^ 2 / R ≤ 1 / 3 := by
          rw [div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 3)]
          linarith
        calc ((D : ℝ) + 1) *
              (((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * (ε * R ^ n / (n : ℝ) ^ 2) / R))
            = (((D : ℝ) + 1) * ((N : ℝ) + 1) * B * ((N : ℝ) + 1) ^ 2 / R) *
                (ε * R ^ n / (n : ℝ) ^ 2) := by ring
          _ ≤ (1 / 3) * (ε * R ^ n / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right h1' (by positivity)
      have hS2_part1 : (D : ℝ) * (B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2)) ≤
          (1 / 3) * (ε * R ^ n / (n : ℝ) ^ 2) := by
        calc (D : ℝ) * (B * (16 * ε) * (ε * R ^ n / (n : ℝ) ^ 2))
            = ((D : ℝ) * B * (16 * ε)) * (ε * R ^ n / (n : ℝ) ^ 2) := by ring
          _ ≤ (1 / 3) * (ε * R ^ n / (n : ℝ) ^ 2) :=
              mul_le_mul_of_nonneg_right hε_small (by positivity)
      set T : ℝ := ε * R ^ n / (n : ℝ) ^ 2
      set Xc : ℝ := ((N : ℝ) + 1) * (B * ((N : ℝ) + 1) ^ 2 * T / R)
      set Xs : ℝ := B * (16 * ε) * T
      have htri : ‖(∑ p ∈ (Finset.antidiagonal n).erase (0, n),
              ((F.coeff 1).coeff p.1 / (F.coeff 1).coeff 0) * PowerSeries.coeff p.2 ζ) +
            (PowerSeries.coeff n
              (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff 0) * ζ ^ 0) / (F.coeff 1).coeff 0 +
              ∑ j ∈ S2, PowerSeries.coeff n
                (aeval (PowerSeries.X : PowerSeries ℂ) (F.coeff j) * ζ ^ j) /
                  (F.coeff 1).coeff 0)‖ ≤ Xc + ((1 / 3) * T + ((D : ℝ) * Xs + (D : ℝ) * Xc)) :=
        ((norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))).trans
          (add_le_add hnorm1 (add_le_add hpartA hnormS2))
      have hrearr : Xc + ((1 / 3) * T + ((D : ℝ) * Xs + (D : ℝ) * Xc)) =
          (1 / 3) * T + (D : ℝ) * Xs + ((D : ℝ) + 1) * Xc := by ring
      linarith
  refine ⟨R, hR_pos, ε, hε_pos.le, fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [hζ0, norm_zero]; positivity
  · refine (hind (n + 1) (Nat.succ_pos n)).trans ?_
    exact div_le_self (by positivity) (by
      have : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n
      nlinarith)

end GeomBoundSeries

end PaperLib.FieldTheory.Galois
