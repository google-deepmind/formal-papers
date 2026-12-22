module

public import PaperLib.Probability.CentralLimitTheorem.ProfileEdgeworth.LaplaceHermite
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Kabluchko--Marynych--Sulzbach Saddle-Point and Edgeworth Polynomials

This module develops the Kabluchko--Marynych--Sulzbach (2017) saddle-point jet polynomials,
Edgeworth polynomials, and complex Taylor jet identities underlying local Edgeworth expansions for
lattice random profiles:

1. **KMS saddle-point and Edgeworth polynomials**: definitions of `ProbabilityTheory.kmsJetPoly`,
   `ProbabilityTheory.kmsEdgeworthPoly`, and `ProbabilityTheory.cubicTaylorRemainder`.
2. **Weighted degree bounds and exact `3 j` leading coefficients**: `(1, 3)`-weighted degree
   preservation on `ℝ[Z][W]`, zero-order normalization `P_0 = G_0 = 1`, and exact `3 j` degree and
   leading-coefficient formulas under nonvanishing third cumulant derivative.
3. **Gaussian Fourier transform and complex `j`-jet generating identity**: full-line Gaussian
   Fourier transform turning `kmsJetPoly` into `kmsEdgeworthPoly`, holomorphicity of the integral
   cubic Taylor remainder, reality of derivatives along real intervals, and the complex `j`-jet
   identity at `w = 0` under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.kmsJetPoly`, `ProbabilityTheory.kmsEdgeworthPoly`,
  `ProbabilityTheory.cubicTaylorRemainder`: KMS saddle-point polynomials, Edgeworth polynomials,
  and integral cubic Taylor remainder.
* `ProbabilityTheory.natDegree_kmsJetPoly_le`, `ProbabilityTheory.natDegree_kmsEdgeworthPoly_le`,
  `ProbabilityTheory.kmsJetPoly_zero`, `ProbabilityTheory.kmsEdgeworthPoly_zero`,
  `ProbabilityTheory.leadingCoeff_kmsJetPoly`, `ProbabilityTheory.leadingCoeff_kmsEdgeworthPoly`:
  degree bounds, zero-order normalization, and exact `3 j` degree and leading coefficients.
* `ProbabilityTheory.gaussian_fourier_kmsJetPoly`,
  `ProbabilityTheory.sub_taylor2_eq_cube_mul_cubicTaylorRemainder`,
  `ProbabilityTheory.differentiableOn_cubicTaylorRemainder`,
  `ProbabilityTheory.iteratedDeriv_im_eq_zero_of_real_on`,
  `ProbabilityTheory.iteratedDeriv_mul_cexp_cubicTaylorRemainder_eq_kmsJetPoly`: Gaussian Fourier
  transform, cubic Taylor remainder regularity, and complex `j`-jet generating theorem.

## References

* Emmanuel Kammerer, *Depth profile of depth-weighted trees with bounded weights*,
  arXiv:2607.05366 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Topology ENNReal BigOperators
open Filter MeasureTheory Set

namespace ProbabilityTheory

/-! ### Kabluchko--Marynych--Sulzbach Saddle-Point and Edgeworth Polynomials -/

/-- $j$-th Kabluchko--Marynych--Sulzbach saddle-point jet polynomial $P_j(Z; \beta)$. -/
noncomputable def kmsJetPoly (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) : Polynomial ℝ :=
  let σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  let α : ℕ → ℝ := fun k ↦
    (iteratedDeriv k W_inf (β : ℂ) / ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k * W_inf (β : ℂ))).re
  let γ : ℕ → ℝ := fun k ↦
    (iteratedDeriv (k + 3) φ (β : ℂ)).re / ((Nat.factorial (k + 3) : ℝ) * σ ^ (k + 3))
  let ZW : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X * Polynomial.X
  let A : Polynomial (Polynomial ℝ) :=
    ∑ k ∈ Finset.range (j + 1), Polynomial.C (Polynomial.C (α k)) * ZW ^ k
  let B : Polynomial (Polynomial ℝ) :=
    ∑ k ∈ Finset.range j, Polynomial.C (Polynomial.C (γ k)) * ZW ^ k
  let E : Polynomial (Polynomial ℝ) :=
    ∑ m ∈ Finset.range (j + 1), Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) *
      (Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * B) ^ m
  (A * E).coeff j

theorem kmsJetPoly_def (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) :
    kmsJetPoly φ W_inf β j =
      (let σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
      let α : ℕ → ℝ := fun k ↦
        (iteratedDeriv k W_inf (β : ℂ) /
          ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k * W_inf (β : ℂ))).re
      let γ : ℕ → ℝ := fun k ↦
        (iteratedDeriv (k + 3) φ (β : ℂ)).re / ((Nat.factorial (k + 3) : ℝ) * σ ^ (k + 3))
      let ZW : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X * Polynomial.X
      let A : Polynomial (Polynomial ℝ) :=
        ∑ k ∈ Finset.range (j + 1), Polynomial.C (Polynomial.C (α k)) * ZW ^ k
      let B : Polynomial (Polynomial ℝ) :=
        ∑ k ∈ Finset.range j, Polynomial.C (Polynomial.C (γ k)) * ZW ^ k
      let E : Polynomial (Polynomial ℝ) :=
        ∑ m ∈ Finset.range (j + 1), Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) *
          (Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * B) ^ m
      (A * E).coeff j) :=
  kmsJetPoly.eq_1 φ W_inf β j

/-- $j$-th Kabluchko--Marynych--Sulzbach Edgeworth polynomial $G_j(X; \beta)$. -/
noncomputable def kmsEdgeworthPoly (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) : Polynomial ℝ :=
  ∑ m ∈ Finset.range (3 * j + 1),
    Polynomial.C ((kmsJetPoly φ W_inf β j).coeff m) *
      (Polynomial.hermite m).map (Int.castRingHom ℝ)

theorem kmsEdgeworthPoly_def (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) :
    kmsEdgeworthPoly φ W_inf β j =
      ∑ m ∈ Finset.range (3 * j + 1),
        Polynomial.C ((kmsJetPoly φ W_inf β j).coeff m) *
          (Polynomial.hermite m).map (Int.castRingHom ℝ) :=
  kmsEdgeworthPoly.eq_1 φ W_inf β j

/-- Integral cubic Taylor remainder $h_\beta(u) = \int_0^1 \frac{(1 - \theta)^2}{2}
\varphi'''(\beta + \theta u) \, d\theta$. -/
noncomputable def cubicTaylorRemainder (φ : ℂ → ℂ) (β : ℝ) (u : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..1, (((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * u)

theorem cubicTaylorRemainder_def (φ : ℂ → ℂ) (β : ℝ) (u : ℂ) :
    cubicTaylorRemainder φ β u =
      ∫ θ in (0 : ℝ)..1,
        (((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * u) :=
  cubicTaylorRemainder.eq_1 φ β u

/-- Evaluation of `cubicTaylorRemainder` at `0`: $h_\beta(0) = \varphi'''(\beta) / 6$. -/
@[simp]
theorem cubicTaylorRemainder_zero (φ : ℂ → ℂ) (β : ℝ) :
    cubicTaylorRemainder φ β 0 = iteratedDeriv 3 φ (β : ℂ) / 6 := by
  rw [cubicTaylorRemainder_def]
  simp only [mul_zero, add_zero, intervalIntegral.integral_mul_const]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ -(((1 : ℂ) - (t : ℂ)) ^ 3 / 6))
        ((((1 - θ) ^ 2 / 2 : ℝ) : ℂ)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ ↦ (1 : ℂ) - (t : ℂ)) (-1 : ℂ) θ := by
      simpa using HasDerivAt.const_sub (1 : ℂ) (Complex.ofRealCLM.hasDerivAt (x := θ))
    refine (((h1.fun_pow 3).div_const (6 : ℂ)).fun_neg).congr_deriv ?_
    push_cast; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  push_cast; ring

/-! #### Weighted Degree Bounds and Leading Coefficients -/

private def IsWeightedDeg13 (F : Polynomial (Polynomial ℝ)) : Prop :=
  ∀ n : ℕ, (F.coeff n).natDegree ≤ 3 * n

private lemma isWeightedDeg13_C (p : Polynomial ℝ) (hp : p.natDegree = 0) :
    IsWeightedDeg13 (Polynomial.C p) := fun n ↦ by
  rw [Polynomial.coeff_C]; split_ifs with h
  · subst h; omega
  · simp

private lemma isWeightedDeg13_C_mul_X_pow {p : Polynomial ℝ} {k : ℕ}
    (hp : p.natDegree ≤ 3 * k) : IsWeightedDeg13 (Polynomial.C p * Polynomial.X ^ k) :=
  fun n ↦ by
    rw [Polynomial.coeff_C_mul_X_pow]; split_ifs with h
    · subst h; exact hp
    · simp

private lemma isWeightedDeg13_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℝ))
    (hf : ∀ i ∈ s, IsWeightedDeg13 (f i)) : IsWeightedDeg13 (∑ i ∈ s, f i) := fun n ↦ by
  rw [Polynomial.finsetSum_coeff]
  exact Polynomial.natDegree_sum_le_of_forall_le s _ fun i hi ↦ hf i hi n

private lemma isWeightedDeg13_mul {F H : Polynomial (Polynomial ℝ)}
    (hF : IsWeightedDeg13 F) (hH : IsWeightedDeg13 H) : IsWeightedDeg13 (F * H) := fun n ↦ by
  rw [Polynomial.coeff_mul]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  exact Polynomial.natDegree_mul_le.trans (by have := hF p.1; have := hH p.2; omega)

private lemma isWeightedDeg13_pow {F : Polynomial (Polynomial ℝ)}
    (hF : IsWeightedDeg13 F) (m : ℕ) : IsWeightedDeg13 (F ^ m) := by
  induction m with
  | zero => simpa using isWeightedDeg13_C 1 Polynomial.natDegree_one
  | succ m ih => rw [pow_succ]; exact isWeightedDeg13_mul ih hF

private noncomputable def diagCoeff13 (F : Polynomial (Polynomial ℝ)) (n : ℕ) : ℝ :=
  (F.coeff n).coeff (3 * n)

private lemma diagCoeff13_C_mul_X_pow (p : Polynomial ℝ) (k n : ℕ) :
    diagCoeff13 (Polynomial.C p * Polynomial.X ^ k) n = if n = k then p.coeff (3 * k) else 0 := by
  rw [diagCoeff13, Polynomial.coeff_C_mul_X_pow]; split_ifs with h
  · subst h; rfl
  · exact Polynomial.coeff_zero _

private lemma diagCoeff13_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial (Polynomial ℝ))
    (n : ℕ) : diagCoeff13 (∑ i ∈ s, f i) n = ∑ i ∈ s, diagCoeff13 (f i) n := by
  simp [diagCoeff13]

private lemma coeff_mul_add_natDegree_le {p q : Polynomial ℝ} {a b : ℕ}
    (hp : p.natDegree ≤ a) (hq : q.natDegree ≤ b) :
    (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (a, b)]
  · intro x hx hne
    have hsum : x.1 + x.2 = a + b := Finset.mem_antidiagonal.mp hx
    rcases lt_trichotomy x.1 a with hlt | rfl | hgt
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
    · exact (hne (Prod.ext rfl (by omega))).elim
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hgt), zero_mul]
  · simp

private lemma diagCoeff13_mul {F H : Polynomial (Polynomial ℝ)}
    (hF : IsWeightedDeg13 F) (hH : IsWeightedDeg13 H) (n : ℕ) :
    diagCoeff13 (F * H) n =
      ∑ p ∈ Finset.antidiagonal n, diagCoeff13 F p.1 * diagCoeff13 H p.2 := by
  dsimp only [diagCoeff13]; rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
  rw [show 3 * n = 3 * p.1 + 3 * p.2 by omega]
  exact coeff_mul_add_natDegree_le (hF p.1) (hH p.2)

private lemma isWeightedDeg13_A (α : ℕ → ℝ) (j : ℕ) :
    IsWeightedDeg13 (∑ k ∈ Finset.range j,
      Polynomial.C (Polynomial.C (α k)) * (Polynomial.C Polynomial.X * Polynomial.X) ^ k) :=
  isWeightedDeg13_sum _ _ fun k _ ↦ by
    rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]
    exact isWeightedDeg13_C_mul_X_pow
      ((Polynomial.natDegree_C_mul_le _ _).trans
        ((Polynomial.natDegree_X_pow_le k).trans (by omega)))

private lemma isWeightedDeg13_Z3W :
    IsWeightedDeg13 (Polynomial.C (Polynomial.X ^ 3 : Polynomial ℝ) * Polynomial.X) := by
  simpa only [pow_one] using isWeightedDeg13_C_mul_X_pow (p := Polynomial.X ^ 3) (k := 1) (by simp)

private lemma isWeightedDeg13_Z3W_mul_B (γ : ℕ → ℝ) (j : ℕ) :
    IsWeightedDeg13 (Polynomial.C (Polynomial.X ^ 3 : Polynomial ℝ) * Polynomial.X *
      ∑ k ∈ Finset.range j,
        Polynomial.C (Polynomial.C (γ k)) * (Polynomial.C Polynomial.X * Polynomial.X) ^ k) :=
  isWeightedDeg13_mul isWeightedDeg13_Z3W (isWeightedDeg13_A γ j)

private lemma isWeightedDeg13_E (γ : ℕ → ℝ) (j : ℕ) :
    IsWeightedDeg13 (∑ m ∈ Finset.range (j + 1),
      Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) *
        (Polynomial.C (Polynomial.X ^ 3 : Polynomial ℝ) * Polynomial.X *
          ∑ k ∈ Finset.range j, Polynomial.C (Polynomial.C (γ k)) *
            (Polynomial.C Polynomial.X * Polynomial.X) ^ k) ^ m) :=
  isWeightedDeg13_sum _ _ fun m _ ↦
    isWeightedDeg13_mul (isWeightedDeg13_C _ (Polynomial.natDegree_C _))
      (isWeightedDeg13_pow (isWeightedDeg13_Z3W_mul_B γ j) m)

private lemma diagCoeff13_pow_eq_ite {C : Polynomial (Polynomial ℝ)}
    (hC_deg : IsWeightedDeg13 C) {γ₀ : ℝ}
    (hC1 : ∀ s : ℕ, diagCoeff13 C s = if s = 1 then γ₀ else 0) (m n : ℕ) :
    diagCoeff13 (C ^ m) n = if n = m then γ₀ ^ m else 0 := by
  induction m generalizing n with
  | zero => rcases n with _ | n <;> simp [diagCoeff13, Polynomial.coeff_one]
  | succ m ih =>
    rw [pow_succ, diagCoeff13_mul (isWeightedDeg13_pow hC_deg m) hC_deg]
    have hdiag : ∀ p ∈ Finset.antidiagonal n,
        diagCoeff13 (C ^ m) p.1 * diagCoeff13 C p.2 =
          if p = (m, 1) then γ₀ ^ (m + 1) else 0 := fun ⟨a, b⟩ _ ↦ by
      rw [ih a, hC1 b]
      by_cases ha : a = m <;> by_cases hb : b = 1 <;> simp [ha, hb, pow_succ]
    rw [Finset.sum_congr rfl hdiag]
    by_cases hn : n = m + 1
    · subst hn; rw [Finset.sum_eq_single (m, 1)]
      · simp
      · intro p _ hp; simp [hp]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [hn]
      · intro p hp
        have hsum : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
        simp [show p ≠ (m, 1) from fun h ↦ hn (by rw [h] at hsum; exact hsum.symm)]

private lemma diagCoeff13_pow_Z3W_mul_B (γ : ℕ → ℝ) (j m n : ℕ) :
    diagCoeff13 ((Polynomial.C (Polynomial.X ^ 3 : Polynomial ℝ) * Polynomial.X *
        ∑ k ∈ Finset.range j,
          Polynomial.C (Polynomial.C (γ k)) * (Polynomial.C Polynomial.X * Polynomial.X) ^ k) ^ m)
      n = if n = m then (if 0 < j then γ 0 else 0) ^ m else 0 := by
  refine diagCoeff13_pow_eq_ite (isWeightedDeg13_Z3W_mul_B γ j) (fun s ↦ ?_) m n
  rw [Finset.mul_sum, diagCoeff13_sum]
  have hterm : ∀ k : ℕ, diagCoeff13 (Polynomial.C (Polynomial.X ^ 3 : Polynomial ℝ) * Polynomial.X *
      (Polynomial.C (Polynomial.C (γ k)) * (Polynomial.C Polynomial.X * Polynomial.X) ^ k)) s =
      if k = 0 ∧ s = 1 then γ 0 else 0 := fun k ↦ by
    rw [show Polynomial.C (Polynomial.X ^ 3 : Polynomial ℝ) * Polynomial.X *
        (Polynomial.C (Polynomial.C (γ k)) * (Polynomial.C Polynomial.X * Polynomial.X) ^ k) =
        Polynomial.C (Polynomial.C (γ k) * Polynomial.X ^ (k + 3)) * Polynomial.X ^ (k + 1) by
      rw [mul_pow, ← map_pow, show (Polynomial.X : Polynomial (Polynomial ℝ)) ^ (k + 1) =
        Polynomial.X * Polynomial.X ^ k by ring]; simp only [map_mul, map_pow]; ring]
    rw [diagCoeff13_C_mul_X_pow]
    rcases eq_or_ne s (k + 1) with rfl | hsk
    · rcases k with _ | k
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · have hlt :
            (Polynomial.C (γ (k + 1)) * Polynomial.X ^ (k + 1 + 3) : Polynomial ℝ).natDegree <
              3 * (k + 1 + 1) :=
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)).trans_lt
            (by omega)
        simp [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    · simp [hsk, show ¬(k = 0 ∧ s = 1) by intro ⟨h1, h2⟩; exact hsk (by omega)]
  simp_rw [hterm]
  rcases eq_or_ne j 0 with rfl | hj
  · simp
  · rw [Finset.sum_eq_single 0]
    · simp [Nat.pos_of_ne_zero hj]
    · intro k _ hk; simp [hk]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.pos_of_ne_zero hj))).elim

/-- Degree bound $\deg P_j(Z; \beta) \le 3 j$. -/
theorem natDegree_kmsJetPoly_le (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) :
    (kmsJetPoly φ W_inf β j).natDegree ≤ 3 * j := by
  rw [kmsJetPoly_def]; dsimp only
  exact isWeightedDeg13_mul (isWeightedDeg13_A _ _) (isWeightedDeg13_E _ _) j

/-- Degree bound $\deg G_j(X; \beta) \le 3 j$. -/
theorem natDegree_kmsEdgeworthPoly_le (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) :
    (kmsEdgeworthPoly φ W_inf β j).natDegree ≤ 3 * j := by
  rw [kmsEdgeworthPoly_def]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm ↦ ?_
  have hm_le : m ≤ 3 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  exact (Polynomial.natDegree_C_mul_le _ _).trans
    (Polynomial.natDegree_map_le.trans (by simp [hm_le]))

/-- Zero-order normalization $P_0(Z; \beta) = 1$ whenever $W_\infty(\beta) \neq 0$. -/
theorem kmsJetPoly_zero (φ W_inf : ℂ → ℂ) {β : ℝ} (hW : W_inf (β : ℂ) ≠ 0) :
    kmsJetPoly φ W_inf β 0 = 1 := by
  rw [kmsJetPoly_def]
  simp [div_self hW]

/-- Zero-order normalization $G_0(X; \beta) = 1$ whenever $W_\infty(\beta) \neq 0$. -/
theorem kmsEdgeworthPoly_zero (φ W_inf : ℂ → ℂ) {β : ℝ} (hW : W_inf (β : ℂ) ≠ 0) :
    kmsEdgeworthPoly φ W_inf β 0 = 1 := by
  rw [kmsEdgeworthPoly_def, kmsJetPoly_zero φ W_inf hW]; simp

@[simp]
theorem kmsJetPoly_one_zero (φ : ℂ → ℂ) (β : ℝ) :
    kmsJetPoly φ (fun _ ↦ 1) β 0 = 1 :=
  kmsJetPoly_zero φ (fun _ ↦ 1) one_ne_zero

@[simp]
theorem kmsEdgeworthPoly_one_zero (φ : ℂ → ℂ) (β : ℝ) :
    kmsEdgeworthPoly φ (fun _ ↦ 1) β 0 = 1 :=
  kmsEdgeworthPoly_zero φ (fun _ ↦ 1) one_ne_zero

private lemma coeff_three_mul_kmsJetPoly (φ W_inf : ℂ → ℂ) (β : ℝ) (j : ℕ) :
    (kmsJetPoly φ W_inf β j).coeff (3 * j) =
      (Nat.factorial j : ℝ)⁻¹ * (W_inf (β : ℂ) / W_inf (β : ℂ)).re *
        (if 0 < j then
          ((iteratedDeriv 3 φ (β : ℂ)).re /
            (6 * Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ^ 3)) ^ j else 1) := by
  rw [kmsJetPoly_def]; dsimp only
  set σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  set α : ℕ → ℝ := fun k ↦
    (iteratedDeriv k W_inf (β : ℂ) / ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k * W_inf (β : ℂ))).re
  set γ : ℕ → ℝ := fun k ↦
    (iteratedDeriv (k + 3) φ (β : ℂ)).re / ((Nat.factorial (k + 3) : ℝ) * σ ^ (k + 3))
  set ZW : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X * Polynomial.X
  set A : Polynomial (Polynomial ℝ) :=
    ∑ k ∈ Finset.range (j + 1), Polynomial.C (Polynomial.C (α k)) * ZW ^ k
  set B : Polynomial (Polynomial ℝ) :=
    ∑ k ∈ Finset.range j, Polynomial.C (Polynomial.C (γ k)) * ZW ^ k
  set E : Polynomial (Polynomial ℝ) := ∑ m ∈ Finset.range (j + 1),
    Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) *
      (Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * B) ^ m
  change diagCoeff13 (A * E) j = _
  rw [diagCoeff13_mul (isWeightedDeg13_A α (j + 1)) (isWeightedDeg13_E γ j)]
  have hdiagA : ∀ n : ℕ, diagCoeff13 A n = if n = 0 then α 0 else 0 := fun n ↦ by
    simp only [A, diagCoeff13_sum]
    have hterm : ∀ k : ℕ, diagCoeff13 (Polynomial.C (Polynomial.C (α k)) * ZW ^ k) n =
        if k = 0 ∧ n = 0 then α 0 else 0 := fun k ↦ by
      rw [show Polynomial.C (Polynomial.C (α k)) * ZW ^ k =
          Polynomial.C (Polynomial.C (α k) * Polynomial.X ^ k) * Polynomial.X ^ k by
        dsimp only [ZW]; rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul]]
      rw [diagCoeff13_C_mul_X_pow]
      rcases eq_or_ne n k with rfl | hnk <;> rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · have hlt : (Polynomial.C (α n) * Polynomial.X ^ n : Polynomial ℝ).natDegree < 3 * n :=
          ((Polynomial.natDegree_C_mul_le _ _).trans (Polynomial.natDegree_X_pow_le _)).trans_lt
            (by omega)
        simp [hn0, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
      · simp [hnk, Ne.symm hnk]
      · simp [hnk, hn0]
    simp_rw [hterm]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; simp [hk]
    · intro h0; exact (h0 (Finset.mem_range.mpr (Nat.zero_lt_succ j))).elim
  have hdiagE : diagCoeff13 E j = (Nat.factorial j : ℝ)⁻¹ * (if 0 < j then γ 0 else 0) ^ j := by
    simp only [E, diagCoeff13_sum]
    have hE_term : ∀ m : ℕ, diagCoeff13 (Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) *
          (Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * B) ^ m) j =
        if m = j then (Nat.factorial j : ℝ)⁻¹ * (if 0 < j then γ 0 else 0) ^ j else 0 := fun m ↦ by
      dsimp only [diagCoeff13]
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_C_mul]
      change (Nat.factorial m : ℝ)⁻¹ *
        diagCoeff13 ((Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * B) ^ m) j = _
      rw [diagCoeff13_pow_Z3W_mul_B]
      rcases eq_or_ne j m with rfl | hjm
      · simp
      · simp [hjm, Ne.symm hjm]
    simp_rw [hE_term]
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hmj; simp [hmj]
    · intro hj; exact (hj (Finset.mem_range.mpr (Nat.lt_succ_self j))).elim
  rw [Finset.sum_eq_single (0, j)]
  · rw [hdiagA 0, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim), hdiagE]
    have hα0 : α 0 = (W_inf (β : ℂ) / W_inf (β : ℂ)).re := by simp [α]
    have hγ0 : γ 0 = (iteratedDeriv 3 φ (β : ℂ)).re / (6 * σ ^ 3) := by simp [γ]; norm_num
    rw [hα0, hγ0]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
      rw [ite_eq_left_iff.mpr (fun h ↦ (h hjpos).elim),
        ite_eq_left_iff.mpr (fun h ↦ (h hjpos).elim)]
      ring
  · intro ⟨a, b⟩ hp hne
    have hsum : a + b = j := Finset.mem_antidiagonal.mp hp
    have ha : a ≠ 0 := fun h0 ↦ hne (Prod.ext h0 (by omega))
    rw [hdiagA a, ite_eq_right_iff.mpr (fun h0 ↦ (ha h0).elim), zero_mul]
  · simp

/-- Exact leading coefficient and degree $3 j$ of `kmsJetPoly` when $\mathrm{Re}(\varphi''(\beta)) >
0$, $\mathrm{Re}(\varphi'''(\beta)) \neq 0$, and $W_\infty(\beta) \neq 0$. -/
theorem leadingCoeff_kmsJetPoly {φ W_inf : ℂ → ℂ} {β : ℝ} (hW : W_inf (β : ℂ) ≠ 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (hφ3 : (iteratedDeriv 3 φ (β : ℂ)).re ≠ 0)
    (j : ℕ) :
    (kmsJetPoly φ W_inf β j).leadingCoeff =
      (Nat.factorial j : ℝ)⁻¹ * ((iteratedDeriv 3 φ (β : ℂ)).re /
          (6 * Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ^ 3)) ^ j ∧
      (kmsJetPoly φ W_inf β j).natDegree = 3 * j := by
  have hcoeff : (kmsJetPoly φ W_inf β j).coeff (3 * j) = (Nat.factorial j : ℝ)⁻¹ *
      ((iteratedDeriv 3 φ (β : ℂ)).re /
        (6 * Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ^ 3)) ^ j := by
    rw [coeff_three_mul_kmsJetPoly, div_self hW, Complex.one_re, mul_one]
    rcases eq_or_ne j 0 with rfl | hj
    · simp
    · simp [Nat.pos_of_ne_zero hj]
  have hσ : Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ≠ 0 := by positivity
  have hne : (kmsJetPoly φ W_inf β j).coeff (3 * j) ≠ 0 := by
    rw [hcoeff]
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
      (pow_ne_zero j (div_ne_zero hφ3 (mul_ne_zero (by norm_num) (pow_ne_zero 3 hσ))))
  have hdeg : (kmsJetPoly φ W_inf β j).natDegree = 3 * j :=
    le_antisymm (natDegree_kmsJetPoly_le φ W_inf β j) (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨by rw [← Polynomial.coeff_natDegree, hdeg, hcoeff], hdeg⟩

/-- Exact degree $3 j$ of `kmsJetPoly` under nonvanishing third cumulant derivative. -/
theorem natDegree_kmsJetPoly {φ W_inf : ℂ → ℂ} {β : ℝ} (hW : W_inf (β : ℂ) ≠ 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (hφ3 : (iteratedDeriv 3 φ (β : ℂ)).re ≠ 0)
    (j : ℕ) : (kmsJetPoly φ W_inf β j).natDegree = 3 * j :=
  (leadingCoeff_kmsJetPoly hW hφ2 hφ3 j).2

/-- Exact leading coefficient and degree $3 j$ of `kmsEdgeworthPoly` when
$\mathrm{Re}(\varphi''(\beta)) > 0$, $\mathrm{Re}(\varphi'''(\beta)) \neq 0$, and
$W_\infty(\beta) \neq 0$. -/
theorem leadingCoeff_kmsEdgeworthPoly {φ W_inf : ℂ → ℂ} {β : ℝ} (hW : W_inf (β : ℂ) ≠ 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (hφ3 : (iteratedDeriv 3 φ (β : ℂ)).re ≠ 0)
    (j : ℕ) :
    (kmsEdgeworthPoly φ W_inf β j).leadingCoeff =
      (Nat.factorial j : ℝ)⁻¹ * ((iteratedDeriv 3 φ (β : ℂ)).re /
          (6 * Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ^ 3)) ^ j ∧
      (kmsEdgeworthPoly φ W_inf β j).natDegree = 3 * j := by
  have hjet := leadingCoeff_kmsJetPoly hW hφ2 hφ3 j
  have hcoeff : (kmsEdgeworthPoly φ W_inf β j).coeff (3 * j) =
      (kmsJetPoly φ W_inf β j).coeff (3 * j) := by
    rw [kmsEdgeworthPoly_def, Polynomial.finsetSum_coeff, Finset.sum_eq_single (3 * j)]
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_map, Polynomial.coeff_hermite_self,
        map_one, mul_one]
    · intro m hm hne
      have hm_lt : m < 3 * j :=
        lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_map,
        Polynomial.coeff_hermite_of_lt hm_lt, map_zero, mul_zero]
    · simp
  have hne : (kmsEdgeworthPoly φ W_inf β j).coeff (3 * j) ≠ 0 := by
    rw [hcoeff, ← hjet.2, Polynomial.coeff_natDegree, hjet.1]
    have hσ : Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re ≠ 0 := by positivity
    exact mul_ne_zero (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)))
      (pow_ne_zero j (div_ne_zero hφ3 (mul_ne_zero (by norm_num) (pow_ne_zero 3 hσ))))
  have hdeg : (kmsEdgeworthPoly φ W_inf β j).natDegree = 3 * j :=
    le_antisymm (natDegree_kmsEdgeworthPoly_le φ W_inf β j)
      (Polynomial.le_natDegree_of_ne_zero hne)
  exact ⟨by rw [← Polynomial.coeff_natDegree, hdeg, hcoeff, ← hjet.2,
    Polynomial.coeff_natDegree, hjet.1], hdeg⟩

/-- Exact degree $3 j$ of `kmsEdgeworthPoly` under nonvanishing third cumulant derivative. -/
theorem natDegree_kmsEdgeworthPoly {φ W_inf : ℂ → ℂ} {β : ℝ} (hW : W_inf (β : ℂ) ≠ 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (hφ3 : (iteratedDeriv 3 φ (β : ℂ)).re ≠ 0)
    (j : ℕ) : (kmsEdgeworthPoly φ W_inf β j).natDegree = 3 * j :=
  (leadingCoeff_kmsEdgeworthPoly hW hφ2 hφ3 j).2

/-! #### Gaussian Fourier Transform of `kmsJetPoly` -/

/-- Full-line Gaussian Fourier transform identity turning $P_j(i t; \beta)$ into
$G_j(x; \beta) e^{-x^2 / 2}$. -/
theorem gaussian_fourier_kmsJetPoly (φ W_inf : ℂ → ℂ) (β x : ℝ) (j : ℕ) :
    ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
        ∫ t : ℝ, Polynomial.aeval (Complex.I * (t : ℂ)) (kmsJetPoly φ W_inf β j) *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) =
      (((kmsEdgeworthPoly φ W_inf β j).eval x * Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := by
  let P := kmsJetPoly φ W_inf β j
  have hP_sum : ∀ w : ℂ, Polynomial.aeval w P =
      ∑ m ∈ Finset.range (3 * j + 1), ((P.coeff m : ℝ) : ℂ) * w ^ m := fun w ↦ by
    have hpoly : P = ∑ m ∈ Finset.range (3 * j + 1), Polynomial.monomial m (P.coeff m) :=
      Polynomial.as_sum_range' P (3 * j + 1)
        (Nat.lt_succ_of_le (natDegree_kmsJetPoly_le φ W_inf β j))
    conv_lhs => rw [hpoly]
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow,
      Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
  have hint_m : ∀ m : ℕ, Integrable (fun t : ℝ ↦
      ((P.coeff m : ℝ) : ℂ) * (Complex.I * (t : ℂ)) ^ m *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) := fun m ↦
    ((integrable_pow_mul_cexp_neg_half_sq m x).const_mul
      (((P.coeff m : ℝ) : ℂ) * Complex.I ^ m)).congr
      (Filter.Eventually.of_forall fun t ↦ by dsimp only; rw [mul_pow]; ring)
  have hrew : (fun t : ℝ ↦ Polynomial.aeval (Complex.I * (t : ℂ)) P *
      Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) =
      fun t : ℝ ↦ ∑ m ∈ Finset.range (3 * j + 1), ((P.coeff m : ℝ) : ℂ) *
        (Complex.I * (t : ℂ)) ^ m * Complex.exp (-((t : ℂ) ^ 2 / 2)) *
          Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) := by
    ext t; rw [hP_sum, Finset.sum_mul, Finset.sum_mul]
  rw [hrew, MeasureTheory.integral_finsetSum _ (fun m _ ↦ hint_m m), Finset.mul_sum]
  have hterm : ∀ m ∈ Finset.range (3 * j + 1), ((Real.sqrt (2 * Real.pi))⁻¹ : ℂ) *
      ∫ t : ℝ, ((P.coeff m : ℝ) : ℂ) * (Complex.I * (t : ℂ)) ^ m *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ)) =
      (((P.coeff m * Polynomial.aeval x (Polynomial.hermite m) : ℝ) *
        Real.exp (-x ^ 2 / 2) : ℝ) : ℂ) := fun m _ ↦ by
    have hmul : (fun t : ℝ ↦ ((P.coeff m : ℝ) : ℂ) * (Complex.I * (t : ℂ)) ^ m *
        Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) =
        fun t : ℝ ↦ ((P.coeff m : ℝ) : ℂ) * ((Complex.I * (t : ℂ)) ^ m *
          Complex.exp (-((t : ℂ) ^ 2 / 2)) * Complex.exp (-Complex.I * (t : ℂ) * (x : ℂ))) := by
      ext t; ring
    rw [hmul, integral_const_mul, mul_left_comm, gaussian_fourier_hermite m x]
    push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
  congr 1
  rw [kmsEdgeworthPoly_def, Polynomial.eval_finsetSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ ↦ by
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_map]; rfl

/-! #### Cubic Taylor Remainder, Holomorphicity, and Complex Jet Identity -/

private lemma analyticAt_iteratedDeriv {f : ℂ → ℂ} {z : ℂ} (hf : AnalyticAt ℂ f z) (k : ℕ) :
    AnalyticAt ℂ (iteratedDeriv k f) z := by
  induction k generalizing f with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih => simpa only [iteratedDeriv_succ'] using ih hf.deriv

private lemma mem_segment_complexStrip {β₁ β₂ η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    {u : ℂ} (hu : (β : ℂ) + u ∈ complexStrip β₁ β₂ η) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    (β : ℂ) + (θ : ℂ) * u ∈ complexStrip β₁ β₂ η := by
  have hconv := (convex_complexStrip β₁ β₂ η) (ofReal_mem_complexStrip hβ hη) hu
    (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
  rwa [show (1 - θ) • (β : ℂ) + θ • ((β : ℂ) + u) = (β : ℂ) + (θ : ℂ) * u by
    simp [Complex.real_smul]; ring] at hconv

/-- Second-order Taylor expansion with integral cubic remainder
$\varphi(\beta + u) - \varphi(\beta) - \varphi'(\beta) u - \frac{1}{2} \varphi''(\beta) u^2 =
u^3 h_\beta(u)$. -/
theorem sub_taylor2_eq_cube_mul_cubicTaylorRemainder {φ : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    {u : ℂ} (hu : (β : ℂ) + u ∈ complexStrip β₁ β₂ η) :
    φ ((β : ℂ) + u) - φ (β : ℂ) - deriv φ (β : ℂ) * u -
        (iteratedDeriv 2 φ (β : ℂ) / 2) * u ^ 2 =
      u ^ 3 * cubicTaylorRemainder φ β u := by
  have hφ_an : AnalyticOnNhd ℂ φ (complexStrip β₁ β₂ η) :=
    hφ.analyticOnNhd (isOpen_complexStrip β₁ β₂ η)
  have hd_mem : ∀ k : ℕ, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ iteratedDeriv k φ ((β : ℂ) + (t : ℂ) * u))
        (u * iteratedDeriv (k + 1) φ ((β : ℂ) + (θ : ℂ) * u)) θ := fun k θ hθ ↦ by
    have hlin : HasDerivAt (fun t : ℝ ↦ (β : ℂ) + (t : ℂ) * u) u θ := by
      simpa using ((Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const u).const_add (β : ℂ)
    have hcomp : HasDerivAt (fun t : ℝ ↦ iteratedDeriv k φ ((β : ℂ) + (t : ℂ) * u))
        (u • deriv (iteratedDeriv k φ) ((β : ℂ) + (θ : ℂ) * u)) θ := by
      have hc := ((analyticAt_iteratedDeriv (hφ_an _ (mem_segment_complexStrip hη hβ hu hθ))
        k).differentiableAt.hasDerivAt).scomp θ hlin
      dsimp only [Function.comp_def] at hc
      exact hc
    rw [← iteratedDeriv_succ] at hcomp
    simpa only [smul_eq_mul] using hcomp
  let g : ℝ → ℂ := fun θ ↦
    φ ((β : ℂ) + (θ : ℂ) * u) + ((1 - θ : ℝ) : ℂ) * u * deriv φ ((β : ℂ) + (θ : ℂ) * u) +
      (((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * u ^ 2 * iteratedDeriv 2 φ ((β : ℂ) + (θ : ℂ) * u)
  have hg : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt g
      ((((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * u ^ 3 * iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * u)) θ := by
    intro θ hθ
    rw [Set.uIcc_of_le zero_le_one] at hθ
    have h0 := hd_mem 0 θ hθ; have h1 := hd_mem 1 θ hθ; have h2 := hd_mem 2 θ hθ
    simp only [Nat.zero_add, iteratedDeriv_zero, iteratedDeriv_one] at h0 h1
    have ht1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1 : ℝ) θ :=
      HasDerivAt.const_sub (1 : ℝ) (hasDerivAt_id θ)
    have hlin1 : HasDerivAt (fun t : ℝ ↦ ((1 - t : ℝ) : ℂ) * u) (-u) θ := by
      simpa using (Complex.ofRealCLM.hasDerivAt.scomp θ ht1).mul_const u
    have hlin2 : HasDerivAt (fun t : ℝ ↦ (((1 - t) ^ 2 / 2 : ℝ) : ℂ) * u ^ 2)
        (-((1 - θ : ℝ) : ℂ) * u ^ 2) θ := by
      have ht2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 / 2) (-(1 - θ)) θ := by
        convert (ht1.fun_pow 2).div_const (2 : ℝ) using 1; ring
      simpa using (Complex.ofRealCLM.hasDerivAt.scomp θ ht2).mul_const (u ^ 2)
    convert (h0.fun_add (hlin1.fun_mul h1)).fun_add (hlin2.fun_mul h2) using 1
    push_cast; ring
  have hcont : ContinuousOn (fun θ : ℝ ↦ (((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * u ^ 3 *
      iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * u)) (Set.Icc 0 1) := by
    refine ContinuousOn.mul (Continuous.continuousOn (by fun_prop)) ?_
    have h3 : ContinuousOn (iteratedDeriv 3 φ) (complexStrip β₁ β₂ η) := fun z hz ↦
      (analyticAt_iteratedDeriv (hφ_an z hz) 3).continuousAt.continuousWithinAt
    have hl : Continuous fun θ : ℝ ↦ (β : ℂ) + (θ : ℂ) * u :=
      continuous_const.add ((Complex.continuous_ofReal.comp continuous_id).mul continuous_const)
    exact h3.comp hl.continuousOn fun θ hθ ↦ mem_segment_complexStrip hη hβ hu hθ
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hg
    ((hcont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable)
  rw [show (fun θ : ℝ ↦ (((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * u ^ 3 *
        iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * u)) =
      fun θ : ℝ ↦ u ^ 3 * ((((1 - θ) ^ 2 / 2 : ℝ) : ℂ) *
        iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * u)) from funext fun θ ↦ by ring,
    intervalIntegral.integral_const_mul, ← cubicTaylorRemainder_def] at hftc
  rw [hftc]; dsimp only [g]
  simp only [sub_self, zero_pow (by norm_num : 2 ≠ 0), zero_div, Complex.ofReal_zero, zero_mul,
    add_zero, one_mul, sub_zero, Complex.ofReal_one, one_pow]
  push_cast; ring

/-- Holomorphicity of `cubicTaylorRemainder φ β` on the shifted strip
`{u : ℂ | β + u ∈ complexStrip β₁ β₂ η}`. -/
theorem differentiableOn_cubicTaylorRemainder {φ : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η)) :
    DifferentiableOn ℂ (cubicTaylorRemainder φ β)
      {u : ℂ | (β : ℂ) + u ∈ complexStrip β₁ β₂ η} := by
  let S : Set ℂ := complexStrip β₁ β₂ η
  let U : Set ℂ := {u : ℂ | (β : ℂ) + u ∈ S}
  have hS_open : IsOpen S := isOpen_complexStrip β₁ β₂ η
  have hU_open : IsOpen U := (continuous_const.add continuous_id).isOpen_preimage S hS_open
  have hφ_an : AnalyticOnNhd ℂ φ S := hφ.analyticOnNhd hS_open
  have hseg : ∀ w ∈ U, ∀ θ ∈ Set.uIcc (0 : ℝ) 1, (β : ℂ) + (θ : ℂ) * w ∈ S := fun w hw θ hθ ↦
    mem_segment_complexStrip hη hβ hw (by rwa [Set.uIcc_of_le zero_le_one] at hθ)
  let F : ℂ → ℝ → ℂ := fun w θ ↦
    (((1 - θ) ^ 2 / 2 : ℝ) : ℂ) * iteratedDeriv 3 φ ((β : ℂ) + (θ : ℂ) * w)
  have h3_cont : ContinuousOn (iteratedDeriv 3 φ) S :=
    fun z hz ↦ (analyticAt_iteratedDeriv (hφ_an z hz) 3).continuousAt.continuousWithinAt
  have h3_an : AnalyticOnNhd ℂ (iteratedDeriv 3 φ) S :=
    fun z hz ↦ analyticAt_iteratedDeriv (hφ_an z hz) 3
  have h4_cont : ContinuousOn (iteratedDeriv 4 φ) S :=
    fun z hz ↦ (analyticAt_iteratedDeriv (hφ_an z hz) 4).continuousAt.continuousWithinAt
  have hmap_cont : Continuous fun p : ℂ × ℝ ↦ (β : ℂ) + (p.2 : ℂ) * p.1 :=
    continuous_const.add ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_fst)
  intro u₀ hu₀
  have hF1 : ContinuousOn F.uncurry (U ×ˢ Set.uIcc 0 1) :=
    ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      (h3_cont.comp hmap_cont.continuousOn
        fun (p : ℂ × ℝ) (hp : p ∈ U ×ˢ Set.uIcc 0 1) ↦ hseg p.1 hp.1 p.2 hp.2)
  have hF2 : ∀ θ ∈ Set.uIcc (0 : ℝ) 1, DifferentiableOn ℂ (fun w ↦ F w θ) U := fun θ hθ w hw ↦
    (((h3_an _ (hseg w hw θ hθ)).differentiableAt.comp w
      (by fun_prop : DifferentiableAt ℂ (fun y : ℂ ↦ (β : ℂ) + (θ : ℂ) * y) w)).const_mul
        _).differentiableWithinAt
  have hfderiv_eq : ∀ p ∈ U ×ˢ Set.uIcc (0 : ℝ) 1, fderiv ℂ (fun y ↦ F y p.2) p.1 =
      ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ)
        ((((1 - p.2) ^ 2 / 2 : ℝ) : ℂ) * (p.2 : ℂ) *
          iteratedDeriv 4 φ ((β : ℂ) + (p.2 : ℂ) * p.1)) := fun p hp ↦ by
    have hdiff : HasDerivAt (iteratedDeriv 3 φ)
        (iteratedDeriv 4 φ ((β : ℂ) + (p.2 : ℂ) * p.1)) ((β : ℂ) + (p.2 : ℂ) * p.1) := by
      have h4 : iteratedDeriv 4 φ = deriv (iteratedDeriv 3 φ) := iteratedDeriv_succ
      rw [h4]
      exact (h3_an _ (hseg p.1 hp.1 p.2 hp.2)).differentiableAt.hasDerivAt
    have hlin : HasDerivAt (fun y : ℂ ↦ (β : ℂ) + (p.2 : ℂ) * y) (p.2 : ℂ) p.1 := by
      simpa using ((hasDerivAt_id p.1).const_mul (p.2 : ℂ)).const_add (β : ℂ)
    have hd : HasDerivAt (fun y ↦ F y p.2) ((((1 - p.2) ^ 2 / 2 : ℝ) : ℂ) * (p.2 : ℂ) *
        iteratedDeriv 4 φ ((β : ℂ) + (p.2 : ℂ) * p.1)) p.1 := by
      simpa only [F, Function.comp_def, mul_assoc, mul_left_comm, mul_comm] using
        (hdiff.comp p.1 hlin).const_mul (((1 - p.2) ^ 2 / 2 : ℝ) : ℂ)
    exact hd.hasFDerivAt.fderiv
  have hF3 : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun y ↦ F y p.2) p.1)
      (U ×ˢ Set.uIcc 0 1) := by
    refine ContinuousOn.congr ?_ hfderiv_eq
    refine (ContinuousLinearMap.smulRightL ℂ ℂ ℂ ℂ ℂ 1).continuous.comp_continuousOn ?_
    exact ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      (h4_cont.comp hmap_cont.continuousOn
        fun (p : ℂ × ℝ) (hp : p ∈ U ×ˢ Set.uIcc 0 1) ↦ hseg p.1 hp.1 p.2 hp.2)
  have hderiv := intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume)
    (hU_open.mem_nhds hu₀) hF1 hF2 hF3
  have hfun_eq : (fun w ↦ ∫ θ in (0 : ℝ)..1, F w θ) = cubicTaylorRemainder φ β :=
    funext fun w ↦ (cubicTaylorRemainder_def φ β w).symm
  rw [hfun_eq] at hderiv
  exact hderiv.differentiableAt.differentiableWithinAt

/-- Any function holomorphic on `complexStrip β₁ β₂ η` and real-valued on `(β₁, β₂)` has real
iterated complex derivatives of all orders along `(β₁, β₂)`. -/
theorem iteratedDeriv_im_eq_zero_of_real_on {f : ℂ → ℂ} {β₁ β₂ η : ℝ} (hη : 0 < η)
    (hf : DifferentiableOn ℂ f (complexStrip β₁ β₂ η))
    (hreal : ∀ x ∈ Set.Ioo β₁ β₂, (f (x : ℂ)).im = 0) (m : ℕ) :
    ∀ β ∈ Set.Ioo β₁ β₂, (iteratedDeriv m f (β : ℂ)).im = 0 := by
  have hS_open : IsOpen (complexStrip β₁ β₂ η) := isOpen_complexStrip β₁ β₂ η
  induction m generalizing f with
  | zero => intro β hβ; simpa only [iteratedDeriv_zero] using hreal β hβ
  | succ m ih =>
    have hf_an : AnalyticOnNhd ℂ f (complexStrip β₁ β₂ η) := hf.analyticOnNhd hS_open
    have hf'_diff : DifferentiableOn ℂ (deriv f) (complexStrip β₁ β₂ η) :=
      fun z hz ↦ (hf_an z hz).deriv.differentiableAt.differentiableWithinAt
    have hf'_real : ∀ x ∈ Set.Ioo β₁ β₂, (deriv f (x : ℂ)).im = 0 := fun x hx ↦ by
      have hdC : HasDerivAt f (deriv f (x : ℂ)) (x : ℂ) :=
        (hf.differentiableAt (hS_open.mem_nhds (ofReal_mem_complexStrip hx hη))).hasDerivAt
      have heq : (fun y : ℝ ↦ ((f (y : ℂ)).re : ℂ)) =ᶠ[𝓝 x] fun y : ℝ ↦ f (y : ℂ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
        exact Complex.ext (by simp) (by simp [hreal y hy])
      have huniq :=
        (hdC.comp_ofReal.congr_of_eventuallyEq heq).unique hdC.real_of_complex.ofReal_comp
      simpa using congrArg Complex.im huniq
    intro β hβ; rw [iteratedDeriv_succ']; exact ih hf'_diff hf'_real β hβ

private lemma analyticAt_cubicTaylorRemainder {φ : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η)) :
    AnalyticAt ℂ (cubicTaylorRemainder φ β) 0 := by
  have hU_open : IsOpen {u : ℂ | (β : ℂ) + u ∈ complexStrip β₁ β₂ η} :=
    (continuous_const.add continuous_id).isOpen_preimage _ (isOpen_complexStrip β₁ β₂ η)
  exact ((differentiableOn_cubicTaylorRemainder hη hβ hφ).analyticOnNhd hU_open) 0
    (by simpa using ofReal_mem_complexStrip hβ hη)

private lemma iteratedDeriv_comp_mul_left_at_zero {k : ℕ} {F : ℂ → ℂ} {c : ℂ}
    (hF : AnalyticAt ℂ F 0) :
    iteratedDeriv k (fun w : ℂ ↦ F (c * w)) 0 = c ^ k * iteratedDeriv k F 0 := by
  induction k generalizing F with
  | zero => simp
  | succ k ih =>
    have hderiv_eq : deriv (fun w : ℂ ↦ F (c * w)) =ᶠ[𝓝 (0 : ℂ)]
        fun w : ℂ ↦ c * deriv F (c * w) := by
      have hmem : ∀ᶠ w in 𝓝 (0 : ℂ), AnalyticAt ℂ F (c * w) :=
        (continuous_const.mul continuous_id).continuousAt.eventually
          (by simpa using hF.eventually_analyticAt)
      filter_upwards [hmem] with w hw
      have hlin : HasDerivAt (fun y : ℂ ↦ c * y) c w := by
        simpa using (hasDerivAt_id w).const_mul c
      have hd := (hw.differentiableAt.hasDerivAt.scomp w hlin).deriv
      dsimp only [Function.comp_def] at hd
      rw [hd, smul_eq_mul]
    rw [iteratedDeriv_succ', hderiv_eq.iteratedDeriv_eq k, iteratedDeriv_const_mul_field,
      ih hF.deriv, ← iteratedDeriv_succ', pow_succ']; ring

private lemma iteratedDeriv_finset_sum_mul_pow_zero (N : ℕ) (a : ℕ → ℂ) (k : ℕ) :
    iteratedDeriv k (fun w : ℂ ↦ ∑ i ∈ Finset.range N, a i * w ^ i) 0 =
      if k < N then (Nat.factorial k : ℂ) * a k else 0 := by
  rw [iteratedDeriv_fun_sum (fun i _ ↦ by fun_prop)]
  have hterm : ∀ i ∈ Finset.range N,
      iteratedDeriv k (fun w : ℂ ↦ a i * w ^ i) 0 =
        if i = k then (Nat.factorial k : ℂ) * a k else 0 := fun i _ ↦ by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
    rcases eq_or_ne i k with rfl | hik
    · simp [mul_comm]
    · simp [hik, Ne.symm hik]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hk
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hi; simp [hi]
    · intro hmem; exact (hmem (Finset.mem_range.mpr hk)).elim
  · exact Finset.sum_eq_zero fun i hi ↦ by
      simp [show i ≠ k from fun h ↦ hk (h ▸ Finset.mem_range.mp hi)]

private lemma iteratedDeriv_comp_eq_of_iteratedDeriv_eq {n : ℕ} {f₁ f₂ G : ℂ → ℂ}
    (hf₁ : AnalyticAt ℂ f₁ 0) (hf₂ : AnalyticAt ℂ f₂ 0) (hG : AnalyticAt ℂ G (f₁ 0))
    (heq : ∀ i ≤ n, iteratedDeriv i f₁ 0 = iteratedDeriv i f₂ 0) :
    ∀ i ≤ n, iteratedDeriv i (fun w ↦ G (f₁ w)) 0 = iteratedDeriv i (fun w ↦ G (f₂ w)) 0 := by
  induction n generalizing G with
  | zero =>
    intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi
    have h0 := heq 0 le_rfl
    simp only [iteratedDeriv_zero] at h0 ⊢; rw [h0]
  | succ n ih =>
    intro i hi; rcases i with _ | i
    · have h0 := heq 0 (Nat.zero_le _)
      simp only [iteratedDeriv_zero] at h0 ⊢; rw [h0]
    · have hi_le : i ≤ n := Nat.succ_le_succ_iff.mp hi
      have hf0 : f₁ 0 = f₂ 0 := by simpa only [iteratedDeriv_zero] using heq 0 (Nat.zero_le _)
      have hG2 : AnalyticAt ℂ G (f₂ 0) := hf0 ▸ hG
      have hd1 : deriv (fun w ↦ G (f₁ w)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ deriv G (f₁ w) * deriv f₁ w := by
        filter_upwards [hf₁.continuousAt.eventually (by simpa using hG.eventually_analyticAt),
          hf₁.eventually_analyticAt] with w hwG hwf
        have hd := (hwG.differentiableAt.hasDerivAt.scomp w hwf.differentiableAt.hasDerivAt).deriv
        dsimp only [Function.comp_def] at hd
        rw [hd, smul_eq_mul, mul_comm]
      have hd2 : deriv (fun w ↦ G (f₂ w)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ deriv G (f₂ w) * deriv f₂ w := by
        filter_upwards [hf₂.continuousAt.eventually (by simpa using hG2.eventually_analyticAt),
          hf₂.eventually_analyticAt] with w hwG hwf
        have hd := (hwG.differentiableAt.hasDerivAt.scomp w hwf.differentiableAt.hasDerivAt).deriv
        dsimp only [Function.comp_def] at hd
        rw [hd, smul_eq_mul, mul_comm]
      have hc1 : ContDiffAt ℂ i (fun w ↦ deriv G (f₁ w)) 0 :=
        (AnalyticAt.comp (g := deriv G) (f := f₁) hG.deriv hf₁).contDiffAt
      have hc2 : ContDiffAt ℂ i (fun w ↦ deriv G (f₂ w)) 0 :=
        (AnalyticAt.comp (g := deriv G) (f := f₂) hG2.deriv hf₂).contDiffAt
      rw [iteratedDeriv_succ', hd1.iteratedDeriv_eq i,
        iteratedDeriv_fun_mul hc1 hf₁.deriv.contDiffAt,
        iteratedDeriv_succ', hd2.iteratedDeriv_eq i,
        iteratedDeriv_fun_mul hc2 hf₂.deriv.contDiffAt]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hih := ih hG.deriv (fun m hm ↦ heq m (hm.trans (Nat.le_succ n))) k
        ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hi_le)
      have hrem : iteratedDeriv (i - k) (deriv f₁) 0 = iteratedDeriv (i - k) (deriv f₂) 0 := by
        rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']; exact heq (i - k + 1) (by omega)
      rw [hih, hrem]

private lemma iteratedDeriv_comp_eq_zero_of_iteratedDeriv_eq_zero {n : ℕ} {E h : ℂ → ℂ}
    (hE : AnalyticAt ℂ E 0) (hh : AnalyticAt ℂ h 0) (hh0 : h 0 = 0)
    (hE0 : ∀ i ≤ n, iteratedDeriv i E 0 = 0) :
    ∀ i ≤ n, iteratedDeriv i (fun w ↦ E (h w)) 0 = 0 := by
  induction n generalizing E with
  | zero => intro i hi; obtain rfl : i = 0 := Nat.le_zero.mp hi; simpa [hh0] using hE0 0 le_rfl
  | succ n ih =>
    intro i hi; rcases i with _ | i
    · simpa [hh0] using hE0 0 (Nat.zero_le _)
    · have hd : deriv (fun w ↦ E (h w)) =ᶠ[𝓝 (0 : ℂ)] fun w ↦ deriv E (h w) * deriv h w := by
        filter_upwards
          [hh.continuousAt.eventually (by simpa using (hh0 ▸ hE).eventually_analyticAt),
          hh.eventually_analyticAt] with w hwE hwh
        have hd := (hwE.differentiableAt.hasDerivAt.scomp w hwh.differentiableAt.hasDerivAt).deriv
        dsimp only [Function.comp_def] at hd
        rw [hd, smul_eq_mul, mul_comm]
      have hcE : ContDiffAt ℂ i (fun w ↦ deriv E (h w)) 0 :=
        (AnalyticAt.comp_of_eq hE.deriv hh hh0).contDiffAt
      rw [iteratedDeriv_succ', hd.iteratedDeriv_eq i,
        iteratedDeriv_fun_mul hcE hh.deriv.contDiffAt]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hE'0 : ∀ m ≤ n, iteratedDeriv m (deriv E) 0 = 0 := fun m hm ↦ by
        rw [← iteratedDeriv_succ']; exact hE0 (m + 1) (Nat.succ_le_succ hm)
      rw [ih hE.deriv hE'0 k ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans
        (Nat.succ_le_succ_iff.mp hi)), mul_zero, zero_mul]

private lemma iteratedDeriv_cexp_eq (i : ℕ) : iteratedDeriv i Complex.exp = Complex.exp := by
  induction i with
  | zero => simp
  | succ i ih => rw [iteratedDeriv_succ, ih, Complex.deriv_exp]

private lemma iteratedDeriv_cubicTaylorRemainder_zero {φ : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η)) (k : ℕ) :
    iteratedDeriv k (cubicTaylorRemainder φ β) 0 =
      ((Nat.factorial k : ℂ) / (Nat.factorial (k + 3) : ℂ)) * iteratedDeriv (k + 3) φ (β : ℂ) := by
  let S : Set ℂ := complexStrip β₁ β₂ η
  have hS_open : IsOpen S := isOpen_complexStrip β₁ β₂ η
  have hU_open : IsOpen {u : ℂ | (β : ℂ) + u ∈ S} :=
    (continuous_const.add continuous_id).isOpen_preimage S hS_open
  have hβS : (β : ℂ) ∈ S := ofReal_mem_complexStrip hβ hη
  have hh_an : AnalyticAt ℂ (cubicTaylorRemainder φ β) 0 := analyticAt_cubicTaylorRemainder hη hβ hφ
  have heq_U : (fun u : ℂ ↦ u ^ 3 * cubicTaylorRemainder φ β u) =ᶠ[𝓝 (0 : ℂ)]
      fun u : ℂ ↦ φ ((β : ℂ) + u) - φ (β : ℂ) - deriv φ (β : ℂ) * u -
        (iteratedDeriv 2 φ (β : ℂ) / 2) * u ^ 2 := by
    filter_upwards [hU_open.mem_nhds (by simpa using hβS)] with u hu
    exact (sub_taylor2_eq_cube_mul_cubicTaylorRemainder hη hβ hφ hu).symm
  have hL : iteratedDeriv (k + 3) (fun u : ℂ ↦ u ^ 3 * cubicTaylorRemainder φ β u) 0 =
      (((k + 3).choose 3 * 6 : ℕ) : ℂ) * iteratedDeriv k (cubicTaylorRemainder φ β) 0 := by
    rw [iteratedDeriv_fun_mul (by fun_prop) hh_an.contDiffAt, Finset.sum_eq_single 3]
    · simp
    · intro i _ hi; rw [iteratedDeriv_fun_pow_zero]; simp [hi]
    · simp
  have hR : iteratedDeriv (k + 3) (fun u : ℂ ↦ φ ((β : ℂ) + u) - φ (β : ℂ) -
      deriv φ (β : ℂ) * u - (iteratedDeriv 2 φ (β : ℂ) / 2) * u ^ 2) 0 =
      iteratedDeriv (k + 3) φ (β : ℂ) := by
    have hφ_shift : AnalyticAt ℂ (fun u : ℂ ↦ φ ((β : ℂ) + u)) 0 :=
      AnalyticAt.comp_of_eq ((hφ.analyticOnNhd hS_open) (β : ℂ) hβS)
        (analyticAt_const.add analyticAt_id) (add_zero _)
    have hq_sub : iteratedDeriv (k + 3) (fun u : ℂ ↦ φ (β : ℂ) +
        deriv φ (β : ℂ) * u + (iteratedDeriv 2 φ (β : ℂ) / 2) * u ^ 2) 0 = 0 := by
      rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
        iteratedDeriv_const_add (by positivity : 0 < k + 3),
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_id,
        iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
      have hk3 : k + 3 ≠ 1 ∧ k + 3 ≠ 2 := by omega
      simp [hk3.1, hk3.2]
    rw [show (fun u : ℂ ↦ φ ((β : ℂ) + u) - φ (β : ℂ) - deriv φ (β : ℂ) * u -
          (iteratedDeriv 2 φ (β : ℂ) / 2) * u ^ 2) = fun u : ℂ ↦ φ ((β : ℂ) + u) -
        (φ (β : ℂ) + deriv φ (β : ℂ) * u + (iteratedDeriv 2 φ (β : ℂ) / 2) * u ^ 2)
      from funext fun u ↦ by ring, iteratedDeriv_fun_sub hφ_shift.contDiffAt (by fun_prop),
      hq_sub, sub_zero, iteratedDeriv_comp_const_add]
    simp
  rw [heq_U.iteratedDeriv_eq (k + 3), hR] at hL
  have hfacN : (k + 3).choose 3 * 6 * k.factorial = (k + 3).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (by omega : 3 ≤ k + 3)
    simpa [Nat.factorial] using h
  have hfacC : (((k + 3).choose 3 : ℕ) : ℂ) * 6 * (Nat.factorial k : ℂ) =
      (Nat.factorial (k + 3) : ℂ) := by exact_mod_cast hfacN
  have hch : (((k + 3).choose 3 * 6 : ℕ) : ℂ) *
      ((Nat.factorial k : ℂ) / (Nat.factorial (k + 3) : ℂ)) = 1 := by
    have hne : (Nat.factorial (k + 3) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_div_assoc', hfacC, div_self hne]
  have hmul_ne : (((k + 3).choose 3 * 6 : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_pos (Nat.choose_pos (by omega : 3 ≤ k + 3)) (by norm_num)).ne'
  exact mul_left_cancel₀ hmul_ne (by rw [hL, ← mul_assoc, hch, one_mul])

private lemma kmsJetPoly_one_eq (φ : ℂ → ℂ) (β : ℝ) (r : ℕ) :
    kmsJetPoly φ (fun _ ↦ 1) β r =
      (∑ m ∈ Finset.range (r + 1), Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) *
        (Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * ∑ k ∈ Finset.range r,
          Polynomial.C (Polynomial.C ((iteratedDeriv (k + 3) φ (β : ℂ)).re /
            ((Nat.factorial (k + 3) : ℝ) *
              (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re) ^ (k + 3)))) *
          (Polynomial.C Polynomial.X * Polynomial.X) ^ k) ^ m).coeff r := by
  rw [kmsJetPoly_def]; dsimp only
  have hA1 : ∑ k ∈ Finset.range (r + 1), Polynomial.C (Polynomial.C ((iteratedDeriv k
      (fun _ : ℂ ↦ (1 : ℂ)) (β : ℂ) /
        ((Nat.factorial k : ℂ) * (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ k * 1)).re)) *
      (Polynomial.C Polynomial.X * Polynomial.X) ^ k = 1 := by
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [iteratedDeriv_const, ite_eq_right_iff.mpr (fun h ↦ (hk h).elim)]; simp
    · simp
  rw [hA1, one_mul]

private lemma iteratedDeriv_kms_exp_factor {φ : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (m : ℕ) (z : ℂ) :
    ((Nat.factorial m : ℂ)⁻¹ * iteratedDeriv m (fun w : ℂ ↦
      Complex.exp ((z ^ 3 * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ 3) *
        cubicTaylorRemainder φ β
          (z * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ)))) 0) =
      Polynomial.aeval z (kmsJetPoly φ (fun _ ↦ 1) β m) := by
  have hh_an : AnalyticAt ℂ (cubicTaylorRemainder φ β) 0 := analyticAt_cubicTaylorRemainder hη hβ hφ
  let σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hφ2).ne'
  let γ : ℕ → ℝ := fun k ↦
    (iteratedDeriv (k + 3) φ (β : ℂ)).re / ((Nat.factorial (k + 3) : ℝ) * σ ^ (k + 3))
  let v : ℂ → ℂ := fun w ↦ (z ^ 3 * w / (σ : ℂ) ^ 3) * cubicTaylorRemainder φ β (z * w / (σ : ℂ))
  let vPoly : ℂ → ℂ := fun w ↦ z ^ 3 * w * ∑ k ∈ Finset.range m, ((γ k : ℝ) : ℂ) * (z * w) ^ k
  have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ (z / (σ : ℂ)) * w) 0 :=
    analyticAt_const.mul analyticAt_id
  have hcomp_an : AnalyticAt ℂ (fun w : ℂ ↦ cubicTaylorRemainder φ β ((z / (σ : ℂ)) * w)) 0 :=
    AnalyticAt.comp_of_eq hh_an hlin_an (mul_zero _)
  have hv_an : AnalyticAt ℂ v 0 := by
    rw [show v = fun w : ℂ ↦ (z ^ 3 / (σ : ℂ) ^ 3) * w *
        cubicTaylorRemainder φ β ((z / (σ : ℂ)) * w) from funext fun w ↦ by dsimp only [v]; ring_nf]
    exact (analyticAt_const.mul analyticAt_id).mul hcomp_an
  have hv_poly_eq : vPoly = fun w : ℂ ↦ ∑ k ∈ Finset.range (m + 1),
      (if k = 0 then (0 : ℂ) else ((γ (k - 1) : ℝ) : ℂ) * z ^ (k + 2)) * w ^ k := by
    ext w; dsimp only [vPoly]; rw [Finset.mul_sum, Finset.sum_range_succ']
    simp only [↓reduceIte, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]; rw [mul_pow, pow_succ]; ring
  have hv_eq : ∀ i ≤ m, iteratedDeriv i v 0 = iteratedDeriv i vPoly 0 := fun i hi ↦ by
    rcases i with _ | k
    · simp [v, vPoly]
    · have hk : k < m := Nat.lt_of_succ_le hi
      let g_v : ℂ → ℂ := fun w ↦ (z / (σ : ℂ)) ^ 3 * cubicTaylorRemainder φ β ((z / (σ : ℂ)) * w)
      have hgv_an : AnalyticAt ℂ g_v 0 := analyticAt_const.mul hcomp_an
      have hv_rew : v = fun w : ℂ ↦ w * g_v w := by ext w; dsimp only [v, g_v]; ring_nf
      rw [hv_rew, iteratedDeriv_fun_mul (f := fun w : ℂ ↦ w) (g := g_v)
        analyticAt_id.contDiffAt hgv_an.contDiffAt, Finset.sum_eq_single 1]
      · simp only [Nat.choose_one_right, iteratedDeriv_fun_id_zero, ↓reduceIte, mul_one,
          Nat.add_sub_cancel, g_v, iteratedDeriv_const_mul_field]
        rw [iteratedDeriv_comp_mul_left_at_zero hh_an,
          iteratedDeriv_cubicTaylorRemainder_zero hη hβ hφ k,
          hv_poly_eq, iteratedDeriv_finset_sum_mul_pow_zero _ _ (k + 1),
          ite_eq_left_iff.mpr (fun h ↦ (h (Nat.succ_lt_succ hk)).elim),
          ite_eq_right_iff.mpr (fun h ↦ (Nat.succ_ne_zero k h).elim), Nat.add_sub_cancel]
        have hreal_der : ((iteratedDeriv (k + 3) φ (β : ℂ)).re : ℂ) =
            iteratedDeriv (k + 3) φ (β : ℂ) :=
          Complex.ext (by simp)
            (by simpa using (iteratedDeriv_im_eq_zero_of_real_on hη hφ hφ_real (k + 3) β hβ).symm)
        dsimp only [γ]; rw [Complex.ofReal_div, hreal_der]
        have hfac : (Nat.factorial (k + 1) : ℂ) = ((k : ℂ) + 1) * (Nat.factorial k : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hk_fac : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hk3_fac : (Nat.factorial (k + 3) : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 3))
        push_cast
        simp only [div_pow, hfac]
        field_simp [hσ_ne, hk_fac, hk3_fac]
        ring_nf
      · intro i _ hi1; rw [iteratedDeriv_fun_id_zero]; simp [hi1]
      · simp
  have hv_poly_an : AnalyticAt ℂ vPoly 0 := by
    rw [hv_poly_eq]; exact Finset.analyticAt_fun_sum _ fun _ _ ↦ by fun_prop
  have hexp_v := iteratedDeriv_comp_eq_of_iteratedDeriv_eq hv_an hv_poly_an
    _root_.analyticAt_cexp hv_eq m le_rfl
  let EPoly : ℂ → ℂ :=
    fun w ↦ ∑ k ∈ Finset.range (m + 1), (Nat.factorial k : ℂ)⁻¹ * vPoly w ^ k
  have hE_rem : ∀ i ≤ m, iteratedDeriv i (fun u : ℂ ↦
      Complex.exp u - ∑ k ∈ Finset.range (m + 1), (Nat.factorial k : ℂ)⁻¹ * u ^ k) 0 = 0 :=
    fun i hi ↦ by
      rw [iteratedDeriv_fun_sub _root_.analyticAt_cexp.contDiffAt (by fun_prop),
        iteratedDeriv_cexp_eq, iteratedDeriv_finset_sum_mul_pow_zero _ _ i,
        ite_eq_left_iff.mpr (fun h ↦ (h (Nat.lt_succ_of_le hi)).elim),
        mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)), Complex.exp_zero,
        sub_self]
  have hrem0 := iteratedDeriv_comp_eq_zero_of_iteratedDeriv_eq_zero
    (_root_.analyticAt_cexp.sub (Finset.analyticAt_fun_sum _ fun _ _ ↦ by fun_prop))
    hv_poly_an (by simp [vPoly]) hE_rem m le_rfl
  have hexp_poly : iteratedDeriv m (fun w ↦ Complex.exp (vPoly w)) 0 = iteratedDeriv m EPoly 0 := by
    have hcd1 : ContDiffAt ℂ m (fun w ↦ Complex.exp (vPoly w)) 0 :=
      (AnalyticAt.comp (g := Complex.exp) (f := vPoly) _root_.analyticAt_cexp hv_poly_an).contDiffAt
    have hcd2 : ContDiffAt ℂ m EPoly 0 := by dsimp only [EPoly]; fun_prop
    rw [← sub_eq_zero, ← iteratedDeriv_fun_sub hcd1 hcd2]
    exact hrem0
  rw [hexp_v, hexp_poly, kmsJetPoly_one_eq]
  set B : Polynomial (Polynomial ℝ) :=
    ∑ k ∈ Finset.range m, Polynomial.C (Polynomial.C (γ k)) *
      (Polynomial.C Polynomial.X * Polynomial.X) ^ k
  set E : Polynomial (Polynomial ℝ) := ∑ r ∈ Finset.range (m + 1),
    Polynomial.C (Polynomial.C ((Nat.factorial r : ℝ)⁻¹)) *
      (Polynomial.C (Polynomial.X ^ 3) * Polynomial.X * B) ^ r
  let evZ : Polynomial ℝ →+* ℂ := (Polynomial.aeval (R := ℝ) z).toRingHom
  have hevZ : ∀ p : Polynomial ℝ, evZ p = Polynomial.aeval z p := fun _ ↦ rfl
  have heval_B : ∀ w : ℂ, (B.map evZ).eval w =
      ∑ k ∈ Finset.range m, ((γ k : ℝ) : ℂ) * (z * w) ^ k := fun w ↦ by
    simp only [B, Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hevZ,
      Polynomial.aeval_C, Polynomial.aeval_X, Complex.coe_algebraMap]
  have heval_E : ∀ w : ℂ, (E.map evZ).eval w = EPoly w := fun w ↦ by
    dsimp only [E, EPoly]
    simp only [Polynomial.map_sum, Polynomial.eval_finsetSum, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, hevZ,
      Polynomial.aeval_C, Polynomial.aeval_X_pow, Complex.coe_algebraMap]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [heval_B]; dsimp only [vPoly]; push_cast; ring
  have hE_eq : EPoly = fun w ↦ ∑ n ∈ Finset.range (max E.natDegree m + 1),
      Polynomial.aeval z (E.coeff n) * w ^ n := by
    ext w; rw [← heval_E w]
    have hdeg_le : (E.map evZ).natDegree ≤ max E.natDegree m :=
      Polynomial.natDegree_map_le.trans (le_max_left _ _)
    rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg_le)]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [Polynomial.coeff_map]; rfl
  rw [hE_eq, iteratedDeriv_finset_sum_mul_pow_zero _ _ m,
    ite_eq_left_iff.mpr (fun h ↦ (h (Nat.lt_succ_of_le (le_max_right _ _))).elim),
    ← mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)), one_mul]

/-- Leibniz expansion of the $j$-th derivative at $w = 0$ of the rescaled saddle-point integrand. -/
theorem iteratedDeriv_mul_cexp_cubicTaylorRemainder_eq_sum {φ W : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hW : DifferentiableOn ℂ W (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re) (j : ℕ) (z : ℂ) :
    ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun w : ℂ ↦
      W ((β : ℂ) + z * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ)) *
        Complex.exp ((z ^ 3 * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ 3) *
          cubicTaylorRemainder φ β
            (z * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ)))) 0) =
      ∑ k ∈ Finset.range (j + 1),
        (iteratedDeriv k W (β : ℂ) /
          ((Nat.factorial k : ℂ) * (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ k)) *
        z ^ k * Polynomial.aeval z (kmsJetPoly φ (fun _ ↦ 1) β (j - k)) := by
  have hS_open : IsOpen (complexStrip β₁ β₂ η) := isOpen_complexStrip β₁ β₂ η
  have hβS : (β : ℂ) ∈ complexStrip β₁ β₂ η := ofReal_mem_complexStrip hβ hη
  have hh_an : AnalyticAt ℂ (cubicTaylorRemainder φ β) 0 := analyticAt_cubicTaylorRemainder hη hβ hφ
  let σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  have hσ_ne : (σ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hφ2).ne'
  let f₁ : ℂ → ℂ := fun w ↦ W ((β : ℂ) + z * w / (σ : ℂ))
  let f₂ : ℂ → ℂ := fun w ↦
    Complex.exp ((z ^ 3 * w / (σ : ℂ) ^ 3) * cubicTaylorRemainder φ β (z * w / (σ : ℂ)))
  have hW_an : AnalyticAt ℂ W (β : ℂ) := (hW.analyticOnNhd hS_open) (β : ℂ) hβS
  have hW_shift : AnalyticAt ℂ (fun u : ℂ ↦ W ((β : ℂ) + u)) 0 :=
    AnalyticAt.comp_of_eq hW_an (analyticAt_const.add analyticAt_id) (add_zero _)
  have hlin_an : AnalyticAt ℂ (fun w : ℂ ↦ (z / (σ : ℂ)) * w) 0 :=
    analyticAt_const.mul analyticAt_id
  have hf₁_eq : f₁ = fun w : ℂ ↦ W ((β : ℂ) + (z / (σ : ℂ)) * w) := by
    ext w; dsimp only [f₁]; ring_nf
  have hf₁_an : AnalyticAt ℂ f₁ 0 := by
    rw [hf₁_eq]
    exact AnalyticAt.comp_of_eq (g := fun u ↦ W ((β : ℂ) + u)) hW_shift hlin_an (mul_zero _)
  have hf₂_an : AnalyticAt ℂ f₂ 0 := by
    have hcomp : AnalyticAt ℂ (fun w : ℂ ↦ cubicTaylorRemainder φ β ((z / (σ : ℂ)) * w)) 0 :=
      AnalyticAt.comp_of_eq hh_an hlin_an (mul_zero _)
    rw [show f₂ = fun w : ℂ ↦ Complex.exp ((z ^ 3 / (σ : ℂ) ^ 3) * w *
        cubicTaylorRemainder φ β ((z / (σ : ℂ)) * w))
      from funext fun w ↦ by dsimp only [f₂]; ring_nf]
    exact AnalyticAt.comp (g := Complex.exp) _root_.analyticAt_cexp
      ((analyticAt_const.mul analyticAt_id).mul hcomp)
  change (Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun w ↦ f₁ w * f₂ w) 0 =
    ∑ k ∈ Finset.range (j + 1),
      (iteratedDeriv k W (β : ℂ) / ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k)) *
        z ^ k * Polynomial.aeval z (kmsJetPoly φ (fun _ ↦ 1) β (j - k))
  rw [iteratedDeriv_fun_mul hf₁_an.contDiffAt hf₂_an.contDiffAt, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hf₁_der : iteratedDeriv k f₁ 0 = (z / (σ : ℂ)) ^ k * iteratedDeriv k W (β : ℂ) := by
    rw [hf₁_eq, iteratedDeriv_comp_mul_left_at_zero hW_shift, iteratedDeriv_comp_const_add]
    simp
  have hf₂_der : iteratedDeriv (j - k) f₂ 0 =
      (Nat.factorial (j - k) : ℂ) * Polynomial.aeval z (kmsJetPoly φ (fun _ ↦ 1) β (j - k)) := by
    have h := iteratedDeriv_kms_exp_factor hη hβ hφ hφ_real hφ2 (j - k) z
    rw [← h, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), one_mul]
  rw [hf₁_der, hf₂_der, div_pow]
  have hchN : j.choose k * (k.factorial * (j - k).factorial) = j.factorial := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  have hch : ((j.choose k : ℕ) : ℂ) * ((Nat.factorial k : ℂ) * (Nat.factorial (j - k) : ℂ)) =
      (Nat.factorial j : ℂ) := by exact_mod_cast hchN
  have hj_ne : (Nat.factorial j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  have hk_ne : (Nat.factorial k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hj_ne, hk_ne, hσ_ne]
  rw [← hch]; ring

/-- Convolution identity expressing $W_\infty(\beta) P_j(z; \beta)$ in terms of
$P_{j - k}(z; \beta)$ for unit amplitude $W_\infty \equiv 1$. -/
theorem mul_aeval_kmsJetPoly_eq_sum {φ W_inf : ℂ → ℂ} {β₁ β₂ η β : ℝ}
    (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hW : DifferentiableOn ℂ W_inf (complexStrip β₁ β₂ η))
    (hW_real : ∀ x ∈ Set.Ioo β₁ β₂, (W_inf (x : ℂ)).im = 0)
    (hWβ : W_inf (β : ℂ) ≠ 0) (j : ℕ) (z : ℂ) :
    W_inf (β : ℂ) * Polynomial.aeval z (kmsJetPoly φ W_inf β j) =
      ∑ k ∈ Finset.range (j + 1),
        (iteratedDeriv k W_inf (β : ℂ) /
          ((Nat.factorial k : ℂ) * (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ k)) *
        z ^ k * Polynomial.aeval z (kmsJetPoly φ (fun _ ↦ 1) β (j - k)) := by
  let σ : ℝ := Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re
  let α : ℕ → ℝ := fun k ↦
    (iteratedDeriv k W_inf (β : ℂ) / ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k * W_inf (β : ℂ))).re
  let γ : ℕ → ℝ := fun k ↦
    (iteratedDeriv (k + 3) φ (β : ℂ)).re / ((Nat.factorial (k + 3) : ℝ) * σ ^ (k + 3))
  let ZW : Polynomial (Polynomial ℝ) := Polynomial.C Polynomial.X * Polynomial.X
  let Z3W : Polynomial (Polynomial ℝ) := Polynomial.C (Polynomial.X ^ 3) * Polynomial.X
  let A : Polynomial (Polynomial ℝ) :=
    ∑ k ∈ Finset.range (j + 1), Polynomial.C (Polynomial.C (α k)) * ZW ^ k
  let B : ℕ → Polynomial (Polynomial ℝ) := fun r ↦
    ∑ k ∈ Finset.range r, Polynomial.C (Polynomial.C (γ k)) * ZW ^ k
  let E : ℕ → Polynomial (Polynomial ℝ) := fun r ↦ ∑ m ∈ Finset.range (r + 1),
    Polynomial.C (Polynomial.C ((Nat.factorial m : ℝ)⁻¹)) * (Z3W * B r) ^ m
  have hE_coeff : ∀ r ≤ j, (E j).coeff r = (E r).coeff r := fun r hr ↦ by
    have hB_diff : Polynomial.X ^ r ∣ B j - B r := by
      have hsum : B j - B r = ∑ k ∈ Finset.Ico r j, Polynomial.C (Polynomial.C (γ k)) * ZW ^ k := by
        dsimp only [B]
        rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range,
          ← Finset.sum_Ico_consecutive _ (Nat.zero_le r) hr, add_sub_cancel_left]
      rw [hsum]
      refine Finset.dvd_sum fun k hk ↦ dvd_mul_of_dvd_right ?_ _
      exact dvd_trans (pow_dvd_pow _ (Finset.mem_Ico.mp hk).1)
        (pow_dvd_pow_of_dvd (dvd_mul_left _ _) k)
    have hP_diff : Polynomial.X ^ (r + 1) ∣ Z3W * B j - Z3W * B r := by
      rw [← mul_sub, pow_succ']; exact mul_dvd_mul (dvd_mul_left Polynomial.X _) hB_diff
    have hpow_coeff : ∀ m : ℕ, ((Z3W * B j) ^ m).coeff r = ((Z3W * B r) ^ m).coeff r := fun m ↦ by
      have hdvd := hP_diff.trans (sub_dvd_pow_sub_pow (Z3W * B j) (Z3W * B r) m)
      simpa [sub_eq_zero] using Polynomial.X_pow_dvd_iff.mp hdvd r (Nat.lt_succ_self r)
    have hvanish : ∀ m : ℕ, r < m → ((Z3W * B j) ^ m).coeff r = 0 := fun m hm ↦
      Polynomial.X_pow_dvd_iff.mp
        (pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_left _ _) _) m) r hm
    simp only [E, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr))]
    · exact Finset.sum_congr rfl fun m _ ↦ by rw [hpow_coeff m]
    · intro m hm hmr
      rw [Finset.mem_range] at hm hmr; rw [hvanish m (by omega), mul_zero]
  have hAE_coeff : (A * E j).coeff j = ∑ k ∈ Finset.range (j + 1),
      (Polynomial.C (α k) * Polynomial.X ^ k) * (E (j - k)).coeff (j - k) := by
    have hA_coeff : ∀ n : ℕ, A.coeff n =
        if n ≤ j then Polynomial.C (α n) * Polynomial.X ^ n else 0 := fun n ↦ by
      simp only [A, ZW, Polynomial.finsetSum_coeff]
      have hterm : ∀ k : ℕ, (Polynomial.C (Polynomial.C (α k)) *
          (Polynomial.C Polynomial.X * Polynomial.X) ^ k).coeff n =
          if n = k then Polynomial.C (α k) * Polynomial.X ^ k else 0 := fun k ↦ by
        rw [mul_pow, ← map_pow, ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul_X_pow]
      simp_rw [hterm]
      split_ifs with hn
      · rw [Finset.sum_eq_single n]
        · simp
        · intro k _ hk; simp [Ne.symm hk]
        · intro hmem; exact (hmem (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).elim
      · exact Finset.sum_eq_zero fun k hk ↦ by
          simp [show n ≠ k from fun h ↦ hn (h ▸ Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    rw [Polynomial.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ A.coeff a * (E j).coeff b)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk_le : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hA_coeff k, ite_eq_left_iff.mpr (fun h ↦ (h hk_le).elim), hE_coeff (j - k) (Nat.sub_le j k)]
  rw [kmsJetPoly_def]; dsimp only
  change W_inf (β : ℂ) * Polynomial.aeval z ((A * E j).coeff j) = _
  rw [hAE_coeff, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← kmsJetPoly_one_eq φ β (j - k), map_mul, map_mul, map_pow, Polynomial.aeval_C,
    Polynomial.aeval_X, Complex.coe_algebraMap]
  have hreal_W : ∀ m : ℕ,
      ((iteratedDeriv m W_inf (β : ℂ)).re : ℂ) = iteratedDeriv m W_inf (β : ℂ) :=
    fun m ↦ Complex.ext (by simp)
      (by simpa using (iteratedDeriv_im_eq_zero_of_real_on hη hW hW_real m β hβ).symm)
  have hW_ratio_real :
      (((α k : ℝ) : ℂ)) =
        iteratedDeriv k W_inf (β : ℂ) /
          ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k * W_inf (β : ℂ)) := by
    dsimp only [α]
    have h0 := hreal_W 0; rw [iteratedDeriv_zero] at h0
    have hk := hreal_W k
    rw [← hk, ← h0]
    exact Complex.ext (by simp) (by
      rw [show ((iteratedDeriv k W_inf (β : ℂ)).re : ℂ) /
          ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k * ((W_inf (β : ℂ)).re : ℂ)) =
          (((iteratedDeriv k W_inf (β : ℂ)).re /
            ((Nat.factorial k : ℝ) * σ ^ k * (W_inf (β : ℂ)).re) : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_im, Complex.ofReal_im])
  have hα_mul : W_inf (β : ℂ) * ((α k : ℝ) : ℂ) =
      iteratedDeriv k W_inf (β : ℂ) / ((Nat.factorial k : ℂ) * (σ : ℂ) ^ k) := by
    rw [hW_ratio_real]; field_simp [hWβ]
  rw [← mul_assoc, ← mul_assoc, hα_mul]

/-- Complex $j$-jet generating identity equating the $j$-th Taylor coefficient of the rescaled
saddle-point integrand at $w = 0$ with $W_\infty(\beta) P_j(z; \beta)$. -/
theorem iteratedDeriv_mul_cexp_cubicTaylorRemainder_eq_kmsJetPoly
    {φ W_inf : ℂ → ℂ} {β₁ β₂ η β : ℝ} (hη : 0 < η) (hβ : β ∈ Set.Ioo β₁ β₂)
    (hφ : DifferentiableOn ℂ φ (complexStrip β₁ β₂ η))
    (hW : DifferentiableOn ℂ W_inf (complexStrip β₁ β₂ η))
    (hφ_real : ∀ x ∈ Set.Ioo β₁ β₂, (φ (x : ℂ)).im = 0)
    (hW_real : ∀ x ∈ Set.Ioo β₁ β₂, (W_inf (x : ℂ)).im = 0)
    (hφ2 : 0 < (iteratedDeriv 2 φ (β : ℂ)).re)
    (hWβ : W_inf (β : ℂ) ≠ 0) (j : ℕ) (z : ℂ) :
    ((Nat.factorial j : ℂ)⁻¹ * iteratedDeriv j (fun w : ℂ ↦
      W_inf ((β : ℂ) + z * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ)) *
        Complex.exp ((z ^ 3 * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ) ^ 3) *
          cubicTaylorRemainder φ β
            (z * w / (Real.sqrt (iteratedDeriv 2 φ (β : ℂ)).re : ℂ)))) 0) =
      W_inf (β : ℂ) * Polynomial.aeval z (kmsJetPoly φ W_inf β j) := by
  rw [iteratedDeriv_mul_cexp_cubicTaylorRemainder_eq_sum hη hβ hφ hW hφ_real hφ2 j z,
    ← mul_aeval_kmsJetPoly_eq_sum hη hβ hW hW_real hWβ j z]

end ProbabilityTheory
