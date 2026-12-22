module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Convex.Contractible
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Analytic.Complexification.Basic
import TauCeti.Analysis.Polynomial.Division
import TauCeti.Analysis.Polynomial.Monic.OfCoeff
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.RingTheory.Polynomial.Subresultant.FirstNonzero
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Coeff

/-!
# Holomorphic Puiseux Power-Substitution Splitting for Matrix Characteristic Polynomials

Real-to-complex local matrix complexification, analyticity of characteristic polynomial and
subresultant coefficients, and full-disc Puiseux power-substitution splitting for monic
holomorphic polynomial families on complex discs via subresultant gcd reduction and Riemann
removable singularities.

## Main declarations

- `RobustControl.exists_matrix_complexification_at`: local holomorphic extension of an entrywise
  real-analytic matrix family around `ω₀ ∈ ℝ`.
- `RobustControl.analyticAt_coeff_charpoly`: analyticity of characteristic polynomial
  coefficients for an entrywise holomorphic matrix family.
- `RobustControl.exists_analyticOnNhd_pow_splitting`: any monic degree-`d` holomorphic polynomial
  family on `ball 0 ρ` splits after a positive power substitution `z = t ^ N` into holomorphic
  linear factors `∏ i, (X - C (η i t))` on a smaller disc `ball 0 r`.

## References

* P. Apkarian, D. Noll, L. Ravanbod, *Non-smooth optimization for robust control of
  infinite-dimensional systems*, arXiv:1804.11320 (2018) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open Complex Filter Metric Polynomial Set
open scoped Matrix Topology

namespace RobustControl

private lemma analyticAt_real_complex_exists_complexification {g : ℝ → ℂ} {ω₀ : ℝ}
    (hg : AnalyticAt ℝ g ω₀) :
    ∃ ρ, 0 < ρ ∧ ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball 0 ρ) ∧
      ∀ s : ℝ, |s| < ρ → G (s : ℂ) = g (ω₀ + s) := by
  have hshift : AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ ω₀ + x 0) (0 : Fin 1 → ℝ) :=
    analyticAt_const.add ((ContinuousLinearMap.proj (R := ℝ) (ι := Fin 1)
      (φ := fun _ ↦ ℝ) 0).analyticAt 0)
  have hg0 : AnalyticAt ℝ (fun x : Fin 1 → ℝ ↦ g (ω₀ + x 0)) 0 := by
    refine hg.comp_of_eq hshift ?_; simp
  obtain ⟨r1, hr1, F1, hF1, hF1r, -⟩ :=
    (Complex.reCLM.analyticAt _ |>.comp hg0).exists_complexification
  obtain ⟨r2, hr2, F2, hF2, hF2r, -⟩ :=
    (Complex.imCLM.analyticAt _ |>.comp hg0).exists_complexification
  refine ⟨min r1 r2, lt_min hr1 hr2, fun z ↦ F1 (fun _ ↦ z) + Complex.I * F2 (fun _ ↦ z),
    fun z hz ↦ ?_, fun s hs ↦ ?_⟩
  · have hpi : AnalyticAt ℂ (fun w : ℂ ↦ (fun _ : Fin 1 ↦ w)) z :=
      (ContinuousLinearMap.pi (fun _ : Fin 1 ↦ ContinuousLinearMap.id ℂ ℂ)).analyticAt z
    have hnorm1 : (fun _ : Fin 1 ↦ z) ∈ ball (fun _ : Fin 1 ↦ (0 : ℂ)) r1 := by
      rw [mem_ball_iff_norm]
      simpa [Pi.norm_def] using lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_left r1 r2)
    have hnorm2 : (fun _ : Fin 1 ↦ z) ∈ ball (fun _ : Fin 1 ↦ (0 : ℂ)) r2 := by
      rw [mem_ball_iff_norm]
      simpa [Pi.norm_def] using lt_of_lt_of_le (mem_ball_zero_iff.mp hz) (min_le_right r1 r2)
    exact (hF1 _ hnorm1 |>.comp hpi).add (analyticAt_const.mul (hF2 _ hnorm2 |>.comp hpi))
  · have hs1 : (fun _ : Fin 1 ↦ s) ∈ ball (0 : Fin 1 → ℝ) r1 := by
      rw [mem_ball_zero_iff]; simpa [Pi.norm_def] using lt_of_lt_of_le hs (min_le_left r1 r2)
    have hs2 : (fun _ : Fin 1 ↦ s) ∈ ball (0 : Fin 1 → ℝ) r2 := by
      rw [mem_ball_zero_iff]; simpa [Pi.norm_def] using lt_of_lt_of_le hs (min_le_right r1 r2)
    have h1 := hF1r (fun _ ↦ s) hs1
    have h2 := hF2r (fun _ ↦ s) hs2
    simp only [Function.comp_apply, Complex.reCLM_apply, Complex.imCLM_apply] at h1 h2
    dsimp only
    rw [h1, h2]
    simp [mul_comm Complex.I]

/-- Local holomorphic extension of an entrywise real-analytic matrix family `A` at `ω₀` onto
a complex disc `ball 0 ρ`, satisfying `AC (s : ℂ) = A (ω₀ + s)` for `|s| < ρ`. -/
theorem exists_matrix_complexification_at {d : ℕ} {A : ℝ → Matrix (Fin d) (Fin d) ℂ}
    {ω₀ : ℝ} (hA : ∀ i j, AnalyticAt ℝ (fun ω ↦ A ω i j) ω₀) :
    ∃ ρ, 0 < ρ ∧ ∃ AC : ℂ → Matrix (Fin d) (Fin d) ℂ,
      (∀ i j, AnalyticOnNhd ℂ (fun z ↦ AC z i j) (ball 0 ρ)) ∧
      ∀ s : ℝ, |s| < ρ → AC (s : ℂ) = A (ω₀ + s) := by
  choose r hr G hG hGr using fun i j ↦ analyticAt_real_complex_exists_complexification (hA i j)
  have hs : ∀ s : Finset (Fin d × Fin d),
      ∃ ρ, 0 < ρ ∧ ∀ p ∈ s, ρ ≤ r p.1 p.2 := fun s ↦ by
    induction s using Finset.induction with
    | empty => exact ⟨1, zero_lt_one, fun _ h ↦ False.elim (Finset.notMem_empty _ h)⟩
    | @insert a s _ ih =>
      obtain ⟨ρ₀, hρ₀, hle⟩ := ih
      refine ⟨min (r a.1 a.2) ρ₀, lt_min (hr a.1 a.2) hρ₀, fun p hp ↦ ?_⟩
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle p hp')
  obtain ⟨ρ, hρ, hρle⟩ := hs Finset.univ
  refine ⟨ρ, hρ, fun z ↦ Matrix.of fun i j ↦ G i j z,
    fun i j z hz ↦ hG i j z (ball_subset_ball (hρle (i, j) (Finset.mem_univ _)) hz),
    fun s hs ↦ by ext i j; exact hGr i j s (lt_of_lt_of_le hs (hρle (i, j) (Finset.mem_univ _)))⟩

private lemma analyticAt_coeff_finset_prod {ι : Type*} (s : Finset ι) {P : ι → ℂ → ℂ[X]}
    {z₀ : ℂ} (hP : ∀ a ∈ s, ∀ k, AnalyticAt ℂ (fun z ↦ (P a z).coeff k) z₀) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ (∏ a ∈ s, P a z).coeff k) z₀ := by
  classical
  induction s using Finset.induction generalizing k with
  | empty => simp [analyticAt_const]
  | insert a s ha ih =>
    have hmul : (fun z ↦ (∏ b ∈ insert a s, P b z).coeff k) =
        fun z ↦ ∑ p ∈ Finset.antidiagonal k,
          (P a z).coeff p.1 * (∏ b ∈ s, P b z).coeff p.2 := by
      ext z; rw [Finset.prod_insert ha, coeff_mul]
    rw [hmul]
    exact Finset.analyticAt_fun_sum _ fun p _ ↦
      (hP a (Finset.mem_insert_self a s) p.1).mul
        (ih (fun b hb j ↦ hP b (Finset.mem_insert_of_mem hb) j) p.2)

/-- Each coefficient of `(M z).charpoly` is analytic wherever `M` is entrywise analytic. -/
theorem analyticAt_coeff_charpoly {d : ℕ} {M : ℂ → Matrix (Fin d) (Fin d) ℂ} {z₀ : ℂ}
    (hM : ∀ i j, AnalyticAt ℂ (fun z ↦ M z i j) z₀) (k : ℕ) :
    AnalyticAt ℂ (fun z ↦ (M z).charpoly.coeff k) z₀ := by
  have hdet : (fun z ↦ (M z).charpoly.coeff k) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin d),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i : Fin d, (M z).charmatrix (σ i) i).coeff k := by
    ext z
    rw [Matrix.charpoly, Matrix.det_apply', finsetSum_coeff]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    have hc : (((Equiv.Perm.sign σ : ℤ) : ℂ[X])) = C ((Equiv.Perm.sign σ : ℤ) : ℂ) := by simp
    rw [hc, coeff_C_mul]
  rw [hdet]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul ?_
  refine analyticAt_coeff_finset_prod Finset.univ (fun i _ j ↦ ?_) k
  by_cases h : σ i = i
  · rw [h]
    have heq : (fun z ↦ ((M z).charmatrix i i).coeff j) =
        fun z ↦ (X : ℂ[X]).coeff j - if j = 0 then M z i i else 0 := by
      ext z; simp [Matrix.charmatrix_apply_eq, coeff_C]
    rw [heq]
    refine analyticAt_const.sub ?_
    split_ifs
    · exact hM i i
    · exact analyticAt_const
  · have heq : (fun z ↦ ((M z).charmatrix (σ i) i).coeff j) =
        fun z ↦ -(if j = 0 then M z (σ i) i else 0) := by
      ext z; simp [Matrix.charmatrix_apply_ne (M z) (σ i) i h, coeff_C]
    rw [heq]
    refine AnalyticAt.neg ?_
    split_ifs
    · exact hM (σ i) i
    · exact analyticAt_const

private lemma analyticAt_subresultantCoeff {P Q : ℂ → ℂ[X]} {z₀ : ℂ} {m n : ℕ}
    (hP : ∀ i ≤ m, AnalyticAt ℂ (fun z ↦ (P z).coeff i) z₀)
    (hQ : ∀ i ≤ n, AnalyticAt ℂ (fun z ↦ (Q z).coeff i) z₀) (j k : ℕ) :
    AnalyticAt ℂ (fun z ↦ subresultantCoeff (P z) (Q z) m n j k) z₀ := by
  have hdet : (fun z ↦ subresultantCoeff (P z) (Q z) m n j k) =
      fun z ↦ ∑ σ : Equiv.Perm (Fin ((m - j) + (n - j))),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin ((m - j) + (n - j)),
            subresultantCoeffMatrix (P z) (Q z) m n j k (σ i) i := by
    ext z
    simp only [subresultantCoeff_def, Matrix.det_apply']
  rw [hdet]
  refine Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun i _ ↦ ?_
  induction i using Fin.addCases with
  | left l =>
    simp only [subresultantCoeffMatrix_castAdd]
    split_ifs <;> first | exact hQ _ (by omega) | exact analyticAt_const
  | right l =>
    simp only [subresultantCoeffMatrix_natAdd]
    split_ifs <;> first | exact hP _ (by omega) | exact analyticAt_const

private lemma analyticAt_coeff_subresultant {P Q : ℂ → ℂ[X]} {z₀ : ℂ} {m n : ℕ}
    (hP : ∀ i ≤ m, AnalyticAt ℂ (fun z ↦ (P z).coeff i) z₀)
    (hQ : ∀ i ≤ n, AnalyticAt ℂ (fun z ↦ (Q z).coeff i) z₀) (j k : ℕ) :
    AnalyticAt ℂ (fun z ↦ (subresultant (P z) (Q z) m n j).coeff k) z₀ := by
  simp only [coeff_subresultant]
  split_ifs
  · exact analyticAt_subresultantCoeff hP hQ j k
  · exact analyticAt_const

private lemma analyticAt_coeff_all_of_monic {P : ℂ → ℂ[X]} {U : Set ℂ} {d : ℕ}
    (hP : ∀ i < d, AnalyticOnNhd ℂ (fun z ↦ (P z).coeff i) U)
    (hmonic : ∀ z ∈ U, (P z).Monic ∧ (P z).natDegree = d)
    (hUo : IsOpen U) (i : ℕ) : AnalyticOnNhd ℂ (fun z ↦ (P z).coeff i) U := by
  rcases lt_trichotomy i d with hi | rfl | hi
  · exact hP i hi
  · intro z hz
    refine (analyticAt_const (v := (1 : ℂ))).congr ?_
    filter_upwards [hUo.mem_nhds hz] with w hw
    exact (by rw [← (hmonic w hw).2, (hmonic w hw).1.coeff_natDegree] : (P w).coeff i = 1).symm
  · intro z hz
    refine (analyticAt_const (v := (0 : ℂ))).congr ?_
    filter_upwards [hUo.mem_nhds hz] with w hw
    exact (coeff_eq_zero_of_natDegree_lt ((hmonic w hw).2 ▸ hi)).symm

private lemma multiset_prod_X_sub_C_coeff_norm_le {B : ℝ} (hB : 0 ≤ B) (s : Multiset ℂ)
    (hs : ∀ z ∈ s, ‖z‖ ≤ B) (k : ℕ) :
    ‖((s.map fun z ↦ X - C z).prod).coeff k‖ ≤ (1 + B) ^ s.card := by
  induction s using Multiset.induction generalizing k with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, Multiset.card_zero, pow_zero]
    rw [coeff_one]; split_ifs <;> norm_num
  | @cons a s ih =>
    have ha : ‖a‖ ≤ B := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ z ∈ s, ‖z‖ ≤ B := fun z hz ↦ hs z (Multiset.mem_cons_of_mem hz)
    have hpow : (1 + B) ^ (a ::ₘ s).card = (1 + B) * (1 + B) ^ s.card := by
      rw [Multiset.card_cons, pow_succ']
    rw [Multiset.map_cons, Multiset.prod_cons, hpow]
    set q := (s.map fun z ↦ X - C z).prod
    cases k with
    | zero =>
      rw [sub_mul, coeff_sub, mul_comm X q, coeff_mul_X_zero, zero_sub, norm_neg,
        coeff_C_mul, norm_mul]
      have hq := ih hs' 0
      nlinarith [norm_nonneg (q.coeff 0), pow_nonneg (by linarith : 0 ≤ 1 + B) s.card]
    | succ k' =>
      rw [sub_mul, coeff_sub, mul_comm X q, coeff_mul_X, coeff_C_mul]
      have h1 := norm_sub_le (q.coeff k') (a * q.coeff (k' + 1))
      rw [norm_mul] at h1
      have hq1 := ih hs' k'
      have hq2 := ih hs' (k' + 1)
      nlinarith [norm_nonneg (q.coeff (k' + 1)), pow_nonneg (by linarith : 0 ≤ 1 + B) s.card]

private lemma separable_of_natDegree_gcd_derivative_zero {p : ℂ[X]}
    (hgcd : (EuclideanDomain.gcd p (derivative p)).natDegree = 0) (hp : p ≠ 0) :
    p.Separable := by
  rw [Polynomial.Separable]
  have hg0 : EuclideanDomain.gcd p (derivative p) ≠ 0 := fun h ↦
    hp (EuclideanDomain.gcd_eq_zero_iff.mp h).1
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hgcd
  have hc0 : c ≠ 0 := fun h ↦ hg0 (hc ▸ by simp [h])
  have hu : IsUnit (EuclideanDomain.gcd p (derivative p)) := by
    rw [← hc]; exact isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc0)
  obtain ⟨u, hu'⟩ := hu
  refine ⟨↑u⁻¹ * EuclideanDomain.gcdA p (derivative p),
    ↑u⁻¹ * EuclideanDomain.gcdB p (derivative p), ?_⟩
  have hab := EuclideanDomain.gcd_eq_gcd_ab p (derivative p)
  rw [← hu'] at hab
  have hmul := congr_arg (fun q : ℂ[X] ↦ ↑u⁻¹ * q) hab
  simp only [← mul_assoc, Units.inv_mul, mul_add] at hmul
  calc (↑u⁻¹ * EuclideanDomain.gcdA p (derivative p)) * p +
        (↑u⁻¹ * EuclideanDomain.gcdB p (derivative p)) * derivative p
      = ↑u⁻¹ * p * EuclideanDomain.gcdA p (derivative p) +
          ↑u⁻¹ * derivative p * EuclideanDomain.gcdB p (derivative p) := by ring
    _ = 1 := hmul.symm

private lemma exists_analyticOnNhd_gcd_factor {d' j₁ : ℕ} {P : ℂ → ℂ[X]} {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (hj₁_pos : 0 < j₁) (hj₁_le : j₁ ≤ d')
    (hPall : ∀ i, AnalyticOnNhd ℂ (fun z ↦ (P z).coeff i) (ball 0 ρ₁))
    (hmonic : ∀ z ∈ ball (0 : ℂ) ρ₁, (P z).Monic ∧ (P z).natDegree = d' + 1)
    (hgcd_deg : ∀ z ∈ ball (0 : ℂ) ρ₁ \ {0},
      (EuclideanDomain.gcd (P z) (derivative (P z))).natDegree = j₁)
    (hDne : ∀ z ∈ ball (0 : ℂ) ρ₁ \ {0},
      psc (P z) (derivative (P z)) (d' + 1) d' j₁ ≠ 0) :
    ∃ ρ₂, 0 < ρ₂ ∧ ρ₂ ≤ ρ₁ ∧ ∃ G : ℂ → ℂ[X],
      (∀ i < j₁, AnalyticOnNhd ℂ (fun z ↦ (G z).coeff i) (ball 0 ρ₂)) ∧
      (∀ z ∈ ball (0 : ℂ) ρ₂, (G z).Monic ∧ (G z).natDegree = j₁) ∧
      ∀ z ∈ ball (0 : ℂ) ρ₂ \ {0}, G z ∣ P z := by
  classical
  have hQall : ∀ i, AnalyticOnNhd ℂ (fun z ↦ (derivative (P z)).coeff i) (ball 0 ρ₁) :=
    fun i z hz ↦ by simp only [coeff_derivative]; exact (hPall (i + 1) z hz).mul analyticAt_const
  by_cases htop : j₁ = d'
  · subst htop
    let G : ℂ → ℂ[X] := fun z ↦ C (((j₁ + 1 : ℕ) : ℂ)⁻¹) * derivative (P z)
    refine ⟨ρ₁, hρ₁, le_rfl, G, fun i _ z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · simp only [G, coeff_C_mul]
      exact analyticAt_const.mul (hQall i z hz)
    · have hder_deg : (derivative (P z)).natDegree = j₁ := by
        rw [natDegree_derivative, (hmonic z hz).2]; simp
      have hlc : (derivative (P z)).leadingCoeff = ((j₁ + 1 : ℕ) : ℂ) := by
        rw [leadingCoeff, hder_deg, coeff_derivative]
        have hpc := (hmonic z hz).1.coeff_natDegree
        rw [(hmonic z hz).2] at hpc
        rw [hpc, one_mul, Nat.cast_add, Nat.cast_one]
      have hlc_ne : ((j₁ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j₁)
      dsimp only [G]
      exact ⟨by
          rw [Monic, leadingCoeff_mul, leadingCoeff_C, hlc, inv_mul_cancel₀ hlc_ne],
        by rw [natDegree_C_mul (inv_ne_zero hlc_ne), hder_deg]⟩
    · have hder_deg : (derivative (P z)).natDegree = j₁ := by
        rw [natDegree_derivative, (hmonic z hz.1).2]; simp
      set g := EuclideanDomain.gcd (P z) (derivative (P z))
      have hg_deg : g.natDegree = j₁ := hgcd_deg z hz
      have hder_ne : derivative (P z) ≠ 0 := fun h0 ↦ by
        rw [h0, natDegree_zero] at hder_deg; omega
      obtain ⟨q, hq⟩ := EuclideanDomain.gcd_dvd_right (P z) (derivative (P z))
      have hq_ne : q ≠ 0 := fun h0 ↦ hder_ne (by rw [hq, h0, mul_zero])
      have hg_ne : g ≠ 0 := fun h0 ↦ by
        dsimp only [g] at h0; exact hder_ne (by rw [hq, h0, zero_mul])
      have hmul_deg := natDegree_mul hg_ne hq_ne
      rw [← hq, hder_deg, hg_deg] at hmul_deg
      obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp (by omega : q.natDegree = 0)
      have hc_ne : c ≠ 0 := fun h0 ↦ hq_ne (by rw [← hc, h0, map_zero])
      have hdvd_der : derivative (P z) ∣ g :=
        ⟨C c⁻¹, by rw [hq, ← hc, mul_assoc, ← C_mul, mul_inv_cancel₀ hc_ne, map_one, mul_one]⟩
      have hlc_ne : ((j₁ + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j₁)
      have hdvd_G : G z ∣ derivative (P z) := by
        refine ⟨C ((j₁ + 1 : ℕ) : ℂ), ?_⟩
        dsimp only [G]
        rw [mul_comm (C _), mul_assoc, ← C_mul, inv_mul_cancel₀ hlc_ne, map_one, mul_one]
      exact hdvd_G.trans (hdvd_der.trans (EuclideanDomain.gcd_dvd_left (P z) (derivative (P z))))
  · have hj₁_lt : j₁ < d' := lt_of_le_of_ne hj₁_le htop
    let ρ₂ := ρ₁ / 2
    have hρ₂ : 0 < ρ₂ := half_pos hρ₁
    have hρ₂_le : ρ₂ ≤ ρ₁ := half_le_self hρ₁.le
    let c₀ : ℂ → Fin j₁ → ℂ := fun z i ↦
      (psc (P z) (derivative (P z)) (d' + 1) d' j₁)⁻¹ *
        (subresultant (P z) (derivative (P z)) (d' + 1) d' j₁).coeff i.val
    have hc₀_ana : ∀ i : Fin j₁, AnalyticOnNhd ℂ (fun z ↦ c₀ z i) (ball 0 ρ₁ \ {0}) :=
      fun i z hz ↦ by
        have hpsc_ana : AnalyticAt ℂ
            (fun w ↦ psc (P w) (derivative (P w)) (d' + 1) d' j₁) z := by
          have hsc := analyticAt_subresultantCoeff (m := d' + 1) (n := d')
            (fun k _ ↦ hPall k z hz.1) (fun k _ ↦ hQall k z hz.1) j₁ j₁
          simpa only [subresultantCoeff_self] using hsc
        exact (hpsc_ana.inv (hDne z hz)).mul (analyticAt_coeff_subresultant (m := d' + 1) (n := d')
          (fun k _ ↦ hPall k z hz.1) (fun k _ ↦ hQall k z hz.1) j₁ i.val)
    have hball2_sub : closedBall (0 : ℂ) ρ₂ ⊆ ball (0 : ℂ) ρ₁ :=
      closedBall_subset_ball (half_lt_self hρ₁)
    let Ck : Fin (d' + 1) → ℝ := fun k ↦
      sSup ((fun z ↦ ‖(P z).coeff k.val‖) '' closedBall (0 : ℂ) ρ₂)
    have hCk_bd : ∀ k : Fin (d' + 1), ∀ z ∈ closedBall (0 : ℂ) ρ₂, ‖(P z).coeff k.val‖ ≤ Ck k :=
      fun k z hz ↦ le_csSup (isCompact_closedBall (0 : ℂ) ρ₂ |>.image_of_continuousOn
        (fun w hw ↦ (hPall k.val w (hball2_sub hw)).continuousAt.norm.continuousWithinAt)).bddAbove
        ⟨z, hz, rfl⟩
    let B₀ : ℝ := ∑ k : Fin (d' + 1), |Ck k|
    have hB₀ : 0 ≤ B₀ + 1 := by positivity
    have hroot_le : ∀ z ∈ closedBall (0 : ℂ) ρ₂, ∀ w : ℂ, (P z).IsRoot w → ‖w‖ ≤ B₀ + 1 := by
      intro z hz w hw
      let cp : Fin (d' + 1) → ℂ := fun k ↦ (P z).coeff k.val
      have hPz_eq : TauCeti.Polynomial.monicOfCoeff cp = P z :=
        TauCeti.Polynomial.monicOfCoeff_coeff
          (hmonic z (hball2_sub hz)).1 (hmonic z (hball2_sub hz)).2
      have hnorm := TauCeti.Polynomial.norm_lt_of_isRoot_monicOfCoeff cp (hPz_eq ▸ hw)
      have hcp_le : ‖cp‖ ≤ B₀ := (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k ↦ by
        calc ‖cp k‖ ≤ Ck k := hCk_bd k z hz
          _ ≤ |Ck k| := le_abs_self _
          _ ≤ B₀ := Finset.single_le_sum (fun j _ ↦ abs_nonneg (Ck j)) (Finset.mem_univ k)
      linarith
    have hc₀_bdd : ∀ i : Fin j₁, ∀ z ∈ ball (0 : ℂ) ρ₂ \ {0},
        ‖c₀ z i‖ ≤ (1 + (B₀ + 1)) ^ j₁ := by
      intro i z hz
      have hz1 : z ∈ ball (0 : ℂ) ρ₁ \ {0} := ⟨ball_subset_ball hρ₂_le hz.1, hz.2⟩
      have hder_deg : (derivative (P z)).natDegree = d' := by
        rw [natDegree_derivative, (hmonic z hz1.1).2]; simp
      have hsub := Polynomial.subresultant_natDegree_gcd (hmonic z hz1.1).2.le hder_deg.le
        (by rw [hgcd_deg z hz1, lt_min_iff]; exact ⟨by omega, hj₁_lt⟩)
      rw [hgcd_deg z hz1] at hsub
      set gz := normalize (EuclideanDomain.gcd (P z) (derivative (P z)))
      have hg_ne0 : EuclideanDomain.gcd (P z) (derivative (P z)) ≠ 0 := fun h0 ↦ by
        have := hgcd_deg z hz1; rw [h0, natDegree_zero] at this; omega
      have hgz_splits : gz.Splits := IsAlgClosed.splits gz
      have hgz_eq := hgz_splits.eq_prod_roots_of_monic (monic_normalize hg_ne0)
      have hgz_card : gz.roots.card = j₁ := by
        rw [← (by rw [natDegree_normalize]; exact hgcd_deg z hz1 : gz.natDegree = j₁)]
        exact Polynomial.splits_iff_card_roots.mp hgz_splits
      have hgz_roots : ∀ w ∈ gz.roots, ‖w‖ ≤ B₀ + 1 := by
        intro w hw
        obtain ⟨q', hq'⟩ := normalize_dvd_iff.mpr
          (EuclideanDomain.gcd_dvd_left (P z) (derivative (P z)))
        have hP_rt : (P z).IsRoot w := by
          rw [IsRoot, hq', eval_mul, (isRoot_of_mem_roots hw).eq_zero, zero_mul]
        exact hroot_le z (ball_subset_closedBall hz.1) w hP_rt
      have hc₀_eq : c₀ z i = gz.coeff i.val := by
        dsimp only [c₀]
        rw [hsub, coeff_C_mul, ← mul_assoc, inv_mul_cancel₀ (hDne z hz1), one_mul]
      calc ‖c₀ z i‖ = ‖gz.coeff i.val‖ := by rw [hc₀_eq]
        _ = ‖(Multiset.map (fun x ↦ X - C x) gz.roots).prod.coeff i.val‖ := by rw [← hgz_eq]
        _ ≤ (1 + (B₀ + 1)) ^ gz.roots.card :=
            multiset_prod_X_sub_C_coeff_norm_le hB₀ gz.roots hgz_roots i.val
        _ = (1 + (B₀ + 1)) ^ j₁ := by rw [hgz_card]
    let c : ℂ → Fin j₁ → ℂ := fun z i ↦
      Function.update (fun w ↦ c₀ w i) 0 (limUnder (𝓝[≠] (0 : ℂ)) (fun w ↦ c₀ w i)) z
    have hc_ana : ∀ i : Fin j₁, AnalyticOnNhd ℂ (fun z ↦ c z i) (ball 0 ρ₂) := fun i ↦
      (Complex.differentiableOn_update_limUnder_of_bddAbove (ball_mem_nhds 0 hρ₂)
        (fun w hw ↦ (hc₀_ana i w ⟨ball_subset_ball hρ₂_le hw.1, hw.2⟩).differentiableWithinAt)
        ⟨(1 + (B₀ + 1)) ^ j₁, fun _ ⟨w, hw, hwe⟩ ↦ hwe ▸ hc₀_bdd i w hw⟩).analyticOnNhd
        isOpen_ball
    let G : ℂ → ℂ[X] := fun z ↦ TauCeti.Polynomial.monicOfCoeff (c z)
    refine ⟨ρ₂, hρ₂, hρ₂_le, G, fun i hi ↦ ?_, fun z _ ↦
      ⟨TauCeti.Polynomial.monic_monicOfCoeff _, TauCeti.Polynomial.natDegree_monicOfCoeff _⟩,
      fun z hz ↦ ?_⟩
    · have heq : (fun w ↦ (G w).coeff i) = fun w ↦ c w ⟨i, hi⟩ := by
        ext w; exact TauCeti.Polynomial.coeff_monicOfCoeff (c w) ⟨i, hi⟩
      rw [heq]; exact hc_ana ⟨i, hi⟩
    · have hz1 : z ∈ ball (0 : ℂ) ρ₁ \ {0} := ⟨ball_subset_ball hρ₂_le hz.1, hz.2⟩
      have hder_deg : (derivative (P z)).natDegree = d' := by
        rw [natDegree_derivative, (hmonic z hz1.1).2]; simp
      have hsub := Polynomial.subresultant_natDegree_gcd (hmonic z hz1.1).2.le hder_deg.le
        (by rw [hgcd_deg z hz1, lt_min_iff]; exact ⟨by omega, hj₁_lt⟩)
      rw [hgcd_deg z hz1] at hsub
      set gz := normalize (EuclideanDomain.gcd (P z) (derivative (P z)))
      have hg_ne0 : EuclideanDomain.gcd (P z) (derivative (P z)) ≠ 0 := fun h0 ↦ by
        have := hgcd_deg z hz1; rw [h0, natDegree_zero] at this; omega
      have hgz_deg : gz.natDegree = j₁ := by
        rw [natDegree_normalize]; exact hgcd_deg z hz1
      have hGz_eq : G z = gz := calc
        G z = TauCeti.Polynomial.monicOfCoeff (fun i : Fin j₁ ↦ gz.coeff i.val) := by
          dsimp only [G]; congr 1; funext i
          dsimp only [c, c₀]
          rw [Function.update_of_ne hz.2, hsub, coeff_C_mul, ← mul_assoc,
            inv_mul_cancel₀ (hDne z hz1), one_mul]
        _ = gz := TauCeti.Polynomial.monicOfCoeff_coeff (monic_normalize hg_ne0) hgz_deg
      rw [hGz_eq]
      exact normalize_dvd_iff.mpr (EuclideanDomain.gcd_dvd_left (P z) (derivative (P z)))

/-- **Power-Substitution Puiseux Splitting**: any monic degree-`d` polynomial family `P` with
holomorphic coefficients on `ball 0 ρ` splits after `z = t ^ N` (`N ≥ 1`) into holomorphic linear
factors `∏ i, (X - C (η i t))` on some smaller disc `ball 0 r` (`r ^ N ≤ ρ`). -/
theorem exists_analyticOnNhd_pow_splitting :
    ∀ (d : ℕ) (P : ℂ → ℂ[X]) (ρ : ℝ), 0 < ρ →
      (∀ i < d, AnalyticOnNhd ℂ (fun z ↦ (P z).coeff i) (ball 0 ρ)) →
      (∀ z ∈ ball (0 : ℂ) ρ, (P z).Monic ∧ (P z).natDegree = d) →
      ∃ (N : ℕ) (r : ℝ), 0 < N ∧ 0 < r ∧ r ^ N ≤ ρ ∧ ∃ η : Fin d → ℂ → ℂ,
        (∀ i, AnalyticOnNhd ℂ (η i) (ball 0 r)) ∧
        ∀ t ∈ ball (0 : ℂ) r, P (t ^ N) = ∏ i, (X - C (η i t)) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro P ρ hρ hP hmonic
  cases d with
  | zero =>
    refine ⟨1, ρ, zero_lt_one, hρ, by simp, Fin.elim0, fun i ↦ Fin.elim0 i, fun t ht ↦ ?_⟩
    have hm := hmonic (t ^ 1) (by simpa using ht)
    rw [eq_one_of_monic_natDegree_zero hm.1 hm.2]
    simp
  | succ d' =>
    let D : ℕ → ℂ → ℂ := fun j z ↦ psc (P z) (derivative (P z)) (d' + 1) d' j
    have hPall : ∀ i, AnalyticOnNhd ℂ (fun z ↦ (P z).coeff i) (ball 0 ρ) :=
      analyticAt_coeff_all_of_monic hP hmonic isOpen_ball
    have hQall : ∀ i, AnalyticOnNhd ℂ (fun z ↦ (derivative (P z)).coeff i) (ball 0 ρ) :=
      fun i z hz ↦ by simp only [coeff_derivative]; exact (hPall (i + 1) z hz).mul analyticAt_const
    have hD : ∀ j, AnalyticOnNhd ℂ (D j) (ball 0 ρ) := fun j z hz ↦ by
      have hsc := analyticAt_subresultantCoeff (m := d' + 1) (n := d')
        (fun i _ ↦ hPall i z hz) (fun i _ ↦ hQall i z hz) j j
      simpa only [D, subresultantCoeff_self] using hsc
    have hD_top : ∀ z ∈ ball (0 : ℂ) ρ, D d' z = ((d' + 1 : ℕ) : ℂ) := fun z hz ↦ by
      dsimp only [D]
      rw [psc_right_bound, Nat.add_sub_cancel_left, pow_one, coeff_derivative]
      have hc := (hmonic z hz).1.coeff_natDegree
      rw [(hmonic z hz).2] at hc
      rw [hc, one_mul, Nat.cast_add, Nat.cast_one]
    have hnot_zero_top : ¬ (∀ᶠ z in 𝓝 (0 : ℂ), D d' z = 0) := by
      intro h0
      obtain ⟨z, hz1, hz2⟩ := (h0.and (ball_mem_nhds 0 hρ)).exists
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d') ((hD_top z hz2).symm.trans hz1)
    have hex : ∃ j, ¬ (∀ᶠ z in 𝓝 (0 : ℂ), D j z = 0) := ⟨d', hnot_zero_top⟩
    classical
    let j₁ := Nat.find hex
    have hj₁_le : j₁ ≤ d' := Nat.find_le hnot_zero_top
    have hj₁_not : ¬ (∀ᶠ z in 𝓝 (0 : ℂ), D j₁ z = 0) := Nat.find_spec hex
    have hj₁_lt : ∀ i < j₁, ∀ᶠ z in 𝓝 (0 : ℂ), D i z = 0 := fun i hi ↦
      not_not.mp (Nat.find_min hex hi)
    have hj₁_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D j₁ z ≠ 0 :=
      (hD j₁ 0 (mem_ball_self hρ)).eventually_eq_zero_or_eventually_ne_zero.resolve_left hj₁_not
    have hj₁_lt_ev : ∀ᶠ z in 𝓝 (0 : ℂ), ∀ i < j₁, D i z = 0 := by
      have hfin := (Filter.eventually_all_finset (Finset.range j₁)).mpr fun i hi ↦
        hj₁_lt i (Finset.mem_range.mp hi)
      filter_upwards [hfin] with z hz i hi
      exact hz i (Finset.mem_range.mpr hi)
    rw [eventually_nhdsWithin_iff] at hj₁_ne
    obtain ⟨ρ₀, hρ₀pos, hρ₀ball⟩ := Metric.nhds_basis_ball.eventually_iff.mp (hj₁_ne.and hj₁_lt_ev)
    let ρ₁ := min ρ₀ ρ
    have hρ₁pos : 0 < ρ₁ := lt_min hρ₀pos hρ
    have hρ₁_le : ρ₁ ≤ ρ := min_le_right ρ₀ ρ
    have hgcd_deg : ∀ z ∈ ball (0 : ℂ) ρ₁ \ {0},
        (EuclideanDomain.gcd (P z) (derivative (P z))).natDegree = j₁ := by
      intro z hz
      have hz0 : z ∈ ball (0 : ℂ) ρ₀ := ball_subset_ball (min_le_left ρ₀ ρ) hz.1
      have hzp : z ∈ ball (0 : ℂ) ρ := ball_subset_ball hρ₁_le hz.1
      have hspec := hρ₀ball hz0
      have hder_deg : (derivative (P z)).natDegree = d' := by
        rw [natDegree_derivative, (hmonic z hzp).2]; simp
      have h1 : D j₁ z ≠ 0 := hspec.1 hz.2
      have h2 : ∀ i < j₁, D i z = 0 := hspec.2
      dsimp only [D] at h1 h2
      rw [← (hmonic z hzp).2, ← hder_deg] at h1 h2
      exact (natDegree_gcd_eq_iff_psc (P z) (derivative (P z)) j₁).mpr ⟨h1, h2⟩
    by_cases hj₁0 : j₁ = 0
    · let U₀ : Set (EuclideanSpace ℂ (Fin 0)) := ball 0 1
      let : ContractibleSpace U₀ :=
        (convex_ball (0 : EuclideanSpace ℂ (Fin 0)) 1).contractibleSpace
          ⟨0, mem_ball_self zero_lt_one⟩
      let : SimplyConnectedSpace U₀ := SimplyConnectedSpace.ofContractible U₀
      let F : (EuclideanSpace ℂ (Fin 0)) × ℂ → ℂ[X] := fun b ↦ P b.2
      have hF : ∀ i < d' + 1,
          AnalyticOnNhd ℂ (fun b ↦ (F b).coeff i) (U₀ ×ˢ (ball 0 ρ₁ \ {0})) :=
        fun i _ b hb ↦ (hPall i b.2 (ball_subset_ball hρ₁_le hb.2.1)).comp analyticAt_snd
      have hcoeff : ∀ i < d' + 1,
          ContinuousOn (fun b ↦ (F b).coeff i) (U₀ ×ˢ ball 0 ρ₁) := fun i _ b hb ↦
        ((hPall i b.2 (ball_subset_ball hρ₁_le hb.2)).comp
          analyticAt_snd).continuousAt.continuousWithinAt
      have hsep : ∀ b ∈ U₀ ×ˢ (ball (0 : ℂ) ρ₁ \ {0}), (F b).Separable := fun b hb ↦
        separable_of_natDegree_gcd_derivative_zero
          (hj₁0 ▸ hgcd_deg b.2 hb.2) (hmonic b.2 (ball_subset_ball hρ₁_le hb.2.1)).1.ne_zero
      let r : ℝ := min ρ₁ 1 / 2
      have hrpos : 0 < r := by positivity
      let N : ℕ := (d' + 1).factorial
      have hN : N ≠ 0 := Nat.factorial_ne_zero (d' + 1)
      have hrN : r ^ N ≤ ρ₁ :=
        (pow_le_of_le_one hrpos.le (by dsimp only [r]; linarith [min_le_right ρ₁ 1]) hN).trans
          (by dsimp only [r]; linarith [min_le_left ρ₁ 1])
      obtain ⟨η, hη, hfac, -⟩ :=
        TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_powerSubstitution_ball
          (E := EuclideanSpace ℂ (Fin 0)) (U := U₀) (F := F) (d := d' + 1) (n := N)
          (R := ρ₁) (R' := r) isOpen_ball hF hcoeff
          (fun b hb ↦ (hmonic b.2 (ball_subset_ball hρ₁_le hb.2)).1)
          (fun b hb ↦ (hmonic b.2 (ball_subset_ball hρ₁_le hb.2)).2)
          hsep hN hrN (dvd_refl N)
      refine ⟨N, r, Nat.pos_of_ne_zero hN, hrpos, hrN.trans hρ₁_le,
        fun i t ↦ η i (0, t), fun i t ht ↦ ?_, fun t ht ↦ ?_⟩
      · exact (hη i (0, t) ⟨mem_ball_self zero_lt_one, ht⟩).comp
          (analyticAt_const.prod analyticAt_id)
      · exact hfac (0, t) ⟨mem_ball_self zero_lt_one, ht⟩
    · have hj₁_pos : 0 < j₁ := Nat.pos_of_ne_zero hj₁0
      have hDne : ∀ z ∈ ball (0 : ℂ) ρ₁ \ {0}, D j₁ z ≠ 0 := fun z hz ↦
        (hρ₀ball (ball_subset_ball (min_le_left ρ₀ ρ) hz.1)).1 hz.2
      obtain ⟨ρ₂, hρ₂pos, hρ₂_le, G, hGana, hGmonic, hGdvd⟩ :=
        exists_analyticOnNhd_gcd_factor hρ₁pos hj₁_pos hj₁_le
          (fun i z hz ↦ hPall i z (ball_subset_ball hρ₁_le hz))
          (fun z hz ↦ hmonic z (ball_subset_ball hρ₁_le hz)) hgcd_deg hDne
      have hrem_zero : ∀ z ∈ ball (0 : ℂ) ρ₂, P z %ₘ G z = 0 := by
        intro z hz
        rcases eq_or_ne z 0 with rfl | hnz
        · ext k; rw [coeff_zero]
          have hcont : ContinuousAt (fun w ↦ (P w %ₘ G w).coeff k) 0 :=
            (TauCeti.analyticAt_coeff_modByMonic
              (fun i _ ↦ hPall i 0 (mem_ball_self hρ)) (fun i hi ↦ hGana i hi 0 hz)
              (Filter.eventually_of_mem (ball_mem_nhds 0 hρ) fun w hw ↦ (hmonic w hw).2.le)
              (Filter.eventually_of_mem (ball_mem_nhds 0 hρ₂pos) hGmonic) k).continuousAt
          have hlim0 : Tendsto (fun w ↦ (P w %ₘ G w).coeff k) (𝓝[≠] (0 : ℂ)) (𝓝 0) := by
            refine tendsto_const_nhds.congr' ?_
            filter_upwards [self_mem_nhdsWithin,
              Filter.Eventually.filter_mono nhdsWithin_le_nhds (ball_mem_nhds 0 hρ₂pos)]
              with w hne hw
            have hmod : P w %ₘ G w = 0 :=
              (modByMonic_eq_zero_iff_dvd (hGmonic w hw).1).mpr (hGdvd w ⟨hw, hne⟩)
            simp [hmod]
          exact tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds) hlim0
        · exact (modByMonic_eq_zero_iff_dvd (hGmonic z hz).1).mpr (hGdvd z ⟨hz, hnz⟩)
      let Q : ℂ → ℂ[X] := fun z ↦ P z /ₘ G z
      let qdeg := d' + 1 - j₁
      have hPQ : ∀ z ∈ ball (0 : ℂ) ρ₂, G z * Q z = P z := fun z hz ↦ by
        have h := modByMonic_add_div (P z) (G z)
        rwa [hrem_zero z hz, zero_add] at h
      have hQmonic : ∀ z ∈ ball (0 : ℂ) ρ₂, (Q z).Monic ∧ (Q z).natDegree = qdeg := fun z hz ↦ by
        have hPm := hmonic z (ball_subset_ball (hρ₂_le.trans hρ₁_le) hz)
        have hGm := hGmonic z hz
        have hQm : (Q z).Monic :=
          Monic.of_mul_monic_left hGm.1 (by rw [hPQ z hz]; exact hPm.1)
        have hmul := natDegree_mul hGm.1.ne_zero hQm.ne_zero
        rw [hPQ z hz, hPm.2, hGm.2] at hmul
        exact ⟨hQm, by omega⟩
      have hQana : ∀ i < qdeg, AnalyticOnNhd ℂ (fun z ↦ (Q z).coeff i) (ball 0 ρ₂) := fun i _ z hz ↦
        TauCeti.analyticAt_coeff_divByMonic
          (fun k _ ↦ hPall k z (ball_subset_ball (hρ₂_le.trans hρ₁_le) hz))
          (fun k hk ↦ hGana k hk z hz)
          (Filter.eventually_of_mem
            (isOpen_ball.mem_nhds (ball_subset_ball (hρ₂_le.trans hρ₁_le) hz))
            fun w hw ↦ (hmonic w hw).2.le)
          (Filter.eventually_of_mem (isOpen_ball.mem_nhds hz) hGmonic) i
      obtain ⟨N₁, r₁, hN₁, hr₁, hr₁N, η₁, hη₁, hGfac⟩ :=
        ih j₁ (by omega) G ρ₂ hρ₂pos hGana hGmonic
      obtain ⟨N₂, r₂, hN₂, hr₂, hr₂N, η₂, hη₂, hQfac⟩ :=
        ih qdeg (by omega) Q ρ₂ hρ₂pos hQana hQmonic
      let r := min r₁ (min r₂ 1)
      let N := N₁ * N₂
      have hrpos : 0 < r := lt_min hr₁ (lt_min hr₂ zero_lt_one)
      have hr_le_one : r ≤ 1 := (min_le_right r₁ _).trans (min_le_right r₂ 1)
      have hrN₂_lt : ∀ t ∈ ball (0 : ℂ) r, t ^ N₂ ∈ ball (0 : ℂ) r₁ := fun t ht ↦ by
        rw [mem_ball_zero_iff] at ht ⊢
        rw [norm_pow]
        calc ‖t‖ ^ N₂ ≤ ‖t‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg t)
              (ht.le.trans hr_le_one) hN₂
          _ = ‖t‖ := pow_one _
          _ < r₁ := lt_of_lt_of_le ht (min_le_left _ _)
      have hrN₁_lt : ∀ t ∈ ball (0 : ℂ) r, t ^ N₁ ∈ ball (0 : ℂ) r₂ := fun t ht ↦ by
        rw [mem_ball_zero_iff] at ht ⊢
        rw [norm_pow]
        calc ‖t‖ ^ N₁ ≤ ‖t‖ ^ 1 := pow_le_pow_of_le_one (norm_nonneg t)
              (ht.le.trans hr_le_one) hN₁
          _ = ‖t‖ := pow_one _
          _ < r₂ := lt_of_lt_of_le ht ((min_le_right _ _).trans (min_le_left _ _))
      have hrN_le : r ^ N ≤ ρ := by
        have h1 : r ^ N₂ ≤ r₁ := calc
          r ^ N₂ ≤ r ^ 1 := pow_le_pow_of_le_one hrpos.le hr_le_one hN₂
          _ = r := pow_one r
          _ ≤ r₁ := min_le_left _ _
        have h2 : (r ^ N₂) ^ N₁ ≤ r₁ ^ N₁ := pow_le_pow_left₀ (by positivity) h1 N₁
        rw [← pow_mul, mul_comm N₂ N₁] at h2
        exact h2.trans (hr₁N.trans (hρ₂_le.trans hρ₁_le))
      let e : Fin j₁ ⊕ Fin qdeg ≃ Fin (d' + 1) :=
        finSumFinEquiv.trans (finCongr (by omega : j₁ + qdeg = d' + 1))
      let η : Fin (d' + 1) → ℂ → ℂ := fun k t ↦
        Sum.elim (fun i u ↦ η₁ i (u ^ N₂)) (fun j u ↦ η₂ j (u ^ N₁)) (e.symm k) t
      refine ⟨N, r, Nat.mul_pos hN₁ hN₂, hrpos, hrN_le, η, fun k t ht ↦ ?_, fun t ht ↦ ?_⟩
      · cases hsym : e.symm k with
        | inl i =>
          simp only [η, hsym, Sum.elim_inl]
          have hpow : AnalyticAt ℂ (fun u : ℂ ↦ u ^ N₂) t := (analyticAt_id (𝕜 := ℂ)).pow N₂
          exact (hη₁ i (t ^ N₂) (hrN₂_lt t ht)).comp_of_eq hpow rfl
        | inr j =>
          simp only [η, hsym, Sum.elim_inr]
          have hpow : AnalyticAt ℂ (fun u : ℂ ↦ u ^ N₁) t := (analyticAt_id (𝕜 := ℂ)).pow N₁
          exact (hη₂ j (t ^ N₁) (hrN₁_lt t ht)).comp_of_eq hpow rfl
      · have htpow_mem : t ^ N ∈ ball (0 : ℂ) ρ₂ := by
          rw [mem_ball_zero_iff, norm_pow]
          have h1 : ‖t‖ ^ N₂ < r₁ := by simpa [norm_pow] using mem_ball_zero_iff.mp (hrN₂_lt t ht)
          have h2 : (‖t‖ ^ N₂) ^ N₁ < r₁ ^ N₁ :=
            pow_lt_pow_left₀ h1 (by positivity) (Nat.ne_of_gt hN₁)
          rw [← pow_mul, mul_comm N₂ N₁] at h2
          exact h2.trans_le hr₁N
        have h1 : P (t ^ N) = G (t ^ N) * Q (t ^ N) := (hPQ (t ^ N) htpow_mem).symm
        have hG1 : G (t ^ N) = ∏ i : Fin j₁, (X - C (η₁ i (t ^ N₂))) := by
          simpa [N, pow_mul'] using hGfac (t ^ N₂) (hrN₂_lt t ht)
        have hQ1 : Q (t ^ N) = ∏ j : Fin qdeg, (X - C (η₂ j (t ^ N₁))) := by
          simpa [N, pow_mul] using hQfac (t ^ N₁) (hrN₁_lt t ht)
        have hsum : (∏ i : Fin j₁, (X - C (η₁ i (t ^ N₂)))) *
            ∏ j : Fin qdeg, (X - C (η₂ j (t ^ N₁))) =
            ∏ x : Fin j₁ ⊕ Fin qdeg,
              (X - C (Sum.elim (fun i ↦ η₁ i (t ^ N₂)) (fun j ↦ η₂ j (t ^ N₁)) x)) := by
          rw [Fintype.prod_sum_type]; rfl
        rw [h1, hG1, hQ1, hsum, ← Equiv.prod_comp e.symm]
        refine Finset.prod_congr rfl fun k _ ↦ ?_
        cases hk : e.symm k <;> simp [η, hk]

end RobustControl
end
