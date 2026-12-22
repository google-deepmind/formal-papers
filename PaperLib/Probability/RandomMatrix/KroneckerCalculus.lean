module

public import PaperLib.Probability.RandomMatrix.KroneckerFixedPoint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Calculus and Perturbation Stability of Kronecker Fixed-Point Equations
Third-order resolvent parameters, uniform a priori bounds, strict contraction estimates,
perturbation stability, right-hand limits at zero, exact derivative formulas, and the
integral representation of the deterministic log-determinant equivalent for Kronecker
canonical fixed-point systems, proved unconditionally from standard Lean axioms.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v

open scoped ComplexOrder Topology
namespace PaperLib.ProbabilityTheory

open Filter MeasureTheory Matrix Unitary _root_.ProbabilityTheory

/-! ### 1. Spectral Power Identities and Third-Order Resolvent Parameters -/

section SpectralAndEta
private lemma one_add_smul_eq_conjStarAlgAut {ιR : Type u} [Fintype ιR] [DecidableEq ιR]
    {RR : Matrix ιR ιR ℂ} (hR : RR.PosSemidef) (c : ℝ) :
    1 + (c : ℂ) • RR = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
  have hdiag : (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      1 + (c : ℂ) • diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_add, map_one, map_smul, ← hR.isHermitian.spectral_theorem]

private lemma trace_conjStarAlgAut_eq {ιR : Type u} [Fintype ιR] [DecidableEq ιR]
    (U : unitaryGroup ιR ℂ) (D : Matrix ιR ιR ℂ) :
    (conjStarAlgAut ℂ _ U D).trace = D.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

private lemma mul_kroneckerResolventR_eq_conjStarAlgAut {ιR : Type u} [Fintype ιR]
    [DecidableEq ιR] {RR : Matrix ιR ιR ℂ} {c : ℝ} (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    RR * kroneckerResolventR RR c = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ ((hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
  have hres : kroneckerResolventR RR c = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ (((1 + c * hR.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) := by
    rw [kroneckerResolventR_def]; refine inv_eq_right_inv ?_
    rw [one_add_smul_eq_conjStarAlgAut hR c, ← map_mul, diagonal_mul_diagonal]
    have hdiag : (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ) *
        (((1 + c * hR.isHermitian.eigenvalues i)⁻¹ : ℝ) : ℂ)) = 1 := by
      ext i j; by_cases hij : i = j
      · subst hij
        have hne : (1 : ℂ) + (c : ℂ) * (hR.isHermitian.eigenvalues i : ℂ) ≠ 0 := by
          exact_mod_cast (by nlinarith [hR.eigenvalues_nonneg i] :
            0 < 1 + c * hR.isHermitian.eigenvalues i).ne'
        simp [hne]
      · simp [hij]
    rw [hdiag, map_one]
  rw [hres]
  conv_lhs => arg 1; rw [hR.isHermitian.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal]; congr 2; ext i; simp [div_eq_mul_inv]

private lemma exists_eigenvalue_pos_of_posSemidef_ne_zero {ιR : Type u} [Fintype ιR]
    [DecidableEq ιR] {RR : Matrix ιR ιR ℂ} (hR : RR.PosSemidef) (hR_ne : RR ≠ 0) :
    ∃ i, 0 < hR.isHermitian.eigenvalues i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt hR.isHermitian.eigenvalues_eq_zero_iff.mp hR_ne)
  exact ⟨i, lt_of_le_of_ne (hR.eigenvalues_nonneg i) (Ne.symm hi)⟩

private lemma kroneckerFixedPoint_swap {ιR : Type u} {ιT : Type v}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ} {α t : ℝ}
    (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
    (hα : 0 < α) (ht : 0 < t) :
    kroneckerFixedPoint RT RR α t = (kroneckerFixedPoint RR RT α t).swap := by
  have hs := (isKroneckerFixedPoint_iff RR RT α t _).mp
    (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα ht)
  exact (kroneckerFixedPoint_unique hRT hRT_ne hRR hRR_ne hα ht
    ((isKroneckerFixedPoint_iff RT RR α t _).mpr ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩)).symm

private lemma kroneckerGammaT_eq_swap {ιR : Type u} {ιT : Type v}
    [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
    {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ} {α t : ℝ}
    (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
    (hα : 0 < α) (ht : 0 < t) :
    kroneckerGammaT RR RT α t = kroneckerGammaR RT RR α t := by
  rw [kroneckerGammaT_def, kroneckerGammaR_def,
    kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα ht]; rfl

/-- Spectral eigenvalue-sum identity for `Re Tr((RR * kroneckerResolventR RR c) ^ k)`. -/
theorem trace_mul_kroneckerResolventR_pow_re {ιR : Type u} [Fintype ιR] [DecidableEq ιR]
    {RR : Matrix ιR ιR ℂ} {c : ℝ} (hR : RR.PosSemidef) (hc : 0 ≤ c) (k : ℕ) :
    ((RR * kroneckerResolventR RR c) ^ k).trace.re =
      ∑ i, (hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) ^ k := by
  rw [mul_kroneckerResolventR_eq_conjStarAlgAut hR hc, ← map_pow, diagonal_pow,
    trace_conjStarAlgAut_eq, trace_diagonal]
  simp only [Pi.pow_apply]
  have hsum : (∑ i, (((hR.isHermitian.eigenvalues i /
      (1 + c * hR.isHermitian.eigenvalues i) : ℝ) : ℂ) ^ k)) =
      ((∑ i, (hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i)) ^ k : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [hsum, Complex.ofReal_re]

/-- The real trace of a positive-semidefinite matrix equals the sum of its eigenvalues. -/
theorem trace_re_eq_sum_eigenvalues {ιR : Type u} [Fintype ιR] [DecidableEq ιR]
    {RR : Matrix ιR ιR ℂ} (hR : RR.PosSemidef) :
    RR.trace.re = ∑ i, hR.isHermitian.eigenvalues i := by
  simpa using trace_mul_kroneckerResolventR_re hR le_rfl

/-- Positive semidefiniteness of a real nonnegative complex diagonal matrix. -/
theorem posSemidef_diagonal_ofReal {ιR : Type u} [DecidableEq ιR] {lam : ιR → ℝ}
    (hlam : ∀ i, 0 ≤ lam i) : (diagonal fun i ↦ (lam i : ℂ)).PosSemidef := by
  rw [posSemidef_diagonal_iff]; intro i; exact_mod_cast hlam i

/-- Upper bound on the Hermitian eigenvalues of a real diagonal matrix. -/
theorem eigenvalues_diagonal_ofReal_le {ιR : Type u} [Fintype ιR] [DecidableEq ιR]
    {lam : ιR → ℝ} {C : ℝ} (hD : (diagonal fun i ↦ (lam i : ℂ)).PosSemidef)
    (hlam : ∀ i, lam i ≤ C) (i : ιR) :
    hD.isHermitian.eigenvalues i ≤ C := by
  set D : Matrix ιR ιR ℂ := diagonal fun j ↦ (lam j : ℂ)
  set E : Matrix ιR ιR ℂ := diagonal fun j ↦ ((C - hD.isHermitian.eigenvalues j : ℝ) : ℂ)
  set U := hD.isHermitian.eigenvectorUnitary
  have hdiff : ((C : ℂ) • (1 : Matrix ιR ιR ℂ) - D).PosSemidef := by
    have heq : (C : ℂ) • (1 : Matrix ιR ιR ℂ) - D = diagonal fun j ↦ ((C - lam j : ℝ) : ℂ) := by
      ext a b; by_cases hab : a = b <;> simp [D, hab]
    rw [heq]; exact posSemidef_diagonal_ofReal fun j ↦ sub_nonneg.mpr (hlam j)
  have hspec : (C : ℂ) • (1 : Matrix ιR ιR ℂ) - D = conjStarAlgAut ℂ _ U E := by
    have hd : E = (C : ℂ) • (1 : Matrix ιR ιR ℂ) -
        diagonal (RCLike.ofReal ∘ hD.isHermitian.eigenvalues) := by
      ext a b; by_cases hab : a = b <;> simp [E, hab]
    rw [hd, map_sub, map_smul, map_one, ← hD.isHermitian.spectral_theorem]
  have hE : E.PosSemidef := by
    have hconj := hdiff.conjTranspose_mul_mul_same (U : Matrix ιR ιR ℂ)
    rw [hspec, conjStarAlgAut_apply] at hconj
    have hrew : (U : Matrix ιR ιR ℂ)ᴴ * ((U : Matrix ιR ιR ℂ) * E * star (U : Matrix ιR ιR ℂ)) *
        (U : Matrix ιR ιR ℂ) = E := by
      simp only [← Matrix.star_eq_conjTranspose, Matrix.mul_assoc, Unitary.coe_star_mul_self,
        mul_one]
      rw [← Matrix.mul_assoc, Unitary.coe_star_mul_self, one_mul]
    rwa [hrew] at hconj
  have hre : 0 ≤ C - hD.isHermitian.eigenvalues i := by
    exact_mod_cast (posSemidef_diagonal_iff.mp hE) i
  linarith

/-- Explicit spectral sum formula for the resolvent trace of a nonnegative real diagonal matrix. -/
theorem trace_mul_kroneckerResolventR_re_diagonal_ofReal {ιR : Type u} [Fintype ιR]
    [DecidableEq ιR] {lam : ιR → ℝ} {c : ℝ} (hlam : ∀ i, 0 ≤ lam i) (hc : 0 ≤ c) :
    ((diagonal fun i ↦ (lam i : ℂ)) *
      kroneckerResolventR (diagonal fun i ↦ (lam i : ℂ)) c).trace.re =
      ∑ i, lam i / (1 + c * lam i) := by
  have h1 : 1 + (c : ℂ) • diagonal (fun i ↦ (lam i : ℂ)) =
      diagonal (fun i ↦ ((1 + c * lam i : ℝ) : ℂ)) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  have hres : kroneckerResolventR (diagonal fun i ↦ (lam i : ℂ)) c =
      diagonal fun i ↦ (((1 + c * lam i)⁻¹ : ℝ) : ℂ) := by
    rw [kroneckerResolventR_def]; refine inv_eq_right_inv ?_; rw [h1, diagonal_mul_diagonal]
    ext i j; by_cases hij : i = j
    · subst hij
      have hne : (1 : ℂ) + (c : ℂ) * (lam i : ℂ) ≠ 0 := by
        exact_mod_cast (by nlinarith [hlam i] : 0 < 1 + c * lam i).ne'
      simp [hne]
    · simp [hij]
  rw [hres, diagonal_mul_diagonal, trace_diagonal]
  have hsum : (∑ i, (lam i : ℂ) * (((1 + c * lam i)⁻¹ : ℝ) : ℂ)) =
      ((∑ i, lam i / (1 + c * lam i) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [div_eq_mul_inv]
  rw [hsum, Complex.ofReal_re]
variable {ιR : Type u} {ιT : Type v}
  [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
/-- Receive third-order resolvent trace parameter `η_R` at the canonical Kronecker fixed point. -/
noncomputable def kroneckerEtaR (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α t : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RR RT α t
  α * ((RR * kroneckerResolventR RR (t * p.2)) ^ 3).trace.re

/-- Definitional expansion of `kroneckerEtaR`. -/
theorem kroneckerEtaR_def (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α t : ℝ) :
    kroneckerEtaR RR RT α t =
      α * ((RR * kroneckerResolventR RR (t * (kroneckerFixedPoint RR RT α t).2)) ^ 3).trace.re :=
  by rfl

/-- Transmit third-order resolvent trace parameter `η_T` at the canonical Kronecker fixed point. -/
noncomputable def kroneckerEtaT (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α t : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RR RT α t
  α * ((RT * kroneckerResolventR RT (t * p.1)) ^ 3).trace.re

/-- Definitional expansion of `kroneckerEtaT`. -/
theorem kroneckerEtaT_def (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α t : ℝ) :
    kroneckerEtaT RR RT α t =
      α * ((RT * kroneckerResolventR RT (t * (kroneckerFixedPoint RR RT α t).1)) ^ 3).trace.re :=
  by rfl

/-- At `t = 0`, `kroneckerDetEquiv` vanishes identically. -/
@[simp] theorem kroneckerDetEquiv_zero (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α : ℝ) :
    kroneckerDetEquiv RR RT α 0 = 0 := by simp [kroneckerDetEquiv_def]

/-- At `t = 0`, `kroneckerVariance` vanishes identically. -/
@[simp] theorem kroneckerVariance_zero (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α : ℝ) :
    kroneckerVariance RR RT α 0 = 0 := by simp [kroneckerVariance_def]

section CanonicalSpectral
variable {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ} {α t : ℝ}
  (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0) (hα : 0 < α)
include hRR hRR_ne hRT hRT_ne hα
/-- Spectral sum formula for the first component of `kroneckerFixedPoint`. -/
theorem kroneckerFixedPoint_fst_eq_sum (ht : 0 < t) :
    (kroneckerFixedPoint RR RT α t).1 = α * ∑ i, hRR.isHermitian.eigenvalues i /
      (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i) := by
  rw [kroneckerFixedPoint_fst_eq hRR hRR_ne hRT hRT_ne hα ht, trace_mul_kroneckerResolventR_re hRR
    (mul_pos ht (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht)).le]

/-- Spectral sum formula for the second component of `kroneckerFixedPoint`. -/
theorem kroneckerFixedPoint_snd_eq_sum (ht : 0 < t) :
    (kroneckerFixedPoint RR RT α t).2 = α * ∑ j, hRT.isHermitian.eigenvalues j /
      (1 + t * (kroneckerFixedPoint RR RT α t).1 * hRT.isHermitian.eigenvalues j) := by
  rw [kroneckerFixedPoint_snd_eq hRR hRR_ne hRT hRT_ne hα ht, trace_mul_kroneckerResolventR_re hRT
    (mul_pos ht (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht)).le]

/-- Spectral sum formula for `kroneckerGammaR`. -/
theorem kroneckerGammaR_eq_sum (ht : 0 < t) :
    kroneckerGammaR RR RT α t = α * ∑ i, (hRR.isHermitian.eigenvalues i /
      (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i)) ^ 2 := by
  rw [kroneckerGammaR_def, trace_mul_kroneckerResolventR_sq_re hRR
    (mul_pos ht (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht)).le]

/-- Spectral sum formula for `kroneckerGammaT`. -/
theorem kroneckerGammaT_eq_sum (ht : 0 < t) :
    kroneckerGammaT RR RT α t = α * ∑ j, (hRT.isHermitian.eigenvalues j /
      (1 + t * (kroneckerFixedPoint RR RT α t).1 * hRT.isHermitian.eigenvalues j)) ^ 2 := by
  rw [kroneckerGammaT_def, trace_mul_kroneckerResolventR_sq_re hRT
    (mul_pos ht (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht)).le]

/-- Spectral sum formula for `kroneckerEtaR`. -/
theorem kroneckerEtaR_eq_sum (ht : 0 < t) :
    kroneckerEtaR RR RT α t = α * ∑ i, (hRR.isHermitian.eigenvalues i /
      (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i)) ^ 3 := by
  rw [kroneckerEtaR_def, trace_mul_kroneckerResolventR_pow_re hRR
    (mul_pos ht (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht)).le 3]

/-- Spectral sum formula for `kroneckerEtaT`. -/
theorem kroneckerEtaT_eq_sum (ht : 0 < t) :
    kroneckerEtaT RR RT α t = α * ∑ j, (hRT.isHermitian.eigenvalues j /
      (1 + t * (kroneckerFixedPoint RR RT α t).1 * hRT.isHermitian.eigenvalues j)) ^ 3 := by
  rw [kroneckerEtaT_def, trace_mul_kroneckerResolventR_pow_re hRT
    (mul_pos ht (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht)).le 3]

/-- Strict positivity of `kroneckerEtaR` under the canonical hypotheses. -/
theorem kroneckerEtaR_pos (ht : 0 < t) : 0 < kroneckerEtaR RR RT α t := by
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
  rw [kroneckerEtaR_eq_sum hRR hRR_ne hRT hRT_ne hα ht]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRR hRR_ne
  exact mul_pos hα (Finset.sum_pos'
    (fun i _ ↦ pow_nonneg (div_nonneg (hRR.eigenvalues_nonneg i)
      (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos ht hft])) 3)
    ⟨i₀, Finset.mem_univ i₀, pow_pos (div_pos hi₀ (by nlinarith [mul_pos ht hft])) 3⟩)

/-- Strict positivity of `kroneckerEtaT` under the canonical hypotheses. -/
theorem kroneckerEtaT_pos (ht : 0 < t) : 0 < kroneckerEtaT RR RT α t := by
  have hswap : kroneckerEtaT RR RT α t = kroneckerEtaR RT RR α t := by
    rw [kroneckerEtaT_def, kroneckerEtaR_def,
      kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα ht]; rfl
  rw [hswap]; exact kroneckerEtaR_pos hRT hRT_ne hRR hRR_ne hα ht

/-- Nonnegativity of `kroneckerDetEquiv` for all `0 ≤ t`. -/
theorem kroneckerDetEquiv_nonneg (ht : 0 ≤ t) : 0 ≤ kroneckerDetEquiv RR RT α t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact (kroneckerDetEquiv_pos hRR hRR_ne hRT hRT_ne hα ht_pos).le

/-- Nonnegativity of `kroneckerVariance` for all `0 ≤ t`. -/
theorem kroneckerVariance_nonneg (ht : 0 ≤ t) : 0 ≤ kroneckerVariance RR RT α t := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp
  · exact (kroneckerVariance_pos hRR hRR_ne hRT hRT_ne hα ht_pos).le

end CanonicalSpectral
end SpectralAndEta

/-! ### 2. Uniform Bounds, Strict Contraction, and Perturbation Stability on `(0, ρ]` -/

section UniformBounds
variable {ιR : Type u} {ιT : Type v}
  [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
private lemma ne_zero_of_mean_pos {ι : Type u} [Fintype ι] {A : Matrix ι ι ℂ} {c : ℝ}
    (hc : 0 < c) (hmean : c ≤ A.trace.re / (Fintype.card ι : ℝ)) : A ≠ 0 := by
  intro hA; rw [hA, trace_zero, Complex.zero_re, zero_div] at hmean; linarith

private lemma mean_le_upper {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {a c C α : ℝ} (hA : A.PosSemidef) (ha : 0 < a) (hα : 0 < α)
    (hcard_lo : a ≤ (Fintype.card ι : ℝ) * α)
    (hlam_hi : ∀ i, hA.isHermitian.eigenvalues i ≤ C)
    (hmean : c ≤ A.trace.re / (Fintype.card ι : ℝ)) : c ≤ C := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by nlinarith
  have hsum : A.trace.re ≤ (Fintype.card ι : ℝ) * C := by
    rw [trace_re_eq_sum_eigenvalues hA]
    exact (Finset.sum_le_sum fun i _ ↦ hlam_hi i).trans (by simp)
  exact hmean.trans ((div_le_iff₀ hcard_pos).mpr (by linarith))

private lemma alpha_sum_eigenvalues_ge {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {a c α : ℝ} (hA : A.PosSemidef) (ha : 0 < a) (hc : 0 < c) (hα : 0 < α)
    (hcard_lo : a ≤ (Fintype.card ι : ℝ) * α)
    (hmean : c ≤ A.trace.re / (Fintype.card ι : ℝ)) :
    a * c ≤ α * ∑ i, hA.isHermitian.eigenvalues i := by
  have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by nlinarith
  rw [← trace_re_eq_sum_eigenvalues hA]
  have h1 : c * (Fintype.card ι : ℝ) ≤ A.trace.re := (le_div_iff₀ hcard_pos).mp hmean
  calc a * c ≤ ((Fintype.card ι : ℝ) * α) * c := mul_le_mul_of_nonneg_right hcard_lo hc.le
    _ = α * (c * (Fintype.card ι : ℝ)) := by ring
    _ ≤ α * A.trace.re := mul_le_mul_of_nonneg_left h1 hα.le

private lemma eta_lt_upper {a b c C U : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hcC : c ≤ C)
    (hU : 0 < U) : a * c / (1 + U) ^ 2 < b * C := by
  have h1 : 1 < (1 + U) ^ 2 := by nlinarith
  have h2 : a * c ≤ b * C := mul_le_mul hab hcC hc.le (by linarith)
  have hbC : 0 < b * C := mul_pos (by linarith) (by linarith)
  exact (div_lt_iff₀ (by positivity)).mpr (by nlinarith)

private lemma theta_half_props {ηR ηT M_R M_T : ℝ} (hηR : 0 < ηR) (hηT : 0 < ηT)
    (hR_lt : ηR < M_R) (hT_lt : ηT < M_T) :
    let θ := (1 - ηR / M_R) * (1 - ηT / M_T)
    let θ' := (1 - ηR / (2 * M_R)) * (1 - ηT / (2 * M_T))
    0 < θ' ∧ θ' < 1 ∧ θ ≤ θ' := by
  intro θ θ'
  have hMR : 0 < M_R := lt_trans hηR hR_lt; have hMT : 0 < M_T := lt_trans hηT hT_lt
  have hR1 : ηR / (2 * M_R) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hT1 : ηT / (2 * M_T) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hR_pos : 0 < ηR / (2 * M_R) := div_pos hηR (by linarith)
  have hT_pos : 0 < ηT / (2 * M_T) := div_pos hηT (by linarith)
  have hleR : 1 - ηR / M_R ≤ 1 - ηR / (2 * M_R) := by
    linarith [div_le_div_of_nonneg_left hηR.le hMR (by linarith : M_R ≤ 2 * M_R)]
  have hleT : 1 - ηT / M_T ≤ 1 - ηT / (2 * M_T) := by
    linarith [div_le_div_of_nonneg_left hηT.le hMT (by linarith : M_T ≤ 2 * M_T)]
  have hfacT_nn : 0 ≤ 1 - ηT / M_T := by linarith [(div_lt_one hMT).mpr hT_lt]
  exact ⟨mul_pos (by linarith) (by linarith), by nlinarith,
    mul_le_mul hleR hleT hfacT_nn (by linarith)⟩

private lemma sq_contraction_of_four {t γRβ γTβ γRf γTf γHatR γHatT θ' : ℝ}
    (hγRβ : 0 ≤ γRβ) (hγRf : 0 ≤ γRf) (hγTf : 0 ≤ γTf) (hθ' : 0 < θ')
    (hCS_R : γHatR ^ 2 ≤ γRβ * γRf) (hCS_T : γHatT ^ 2 ≤ γTβ * γTf)
    (hβ : t ^ 2 * γRβ * γTβ ≤ θ') (hfp : t ^ 2 * γRf * γTf ≤ θ') :
    t ^ 2 * γHatR * γHatT ≤ θ' := by
  have hsq : (t ^ 2 * γHatR * γHatT) ^ 2 ≤ θ' ^ 2 := by
    calc (t ^ 2 * γHatR * γHatT) ^ 2 = t ^ 4 * (γHatR ^ 2 * γHatT ^ 2) := by ring
      _ ≤ t ^ 4 * ((γRβ * γRf) * (γTβ * γTf)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCS_R hCS_T (sq_nonneg _) (mul_nonneg hγRβ hγRf)) (by positivity)
      _ = (t ^ 2 * γRβ * γTβ) * (t ^ 2 * γRf * γTf) := by ring
      _ ≤ θ' * θ' := mul_le_mul hβ hfp (by positivity) hθ'.le
      _ = θ' ^ 2 := by ring
  by_contra hgt; push Not at hgt; nlinarith

private lemma sum_resolvent_sub_sq_eq {ι : Type*} [Fintype ι] {lam : ι → ℝ} {c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hc : 0 ≤ c) :
    (∑ i, lam i / (1 + c * lam i)) - c * (∑ i, (lam i / (1 + c * lam i)) ^ 2) =
      ∑ i, lam i / (1 + c * lam i) ^ 2 := by
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hne : 1 + c * lam i ≠ 0 := (by nlinarith [hlam i] : 0 < 1 + c * lam i).ne'
  field_simp [hne]; ring

private lemma sum_resolvent_diff_eq {ι : Type*} [Fintype ι] {lam : ι → ℝ} {c₁ c₂ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    (∑ i, lam i / (1 + c₁ * lam i)) - (∑ i, lam i / (1 + c₂ * lam i)) =
      -(c₁ - c₂) * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) := by
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : 1 + c₁ * lam i ≠ 0 := (by nlinarith [hlam i] : 0 < 1 + c₁ * lam i).ne'
  have h2 : 1 + c₂ * lam i ≠ 0 := (by nlinarith [hlam i] : 0 < 1 + c₂ * lam i).ne'
  rw [div_sub_div _ _ h1 h2, ← mul_div_assoc]; congr 1; ring

private lemma mixed_sum_sq_le {ι : Type*} [Fintype ι] {lam : ι → ℝ} {α c₁ c₂ : ℝ} :
    (α * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i))) ^ 2 ≤
      (α * ∑ i, (lam i / (1 + c₁ * lam i)) ^ 2) *
        (α * ∑ i, (lam i / (1 + c₂ * lam i)) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
    (f := fun i ↦ lam i / (1 + c₁ * lam i)) (g := fun i ↦ lam i / (1 + c₂ * lam i))
  have hsum : ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) =
      ∑ i, (lam i / (1 + c₁ * lam i)) * (lam i / (1 + c₂ * lam i)) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [div_mul_div_comm, sq]
  have hmul := mul_le_mul_of_nonneg_left hcs (sq_nonneg α)
  rw [hsum]; linarith [show (α * ∑ i, (lam i / (1 + c₁ * lam i)) *
      (lam i / (1 + c₂ * lam i))) ^ 2 = α ^ 2 * (∑ i, (lam i / (1 + c₁ * lam i)) *
        (lam i / (1 + c₂ * lam i))) ^ 2 by ring,
    show α ^ 2 * ((∑ i, (lam i / (1 + c₁ * lam i)) ^ 2) *
      (∑ i, (lam i / (1 + c₂ * lam i)) ^ 2)) = (α * ∑ i, (lam i / (1 + c₁ * lam i)) ^ 2) *
        (α * ∑ i, (lam i / (1 + c₂ * lam i)) ^ 2) by ring]

private lemma mixed_sum_bounds {ι : Type u} [Fintype ι] {lam : ι → ℝ} {α b C c₁ c₂ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hlam_hi : ∀ i, lam i ≤ C) (hα : 0 < α) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (hcard_hi : (Fintype.card ι : ℝ) * α ≤ b) :
    0 ≤ α * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) ∧
      α * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) ≤ b * C ^ 2 := by
  refine ⟨mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _)
    (mul_nonneg (by nlinarith [hlam i]) (by nlinarith [hlam i]))), ?_⟩
  have hsum : ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) ≤
      (Fintype.card ι : ℝ) * C ^ 2 :=
    (Finset.sum_le_sum fun i _ ↦ by
      have ha : 1 ≤ 1 + c₁ * lam i := by nlinarith [hlam i]
      have hb : 1 ≤ 1 + c₂ * lam i := by nlinarith [hlam i]
      exact (div_le_self (sq_nonneg _) (by nlinarith)).trans
        (sq_le_sq' (by linarith [hlam i, hlam_hi i]) (hlam_hi i))).trans (by simp)
  calc α * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i))
      ≤ α * ((Fintype.card ι : ℝ) * C ^ 2) := mul_le_mul_of_nonneg_left hsum hα.le
    _ = ((Fintype.card ι : ℝ) * α) * C ^ 2 := by ring
    _ ≤ b * C ^ 2 := mul_le_mul_of_nonneg_right hcard_hi (sq_nonneg _)

private lemma resolvent_sub_sq_ge_eta {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {α c a c_mean C U : ℝ}
    (hA : A.PosSemidef) (ha : 0 < a) (hc_mean : 0 < c_mean) (hα : 0 < α)
    (hc_nn : 0 ≤ c) (hc_le : c ≤ U) (hcard_lo : a ≤ (Fintype.card ι : ℝ) * α)
    (hlam_hi : ∀ i, hA.isHermitian.eigenvalues i ≤ C)
    (hmean : c_mean ≤ A.trace.re / (Fintype.card ι : ℝ)) :
    a * c_mean / (1 + U * C) ^ 2 ≤
      α * (∑ i, hA.isHermitian.eigenvalues i / (1 + c * hA.isHermitian.eigenvalues i)) -
      c * (α * ∑ i, (hA.isHermitian.eigenvalues i /
        (1 + c * hA.isHermitian.eigenvalues i)) ^ 2) := by
  have hC_pos : 0 < C := lt_of_lt_of_le hc_mean (mean_le_upper hA ha hα hcard_lo hlam_hi hmean)
  have hU_nn : 0 ≤ U := le_trans hc_nn hc_le
  have heq : α * (∑ i, hA.isHermitian.eigenvalues i / (1 + c * hA.isHermitian.eigenvalues i)) -
      c * (α * ∑ i, (hA.isHermitian.eigenvalues i / (1 + c * hA.isHermitian.eigenvalues i)) ^ 2) =
      α * ∑ i, hA.isHermitian.eigenvalues i / (1 + c * hA.isHermitian.eigenvalues i) ^ 2 := by
    linarith [congrArg (α * ·) (sum_resolvent_sub_sq_eq hA.eigenvalues_nonneg hc_nn)]
  rw [heq]
  have hsum : (∑ i, hA.isHermitian.eigenvalues i) / (1 + U * C) ^ 2 ≤
      ∑ i, hA.isHermitian.eigenvalues i / (1 + c * hA.isHermitian.eigenvalues i) ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 0 < 1 + c * hA.isHermitian.eigenvalues i := by nlinarith [hA.eigenvalues_nonneg i]
    have h2 : 1 + c * hA.isHermitian.eigenvalues i ≤ 1 + U * C := by
      linarith [mul_le_mul hc_le (hlam_hi i) (hA.eigenvalues_nonneg i) hU_nn]
    exact div_le_div_of_nonneg_left (hA.eigenvalues_nonneg i) (sq_pos_of_pos h1)
      (sq_le_sq' (by linarith) h2)
  have htr := alpha_sum_eigenvalues_ge hA ha hc_mean hα hcard_lo hmean
  calc a * c_mean / (1 + U * C) ^ 2
      ≤ (α * ∑ i, hA.isHermitian.eigenvalues i) / (1 + U * C) ^ 2 :=
        div_le_div_of_nonneg_right htr (sq_nonneg _)
    _ = α * ((∑ i, hA.isHermitian.eigenvalues i) / (1 + U * C) ^ 2) := by ring
    _ ≤ α * ∑ i, hA.isHermitian.eigenvalues i / (1 + c * hA.isHermitian.eigenvalues i) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum hα.le

private lemma perturb_half_contraction {ι : Type u} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} {α t a b c_mean C U β₁ β₂ ε : ℝ}
    (hA : A.PosSemidef) (ha : 0 < a) (hc_mean : 0 < c_mean) (hα : 0 < α)
    (ht : 0 < t) (hcard_lo : a ≤ (Fintype.card ι : ℝ) * α)
    (hcard_hi : (Fintype.card ι : ℝ) * α ≤ b)
    (hlam_hi : ∀ i, hA.isHermitian.eigenvalues i ≤ C)
    (hmean : c_mean ≤ A.trace.re / (Fintype.card ι : ℝ))
    (hβ₂_nn : 0 ≤ β₂) (htβ₂_le : t * β₂ ≤ U) (hβ₁_hi : β₁ ≤ b * C)
    (hres : |β₁ - α * (A * kroneckerResolventR A (t * β₂)).trace.re| ≤ ε)
    (hε_le : ε ≤ a * c_mean / (1 + U * C) ^ 2 / 2) :
    let η := a * c_mean / (1 + U * C) ^ 2
    0 < β₁ ∧ t * β₂ * (α * ∑ i, (hA.isHermitian.eigenvalues i /
      (1 + t * β₂ * hA.isHermitian.eigenvalues i)) ^ 2) ≤ (1 - η / (2 * b * C)) * β₁ := by
  intro η
  have hb_pos : 0 < b := lt_of_lt_of_le ha (hcard_lo.trans hcard_hi)
  have hC_pos : 0 < C := lt_of_lt_of_le hc_mean (mean_le_upper hA ha hα hcard_lo hlam_hi hmean)
  have hU_nn : 0 ≤ U := le_trans (mul_nonneg ht.le hβ₂_nn) htβ₂_le
  have hη_pos : 0 < η := div_pos (mul_pos ha hc_mean) (sq_pos_of_pos (by nlinarith))
  have hsub : η ≤ α * (∑ i, hA.isHermitian.eigenvalues i /
      (1 + t * β₂ * hA.isHermitian.eigenvalues i)) -
      t * β₂ * (α * ∑ i, (hA.isHermitian.eigenvalues i /
        (1 + t * β₂ * hA.isHermitian.eigenvalues i)) ^ 2) :=
    resolvent_sub_sq_ge_eta hA ha hc_mean hα (mul_nonneg ht.le hβ₂_nn) htβ₂_le
      hcard_lo hlam_hi hmean
  rw [trace_mul_kroneckerResolventR_re hA (mul_nonneg ht.le hβ₂_nn)] at hres
  set γ := α * ∑ i, (hA.isHermitian.eigenvalues i / (1 + t * β₂ * hA.isHermitian.eigenvalues i)) ^ 2
  have hγ_nn : 0 ≤ γ := mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hβ₁_pos : 0 < β₁ := by
    linarith [(abs_le.mp hres).1, mul_nonneg (mul_nonneg ht.le hβ₂_nn) hγ_nn]
  have h2bC_pos : 0 < 2 * b * C := by positivity
  have hfrac : η / (2 * b * C) * β₁ ≤ η / 2 := by
    have h1 := mul_le_mul_of_nonneg_left hβ₁_hi (div_nonneg hη_pos.le h2bC_pos.le)
    have h2 : η / (2 * b * C) * (b * C) = η / 2 := by
      have hne : b * C ≠ 0 := (mul_pos hb_pos hC_pos).ne'; field_simp [hne]
    linarith
  have hε_le' : ε ≤ η / 2 := hε_le
  exact ⟨hβ₁_pos, by linarith [(abs_le.mp hres).1]⟩

private lemma diff_bound_of_linear {q θ' c M d e₁ e₂ ε : ℝ}
    (hlin : (1 - q) * d = e₁ - c * e₂) (hq : q ≤ θ') (hθ' : θ' < 1)
    (hc_nn : 0 ≤ c) (hc_le : c ≤ M) (he₁ : |e₁| ≤ ε) (he₂ : |e₂| ≤ ε) (hε : 0 ≤ ε) :
    |d| ≤ ((1 + M) / (1 - θ')) * ε := by
  have hΔ_pos : 0 < 1 - θ' := sub_pos.mpr hθ'; have hΔ_le : 1 - θ' ≤ 1 - q := by linarith
  have hnum : |e₁ - c * e₂| ≤ (1 + M) * ε := by
    calc |e₁ - c * e₂| ≤ |e₁| + |c * e₂| := abs_sub _ _
      _ = |e₁| + c * |e₂| := by rw [abs_mul, abs_of_nonneg hc_nn]
      _ ≤ ε + c * ε := add_le_add he₁ (mul_le_mul_of_nonneg_left he₂ hc_nn)
      _ ≤ ε + M * ε := add_le_add le_rfl (mul_le_mul_of_nonneg_right hc_le hε)
      _ = (1 + M) * ε := by ring
  have hprod : (1 - θ') * |d| ≤ (1 + M) * ε := by
    calc (1 - θ') * |d| ≤ (1 - q) * |d| := mul_le_mul_of_nonneg_right hΔ_le (abs_nonneg _)
      _ = |(1 - q) * d| := by rw [abs_mul, abs_of_pos (lt_of_lt_of_le hΔ_pos hΔ_le)]
      _ = |e₁ - c * e₂| := by rw [hlin]
      _ ≤ (1 + M) * ε := hnum
  rw [div_mul_eq_mul_div, le_div_iff₀ hΔ_pos]; linarith

/-- Uniform upper bound `f(t) ≤ b₁ * C_R` for `t > 0`. -/
theorem kroneckerFixedPoint_fst_le {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ}
    {α t b₁ C_R : ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef)
    (hRT_ne : RT ≠ 0) (hα : 0 < α) (ht : 0 < t)
    (hcardR_hi : (Fintype.card ιR : ℝ) * α ≤ b₁)
    (hlamR_hi : ∀ i, hRR.isHermitian.eigenvalues i ≤ C_R) :
    (kroneckerFixedPoint RR RT α t).1 ≤ b₁ * C_R := by
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
  have hCR : 0 ≤ C_R := by
    obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRR hRR_ne
    linarith [hlamR_hi i₀]
  rw [kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα ht]
  have hsum : ∑ i, hRR.isHermitian.eigenvalues i /
      (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i) ≤
      (Fintype.card ιR : ℝ) * C_R :=
    (Finset.sum_le_sum fun i _ ↦ (div_le_self (hRR.eigenvalues_nonneg i)
      (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos ht hft])).trans (hlamR_hi i)).trans (by simp)
  calc α * ∑ i, hRR.isHermitian.eigenvalues i /
          (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i)
      ≤ α * ((Fintype.card ιR : ℝ) * C_R) := mul_le_mul_of_nonneg_left hsum hα.le
    _ = ((Fintype.card ιR : ℝ) * α) * C_R := by ring
    _ ≤ b₁ * C_R := mul_le_mul_of_nonneg_right hcardR_hi hCR

/-- Uniform upper bound `ft(t) ≤ b₂ * C_T` for `t > 0`. -/
theorem kroneckerFixedPoint_snd_le {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ}
    {α t b₂ C_T : ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef)
    (hRT_ne : RT ≠ 0) (hα : 0 < α) (ht : 0 < t)
    (hcardT_hi : (Fintype.card ιT : ℝ) * α ≤ b₂)
    (hlamT_hi : ∀ j, hRT.isHermitian.eigenvalues j ≤ C_T) :
    (kroneckerFixedPoint RR RT α t).2 ≤ b₂ * C_T := by
  have h := kroneckerFixedPoint_fst_le hRT hRT_ne hRR hRR_ne hα ht hcardT_hi hlamT_hi
  rwa [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα ht] at h

/-- Uniform positive lower bound on `f(t)` for `t ∈ (0, ρ]`. -/
theorem kroneckerFixedPoint_fst_ge {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ}
    {α t a₁ b₂ C_R C_T c_R ρ : ℝ} (hRR : RR.PosSemidef) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
    (ha₁ : 0 < a₁) (hcR : 0 < c_R) (hα : 0 < α) (ht : t ∈ Set.Ioc 0 ρ)
    (hcardR_lo : a₁ ≤ (Fintype.card ιR : ℝ) * α) (hcardT_hi : (Fintype.card ιT : ℝ) * α ≤ b₂)
    (hlamR_hi : ∀ i, hRR.isHermitian.eigenvalues i ≤ C_R)
    (hlamT_hi : ∀ j, hRT.isHermitian.eigenvalues j ≤ C_T)
    (hmeanR : c_R ≤ RR.trace.re / (Fintype.card ιR : ℝ)) :
    a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ≤ (kroneckerFixedPoint RR RT α t).1 := by
  have hRR_ne := ne_zero_of_mean_pos hcR hmeanR
  have hft_le := kroneckerFixedPoint_snd_le hRR hRR_ne hRT hRT_ne hα ht.1 hcardT_hi hlamT_hi
  have hft_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht.1
  have hCR_pos : 0 < C_R := lt_of_lt_of_le hcR (mean_le_upper hRR ha₁ hα hcardR_lo hlamR_hi hmeanR)
  have hCT_pos : 0 < C_T := by
    obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRT hRT_ne
    exact lt_of_lt_of_le hj₀ (hlamT_hi j₀)
  have hb₂_pos : 0 < b₂ := by
    obtain ⟨j₀, _⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRT hRT_ne
    have : (0 : ℝ) < (Fintype.card ιT : ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨j₀⟩)
    nlinarith
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ht.1 ht.2
  have hden_pos : 0 < 1 + ρ * (b₂ * C_T) * C_R := by positivity
  rw [kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1]
  have hsum : (∑ i, hRR.isHermitian.eigenvalues i) / (1 + ρ * (b₂ * C_T) * C_R) ≤
      ∑ i, hRR.isHermitian.eigenvalues i /
        (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i) := by
    rw [Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 : 0 < 1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i := by
      nlinarith [hRR.eigenvalues_nonneg i, mul_pos ht.1 hft_pos]
    have h2 : 1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i ≤
        1 + ρ * (b₂ * C_T) * C_R := by
      have hp1 := mul_le_mul ht.2 hft_le hft_pos.le hρ_pos.le
      linarith [mul_le_mul hp1 (hlamR_hi i) (hRR.eigenvalues_nonneg i) (by positivity)]
    exact div_le_div_of_nonneg_left (hRR.eigenvalues_nonneg i) h1 h2
  have htr := alpha_sum_eigenvalues_ge hRR ha₁ hcR hα hcardR_lo hmeanR
  calc a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R)
      ≤ (α * ∑ i, hRR.isHermitian.eigenvalues i) / (1 + ρ * (b₂ * C_T) * C_R) :=
        div_le_div_of_nonneg_right htr hden_pos.le
    _ = α * ((∑ i, hRR.isHermitian.eigenvalues i) / (1 + ρ * (b₂ * C_T) * C_R)) := by ring
    _ ≤ α * ∑ i, hRR.isHermitian.eigenvalues i /
          (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i) :=
        mul_le_mul_of_nonneg_left hsum hα.le

/-- Uniform positive lower bound on `ft(t)` for `t ∈ (0, ρ]`. -/
theorem kroneckerFixedPoint_snd_ge {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ}
    {α t a₂ b₁ C_R C_T c_T ρ : ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef)
    (ha₂ : 0 < a₂) (hcT : 0 < c_T) (hα : 0 < α) (ht : t ∈ Set.Ioc 0 ρ)
    (hcardT_lo : a₂ ≤ (Fintype.card ιT : ℝ) * α) (hcardR_hi : (Fintype.card ιR : ℝ) * α ≤ b₁)
    (hlamT_hi : ∀ j, hRT.isHermitian.eigenvalues j ≤ C_T)
    (hlamR_hi : ∀ i, hRR.isHermitian.eigenvalues i ≤ C_R)
    (hmeanT : c_T ≤ RT.trace.re / (Fintype.card ιT : ℝ)) :
    a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ≤ (kroneckerFixedPoint RR RT α t).2 := by
  have hRT_ne := ne_zero_of_mean_pos hcT hmeanT
  have h := kroneckerFixedPoint_fst_ge hRT hRR hRR_ne ha₂ hcT hα ht
    hcardT_lo hcardR_hi hlamT_hi hlamR_hi hmeanT
  rwa [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα ht.1] at h

section UniformSystem
variable {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ}
  {α t a₁ b₁ a₂ b₂ C_R C_T c_R c_T ρ : ℝ}
  (hRR : RR.PosSemidef) (hRT : RT.PosSemidef)
  (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (hcR : 0 < c_R) (hcT : 0 < c_T) (hα : 0 < α)
  (ht : t ∈ Set.Ioc 0 ρ)
  (hcardR_lo : a₁ ≤ (Fintype.card ιR : ℝ) * α) (hcardR_hi : (Fintype.card ιR : ℝ) * α ≤ b₁)
  (hcardT_lo : a₂ ≤ (Fintype.card ιT : ℝ) * α) (hcardT_hi : (Fintype.card ιT : ℝ) * α ≤ b₂)
  (hlamR_hi : ∀ i, hRR.isHermitian.eigenvalues i ≤ C_R)
  (hlamT_hi : ∀ j, hRT.isHermitian.eigenvalues j ≤ C_T)
  (hmeanR : c_R ≤ RR.trace.re / (Fintype.card ιR : ℝ))
  (hmeanT : c_T ≤ RT.trace.re / (Fintype.card ιT : ℝ))
include hRR hRT ha₁ ha₂ hcR hcT hα ht hcardR_lo hcardR_hi hcardT_lo hcardT_hi
  hlamR_hi hlamT_hi hmeanR hmeanT
/-- **Uniform strict contraction** `t ^ 2 * γR * γT ≤ θ < 1` on `t ∈ (0, ρ]`, with explicit
constant `θ` depending only on the uniform spectral and aspect-ratio bounds. -/
theorem sq_mul_kroneckerGamma_le_uniform :
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ := (1 - ηR / (b₁ * C_R)) * (1 - ηT / (b₂ * C_T))
    t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t ≤ θ ∧ θ < 1 := by
  intro ηR ηT θ
  have hRR_ne := ne_zero_of_mean_pos hcR hmeanR; have hRT_ne := ne_zero_of_mean_pos hcT hmeanT
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ht.1 ht.2
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hcR_le := mean_le_upper hRR ha₁ hα hcardR_lo hlamR_hi hmeanR
  have hcT_le := mean_le_upper hRT ha₂ hα hcardT_lo hlamT_hi hmeanT
  have hCR_pos : 0 < C_R := lt_of_lt_of_le hcR hcR_le
  have hCT_pos : 0 < C_T := lt_of_lt_of_le hcT hcT_le
  have hf_pos := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht.1
  have hft_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht.1
  have hf_le := kroneckerFixedPoint_fst_le hRR hRR_ne hRT hRT_ne hα ht.1 hcardR_hi hlamR_hi
  have hft_le := kroneckerFixedPoint_snd_le hRR hRR_ne hRT hRT_ne hα ht.1 hcardT_hi hlamT_hi
  have hγT_pos := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα ht.1
  have hηR_pos : 0 < ηR := by positivity
  have hηT_pos : 0 < ηT := by positivity
  have hηR_lt : ηR < b₁ * C_R :=
    eta_lt_upper ha₁ (hcardR_lo.trans hcardR_hi) hcR hcR_le (by positivity)
  have hηT_lt : ηT < b₂ * C_T :=
    eta_lt_upper ha₂ (hcardT_lo.trans hcardT_hi) hcT hcT_le (by positivity)
  have hfacR_pos : 0 < 1 - ηR / (b₁ * C_R) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηR_lt)
  have hfacT_pos : 0 < 1 - ηT / (b₂ * C_T) := sub_pos.mpr ((div_lt_one (by positivity)).mpr hηT_lt)
  have hθ_lt : θ < 1 := by
    nlinarith [sub_lt_self 1 (by positivity : 0 < ηR / (b₁ * C_R)),
      sub_lt_self 1 (by positivity : 0 < ηT / (b₂ * C_T))]
  have hsubR := resolvent_sub_sq_ge_eta hRR ha₁ hcR hα (mul_pos ht.1 hft_pos).le
    (mul_le_mul ht.2 hft_le hft_pos.le hρ_pos.le) hcardR_lo hlamR_hi hmeanR
  rw [← kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1,
    ← kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1] at hsubR
  have hsubT := resolvent_sub_sq_ge_eta hRT ha₂ hcT hα (mul_pos ht.1 hf_pos).le
    (mul_le_mul ht.2 hf_le hf_pos.le hρ_pos.le) hcardT_lo hlamT_hi hmeanT
  rw [← kroneckerFixedPoint_snd_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1,
    ← kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1] at hsubT
  have hR_bound : t * (kroneckerFixedPoint RR RT α t).2 * kroneckerGammaR RR RT α t ≤
      (1 - ηR / (b₁ * C_R)) * (kroneckerFixedPoint RR RT α t).1 := by
    have h1 := mul_le_mul_of_nonneg_left hf_le (div_nonneg hηR_pos.le (mul_pos hb₁_pos hCR_pos).le)
    rw [div_mul_cancel₀ _ (mul_pos hb₁_pos hCR_pos).ne'] at h1; change ηR ≤ _ at hsubR; linarith
  have hT_bound : t * (kroneckerFixedPoint RR RT α t).1 * kroneckerGammaT RR RT α t ≤
      (1 - ηT / (b₂ * C_T)) * (kroneckerFixedPoint RR RT α t).2 := by
    have h1 := mul_le_mul_of_nonneg_left hft_le (div_nonneg hηT_pos.le (mul_pos hb₂_pos hCT_pos).le)
    rw [div_mul_cancel₀ _ (mul_pos hb₂_pos hCT_pos).ne'] at h1; change ηT ≤ _ at hsubT; linarith
  have hprod := mul_le_mul hR_bound hT_bound
    (mul_nonneg (mul_nonneg ht.1.le hf_pos.le) hγT_pos.le) (mul_pos hfacR_pos hf_pos).le
  have hrewL : (t * (kroneckerFixedPoint RR RT α t).2 * kroneckerGammaR RR RT α t) *
      (t * (kroneckerFixedPoint RR RT α t).1 * kroneckerGammaT RR RT α t) =
      ((kroneckerFixedPoint RR RT α t).1 * (kroneckerFixedPoint RR RT α t).2) *
        (t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t) := by ring
  have hrewR : ((1 - ηR / (b₁ * C_R)) * (kroneckerFixedPoint RR RT α t).1) *
      ((1 - ηT / (b₂ * C_T)) * (kroneckerFixedPoint RR RT α t).2) =
      ((kroneckerFixedPoint RR RT α t).1 * (kroneckerFixedPoint RR RT α t).2) * θ := by ring
  rw [hrewL, hrewR] at hprod
  exact ⟨le_of_mul_le_mul_left hprod (mul_pos hf_pos hft_pos), hθ_lt⟩

/-- Uniform upper bound on `kroneckerVariance` on `t ∈ (0, ρ]`. -/
theorem kroneckerVariance_le_uniform :
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ := (1 - ηR / (b₁ * C_R)) * (1 - ηT / (b₂ * C_T))
    kroneckerVariance RR RT α t ≤ -Real.log (1 - θ) := by
  intro ηR ηT θ
  obtain ⟨hle, hθ_lt⟩ := sq_mul_kroneckerGamma_le_uniform hRR hRT ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hlamR_hi hlamT_hi hmeanR hmeanT
  rw [kroneckerVariance_def]
  linarith [Real.log_le_log (by linarith) (by linarith :
    1 - θ ≤ 1 - t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t)]

/-- Uniform strict contraction for the mixed resolvent bilinear parameters arising from an
approximate fixed-point pair `(β₁, β₂)`. -/
theorem kroneckerFixedPoint_perturb_contraction {β₁ β₂ ε : ℝ}
    (hβ₁_nonneg : 0 ≤ β₁) (hβ₂_nonneg : 0 ≤ β₂)
    (hβ₁_hi : β₁ ≤ b₁ * C_R) (hβ₂_hi : β₂ ≤ b₂ * C_T)
    (hres₁ : |β₁ - α * (RR * kroneckerResolventR RR (t * β₂)).trace.re| ≤ ε)
    (hres₂ : |β₂ - α * (RT * kroneckerResolventR RT (t * β₁)).trace.re| ≤ ε)
    (hε_le : ε ≤ min (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2)
      (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2)) :
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
    let γHatR := α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
      ((1 + t * β₂ * hRR.isHermitian.eigenvalues i) *
        (1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i))
    let γHatT := α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2 /
      ((1 + t * β₁ * hRT.isHermitian.eigenvalues j) *
        (1 + t * (kroneckerFixedPoint RR RT α t).1 * hRT.isHermitian.eigenvalues j))
    t ^ 2 * γHatR * γHatT ≤ θ' ∧ θ' < 1 := by
  intro ηR ηT θ' γHatR γHatT
  have hRR_ne := ne_zero_of_mean_pos hcR hmeanR; have hRT_ne := ne_zero_of_mean_pos hcT hmeanT
  have hρ_pos : 0 < ρ := lt_of_lt_of_le ht.1 ht.2
  have hb₁_pos : 0 < b₁ := lt_of_lt_of_le ha₁ (hcardR_lo.trans hcardR_hi)
  have hb₂_pos : 0 < b₂ := lt_of_lt_of_le ha₂ (hcardT_lo.trans hcardT_hi)
  have hcR_le := mean_le_upper hRR ha₁ hα hcardR_lo hlamR_hi hmeanR
  have hcT_le := mean_le_upper hRT ha₂ hα hcardT_lo hlamT_hi hmeanT
  have hCR_pos : 0 < C_R := lt_of_lt_of_le hcR hcR_le
  have hCT_pos : 0 < C_T := lt_of_lt_of_le hcT hcT_le
  have hηR_pos : 0 < ηR := by positivity
  have hηT_pos : 0 < ηT := by positivity
  have hηR_lt : ηR < b₁ * C_R :=
    eta_lt_upper ha₁ (hcardR_lo.trans hcardR_hi) hcR hcR_le (by positivity)
  have hηT_lt : ηT < b₂ * C_T :=
    eta_lt_upper ha₂ (hcardT_lo.trans hcardT_hi) hcT hcT_le (by positivity)
  obtain ⟨hθ'_pos, hθ'_lt, hθ_le⟩ := theta_half_props hηR_pos hηT_pos hηR_lt hηT_lt
  have hθ'_eq : (1 - ηR / (2 * (b₁ * C_R))) * (1 - ηT / (2 * (b₂ * C_T))) = θ' := by
    dsimp only [θ']; ring
  rw [hθ'_eq] at hθ'_pos hθ'_lt hθ_le
  obtain ⟨hfp_le, _⟩ := sq_mul_kroneckerGamma_le_uniform hRR hRT ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hlamR_hi hlamT_hi hmeanR hmeanT
  obtain ⟨hβ₁_pos, hRβ⟩ := perturb_half_contraction hRR ha₁ hcR hα ht.1 hcardR_lo hcardR_hi
    hlamR_hi hmeanR hβ₂_nonneg (mul_le_mul ht.2 hβ₂_hi hβ₂_nonneg hρ_pos.le) hβ₁_hi hres₁
    (hε_le.trans (min_le_left _ _))
  obtain ⟨hβ₂_pos, hTβ⟩ := perturb_half_contraction hRT ha₂ hcT hα ht.1 hcardT_lo hcardT_hi
    hlamT_hi hmeanT hβ₁_nonneg (mul_le_mul ht.2 hβ₁_hi hβ₁_nonneg hρ_pos.le) hβ₂_hi hres₂
    (hε_le.trans (min_le_right _ _))
  set γRβ := α * ∑ i, (hRR.isHermitian.eigenvalues i /
    (1 + t * β₂ * hRR.isHermitian.eigenvalues i)) ^ 2
  set γTβ := α * ∑ j, (hRT.isHermitian.eigenvalues j /
    (1 + t * β₁ * hRT.isHermitian.eigenvalues j)) ^ 2
  have hγRβ_nn : 0 ≤ γRβ := mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hγTβ_nn : 0 ≤ γTβ := mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hfacR'_nn : 0 ≤ 1 - ηR / (2 * b₁ * C_R) := by
    have : ηR / (2 * b₁ * C_R) < 1 := (div_lt_one (by positivity)).mpr (by linarith); linarith
  have hβ_contr : t ^ 2 * γRβ * γTβ ≤ θ' := by
    have hprod := mul_le_mul hRβ hTβ
      (mul_nonneg (mul_nonneg ht.1.le hβ₁_pos.le) hγTβ_nn) (mul_nonneg hfacR'_nn hβ₁_pos.le)
    have hrewL : (t * β₂ * γRβ) * (t * β₁ * γTβ) = (β₁ * β₂) * (t ^ 2 * γRβ * γTβ) := by ring
    have hrewR : ((1 - ηR / (2 * b₁ * C_R)) * β₁) * ((1 - ηT / (2 * b₂ * C_T)) * β₂) =
        (β₁ * β₂) * θ' := by ring
    rw [hrewL, hrewR] at hprod; exact le_of_mul_le_mul_left hprod (mul_pos hβ₁_pos hβ₂_pos)
  have hCS_R : γHatR ^ 2 ≤ γRβ * kroneckerGammaR RR RT α t := by
    rw [kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1]; exact mixed_sum_sq_le
  have hCS_T : γHatT ^ 2 ≤ γTβ * kroneckerGammaT RR RT α t := by
    rw [kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1]; exact mixed_sum_sq_le
  exact ⟨sq_contraction_of_four hγRβ_nn
      (kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα ht.1).le
      (kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα ht.1).le hθ'_pos hCS_R hCS_T
      hβ_contr (hfp_le.trans hθ_le), hθ'_lt⟩

/-- **Perturbation stability of the Kronecker fixed-point system**: any approximate solution
`(β₁, β₂)` with residual `≤ ε ≤ min (ηR / 2) (ηT / 2)` lies within `O(ε)` of
`kroneckerFixedPoint RR RT α t` with explicit uniform Lipschitz constants. -/
theorem kroneckerFixedPoint_perturb_bound {β₁ β₂ ε : ℝ}
    (hβ₁_nonneg : 0 ≤ β₁) (hβ₂_nonneg : 0 ≤ β₂)
    (hβ₁_hi : β₁ ≤ b₁ * C_R) (hβ₂_hi : β₂ ≤ b₂ * C_T)
    (hres₁ : |β₁ - α * (RR * kroneckerResolventR RR (t * β₂)).trace.re| ≤ ε)
    (hres₂ : |β₂ - α * (RT * kroneckerResolventR RT (t * β₁)).trace.re| ≤ ε)
    (hε_nonneg : 0 ≤ ε)
    (hε_le : ε ≤ min (a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2 / 2)
      (a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2 / 2)) :
    let ηR := a₁ * c_R / (1 + ρ * (b₂ * C_T) * C_R) ^ 2
    let ηT := a₂ * c_T / (1 + ρ * (b₁ * C_R) * C_T) ^ 2
    let θ' := (1 - ηR / (2 * b₁ * C_R)) * (1 - ηT / (2 * b₂ * C_T))
    θ' < 1 ∧
      |β₁ - (kroneckerFixedPoint RR RT α t).1| ≤ ((1 + ρ * b₁ * C_R ^ 2) / (1 - θ')) * ε ∧
      |β₂ - (kroneckerFixedPoint RR RT α t).2| ≤ ((1 + ρ * b₂ * C_T ^ 2) / (1 - θ')) * ε := by
  intro ηR ηT θ'
  have hRR_ne := ne_zero_of_mean_pos hcR hmeanR; have hRT_ne := ne_zero_of_mean_pos hcT hmeanT
  have hf_pos := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht.1
  have hft_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht.1
  obtain ⟨hcontr, hθ'_lt⟩ := kroneckerFixedPoint_perturb_contraction hRR hRT ha₁ ha₂ hcR hcT hα ht
    hcardR_lo hcardR_hi hcardT_lo hcardT_hi hlamR_hi hlamT_hi hmeanR hmeanT
    hβ₁_nonneg hβ₂_nonneg hβ₁_hi hβ₂_hi hres₁ hres₂ hε_le
  set f := (kroneckerFixedPoint RR RT α t).1; set ft := (kroneckerFixedPoint RR RT α t).2
  set γHatR := α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
    ((1 + t * β₂ * hRR.isHermitian.eigenvalues i) * (1 + t * ft * hRR.isHermitian.eigenvalues i))
  set γHatT := α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2 /
    ((1 + t * β₁ * hRT.isHermitian.eigenvalues j) * (1 + t * f * hRT.isHermitian.eigenvalues j))
  set e₁ := β₁ - α * (RR * kroneckerResolventR RR (t * β₂)).trace.re
  set e₂ := β₂ - α * (RT * kroneckerResolventR RT (t * β₁)).trace.re
  have hdiff₁ : β₁ - f = -t * γHatR * (β₂ - ft) + e₁ := by
    have hmul := congrArg (α * ·) (sum_resolvent_diff_eq hRR.eigenvalues_nonneg
      (mul_nonneg ht.1.le hβ₂_nonneg) (mul_pos ht.1 hft_pos).le)
    rw [mul_sub, ← trace_mul_kroneckerResolventR_re hRR (mul_nonneg ht.1.le hβ₂_nonneg),
      ← kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1] at hmul
    linarith [show α * (RR * kroneckerResolventR RR (t * β₂)).trace.re - f =
      -t * γHatR * (β₂ - ft) by rw [hmul]; ring]
  have hdiff₂ : β₂ - ft = -t * γHatT * (β₁ - f) + e₂ := by
    have hmul := congrArg (α * ·) (sum_resolvent_diff_eq hRT.eigenvalues_nonneg
      (mul_nonneg ht.1.le hβ₁_nonneg) (mul_pos ht.1 hf_pos).le)
    rw [mul_sub, ← trace_mul_kroneckerResolventR_re hRT (mul_nonneg ht.1.le hβ₁_nonneg),
      ← kroneckerFixedPoint_snd_eq_sum hRR hRR_ne hRT hRT_ne hα ht.1] at hmul
    linarith [show α * (RT * kroneckerResolventR RT (t * β₁)).trace.re - ft =
      -t * γHatT * (β₁ - f) by rw [hmul]; ring]
  have hlin₁ : (1 - t ^ 2 * γHatR * γHatT) * (β₁ - f) = e₁ - t * γHatR * e₂ := by
    linear_combination hdiff₁ - t * γHatR * hdiff₂
  have hlin₂ : (1 - t ^ 2 * γHatR * γHatT) * (β₂ - ft) = e₂ - t * γHatT * e₁ := by
    linear_combination hdiff₂ - t * γHatT * hdiff₁
  obtain ⟨hγR_nn, hγR_le⟩ := mixed_sum_bounds hRR.eigenvalues_nonneg hlamR_hi hα
    (mul_nonneg ht.1.le hβ₂_nonneg) (mul_pos ht.1 hft_pos).le hcardR_hi
  obtain ⟨hγT_nn, hγT_le⟩ := mixed_sum_bounds hRT.eigenvalues_nonneg hlamT_hi hα
    (mul_nonneg ht.1.le hβ₁_nonneg) (mul_pos ht.1 hf_pos).le hcardT_hi
  have hρ_nn : 0 ≤ ρ := (lt_of_lt_of_le ht.1 ht.2).le
  exact ⟨hθ'_lt,
    diff_bound_of_linear hlin₁ hcontr hθ'_lt (mul_nonneg ht.1.le hγR_nn)
      ((mul_le_mul ht.2 hγR_le hγR_nn hρ_nn).trans_eq (by ring)) hres₁ hres₂ hε_nonneg,
    diff_bound_of_linear hlin₂ hcontr hθ'_lt (mul_nonneg ht.1.le hγT_nn)
      ((mul_le_mul ht.2 hγT_le hγT_nn hρ_nn).trans_eq (by ring)) hres₂ hres₁ hε_nonneg⟩

end UniformSystem
end UniformBounds

/-! ### 3. Continuity at `0⁺`, Differentiability on `(0, ∞)`, and Exact Derivatives -/

section Calculus
private lemma tendsto_finset_sum_real {ι α : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {b : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (b i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, b i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma continuousWithinAt_Icc_zero_of_tendsto {f : ℝ → ℝ} {ρ : ℝ} (c : ℝ)
    (hf0 : f 0 = c) (hgt : Tendsto f (𝓝[>] 0) (𝓝 c)) :
    ContinuousWithinAt f (Set.Icc 0 ρ) 0 := by
  rw [ContinuousWithinAt, hf0]
  have hsub : 𝓝[Set.Icc 0 ρ] (0 : ℝ) ≤ 𝓝[Set.Ioi (0 : ℝ) ∪ {0}] (0 : ℝ) :=
    nhdsWithin_mono 0 fun x hx ↦ hx.1.lt_or_eq.imp id Eq.symm
  refine Tendsto.mono_left ?_ hsub
  rw [nhdsWithin_union, nhdsWithin_singleton]
  exact tendsto_sup.mpr ⟨hgt, by rw [← hf0]; exact tendsto_pure_nhds f 0⟩

private lemma tendsto_mixed_sum {ι : Type*} [Fintype ι] {lam : ι → ℝ} {g : ℝ → ℝ} {α t c : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hg : ContinuousAt g t) (htc : 0 ≤ t * c) (hgt : g t = c) :
    Tendsto (fun s ↦ α * ∑ i, lam i ^ 2 / ((1 + s * g s * lam i) * (1 + t * c * lam i))) (𝓝 t)
      (𝓝 (α * ∑ i, (lam i / (1 + t * c * lam i)) ^ 2)) := by
  have hsum : Tendsto (fun s ↦ ∑ i, lam i ^ 2 / ((1 + s * g s * lam i) * (1 + t * c * lam i)))
      (𝓝 t) (𝓝 (∑ i, lam i ^ 2 / ((1 + t * c * lam i) * (1 + t * c * lam i)))) :=
    tendsto_finset_sum_real Finset.univ fun i _ ↦ by
      have h1 : 0 < 1 + t * c * lam i := by nlinarith [hlam i]
      have hg' : Tendsto g (𝓝 t) (𝓝 c) := hgt ▸ hg.tendsto
      exact tendsto_const_nhds.div
        (((tendsto_const_nhds.add ((tendsto_id.mul hg').mul tendsto_const_nhds)).mul
          tendsto_const_nhds)) (mul_ne_zero h1.ne' h1.ne')
  have hmul := (tendsto_const_nhds (x := α)).mul hsum
  have heq : ∑ i, lam i ^ 2 / ((1 + t * c * lam i) * (1 + t * c * lam i)) =
      ∑ i, (lam i / (1 + t * c * lam i)) ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [div_pow, sq (1 + t * c * lam i)]
  rwa [heq] at hmul

private lemma slope_eq_of_linear {d x y c₁ c₂ : ℝ} (hd : d ≠ 0) (hc : c₁ ≠ 0)
    (h : d * x = -c₁ * y * c₂) : -(y / d) * c₂ = x / c₁ := by
  field_simp [hd, hc]; linear_combination -h

private lemma hasDerivAt_sum_log_one_add {ι : Type*} [Fintype ι] {lam : ι → ℝ} {u : ℝ → ℝ}
    {u' t : ℝ} (hlam : ∀ i, 0 ≤ lam i) (hu : HasDerivAt u u' t) (hut : 0 ≤ u t) :
    HasDerivAt (fun s ↦ ∑ i, Real.log (1 + u s * lam i))
      (u' * ∑ i, lam i / (1 + u t * lam i)) t := by
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    ((hu.mul_const (lam i)).const_add 1).log (by nlinarith [hlam i] : 0 < 1 + u t * lam i).ne'
  convert h using 1
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring

private lemma mixed_sum_nn_le_sq {ι : Type*} [Fintype ι] {lam : ι → ℝ} {α c₁ c₂ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hα : 0 < α) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    0 ≤ α * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) ∧
      α * ∑ i, lam i ^ 2 / ((1 + c₁ * lam i) * (1 + c₂ * lam i)) ≤ α * ∑ i, lam i ^ 2 :=
  ⟨mul_nonneg hα.le (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _)
    (mul_nonneg (by nlinarith [hlam i]) (by nlinarith [hlam i]))),
   mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ div_le_self (sq_nonneg _)
    (by
      have h1 : 1 ≤ 1 + c₁ * lam i := by nlinarith [hlam i]
      have h2 : 1 ≤ 1 + c₂ * lam i := by nlinarith [hlam i]
      nlinarith)) hα.le⟩
variable {ιR : Type u} {ιT : Type v}
  [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]
  {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ} {α : ℝ}
  (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0) (hα : 0 < α)
include hRR hRR_ne hRT hRT_ne hα
private lemma fst_le_alpha_trace {s : ℝ} (hs : 0 < s) :
    (kroneckerFixedPoint RR RT α s).1 ≤ α * RR.trace.re := by
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hs
  rw [kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα hs, trace_re_eq_sum_eigenvalues hRR]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ div_le_self
    (hRR.eigenvalues_nonneg i) (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos hs hft])) hα.le

private lemma snd_le_alpha_trace {s : ℝ} (hs : 0 < s) :
    (kroneckerFixedPoint RR RT α s).2 ≤ α * RT.trace.re := by
  have h := fst_le_alpha_trace hRT hRT_ne hRR hRR_ne hα hs
  rwa [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα hs] at h

/-- Right-hand limit `f(s) → α * Re Tr(RR)` as `s → 0⁺`. -/
theorem tendsto_kroneckerFixedPoint_fst_nhdsGT_zero :
    Tendsto (fun s ↦ (kroneckerFixedPoint RR RT α s).1) (𝓝[>] 0) (𝓝 (α * RR.trace.re)) := by
  set C : ℝ := α * (α * RT.trace.re) * ∑ i, hRR.isHermitian.eigenvalues i ^ 2
  have hlo : Tendsto (fun s : ℝ ↦ α * RR.trace.re - C * s) (𝓝[>] 0) (𝓝 (α * RR.trace.re)) := by
    simpa using (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_id) :
      Tendsto (fun s : ℝ ↦ α * RR.trace.re - C * s) (𝓝 0)
        (𝓝 (α * RR.trace.re - C * 0))).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo tendsto_const_nhds ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have hft_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hs
    have hft_le := snd_le_alpha_trace hRR hRR_ne hRT hRT_ne hα hs
    rw [kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα hs, trace_re_eq_sum_eigenvalues hRR]
    have hsub : (∑ i, hRR.isHermitian.eigenvalues i) - (∑ i, hRR.isHermitian.eigenvalues i /
          (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i)) =
        s * (kroneckerFixedPoint RR RT α s).2 * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
          (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne : 1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i ≠ 0 :=
        (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos hs hft_pos] :
          0 < 1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i).ne'
      rw [sub_div' hne, ← mul_div_assoc]; congr 1; ring
    have hsum_le : ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
        (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i) ≤
        ∑ i, hRR.isHermitian.eigenvalues i ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ div_le_self (sq_nonneg _)
        (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos hs hft_pos])
    have h1 : α * ((∑ i, hRR.isHermitian.eigenvalues i) - ∑ i, hRR.isHermitian.eigenvalues i /
        (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i)) ≤ C * s := by
      rw [hsub]
      calc α * (s * (kroneckerFixedPoint RR RT α s).2 * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
              (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i))
          ≤ α * (s * (α * RT.trace.re) * ∑ i, hRR.isHermitian.eigenvalues i ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul_of_nonneg_left hft_le hs.le) hsum_le
              (Finset.sum_nonneg fun i _ ↦ div_nonneg (sq_nonneg _)
                (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos hs hft_pos]))
              (mul_nonneg hs.le (le_trans hft_pos.le hft_le))) hα.le
        _ = C * s := by ring
    linarith
  · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    exact fst_le_alpha_trace hRR hRR_ne hRT hRT_ne hα hs

/-- Right-hand limit `ft(s) → α * Re Tr(RT)` as `s → 0⁺`. -/
theorem tendsto_kroneckerFixedPoint_snd_nhdsGT_zero :
    Tendsto (fun s ↦ (kroneckerFixedPoint RR RT α s).2) (𝓝[>] 0) (𝓝 (α * RT.trace.re)) := by
  refine (tendsto_kroneckerFixedPoint_fst_nhdsGT_zero hRT hRT_ne hRR hRR_ne hα).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  rw [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα hs]; rfl

/-- Right-hand limit `kroneckerDetEquiv RR RT α s → 0` as `s → 0⁺`. -/
theorem tendsto_kroneckerDetEquiv_nhdsGT_zero :
    Tendsto (fun s ↦ kroneckerDetEquiv RR RT α s) (𝓝[>] 0) (𝓝 0) := by
  have hf := tendsto_kroneckerFixedPoint_fst_nhdsGT_zero hRR hRR_ne hRT hRT_ne hα
  have hft := tendsto_kroneckerFixedPoint_snd_nhdsGT_zero hRR hRR_ne hRT hRT_ne hα
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hsf : Tendsto (fun s ↦ s * (kroneckerFixedPoint RR RT α s).1) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul hf
  have hsft : Tendsto (fun s ↦ s * (kroneckerFixedPoint RR RT α s).2) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul hft
  have hsumT : Tendsto (fun s ↦ ∑ j, Real.log
      (1 + s * (kroneckerFixedPoint RR RT α s).1 * hRT.isHermitian.eigenvalues j))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum_real Finset.univ fun j _ ↦
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.add (hsf.mul tendsto_const_nhds) :
          Tendsto (fun s ↦ 1 + s * (kroneckerFixedPoint RR RT α s).1 *
            hRT.isHermitian.eigenvalues j) (𝓝[>] 0) (𝓝 1))
  have hsumR : Tendsto (fun s ↦ ∑ i, Real.log
      (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i))
      (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_finset_sum_real Finset.univ fun i _ ↦
      (Real.continuousAt_log one_ne_zero).tendsto.comp
        (by simpa using tendsto_const_nhds.add (hsft.mul tendsto_const_nhds) :
          Tendsto (fun s ↦ 1 + s * (kroneckerFixedPoint RR RT α s).2 *
            hRR.isHermitian.eigenvalues i) (𝓝[>] 0) (𝓝 1))
  have hall : Tendsto (fun s ↦
      (∑ j, Real.log (1 + s * (kroneckerFixedPoint RR RT α s).1 * hRT.isHermitian.eigenvalues j)) +
      (∑ i, Real.log (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i)) -
      (s / α) * (kroneckerFixedPoint RR RT α s).1 * (kroneckerFixedPoint RR RT α s).2)
      (𝓝[>] 0) (𝓝 0) := by
    simpa using (hsumT.add hsumR).sub (((hid.div_const α).mul hf).mul hft)
  refine hall.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  exact (kroneckerDetEquiv_eq_sum hRR hRR_ne hRT hRT_ne hα hs).symm

/-- Right-hand limit `kroneckerVariance RR RT α s → 0` as `s → 0⁺`. -/
theorem tendsto_kroneckerVariance_nhdsGT_zero :
    Tendsto (fun s ↦ kroneckerVariance RR RT α s) (𝓝[>] 0) (𝓝 0) := by
  set GR := α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2
  set GT := α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2
  have hprod0 : Tendsto
      (fun s ↦ s ^ 2 * kroneckerGammaR RR RT α s * kroneckerGammaT RR RT α s)
      (𝓝[>] 0) (𝓝 0) := by
    have hhi : Tendsto (fun s : ℝ ↦ s ^ 2 * GR * GT) (𝓝[>] 0) (𝓝 0) := by
      simpa using (((tendsto_id.pow 2).mul tendsto_const_nhds).mul tendsto_const_nhds :
        Tendsto (fun s : ℝ ↦ s ^ 2 * GR * GT) (𝓝 0) (𝓝 (0 ^ 2 * GR * GT))).mono_left
        nhdsWithin_le_nhds
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hhi ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hγR := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hs
      have hγT := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα hs; positivity
    · filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
      have hf := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hs
      have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hs
      have hγR_le : kroneckerGammaR RR RT α s ≤ GR := by
        rw [kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα hs]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hα.le
        have h1 : 1 ≤ 1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i :=
          by nlinarith [hRR.eigenvalues_nonneg i, mul_pos hs hft]
        rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
      have hγT_le : kroneckerGammaT RR RT α s ≤ GT := by
        rw [kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα hs]
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) hα.le
        have h1 : 1 ≤ 1 + s * (kroneckerFixedPoint RR RT α s).1 * hRT.isHermitian.eigenvalues j :=
          by nlinarith [hRT.eigenvalues_nonneg j, mul_pos hs hf]
        rw [div_pow]; exact div_le_self (sq_nonneg _) (by nlinarith)
      have hγR_pos := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hs
      have hγT_pos := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα hs
      nlinarith [mul_le_mul hγR_le hγT_le hγT_pos.le (le_trans hγR_pos.le hγR_le), sq_nonneg s]
  have h1 : Tendsto (fun s ↦ 1 - s ^ 2 * kroneckerGammaR RR RT α s * kroneckerGammaT RR RT α s)
      (𝓝[>] 0) (𝓝 1) := by simpa using tendsto_const_nhds.sub hprod0
  exact (by simpa using ((Real.continuousAt_log one_ne_zero).tendsto.comp h1).neg :
    Tendsto (fun s ↦ -Real.log (1 - s ^ 2 * kroneckerGammaR RR RT α s * kroneckerGammaT RR RT α s))
      (𝓝[>] 0) (𝓝 0)).congr fun s ↦ (kroneckerVariance_def RR RT α s).symm

private lemma diff_linear_identity {s t : ℝ} (hs : 0 < s) (ht : 0 < t) :
    let p_s := kroneckerFixedPoint RR RT α s
    let p_t := kroneckerFixedPoint RR RT α t
    let A := α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
      ((1 + s * p_s.2 * hRR.isHermitian.eigenvalues i) *
        (1 + t * p_t.2 * hRR.isHermitian.eigenvalues i))
    let B := α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2 /
      ((1 + s * p_s.1 * hRT.isHermitian.eigenvalues j) *
        (1 + t * p_t.1 * hRT.isHermitian.eigenvalues j))
    (1 - s * t * A * B) * (p_s.1 - p_t.1) = -(s - t) * (p_s.2 - t * p_t.1 * B) * A ∧
      s * t * A * B ≤
        Real.sqrt (t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t) := by
  intro p_s p_t A B
  have hfs := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hs
  have hfts := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hs
  have hft := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht
  have hftt := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
  have heq1 : p_s.1 - p_t.1 = -(s * p_s.2 - t * p_t.2) * A := by
    have hmul := congrArg (α * ·) (sum_resolvent_diff_eq hRR.eigenvalues_nonneg
      (mul_pos hs hfts).le (mul_pos ht hftt).le)
    rw [mul_sub, ← kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα hs,
      ← kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα ht] at hmul; rw [hmul]; ring
  have heq2 : p_s.2 - p_t.2 = -(s * p_s.1 - t * p_t.1) * B := by
    have hmul := congrArg (α * ·) (sum_resolvent_diff_eq hRT.eigenvalues_nonneg
      (mul_pos hs hfs).le (mul_pos ht hft).le)
    rw [mul_sub, ← kroneckerFixedPoint_snd_eq_sum hRR hRR_ne hRT hRT_ne hα hs,
      ← kroneckerFixedPoint_snd_eq_sum hRR hRR_ne hRT hRT_ne hα ht] at hmul; rw [hmul]; ring
  have hlin : (1 - s * t * A * B) * (p_s.1 - p_t.1) = -(s - t) * (p_s.2 - t * p_t.1 * B) * A := by
    linear_combination heq1 - t * A * heq2
  have hCS_A : A ^ 2 ≤ kroneckerGammaR RR RT α s * kroneckerGammaR RR RT α t := by
    rw [kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα hs,
      kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα ht]; exact mixed_sum_sq_le
  have hCS_B : B ^ 2 ≤ kroneckerGammaT RR RT α s * kroneckerGammaT RR RT α t := by
    rw [kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα hs,
      kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα ht]; exact mixed_sum_sq_le
  have hγRs := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hs
  have hγRt := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα ht
  have hγTt := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα ht
  have hqs := sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα hs
  have hsq : (s * t * A * B) ^ 2 ≤
    t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t := by
    calc (s * t * A * B) ^ 2 = s ^ 2 * t ^ 2 * (A ^ 2 * B ^ 2) := by ring
      _ ≤ s ^ 2 * t ^ 2 * ((kroneckerGammaR RR RT α s * kroneckerGammaR RR RT α t) *
            (kroneckerGammaT RR RT α s * kroneckerGammaT RR RT α t)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hCS_A hCS_B (sq_nonneg _) (mul_pos hγRs hγRt).le) (by positivity)
      _ = (s ^ 2 * kroneckerGammaR RR RT α s * kroneckerGammaT RR RT α s) *
            (t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t) := by ring
      _ ≤ 1 * (t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t) :=
          mul_le_mul_of_nonneg_right hqs.le (by positivity)
      _ = t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t := one_mul _
  have hA_nn : 0 ≤ A :=
    (mixed_sum_nn_le_sq hRR.eigenvalues_nonneg hα (mul_pos hs hfts).le (mul_pos ht hftt).le).1
  have hB_nn : 0 ≤ B :=
    (mixed_sum_nn_le_sq hRT.eigenvalues_nonneg hα (mul_pos hs hfs).le (mul_pos ht hft).le).1
  have hAB_nn : 0 ≤ s * t * A * B := by positivity
  exact ⟨hlin, by rw [← Real.sqrt_sq hAB_nn]; exact Real.sqrt_le_sqrt hsq⟩

/-- Continuity of the first component `s ↦ (kroneckerFixedPoint RR RT α s).1` at every `t > 0`. -/
theorem continuousAt_kroneckerFixedPoint_fst {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ (kroneckerFixedPoint RR RT α s).1) t := by
  set q := t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t
  have hsqrt_lt : Real.sqrt q < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht
  have hden_pos : 0 < 1 - Real.sqrt q := sub_pos.mpr hsqrt_lt
  set GR := α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2
  set GT := α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2
  set MT := α * RT.trace.re
  set L := (MT + t * (kroneckerFixedPoint RR RT α t).1 * GT) * GR / (1 - Real.sqrt q)
  have hGR_nn : 0 ≤ GR := mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hGT_nn : 0 ≤ GT := mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hlip : ∀ s : ℝ, 0 < s →
      |(kroneckerFixedPoint RR RT α s).1 - (kroneckerFixedPoint RR RT α t).1| ≤ L * |s - t| := by
    intro s hs
    obtain ⟨hlin, hcontr⟩ := diff_linear_identity hRR hRR_ne hRT hRT_ne hα hs ht
    set p_s := kroneckerFixedPoint RR RT α s; set p_t := kroneckerFixedPoint RR RT α t
    set A := α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
      ((1 + s * p_s.2 * hRR.isHermitian.eigenvalues i) *
        (1 + t * p_t.2 * hRR.isHermitian.eigenvalues i))
    set B := α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2 /
      ((1 + s * p_s.1 * hRT.isHermitian.eigenvalues j) *
        (1 + t * p_t.1 * hRT.isHermitian.eigenvalues j))
    have hfs := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hs
    have hfts := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hs
    have hft := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht
    have hftt := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
    obtain ⟨hA_nn, hA_le⟩ := mixed_sum_nn_le_sq hRR.eigenvalues_nonneg hα (mul_pos hs hfts).le
      (mul_pos ht hftt).le
    obtain ⟨hB_nn, hB_le⟩ := mixed_sum_nn_le_sq hRT.eigenvalues_nonneg hα (mul_pos hs hfs).le
      (mul_pos ht hft).le
    have hMT_le := snd_le_alpha_trace hRR hRR_ne hRT hRT_ne hα hs
    have hmid : |p_s.2 - t * p_t.1 * B| ≤ MT + t * p_t.1 * GT := by
      calc |p_s.2 - t * p_t.1 * B| ≤ |p_s.2| + |t * p_t.1 * B| := abs_sub _ _
        _ = p_s.2 + t * p_t.1 * B := by rw [abs_of_pos hfts, abs_of_nonneg (by positivity)]
        _ ≤ MT + t * p_t.1 * GT := by nlinarith [mul_pos ht hft]
    have hnum : |-(s - t) * (p_s.2 - t * p_t.1 * B) * A| ≤
        (MT + t * p_t.1 * GT) * GR * |s - t| := by
      have hMT_nn : 0 ≤ MT := le_trans hfts.le hMT_le
      calc |-(s - t) * (p_s.2 - t * p_t.1 * B) * A| = |s - t| * |p_s.2 - t * p_t.1 * B| * A := by
            rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hA_nn]
        _ ≤ |s - t| * (MT + t * p_t.1 * GT) * GR :=
            mul_le_mul (mul_le_mul_of_nonneg_left hmid (abs_nonneg _)) hA_le hA_nn (by positivity)
        _ = (MT + t * p_t.1 * GT) * GR * |s - t| := by ring
    have hden_le : 1 - Real.sqrt q ≤ 1 - s * t * A * B := by linarith
    have hprod : (1 - Real.sqrt q) * |p_s.1 - p_t.1| ≤ (MT + t * p_t.1 * GT) * GR * |s - t| := by
      calc (1 - Real.sqrt q) * |p_s.1 - p_t.1| ≤ (1 - s * t * A * B) * |p_s.1 - p_t.1| :=
            mul_le_mul_of_nonneg_right hden_le (abs_nonneg _)
        _ = |(1 - s * t * A * B) * (p_s.1 - p_t.1)| := by
            rw [abs_mul, abs_of_pos (lt_of_lt_of_le hden_pos hden_le)]
        _ = |-(s - t) * (p_s.2 - t * p_t.1 * B) * A| := by rw [hlin]
        _ ≤ (MT + t * p_t.1 * GT) * GR * |s - t| := hnum
    rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]; linarith
  rw [ContinuousAt, Metric.tendsto_nhds_nhds]; intro ε hε
  have hL_nn : 0 ≤ L := by
    have hMT_pos := lt_of_lt_of_le (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht)
      (snd_le_alpha_trace hRR hRR_ne hRT hRT_ne hα ht)
    have hft := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht; positivity
  refine ⟨min t (ε / (L + 1)), lt_min ht (div_pos hε (by linarith)), fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  have hs_pos : 0 < s := by linarith [(abs_lt.mp (lt_of_lt_of_le hs (min_le_left _ _))).1]
  calc |(kroneckerFixedPoint RR RT α s).1 - (kroneckerFixedPoint RR RT α t).1|
      ≤ L * |s - t| := hlip s hs_pos
    _ ≤ (L + 1) * |s - t| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (L + 1) * (ε / (L + 1)) :=
        mul_lt_mul_of_pos_left (lt_of_lt_of_le hs (min_le_right _ _)) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuity of the second component `s ↦ (kroneckerFixedPoint RR RT α s).2` at every `t > 0`. -/
theorem continuousAt_kroneckerFixedPoint_snd {t : ℝ} (ht : 0 < t) :
    ContinuousAt (fun s ↦ (kroneckerFixedPoint RR RT α s).2) t := by
  refine (continuousAt_kroneckerFixedPoint_fst hRT hRT_ne hRR hRR_ne hα ht).congr ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  rw [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα hs]; rfl

/-- **Exact derivative of the first fixed-point component `f(t)` for `t > 0`.** -/
theorem hasDerivAt_kroneckerFixedPoint_fst {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ (kroneckerFixedPoint RR RT α s).1)
      (-((p.2 - t * p.1 * γT) / Δ) * γR) t := by
  intro p γR γT Δ
  rw [hasDerivAt_iff_tendsto_slope]
  have hf_cont := continuousAt_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα ht
  have hft_cont := continuousAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα ht
  have hfs_pos := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht
  have hfts_pos := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
  let A : ℝ → ℝ := fun s ↦ α * ∑ i, hRR.isHermitian.eigenvalues i ^ 2 /
    ((1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i) *
      (1 + t * p.2 * hRR.isHermitian.eigenvalues i))
  let B : ℝ → ℝ := fun s ↦ α * ∑ j, hRT.isHermitian.eigenvalues j ^ 2 /
    ((1 + s * (kroneckerFixedPoint RR RT α s).1 * hRT.isHermitian.eigenvalues j) *
      (1 + t * p.1 * hRT.isHermitian.eigenvalues j))
  have hA_lim : Tendsto A (𝓝 t) (𝓝 γR) := by
    have h := tendsto_mixed_sum (α :=
      α) hRR.eigenvalues_nonneg hft_cont (mul_pos ht hfts_pos).le rfl
    rwa [← kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα ht] at h
  have hB_lim : Tendsto B (𝓝 t) (𝓝 γT) := by
    have h := tendsto_mixed_sum (α := α) hRT.eigenvalues_nonneg hf_cont (mul_pos ht hfs_pos).le rfl
    rwa [← kroneckerGammaT_eq_sum hRR hRR_ne hRT hRT_ne hα ht] at h
  have hΔ_ne : Δ ≠ 0 := (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht)).ne'
  have hden_lim : Tendsto (fun s ↦ 1 - s * t * A s * B s) (𝓝 t) (𝓝 Δ) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_id.mul (tendsto_const_nhds (x := t))).mul hA_lim).mul hB_lim)
    rwa [show 1 - t * t * γR * γT = Δ by dsimp [Δ]; ring] at h
  have hnum_lim : Tendsto (fun s ↦ (kroneckerFixedPoint RR RT α s).2 - t * p.1 * B s)
      (𝓝 t) (𝓝 (p.2 - t * p.1 * γT)) := hft_cont.tendsto.sub (tendsto_const_nhds.mul hB_lim)
  have hquot_lim : Tendsto
      (fun s ↦ -(((kroneckerFixedPoint RR RT α s).2 - t * p.1 * B s) /
        (1 - s * t * A s * B s)) * A s)
      (𝓝[≠] t) (𝓝 (-((p.2 - t * p.1 * γT) / Δ) * γR)) :=
    (((hnum_lim.div hden_lim hΔ_ne).neg).mul hA_lim).mono_left nhdsWithin_le_nhds
  refine hquot_lim.congr' ?_
  filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht), self_mem_nhdsWithin] with s (hs : 0 < s)
    (hne : s ≠ t)
  obtain ⟨hlin, hcontr⟩ := diff_linear_identity hRR hRR_ne hRT hRT_ne hα hs ht
  have hlin' : (1 - s * t * A s * B s) * ((kroneckerFixedPoint RR RT α s).1 - p.1) =
      -(s - t) * ((kroneckerFixedPoint RR RT α s).2 - t * p.1 * B s) * A s := hlin
  have hcontr' : s * t * A s * B s ≤ Real.sqrt (t ^ 2 * γR * γT) := hcontr
  have hsqrt_lt : Real.sqrt (t ^ 2 * γR * γT) < 1 := by
    rw [Real.sqrt_lt' one_pos]; simpa using sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht
  rw [slope_def_field]
  exact slope_eq_of_linear (by linarith) (sub_ne_zero.mpr hne) hlin'

/-- **Exact derivative of the second fixed-point component `ft(t)` for `t > 0`.** -/
theorem hasDerivAt_kroneckerFixedPoint_snd {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ (kroneckerFixedPoint RR RT α s).2)
      (-((p.1 - t * p.2 * γR) / Δ) * γT) t := by
  intro p γR γT Δ
  have h := hasDerivAt_kroneckerFixedPoint_fst hRT hRT_ne hRR hRR_ne hα ht; dsimp only at h
  have hswap_t := kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα ht
  have hγT_swap := kroneckerGammaT_eq_swap hRR hRR_ne hRT hRT_ne hα ht
  have hγR_swap : kroneckerGammaT RT RR α t = γR :=
    kroneckerGammaT_eq_swap hRT hRT_ne hRR hRR_ne hα ht
  have heq : -(((kroneckerFixedPoint RT RR α t).2 -
      t * (kroneckerFixedPoint RT RR α t).1 * kroneckerGammaT RT RR α t) /
      (1 - t ^ 2 * kroneckerGammaR RT RR α t * kroneckerGammaT RT RR α t)) *
      kroneckerGammaR RT RR α t = -((p.1 - t * p.2 * γR) / Δ) * γT := by
    rw [hswap_t, hγR_swap, ← hγT_swap]; dsimp [p, γR, γT, Δ]; ring
  rw [heq] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  rw [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα hs]; rfl

private lemma hasDerivAt_mul_kroneckerFixedPoint_fst {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ s * (kroneckerFixedPoint RR RT α s).1) ((p.1 - t * p.2 * γR) / Δ) t := by
  intro p γR γT Δ
  have hΔ_ne : 1 - t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t ≠ 0 :=
    (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht)).ne'
  have h := (hasDerivAt_id' t).fun_mul
    (hasDerivAt_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα ht)
  convert h using 1; dsimp only [p, γR, γT, Δ]; field_simp [hΔ_ne]; ring

private lemma hasDerivAt_mul_kroneckerFixedPoint_snd {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ s * (kroneckerFixedPoint RR RT α s).2) ((p.2 - t * p.1 * γT) / Δ) t := by
  intro p γR γT Δ
  have hΔ_ne : 1 - t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t ≠ 0 :=
    (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht)).ne'
  have hΔ_ne' : 1 - t ^ 2 * kroneckerGammaT RR RT α t * kroneckerGammaR RR RT α t ≠ 0 := by
    convert hΔ_ne using 2; ring
  have h := (hasDerivAt_id' t).fun_mul
    (hasDerivAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα ht)
  convert h using 1; dsimp only [p, γR, γT, Δ]; field_simp [hΔ_ne, hΔ_ne']; ring

/-- **Exact derivative of `kroneckerDetEquiv` on `(0, ∞)`** (envelope theorem):
`(d/dt) kroneckerDetEquiv RR RT α t = (1 / α) * f(t) * ft(t)`. -/
theorem hasDerivAt_kroneckerDetEquiv {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s ↦ kroneckerDetEquiv RR RT α s)
      ((1 / α) * (kroneckerFixedPoint RR RT α t).1 * (kroneckerFixedPoint RR RT α t).2) t := by
  set p := kroneckerFixedPoint RR RT α t; set γR := kroneckerGammaR RR RT α t
  set γT := kroneckerGammaT RR RT α t; set Δ := 1 - t ^ 2 * γR * γT
  have hfs := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα ht
  have hfts := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
  have hΔ_ne : 1 - t ^ 2 * γR * γT ≠ 0 :=
    (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht)).ne'
  have hsf := hasDerivAt_mul_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα ht
  have hsft := hasDerivAt_mul_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα ht
  have hft' := hasDerivAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα ht
  have hsumT := hasDerivAt_sum_log_one_add hRT.eigenvalues_nonneg hsf (mul_pos ht hfs).le
  have hsumR := hasDerivAt_sum_log_one_add hRR.eigenvalues_nonneg hsft (mul_pos ht hfts).le
  have hlast : HasDerivAt
      (fun s ↦ (s / α) * (kroneckerFixedPoint RR RT α s).1 * (kroneckerFixedPoint RR RT α s).2)
      ((1 / α) * (((p.1 - t * p.2 * γR) / Δ) * p.2 +
        (t * p.1) * (-((p.1 - t * p.2 * γR) / Δ) * γT))) t :=
    ((hsf.fun_mul hft').const_mul (1 / α)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by ring)
  have hcomb := (hsumT.fun_add hsumR).fun_sub hlast
  have hST : ∑ j, hRT.isHermitian.eigenvalues j / (1 + t * p.1 * hRT.isHermitian.eigenvalues j) =
      p.2 / α := by
    rw [eq_div_iff hα.ne']; linarith [kroneckerFixedPoint_snd_eq_sum hRR hRR_ne hRT hRT_ne hα ht]
  have hSR : ∑ i, hRR.isHermitian.eigenvalues i / (1 + t * p.2 * hRR.isHermitian.eigenvalues i) =
      p.1 / α := by
    rw [eq_div_iff hα.ne']; linarith [kroneckerFixedPoint_fst_eq_sum hRR hRR_ne hRT hRT_ne hα ht]
  have hderiv_eq : ((p.1 - t * p.2 * γR) / Δ) *
        (∑ j, hRT.isHermitian.eigenvalues j / (1 + t * p.1 * hRT.isHermitian.eigenvalues j)) +
      ((p.2 - t * p.1 * γT) / Δ) *
        (∑ i, hRR.isHermitian.eigenvalues i / (1 + t * p.2 * hRR.isHermitian.eigenvalues i)) -
      (1 / α) * (((p.1 - t * p.2 * γR) / Δ) * p.2 +
        (t * p.1) * (-((p.1 - t * p.2 * γR) / Δ) * γT)) = (1 / α) * p.1 * p.2 := by
    rw [hST, hSR]; have hα_ne : α ≠ 0 := hα.ne'; dsimp only [Δ]; field_simp [hα_ne, hΔ_ne]; ring
  rw [hderiv_eq] at hcomb
  refine hcomb.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact kroneckerDetEquiv_eq_sum hRR hRR_ne hRT hRT_ne hα hs

/-- Continuity of `s ↦ kroneckerDetEquiv RR RT α s` on `[0, ρ]`. -/
theorem continuousOn_kroneckerDetEquiv {ρ : ℝ} :
    ContinuousOn (fun s ↦ kroneckerDetEquiv RR RT α s) (Set.Icc 0 ρ) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · exact continuousWithinAt_Icc_zero_of_tendsto 0 (kroneckerDetEquiv_zero RR RT α)
      (tendsto_kroneckerDetEquiv_nhdsGT_zero hRR hRR_ne hRT hRT_ne hα)
  · exact (hasDerivAt_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα
      hs_pos).continuousAt.continuousWithinAt

/-- Continuity of `s ↦ if s = 0 then 0 else kroneckerDetEquiv RR RT α s` on `[0, ρ]`. -/
theorem continuousOn_kroneckerDetEquiv_ite {ρ : ℝ} :
    ContinuousOn (fun s ↦ if s = 0 then 0 else kroneckerDetEquiv RR RT α s) (Set.Icc 0 ρ) := by
  have heq : (fun s ↦ if s = 0 then 0 else kroneckerDetEquiv RR RT α s) =
      fun s ↦ kroneckerDetEquiv RR RT α s := by ext s; split_ifs with h <;> simp [h]
  rw [heq]; exact continuousOn_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα

/-- **Fundamental-theorem integral formula for `kroneckerDetEquiv`**:
`kroneckerDetEquiv RR RT α ρ = ∫ t in (0 : ℝ)..ρ, (1 / α) * f(t) * ft(t)` for `0 ≤ ρ`. -/
theorem kroneckerDetEquiv_eq_integral {ρ : ℝ} (hρ : 0 ≤ ρ) :
    kroneckerDetEquiv RR RT α ρ =
      ∫ t in (0 : ℝ)..ρ,
        (1 / α) * (kroneckerFixedPoint RR RT α t).1 * (kroneckerFixedPoint RR RT α t).2 := by
  let g : ℝ → ℝ := fun t ↦
    (1 / α) * (kroneckerFixedPoint RR RT α t).1 * (kroneckerFixedPoint RR RT α t).2
  let gCont : ℝ → ℝ :=
    fun t ↦ if t = 0 then (1 / α) * (α * RR.trace.re) * (α * RT.trace.re) else g t
  have hgCont : ContinuousOn gCont (Set.Icc 0 ρ) := by
    intro s hs
    rcases hs.1.eq_or_lt with rfl | hs_pos
    · refine continuousWithinAt_Icc_zero_of_tendsto
        ((1 / α) * (α * RR.trace.re) * (α * RT.trace.re)) (by simp [gCont]) ?_
      have hg_lim : Tendsto g (𝓝[>] 0) (𝓝 ((1 / α) * (α * RR.trace.re) * (α * RT.trace.re))) :=
        (tendsto_const_nhds.mul
          (tendsto_kroneckerFixedPoint_fst_nhdsGT_zero hRR hRR_ne hRT hRT_ne hα)).mul
          (tendsto_kroneckerFixedPoint_snd_nhdsGT_zero hRR hRR_ne hRT hRT_ne hα)
      refine hg_lim.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x); simp [gCont, hx.ne']
    · have hcont : ContinuousAt g s :=
        (continuousAt_const.mul
          (continuousAt_kroneckerFixedPoint_fst hRR hRR_ne hRT hRT_ne hα hs_pos)).mul
          (continuousAt_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα hs_pos)
      refine (hcont.congr ?_).continuousWithinAt
      filter_upwards [Ioi_mem_nhds hs_pos] with x (hx : 0 < x); simp [gCont, hx.ne']
  have hint : IntervalIntegrable g volume 0 ρ := by
    refine (hgCont.intervalIntegrable_of_Icc hρ).congr_ae ?_
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x hx
    simp [gCont, Set.mem_compl_singleton_iff.mp hx]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hρ
    (continuousOn_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα)
    (fun t ht ↦ hasDerivAt_kroneckerDetEquiv hRR hRR_ne hRT hRT_ne hα ht.1) hint
  simpa using hftc.symm

/-- **Exact derivative of `kroneckerGammaR` on `(0, ∞)`.** -/
theorem hasDerivAt_kroneckerGammaR {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let ηR := kroneckerEtaR RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ kroneckerGammaR RR RT α s) (-2 * ((p.2 - t * p.1 * γT) / Δ) * ηR) t := by
  intro p γR γT ηR Δ
  have hfts := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα ht
  have hsft := hasDerivAt_mul_kroneckerFixedPoint_snd hRR hRR_ne hRT hRT_ne hα ht
  have hsum : HasDerivAt
      (fun s ↦ α * ∑ i, (hRR.isHermitian.eigenvalues i /
        (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i)) ^ 2)
      (α * ∑ i, (-2 * ((p.2 - t * p.1 * γT) / Δ) *
        (hRR.isHermitian.eigenvalues i / (1 +
          t * p.2 * hRR.isHermitian.eigenvalues i)) ^ 3)) t := by
    refine HasDerivAt.const_mul α (HasDerivAt.fun_sum fun i _ ↦ ?_)
    have hden_ne : 1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i ≠ 0 :=
      (by nlinarith [hRR.eigenvalues_nonneg i, mul_pos ht hfts] :
        0 < 1 + t * (kroneckerFixedPoint RR RT α t).2 * hRR.isHermitian.eigenvalues i).ne'
    have harg := (hsft.mul_const (hRR.isHermitian.eigenvalues i)).const_add 1
    have hdiv : HasDerivAt
        (fun s ↦ hRR.isHermitian.eigenvalues i /
          (1 + s * (kroneckerFixedPoint RR RT α s).2 * hRR.isHermitian.eigenvalues i))
        (-((p.2 - t * p.1 * γT) / Δ) *
          (hRR.isHermitian.eigenvalues i / (1 +
            t * p.2 * hRR.isHermitian.eigenvalues i)) ^ 2) t := by
      convert (hasDerivAt_const t (hRR.isHermitian.eigenvalues i)).fun_div harg hden_ne using 1
      dsimp only [p, γR, γT, Δ]; rw [div_pow]; ring
    convert hdiv.pow 2 using 1; ring
  have hval : α * ∑ i, (-2 * ((p.2 - t * p.1 * γT) / Δ) *
      (hRR.isHermitian.eigenvalues i / (1 + t * p.2 * hRR.isHermitian.eigenvalues i)) ^ 3) =
      -2 * ((p.2 - t * p.1 * γT) / Δ) * ηR := by
    dsimp only [ηR]; rw [kroneckerEtaR_eq_sum hRR hRR_ne hRT hRT_ne hα ht, ← Finset.mul_sum]; ring
  rw [hval] at hsum
  refine hsum.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact kroneckerGammaR_eq_sum hRR hRR_ne hRT hRT_ne hα hs

/-- **Exact derivative of `kroneckerGammaT` on `(0, ∞)`.** -/
theorem hasDerivAt_kroneckerGammaT {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let ηT := kroneckerEtaT RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ kroneckerGammaT RR RT α s) (-2 * ((p.1 - t * p.2 * γR) / Δ) * ηT) t := by
  intro p γR γT ηT Δ
  have h := hasDerivAt_kroneckerGammaR hRT hRT_ne hRR hRR_ne hα ht; dsimp only at h
  have hswap_t := kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα ht
  have hγT_swap := kroneckerGammaT_eq_swap hRR hRR_ne hRT hRT_ne hα ht
  have hγR_swap : kroneckerGammaT RT RR α t = γR :=
    kroneckerGammaT_eq_swap hRT hRT_ne hRR hRR_ne hα ht
  have hηT_swap : kroneckerEtaR RT RR α t = ηT := by
    dsimp only [ηT]; rw [kroneckerEtaT_def, kroneckerEtaR_def, hswap_t]; rfl
  have heq : -2 * (((kroneckerFixedPoint RT RR α t).2 -
      t * (kroneckerFixedPoint RT RR α t).1 * kroneckerGammaT RT RR α t) /
      (1 - t ^ 2 * kroneckerGammaR RT RR α t * kroneckerGammaT RT RR α t)) *
      kroneckerEtaR RT RR α t = -2 * ((p.1 - t * p.2 * γR) / Δ) * ηT := by
    rw [hswap_t, hγR_swap, hηT_swap, ← hγT_swap]; dsimp [p, γR, γT, ηT, Δ]; ring
  rw [heq] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Ioi_mem_nhds ht] with s (hs : 0 < s)
  exact kroneckerGammaT_eq_swap hRR hRR_ne hRT hRT_ne hα hs

/-- **Exact derivative of `kroneckerVariance` on `(0, ∞)`.** -/
theorem hasDerivAt_kroneckerVariance {t : ℝ} (ht : 0 < t) :
    let p := kroneckerFixedPoint RR RT α t
    let γR := kroneckerGammaR RR RT α t
    let γT := kroneckerGammaT RR RT α t
    let ηR := kroneckerEtaR RR RT α t
    let ηT := kroneckerEtaT RR RT α t
    let Δ := 1 - t ^ 2 * γR * γT
    HasDerivAt (fun s ↦ kroneckerVariance RR RT α s)
      (2 * (t * γR * γT / Δ -
        t ^ 2 * (γT * ηR * (p.2 - t * p.1 * γT) + γR * ηT * (p.1 - t * p.2 * γR)) / Δ ^ 2)) t := by
  intro p γR γT ηR ηT Δ
  have hΔ_ne : 1 - t ^ 2 * kroneckerGammaR RR RT α t * kroneckerGammaT RR RT α t ≠ 0 :=
    (sub_pos.mpr (sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα ht)).ne'
  have hγR' := hasDerivAt_kroneckerGammaR hRR hRR_ne hRT hRT_ne hα ht
  have hγT' := hasDerivAt_kroneckerGammaT hRR hRR_ne hRT hRT_ne hα ht
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  have hlog := (((hasDerivAt_const t (1 : ℝ)).fun_sub
    ((hsq.fun_mul hγR').fun_mul hγT')).log hΔ_ne).fun_neg
  have heq : (fun s ↦ kroneckerVariance RR RT α s) =
      fun s ↦ -Real.log (1 - s ^ 2 * kroneckerGammaR RR RT α s * kroneckerGammaT RR RT α s) := by
    ext s; exact kroneckerVariance_def RR RT α s
  rw [heq]; convert hlog using 1; dsimp only [p, γR, γT, ηR, ηT, Δ]; field_simp [hΔ_ne]; ring

/-- Continuity of `s ↦ kroneckerVariance RR RT α s` on `[0, ρ]`. -/
theorem continuousOn_kroneckerVariance {ρ : ℝ} :
    ContinuousOn (fun s ↦ kroneckerVariance RR RT α s) (Set.Icc 0 ρ) := by
  intro s hs
  rcases hs.1.eq_or_lt with rfl | hs_pos
  · exact continuousWithinAt_Icc_zero_of_tendsto 0 (kroneckerVariance_zero RR RT α)
      (tendsto_kroneckerVariance_nhdsGT_zero hRR hRR_ne hRT hRT_ne hα)
  · exact (hasDerivAt_kroneckerVariance hRR hRR_ne hRT hRT_ne hα
      hs_pos).continuousAt.continuousWithinAt

/-- Continuity of `s ↦ if s = 0 then 0 else kroneckerVariance RR RT α s` on `[0, ρ]`. -/
theorem continuousOn_kroneckerVariance_ite {ρ : ℝ} :
    ContinuousOn (fun s ↦ if s = 0 then 0 else kroneckerVariance RR RT α s) (Set.Icc 0 ρ) := by
  have heq : (fun s ↦ if s = 0 then 0 else kroneckerVariance RR RT α s) =
      fun s ↦ kroneckerVariance RR RT α s := by ext s; split_ifs with h <;> simp [h]
  rw [heq]; exact continuousOn_kroneckerVariance hRR hRR_ne hRT hRT_ne hα

end Calculus

end PaperLib.ProbabilityTheory
