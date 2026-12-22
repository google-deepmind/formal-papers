module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Mathlib.Topology.Order.IntermediateValue

/-!
# Canonical Fixed-Point Equations for Kronecker Random Matrices

Deterministic resolvent carriers, spectral trace identities, coupled canonical fixed-point
equations, unique existence, stability variance denominators, deterministic log-determinant
equivalents, and isotropic closed-form evaluations for Kronecker-structured random matrices,
proved unconditionally from standard Lean axioms.

## Main declarations

* `ProbabilityTheory.kroneckerResolventR`, `ProbabilityTheory.posDef_one_add_smul_of_posSemidef`,
  `ProbabilityTheory.posDef_kroneckerResolventR`, `ProbabilityTheory.det_one_add_smul_re_eq_prod`,
  `ProbabilityTheory.trace_mul_kroneckerResolventR_re`,
  `ProbabilityTheory.trace_mul_kroneckerResolventR_sq_re`.
* `ProbabilityTheory.IsKroneckerFixedPoint`,
  `ProbabilityTheory.existsUnique_isKroneckerFixedPoint`, `ProbabilityTheory.kroneckerFixedPoint`.
* `ProbabilityTheory.kroneckerGammaR`, `ProbabilityTheory.kroneckerGammaT`,
  `ProbabilityTheory.sq_mul_kroneckerGamma_lt_one`, `ProbabilityTheory.kroneckerDetEquiv`,
  `ProbabilityTheory.kroneckerDetEquiv_pos`, `ProbabilityTheory.kroneckerVariance`,
  `ProbabilityTheory.kroneckerVariance_pos`,
  `ProbabilityTheory.isotropic_kroneckerFixedPoint_closedForm`.

## References

* Anastasios Papazafeiropoulos, Pandelis Kourtessis, Dimitra I. Kaklamani, Iakovos S. Venieris,
  *Ergodic Mutual Information and Outage Probability for SIM-Assisted Holographic MIMO
  Communications*, arXiv:2510.20307 (2025) (source licensed under CC BY 4.0).
-/

public section

universe u v
open scoped ComplexOrder

namespace ProbabilityTheory
open MeasureTheory Matrix Unitary

/-! ### 1. Positive-Semidefinite Resolvent Carrier and Spectral Trace Identities -/

section Resolvent
/-- For positive-semidefinite `RR` and `0 ≤ c`, `1 + (c : ℂ) • RR` is positive definite. -/
theorem posDef_one_add_smul_of_posSemidef {ιR : Type u} [DecidableEq ιR]
    {RR : Matrix ιR ιR ℂ} {c : ℝ} (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    (1 + (c : ℂ) • RR).PosDef := by
  have hsmul : (c : ℂ) • RR = c • RR := by ext i j; simp [Complex.real_smul]
  rw [hsmul]; exact PosDef.one.add_posSemidef (hR.smul hc)
variable {ιR : Type u} [Fintype ιR] [DecidableEq ιR]
/-- Regularized resolvent `(1 + (c : ℂ) • RR)⁻¹` of a covariance matrix `RR` at shift `c`. -/
noncomputable def kroneckerResolventR (RR : Matrix ιR ιR ℂ) (c : ℝ) : Matrix ιR ιR ℂ :=
  (1 + (c : ℂ) • RR)⁻¹

/-- Definitional expansion of `kroneckerResolventR`. -/
theorem kroneckerResolventR_def (RR : Matrix ιR ιR ℂ) (c : ℝ) :
    kroneckerResolventR RR c = (1 + (c : ℂ) • RR)⁻¹ := by rfl

/-- At zero scalar shift, `kroneckerResolventR RR 0` is the identity matrix. -/
@[simp] theorem kroneckerResolventR_zero (RR : Matrix ιR ιR ℂ) :
    kroneckerResolventR RR 0 = 1 := by simp [kroneckerResolventR_def]
variable {RR : Matrix ιR ιR ℂ} {c : ℝ}
/-- For positive-semidefinite `RR` and `0 ≤ c`, `det (1 + (c : ℂ) • RR)` is a unit in `ℂ`. -/
theorem isUnit_det_one_add_smul_of_posSemidef (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    IsUnit (1 + (c : ℂ) • RR).det :=
  (isUnit_iff_isUnit_det _).mp (posDef_one_add_smul_of_posSemidef hR hc).isUnit

/-- Positive definiteness of `kroneckerResolventR RR c` for `RR.PosSemidef` and `0 ≤ c`. -/
theorem posDef_kroneckerResolventR (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    (kroneckerResolventR RR c).PosDef := by
  rw [kroneckerResolventR_def]; exact (posDef_one_add_smul_of_posSemidef hR hc).inv

private lemma one_add_smul_eq_conjStarAlgAut (hR : RR.PosSemidef) (c : ℝ) :
    1 + (c : ℂ) • RR = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
  have hdiag : (diagonal fun i ↦ ((1 + c * hR.isHermitian.eigenvalues i : ℝ) : ℂ)) =
      1 + (c : ℂ) • diagonal (RCLike.ofReal ∘ hR.isHermitian.eigenvalues) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, map_add, map_one, map_smul, ← hR.isHermitian.spectral_theorem]

private lemma det_conjStarAlgAut_eq (U : unitaryGroup ιR ℂ) (D : Matrix ιR ιR ℂ) :
    (conjStarAlgAut ℂ _ U D).det = D.det := by
  rw [conjStarAlgAut_apply, det_mul, det_mul, mul_right_comm, ← det_mul, ← Unitary.coe_star,
    Unitary.coe_mul_star_self, det_one, one_mul]

private lemma trace_conjStarAlgAut_eq (U : unitaryGroup ιR ℂ) (D : Matrix ιR ιR ℂ) :
    (conjStarAlgAut ℂ _ U D).trace = D.trace := by
  rw [conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul]

private lemma kroneckerResolventR_eq_conjStarAlgAut (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    kroneckerResolventR RR c = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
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

private lemma mul_kroneckerResolventR_eq_conjStarAlgAut (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    RR * kroneckerResolventR RR c = conjStarAlgAut ℂ _ hR.isHermitian.eigenvectorUnitary
      (diagonal fun i ↦ ((hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i) : ℝ) : ℂ)) := by
  rw [kroneckerResolventR_eq_conjStarAlgAut hR hc]
  conv_lhs => arg 1; rw [hR.isHermitian.spectral_theorem]
  rw [← map_mul, diagonal_mul_diagonal]; congr 2; ext i; simp [div_eq_mul_inv]

private lemma exists_eigenvalue_pos_of_posSemidef_ne_zero (hR : RR.PosSemidef) (hR_ne : RR ≠ 0) :
    ∃ i, 0 < hR.isHermitian.eigenvalues i := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (mt hR.isHermitian.eigenvalues_eq_zero_iff.mp hR_ne)
  exact ⟨i, lt_of_le_of_ne (hR.eigenvalues_nonneg i) (Ne.symm hi)⟩

/-- Spectral product formula for `Re det (1 + (c : ℂ) • RR)`. -/
theorem det_one_add_smul_re_eq_prod (hR : RR.PosSemidef) (c : ℝ) :
    ((1 + (c : ℂ) • RR).det).re = ∏ i, (1 + c * hR.isHermitian.eigenvalues i) := by
  rw [one_add_smul_eq_conjStarAlgAut hR c, det_conjStarAlgAut_eq, det_diagonal,
    ← Complex.ofReal_prod, Complex.ofReal_re]

/-- For positive-semidefinite `RR` and `0 ≤ c`, `0 < Re det (1 + (c : ℂ) • RR)`. -/
theorem det_one_add_smul_re_pos (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    0 < ((1 + (c : ℂ) • RR).det).re := by
  rw [det_one_add_smul_re_eq_prod hR c]
  exact Finset.prod_pos fun i _ ↦ by nlinarith [hR.eigenvalues_nonneg i]

/-- Spectral sum formula for `log Re det (1 + (c : ℂ) • RR)`. -/
theorem log_det_one_add_smul_re (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    Real.log ((1 + (c : ℂ) • RR).det).re =
      ∑ i, Real.log (1 + c * hR.isHermitian.eigenvalues i) := by
  rw [det_one_add_smul_re_eq_prod hR c, Real.log_prod]
  exact fun i _ ↦ (by nlinarith [hR.eigenvalues_nonneg i] :
    0 < 1 + c * hR.isHermitian.eigenvalues i).ne'

/-- Spectral eigenvalue-sum identity for `Re Tr(RR * kroneckerResolventR RR c)`. -/
theorem trace_mul_kroneckerResolventR_re (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    (RR * kroneckerResolventR RR c).trace.re =
      ∑ i, hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i) := by
  rw [mul_kroneckerResolventR_eq_conjStarAlgAut hR hc, trace_conjStarAlgAut_eq, trace_diagonal,
    ← Complex.ofReal_sum, Complex.ofReal_re]

/-- Nonnegativity of `Re Tr(RR * kroneckerResolventR RR c)` for `RR` positive semidefinite. -/
theorem trace_mul_kroneckerResolventR_re_nonneg (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    0 ≤ (RR * kroneckerResolventR RR c).trace.re := by
  rw [trace_mul_kroneckerResolventR_re hR hc]
  exact Finset.sum_nonneg fun i _ ↦
    div_nonneg (hR.eigenvalues_nonneg i) (by nlinarith [hR.eigenvalues_nonneg i])

/-- Strict positivity of `Re Tr(RR * kroneckerResolventR RR c)` when `RR ≠ 0` and `0 ≤ c`. -/
theorem trace_mul_kroneckerResolventR_re_pos (hR : RR.PosSemidef) (hR_ne : RR ≠ 0) (hc : 0 ≤ c) :
    0 < (RR * kroneckerResolventR RR c).trace.re := by
  rw [trace_mul_kroneckerResolventR_re hR hc]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hR hR_ne
  exact Finset.sum_pos' (fun i _ ↦ div_nonneg (hR.eigenvalues_nonneg i)
    (by nlinarith [hR.eigenvalues_nonneg i])) ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (by nlinarith)⟩

/-- Spectral identity for `Re Tr((RR * kroneckerResolventR RR c) * (RR * ...))`. -/
theorem trace_mul_kroneckerResolventR_mul_self_re (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    ((RR * kroneckerResolventR RR c) * (RR * kroneckerResolventR RR c)).trace.re =
      ∑ i, (hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) ^ 2 := by
  rw [mul_kroneckerResolventR_eq_conjStarAlgAut hR hc, ← map_mul, diagonal_mul_diagonal,
    trace_conjStarAlgAut_eq, trace_diagonal]
  have hsum : (∑ i, ((hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i) : ℝ) : ℂ) * ((hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i) : ℝ) : ℂ)) = ((∑ i, (hR.isHermitian.eigenvalues i /
        (1 + c * hR.isHermitian.eigenvalues i)) ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun i _ ↦ by simp [sq]
  rw [hsum, Complex.ofReal_re]

/-- Spectral eigenvalue-sum identity for `Re Tr((RR * kroneckerResolventR RR c) ^ 2)`. -/
theorem trace_mul_kroneckerResolventR_sq_re (hR : RR.PosSemidef) (hc : 0 ≤ c) :
    ((RR * kroneckerResolventR RR c) ^ 2).trace.re =
      ∑ i, (hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) ^ 2 := by
  rw [sq, trace_mul_kroneckerResolventR_mul_self_re hR hc]

/-- Sub-unity eigenvalue-sum inequality `c * ∑ i, (λ_i / (1 + c * λ_i)) ^ 2 < ∑ i, ...`. -/
theorem mul_sum_div_one_add_mul_eigenvalues_sq_lt (hR : RR.PosSemidef) (hR_ne : RR ≠ 0)
    (hc : 0 ≤ c) :
    c * ∑ i, (hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) ^ 2 <
      ∑ i, hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i) := by
  have hdiff : (∑ i, hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) -
      c * ∑ i, (hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i)) ^ 2 =
      ∑ i, hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hne : 1 + c * hR.isHermitian.eigenvalues i ≠ 0 :=
      (by nlinarith [hR.eigenvalues_nonneg i] : 0 < 1 + c * hR.isHermitian.eigenvalues i).ne'
    field_simp; ring
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hR hR_ne
  have hpos_sum :
      0 < ∑ i, hR.isHermitian.eigenvalues i / (1 + c * hR.isHermitian.eigenvalues i) ^ 2 :=
    Finset.sum_pos' (fun i _ ↦ div_nonneg (hR.eigenvalues_nonneg i) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (sq_pos_of_pos (by nlinarith))⟩
  linarith

/-- Matrix-trace form of the sub-unity resolvent inequality. -/
theorem mul_trace_mul_kroneckerResolventR_sq_re_lt (hR : RR.PosSemidef) (hR_ne : RR ≠ 0)
    (hc : 0 ≤ c) :
    c * ((RR * kroneckerResolventR RR c) ^ 2).trace.re <
      (RR * kroneckerResolventR RR c).trace.re := by
  rw [trace_mul_kroneckerResolventR_sq_re hR hc, trace_mul_kroneckerResolventR_re hR hc]
  exact mul_sum_div_one_add_mul_eigenvalues_sq_lt hR hR_ne hc
end Resolvent

/-! ### 2. Coupled Canonical Fixed-Point Predicate and Unique Existence -/

section FixedPoint
private noncomputable def spectralResponse {ι : Type*} [Fintype ι] (lam : ι → ℝ) (α ρ x : ℝ) :
    ℝ := α * ∑ i, lam i / (1 + ρ * x * lam i)

private lemma spectralResponse_pos {ι : Type*} [Fintype ι] {lam : ι → ℝ} {α ρ x : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hex : ∃ i, 0 < lam i) (hα : 0 < α) (hρ : 0 < ρ) (hx : 0 ≤ x) :
    0 < spectralResponse lam α ρ x := by
  obtain ⟨i₀, hi₀⟩ := hex
  exact mul_pos hα (Finset.sum_pos'
    (fun i _ ↦ div_nonneg (hlam i) (by nlinarith [hlam i, mul_nonneg hρ.le hx]))
    ⟨i₀, Finset.mem_univ i₀, div_pos hi₀ (by nlinarith [mul_nonneg hρ.le hx])⟩)

private lemma spectralResponse_strictAnti {ι : Type*} [Fintype ι] {lam : ι → ℝ} {α ρ x y : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hex : ∃ i, 0 < lam i) (hα : 0 < α) (hρ : 0 < ρ)
    (hx : 0 ≤ x) (hxy : x < y) :
    spectralResponse lam α ρ y < spectralResponse lam α ρ x := by
  obtain ⟨i₀, hi₀⟩ := hex
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩) hα
  · rcases (hlam i).eq_or_lt with hzero | hpos; · simp [← hzero]
    have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hxy.le hρ.le) hpos.le
    exact div_le_div_of_nonneg_left hpos.le (by nlinarith [mul_nonneg hρ.le hx]) (by linarith)
  · have h2 := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy hρ) hi₀
    exact div_lt_div_of_pos_left hi₀ (by nlinarith [mul_nonneg hρ.le hx]) (by linarith)

private lemma continuousOn_spectralResponse {ι : Type*} [Fintype ι] {lam : ι → ℝ} {α ρ : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hρ : 0 < ρ) :
    ContinuousOn (spectralResponse lam α ρ) (Set.Ici 0) := by
  classical
  suffices ∀ s : Finset ι,
      ContinuousOn (fun x : ℝ ↦ ∑ i ∈ s, lam i / (1 + ρ * x * lam i)) (Set.Ici 0) from
    continuousOn_const.mul (this Finset.univ)
  intro s; induction s using Finset.induction_on with
  | empty => simp [continuousOn_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    refine (continuousOn_const.div (continuousOn_const.add
      ((continuousOn_const.mul continuousOn_id).mul continuousOn_const)) fun x hx ↦ ?_).add ih
    exact (by nlinarith [hlam i, mul_nonneg hρ.le (hx : 0 ≤ x)] : 0 < 1 + ρ * x * lam i).ne'

private lemma div_lt_spectralResponse_mul {ι : Type*} [Fintype ι] {lam : ι → ℝ} {α ρ t x : ℝ}
    (hlam : ∀ i, 0 ≤ lam i) (hex : ∃ i, 0 < lam i) (hα : 0 < α) (hρ : 0 < ρ)
    (ht : 1 < t) (hx : 0 ≤ x) :
    spectralResponse lam α ρ x / t < spectralResponse lam α ρ (t * x) := by
  obtain ⟨i₀, hi₀⟩ := hex
  have htx : 0 ≤ t * x := mul_nonneg (by linarith) hx
  have hrewrite :
      spectralResponse lam α ρ x / t = α * ∑ i, lam i / (t * (1 + ρ * x * lam i)) := by
    simp only [spectralResponse, mul_div_assoc, Finset.sum_div, div_div]
    exact congrArg (α * ·) (Finset.sum_congr rfl fun i _ ↦ by rw [mul_comm (1 + ρ * x * lam i) t])
  rw [hrewrite]
  refine mul_lt_mul_of_pos_left (Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩) hα
  · rcases (hlam i).eq_or_lt with hzero | hpos; · simp [← hzero]
    exact div_le_div_of_nonneg_left hpos.le (by nlinarith [mul_nonneg hρ.le htx]) (by nlinarith)
  · exact div_lt_div_of_pos_left hi₀ (by nlinarith [mul_nonneg hρ.le htx]) (by nlinarith)

private lemma div_one_add_lt_log_one_add {x : ℝ} (hx : 0 < x) :
    x / (1 + x) < Real.log (1 + x) := by
  have hlog := Real.log_lt_sub_one_of_pos (inv_pos.mpr (by linarith))
    (inv_ne_one.mpr (by linarith : 1 < 1 + x).ne')
  have hsub : (1 + x)⁻¹ - 1 = -(x / (1 + x)) := by field_simp; ring
  rw [Real.log_inv] at hlog; linarith

private lemma div_one_add_le_log_one_add {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ Real.log (1 + x) := by
  rcases hx.eq_or_lt with rfl | hpos; · simp
  exact (div_one_add_lt_log_one_add hpos).le

variable {ιR : Type u} {ιT : Type v}
  [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT]

/-- Coupled positive canonical fixed-point predicate for Kronecker random matrices. -/
def IsKroneckerFixedPoint (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) (p : ℝ × ℝ) :
    Prop := 0 < p.1 ∧ 0 < p.2 ∧ p.1 = α * (RR * kroneckerResolventR RR (ρ * p.2)).trace.re ∧
  p.2 = α * (RT * kroneckerResolventR RT (ρ * p.1)).trace.re

/-- Characterization of `IsKroneckerFixedPoint` via positivity and coupled resolvent traces. -/
@[simp] theorem isKroneckerFixedPoint_iff (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ)
    (p : ℝ × ℝ) : IsKroneckerFixedPoint RR RT α ρ p ↔ 0 < p.1 ∧ 0 < p.2 ∧
      p.1 = α * (RR * kroneckerResolventR RR (ρ * p.2)).trace.re ∧
      p.2 = α * (RT * kroneckerResolventR RT (ρ * p.1)).trace.re := by rfl

/-- **Existence and uniqueness of the positive Kronecker canonical fixed point.** -/
theorem existsUnique_isKroneckerFixedPoint {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ}
    {α ρ : ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) : ∃! p : ℝ × ℝ, IsKroneckerFixedPoint RR RT α ρ p := by
  let lamR := hRR.isHermitian.eigenvalues; let lamT := hRT.isHermitian.eigenvalues
  have hlamR : ∀ i, 0 ≤ lamR i := hRR.eigenvalues_nonneg
  have hlamT : ∀ j, 0 ≤ lamT j := hRT.eigenvalues_nonneg
  have hexR := exists_eigenvalue_pos_of_posSemidef_ne_zero hRR hRR_ne
  have hexT := exists_eigenvalue_pos_of_posSemidef_ne_zero hRT hRT_ne
  let gR : ℝ → ℝ := spectralResponse lamR α ρ; let gT : ℝ → ℝ := spectralResponse lamT α ρ
  have hgR_eq : ∀ {y : ℝ}, 0 ≤ y →
      α * (RR * kroneckerResolventR RR (ρ * y)).trace.re = gR y := fun hy ↦ by
    rw [trace_mul_kroneckerResolventR_re hRR (mul_nonneg hρ.le hy)]; rfl
  have hgT_eq : ∀ {x : ℝ}, 0 ≤ x →
      α * (RT * kroneckerResolventR RT (ρ * x)).trace.re = gT x := fun hx ↦ by
    rw [trace_mul_kroneckerResolventR_re hRT (mul_nonneg hρ.le hx)]; rfl
  let M : ℝ := gR 0; let F : ℝ → ℝ := fun x ↦ gR (gT x)
  have hM_pos : 0 < M := spectralResponse_pos hlamR hexR hα hρ le_rfl
  have hdiff_cont : ContinuousOn (fun x ↦ F x - x) (Set.Icc 0 M) :=
    ((continuousOn_spectralResponse hlamR hρ).comp
      ((continuousOn_spectralResponse hlamT hρ).mono Set.Icc_subset_Ici_self) fun _ hx ↦
      (spectralResponse_pos hlamT hexT hα hρ hx.1).le).sub continuousOn_id
  have hF0_pos := spectralResponse_pos hlamR hexR hα hρ
    (spectralResponse_pos hlamT hexT hα hρ le_rfl).le
  have hFM_le : F M ≤ M := (spectralResponse_strictAnti hlamR hexR hα hρ le_rfl
    (spectralResponse_pos hlamT hexT hα hρ hM_pos.le)).le
  obtain ⟨f, hf_mem, hf_sub⟩ := intermediate_value_Icc' hM_pos.le hdiff_cont
    (⟨by linarith, by linarith⟩ : (0 : ℝ) ∈ Set.Icc (F M - M) (F 0 - 0))
  have hf_eq : F f = f := sub_eq_zero.mp hf_sub
  have hft_pos : 0 < gT f := spectralResponse_pos hlamT hexT hα hρ hf_mem.1
  have hf_pos : 0 < f := hf_eq ▸ spectralResponse_pos hlamR hexR hα hρ hft_pos.le
  refine ⟨(f, gT f), (isKroneckerFixedPoint_iff RR RT α ρ _).mpr
    ⟨hf_pos, hft_pos, ((hgR_eq hft_pos.le).trans hf_eq).symm, (hgT_eq hf_pos.le).symm⟩,
    fun p hp ↦ ?_⟩
  dsimp only at hp; rw [isKroneckerFixedPoint_iff] at hp
  rcases hp with ⟨hp1_pos, hp2_pos, hp1_eq, hp2_eq⟩
  rw [hgR_eq hp2_pos.le] at hp1_eq; rw [hgT_eq hp1_pos.le] at hp2_eq
  have hp_F : F p.1 = p.1 := by dsimp [F]; rw [← hp2_eq, ← hp1_eq]
  have hsublin : ∀ {x y : ℝ}, 0 < x → x < y → F y < (y / x) * F x := by
    intro x y hx hxy; set t : ℝ := y / x
    have ht : 1 < t := (one_lt_div hx).mpr hxy; have ht_pos : 0 < t := by linarith
    have hgTx_pos : 0 < gT x := spectralResponse_pos hlamT hexT hα hρ hx.le
    have hstep1 : gT x / t < gT y := by
      rw [← div_mul_cancel₀ y hx.ne']; exact div_lt_spectralResponse_mul hlamT hexT hα hρ ht hx.le
    have hstep2 :=
      spectralResponse_strictAnti hlamR hexR hα hρ (div_pos hgTx_pos ht_pos).le hstep1
    have hstep3 : gR (gT x / t) / t < F x := by
      have h := div_lt_spectralResponse_mul hlamR hexR hα hρ ht (div_pos hgTx_pos ht_pos).le
      rwa [mul_div_cancel₀ (gT x) ht_pos.ne'] at h
    linarith [(div_lt_iff₀ ht_pos).mp hstep3]
  have hp1_eq_f : p.1 = f := by
    rcases lt_trichotomy p.1 f with hlt | heq | hgt
    · have hc := hsublin hp1_pos hlt
      rw [hf_eq, hp_F, div_mul_cancel₀ f hp1_pos.ne'] at hc; exact False.elim (lt_irrefl f hc)
    · exact heq
    · have hc := hsublin hf_pos hgt
      rw [hp_F, hf_eq, div_mul_cancel₀ p.1 hf_pos.ne'] at hc; exact False.elim (lt_irrefl p.1 hc)
  ext; exacts [hp1_eq_f, by rw [hp2_eq, hp1_eq_f]]

/-! ### 3. Canonical Fixed-Point Pair, Stability Denominator, Log-Determinant & Variance -/

/-- Canonical positive fixed-point pair `(f, ft)` of the Kronecker resolvent equations. -/
noncomputable def kroneckerFixedPoint (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    ℝ × ℝ :=
  @dite _ (RR.PosSemidef ∧ RR ≠ 0 ∧ RT.PosSemidef ∧ RT ≠ 0 ∧ 0 < α ∧ 0 < ρ)
    (Classical.propDecidable _) (fun h ↦ (existsUnique_isKroneckerFixedPoint h.1 h.2.1 h.2.2.1
      h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose) (fun _ ↦ (0, 0))

private lemma kroneckerFixedPoint_eq_dite (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerFixedPoint RR RT α ρ = @dite _
      (RR.PosSemidef ∧ RR ≠ 0 ∧ RT.PosSemidef ∧ RT ≠ 0 ∧ 0 < α ∧ 0 < ρ)
      (Classical.propDecidable _) (fun h ↦ (existsUnique_isKroneckerFixedPoint h.1 h.2.1 h.2.2.1
        h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2).choose) (fun _ ↦ (0, 0)) := by rfl

/-- Receive squared-resolvent trace parameter `γ` at the canonical Kronecker fixed point. -/
noncomputable def kroneckerGammaR (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RR RT α ρ
  α * ((RR * kroneckerResolventR RR (ρ * p.2)) ^ 2).trace.re

/-- Definitional expansion of `kroneckerGammaR`. -/
theorem kroneckerGammaR_def (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerGammaR RR RT α ρ = α * ((RR * kroneckerResolventR RR
      (ρ * (kroneckerFixedPoint RR RT α ρ).2)) ^ 2).trace.re := by rfl

/-- Transmit squared-resolvent trace parameter `γ̃` at the canonical Kronecker fixed point. -/
noncomputable def kroneckerGammaT (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RR RT α ρ
  α * ((RT * kroneckerResolventR RT (ρ * p.1)) ^ 2).trace.re

/-- Definitional expansion of `kroneckerGammaT`. -/
theorem kroneckerGammaT_def (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerGammaT RR RT α ρ = α * ((RT * kroneckerResolventR RT
      (ρ * (kroneckerFixedPoint RR RT α ρ).1)) ^ 2).trace.re := by rfl

/-- Deterministic log-determinant equivalent for the canonical Kronecker fixed point. -/
noncomputable def kroneckerDetEquiv (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  let p := kroneckerFixedPoint RR RT α ρ
  Real.log (1 + ((ρ * p.1 : ℝ) : ℂ) • RT).det.re +
    Real.log (1 + ((ρ * p.2 : ℝ) : ℂ) • RR).det.re - (ρ / α) * p.1 * p.2

/-- Definitional expansion of `kroneckerDetEquiv`. -/
theorem kroneckerDetEquiv_def (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerDetEquiv RR RT α ρ =
      Real.log (1 + ((ρ * (kroneckerFixedPoint RR RT α ρ).1 : ℝ) : ℂ) • RT).det.re +
        Real.log (1 + ((ρ * (kroneckerFixedPoint RR RT α ρ).2 : ℝ) : ℂ) • RR).det.re -
        (ρ / α) * (kroneckerFixedPoint RR RT α ρ).1 * (kroneckerFixedPoint RR RT α ρ).2 := by rfl

/-- Deterministic second-order fluctuation variance `-log (1 - ρ² γ γ̃)`. -/
noncomputable def kroneckerVariance (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) : ℝ :=
  -Real.log (1 - ρ ^ 2 * kroneckerGammaR RR RT α ρ * kroneckerGammaT RR RT α ρ)

/-- Definitional expansion of `kroneckerVariance`. -/
theorem kroneckerVariance_def (RR : Matrix ιR ιR ℂ) (RT : Matrix ιT ιT ℂ) (α ρ : ℝ) :
    kroneckerVariance RR RT α ρ =
      -Real.log (1 - ρ ^ 2 * kroneckerGammaR RR RT α ρ * kroneckerGammaT RR RT α ρ) := by rfl

/-- Any solution of `IsKroneckerFixedPoint` coincides with `kroneckerFixedPoint`. -/
theorem kroneckerFixedPoint_unique {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ} {α ρ : ℝ}
    {p : ℝ × ℝ} (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
    (hα : 0 < α) (hρ : 0 < ρ) (hp : IsKroneckerFixedPoint RR RT α ρ p) :
    p = kroneckerFixedPoint RR RT α ρ := by
  rw [kroneckerFixedPoint_eq_dite]; split_ifs with h
  · exact (existsUnique_isKroneckerFixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2).choose_spec.2 p hp
  · exact absurd ⟨hRR, hRR_ne, hRT, hRT_ne, hα, hρ⟩ h

section CanonicalHypotheses
variable {RR : Matrix ιR ιR ℂ} {RT : Matrix ιT ιT ℂ} {α ρ : ℝ}
  (hRR : RR.PosSemidef) (hRR_ne : RR ≠ 0) (hRT : RT.PosSemidef) (hRT_ne : RT ≠ 0)
  (hα : 0 < α) (hρ : 0 < ρ)
include hRR hRR_ne hRT hRT_ne hα hρ

/-- `kroneckerFixedPoint` satisfies `IsKroneckerFixedPoint` under the canonical hypotheses. -/
theorem kroneckerFixedPoint_spec :
    IsKroneckerFixedPoint RR RT α ρ (kroneckerFixedPoint RR RT α ρ) := by
  rw [kroneckerFixedPoint_eq_dite]; split_ifs with h
  · exact (existsUnique_isKroneckerFixedPoint h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
      h.2.2.2.2.2).choose_spec.1
  · exact absurd ⟨hRR, hRR_ne, hRT, hRT_ne, hα, hρ⟩ h

/-- Strict positivity of the first canonical fixed-point component `f`. -/
theorem kroneckerFixedPoint_fst_pos : 0 < (kroneckerFixedPoint RR RT α ρ).1 :=
  (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ).1

/-- Strict positivity of the second canonical fixed-point component `ft`. -/
theorem kroneckerFixedPoint_snd_pos : 0 < (kroneckerFixedPoint RR RT α ρ).2 :=
  (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ).2.1

/-- First self-consistent equation satisfied by `kroneckerFixedPoint`. -/
theorem kroneckerFixedPoint_fst_eq : (kroneckerFixedPoint RR RT α ρ).1 =
    α * (RR * kroneckerResolventR RR (ρ * (kroneckerFixedPoint RR RT α ρ).2)).trace.re :=
  (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ).2.2.1

/-- Second self-consistent equation satisfied by `kroneckerFixedPoint`. -/
theorem kroneckerFixedPoint_snd_eq : (kroneckerFixedPoint RR RT α ρ).2 =
    α * (RT * kroneckerResolventR RT (ρ * (kroneckerFixedPoint RR RT α ρ).1)).trace.re :=
  (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ).2.2.2

private lemma kroneckerFixedPoint_swap :
    kroneckerFixedPoint RT RR α ρ = (kroneckerFixedPoint RR RT α ρ).swap := by
  have hs := (isKroneckerFixedPoint_iff RR RT α ρ _).mp
    (kroneckerFixedPoint_spec hRR hRR_ne hRT hRT_ne hα hρ)
  exact (kroneckerFixedPoint_unique hRT hRT_ne hRR hRR_ne hα hρ
    ((isKroneckerFixedPoint_iff RT RR α ρ _).mpr ⟨hs.2.1, hs.1, hs.2.2.2, hs.2.2.1⟩)).symm

private lemma kroneckerGammaT_eq_swap :
    kroneckerGammaT RR RT α ρ = kroneckerGammaR RT RR α ρ := by
  rw [kroneckerGammaT_def, kroneckerGammaR_def,
    kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα hρ]; rfl

/-- Strict positivity of `kroneckerGammaR` under the canonical hypotheses. -/
theorem kroneckerGammaR_pos : 0 < kroneckerGammaR RR RT α ρ := by
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  rw [kroneckerGammaR_def, trace_mul_kroneckerResolventR_sq_re hRR (mul_nonneg hρ.le hft.le)]
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRR hRR_ne
  exact mul_pos hα (Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos (div_pos hi₀ (by positivity))⟩)

/-- Strict positivity of `kroneckerGammaT` under the canonical hypotheses. -/
theorem kroneckerGammaT_pos : 0 < kroneckerGammaT RR RT α ρ := by
  rw [kroneckerGammaT_eq_swap hRR hRR_ne hRT hRT_ne hα hρ]
  exact kroneckerGammaR_pos hRT hRT_ne hRR hRR_ne hα hρ

/-- Sub-unity bound `ρ * ft * γ < f` at the canonical Kronecker fixed point. -/
theorem mul_snd_mul_kroneckerGammaR_lt_fst :
    ρ * (kroneckerFixedPoint RR RT α ρ).2 * kroneckerGammaR RR RT α ρ <
      (kroneckerFixedPoint RR RT α ρ).1 := by
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hmul := mul_lt_mul_of_pos_left
    (mul_trace_mul_kroneckerResolventR_sq_re_lt hRR hRR_ne (mul_pos hρ hft).le) hα
  have hfst := kroneckerFixedPoint_fst_eq hRR hRR_ne hRT hRT_ne hα hρ
  rw [kroneckerGammaR_def]; linarith

/-- Sub-unity bound `ρ * f * γ̃ < ft` at the canonical Kronecker fixed point. -/
theorem mul_fst_mul_kroneckerGammaT_lt_snd :
    ρ * (kroneckerFixedPoint RR RT α ρ).1 * kroneckerGammaT RR RT α ρ <
      (kroneckerFixedPoint RR RT α ρ).2 := by
  have h := mul_snd_mul_kroneckerGammaR_lt_fst hRT hRT_ne hRR hRR_ne hα hρ
  rwa [kroneckerFixedPoint_swap hRR hRR_ne hRT hRT_ne hα hρ,
    ← kroneckerGammaT_eq_swap hRR hRR_ne hRT hRT_ne hα hρ] at h

/-- **Strict Kronecker fixed-point stability bound** `ρ ^ 2 * γ * γ̃ < 1`. -/
theorem sq_mul_kroneckerGamma_lt_one :
    ρ ^ 2 * kroneckerGammaR RR RT α ρ * kroneckerGammaT RR RT α ρ < 1 := by
  set p := kroneckerFixedPoint RR RT α ρ
  have hf := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hγR := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hγT := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hprod := mul_lt_mul'' (mul_snd_mul_kroneckerGammaR_lt_fst hRR hRR_ne hRT hRT_ne hα hρ)
    (mul_fst_mul_kroneckerGammaT_lt_snd hRR hRR_ne hRT hRT_ne hα hρ)
    (by positivity) (by positivity)
  have hrew : (ρ * p.2 * kroneckerGammaR RR RT α ρ) * (ρ * p.1 * kroneckerGammaT RR RT α ρ) =
      (p.1 * p.2) * (ρ ^ 2 * kroneckerGammaR RR RT α ρ * kroneckerGammaT RR RT α ρ) := by ring
  rw [hrew] at hprod
  exact lt_of_mul_lt_mul_left (hprod.trans_eq (mul_one (p.1 * p.2)).symm) (mul_pos hf hft).le

/-- Eigenvalue-sum representation of `kroneckerDetEquiv`. -/
theorem kroneckerDetEquiv_eq_sum : kroneckerDetEquiv RR RT α ρ =
    (∑ j, Real.log (1 + ρ * (kroneckerFixedPoint RR RT α ρ).1 * hRT.isHermitian.eigenvalues j)) +
      (∑ i, Real.log
        (1 + ρ * (kroneckerFixedPoint RR RT α ρ).2 * hRR.isHermitian.eigenvalues i)) -
      (ρ / α) * (kroneckerFixedPoint RR RT α ρ).1 * (kroneckerFixedPoint RR RT α ρ).2 := by
  have hf := mul_nonneg hρ.le (kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ).le
  have hft := mul_nonneg hρ.le (kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ).le
  rw [kroneckerDetEquiv_def, log_det_one_add_smul_re hRT hf, log_det_one_add_smul_re hRR hft]

/-- Strict positivity of the deterministic log-determinant equivalent `kroneckerDetEquiv`. -/
theorem kroneckerDetEquiv_pos : 0 < kroneckerDetEquiv RR RT α ρ := by
  rw [kroneckerDetEquiv_eq_sum hRR hRR_ne hRT hRT_ne hα hρ]
  set p := kroneckerFixedPoint RR RT α ρ
  have hf := kroneckerFixedPoint_fst_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hft := kroneckerFixedPoint_snd_pos hRR hRR_ne hRT hRT_ne hα hρ
  obtain ⟨j₀, hj₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRT hRT_ne
  obtain ⟨i₀, hi₀⟩ := exists_eigenvalue_pos_of_posSemidef_ne_zero hRR hRR_ne
  have hsumT : ∑ j, (ρ * p.1 * hRT.isHermitian.eigenvalues j) /
      (1 + ρ * p.1 * hRT.isHermitian.eigenvalues j) <
      ∑ j, Real.log (1 + ρ * p.1 * hRT.isHermitian.eigenvalues j) :=
    Finset.sum_lt_sum (fun j _ ↦ div_one_add_le_log_one_add
      (mul_nonneg (mul_pos hρ hf).le (hRT.eigenvalues_nonneg j)))
      ⟨j₀, Finset.mem_univ j₀, div_one_add_lt_log_one_add (mul_pos (mul_pos hρ hf) hj₀)⟩
  set S := ∑ j, hRT.isHermitian.eigenvalues j / (1 + ρ * p.1 * hRT.isHermitian.eigenvalues j)
  have hsnd : p.2 = α * S := by
    have h := kroneckerFixedPoint_snd_eq hRR hRR_ne hRT hRT_ne hα hρ
    rwa [trace_mul_kroneckerResolventR_re hRT (mul_pos hρ hf).le] at h
  have hsumT_eq : (∑ j, (ρ * p.1 * hRT.isHermitian.eigenvalues j) /
      (1 + ρ * p.1 * hRT.isHermitian.eigenvalues j)) = (ρ / α) * p.1 * p.2 := by
    have hfactor : (∑ j, (ρ * p.1 * hRT.isHermitian.eigenvalues j) /
        (1 + ρ * p.1 * hRT.isHermitian.eigenvalues j)) = ρ * p.1 * S := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hfactor, hsnd]; have hα_ne : α ≠ 0 := hα.ne'; field_simp [hα_ne]
  have hsumR_pos : 0 < ∑ i, Real.log (1 + ρ * p.2 * hRR.isHermitian.eigenvalues i) :=
    Finset.sum_pos' (fun i _ ↦ Real.log_nonneg (by
      nlinarith [mul_nonneg (mul_pos hρ hft).le (hRR.eigenvalues_nonneg i)]))
      ⟨i₀, Finset.mem_univ i₀, Real.log_pos (by nlinarith [mul_pos (mul_pos hρ hft) hi₀])⟩
  linarith

/-- Strict positivity of `kroneckerVariance` under the canonical hypotheses. -/
theorem kroneckerVariance_pos : 0 < kroneckerVariance RR RT α ρ := by
  rw [kroneckerVariance_def]
  have hγR := kroneckerGammaR_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hγT := kroneckerGammaT_pos hRR hRR_ne hRT hRT_ne hα hρ
  have hprod : 0 < ρ ^ 2 * kroneckerGammaR RR RT α ρ * kroneckerGammaT RR RT α ρ := by positivity
  have hlt := sq_mul_kroneckerGamma_lt_one hRR hRR_ne hRT hRT_ne hα hρ
  linarith [Real.log_neg (x := 1 - ρ ^ 2 * kroneckerGammaR RR RT α ρ *
    kroneckerGammaT RR RT α ρ) (by linarith) (by linarith)]
end CanonicalHypotheses
end FixedPoint

/-! ### 4. Closed-Form Evaluation in the Equal-Dimension Isotropic Regime -/

section Isotropic
/-- Positive root `(-1 + √(1 + 4 ρ)) / (2 ρ)` of `ρ f₀² + f₀ - 1 = 0`. -/
noncomputable def isotropicKroneckerFactor (ρ : ℝ) : ℝ := (-1 + Real.sqrt (1 + 4 * ρ)) / (2 * ρ)

/-- Definitional expansion of `isotropicKroneckerFactor`. -/
theorem isotropicKroneckerFactor_def (ρ : ℝ) :
    isotropicKroneckerFactor ρ = (-1 + Real.sqrt (1 + 4 * ρ)) / (2 * ρ) := by rfl

/-- For `0 < ρ`, `0 < isotropicKroneckerFactor ρ`. -/
theorem isotropicKroneckerFactor_pos {ρ : ℝ} (hρ : 0 < ρ) : 0 < isotropicKroneckerFactor ρ := by
  rw [isotropicKroneckerFactor_def]
  have hsqrt : Real.sqrt 1 < Real.sqrt (1 + 4 * ρ) :=
    Real.sqrt_lt_sqrt (by norm_num) (by linarith)
  rw [Real.sqrt_one] at hsqrt; exact div_pos (by linarith) (by linarith)

/-- Quadratic identity `ρ * f₀ ^ 2 + f₀ - 1 = 0` for `f₀ = isotropicKroneckerFactor ρ`. -/
theorem isotropicKroneckerFactor_quadratic {ρ : ℝ} (hρ : 0 < ρ) :
    ρ * isotropicKroneckerFactor ρ ^ 2 + isotropicKroneckerFactor ρ - 1 = 0 := by
  rw [isotropicKroneckerFactor_def]; set s := Real.sqrt (1 + 4 * ρ)
  have hs : s ^ 2 = 1 + 4 * ρ := Real.sq_sqrt (by linarith)
  have hρ_ne : 2 * ρ ≠ 0 := by linarith
  field_simp [hρ_ne]; nlinarith

/-- Self-consistent scalar identity `f₀ = 1 / (1 + ρ * f₀)` (`0 < ρ`). -/
theorem isotropicKroneckerFactor_eq_one_div {ρ : ℝ} (hρ : 0 < ρ) :
    isotropicKroneckerFactor ρ = 1 / (1 + ρ * isotropicKroneckerFactor ρ) := by
  have hd : 0 < 1 + ρ * isotropicKroneckerFactor ρ :=
    by linarith [mul_pos hρ (isotropicKroneckerFactor_pos hρ)]
  rw [eq_div_iff hd.ne']; nlinarith [isotropicKroneckerFactor_quadratic hρ]

private lemma one_matrix_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (hcard : Fintype.card ι = n) (hn : 1 ≤ n) : (1 : Matrix ι ι ℂ) ≠ 0 := by
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
  intro hzero; have h10 := congr_fun (congr_fun hzero i₀) i₀; simp at h10

private lemma kroneckerResolventR_one_eq_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : ℝ} (hc : 0 ≤ c) :
    kroneckerResolventR (1 : Matrix ι ι ℂ) c = diagonal fun _ ↦ (((1 + c)⁻¹ : ℝ) : ℂ) := by
  rw [kroneckerResolventR_def]; refine inv_eq_right_inv ?_
  have hc_ne : (1 : ℂ) + (c : ℂ) ≠ 0 := by exact_mod_cast (by linarith : 0 < 1 + c).ne'
  ext i j; by_cases hij : i = j; · subst hij; simp [hc_ne]
  simp [hij]

private lemma trace_one_mul_kroneckerResolventR_one_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hcard : Fintype.card ι = n) {c : ℝ} (hc : 0 ≤ c) :
    ((1 : Matrix ι ι ℂ) * kroneckerResolventR (1 : Matrix ι ι ℂ) c).trace.re =
      (n : ℝ) / (1 + c) := by
  rw [one_mul, kroneckerResolventR_one_eq_diagonal hc, trace_diagonal, Finset.sum_const,
    Finset.card_univ, hcard, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, div_eq_mul_inv]

private lemma trace_one_mul_kroneckerResolventR_one_sq_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hcard : Fintype.card ι = n) {c : ℝ} (hc : 0 ≤ c) :
    (((1 : Matrix ι ι ℂ) * kroneckerResolventR (1 : Matrix ι ι ℂ) c) ^ 2).trace.re =
      (n : ℝ) / (1 + c) ^ 2 := by
  rw [one_mul, kroneckerResolventR_one_eq_diagonal hc, sq, diagonal_mul_diagonal, trace_diagonal,
    Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, ← Complex.ofReal_mul,
    ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re, div_eq_mul_inv, ← sq,
    inv_pow]

private lemma log_det_one_add_smul_one_re {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (hcard : Fintype.card ι = n) (c : ℝ) :
    Real.log (1 + (c : ℂ) • (1 : Matrix ι ι ℂ)).det.re = (n : ℝ) * Real.log (1 + c) := by
  have hdiag : 1 + (c : ℂ) • (1 : Matrix ι ι ℂ) = diagonal fun _ : ι ↦ ((1 + c : ℝ) : ℂ) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, det_diagonal, Finset.prod_const, Finset.card_univ, hcard, ← Complex.ofReal_pow,
    Complex.ofReal_re, Real.log_pow]

variable {ιR : Type u} {ιT : Type v}
  [Fintype ιR] [DecidableEq ιR] [Fintype ιT] [DecidableEq ιT] {n : ℕ} {ρ : ℝ}
  (hcardR : Fintype.card ιR = n) (hcardT : Fintype.card ιT = n) (hn : 1 ≤ n) (hρ : 0 < ρ)
include hcardR hcardT hn hρ

/-- Closed-form evaluation `kroneckerFixedPoint 1 1 (1 / n) ρ = (f₀, f₀)`. -/
theorem kroneckerFixedPoint_one_one :
    kroneckerFixedPoint (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      (isotropicKroneckerFactor ρ, isotropicKroneckerFactor ρ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hf₀_pos := isotropicKroneckerFactor_pos hρ
  have hc : 0 ≤ ρ * isotropicKroneckerFactor ρ := (mul_pos hρ hf₀_pos).le
  refine (kroneckerFixedPoint_unique PosSemidef.one (one_matrix_ne_zero hcardR hn)
    PosSemidef.one (one_matrix_ne_zero hcardT hn) (one_div_pos.mpr hn_pos) hρ ?_).symm
  rw [isKroneckerFixedPoint_iff]; refine ⟨hf₀_pos, hf₀_pos, ?_, ?_⟩
  · rw [trace_one_mul_kroneckerResolventR_one_re hcardR hc]
    conv_lhs => rw [isotropicKroneckerFactor_eq_one_div hρ]
    field_simp [hn_pos.ne']
  · rw [trace_one_mul_kroneckerResolventR_one_re hcardT hc]
    conv_lhs => rw [isotropicKroneckerFactor_eq_one_div hρ]
    field_simp [hn_pos.ne']

/-- Closed-form evaluation `kroneckerGammaR 1 1 (1 / n) ρ = f₀ ^ 2`. -/
theorem kroneckerGammaR_one_one :
    kroneckerGammaR (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      isotropicKroneckerFactor ρ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [kroneckerGammaR_def, kroneckerFixedPoint_one_one hcardR hcardT hn hρ,
    trace_one_mul_kroneckerResolventR_one_sq_re hcardR
      (mul_pos hρ (isotropicKroneckerFactor_pos hρ)).le]
  conv_rhs => rw [isotropicKroneckerFactor_eq_one_div hρ]
  field_simp [hn_pos.ne']

/-- Closed-form evaluation `kroneckerGammaT 1 1 (1 / n) ρ = f₀ ^ 2`. -/
theorem kroneckerGammaT_one_one :
    kroneckerGammaT (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      isotropicKroneckerFactor ρ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [kroneckerGammaT_eq_swap PosSemidef.one (one_matrix_ne_zero hcardR hn)
    PosSemidef.one (one_matrix_ne_zero hcardT hn) (one_div_pos.mpr hn_pos) hρ]
  exact kroneckerGammaR_one_one hcardT hcardR hn hρ

/-- Closed-form evaluation `kroneckerDetEquiv 1 1 (1 / n) ρ = 2 n log (1 + ρ f₀) - n ρ f₀ ^ 2`. -/
theorem kroneckerDetEquiv_one_one :
    kroneckerDetEquiv (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      2 * (n : ℝ) * Real.log (1 + ρ * isotropicKroneckerFactor ρ) -
        (n : ℝ) * ρ * isotropicKroneckerFactor ρ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [kroneckerDetEquiv_def, kroneckerFixedPoint_one_one hcardR hcardT hn hρ,
    log_det_one_add_smul_one_re hcardT, log_det_one_add_smul_one_re hcardR]
  field_simp [hn_pos.ne']; ring

/-- Closed-form evaluation `kroneckerVariance 1 1 (1 / n) ρ = -log (1 - ρ ^ 2 * f₀ ^ 4)`. -/
theorem kroneckerVariance_one_one :
    kroneckerVariance (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
      -Real.log (1 - ρ ^ 2 * isotropicKroneckerFactor ρ ^ 4) := by
  rw [kroneckerVariance_def, kroneckerGammaR_one_one hcardR hcardT hn hρ,
    kroneckerGammaT_one_one hcardR hcardT hn hρ]; congr 2; ring

/-- **Equal-dimension isotropic Kronecker closed-form summary.** -/
theorem isotropic_kroneckerFixedPoint_closedForm :
    let f₀ := (-1 + Real.sqrt (1 + 4 * ρ)) / (2 * ρ)
    ρ * f₀ ^ 2 + f₀ - 1 = 0 ∧ f₀ = 1 / (1 + ρ * f₀) ∧
      kroneckerFixedPoint (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ = (f₀, f₀) ∧
      kroneckerDetEquiv (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
        2 * (n : ℝ) * Real.log (1 + ρ * f₀) - (n : ℝ) * ρ * f₀ ^ 2 ∧
      kroneckerGammaR (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ = f₀ ^ 2 ∧
      kroneckerGammaT (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ = f₀ ^ 2 ∧
      kroneckerVariance (1 : Matrix ιR ιR ℂ) (1 : Matrix ιT ιT ℂ) (1 / (n : ℝ)) ρ =
        -Real.log (1 - ρ ^ 2 * f₀ ^ 4) :=
  ⟨isotropicKroneckerFactor_quadratic hρ, isotropicKroneckerFactor_eq_one_div hρ,
    kroneckerFixedPoint_one_one hcardR hcardT hn hρ,
    kroneckerDetEquiv_one_one hcardR hcardT hn hρ,
    kroneckerGammaR_one_one hcardR hcardT hn hρ,
    kroneckerGammaT_one_one hcardR hcardT hn hρ,
    kroneckerVariance_one_one hcardR hcardT hn hρ⟩
end Isotropic
end ProbabilityTheory
